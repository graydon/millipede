module

public import Millipede.Target.X64.WindowsRtStub
import Millipede.Link.CoreChain
import Millipede.Link.StepFacts
import Millipede.Link.CostSteps
import Millipede.Link.Realise
import Millipede.Link.UnitBuilt
import Millipede.Link.Placed
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Windows per-function compilation and `ReactorCode`
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

private structure WindowsCProgCtx (run : Link.HeadlineRun) where
  objects : List Obj.Object
  opts : Linker.LinkOptions
  image : Obj.Image
  m : PeLoadedLink objects opts image run.config run.loaded
  steps : List Link.CompileStep
  compiles : Link.Steps windowsToolchain run.units steps
  stepsMean : Link.StepsMean .w64 run.meaning steps
  nodup : (Link.declaredSymbols run.units).Nodup
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object
  userSym :
    ∀ u ∈ run.units,
      ∀ decl ∈ u.interface.exports,
        decl.generic = none →
          ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 32 ≤ addr
  genMeta :
    ∀ (d : Core.Decl),
      d ∈ CompiledUnit.exports run.units →
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const
  noCUser :
    ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run m).symbolAddr sym = some addr →
            windowsTarget.cCall (windowsProgram run m).env addr = none
  svcNoC :
    ∀ sym ∈ Link.serviceSymbols windowsToolchain,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run m).symbolAddr sym = some addr →
            windowsTarget.cCall (windowsProgram run m).env addr = none
  impNoC : ∀ imp ∈ run.loaded.imports, windowsTarget.cCall (run.env windowsLink) imp.entry = none
  notDeclOfCImp :
    ∀ step ∈ steps, ∀ sym ∈ step.unit.cImports, sym ∉ Link.declaredSymbols run.units
  extCFn :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step →
        ∀ {parts},
          Driver.compileUnitParts windowsToolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig,
                (sym, sig) ∈ Lower.externSites fn.body → (windowsProgram run m).CFn sym sig
  wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config

private structure WindowsFn {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) where
  stepIdx : Nat
  step : Link.CompileStep
  parts : Driver.UnitParts windowsToolchain
  index : Nat
  src : Core.Fn
  fn : Driver.CompiledFn windowsToolchain
  own : Core.Decl
  decl : Core.Decl
  flatFn : Flat.Fn
  servicedFn : Lin.Fn Nat
  addr : Nat
  stepAt : ctx.steps[stepIdx]? = some step
  stepFacts : Link.StepFacts windowsToolchain step parts
  concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true
  nodupModule : (step.module.fns.map (·.name)).Nodup
  found : step.module.fns[index]? = some src
  compiled : Driver.compiledFn windowsToolchain parts src = .ok fn
  exported : step.unit.interface.exports[index]? = some decl
  declared :
    Driver.declare windowsToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  covers : Driver.DeclCovers own decl
  core : fn.core = Link.inlinedAt step.imports step.module.fns index src
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  coreMem : fn.core ∈ parts.rewritten.fns
  rewritten : parts.rewritten.fns = Link.inlined step.imports step.module.fns
  flatCompiled :
    WindowsFlatCompiled flatFn servicedFn fn.allocated ((windowsProgram run ctx.m).placementAt addr)
  placed : (windowsProgram run ctx.m).symbolAddr src.name = some addr
  inDecls : src.name ∈ Link.declaredSymbols run.units
  dataAligned :
    ∀ sp,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.dataAddrAt (windowsLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  dataFits : flatFn.dataBytes ≤ fn.allocated.dataBytes

private def WindowsFn.known {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) : List Core.Decl :=
  fn.step.unit.interface.exports.take fn.index ++ fn.step.known

private theorem WindowsFn.known_mem {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {d : Core.Decl} (hd : d ∈ fn.known) :
    d ∈ fn.step.unit.interface.exports ++ fn.step.known :=
  (List.mem_append.mp hd).elim (fun h => List.mem_append_left _ (List.mem_of_mem_take h))
    (List.mem_append_right _)

private theorem WindowsFn.codeCalls {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      sym ∈ fn.fn.core.body.callees ∨
        sym ∈ (Lower.externSites fn.fn.core.body).map (·.1) ∨
        sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd :=
  Link.checkCodeCalls_os (Driver.compiledFn_facts fn.compiled).calls

private theorem WindowsFn.declMeta {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {d : Core.Decl}
    (hd : d ∈ fn.step.unit.interface.exports ++ fn.step.known) :
    (windowsProgram run ctx.m).sigs d.name = some d.sig ∧
      (windowsProgram run ctx.m).symbolStack d.name = d.stack + winStackPad run.built ∧
      (windowsProgram run ctx.m).symbolCost d.name = d.bound ∧
      (windowsProgram run ctx.m).symbolSized d.name = d.sizeCost := by
  have hmem := step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt hd
  have hnotSvc : d.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd :=
    ctx.wio.noServiceDecls d hmem
  simp [windowsProgram, decl_find?_of_nodup ctx.nodup hmem, hnotSvc]

private theorem WindowsFn.declFacts {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    (windowsProgram run ctx.m).sigs fn.src.name = some fn.src.sig ∧
      (windowsProgram run ctx.m).symbolStack fn.src.name = fn.decl.stack + winStackPad run.built ∧
      (windowsProgram run ctx.m).symbolCost fn.src.name = fn.decl.bound ∧
      (windowsProgram run ctx.m).symbolSized fn.src.name = fn.decl.sizeCost := by
  obtain ⟨named, signed, -⟩ := Driver.declare_name fn.declared
  have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? fn.exported))
  rw [fn.covers.name, named,
    show fn.fn.core.name = fn.src.name by
      rw [fn.core]; rfl] at d
  exact
    ⟨by
      have := d.1; rwa [fn.covers.sig, signed, fn.core] at this, d.2⟩

private theorem WindowsFn.knownDecl {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {sym : String} {d : Core.Decl}
    (hfk : Core.Decl.find? fn.known sym = some d) :
    d.name = sym ∧
      (windowsProgram run ctx.m).symbolStack sym = d.stack + winStackPad run.built ∧
      (windowsProgram run ctx.m).symbolCost sym = d.bound ∧
      (windowsProgram run ctx.m).symbolSized sym = d.sizeCost := by
  have hn : d.name = sym := by simpa using List.find?_some hfk
  have d' := fn.declMeta (fn.known_mem (List.mem_of_find?_eq_some hfk))
  rw [hn] at d'
  exact ⟨hn, d'.2⟩

private theorem WindowsFn.rewrittenSig {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    ∀ g ∈ fn.parts.rewritten.fns, (windowsProgram run ctx.m).sigs g.name = some g.sig :=
  fun g mem => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx] at hj
  cases srcFound : fn.step.module.fns[j]? with
  | none => simp [srcFound] at hj
  | some s =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at hj
    subst hj
    obtain ⟨fnj, _, _, fnjOk, expj, decljOk, covj⟩ :=
      fn.stepFacts.declared j s srcFound (fn.concrete s (List.mem_of_getElem? srcFound))
    have rewAt :
      fn.parts.rewritten.fns[j]? =
        some (Link.inlinedAt fn.step.imports fn.step.module.fns j s) := by
      simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, srcFound]
    have hcore :=
      Link.find?_key
        (by
          rw [fn.rewritten, Link.inlined_names]; exact fn.nodupModule)
        (List.mem_of_getElem? rewAt) (test := (·.name == s.name))
        (fun _ => by simp [Link.inlinedAt])
    rw [(Driver.compiledFn_facts fnjOk).core] at hcore
    obtain ⟨named, signed, -⟩ := Driver.declare_name decljOk
    have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? expj))
    rw [covj.name, covj.sig, named, signed, Option.some.inj hcore] at d
    exact d.1

private theorem WindowsFn.recheck {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    Driver.checkFnCalls
        ⟨fn.step.known, fn.parts.rewritten, fn.parts.rewritten.fns.take fn.index, []⟩ fn.fn.core =
      .ok () := by
  have calls := fn.stepFacts.facts.recheckedCalls fn.step.instances fn.stepFacts.instances
  have own : Driver.ownInstances fn.step.imports fn.step.module = [] :=
    List.filterMap_eq_nil_iff.mpr fun request _ => by
      split
      · rename_i defined
        obtain ⟨g, gMember, named⟩ := List.any_eq_true.mp defined
        cases found : fn.step.module.fns.find? (·.name == request.generic) with
        | none =>
          simp at found; exact absurd gMember (found g · |>.elim (by simpa using named))
        | some f =>
          simp [Driver.instanceSig, found,
            List.isEmpty_iff.mp (fn.concrete f (List.mem_of_find?_eq_some found))]
      · rfl
  rw [own] at calls
  have hconcr : ∀ g ∈ fn.parts.rewritten.fns, g.params.isEmpty = true := fun g member => by
    rw [fn.rewritten] at member
    obtain ⟨index', found⟩ := List.getElem?_of_mem member
    simp only [Link.inlined, List.getElem?_mapIdx] at found
    cases srcFound : fn.step.module.fns[index']? with
    | none => simp [srcFound] at found
    | some s =>
      simp only [srcFound, Option.map_some, Option.some.injEq] at found
      exact found ▸ fn.concrete s (List.mem_of_getElem? srcFound)
  simpa [Link.CompileStep.known] using
    Driver.checkFnsCalls_at hconcr calls fn.index fn.fn.core
      (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

private theorem WindowsFn.callSigs {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        (windowsProgram run ctx.m).sigs sym = some sig :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, signed, -⟩
  · obtain ⟨g, early, named, signed⟩ := Link.lookup_fns own
    have := fn.rewrittenSig g (List.mem_of_mem_take early)
    rwa [named, signed] at this
  · have := (fn.declMeta (List.mem_append_right _ (List.mem_of_find?_eq_some found))).1
    rwa [(by simpa using List.find?_some found : d.name = sym), signed] at this

private theorem WindowsFn.declMem {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        ∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, -, hgen⟩
  · obtain ⟨g, early, named, -⟩ := Link.lookup_fns own
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp early
    have hlenRw : fn.parts.rewritten.fns.length = fn.step.module.fns.length := by
      simp [fn.rewritten, Link.inlined]
    have hlenExp : fn.step.unit.interface.exports.length = fn.step.module.fns.length := by
      have := congrArg List.length fn.stepFacts.names; simp at this; exact this
    have hkFns : k < fn.step.module.fns.length := by
      simp only [List.length_take] at hk; omega
    have hgAt : fn.parts.rewritten.fns[k]? = some g := by
      rw [List.getElem?_eq_getElem (by omega), ←
        List.getElem_take (xs := fn.parts.rewritten.fns) (i := k) (j := fn.index) (h := hk), hgk]
    have hgn : g.name = fn.step.module.fns[k].name := by
      rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx, List.getElem?_eq_getElem hkFns] at hgAt
      simpa [Link.inlinedAt] using congrArg (·.name) (Option.some.inj hgAt).symm
    have hdn : fn.step.unit.interface.exports[k].name = fn.step.module.fns[k].name := by
      have h := congrArg (·[k]?) fn.stepFacts.names
      simp [List.getElem?_eq_getElem (hlenExp ▸ hkFns), List.getElem?_eq_getElem hkFns] at h
      exact h
    have hgenk : fn.step.unit.interface.exports[k].generic = none :=
      (compileStep_generic_meta (ctx.compiles.compile fn.stepIdx fn.step fn.stepAt).compiles).2 k
        fn.step.module.fns[k] fn.step.unit.interface.exports[k] (List.getElem?_eq_getElem hkFns)
        (List.getElem?_eq_getElem (hlenExp ▸ hkFns)) (fn.concrete _ (List.getElem_mem hkFns))
    exact
      ⟨fn.step.unit.interface.exports[k],
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (List.mem_append_left _ (List.getElem_mem (hlenExp ▸ hkFns))),
        by rw [hdn, ← hgn, named], hgenk⟩
  · exact
      ⟨d,
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (List.mem_append_right _ (List.mem_of_find?_eq_some found)),
        by simpa using List.find?_some found, hgen⟩

private theorem mem_callSyms_exists {R : Type} {code : List (Lin.Instr R)} {sym : String}
    (h : sym ∈ Backend.callSyms code) : ∃ a d t, Lin.Instr.call sym a d t ∈ code := by
  simp only [Backend.callSyms, List.mem_filterMap] at h
  obtain ⟨instr, hinstr, hmatch⟩ := h
  cases instr <;> simp at hmatch
  subst hmatch
  exact ⟨_, _, _, hinstr⟩

private theorem selectCode_call_mem {ctx : Backend.SelCtx Reg} {pc : Nat}
    {code : List (Lin.Instr (Lin.Loc Reg))} {instrs : List Instr}
    (hok : Backend.SelKit.selectCode X64.Sel.kit ctx pc code = .ok instrs) {sym : String}
    {args : List (Lin.Operand (Lin.Loc Reg))} {dsts : List (Lin.Loc Reg)} {isTail : Bool}
    (hmem : .call sym args dsts isTail ∈ code) : Instr.call sym ∈ instrs := by
  induction code generalizing pc instrs with
  | nil => cases hmem
  | cons hd tl
    ih =>
    simp only [Backend.SelKit.selectCode, bind, Except.bind, pure, Except.pure] at hok
    cases h1 : Backend.SelKit.selectInstr X64.Sel.kit ctx pc hd with
    | error _ =>
      rw [h1] at hok; cases hok
    | ok c1 =>
      rw [h1] at hok; dsimp only at hok
      cases h2 : Backend.SelKit.selectCode X64.Sel.kit ctx (pc + 1) tl with
      | error _ =>
        rw [h2] at hok; cases hok
      | ok c2 =>
        rw [h2] at hok; cases hok
        rcases List.mem_cons.mp hmem with rfl | htl
        · apply List.mem_append_left
          dsimp only [Backend.SelKit.selectInstr, Backend.SelKit.selectCallAt] at h1
          rw [show X64.Sel.kit.conv.hiddenArgs = none from rfl] at h1
          dsimp only [Backend.SelKit.selectCall, Backend.SelCtx.refuse, bind, Except.bind, pure,
            Except.pure] at h1
          split at h1
          · cases h1
          · split at h1
            · cases h1
            · cases h3 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
              | error _ =>
                rw [h3] at h1; cases h1
              | ok ac =>
                rw [h3] at h1; dsimp only at h1
                cases h4 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
                | error _ =>
                  rw [h4] at h1; cases h1
                | ok rc =>
                  rw [h4] at h1; cases h1
                  exact
                    List.mem_append_left _
                      (List.mem_append_right _
                        (by
                          change Instr.call sym ∈ [Instr.call sym];
                          exact List.mem_singleton.mpr rfl))
        · exact List.mem_append_right _ (ih h2 htl)

private theorem WindowsFn.callSym_in_object {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {sym : String} (hsym : sym ∈ Backend.callSyms fn.fn.allocated.code) :
    ∃ r ∈ fn.step.unit.object.relocs,
      fn.step.unit.object.symbols[r.symbol]?.map (·.name) = some sym := by
  obtain ⟨a, d, t, hinstr⟩ := mem_callSyms_exists hsym
  obtain ⟨instrs, asm, hsel, hasm, pfn, -, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn X64.link_facts (fn.stepFacts.object ▸ fn.stepFacts.facts.emitted)
      (List.mem_of_find?_eq_some (Driver.compiledFn_facts fn.compiled).allocated)
  dsimp only [X64.link, X64.target, X64.select] at hsel
  simp only [Backend.SelKit.select, bind, Except.bind, pure, Except.pure] at hsel
  repeat
    (first
      | (split at hsel <;> (try contradiction))
      |
        (cases hpc : Backend.SelKit.parallelMove _ _ _ with
          | error _ =>
            rw [hpc] at hsel; cases hsel
          | ok _ =>
            rw [hpc] at hsel; dsimp only at hsel))
  cases hsel
  obtain ⟨code, heqCode, hcallMem⟩ :
    ∃ code : List Instr, X64.assemble code = .ok asm ∧ Instr.call sym ∈ code :=
    ⟨_, hasm, List.mem_append.mpr (.inr (selectCode_call_mem (by assumption) hinstr))⟩
  have hreloc : ∃ reloc ∈ pfn.asm.relocs, reloc.symbol = sym := by
    have hlayout : asm.relocs = X64.AsmOut.expectedRelocs asm code := by
      have hh := X64.assemble_holds code asm heqCode; unfold AsmOut.holds at hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hh; exact hh.1.2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hcallMem
    have : ∃ reloc ∈ asm.relocs, reloc.symbol = sym := by
      refine
        ⟨{ offset := asm.offsets.getD k 0 + 1, symbol := sym, kind := .pc32, addend := -4 }, ?_,
          rfl⟩
      rw [hlayout]; unfold X64.AsmOut.expectedRelocs; rw [List.mem_filterMap]
      exact
        ⟨(Instr.call sym, k), List.mem_iff_getElem.mpr ⟨k, by simp [hk], by simp [hkeq]⟩, by
          simp [relocAt]⟩
    obtain ⟨reloc, hrm, hrs⟩ := this; exact ⟨reloc, hpfnAsm ▸ hrm, hrs⟩
  obtain ⟨reloc, hrelMem, hrelSym⟩ := hreloc
  obtain ⟨before, own, after, hobjRel, hfnRel, -⟩ := hpfnPlaced.relocs
  have hfnRel' :
    ∀ {own : List Obj.Reloc},
      Backend.fnRelocs fn.step.unit.object.symbols pfn = .ok own →
        ∃ objRel ∈ own,
          ∃ idx,
            fn.step.unit.object.symbols.findIdx? (·.name == reloc.symbol) = some idx ∧
              objRel.symbol = idx := by
    unfold Backend.fnRelocs; generalize pfn.asm.relocs = rs at hrelMem
    induction rs with
    | nil => cases hrelMem
    | cons r rs ih =>
      intro own hfnRel
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hfnRel
      cases hf : fn.step.unit.object.symbols.findIdx? (·.name == r.symbol) with
      | none =>
        rw [hf] at hfnRel; cases hfnRel
      | some idx =>
        rw [hf] at hfnRel; dsimp only at hfnRel
        cases htl : rs.mapM (m := Except String) _ with
        | error _ =>
          rw [htl] at hfnRel; cases hfnRel
        | ok ys =>
          rw [htl] at hfnRel; cases hfnRel
          rcases List.mem_cons.mp hrelMem with rfl | hm
          · exact ⟨_, List.mem_cons_self, idx, hf, rfl⟩
          · obtain ⟨r', hm', idx', hidx', hsym'⟩ := ih hm htl
            exact ⟨r', List.mem_cons_of_mem _ hm', idx', hidx', hsym'⟩
  obtain ⟨objRel, hownMem, idx, hidx, hsymIdx⟩ := hfnRel' hfnRel
  obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  refine ⟨objRel, hobjRel ▸ List.mem_append_left _ (List.mem_append_right _ hownMem), ?_⟩
  rw [hsymIdx, List.getElem?_eq_getElem hlt]
  simpa [hrelSym] using hpred

private theorem patchedBytes_congr_c {p1 p2 : Placement} {asm : AsmOut}
    (hbase : p1.codeBase = p2.codeBase)
    (hsym : ∀ r ∈ asm.relocs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) :
    Backend.patchedBytes p1 asm = Backend.patchedBytes p2 asm := by
  have hfold : ∀ (rs : List AsmReloc) (b : List UInt8),
      (∀ r ∈ rs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) →
      rs.foldlM (init := b) (fun bs r => do
        let t ← p1.symbolAddr r.symbol
        let f ← (Linker.relocField ⟨r.kind, t, p1.codeBase + r.offset, r.addend⟩ true).toOption
        some (Linker.patch bs r.offset f)) =
      rs.foldlM (init := b) (fun bs r => do
        let t ← p2.symbolAddr r.symbol
        let f ← (Linker.relocField ⟨r.kind, t, p2.codeBase + r.offset, r.addend⟩ true).toOption
        some (Linker.patch bs r.offset f)) := by
    intro rs; induction rs with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro b hrs; simp only [List.foldlM_cons, bind, Option.bind]; rw [hrs r (.head _), hbase]
      cases hs2 : p2.symbolAddr r.symbol with
      | none => simp
      | some v =>
        cases hr2 : (Linker.relocField ⟨r.kind, v, p2.codeBase + r.offset, r.addend⟩ true).toOption with
        | none => simp [hr2]
        | some f =>
          simpa only [hbase, bind, Option.bind, hr2] using
            ih (Linker.patch b r.offset f) fun r' hr' => hrs r' (.tail _ hr')
  exact hfold asm.relocs asm.bytes hsym

private theorem windows_rtStub_placed_c {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {sym : String} {num : Nat} (hsvc : windowsService sym = some num) :
    ∃ addr,
      (windowsProgram run ctx.m).symbolAddr sym = some addr ∧
        Nonempty
          (RuntimeStubPlaced run.loaded ctx.m.userCode
            { code := ctx.m.userCode, codeBase := addr,
              symbolAddr := fun s =>
                if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none,
              symbolStack := fun _ => 0 }
            num) := by
  obtain ⟨rtObj, hrtObj⟩ := runtimeObject_ok
  have hrtEq : rtObj = ctx.m.rtObj := Except.ok.inj (hrtObj.symm.trans ctx.m.rtObjOk)
  subst hrtEq
  have hnum : (num = 0 ∧ sym = "__mp_read") ∨ (num = 1 ∧ sym = "__mp_write") ∨
      (num = 60 ∧ sym = "__mp_exit") := by
    simp only [windowsService, Option.map_eq_some_iff] at hsvc
    obtain ⟨⟨_, s⟩, hfind, _⟩ := hsvc
    have hs := List.find?_some hfind; have hm := List.mem_of_find?_eq_some hfind
    simp only [beq_iff_eq] at hs
    simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hUnfold : Backend.placeObject textLayout
      [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
        ("__mp_exit", exitAsm)] (Pe.kernel32Imports.map (·.symbol)) = .ok ctx.m.rtObj := by
    unfold runtimeObject runtimeFns at hrtObj
    dsimp only [bind, Except.bind, pure, Except.pure] at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "ReadFile" (.inl rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "WriteFile" (.inr rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_exit_eq] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_nil] at hrtObj; exact hrtObj
  have hasmPair : ∃ instrs asm, runtimeFns.lookup sym = some instrs ∧ assemble instrs = .ok asm ∧
      (sym, asm) ∈ [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
        ("__mp_exit", exitAsm)] := by
    rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "ReadFile" (.inl rfl), List.mem_cons_self⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "WriteFile" (.inr rfl), .tail _ List.mem_cons_self⟩
    · exact ⟨_, _, rfl, assemble_exit_eq, .tail _ (.tail _ List.mem_cons_self)⟩
  obtain ⟨instrs, asm, hrtFn, hasm, hpair⟩ := hasmPair
  obtain ⟨fn, hfnName, hfnAsm, hfnPlaced⟩ :=
    Link.placeObject_fn_of X64.link_facts hUnfold (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, assemble_transfer_eq "ReadFile" (.inl rfl)⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, assemble_transfer_eq "WriteFile" (.inr rfl)⟩
        · rcases List.mem_singleton.mp hp with rfl; exact ⟨_, assemble_exit_eq⟩) hpair
  obtain ⟨addr, bytes, hfat⟩ := ctx.m.link.fn_placed (layout := X64.link.textLayout)
    (by rw [ctx.m.objectsEq]; rfl : ctx.m.link.objects[1]? = some ctx.m.rtObj) hfnPlaced
    (fun r hr => hfnAsm ▸ X64.link_facts.relocs instrs asm hasm r (hfnAsm ▸ hr))
    (by decide) (by decide)
  obtain ⟨secBytes, hsecs, -, -⟩ := hfnPlaced.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hfnPlaced.symbol
  have hsymAbove := ctx.m.linkedImports.textSymbolAbove
    (by rfl : ([ctx.m.rtObj] ++ ctx.objects)[0]? = some ctx.m.rtObj)
    (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
    (by rw [hsecs]; rfl :
      ctx.m.rtObj.sections[0]? = some ⟨".text", .text, X64.link.textLayout.fnAlign, secBytes⟩) rfl
  rw [← ctx.m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hsymAddr : ctx.m.link.symbolAddr fn.name = some (ctx.m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol; rw [hsymAddr] at hfatSym; cases hfatSym
  have habove : ctx.m.link.bias + ctx.m.code + 32 ≤ ctx.m.link.bias + ex.addr := by
    have h1 := hsymAbove.1
    rw [← hexAddr, ctx.m.thunkLen,
      show (Pe.linkOptions [ctx.m.rtObj] ctx.opts).imports.length = 4 from rfl] at h1; omega
  have hpiece : { base := ctx.m.link.bias + ex.addr, bytes := bytes } ∈ ctx.m.userCode := by
    simp only [PeLoadedLink.userCode, List.mem_filter, decide_eq_true_eq]; exact ⟨hfat.piece, habove⟩
  have hrelocK32 : ∀ r ∈ asm.relocs, Pe.kernel32Imports.any (·.symbol == r.symbol) = true := by
    rcases List.mem_cons.mp hpair with h1 | hpair
    · cases (Prod.mk.inj h1).2; decide
    · rcases List.mem_cons.mp hpair with h2 | h3
      · cases (Prod.mk.inj h2).2; decide
      · cases (Prod.mk.inj (List.mem_singleton.mp h3)).2; decide
  have hpat : Backend.patchedBytes
      (Placement.mk (ctx.m.link.bias + ex.addr)
        (fun s => if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none)
        (fun _ => 0) ctx.m.userCode) asm = some bytes := by
    rw [patchedBytes_congr_c (p2 := Placement.mk (ctx.m.link.bias + ex.addr) ctx.m.link.symbolAddr
      (fun _ => 0) ctx.m.userCode) rfl (fun r hr => by simp [hrelocK32 r hr]), ← hfnAsm]
    exact hfat.patched
      (Placement.mk (ctx.m.link.bias + ex.addr) ctx.m.link.symbolAddr (fun _ => 0) ctx.m.userCode)
      rfl rfl
  refine ⟨ctx.m.link.bias + ex.addr, hfnName ▸ hsymAddr,
    ⟨⟨sym, instrs, asm, bytes, ?_, hrtFn, hasm, hpat, hpiece, ?_⟩⟩⟩
  · rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro impSym impAddr hImp; dsimp only at hImp; split at hImp
    · rename_i hk32
      obtain ⟨kimp, hkmem, hkeq⟩ := List.any_eq_true.mp hk32
      obtain ⟨_, hbounds, _⟩ := ctx.m.imports_bounds
      obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hkmem
      have hiLoaded : i < run.loaded.imports.length := by rw [ctx.m.imports_bounds.1]; exact hi
      have hsymI : run.loaded.imports[i].symbol = impSym := by
        rw [(hbounds i hi hiLoaded).1, hik, beq_iff_eq.mp hkeq]
      have hentryI := ctx.m.import_symbolAddr (List.getElem_mem hiLoaded)
      rw [hsymI, hImp, Option.some.injEq] at hentryI
      exact ctx.m.find_import (by rw [← hsymI, hentryI]; exact List.getElem_mem hiLoaded)
    · cases hImp

private theorem svc_below_2p64 {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) {sym : String}
    {addr : Nat} (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (haddr : (windowsProgram run ctx.m).symbolAddr sym = some addr) : addr < 2 ^ 64 := by
  simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hsvc
  have hnum : ∃ num, windowsService sym = some num := by
    rcases hsvc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨num, hnum⟩ := hnum
  obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ := windows_rtStub_placed_c ctx hnum
  cases Option.some.inj (haddr.symm.trans hrtAddr)
  exact ctx.m.userCode_lt_2p64 hplaced.piece

private theorem not_windowsService_of_cCall {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {sym : String} {addr : Nat}
    {meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64)}
    (haddr : (windowsProgram run ctx.m).symbolAddr sym = some addr)
    (hcCall : windowsTarget.cCall (windowsProgram run ctx.m).env addr = some meaning) :
    windowsService sym = none := by
  cases hs : windowsService sym with
  | none => rfl
  | some n =>
    exfalso
    have hs' : windowsService sym = some n := hs
    simp only [windowsService, Option.map_eq_some_iff] at hs
    obtain ⟨⟨_, s⟩, hfind, _⟩ := hs
    have heq : s = sym := by simpa using List.find?_some hfind
    have hsvc : sym ∈ Link.serviceSymbols windowsToolchain :=
      heq ▸ List.mem_map.mpr ⟨(_, s), List.mem_of_find?_eq_some hfind, rfl⟩
    obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ := windows_rtStub_placed_c ctx hs'
    obtain rfl : addr = rtAddr := Option.some.inj (haddr.symm.trans hrtAddr)
    have hnone := ctx.svcNoC sym hsvc addr (ctx.m.userCode_lt_2p64 hplaced.piece) haddr
    rw [hcCall] at hnone; cases hnone

private theorem WindowsFn.stackLe {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    windowsLink.stackNeed ((windowsProgram run ctx.m).placementAt fn.addr) fn.fn.allocated ≤
      (windowsProgram run ctx.m).symbolStack fn.src.name := by
  let program := windowsProgram run ctx.m
  have hFold :
    ∀ l : List String,
      (∀ sym ∈ l,
          (program.placementAt fn.addr).symbolStack sym ≤
            ((Core.Decl.find? fn.known sym).map (·.stack)).getD Driver.cStack +
              winStackPad run.built) →
        List.foldr max 0 (l.map (program.placementAt fn.addr).symbolStack) ≤
          List.foldr max 0
              (l.map fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack) +
            winStackPad run.built := by
    intro l
    induction l with
    | nil => simp
    | cons s r ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact
        Nat.max_le.mpr
          ⟨Nat.le_trans (hl s List.mem_cons_self) (Nat.add_le_add_right (Nat.le_max_left _ _) _),
            Nat.le_trans (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
  refine
    Nat.le_trans
      (Nat.le_of_eq
        (Link.stackNeed_callSyms windowsLink (program.placementAt fn.addr) fn.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hFold _ fun sym mem => ?_) _) 0) ?_)
  · cases hfk : Core.Decl.find? fn.known sym with
    | some _ => simpa [hfk, WindowsFn.known] using Nat.le_of_eq (fn.knownDecl hfk).2.1
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rcases fn.codeCalls sym mem with called | extern | svc
      · have hdef : ∃ d ∈ fn.known, d.name = sym := by
          rcases Driver.checkFnCalls_callees fn.recheck called with early | inSc | ⟨d, hd, hn, _⟩
          · rw [List.map_take, fn.rewritten, Link.inlined_names, ← fn.stepFacts.names, ←
              List.map_take] at early
            obtain ⟨d, hm, hn⟩ := List.mem_map.mp early; exact ⟨d, List.mem_append_left _ hm, hn⟩
          · simp at inSc
          · exact ⟨d, List.mem_append_right _ hd, hn⟩
        obtain ⟨d, hm, hn⟩ := hdef
        exact absurd (by simpa using hn) (List.find?_eq_none.mp hfk d hm)
      · have hc := Driver.cImports_externs fn.stepFacts.cImports fn.coreMem extern
        have hnotDecl := ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym hc
        have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) sym = none := by
          unfold Core.Decl.find?
          rw [List.find?_eq_none]
          intro d hd heq
          exact hnotDecl (List.mem_map.mpr ⟨d, hd, by simpa using heq⟩)
        have hnotSvc : sym ∉ (Os.windows.serviceCalls.getD []).map Prod.snd := by
          intro hsvc
          obtain ⟨⟨_, sig⟩, hsite, hsymEq⟩ := List.mem_map.mp extern
          dsimp only at hsymEq; rw [hsymEq] at hsite
          have hcfn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem sym sig hsite
          obtain ⟨_, isC⟩ := hcfn.entry
          obtain ⟨addr, placed, hcCall⟩ := program.cMeaning_some isC
          have hsvcC := ctx.svcNoC sym hsvc addr (svc_below_2p64 ctx hsvc placed) placed
          rw [hcCall] at hsvcC; cases hsvcC
        change program.symbolStack sym ≤ Driver.cStack + winStackPad run.built
        simp [program, windowsProgram, hnotSvc, hfindNone]
      · by_cases hsb : run.built.stackBound.isSome = true
        · obtain ⟨r, hrMem, hrName⟩ := fn.callSym_in_object mem
          have hstepMem : fn.step.unit ∈ run.units := by
            rw [ctx.compiles.units]; exact List.mem_map_of_mem (List.mem_of_getElem? fn.stepAt)
          exact
            absurd (hrName ▸ List.mem_map_of_mem svc)
              (ctx.wio.noBoundedService hsb fn.step.unit hstepMem r hrMem)
        · have hpad : winStackPad run.built = 120 := by simp [winStackPad, hsb]
          change program.symbolStack sym ≤ Driver.cStack + winStackPad run.built
          rw [hpad]; simp [program, windowsProgram, svc, Driver.cStack]
  · have h1 := Link.declare_stack fn.declared; have h2 := fn.covers.stack
    have h3 := fn.declFacts.2.1; rw [h1] at h2
    change
      (windowsLink.frameOf fn.fn.allocated).stackBytes +
          List.foldr max 0
            (List.map (fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack)
              (Backend.callSyms fn.fn.allocated.code)) ≤
        fn.decl.stack at h2
    rw [Nat.add_zero]
    exact
      Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
        (Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq h3.symm))

private theorem WindowsFn.checked {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {k : Nat} {f : Core.Fn} (fk : fn.step.module.fns[k]? = some f) :
    Inline.checked .w64 (Link.callableAt fn.step k) f := by
  have hc : (Driver.concreteModule fn.step.imports fn.step.module).fns = fn.step.module.fns :=
    List.filter_eq_self.mpr fn.concrete
  have types :=
    Link.check_module_at fn.stepFacts.facts.checked.1 k f
      (by
        rw [hc]; exact fk)
  rw [hc] at types
  exact
    ⟨types,
      Link.borrow_module_fn fn.stepFacts.facts.checked.2 f
        (by
          rw [hc]; exact List.mem_of_getElem? fk)⟩

private def WindowsFn.sourceCalls {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) : List String :=
  fn.fn.core.body.callees ++
    (fn.src.body.callees ++
      (Inline.callees (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src).flatMap
        (·.body.callees))

private theorem windows_fn_sourceCalls {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (wfn : WindowsFn ctx) :
    ∀ sym ∈ wfn.sourceCalls,
      sym ∈ (wfn.step.module.fns.take wfn.index).map (·.name) ∨
        ∃ decl ∈ wfn.step.known, decl.name = sym ∧ decl.generic = none := by
  intro sym hsym
  simp only [WindowsFn.sourceCalls, List.mem_append, List.mem_flatMap] at hsym
  rcases hsym with hcal | hsrc | ⟨g, hg, hcal⟩
  · rcases Driver.checkFnCalls_callees wfn.recheck hcal with early | inSc | ⟨d, hd, hn, hgn⟩
    · rw [List.map_take, wfn.rewritten, Link.inlined_names, ← List.map_take] at early
      exact Or.inl early
    · simp at inSc
    · exact Or.inr ⟨d, hd, hn, hgn⟩
  · exact wfn.stepFacts.callees wfn.concrete wfn.index wfn.src wfn.found sym hsrc
  · rcases Link.visible_cases (List.mem_filter.mp hg).1 with ⟨d, hd, hbody⟩ | ⟨e, _, heAt⟩
    · obtain ⟨other, ho, hn, hgn⟩ :=
        Link.checkPublishedCalls_mem wfn.stepFacts.facts.publishedCalls d hd g hbody sym hcal
      exact Or.inr ⟨other, List.mem_append_left _ ho, hn, hgn⟩
    · rcases wfn.stepFacts.callees wfn.concrete e g heAt sym hcal with h | h
      · exact Or.inl (List.map_subset _ (List.take_subset_take_left _ (by omega)) h)
      · exact Or.inr h

private theorem windows_fn_at {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) {stepIdx : Nat}
    {step : Link.CompileStep} (hstepAt : ctx.steps[stepIdx]? = some step)
    {parts : Driver.UnitParts windowsToolchain}
    (stepFacts : Link.StepFacts windowsToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true) {index : Nat} {srcFn : Core.Fn}
    (hsrcAt : step.module.fns[index]? = some srcFn) :
    ∃ fn : WindowsFn ctx,
      fn.src = srcFn ∧
        ∀ sym ∈ fn.sourceCalls,
          sym ∈ (step.module.fns.take index).map (·.name) ∨
            ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none := by
  let program := windowsProgram run ctx.m
  have unitNodup : (step.unit.interface.exports.map (·.name)).Nodup := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_of_getElem? hstepAt)
    have hnd : (Link.declaredSymbols ((pre ++ step :: post).map (·.unit))).Nodup := by
      rw [← hsplit, ← ctx.compiles.units]; exact ctx.nodup
    simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.1.1
  have nodupModule : (step.module.fns.map (·.name)).Nodup := by
    rw [← stepFacts.names]; exact unitNodup
  have hrew : parts.rewritten.fns = Link.inlined step.imports step.module.fns := by
    rw [stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, Link.inlined, List.filter_eq_self.mpr concrete]
    rfl
  have rwNodup : (parts.rewritten.fns.map (·.name)).Nodup := by
    rw [hrew, Link.inlined_names]; exact nodupModule
  obtain ⟨fn, own, decl, compiled, exported, declared, covers⟩ :=
    stepFacts.declared index srcFn hsrcAt (concrete srcFn (List.mem_of_getElem? hsrcAt))
  have rewAt :
    parts.rewritten.fns[index]? =
      some (Link.inlinedAt step.imports step.module.fns index srcFn) := by
    simp [hrew, Link.inlined, List.getElem?_mapIdx, hsrcAt]
  have hcore : fn.core = Link.inlinedAt step.imports step.module.fns index srcFn := by
    have :=
      Link.find?_key rwNodup (List.mem_of_getElem? rewAt) (test := (·.name == srcFn.name))
        (fun _ => by simp [Link.inlinedAt])
    rw [(Driver.compiledFn_facts compiled).core] at this
    exact Option.some.inj this
  have facts := Driver.compiledFn_facts compiled
  have coreName : fn.core.name = srcFn.name := by
    rw [hcore]; rfl
  obtain ⟨flatModule, servicedMod, lowered, aligned, servOk, runOk⟩ :=
    windows_allocated_of_compileUnitParts stepFacts.partsOk
  obtain ⟨-, -, hlenR, hrunEach⟩ := Backend.run_ok runOk
  obtain ⟨-, -, hlenS, hservEach⟩ := Backend.callServices_ok rfl servOk
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : fn.allocated.name = srcFn.name := by simpa using List.find?_some facts.allocated
  obtain ⟨pos, allocAt⟩ := List.getElem?_of_mem allocMem
  have posServ : pos < servicedMod.fns.length := hlenR ▸ (List.getElem?_eq_some_iff.mp allocAt).1
  obtain ⟨servFn, servAt, fnRunOk⟩ := hrunEach pos _ (List.getElem?_eq_getElem posServ)
  obtain rfl : fn.allocated = servFn := Option.some.inj (allocAt.symm.trans servAt)
  have posLin : pos < (linearize flatModule).fns.length := hlenS ▸ posServ
  obtain ⟨linFn, linAt, servFnOk⟩ := hservEach pos _ (List.getElem?_eq_getElem posLin)
  have servEq : servicedMod.fns[pos] = linFn :=
    Option.some.inj ((List.getElem?_eq_getElem posServ).symm.trans linAt)
  have posFlat : pos < flatModule.fns.length := by simpa [linearize] using posLin
  obtain ⟨g, gMem, gLowered⟩ :=
    Linker.mapM_ok_result (Link.lower_fns lowered) _ (List.getElem_mem posFlat)
  have gIsCore : g = fn.core :=
    Link.eq_of_key rwNodup gMem
      (List.mem_of_getElem?
        (by
          rw [← hcore] at rewAt; exact rewAt))
      (by
        rw [← Link.lowerFn_name gLowered,
          (by simp [linearize, Linearize.fn] :
            flatModule.fns[pos].name = (linearize flatModule).fns[pos].name),
          ← Backend.callServiceFn_name servFnOk, ← servEq]
        simpa [coreName, ← allocName] using (Link.runFn_keeps fnRunOk).1.symm)
  subst gIsCore
  obtain ⟨instrs, asm, selected, assembled, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn X64.link_facts (stepFacts.object ▸ stepFacts.facts.emitted) allocMem
  obtain ⟨_, hposObj⟩ := ctx.objAt hstepAt
  obtain ⟨addr, bytes, _, halignDvd, _, _, hpatch, hpiece⟩ :=
    ctx.m.fn_placed_user hposObj hpfnPlaced (hpfnAsm ▸ X64.link_facts.relocs instrs asm assembled)
  obtain ⟨declName, -, -⟩ := Driver.declare_name declared
  have symPlaced : program.symbolAddr srcFn.name = some addr := by
    change ctx.m.link.symbolAddr srcFn.name = some addr; rwa [← allocName, ← hpfnName]
  have symInDecls : srcFn.name ∈ Link.declaredSymbols run.units := by
    have :=
      List.mem_map_of_mem (f := Core.Decl.name)
        (step_decl_in_exports ctx.compiles.units ctx.compiles hstepAt
          (List.mem_append_left _ (List.mem_of_getElem? exported)))
    rwa [covers.name, declName, coreName] at this
  let wfn : WindowsFn ctx :=
    { stepIdx := stepIdx, step := step, parts := parts, index := index, src := srcFn, fn := fn,
      own := own, decl := decl, flatFn := flatModule.fns[pos], servicedFn := linFn, addr := addr,
      stepAt := hstepAt, stepFacts := stepFacts, concrete := concrete, nodupModule := nodupModule,
      found := hsrcAt, compiled := compiled, exported := exported, declared := declared,
      covers := covers, core := hcore, lowered := gLowered,
      coreMem :=
        List.mem_of_getElem?
          (by
            rw [← hcore] at rewAt; exact rewAt),
      rewritten := hrew,
      flatCompiled :=
        { serviced := by simpa [linearize, Os.windows] using servFnOk, backend := servEq ▸ fnRunOk,
          emitted :=
            ⟨instrs, asm, bytes, selected, assembled, Nat.dvd_iff_mod_eq_zero.mp halignDvd, by
              change patchedBytes _ _ = _
              rw [X64.patchedBytes_eq (program.placementAt addr) assembled, ← hpfnAsm]
              exact hpatch (program.placementAt addr) rfl rfl, hpiece⟩ },
      placed := symPlaced, inDecls := symInDecls,
      dataAligned := fun sp hsp =>
        Link.dataAddrAt_aligned _ hsp
          (Link.checkDataAlign_mem aligned _ (List.getElem_mem posFlat)),
      dataFits := by
        show flatModule.fns[pos].dataBytes ≤ fn.allocated.dataBytes
        rw [(Link.runFn_keeps fnRunOk).2, servEq, Backend.callServiceFn_dataBytes servFnOk]
        simp [linearize, Linearize.fn] }
  exact ⟨wfn, rfl, windows_fn_sourceCalls wfn⟩

private theorem windows_fn_codeSyms {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (fn : WindowsFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((windowsProgram run ctx.m).narrow core' cost').Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 30 ≤ c)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body) :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ((∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none) ∧
          ((windowsProgram run ctx.m).narrow core' cost').Realises sym ∧
          fn.fn.allocated.hiddenCalls.contains sym = (windowsProgram run ctx.m).hiddenResult sym) ∨
        (∃ sig,
          (windowsProgram run ctx.m).CFn sym sig ∧
            fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig) ∨
        (sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd ∧
          ∀ c, cost' sym = some c → 30 ≤ c) := by
  let program := windowsProgram run ctx.m
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  intro sym hsym
  rcases fn.codeCalls sym hsym with called | extern | svc
  · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
    obtain ⟨decl, hdm, hdn, hgn⟩ := fn.declMem sym sig site
    refine Or.inl ⟨⟨decl, hdm, hdn, hgn⟩, hNarReal sym called, ?_⟩
    rw [hHiddenEq, Link.ProgramCode.hiddenResult, fn.callSigs sym sig site, Option.any_some]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inl ⟨sig, site, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', hh⟩ | ⟨sig', site', -⟩
    · rwa [Option.some.inj ((fn.callSigs sym sig' site').symm.trans (fn.callSigs sym sig site))] at
        hh
    · have hc :=
        Driver.cImports_externs fn.stepFacts.cImports fn.coreMem
          (List.mem_map.mpr ⟨(_, sig'), site', rfl⟩)
      exact
        absurd (List.mem_map_of_mem (f := Core.Decl.name) hdm)
          (hdn ▸ ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym hc)
  · obtain ⟨⟨_, sig⟩, site, hsymEq⟩ := List.mem_map.mp extern
    dsimp only at hsymEq; rw [hsymEq] at site
    have hcfn := hExtCFn sym sig site
    have hnotDecl :=
      ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym
        (Driver.cImports_externs fn.stepFacts.cImports fn.coreMem extern)
    refine Or.inr (.inl ⟨sig, hcfn, ?_⟩)
    rw [hHiddenEq]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inr ⟨sig, site, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', -⟩ | ⟨sig', site', hh⟩
    · obtain ⟨decl, hdm, rfl, -⟩ := fn.declMem sym sig' site'
      exact absurd (List.mem_map_of_mem hdm) hnotDecl
    · obtain ⟨_, isC⟩ := hcfn.entry; obtain ⟨addr, placed, -⟩ := program.cMeaning_some isC
      exact
        ((X64.link_facts.cHidden_made _ _ _ _ (hcfn.made addr placed)).symm.trans
              (X64.link_facts.cHidden_made _ _ _ _
                ((hExtCFn sym sig' site').made addr placed))).symm ▸
          hh
  · exact Or.inr (.inr ⟨svc, hSvcCost sym svc hsym⟩)

private theorem windows_fn_callee_ok {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (fn : WindowsFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((windowsProgram run ctx.m).narrow core' cost').Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 30 ≤ c)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body)
    {sym : String} (hsym : sym ∈ Backend.callSyms fn.fn.allocated.code) {addr : Nat}
    (haddr : ((windowsProgram run ctx.m).placementAt fn.addr).symbolAddr sym = some addr)
    (hnoCEntry : windowsTarget.cCall ((windowsProgram run ctx.m).narrow core' cost').env addr = none)
    (hImpAllowed :
      ∀ s ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        s ∉ fn.fn.allocated.hiddenCalls ∧
          windowsTarget.retBytes ≤ (windowsProgram run ctx.m).symbolStack s) :
    windowsTarget.RealisesWithin ((windowsProgram run ctx.m).narrow core' cost').env
      ((windowsProgram run ctx.m).placementAt fn.addr).code addr
      (((windowsProgram run ctx.m).placementAt fn.addr).symbolStack sym)
      (fn.fn.allocated.hiddenCalls.contains sym) (cost' sym)
      (fun _ _ w a m o =>
        windowsServiceCalls
            (windowsTarget.oracle ((windowsProgram run ctx.m).narrow core' cost').env)
            ((windowsProgram run ctx.m).narrow core' cost').calls sym w a m =
          some o) := by
  let program := windowsProgram run ctx.m
  have hCodeSyms := windows_fn_codeSyms ctx fn core' cost' hNarReal hSvcCost hHiddenEq
  rcases hCodeSyms sym hsym with ⟨⟨decl, hdm, rfl, -⟩, hreal, hhid⟩ | ⟨_, hcfn, -⟩ | ⟨hsvc, hcostPos⟩
  · erw [windowsServiceCalls_eq_self
        (windowsService_none_of_not_mem (ctx.wio.noServiceDecls decl hdm))]
    have hrw := hreal.code addr (by simpa [Link.ProgramCode.narrow] using haddr)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    have hh1 :
      ((program.narrow core' cost').site addr decl.name).hiddenResult =
        fn.fn.allocated.hiddenCalls.contains decl.name :=
      hhid.symm
    exact
      hrw entry sp retAddr args linMem hidden outcome hcodeIn (hh1 ▸ hentryOk) hview hundef hmean
  · obtain ⟨_, hcEntry, _⟩ := hcfn.made addr haddr
    have hcCall : windowsTarget.cCall ((program.narrow core' cost').env) addr ≠ none := by
      change Option.map _ (cEntryAt _ _) ≠ none; rw [hcEntry]; simp
    exact absurd hnoCEntry hcCall
  · have hsvcNum : ∃ num, windowsService sym = some num := by
      simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hsvc
      rcases hsvc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨svcNum, hsvcEq⟩ := hsvcNum
    obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ := windows_rtStub_placed_c ctx hsvcEq
    have haddrEq : addr = rtAddr := Option.some.inj (haddr.symm.trans hrtAddr)
    subst haddrEq
    rw [show fn.fn.allocated.hiddenCalls.contains sym = false by simp [(hImpAllowed sym hsvc).1]]
    have himp64 : ∀ i ∈ run.loaded.imports, i.entry < 2 ^ 64 := fun i hi => by
      obtain ⟨_, hbounds, _⟩ := ctx.m.imports_bounds
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi
      have := (hbounds k (ctx.m.imports_bounds.1 ▸ hk) hk).2.2.2; rw [← hkeq]; omega
    have hstdEq : (program.env).2.stdHandles = run.config.stdHandles := by
      change run.loaded.stdHandles = run.config.stdHandles
      rw [ctx.m.loadedIs]; unfold Loader.Loaded.ofImage Loader.Loaded.ofSegments; simp
      split <;> rfl
    have hsymPlaced : hplaced.symbol = sym := by
      have hs := hplaced.service
      simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hsvc
      rcases hsvc with rfl | rfl | rfl <;>
        ( simp [windowsService, Os.windows] at hsvcEq; subst hsvcEq
          dsimp [Os.windows, List.lookup] at hs; exact (Option.some.inj hs).symm)
    have hrtNoC :
      ∀ s a,
        ({ code := ctx.m.userCode, codeBase := addr,
            symbolAddr := fun s =>
              if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none,
            symbolStack := fun _ => 0 } : Placement).symbolAddr s = some a →
          (program.env).1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat) = none := by
      intro s a hsa
      have himpMem : { symbol := s, entry := a } ∈ run.loaded.imports :=
        List.mem_of_find?_eq_some (hplaced.thunks s a hsa)
      have hc := ctx.impNoC { symbol := s, entry := a } himpMem
      change
        Option.map (cCallMeaning program.env.1.oracle)
            (program.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat)) =
          none at hc
      cases hf : program.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat) with
      | none => rfl
      | some val => rw [hf] at hc; cases hc
    have hstub :=
      callServiceStub_realises (env := (program.env).1) (loaded := (program.env).2) (by rfl)
        ⟨ctx.m.stdHandlesOk.1, ctx.m.stdHandlesOk.2, fun h hh => ctx.wio.handles64 h (hstdEq ▸ hh)⟩
        himp64 (fun w c hc => ctx.wio.oracleResult w c hc) hrtNoC hplaced (calls :=
        (program.narrow core' cost').calls) (need := (program.placementAt fn.addr).symbolStack sym)
        (by simp [program, windowsProgram, hsvc])
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    obtain ⟨steps, final, hstepN, hexit, hsp, hcost1⟩ :=
      hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef
        (by
          rw [hsymPlaced]; simpa [Link.ProgramCode.narrow, windowsTarget, X64.target] using hmean)
    exact
      ⟨steps, final, hstepN, hexit, hsp, fun b hb => Nat.le_trans (hcost1 30 rfl) (hcostPos b hb)⟩

private theorem windows_fn_callees_realise {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (fn : WindowsFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((windowsProgram run ctx.m).narrow core' cost').Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 30 ≤ c) :
    windowsTarget.CalleesWithin ((windowsProgram run ctx.m).narrow core' cost').env
      ((windowsProgram run ctx.m).placementAt fn.addr)
      (windowsServiceCalls
        (windowsTarget.oracle ((windowsProgram run ctx.m).narrow core' cost').env)
        ((windowsProgram run ctx.m).narrow core' cost').calls)
      cost' (Backend.callSyms fn.fn.allocated.code) fn.fn.allocated.hiddenCalls := by
  let program := windowsProgram run ctx.m
  have hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body :=
    (Link.runFn_hidden fn.flatCompiled.backend).2.trans
      ((Backend.callServiceFn_hiddenCalls fn.flatCompiled.serviced).trans
        (Link.lowerFn_hidden fn.lowered).2)
  have hCodeSyms := windows_fn_codeSyms ctx fn core' cost' hNarReal hSvcCost hHiddenEq
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  have hImpAllowed :
    ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.fn.allocated.hiddenCalls ∧ windowsTarget.retBytes ≤ program.symbolStack sym := by
    intro sym hsvc
    refine ⟨fun hmem => ?_, by simp [program, windowsProgram, hsvc, windowsTarget, X64.target]⟩
    rw [hHiddenEq] at hmem
    rcases Link.FnBuild.mem_hiddenCalls.mp (List.contains_iff_mem.mpr hmem) with ⟨sig, site, -⟩ |
      ⟨sig, site, -⟩
    · obtain ⟨decl, hdm, rfl, -⟩ := fn.declMem sym sig site
      exact ctx.wio.noServiceDecls decl hdm hsvc
    · obtain ⟨_, isC⟩ := (hExtCFn sym sig site).entry
      obtain ⟨addr, placed, hc⟩ := program.cMeaning_some isC
      have hsvcC := ctx.svcNoC sym hsvc addr (svc_below_2p64 ctx hsvc placed) placed
      rw [hc] at hsvcC; cases hsvcC
  have hCallOk :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ∀ world args mem outcome,
        windowsServiceCalls (windowsTarget.oracle program.env) ((program.narrow core' cost').calls)
              sym world args mem =
            some outcome →
          world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
    intro sym hsym world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨⟨decl, hdm, rfl, -⟩, hreal, -⟩ | ⟨_, hcfn, -⟩ | ⟨hsvc, -⟩
    · erw [windowsServiceCalls_eq_self
          (windowsService_none_of_not_mem (ctx.wio.noServiceDecls decl hdm)),
        (program.narrow core' cost').calls_of_noC hreal.noC] at hcall
      exact ⟨Link.canonicalCalls_appends hcall, canonicalCalls_keepsRegions hcall⟩
    · obtain ⟨meaning, isC⟩ := hcfn.entry
      obtain ⟨addr, placed, hcCall⟩ := program.cMeaning_some isC
      erw [windowsServiceCalls_eq_self (not_windowsService_of_cCall ctx placed hcCall)] at hcall
      have isC' : (program.narrow core' cost').cMeaning sym = some meaning := isC
      erw [Link.ProgramCode.calls, isC'] at hcall
      exact
        ⟨X64.link_facts.cCall_appends program.env.1 addr meaning hcCall world args mem outcome
            hcall,
          X64.link_facts.cCall_keepsRegions program.env.1 addr meaning hcCall world args mem
            outcome hcall⟩
    · unfold windowsServiceCalls at hcall
      cases hs : windowsService sym with
      | none =>
        exfalso
        simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hsvc
        rcases hsvc with rfl | rfl | rfl <;> simp [windowsService, Os.windows] at hs
      | some num =>
        rw [hs] at hcall; dsimp only at hcall
        split at hcall
        · split at hcall
          · exact perform_appends_regions hcall
          · cases hcall
        · cases hcall
  refine
    ⟨fun _ hsym _ haddr hnoCEntry =>
      windows_fn_callee_ok ctx fn core' cost' hNarReal hSvcCost hHiddenEq hsym haddr hnoCEntry
        hImpAllowed,
      ?_, (fun s hs w a m o hc => (hCallOk s hs w a m o hc).1),
      (fun s hs w a m o hc => (hCallOk s hs w a m o hc).2), ?_, ?_⟩
  · intro sym hsym addr meaning haddr hcCall world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, -⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall; cases hcCall
    · erw [windowsServiceCalls_eq_self (not_windowsService_of_cCall ctx haddr hcCall)] at hcall
      have hcMean : (program.narrow core' cost').cMeaning sym = some meaning := by
        unfold Link.ProgramCode.cMeaning; have haddr' : program.symbolAddr sym = some addr := haddr
        rw [haddr', Option.bind_some]; exact hcCall
      rw [Link.ProgramCode.calls, hcMean] at hcall; exact hcall
    · have hnone := ctx.svcNoC sym hsvc addr (svc_below_2p64 ctx hsvc haddr) haddr
      rw [hcCall] at hnone; cases hnone
  · intro sym hsym addr _ _ _ _ haddr _
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, -⟩ | ⟨hsvc, -⟩
    · exact hreal.stackRoom addr (by simpa [Link.ProgramCode.narrow] using haddr)
    · exact hcfn.stackRoom
    · exact (hImpAllowed sym hsvc).2
  · intro _ sym hsym addr haddr hcCall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, hhid⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall; simp at hcCall
    · rw [hhid]
      exact (Bool.eq_iff_iff.mp (X64.link_facts.cHidden_made _ _ _ _ (hcfn.made addr haddr))).symm
    · have hnone := ctx.svcNoC sym hsvc addr (svc_below_2p64 ctx hsvc haddr) haddr
      simp [hnone] at hcCall

private theorem windows_fn_coreCompiled {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (fn : WindowsFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hCallees :
      ∀ sym ∈ fn.fn.core.body.callees,
        ((windowsProgram run ctx.m).narrow core' cost').Realises sym) :
    WindowsCoreCompiled ((windowsProgram run ctx.m).narrow core' cost').coreCtx fn.fn.core fn.flatFn
      fn.servicedFn fn.fn.allocated (windowsProgram run ctx.m).env
      ((windowsProgram run ctx.m).placementAt fn.addr)
      ((windowsProgram run ctx.m).narrow core' cost').calls :=
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  { lowered := fn.lowered, compiled := fn.flatCompiled
    premises := fun sp aligned room noWrap =>
      { sameWidth := rfl, sameOracle := rfl
        placed :=
          ⟨fn.dataAligned sp aligned, fun _ above below =>
            Link.dataBlock_in_callStack (Link.stackBytes_le_stackNeed windowsLink _ fn.fn.allocated)
              room above
              (by
                have := fn.dataFits
                change fn.flatFn.dataBytes ≤ (windowsLink.frameOf fn.fn.allocated).dataBytes at this
                omega),
            Nat.le_trans
              (Nat.add_le_add_left
                (by
                  have := fn.dataFits
                  change
                    fn.flatFn.dataBytes ≤ (windowsLink.frameOf fn.fn.allocated).dataBytes at this
                  exact this)
                _)
              (Link.dataBlock_below (Link.stackBytes_le_stackNeed windowsLink _ fn.fn.allocated)
                room noWrap)⟩
        callees := fun sym sig member => by
          obtain ⟨decl, hdm, rfl, hgn⟩ := fn.declMem sym sig member
          have callee := hCallees decl.name (Driver.mem_callees_of_callSites member)
          have hnotSvc : decl.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd :=
            ctx.wio.noServiceDecls decl hdm
          exact
            (Link.canonical_realises (fn.callSigs decl.name sig member)
                  ((callee.typed sig (fn.callSigs decl.name sig member)).representable
                    windowsLink.width)
                  callee.appends _).flat
              fun world _ mem out called => by
              show
                windowsServiceCalls (windowsTarget.oracle (windowsProgram run ctx.m).env)
                    ((windowsProgram run ctx.m).narrow core' cost').calls decl.name world _ mem =
                  some out
              erw [windowsServiceCalls_eq_self (windowsService_none_of_not_mem hnotSvc),
                ((windowsProgram run ctx.m).narrow core' cost').calls_of_noC callee.noC]
              exact called
        externs := fun sym sig member => by
          have hcfn :=
            ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem sym sig member
          obtain ⟨meaning, isC⟩ := hcfn.entry
          obtain ⟨addr, placed, hcCall⟩ := (windowsProgram run ctx.m).cMeaning_some isC
          refine fun conv convOk vals world r words mem fits represents free' called => ?_
          obtain ⟨out, ⟨raw, ran, rfl⟩, reps⟩ :=
            hcfn.agrees meaning isC _ conv convOk vals world r words mem fits represents free'
              called
          have isC' : ((windowsProgram run ctx.m).narrow core' cost').cMeaning sym = some meaning :=
            isC
          refine ⟨_, ⟨raw, ?_, rfl⟩, reps⟩
          dsimp only [Link.flatCtx]
          have hc : ((windowsProgram run ctx.m).narrow core' cost').calls sym = meaning := by
            unfold Link.ProgramCode.calls; erw [isC']
          have hsvcEq :=
            windowsServiceCalls_eq_self
              (calls := ((windowsProgram run ctx.m).narrow core' cost').calls)
              (oracle := windowsTarget.oracle (windowsProgram run ctx.m).env)
              (not_windowsService_of_cCall ctx placed hcCall)
          erw [hsvcEq, hc]
          change
            meaning world (List.map (BitVec.ofNat windowsTarget.wordBits) words) mem = some raw
          exact ran
        syscalls := fun n sig hs => Driver.linuxAgrees_sound (hCoreRec.2 n sig hs)
        checked := hCoreRec.1
        calleesRefFree := fun sym member => (hCallees sym member).refFree } }

private theorem windows_fn_inlined {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.m).Realises sym) :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        (windowsProgram run ctx.m).core fn.src.name vals world = some r →
        fn.fn.core.meaning (windowsProgram run ctx.m).coreCtx vals world = some r := by
  let program := windowsProgram run ctx.m
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have pubMean :
    ∀ decl ∈ fn.step.imports,
      ∀ body, decl.inlineBody = some body → program.core body.name = body.meaning program.coreCtx :=
    fun decl hd body hb => by
    have hexp :=
      (ctx.compiles.compile fn.stepIdx fn.step fn.stepAt).imports decl (List.mem_append_left _ hd)
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hexp
    obtain ⟨_, ⟨s, hs, rfl⟩, hdu⟩ := hexp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hsAt : ctx.steps[j]? = some (ctx.steps.take fn.stepIdx)[j] := by
      rw [List.getElem_take]
      exact
        List.getElem?_eq_getElem
          (by
            simp only [List.length_take] at hj; omega)
    obtain ⟨_, sFacts⟩ := (ctx.compiles.compile j _ hsAt).compiles.facts
    obtain ⟨hmem, hplain'⟩ := sFacts.published decl hdu body hb
    exact ctx.stepsMean.self run.oracle _ (List.mem_of_getElem? hsAt) body hmem hplain'
  intro vals world r free called
  rw [hSrcMean] at called
  have same :=
    Inline.statement program.coreCtx (Link.callableAt fn.step fn.index)
      (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index)) fn.src vals world r
      ⟨fun g hg =>
        (Link.visible_cases (List.mem_filter.mp hg).1).elim (fun ⟨d, hi, hp⟩ => pubMean d hi g hp)
          (fun ⟨_, _, hf⟩ =>
            ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) g
              (List.mem_of_getElem? hf) (fn.concrete g (List.mem_of_getElem? hf))),
        fun g hg =>
        (Link.visible_cases (List.mem_filter.mp hg).1).elim
          (fun ⟨d, hi, hp⟩ =>
            ⟨_,
              (Driver.recheckFn_ok
                  (Driver.recheckFns_mem fn.stepFacts.facts.published g
                    (List.mem_filterMap.mpr ⟨d, hi, hp⟩))).1⟩)
          (fun ⟨_, _, hf⟩ => ⟨_, fn.checked hf⟩),
        fn.checked fn.found, fun sym member =>
        (hCallees sym
            (List.mem_append_right _ (by simpa [WindowsFn.sourceCalls] using member))).refFree⟩
      free called
  have hcore' :
    fn.fn.core =
      { fn.src with
        body :=
          Inline.inlineExp (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src.body } :=
    fn.core
  rw [← hcore'] at same
  cases hres : fn.fn.core.meaning program.coreCtx vals world with
  | none => simp_all
  | some r' =>
    cases r; cases r'; simp_all

private theorem windowsProgram_callsAppends {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (c' : Core.Env) (s' : String → Option Nat) {sym' : String} {w : World} {a : List (BitVec 64)}
    {m : Memory} {o : CallOutcome 64}
    (hc : (((windowsProgram run ctx.m).narrow c' s').calls) sym' w a m = some o) :
    w <+: o.world := by
  cases hcMean : ((windowsProgram run ctx.m).narrow c' s').cMeaning sym' with
  | none =>
    unfold Link.ProgramCode.calls at hc; rw [hcMean] at hc
    exact Link.canonicalCalls_appends hc
  | some meaning =>
    unfold Link.ProgramCode.calls at hc; rw [hcMean] at hc
    obtain ⟨addr, _, hcCall⟩ := (windowsProgram run ctx.m).cMeaning_some hcMean
    exact X64.link_facts.cCall_appends _ addr meaning hcCall w a m o hc

private theorem windows_fn_realisesCharged {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.m).Realises sym) :
    let program := windowsProgram run ctx.m
    let charges : String → Option Nat := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).or (program.symbolCost sym)
    let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
    ∀ sym ∈ fn.fn.core.body.callees,
      (program.narrow (program.core.restrict narrowing) charges).Realises sym := by
  intro program charges narrowing sym member
  have realised := hCallees sym (List.mem_append_left _ member)
  refine realised.narrow (fun vals world r called => ?_) (fun addr placed => ?_)
  · cases hn : narrowing sym <;> simp [Core.Env.restrict, hn] at called ⊢
    · exact called
    · exact (Core.FnMeaning.restrict_some called).1
  · cases hch : Driver.sizedCharge fn.known fn.fn.core sym with
    | none =>
      exact
        (show charges sym = program.symbolCost sym by simp [charges, hch]) ▸
          (realised.codeCanonical placed).mono fun _ _ _ _ _ _ called =>
            Link.canonicalCalls_mono
              (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
              called
    | some
      c =>
      obtain ⟨callee, sized, isCallee, isSized, -, within⟩ := Driver.sizedCharge_some hch
      exact
        (show charges sym = some c by simp [charges, hch]) ▸
          (realised.sized sized (by rw [(fn.knownDecl isCallee).2.2.2, isSized]) addr placed
                (fn.fn.core.allowed sym) c within).mono
            fun _ _ _ _ _ _ called =>
            Link.canonicalCalls_mono
              (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
              called

private theorem windows_fn_coreWithinBy {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.m).Realises sym)
    (inlined :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          (windowsProgram run ctx.m).core fn.src.name vals world = some r →
          fn.fn.core.meaning (windowsProgram run ctx.m).coreCtx vals world = some r)
    (hCodeLength :
      Driver.checkCodeLength windowsToolchain (Driver.fnCostModel windowsToolchain fn.fn.core)
          fn.fn.core fn.fn.allocated =
        .ok ())
    (svcNoCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        (windowsProgram run ctx.m).symbolCost sym = none)
    (svcSizedNone :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        Driver.sizedCharge fn.known fn.fn.core sym = none)
    {bound : List Core.Val → Nat} {length : Nat} {calls : Lin.CallBound}
    (lengthOk : windowsToolchain.codeLength fn.fn.allocated = .ok length)
    (found :
      ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
        ∃ callee,
          Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const)
    (callsOk :
      Lin.callBound fn.fn.allocated.code (Driver.chargedCost fn.known fn.fn.core) = some calls)
    (le :
      ∀ vals,
        Link.machineBound (Lower.tickBoundAt .w64 fn.fn.core fn.flatFn vals)
            ((Lin.tickSpan fn.fn.allocated.code).getD 0) length
            (windowsToolchain.maxInstrLen fn.fn.allocated) calls ≤
          bound vals) :
    Link.RealisesCoreAt windowsLink (hbits := rfl) (windowsProgram run ctx.m).env
      ((windowsProgram run ctx.m).placementAt fn.addr).code
      ((windowsProgram run ctx.m).placementAt fn.addr).codeBase
      (windowsLink.stackNeed ((windowsProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
      (fun vals => some (bound vals)) fn.fn.core.sig
      ((windowsProgram run ctx.m).core fn.src.name) := by
  let program := windowsProgram run ctx.m
  let charges : String → Option Nat := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).or (program.symbolCost sym)
  let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
  have realisesCharged := windows_fn_realisesCharged ctx hCallees
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span hCodeLength
  have checked' : Lin.tickSpan fn.fn.allocated.code = some span := checked
  rw [checked', Option.getD_some] at le
  exact
    windows_core_realises_within (flatFn := fn.flatFn) (calls :=
      ((program.narrow (program.core.restrict narrowing) charges).calls)) (bound := bound) rfl
      (fun _ _ _ _ _ hc => windowsProgram_callsAppends ctx _ _ hc)
      (windows_fn_coreCompiled ctx fn _ charges realisesCharged)
      (windows_fn_callees_realise ctx fn _ charges realisesCharged fun sym hsvc _ c hc => by
        have hch : charges sym = none := by
          simp only [charges, svcSizedNone sym hsvc, Option.none_or]; exact svcNoCost sym hsvc
        rw [hch] at hc; cases hc)
      checked
      (fun sym member => by
        obtain ⟨callee, isCallee, calleeBound⟩ := found sym member
        cases charge : Driver.sizedCharge fn.known fn.fn.core sym with
        | none =>
          exact
            ⟨callee.cost.const, by
              simp only [charges, charge, Option.none_or]
              exact (fn.knownDecl isCallee).2.2.1.trans calleeBound, by
              simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]⟩
        | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩)
      callsOk
      (fun vals instrs selected => by
        change X64.link.kit.select fn.fn.allocated = .ok instrs at selected
        have hlenGe := X64.link_facts.codeLength_ge fn.fn.allocated length instrs lengthOk selected
        change instrs.length ≤ length at hlenGe
        exact
          Nat.le_trans
            (Link.machineBound_mono_length _ span (windowsTarget.kit.maxInstrLen fn.fn.allocated)
              calls hlenGe)
            (le vals))
      (fun vals w r free called =>
        Core.Fn.meaning_restrict program.coreCtx fn.fn.core _
          (Core.Fn.sitesAgree program.coreCtx fn.fn.core narrowing fun _ _ isSome => by
            obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp isSome; rfl)
          (fun v member => Link.isRef_of_refFree (free v member)) (inlined vals w r free called))
      (fun vals w r called => ctx.wio.ioArgs fn.src.name vals w r called)

private theorem windows_fn_withinCanonical {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} {cost : String → Option Nat} {meaning : Core.FnMeaning}
    (hTyped : TypeSound.MeaningFits fn.src.sig meaning)
    (hCore :
      Link.RealisesCore windowsLink (hbits := rfl) (windowsProgram run ctx.m).env
        ((windowsProgram run ctx.m).placementAt fn.addr).code
        ((windowsProgram run ctx.m).placementAt fn.addr).codeBase
        (windowsLink.stackNeed ((windowsProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
        (cost fn.src.name) fn.src.sig meaning) :
    windowsTarget.RealisesWithin (windowsProgram run ctx.m).env
      ((windowsProgram run ctx.m).placementAt fn.addr).code
      ((windowsProgram run ctx.m).placementAt fn.addr).codeBase
      ((windowsProgram run ctx.m).site fn.addr fn.src.name).need
      ((windowsProgram run ctx.m).site fn.addr fn.src.name).hiddenResult (cost fn.src.name)
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls windowsLink.width (fun _ => meaning) (windowsProgram run ctx.m).sigs
            fn.src.name world args mem =
          some outcome) := by
  have kind :
    (windowsProgram run ctx.m).hiddenResult fn.src.name =
      Lower.Convention.hiddenOf .w64 fn.src.sig := by
    rw [Link.ProgramCode.hiddenResult, fn.declFacts.1]; rfl
  have canonical :=
    Link.realisesCore_canonical (L := windowsLink) (hbits := rfl) (core := fun _ => meaning)
      fn.declFacts.1 (hTyped.representable windowsLink.width) hCore
  erw [← kind] at canonical
  exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stackLe canonical

private theorem windows_fn_unsizedCore {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.m).Realises sym)
    (inlined :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          (windowsProgram run ctx.m).core fn.src.name vals world = some r →
          Core.Fn.meaning (windowsProgram run ctx.m).coreCtx fn.fn.core vals world = some r)
    (hDeclared :
      Driver.declare windowsToolchain fn.known
          ⟨fn.src, fn.fn.core, Driver.fnCostModel windowsToolchain fn.fn.core, fn.fn.allocated⟩ =
        .ok fn.own)
    (hCodeLength :
      Driver.checkCodeLength windowsToolchain (Driver.fnCostModel windowsToolchain fn.fn.core)
          fn.fn.core fn.fn.allocated =
        .ok ())
    (svcNoCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        (windowsProgram run ctx.m).symbolCost sym = none)
    (svcSizedNone :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        Driver.sizedCharge fn.known fn.fn.core sym = none) :
    Link.RealisesCore windowsLink (hbits := rfl) (windowsProgram run ctx.m).env
      ((windowsProgram run ctx.m).placementAt fn.addr).code
      ((windowsProgram run ctx.m).placementAt fn.addr).codeBase
      (windowsLink.stackNeed ((windowsProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
      ((windowsProgram run ctx.m).symbolCost fn.src.name) fn.fn.core.sig
      ((windowsProgram run ctx.m).core fn.src.name) := by
  let program := windowsProgram run ctx.m
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    have hprogEq : program.narrow program.core program.symbolCost = program := rfl
    have hcw :=
      windows_fn_callees_realise ctx fn program.core program.symbolCost
        (fun sym mem => hCallees sym (List.mem_append_left _ mem)) fun sym hsvc _ c hc => by
        rw [svcNoCost sym hsvc] at hc; cases hc
    rw [hprogEq] at hcw
    exact
      windows_core_realises (calls := program.calls) rfl
        (fun _ _ _ _ _ hc => windowsProgram_callsAppends ctx _ _ hc)
        (hprogEq ▸
          windows_fn_coreCompiled ctx fn program.core program.symbolCost fun sym mem =>
            hCallees sym (List.mem_append_left _ mem))
        hcw.toRealise inlined (fun vals w r called => ctx.wio.ioArgs fn.src.name vals w r called)
  | some
    n =>
    obtain ⟨bound, isBound, boundLe⟩ := fn.covers.bound n (fn.declFacts.2.2.1 ▸ symbolIs)
    obtain ⟨length, flatFn, calls, lengthOk, lowered, found', callsOk, le⟩ :=
      Driver.declare_bound hDeclared isBound
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
    exact
      Link.FnBuild.RealisesCoreAt.mono_cost (cost := fun _ => some bound)
        (fun _ b' isSome =>
          ⟨bound, rfl, by
            cases isSome; exact boundLe⟩)
        (windows_fn_coreWithinBy ctx hCallees inlined hCodeLength svcNoCost svcSizedNone lengthOk
          found' callsOk fun vals =>
          Nat.le_trans (Link.machineBound_mono _ _ _ _ (Lower.tickBoundAt_le _ _ _ vals)) le)

private theorem windows_fn_realises {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.m).Realises sym) :
    (windowsProgram run ctx.m).Realises fn.src.name := by
  let program := windowsProgram run ctx.m; have hFacts := Driver.compiledFn_facts fn.compiled
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]; rfl
  have inlined := windows_fn_inlined ctx hCallees
  have premises :=
    TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.fn.core) hCoreRec.1.1 hCoreRec.1.2
      (fun sym sig member =>
        (hCallees sym (List.mem_append_left _ (Driver.mem_callees_of_callSites member))).typed sig
          (fn.callSigs sym sig member))
      (fun sym member => (hCallees sym (List.mem_append_left _ member)).refFree)
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) :=
    (sameSig ▸ TypeSound.fn_fits premises).mono inlined
  have appends : ∀ args world r, program.core fn.src.name args world = some r → world <+: r.world :=
    fun _ _ _ called =>
    Core.Fn.meaning_world (f := fn.src)
      (fun sym member =>
        (hCallees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
      (by
        rw [hSrcMean] at called; exact called)
  have svcNoCost :
    ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd, program.symbolCost sym = none := by
    intro sym hsvc
    cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
    | none => simp [program, windowsProgram, hf]
    | some d =>
      have hdn : d.name = sym := by simpa using List.find?_some hf
      exact
        absurd hdn (fun hn => ctx.wio.noServiceDecls d (List.mem_of_find?_eq_some hf) (hn ▸ hsvc))
  have svcSizedNone :
    ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      Driver.sizedCharge fn.known fn.fn.core sym = none := by
    intro sym hsvc
    cases hfk : Core.Decl.find? fn.known sym with
    | none => simp [Driver.sizedCharge, hfk]
    | some
      d =>
      have hdm :=
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (fn.known_mem (List.mem_of_find?_eq_some hfk))
      have hdn : d.name = sym := by simpa using List.find?_some hfk
      exact absurd hdn (fun hn => ctx.wio.noServiceDecls d hdm (hn ▸ hsvc))
  have hDeclared :
    Driver.declare windowsToolchain fn.known
        ⟨fn.src, fn.fn.core, Driver.fnCostModel windowsToolchain fn.fn.core, fn.fn.allocated⟩ =
      .ok fn.own := by
    have declared := fn.declared
    rw [show fn.fn = ⟨fn.fn.published, fn.fn.core, fn.fn.model, fn.fn.allocated⟩ from rfl,
      hFacts.published, hFacts.model] at declared
    exact declared
  have hCodeLength :
    Driver.checkCodeLength windowsToolchain (Driver.fnCostModel windowsToolchain fn.fn.core)
        fn.fn.core fn.fn.allocated =
      .ok () :=
    hFacts.model ▸ hFacts.codeLength
  have noC :
    ∀ addr,
      program.symbolAddr fn.src.name = some addr → windowsTarget.cCall program.env addr = none :=
    fun addr haddr => by
    obtain rfl : addr = fn.addr := Option.some.inj (haddr.symm.trans fn.placed)
    obtain ⟨_, _, _, _, _, _, _, hpiece⟩ := fn.flatCompiled.emitted
    exact ctx.noCUser fn.src.name fn.inDecls fn.addr (ctx.m.userCode_lt_2p64 hpiece) haddr
  refine
    ⟨fun addr found => ?_, noC, fun addr found => ?_, fun sig found => by
      rw [Option.some.inj (found.symm.trans fn.declFacts.1)]; exact typed, appends,
      fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inlined passed world r free called),
      fun b isSized addr found allowed n le => ?_⟩
  · obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    have core :=
      windows_fn_unsizedCore ctx hCallees inlined hDeclared hCodeLength svcNoCost svcSizedNone
    refine
      Link.RealisesWithin.mono (site := program.site fn.addr fn.src.name) ?_
        (windows_fn_withinCanonical ctx typed (sameSig ▸ core))
    intro _ _ _ _ _ _ called
    unfold Link.ProgramCode.canonical at called; erw [program.calls_of_noC noC] at called;
    exact called
  · have hsb :=
      Link.stackBytes_le_stackNeed windowsLink (program.placementAt fn.addr) fn.fn.allocated
    have hret : windowsLink.retBytes = 8 := rfl
    have hframe8 : 8 ≤ (windowsTarget.frameOf fn.fn.allocated).stackBytes := by
      simp [windowsTarget, X64.target, Backend.Frame.stackBytes]
    change
      (windowsTarget.frameOf fn.fn.allocated).stackBytes ≤
        windowsLink.stackNeed ((windowsProgram run ctx.m).placementAt fn.addr)
          fn.fn.allocated at hsb
    have := fn.stackLe; omega
  · obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    obtain ⟨own, isOwn, ownLe⟩ := fn.covers.sized b (fn.declFacts.2.2.2.symm.trans isSized)
    obtain ⟨length, flatFn, calls, lengthOk, lowered, found', callsOk, leBound⟩ :=
      Driver.declare_sized hDeclared isOwn
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
    have core :=
      windows_fn_coreWithinBy ctx hCallees inlined hCodeLength svcNoCost svcSizedNone lengthOk
        found' callsOk leBound
    rw [sameSig] at core
    have source :
      Link.RealisesCore windowsLink (hbits := rfl) program.env (program.placementAt fn.addr).code
        (program.placementAt fn.addr).codeBase
        (windowsLink.stackNeed (program.placementAt fn.addr) fn.fn.allocated) (some n) fn.src.sig
        ((program.core fn.src.name).restrict allowed) :=
      Link.RealisesCoreAt.narrow
        (fun vals world r free called => by
          obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some called
          refine ⟨full, fun _ isN => ⟨_, rfl, ?_⟩⟩
          cases isN; obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
          obtain ⟨_, isM, mLe⟩ := le bounds member
          exact
            Nat.le_trans (ownLe _) (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe))
        core
    exact
      windows_fn_withinCanonical ctx (cost := fun _ => some n)
        (typed.mono fun _ _ _ _ called => (Core.FnMeaning.restrict_some called).1) source

private theorem windows_steps_realise {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (index : Nat) (srcFn : Core.Fn),
          step.module.fns[index]? = some srcFn →
            srcFn.params.isEmpty = true → (windowsProgram run ctx.m).Realises srcFn.name := by
  intro stepIdx
  induction stepIdx using Nat.strongRecOn with
  | ind stepIdx ihStep =>
    intro step hstepAt
    have hafter := ctx.compiles.compile stepIdx step hstepAt
    obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
    intro index
    induction index using Nat.strongRecOn with
    | ind index ihFn =>
      intro srcFn hsrcAt hplain
      have concrete := Link.StepFacts.concrete stepFacts (List.mem_of_getElem? hsrcAt) hplain
      obtain ⟨fn, hFnSrc, hCalls⟩ := windows_fn_at ctx hstepAt stepFacts concrete hsrcAt
      rw [← hFnSrc]
      refine windows_fn_realises ctx fun sym hsym => ?_
      rcases hCalls sym hsym with hEarly | ⟨decl, hdKnown, hdName, hdGen⟩
      · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        have hkLt : k < index := by
          simp only [List.length_take] at hk; omega
        have hkFns : k < step.module.fns.length := by
          simp only [List.length_take] at hk; omega
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem hkFns]; congr 1; simpa [List.getElem_take] using hgk
        exact ihFn k hkLt g hsrcK (concrete g (List.mem_of_getElem? hsrcK))
      · obtain ⟨u, ⟨s, hsTake, rfl⟩, hdu⟩ := by
          have := hafter.imports decl hdKnown
          simpa only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] using this
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsTake
        have hsAt : ctx.steps[j]? = some (ctx.steps.take stepIdx)[j] := by
          rw [List.getElem_take]
          exact
            List.getElem?_eq_getElem
              (by
                simp only [List.length_take] at hj; omega)
        obtain ⟨_, sFacts⟩ := (ctx.compiles.compile j _ hsAt).compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hdGen
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h
          exact h.symm
        rw [← hdName, ← hfName]
        exact
          ihStep j
            (by
              simp only [List.length_take] at hj; omega)
            _ hsAt posDecl f hfAt hfPlain

/-- Facts extracted from a successful `Link.linkUnits` on `windowsToolchain`. -/
private structure WindowsLinked (units : List CompiledUnit) (entry : Link.ProgramEntry)
    (built : Link.Build) where
  init : Core.Decl
  step : Core.Decl
  stub : Obj.Object
  initFound : Core.Decl.find? (CompiledUnit.exports units) entry.init = some init
  stepFound : Core.Decl.find? (CompiledUnit.exports units) entry.step = some step
  initSig : init.sig = entry.reactorSig
  stepSig : step.sig = entry.reactorSig
  initPlain : init.generic = none
  stepPlain : step.generic = none
  stubOk : windowsToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ = .ok stub
  objects : built.objects = units.map (·.object) ++ [stub]
  linked :
    (ObjectFormat.pe runtimePrelude).link built.objects
        { entry := "_start", cSymbols := built.cSymbols } =
      .ok built.image
  executable : built.executable = (ObjectFormat.pe runtimePrelude).writeExecutable built.image
  codeStack : built.codeStack = reactorStack (entry.root.size .w64) + 8 + max init.stack step.stack
  stackBound : ∀ bound, built.stackBound = some bound → bound = built.codeStack
  stepBound :
    ∀ bound,
      built.stepBound = some bound →
        init.bounded = true ∧
          step.bounded = true ∧
          init.cost.terms = [] ∧
          step.cost.terms = [] ∧
          bound =
            Driver.powerOfTwoAbove
              (max ((reactorSteps (entry.root.size .w64)).1 + 1 + init.cost.const)
                ((reactorSteps (entry.root.size .w64)).2 + step.cost.const))

/-- Unpack `Link.linkUnits windowsToolchain units entry cSymbols = .ok built`. -/
private theorem linkUnits_windows {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Link.Build}
    (links : Link.linkUnits windowsToolchain units entry cSymbols = .ok built) :
    Nonempty (WindowsLinked units entry built) := by
  unfold Link.linkUnits at links
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw] at links
  split at links; · cases links
  split at links; · cases links
  cases hInitFind : Core.Decl.find? (CompiledUnit.exports units) entry.init with
  | none => simp [hInitFind] at links
  | some init =>
    cases hStepFind : Core.Decl.find? (CompiledUnit.exports units) entry.step with
    | none =>
      simp [hInitFind] at links; split at links <;> simp [hStepFind] at links
    | some step =>
      simp only [hInitFind] at links
      by_cases hInitOk : init.sig = entry.reactorSig ∧ init.generic = none
      · simp only [ite_eq_left hInitOk, hStepFind] at links
        by_cases hStepOk : step.sig = entry.reactorSig ∧ step.generic = none
        · simp only [ite_eq_left hStepOk,
            show windowsToolchain.os.serviceCalls.isNone = false from rfl, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, show windowsToolchain.width = .w64 from rfl] at links
          cases hStub :
            windowsToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ with
          | error _ => simp [hStub] at links
          | ok
            stub =>
            simp only [hStub, show windowsToolchain.objectFormat = .pe runtimePrelude from rfl,
              show windowsToolchain.entrySymbol = "_start" from rfl] at links
            cases hImg :
              (ObjectFormat.pe runtimePrelude).link (units.map (·.object) ++ [stub])
                { entry := "_start", cSymbols := cSymbols } with
            | error _ => simp [hImg] at links
            | ok img =>
              simp only [hImg] at links; split at links
              · simp only [Except.ok.injEq] at links; subst links
                refine
                  ⟨⟨init, step, stub, hInitFind, hStepFind, hInitOk.1, hStepOk.1, hInitOk.2,
                      hStepOk.2, hStub, rfl, hImg, rfl, rfl,
                      (fun bound hb => by
                        dsimp only at hb; split at hb <;> cases hb; rfl),
                      (fun bound hb => by
                        dsimp only at hb; split at hb
                        · rename_i hBC; cases hb
                          have hb1 := (Bool.and_eq_true _ _).mp hBC
                          have hb2 := (Bool.and_eq_true _ _).mp hb1.1
                          have hb3 := (Bool.and_eq_true _ _).mp hb1.2
                          exact
                            ⟨hb2.1, hb2.2, List.isEmpty_iff.mp hb3.1, List.isEmpty_iff.mp hb3.2,
                              rfl⟩
                        · cases hb)⟩⟩
              · cases links
        · simp only [ite_eq_right hStepOk] at links; cases links
      · simp only [ite_eq_right hInitOk] at links; cases links

private theorem windows_stub_placed {run : Link.HeadlineRun} {objects opts image}
    (m : PeLoadedLink objects opts image run.config run.loaded) {stub : Obj.Object}
    (hstub : windowsToolchain.entryStub run.stub = .ok stub) {pos : Nat}
    (hStubAt : objects[pos]? = some stub) (hEntOpt : opts.entry = "_start") :
    ∃ asm stubBytes,
      X64.assemble (.aluRI .sub .rsp 8 :: X64.reactorInstrs run.stub) = .ok asm ∧
        windowsTarget.codeAlign ∣ run.loaded.entry ∧
        patchedBytes ((windowsProgram run m).placementAt run.loaded.entry) asm = some stubBytes ∧
        ⟨run.loaded.entry, stubBytes⟩ ∈ m.userCode ∧
        Backend.SelTarget.codeAddr ((windowsProgram run m).placementAt run.loaded.entry) asm 0 =
          BitVec.ofNat 64 run.loaded.entry := by
  change windowsReactorObject run.stub = .ok stub at hstub
  unfold windowsReactorObject at hstub
  generalize (.aluRI .sub .rsp 8 :: X64.reactorInstrs run.stub) = stubInstrs at hstub ⊢
  have hUnfold :
    ∃ asm,
      X64.assemble stubInstrs = .ok asm ∧
        Backend.placeObject textLayout [("_start", asm)] [run.entry.init, run.entry.step] =
          .ok stub := by
    split at hstub
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at hstub
    · cases hasm : X64.assemble stubInstrs with
      | error _ => simp [Bind.bind, Except.bind, hasm] at hstub
      | ok asm =>
        simp only [Bind.bind, Except.bind, hasm] at hstub; exact ⟨asm, rfl, hstub⟩
  obtain ⟨asm, hasm, hPlace⟩ := hUnfold
  obtain ⟨_, hStartName, hStartAsm, hStartPlaced⟩ :=
    Link.placeObject_fn_of X64.link_facts
      (show
        Backend.placeObject X64.link.textLayout [("_start", asm)] [run.entry.init, run.entry.step] =
          .ok stub
        from hPlace)
      (fun _ hi => by
        simp only [List.mem_singleton] at hi; rw [hi]; exact ⟨stubInstrs, hasm⟩)
      (List.mem_singleton_self _)
  obtain ⟨startAddr, stubBytes, hStartSym, hStartAlign, _, _, hStartPatched, hStartPiece⟩ :=
    m.fn_placed_user hStubAt hStartPlaced fun r hr => by
      have ⟨pc32, fits⟩ := X64.assemble_relocs hasm r (hStartAsm ▸ hr)
      rw [hStartAsm, pc32]; exact ⟨by decide, fits⟩
  obtain rfl : startAddr = run.loaded.entry :=
    Option.some.inj ((hStartName ▸ hStartSym).symm.trans (hEntOpt ▸ m.entry_symbolAddr))
  exact
    ⟨asm, stubBytes, hasm, hStartAlign, by
      rw [X64.patchedBytes_eq ((windowsProgram run m).placementAt run.loaded.entry) hasm, ←
        hStartAsm]
      exact hStartPatched ((windowsProgram run m).placementAt run.loaded.entry) rfl rfl,
      hStartPiece, by
      simp only [Backend.SelTarget.codeAddr, X64.link_facts.offset_zero stubInstrs asm hasm]; rfl⟩

private theorem export_step_fn {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hunitsEq : units = steps.map (·.unit)) (hcompiles : Link.Steps windowsToolchain units steps)
    {decl : Core.Decl} (hdecl : decl ∈ CompiledUnit.exports units) (hgen : decl.generic = none) :
    ∃ (stepIdx : Nat) (step : Link.CompileStep) (parts : Driver.UnitParts windowsToolchain) (posDecl
      : Nat) (srcFn : Core.Fn),
      steps[stepIdx]? = some step ∧
        Link.StepFacts windowsToolchain step parts ∧
        decl ∈ step.unit.interface.exports ∧
        step.unit.interface.exports[posDecl]? = some decl ∧
        step.module.fns[posDecl]? = some srcFn ∧
        srcFn.params.isEmpty = true ∧ srcFn.name = decl.name := by
  rw [hunitsEq] at hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨_, ⟨_, hstepMem, rfl⟩, hdu⟩ := hdecl
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter : steps[stepIdx].After windowsToolchain ((steps.take stepIdx).map (·.unit)) := by
    simpa only [← hunitsEq] using hcompiles.compile stepIdx _ hstepAt
  obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  have hnameEq : srcFn.name = decl.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h
    exact h.symm
  exact
    ⟨stepIdx, steps[stepIdx], parts, posDecl, srcFn, hstepAt, stepFacts, hdu, hdeclAt, hsrcAt,
      hsrcPlain, hnameEq⟩

private theorem steps_plain_userSym {run : Link.HeadlineRun} {objects opts image}
    (m : PeLoadedLink objects opts image run.config run.loaded) {steps : List Link.CompileStep}
    (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps windowsToolchain run.units steps)
    (hObjAt :
      ∀ {stepIdx : Nat} {step : Link.CompileStep},
        steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object) :
    ∀ u ∈ run.units,
      ∀ (decl : Core.Decl),
        decl ∈ u.interface.exports →
          decl.generic = none →
          ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 32 ≤ addr :=
  fun u hu decl hdu hgen => by
  have hdecl : decl ∈ CompiledUnit.exports run.units := List.mem_flatMap.mpr ⟨u, hu, hdu⟩
  obtain ⟨_, _, _, posDecl, src, hstepAt, stepFacts, _, _, hsrcAt, hsrcPlain, hnameEq⟩ :=
    export_step_fn hunitsEq hcompiles hdecl hgen
  obtain ⟨fn, _, _, hcomp, _, _, _⟩ := stepFacts.declared posDecl src hsrcAt hsrcPlain
  have halloc := (Driver.compiledFn_facts hcomp).allocated
  obtain ⟨instrs, asm, _, hAsm, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn X64.link_facts stepFacts.facts.emitted (List.mem_of_find?_eq_some halloc)
  obtain ⟨_, hposObj⟩ := hObjAt hstepAt
  obtain ⟨addr, _, hsymAddr, _, habove, -⟩ :=
    m.fn_placed_user (stepFacts.object ▸ hposObj) hpfnPlaced
      (hpfnAsm ▸ X64.link_facts.relocs instrs asm hAsm)
  rw [show pfn.name = decl.name by
      rw [hpfnName, (by simpa using List.find?_some halloc : fn.allocated.name = src.name),
        hnameEq]] at hsymAddr
  exact ⟨addr, hsymAddr, habove⟩

private theorem windows_entryCode {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (hStepRealise :
      ∀ (stepIdx : Nat) (step : Link.CompileStep),
        ctx.steps[stepIdx]? = some step →
          ∀ (pos : Nat) (fn : Core.Fn),
            step.module.fns[pos]? = some fn →
              fn.params.isEmpty = true → (windowsProgram run ctx.m).Realises fn.name)
    {decl : Core.Decl} (stubSteps : Nat)
    (hfind : Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl)
    (hsig : decl.sig = run.entry.reactorSig) (hgen : decl.generic = none)
    (hBndStack :
      ∀ bound,
        run.built.stackBound = some bound →
          windowsLink.stubStack run.rootBytes + (decl.stack + winStackPad run.built) ≤ bound)
    (hBndStep :
      ∀ bound,
        run.built.stepBound = some bound →
          decl.bounded = true ∧ decl.cost.terms = [] ∧ stubSteps + decl.cost.const ≤ bound)
    (hFitsStack :
      windowsLink.stubStack run.rootBytes + (decl.stack + winStackPad run.built) ≤
        run.config.stackSize) :
    ∃ callee : Link.Callee,
      callee.sym = decl.name ∧
        Link.EntryCode windowsLink run ((windowsProgram run ctx.m).placementAt run.loaded.entry)
          stubSteps callee := by
  have hdeclMem := List.mem_of_find?_eq_some hfind
  have hnotSvc := ctx.wio.noServiceDecls decl hdeclMem
  obtain ⟨u, hu, hdu⟩ := List.mem_flatMap.mp hdeclMem
  obtain ⟨addr, haddr, _⟩ := ctx.userSym u hu decl hdu hgen
  obtain ⟨stepIdx, step, _, posDecl, srcFn, hstepAt, _, _, _, hsrcAt, hsrcPlain, hnameEq⟩ :=
    export_step_fn ctx.compiles.units ctx.compiles hdeclMem hgen
  have hRealSym : (windowsProgram run ctx.m).Realises decl.name :=
    hnameEq ▸ hStepRealise stepIdx step hstepAt posDecl srcFn hsrcAt hsrcPlain
  have hDecls :
    (windowsProgram run ctx.m).sigs decl.name = some decl.sig ∧
      (windowsProgram run ctx.m).symbolStack decl.name = decl.stack + winStackPad run.built ∧
      (windowsProgram run ctx.m).symbolCost decl.name = decl.bound ∧
      (windowsProgram run ctx.m).symbolSized decl.name = decl.sizeCost := by
    simp [windowsProgram, decl_find?_of_nodup ctx.nodup hdeclMem, hnotSvc]
  let callee : Link.Callee :=
    { sym := decl.name, addr, need := decl.stack + winStackPad run.built, cost := decl.bound,
      meaning := run.meaning run.oracle decl.name }
  have hSigOf : (windowsProgram run ctx.m).sigs decl.name = some run.entry.reactorSig :=
    hDecls.1.trans (congrArg some hsig)
  have hCanon :=
    Link.canonical_realisesCore (L := windowsLink) (hbits := rfl) (site :=
      (windowsProgram run ctx.m).site addr decl.name) (cost := callee.cost) hSigOf
      ((hRealSym.typed run.entry.reactorSig hSigOf).representable windowsLink.width)
      (by
        change (windowsProgram run ctx.m).hiddenResult decl.name = _
        rw [Link.ProgramCode.hiddenResult, hSigOf, Option.any_some])
      hRealSym.appends
      (by
        have hCodeAt := hRealSym.code addr haddr
        unfold Link.ProgramCode.canonical at hCodeAt
        rwa [(windowsProgram run ctx.m).calls_of_noC hRealSym.noC, hDecls.2.2.1] at hCodeAt)
  rw [show
      ((windowsProgram run ctx.m).site addr decl.name).code =
        ((windowsProgram run ctx.m).placementAt run.loaded.entry).code
      from rfl,
    show ((windowsProgram run ctx.m).site addr decl.name).need = callee.need from
      hDecls.2.1] at hCanon
  refine
    ⟨callee, rfl, rfl, haddr, rfl, hCanon, by
      change windowsLink.retBytes ≤ decl.stack + winStackPad run.built
      rw [← hDecls.2.1]; exact hRealSym.stackRoom addr haddr, hFitsStack, hBndStack, fun bound hb =>
      ?_, hRealSym.noC addr haddr⟩
  obtain ⟨hBnd, hTerms, hLe⟩ := hBndStep bound hb
  exact ⟨decl.cost.const, by simp [callee, Core.Decl.bound, hBnd, List.isEmpty_iff.mpr hTerms], hLe⟩

private theorem windows_ccall : Link.Pending.CCall.Statement windowsLink :=
  Link.Pending.CCall.of_table (fun env addr => X64.cEntryAt env.1 addr) (fun _ _ _ _ made => made)
    (fun _ _ => rfl)

private theorem windows_cCall_none_of {oracle : Oracle} {loaded : Loader.Loaded}
    {entries : List CEntry} {addr : Nat} (hbelow : addr < 2 ^ 64)
    (habsent : ∀ entry ∈ entries, entry.addr ≠ addr) :
    windowsTarget.cCall (X64.withC (X64.machEnv oracle loaded) entries, loaded) addr = none := by
  show (X64.cEntryAt (X64.withC (X64.machEnv oracle loaded) entries) addr).map _ = none
  simp only [X64.cEntryAt, X64.withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbelow]
  rw [List.find?_eq_none.mpr fun entry hmem heq => habsent entry hmem (by simpa using heq)]
  rfl

/-- Build `WindowsCProgCtx run` from a C-call table `calls` and `Link.cEntries`. -/
private noncomputable def windows_progCtx_of_table {run : Link.HeadlineRun}
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    {calls : List (String × Core.Sig)}
    (sites : ∀ steps, Link.Steps windowsToolchain run.units steps →
      Link.CallSites windowsToolchain steps calls)
    (table : Link.cEntries (run.built.cAddress windowsToolchain run.config) calls = .ok run.entries)
    (hImpNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry)
    (m : PeLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
      run.built.image run.config run.loaded)
    {steps : List Link.CompileStep} (hcompiles : Link.Steps windowsToolchain run.units steps)
    (hmeanOfNodup : (Link.declaredSymbols run.units).Nodup → Link.StepsMean .w64 run.meaning steps)
    (hLinks : Link.linkUnits windowsToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
      .ok run.built)
    (hDeclEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object) :
    WindowsCProgCtx run :=
  let facts := Link.cEntries_facts table
  let hImported : ∀ site ∈ calls, ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports :=
    fun site member => by
    obtain ⟨step, stepMember, parts, partsOk, fn, fnMember, siteMember⟩ :=
      ((sites steps hcompiles) site).mp member
    obtain ⟨index, found⟩ := List.getElem?_of_mem stepMember
    obtain ⟨parts', stepFacts⟩ := (hcompiles.compile index step found).compiles.facts
    obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans partsOk)
    exact ⟨step.unit, List.mem_append_right _ (by rw [hcompiles.units]; exact List.mem_map_of_mem stepMember),
      Driver.cImports_externs stepFacts.cImports fnMember (List.mem_map_of_mem (f := Prod.fst) siteMember)⟩
  let hSymAddrEq : ∀ s, run.built.cAddress windowsToolchain run.config s = m.link.symbolAddr s :=
    fun s => m.symbolAddr_eq_cAddress rfl rfl rfl s
  { objects := run.built.objects, opts := { entry := "_start", cSymbols := run.built.cSymbols },
    image := run.built.image, m, steps, compiles := hcompiles, stepsMean := hmeanOfNodup nodup,
    nodup, objAt := hObjAt, userSym := steps_plain_userSym m hcompiles.units hcompiles hObjAt,
    genMeta := fun d hd hgen => by
      rw [hcompiles.units] at hd
      simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hd
      obtain ⟨_, ⟨_, hsMem, rfl⟩, hdu⟩ := hd; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsMem
      exact (compileStep_generic_meta (hcompiles.compile j steps[j] (List.getElem?_eq_getElem hj)).compiles).1
        d hdu hgen,
    noCUser := fun sym hdecl addr hbelow haddr =>
      windows_cCall_none_of hbelow fun entry hmem heq => by
        obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
        obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
        exact Link.Build.cAddress_apart hLinks run.config sym (hDeclEq ▸ hdecl) unit unitMem site.1
          isImport addr (hSymAddrEq sym ▸ haddr) (heq ▸ siteAddr),
    svcNoC := fun sym hsvc addr hbelow haddr =>
      windows_cCall_none_of hbelow fun entry hmem heq => by
        obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
        obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
        exact Link.Build.cAddress_osApart hLinks run.config sym hsvc unit unitMem site.1 isImport
          addr (hSymAddrEq sym ▸ haddr) (heq ▸ siteAddr),
    impNoC := fun imp himp =>
      windows_cCall_none_of (by
        obtain ⟨_, hbounds, _⟩ := m.imports_bounds
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
        have := (hbounds i (by omega) hi).2.2.2; omega) (hImpNoC imp himp),
    notDeclOfCImp := fun step hstepMem sym hImp => by
      have hc := (Link.Steps.cDefined hcompiles hLinks step hstepMem sym hImp).1
      rwa [hDeclEq] at hc,
    extCFn := fun {stepIdx step} hstepAt {parts} hpartsOk fn hfnMem sym sig hsite => by
      obtain ⟨entry, entryMem, addrIs, below, ofSig⟩ := facts.site (sym, sig)
        (((sites steps hcompiles) (sym, sig)).mpr
          ⟨step, List.mem_of_getElem? hstepAt, parts, hpartsOk, fn, hfnMem, hsite⟩)
      have hEntryAt : X64.cEntryAt (X64.withC (X64.machEnv run.oracle run.loaded) run.entries)
          entry.addr = some entry := by
        have hlt : entry.addr < 2 ^ 64 := by simpa [Core.Width.bits] using below
        simp only [X64.cEntryAt, X64.withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        cases hfind : run.entries.find? (·.addr == entry.addr) with
        | none => exact absurd (List.find?_eq_none.mp hfind entry entryMem) (by simp)
        | some other =>
          rw [facts.unique entry entryMem other (List.mem_of_find?_eq_some hfind)
            (by simpa using List.find?_some hfind)]
      have hSymE : (windowsProgram run m).symbolAddr sym = some entry.addr := by
        change m.link.symbolAddr sym = some entry.addr; exact hSymAddrEq sym ▸ addrIs
      refine Link.ProgramCode.CFn.of_claim windows_ccall (windowsProgram run m)
        (fun addr haddr => by cases Option.some.inj (haddr.symm.trans hSymE); exact ⟨entry, hEntryAt, ofSig⟩)
        ⟨cCallMeaning run.oracle entry, by
          simp only [Link.ProgramCode.cMeaning, hSymE, Option.bind_some]
          change Option.map (cCallMeaning (X64.withC (X64.machEnv run.oracle run.loaded) run.entries).oracle)
            (X64.cEntryAt (X64.withC (X64.machEnv run.oracle run.loaded) run.entries) entry.addr) = _
          rw [hEntryAt]; exact congrArg some (congrArg (fun o => cCallMeaning o entry)
            (X64.link_facts.loadEnv_oracle run.oracle run.loaded))⟩
        (by
          obtain ⟨parts', stepFacts⟩ := (hcompiles.compile stepIdx step hstepAt).compiles.facts
          obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
          have hc := Driver.cImports_externs stepFacts.cImports hfnMem (List.mem_map.mpr ⟨(sym, sig), hsite, rfl⟩)
          have hnotDecl : sym ∉ Link.declaredSymbols run.units :=
            hDeclEq ▸ (Link.Steps.cDefined hcompiles hLinks step (List.mem_of_getElem? hstepAt) sym hc).1
          have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) sym = none := by
            unfold Core.Decl.find?; rw [List.find?_eq_none]
            intro d hd heq; exact hnotDecl (List.mem_map.mpr ⟨d, hd, by simpa using heq⟩)
          change windowsLink.retBytes ≤ (windowsProgram run m).symbolStack sym
          simp only [windowsProgram, hfindNone, Option.map_none, Option.getD_none]; split <;> decide),
    wio }

/-- Build `Link.ReactorCode windowsLink run` for programs that call C functions, using `CallSites`,
`Link.cEntries`, `Build.cAddress_apart`, and `Build.cAddress_osApart`. -/
public theorem windows_reactorCode_of_table {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    {calls : List (String × Core.Sig)}
    (sites : ∀ steps, Link.Steps windowsToolchain run.units steps →
      Link.CallSites windowsToolchain steps calls)
    (table : Link.cEntries (run.built.cAddress windowsToolchain run.config) calls = .ok run.entries)
    (hImpNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry) :
    Nonempty (Link.ReactorCode windowsLink run) := by
  have hLinks := assumptions.links; obtain ⟨wl⟩ := linkUnits_windows hLinks
  have m' := Classical.choice (peLoadedLink_of (wl.objects ▸ wl.linked) (wl.executable ▸ assumptions.loads))
  let m : PeLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
      run.built.image run.config run.loaded := wl.objects ▸ m'
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps assumptions.compiles
  have hExportsEq : CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
    simp only [CompiledUnit.exports, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr fun c hc => assumptions.cDeclare c hc, List.nil_append]
  have hDeclEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units := by
    simp only [Link.declaredSymbols, hExportsEq]
  let ctx := windows_progCtx_of_table wio sites table hImpNoC m hcompiles hmeanOfNodup hLinks hDeclEq
    (hDeclEq ▸ (Link.linkUnits_symbols hLinks).1) fun {stepIdx _} hstepAt =>
    ⟨run.cUnits.length + stepIdx, by
      have hlt : stepIdx < run.units.length := by
        rw [hcompiles.units, List.length_map]; exact (List.getElem?_eq_some_iff.mp hstepAt).1
      rw [wl.objects, List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_append_right (by simp)]
      simp only [Nat.add_sub_cancel_left, hcompiles.units, List.getElem?_map, hstepAt]; rfl⟩
  obtain ⟨asm, stubBytes, hasm, hAlignedStart, hPatchedStart, hPieceStart, hStartAt⟩ :=
    windows_stub_placed ctx.m wl.stubOk (show ctx.objects[run.cUnits.length + run.units.length]? = some wl.stub by
      change run.built.objects[run.cUnits.length + run.units.length]? = _
      rw [wl.objects, List.getElem?_append_right (by simp)]; simp) rfl
  have hStepRealise := windows_steps_realise ctx
  have hStackPadFits : ∀ s ≤ max wl.init.stack wl.step.stack,
      windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ run.config.stackSize := by
    intro s hs; have hcs := wl.codeStack
    have hss : windowsLink.stubStack run.rootBytes = reactorStack (run.entry.root.size .w64) + 8 := rfl
    cases hsb : run.built.stackBound with
    | none => have hpad : winStackPad run.built = 120 := by simp [winStackPad, hsb]
              have hh := ctx.wio.stackHeadroom hsb; omega
    | some b => have hpad : winStackPad run.built = 0 := by simp [winStackPad, hsb]
                have hcs' : run.built.codeStack ≤ run.config.stackSize := by simpa using assumptions.stackFits
                omega
  have hStackPadBnd : ∀ s ≤ max wl.init.stack wl.step.stack, ∀ bound,
      run.built.stackBound = some bound → windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ bound := by
    intro s hs bound hb; have hpad : winStackPad run.built = 0 := by simp [winStackPad, hb]
    have hcs := wl.stackBound bound hb; have hcs2 := wl.codeStack
    have hss : windowsLink.stubStack run.rootBytes = reactorStack (run.entry.root.size .w64) + 8 := rfl; omega
  have hInitName : wl.init.name = run.entry.init := by simpa using List.find?_some wl.initFound
  have hStepName : wl.step.name = run.entry.step := by simpa using List.find?_some wl.stepFound
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ := windows_entryCode ctx hStepRealise
    (windowsLink.stubSteps run.rootBytes).1 (hInitName ▸ (hExportsEq ▸ wl.initFound)) wl.initSig
    wl.initPlain (hStackPadBnd wl.init.stack (Nat.le_max_left _ _))
    (fun bound hb => by obtain ⟨bi, _, ti, _, beq⟩ := wl.stepBound bound hb
                        exact ⟨bi, ti, by rw [beq]; change (reactorSteps run.rootBytes).1 + 1 + wl.init.cost.const ≤ _
                                          exact Nat.le_trans (Nat.le_max_left _ _) (Link.le_powerOfTwoAbove _)⟩)
    (hStackPadFits wl.init.stack (Nat.le_max_left _ _))
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ := windows_entryCode ctx hStepRealise
    (windowsLink.stubSteps run.rootBytes).2 (hStepName ▸ (hExportsEq ▸ wl.stepFound)) wl.stepSig
    wl.stepPlain (hStackPadBnd wl.step.stack (Nat.le_max_right _ _))
    (fun bound hb => by obtain ⟨_, bs, _, ts, beq⟩ := wl.stepBound bound hb
                        exact ⟨bs, ts, by rw [beq]; change (reactorSteps run.rootBytes).2 + wl.step.cost.const ≤ _
                                          exact Nat.le_trans (Nat.le_max_right _ _) (Link.le_powerOfTwoAbove _)⟩)
      (hStackPadFits wl.step.stack (Nat.le_max_right _ _))
  have hcodeIn :
    windowsLink.CodeIn (run.env windowsLink) (windowsLink.mem (windowsLink.start run.loaded))
      ctx.m.userCode := by
    have henv :
      run.env windowsLink = (X64.withC (X64.machEnv run.oracle run.loaded) run.entries, run.loaded) :=
      rfl
    change windowsLink.CodeIn (run.env windowsLink) run.loaded.memory ctx.m.userCode
    rw [henv]
    exact ctx.m.userCode_in (X64.link_facts.loadEnv_executable run.oracle run.loaded)
  have hasm' : windowsLink.assemble (windowsLink.reactorInstrs run.stub) = .ok asm := by
    simpa [windowsLink, windowsTarget, X64.target] using hasm
  exact
    ⟨Link.ReactorCode.mk ((windowsProgram run ctx.m).placementAt run.loaded.entry) asm stubBytes
        initCallee stepCallee hasm' (Nat.mod_eq_zero_of_dvd hAlignedStart)
        (by
          change patchedBytes _ _ = _; exact hPatchedStart)
        hPieceStart hStartAt hcodeIn (hInitCalSym.trans hInitName) (hStepCalSym.trans hStepName)
        hInitCode hStepCode⟩

/-- Build `Link.ReactorCode windowsLink run` from `HeadlineRun.Assumptions X64.windows run` and
`WindowsIO` when there are no C units, C symbols, or C entries. -/
public theorem windows_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (hNoCUnits : run.cUnits = []) (hNoCSyms : run.cSymbols = []) (hNoEntries : run.entries = []) :
    Nonempty (Link.ReactorCode windowsLink run) :=
  windows_reactorCode_of_table assumptions wio (calls := [])
    (fun steps hcompiles site =>
      ⟨(fun h => by cases h), fun ⟨step, hstepMem, parts, hpartsOk, fn, hfnMem, hsite⟩ => by
        have hLinks : Link.linkUnits windowsToolchain run.units run.entry = .ok run.built := by
          have hL := assumptions.links; rwa [hNoCUnits, hNoCSyms, List.nil_append] at hL
        obtain ⟨idx, hstepAt⟩ := List.getElem?_of_mem hstepMem
        obtain ⟨parts', stepFacts⟩ := (hcompiles.compile idx step hstepAt).compiles.facts
        obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
        have hc :=
          Driver.cImports_externs stepFacts.cImports hfnMem
            (List.mem_map.mpr ⟨site, hsite, rfl⟩)
        rw [Link.Steps.noC hcompiles hLinks step hstepMem] at hc; cases hc⟩)
    (by
      simp [Link.cEntries, hNoEntries]; rfl)
    (fun _ _ _ hmem _ => by rw [hNoEntries] at hmem; cases hmem)

end Millipede.X64

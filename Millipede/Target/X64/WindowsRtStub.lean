module

public import Millipede.Target.X64.WindowsFlat
import Millipede.Link.CoreChain
import Millipede.Link.StepFacts
import Millipede.Link.CostSteps
import Millipede.Link.Placed

/-!
# Windows program context and runtime stub placement
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

@[expose] public def winStackPad (built : Link.Build) : Nat :=
  if built.stackBound.isSome then 0 else 120

/-- The `Link.ProgramCode` view of a PE-linked `HeadlineRun`. -/
@[expose] public def windowsProgram (run : Link.HeadlineRun) {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} (m : PeLoadedLink objects opts image run.config run.loaded) :
    Link.ProgramCode windowsLink
    where
  hbits := rfl
  env := run.env windowsLink
  code := m.userCode
  symbolAddr := m.link.symbolAddr
  symbolStack sym :=
    if sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd then 136
    else
      ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map
            (fun d => d.stack + winStackPad run.built)).getD
        Driver.cStack
  symbolCost sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.bound)
  symbolSized sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  core := run.meaning run.oracle
  sigs sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig)

private theorem windowsService_mem_of_some {sym : String} {num : Nat}
    (h : windowsService sym = some num) : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd := by
  simp only [windowsService, Option.map_eq_some_iff] at h
  obtain ⟨⟨n, s⟩, hfind, hns⟩ := h
  have hs := List.find?_some hfind
  simp only [beq_iff_eq] at hs
  exact hs ▸ List.mem_map.mpr ⟨(n, s), List.mem_of_find?_eq_some hfind, rfl⟩

private theorem forIn_throw_ok {α : Type} {p : α → Bool} {msg : α → String} :
    ∀ {xs : List α},
      (forIn xs () fun x _ => if p x then Except.error (msg x) else Except.ok (ForInStep.yield ()) :
            Except String Unit) =
          .ok () →
        ∀ x ∈ xs, p x = false
  | [], _, _, h => by cases h
  | y :: ys, h, x, hx => by
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure] at h
    cases hp : p y <;> simp [hp] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hp
    · exact forIn_throw_ok h x hmem

private theorem mem_exportsOf_of {obj : Obj.Object} {addrs : List Nat}
    (hlen : addrs.length = obj.symbols.length) {sym : Obj.Symbol} (hsym : sym ∈ obj.symbols)
    (hglob : sym.global = true) (hdef : sym.def?.isSome = true) :
    ∃ ex ∈ Linker.exportsOf obj addrs, ex.name = sym.name := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsym
  cases hd : obj.symbols[i].def? with
  | none => simp [hd] at hdef
  | some _ =>
    refine ⟨{ name := obj.symbols[i].name, addr := addrs[i]'(by omega) }, ?_, rfl⟩
    simp only [Linker.exportsOf, List.mem_map, List.mem_filter, Bool.and_eq_true,
      Option.isSome_iff_exists]
    refine ⟨(obj.symbols[i], addrs[i]'(by omega)), ⟨?_, hglob, _, hd⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hlen, hi], by simp⟩

private theorem mapM_length_eq {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ys.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [List.mapM_nil, pure, Except.pure] at h
  | _ :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hx : f _ with
    | error _ =>
      rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      dsimp only at h
      cases hxs : xs.mapM f with
      | error _ =>
        rw [hxs] at h; cases h
      | ok ys' =>
        rw [hxs] at h
        cases h
        simp [mapM_length_eq hxs]

private theorem resolve_cons_step {runs : List Linker.KindRun} {object : Nat}
    {exports : List Linker.Export} {o : Obj.Object} {os : List Obj.Object} {res : Linker.Resolution}
    (h : Linker.resolve runs object exports (o :: os) = .ok res) :
    ∃ addrs later,
      o.symbols.mapM (Linker.symbolAddress { runs, object, exports }) = .ok addrs ∧
        Linker.resolve runs (object + 1) (exports ++ Linker.exportsOf o addrs) os = .ok later := by
  simp only [Linker.resolve, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨addrs, ha, ⟨⟩, -, later, hl, rfl⟩ := h
  exact ⟨addrs, later, ha, hl⟩

private theorem resolve_no_dup_global :
    ∀ {runs : List Linker.KindRun} {object : Nat} {exports : List Linker.Export}
      {objs : List Obj.Object} {res : Linker.Resolution},
      Linker.resolve runs object exports objs = .ok res →
        ∀ {obj : Obj.Object} (hmem : obj ∈ objs) {sym : Obj.Symbol} (hsym : sym ∈ obj.symbols),
          sym.global = true → sym.def?.isSome = true → ∀ ex ∈ exports, ex.name ≠ sym.name
  | _, _, _, [], _, _, _, hmem, _, _, _, _, _, _ => by cases hmem
  | runs, object, exports, o :: os, res, hok, obj, hmem, sym, hsym, hglob, hdef, ex, hex => by
    simp only [Linker.resolve, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at hok
    obtain ⟨addrs, ha, ⟨⟩, checked, later, hl, rfl⟩ := hok
    have hlen : addrs.length = o.symbols.length := mapM_length_eq ha
    rcases List.mem_cons.mp hmem with rfl | htail
    · obtain ⟨ex', hex', hname'⟩ := mem_exportsOf_of hlen hsym hglob hdef
      have hfalse := forIn_throw_ok checked ex' hex'
      simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at hfalse
      intro heq
      exact hfalse.1 ex hex (by rw [heq, hname'])
    · exact resolve_no_dup_global hl htail hsym hglob hdef ex (List.mem_append.mpr (.inl hex))

public structure WindowsProgCtx (run : Link.HeadlineRun) where
  objects : List Obj.Object
  opts : Linker.LinkOptions
  image : Obj.Image
  m : PeLoadedLink objects opts image run.config run.loaded
  steps : List Link.CompileStep
  compiles : Link.Steps windowsToolchain run.units steps
  stepsMean : Link.StepsMean .w64 run.meaning steps
  nodup : (Link.declaredSymbols run.units).Nodup
  objAt :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      steps[stepIdx]? = some step → objects[stepIdx]? = some step.unit.object
  userSym :
    ∀ u ∈ run.units,
      ∀ decl ∈ u.interface.exports,
        decl.generic = none →
          ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 32 ≤ addr
  genMeta :
    ∀ (d : Core.Decl),
      d ∈ CompiledUnit.exports run.units →
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const
  noExtern : ∀ step ∈ steps, step.unit.cImports = []
  noCEntries : (run.env windowsLink).1.cEntries = []
  wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config

private theorem patchedBytes_congr {p1 p2 : Placement} {asm : AsmOut}
    (hbase : p1.codeBase = p2.codeBase)
    (hsym : ∀ r ∈ asm.relocs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) :
    Backend.patchedBytes p1 asm = Backend.patchedBytes p2 asm := by
  unfold Backend.patchedBytes
  suffices
    ∀ (rs : List AsmReloc) (b : List UInt8),
      (∀ r ∈ rs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) →
        rs.foldlM (init := b)
            (fun bytes reloc => do
              let target ← p1.symbolAddr reloc.symbol
              let field ←
                (Linker.relocField
                      (Linker.FieldRequest.mk reloc.kind target (p1.codeBase + reloc.offset)
                        reloc.addend)
                      true).toOption
              some (Linker.patch bytes reloc.offset field)) =
          rs.foldlM (init := b)
            (fun bytes reloc => do
              let target ← p2.symbolAddr reloc.symbol
              let field ←
                (Linker.relocField
                      (Linker.FieldRequest.mk reloc.kind target (p2.codeBase + reloc.offset)
                        reloc.addend)
                      true).toOption
              some (Linker.patch bytes reloc.offset field))
    from this asm.relocs asm.bytes hsym
  intro rs
  induction rs with
  | nil =>
    intro _ _; rfl
  | cons r rs ih =>
    intro b hrs
    simp only [List.foldlM_cons, bind, Option.bind]
    rw [hrs r (.head _), hbase]
    cases hs2 : p2.symbolAddr r.symbol with
    | none => simp [hs2]
    | some v =>
      cases hr2 :
        (Linker.relocField (Linker.FieldRequest.mk r.kind v (p2.codeBase + r.offset) r.addend)
            true).toOption with
      | none => simp [Option.bind, hr2]
      | some f =>
        simpa only [hbase, bind, Option.bind, hr2] using
          ih (Linker.patch b r.offset f) fun r' hr' => hrs r' (.tail _ hr')

public theorem windows_rtStub_placed {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) {sym : String}
    {num : Nat} (hsvc : windowsService sym = some num) :
    ∃ addr,
      (windowsProgram run ctx.m).symbolAddr sym = some addr ∧
        Nonempty
          (RuntimeStubPlaced run.loaded ctx.m.userCode
            { code := ctx.m.userCode, codeBase := addr,
              symbolAddr := fun s =>
                if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none,
              symbolStack := fun _ => 0 }
            num) := by
  have hmemSvc := windowsService_mem_of_some hsvc
  obtain ⟨rtObj, hrtObj⟩ := runtimeObject_ok
  have hrtEq : rtObj = ctx.m.rtObj := Except.ok.inj (hrtObj.symm.trans ctx.m.rtObjOk)
  subst hrtEq
  have hnum :
    (num = 0 ∧ sym = "__mp_read") ∨
      (num = 1 ∧ sym = "__mp_write") ∨ (num = 60 ∧ sym = "__mp_exit") := by
    simp only [windowsService, Option.map_eq_some_iff] at hsvc
    obtain ⟨⟨n, s⟩, hfind, hns⟩ := hsvc
    have hs := List.find?_some hfind
    have hm := List.mem_of_find?_eq_some hfind
    simp only [beq_iff_eq] at hs
    simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hUnfold :
    Backend.placeObject textLayout
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)]
        (Pe.kernel32Imports.map (·.symbol)) =
      .ok ctx.m.rtObj := by
    unfold runtimeObject runtimeFns at hrtObj
    dsimp only [bind, Except.bind, pure, Except.pure] at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "ReadFile" (.inl rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "WriteFile" (.inr rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_exit_eq] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_nil] at hrtObj
    exact hrtObj
  have hasmPair :
    ∃ instrs asm,
      runtimeFns.lookup sym = some instrs ∧
        assemble instrs = .ok asm ∧
        (sym, asm) ∈
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)] := by
    rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "ReadFile" (.inl rfl), List.mem_cons_self⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "WriteFile" (.inr rfl), .tail _ List.mem_cons_self⟩
    · exact ⟨_, _, rfl, assemble_exit_eq, .tail _ (.tail _ List.mem_cons_self)⟩
  obtain ⟨instrs, asm, hrtFn, hasm, hpair⟩ := hasmPair
  have hAllAsm :
    ∀
      p ∈
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)],
      ∃ i, assemble i = .ok p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, assemble_transfer_eq "ReadFile" (.inl rfl)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, assemble_transfer_eq "WriteFile" (.inr rfl)⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨_, assemble_exit_eq⟩
  obtain ⟨fn, hfnName, hfnAsm, hfnPlaced⟩ :=
    Link.placeObject_fn_of X64.link_facts hUnfold (fun p hp => hAllAsm p hp) hpair
  have hrelocs :
    ∀ r : AsmReloc,
      r ∈ fn.asm.relocs →
        r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length :=
    fun r hr => hfnAsm ▸ X64.link_facts.relocs instrs asm hasm r (hfnAsm ▸ hr)
  obtain ⟨addr, bytes, hfat⟩ :=
    ctx.m.link.fn_placed (layout := X64.link.textLayout)
      (by
        rw [ctx.m.objectsEq]; rfl : ctx.m.link.objects[1]? = some ctx.m.rtObj)
      hfnPlaced hrelocs (by decide) (by decide)
  obtain ⟨secBytes, hsecs, -, -⟩ := hfnPlaced.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hfnPlaced.symbol
  have hsymAbove :=
    ctx.m.linkedImports.textSymbolAbove
      (by rfl : ([ctx.m.rtObj] ++ ctx.objects)[0]? = some ctx.m.rtObj)
      (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsecs]; rfl :
        ctx.m.rtObj.sections[0]? = some ⟨".text", .text, X64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← ctx.m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hsymAddr : ctx.m.link.symbolAddr fn.name = some (ctx.m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol
  rw [hsymAddr] at hfatSym
  cases hfatSym
  have habove : ctx.m.link.bias + ctx.m.code + 32 ≤ ctx.m.link.bias + ex.addr := by
    have h1 := hsymAbove.1
    rw [← hexAddr, ctx.m.thunkLen,
      show (Pe.linkOptions [ctx.m.rtObj] ctx.opts).imports.length = 4 from rfl] at h1
    omega
  have hpiece : { base := ctx.m.link.bias + ex.addr, bytes := bytes } ∈ ctx.m.userCode := by
    simp only [PeLoadedLink.userCode, List.mem_filter, decide_eq_true_eq]
    exact ⟨hfat.piece, habove⟩
  have hpat :
    Backend.patchedBytes
        { code := ctx.m.userCode, codeBase := ctx.m.link.bias + ex.addr,
          symbolAddr := fun s =>
            if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none,
          symbolStack := fun _ => 0 }
        asm =
      some bytes := by
    have h0 :=
      hfat.patched
        (Placement.mk (ctx.m.link.bias + ex.addr) ctx.m.link.symbolAddr (fun _ => 0) ctx.m.userCode)
        rfl rfl
    have hrelocK32 : ∀ r ∈ asm.relocs, Pe.kernel32Imports.any (·.symbol == r.symbol) = true := by
      rcases List.mem_cons.mp hpair with h1 | hpair
      · cases (Prod.mk.inj h1).2; decide
      · rcases List.mem_cons.mp hpair with h2 | h3
        · cases (Prod.mk.inj h2).2; decide
        · cases (Prod.mk.inj (List.mem_singleton.mp h3)).2; decide
    have hcongr :=
      patchedBytes_congr (p1 :=
        Placement.mk (ctx.m.link.bias + ex.addr)
          (fun s =>
            if Pe.kernel32Imports.any (·.symbol == s) then ctx.m.link.symbolAddr s else none)
          (fun _ => 0) ctx.m.userCode)
        (p2 :=
        Placement.mk (ctx.m.link.bias + ex.addr) ctx.m.link.symbolAddr (fun _ => 0) ctx.m.userCode)
        (asm := asm) rfl (fun r hr => by simp [hrelocK32 r hr])
    rw [hcongr, ← hfnAsm]
    exact h0
  refine
    ⟨ctx.m.link.bias + ex.addr, hfnName ▸ hsymAddr,
      ⟨⟨sym, instrs, asm, bytes, ?_, hrtFn, hasm, hpat, hpiece, ?_⟩⟩⟩
  · rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro impSym impAddr hImp
    dsimp only at hImp
    split at hImp
    · rename_i hk32
      simp only [List.any_eq_true, beq_iff_eq] at hk32
      obtain ⟨kimp, hkmem, hkeq⟩ := hk32
      have hImpMem : { symbol := impSym, entry := impAddr } ∈ run.loaded.imports := by
        obtain ⟨_, hbounds, _⟩ := ctx.m.imports_bounds
        obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hkmem
        have hiLoaded : i < run.loaded.imports.length := by
          rw [ctx.m.imports_bounds.1]; exact hi
        have hb := hbounds i hi hiLoaded
        have hsymI : run.loaded.imports[i].symbol = impSym := by rw [hb.1, hik, hkeq]
        have hentryI := ctx.m.import_symbolAddr (List.getElem_mem hiLoaded)
        rw [hsymI, hImp, Option.some.injEq] at hentryI
        rw [← hsymI, hentryI]
        exact List.getElem_mem hiLoaded
      exact ctx.m.find_import hImpMem
    · cases hImp

public theorem svc_not_plain {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) {d : Core.Decl}
    {sym : String} (hmem : d ∈ CompiledUnit.exports run.units) (hn : d.name = sym)
    (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd) : d.generic ≠ none := by
  intro hg
  have hsteps := ctx.compiles.units
  rw [hsteps] at hmem
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨_, ⟨step, hstepMem, rfl⟩, hdu⟩ := hmem
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : ctx.steps[stepIdx]? = some ctx.steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter := ctx.compiles.compile stepIdx _ hstepAt
  obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl d hdeclAt hg
  have hobjAt := ctx.objAt stepIdx _ hstepAt
  have hfnName : srcFn.name = d.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h
    exact h.symm
  obtain ⟨fn, own, decl, compiled, exported, declared, covers⟩ :=
    stepFacts.declared posDecl srcFn hsrcAt hsrcPlain
  have facts := Driver.compiledFn_facts compiled
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : fn.allocated.name = srcFn.name := by simpa using List.find?_some facts.allocated
  obtain ⟨_, _, _, _, pfn, hpfnName, -, hpfnPlaced⟩ :=
    Link.emitModule_fn X64.link_facts (stepFacts.object ▸ stepFacts.facts.emitted) allocMem
  obtain ⟨rtObj, hrtObj⟩ := runtimeObject_ok
  have hrtEq : rtObj = ctx.m.rtObj := Except.ok.inj (hrtObj.symm.trans ctx.m.rtObjOk)
  have hUnfold :
    Backend.placeObject textLayout
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)]
        (Pe.kernel32Imports.map (·.symbol)) =
      .ok rtObj := by
    unfold runtimeObject runtimeFns at hrtObj
    dsimp only [bind, Except.bind, pure, Except.pure] at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "ReadFile" (.inl rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_transfer_eq "WriteFile" (.inr rfl)] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_cons] at hrtObj; dsimp only at hrtObj
    rw [assemble_exit_eq] at hrtObj; dsimp only at hrtObj
    rw [List.mapM_nil] at hrtObj
    exact hrtObj
  have hrtSym :
    ∃ s ∈ ctx.m.rtObj.symbols, s.name = sym ∧ s.global = true ∧ s.def?.isSome = true := by
    have h1 : sym = "__mp_read" ∨ sym = "__mp_write" ∨ sym = "__mp_exit" := by
      simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hsvc
      exact hsvc
    have hpair :
      ∃ asm,
        (sym, asm) ∈
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)] := by
      rcases h1 with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self⟩
      · exact ⟨_, .tail _ List.mem_cons_self⟩
      · exact ⟨_, .tail _ (.tail _ List.mem_cons_self)⟩
    obtain ⟨asm, hp⟩ := hpair
    have hAllAsm :
      ∀
        p ∈
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)],
        ∃ i, assemble i = .ok p.2 := by
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨_, assemble_transfer_eq "ReadFile" (.inl rfl)⟩
      · rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨_, assemble_transfer_eq "WriteFile" (.inr rfl)⟩
        · rcases List.mem_singleton.mp hp' with rfl
          exact ⟨_, assemble_exit_eq⟩
    obtain ⟨fnRt, hfnRtName, -, hfnRtPlaced⟩ :=
      Link.placeObject_fn_of X64.link_facts hUnfold hAllAsm hp
    rw [← hrtEq]
    exact ⟨_, hfnRtPlaced.symbol, hfnRtName, rfl, rfl⟩
  obtain ⟨sRt, hsRt, hRtName, hRtGlob, hRtDef⟩ := hrtSym
  have hres :
    Linker.resolve ctx.m.runs 0 (Pe.linkOptions [ctx.m.rtObj] ctx.opts).cExports
        (Linker.importObject .x86_64 ctx.m.thunk Pe.kernel32Imports :: ctx.m.rtObj :: ctx.objects) =
      .ok ctx.m.resolution := by
    simpa [Pe.linkOptions] using ctx.m.linkedImports.resolved
  obtain ⟨addrs0, res1, -, hres1⟩ := resolve_cons_step hres
  obtain ⟨addrs1, res2, ha1, hres2⟩ := resolve_cons_step hres1
  obtain ⟨exRt, hexRt, hnameRt⟩ := mem_exportsOf_of (mapM_length_eq ha1) hsRt hRtGlob hRtDef
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hpfnPlaced.symbol
  have hobjMem : ctx.steps[stepIdx].unit.object ∈ ctx.objects := List.mem_of_getElem? hobjAt
  have hnoDup :=
    resolve_no_dup_global hres2 hobjMem (List.getElem_mem hsymIdx) (by rw [hsymEq])
      (by
        rw [hsymEq]; rfl)
      exRt (List.mem_append.mpr (.inr hexRt))
  exact
    hnoDup
      (by
        rw [hnameRt, hRtName, hsymEq]; dsimp only; rw [hpfnName, allocName, hfnName, hn])

public theorem windowsServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv 64} {sym : String}
    (notSvc : windowsService sym = none) : windowsServiceCalls oracle calls sym = calls sym := by
  funext _ _ _; simp [windowsServiceCalls, notSvc]

public theorem windowsService_none_of_not_mem {sym : String}
    (hnot : sym ∉ (Os.windows.serviceCalls.getD []).map Prod.snd) : windowsService sym = none := by
  cases h : windowsService sym with
  | none => rfl
  | some n => exact absurd (windowsService_mem_of_some h) hnot

public theorem windows_allocated_of_compileUnitParts {imports : List Core.Decl} {module : Core.Module}
    {parts : Driver.UnitParts windowsToolchain}
    (partsOk : Driver.compileUnitParts windowsToolchain imports module = .ok parts) :
    ∃ flatModule servicedModule,
      Lower.lower .w64 parts.rewritten = .ok flatModule ∧
        Driver.checkDataAlign flatModule = .ok () ∧
        Backend.callServices Os.windows (linearize flatModule) = .ok servicedModule ∧
        Backend.run X64.regConv 64 servicedModule = .ok parts.allocated := by
  obtain ⟨flatModule, hlower, halign, halloc⟩ := (Driver.compileUnitParts_facts partsOk).lowered
  change
    Bind.bind (Backend.callServices Os.windows (linearize flatModule))
        (fun mid => Backend.run X64.regConv 64 mid) =
      .ok parts.allocated at halloc
  cases hserv : Backend.callServices Os.windows (linearize flatModule) with
  | error _ => simp [hserv, Bind.bind, Except.bind] at halloc
  | ok servicedModule =>
    simp only [hserv, Bind.bind, Except.bind] at halloc
    exact ⟨flatModule, servicedModule, hlower, halign, hserv, halloc⟩

public theorem step_decl_in_exports {units : List CompiledUnit} {steps : List Link.CompileStep}
    {stepIdx : Nat} {step : Link.CompileStep} (hunitsEq : units = steps.map (·.unit))
    (hcompiles : Link.Steps windowsToolchain units steps) (hstepAt : steps[stepIdx]? = some step)
    {decl : Core.Decl} (hmem : decl ∈ step.unit.interface.exports ++ step.known) :
    decl ∈ CompiledUnit.exports units := by
  have hafter := hcompiles.compile stepIdx step hstepAt
  rw [hunitsEq]
  rcases List.mem_append.mp hmem with hexp | hknown
  · exact List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem (List.mem_of_getElem? hstepAt), hexp⟩
  · have himp := hafter.imports decl hknown
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at himp ⊢
    obtain ⟨u, ⟨s, hs, rfl⟩, hu⟩ := himp
    exact ⟨s.unit, ⟨s, List.mem_of_mem_take hs, rfl⟩, hu⟩

public theorem decl_find?_of_nodup {decls : List Core.Decl} (nodup : (decls.map (·.name)).Nodup)
    {d : Core.Decl} (hmem : d ∈ decls) : Core.Decl.find? decls d.name = some d := by
  cases hf : Core.Decl.find? decls d.name with
  | none => exact absurd (beq_self_eq_true d.name) (List.find?_eq_none.mp hf d hmem)
  | some d' =>
    exact
      congrArg some
        (Link.eq_of_key nodup (List.mem_of_find?_eq_some hf) hmem
          (by simpa [Core.Decl.find?] using List.find?_some hf))

public theorem canonicalCalls_keepsRegions {core : Core.Env} {sigs : String → Option Core.Sig}
    {sym : String} {world : World} {args : List (BitVec 64)} {mem : Memory}
    {outcome : CallOutcome 64}
    (hcall : Link.canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    outcome.mem.regions = mem.regions := by
  dsimp only [Link.canonicalCalls] at hcall
  cases hs : sigs sym <;> simp [hs] at hcall
  cases hc : (Lower.Convention.ofSig .w64 _).toOption <;> rw [hc] at hcall <;> simp at hcall
  cases hv : Link.decodeArgs .w64 mem _ _ _ <;> rw [hv] at hcall <;> simp at hcall
  obtain ⟨_, hcall⟩ := hcall
  cases hres : core sym _ world with
  | none =>
    rw [hres] at hcall; simp at hcall
  | some res =>
    rw [hres] at hcall; simp at hcall
    by_cases hp : List.isPrefixOf world res.world = false
    · simp [hp, Option.bind] at hcall
    · simp [hp] at hcall
      dsimp only [Link.canonicalOutcome] at hcall
      cases hw : Link.writeFinals _ _ _ _ _ <;> rw [hw] at hcall <;> simp at hcall
      cases hp' : Link.placeResult _ _ _ _ _ _ <;> rw [hp'] at hcall <;> simp at hcall
      cases hcall
      exact (Link.placeResult_regions hp').trans (Link.writeFinals_regions hw)

private theorem declareFns_generic_meta (toolchain : Toolchain)
    (scope : Driver.DeclScope toolchain) :
    ∀ (fns : List Core.Fn) (acc : Driver.KnownDecls) {decls : List Core.Decl},
      Driver.declareFns toolchain scope acc fns = .ok decls →
        (∀ d ∈ decls, d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const) ∧
          (∀ (k : Nat) (fn : Core.Fn) (d : Core.Decl),
            fns[k]? = some fn → decls[k]? = some d → fn.params.isEmpty = true → d.generic = none)
  | [], _, _, ok => by
    simp only [Driver.declareFns, Except.ok.injEq] at ok; subst ok
    exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by simp at h)⟩
  | fn :: rest, acc, _, ok => by
    have stageOk {α : Type} {lbl : String} {x : Except String α} {v : α}
      (h : Driver.stage lbl x = .ok v) : x = .ok v := by
      cases x with
      | error _ => simp [Driver.stage] at h
      | ok _ => simpa [Driver.stage] using h
    have hOwnGen : ∀ {acc' fn' d}, Driver.declare toolchain acc' fn' = .ok d → d.generic = none :=
      fun h => by
      simp only [Driver.declare, bind, Except.bind, pure, Except.pure] at h
      split at h <;> cases h; rfl
    have hGenMeta :
      ∀ {acc' reqs fn' d},
        Driver.declareGeneric toolchain acc' reqs fn' = .ok d →
          d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const :=
      fun h => by
      unfold Driver.declareGeneric at h
      simp only [pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
      split at h; · cases h
      split at h
      · rw [Bytes.bind_eq_ok] at h; obtain ⟨_, -, hv⟩ := h
        simp only [Except.ok.injEq] at hv; exact hv ▸ ⟨rfl, rfl, Nat.one_le_two_pow⟩
      · simp [Bind.bind, Except.bind] at h
    by_cases hconc : fn.params.isEmpty = true
    · simp only [Driver.declareFns, hconc, ↓reduceIte, bind, Except.bind] at ok
      split at ok; · cases ok
      split at ok; · cases ok
      rename_i declOk; split at ok; · cases ok
      rename_i restOk; simp only [pure, Except.pure, Except.ok.injEq] at ok; subst ok
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine
        ⟨fun d mem hgen =>
          (List.mem_cons.mp mem).elim (fun h => absurd (h ▸ hOwnGen (stageOk declOk)) hgen)
            (ih.1 d · hgen),
          fun k f d fk dk hp => by
          cases k with
          | zero =>
            cases fk; cases dk; exact hOwnGen (stageOk declOk)
          | succ k' => exact ih.2 k' f d fk dk hp⟩
    · simp only [Driver.declareFns, hconc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
      split at ok; · cases ok
      rename_i declOk; split at ok; · cases ok
      split at ok; · cases ok
      rename_i restOk; simp only [pure, Except.pure, Except.ok.injEq] at ok; subst ok
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine
        ⟨fun d mem hgen =>
          (List.mem_cons.mp mem).elim (fun h => h ▸ hGenMeta (stageOk declOk)) (ih.1 d · hgen),
          fun k f d fk dk hp => by
          cases k with
          | zero =>
            cases fk; exact absurd hp hconc
          | succ k' => exact ih.2 k' f d fk dk hp⟩

public theorem compileStep_generic_meta {toolchain : Toolchain} {units : List CompiledUnit}
    {step : Link.CompileStep} (compiles : Link.CompileStep.Compiles toolchain units step) :
    (∀ d ∈ step.unit.interface.exports,
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const) ∧
      (∀ (k : Nat) (fn : Core.Fn) (d : Core.Decl),
        step.module.fns[k]? = some fn →
          step.unit.interface.exports[k]? = some d →
          fn.params.isEmpty = true → d.generic = none) := by
  cases compiles with
  | module _ _ hcu =>
    unfold Driver.compileUnit at hcu; dsimp only [bind, Except.bind, pure, Except.pure] at hcu
    cases hp : Driver.compileUnitParts toolchain step.imports step.module with
    | error _ => simp [hp] at hcu
    | ok parts =>
      cases hi : Driver.importedInstances toolchain.width step.imports step.module.instances with
      | error _ => simp [hp, hi] at hcu
      | ok insts =>
        cases hd :
          Driver.declareFns toolchain { parts, imports := step.imports, module := step.module }
            { exports := [], instances := insts } step.module.fns with
        | error _ => simp [hp, hi, hd] at hcu
        | ok decls =>
          simp only [hp, hi, hd] at hcu
          cases hchk : Driver.checkDefines parts.object decls with
          | error _ => simp [hchk] at hcu
          | ok _ =>
            simp only [hchk, Except.ok.injEq] at hcu
            rw [← hcu]; exact declareFns_generic_meta toolchain _ _ _ hd
  | inst owner request _ _ _ _ _ _
    hinst =>
    have hnone : ∀ decl ∈ step.unit.interface.exports, decl.generic = none := by
      unfold Driver.compileInstance at hinst
      dsimp only [bind, Except.bind, pure, Except.pure, Driver.stage, throw, throwThe,
        MonadExcept.throw, MonadExceptOf.throw] at hinst
      cases h1 : Core.Decl.find? owner.interface.exports request.generic with
      | none => simp [h1] at hinst
      | some decl =>
        cases h2 : owner.generics.find? (·.name == request.generic) with
        | none => simp [h1, h2] at hinst
        | some _ =>
          simp only [h1, h2] at hinst; split at hinst
          · cases hpr : Core.Decl.instantiate toolchain.width decl request.args with
            | error _ => simp [hpr] at hinst
            | ok
              promised =>
              have hPromGen : promised.generic = none := by
                unfold Core.Decl.instantiate at hpr
                simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
                  MonadExceptOf.throw] at hpr
                split at hpr <;>
                  first
                  | cases hpr
                  |
                    (split at hpr <;>
                        first
                        | (cases hpr; rfl)
                        | cases hpr)
              simp only [hpr] at hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              split at hinst <;> try cases hinst
              intro d hd; rw [← congrArg (·.interface.exports) (Except.ok.inj hinst)] at hd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; exact hd ▸ hPromGen
          · cases hinst
    exact
      ⟨fun d hd hgen => absurd (hnone d hd) hgen, fun _ _ d _ hd _ =>
        hnone d (List.mem_of_getElem? hd)⟩

end Millipede.X64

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

/-- Program-wide linking, compilation, and C-call context for `x86_64-windows`. This mixes data and
proofs. -/
private structure WindowsCProgCtx (run : Link.HeadlineRun) where
  /-- object files linked into the PE image -/
  objects : List Obj.Object
  /-- linker options used to build `image` -/
  opts : Linker.LinkOptions
  /-- linked PE image -/
  image : Obj.Image
  /-- PE link-and-load witness for `image` -/
  peLink : PeLoadedLink objects opts image run.config run.loaded
  /-- per-module compilation steps -/
  steps : List Link.CompileStep
  /-- compilation proof tying `run.units` to `steps` -/
  compiles : Link.Steps windowsToolchain run.units steps
  /-- semantic agreement between `run.meaning` and `steps` -/
  stepsMean : Link.StepsMean .w64 run.meaning steps
  /-- declared symbol names across `run.units` are distinct -/
  nodup : (Link.declaredSymbols run.units).Nodup
  /-- each compile step's object appears in `objects` -/
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object
  /-- no declared user symbol collides with a C entry -/
  noCUser :
    ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run peLink).symbolAddr sym = some addr →
          windowsTarget.cCall (windowsProgram run peLink).env addr = none
  /-- no Windows service stub symbol collides with a C entry -/
  svcNoC :
    ∀ sym ∈ Link.serviceSymbols windowsToolchain,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run peLink).symbolAddr sym = some addr →
          windowsTarget.cCall (windowsProgram run peLink).env addr = none
  /-- no kernel32 import thunk collides with a C entry -/
  impNoC : ∀ imp ∈ run.loaded.imports, windowsTarget.cCall (run.env windowsLink) imp.entry = none
  /-- no C import name is also a declared Millipede symbol -/
  notDeclOfCImp : ∀ step ∈ steps, ∀ sym ∈ step.unit.cImports, sym ∉ Link.declaredSymbols run.units
  /-- every extern site in a rewritten unit function is realised by a C function -/
  extCFn :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step →
        ∀ {parts},
          Driver.compileUnitParts windowsToolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig,
                (sym, sig) ∈ Lower.externSites fn.body → (windowsProgram run peLink).CFn sym sig
  /-- platform I/O assumptions for the Windows run -/
  wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config

/-- Shorthand for the `Link.ProgramCode` view of `ctx`. -/
private abbrev WindowsCProgCtx.prog {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) :=
  windowsProgram run ctx.peLink

/-- Windows runtime service symbols carry no declared user step bound. -/
private theorem WindowsCProgCtx.svcNoCost {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {sym : String} (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd) :
    ctx.prog.symbolCost sym = none := by
  cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
  | none => simp [WindowsCProgCtx.prog, windowsProgram, hf]
  | some d =>
    have hdn : d.name = sym := by simpa using List.find?_some hf
    exact
      absurd hdn fun hn =>
        ctx.wio.noServiceDecls d (List.mem_of_find?_eq_some hf)
          (by
            rw [hn]
            exact hsvc)

/-- Compiled function and declaration witness extracted from `Link.StepFacts.declared`. This mixes
data and proofs. -/
private structure StepDeclOut (step : Link.CompileStep) (parts : Driver.UnitParts windowsToolchain)
    (index : Nat) (src : Core.Fn) where
  /-- compiled function produced for `src` -/
  fn : Driver.CompiledFn windowsToolchain
  /-- declaration produced directly by `Driver.declare` -/
  own : Core.Decl
  /-- exported declaration at `index` -/
  decl : Core.Decl
  /-- `Driver.compiledFn` produces `fn` -/
  compiled : Driver.compiledFn windowsToolchain parts src = .ok fn
  /-- `decl` sits at `index` in the unit's exports -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- `Driver.declare` produces `own` -/
  declared :
    Driver.declare windowsToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  /-- `decl` covers `own` -/
  covers : Driver.DeclCovers own decl

/-- Reference locating a source function at `index` inside a compile step. This is data. -/
private structure StepFnRef where
  /-- compile step containing the function -/
  step : Link.CompileStep
  /-- unit parts for `step` -/
  parts : Driver.UnitParts windowsToolchain
  /-- index of `src` in `step.module.fns` -/
  index : Nat
  /-- source Core function -/
  src : Core.Fn

/-- `Link.StepFacts.declared` packages into `StepDeclOut`. -/
private theorem step_declared_out {r : StepFnRef}
    (facts : Link.StepFacts windowsToolchain r.step r.parts)
    (hsrc : r.step.module.fns[r.index]? = some r.src) (hplain : r.src.params.isEmpty = true) :
    Nonempty (StepDeclOut r.step r.parts r.index r.src) := by
  obtain ⟨fn, own, hdecl⟩ := facts.declared r.index r.src hsrc hplain
  obtain ⟨decl, hbody⟩ := hdecl
  refine ⟨⟨fn, own, decl, ?_, ?_, ?_, ?_⟩⟩ <;> simp_all

/-- Per-function compilation, placement, and layout witness inside `WindowsCProgCtx`. This mixes
data and proofs. -/
private structure WindowsFn {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) where
  /-- index of `step` in `ctx.steps` -/
  stepIdx : Nat
  /-- compile step containing this function -/
  step : Link.CompileStep
  /-- intermediate unit parts for `step` -/
  parts : Driver.UnitParts windowsToolchain
  /-- index of `src` in `step.module.fns` -/
  index : Nat
  /-- source Core function -/
  src : Core.Fn
  /-- compiled function produced by the driver -/
  fn : Driver.CompiledFn windowsToolchain
  /-- declaration produced by `Driver.declare` -/
  own : Core.Decl
  /-- exported declaration covering `own` -/
  decl : Core.Decl
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- linked entry address of `src.name` -/
  addr : Nat
  /-- `step` sits at `stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[stepIdx]? = some step
  /-- `Link.StepFacts` witness for `step` and `parts` -/
  stepFacts : Link.StepFacts windowsToolchain step parts
  /-- every function in `step.module` is concrete -/
  concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true
  /-- function names in `step.module` are distinct -/
  nodupModule : (step.module.fns.map (·.name)).Nodup
  /-- `src` sits at `index` in `step.module.fns` -/
  found : step.module.fns[index]? = some src
  /-- `Driver.compiledFn` produces `fn` -/
  compiled : Driver.compiledFn windowsToolchain parts src = .ok fn
  /-- `decl` sits at `index` in `step.unit.interface.exports` -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- `Driver.declare` produces `own` -/
  declared :
    Driver.declare windowsToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  /-- `decl` covers `own` -/
  covers : Driver.DeclCovers own decl
  /-- `fn.core` equals `Link.inlinedAt` of `src` -/
  core : fn.core = Link.inlinedAt step.imports step.module.fns index src
  /-- lowering `fn.core` produces `flatFn` -/
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  /-- `fn.core` belongs to `parts.rewritten.fns` -/
  coreMem : fn.core ∈ parts.rewritten.fns
  /-- `parts.rewritten.fns` equals `Link.inlined` of `step.module.fns` -/
  rewritten : parts.rewritten.fns = Link.inlined step.imports step.module.fns
  /-- `flatFn` compiles through service lowering, allocation, and emission at `addr` -/
  flatCompiled :
    WindowsFlatCompiled flatFn servicedFn fn.allocated
      ((windowsProgram run ctx.peLink).placementAt addr)
  /-- `src.name` resolves to `addr` in `windowsProgram` -/
  placed : (windowsProgram run ctx.peLink).symbolAddr src.name = some addr
  /-- `src.name` belongs to `Link.declaredSymbols run.units` -/
  inDecls : src.name ∈ Link.declaredSymbols run.units
  /-- the function's local data block is aligned to `flatFn.dataAlign` -/
  dataAligned :
    ∀ sp,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.dataAddrAt (windowsLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside `fn.allocated.dataBytes` -/
  dataFits : flatFn.dataBytes ≤ fn.allocated.dataBytes

/-- Program metadata recording signature, stack, cost, and size cost for a declared symbol `sym`.
This is proof-only evidence. -/
private structure DeclMetaOut {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) (sym : String)
    (sig : Core.Sig) (d : Core.Decl) : Prop where
  /-- `windowsProgram.sigs` maps `sym` to `sig` -/
  sigs : (windowsProgram run ctx.peLink).sigs sym = some sig
  /-- `windowsProgram.symbolStack` maps `sym` to `d.stack + winStackPad run.built` -/
  stack : (windowsProgram run ctx.peLink).symbolStack sym = d.stack + winStackPad run.built
  /-- `windowsProgram.symbolCost` maps `sym` to `d.bound` -/
  cost : (windowsProgram run ctx.peLink).symbolCost sym = d.bound
  /-- `windowsProgram.symbolSized` maps `sym` to `d.sizeCost` -/
  sized : (windowsProgram run ctx.peLink).symbolSized sym = d.sizeCost

namespace WindowsFn

variable {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run} (fn : WindowsFn ctx)

/-- Declarations visible to `fn` when its own declaration is computed. -/
private def known : List Core.Decl :=
  fn.step.unit.interface.exports.take fn.index ++ fn.step.known

/-- Every declaration in `fn.known` belongs to `fn.step`'s exports or imports. -/
private theorem known_mem {d : Core.Decl} (hd : d ∈ fn.known) :
    d ∈ fn.step.unit.interface.exports ++ fn.step.known :=
  (List.mem_append.mp hd).elim (fun h => List.mem_append_left _ (List.mem_of_mem_take h))
    (List.mem_append_right _)

/-- Every call target in `fn.fn.allocated.code` is a Core callee, an extern, or a Windows service
stub. -/
private theorem codeCalls :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      sym ∈ fn.fn.core.body.callees ∨
        sym ∈ (Lower.externSites fn.fn.core.body).map (·.1) ∨
        sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd :=
  Link.checkCodeCalls_os (Driver.compiledFn_facts fn.compiled).calls

/-- Any declaration visible to `fn.step` agrees with `windowsProgram` on signature, stack, cost, and
size cost. -/
private theorem declMeta {d : Core.Decl}
    (hd : d ∈ fn.step.unit.interface.exports ++ fn.step.known) :
    DeclMetaOut ctx d.name d.sig d := by
  have hmem := step_decl_in_exports ctx.compiles (List.mem_of_getElem? fn.stepAt) hd
  have hnotSvc : d.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd :=
    ctx.wio.noServiceDecls d hmem
  exact
    { sigs := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hmem]
      stack := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hmem, hnotSvc]
      cost := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hmem]
      sized := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hmem] }

/-- `fn.src.name` agrees with `windowsProgram` on signature, stack, cost, and size cost. -/
private theorem declFacts : DeclMetaOut ctx fn.src.name fn.src.sig fn.decl := by
  obtain ⟨named, signed, -⟩ := Driver.declare_name fn.declared
  have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? fn.exported))
  have hcoreName : fn.fn.core.name = fn.src.name := by
    rw [fn.core]
    rfl
  have hcoreSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]
    rfl
  have hname : fn.decl.name = fn.src.name := by rw [fn.covers.name, named, hcoreName]
  have hsig : fn.decl.sig = fn.src.sig := by rw [fn.covers.sig, signed, hcoreSig]
  exact
    { sigs := by
        have h := d.sigs
        rwa [hname, hsig] at h
      stack := by
        have h := d.stack
        rwa [hname] at h
      cost := by
        have h := d.cost
        rwa [hname] at h
      sized := by
        have h := d.sized
        rwa [hname] at h }

/-- Any declaration found in `fn.known` agrees with `windowsProgram` on stack, cost, and size
cost. -/
private theorem knownDecl {sym : String} {d : Core.Decl}
    (hfk : Core.Decl.find? fn.known sym = some d) : d.name = sym ∧ DeclMetaOut ctx sym d.sig d := by
  have hn : d.name = sym := by simpa using List.find?_some hfk
  have d' := fn.declMeta (fn.known_mem (List.mem_of_find?_eq_some hfk))
  rw [hn] at d'
  exact ⟨hn, d'⟩

/-- Every rewritten function in `fn.parts.rewritten.fns` carries its own signature in
`windowsProgram.sigs`. -/
private theorem rewrittenSig :
    ∀ g ∈ fn.parts.rewritten.fns, (windowsProgram run ctx.peLink).sigs g.name = some g.sig := by
  intro g mem
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx] at hj
  cases srcFound : fn.step.module.fns[j]? with
  | none => simp [srcFound] at hj
  | some s =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at hj
    subst hj
    obtain ⟨sd⟩ :=
      step_declared_out (r := ⟨fn.step, fn.parts, j, s⟩) fn.stepFacts srcFound
        (fn.concrete s (List.mem_of_getElem? srcFound))
    have rewAt :
      fn.parts.rewritten.fns[j]? =
        some (Link.inlinedAt fn.step.imports fn.step.module.fns j s) := by
      simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, srcFound]
    have hcore :=
      Link.find?_key (test := (·.name == s.name))
        ⟨Core.Fn.name, by
          rw [fn.rewritten, Link.inlined_names]
          exact fn.nodupModule, List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts sd.compiled).core] at hcore
    obtain ⟨named, signed, -⟩ := Driver.declare_name sd.declared
    have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? sd.exported))
    have hsigs := d.sigs
    rw [sd.covers.name, sd.covers.sig, named, signed, Option.some.inj hcore] at hsigs
    exact hsigs

/-- `fn.fn.core` passes `Driver.checkFnCalls` against prior functions and imports. -/
private theorem recheck :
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
          simp at found
          exact absurd gMember (found g · |>.elim (by simpa using named))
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
      rw [← found]
      exact fn.concrete s (List.mem_of_getElem? srcFound)
  simpa [Link.CompileStep.known] using
    Driver.checkFnsCalls_at hconcr calls fn.index fn.fn.core
      (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

/-- Every Core call site in `fn.fn.core.body` agrees with `windowsProgram.sigs`. -/
private theorem callSigs :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        (windowsProgram run ctx.peLink).sigs sym = some sig := by
  intro sym sig mem
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, hrest⟩
  · obtain ⟨g, early, hgs⟩ := Link.lookup_fns own
    have hs := fn.rewrittenSig g (List.mem_of_mem_take early)
    rwa [hgs.1, hgs.2] at hs
  · have hs := (fn.declMeta (List.mem_append_right _ (List.mem_of_find?_eq_some found))).sigs
    have hdn : d.name = sym := by simpa using List.find?_some found
    rwa [hdn, hrest] at hs

/-- Every Core call site in `fn.fn.core.body` refers to an exported declaration of `run.units`. -/
private theorem declMem :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        ∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym := by
  intro sym sig mem
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, -⟩
  · obtain ⟨g, early, hgs⟩ := Link.lookup_fns own
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp early
    have hlenRw : fn.parts.rewritten.fns.length = fn.step.module.fns.length := by
      simp [fn.rewritten, Link.inlined]
    have hlenExp : fn.step.unit.interface.exports.length = fn.step.module.fns.length := by
      have h := congrArg List.length fn.stepFacts.names
      simp at h
      exact h
    have hkFns : k < fn.step.module.fns.length := by
      simp only [List.length_take] at hk
      omega
    have hkExp : k < fn.step.unit.interface.exports.length := by omega
    have hgAt : fn.parts.rewritten.fns[k]? = some g := by
      rw [List.getElem?_eq_getElem (by omega), ←
        List.getElem_take (xs := fn.parts.rewritten.fns) (i := k) (j := fn.index) (h := hk), hgk]
    have hgn : g.name = fn.step.module.fns[k].name := by
      rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx, List.getElem?_eq_getElem hkFns] at hgAt
      simpa [Link.inlinedAt] using congrArg (·.name) (Option.some.inj hgAt).symm
    have hdn : fn.step.unit.interface.exports[k].name = fn.step.module.fns[k].name := by
      have h := congrArg (·[k]?) fn.stepFacts.names
      simp [List.getElem?_eq_getElem hkExp, List.getElem?_eq_getElem hkFns] at h
      exact h
    exact
      ⟨fn.step.unit.interface.exports[k],
        step_decl_in_exports ctx.compiles (List.mem_of_getElem? fn.stepAt)
          (List.mem_append_left _ (List.getElem_mem hkExp)),
        by rw [hdn, ← hgn, hgs.1]⟩
  · exact
      ⟨d,
        step_decl_in_exports ctx.compiles (List.mem_of_getElem? fn.stepAt)
          (List.mem_append_right _ (List.mem_of_find?_eq_some found)),
        by simpa using List.find?_some found⟩

/-- `fn.fn.allocated` passes `Driver.checkCodeLength` under `Driver.fnCostModel`. -/
private theorem codeLengthOk :
    Driver.checkCodeLength windowsToolchain (Driver.fnCostModel windowsToolchain fn.fn.core)
        fn.fn.core fn.fn.allocated =
      .ok () := by
  have hFacts := Driver.compiledFn_facts fn.compiled
  have hcl := hFacts.codeLength
  rwa [hFacts.model] at hcl

/-- `Driver.declare` succeeds on the rebuilt `CompiledFn` with `Driver.fnCostModel`. -/
private theorem declaredModel :
    Driver.declare windowsToolchain fn.known
        ⟨fn.src, fn.fn.core, Driver.fnCostModel windowsToolchain fn.fn.core, fn.fn.allocated⟩ =
      .ok fn.own := by
  have hFacts := Driver.compiledFn_facts fn.compiled
  have declared := fn.declared
  rw [show fn.fn = ⟨fn.fn.published, fn.fn.core, fn.fn.model, fn.fn.allocated⟩ from rfl,
    hFacts.published, hFacts.model] at declared
  exact declared

/-- Windows service symbols carry no sized charge in `fn.known`. -/
private theorem svcSizedNone {sym : String}
    (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd) :
    Driver.sizedCharge fn.known fn.fn.core sym = none := by
  cases hfk : Core.Decl.find? fn.known sym with
  | none => simp [Driver.sizedCharge, hfk]
  | some
    d =>
    have hdm :=
      step_decl_in_exports ctx.compiles (List.mem_of_getElem? fn.stepAt)
        (fn.known_mem (List.mem_of_find?_eq_some hfk))
    have hdn : d.name = sym := by simpa using List.find?_some hfk
    exact
      absurd hdn fun hn =>
        ctx.wio.noServiceDecls d hdm
          (by
            rw [hn]
            exact hsvc)

end WindowsFn

/-- Arguments, destinations, and C-call flag of a `Lin.Instr.call` instruction. This is data. -/
private structure CallInstrArgs (R : Type) where
  /-- call argument operands -/
  args : List (Lin.Operand R)
  /-- destination locations -/
  dsts : List R
  /-- whether the call targets a C function -/
  isC : Bool

/-- Every symbol in `Backend.callSyms code` comes from a `Lin.Instr.call` instruction in `code`. -/
private theorem mem_callSyms_exists {R : Type} {code : List (Lin.Instr R)} {sym : String}
    (h : sym ∈ Backend.callSyms code) :
    ∃ ca : CallInstrArgs R, Lin.Instr.call sym ca.args ca.dsts ca.isC ∈ code := by
  simp only [Backend.callSyms, List.mem_filterMap] at h
  obtain ⟨instr, hinstr, hmatch⟩ := h
  cases instr <;> simp at hmatch
  subst hmatch
  exact ⟨⟨_, _, _⟩, hinstr⟩

/-- Selection context and target `Lin.Instr.call` instruction for `selectCode_call_mem`. This is
data. -/
private structure SelectCallCtx where
  /-- selection context for the enclosing function -/
  ctx : Backend.SelCtx Reg
  /-- called symbol name -/
  sym : String
  /-- call argument operands -/
  args : List (Lin.Operand (Lin.Loc Reg))
  /-- destination locations -/
  dsts : List (Lin.Loc Reg)
  /-- whether the call targets a C function -/
  isC : Bool

/-- The `Lin.Instr.call` instruction represented by `c`. -/
private def SelectCallCtx.instr (c : SelectCallCtx) : Lin.Instr (Lin.Loc Reg) :=
  .call c.sym c.args c.dsts c.isC

/-- Selecting a single `Lin.Instr.call` instruction emits `Instr.call c.sym`. -/
private theorem selectInstr_call_mem {c : SelectCallCtx} {pc : Nat} {c1 : List Instr}
    (h1 : Backend.SelKit.selectInstr X64.Sel.kit c.ctx pc c.instr = .ok c1) :
    Instr.call c.sym ∈ c1 := by
  dsimp only [SelectCallCtx.instr, Backend.SelKit.selectInstr, Backend.SelKit.selectCallAt] at h1
  rw [show X64.Sel.kit.conv.hiddenArgs = none from rfl] at h1
  dsimp only [Backend.SelKit.selectCall, Backend.SelCtx.refuse, bind, Except.bind, pure,
    Except.pure] at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · cases h3 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
      | error _ =>
        rw [h3] at h1
        cases h1
      | ok ac =>
        rw [h3] at h1
        dsimp only at h1
        cases h4 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
        | error _ =>
          rw [h4] at h1
          cases h1
        | ok rc =>
          rw [h4] at h1
          cases h1
          exact
            List.mem_append_left _
              (List.mem_append_right _
                (by
                  change Instr.call c.sym ∈ [Instr.call c.sym]
                  exact List.mem_singleton.mpr rfl))

/-- Selecting any Lin instruction list containing `c.instr` emits `Instr.call c.sym`. -/
private theorem selectCode_call_mem {c : SelectCallCtx} {pc : Nat}
    {code : List (Lin.Instr (Lin.Loc Reg))} {instrs : List Instr}
    (hok : Backend.SelKit.selectCode X64.Sel.kit c.ctx pc code = .ok instrs)
    (hmem : c.instr ∈ code) : Instr.call c.sym ∈ instrs := by
  induction code generalizing pc instrs with
  | nil => cases hmem
  | cons hd tl
    ih =>
    simp only [Backend.SelKit.selectCode, bind, Except.bind, pure, Except.pure] at hok
    cases h1 : Backend.SelKit.selectInstr X64.Sel.kit c.ctx pc hd with
    | error _ =>
      rw [h1] at hok
      cases hok
    | ok c1 =>
      rw [h1] at hok
      dsimp only at hok
      cases h2 : Backend.SelKit.selectCode X64.Sel.kit c.ctx (pc + 1) tl with
      | error _ =>
        rw [h2] at hok
        cases hok
      | ok c2 =>
        rw [h2] at hok
        cases hok
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact List.mem_append_left _ (selectInstr_call_mem h1)
        · exact List.mem_append_right _ (ih h2 htl)

/-- Selecting an allocated function that calls `sym` emits `Instr.call sym`. -/
private theorem select_call_mem {f : Lin.Fn (Lin.Loc Reg)} {instrs : List Instr} {sym : String}
    (hsel : X64.link.kit.select f = .ok instrs) (hsym : sym ∈ Backend.callSyms f.code) :
    Instr.call sym ∈ instrs := by
  obtain ⟨ca, hinstr⟩ := mem_callSyms_exists hsym
  dsimp only [X64.link, X64.target, X64.select] at hsel
  simp only [Backend.SelKit.select, bind, Except.bind, pure, Except.pure] at hsel
  repeat
    first
    | (split at hsel <;> (try contradiction))
    |
      (cases hpc : Backend.SelKit.parallelMove _ _ _ with
        | error _ =>
          rw [hpc] at hsel
          cases hsel
        | ok _ =>
          rw [hpc] at hsel
          dsimp only at hsel)
  cases hsel
  exact
    List.mem_append.mpr
      (.inr (selectCode_call_mem (c := ⟨_, sym, ca.args, ca.dsts, ca.isC⟩) (by assumption) hinstr))

/-- Assembling an instruction list containing `Instr.call sym` produces a relocation for `sym`. -/
private theorem asm_call_reloc {code : List Instr} {asm : AsmOut} {sym : String}
    (hasm : X64.assemble code = .ok asm) (hcall : Instr.call sym ∈ code) :
    ∃ reloc ∈ asm.relocs, reloc.symbol = sym := by
  have hlayout : asm.relocs = X64.AsmOut.expectedRelocs asm code := by
    have hh := X64.assemble_holds code asm hasm
    unfold AsmOut.holds at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.2
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hcall
  refine
    ⟨{ offset := asm.offsets.getD k 0 + 1, symbol := sym, kind := .pc32, addend := -4 }, ?_, rfl⟩
  rw [hlayout]
  unfold X64.AsmOut.expectedRelocs
  rw [List.mem_filterMap]
  exact
    ⟨(Instr.call sym, k), List.mem_iff_getElem.mpr ⟨k, by simp [hk], by simp [hkeq]⟩, by
      simp [relocAt]⟩

/-- Relocation slice witness unpacked from `Backend.FnPlaced.relocs`. This mixes data and
proofs. -/
private structure FnRelocsPiece (obj : Obj.Object) (pfn : Backend.PlacedFn) where
  /-- relocations before `pfn`'s slice -/
  before : List Obj.Reloc
  /-- relocations emitted for `pfn` -/
  own : List Obj.Reloc
  /-- relocations after `pfn`'s slice -/
  after : List Obj.Reloc
  /-- `obj.relocs` splits as `before ++ own ++ after` -/
  objRelocs : obj.relocs = before ++ own ++ after
  /-- `Backend.fnRelocs` maps `pfn`'s relocations to `own` -/
  fnRelocsOk : Backend.fnRelocs obj.symbols pfn = .ok own

/-- `Backend.FnPlaced.relocs` unpacks into `FnRelocsPiece`. -/
private theorem fnRelocsPiece_of {obj : Obj.Object} {pfn : Backend.PlacedFn}
    (h : Backend.FnPlaced X64.link.textLayout obj pfn) : Nonempty (FnRelocsPiece obj pfn) := by
  obtain ⟨before, own, hafter⟩ := h.relocs
  obtain ⟨after, hbody⟩ := hafter
  have ⟨objRelocs, fnRelocsOk, _⟩ := hbody
  exact ⟨⟨before, own, after, objRelocs, fnRelocsOk⟩⟩

/-- Every symbol called by `fn.fn.allocated.code` produces a relocation in `fn.step.unit.object`. -/
private theorem WindowsFn.callSym_in_object {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {sym : String} (hsym : sym ∈ Backend.callSyms fn.fn.allocated.code) :
    ∃ r ∈ fn.step.unit.object.relocs,
      fn.step.unit.object.symbols[r.symbol]?.map (·.name) = some sym := by
  have hemit := fn.stepFacts.facts.emitted
  rw [← fn.stepFacts.object] at hemit
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn X64.link_facts ⟨fn.parts.allocated, fn.step.unit.object, hemit⟩
      (List.mem_of_find?_eq_some (Driver.compiledFn_facts fn.compiled).allocated)
  obtain ⟨pfn, hpfn⟩ := hem.placed
  have hcall := select_call_mem hem.selected hsym
  obtain ⟨reloc, hrelMem, hrelSym⟩ := asm_call_reloc hem.assembled hcall
  rw [← hpfn.asmEq] at hrelMem
  obtain ⟨rp⟩ := fnRelocsPiece_of hpfn.placed
  obtain ⟨posR, hposR⟩ := List.getElem?_of_mem hrelMem
  have hfnRelMap := rp.fnRelocsOk
  unfold Backend.fnRelocs at hfnRelMap
  obtain ⟨objRel, hownAt, hstepOk⟩ := Linker.mapM_ok_getElem? hfnRelMap hposR
  cases hidx : fn.step.unit.object.symbols.findIdx? (·.name == reloc.symbol) with
  | none =>
    rw [hidx] at hstepOk
    cases hstepOk
  | some idx =>
    rw [hidx] at hstepOk
    cases hstepOk
    obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
    refine
      ⟨_, by
        rw [rp.objRelocs]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hownAt)), ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    simpa [hrelSym] using hpred

/-- No Windows runtime service symbol resolves to a C entry in `ctx.prog`. -/
private theorem svc_cCall_none {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) {sym : String}
    {addr : Nat} (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (haddr : (windowsProgram run ctx.peLink).symbolAddr sym = some addr) :
    windowsTarget.cCall (windowsProgram run ctx.peLink).env addr = none := by
  obtain ⟨_, hnum⟩ := windowsService_mem_iff.mp hsvc
  obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ :=
    windows_rtStub_placed (spec := ⟨ctx.objects, ctx.opts, ctx.image, run.config, run.loaded⟩)
      ctx.peLink hnum
  cases Option.some.inj (haddr.symm.trans hrtAddr)
  exact ctx.svcNoC sym hsvc addr (ctx.peLink.userCode_lt_2p64 hplaced.piece) haddr

/-- Any symbol whose resolved address is a C entry is not a Windows runtime service symbol. -/
private theorem not_windowsService_of_cCall {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {sym : String} {addr : Nat} (haddr : (windowsProgram run ctx.peLink).symbolAddr sym = some addr)
    (hcCall : windowsTarget.cCall (windowsProgram run ctx.peLink).env addr ≠ none) :
    windowsService sym = none := by
  cases hs : windowsService sym with
  | none => rfl
  | some _ => exact absurd (svc_cCall_none ctx (windowsService_mem_iff.mpr ⟨_, hs⟩) haddr) hcCall

/-- Folding `max` over pointwise padded upper bounds is bounded by the folded base plus `pad`. -/
private theorem foldr_max_pad {α : Type} (f g : α → Nat) (pad : Nat) :
    ∀ l : List α,
      (∀ x ∈ l, f x ≤ g x + pad) → List.foldr max 0 (l.map f) ≤ List.foldr max 0 (l.map g) + pad
  | [], _ => by simp
  | x :: xs, hl => by
    simp only [List.map_cons, List.foldr_cons]
    exact
      Nat.max_le.mpr
        ⟨Nat.le_trans (hl x List.mem_cons_self) (Nat.add_le_add_right (Nat.le_max_left _ _) _),
          Nat.le_trans (foldr_max_pad f g pad xs fun y hy => hl y (List.mem_cons_of_mem _ hy))
            (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩

/-- Each callee of `fn.fn.allocated.code` has its `windowsProgram.symbolStack` bounded by its
declared stack or `Driver.cStack` plus `winStackPad run.built`. -/
private theorem WindowsFn.calleeStackLe {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {sym : String} (mem : sym ∈ Backend.callSyms fn.fn.allocated.code) :
    ((windowsProgram run ctx.peLink).placementAt fn.addr).symbolStack sym ≤
      ((Core.Decl.find? fn.known sym).map (·.stack)).getD Driver.cStack +
        winStackPad run.built := by
  let program := windowsProgram run ctx.peLink
  cases hfk : Core.Decl.find? fn.known sym with
  | some _ => simpa [hfk, WindowsFn.known] using Nat.le_of_eq (fn.knownDecl hfk).2.stack
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rcases fn.codeCalls sym mem with called | extern | svc
    · have hdef : ∃ d ∈ fn.known, d.name = sym := by
        rcases Driver.checkFnCalls_callees fn.recheck called with early | inSc | ⟨d, hd, hdn⟩
        · rw [List.map_take, fn.rewritten, Link.inlined_names, ← fn.stepFacts.names, ←
            List.map_take] at early
          obtain ⟨d, hm, hn⟩ := List.mem_map.mp early
          exact ⟨d, List.mem_append_left _ hm, hn⟩
        · simp at inSc
        · exact ⟨d, List.mem_append_right _ hd, hdn.1⟩
      obtain ⟨d, hm, hn⟩ := hdef
      exact absurd (by simpa using hn) (List.find?_eq_none.mp hfk d hm)
    · have hc := Driver.cImports_externs fn.stepFacts.cImports ⟨fn.fn.core, fn.coreMem, extern⟩
      have hnotDecl := ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym hc
      have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) sym = none := by
        unfold Core.Decl.find?
        rw [List.find?_eq_none]
        intro d hd heq
        exact hnotDecl (List.mem_map.mpr ⟨d, hd, by simpa using heq⟩)
      have hnotSvc : sym ∉ (Os.windows.serviceCalls.getD []).map Prod.snd := by
        intro hsvc
        obtain ⟨pair, hsite, hsymEq⟩ := List.mem_map.mp extern
        have hsite' : (sym, pair.2) ∈ Lower.externSites fn.fn.core.body := by
          rw [← hsymEq]
          exact hsite
        have hcfn :=
          ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem sym pair.2 hsite'
        obtain ⟨_, isC⟩ := hcfn.entry
        obtain ⟨addr, placed, hcCall⟩ := program.cMeaning_some isC
        have hsvcC := svc_cCall_none ctx hsvc placed
        rw [hcCall] at hsvcC
        cases hsvcC
      change program.symbolStack sym ≤ Driver.cStack + winStackPad run.built
      simp [program, windowsProgram, hnotSvc, hfindNone]
    · by_cases hsb : run.built.stackBound.isSome = true
      · obtain ⟨r, hrMem, hrName⟩ := fn.callSym_in_object mem
        have hstepMem : fn.step.unit ∈ run.units := by
          rw [ctx.compiles.units]
          exact List.mem_map_of_mem (List.mem_of_getElem? fn.stepAt)
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp svc
        have hmemSvc :
          fn.step.unit.object.symbols[r.symbol]?.map (·.name) ∈
            (Os.windows.serviceCalls.getD []).map (fun p => some p.2) := by
          rw [hrName]
          exact List.mem_map.mpr ⟨p, hpMem, congrArg some hpEq⟩
        exact absurd hmemSvc (ctx.wio.noBoundedService hsb fn.step.unit hstepMem r hrMem)
      · have hpad : winStackPad run.built = 120 := by simp [winStackPad, hsb]
        change program.symbolStack sym ≤ Driver.cStack + winStackPad run.built
        rw [hpad]
        simp [program, windowsProgram, svc, Driver.cStack]

/-- The stack required by `fn.fn.allocated` fits within `windowsProgram.symbolStack fn.src.name`. -/
private theorem WindowsFn.stackLe {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) :
    windowsLink.stackNeed ((windowsProgram run ctx.peLink).placementAt fn.addr) fn.fn.allocated ≤
      (windowsProgram run ctx.peLink).symbolStack fn.src.name := by
  let program := windowsProgram run ctx.peLink
  have hfold :=
    foldr_max_pad (program.placementAt fn.addr).symbolStack
      (fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack)
      (winStackPad run.built) (Backend.callSyms fn.fn.allocated.code)
      (fun sym mem => fn.calleeStackLe mem)
  have h1 := Link.declare_stack fn.declared
  have h2 := fn.covers.stack
  have h3 := fn.declFacts.stack
  rw [h1] at h2
  change
    (windowsLink.frameOf fn.fn.allocated).stackBytes +
        List.foldr max 0
          (List.map (fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack)
            (Backend.callSyms fn.fn.allocated.code)) ≤
      fn.decl.stack at h2
  refine
    Nat.le_trans
      (Nat.le_of_eq
        (Link.stackNeed_callSyms windowsLink (program.placementAt fn.addr) fn.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hfold _) 0) ?_)
  rw [Nat.add_zero]
  exact
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
      (Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq h3.symm))

/-- Every function in `fn.step.module` passes both type and borrow checking for `Inline.checked`. -/
private theorem WindowsFn.checked {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) {k : Nat} {f : Core.Fn} (fk : fn.step.module.fns[k]? = some f) :
    Inline.checked .w64 (Link.callableAt fn.step k) f := by
  have hc : (Driver.concreteModule fn.step.imports fn.step.module).fns = fn.step.module.fns :=
    List.filter_eq_self.mpr fn.concrete
  have types :=
    Link.check_module_at fn.stepFacts.facts.checked.1 k f
      (by
        rw [hc]
        exact fk)
  rw [hc] at types
  exact
    ⟨types,
      Link.borrow_module_fn fn.stepFacts.facts.checked.2 f
        (by
          rw [hc]
          exact List.mem_of_getElem? fk)⟩

/-- All Core callees needed to verify `fn`, including pre-inlining and visible inline-body calls. -/
private def WindowsFn.sourceCalls {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) : List String :=
  fn.fn.core.body.callees ++
    (fn.src.body.callees ++
      (Inline.callees (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src).flatMap
        (·.body.callees))

/-- Every symbol in `wfn.sourceCalls` is either an earlier function in the same module or a
non-generic imported declaration. -/
private theorem windows_fn_sourceCalls {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (wfn : WindowsFn ctx) :
    ∀ sym ∈ wfn.sourceCalls,
      sym ∈ (wfn.step.module.fns.take wfn.index).map (·.name) ∨
        ∃ decl ∈ wfn.step.known, decl.name = sym ∧ decl.generic = none := by
  intro sym hsym
  simp only [WindowsFn.sourceCalls, List.mem_append, List.mem_flatMap] at hsym
  rcases hsym with hcal | hsrc | ⟨g, hg, hcal⟩
  · rcases Driver.checkFnCalls_callees wfn.recheck hcal with early | inSc | ⟨d, hd, hdn⟩
    · rw [List.map_take, wfn.rewritten, Link.inlined_names, ← List.map_take] at early
      exact Or.inl early
    · simp at inSc
    · exact Or.inr ⟨d, hd, hdn⟩
  · exact wfn.stepFacts.callees wfn.concrete wfn.index wfn.src wfn.found sym hsrc
  · rcases Link.visible_cases (List.mem_filter.mp hg).1 with ⟨d, hd, hbody⟩ | ⟨e, _, heAt⟩
    · obtain ⟨other, ho, hrest⟩ :=
        Link.checkPublishedCalls_mem wfn.stepFacts.facts.publishedCalls d hd g hbody sym hcal
      exact Or.inr ⟨other, List.mem_append_left _ ho, hrest⟩
    · rcases wfn.stepFacts.callees wfn.concrete e g heAt sym hcal with h | h
      · exact Or.inl (List.map_subset _ (List.take_subset_take_left _ (by omega)) h)
      · exact Or.inr h

/-- Site identifying a source function within a compiled module step. This is data. -/
private structure WindowsFnSite {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) where
  /-- index of `step` in `ctx.steps` -/
  stepIdx : Nat
  /-- compile step containing `srcFn` -/
  step : Link.CompileStep
  /-- intermediate unit parts for `step` -/
  parts : Driver.UnitParts windowsToolchain
  /-- index of `srcFn` in `step.module.fns` -/
  index : Nat
  /-- source Core function -/
  srcFn : Core.Fn

/-- Preconditions for constructing `WindowsFn` at `s`. This is proof-only evidence. -/
private structure WindowsFnSiteReady {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (s : WindowsFnSite ctx) : Prop where
  /-- `s.step` sits at `s.stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[s.stepIdx]? = some s.step
  /-- `Link.StepFacts` witness for `s.step` and `s.parts` -/
  stepFacts : Link.StepFacts windowsToolchain s.step s.parts
  /-- every function in `s.step.module` is concrete -/
  concrete : ∀ g ∈ s.step.module.fns, g.params.isEmpty = true
  /-- `s.srcFn` sits at `s.index` in `s.step.module.fns` -/
  srcAt : s.step.module.fns[s.index]? = some s.srcFn

/-- Lowering, service-lowering, and register-allocation witnesses for one compiled function. This
mixes data and proofs. -/
private structure WindowsFnStages (parts : Driver.UnitParts windowsToolchain)
    (fn : Driver.CompiledFn windowsToolchain) where
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- lowering `fn.core` produces `flatFn` -/
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  /-- service lowering maps `Linearize.fn flatFn` to `servicedFn` -/
  serviced :
    Backend.callServiceFn (Os.windows.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- register allocation maps `servicedFn` to `fn.allocated` -/
  backend : Backend.runFn X64.regConv 64 servicedFn = .ok fn.allocated
  /-- the function's local data block is aligned to `flatFn.dataAlign` -/
  dataAligned :
    ∀ sp,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.dataAddrAt (windowsLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside `fn.allocated.dataBytes` -/
  dataFits : flatFn.dataBytes ≤ fn.allocated.dataBytes

/-- Preconditions for `windows_fn_stages`. This is proof-only evidence. -/
private structure WindowsFnStageReady {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (s : WindowsFnSite ctx) (fn : Driver.CompiledFn windowsToolchain) : Prop where
  /-- site preconditions hold -/
  site : WindowsFnSiteReady s
  /-- `Driver.compiledFn` succeeds with `fn` -/
  compiled : Driver.compiledFn windowsToolchain s.parts s.srcFn = .ok fn
  /-- rewritten function names are distinct -/
  rwNodup : (s.parts.rewritten.fns.map (·.name)).Nodup
  /-- `fn.core` belongs to `s.parts.rewritten.fns` -/
  coreMem : fn.core ∈ s.parts.rewritten.fns
  /-- `fn.core.name` equals `s.srcFn.name` -/
  coreName : fn.core.name = s.srcFn.name

/-- Length and per-index function correspondence extracted from `Backend.run_ok`. This is
proof-only evidence. -/
private structure RunModOut (src : Lin.Module Nat) (dst : Lin.Module (Lin.Loc Reg)) : Prop where
  /-- `dst.fns` has the same length as `src.fns` -/
  len : dst.fns.length = src.fns.length
  /-- each index in `src.fns` maps via `Backend.runFn` to the same index in `dst.fns` -/
  each :
    ∀ (i : Nat) (f : Lin.Fn Nat),
      src.fns[i]? = some f → ∃ f', dst.fns[i]? = some f' ∧ Backend.runFn X64.regConv 64 f = .ok f'

/-- `Backend.run_ok` packages into `RunModOut`. -/
private theorem runMod_of_ok {src : Lin.Module Nat} {dst : Lin.Module (Lin.Loc Reg)}
    (ok : Backend.run X64.regConv 64 src = .ok dst) : RunModOut src dst := by
  have h := Backend.run_ok ok
  constructor <;> simp_all

/-- Length and per-index function correspondence extracted from `Backend.callServices_ok`. This is
proof-only evidence. -/
private structure ServModOut (src dst : Lin.Module Nat) : Prop where
  /-- `dst.fns` has the same length as `src.fns` -/
  len : dst.fns.length = src.fns.length
  /-- each index in `src.fns` maps via `Backend.callServiceFn` to the same index in `dst.fns` -/
  each :
    ∀ (i : Nat) (f : Lin.Fn Nat),
      src.fns[i]? = some f →
        ∃ f',
          dst.fns[i]? = some f' ∧ Backend.callServiceFn (Os.windows.serviceCalls.getD []) f = .ok f'

/-- `Backend.callServices_ok` packages into `ServModOut`. -/
private theorem servMod_of_ok {src dst : Lin.Module Nat}
    (ok : Backend.callServices Os.windows src = .ok dst) : ServModOut src dst := by
  have h := Backend.callServices_ok (table := Os.windows.serviceCalls.getD []) rfl ok
  constructor <;> simp_all

/-- `WindowsFnStageReady` yields `WindowsFnStages` for `fn`. -/
private theorem windows_fn_stages {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    {s : WindowsFnSite ctx} {fn : Driver.CompiledFn windowsToolchain}
    (ready : WindowsFnStageReady s fn) : Nonempty (WindowsFnStages s.parts fn) := by
  have facts := Driver.compiledFn_facts ready.compiled
  obtain ⟨flatModule, servicedMod, ualloc⟩ :=
    windows_allocated_of_compileUnitParts ready.site.stepFacts.partsOk
  have hrun := runMod_of_ok ualloc.allocated
  have hserv := servMod_of_ok ualloc.serviced
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : fn.allocated.name = s.srcFn.name := by
    simpa using List.find?_some facts.allocated
  obtain ⟨pos, allocAt⟩ := List.getElem?_of_mem allocMem
  have posServ : pos < servicedMod.fns.length := by
    rw [← hrun.len]
    exact (List.getElem?_eq_some_iff.mp allocAt).1
  obtain ⟨servFn, servAt, fnRunOk⟩ := hrun.each pos _ (List.getElem?_eq_getElem posServ)
  obtain rfl : fn.allocated = servFn := Option.some.inj (allocAt.symm.trans servAt)
  have posLin : pos < (linearize flatModule).fns.length := by
    rw [← hserv.len]
    exact posServ
  obtain ⟨linFn, linAt, servFnOk⟩ := hserv.each pos _ (List.getElem?_eq_getElem posLin)
  have servEq : servicedMod.fns[pos] = linFn :=
    Option.some.inj ((List.getElem?_eq_getElem posServ).symm.trans linAt)
  have posFlat : pos < flatModule.fns.length := by simpa [linearize] using posLin
  obtain ⟨g, gMem, gLowered⟩ :=
    Linker.mapM_ok_result (Link.lower_fns ualloc.lowered) _ (List.getElem_mem posFlat)
  let runInput : Link.RunFnInput Reg := ⟨X64.regConv, servicedMod.fns[pos], fn.allocated, 64⟩
  have gIsCore : g = fn.core :=
    Link.eq_of_key ready.rwNodup gMem ready.coreMem
      (by
        rw [← Link.lowerFn_name gLowered,
          (by simp [linearize, Linearize.fn] :
            flatModule.fns[pos].name = (linearize flatModule).fns[pos].name),
          ← Backend.callServiceFn_name servFnOk, ← servEq]
        simpa [ready.coreName, ← allocName] using (Link.runFn_keeps runInput fnRunOk).1.symm)
  subst gIsCore
  exact
    ⟨{  flatFn := flatModule.fns[pos]
        servicedFn := linFn
        lowered := gLowered
        serviced := by simpa [linearize, Os.windows] using servFnOk
        backend := by
          rw [← servEq]
          exact fnRunOk
        dataAligned := fun sp hsp =>
          Link.dataAddrAt_aligned _ hsp
            (Link.checkDataAlign_mem ualloc.aligned _ (List.getElem_mem posFlat))
        dataFits := by
          show flatModule.fns[pos].dataBytes ≤ fn.allocated.dataBytes
          rw [(Link.runFn_keeps runInput fnRunOk).2]
          dsimp only [runInput]
          rw [servEq, Backend.callServiceFn_dataBytes servFnOk]
          simp [linearize, Linearize.fn] }⟩

/-- Distinct-name and inlining facts for a concrete module step. This is proof-only evidence. -/
private structure WindowsStepNodup {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (s : WindowsFnSite ctx) : Prop where
  /-- source module function names are distinct -/
  nodupModule : (s.step.module.fns.map (·.name)).Nodup
  /-- `s.parts.rewritten.fns` equals `Link.inlined` of `s.step.module.fns` -/
  rewritten : s.parts.rewritten.fns = Link.inlined s.step.imports s.step.module.fns
  /-- rewritten module function names are distinct -/
  rwNodup : (s.parts.rewritten.fns.map (·.name)).Nodup

/-- `WindowsFnSiteReady` yields `WindowsStepNodup` for `s`. -/
private theorem windows_step_nodup {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {s : WindowsFnSite ctx} (ready : WindowsFnSiteReady s) : WindowsStepNodup s := by
  have unitNodup : (s.step.unit.interface.exports.map (·.name)).Nodup := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_of_getElem? ready.stepAt)
    have hnd : (Link.declaredSymbols ((pre ++ s.step :: post).map (·.unit))).Nodup := by
      rw [← hsplit, ← ctx.compiles.units]
      exact ctx.nodup
    simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.1.elim fun hunit _ => hunit
  have nodupModule : (s.step.module.fns.map (·.name)).Nodup := by
    rw [← ready.stepFacts.names]
    exact unitNodup
  have hrew : s.parts.rewritten.fns = Link.inlined s.step.imports s.step.module.fns := by
    rw [ready.stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, Link.inlined,
      List.filter_eq_self.mpr ready.concrete]
    rfl
  exact
    ⟨nodupModule, hrew, by
      rw [hrew, Link.inlined_names]
      exact nodupModule⟩

/-- Placed-function emission facts connecting `st` to `WindowsFlatCompiled` at `addr`. This is
proof-only evidence. -/
private structure WindowsFnPlacedOut {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {s : WindowsFnSite ctx} {fn : Driver.CompiledFn windowsToolchain}
    (st : WindowsFnStages s.parts fn) (addr : Nat) : Prop where
  /-- `st.flatFn` compiles to placed code at `addr` -/
  flatCompiled :
    WindowsFlatCompiled st.flatFn st.servicedFn fn.allocated
      ((windowsProgram run ctx.peLink).placementAt addr)
  /-- `s.srcFn.name` resolves to `addr` in `windowsProgram` -/
  placed : (windowsProgram run ctx.peLink).symbolAddr s.srcFn.name = some addr

/-- The emitted code for `fn` sits inside `ctx.peLink` and satisfies `WindowsFnPlacedOut`. -/
private theorem windows_fn_placed {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    {s : WindowsFnSite ctx} {fn : Driver.CompiledFn windowsToolchain}
    (ready : WindowsFnStageReady s fn) (st : WindowsFnStages s.parts fn) :
    ∃ addr, WindowsFnPlacedOut ctx st addr := by
  let program := windowsProgram run ctx.peLink
  have allocMem := List.mem_of_find?_eq_some (Driver.compiledFn_facts ready.compiled).allocated
  have allocName : fn.allocated.name = s.srcFn.name := by
    simpa using List.find?_some (Driver.compiledFn_facts ready.compiled).allocated
  have hemit := ready.site.stepFacts.facts.emitted
  rw [← ready.site.stepFacts.object] at hemit
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn X64.link_facts ⟨s.parts.allocated, s.step.unit.object, hemit⟩ allocMem
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨_, hposObj⟩ := ctx.objAt ready.site.stepAt
  obtain ⟨addr, bytes, hpl⟩ :=
    ctx.peLink.fn_placed_user hposObj hpfn.placed fun r hr => by
      rw [hpfn.asmEq] at hr ⊢
      exact X64.link_facts.relocs instrs asm hem.assembled r hr
  exact
    ⟨addr,
      { flatCompiled :=
          { serviced := st.serviced
            backend := st.backend
            emitted :=
              ⟨⟨instrs, asm, bytes⟩,
                { selected := hem.selected
                  assembled := hem.assembled
                  aligned := Nat.dvd_iff_mod_eq_zero.mp hpl.aligned
                  patched := by
                    change patchedBytes _ _ = _
                    rw [X64.patchedBytes_eq (program.placementAt addr) hem.assembled, ← hpfn.asmEq]
                    exact hpl.patched (program.placementAt addr) rfl rfl
                  piece := hpl.piece }⟩ }
        placed := by
          change ctx.peLink.link.symbolAddr s.srcFn.name = some addr
          have hsym := hpl.symbolAddr
          rwa [hpfn.nameEq, allocName] at hsym }⟩

/-- `WindowsFnSiteReady` yields `WindowsFn` and its `sourceCalls` invariant at `s`. -/
private theorem windows_fn_at {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {s : WindowsFnSite ctx} (ready : WindowsFnSiteReady s) :
    ∃ fn : WindowsFn ctx,
      fn.src = s.srcFn ∧
        ∀ sym ∈ fn.sourceCalls,
          sym ∈ (s.step.module.fns.take s.index).map (·.name) ∨
            ∃ decl ∈ s.step.known, decl.name = sym ∧ decl.generic = none := by
  have hnd := windows_step_nodup ctx ready
  obtain ⟨sd⟩ :=
    step_declared_out (r := ⟨s.step, s.parts, s.index, s.srcFn⟩) ready.stepFacts ready.srcAt
      (ready.concrete s.srcFn (List.mem_of_getElem? ready.srcAt))
  have rewAt :
    s.parts.rewritten.fns[s.index]? =
      some (Link.inlinedAt s.step.imports s.step.module.fns s.index s.srcFn) := by
    simp [hnd.rewritten, Link.inlined, List.getElem?_mapIdx, ready.srcAt]
  have hcore : sd.fn.core = Link.inlinedAt s.step.imports s.step.module.fns s.index s.srcFn := by
    have h :=
      Link.find?_key (test := (·.name == s.srcFn.name))
        ⟨Core.Fn.name, hnd.rwNodup, List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts sd.compiled).core] at h
    exact Option.some.inj h
  have coreName : sd.fn.core.name = s.srcFn.name := by
    rw [hcore]
    rfl
  have coreMem : sd.fn.core ∈ s.parts.rewritten.fns :=
    List.mem_of_getElem?
      (by
        rw [← hcore] at rewAt
        exact rewAt)
  have stageReady : WindowsFnStageReady s sd.fn :=
    ⟨ready, sd.compiled, hnd.rwNodup, coreMem, coreName⟩
  obtain ⟨st⟩ := windows_fn_stages stageReady
  obtain ⟨addr, hpl⟩ := windows_fn_placed stageReady st
  obtain ⟨declName, -, -⟩ := Driver.declare_name sd.declared
  let wfn : WindowsFn ctx :=
    { stepIdx := s.stepIdx, step := s.step, parts := s.parts, index := s.index, src := s.srcFn,
      fn := sd.fn, own := sd.own, decl := sd.decl, flatFn := st.flatFn, servicedFn := st.servicedFn,
      addr, stepAt := ready.stepAt, stepFacts := ready.stepFacts, concrete := ready.concrete,
      nodupModule := hnd.nodupModule, found := ready.srcAt, compiled := sd.compiled,
      exported := sd.exported, declared := sd.declared, covers := sd.covers, core := hcore,
      lowered := st.lowered, coreMem, rewritten := hnd.rewritten, flatCompiled := hpl.flatCompiled,
      placed := hpl.placed,
      inDecls := by
        have h :=
          List.mem_map_of_mem (f := Core.Decl.name)
            (step_decl_in_exports ctx.compiles (List.mem_of_getElem? ready.stepAt)
              (List.mem_append_left _ (List.mem_of_getElem? sd.exported)))
        rwa [sd.covers.name, declName, coreName] at h,
      dataAligned := st.dataAligned, dataFits := st.dataFits }
  exact ⟨wfn, rfl, windows_fn_sourceCalls wfn⟩

/-- Narrowed program view for verifying callees of a single `WindowsFn`. This mixes data and
proofs. -/
private structure WindowsNarrow {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) where
  /-- the function whose callees are being verified -/
  fn : WindowsFn ctx
  /-- narrowed Core environment -/
  core' : Core.Env
  /-- narrowed per-symbol step cost map -/
  cost' : String → Option Nat

/-- Shorthand for the narrowed `Link.ProgramCode` of `n`. -/
private abbrev WindowsNarrow.prog {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) :=
  (windowsProgram run ctx.peLink).narrow n.core' n.cost'

/-- Classification of a call symbol inside an allocated Windows function. -/
private inductive WindowsCallKind {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (sym : String) : Prop where
  |
  user (decl : Core.Decl) (hdm : decl ∈ CompiledUnit.exports run.units) (hdn : decl.name = sym)
    (hreal : n.prog.Realises sym)
    (hhid :
      n.fn.fn.allocated.hiddenCalls.contains sym = (windowsProgram run ctx.peLink).hiddenResult sym)
  |
  extern (sig : Core.Sig) (hcfn : (windowsProgram run ctx.peLink).CFn sym sig)
    (hhid : n.fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig)
  |
  service (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (hcost : ∀ c, n.cost' sym = some c → 30 ≤ c)

/-- Every symbol called by `n.fn.fn.allocated.code` falls into `WindowsCallKind`. -/
private theorem windows_fn_codeSyms {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (hNarReal : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms n.fn.fn.allocated.code → ∀ c, n.cost' sym = some c → 30 ≤ c)
    (hHiddenEq : n.fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 n.fn.fn.core.body) :
    ∀ sym ∈ Backend.callSyms n.fn.fn.allocated.code, WindowsCallKind n sym := by
  let program := windowsProgram run ctx.peLink
  have hExtCFn := ctx.extCFn n.fn.stepAt n.fn.stepFacts.partsOk n.fn.fn.core n.fn.coreMem
  intro sym hsym
  rcases n.fn.codeCalls sym hsym with called | extern | svc
  · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
    obtain ⟨decl, hdm, hdn⟩ := n.fn.declMem sym sig site
    refine .user decl hdm hdn (hNarReal sym called) ?_
    rw [hHiddenEq, Link.ProgramCode.hiddenResult, n.fn.callSigs sym sig site, Option.any_some]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inl ⟨sig, site, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', hh⟩ | ⟨sig', site', -⟩
    · rwa [Option.some.inj
          ((n.fn.callSigs sym sig' site').symm.trans (n.fn.callSigs sym sig site))] at
        hh
    · have hc :=
        Driver.cImports_externs n.fn.stepFacts.cImports
          ⟨n.fn.fn.core, n.fn.coreMem, List.mem_map.mpr ⟨(_, sig'), site', rfl⟩⟩
      have hnotDecl := ctx.notDeclOfCImp n.fn.step (List.mem_of_getElem? n.fn.stepAt) sym hc
      rw [← hdn] at hnotDecl
      exact absurd (List.mem_map_of_mem (f := Core.Decl.name) hdm) hnotDecl
  · obtain ⟨pair, site, hsymEq⟩ := List.mem_map.mp extern
    have site' : (sym, pair.2) ∈ Lower.externSites n.fn.fn.core.body := by
      rw [← hsymEq]
      exact site
    have hcfn := hExtCFn sym pair.2 site'
    have hnotDecl :=
      ctx.notDeclOfCImp n.fn.step (List.mem_of_getElem? n.fn.stepAt) sym
        (Driver.cImports_externs n.fn.stepFacts.cImports ⟨n.fn.fn.core, n.fn.coreMem, extern⟩)
    refine .extern pair.2 hcfn ?_
    rw [hHiddenEq]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inr ⟨pair.2, site', h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site'', -⟩ | ⟨sig', site'', hh⟩
    · obtain ⟨decl, hdm, rfl⟩ := n.fn.declMem sym sig' site''
      exact absurd (List.mem_map_of_mem hdm) hnotDecl
    · obtain ⟨_, isC⟩ := hcfn.entry
      obtain ⟨addr, placed, -⟩ := program.cMeaning_some isC
      have h1 := X64.link_facts.cHidden_made program.env.1 addr sym pair.2 (hcfn.made addr placed)
      have h2 :=
        X64.link_facts.cHidden_made program.env.1 addr sym sig'
          ((hExtCFn sym sig' site'').made addr placed)
      have heq : Lower.Convention.hiddenOf .w64 pair.2 = Lower.Convention.hiddenOf .w64 sig' :=
        h1.symm.trans h2
      rwa [heq]
  · exact .service svc (hSvcCost sym svc hsym)

/-- Preconditions for realising a Windows runtime service stub callee. This is proof-only
evidence. -/
private structure WindowsServiceCalleeReady {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (sym : String) (addr : Nat) : Prop where
  /-- `sym` is one of the Windows runtime service symbols -/
  svc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd
  /-- any step bound in `n.cost' sym` is at least 30 -/
  costPos : ∀ c, n.cost' sym = some c → 30 ≤ c
  /-- `sym` resolves to `addr` -/
  addrAt : ((windowsProgram run ctx.peLink).placementAt n.fn.addr).symbolAddr sym = some addr
  /-- `sym` does not use hidden-result convention -/
  notHid : sym ∉ n.fn.fn.allocated.hiddenCalls

/-- Symbol name, entry address, and Linux syscall number for a Windows runtime stub. This is
data. -/
private structure WindowsStubInfo where
  /-- runtime service symbol name -/
  sym : String
  /-- linked entry address of the stub -/
  addr : Nat
  /-- Linux syscall number, `0`, `1`, or `60` -/
  svcNum : Nat

/-- A placed runtime stub inside `windowsProgram` satisfies `ServiceStubReady`. -/
private theorem windows_service_stub_ready {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) {info : WindowsStubInfo}
    (hsvc : info.sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (hplaced :
      RuntimeStubPlaced (windowsProgram run ctx.peLink).env.2 ctx.peLink.userCode
        { code := ctx.peLink.userCode
          codeBase := info.addr
          symbolAddr := fun s =>
            if Pe.kernel32Imports.any (·.symbol == s) then ctx.peLink.link.symbolAddr s else none
          symbolStack := fun _ => 0 } info.svcNum) :
    ServiceStubReady
      { env := (windowsProgram run ctx.peLink).env.1
        loaded := (windowsProgram run ctx.peLink).env.2
        code := ctx.peLink.userCode
        rtPlacement :=
          { code := ctx.peLink.userCode
            codeBase := info.addr
            symbolAddr := fun s =>
              if Pe.kernel32Imports.any (·.symbol == s) then ctx.peLink.link.symbolAddr s else none
            symbolStack := fun _ => 0 }
        number := info.svcNum
        calls := n.prog.calls
        need := ((windowsProgram run ctx.peLink).placementAt n.fn.addr).symbolStack info.sym
        placed := hplaced } := by
  let program := windowsProgram run ctx.peLink
  have himp64 : ∀ i ∈ run.loaded.imports, i.entry < 2 ^ 64 := fun i hi => by
    obtain ⟨_, _, hbound47⟩ := ctx.peLink.imports_bounds
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi
    have hb := ctx.peLink.import_entry_le hk
    rw [← hkeq]
    omega
  have hstdEq : (program.env).2.stdHandles = run.config.stdHandles := by
    change run.loaded.stdHandles = run.config.stdHandles
    rw [ctx.peLink.loadedIs]
    unfold Loader.Loaded.ofImage Loader.Loaded.ofSegments
    simp
    split <;> rfl
  refine
    { syscalls := rfl
      handles :=
        ⟨ctx.peLink.stdHandlesOk.1, ctx.peLink.stdHandlesOk.2, fun h hh =>
          ctx.wio.handles64 h (by rwa [← hstdEq])⟩
      imp64 := himp64
      oracle32 := fun w c hc => ctx.wio.oracleResult w c hc
      noC := fun s a hsa => by
        have hc :=
          ctx.impNoC { symbol := s, entry := a }
            (List.mem_of_find?_eq_some (hplaced.thunks s a hsa))
        change
          Option.map (cCallMeaning program.env.1.oracle)
              (program.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat)) =
            none at hc
        cases hf : program.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat) with
        | none => rfl
        | some _ =>
          rw [hf] at hc
          cases hc
      needGe := by simp [windowsProgram, hsvc] }

/-- Unpacked realisation witness returned by `callServiceStub_realises`. This is proof-only
evidence. -/
private structure StubRealiseOut (stepOk exitOk spOk boundOk : Prop) : Prop where
  /-- execution reaches the final state -/
  stepN : stepOk
  /-- execution returns cleanly or exits early -/
  exitOrEarly : exitOk
  /-- stack pointer stays inside the call frame -/
  spWithin : spOk
  /-- step count obeys the 30-step stub bound -/
  bound : boundOk

/-- The four conjuncts of `callServiceStub_realises` unpack into `StubRealiseOut`. -/
private theorem stubRealiseOut_of {stepOk exitOk spOk boundOk : Prop}
    (h : stepOk ∧ exitOk ∧ spOk ∧ boundOk) : StubRealiseOut stepOk exitOk spOk boundOk := by
  constructor <;> simp_all

/-- A Windows runtime service stub satisfies `windowsTarget.RealisesWithin` at its linked
address. -/
private theorem windows_fn_service_callee_ok {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) {sym : String} {addr : Nat}
    (ready : WindowsServiceCalleeReady n sym addr) :
    windowsTarget.RealisesWithin n.prog.env
      ((windowsProgram run ctx.peLink).placementAt n.fn.addr).code addr
      (((windowsProgram run ctx.peLink).placementAt n.fn.addr).symbolStack sym)
      (n.fn.fn.allocated.hiddenCalls.contains sym) (n.cost' sym)
      (fun _ _ w a m o =>
        windowsServiceCalls (windowsTarget.oracle n.prog.env) n.prog.calls sym w a m = some o) := by
  let program := windowsProgram run ctx.peLink
  obtain ⟨svcNum, hsvcEq⟩ := windowsService_mem_iff.mp ready.svc
  obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ :=
    windows_rtStub_placed (spec := ⟨ctx.objects, ctx.opts, ctx.image, run.config, run.loaded⟩)
      ctx.peLink hsvcEq
  obtain rfl : addr = rtAddr := Option.some.inj (ready.addrAt.symm.trans hrtAddr)
  rw [show n.fn.fn.allocated.hiddenCalls.contains sym = false by simp [ready.notHid]]
  have hsymPlaced : hplaced.symbol = sym := by
    have hs := hplaced.service
    rcases windowsService_cases hsvcEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (Option.some.inj hs).symm
  have hstub :=
    callServiceStub_realises
      (windows_service_stub_ready n (info := ⟨sym, addr, svcNum⟩) ready.svc hplaced)
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  obtain ⟨steps, final, hres⟩ :=
    hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef
      (by
        rw [hsymPlaced]
        simpa [Link.ProgramCode.narrow, windowsTarget, X64.target] using hmean)
  have sr := stubRealiseOut_of hres
  have hbound : steps ≤ 30 := sr.bound 30 rfl
  exact
    ⟨steps, final, sr.stepN, sr.exitOrEarly, sr.spWithin, fun b hb =>
      Nat.le_trans hbound (ready.costPos b hb)⟩

/-- Preconditions for `windows_fn_callee_ok`. This is proof-only evidence. -/
private structure WindowsCalleeReady {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (sym : String) (addr : Nat) : Prop where
  /-- classification of `sym` as a user, extern, or service callee -/
  kind : WindowsCallKind n sym
  /-- `sym` resolves to `addr` -/
  addrAt : ((windowsProgram run ctx.peLink).placementAt n.fn.addr).symbolAddr sym = some addr
  /-- no C entry sits at `addr` -/
  noCEntry : windowsTarget.cCall n.prog.env addr = none
  /-- service symbols have no hidden-result convention and satisfy minimum stack room -/
  impAllowed :
    ∀ s ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      s ∉ n.fn.fn.allocated.hiddenCalls ∧
        windowsTarget.retBytes ≤ (windowsProgram run ctx.peLink).symbolStack s

/-- Any non-C-entry callee classified by `WindowsCallKind` satisfies `windowsTarget.RealisesWithin`. -/
private theorem windows_fn_callee_ok {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) {sym : String} {addr : Nat} (ready : WindowsCalleeReady n sym addr) :
    windowsTarget.RealisesWithin n.prog.env
      ((windowsProgram run ctx.peLink).placementAt n.fn.addr).code addr
      (((windowsProgram run ctx.peLink).placementAt n.fn.addr).symbolStack sym)
      (n.fn.fn.allocated.hiddenCalls.contains sym) (n.cost' sym)
      (fun _ _ w a m o =>
        windowsServiceCalls (windowsTarget.oracle n.prog.env) n.prog.calls sym w a m = some o) := by
  cases ready.kind with
  | user decl hdm hdn hreal hhid =>
    subst hdn
    erw [windowsServiceCalls_eq_self
        (windowsService_none_of_not_mem (ctx.wio.noServiceDecls decl hdm))]
    have hrw := hreal.code addr (by simpa [Link.ProgramCode.narrow] using ready.addrAt)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    have hh1 :
      (n.prog.site addr decl.name).hiddenResult =
        n.fn.fn.allocated.hiddenCalls.contains decl.name :=
      hhid.symm
    rw [← hh1] at hentryOk
    exact hrw entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  | extern _ hcfn _ =>
    obtain ⟨_, hcEntry, _⟩ := hcfn.made addr ready.addrAt
    have hcCall : windowsTarget.cCall n.prog.env addr ≠ none := by
      change Option.map _ (cEntryAt _ _) ≠ none
      rw [hcEntry]
      simp
    exact absurd ready.noCEntry hcCall
  | service hsvc hcostPos =>
    exact
      windows_fn_service_callee_ok n ⟨hsvc, hcostPos, ready.addrAt, (ready.impAllowed sym hsvc).1⟩

/-- Service symbols have no hidden-result convention and satisfy the minimum stack room. -/
private theorem windows_fn_service_allowed {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body) :
    ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.fn.allocated.hiddenCalls ∧
        windowsTarget.retBytes ≤ (windowsProgram run ctx.peLink).symbolStack sym := by
  let program := windowsProgram run ctx.peLink
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  intro sym hsvc
  refine ⟨fun hmem => ?_, by simp [windowsProgram, hsvc, windowsTarget, X64.target]⟩
  rw [hHiddenEq] at hmem
  rcases Link.FnBuild.mem_hiddenCalls.mp (List.contains_iff_mem.mpr hmem) with ⟨sig, site, -⟩ |
    ⟨sig, site, -⟩
  · obtain ⟨decl, hdm, rfl⟩ := fn.declMem sym sig site
    exact ctx.wio.noServiceDecls decl hdm hsvc
  · obtain ⟨_, isC⟩ := (hExtCFn sym sig site).entry
    obtain ⟨addr, placed, hc⟩ := program.cMeaning_some isC
    have hsvcC := svc_cCall_none ctx hsvc placed
    rw [hc] at hsvcC
    cases hsvcC

/-- Every call in `windowsServiceCalls` for a classified callee appends to `world` and preserves
memory regions. -/
private theorem windows_fn_call_appends_regions {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) {sym : String} (hkind : WindowsCallKind n sym) :
    ∀ world args mem outcome,
      windowsServiceCalls (windowsTarget.oracle (windowsProgram run ctx.peLink).env) n.prog.calls
            sym world args mem =
          some outcome →
        world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  let program := windowsProgram run ctx.peLink
  intro world args mem outcome hcall
  cases hkind with
  | user decl hdm hdn hreal _ =>
    subst hdn
    erw [windowsServiceCalls_eq_self
        (windowsService_none_of_not_mem (ctx.wio.noServiceDecls decl hdm)),
      n.prog.calls_of_noC hreal.noC] at hcall
    exact
      ⟨Link.canonicalCalls_appends (width := windowsLink.width)
          ⟨n.prog.core, n.prog.sigs, decl.name, world, args, mem⟩ hcall,
        Link.canonicalCalls_keepsRegions (width := windowsLink.width)
          ⟨n.prog.core, n.prog.sigs, decl.name, world, args, mem⟩ hcall⟩
  | extern _ hcfn _ =>
    obtain ⟨meaning, isC⟩ := hcfn.entry
    obtain ⟨addr, placed, hcCall⟩ := program.cMeaning_some isC
    have hcCall' : windowsTarget.cCall (windowsProgram run ctx.peLink).env addr = some meaning :=
      hcCall
    have hnotSvc := not_windowsService_of_cCall ctx placed (by simp [hcCall'])
    erw [windowsServiceCalls_eq_self hnotSvc] at hcall
    have isC' : n.prog.cMeaning sym = some meaning := isC
    erw [Link.ProgramCode.calls, isC'] at hcall
    exact
      ⟨X64.link_facts.cCall_appends program.env.1 addr meaning hcCall world args mem outcome hcall,
        X64.link_facts.cCall_keepsRegions program.env.1 addr meaning hcCall world args mem outcome
          hcall⟩
  | service hsvc _ =>
    obtain ⟨num, hs⟩ := windowsService_mem_iff.mp hsvc
    unfold windowsServiceCalls at hcall
    rw [hs] at hcall
    dsimp only at hcall
    split at hcall
    · split at hcall
      · exact perform_appends_regions hcall
      · cases hcall
    · cases hcall

/-- All callees in `n.fn.fn.allocated.code` satisfy `windowsTarget.CalleesWithin`. -/
private theorem windows_fn_callees_realise {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (hNarReal : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms n.fn.fn.allocated.code → ∀ c, n.cost' sym = some c → 30 ≤ c) :
    windowsTarget.CalleesWithin n.prog.env ((windowsProgram run ctx.peLink).placementAt n.fn.addr)
      (windowsServiceCalls (windowsTarget.oracle n.prog.env) n.prog.calls) n.cost'
      (Backend.callSyms n.fn.fn.allocated.code) n.fn.fn.allocated.hiddenCalls := by
  let program := windowsProgram run ctx.peLink
  have hHiddenEq : n.fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 n.fn.fn.core.body :=
    (Link.runFn_hidden (R := Reg) ⟨X64.regConv, n.fn.servicedFn, n.fn.fn.allocated, 64⟩
          n.fn.flatCompiled.backend).2.trans
      ((Backend.callServiceFn_hiddenCalls n.fn.flatCompiled.serviced).trans
        (Link.lowerFn_hidden n.fn.lowered).2)
  have hCodeSyms := windows_fn_codeSyms n hNarReal hSvcCost hHiddenEq
  have hImpAllowed := windows_fn_service_allowed n.fn hHiddenEq
  refine
    ⟨fun sym hsym _ haddr hnoCEntry =>
      windows_fn_callee_ok n ⟨hCodeSyms sym hsym, haddr, hnoCEntry, hImpAllowed⟩, ?_,
      fun s hs w a m o hc => (windows_fn_call_appends_regions n (hCodeSyms s hs) w a m o hc).1,
      fun s hs w a m o hc => (windows_fn_call_appends_regions n (hCodeSyms s hs) w a m o hc).2, ?_,
      ?_⟩
  · intro sym hsym addr meaning haddr hcCall world args mem outcome hcall
    cases hCodeSyms sym hsym with
    | user _ _ _ hreal
      _ =>
      rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall
      cases hcCall
    | extern _ _
      _ =>
      erw [windowsServiceCalls_eq_self
          (not_windowsService_of_cCall ctx haddr (by simp [hcCall]))] at hcall
      have hcMean : n.prog.cMeaning sym = some meaning := by
        unfold Link.ProgramCode.cMeaning
        have haddr' : program.symbolAddr sym = some addr := haddr
        rw [haddr', Option.bind_some]
        exact hcCall
      rw [Link.ProgramCode.calls, hcMean] at hcall
      exact hcall
    | service hsvc _ =>
      have hnone := svc_cCall_none ctx hsvc haddr
      rw [hcCall] at hnone
      cases hnone
  · intro sym hsym addr _w _a _m _o haddr _hc
    cases hCodeSyms sym hsym with
    | user _ _ _ hreal _ =>
      exact hreal.stackRoom addr (by simpa [Link.ProgramCode.narrow] using haddr)
    | extern _ hcfn _ => exact hcfn.stackRoom
    | service hsvc _ => exact (hImpAllowed sym hsvc).2
  · intro _ sym hsym addr haddr hcCall
    cases hCodeSyms sym hsym with
    | user _ _ _ hreal
      _ =>
      rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall
      simp at hcCall
    | extern sig hcfn hhid =>
      rw [hhid]
      exact
        (Bool.eq_iff_iff.mp
            (X64.link_facts.cHidden_made program.env.1 addr sym sig (hcfn.made addr haddr))).symm
    | service hsvc _ => simp [svc_cCall_none ctx hsvc haddr] at hcCall

/-- The `WindowsCoreSite` associated with `n`. -/
private def WindowsNarrow.coreSite {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) : WindowsCoreSite :=
  { core := n.prog.coreCtx
    fn := n.fn.fn.core
    flatFn := n.fn.flatFn
    servicedFn := n.fn.servicedFn
    allocated := n.fn.fn.allocated
    env := (windowsProgram run ctx.peLink).env
    placement := (windowsProgram run ctx.peLink).placementAt n.fn.addr
    calls := n.prog.calls }

/-- Extern calls inside `n.fn.fn.core` satisfy `Lower.Premises.externs`. -/
private theorem windows_fn_lower_externs {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (free : Nat → Bool) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.externSites n.fn.fn.core.body →
        Lower.RealisesC .w64 free sig
          (fun vals world => n.prog.coreCtx.callExtern (.cfn sym) sig vals world)
          fun world words mem out =>
          (Link.flatCtx windowsLink (windowsProgram run ctx.peLink).env
                  (windowsServiceCalls (windowsTarget.oracle (windowsProgram run ctx.peLink).env)
                    n.prog.calls)).env
              sym world (words.map (BitVec.ofNat 64)) mem =
            some out := by
  intro sym sig member
  have hcfn :=
    ctx.extCFn n.fn.stepAt n.fn.stepFacts.partsOk n.fn.fn.core n.fn.coreMem sym sig member
  obtain ⟨meaning, isC⟩ := hcfn.entry
  obtain ⟨addr, placed, hcCall⟩ := (windowsProgram run ctx.peLink).cMeaning_some isC
  intro conv convOk vals world r words mem fits represents free' called
  obtain ⟨out, hraw, reps⟩ :=
    hcfn.agrees meaning isC _ conv convOk vals world r words mem fits represents free' called
  obtain ⟨raw, ran, rfl⟩ := hraw
  have isC' : n.prog.cMeaning sym = some meaning := isC
  refine ⟨_, ⟨raw, ?_, rfl⟩, reps⟩
  dsimp only [Link.flatCtx]
  have hc : n.prog.calls sym = meaning := by
    unfold Link.ProgramCode.calls
    erw [isC']
  have hcCall' : windowsTarget.cCall (windowsProgram run ctx.peLink).env addr = some meaning :=
    hcCall
  have hsvcEq :=
    windowsServiceCalls_eq_self (calls := n.prog.calls) (oracle :=
      windowsTarget.oracle (windowsProgram run ctx.peLink).env)
      (not_windowsService_of_cCall ctx placed (by simp [hcCall']))
  erw [hsvcEq, hc]
  change meaning world (List.map (BitVec.ofNat windowsTarget.wordBits) words) mem = some raw
  exact ran

/-- `n.coreSite` satisfies `WindowsCoreCompiled` once all Core callees are realised. -/
private theorem windows_fn_coreCompiled {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) (hCallees : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym) :
    WindowsCoreCompiled n.coreSite :=
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem n.fn.stepFacts.facts.rechecked _ n.fn.coreMem)
  { lowered := n.fn.lowered
    compiled := n.fn.flatCompiled
    premises := fun sp aligned room noWrap =>
      { sameWidth := rfl
        sameOracle := rfl
        placed :=
          ⟨n.fn.dataAligned sp aligned, fun _ above below =>
            Link.dataBlock_in_callStack
              ⟨windowsLink.frameOf n.fn.fn.allocated, sp,
                windowsLink.stackNeed (n.coreSite.placement) n.fn.fn.allocated,
                Link.stackBytes_le_stackNeed windowsLink _ n.fn.fn.allocated, room⟩
              above
              (by
                dsimp only [WindowsNarrow.coreSite] at above below ⊢
                have hfits :
                  n.fn.flatFn.dataBytes ≤ (windowsTarget.frameOf n.fn.fn.allocated).dataBytes :=
                  n.fn.dataFits
                omega),
            Nat.le_trans
              (Nat.add_le_add_left
                (by
                  have hfits :
                    n.fn.flatFn.dataBytes ≤ (windowsLink.frameOf n.fn.fn.allocated).dataBytes :=
                    n.fn.dataFits
                  exact hfits)
                _)
              (Link.dataBlock_below
                ⟨windowsLink.frameOf n.fn.fn.allocated, sp,
                  windowsLink.stackNeed (n.coreSite.placement) n.fn.fn.allocated,
                  Link.stackBytes_le_stackNeed windowsLink _ n.fn.fn.allocated, room⟩
                noWrap)⟩
        callees := fun sym sig member => by
          obtain ⟨decl, hdm, rfl⟩ := n.fn.declMem sym sig member
          have callee := hCallees decl.name (Driver.mem_callees_of_callSites member)
          have hnotSvc : decl.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd :=
            ctx.wio.noServiceDecls decl hdm
          exact
            (Link.canonical_realises
                  ⟨n.prog.core, (windowsProgram run ctx.peLink).sigs, decl.name,
                    n.fn.callSigs decl.name sig member,
                    (callee.typed sig (n.fn.callSigs decl.name sig member)).representable
                      windowsLink.width⟩
                  callee.appends _).flat
              fun world _ mem out called => by
              show
                windowsServiceCalls (windowsTarget.oracle (windowsProgram run ctx.peLink).env)
                    n.prog.calls decl.name world _ mem =
                  some out
              erw [windowsServiceCalls_eq_self (windowsService_none_of_not_mem hnotSvc),
                n.prog.calls_of_noC callee.noC]
              exact called
        externs := windows_fn_lower_externs n _
        syscalls := fun n' sig hs => Driver.linuxAgrees_sound (hCoreRec.2 n' sig hs)
        checked := hCoreRec.1
        calleesRefFree := fun sym member => (hCallees sym member).refFree } }

/-- Witness locating a declaration exported by an earlier step `j < stepIdx`. This mixes data and
proofs. -/
private structure StepInTakeOut {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) (stepIdx : Nat)
    (decl : Core.Decl) where
  /-- index of the earlier step -/
  j : Nat
  /-- earlier compile step -/
  step : Link.CompileStep
  /-- `j` precedes `stepIdx` -/
  lt : j < stepIdx
  /-- `step` sits at `j` in `ctx.steps` -/
  stepAt : ctx.steps[j]? = some step
  /-- `decl` belongs to `step.unit.interface.exports` -/
  declMem : decl ∈ step.unit.interface.exports

/-- Any declaration exported by the first `stepIdx` steps belongs to some earlier step `j <
stepIdx`. -/
private theorem step_in_take {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) {stepIdx : Nat}
    {decl : Core.Decl}
    (himp : decl ∈ CompiledUnit.exports ((ctx.steps.take stepIdx).map (·.unit))) :
    Nonempty (StepInTakeOut ctx stepIdx decl) := by
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at himp
  obtain ⟨_, hstepPair, hdu⟩ := himp
  obtain ⟨s, hs, rfl⟩ := hstepPair
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  simp only [List.length_take] at hj
  refine ⟨⟨j, (ctx.steps.take stepIdx)[j], by omega, ?_, hdu⟩⟩
  rw [List.getElem_take]
  exact List.getElem?_eq_getElem (by omega)

/-- The inlined body `fn.fn.core` refines `ctx.prog.core fn.src.name` on reference-free inputs. -/
private theorem windows_fn_inlined {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        ctx.prog.core fn.src.name vals world = some r →
        fn.fn.core.meaning ctx.prog.coreCtx vals world = some r := by
  let program := ctx.prog
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have pubMean :
    ∀ decl ∈ fn.step.imports,
      ∀ body,
        decl.inlineBody = some body → program.core body.name = body.meaning program.coreCtx := by
    intro decl hd body hb
    obtain ⟨st⟩ :=
      step_in_take ctx
        ((ctx.compiles.compile fn.stepIdx fn.step fn.stepAt).imports decl
          (List.mem_append_left _ hd))
    obtain ⟨_, sFacts⟩ := (ctx.compiles.compile st.j _ st.stepAt).compiles.facts
    obtain ⟨hmem, hplain'⟩ := sFacts.published decl st.declMem body hb
    exact ctx.stepsMean.self run.oracle _ (List.mem_of_getElem? st.stepAt) body hmem hplain'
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
    cases r
    cases r'
    simp_all

/-- Every call in a narrowed `windowsProgram` appends to `world`. -/
private theorem windowsProgram_callsAppends {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (n : WindowsNarrow ctx) : ∀ sym' w a m o, n.prog.calls sym' w a m = some o → w <+: o.world := by
  intro sym' w a m o hc
  cases hcMean : n.prog.cMeaning sym' with
  | none =>
    unfold Link.ProgramCode.calls at hc
    rw [hcMean] at hc
    exact
      Link.canonicalCalls_appends (width := windowsLink.width)
        ⟨n.prog.core, n.prog.sigs, sym', w, a, m⟩ hc
  | some meaning =>
    unfold Link.ProgramCode.calls at hc
    rw [hcMean] at hc
    obtain ⟨addr, _, hcCall⟩ := (windowsProgram run ctx.peLink).cMeaning_some hcMean
    exact X64.link_facts.cCall_appends _ addr meaning hcCall w a m o hc

/-- Every Core callee of `fn.fn.core` remains realised under sized-charge narrowing. -/
private theorem windows_fn_realisesCharged {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (windowsProgram run ctx.peLink).Realises sym) :
    let program := windowsProgram run ctx.peLink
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
      have hchargeEq : charges sym = program.symbolCost sym := by simp [charges, hch]
      rw [hchargeEq]
      exact
        (realised.codeCanonical placed).mono fun _sp _mem w a m _o called =>
          Link.canonicalCalls_mono (width := windowsLink.width)
            ⟨program.core.restrict narrowing, program.sigs, sym, w, a, m⟩
            (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
            called
    | some c =>
      obtain ⟨callee, sized, hsc⟩ := Driver.sizedCharge_some hch
      have hchargeEq : charges sym = some c := by simp [charges, hch]
      rw [hchargeEq]
      exact
        (realised.sized sized (by rw [(fn.knownDecl hsc.found).2.sized, hsc.isSized]) addr placed
              (fn.fn.core.allowed sym) c hsc.within).mono
          fun _sp _mem w a m _o called =>
          Link.canonicalCalls_mono (width := windowsLink.width)
            ⟨program.core.restrict narrowing, program.sigs, sym, w, a, m⟩
            (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
            called

/-- Step-bound inputs for `windows_fn_coreWithinBy`. This is data. -/
private structure WindowsCoreBound where
  /-- step bound as a function of Core argument values -/
  bound : List Core.Val → Nat
  /-- checked selected instruction count -/
  length : Nat
  /-- checked call bound certificate -/
  calls : Lin.CallBound

/-- Step-bound preconditions for `windows_fn_coreWithinBy`. This is proof-only evidence. -/
private structure WindowsCoreBoundReady {run : Link.HeadlineRun} {ctx : WindowsCProgCtx run}
    (fn : WindowsFn ctx) (cb : WindowsCoreBound) : Prop where
  /-- selected code length check succeeded with `cb.length` -/
  lengthOk : windowsToolchain.codeLength fn.fn.allocated = .ok cb.length
  /-- every callee in `fn.fn.allocated.code` has a constant bound in `fn.known` -/
  found :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ∃ callee, Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const
  /-- `Lin.callBound` succeeded against `Driver.chargedCost` -/
  callsOk :
    Lin.callBound fn.fn.allocated.code (Driver.chargedCost fn.known fn.fn.core) = some cb.calls
  /-- `Link.machineBound` at `Lower.tickBoundAt` fits within `cb.bound` -/
  le :
    ∀ vals,
      Link.machineBound (Lower.tickBoundAt .w64 fn.fn.core fn.flatFn vals)
          ((Lin.tickSpan fn.fn.allocated.code).getD 0) cb.length
          (windowsToolchain.maxInstrLen fn.fn.allocated) cb.calls ≤
        cb.bound vals

/-- Under the checked bound `cb`, `fn` satisfies `Link.RealisesCoreAt`. -/
private theorem windows_fn_coreWithinBy {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym)
    {cb : WindowsCoreBound} (cbReady : WindowsCoreBoundReady fn cb) :
    Link.RealisesCoreAt (L := windowsLink)
      { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
        addr := (ctx.prog.placementAt fn.addr).codeBase,
        need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (fun vals => some (cb.bound vals)) (ctx.prog.core fn.src.name) := by
  let program := ctx.prog
  let charges : String → Option Nat := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).or (program.symbolCost sym)
  let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
  let n : WindowsNarrow ctx := ⟨fn, program.core.restrict narrowing, charges⟩
  have realisesCharged := windows_fn_realisesCharged ctx hCallees
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span fn.codeLengthOk
  have hle := cbReady.le
  rw [checked, Option.getD_some] at hle
  exact
    windows_core_realises_within (c := n.coreSite) (b :=
      ⟨charges, span, cb.bound, Driver.chargedCost fn.known fn.fn.core, cb.calls⟩)
      { syscalls := rfl
        callsAppend := windowsProgram_callsAppends n
        compiled := windows_fn_coreCompiled n realisesCharged
        sub := fun vals w r free called =>
          Core.Fn.meaning_restrict ⟨program.coreCtx, fn.fn.core, vals, w⟩
            (Core.Fn.sitesAgree program.coreCtx fn.fn.core narrowing fun _ _ isSome => by
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp isSome
              rfl)
            (fun v member => Link.isRef_of_refFree (free v member))
            (windows_fn_inlined ctx hCallees vals w r free called)
        io := fun vals w r called => ctx.wio.ioArgs fn.src.name vals w r called }
      { callees :=
          windows_fn_callees_realise n realisesCharged fun sym hsvc _ c hc => by
            change charges sym = some c at hc
            have hch : charges sym = none := by
              simp only [charges, fn.svcSizedNone hsvc, Option.none_or]
              exact ctx.svcNoCost hsvc
            rw [hch] at hc
            cases hc
        checked
        costsLe := fun sym member => by
          obtain ⟨callee, isCallee, calleeBound⟩ := cbReady.found sym member
          cases charge : Driver.sizedCharge fn.known fn.fn.core sym with
          | none =>
            exact
              ⟨callee.cost.const, by
                simp only [charges, charge, Option.none_or]
                exact (fn.knownDecl isCallee).2.cost.trans calleeBound, by
                simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]⟩
          | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩
        callsChecked := cbReady.callsOk
        boundHolds := fun vals instrs selected => by
          change X64.link.kit.select fn.fn.allocated = .ok instrs at selected
          have hlenGe :=
            X64.link_facts.codeLength_ge fn.fn.allocated cb.length instrs cbReady.lengthOk selected
          exact
            Nat.le_trans
              (Link.machineBound_mono_length _ span (windowsTarget.kit.maxInstrLen fn.fn.allocated)
                cb.calls hlenGe)
              (hle vals) }

/-- Target cost map and Core meaning for `windows_fn_withinCanonical`. This is data. -/
private structure WindowsCanonSpec where
  /-- step bound for the function -/
  cost : Option Nat
  /-- Core function meaning realised at the function's entry point -/
  meaning : Core.FnMeaning

/-- A `Link.RealisesCore` proof for `fn` yields `windowsTarget.RealisesWithin` for its canonical
call semantics. -/
private theorem windows_fn_withinCanonical {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} {spec : WindowsCanonSpec}
    (hTyped : TypeSound.MeaningFits fn.src.sig spec.meaning)
    (hCore :
      Link.RealisesCore (L := windowsLink)
        { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
          addr := (ctx.prog.placementAt fn.addr).codeBase,
          need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
          sig := fn.src.sig, hbits := rfl }
        spec.cost spec.meaning) :
    windowsTarget.RealisesWithin ctx.prog.env (ctx.prog.placementAt fn.addr).code
      (ctx.prog.placementAt fn.addr).codeBase (ctx.prog.site fn.addr fn.src.name).need
      (ctx.prog.site fn.addr fn.src.name).hiddenResult spec.cost
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls windowsLink.width (fun _ => spec.meaning) ctx.prog.sigs fn.src.name
            world args mem =
          some outcome) := by
  have kind : ctx.prog.hiddenResult fn.src.name = Lower.Convention.hiddenOf .w64 fn.src.sig := by
    rw [Link.ProgramCode.hiddenResult, fn.declFacts.sigs]
    rfl
  have canonical :=
    Link.realisesCore_canonical
      ⟨fun _ => spec.meaning, ctx.prog.sigs, fn.src.name, fn.declFacts.sigs,
        hTyped.representable windowsLink.width⟩
      hCore
  erw [← kind] at canonical
  exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stackLe canonical

/-- Under its declared step bound, `fn` satisfies `Link.RealisesCore`. -/
private theorem windows_fn_unsizedCore {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    Link.RealisesCore (L := windowsLink)
      { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
        addr := (ctx.prog.placementAt fn.addr).codeBase,
        need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (ctx.prog.symbolCost fn.src.name) (ctx.prog.core fn.src.name) := by
  let program := ctx.prog
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    let n : WindowsNarrow ctx := ⟨fn, program.core, program.symbolCost⟩
    have hcw :=
      windows_fn_callees_realise n (fun sym mem => hCallees sym (List.mem_append_left _ mem))
        fun sym hsvc _ c hc => by
        change ctx.prog.symbolCost sym = some c at hc
        rw [ctx.svcNoCost hsvc] at hc
        cases hc
    exact
      windows_core_realises (c := n.coreSite)
        { syscalls := rfl
          callsAppend := windowsProgram_callsAppends n
          compiled :=
            windows_fn_coreCompiled n fun sym mem => hCallees sym (List.mem_append_left _ mem)
          sub := windows_fn_inlined ctx hCallees
          io := fun vals w r called => ctx.wio.ioArgs fn.src.name vals w r called } hcw.toRealise
  | some
    boundN =>
    have hcostEq : fn.decl.bound = some boundN := by
      rw [← fn.declFacts.cost]
      exact symbolIs
    obtain ⟨bound, isBound, boundLe⟩ := fn.covers.bound boundN hcostEq
    obtain ⟨length, flatFn, hEx⟩ :=
      Driver.declare_bound ⟨fn.known, _, fn.own, fn.declaredModel⟩ isBound
    obtain ⟨calls, hbound⟩ := hEx
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (hbound.lowered.symm.trans fn.lowered)
    exact
      Link.FnBuild.RealisesCoreAt.mono_cost (cost := fun _ => some bound)
        (fun _ _ isSome =>
          ⟨bound, rfl, by
            cases isSome
            exact boundLe⟩)
        (windows_fn_coreWithinBy ctx hCallees (cb := ⟨fun _ => bound, length, calls⟩)
          { lengthOk := hbound.lengthOk
            found := hbound.calleesBounded
            callsOk := hbound.callsOk
            le := fun vals =>
              Nat.le_trans
                (Link.machineBound_mono ((Lin.tickSpan fn.fn.allocated.code).getD 0) length
                  (windowsToolchain.maxInstrLen fn.fn.allocated) calls
                  (Lower.tickBoundAt_le .w64 fn.fn.core fn.flatFn vals))
                hbound.leBound })

/-- The sized-cost obligation of `ctx.prog.Realises fn.src.name` holds from `WindowsNarrow`. -/
private theorem windows_fn_sized_realises {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym)
    (typed : TypeSound.MeaningFits fn.src.sig (ctx.prog.core fn.src.name)) :
    ∀ b,
      ctx.prog.symbolSized fn.src.name = some b →
        ∀ addr,
          ctx.prog.symbolAddr fn.src.name = some addr →
            ∀ allowed n,
              (∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
                Link.RealisesWithin (ctx.prog.site addr fn.src.name) (some n)
                  (fun _ _ w a m o =>
                    Link.canonicalCalls windowsLink.width
                        (fun _ => (ctx.prog.core fn.src.name).restrict allowed) ctx.prog.sigs
                        fn.src.name w a m =
                      some o) := by
  intro b isSized addr found allowed n le
  obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
  obtain ⟨own, isOwn, ownLe⟩ := fn.covers.sized b (fn.declFacts.sized.symm.trans isSized)
  obtain ⟨length, flatFn, hEx⟩ := Driver.declare_sized ⟨fn.known, _, fn.own, fn.declaredModel⟩ isOwn
  obtain ⟨calls, hsized⟩ := hEx
  obtain rfl : flatFn = fn.flatFn := Except.ok.inj (hsized.lowered.symm.trans fn.lowered)
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]
    rfl
  have core :=
    windows_fn_coreWithinBy ctx hCallees (cb :=
      ⟨fun vals => own.eval (vals.map Core.Val.size), length, calls⟩)
      { lengthOk := hsized.lengthOk
        found := hsized.calleesBounded
        callsOk := hsized.callsOk
        le := hsized.leSized }
  rw [sameSig] at core
  exact
    windows_fn_withinCanonical ctx (spec := ⟨some n, (ctx.prog.core fn.src.name).restrict allowed⟩)
      (typed.mono fun _v _w _r _f called => (Core.FnMeaning.restrict_some called).1)
      (Link.RealisesCoreAt.narrow
        (fun vals world r _ called => by
          obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some called
          refine ⟨full, fun _ isN => ⟨_, rfl, ?_⟩⟩
          cases isN
          obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
          obtain ⟨_, isM, mLe⟩ := le bounds member
          exact
            Nat.le_trans (ownLe _) (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe))
        core)

/-- `ctx.prog.Realises fn.src.name` holds once all symbols in `fn.sourceCalls` are realised. -/
private theorem windows_fn_realises {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    ctx.prog.Realises fn.src.name := by
  let program := ctx.prog
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]
    rfl
  have inlined := windows_fn_inlined ctx hCallees
  have premises :=
    TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.fn.core) hCoreRec.1.1 hCoreRec.1.2
      (fun sym sig member =>
        (hCallees sym (List.mem_append_left _ (Driver.mem_callees_of_callSites member))).typed sig
          (fn.callSigs sym sig member))
      (fun sym member => (hCallees sym (List.mem_append_left _ member)).refFree)
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) := by
    have hfits := TypeSound.fn_fits premises
    rw [sameSig] at hfits
    exact hfits.mono inlined
  have noC :
    ∀ addr,
      program.symbolAddr fn.src.name = some addr → windowsTarget.cCall program.env addr = none :=
    fun addr haddr => by
    obtain rfl : addr = fn.addr := Option.some.inj (haddr.symm.trans fn.placed)
    obtain ⟨_, hem⟩ := fn.flatCompiled.emitted
    exact ctx.noCUser fn.src.name fn.inDecls fn.addr (ctx.peLink.userCode_lt_2p64 hem.piece) haddr
  refine
    ⟨fun addr found => ?_, noC, fun addr _ => ?_, fun sig found => by
      rw [Option.some.inj (found.symm.trans fn.declFacts.sigs)]
      exact typed, fun args world _ called =>
      Core.Fn.meaning_world ⟨program.coreCtx, fn.src, args, world⟩
        (fun sym member =>
          (hCallees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
        (by
          rw [hSrcMean] at called
          exact called),
      fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inlined passed world r free called),
      windows_fn_sized_realises ctx hCallees typed⟩
  · obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    have hunsized := windows_fn_unsizedCore ctx hCallees
    rw [sameSig] at hunsized
    refine
      Link.RealisesWithin.mono (site := program.site fn.addr fn.src.name) ?_
        (windows_fn_withinCanonical ctx (spec := ⟨program.symbolCost fn.src.name, _⟩) typed
          hunsized)
    intro _sp _mem _w _a _m _o called
    unfold Link.ProgramCode.canonical at called
    erw [program.calls_of_noC noC] at called
    exact called
  · exact
      Nat.le_trans
        (Nat.le_trans
          (by simp [windowsTarget, X64.target, Backend.Frame.stackBytes] :
            windowsTarget.retBytes ≤ (windowsTarget.frameOf fn.fn.allocated).stackBytes)
          (Link.stackBytes_le_stackNeed windowsLink (program.placementAt fn.addr) fn.fn.allocated))
        fn.stackLe

/-- Strong induction across compile steps and module functions proving every concrete function is
realised in `windowsProgram`. -/
private theorem windows_steps_realise {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (index : Nat) (srcFn : Core.Fn),
          step.module.fns[index]? = some srcFn →
            srcFn.params.isEmpty = true → (windowsProgram run ctx.peLink).Realises srcFn.name := by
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
      have concrete :=
        Link.StepFacts.concrete stepFacts ⟨srcFn, List.mem_of_getElem? hsrcAt, hplain⟩
      obtain ⟨fn, hFnSrc, hCalls⟩ :=
        windows_fn_at ctx (s := ⟨stepIdx, step, parts, index, srcFn⟩)
          ⟨hstepAt, stepFacts, concrete, hsrcAt⟩
      dsimp only at hFnSrc hCalls
      rw [← hFnSrc]
      refine windows_fn_realises ctx fun sym hsym => ?_
      rcases hCalls sym hsym with hEarly | ⟨decl, hdKnown, hdName, hdGen⟩
      · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        have hkLt : k < index := by
          simp only [List.length_take] at hk
          omega
        have hkFns : k < step.module.fns.length := by
          simp only [List.length_take] at hk
          omega
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem hkFns]
          congr 1
          simpa [List.getElem_take] using hgk
        exact ihFn k hkLt g hsrcK (concrete g (List.mem_of_getElem? hsrcK))
      · obtain ⟨st⟩ := step_in_take ctx (hafter.imports decl hdKnown)
        obtain ⟨_, sFacts⟩ := (ctx.compiles.compile st.j _ st.stepAt).compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem st.declMem
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hdGen
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h
          exact h.symm
        rw [← hdName, ← hfName]
        exact ihStep st.j st.lt _ st.stepAt posDecl f hfAt hfPlain

/-- Static step-bound facts for `init` and `step` when `built.stepBound = some bound`. This is
proof-only evidence. -/
private structure WindowsStepBoundOut (entry : Link.ProgramEntry) (init step : Core.Decl)
    (bound : Nat) : Prop where
  /-- `init` is statically bounded -/
  initBounded : init.bounded = true
  /-- `step` is statically bounded -/
  stepBounded : step.bounded = true
  /-- `init` carries a constant cost term -/
  initTerms : init.cost.terms = []
  /-- `step` carries a constant cost term -/
  stepTerms : step.cost.terms = []
  /-- `bound` is the power-of-two ceiling of the `init` and `step` totals -/
  boundEq :
    bound =
      Driver.powerOfTwoAbove
        (max ((reactorSteps (entry.root.size .w64)).1 + 1 + init.cost.const)
          ((reactorSteps (entry.root.size .w64)).2 + step.cost.const))

/-- Facts extracted from a successful `Link.linkUnits` on `windowsToolchain`. This mixes data and
proofs. -/
private structure WindowsLinked (units : List CompiledUnit) (entry : Link.ProgramEntry)
    (built : Link.Build) where
  /-- declared `init` entry point -/
  init : Core.Decl
  /-- declared `step` entry point -/
  step : Core.Decl
  /-- assembled `_start` reactor entry object -/
  stub : Obj.Object
  /-- `init` appears in `CompiledUnit.exports units` -/
  initFound : Core.Decl.find? (CompiledUnit.exports units) entry.init = some init
  /-- `step` appears in `CompiledUnit.exports units` -/
  stepFound : Core.Decl.find? (CompiledUnit.exports units) entry.step = some step
  /-- `init` carries the reactor signature -/
  initSig : init.sig = entry.reactorSig
  /-- `step` carries the reactor signature -/
  stepSig : step.sig = entry.reactorSig
  /-- `init` is non-generic -/
  initPlain : init.generic = none
  /-- `step` is non-generic -/
  stepPlain : step.generic = none
  /-- `windowsToolchain.entryStub` produces `stub` -/
  stubOk : windowsToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ = .ok stub
  /-- linked objects consist of unit objects followed by `stub` -/
  objects : built.objects = units.map (·.object) ++ [stub]
  /-- PE linking produces `built.image` -/
  linked :
    (ObjectFormat.pe runtimePrelude).link built.objects
        { entry := "_start", cSymbols := built.cSymbols } =
      .ok built.image
  /-- `built.executable` is the PE serialization of `built.image` -/
  executable : built.executable = (ObjectFormat.pe runtimePrelude).writeExecutable built.image
  /-- `built.codeStack` equals the reactor frame plus 8 plus `max init.stack step.stack` -/
  codeStack : built.codeStack = reactorStack (entry.root.size .w64) + 8 + max init.stack step.stack
  /-- any static `stackBound` equals `built.codeStack` -/
  stackBound : ∀ bound, built.stackBound = some bound → bound = built.codeStack
  /-- any static `stepBound` records boundedness and power-of-two rounding of `init`/`step` -/
  stepBound : ∀ bound, built.stepBound = some bound → WindowsStepBoundOut entry init step bound

/-- Unpacking the optional `stepBound` produced by `Link.linkUnits` yields `WindowsStepBoundOut`. -/
private theorem windowsStepBound_of_opt {entry : Link.ProgramEntry} {init step : Core.Decl}
    {bound : Nat}
    (hb :
      (if
            (init.bounded && step.bounded) &&
              (init.cost.terms.isEmpty && step.cost.terms.isEmpty) then
          some
            (Driver.powerOfTwoAbove
              (max ((reactorSteps (entry.root.size .w64)).1 + 1 + init.cost.const)
                ((reactorSteps (entry.root.size .w64)).2 + step.cost.const)))
        else none) =
        some bound) :
    WindowsStepBoundOut entry init step bound := by
  split at hb
  · rename_i hBC
    cases hb
    have hb1 := (Bool.and_eq_true _ _).mp hBC
    have hb2 := (Bool.and_eq_true _ _).mp hb1.1
    have hb3 := (Bool.and_eq_true _ _).mp hb1.2
    exact ⟨hb2.1, hb2.2, List.isEmpty_iff.mp hb3.1, List.isEmpty_iff.mp hb3.2, rfl⟩
  · cases hb

/-- `Link.linkUnits windowsToolchain` succeeding yields a `WindowsLinked` witness. -/
private theorem linkUnits_windows {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Link.Build}
    (links : Link.linkUnits windowsToolchain units entry cSymbols = .ok built) :
    Nonempty (WindowsLinked units entry built) := by
  unfold Link.linkUnits at links
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw] at links
  split at links
  · cases links
  split at links
  · cases links
  cases hInitFind : Core.Decl.find? (CompiledUnit.exports units) entry.init with
  | none => simp [hInitFind] at links
  | some init =>
    cases hStepFind : Core.Decl.find? (CompiledUnit.exports units) entry.step with
    | none =>
      simp [hInitFind] at links
      split at links <;> simp [hStepFind] at links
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
              simp only [hImg] at links
              split at links
              · simp only [Except.ok.injEq] at links
                subst links
                refine
                  ⟨⟨init, step, stub, hInitFind, hStepFind, hInitOk.1, hStepOk.1, hInitOk.2,
                      hStepOk.2, hStub, rfl, hImg, rfl, rfl,
                      (fun bound hb => by
                        dsimp only at hb
                        split at hb <;> cases hb
                        rfl),
                      fun bound hb => windowsStepBound_of_opt hb⟩⟩
              · cases links
        · simp only [ite_eq_right hStepOk] at links
          cases links
      · simp only [ite_eq_right hInitOk] at links
        cases links

/-- Placement facts for the `_start` reactor entry stub in a PE-loaded image. This is proof-only
evidence. -/
private structure WindowsStubPlacedOut {run : Link.HeadlineRun} {spec : PeLinkSpec}
    (m : PeLoadedLink spec.objects spec.opts spec.image run.config run.loaded) (instrs : List Instr)
    (asm : AsmOut) (stubBytes : List UInt8) : Prop where
  /-- assembling `instrs` produces `asm` -/
  assembled : X64.assemble instrs = .ok asm
  /-- the loaded entry point respects `windowsTarget.codeAlign` -/
  aligned : windowsTarget.codeAlign ∣ run.loaded.entry
  /-- patching `asm` at `run.loaded.entry` produces `stubBytes` -/
  patched : patchedBytes ((windowsProgram run m).placementAt run.loaded.entry) asm = some stubBytes
  /-- the patched stub piece resides in `m.userCode` -/
  piece : ⟨run.loaded.entry, stubBytes⟩ ∈ m.userCode
  /-- instruction 0 sits at `run.loaded.entry` -/
  startAddr :
    Backend.SelTarget.codeAddr ((windowsProgram run m).placementAt run.loaded.entry) asm 0 =
      BitVec.ofNat 64 run.loaded.entry

/-- Preconditions for `windows_stub_placed`. This is proof-only evidence. -/
private structure WindowsStubReady (run : Link.HeadlineRun) (spec : PeLinkSpec)
    (stub : Obj.Object) : Prop where
  /-- `windowsToolchain.entryStub` produces `stub` -/
  stubOk : windowsToolchain.entryStub run.stub = .ok stub
  /-- `stub` appears in `spec.objects` -/
  stubAt : ∃ pos : Nat, spec.objects[pos]? = some stub
  /-- the PE entry symbol is `"_start"` -/
  entOpt : spec.opts.entry = "_start"

/-- The assembled `_start` reactor entry stub sits inside `m.userCode`. -/
private theorem windows_stub_placed {run : Link.HeadlineRun} {spec : PeLinkSpec}
    (m : PeLoadedLink spec.objects spec.opts spec.image run.config run.loaded) {stub : Obj.Object}
    (ready : WindowsStubReady run spec stub) :
    ∃ asm stubBytes,
      WindowsStubPlacedOut m (.aluRI .sub .rsp 8 :: X64.reactorInstrs run.stub) asm stubBytes := by
  obtain ⟨pos, hpos⟩ := ready.stubAt
  have hstub : windowsReactorObject run.stub = .ok stub := ready.stubOk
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
        simp only [Bind.bind, Except.bind, hasm] at hstub
        exact ⟨asm, rfl, hstub⟩
  obtain ⟨asm, hasm, hPlace⟩ := hUnfold
  obtain ⟨_, hStart⟩ :=
    Link.placeObject_fn_of X64.link_facts
      ⟨[("_start", asm)], [run.entry.init, run.entry.step], stub,
        show
          Backend.placeObject X64.link.textLayout [("_start", asm)]
              [run.entry.init, run.entry.step] =
            .ok stub
          from hPlace,
        fun _ hi => by
        simp only [List.mem_singleton] at hi
        rw [hi]
        exact ⟨stubInstrs, hasm⟩⟩
      (List.mem_singleton_self _)
  obtain ⟨startAddr, stubBytes, hpl⟩ :=
    m.fn_placed_user hpos hStart.placed fun r hr => by
      rw [hStart.asmEq] at hr ⊢
      have ⟨pc32, fits⟩ := X64.assemble_relocs hasm r hr
      rw [pc32]
      exact ⟨by decide, fits⟩
  have hStartSym := hpl.symbolAddr
  rw [hStart.nameEq] at hStartSym
  have hEntSym := m.entry_symbolAddr
  rw [ready.entOpt] at hEntSym
  obtain rfl : startAddr = run.loaded.entry := Option.some.inj (hStartSym.symm.trans hEntSym)
  exact
    ⟨asm, stubBytes,
      { assembled := hasm
        aligned := hpl.aligned
        patched := by
          rw [X64.patchedBytes_eq ((windowsProgram run m).placementAt run.loaded.entry) hasm, ←
            hStart.asmEq]
          exact hpl.patched ((windowsProgram run m).placementAt run.loaded.entry) rfl rfl
        piece := hpl.piece
        startAddr := by
          simp only [Backend.SelTarget.codeAddr, X64.link_facts.offset_zero stubInstrs asm hasm]
          rfl }⟩

/-- Witness locating an exported non-generic declaration within its originating compile step. This
mixes data and proofs. -/
private structure ExportStepFnOut (steps : List Link.CompileStep) (decl : Core.Decl) where
  /-- index of `step` in `steps` -/
  stepIdx : Nat
  /-- compile step exporting `decl` -/
  step : Link.CompileStep
  /-- unit parts for `step` -/
  parts : Driver.UnitParts windowsToolchain
  /-- index of `decl` and `srcFn` in `step` -/
  posDecl : Nat
  /-- source Core function corresponding to `decl` -/
  srcFn : Core.Fn
  /-- `step` sits at `stepIdx` in `steps` -/
  stepAt : steps[stepIdx]? = some step
  /-- `Link.StepFacts` witness for `step` and `parts` -/
  stepFacts : Link.StepFacts windowsToolchain step parts
  /-- `decl` belongs to `step.unit.interface.exports` -/
  declMem : decl ∈ step.unit.interface.exports
  /-- `decl` sits at `posDecl` in `step.unit.interface.exports` -/
  declAt : step.unit.interface.exports[posDecl]? = some decl
  /-- `srcFn` sits at `posDecl` in `step.module.fns` -/
  srcAt : step.module.fns[posDecl]? = some srcFn
  /-- `srcFn` is concrete -/
  srcPlain : srcFn.params.isEmpty = true
  /-- `srcFn.name` equals `decl.name` -/
  nameEq : srcFn.name = decl.name

/-- Every non-generic exported declaration comes from an originating compile step and source
function. -/
private theorem export_step_fn {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hcompiles : Link.Steps windowsToolchain units steps) {decl : Core.Decl}
    (hdecl : decl ∈ CompiledUnit.exports units) (hgen : decl.generic = none) :
    Nonempty (ExportStepFnOut steps decl) := by
  have hunitsEq := hcompiles.units
  rw [hunitsEq] at hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨_, hstepPair, hdu⟩ := hdecl
  obtain ⟨_, hstepMem, rfl⟩ := hstepPair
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
    ⟨⟨stepIdx, steps[stepIdx], parts, posDecl, srcFn, hstepAt, stepFacts, hdu, hdeclAt, hsrcAt,
        hsrcPlain, hnameEq⟩⟩

/-- Parameters describing one reactor entry callee, `init` or `step`. This is data. -/
private structure WindowsEntrySpec where
  /-- declared reactor entry function -/
  decl : Core.Decl
  /-- stub steps before entering `decl` -/
  stubSteps : Nat

/-- Preconditions for building `Link.EntryCode` for a reactor entry callee. This is proof-only
evidence. -/
private structure WindowsEntryReady {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    (e : WindowsEntrySpec) : Prop where
  /-- every concrete function in `ctx.steps` is realised -/
  stepRealise :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (pos : Nat) (fn : Core.Fn),
          step.module.fns[pos]? = some fn →
            fn.params.isEmpty = true → (windowsProgram run ctx.peLink).Realises fn.name
  /-- `e.decl` is found in `CompiledUnit.exports run.units` -/
  find : Core.Decl.find? (CompiledUnit.exports run.units) e.decl.name = some e.decl
  /-- `e.decl` carries `run.entry.reactorSig` -/
  sig : e.decl.sig = run.entry.reactorSig
  /-- `e.decl` is non-generic -/
  gen : e.decl.generic = none
  /-- static stack bound covers the stub stack plus `e.decl`'s padded stack -/
  bndStack :
    ∀ bound,
      run.built.stackBound = some bound →
        windowsLink.stubStack run.rootBytes + (e.decl.stack + winStackPad run.built) ≤ bound
  /-- static step bound covers `e.stubSteps + e.decl.cost.const` -/
  bndStep :
    ∀ bound,
      run.built.stepBound = some bound →
        e.decl.bounded = true ∧ e.decl.cost.terms = [] ∧ e.stubSteps + e.decl.cost.const ≤ bound
  /-- `run.config.stackSize` covers the stub stack plus `e.decl`'s padded stack -/
  fitsStack :
    windowsLink.stubStack run.rootBytes + (e.decl.stack + winStackPad run.built) ≤
      run.config.stackSize

/-- `WindowsEntryReady` yields `Link.EntryCode` for a reactor entry callee. -/
private theorem windows_entryCode {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run)
    {e : WindowsEntrySpec} (ready : WindowsEntryReady ctx e) :
    ∃ callee : Link.Callee,
      callee.sym = e.decl.name ∧
        Link.EntryCode windowsLink run
          ((windowsProgram run ctx.peLink).placementAt run.loaded.entry) e.stubSteps callee := by
  have hdeclMem := List.mem_of_find?_eq_some ready.find
  have hnotSvc := ctx.wio.noServiceDecls e.decl hdeclMem
  obtain ⟨es⟩ := export_step_fn ctx.compiles hdeclMem ready.gen
  obtain ⟨wfn, hFnSrc, -⟩ :=
    windows_fn_at ctx (s := ⟨es.stepIdx, es.step, es.parts, es.posDecl, es.srcFn⟩)
      ⟨es.stepAt, es.stepFacts,
        Link.StepFacts.concrete es.stepFacts ⟨es.srcFn, List.mem_of_getElem? es.srcAt, es.srcPlain⟩,
        es.srcAt⟩
  have haddr : ctx.peLink.link.symbolAddr e.decl.name = some wfn.addr := by
    have hp := wfn.placed
    rwa [hFnSrc, es.nameEq] at hp
  have hRealSym : (windowsProgram run ctx.peLink).Realises e.decl.name := by
    rw [← es.nameEq]
    exact ready.stepRealise es.stepIdx es.step es.stepAt es.posDecl es.srcFn es.srcAt es.srcPlain
  have hDecls : DeclMetaOut ctx e.decl.name e.decl.sig e.decl :=
    { sigs := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hdeclMem]
      stack := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hdeclMem, hnotSvc]
      cost := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hdeclMem]
      sized := by simp [windowsProgram, decl_find?_of_nodup ctx.nodup hdeclMem] }
  let callee : Link.Callee :=
    { sym := e.decl.name, addr := wfn.addr, need := e.decl.stack + winStackPad run.built,
      cost := e.decl.bound, meaning := run.meaning run.oracle e.decl.name }
  have hSigOf : (windowsProgram run ctx.peLink).sigs e.decl.name = some run.entry.reactorSig :=
    hDecls.sigs.trans (congrArg some ready.sig)
  have hKind :
    (windowsProgram run ctx.peLink).hiddenResult e.decl.name =
      Lower.Convention.hiddenOf windowsLink.width run.entry.reactorSig := by
    rw [Link.ProgramCode.hiddenResult, hSigOf, Option.any_some]
  have hCodeAt := hRealSym.code wfn.addr haddr
  unfold Link.ProgramCode.canonical at hCodeAt
  rw [(windowsProgram run ctx.peLink).calls_of_noC hRealSym.noC, hDecls.cost] at hCodeAt
  simp only [Link.RealisesWithin, hKind, hDecls.stack] at hCodeAt
  have hCanon :=
    Link.canonical_realisesCore (site :=
      { env := (windowsProgram run ctx.peLink).env,
        code := ((windowsProgram run ctx.peLink).placementAt run.loaded.entry).code,
        addr := wfn.addr, need := callee.need, sig := run.entry.reactorSig, hbits := rfl })
      (cost := callee.cost)
      ⟨(windowsProgram run ctx.peLink).core, (windowsProgram run ctx.peLink).sigs, e.decl.name,
        hSigOf, (hRealSym.typed run.entry.reactorSig hSigOf).representable windowsLink.width⟩
      hRealSym.appends hCodeAt
  refine
    ⟨callee, rfl, rfl, haddr, rfl, hCanon, by
      change windowsLink.retBytes ≤ e.decl.stack + winStackPad run.built
      rw [← hDecls.stack]
      exact hRealSym.stackRoom wfn.addr haddr, ready.fitsStack, ready.bndStack, fun bound hb => ?_,
      hRealSym.noC wfn.addr haddr⟩
  obtain ⟨hBnd, hTerms, hLe⟩ := ready.bndStep bound hb
  exact
    ⟨e.decl.cost.const, by simp [callee, Core.Decl.bound, hBnd, List.isEmpty_iff.mpr hTerms], hLe⟩

/-- The C-call table agreement for `windowsLink`. -/
private theorem windows_ccall : Link.Pending.CCall.Statement windowsLink :=
  Link.Pending.CCall.of_table (fun env addr => X64.cEntryAt env.1 addr)
    (fun _env _addr _sym _sig made => made) (fun _ _ => rfl)

/-- When no entry in `entries` sits at `addr < 2 ^ 64`, `windowsTarget.cCall` returns `none`. -/
private theorem windows_cCall_none_of {oracle : Oracle} {loaded : Loader.Loaded}
    {entries : List CEntry} {addr : Nat} (hbelow : addr < 2 ^ 64)
    (habsent : ∀ entry ∈ entries, entry.addr ≠ addr) :
    windowsTarget.cCall (X64.withC (X64.machEnv oracle loaded) entries, loaded) addr = none := by
  show (X64.cEntryAt (X64.withC (X64.machEnv oracle loaded) entries) addr).map _ = none
  simp only [X64.cEntryAt, X64.withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbelow]
  rw [List.find?_eq_none.mpr fun entry hmem heq => habsent entry hmem (by simpa using heq)]
  rfl

/-- Inputs required to construct `WindowsCProgCtx run` from a C-call table. This mixes data and
proofs. -/
private structure WindowsTableInputs (run : Link.HeadlineRun) where
  /-- platform I/O assumptions for the Windows run -/
  wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config
  /-- list of C extern call sites across all units -/
  calls : List (String × Core.Sig)
  /-- `calls` matches every extern site of every compile step -/
  sites :
    ∀ steps,
      Link.Steps windowsToolchain run.units steps → Link.CallSites windowsToolchain steps calls
  /-- `Link.cEntries` builds `run.entries` from `calls` -/
  table : Link.cEntries (run.built.cAddress windowsToolchain run.config) calls = .ok run.entries
  /-- no C entry collides with a kernel32 import thunk -/
  impNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry
  /-- PE link-and-load witness for `run.built.image` -/
  peLink :
    PeLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
      run.built.image run.config run.loaded
  /-- per-module compile steps -/
  steps : List Link.CompileStep
  /-- compilation proof tying `run.units` to `steps` -/
  compiles : Link.Steps windowsToolchain run.units steps
  /-- semantic agreement given distinct declared symbols -/
  meanOfNodup : (Link.declaredSymbols run.units).Nodup → Link.StepsMean .w64 run.meaning steps
  /-- `Link.linkUnits` proof for `run.built` -/
  links :
    Link.linkUnits windowsToolchain (run.cUnits ++ run.units) run.entry run.cSymbols = .ok run.built
  /-- C units declare no Millipede symbols -/
  declEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units
  /-- declared symbol names across `run.units` are distinct -/
  nodup : (Link.declaredSymbols run.units).Nodup
  /-- each compile step's object appears in `run.built.objects` -/
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object

/-- Every extern site in a rewritten unit function satisfies `(windowsProgram run t.peLink).CFn`. -/
private theorem windows_progCtx_extCFn {run : Link.HeadlineRun} (t : WindowsTableInputs run) :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      t.steps[stepIdx]? = some step →
        ∀ {parts},
          Driver.compileUnitParts windowsToolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig,
                (sym, sig) ∈ Lower.externSites fn.body →
                  (windowsProgram run t.peLink).CFn sym sig := by
  have facts := Link.cEntries_facts t.table
  have hSymAddrEq :
    ∀ s, run.built.cAddress windowsToolchain run.config s = t.peLink.link.symbolAddr s := fun s =>
    t.peLink.symbolAddr_eq_cAddress rfl rfl rfl s
  intro stepIdx step hstepAt parts hpartsOk fn hfnMem sym sig hsite
  obtain ⟨entry, entryMem, hent⟩ :=
    facts.site (sym, sig)
      (((t.sites t.steps t.compiles) (sym, sig)).mpr
        ⟨step, List.mem_of_getElem? hstepAt, parts, hpartsOk, fn, hfnMem, hsite⟩)
  have hEntryAt :
    X64.cEntryAt (X64.withC (X64.machEnv run.oracle run.loaded) run.entries) entry.addr =
      some entry := by
    have hlt : entry.addr < 2 ^ 64 := by simpa [Core.Width.bits] using hent.2.1
    simp only [X64.cEntryAt, X64.withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    cases hfind : run.entries.find? (·.addr == entry.addr) with
    | none => exact absurd (List.find?_eq_none.mp hfind entry entryMem) (by simp)
    | some other =>
      rw [facts.unique entry entryMem other (List.mem_of_find?_eq_some hfind)
          (by simpa using List.find?_some hfind)]
  have hSymE : (windowsProgram run t.peLink).symbolAddr sym = some entry.addr := by
    change t.peLink.link.symbolAddr sym = some entry.addr
    rw [← hSymAddrEq sym]
    exact hent.1
  refine
    Link.ProgramCode.CFn.of_claim windows_ccall (windowsProgram run t.peLink)
      ⟨fun addr haddr => by
        cases Option.some.inj (haddr.symm.trans hSymE)
        exact ⟨entry, hEntryAt, hent.2.2⟩,
        ⟨cCallMeaning run.oracle entry, by
          simp only [Link.ProgramCode.cMeaning, hSymE, Option.bind_some]
          change
            Option.map
                (cCallMeaning (X64.withC (X64.machEnv run.oracle run.loaded) run.entries).oracle)
                (X64.cEntryAt (X64.withC (X64.machEnv run.oracle run.loaded) run.entries)
                  entry.addr) =
              _
          rw [hEntryAt]
          exact
            congrArg some
              (congrArg (fun o => cCallMeaning o entry)
                (X64.link_facts.loadEnv_oracle run.oracle run.loaded))⟩,
        ?_⟩
  obtain ⟨parts', stepFacts⟩ := (t.compiles.compile stepIdx step hstepAt).compiles.facts
  obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
  have hc :=
    Driver.cImports_externs stepFacts.cImports
      ⟨fn, hfnMem, List.mem_map.mpr ⟨(sym, sig), hsite, rfl⟩⟩
  have hnotDecl : sym ∉ Link.declaredSymbols run.units := by
    rw [← t.declEq]
    exact
      (Link.Steps.cDefined t.compiles ⟨run.entry, run.built, t.links⟩ step
          (List.mem_of_getElem? hstepAt) sym hc).1
  have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) sym = none := by
    unfold Core.Decl.find?
    rw [List.find?_eq_none]
    intro d hd heq
    exact hnotDecl (List.mem_map.mpr ⟨d, hd, by simpa using heq⟩)
  change windowsLink.retBytes ≤ (windowsProgram run t.peLink).symbolStack sym
  simp only [windowsProgram, hfindNone, Option.map_none, Option.getD_none]
  split <;> decide

/-- Witness unpacked from `Link.CallSites` for an extern call site. This mixes data and proofs. -/
private structure CallSiteWitness (steps : List Link.CompileStep) (site : String × Core.Sig) where
  /-- compile step containing the extern site -/
  step : Link.CompileStep
  /-- unit parts for `step` -/
  parts : Driver.UnitParts windowsToolchain
  /-- rewritten function containing the extern site -/
  fn : Core.Fn
  /-- `step` belongs to `steps` -/
  stepMem : step ∈ steps
  /-- `Driver.compileUnitParts` produces `parts` -/
  partsOk : Driver.compileUnitParts windowsToolchain step.imports step.module = .ok parts
  /-- `fn` belongs to `parts.rewritten.fns` -/
  fnMem : fn ∈ parts.rewritten.fns
  /-- `site` belongs to `Lower.externSites fn.body` -/
  siteMem : site ∈ Lower.externSites fn.body

/-- `Link.CallSites` unpacks into `CallSiteWitness`. -/
private theorem callSite_witness {steps : List Link.CompileStep} {site : String × Core.Sig}
    (h :
      ∃ step ∈ steps,
        ∃ parts,
          Driver.compileUnitParts windowsToolchain step.imports step.module = .ok parts ∧
            ∃ fn ∈ parts.rewritten.fns, site ∈ Lower.externSites fn.body) :
    Nonempty (CallSiteWitness steps site) := by
  obtain ⟨step, stepMem, hparts⟩ := h
  obtain ⟨parts, partsOk, hfn⟩ := hparts
  obtain ⟨fn, fnMem, siteMem⟩ := hfn
  exact ⟨⟨step, parts, fn, stepMem, partsOk, fnMem, siteMem⟩⟩

/-- Every site in `t.calls` is imported as a C symbol by some compiled unit of `run`. -/
private theorem windows_table_imported {run : Link.HeadlineRun} (t : WindowsTableInputs run) :
    ∀ site ∈ t.calls, ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports := by
  intro site member
  obtain ⟨w⟩ := callSite_witness (((t.sites t.steps t.compiles) site).mp member)
  obtain ⟨index, found⟩ := List.getElem?_of_mem w.stepMem
  obtain ⟨parts', stepFacts⟩ := (t.compiles.compile index w.step found).compiles.facts
  obtain rfl : parts' = w.parts := Except.ok.inj (stepFacts.partsOk.symm.trans w.partsOk)
  exact
    ⟨w.step.unit,
      List.mem_append_right _
        (by
          rw [t.compiles.units]
          exact List.mem_map_of_mem w.stepMem),
      Driver.cImports_externs stepFacts.cImports
        ⟨w.fn, w.fnMem, List.mem_map_of_mem (f := Prod.fst) w.siteMem⟩⟩

/-- No declared Millipede symbol in `run.units` collides with any C entry in `t`. -/
private theorem windows_table_noCUser {run : Link.HeadlineRun} (t : WindowsTableInputs run) :
    ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run t.peLink).symbolAddr sym = some addr →
          windowsTarget.cCall (windowsProgram run t.peLink).env addr = none := by
  have facts := Link.cEntries_facts t.table
  have hSymAddrEq :
    ∀ s, run.built.cAddress windowsToolchain run.config s = t.peLink.link.symbolAddr s := fun s =>
    t.peLink.symbolAddr_eq_cAddress rfl rfl rfl s
  intro sym hdecl addr hbelow haddr
  exact
    windows_cCall_none_of hbelow fun entry hmem heq => by
      obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
      obtain ⟨unit, unitMem, isImport⟩ := windows_table_imported t site siteMem
      change t.peLink.link.symbolAddr sym = some addr at haddr
      rw [← t.declEq] at hdecl
      rw [← hSymAddrEq sym] at haddr
      rw [heq] at siteAddr
      exact
        Link.Build.cAddress_apart t.links run.config sym hdecl unit unitMem site.1 isImport addr
          haddr siteAddr

/-- No Windows runtime service symbol collides with any C entry in `t`. -/
private theorem windows_table_svcNoC {run : Link.HeadlineRun} (t : WindowsTableInputs run) :
    ∀ sym ∈ Link.serviceSymbols windowsToolchain,
      ∀ addr,
        addr < 2 ^ 64 →
          (windowsProgram run t.peLink).symbolAddr sym = some addr →
          windowsTarget.cCall (windowsProgram run t.peLink).env addr = none := by
  have facts := Link.cEntries_facts t.table
  have hSymAddrEq :
    ∀ s, run.built.cAddress windowsToolchain run.config s = t.peLink.link.symbolAddr s := fun s =>
    t.peLink.symbolAddr_eq_cAddress rfl rfl rfl s
  intro sym hsvc addr hbelow haddr
  exact
    windows_cCall_none_of hbelow fun entry hmem heq => by
      obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
      obtain ⟨unit, unitMem, isImport⟩ := windows_table_imported t site siteMem
      change t.peLink.link.symbolAddr sym = some addr at haddr
      rw [← hSymAddrEq sym] at haddr
      rw [heq] at siteAddr
      exact
        Link.Build.cAddress_osApart t.links run.config sym hsvc unit unitMem site.1 isImport addr
          haddr siteAddr

/-- `WindowsTableInputs run` yields `WindowsCProgCtx run`. -/
private noncomputable def windows_progCtx_of_table {run : Link.HeadlineRun}
    (t : WindowsTableInputs run) : WindowsCProgCtx run :=
  { objects := run.built.objects
    opts := { entry := "_start", cSymbols := run.built.cSymbols }
    image := run.built.image
    peLink := t.peLink
    steps := t.steps
    compiles := t.compiles
    stepsMean := t.meanOfNodup t.nodup
    nodup := t.nodup
    objAt := t.objAt
    noCUser := windows_table_noCUser t
    svcNoC := windows_table_svcNoC t
    impNoC := fun imp himp =>
      windows_cCall_none_of
        (by
          obtain ⟨_, _, hbound47⟩ := t.peLink.imports_bounds
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
          have h := t.peLink.import_entry_le hi
          omega)
        (t.impNoC imp himp)
    notDeclOfCImp := fun step hstepMem sym hImp => by
      have hc :=
        (Link.Steps.cDefined t.compiles ⟨run.entry, run.built, t.links⟩ step hstepMem sym hImp).1
      rwa [t.declEq] at hc
    extCFn := windows_progCtx_extCFn t
    wio := t.wio }

/-- C-call table assumptions for building `Link.ReactorCode windowsLink run`. This is proof-only
evidence. -/
public structure WindowsCTableReady (run : Link.HeadlineRun) (calls : List (String × Core.Sig)) :
    Prop where
  /-- `calls` matches every extern site of every compile step -/
  sites :
    ∀ steps,
      Link.Steps windowsToolchain run.units steps → Link.CallSites windowsToolchain steps calls
  /-- `Link.cEntries` builds `run.entries` from `calls` -/
  table : Link.cEntries (run.built.cAddress windowsToolchain run.config) calls = .ok run.entries
  /-- no C entry collides with a kernel32 import thunk -/
  impNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry

/-- Proof that a `Link.HeadlineRun` has no C units, no C symbols, and no C entries. This is
proof-only evidence. -/
public structure WindowsNoC (run : Link.HeadlineRun) : Prop where
  /-- no C units are linked -/
  noCUnits : run.cUnits = []
  /-- no C symbols are passed to the linker -/
  noCSyms : run.cSymbols = []
  /-- no C entries are installed in the machine environment -/
  noEntries : run.entries = []

/-- Stack headroom and static stack bound inequalities for the Windows reactor entry callees. -/
private theorem windows_stackPad_bounds {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (wl : WindowsLinked (run.cUnits ++ run.units) run.entry run.built) :
    (∀ s ≤ max wl.init.stack wl.step.stack,
        windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ run.config.stackSize) ∧
      (∀ s ≤ max wl.init.stack wl.step.stack,
        ∀ bound,
          run.built.stackBound = some bound →
            windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ bound) := by
  have hcs := wl.codeStack
  have hss : windowsLink.stubStack run.rootBytes = reactorStack (run.entry.root.size .w64) + 8 :=
    rfl
  refine ⟨fun s hs => ?_, fun s hs bound hb => ?_⟩
  · cases hsb : run.built.stackBound with
    | none =>
      have hpad : winStackPad run.built = 120 := by simp [winStackPad, hsb]
      have hh := wio.stackHeadroom hsb
      omega
    | some b =>
      have hpad : winStackPad run.built = 0 := by simp [winStackPad, hsb]
      have hcs' : run.built.codeStack ≤ run.config.stackSize := by simpa using assumptions.stackFits
      omega
  · have hpad : winStackPad run.built = 0 := by simp [winStackPad, hb]
    have hsb := wl.stackBound bound hb
    omega

/-- Link-layout preconditions for `windows_build_reactorCode`. This mixes data and proofs. -/
private structure WindowsBuildReady {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) where
  /-- unpacked `Link.linkUnits` witness -/
  linked : WindowsLinked (run.cUnits ++ run.units) run.entry run.built
  /-- C units contribute no Millipede exports -/
  exportsEq : CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units
  /-- `linked.stub` sits at index `run.cUnits.length + run.units.length` in `ctx.objects` -/
  stubPos : ctx.objects[run.cUnits.length + run.units.length]? = some linked.stub
  /-- the PE entry symbol is `"_start"` -/
  optEnt : ctx.opts.entry = "_start"

/-- The PE user code section of `ctx.peLink` satisfies `windowsLink.CodeIn` in the initial Windows
loaded memory. -/
private theorem windows_userCode_codeIn {run : Link.HeadlineRun} (ctx : WindowsCProgCtx run) :
    windowsLink.CodeIn (run.env windowsLink) (windowsLink.mem (windowsLink.start run.loaded))
      ctx.peLink.userCode := by
  have henv :
    run.env windowsLink = (X64.withC (X64.machEnv run.oracle run.loaded) run.entries, run.loaded) :=
    rfl
  change windowsLink.CodeIn (run.env windowsLink) run.loaded.memory ctx.peLink.userCode
  rw [henv]
  exact ctx.peLink.userCode_in (X64.link_facts.loadEnv_executable run.oracle run.loaded)

/-- `WindowsCProgCtx run` and `WindowsBuildReady ctx` yield `Link.ReactorCode windowsLink run`. -/
private theorem windows_build_reactorCode {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run) (ctx : WindowsCProgCtx run)
    (ready : WindowsBuildReady ctx) : Nonempty (Link.ReactorCode windowsLink run) := by
  let wl := ready.linked
  obtain ⟨asm, stubBytes, hsp⟩ :=
    windows_stub_placed (spec := ⟨ctx.objects, ctx.opts, ctx.image, run.config, run.loaded⟩)
      ctx.peLink ⟨wl.stubOk, ⟨run.cUnits.length + run.units.length, ready.stubPos⟩, ready.optEnt⟩
  have hStepRealise := windows_steps_realise ctx
  obtain ⟨hStackPadFits, hStackPadBnd⟩ := windows_stackPad_bounds assumptions ctx.wio wl
  have hInitName : wl.init.name = run.entry.init := by simpa using List.find?_some wl.initFound
  have hStepName : wl.step.name = run.entry.step := by simpa using List.find?_some wl.stepFound
  have hInitFind :
    Core.Decl.find? (CompiledUnit.exports run.units) wl.init.name = some wl.init := by
    rw [hInitName, ← ready.exportsEq]
    exact wl.initFound
  have hStepFind :
    Core.Decl.find? (CompiledUnit.exports run.units) wl.step.name = some wl.step := by
    rw [hStepName, ← ready.exportsEq]
    exact wl.stepFound
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ :=
    windows_entryCode ctx (e := ⟨wl.init, (windowsLink.stubSteps run.rootBytes).1⟩)
      { stepRealise := hStepRealise
        find := hInitFind
        sig := wl.initSig
        gen := wl.initPlain
        bndStack := hStackPadBnd wl.init.stack (Nat.le_max_left _ _)
        bndStep := fun bound hb => by
          have hsb := wl.stepBound bound hb
          refine ⟨hsb.initBounded, hsb.initTerms, ?_⟩
          rw [hsb.boundEq]
          change (reactorSteps run.rootBytes).1 + 1 + wl.init.cost.const ≤ _
          exact Nat.le_trans (Nat.le_max_left _ _) (Link.le_powerOfTwoAbove _)
        fitsStack := hStackPadFits wl.init.stack (Nat.le_max_left _ _) }
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ :=
    windows_entryCode ctx (e := ⟨wl.step, (windowsLink.stubSteps run.rootBytes).2⟩)
      { stepRealise := hStepRealise
        find := hStepFind
        sig := wl.stepSig
        gen := wl.stepPlain
        bndStack := hStackPadBnd wl.step.stack (Nat.le_max_right _ _)
        bndStep := fun bound hb => by
          have hsb := wl.stepBound bound hb
          refine ⟨hsb.stepBounded, hsb.stepTerms, ?_⟩
          rw [hsb.boundEq]
          change (reactorSteps run.rootBytes).2 + wl.step.cost.const ≤ _
          exact Nat.le_trans (Nat.le_max_right _ _) (Link.le_powerOfTwoAbove _)
        fitsStack := hStackPadFits wl.step.stack (Nat.le_max_right _ _) }
  have hasm' : windowsLink.assemble (windowsLink.reactorInstrs run.stub) = .ok asm := by
    simpa [windowsLink, windowsTarget, X64.target] using hsp.assembled
  exact
    ⟨Link.ReactorCode.mk ((windowsProgram run ctx.peLink).placementAt run.loaded.entry) asm
        stubBytes initCallee stepCallee hasm' (Nat.mod_eq_zero_of_dvd hsp.aligned) hsp.patched
        hsp.piece hsp.startAddr (windows_userCode_codeIn ctx) (hInitCalSym.trans hInitName)
        (hStepCalSym.trans hStepName) hInitCode hStepCode⟩

/-- `WindowsCTableReady` yields `Link.ReactorCode windowsLink run` for programs that call C
functions. -/
public theorem windows_reactorCode_of_table {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    {calls : List (String × Core.Sig)} (ctable : WindowsCTableReady run calls) :
    Nonempty (Link.ReactorCode windowsLink run) := by
  have hLinks := assumptions.links
  obtain ⟨wl⟩ := linkUnits_windows hLinks
  have hloadEq := assumptions.loads
  rw [wl.executable] at hloadEq
  have m :
    PeLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
      run.built.image run.config run.loaded :=
    Classical.choice
      (peLoadedLink_of (spec :=
        ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
          run.config, run.loaded⟩)
        wl.linked hloadEq)
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps assumptions.compiles
  have hExportsEq :
    CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
    simp only [CompiledUnit.exports, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr fun c hc => assumptions.cDeclare c hc, List.nil_append]
  have hDeclEq :
    Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units := by
    simp only [Link.declaredSymbols, hExportsEq]
  have hnodup : (Link.declaredSymbols run.units).Nodup := by
    rw [← hDeclEq]
    exact (Link.linkUnits_symbols hLinks).1
  let ctx :=
    windows_progCtx_of_table
      { wio
        calls
        sites := ctable.sites
        table := ctable.table
        impNoC := ctable.impNoC
        peLink := m
        steps
        compiles := hcompiles
        meanOfNodup := hmeanOfNodup
        links := hLinks
        declEq := hDeclEq
        nodup := hnodup
        objAt := fun {stepIdx _} hstepAt =>
          ⟨run.cUnits.length + stepIdx, by
            have hlt : stepIdx < run.units.length := by
              rw [hcompiles.units, List.length_map]
              exact (List.getElem?_eq_some_iff.mp hstepAt).1
            rw [wl.objects,
              List.getElem?_append_left
                (by
                  simp
                  omega),
              List.getElem?_map, List.getElem?_append_right (by simp)]
            simp only [Nat.add_sub_cancel_left, hcompiles.units, List.getElem?_map, hstepAt]
            rfl⟩ }
  have hStubPos : ctx.objects[run.cUnits.length + run.units.length]? = some wl.stub := by
    change run.built.objects[run.cUnits.length + run.units.length]? = _
    rw [wl.objects, List.getElem?_append_right (by simp)]
    simp
  exact windows_build_reactorCode assumptions ctx ⟨wl, hExportsEq, hStubPos, rfl⟩

/-- `HeadlineRun.Assumptions X64.windows run` and `WindowsIO` yield `Link.ReactorCode windowsLink
run` when there are no C units, C symbols, or C entries. -/
public theorem windows_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (noC : WindowsNoC run) : Nonempty (Link.ReactorCode windowsLink run) :=
  windows_reactorCode_of_table assumptions wio (calls := [])
    { sites := fun steps hcompiles site =>
        ⟨(fun h => by cases h),
          (fun hsite => by
            obtain ⟨w⟩ := callSite_witness hsite
            have hLinks : Link.linkUnits windowsToolchain run.units run.entry = .ok run.built := by
              have hL := assumptions.links
              rwa [noC.noCUnits, noC.noCSyms, List.nil_append] at hL
            obtain ⟨idx, hstepAt⟩ := List.getElem?_of_mem w.stepMem
            obtain ⟨parts', stepFacts⟩ := (hcompiles.compile idx w.step hstepAt).compiles.facts
            obtain rfl : parts' = w.parts := Except.ok.inj (stepFacts.partsOk.symm.trans w.partsOk)
            have hc :=
              Driver.cImports_externs stepFacts.cImports
                ⟨w.fn, w.fnMem, List.mem_map.mpr ⟨site, w.siteMem, rfl⟩⟩
            rw [Link.Steps.noC hcompiles ⟨run.entry, run.built, hLinks⟩ w.step w.stepMem] at hc
            cases hc)⟩
      table := by
        simp [Link.cEntries, noC.noEntries]
        rfl
      impNoC := fun _ _ _ hmem _ => by
        rw [noC.noEntries] at hmem
        cases hmem }

end Millipede.X64

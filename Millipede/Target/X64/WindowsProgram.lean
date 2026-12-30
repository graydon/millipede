module

public import Millipede.Target.X64.WindowsFlat
import Millipede.Link.CoreChain
import Millipede.Link.StepFacts
import Millipede.Link.CostSteps
import Millipede.Link.Realise
import Millipede.Link.UnitBuilt
import Millipede.Link.Placed
import Millipede.Link.Built
import Millipede.Link.CHeadline
import Millipede.Link.Service
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Windows per-function compilation and `ReactorCode`

Builds `Link.ReactorCode windowsLink run` for both C-table and pure-Millipede Windows programs on
top of the shared parametric link infrastructure (`Link.UnitsLinked`, `Link.StepsLinked`,
`Link.HeadlineRun.CLinked.of_table`, `Link.serviceLower_allocate_ok`, `Link.FlatCompiled`, and
`Link.CoreCompiled`), handling the Windows-specific `winStackPad` headroom, runtime service stub
realisation, and `WindowsIO` side conditions.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Program context and symbol lookup helpers -/

/-- Program-wide PE link, separate-compilation, and C-call context for `x86_64-windows`. This
mixes data and proofs. -/
private structure WindowsProgCtx (run : Link.HeadlineRun) where
  /-- PE link-and-load witness for `run.built.image` -/
  peLink :
    PeLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
      run.built.image run.config run.loaded
  /-- per-module compilation steps -/
  steps : List Link.CompileStep
  /-- separate-compilation and C-table link witness -/
  stepsLinked : Link.StepsLinked windowsLink run steps
  /-- unpacked `Link.linkUnits` witness -/
  linked : Link.UnitsLinked windowsLink (run.cUnits ++ run.units) run.entry run.built
  /-- C units contribute no Millipede exports -/
  exportsEq : CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units
  /-- no kernel32 import thunk collides with a C entry -/
  impNoC : ∀ imp ∈ run.loaded.imports, windowsTarget.cCall (run.env windowsLink) imp.entry = none
  /-- platform I/O assumptions for the Windows run -/
  wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config

namespace WindowsProgCtx

variable {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)

/-- Shorthand for the `Link.ProgramCode` view of `ctx`. -/
private abbrev prog : Link.ProgramCode windowsLink :=
  windowsProgram run ctx.peLink

/-- `ctx.peLink.link.symbolAddr` agrees with `run.built.cAddress windowsLink.toolchain`. -/
private theorem symAddr_eq_cAddress (sym : String) :
    ctx.peLink.link.symbolAddr sym = run.built.cAddress windowsLink.toolchain run.config sym := by
  rw [windowsLink_toolchain_eq]
  exact (ctx.peLink.symbolAddr_eq_cAddress rfl rfl rfl sym).symm

/-- Finding a declaration in `CompiledUnit.exports run.units` when declared symbols are unique. -/
private theorem decl_find? (ctx : WindowsProgCtx run) {d : Core.Decl}
    (hmem : d ∈ CompiledUnit.exports run.units) :
    Core.Decl.find? (CompiledUnit.exports run.units) d.name = some d := by
  unfold Core.Decl.find?
  exact
    Link.find?_key (test := (·.name == d.name))
      ⟨Core.Decl.name, ctx.stepsLinked.declared, hmem, fun _ => by simp⟩

/-- Every declaration visible to a compile step belongs to `CompiledUnit.exports run.units`. -/
private theorem step_decl_mem {step : Link.CompileStep} (hstep : step ∈ ctx.steps) {d : Core.Decl}
    (hd : d ∈ step.unit.interface.exports ++ step.known) : d ∈ CompiledUnit.exports run.units := by
  obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hstep
  have hmem : d ∈ CompiledUnit.exports (ctx.steps.map (·.unit)) := by
    rcases List.mem_append.mp hd with hexp | hkn
    · exact List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem hstep, hexp⟩
    · have himp := (ctx.stepsLinked.compiles.compile idx step hidx).imports d hkn
      obtain ⟨u, hu, hdu⟩ := List.mem_flatMap.mp himp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
      exact List.mem_flatMap.mpr ⟨s.unit, List.mem_map_of_mem (List.mem_of_mem_take hs), hdu⟩
  rwa [← ctx.stepsLinked.compiles.units] at hmem

/-- Every declaration in `step.known` comes from some earlier step `j < stepIdx`. -/
private theorem import_earlier {stepIdx : Nat} {step : Link.CompileStep}
    (hstep : ctx.steps[stepIdx]? = some step) {decl : Core.Decl} (hd : decl ∈ step.known) :
    ∃ j < stepIdx, ∃ s, ctx.steps[j]? = some s ∧ decl ∈ s.unit.interface.exports := by
  obtain ⟨u, hu, hdu⟩ :=
    List.mem_flatMap.mp ((ctx.stepsLinked.compiles.compile stepIdx step hstep).imports decl hd)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
  have hlt : j < stepIdx :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.length_take_le ..)
  rw [List.getElem?_take_of_lt hlt] at hj
  exact ⟨j, hlt, s, hj, hdu⟩

/-- Each compile step's object sits at position `run.cUnits.length + stepIdx` in
`run.built.objects`. -/
private theorem objAt {stepIdx : Nat} {step : Link.CompileStep}
    (hstep : ctx.steps[stepIdx]? = some step) :
    run.built.objects[run.cUnits.length + stepIdx]? = some step.unit.object := by
  have hlt : stepIdx < run.units.length := by
    rw [ctx.stepsLinked.compiles.units, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hstep).1
  rw [ctx.linked.objects,
    List.getElem?_append_left
      (by
        simp
        omega),
    List.getElem?_map, List.getElem?_append_right (by simp)]
  simp only [Nat.add_sub_cancel_left, ctx.stepsLinked.compiles.units, List.getElem?_map, hstep]
  rfl

/-- Windows runtime service symbols carry no declared user step bound. -/
private theorem svcNoCost {sym : String}
    (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd) :
    ctx.prog.symbolCost sym = none := by
  cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
  | none => simp [prog, windowsProgram, hf]
  | some d =>
    have hdn : d.name = sym := by simpa using List.find?_some hf
    exact
      absurd hdn fun hn =>
        ctx.wio.noServiceDecls d (List.mem_of_find?_eq_some hf)
          (by
            rw [hn]
            exact hsvc)

/-- No declared Millipede symbol collides with a C entry in `ctx.prog`. -/
private theorem noCUser {sym : String} (hdecl : sym ∈ Link.declaredSymbols run.units) {addr : Nat}
    (hbelow : addr < 2 ^ 64) (haddr : ctx.prog.symbolAddr sym = some addr) :
    windowsTarget.cCall ctx.prog.env addr = none := by
  have hdeclAll : sym ∈ Link.declaredSymbols (run.cUnits ++ run.units) := by
    simpa [Link.declaredSymbols, ctx.exportsEq] using hdecl
  exact
    ctx.stepsLinked.linked.apart sym hdeclAll addr
      (by
        rw [← ctx.symAddr_eq_cAddress]
        exact haddr)
      hbelow

/-- No Windows runtime service symbol collides with a C entry in `ctx.prog`. -/
private theorem svcNoC {sym : String} (hsvc : sym ∈ Link.serviceSymbols windowsLink.toolchain)
    {addr : Nat} (hbelow : addr < 2 ^ 64) (haddr : ctx.prog.symbolAddr sym = some addr) :
    windowsTarget.cCall ctx.prog.env addr = none :=
  ctx.stepsLinked.linked.osApart sym hsvc addr
    (by
      rw [← ctx.symAddr_eq_cAddress]
      exact haddr)
    hbelow

/-- Every extern site in a rewritten unit function satisfies `ctx.prog.CFn`. -/
private theorem extCFn (site : Link.ExternSiteIn windowsLink ctx.steps) :
    ctx.prog.CFn site.sym site.sig := by
  obtain ⟨addr, placed, hSite⟩ :=
    ctx.stepsLinked.linked.sites ctx.steps ctx.stepsLinked.compiles site.step site.stepMem
      site.parts site.partsOk site.fn site.fnMem _ site.inBody
  obtain ⟨made, meaning, called⟩ := hSite
  have placed' : ctx.prog.symbolAddr site.sym = some addr := by
    change ctx.peLink.link.symbolAddr site.sym = some addr
    rw [ctx.symAddr_eq_cAddress]
    exact placed
  have isC : ctx.prog.cMeaning site.sym = some meaning := by
    simp only [Link.ProgramCode.cMeaning, placed', Option.bind_some]
    exact called
  obtain ⟨idx, hidx⟩ := List.getElem?_of_mem site.stepMem
  obtain ⟨parts', stepFacts⟩ := (ctx.stepsLinked.compiles.compile idx site.step hidx).compiles.facts
  obtain rfl : parts' = site.parts := Except.ok.inj (stepFacts.partsOk.symm.trans site.partsOk)
  have hc :=
    Driver.cImports_externs stepFacts.cImports
      ⟨site.fn, site.fnMem, List.mem_map_of_mem site.inBody⟩
  have hnotDecl := ctx.stepsLinked.cImports site.step site.stepMem site.sym hc
  have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) site.sym = none := by
    unfold Core.Decl.find?
    rw [List.find?_eq_none]
    intro d hd heq
    exact hnotDecl (List.mem_map.mpr ⟨d, hd, by simpa using heq⟩)
  refine
    ⟨fun addr' h => by
      cases Option.some.inj (placed'.symm.trans h)
      exact made, ⟨meaning, isC⟩, fun meaning' h free => by
      cases Option.some.inj (isC.symm.trans h)
      exact
        ctx.stepsLinked.linked.agrees addr site.sym site.sig meaning ctx.prog.core free made called,
      ?_⟩
  change windowsLink.retBytes ≤ ctx.prog.symbolStack site.sym
  simp only [prog, windowsProgram, hfindNone, Option.map_none, Option.getD_none]
  split <;> decide

/-- No Windows runtime service symbol resolves to a C entry in `ctx.prog`. -/
private theorem svc_cCall_none {sym : String} {addr : Nat}
    (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (haddr : ctx.prog.symbolAddr sym = some addr) :
    windowsTarget.cCall ctx.prog.env addr = none := by
  obtain ⟨_, hnum⟩ := windowsService_mem_iff.mp hsvc
  obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ :=
    windows_rtStub_placed (spec :=
      ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
        run.config, run.loaded⟩)
      ctx.peLink hnum
  cases Option.some.inj (haddr.symm.trans hrtAddr)
  exact ctx.svcNoC hsvc (ctx.peLink.userCode_lt_2p64 hplaced.piece) haddr

/-- Any symbol whose resolved address is a C entry is not a Windows runtime service symbol. -/
private theorem not_windowsService_of_cCall {sym : String} {addr : Nat}
    (haddr : ctx.prog.symbolAddr sym = some addr)
    (hcCall : windowsTarget.cCall ctx.prog.env addr ≠ none) : windowsService sym = none := by
  cases hs : windowsService sym with
  | none => rfl
  | some _ => exact absurd (ctx.svc_cCall_none (windowsService_mem_iff.mpr ⟨_, hs⟩) haddr) hcCall

end WindowsProgCtx

/-! ## Per-function compilation, stack, and relocation facts -/

/-- Per-function compilation, placement, and layout witness inside `WindowsProgCtx`. This mixes
data and proofs. -/
private structure WindowsFn {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) where
  /-- index of `step` in `ctx.steps` -/
  stepIdx : Nat
  /-- compile step containing this function -/
  step : Link.CompileStep
  /-- intermediate unit parts for `step` -/
  parts : Driver.UnitParts windowsLink.toolchain
  /-- index of `src` in `step.module.fns` -/
  index : Nat
  /-- source Core function -/
  src : Core.Fn
  /-- compiled function produced by the driver -/
  fn : Driver.CompiledFn windowsLink.toolchain
  /-- declaration produced by `Driver.declare` -/
  own : Core.Decl
  /-- exported declaration covering `own` -/
  decl : Core.Decl
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- linked entry address of `src.name` -/
  addr : Nat
  /-- `step` sits at `stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[stepIdx]? = some step
  /-- `Link.StepFacts` witness for `step` and `parts` -/
  stepFacts : Link.StepFacts windowsLink.toolchain step parts
  /-- every function in `step.module` is concrete -/
  concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true
  /-- `src` sits at `index` in `step.module.fns` -/
  found : step.module.fns[index]? = some src
  /-- `Driver.compiledFn` produces `fn` -/
  compiled : Driver.compiledFn windowsLink.toolchain parts src = .ok fn
  /-- `decl` sits at `index` in `step.unit.interface.exports` -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- `Driver.declare` produces `own` -/
  declared :
    Driver.declare windowsLink.toolchain (step.unit.interface.exports.take index ++ step.known) fn =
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
    Link.FlatCompiled (L := windowsLink) flatFn fn.allocated ctx.prog.env
      (ctx.prog.placementAt addr)
  /-- `src.name` resolves to `addr` in `windowsProgram` -/
  placed : ctx.prog.symbolAddr src.name = some addr
  /-- `src.name` belongs to `Link.declaredSymbols run.units` -/
  inDecls : src.name ∈ Link.declaredSymbols run.units
  /-- the function's local data block is aligned to `flatFn.dataAlign` -/
  dataAligned :
    ∀ sp,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.dataAddrAt (windowsLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside `fn.allocated.dataBytes` -/
  dataFits : flatFn.dataBytes ≤ (windowsLink.frameOf fn.allocated).dataBytes

/-- Program metadata recording signature, stack, cost, and size cost for a declared symbol `sym`.
This is proof-only evidence. -/
private structure DeclMetaOut {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) (sym : String)
    (sig : Core.Sig) (d : Core.Decl) : Prop where
  /-- `ctx.prog.sigs` maps `sym` to `sig` -/
  sigs : ctx.prog.sigs sym = some sig
  /-- `ctx.prog.symbolStack` maps `sym` to `d.stack + winStackPad run.built` -/
  stack : ctx.prog.symbolStack sym = d.stack + winStackPad run.built
  /-- `ctx.prog.symbolCost` maps `sym` to `d.bound` -/
  cost : ctx.prog.symbolCost sym = d.bound
  /-- `ctx.prog.symbolSized` maps `sym` to `d.sizeCost` -/
  sized : ctx.prog.symbolSized sym = d.sizeCost

namespace WindowsFn

variable {run : Link.HeadlineRun} {ctx : WindowsProgCtx run} (fn : WindowsFn ctx)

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

/-- Any declaration visible to `fn.step` agrees with `ctx.prog` on signature, stack, cost, and size
cost. -/
private theorem declMeta {d : Core.Decl}
    (hd : d ∈ fn.step.unit.interface.exports ++ fn.step.known) :
    DeclMetaOut ctx d.name d.sig d := by
  have hmem := ctx.step_decl_mem (List.mem_of_getElem? fn.stepAt) hd
  have hnotSvc := ctx.wio.noServiceDecls d hmem
  exact
    { sigs := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hmem]
      stack := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hmem, hnotSvc]
      cost := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hmem]
      sized := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hmem] }

/-- `fn.src.name` agrees with `ctx.prog` on signature, stack, cost, and size cost. -/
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

/-- Any declaration found in `fn.known` agrees with `ctx.prog` on stack, cost, and size cost. -/
private theorem knownDecl {sym : String} {d : Core.Decl}
    (hfk : Core.Decl.find? fn.known sym = some d) : d.name = sym ∧ DeclMetaOut ctx sym d.sig d := by
  have hn : d.name = sym := by simpa using List.find?_some hfk
  have d' := fn.declMeta (fn.known_mem (List.mem_of_find?_eq_some hfk))
  rw [hn] at d'
  exact ⟨hn, d'⟩

/-- Every rewritten function in `fn.parts.rewritten.fns` carries its own signature in
`ctx.prog.sigs`. -/
private theorem rewrittenSig : ∀ g ∈ fn.parts.rewritten.fns, ctx.prog.sigs g.name = some g.sig := by
  intro g mem
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx] at hj
  cases srcFound : fn.step.module.fns[j]? with
  | none => simp [srcFound] at hj
  | some s =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at hj
    subst hj
    obtain ⟨cfn, own, hdecl⟩ :=
      fn.stepFacts.declared j s srcFound (fn.concrete s (List.mem_of_getElem? srcFound))
    obtain ⟨decl, hComp, hRest⟩ := hdecl
    obtain ⟨hExp, hDecl, hCov⟩ := hRest
    have rewAt :
      fn.parts.rewritten.fns[j]? =
        some (Link.inlinedAt fn.step.imports fn.step.module.fns j s) := by
      simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, srcFound]
    have hcore :=
      Link.find?_key (test := (·.name == s.name))
        ⟨Core.Fn.name, by
          rw [fn.rewritten, Link.inlined_names]
          exact ctx.stepsLinked.distinct fn.step (List.mem_of_getElem? fn.stepAt),
          List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts hComp).core] at hcore
    obtain ⟨named, signed, -⟩ := Driver.declare_name hDecl
    have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? hExp))
    have hsigs := d.sigs
    rw [hCov.name, hCov.sig, named, signed, Option.some.inj hcore] at hsigs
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

/-- Every Core call site in `fn.fn.core.body` agrees with `ctx.prog.sigs`. -/
private theorem callSigs :
    ∀ sym sig, (sym, sig) ∈ Lower.callSites fn.fn.core.body → ctx.prog.sigs sym = some sig := by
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
        ctx.step_decl_mem (List.mem_of_getElem? fn.stepAt)
          (List.mem_append_left _ (List.getElem_mem hkExp)),
        by rw [hdn, ← hgn, hgs.1]⟩
  · exact
      ⟨d,
        ctx.step_decl_mem (List.mem_of_getElem? fn.stepAt)
          (List.mem_append_right _ (List.mem_of_find?_eq_some found)),
        by simpa using List.find?_some found⟩

/-- `fn.fn.allocated` passes `Driver.checkCodeLength` under `Driver.fnCostModel`. -/
private theorem codeLengthOk :
    Driver.checkCodeLength windowsLink.toolchain
        (Driver.fnCostModel windowsLink.toolchain fn.fn.core) fn.fn.core fn.fn.allocated =
      .ok () := by
  have hFacts := Driver.compiledFn_facts fn.compiled
  have hcl := hFacts.codeLength
  rwa [hFacts.model] at hcl

/-- `Driver.declare` succeeds on the rebuilt `CompiledFn` with `Driver.fnCostModel`. -/
private theorem declaredModel :
    Driver.declare windowsLink.toolchain fn.known
        ⟨fn.src, fn.fn.core, Driver.fnCostModel windowsLink.toolchain fn.fn.core, fn.fn.allocated⟩ =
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
      ctx.step_decl_mem (List.mem_of_getElem? fn.stepAt)
        (fn.known_mem (List.mem_of_find?_eq_some hfk))
    have hdn : d.name = sym := by simpa using List.find?_some hfk
    exact
      absurd hdn fun hn =>
        ctx.wio.noServiceDecls d hdm
          (by
            rw [hn]
            exact hsvc)

end WindowsFn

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

/-- Selecting a single `Lin.Instr.call` instruction emits `Instr.call c.sym`. -/
private theorem selectInstr_call_mem {c : SelectCallCtx} {pc : Nat} {c1 : List Instr}
    (h1 :
      Backend.SelKit.selectInstr X64.Sel.kit c.ctx pc (.call c.sym c.args c.dsts c.isC) = .ok c1) :
    Instr.call c.sym ∈ c1 := by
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

/-- Selecting any Lin instruction list containing `.call c.sym c.args c.dsts c.isC` emits
`Instr.call c.sym`. -/
private theorem selectCode_call_mem {c : SelectCallCtx} {pc : Nat}
    {code : List (Lin.Instr (Lin.Loc Reg))} {instrs : List Instr}
    (hok : Backend.SelKit.selectCode X64.Sel.kit c.ctx pc code = .ok instrs)
    (hmem : Lin.Instr.call c.sym c.args c.dsts c.isC ∈ code) : Instr.call c.sym ∈ instrs := by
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
    (hsel : windowsLink.kit.select f = .ok instrs) (hsym : sym ∈ Backend.callSyms f.code) :
    Instr.call sym ∈ instrs := by
  simp only [Backend.callSyms, List.mem_filterMap] at hsym
  obtain ⟨instr, hinstr, hmatch⟩ := hsym
  cases instr <;> simp at hmatch
  rename_i sym' args dsts isC
  subst hmatch
  dsimp only [windowsLink, windowsTarget, X64.target, X64.select] at hsel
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
      (.inr
        (selectCode_call_mem (c := { ctx := X64.Sel.kit.ctxOf f, sym := sym', args, dsts, isC })
          (by assumption) hinstr))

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

/-- Every symbol called by `fn.fn.allocated.code` produces a relocation in `fn.step.unit.object`. -/
private theorem WindowsFn.callSym_in_object {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx) {sym : String} (hsym : sym ∈ Backend.callSyms fn.fn.allocated.code) :
    ∃ r ∈ fn.step.unit.object.relocs,
      fn.step.unit.object.symbols[r.symbol]?.map (·.name) = some sym := by
  have hemit := fn.stepFacts.facts.emitted
  rw [← fn.stepFacts.object] at hemit
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn windowsLink_facts ⟨fn.parts.allocated, fn.step.unit.object, hemit⟩
      (List.mem_of_find?_eq_some (Driver.compiledFn_facts fn.compiled).allocated)
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨reloc, hrelMem, hrelSym⟩ :=
    asm_call_reloc hem.assembled (select_call_mem hem.selected hsym)
  rw [← hpfn.asmEq] at hrelMem
  obtain ⟨before, own, hafter⟩ := hpfn.placed.relocs
  obtain ⟨after, hrelBody⟩ := hafter
  obtain ⟨posR, hposR⟩ := List.getElem?_of_mem hrelMem
  obtain ⟨objRel, hownAt, hstepOk⟩ := Linker.mapM_ok_getElem? hrelBody.2.1 hposR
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
        rw [hrelBody.1]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hownAt)), ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    simpa [hrelSym] using hpred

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
private theorem WindowsFn.calleeStackLe {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx) {sym : String} (mem : sym ∈ Backend.callSyms fn.fn.allocated.code) :
    (ctx.prog.placementAt fn.addr).symbolStack sym ≤
      ((Core.Decl.find? fn.known sym).map (·.stack)).getD Driver.cStack +
        winStackPad run.built := by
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
      have hnotDecl := ctx.stepsLinked.cImports fn.step (List.mem_of_getElem? fn.stepAt) sym hc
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
          ctx.extCFn
            ⟨fn.step, List.mem_of_getElem? fn.stepAt, fn.parts, fn.stepFacts.partsOk, fn.fn.core,
              fn.coreMem, sym, pair.2, hsite'⟩
        obtain ⟨_, isC⟩ := hcfn.entry
        obtain ⟨addr, placed, hcCall⟩ := ctx.prog.cMeaning_some isC
        have hsvcC := ctx.svc_cCall_none hsvc placed
        rw [hcCall] at hsvcC
        cases hsvcC
      change ctx.prog.symbolStack sym ≤ Driver.cStack + winStackPad run.built
      simp [WindowsProgCtx.prog, windowsProgram, hnotSvc, hfindNone]
    · by_cases hsb : run.built.stackBound.isSome = true
      · obtain ⟨r, hrMem, hrName⟩ := fn.callSym_in_object mem
        have hstepMem : fn.step.unit ∈ run.units := by
          rw [ctx.stepsLinked.compiles.units]
          exact List.mem_map_of_mem (List.mem_of_getElem? fn.stepAt)
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp svc
        have hmemSvc :
          fn.step.unit.object.symbols[r.symbol]?.map (·.name) ∈
            (Os.windows.serviceCalls.getD []).map (fun p => some p.2) := by
          rw [hrName]
          exact List.mem_map.mpr ⟨p, hpMem, congrArg some hpEq⟩
        exact absurd hmemSvc (ctx.wio.noBoundedService hsb fn.step.unit hstepMem r hrMem)
      · have hpad : winStackPad run.built = 120 := by simp [winStackPad, hsb]
        change ctx.prog.symbolStack sym ≤ Driver.cStack + winStackPad run.built
        rw [hpad]
        simp [WindowsProgCtx.prog, windowsProgram, svc, Driver.cStack]

/-- The stack required by `fn.fn.allocated` fits within `ctx.prog.symbolStack fn.src.name`. -/
private theorem WindowsFn.stackLe {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx) :
    windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated ≤
      ctx.prog.symbolStack fn.src.name := by
  have hfold :=
    foldr_max_pad (ctx.prog.placementAt fn.addr).symbolStack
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
        (Link.stackNeed_callSyms windowsLink (ctx.prog.placementAt fn.addr) fn.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hfold _) 0) ?_)
  rw [Nat.add_zero]
  exact
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
      (Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_of_eq h3.symm))

/-- Every function in `fn.step.module` passes both type and borrow checking for `Inline.checked`. -/
private theorem WindowsFn.checked {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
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
private def WindowsFn.sourceCalls {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx) : List String :=
  fn.fn.core.body.callees ++
    (fn.src.body.callees ++
      (Inline.callees (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src).flatMap
        (·.body.callees))

/-- Every symbol in `wfn.sourceCalls` is either an earlier function in the same module or a
non-generic imported declaration. -/
private theorem windows_fn_sourceCalls {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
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
private structure WindowsFnSite {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) where
  /-- index of `step` in `ctx.steps` -/
  stepIdx : Nat
  /-- compile step containing `srcFn` -/
  step : Link.CompileStep
  /-- intermediate unit parts for `step` -/
  parts : Driver.UnitParts windowsLink.toolchain
  /-- index of `srcFn` in `step.module.fns` -/
  index : Nat
  /-- source Core function -/
  srcFn : Core.Fn

/-- Preconditions for constructing `WindowsFn` at `s`. This is proof-only evidence. -/
private structure WindowsFnSiteReady {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (s : WindowsFnSite ctx) : Prop where
  /-- `s.step` sits at `s.stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[s.stepIdx]? = some s.step
  /-- `Link.StepFacts` witness for `s.step` and `s.parts` -/
  stepFacts : Link.StepFacts windowsLink.toolchain s.step s.parts
  /-- every function in `s.step.module` is concrete -/
  concrete : ∀ g ∈ s.step.module.fns, g.params.isEmpty = true
  /-- `s.srcFn` sits at `s.index` in `s.step.module.fns` -/
  srcAt : s.step.module.fns[s.index]? = some s.srcFn

/-- Lowering, service-lowering, allocation, and placement witness for one compiled function. This
mixes data and proofs. -/
private structure WindowsFnCompiled {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    (fn : Driver.CompiledFn windowsLink.toolchain) where
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- linked entry address -/
  addr : Nat
  /-- lowering `fn.core` produces `flatFn` -/
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  /-- `flatFn` compiles through service lowering, allocation, and placement at `addr` -/
  flatCompiled :
    Link.FlatCompiled (L := windowsLink) flatFn fn.allocated ctx.prog.env
      (ctx.prog.placementAt addr)
  /-- `fn.core.name` resolves to `addr` in `ctx.prog` -/
  placed : ctx.prog.symbolAddr fn.core.name = some addr
  /-- the function's local data block is aligned to `flatFn.dataAlign` -/
  dataAligned :
    ∀ sp,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.dataAddrAt (windowsLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside `fn.allocated.dataBytes` -/
  dataFits : flatFn.dataBytes ≤ (windowsLink.frameOf fn.allocated).dataBytes

/-- Unpacks `Driver.compileUnitParts`, `Link.serviceLower_allocate_ok`, `Link.emitModule_fn`, and
`ctx.peLink.fn_placed_user` into `WindowsFnCompiled`. -/
private theorem windows_fn_compiled {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    {s : WindowsFnSite ctx} {fn : Driver.CompiledFn windowsLink.toolchain}
    (ready : WindowsFnSiteReady s)
    (hCore :
      Driver.compiledFn windowsLink.toolchain s.parts s.srcFn = .ok fn ∧
        (s.parts.rewritten.fns.map (·.name)).Nodup ∧
        fn.core ∈ s.parts.rewritten.fns ∧ fn.core.name = s.srcFn.name) :
    Nonempty (WindowsFnCompiled ctx fn) := by
  have facts := Driver.compiledFn_facts hCore.1
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : fn.allocated.name = s.srcFn.name := by
    simpa using List.find?_some facts.allocated
  obtain ⟨flatMod, hLower, hRestMod⟩ :=
    (Driver.compileUnitParts_facts ready.stepFacts.partsOk).lowered
  obtain ⟨hLen, hEach⟩ := Link.serviceLower_allocate_ok (L := windowsLink) hRestMod.2
  obtain ⟨pos, allocAt⟩ := List.getElem?_of_mem allocMem
  have posLin : pos < (linearize flatMod).fns.length := by
    rw [← hLen]
    exact (List.getElem?_eq_some_iff.mp allocAt).1
  obtain ⟨allocFn, hAllocPos, hBind⟩ := hEach pos _ (List.getElem?_eq_getElem posLin)
  obtain rfl : allocFn = fn.allocated := Option.some.inj (hAllocPos.symm.trans allocAt)
  obtain ⟨servFn, hServOk, hRunOk⟩ := Bytes.bind_eq_ok.mp hBind
  have posFlat : pos < flatMod.fns.length := by simpa [linearize] using posLin
  obtain ⟨g, gMem, gLowered⟩ :=
    Linker.mapM_ok_result (Link.lower_fns hLower) _ (List.getElem_mem posFlat)
  have gIsCore : g = fn.core :=
    Link.eq_of_key hCore.2.1 gMem hCore.2.2.1
      (by
        rw [← Link.lowerFn_name gLowered,
          (by simp [linearize, Linearize.fn] :
            flatMod.fns[pos].name = (linearize flatMod).fns[pos].name),
          ← Link.serviceLowerFn_name hServOk]
        simpa [hCore.2.2.2, ← allocName] using
          (Link.runFn_keeps (R := Reg) ⟨X64.regConv, servFn, fn.allocated, 64⟩ hRunOk).1.symm)
  subst gIsCore
  have hemit := ready.stepFacts.facts.emitted
  rw [← ready.stepFacts.object] at hemit
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn windowsLink_facts ⟨s.parts.allocated, s.step.unit.object, hemit⟩ allocMem
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨addr, bytes, hpl⟩ :=
    ctx.peLink.fn_placed_user (ctx.objAt ready.stepAt) hpfn.placed fun r hr => by
      rw [hpfn.asmEq] at hr ⊢
      exact X64.link_facts.relocs instrs asm hem.assembled r hr
  exact
    ⟨{  flatFn := flatMod.fns[pos]
        addr
        lowered := gLowered
        flatCompiled :=
          { backend := by simpa [linearize] using hBind
            emitted :=
              ⟨instrs, asm, bytes, hem.selected, hem.assembled,
                Nat.dvd_iff_mod_eq_zero.mp hpl.aligned, by
                change patchedBytes _ _ = _
                rw [X64.patchedBytes_eq (ctx.prog.placementAt addr) hem.assembled, ← hpfn.asmEq]
                exact hpl.patched (ctx.prog.placementAt addr) rfl rfl, hpl.piece⟩ }
        placed := by
          change ctx.peLink.link.symbolAddr fn.core.name = some addr
          have hsym := hpl.symbolAddr
          rwa [hpfn.nameEq, allocName, ← hCore.2.2.2] at hsym
        dataAligned := fun sp hsp =>
          Link.dataAddrAt_aligned _ hsp
            (Link.checkDataAlign_mem hRestMod.1 _ (List.getElem_mem posFlat))
        dataFits := by
          show flatMod.fns[pos].dataBytes ≤ fn.allocated.dataBytes
          rw [(Link.runFn_keeps (R := Reg) ⟨X64.regConv, servFn, fn.allocated, 64⟩ hRunOk).2,
            Link.serviceLowerFn_dataBytes hServOk]
          simp [linearize, Linearize.fn] }⟩

/-- `WindowsFnSiteReady` yields `WindowsFn` and its `sourceCalls` invariant at `s`. -/
private theorem windows_fn_at {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {s : WindowsFnSite ctx} (ready : WindowsFnSiteReady s) :
    ∃ fn : WindowsFn ctx,
      fn.src = s.srcFn ∧
        ∀ sym ∈ fn.sourceCalls,
          sym ∈ (s.step.module.fns.take s.index).map (·.name) ∨
            ∃ decl ∈ s.step.known, decl.name = sym ∧ decl.generic = none := by
  have hrew : s.parts.rewritten.fns = Link.inlined s.step.imports s.step.module.fns := by
    rw [ready.stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, Link.inlined,
      List.filter_eq_self.mpr ready.concrete]
    rfl
  have rwNodup : (s.parts.rewritten.fns.map (·.name)).Nodup := by
    rw [hrew, Link.inlined_names]
    exact ctx.stepsLinked.distinct s.step (List.mem_of_getElem? ready.stepAt)
  obtain ⟨cfn, own, hDecl⟩ :=
    ready.stepFacts.declared s.index s.srcFn ready.srcAt
      (ready.concrete s.srcFn (List.mem_of_getElem? ready.srcAt))
  obtain ⟨decl, hComp, hRest⟩ := hDecl
  obtain ⟨hExp, hDeclOk, hCov⟩ := hRest
  have rewAt :
    s.parts.rewritten.fns[s.index]? =
      some (Link.inlinedAt s.step.imports s.step.module.fns s.index s.srcFn) := by
    simp [hrew, Link.inlined, List.getElem?_mapIdx, ready.srcAt]
  have hcore : cfn.core = Link.inlinedAt s.step.imports s.step.module.fns s.index s.srcFn := by
    have h :=
      Link.find?_key (test := (·.name == s.srcFn.name))
        ⟨Core.Fn.name, rwNodup, List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts hComp).core] at h
    exact Option.some.inj h
  have coreName : cfn.core.name = s.srcFn.name := by
    rw [hcore]
    rfl
  have coreMem : cfn.core ∈ s.parts.rewritten.fns :=
    List.mem_of_getElem?
      (by
        rw [← hcore] at rewAt
        exact rewAt)
  obtain ⟨comp⟩ := windows_fn_compiled ready ⟨hComp, rwNodup, coreMem, coreName⟩
  obtain ⟨declName, -, -⟩ := Driver.declare_name hDeclOk
  let wfn : WindowsFn ctx :=
    { stepIdx := s.stepIdx, step := s.step, parts := s.parts, index := s.index, src := s.srcFn,
      fn := cfn, own, decl, flatFn := comp.flatFn, addr := comp.addr, stepAt := ready.stepAt,
      stepFacts := ready.stepFacts, concrete := ready.concrete, found := ready.srcAt,
      compiled := hComp, exported := hExp, declared := hDeclOk, covers := hCov, core := hcore,
      lowered := comp.lowered, coreMem, rewritten := hrew, flatCompiled := comp.flatCompiled,
      placed := by
        have hp := comp.placed
        rwa [coreName] at hp,
      inDecls := by
        have h :=
          List.mem_map_of_mem (f := Core.Decl.name)
            (ctx.step_decl_mem (List.mem_of_getElem? ready.stepAt)
              (List.mem_append_left _ (List.mem_of_getElem? hExp)))
        rwa [hCov.name, declName, coreName] at h,
      dataAligned := comp.dataAligned, dataFits := comp.dataFits }
  exact ⟨wfn, rfl, windows_fn_sourceCalls wfn⟩

/-! ## Callee realisation, `CoreCompiled`, and function realisation -/

/-- Narrowed program view for verifying callees of a single `WindowsFn`. This mixes data and
proofs. -/
private structure WindowsNarrow {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) where
  /-- the function whose callees are being verified -/
  fn : WindowsFn ctx
  /-- narrowed Core environment -/
  core' : Core.Env
  /-- narrowed per-symbol step cost map -/
  cost' : String → Option Nat

/-- Shorthand for the narrowed `Link.ProgramCode` of `n`. -/
private abbrev WindowsNarrow.prog {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) :=
  ctx.prog.narrow n.core' n.cost'

/-- Classification of a call symbol inside an allocated Windows function. This is proof-only
evidence. -/
private inductive WindowsCallKind {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (sym : String) : Prop where
  |
  user (decl : Core.Decl) (hdm : decl ∈ CompiledUnit.exports run.units) (hdn : decl.name = sym)
    (hreal : n.prog.Realises sym)
    (hhid : n.fn.fn.allocated.hiddenCalls.contains sym = ctx.prog.hiddenResult sym)
  |
  extern (sig : Core.Sig) (hcfn : ctx.prog.CFn sym sig)
    (hhid : n.fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig)
  |
  service (hsvc : sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (hcost : ∀ c, n.cost' sym = some c → 30 ≤ c)

/-- Every symbol called by `n.fn.fn.allocated.code` falls into `WindowsCallKind`. -/
private theorem windows_fn_codeSyms {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (hNarReal : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms n.fn.fn.allocated.code → ∀ c, n.cost' sym = some c → 30 ≤ c)
    (hHiddenEq : n.fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 n.fn.fn.core.body) :
    ∀ sym ∈ Backend.callSyms n.fn.fn.allocated.code, WindowsCallKind n sym := by
  have hExtCFn := fun sym sig site =>
    ctx.extCFn
      ⟨n.fn.step, List.mem_of_getElem? n.fn.stepAt, n.fn.parts, n.fn.stepFacts.partsOk,
        n.fn.fn.core, n.fn.coreMem, sym, sig, site⟩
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
      have hnotDecl := ctx.stepsLinked.cImports n.fn.step (List.mem_of_getElem? n.fn.stepAt) sym hc
      rw [← hdn] at hnotDecl
      exact absurd (List.mem_map_of_mem (f := Core.Decl.name) hdm) hnotDecl
  · obtain ⟨pair, site, hsymEq⟩ := List.mem_map.mp extern
    have site' : (sym, pair.2) ∈ Lower.externSites n.fn.fn.core.body := by
      rw [← hsymEq]
      exact site
    have hcfn := hExtCFn sym pair.2 site'
    have hnotDecl :=
      ctx.stepsLinked.cImports n.fn.step (List.mem_of_getElem? n.fn.stepAt) sym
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
      obtain ⟨addr, placed, -⟩ := ctx.prog.cMeaning_some isC
      have h1 := windowsLink_facts.cHidden_made ctx.prog.env addr sym pair.2 (hcfn.made addr placed)
      have h2 :=
        windowsLink_facts.cHidden_made ctx.prog.env addr sym sig'
          ((hExtCFn sym sig' site'').made addr placed)
      have heq : Lower.Convention.hiddenOf .w64 pair.2 = Lower.Convention.hiddenOf .w64 sig' :=
        h1.symm.trans h2
      rwa [heq]
  · exact .service svc (hSvcCost sym svc hsym)

/-- Symbol name, entry address, and Linux syscall number for a Windows runtime stub. This is
data. -/
private structure WindowsStubInfo where
  /-- runtime service symbol name -/
  sym : String
  /-- linked entry address of the stub -/
  addr : Nat
  /-- Linux syscall number, `0`, `1`, or `60` -/
  svcNum : Nat

/-- A placed runtime stub inside `ctx.prog` satisfies `ServiceStubReady`. -/
private theorem windows_service_stub_ready {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) {info : WindowsStubInfo}
    (hsvc : info.sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd)
    (hplaced :
      RuntimeStubPlaced ctx.prog.env.2 ctx.peLink.userCode
        { code := ctx.peLink.userCode
          codeBase := info.addr
          symbolAddr := fun s =>
            if Pe.kernel32Imports.any (·.symbol == s) then ctx.peLink.link.symbolAddr s else none
          symbolStack := fun _ => 0 } info.svcNum) :
    ServiceStubReady
      { env := ctx.prog.env.1
        loaded := ctx.prog.env.2
        code := ctx.peLink.userCode
        rtPlacement :=
          { code := ctx.peLink.userCode
            codeBase := info.addr
            symbolAddr := fun s =>
              if Pe.kernel32Imports.any (·.symbol == s) then ctx.peLink.link.symbolAddr s else none
            symbolStack := fun _ => 0 }
        number := info.svcNum
        calls := n.prog.calls
        need := (ctx.prog.placementAt n.fn.addr).symbolStack info.sym
        placed := hplaced } := by
  have himp64 : ∀ i ∈ run.loaded.imports, i.entry < 2 ^ 64 := fun i hi => by
    obtain ⟨_, _, hbound47⟩ := ctx.peLink.imports_bounds
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi
    have hb := ctx.peLink.import_entry_le hk
    rw [← hkeq]
    omega
  have hstdEq : ctx.prog.env.2.stdHandles = run.config.stdHandles := by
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
          Option.map (cCallMeaning ctx.prog.env.1.oracle)
              (ctx.prog.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat)) =
            none at hc
        cases hf : ctx.prog.env.1.cEntries.find? (·.addr == (BitVec.ofNat 64 a).toNat) with
        | none => rfl
        | some _ =>
          rw [hf] at hc
          cases hc
      needGe := by simp [WindowsProgCtx.prog, windowsProgram, hsvc] }

/-- Preconditions for `windows_fn_callee_ok`. This is proof-only evidence. -/
private structure WindowsCalleeReady {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (sym : String) (addr : Nat) : Prop where
  /-- classification of `sym` as a user, extern, or service callee -/
  kind : WindowsCallKind n sym
  /-- `sym` resolves to `addr` -/
  addrAt : (ctx.prog.placementAt n.fn.addr).symbolAddr sym = some addr
  /-- no C entry sits at `addr` -/
  noCEntry : windowsTarget.cCall n.prog.env addr = none
  /-- service symbols have no hidden-result convention and satisfy minimum stack room -/
  impAllowed :
    ∀ s ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      s ∉ n.fn.fn.allocated.hiddenCalls ∧ windowsTarget.retBytes ≤ ctx.prog.symbolStack s

/-- Any non-C-entry callee classified by `WindowsCallKind` satisfies `windowsTarget.RealisesWithin`. -/
private theorem windows_fn_callee_ok {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) {sym : String} {addr : Nat} (ready : WindowsCalleeReady n sym addr) :
    windowsTarget.RealisesWithin n.prog.env (ctx.prog.placementAt n.fn.addr).code addr
      ((ctx.prog.placementAt n.fn.addr).symbolStack sym)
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
    obtain ⟨svcNum, hsvcEq⟩ := windowsService_mem_iff.mp hsvc
    obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ :=
      windows_rtStub_placed (spec :=
        ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
          run.config, run.loaded⟩)
        ctx.peLink hsvcEq
    obtain rfl : addr = rtAddr := Option.some.inj (ready.addrAt.symm.trans hrtAddr)
    rw [show n.fn.fn.allocated.hiddenCalls.contains sym = false by
        simp [(ready.impAllowed sym hsvc).1]]
    have hsymPlaced : hplaced.symbol = sym := by
      have hs := hplaced.service
      rcases windowsService_cases hsvcEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact (Option.some.inj hs).symm
    have hstub :=
      callServiceStub_realises
        (windows_service_stub_ready n (info := ⟨sym, addr, svcNum⟩) hsvc hplaced)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    obtain ⟨steps, final, hres⟩ :=
      hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef
        (by
          rw [hsymPlaced]
          simpa [Link.ProgramCode.narrow, windowsTarget, X64.target] using hmean)
    exact
      ⟨steps, final, hres.1, hres.2.1, hres.2.2.1, fun b hb =>
        Nat.le_trans (hres.2.2.2 30 rfl) (hcostPos b hb)⟩

/-- Service symbols have no hidden-result convention and satisfy the minimum stack room. -/
private theorem windows_fn_service_allowed {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body) :
    ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.fn.allocated.hiddenCalls ∧ windowsTarget.retBytes ≤ ctx.prog.symbolStack sym := by
  intro sym hsvc
  refine
    ⟨fun hmem => ?_, by simp [WindowsProgCtx.prog, windowsProgram, hsvc, windowsTarget, X64.target]⟩
  rw [hHiddenEq] at hmem
  rcases Link.FnBuild.mem_hiddenCalls.mp (List.contains_iff_mem.mpr hmem) with ⟨sig, site, -⟩ |
    ⟨sig, site, -⟩
  · obtain ⟨decl, hdm, rfl⟩ := fn.declMem sym sig site
    exact ctx.wio.noServiceDecls decl hdm hsvc
  · have hcfn :=
      ctx.extCFn
        ⟨fn.step, List.mem_of_getElem? fn.stepAt, fn.parts, fn.stepFacts.partsOk, fn.fn.core,
          fn.coreMem, sym, sig, site⟩
    obtain ⟨_, isC⟩ := hcfn.entry
    obtain ⟨addr, placed, hc⟩ := ctx.prog.cMeaning_some isC
    have hsvcC := ctx.svc_cCall_none hsvc placed
    rw [hc] at hsvcC
    cases hsvcC

/-- Every call in `windowsServiceCalls` for a classified callee appends to `world` and preserves
memory regions. -/
private theorem windows_fn_call_appends_regions {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) {sym : String} (hkind : WindowsCallKind n sym) :
    ∀ world args mem outcome,
      windowsServiceCalls (windowsTarget.oracle ctx.prog.env) n.prog.calls sym world args mem =
          some outcome →
        world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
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
    obtain ⟨addr, placed, hcCall⟩ := ctx.prog.cMeaning_some isC
    have hcCall' : windowsTarget.cCall ctx.prog.env addr = some meaning := hcCall
    have hnotSvc := ctx.not_windowsService_of_cCall placed (by simp [hcCall'])
    erw [windowsServiceCalls_eq_self hnotSvc] at hcall
    have isC' : n.prog.cMeaning sym = some meaning := isC
    erw [Link.ProgramCode.calls, isC'] at hcall
    exact
      ⟨X64.link_facts.cCall_appends ctx.prog.env.1 addr meaning hcCall world args mem outcome hcall,
        X64.link_facts.cCall_keepsRegions ctx.prog.env.1 addr meaning hcCall world args mem outcome
          hcall⟩
  | service hsvc _ =>
    obtain ⟨_, hs⟩ := windowsService_mem_iff.mp hsvc
    unfold windowsServiceCalls at hcall
    rw [hs] at hcall
    dsimp only at hcall
    split at hcall
    · split at hcall
      · exact Link.perform_appends_regions (c := ⟨_, world, mem, _, outcome⟩) hcall
      · cases hcall
    · cases hcall

/-- All callees in `n.fn.fn.allocated.code` satisfy `windowsTarget.CalleesWithin`. -/
private theorem windows_fn_callees_realise {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (hNarReal : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym)
    (hSvcCost :
      ∀ sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms n.fn.fn.allocated.code → ∀ c, n.cost' sym = some c → 30 ≤ c) :
    windowsTarget.CalleesWithin n.prog.env (ctx.prog.placementAt n.fn.addr)
      (windowsServiceCalls (windowsTarget.oracle n.prog.env) n.prog.calls) n.cost'
      (Backend.callSyms n.fn.fn.allocated.code) n.fn.fn.allocated.hiddenCalls := by
  have hHiddenEq : n.fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 n.fn.fn.core.body := by
    obtain ⟨servicedFn, hServ, hRun⟩ := n.fn.flatCompiled.backend_split
    exact
      (Link.runFn_hidden (R := Reg) ⟨X64.regConv, servicedFn, n.fn.fn.allocated, 64⟩ hRun).2.trans
        ((Link.serviceLowerFn_hiddenCalls hServ).trans (Link.lowerFn_hidden n.fn.lowered).2)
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
      have hnotSvc := ctx.not_windowsService_of_cCall haddr (by simp [hcCall])
      erw [windowsServiceCalls_eq_self hnotSvc] at hcall
      have hcMean : n.prog.cMeaning sym = some meaning := by
        unfold Link.ProgramCode.cMeaning
        have haddr' : ctx.prog.symbolAddr sym = some addr := haddr
        rw [haddr', Option.bind_some]
        exact hcCall
      rw [Link.ProgramCode.calls, hcMean] at hcall
      exact hcall
    | service hsvc _ =>
      have hnone := ctx.svc_cCall_none hsvc haddr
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
            (X64.link_facts.cHidden_made ctx.prog.env.1 addr sym sig (hcfn.made addr haddr))).symm
    | service hsvc _ => simp [ctx.svc_cCall_none hsvc haddr] at hcCall

/-- The `WindowsCoreSite` associated with `n`. -/
private def WindowsNarrow.coreSite {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) : WindowsCoreSite :=
  { core := n.prog.coreCtx
    fn := n.fn.fn.core
    flatFn := n.fn.flatFn
    allocated := n.fn.fn.allocated
    env := ctx.prog.env
    placement := ctx.prog.placementAt n.fn.addr
    calls := n.prog.calls }

/-- Extern calls inside `n.fn.fn.core` satisfy `Lower.Premises.externs`. -/
private theorem windows_fn_lower_externs {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (free : Nat → Bool) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.externSites n.fn.fn.core.body →
        Lower.RealisesC .w64 free sig
          (fun vals world => n.prog.coreCtx.callExtern (.cfn sym) sig vals world)
          fun world words mem out =>
          (Link.flatCtx windowsLink ctx.prog.env
                  (windowsServiceCalls (windowsTarget.oracle ctx.prog.env) n.prog.calls)).env
              sym world (words.map (BitVec.ofNat 64)) mem =
            some out := by
  intro sym sig member
  have hcfn :=
    ctx.extCFn
      ⟨n.fn.step, List.mem_of_getElem? n.fn.stepAt, n.fn.parts, n.fn.stepFacts.partsOk,
        n.fn.fn.core, n.fn.coreMem, sym, sig, member⟩
  obtain ⟨meaning, isC⟩ := hcfn.entry
  obtain ⟨addr, placed, hcCall⟩ := ctx.prog.cMeaning_some isC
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
  have hcCall' : windowsTarget.cCall ctx.prog.env addr = some meaning := hcCall
  erw [windowsServiceCalls_eq_self (ctx.not_windowsService_of_cCall placed (by simp [hcCall'])), hc]
  exact ran

/-- `n.coreSite` satisfies `Link.CoreCompiled` once all Core callees are realised. -/
private theorem windows_fn_coreCompiled {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (n : WindowsNarrow ctx) (hCallees : ∀ sym ∈ n.fn.fn.core.body.callees, n.prog.Realises sym) :
    Link.CoreCompiled (L := windowsLink) rfl n.coreSite.core n.coreSite.fn n.coreSite.flatFn
      n.coreSite.allocated n.coreSite.env n.coreSite.placement
      (windowsServiceCalls (windowsLink.oracle n.coreSite.env) n.coreSite.calls) :=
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
                windowsLink.stackNeed n.coreSite.placement n.fn.fn.allocated,
                Link.stackBytes_le_stackNeed windowsLink _ n.fn.fn.allocated, room⟩
              above (Nat.lt_of_lt_of_le below (Nat.add_le_add_left n.fn.dataFits _)),
            Nat.le_trans (Nat.add_le_add_left n.fn.dataFits _)
              (Link.dataBlock_below
                ⟨windowsLink.frameOf n.fn.fn.allocated, sp,
                  windowsLink.stackNeed n.coreSite.placement n.fn.fn.allocated,
                  Link.stackBytes_le_stackNeed windowsLink _ n.fn.fn.allocated, room⟩
                noWrap)⟩
        callees := fun sym sig member => by
          obtain ⟨decl, hdm, rfl⟩ := n.fn.declMem sym sig member
          have callee := hCallees decl.name (Driver.mem_callees_of_callSites member)
          exact
            (Link.canonical_realises
                  ⟨n.prog.core, ctx.prog.sigs, decl.name, n.fn.callSigs decl.name sig member,
                    (callee.typed sig (n.fn.callSigs decl.name sig member)).representable
                      windowsLink.width⟩
                  callee.appends _).flat
              fun world _ mem out called => by
              show
                windowsServiceCalls (windowsTarget.oracle ctx.prog.env) n.prog.calls decl.name world
                    _ mem =
                  some out
              erw [windowsServiceCalls_eq_self
                  (windowsService_none_of_not_mem (ctx.wio.noServiceDecls decl hdm)),
                n.prog.calls_of_noC callee.noC]
              exact called
        externs := windows_fn_lower_externs n _
        syscalls := fun n' sig hs => Driver.linuxAgrees_sound (hCoreRec.2 n' sig hs)
        checked := hCoreRec.1
        calleesRefFree := fun sym member => (hCallees sym member).refFree } }

/-- The inlined body `fn.fn.core` refines `ctx.prog.core fn.src.name` on reference-free inputs. -/
private theorem windows_fn_inlined {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        ctx.prog.core fn.src.name vals world = some r →
        fn.fn.core.meaning ctx.prog.coreCtx vals world = some r := by
  have hSrcMean : ctx.prog.core fn.src.name = fn.src.meaning ctx.prog.coreCtx :=
    ctx.stepsLinked.means.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have pubMean :
    ∀ decl ∈ fn.step.imports,
      ∀ body,
        decl.inlineBody = some body → ctx.prog.core body.name = body.meaning ctx.prog.coreCtx := by
    intro decl hd body hb
    obtain ⟨j, _, hStep⟩ := ctx.import_earlier fn.stepAt (List.mem_append_left _ hd)
    obtain ⟨s, hsAt, hsExp⟩ := hStep
    obtain ⟨_, sFacts⟩ := (ctx.stepsLinked.compiles.compile j s hsAt).compiles.facts
    obtain ⟨hmem, hplain'⟩ := sFacts.published decl hsExp body hb
    exact ctx.stepsLinked.means.self run.oracle s (List.mem_of_getElem? hsAt) body hmem hplain'
  intro vals world r free called
  rw [hSrcMean] at called
  have same :=
    Inline.statement ctx.prog.coreCtx (Link.callableAt fn.step fn.index)
      (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index)) fn.src vals world r
      ⟨fun g hg =>
        (Link.visible_cases (List.mem_filter.mp hg).1).elim (fun ⟨d, hi, hp⟩ => pubMean d hi g hp)
          (fun ⟨_, _, hf⟩ =>
            ctx.stepsLinked.means.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) g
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
  obtain ⟨r', eq, hr'⟩ := Option.map_eq_some_iff.mp same
  cases r
  cases r'
  cases hr'
  exact eq

/-- Every call in a narrowed `windowsProgram` appends to `world`. -/
private theorem windowsProgram_callsAppends {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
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
    obtain ⟨addr, _, hcCall⟩ := ctx.prog.cMeaning_some hcMean
    exact X64.link_facts.cCall_appends _ addr meaning hcCall w a m o hc

/-- Every Core callee of `fn.fn.core` remains realised under sized-charge narrowing. -/
private theorem windows_fn_realisesCharged {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    let charges : String → Option Nat := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).or (ctx.prog.symbolCost sym)
    let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
    ∀ sym ∈ fn.fn.core.body.callees,
      (ctx.prog.narrow (ctx.prog.core.restrict narrowing) charges).Realises sym := by
  intro charges narrowing sym member
  have realised := hCallees sym (List.mem_append_left _ member)
  refine realised.narrow (fun vals world r called => ?_) (fun addr placed => ?_)
  · cases hn : narrowing sym <;> simp [Core.Env.restrict, hn] at called ⊢
    · exact called
    · exact (Core.FnMeaning.restrict_some called).1
  · cases hch : Driver.sizedCharge fn.known fn.fn.core sym with
    | none =>
      have hchargeEq : charges sym = ctx.prog.symbolCost sym := by simp [charges, hch]
      rw [hchargeEq]
      exact
        (realised.codeCanonical placed).mono fun _sp _mem w a m _o called =>
          Link.canonicalCalls_mono (width := windowsLink.width)
            ⟨ctx.prog.core.restrict narrowing, ctx.prog.sigs, sym, w, a, m⟩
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
            ⟨ctx.prog.core.restrict narrowing, ctx.prog.sigs, sym, w, a, m⟩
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
private structure WindowsCoreBoundReady {run : Link.HeadlineRun} {ctx : WindowsProgCtx run}
    (fn : WindowsFn ctx) (cb : WindowsCoreBound) : Prop where
  /-- selected code length check succeeded with `cb.length` -/
  lengthOk : windowsLink.toolchain.codeLength fn.fn.allocated = .ok cb.length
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
          (windowsLink.toolchain.maxInstrLen fn.fn.allocated) cb.calls ≤
        cb.bound vals

/-- Under the checked bound `cb`, `fn` satisfies `Link.RealisesCoreAt`. -/
private theorem windows_fn_coreWithinBy {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym)
    {cb : WindowsCoreBound} (cbReady : WindowsCoreBoundReady fn cb) :
    Link.RealisesCoreAt (L := windowsLink)
      { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
        addr := (ctx.prog.placementAt fn.addr).codeBase,
        need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (fun vals => some (cb.bound vals)) (ctx.prog.core fn.src.name) := by
  let charges : String → Option Nat := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).or (ctx.prog.symbolCost sym)
  let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
  let n : WindowsNarrow ctx := ⟨fn, ctx.prog.core.restrict narrowing, charges⟩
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
          Core.Fn.meaning_restrict ⟨ctx.prog.coreCtx, fn.fn.core, vals, w⟩
            (Core.Fn.sitesAgree ctx.prog.coreCtx fn.fn.core narrowing fun _ _ isSome => by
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
          have hlenGe :=
            windowsLink_facts.codeLength_ge fn.fn.allocated cb.length instrs cbReady.lengthOk
              selected
          exact
            Nat.le_trans
              (Link.machineBound_mono_length _ span (windowsLink.kit.maxInstrLen fn.fn.allocated)
                cb.calls hlenGe)
              (hle vals) }

/-- A `Link.RealisesCore` proof for `fn` yields `windowsTarget.RealisesWithin` for its canonical
call semantics. -/
private theorem windows_fn_withinCanonical {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} {spec : Option Nat × Core.FnMeaning}
    (hTyped : TypeSound.MeaningFits fn.src.sig spec.2)
    (hCore :
      Link.RealisesCore (L := windowsLink)
        { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
          addr := (ctx.prog.placementAt fn.addr).codeBase,
          need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
          sig := fn.src.sig, hbits := rfl }
        spec.1 spec.2) :
    Link.RealisesWithin (ctx.prog.site fn.addr fn.src.name) spec.1
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls windowsLink.width (fun _ => spec.2) ctx.prog.sigs fn.src.name world args
            mem =
          some outcome) := by
  have kind : ctx.prog.hiddenResult fn.src.name = Lower.Convention.hiddenOf .w64 fn.src.sig := by
    rw [Link.ProgramCode.hiddenResult, fn.declFacts.sigs]
    rfl
  have canonical :=
    Link.realisesCore_canonical
      ⟨fun _ => spec.2, ctx.prog.sigs, fn.src.name, fn.declFacts.sigs,
        hTyped.representable windowsLink.width⟩
      hCore
  erw [← kind] at canonical
  exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stackLe canonical

/-- Under its declared step bound, `fn` satisfies `Link.RealisesCore`. -/
private theorem windows_fn_unsizedCore {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    Link.RealisesCore (L := windowsLink)
      { env := ctx.prog.env, code := (ctx.prog.placementAt fn.addr).code,
        addr := (ctx.prog.placementAt fn.addr).codeBase,
        need := windowsLink.stackNeed (ctx.prog.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (ctx.prog.symbolCost fn.src.name) (ctx.prog.core fn.src.name) := by
  cases symbolIs : ctx.prog.symbolCost fn.src.name with
  | none =>
    let n : WindowsNarrow ctx := ⟨fn, ctx.prog.core, ctx.prog.symbolCost⟩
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
                  (windowsLink.toolchain.maxInstrLen fn.fn.allocated) calls
                  (Lower.tickBoundAt_le .w64 fn.fn.core fn.flatFn vals))
                hbound.leBound })

/-- The sized-cost obligation of `ctx.prog.Realises fn.src.name` holds from `WindowsNarrow`. -/
private theorem windows_fn_sized_realises {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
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
      ⟨hsized.lengthOk, hsized.calleesBounded, hsized.callsOk, hsized.leSized⟩
  rw [sameSig] at core
  exact
    windows_fn_withinCanonical ctx (spec := (some n, (ctx.prog.core fn.src.name).restrict allowed))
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
private theorem windows_fn_realises {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {fn : WindowsFn ctx} (hCallees : ∀ sym, sym ∈ fn.sourceCalls → ctx.prog.Realises sym) :
    ctx.prog.Realises fn.src.name := by
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  have hSrcMean : ctx.prog.core fn.src.name = fn.src.meaning ctx.prog.coreCtx :=
    ctx.stepsLinked.means.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]
    rfl
  have inlined := windows_fn_inlined ctx hCallees
  have premises :=
    TypeSound.FnPremises.mk (ctx := ctx.prog.coreCtx) (f := fn.fn.core) hCoreRec.1.1 hCoreRec.1.2
      (fun sym sig member =>
        (hCallees sym (List.mem_append_left _ (Driver.mem_callees_of_callSites member))).typed sig
          (fn.callSigs sym sig member))
      (fun sym member => (hCallees sym (List.mem_append_left _ member)).refFree)
  have typed : TypeSound.MeaningFits fn.src.sig (ctx.prog.core fn.src.name) := by
    have hfits := TypeSound.fn_fits premises
    rw [sameSig] at hfits
    exact hfits.mono inlined
  have noC :
    ∀ addr,
      ctx.prog.symbolAddr fn.src.name = some addr → windowsTarget.cCall ctx.prog.env addr = none :=
    fun addr haddr => by
    obtain rfl : addr = fn.addr := Option.some.inj (haddr.symm.trans fn.placed)
    obtain ⟨em⟩ := Link.emittedCode_of fn.flatCompiled
    exact ctx.noCUser fn.inDecls (ctx.peLink.userCode_lt_2p64 em.placed) haddr
  refine
    ⟨fun addr found => ?_, noC, fun addr _ => ?_, fun sig found => by
      rw [Option.some.inj (found.symm.trans fn.declFacts.sigs)]
      exact typed, fun args world _ called =>
      Core.Fn.meaning_world ⟨ctx.prog.coreCtx, fn.src, args, world⟩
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
      Link.RealisesWithin.mono (site := ctx.prog.site fn.addr fn.src.name) ?_
        (windows_fn_withinCanonical ctx (spec := (ctx.prog.symbolCost fn.src.name, _)) typed
          hunsized)
    intro _sp _mem _w _a _m _o called
    unfold Link.ProgramCode.canonical at called
    erw [ctx.prog.calls_of_noC noC] at called
    exact called
  · exact
      Nat.le_trans
        (Nat.le_trans
          (by simp [windowsTarget, X64.target, Backend.Frame.stackBytes] :
            windowsTarget.retBytes ≤ (windowsTarget.frameOf fn.fn.allocated).stackBytes)
          (Link.stackBytes_le_stackNeed windowsLink (ctx.prog.placementAt fn.addr) fn.fn.allocated))
        fn.stackLe

/-- Strong induction across compile steps and module functions proving every concrete function is
realised in `ctx.prog`. -/
private theorem windows_steps_realise {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (index : Nat) (srcFn : Core.Fn),
          step.module.fns[index]? = some srcFn →
            srcFn.params.isEmpty = true → ctx.prog.Realises srcFn.name := by
  intro stepIdx
  induction stepIdx using Nat.strongRecOn with
  | ind stepIdx ihStep =>
    intro step hstepAt
    obtain ⟨parts, stepFacts⟩ :=
      (ctx.stepsLinked.compiles.compile stepIdx step hstepAt).compiles.facts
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
      · obtain ⟨j, hjLt, hEarlier⟩ := ctx.import_earlier hstepAt hdKnown
        obtain ⟨s', hsAt, hsExp⟩ := hEarlier
        obtain ⟨_, sFacts⟩ := (ctx.stepsLinked.compiles.compile j s' hsAt).compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hsExp
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hdGen
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h
          exact h.symm
        rw [← hdName, ← hfName]
        exact ihStep j hjLt s' hsAt posDecl f hfAt hfPlain

/-! ## Reactor stub placement and `Link.ReactorCode` construction -/

/-- Placement facts for the `_start` reactor entry stub in a PE-loaded image. This is proof-only
evidence. -/
private structure WindowsStubPlacedOut {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    (instrs : List Instr) (asm : AsmOut) (stubBytes : List UInt8) : Prop where
  /-- assembling `instrs` produces `asm` -/
  assembled : X64.assemble instrs = .ok asm
  /-- the loaded entry point respects `windowsLink.codeAlign` -/
  aligned : run.loaded.entry % windowsLink.codeAlign = 0
  /-- patching `asm` at `run.loaded.entry` produces `stubBytes` -/
  patched : patchedBytes (ctx.prog.placementAt run.loaded.entry) asm = some stubBytes
  /-- the patched stub piece resides in `ctx.peLink.userCode` -/
  piece : ⟨run.loaded.entry, stubBytes⟩ ∈ ctx.peLink.userCode
  /-- instruction 0 sits at `run.loaded.entry` -/
  startAddr :
    Backend.SelTarget.codeAddr (ctx.prog.placementAt run.loaded.entry) asm 0 =
      BitVec.ofNat 64 run.loaded.entry

/-- The assembled `_start` reactor entry stub sits inside `ctx.peLink.userCode`. -/
private theorem windows_stub_placed {run : Link.HeadlineRun} (ctx : WindowsProgCtx run) :
    ∃ asm stubBytes,
      WindowsStubPlacedOut ctx (.aluRI .sub .rsp 8 :: X64.reactorInstrs run.stub) asm
        stubBytes := by
  have hStubPos :
    run.built.objects[run.cUnits.length + run.units.length]? = some ctx.linked.stub := by
    rw [ctx.linked.objects, List.getElem?_append_right (by simp)]
    simp
  have hstub : windowsLink.toolchain.entryStub run.stub = .ok ctx.linked.stub := ctx.linked.stubOk
  rw [windowsLink_toolchain_eq] at hstub
  unfold windowsToolchain windowsReactorObject at hstub
  dsimp only at hstub
  generalize (.aluRI .sub .rsp 8 :: X64.reactorInstrs run.stub) = stubInstrs at hstub ⊢
  have hUnfold :
    ∃ asm,
      X64.assemble stubInstrs = .ok asm ∧
        Backend.placeObject textLayout [("_start", asm)] [run.entry.init, run.entry.step] =
          .ok ctx.linked.stub := by
    split at hstub
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at hstub
    · cases hasm : X64.assemble stubInstrs with
      | error _ => simp [Bind.bind, Except.bind, hasm] at hstub
      | ok asm =>
        simp only [Bind.bind, Except.bind, hasm] at hstub
        exact ⟨asm, rfl, hstub⟩
  obtain ⟨asm, hasm, hPlace⟩ := hUnfold
  obtain ⟨w, hStart⟩ :=
    Link.placeObject_fn_of X64.link_facts
      ⟨[("_start", asm)], [run.entry.init, run.entry.step], ctx.linked.stub, hPlace, fun _ hi => by
        simp only [List.mem_singleton] at hi
        rw [hi]
        exact ⟨stubInstrs, hasm⟩⟩
      (List.mem_singleton_self _)
  have hAsmEq : w.asm = asm := hStart.asmEq
  obtain ⟨startAddr, stubBytes, hpl⟩ :=
    ctx.peLink.fn_placed_user hStubPos hStart.placed fun r hr => by
      have hr' : r ∈ asm.relocs := by
        rw [← hAsmEq]
        exact hr
      have ⟨pc32, fits⟩ := X64.assemble_relocs hasm r hr'
      rw [hAsmEq, pc32]
      exact ⟨by decide, fits⟩
  have hStartSym := hpl.symbolAddr
  rw [hStart.nameEq] at hStartSym
  obtain rfl : startAddr = run.loaded.entry :=
    Option.some.inj (hStartSym.symm.trans ctx.peLink.entry_symbolAddr)
  exact
    ⟨asm, stubBytes,
      { assembled := hasm
        aligned := Nat.mod_eq_zero_of_dvd hpl.aligned
        patched := by
          rw [X64.patchedBytes_eq (ctx.prog.placementAt run.loaded.entry) hasm, ← hAsmEq]
          exact hpl.patched (ctx.prog.placementAt run.loaded.entry) rfl rfl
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
  parts : Driver.UnitParts windowsLink.toolchain
  /-- index of `decl` and `srcFn` in `step` -/
  posDecl : Nat
  /-- source Core function corresponding to `decl` -/
  srcFn : Core.Fn
  /-- `step` sits at `stepIdx` in `steps` -/
  stepAt : steps[stepIdx]? = some step
  /-- `Link.StepFacts` witness for `step` and `parts` -/
  stepFacts : Link.StepFacts windowsLink.toolchain step parts
  /-- `srcFn` sits at `posDecl` in `step.module.fns` -/
  srcAt : step.module.fns[posDecl]? = some srcFn
  /-- `srcFn` is concrete -/
  srcPlain : srcFn.params.isEmpty = true
  /-- `srcFn.name` equals `decl.name` -/
  nameEq : srcFn.name = decl.name

/-- Every non-generic exported declaration comes from an originating compile step and source
function. -/
private theorem export_step_fn {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hcompiles : Link.Steps windowsLink.toolchain units steps) {decl : Core.Decl}
    (hdecl : decl ∈ CompiledUnit.exports units) (hgen : decl.generic = none) :
    Nonempty (ExportStepFnOut steps decl) := by
  have hunitsEq := hcompiles.units
  rw [hunitsEq] at hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨_, hstepPair, hdu⟩ := hdecl
  obtain ⟨_, hstepMem, rfl⟩ := hstepPair
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter : steps[stepIdx].After windowsLink.toolchain ((steps.take stepIdx).map (·.unit)) := by
    simpa only [← hunitsEq] using hcompiles.compile stepIdx _ hstepAt
  obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  have hnameEq : srcFn.name = decl.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h
    exact h.symm
  exact
    ⟨⟨stepIdx, steps[stepIdx], parts, posDecl, srcFn, hstepAt, stepFacts, hsrcAt, hsrcPlain,
        hnameEq⟩⟩

/-- Preconditions for building `Link.EntryCode` for a reactor entry callee, `init` or `step`. This
is proof-only evidence. -/
private structure WindowsEntryReady {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    (decl : Core.Decl) (stubSteps : Nat) : Prop where
  /-- every concrete function in `ctx.steps` is realised -/
  stepRealise :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (pos : Nat) (fn : Core.Fn),
          step.module.fns[pos]? = some fn → fn.params.isEmpty = true → ctx.prog.Realises fn.name
  /-- `decl` is found in `CompiledUnit.exports run.units` -/
  find : Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl
  /-- `decl` carries `run.entry.reactorSig` -/
  sig : decl.sig = run.entry.reactorSig
  /-- `decl` is non-generic -/
  gen : decl.generic = none
  /-- static stack bound covers the stub stack plus `decl`'s padded stack -/
  bndStack :
    ∀ bound,
      run.built.stackBound = some bound →
        windowsLink.stubStack run.rootBytes + (decl.stack + winStackPad run.built) ≤ bound
  /-- static step bound covers `stubSteps + decl`'s cost -/
  bndStep :
    ∀ bound,
      run.built.stepBound = some bound → ∃ cost, decl.bound = some cost ∧ stubSteps + cost ≤ bound
  /-- `run.config.stackSize` covers the stub stack plus `decl`'s padded stack -/
  fitsStack :
    windowsLink.stubStack run.rootBytes + (decl.stack + winStackPad run.built) ≤
      run.config.stackSize

/-- `WindowsEntryReady` yields `Link.EntryCode` for a reactor entry callee. -/
private theorem windows_entryCode {run : Link.HeadlineRun} (ctx : WindowsProgCtx run)
    {decl : Core.Decl} {stubSteps : Nat} (ready : WindowsEntryReady ctx decl stubSteps) :
    ∃ callee : Link.Callee,
      callee.sym = decl.name ∧
        Link.EntryCode windowsLink run (ctx.prog.placementAt run.loaded.entry) stubSteps
          callee := by
  have hdeclMem := List.mem_of_find?_eq_some ready.find
  have hnotSvc := ctx.wio.noServiceDecls decl hdeclMem
  obtain ⟨es⟩ := export_step_fn ctx.stepsLinked.compiles hdeclMem ready.gen
  obtain ⟨wfn, hFnSrc, -⟩ :=
    windows_fn_at ctx (s := ⟨es.stepIdx, es.step, es.parts, es.posDecl, es.srcFn⟩)
      ⟨es.stepAt, es.stepFacts,
        Link.StepFacts.concrete es.stepFacts ⟨es.srcFn, List.mem_of_getElem? es.srcAt, es.srcPlain⟩,
        es.srcAt⟩
  have haddr : ctx.peLink.link.symbolAddr decl.name = some wfn.addr := by
    have hp := wfn.placed
    rwa [hFnSrc, es.nameEq] at hp
  have hRealSym : ctx.prog.Realises decl.name := by
    rw [← es.nameEq]
    exact ready.stepRealise es.stepIdx es.step es.stepAt es.posDecl es.srcFn es.srcAt es.srcPlain
  have hDecls : DeclMetaOut ctx decl.name decl.sig decl :=
    { sigs := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hdeclMem]
      stack := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hdeclMem, hnotSvc]
      cost := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hdeclMem]
      sized := by simp [WindowsProgCtx.prog, windowsProgram, ctx.decl_find? hdeclMem] }
  let callee : Link.Callee :=
    { sym := decl.name, addr := wfn.addr, need := decl.stack + winStackPad run.built,
      cost := decl.bound, meaning := run.meaning run.oracle decl.name }
  have hSigOf : ctx.prog.sigs decl.name = some run.entry.reactorSig :=
    hDecls.sigs.trans (congrArg some ready.sig)
  have hKind :
    ctx.prog.hiddenResult decl.name =
      Lower.Convention.hiddenOf windowsLink.width run.entry.reactorSig := by
    rw [Link.ProgramCode.hiddenResult, hSigOf, Option.any_some]
  have hCodeAt := hRealSym.code wfn.addr haddr
  unfold Link.ProgramCode.canonical at hCodeAt
  rw [ctx.prog.calls_of_noC hRealSym.noC, hDecls.cost] at hCodeAt
  simp only [Link.RealisesWithin, hKind, hDecls.stack] at hCodeAt
  have hCanon :=
    Link.canonical_realisesCore (site :=
      { env := ctx.prog.env, code := (ctx.prog.placementAt run.loaded.entry).code, addr := wfn.addr,
        need := callee.need, sig := run.entry.reactorSig, hbits := rfl })
      (cost := callee.cost)
      ⟨ctx.prog.core, ctx.prog.sigs, decl.name, hSigOf,
        (hRealSym.typed run.entry.reactorSig hSigOf).representable windowsLink.width⟩
      hRealSym.appends hCodeAt
  exact
    ⟨callee, rfl, rfl, haddr, rfl, hCanon, by
      change windowsLink.retBytes ≤ decl.stack + winStackPad run.built
      rw [← hDecls.stack]
      exact hRealSym.stackRoom wfn.addr haddr, ready.fitsStack, ready.bndStack, ready.bndStep,
      hRealSym.noC wfn.addr haddr⟩

/-- Stack headroom and static stack bound inequalities for the Windows reactor entry callees. -/
private theorem windows_stackPad_bounds {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (wl : Link.UnitsLinked windowsLink (run.cUnits ++ run.units) run.entry run.built) :
    (∀ s ≤ max wl.init.stack wl.step.stack,
        windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ run.config.stackSize) ∧
      (∀ s ≤ max wl.init.stack wl.step.stack,
        ∀ bound,
          run.built.stackBound = some bound →
            windowsLink.stubStack run.rootBytes + (s + winStackPad run.built) ≤ bound) := by
  have hcs := wl.codeStack
  have hrb : run.rootBytes windowsLink.width = run.entry.root.size windowsLink.width := rfl
  change
    (∀ s ≤ max wl.init.stack wl.step.stack,
        windowsLink.stubStack (run.rootBytes windowsLink.width) + (s + winStackPad run.built) ≤
          run.config.stackSize) ∧
      (∀ s ≤ max wl.init.stack wl.step.stack,
        ∀ bound,
          run.built.stackBound = some bound →
            windowsLink.stubStack (run.rootBytes windowsLink.width) + (s + winStackPad run.built) ≤
              bound)
  rw [hrb]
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

/-- Assembles `WindowsProgCtx run` from `run.Assumptions windowsLink.target`, `WindowsIO`,
`run.CLinked windowsLink`, and import-thunk disjointness. -/
private theorem windows_progCtx_of_clinked {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (cLinked : run.CLinked windowsLink)
    (hImpNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry) :
    Nonempty (WindowsProgCtx run) := by
  have hLinks := assumptions.links
  obtain ⟨wl⟩ := Link.linkUnits_linked hLinks
  have hEnt : windowsLink.toolchain.entrySymbol = "_start" := rfl
  have hWlLinked :
    (ObjectFormat.pe runtimePrelude).link run.built.objects
        { entry := "_start", cSymbols := run.built.cSymbols } =
      .ok run.built.image := by
    have h := wl.linked
    rw [← wl.objects, hEnt] at h
    exact h
  have hloadEq :
    (ObjectFormat.pe runtimePrelude).load run.config
        ((ObjectFormat.pe runtimePrelude).writeExecutable run.built.image) =
      .ok run.loaded := by
    have h := assumptions.loads
    rw [wl.executable] at h
    exact h
  obtain ⟨m⟩ :=
    peLoadedLink_of (spec :=
      ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
        run.config, run.loaded⟩)
      hWlLinked hloadEq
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
  exact
    ⟨{  peLink := m
        steps
        stepsLinked :=
          { compiles := hcompiles
            means := hmeanOfNodup hnodup
            declared := hnodup
            cImports := fun step hstepMem sym hImp => by
              have hc :=
                (Link.Steps.cDefined hcompiles ⟨run.entry, run.built, hLinks⟩ step hstepMem sym
                    hImp).1
              rwa [hDeclEq] at hc
            linked := cLinked }
        linked := wl
        exportsEq := hExportsEq
        impNoC := fun imp himp =>
          windowsLink_cfacts.noC run.oracle run.loaded run.entries imp.entry
            (by
              obtain ⟨_, _, hbound47⟩ := m.imports_bounds
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
              have h : run.loaded.imports[i].entry + 8 ≤ m.link.bias + m.code + 32 :=
                m.import_entry_le hi
              change run.loaded.imports[i].entry < 2 ^ 64
              omega)
            (hImpNoC imp himp)
        wio }⟩

/-- Builds `Link.ReactorCode windowsLink run` from `run.CLinked windowsLink`, `WindowsIO`, and
disjointness of C entries from kernel32 import thunks. -/
private theorem windows_reactorCode_of_clinked {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (cLinked : run.CLinked windowsLink)
    (hImpNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry) :
    Nonempty (Link.ReactorCode windowsLink run) := by
  obtain ⟨ctx⟩ := windows_progCtx_of_clinked assumptions wio cLinked hImpNoC
  let wl := ctx.linked
  obtain ⟨asm, stubBytes, hsp⟩ := windows_stub_placed ctx
  have hStepRealise := windows_steps_realise ctx
  obtain ⟨hStackPadFits, hStackPadBnd⟩ := windows_stackPad_bounds assumptions wio wl
  have hInitName : wl.init.name = run.entry.init := by simpa using List.find?_some wl.initFound
  have hStepName : wl.step.name = run.entry.step := by simpa using List.find?_some wl.stepFound
  have hInitFind :
    Core.Decl.find? (CompiledUnit.exports run.units) wl.init.name = some wl.init := by
    rw [hInitName, ← ctx.exportsEq]
    exact wl.initFound
  have hStepFind :
    Core.Decl.find? (CompiledUnit.exports run.units) wl.step.name = some wl.step := by
    rw [hStepName, ← ctx.exportsEq]
    exact wl.stepFound
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ :=
    windows_entryCode ctx
      { stepRealise := hStepRealise
        find := hInitFind
        sig := wl.initSig
        gen := wl.initPlain
        bndStack := hStackPadBnd wl.init.stack (Nat.le_max_left _ _)
        bndStep := fun bound hb => by
          obtain ⟨hInitBnd, _, hRest⟩ := wl.stepBound bound hb
          obtain ⟨hInitTerms, _, hBoundEq⟩ := hRest
          exact
            ⟨wl.init.cost.const, by
              simp [Core.Decl.bound, hInitBnd, List.isEmpty_iff.mpr hInitTerms], by
              rw [hBoundEq]
              exact Nat.le_trans (Nat.le_max_left _ _) (Link.le_powerOfTwoAbove _)⟩
        fitsStack := hStackPadFits wl.init.stack (Nat.le_max_left _ _) }
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ :=
    windows_entryCode ctx
      { stepRealise := hStepRealise
        find := hStepFind
        sig := wl.stepSig
        gen := wl.stepPlain
        bndStack := hStackPadBnd wl.step.stack (Nat.le_max_right _ _)
        bndStep := fun bound hb => by
          obtain ⟨_, hStepBnd, hRest⟩ := wl.stepBound bound hb
          obtain ⟨_, hStepTerms, hBoundEq⟩ := hRest
          exact
            ⟨wl.step.cost.const, by
              simp [Core.Decl.bound, hStepBnd, List.isEmpty_iff.mpr hStepTerms], by
              rw [hBoundEq]
              exact Nat.le_trans (Nat.le_max_right _ _) (Link.le_powerOfTwoAbove _)⟩
        fitsStack := hStackPadFits wl.step.stack (Nat.le_max_right _ _) }
  have hasm' : windowsLink.assemble (windowsLink.reactorInstrs run.stub) = .ok asm := by
    simpa [windowsLink, windowsTarget, X64.target] using hsp.assembled
  exact
    ⟨Link.ReactorCode.mk (ctx.prog.placementAt run.loaded.entry) asm stubBytes initCallee stepCallee
        hasm' hsp.aligned hsp.patched hsp.piece hsp.startAddr
        (ctx.peLink.userCode_in (X64.link_facts.loadEnv_executable run.oracle run.loaded))
        (hInitCalSym.trans hInitName) (hStepCalSym.trans hStepName) hInitCode hStepCode⟩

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

/-- `WindowsCTableReady` yields `Link.ReactorCode windowsLink run` for programs that call C
functions. -/
public theorem windows_reactorCode_of_table {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    {calls : List (String × Core.Sig)} (ctable : WindowsCTableReady run calls) :
    Nonempty (Link.ReactorCode windowsLink run) := by
  have hAssump : run.Assumptions windowsLink.target := by
    rw [windowsLink_target_eq]
    exact assumptions
  have hSites :
    ∀ steps,
      Link.Steps windowsLink.toolchain run.units steps →
        Link.CallSites windowsLink.toolchain steps calls := by
    rw [windowsLink_toolchain_eq]
    exact ctable.sites
  have hTable :
    Link.cEntries (run.built.cAddress windowsLink.toolchain run.config) calls windowsLink.width =
      .ok run.entries := by
    rw [windowsLink_toolchain_eq]
    exact ctable.table
  exact
    windows_reactorCode_of_clinked hAssump wio
      (Link.HeadlineRun.CLinked.of_table windowsLink_facts windowsLink_cfacts
        ⟨hSites, hTable, hAssump⟩)
      ctable.impNoC

/-- `HeadlineRun.Assumptions X64.windows run` and `WindowsIO` yield `Link.ReactorCode windowsLink
run` when there are no C units, C symbols, or C entries. -/
public theorem windows_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (noC : WindowsNoC run) : Nonempty (Link.ReactorCode windowsLink run) := by
  have hAssump : run.Assumptions windowsLink.target := by
    rw [windowsLink_target_eq]
    exact assumptions
  have hNoEntry : ∀ entry ∈ run.entries, False := fun _ hm => by
    rw [noC.noEntries] at hm
    cases hm
  refine
    windows_reactorCode_of_clinked hAssump wio
      { oracle := by
          rw [Link.HeadlineRun.env, windowsLink_cfacts.oracle, windowsLink_facts.loadEnv_oracle]
        syscalls := by
          rw [Link.HeadlineRun.env, windowsLink_cfacts.syscalls, windowsLink_facts.loadEnv_syscalls]
        executable := fun addr count => by
          rw [Link.HeadlineRun.env, windowsLink_cfacts.executable,
            windowsLink_facts.loadEnv_executable]
        stepEvents := windowsLink_cfacts.stepEvents _ _ _
        apart := fun _ _ addr _ hbelow =>
          windowsLink_cfacts.noC _ _ _ addr hbelow fun e hm => (hNoEntry e hm).elim
        osApart := fun _ _ addr _ hbelow =>
          windowsLink_cfacts.noC _ _ _ addr hbelow fun e hm => (hNoEntry e hm).elim
        sites := ?_
        hbits := rfl
        agrees := fun addr sym sig meaning core free made isC =>
          windowsLink_cfacts.ccall _ addr sym sig meaning core free rfl made isC }
      fun _ _ e hm => (hNoEntry e hm).elim
  intro steps hcompiles step hstepMem parts hpartsOk fn hfnMem site hsite
  have hLinks : Link.linkUnits windowsLink.toolchain run.units run.entry = .ok run.built := by
    have hL := hAssump.links
    rwa [noC.noCUnits, noC.noCSyms, List.nil_append] at hL
  obtain ⟨idx, hstepAt⟩ := List.getElem?_of_mem hstepMem
  obtain ⟨parts', stepFacts⟩ := (hcompiles.compile idx step hstepAt).compiles.facts
  obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
  have hc :=
    Driver.cImports_externs stepFacts.cImports ⟨fn, hfnMem, List.mem_map.mpr ⟨site, hsite, rfl⟩⟩
  rw [Link.Steps.noC hcompiles ⟨run.entry, run.built, hLinks⟩ step hstepMem] at hc
  cases hc

end Millipede.X64

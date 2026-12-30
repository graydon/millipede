module

public import Millipede.Link.Placed

/-!
# The reactor's code, from the theorems of the passes

`reactorCode_holds` proves `ReactorCode.Holds`, that the build and the loader place the reactor's
code and the code of `init` and `step` as `ReactorCode` says, from the theorems of the passes, and
`Compose.link_headline` joins it with a target's proof that its machine simulates the reactor.

The link and the loader place each module as `UnitPlaced` says and the reactor at the entry, as
`ProgramBuilt` lists it, by `programBuilt`. In such a setting the compile of each module gives its
functions built as `UnitBuild` says, by `unitBuilt`.

The code of `init` and `step` realises their Core meanings by `realise_steps`, which composes the
theorems of the program's modules in link order: each module's theorem, `UnitBuild.realises`,
assumes that the declarations it is compiled against are realised, which the theorems of the
earlier modules conclude. What it assumes of its own symbols the link gives: `Separate.steps`
shows that each symbol means its function, because `linkUnits` refuses a symbol that two units
declare, and `Steps.noC` that no unit calls C.
-/

namespace Millipede.Link

open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## Composing the modules -/

/-- What the link of a run gives its compiles in link order: they are the program's, the symbol of
each of their functions means the function, the units declare distinct symbols, the C functions they
call are declared by none of them, and the run's machine and C functions are as `CLinked` says. This
is proof-only evidence. -/
public structure StepsLinked (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) :
    Prop where
  /-- the compiles are the program's -/
  compiles : Steps L.toolchain run.units steps
  /-- each function's symbol means the function -/
  means : StepsMean L.width run.meaning steps
  /-- the units declare distinct symbols -/
  declared : (declaredSymbols run.units).Nodup
  /-- the C functions a unit calls are declared by no unit -/
  cImports : ∀ step ∈ steps, ∀ sym ∈ step.unit.cImports, sym ∉ declaredSymbols run.units
  /-- the run's machine and C functions -/
  linked : run.CLinked L

/-- Every compile step in `Steps` has `StepFacts` for some `UnitParts`. -/
private theorem steps_facts {L : LinkTarget} {units : List CompiledUnit} {steps : List CompileStep}
    (compiles : Steps L.toolchain units steps) {step : CompileStep} (mem : step ∈ steps) :
    ∃ parts, StepFacts L.toolchain step parts :=
  have ⟨i, f⟩ := List.getElem?_of_mem mem
  (compiles.compile i step f).compiles.facts

/-- The functions of each compile of a linked program have distinct names, because the units
declare distinct symbols. -/
public theorem StepsLinked.distinct {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked L run steps) : ∀ step ∈ steps, (step.module.fns.map (·.name)).Nodup :=
  fun step member => by
  have d := linked.declared
  rw [linked.compiles.units,
    declaredSymbols_steps fun s m =>
      have ⟨i, f⟩ := List.getElem?_of_mem m
      ⟨_, linked.compiles.compile i s f⟩] at d
  exact
    (List.sublist_flatten_of_mem (List.mem_map_of_mem member)).nodup
      (by simpa [stepNames, List.flatMap] using d)

/-- Inputs identifying a declaration imported by `steps[index]?`. This is data and proof-only
evidence bundled together. -/
private structure StepImportCtx (steps : List CompileStep) where
  /-- position of the importing step -/
  index : Nat
  /-- the importing step -/
  step : CompileStep
  /-- `steps[index]? = some step` -/
  found : steps[index]? = some step
  /-- the imported declaration -/
  decl : Core.Decl
  /-- `decl` belongs to `step.known` -/
  member : decl ∈ step.known

/-- A declaration a compile is made against is one of an earlier compile. -/
private theorem StepsLinked.import_earlier {L : LinkTarget} {run : HeadlineRun}
    {steps : List CompileStep} (linked : StepsLinked L run steps) (ctx : StepImportCtx steps) :
    ∃ earlier < ctx.index,
      ∃ step', steps[earlier]? = some step' ∧ ctx.decl ∈ step'.unit.interface.exports := by
  obtain ⟨u, um, dm⟩ :=
    List.mem_flatMap.mp
      ((linked.compiles.compile ctx.index ctx.step ctx.found).imports ctx.decl ctx.member)
  obtain ⟨s', sm, rfl⟩ := List.mem_map.mp um
  obtain ⟨e, fe⟩ := List.getElem?_of_mem sm
  have lt : e < ctx.index :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp fe).1 (List.length_take_le ..)
  rw [List.getElem?_take_of_lt lt] at fe
  exact ⟨e, lt, s', fe, dm⟩

/-- In the setting of a run, the symbol of each function of a compile that is not generic means
the function. -/
public theorem ProgramBuilt.own {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (built : ProgramBuilt L run steps) (linked : StepsLinked L run steps) :
    ∀ {step : CompileStep},
      step ∈ steps →
        ∀ f ∈ step.module.fns,
          f.params.isEmpty = true → built.program.core f.name = f.meaning built.program.coreCtx :=
  fun {step} member f fm plain => by
  rw [ProgramCode.coreCtx, built.core, built.env, linked.linked.oracle]
  exact linked.means.self run.oracle step member f fm plain

/-- A linked program build together with its target facts and step-link evidence. This is a mix
of data and proof-only evidence. -/
public structure LinkedBuild where
  /-- the target being linked for -/
  target : LinkTarget
  /-- target correctness facts -/
  proved : target.Facts
  /-- the headline run inputs -/
  run : HeadlineRun
  /-- the separate-compilation steps of the program -/
  steps : List CompileStep
  /-- the built program placement and symbol evidence -/
  built : ProgramBuilt target run steps
  /-- the steps link together with matching C externs -/
  linked : StepsLinked target run steps

/-- An extern call site occurring inside a compiled unit's rewritten Core function within a
program's compile steps. This is a mix of data and proof-only evidence. -/
public structure ExternSiteIn (L : LinkTarget) (steps : List CompileStep) where
  /-- the compile step containing the call site -/
  step : CompileStep
  /-- `step` is one of the program's compile steps -/
  stepMem : step ∈ steps
  /-- the compiled unit parts of `step` -/
  parts : Driver.UnitParts L.toolchain
  /-- compiling `step` succeeds with `parts` -/
  partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts
  /-- the rewritten Core function containing the call site -/
  fn : Core.Fn
  /-- `fn` belongs to `parts.rewritten.fns` -/
  fnMem : fn ∈ parts.rewritten.fns
  /-- the called extern symbol -/
  sym : String
  /-- the called extern signature -/
  sig : Core.Sig
  /-- `(sym, sig)` is an extern call site in `fn.body` -/
  inBody : (sym, sig) ∈ Lower.externSites fn.body

/-- **A C function a function of a compile calls is one of the program's**, at the signature of the
call: the run's machine has the entry the table makes for it at its symbol's address, whose call is
Core's extern call, and its stack holds its return address, because no unit declares it. -/
public theorem ProgramBuilt.cFn (build : LinkedBuild)
    (site : ExternSiteIn build.target build.steps) : build.built.program.CFn site.sym site.sig := by
  obtain ⟨addr, placed, hSite⟩ :=
    build.linked.linked.sites build.steps build.linked.compiles site.step site.stepMem site.parts
      site.partsOk site.fn site.fnMem _ site.inBody
  have made := hSite.1
  obtain ⟨meaning, called⟩ := hSite.2
  rw [← build.built.addrs] at placed
  have made' : build.target.cMade build.built.program.env addr site.sym site.sig := by
    rw [build.built.env]
    exact made
  have called' : build.target.cCall build.built.program.env addr = some meaning := by
    rw [build.built.env]
    exact called
  have isC : build.built.program.cMeaning site.sym = some meaning := by
    simp [ProgramCode.cMeaning, placed, called']
  obtain ⟨_, stepFacts⟩ := steps_facts build.linked.compiles site.stepMem
  have partsEq : site.parts = _ := Except.ok.inj (site.partsOk.symm.trans stepFacts.partsOk)
  have cImpEq : site.step.unit.cImports = Driver.cImports site.parts.rewritten := by
    rw [partsEq]
    exact stepFacts.cImports
  have imported :=
    Driver.cImports_externs cImpEq ⟨site.fn, site.fnMem, List.mem_map_of_mem site.inBody⟩
  refine ⟨?_, ⟨meaning, isC⟩, ?_, ?_⟩
  · intro addr' h
    have addrEq : addr = addr' := Option.some.inj (placed.symm.trans h)
    rw [← addrEq]
    exact made'
  · intro meaning' h free
    have meanEq : meaning = meaning' := Option.some.inj (isC.symm.trans h)
    rw [← meanEq]
    have agreed :=
      build.linked.linked.agrees addr site.sym site.sig meaning build.built.program.core free made
        called
    rwa [← build.built.env] at agreed
  · rw [build.built.cStack site.sym
        (build.linked.cImports site.step site.stepMem site.sym imported)]
    exact Nat.le_trans build.proved.retBytes_le (by decide)

/-- **The link composes the theorems of the modules.** Every function of every compile of a
linked program that is not generic realises its declaration. The proof is by induction on a
compile's position: the declarations it is compiled against that are not generic are exports of
earlier units of functions that are not generic, which realise theirs by the induction hypothesis,
and the compile's own symbols mean its functions by `Separate.steps`, so `UnitBuild.realises`
applies to the build `unitBuilt` gives. A compile with a function that is not generic has no
generic function, as `StepFacts.concrete` says. -/
public theorem realise_steps {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) :
    ∀ step ∈ steps,
      ∀ f ∈ step.module.fns, f.params.isEmpty = true → built.program.Realises f.name :=
  fun step member => by
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  clear member
  revert step found
  refine Nat.strongRecOn index fun index ih step found f fMember plain => ?_
  have member := List.mem_of_getElem? found
  obtain ⟨parts, stepFacts⟩ := (linked.compiles.compile index step found).compiles.facts
  have concrete := stepFacts.concrete ⟨f, fMember, plain⟩
  have means : UnitMeans built.program step :=
    { own := fun g gMem => built.own linked member g gMem (concrete g gMem)
      published := fun decl declMem body pub =>
        have ⟨_, _, step', found', exp⟩ :=
          linked.import_earlier ⟨index, step, found, decl, List.mem_append_left _ declMem⟩
        have ⟨_, facts'⟩ := (linked.compiles.compile _ step' found').compiles.facts
        have ⟨bm, bp⟩ := facts'.published decl exp body pub
        built.own linked (List.mem_of_getElem? found') body bm bp }
  have imports : ∀ decl ∈ step.known, decl.generic = none → built.program.Realises decl.name := by
    intro decl declMem declPlain
    obtain ⟨earlier, lt, hEarlier⟩ := linked.import_earlier ⟨index, step, found, decl, declMem⟩
    obtain ⟨step', found', exp⟩ := hEarlier
    obtain ⟨_, facts'⟩ := (linked.compiles.compile earlier step' found').compiles.facts
    obtain ⟨pos, declAt⟩ := List.getElem?_of_mem exp
    obtain ⟨g, gFound, gPlain⟩ := facts'.generic pos decl declAt declPlain
    have nameEq : g.name = decl.name := by
      have h := congrArg (·[pos]?) facts'.names
      simpa [declAt, gFound] using h.symm
    rw [← nameEq]
    exact ih earlier lt step' found' g (List.mem_of_getElem? gFound) gPlain
  obtain ⟨unit, rfl⟩ :=
    unitBuilt
      { compiles := ⟨parts, stepFacts⟩, concrete, distinct := linked.distinct step member,
        cStack := fun sym imp => built.cStack sym (linked.cImports step member sym imp),
        placed := built.units _ member, means }
  have fFiltered : f ∈ (unit.fns.map (·.src)) := by
    rw [unit.srcs]
    exact List.mem_filter.mpr ⟨fMember, plain⟩
  obtain ⟨fn, fnMem, rfl⟩ := List.mem_map.mp fFiltered
  exact
    unit.realises proved
      {
        externs := fun p po fn fm sym sig s =>
          ProgramBuilt.cFn ⟨L, proved, run, steps, built, linked⟩
            ⟨unit.step, member, p, po, fn, fm, sym, sig, s⟩,
        syscalls := (built.units _ member).syscalls, means, imports, services := built.services }
      fn fnMem

namespace ProgramBuilt

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The callee of the reactor that `init` or `step` is, as the build gives it. -/
@[expose]
public def callee (built : ProgramBuilt L run steps) (sym : String) (addr : Nat) : Callee :=
  { sym, addr, need := built.program.symbolStack sym + built.program.stackPad,
    cost := built.program.symbolCost sym, meaning := run.meaning run.oracle sym }

end ProgramBuilt

/-- Specification of a reactor entry point, either `init` or `step`, and its step-bound check for
`ProgramBuilt.entryCode`. This is a mix of data and proof-only evidence. -/
public structure EntryRequest (build : LinkedBuild) where
  /-- the entry symbol name, either `init` or `step` -/
  sym : String
  /-- `sym` is either `init` or `step` -/
  isEntry : sym = build.run.entry.init ∨ sym = build.run.entry.step
  /-- instruction count of the reactor stub calling `sym` -/
  stubSteps : Nat
  /-- the stub plus `sym`'s declared cost fits within the program's step bound -/
  stepsFit :
    ∀ bound,
      build.run.built.stepBound = some bound →
        ∃ cost, build.built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound

/-- `init` or `step` realises its Core meaning where the build places it, within its stack and its
cost, by `realise_steps` and `canonical_realisesCore`. -/
public theorem ProgramBuilt.entryCode (build : LinkedBuild) (req : EntryRequest build) :
    ∃ addr,
      EntryCode build.target build.run build.built.placement req.stubSteps
        (build.built.callee req.sym addr) := by
  have entryInfo := build.built.entries req.sym req.isEntry
  obtain ⟨step, stepMem, hStepFn⟩ := entryInfo.1
  obtain ⟨f, fMem, hFn⟩ := hStepFn
  obtain ⟨addr, placed⟩ := entryInfo.2.1
  have sigOf := entryInfo.2.2.1
  have fits := entryInfo.2.2.2.1
  have stack := entryInfo.2.2.2.2
  have named := hFn.1
  have plain := hFn.2
  have realised := realise_steps build.proved build.built build.linked step stepMem f fMem plain
  rw [named] at realised
  have kind :
    build.built.program.hiddenResult req.sym =
      Lower.Convention.hiddenOf build.target.width build.run.entry.reactorSig := by
    simp [ProgramCode.hiddenResult, sigOf]
  have codeCanon := realised.codeCanonical placed
  simp only [RealisesWithin] at codeCanon
  rw [kind] at codeCanon
  have core :=
    canonical_realisesCore (site :=
      { env := build.built.program.env, code := build.built.program.code, addr := addr,
        need := build.built.program.symbolStack req.sym + build.built.program.stackPad,
        sig := build.run.entry.reactorSig, hbits := build.built.program.hbits })
      ⟨build.built.program.core, build.built.program.sigs, req.sym, sigOf,
        (realised.typed _ sigOf).representable build.target.width⟩
      realised.appends codeCanon
  simp only [build.built.env, build.built.core, ← build.built.code] at core
  have symPlaced : build.built.placement.symbolAddr req.sym = some addr := by
    rw [build.built.symbols]
    exact placed
  have noCAt : build.target.cCall (build.run.env build.target) addr = none := by
    rw [← build.built.env]
    exact realised.noC addr placed
  exact
    ⟨addr, rfl, symPlaced, build.built.program.hbits, core,
      Nat.le_trans (realised.stackRoom addr placed) (Nat.le_add_right _ _), fits, stack,
      req.stepsFit, noCAt⟩

/-- Proof-only bundle of the headline assumptions and C-linking invariants for a run on `L`. -/
public structure RunLinked (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- headline assumptions of the run -/
  assumptions : run.Assumptions L.target
  /-- C-linking invariants of the run -/
  linked : run.CLinked L

/-- **The build and the loader place the reactor's code and the code of `init` and `step` for a
single run**, as `ReactorCode` says, given `format : LinkFormat L run`. -/
private theorem reactorCode_holds_of_run {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (format : LinkFormat L run) (ready : RunLinked L run) : Nonempty (ReactorCode L run) := by
  obtain ⟨steps, compiles, mean⟩ := ready.assumptions.compiles.steps
  have declared : (declaredSymbols run.units).Nodup := by
    have d := (linkUnits_symbols ready.assumptions.links).1
    simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append] at d
    exact (List.nodup_append.mp d).2.1
  have linked : StepsLinked L run steps :=
    ⟨compiles, mean declared, declared, fun step member sym imported isDeclared =>
      (compiles.cDefined ⟨run.entry, run.built, ready.assumptions.links⟩ step member sym imported).1
        (by
          simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append,
            List.mem_append] at isDeclared ⊢
          exact Or.inr isDeclared),
      ready.linked⟩
  obtain ⟨built⟩ := programBuilt ⟨proved, format, ready.assumptions, ready.linked, compiles⟩
  let linkedBuild : LinkedBuild := ⟨L, proved, run, steps, built, linked⟩
  obtain ⟨initAddr, initCode⟩ :=
    ProgramBuilt.entryCode linkedBuild
      ⟨run.entry.init, Or.inl rfl, (L.stubSteps (run.rootBytes L.width)).1, built.initSteps⟩
  obtain ⟨stepAddr, stepCode⟩ :=
    ProgramBuilt.entryCode linkedBuild
      ⟨run.entry.step, Or.inr rfl, (L.stubSteps (run.rootBytes L.width)).2, built.stepSteps⟩
  have placedCodeIn : L.CodeIn (run.env L) run.loaded.memory built.placement.code := by
    rw [built.code]
    exact built.codeIn
  exact
    ⟨{ placement := built.placement, asm := built.asm, bytes := built.bytes,
       init := built.callee run.entry.init initAddr, step := built.callee run.entry.step stepAddr,
       assembled := built.assembled, aligned := built.aligned, patched := built.patched,
       piece := built.piece, start := built.start, codeIn := placedCodeIn, initSym := rfl,
       stepSym := rfl, initCode := initCode, stepCode := stepCode }⟩

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, for any target whose object format and OS service stubs satisfy `format`. -/
private theorem reactorCode_holds_of {L : LinkTarget} (proved : L.Facts)
    (format : ∀ run, LinkFormat L run) : ReactorCode.Holds L := fun run assumptions cLinked =>
  reactorCode_holds_of_run proved (format run) ⟨assumptions, cLinked⟩

/-- The build and the loader place the reactor's code and the code of `init` and `step` for a Linux
ELF target. -/
public theorem reactorCode_holds {L : LinkTarget} (proved : L.Facts) (elf : IsElfLinux L) :
    ReactorCode.Holds L :=
  reactorCode_holds_of proved (elfLinkFormat proved elf)

/-- **The headline theorem for one run of any target**, from a per-run `LinkFormat L run` and a
simulation from a placed `ReactorCode L run`. -/
public theorem Compose.link_run_of_code {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (format : LinkFormat L run)
    (simOf :
      ReactorCode L run →
        BoundedSim (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
          run.sourceStart (L.start run.loaded)
          (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
          run.built.stackBound run.built.stepBound)
    (ready : RunLinked L run) :
    Headline.Holds (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
      run.built.stackBound run.built.stepBound := by
  obtain ⟨code⟩ := reactorCode_holds_of_run proved format ready
  exact
    Compose.holds
      { source := sourceReactor L.target run.meaning run.entry run.oracle, machine := run.machine L,
        sourceStart := run.sourceStart, start := L.start run.loaded,
        stackPointer := fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0,
        stackTop := run.config.stackTop, stackBound := run.built.stackBound,
        stepBound := run.built.stepBound }
      (simOf code) (LinkTarget.semantics_deterministic proved _) ready.assumptions.safe

/-- **The headline theorem for one run of any target**, from the theorems of the passes, `format`,
and the target's proof that its machine simulates the reactor: the build and the loader place the
reactor and the code of `init` and `step` as `ReactorCode` says, by `reactorCode_holds_of`, so the
run's machine simulates the source reactor within the bounds, and it is deterministic, so the four
properties hold by `Compose.holds`. The run may call C functions, whose entries its machine holds
as `HeadlineRun.CLinked` says. -/
public theorem Compose.link_run_of {L : LinkTarget} (proved : L.Facts)
    (format : ∀ run, LinkFormat L run) (reactorSim : ReactorCode.Holds L → ReactorSim L)
    {run : HeadlineRun} (ready : RunLinked L run) :
    Headline.Holds (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
      run.built.stackBound run.built.stepBound :=
  Compose.holds
    { source := sourceReactor L.target run.meaning run.entry run.oracle, machine := run.machine L,
      sourceStart := run.sourceStart, start := L.start run.loaded,
      stackPointer := fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0,
      stackTop := run.config.stackTop, stackBound := run.built.stackBound,
      stepBound := run.built.stepBound }
    (reactorSim (reactorCode_holds_of proved format) run ready.assumptions ready.linked)
    (LinkTarget.semantics_deterministic proved _) ready.assumptions.safe

/-- The headline theorem for one run of a Linux ELF target. -/
public theorem Compose.link_run {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) {run : HeadlineRun} (ready : RunLinked L run)
    (elf : IsElfLinux L) :
    Headline.Holds (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
      run.built.stackBound run.built.stepBound :=
  Compose.link_run_of proved (elfLinkFormat proved elf) reactorSim ready

/-- A run without C functions has what `CLinked` asks, by the target's facts: its machine, with
no C entry placed in it, is the loaded program's, which has no C entry, and no function of a
compile calls C, because the link refuses a C function that no unit defines, by `Steps.noC`. -/
public theorem HeadlineRun.CLinked.of_noC {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (noUnits : run.cUnits = []) (noEntries : run.entries = [])
    (links : linkUnits L.toolchain (run.cUnits ++ run.units) run.entry = .ok run.built) :
    run.CLinked L := by
  have env : run.env L = L.loadEnv run.oracle run.loaded := by
    rw [HeadlineRun.env, noEntries, proved.withC_nil]
  rw [noUnits, List.nil_append] at links
  refine
    ⟨by rw [env, proved.loadEnv_oracle], by rw [env, proved.loadEnv_syscalls], fun addr count => by
      rw [env, proved.loadEnv_executable], ?_, ?_, ?_,
      fun steps compiles step member parts partsOk fn fnMember _ site => ?_,
      L.width_bits proved.wordBits_eq, ?_⟩
  · rw [env]
    exact proved.stepEvents run.oracle run.loaded
  · intro sym declared addr placed below
    rw [env]
    exact proved.loadEnv_noC run.oracle run.loaded addr
  · intro sym isSvc addr placed below
    rw [env]
    exact proved.loadEnv_noC run.oracle run.loaded addr
  · obtain ⟨_, stepFacts⟩ := steps_facts compiles member
    have partsEq : parts = _ := Except.ok.inj (partsOk.symm.trans stepFacts.partsOk)
    have cImpEq : step.unit.cImports = Driver.cImports parts.rewritten := by
      rw [partsEq]
      exact stepFacts.cImports
    rw [Driver.cImports_none cImpEq (compiles.noC ⟨run.entry, run.built, links⟩ step member) fn
        fnMember] at site
    cases site
  · intro addr sym sig meaning core free made called
    rw [env, proved.loadEnv_noC] at called
    cases called

/-- **The headline theorem of any target**, from the theorems of the passes, `format`, and the
target's proof that its machine simulates the reactor: it is `Compose.link_run_of` for a run
without C functions, whose machine is the loaded program's. -/
public theorem Compose.link_headline_of {L : LinkTarget} (proved : L.Facts)
    (format : ∀ run, LinkFormat L run) (reactorSim : ReactorCode.Holds L → ReactorSim L) :
    Headline.Statement L.target := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  have holds :=
    Compose.link_run_of proved format reactorSim (run :=
      { meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits := [],
        cSymbols := [], entries := [] })
      ⟨assumptions, HeadlineRun.CLinked.of_noC proved rfl rfl assumptions.links⟩
  dsimp only [LinkTarget.semanticsC, HeadlineRun.machine, HeadlineRun.env] at holds
  rwa [proved.withC_nil] at holds

/-- The headline theorem of a Linux ELF target, from the theorems of the passes and the target's
proof that its machine simulates the reactor. -/
public theorem Compose.link_headline {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) (elf : IsElfLinux L) :
    Headline.Statement L.target :=
  Compose.link_headline_of proved (elfLinkFormat proved elf) reactorSim

end Millipede.Link

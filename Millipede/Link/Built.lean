module

public import Millipede.Link.Placed
public import Millipede.Core.SemProofs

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

@[expose] public section

namespace Millipede.Link

open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## Composing the modules -/

/-- What the link of a run gives its compiles in link order: they are the program's, the symbol of
each of their functions means the function, the units declare distinct symbols, the C functions they
call are declared by none of them, and the run's machine and C functions are as `CLinked` says. This
is proof-only evidence. -/
structure StepsLinked (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) : Prop where
  /-- the compiles are the program's -/
  compiles : Steps L.toolchain run.units steps
  /-- each function's symbol means the function -/
  means : StepsMean .w64 run.meaning steps
  /-- the units declare distinct symbols -/
  declared : (declaredSymbols run.units).Nodup
  /-- the C functions a unit calls are declared by no unit -/
  cImports : ∀ step ∈ steps, ∀ sym ∈ step.unit.cImports, sym ∉ declaredSymbols run.units
  /-- the run's machine and C functions -/
  linked : run.CLinked L

/-- The functions of each compile of a linked program have distinct names, because the units
declare distinct symbols. -/
theorem StepsLinked.distinct {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked L run steps) :
    ∀ step ∈ steps, (step.module.fns.map (·.name)).Nodup := by
  intro step member
  have distinct := linked.declared
  rw [linked.compiles.units, declaredSymbols_steps fun s member => by
    obtain ⟨index, found⟩ := List.getElem?_of_mem member
    exact ⟨_, linked.compiles.compile index s found⟩] at distinct
  have sublist := List.sublist_flatten_of_mem
    (List.mem_map_of_mem (f := fun s : CompileStep => s.module.fns.map (·.name)) member)
  exact sublist.nodup (by simpa [stepNames, List.flatMap] using distinct)

/-- A declaration a compile is made against is one of an earlier compile. -/
theorem StepsLinked.import_earlier {L : LinkTarget} {run : HeadlineRun}
    {steps : List CompileStep} (linked : StepsLinked L run steps) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) {decl : Core.Decl} (member : decl ∈ step.known) :
    ∃ earlier < index, ∃ step', steps[earlier]? = some step' ∧
      decl ∈ step'.unit.interface.exports := by
  have exported := (linked.compiles.compile index step found).imports decl member
  obtain ⟨unit, unitMember, declMember⟩ := List.mem_flatMap.mp exported
  obtain ⟨step', stepMember, rfl⟩ := List.mem_map.mp unitMember
  obtain ⟨earlier, foundEarlier⟩ := List.getElem?_of_mem stepMember
  have lt : earlier < index := by
    have := (List.getElem?_eq_some_iff.mp foundEarlier).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt lt] at foundEarlier
  exact ⟨earlier, lt, step', foundEarlier, declMember⟩

/-- In the setting of a run, the symbol of each function of a compile that is not generic means
the function. -/
theorem ProgramBuilt.own {L : LinkTarget} {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {step : CompileStep}
    (member : step ∈ steps) :
    ∀ f ∈ step.module.fns, f.params.isEmpty = true →
      built.program.core f.name = f.meaning built.program.coreCtx := by
  intro f fMember plain
  rw [ProgramCode.coreCtx, built.core, built.env, linked.linked.oracle]
  exact linked.means.self run.oracle step member f fMember plain

/-- **A C function a function of a compile calls is one of the program's**, at the signature of the
call: the run's machine has the entry the table makes for it at its symbol's address, whose call is
Core's extern call, and its stack holds its return address, because no unit declares it. -/
theorem ProgramBuilt.cFn {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {step : CompileStep} (member : step ∈ steps)
    {parts : Driver.UnitParts L.toolchain}
    (partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts)
    {fn : Core.Fn} (fnMember : fn ∈ parts.rewritten.fns) {sym : String} {sig : Core.Sig}
    (site : (sym, sig) ∈ Lower.externSites fn.body) : built.program.CFn sym sig := by
  obtain ⟨addr, placed, made, meaning, called⟩ :=
    linked.linked.sites steps linked.compiles step member parts partsOk fn fnMember _ site
  rw [← built.addrs] at placed
  rw [← built.env] at made called
  have isC : built.program.cMeaning sym = some meaning := by
    simp [ProgramCode.cMeaning, placed, called]
  -- the C function is one a unit calls, which no unit declares
  have imported : sym ∈ step.unit.cImports := by
    obtain ⟨index, found⟩ := List.getElem?_of_mem member
    obtain ⟨parts', stepFacts⟩ := (linked.compiles.compile index step found).compiles.facts
    have partsOk' := stepFacts.partsOk
    rw [partsOk] at partsOk'
    cases partsOk'
    exact Driver.cImports_externs stepFacts.cImports fnMember
      (List.mem_map_of_mem (f := Prod.fst) site)
  refine ⟨fun addr' placed' => ?_, ⟨meaning, isC⟩, fun meaning' isC' free => ?_, ?_⟩
  · rw [placed] at placed'
    cases placed'
    exact made
  · rw [isC] at isC'
    cases isC'
    have agrees := linked.linked.agrees addr sym sig meaning built.program.core free
      (built.env ▸ made) (built.env ▸ called)
    rw [← built.env] at agrees
    exact agrees
  · rw [built.cStack sym (linked.cImports step member sym imported)]
    exact Nat.le_trans proved.retBytes_le (by decide)

/-- **The link composes the theorems of the modules.** Every function of every compile of a
linked program that is not generic realises its declaration. The proof is by induction on a
compile's position: the declarations it is compiled against that are not generic are exports of
earlier units of functions that are not generic, which realise theirs by the induction hypothesis,
and the compile's own symbols mean its functions by `Separate.steps`, so `UnitBuild.realises`
applies to the build `unitBuilt` gives. A compile with a function that is not generic has no
generic function, as `StepFacts.concrete` says. -/
theorem realise_steps {L : LinkTarget} (proved : L.Facts)
    {run : HeadlineRun} {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) :
    ∀ step ∈ steps, ∀ f ∈ step.module.fns, f.params.isEmpty = true →
      built.program.Realises f.name := by
  -- every function of a compile at a position below `bound` realises its declaration
  have below : ∀ (bound index : Nat) (step : CompileStep), index < bound →
      steps[index]? = some step → ∀ f ∈ step.module.fns, f.params.isEmpty = true →
        built.program.Realises f.name := by
    intro bound
    induction bound with
    | zero => intro _ _ lt; omega
    | succ bound ih =>
      intro index step lt found f fMember plain
      have member := List.mem_of_getElem? found
      have after := linked.compiles.compile index step found
      obtain ⟨parts, stepFacts⟩ := after.compiles.facts
      have concrete := stepFacts.concrete fMember plain
      -- the symbol of each body an import publishes means the body
      have means : UnitMeans built.program step :=
        { own := fun g gMember => built.own linked member g gMember (concrete g gMember)
          published := fun decl declMember body published => by
            obtain ⟨earlier, -, step', found', exported⟩ :=
              linked.import_earlier found (List.mem_append_left _ declMember)
            obtain ⟨_, facts'⟩ := (linked.compiles.compile earlier step' found').compiles.facts
            obtain ⟨bodyMember, bodyPlain⟩ := facts'.published decl exported body published
            exact built.own linked (List.mem_of_getElem? found') body bodyMember bodyPlain }
      -- each declaration of the compile that is not generic is of a function of an earlier
      -- compile that is not generic, which realises its declaration
      have imports : ∀ decl ∈ step.known, decl.generic = none →
          built.program.Realises decl.name := by
        intro decl declMember declPlain
        obtain ⟨earlier, earlierLt, step', found', exported⟩ :=
          linked.import_earlier found declMember
        obtain ⟨_, facts'⟩ := (linked.compiles.compile earlier step' found').compiles.facts
        obtain ⟨position, declAt⟩ := List.getElem?_of_mem exported
        obtain ⟨g, gFound, gPlain⟩ := facts'.generic position decl declAt declPlain
        have named : g.name = decl.name := by
          have := congrArg (·[position]?) facts'.names
          simpa [declAt, gFound] using this.symm
        exact named ▸ ih earlier step' (by omega) found' g (List.mem_of_getElem? gFound) gPlain
      obtain ⟨unit, rfl⟩ := unitBuilt
        { compiles := ⟨parts, stepFacts⟩, concrete, distinct := linked.distinct step member,
          cStack := fun sym imported => built.cStack sym (linked.cImports step member sym imported),
          placed := built.units _ member, means }
      have realised := unit.realises proved
        { externs := fun parts partsOk fn fnMember sym sig site =>
            built.cFn proved linked member partsOk fnMember site
          syscalls := (built.units _ member).syscalls, means, imports }
      -- the module is concrete, so each of its functions has a build
      replace fMember : f ∈ unit.step.module.fns.filter (·.params.isEmpty) :=
        List.mem_filter.mpr ⟨fMember, plain⟩
      rw [← unit.srcs] at fMember
      obtain ⟨fn, fnMember, rfl⟩ := List.mem_map.mp fMember
      exact realised fn fnMember
  intro step member
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  exact below (index + 1) index step (by omega) found

namespace ProgramBuilt

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The callee of the reactor that `init` or `step` is, as the build gives it. -/
def callee (built : ProgramBuilt L run steps) (sym : String) (addr : Nat) : Callee :=
  { sym, addr, need := built.program.symbolStack sym, cost := built.program.symbolCost sym,
    meaning := run.meaning run.oracle sym }

/-- `init` or `step` realises its Core meaning where the build places it, within its stack and its
cost, by `realise_steps` and `canonical_realisesCore`. -/
theorem entryCode (proved : L.Facts) (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {sym : String}
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) {stubSteps : Nat}
    (stepsFit : ∀ bound, run.built.stepBound = some bound →
      ∃ cost, built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound) :
    ∃ addr, EntryCode L run built.placement stubSteps (built.callee sym addr) := by
  obtain ⟨⟨step, stepMember, f, fMember, named, plain⟩, ⟨addr, placed⟩, sigOf, fits, stack⟩ :=
    built.entries sym isEntry
  subst named
  have realised := realise_steps proved built linked step stepMember f fMember plain
  refine ⟨addr, rfl, by rw [built.symbols]; exact placed, ?_, realised.stackRoom addr placed,
    fits, stack, stepsFit, built.env ▸ realised.noC addr placed⟩
  have core := canonical_realisesCore sigOf (realised.typed _ sigOf).representable
    (by simp [ProgramCode.site, ProgramCode.hiddenResult, sigOf]) realised.appends
    (realised.codeCanonical placed)
  simp only [built.env, built.core, ← built.code] at core
  exact core

end ProgramBuilt

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, by the theorems of the passes. The link and the loader give the run what
`ProgramBuilt` lists, by `programBuilt`. The program's compiles come from `Separate.steps`, whose
symbols mean their functions because the link refuses a symbol declared twice, and the code of
`init` and `step` realises their Core meanings by `ProgramBuilt.entryCode`. -/
theorem reactorCode_holds {L : LinkTarget} (proved : L.Facts) :
    ReactorCode.Holds L := by
  intro run assumptions cLinked
  obtain ⟨steps, compiles, mean⟩ := assumptions.compiles.steps
  have distinct := (linkUnits_symbols assumptions.links).1
  have declared : (declaredSymbols run.units).Nodup := by
    simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append]
      at distinct
    exact (List.nodup_append.mp distinct).2.1
  have linked : StepsLinked L run steps :=
    ⟨compiles, mean declared, declared, fun step member sym imported => fun isDeclared =>
      (compiles.cDefined assumptions.links step member sym imported).1
        (by simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append,
          List.mem_append] at isDeclared ⊢; exact Or.inr isDeclared), cLinked⟩
  obtain ⟨built⟩ := programBuilt proved assumptions cLinked compiles
  obtain ⟨initAddr, initCode⟩ :=
    built.entryCode proved linked (Or.inl rfl) built.initSteps
  obtain ⟨stepAddr, stepCode⟩ :=
    built.entryCode proved linked (Or.inr rfl) built.stepSteps
  exact ⟨{
    placement := built.placement
    asm := built.asm
    bytes := built.bytes
    init := built.callee run.entry.init initAddr
    step := built.callee run.entry.step stepAddr
    assembled := built.assembled
    aligned := built.aligned
    patched := built.patched
    piece := built.piece
    start := built.start
    codeIn := by rw [built.code]; exact built.codeIn
    initSym := rfl
    stepSym := rfl
    initCode := initCode
    stepCode := stepCode }⟩

/-- **The headline theorem for one run of a Linux target**, from the theorems of the passes and the
target's proof that its machine simulates the reactor: the build and the loader place the reactor
and the code of `init` and `step` as `ReactorCode` says, by `reactorCode_holds`, so the run's
machine simulates the source reactor within the bounds, and it is deterministic, so the four
properties hold by `Compose.holds`. The run may call C functions, whose entries its machine
holds as `HeadlineRun.CLinked` says. -/
theorem Compose.link_run {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (linked : run.CLinked L) :
    Headline.Holds (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound :=
  Compose.holds (reactorSim (reactorCode_holds proved) run assumptions linked)
    (LinkTarget.semantics_deterministic proved _) assumptions.safe

/-- A run without C functions has what `CLinked` asks, by the target's facts: its machine, with
no C entry placed in it, is the loaded program's, which has no C entry, and no function of a
compile calls C, because the link refuses a C function that no unit defines, by `Steps.noC`. -/
theorem HeadlineRun.CLinked.of_noC {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (noUnits : run.cUnits = []) (noEntries : run.entries = [])
    (links : linkUnits L.toolchain (run.cUnits ++ run.units) run.entry = .ok run.built) :
    run.CLinked L := by
  have env : run.env L = L.loadEnv run.oracle run.loaded := by
    rw [HeadlineRun.env, noEntries, proved.withC_nil]
  rw [noUnits, List.nil_append] at links
  refine ⟨by rw [env, proved.loadEnv_oracle], by rw [env, proved.loadEnv_syscalls],
    fun addr count => by rw [env, proved.loadEnv_executable], ?_,
    fun _ _ addr _ _ => by rw [env, proved.loadEnv_noC], ?_, ?_⟩
  · rw [env]
    exact proved.stepEvents _ _
  · intro steps compiles step member parts partsOk fn fnMember site siteMember
    obtain ⟨index, found⟩ := List.getElem?_of_mem member
    obtain ⟨parts', stepFacts⟩ := (compiles.compile index step found).compiles.facts
    have partsOk' := stepFacts.partsOk
    rw [partsOk] at partsOk'
    cases partsOk'
    rw [Driver.cImports_none stepFacts.cImports (compiles.noC links step member) fn fnMember]
      at siteMember
    cases siteMember
  · intro addr sym sig meaning core free made called
    rw [env, proved.loadEnv_noC] at called
    cases called

/-- **The headline theorem of a Linux target**, from the theorems of the passes and the target's
proof that its machine simulates the reactor: it is `Compose.link_run` for a run without C
functions, whose machine is the loaded program's. -/
theorem Compose.link_headline {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) : Headline.Statement L.target := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  have holds : Headline.Holds (sourceReactor L.target meaning entry oracle)
      (L.semanticsOn (L.withC (L.loadEnv oracle loaded) [])) sourceStart (L.start loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) config.stackTop
      built.stackBound built.stepBound := Compose.link_run proved reactorSim
    (run := { meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits := [],
              cSymbols := [], entries := [] })
    assumptions (HeadlineRun.CLinked.of_noC proved rfl rfl assumptions.links)
  rw [proved.withC_nil] at holds
  exact holds

end Millipede.Link

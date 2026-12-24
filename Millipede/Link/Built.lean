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
public structure StepsLinked (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) : Prop where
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
      have ⟨i, f⟩ := List.getElem?_of_mem m;
      ⟨_, linked.compiles.compile i s f⟩] at d
  exact
    (List.sublist_flatten_of_mem (List.mem_map_of_mem member)).nodup
      (by simpa [stepNames, List.flatMap] using d)

/-- A declaration a compile is made against is one of an earlier compile. -/
theorem StepsLinked.import_earlier {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked L run steps) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) {decl : Core.Decl} (member : decl ∈ step.known) :
    ∃ earlier < index,
      ∃ step', steps[earlier]? = some step' ∧ decl ∈ step'.unit.interface.exports := by
  obtain ⟨u, um, dm⟩ :=
    List.mem_flatMap.mp ((linked.compiles.compile index step found).imports decl member)
  obtain ⟨s', sm, rfl⟩ := List.mem_map.mp um
  obtain ⟨e, fe⟩ := List.getElem?_of_mem sm
  have lt : e < index :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp fe).1 (List.length_take_le ..)
  exact ⟨e, lt, s', List.getElem?_take_of_lt lt ▸ fe, dm⟩

/-- In the setting of a run, the symbol of each function of a compile that is not generic means
the function. -/
public theorem ProgramBuilt.own {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (built : ProgramBuilt L run steps) (linked : StepsLinked L run steps) {step : CompileStep}
    (member : step ∈ steps) :
    ∀ f ∈ step.module.fns,
      f.params.isEmpty = true → built.program.core f.name = f.meaning built.program.coreCtx :=
  fun f fm plain => by
  rw [ProgramCode.coreCtx, built.core, built.env, linked.linked.oracle]
  exact linked.means.self run.oracle step member f fm plain

/-- **A C function a function of a compile calls is one of the program's**, at the signature of the
call: the run's machine has the entry the table makes for it at its symbol's address, whose call is
Core's extern call, and its stack holds its return address, because no unit declares it. -/
public theorem ProgramBuilt.cFn {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps) (linked : StepsLinked L run steps)
    {step : CompileStep} (member : step ∈ steps) {parts : Driver.UnitParts L.toolchain}
    (partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts)
    {fn : Core.Fn} (fnMember : fn ∈ parts.rewritten.fns) {sym : String} {sig : Core.Sig}
    (site : (sym, sig) ∈ Lower.externSites fn.body) : built.program.CFn sym sig := by
  obtain ⟨addr, placed, made, meaning, called⟩ :=
    linked.linked.sites steps linked.compiles step member parts partsOk fn fnMember _ site
  rw [← built.addrs] at placed; rw [← built.env] at made called
  have isC : built.program.cMeaning sym = some meaning := by
    simp [ProgramCode.cMeaning, placed, called]
  obtain ⟨_, stepFacts⟩ := steps_facts linked.compiles member
  have imported :=
    Driver.cImports_externs
      (Except.ok.inj (partsOk.symm.trans stepFacts.partsOk) ▸ stepFacts.cImports) fnMember
      (List.mem_map_of_mem site)
  refine
    ⟨fun _ h => Option.some.inj (placed.symm.trans h) ▸ made, ⟨meaning, isC⟩, fun _ h free =>
      Option.some.inj (isC.symm.trans h) ▸
        (by
          have :=
            linked.linked.agrees addr sym sig meaning built.program.core free (built.env ▸ made)
              (built.env ▸ called)
          rwa [← built.env] at this),
      built.cStack sym (linked.cImports step member sym imported) ▸
        Nat.le_trans proved.retBytes_le (by decide)⟩

/-- **The link composes the theorems of the modules.** Every function of every compile of a
linked program that is not generic realises its declaration. The proof is by induction on a
compile's position: the declarations it is compiled against that are not generic are exports of
earlier units of functions that are not generic, which realise theirs by the induction hypothesis,
and the compile's own symbols mean its functions by `Separate.steps`, so `UnitBuild.realises`
applies to the build `unitBuilt` gives. A compile with a function that is not generic has no
generic function, as `StepFacts.concrete` says. -/
public theorem realise_steps {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps) (linked : StepsLinked L run steps)
    (h64 : L.width = .w64) :
    ∀ step ∈ steps,
      ∀ f ∈ step.module.fns, f.params.isEmpty = true → built.program.Realises f.name :=
  fun step member => by
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  clear member
  revert step found
  refine Nat.strongRecOn index fun index ih step found f fMember plain => ?_
  have member := List.mem_of_getElem? found
  obtain ⟨parts, stepFacts⟩ := (linked.compiles.compile index step found).compiles.facts
  have concrete := stepFacts.concrete fMember plain
  have means : UnitMeans built.program step :=
    { own := fun g gMem => built.own linked member g gMem (concrete g gMem)
      published := fun decl declMem body pub =>
        have ⟨_, _, step', found', exp⟩ :=
          linked.import_earlier found (List.mem_append_left _ declMem)
        have ⟨_, facts'⟩ := (linked.compiles.compile _ step' found').compiles.facts
        have ⟨bm, bp⟩ := facts'.published decl exp body pub
        built.own linked (List.mem_of_getElem? found') body bm bp }
  have imports : ∀ decl ∈ step.known, decl.generic = none → built.program.Realises decl.name :=
    fun decl declMem declPlain =>
      have ⟨earlier, lt, step', found', exp⟩ := linked.import_earlier found declMem
      have ⟨_, facts'⟩ := (linked.compiles.compile earlier step' found').compiles.facts
      have ⟨pos, declAt⟩ := List.getElem?_of_mem exp
      have ⟨g, gFound, gPlain⟩ := facts'.generic pos decl declAt declPlain
      (by
        have := congrArg (·[pos]?) facts'.names; simpa [declAt, gFound] using this.symm :
        g.name = decl.name) ▸
      ih earlier lt step' found' g (List.mem_of_getElem? gFound) gPlain
  obtain ⟨unit, rfl⟩ :=
    unitBuilt
      { compiles := ⟨parts, stepFacts⟩, concrete, distinct := linked.distinct step member,
        cStack := fun sym imp => built.cStack sym (linked.cImports step member sym imp),
        placed := built.units _ member, means }
  obtain ⟨fn, fnMem, rfl⟩ := List.mem_map.mp (unit.srcs ▸ List.mem_filter.mpr ⟨fMember, plain⟩)
  exact
    unit.realises proved
      { externs := fun p po fn fm sym sig s => built.cFn proved linked member po fm s,
        syscalls := (built.units _ member).syscalls, means, imports }
      h64 fn fnMem

namespace ProgramBuilt

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The callee of the reactor that `init` or `step` is, as the build gives it. -/
@[expose] public def callee (built : ProgramBuilt L run steps) (sym : String) (addr : Nat) : Callee :=
  { sym, addr, need := built.program.symbolStack sym, cost := built.program.symbolCost sym,
    meaning := run.meaning run.oracle sym }

/-- `init` or `step` realises its Core meaning where the build places it, within its stack and its
cost, by `realise_steps` and `canonical_realisesCore`. -/
public theorem entryCode (proved : L.Facts) (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {sym : String}
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) {stubSteps : Nat}
    (stepsFit :
      ∀ bound,
        run.built.stepBound = some bound →
          ∃ cost, built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound)
    (h64 : L.width = .w64) :
    ∃ addr, EntryCode L run built.placement stubSteps (built.callee sym addr) := by
  obtain ⟨⟨step, stepMem, f, fMem, named, plain⟩, ⟨addr, placed⟩, sigOf, fits, stack⟩ :=
    built.entries sym isEntry
  subst named
  have realised := realise_steps proved built linked h64 step stepMem f fMem plain
  have core :=
    canonical_realisesCore h64 (hbits := built.program.hbits) sigOf
      ((realised.typed _ sigOf).representable L.width h64)
      (by simp [ProgramCode.hiddenResult, sigOf]) realised.appends (realised.codeCanonical placed)
  simp only [built.env, built.core, ← built.code] at core
  exact
    ⟨addr, rfl, built.symbols ▸ placed, built.program.hbits, core, realised.stackRoom addr placed,
      h64 ▸ fits, h64 ▸ stack, stepsFit, built.env ▸ realised.noC addr placed⟩

end ProgramBuilt

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, by the theorems of the passes. The link and the loader give the run what
`ProgramBuilt` lists, by `programBuilt`. The program's compiles come from `Separate.steps`, whose
symbols mean their functions because the link refuses a symbol declared twice, and the code of
`init` and `step` realises their Core meanings by `ProgramBuilt.entryCode`. -/
public theorem reactorCode_holds {L : LinkTarget} (proved : L.Facts) (h64 : L.wordBits = 64) :
    ReactorCode.Holds L := by
  intro run assumptions cLinked
  obtain ⟨steps, compiles, mean⟩ := assumptions.compiles.steps
  have declared : (declaredSymbols run.units).Nodup := by
    have d := (linkUnits_symbols assumptions.links).1
    simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append] at d
    exact (List.nodup_append.mp d).2.1
  have linked : StepsLinked L run steps :=
    ⟨compiles, mean declared, declared, fun step member sym imported isDeclared =>
      (compiles.cDefined assumptions.links step member sym imported).1
        (by
          simp only [declaredSymbols, CompiledUnit.exports, List.flatMap_append, List.map_append,
            List.mem_append] at isDeclared ⊢;
          exact Or.inr isDeclared),
      cLinked⟩
  obtain ⟨built⟩ := programBuilt proved assumptions cLinked compiles h64
  have hw : L.width = .w64 := by simp [LinkTarget.width, h64]
  obtain ⟨initAddr, initCode⟩ := built.entryCode proved linked (Or.inl rfl) built.initSteps hw
  obtain ⟨stepAddr, stepCode⟩ := built.entryCode proved linked (Or.inr rfl) built.stepSteps hw
  exact
    ⟨{ placement := built.placement, asm := built.asm, bytes := built.bytes,
       init := built.callee run.entry.init initAddr, step := built.callee run.entry.step stepAddr,
       assembled := hw ▸ built.assembled, aligned := built.aligned, patched := built.patched,
       piece := built.piece, start := built.start, codeIn := built.code ▸ built.codeIn,
       initSym := rfl, stepSym := rfl, initCode := hw ▸ initCode, stepCode := hw ▸ stepCode }⟩

/-- **The headline theorem for one run of a Linux target**, from the theorems of the passes and the
target's proof that its machine simulates the reactor: the build and the loader place the reactor
and the code of `init` and `step` as `ReactorCode` says, by `reactorCode_holds`, so the run's
machine simulates the source reactor within the bounds, and it is deterministic, so the four
properties hold by `Compose.holds`. The run may call C functions, whose entries its machine
holds as `HeadlineRun.CLinked` says. -/
public theorem Compose.link_run {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (linked : run.CLinked L) (h64 : L.wordBits = 64) :
    Headline.Holds (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
      run.built.stackBound run.built.stepBound :=
  Compose.holds (reactorSim (reactorCode_holds proved h64) run assumptions linked)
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
  refine
    ⟨by rw [env, proved.loadEnv_oracle], by rw [env, proved.loadEnv_syscalls], fun _ _ => by
      rw [env, proved.loadEnv_executable], env ▸ proved.stepEvents _ _, fun _ _ _ _ _ => by
      rw [env, proved.loadEnv_noC],
      fun steps compiles step member parts partsOk fn fnMember _ site => ?_,
      L.width_bits proved.wordBits_eq, fun _ _ _ _ _ _ _ called => by
      rw [env, proved.loadEnv_noC] at called; cases called⟩
  obtain ⟨_, stepFacts⟩ := steps_facts compiles member
  rw [Driver.cImports_none
      (Except.ok.inj (partsOk.symm.trans stepFacts.partsOk) ▸ stepFacts.cImports)
      (compiles.noC links step member) fn fnMember] at site;
  cases site

/-- **The headline theorem of a Linux target**, from the theorems of the passes and the target's
proof that its machine simulates the reactor: it is `Compose.link_run` for a run without C
functions, whose machine is the loaded program's. -/
public theorem Compose.link_headline {L : LinkTarget} (proved : L.Facts)
    (reactorSim : ReactorCode.Holds L → ReactorSim L) (h64 : L.wordBits = 64) :
    Headline.Statement L.target := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  have holds :=
    Compose.link_run proved reactorSim (run :=
      { meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits := [],
        cSymbols := [], entries := [] })
      assumptions (HeadlineRun.CLinked.of_noC proved rfl rfl assumptions.links) h64
  dsimp only [LinkTarget.semanticsC, HeadlineRun.machine, HeadlineRun.env] at holds;
  rwa [proved.withC_nil] at holds

end Millipede.Link

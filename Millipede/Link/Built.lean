module

public import Millipede.Link.Placed
public import Millipede.Core.SemProofs

/-!
# The reactor's code, from the claims of the passes

`reactorCode_holds` proves `ReactorCode.Holds`, that the build and the loader place the reactor's
code and the code of `init` and `step` as `ReactorCode` says, from the claims of the passes, and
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

/-- The claims of the passes that the reactor's code rests on. This is proof-only evidence. -/
structure PassClaims (L : LinkTarget) : Prop where
  /-- code keeps its declared cost -/
  cost : Pending.Cost.Statement L

/-- The claims one function's theorem rests on, among the claims of the passes. -/
theorem PassClaims.fn {L : LinkTarget} (claims : PassClaims L) : FnClaims L :=
  ⟨claims.cost⟩

/-! ## Composing the modules -/

/-- What the link of a run gives its compiles in link order: they are the program's, the symbol of
each of their functions means the function, and the units link. This is proof-only evidence. -/
structure StepsLinked (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) : Prop where
  /-- the compiles are the program's -/
  compiles : Steps L.toolchain run.units steps
  /-- each function's symbol means the function -/
  means : StepsMean .w64 run.meaning steps
  /-- the units link -/
  links : linkUnits L.toolchain run.units run.entry = .ok run.built

/-- The functions of each compile of a linked program have distinct names, because the units
declare distinct symbols. -/
theorem StepsLinked.distinct {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked L run steps) :
    ∀ step ∈ steps, (step.module.fns.map (·.name)).Nodup := by
  intro step member
  have distinct := (linkUnits_symbols linked.links).1
  rw [linked.compiles.units, declaredSymbols_steps fun s member => by
    obtain ⟨index, found⟩ := List.getElem?_of_mem member
    exact ⟨_, linked.compiles.compile index s found⟩] at distinct
  have sublist := List.sublist_flatten_of_mem
    (List.mem_map_of_mem (f := fun s : CompileStep => s.module.fns.map (·.name)) member)
  exact sublist.nodup (by simpa [stepNames, List.flatMap] using distinct)

/-- A declaration a compile is made against names a function of an earlier compile. -/
theorem StepsLinked.import_earlier {L : LinkTarget} {run : HeadlineRun}
    {steps : List CompileStep} (linked : StepsLinked L run steps) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) {decl : Core.Decl} (member : decl ∈ step.imports) :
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

/-- In the setting of a run, the symbol of each function of a compile means the function. -/
theorem ProgramBuilt.own {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {step : CompileStep}
    (member : step ∈ steps) :
    ∀ f ∈ step.module.fns, built.program.core f.name = f.meaning built.program.coreCtx := by
  intro f fMember
  rw [ProgramCode.coreCtx, built.core, built.env, proved.loadEnv_oracle]
  exact linked.means.self run.oracle step member f fMember

/-- **The link composes the theorems of the modules.** Every function of every compile of a
linked program realises its declaration. The proof is by induction on a compile's position: the
declarations it is compiled against are exports of earlier units, whose functions realise theirs
by the induction hypothesis, and the compile's own symbols mean its functions by
`Separate.steps`, so `UnitBuild.realises` applies to the build `unitBuilt` gives. -/
theorem realise_steps {L : LinkTarget} (proved : L.Facts) (claims : PassClaims L)
    {run : HeadlineRun} {steps : List CompileStep} (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) :
    ∀ step ∈ steps, ∀ f ∈ step.module.fns, built.program.Realises f.name := by
  -- every function of a compile at a position below `bound` realises its declaration
  have below : ∀ (bound index : Nat) (step : CompileStep), index < bound →
      steps[index]? = some step → ∀ f ∈ step.module.fns, built.program.Realises f.name := by
    intro bound
    induction bound with
    | zero => intro _ _ lt; omega
    | succ bound ih =>
      intro index step lt found
      have member := List.mem_of_getElem? found
      have after := linked.compiles.compile index step found
      -- the symbol of each body an import publishes means the body
      have means : UnitMeans built.program step :=
        { own := built.own proved linked member
          published := fun decl declMember body published => by
            obtain ⟨earlier, -, step', found', exported⟩ := linked.import_earlier found declMember
            have after' := linked.compiles.compile earlier step' found'
            exact built.own proved linked (List.mem_of_getElem? found') body
              (Driver.compileUnit_published after'.concrete after'.compiled
                decl exported body published) }
      -- each import is a function of an earlier compile, which realises its declaration
      have imports : ∀ decl ∈ step.imports, built.program.Realises decl.name := by
        intro decl declMember
        obtain ⟨earlier, earlierLt, step', found', exported⟩ :=
          linked.import_earlier found declMember
        have after' := linked.compiles.compile earlier step' found'
        have names := Driver.compileUnit_names after'.concrete after'.compiled
        have named : decl.name ∈ step'.module.fns.map (·.name) := by
          rw [← names]; exact List.mem_map_of_mem exported
        obtain ⟨f, fMember, same⟩ := List.mem_map.mp named
        exact same ▸ ih earlier step' (by omega) found' f fMember
      obtain ⟨unit, rfl⟩ := unitBuilt
        { concrete := after.concrete, distinct := linked.distinct step member,
          compiled := after.compiled,
          cStack := fun sym imported => by
            simp [linked.compiles.noC linked.links step member] at imported,
          placed := built.units _ member, means }
      have realised := unit.realises proved claims.fn
        { compiled := after.compiled,
          externs := fun parts partsOk fn fnMember sym sig site => by
            simp [Driver.compileUnit_cImports after.compiled partsOk
              (linked.compiles.noC linked.links unit.step member) fn fnMember] at site
          syscalls := (built.units _ member).syscalls, means, imports }
      intro f fMember
      -- the module is concrete, so each of its functions has a build
      have concrete := after.concrete
      simp only [Driver.concrete, Bool.and_eq_true, List.all_eq_true] at concrete
      replace fMember : f ∈ unit.step.module.fns.filter (·.params.isEmpty) :=
        List.mem_filter.mpr ⟨fMember, concrete.2 f fMember⟩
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
theorem entryCode (proved : L.Facts) (claims : PassClaims L) (built : ProgramBuilt L run steps)
    (linked : StepsLinked L run steps) {sym : String}
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) {stubSteps : Nat}
    (stepsFit : ∀ bound, run.built.stepBound = some bound →
      ∃ cost, built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound) :
    ∃ addr, EntryCode L run built.placement stubSteps (built.callee sym addr) := by
  obtain ⟨⟨step, stepMember, f, fMember, named⟩, ⟨addr, placed⟩, sigOf, fits, stack⟩ :=
    built.entries sym isEntry
  subst named
  have realised := realise_steps proved claims built linked step stepMember f fMember
  refine ⟨addr, rfl, by rw [built.symbols]; exact placed, ?_, realised.stackRoom addr placed,
    fits, stack, stepsFit⟩
  have core := canonical_realisesCore sigOf (realised.typed _ sigOf).representable realised.appends
    (realised.codeCanonical placed)
  simp only [built.env, built.core, ← built.code] at core
  exact core

end ProgramBuilt

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, by the claims of the passes. The link and the loader give the run what
`ProgramBuilt` lists, by `programBuilt`. The program's compiles come from `Separate.steps`, whose
symbols mean their functions because the link refuses a symbol declared twice, and the code of
`init` and `step` realises their Core meanings by `ProgramBuilt.entryCode`. -/
theorem reactorCode_holds {L : LinkTarget} (proved : L.Facts) (claims : PassClaims L) :
    ReactorCode.Holds L := by
  intro run assumptions
  obtain ⟨steps, compiles, mean⟩ := assumptions.compiles.steps
  have distinct := (linkUnits_symbols assumptions.links).1
  have linked : StepsLinked L run steps := ⟨compiles, mean distinct, assumptions.links⟩
  obtain ⟨built⟩ := programBuilt proved assumptions compiles
  obtain ⟨initAddr, initCode⟩ :=
    built.entryCode proved claims linked (Or.inl rfl) built.initSteps
  obtain ⟨stepAddr, stepCode⟩ :=
    built.entryCode proved claims linked (Or.inr rfl) built.stepSteps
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

/-- **The headline theorem of a Linux target**, from the claims of the passes and the target's
proof that its machine simulates the reactor: the build and the loader place the reactor and the
code of `init` and `step` as `ReactorCode` says, by `reactorCode_holds`, so the machine simulates
the source reactor, and it is deterministic. -/
theorem Compose.link_headline {L : LinkTarget} (proved : L.Facts) (claims : PassClaims L)
    (reactorSim : ReactorCode.Holds L → ReactorSim L.target) : Headline.Statement L.target :=
  Compose.headline L.target (reactorSim (reactorCode_holds proved claims))
    (LinkTarget.semantics_deterministic proved)

end Millipede.Link

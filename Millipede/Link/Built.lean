module

public import Millipede.Link.Reactor
public import Millipede.Link.UnitBuilt
public import Millipede.Core.SemProofs

/-!
# The reactor's code, from the claims of the passes

`reactorCode_holds` proves `ReactorCode.Holds`, that the build and the loader place the reactor's
code and the code of `init` and `step` as `ReactorCode` says, from the claims of the passes and
the claim of the link and the loader, and `Compose.x64_headline` joins it with `reactorSim`.

`Pending.Built.Statement` is the claim of the link and the loader: they place each module as
`UnitPlaced` says and the reactor at the entry, as `ProgramBuilt` lists it. In such a setting the
compile of each module gives its functions built as `UnitBuild` says, by `unitBuilt`.

The code of `init` and `step` realises their Core meanings by `realise_steps`, which composes the
theorems of the program's modules in link order: each module's theorem, `UnitBuild.realises`,
assumes that the declarations it is compiled against are realised, which the theorems of the
earlier modules conclude. What it assumes of its own symbols the link gives: `Separate.steps`
shows that each symbol means its function, because `linkUnits` refuses a symbol that two units
declare, and `Steps.noC` that no unit calls C.
-/

@[expose] public section

namespace Millipede.Link

open X64
open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## What the link and the loader give the program -/

/-- What the build and the loader give one run of a program, given its compiles in link order: the
setting of the modules' theorems, whose machine is the run's and whose meanings are the source's,
each module placed as `UnitPlaced` says, and the reactor's code, its placement and the bounds of
`init` and `step`. This is a mix of data and proofs. -/
structure ProgramBuilt (run : HeadlineRun) (steps : List CompileStep) where
  /-- the setting of the modules' theorems -/
  program : ProgramCode
  /-- its machine is the run's -/
  env : program.env = run.env
  /-- its meanings are the source's -/
  core : program.core = run.meaning run.oracle
  /-- each module is placed -/
  units : ∀ step ∈ steps, UnitPlaced program step
  /-- where the reactor's code sits and what its calls reach -/
  placement : Placement
  /-- the assembled reactor -/
  asm : AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- the reactor assembles -/
  assembled : assemble (reactorInstrs run.stub) = .ok asm
  /-- its calls are patched -/
  patched : patchedBytes placement asm = some bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- its first instruction is the entry -/
  start : codeAddr placement asm 0 = BitVec.ofNat 64 run.loaded.entry
  /-- the reactor's placement sees the program's code -/
  code : placement.code = program.code
  /-- the reactor's calls reach the program's symbols -/
  symbols : placement.symbolAddr = program.symbolAddr
  /-- the loaded memory holds the program's code -/
  codeIn : CodeIn run.env run.loaded.memory program.code
  /-- `init` and `step` are placed functions of the program with the reactor's signature, whose
  stacks fit, with the reactor's frame, the stack region and the stack bound -/
  entries : ∀ sym, sym = run.entry.init ∨ sym = run.entry.step →
    (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = sym) ∧
      (∃ addr, program.symbolAddr sym = some addr) ∧
      program.sigs sym = some run.entry.reactorSig ∧
      reactorStack run.rootBytes + program.symbolStack sym ≤ run.config.stackSize ∧
      ∀ bound, run.built.stackBound = some bound →
        reactorStack run.rootBytes + program.symbolStack sym ≤ bound
  /-- the reactor's instructions and those of `init` fit the step bound -/
  initSteps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, program.symbolCost run.entry.init = some cost ∧
      (reactorSteps run.rootBytes).1 + cost ≤ bound
  /-- the reactor's instructions and those of `step` fit the step bound -/
  stepSteps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, program.symbolCost run.entry.step = some cost ∧
      (reactorSteps run.rootBytes).2 + cost ≤ bound

/-- The claim that the link and the loader give every run of a program what `ProgramBuilt` lists,
for its compiles in link order: each module placed as `UnitPlaced` says and the reactor's code at
the entry. -/
def Pending.Built.Statement : Prop :=
  ∀ run : HeadlineRun, run.Assumptions X64.linux → ∀ steps : List CompileStep,
    Steps X64.linuxToolchain run.units steps → Nonempty (ProgramBuilt run steps)

/-- The claims of the passes and the build that the reactor's code rests on. This is proof-only
evidence. -/
structure PassClaims : Prop where
  /-- the inliner keeps meanings -/
  inline : Inline.Statement
  /-- code keeps its declared cost -/
  cost : Pending.Cost.Statement
  /-- checked functions give representable results -/
  typed : Pending.Typed.Statement
  /-- the link and the loader place the modules and the reactor -/
  built : Pending.Built.Statement

/-- The claims one function's theorem rests on, among the claims of the passes and the build. -/
def PassClaims.fn (claims : PassClaims) : FnClaims :=
  ⟨claims.inline, claims.cost, claims.typed⟩

/-! ## Composing the modules -/

/-- What the link of a run gives its compiles in link order: they are the program's, the symbol of
each of their functions means the function, and the units link. This is proof-only evidence. -/
structure StepsLinked (run : HeadlineRun) (steps : List CompileStep) : Prop where
  /-- the compiles are the program's -/
  compiles : Steps X64.linuxToolchain run.units steps
  /-- each function's symbol means the function -/
  means : StepsMean .w64 run.meaning steps
  /-- the units link -/
  links : linkUnits X64.linuxToolchain run.units run.entry = .ok run.built

/-- The functions of each compile of a linked program have distinct names, because the units
declare distinct symbols. -/
theorem StepsLinked.distinct {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked run steps) :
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
theorem StepsLinked.import_earlier {run : HeadlineRun} {steps : List CompileStep}
    (linked : StepsLinked run steps) {index : Nat} {step : CompileStep}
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
theorem ProgramBuilt.own {run : HeadlineRun} {steps : List CompileStep}
    (built : ProgramBuilt run steps) (linked : StepsLinked run steps) {step : CompileStep}
    (member : step ∈ steps) :
    ∀ f ∈ step.module.fns, built.program.core f.name = f.meaning built.program.coreCtx := by
  intro f fMember
  rw [ProgramCode.coreCtx, built.core, built.env]
  exact linked.means.self run.oracle step member f fMember

/-- **The link composes the theorems of the modules.** Every function of every compile of a
linked program realises its declaration. The proof is by induction on a compile's position: the
declarations it is compiled against are exports of earlier units, whose functions realise theirs
by the induction hypothesis, and the compile's own symbols mean its functions by
`Separate.steps`, so `UnitBuild.realises` applies to the build `unitBuilt` gives. -/
theorem realise_steps (claims : PassClaims) {run : HeadlineRun} {steps : List CompileStep}
    (built : ProgramBuilt run steps) (linked : StepsLinked run steps) :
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
        { own := built.own linked member
          published := fun decl declMember body published => by
            obtain ⟨earlier, -, step', found', exported⟩ := linked.import_earlier found declMember
            have after' := linked.compiles.compile earlier step' found'
            exact built.own linked (List.mem_of_getElem? found') body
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
          compiled := after.compiled, noC := linked.compiles.noC linked.links step member,
          placed := built.units _ member, means }
      have realised := unit.realises claims.fn
        { compiled := after.compiled, noC := linked.compiles.noC linked.links unit.step member,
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

variable {run : HeadlineRun} {steps : List CompileStep}

/-- The callee of the reactor that `init` or `step` is, as the build gives it. -/
def callee (built : ProgramBuilt run steps) (sym : String) (addr : Nat) : Callee :=
  { sym, addr, need := built.program.symbolStack sym, cost := built.program.symbolCost sym,
    meaning := run.meaning run.oracle sym }

/-- `init` or `step` realises its Core meaning where the build places it, within its stack and its
cost, by `realise_steps` and `canonical_realisesCore`. -/
theorem entryCode (claims : PassClaims) (built : ProgramBuilt run steps)
    (linked : StepsLinked run steps) {sym : String}
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) {stubSteps : Nat}
    (stepsFit : ∀ bound, run.built.stepBound = some bound →
      ∃ cost, built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound) :
    ∃ addr, EntryCode run built.placement stubSteps (built.callee sym addr) := by
  obtain ⟨⟨step, stepMember, f, fMember, named⟩, ⟨addr, placed⟩, sigOf, fits, stack⟩ :=
    built.entries sym isEntry
  subst named
  have realised := realise_steps claims built linked step stepMember f fMember
  refine ⟨addr, rfl, by rw [built.symbols]; exact placed, ?_, realised.stackRoom addr placed,
    fits, stack, stepsFit⟩
  have core := canonical_realisesCore sigOf (realised.typed _ sigOf) realised.appends
    (realised.code addr placed)
  simp only [ProgramCode.site, built.env, built.core, ← built.code] at core
  exact core

end ProgramBuilt

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, by the claims of the passes and the build. The program's compiles come from
`Separate.steps`, whose symbols mean their functions because the link refuses a symbol declared
twice, and the code of `init` and `step` realises their Core meanings by
`ProgramBuilt.entryCode`. -/
theorem reactorCode_holds (claims : PassClaims) : ReactorCode.Holds := by
  intro run assumptions
  obtain ⟨steps, compiles, mean⟩ := assumptions.compiles.steps
  have distinct := (linkUnits_symbols assumptions.links).1
  have linked : StepsLinked run steps := ⟨compiles, mean distinct, assumptions.links⟩
  obtain ⟨built⟩ := claims.built run assumptions steps compiles
  obtain ⟨initAddr, initCode⟩ :=
    built.entryCode claims linked (Or.inl rfl) built.initSteps
  obtain ⟨stepAddr, stepCode⟩ :=
    built.entryCode claims linked (Or.inr rfl) built.stepSteps
  exact ⟨{
    placement := built.placement
    asm := built.asm
    bytes := built.bytes
    init := built.callee run.entry.init initAddr
    step := built.callee run.entry.step stepAddr
    assembled := built.assembled
    patched := built.patched
    piece := built.piece
    start := built.start
    codeIn := by rw [built.code]; exact built.codeIn
    initSym := rfl
    stepSym := rfl
    initCode := initCode
    stepCode := stepCode }⟩

/-- **The headline theorem of x86-64 Linux**, from the claims of the passes and the build: the
build and the loader place the reactor and the code of `init` and `step` as `ReactorCode` says,
by `reactorCode_holds`, so the machine simulates the source reactor, by `reactorSim`, and it is
deterministic. -/
theorem Compose.x64_headline (claims : PassClaims) : Headline.Statement X64.linux :=
  Compose.headline X64.linux (reactorSim (reactorCode_holds claims))
    X64.machineSemantics_deterministic

end Millipede.Link

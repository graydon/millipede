module

public import Millipede.Link.Reactor
public import Millipede.Link.Realise
public import Millipede.Core.SemProofs

/-!
# The reactor's code, from the claims of the passes

`reactorCode_holds` proves `ReactorCode.Holds`, that the build and the loader place the reactor's
code and the code of `init` and `step` as `ReactorCode` says, from the claims of the passes and
two claims of the build, and `Compose.x64_headline` joins it with `reactorSim`. The code of
`init` and `step` realises their Core meanings by `realise_units`, which composes the theorems
of the program's modules in link order, and by `canonical_realisesCore`.

The claims it rests on are `Lower.Statement`, `Inline.Statement`, `Pending.Cost.Statement`,
`Pending.Typed.Statement` and `Pending.Built.Statement`. `Pending.Typed.Statement` says that the
source meaning of each exported function gives results a call can write. `Pending.Built.Statement`
says what the build and the loader give each module and the reactor, as `ProgramBuilt` lists it.
`Separate.appends` proves the last fact the theorems of the modules assume, that the source
meanings only append events.
-/

@[expose] public section

namespace Millipede.Link

open X64
open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## The source meanings append events -/

/-- Extending meanings that only append events by functions gives meanings that only append
events, by `Core.Fn.meaning_world`. -/
theorem extendEnv_appends {width : Core.Width} {oracle : Oracle} :
    ∀ (fns : List Core.Fn) {before : Core.Env},
      (∀ sym args world r, before sym args world = some r → world <+: r.world) →
      ∀ sym args world r, extendEnv width oracle before fns sym args world = some r →
        world <+: r.world
  | [], _, appends => appends
  | f :: fns, before, appends => by
    apply extendEnv_appends fns
    intro sym args world r called
    simp only at called
    split at called
    · exact Core.Fn.meaning_world (fun s _ => appends s) called
    · exact appends sym args world r called

/-- The source meanings of a program compiled one module at a time only append events. -/
theorem Separate.appends {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {units : List CompiledUnit} (separate : Separate toolchain meaning units) (oracle : Oracle) :
    ∀ sym args world r, meaning oracle sym args world = some r → world <+: r.world := by
  induction separate with
  | empty => intro _ _ _ _ called; cases called
  | add _ module _ _ _ _ ih => exact extendEnv_appends module.fns ih

/-! ## What the build gives -/

/-- What the build and the loader give one run of a program: the setting of the modules'
theorems, whose machine is the run's and whose meanings are the source's, what each module
compiled to, in link order, and the reactor's code, its placement and the bounds of `init` and
`step`. This is a mix of data and proofs. -/
structure ProgramBuilt (run : HeadlineRun) where
  /-- the setting of the modules' theorems -/
  program : ProgramCode
  /-- its machine is the run's -/
  env : program.env = run.env
  /-- its meanings are the source's -/
  core : program.core = run.meaning run.oracle
  /-- a placed symbol's stack holds its return address -/
  stackRoom : ∀ sym addr, program.symbolAddr sym = some addr → 8 ≤ program.symbolStack sym
  /-- each symbol's signature is the one an export declares -/
  sigsDeclared : ∀ sym sig, program.sigs sym = some sig →
    ∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.sig = sig
  /-- what each module compiled to, in link order -/
  units : List (UnitBuild program)
  /-- each import of a module is a function of an earlier module -/
  importsEarlier : ∀ (index : Nat) (unit : UnitBuild program), units[index]? = some unit →
    ∀ decl ∈ unit.imports, ∃ earlier < index, ∃ unit', units[earlier]? = some unit' ∧
      ∃ fn ∈ unit'.fns, fn.src.name = decl.name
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
  /-- `init` and `step` are functions of the program with the reactor's signature, whose stacks
  hold a return address and fit, with the reactor's frame, the stack region and the stack bound -/
  entries : ∀ sym, sym = run.entry.init ∨ sym = run.entry.step →
    (∃ unit ∈ units, ∃ fn ∈ unit.fns, fn.src.name = sym) ∧
      program.sigs sym = some run.entry.reactorSig ∧ 8 ≤ program.symbolStack sym ∧
      reactorStack run.rootBytes + program.symbolStack sym ≤ run.config.stackSize ∧
      ∀ bound, run.built.stackBound = some bound →
        reactorStack run.rootBytes + program.symbolStack sym ≤ bound
  /-- the reactor's instructions and those of `init` fit the step bound -/
  initSteps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, program.symbolCost run.entry.init = some cost ∧ (reactorSteps run.rootBytes).1 + cost ≤ bound
  /-- the reactor's instructions and those of `step` fit the step bound -/
  stepSteps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, program.symbolCost run.entry.step = some cost ∧ (reactorSteps run.rootBytes).2 + cost ≤ bound

/-- The claim that the build and the loader give every run of a program what `ProgramBuilt` lists:
for each module, its functions compiled as `FnBuild` says and placed where the link puts their
symbols, and the reactor's code at the entry. -/
def Pending.Built.Statement : Prop :=
  ∀ run : HeadlineRun, run.Assumptions X64.linux → Nonempty (ProgramBuilt run)

/-- The claim that the source meaning of each exported function gives only results that a call
can write as its outcome, `MeaningRepresentable`: final values and results that encode at the sizes
of their spans, and `()` for a result that takes no word. It follows from the types of the
function's body, which the checks enforce. -/
def Pending.Typed.Statement : Prop :=
  ∀ run : HeadlineRun, run.Assumptions X64.linux →
    ∀ decl ∈ CompiledUnit.exports run.units,
      MeaningRepresentable decl.sig (run.meaning run.oracle decl.name)

/-- The claims of the passes and the build that the reactor's code rests on. This is proof-only
evidence. -/
structure PassClaims : Prop where
  /-- `lower` keeps meanings -/
  lower : Lower.Statement
  /-- the inliner keeps meanings -/
  inline : Inline.Statement
  /-- code keeps its declared cost -/
  cost : Pending.Cost.Statement
  /-- source meanings give representable results -/
  typed : Pending.Typed.Statement
  /-- the build gives what composition needs -/
  built : Pending.Built.Statement

namespace ProgramBuilt

variable {run : HeadlineRun}

/-- The setting of the modules' theorems holds what they assume of it. -/
theorem programOk (built : ProgramBuilt run) (assumptions : run.Assumptions X64.linux)
    (typed : Pending.Typed.Statement) : built.program.Ok where
  noC addr := by rw [built.env]; rfl
  stackRoom := built.stackRoom
  typed sym sig found := by
    obtain ⟨decl, member, named, signed⟩ := built.sigsDeclared sym sig found
    have := typed run assumptions decl member
    rw [named, signed] at this
    rw [built.core]
    exact this
  appends sym args world r called := by
    rw [built.core] at called
    exact assumptions.compiles.appends run.oracle sym args world r called

/-- The callee of the reactor that `init` or `step` is, as the build gives it. -/
def callee (built : ProgramBuilt run) (sym : String) (addr : Nat) : Callee :=
  { sym, addr, need := built.program.symbolStack sym, cost := built.program.symbolCost sym,
    meaning := run.meaning run.oracle sym }

/-- `init` or `step` realises its Core meaning where the build places it, within its stack and its
cost, by `realise_units` and `canonical_realisesCore`. -/
theorem entryCode (claims : PassClaims) (built : ProgramBuilt run)
    (assumptions : run.Assumptions X64.linux) {sym : String}
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) {stubSteps : Nat}
    (steps : ∀ bound, run.built.stepBound = some bound →
      ∃ cost, built.program.symbolCost sym = some cost ∧ stubSteps + cost ≤ bound) :
    ∃ addr, EntryCode run built.placement stubSteps (built.callee sym addr) := by
  have ok := built.programOk assumptions claims.typed
  obtain ⟨⟨unit, unitMember, fn, fnMember, named⟩, sigOf, room, fits, stack⟩ :=
    built.entries sym isEntry
  subst named
  have realised := realise_units claims.lower claims.inline claims.cost ok built.importsEarlier
    unit unitMember fn fnMember fn.addr fn.placed
  refine ⟨fn.addr, rfl, by rw [built.symbols]; exact fn.placed, ?_, room, fits, stack, steps⟩
  have core := canonical_realisesCore sigOf (ok.typed _ _ sigOf) (ok.appends _) realised
  simp only [ProgramCode.site, built.env, built.core, ← built.code] at core
  exact core

end ProgramBuilt

/-- **The build and the loader place the reactor's code and the code of `init` and `step`**, as
`ReactorCode` says, by the claims of the passes and the build. The code of `init` and `step`
realises their Core meanings by `ProgramBuilt.entryCode`. -/
theorem reactorCode_holds (claims : PassClaims) : ReactorCode.Holds := by
  intro run assumptions
  obtain ⟨built⟩ := claims.built run assumptions
  obtain ⟨initAddr, initCode⟩ := built.entryCode claims assumptions (Or.inl rfl) built.initSteps
  obtain ⟨stepAddr, stepCode⟩ := built.entryCode claims assumptions (Or.inr rfl) built.stepSteps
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

module

public import Millipede.Tests.E2EPrograms
public import Millipede.Target.A64.SelectCorrect
meta import Millipede.Tests.E2EPrograms
meta import Millipede.Target.A64.SelectCorrect

/-!
# The programs of the end-to-end test on the AArch64 model

Each program of `Tests.E2E.programs` is compiled for AArch64 Linux one module at a time from the
same Core modules as for x86-64, linked with the AArch64 reactor, loaded with the loader model
for `EM_AARCH64`, and run on the AArch64 machine model. `machineAgrees` checks that the run ends
with the events of the source reactor and keeps the stack pointer within the link's stack bound
and the instructions within the step bound, so the model and the compiler agree with the source
on each program. `scripts/test-a64.sh` runs the same executables under qemu.

`premisesHold` checks that the premises of `A64.SelectCorrect.Statement` about the build hold for
every function of every module of the programs, so the claim is not vacuous on them: selection
and the assembler accept the function, and its bytes patch for a placement of its callees.

Seeding a bug in the selector, such as giving the condition `hs` for an unsigned `<` in
`condOfBinOp` and `condOfCmp`, makes the guards on `countdown`, `bumper` and `multi` fail.
-/

@[expose] public section

namespace Millipede.Tests.A64Run

open Millipede.Tests.E2E

/-- What a run of the machine model shows: the events, the exit status, the least stack pointer
seen and the instructions run. This is data. -/
structure MachineRun where
  /-- the events of the run -/
  events : List Event
  /-- the exit status, once the process has ended -/
  exitStatus : Option Nat
  /-- the least value `sp` held -/
  lowestSp : Nat
  /-- the number of instructions the machine ran -/
  steps : Nat
  deriving DecidableEq, Repr

/-- Run the machine for at most `fuel` steps from `state`, tracking the least stack pointer and
counting the steps after `taken`. -/
def runMachine (env : A64.MachEnv) : Nat → A64.MachState → Nat → Nat → MachineRun
  | 0, state, lowest, taken => ⟨state.world, state.exitStatus, lowest, taken⟩
  | fuel + 1, state, lowest, taken =>
    let sp : Nat := ((state.regs .sp).map BitVec.toNat).getD 0
    let lowest : Nat := min lowest sp
    match A64.step env state with
    | some next => runMachine env fuel next lowest (taken + 1)
    | none => ⟨state.world, state.exitStatus, lowest, taken⟩

/-- Build a program for AArch64, load it and run it on the machine model with the oracle of the
source runs, giving the run and the build. -/
def machineRun (program : TestProgram) : Option (MachineRun × Link.Build) := do
  let units ← (program.unitsFor A64.linuxToolchain).toOption
  let built ← (Link.linkUnits A64.linuxToolchain units program.entry).toOption
  let loaded ← (Loader.load .aarch64 loadConfig built.executable).toOption
  let env : A64.MachEnv := A64.machEnv zeroOracle loaded
  return (runMachine env 10000 (A64.startState loaded) loadConfig.stackTop 0, built)

/-- Whether the AArch64 model's run of a program agrees with the source reactor's: the same
events, the process ended, the stack pointer stayed within the stack bound, and the instructions
within the step bound for each call of `init` or `step`. -/
def machineAgrees (program : TestProgram) : Bool :=
  match machineRun program, runFromStart program, Link.Reactor.start .w64 program.entry with
  | some (run, built), some (events, true), some start =>
    match built.stackBound, built.stepBound with
    | some stack, some step =>
      run.events == events && run.exitStatus.isSome &&
        loadConfig.stackTop - stack ≤ run.lowestSp &&
        run.steps ≤ reactorCalls program 10 start * step
    | _, _ => false
  | _, _, _ => false

#guard machineAgrees countdown
#guard machineAgrees hello
#guard machineAgrees bumper
#guard machineAgrees multi

/-- A placement of a function at `0x10000` whose every callee is placed `0x1000` bytes on. -/
def testPlacement : Backend.Placement :=
  { codeBase := 0x10000, symbolAddr := fun _ => some 0x11000, symbolStack := fun _ => 16 }

/-- Whether the premises of `A64.SelectCorrect.Statement` about the build hold for every function
of a module: it lowers, the backend accepts it, selection and the assembler accept it, and its
bytes patch for `testPlacement`. -/
def premisesHold (module : Core.Module) : Bool :=
  match Lower.lower .w64 module with
  | .error _ => false
  | .ok flat => flat.fns.all fun flatFn =>
    match Backend.runFn A64.regConv (Linearize.fn flatFn) with
    | .error _ => false
    | .ok allocated =>
      match A64.select allocated with
      | .error _ => false
      | .ok instrs =>
        match A64.assemble instrs with
        | .error _ => false
        | .ok asm => (A64.patchedBytes testPlacement asm).isSome

#guard premisesHold countdownModule
#guard premisesHold helloModule
#guard premisesHold bumperModule
#guard premisesHold counterModule
#guard premisesHold twiceModule
#guard premisesHold multiModule

end Millipede.Tests.A64Run

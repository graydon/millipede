module

public import Millipede.Tests.MachineRun
public import Millipede.Target.A64.SelectCorrect
meta import Millipede.Tests.MachineRun
meta import Millipede.Target.A64.SelectCorrect

/-!
# The programs of the end-to-end test on the AArch64 model

Each program of `Tests.E2E.programs` is compiled for AArch64 Linux one module at a time from the
same Core modules as for x86-64, linked with the AArch64 reactor, loaded with the loader model
for `EM_AARCH64`, and run on the AArch64 machine model. `machineAgrees` checks with
`MachineRun.machineAgrees` that the run ends with the events of the source reactor and keeps the
stack pointer within the link's stack bound and the instructions within the step bound, so the
model and the compiler agree with the source on each program. `scripts/test-a64.sh` runs the same executables under qemu.

`premisesHold` checks that the premises of `A64.SelectCorrect.Statement` about the build hold for
every function of every module of the programs, so the claim is not vacuous on them: selection
and the assembler accept the function, and its bytes patch for a placement of its callees.

Seeding a bug in the selector, such as giving the condition `hs` for an unsigned `<` in
`condOfBinOp` and `condOfCmp`, makes the guards on `countdown`, `bumper` and `multi` fail.
-/

@[expose] public section

namespace Millipede.Tests.A64Run

open Millipede.Tests.E2E

/-- The AArch64 machine for `MachineRun.runMachine`. -/
def machine (env : A64.MachEnv) : MachineRun.Machine A64.MachState :=
  { step := A64.step env, sp := fun state => ((state.regs .sp).map BitVec.toNat).getD 0,
    world := (·.world), exitStatus := (·.exitStatus) }

/-- Build a program for AArch64, load it and run it on the machine model with the oracle of the
source runs, giving the run and the build. -/
def machineRun (program : TestProgram) : Option (MachineRun.Run × Link.Build) := do
  let units ← (program.unitsFor A64.linuxToolchain).toOption
  let built ← (Link.linkUnits A64.linuxToolchain units program.entry).toOption
  let loaded ← (Loader.load .aarch64 loadConfig built.executable).toOption
  let env : A64.MachEnv := A64.machEnv zeroOracle loaded
  return (MachineRun.runMachine (machine env) 10000 (A64.startState loaded) loadConfig.stackTop 0,
    built)

/-- Whether the AArch64 model's run of a program agrees with the source reactor's. -/
def machineAgrees (program : TestProgram) : Bool :=
  MachineRun.machineAgrees program (machineRun program)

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
        | .ok asm => (Backend.patchedBytes testPlacement asm).isSome

#guard premisesHold countdownModule
#guard premisesHold helloModule
#guard premisesHold bumperModule
#guard premisesHold counterModule
#guard premisesHold twiceModule
#guard premisesHold multiModule

end Millipede.Tests.A64Run

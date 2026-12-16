module

public import Millipede.Tests.MachineRun
public import Millipede.Target.A64.ReactorRun
public import Millipede.Tests.NonVacuous
meta import Millipede.Tests.MachineRun
meta import Millipede.Target.A64.ReactorRun
meta import Millipede.Tests.NonVacuous

/-!
# The programs of the end-to-end test on the AArch64 model

Each program of `Tests.E2E.programs` is compiled for AArch64 Linux one module at a time from the
same Core modules as for x86-64, linked with the AArch64 reactor, loaded with the loader model
for `EM_AARCH64`, and run on the AArch64 machine model. `machineAgrees` checks with
`MachineRun.machineAgrees` that the run ends with the events of the source reactor and keeps the
stack pointer within the link's stack bound and the instructions within the step bound, so the
model and the compiler agree with the source on each program. `scripts/test-a64.sh` runs the same executables under qemu.

`reactorRuns` checks the runs `A64.reactorRun` proves on the real reactor of each program: the
prologue reaches the entry of `init` in the instructions `A64.reactorSteps` counts, with `sp` and
`x0` at the root, the root zero and the return address at the loop, and from the loop two steps
reach the entry of `step` and the jump after its return goes back to the loop.

`premisesHold` checks that the premises of `A64.select_correct` about the build hold for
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
  let loaded ← (Elf.load .aarch64 loadConfig built.executable).toOption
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

/-- Run the machine `count` steps. -/
def runSteps (env : A64.MachEnv) (count : Nat) (state : A64.MachState) : Option A64.MachState :=
  (List.range count).foldlM (fun state _ => A64.step env state) state

/-- Whether the reactor of a program runs as `A64.reactorRun` proves, from the state the loader
gives: the prologue and the call of `init`, then, from a state at the loop with `step` returned, the
call of `step` and the jump back. -/
def reactorRuns (program : TestProgram) : Bool := Option.isSome do
  let units ← (program.unitsFor A64.linuxToolchain).toOption
  let built ← (Link.linkUnits A64.linuxToolchain units program.entry).toOption
  let loaded ← (Elf.load .aarch64 loadConfig built.executable).toOption
  let env := A64.machEnv zeroOracle loaded
  let stub : ReactorStub :=
    { init := program.entry.init, step := program.entry.step, rootBytes := program.entry.root.size .w64 }
  let initAddr ← NonVacuous.linkedAddr built.objects stub.init
  let stepAddr ← NonVacuous.linkedAddr built.objects stub.step
  let startAddr ← NonVacuous.linkedAddr built.objects "_start"
  let asm ← (A64.assemble (A64.reactorInstrs stub)).toOption
  let call := (A64.prologue stub.rootBytes).length
  let at_ (i : Nat) : BitVec 64 := BitVec.ofNat 64 (startAddr + asm.offsets.getD i 0)
  let root : BitVec 64 := BitVec.ofNat 64 (loadConfig.stackTop - A64.reactorStack stub.rootBytes)
  guard (startAddr == loaded.entry && (A64.reactorSteps stub.rootBytes).1 == call + 1 &&
    (A64.reactorSteps stub.rootBytes).2 == 3 &&
    A64.target.labelIndex (A64.reactorInstrs stub) 0 == some (call + 1) && at_ (call + 2) == at_ (call + 1))
  -- the prologue and the call of `init`
  let entered ← runSteps env (A64.reactorSteps stub.rootBytes).1 (A64.startState loaded)
  guard (entered.pc == BitVec.ofNat 64 initAddr && entered.regs .sp == some root &&
    entered.regs .x0 == some root && entered.regs .x30 == some (at_ (call + 1)) &&
    entered.world == [] && entered.exitStatus == none &&
    entered.mem.readBytes root.toNat stub.rootBytes == List.replicate stub.rootBytes 0)
  -- the call of `step` from the loop, and the jump back after its return
  let calling ← runSteps env 2 { entered with pc := at_ (call + 1) }
  guard (calling.pc == BitVec.ofNat 64 stepAddr && calling.regs .sp == some root &&
    calling.regs .x0 == some root && calling.regs .x30 == some (at_ (call + 4)))
  let back ← runSteps env 1 { calling with pc := at_ (call + 4) }
  guard (back.pc == at_ (call + 1) && back.regs .sp == some root)

#guard reactorRuns countdown
#guard reactorRuns hello
#guard reactorRuns bumper
#guard reactorRuns multi

/-- A placement of a function at `0x10000` whose every callee is placed `0x1000` bytes on. -/
def testPlacement : Backend.Placement :=
  { codeBase := 0x10000, symbolAddr := fun _ => some 0x11000, symbolStack := fun _ => 16 }

/-- Whether the premises of `A64.select_correct` about the build hold for every function
of a module: it lowers, the backend accepts it, selection and the assembler accept it, and its
bytes patch for `testPlacement`. -/
def premisesHold (module : Core.Module) : Bool :=
  match Lower.lower .w64 module with
  | .error _ => false
  | .ok flat => flat.fns.all fun flatFn =>
    match Backend.runFn A64.regConv 64 (Linearize.fn flatFn) with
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

-- Register-offset selection emits `ldrIdx` and `strIdx` when the offset is zero and the scale
-- matches the width or is zero, and falls back to `addrIdx` otherwise.
#guard A64.selectLoadIdx (.reg .x3) .w8 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 0 ==
  [.ldrIdx .w8 .x3 .x0 .x1 true]
#guard A64.selectLoadIdx (.reg .x3) .w4 (.loc (.reg .x0)) (.loc (.reg .x1)) 0 0 ==
  [.ldrIdx .w4 .x3 .x0 .x1 false]
#guard A64.selectStoreIdx .w8 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 0 (.loc (.reg .x2)) ==
  [.strIdx .w8 .x2 .x0 .x1 true]
#guard !(A64.selectStoreIdx .w8 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 8 (.loc (.reg .x2))).any
  (fun | .strIdx .. => true | _ => false)
#guard !(A64.selectLoadIdx (.reg .x3) .w4 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 0).any
  (fun | .ldrIdx .. => true | _ => false)

/-- Run plain AArch64 instructions sequentially through `execBasic`. -/
def runBasic (state : A64.MachState) : List A64.Instr → Option A64.MachState
  | [] => some state
  | i :: rest => (A64.execBasic state state.pc i).bind (runBasic · rest)

/-- A machine state with writable memory at `0x7000` and base `x0`, index `x1` and value `x2`. -/
def idxTestState : A64.MachState :=
  { regs := fun
      | .x0 => some 0x7000 | .x1 => some 3 | .x2 => some 0x1122334455667788
      | .sp => some 0x8000 | _ => some 0,
    pc := 0, flags := A64.Flags.undefined,
    mem := { bytes := fun _ => 0, regions := [{ base := 0x7000, size := 0x1100, writable := true }] },
    world := [] }

#guard (runBasic idxTestState
    (A64.selectStoreIdx .w8 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 0 (.loc (.reg .x2)) ++
     A64.selectLoadIdx (.reg .x3) .w8 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 0)).bind
    (·.regs .x3) == some 0x1122334455667788
#guard (runBasic idxTestState
    (A64.selectStoreIdx .w4 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 8 (.imm 0xCAFEBABE) ++
     A64.selectLoadIdx (.reg .x4) .w4 (.loc (.reg .x0)) (.loc (.reg .x1)) 3 8)).bind
    (·.regs .x4) == some 0xCAFEBABE

end Millipede.Tests.A64Run

module

public import Millipede.Tests.MachineRun
public import Millipede.Target.RV64.SelectCorrect
meta import Millipede.Tests.MachineRun
meta import Millipede.Target.RV64.SelectCorrect

/-!
# The programs of the end-to-end test on the RISC-V 64 model

Each program of `Tests.E2E.programs` is compiled for RISC-V 64 Linux one module at a time from the
same Core modules as for x86-64, linked with the RISC-V reactor, loaded with the loader model for
`EM_RISCV`, and run on the RISC-V machine model. `machineAgrees` checks with
`MachineRun.machineAgrees` that the run ends with the events of the source reactor and keeps the
stack pointer within the link's stack bound and the instructions within the step bound, so the
model and the compiler agree with the source on each program. `scripts/test-rv64.sh` runs the
same executables under qemu.

`premisesHold` checks that the premises of `RV64.SelectCorrect.Statement` about the build hold
for every function of every module of the programs, so the claim is not vacuous on them. The
last guards run the selector's constants on the model, so a wrong sequence for any range of
constants fails them, and check that the field the linker writes for a call is the word the
encoder gives for `jal ra`.

Seeding a bug in the selector, such as swapping the operands of `sltu` for an unsigned `<` in
`binOpCode`, makes the guards on `countdown`, `bumper` and `multi` fail, and shifting by 12 bits
in place of 11 in `movImm` makes the guard on the constants fail.
-/

@[expose] public section

namespace Millipede.Tests.RV64Run

open Millipede.Tests.E2E

/-- The RISC-V machine for `MachineRun.runMachine`. -/
def machine (env : RV64.MachEnv) : MachineRun.Machine RV64.MachState :=
  { step := RV64.step env, sp := fun state => ((state.regs .sp).map BitVec.toNat).getD 0,
    world := (·.world), exitStatus := (·.exitStatus) }

/-- Build a program for RISC-V, load it and run it on the machine model with the oracle of the
source runs, giving the run and the build. -/
def machineRun (program : TestProgram) : Option (MachineRun.Run × Link.Build) := do
  let units ← (program.unitsFor RV64.linuxToolchain).toOption
  let built ← (Link.linkUnits RV64.linuxToolchain units program.entry).toOption
  let loaded ← (Loader.load .riscv64 loadConfig built.executable).toOption
  let env : RV64.MachEnv := RV64.machEnv zeroOracle loaded
  return (MachineRun.runMachine (machine env) 10000 (RV64.startState loaded) loadConfig.stackTop 0,
    built)

/-- Whether the RISC-V model's run of a program agrees with the source reactor's. -/
def machineAgrees (program : TestProgram) : Bool :=
  MachineRun.machineAgrees program (machineRun program)

#guard machineAgrees countdown
#guard machineAgrees hello
#guard machineAgrees bumper
#guard machineAgrees multi

/-- A placement of a function at `0x10000` whose every callee is placed `0x1000` bytes on. -/
def testPlacement : Backend.Placement :=
  { codeBase := 0x10000, symbolAddr := fun _ => some 0x11000, symbolStack := fun _ => 16 }

/-- Whether the premises of `RV64.SelectCorrect.Statement` about the build hold for every function
of a module: it lowers, the backend accepts it, selection and the assembler accept it, and its
bytes patch for `testPlacement`. -/
def premisesHold (module : Core.Module) : Bool :=
  match Lower.lower .w64 module with
  | .error _ => false
  | .ok flat => flat.fns.all fun flatFn =>
    match Backend.runFn RV64.regConv (Linearize.fn flatFn) with
    | .error _ => false
    | .ok allocated =>
      match RV64.select allocated with
      | .error _ => false
      | .ok instrs =>
        match RV64.assemble instrs with
        | .error _ => false
        | .ok asm => (Backend.patchedBytes testPlacement asm).isSome

#guard premisesHold countdownModule
#guard premisesHold helloModule
#guard premisesHold bumperModule
#guard premisesHold counterModule
#guard premisesHold twiceModule
#guard premisesHold multiModule

/-- A function whose data block alone takes `2^63` bytes. Selection refuses a function whose frame
and parameter words reach `2^63` bytes, where the caller's stack words of the parameters would wrap
around memory onto the callee's spill slots. RISC-V checks no frame size of its own, so dropping
the check from `Backend.SelKit.select` makes the guard below fail. -/
def huge : Lin.Fn (Lin.Loc RV64.Reg) :=
  { name := "huge", params := [.reg .a0], results := 0, dataBytes := 2 ^ 63, stackSlots := 0,
    code := [.ret []] }

#guard match RV64.select huge with
  | .error message => message.endsWith "wrap around memory"
  | .ok _ => false

/-! ## Constants -/

/-- The value `RV64.movImm` leaves in `a0` when run on the model from a state whose `a0` is
undefined, or `none` when a step is stuck. -/
def movImmValue (value : Nat) : Option (BitVec 64) := do
  let env : RV64.MachEnv := { code := [], syscalls := SyscallSpec.linux, oracle := zeroOracle }
  let start : RV64.MachState :=
    { regs := fun _ => none, pc := 0, mem := { bytes := fun _ => 0, regions := [] }, world := [] }
  let final ← (RV64.movImm .a0 value).foldlM (init := start) fun state instr =>
    RV64.execPlain env state 0 instr
  final.get .a0

/-- Constants at the edges of each way `movImm` builds one. -/
def constants : List Nat :=
  [0, 1, 2047, 2048, 4095, 4096, 0x7ffff7ff, 0x7ffff800, 0x7fffffff, 0x80000000, 0xffffffff,
   0x100000000, 0x123456789abcdef0, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 2048, 2 ^ 64 - 2049,
   2 ^ 64 - 2 ^ 31, 2 ^ 64 - 2 ^ 31 - 1, 0xfedcba9876543210, 0x8000000000000001, 2 ^ 64 + 5]

#guard constants.all fun value => movImmValue value == some (BitVec.ofNat 64 value)
#guard constants.all fun value => (RV64.movImm .a0 value).length ≤ 11

/-! ## The call relocation -/

/-- Whether the field the linker writes for a `jal` relocation reaching `offset` bytes away is
the word the encoder gives for `jal ra` with that offset. -/
def callFieldAgrees (offset : Int) : Bool :=
  let request : Linker.FieldRequest :=
    { kind := .jal, target := (0x200000 + offset).toNat, place := 0x200000, addend := 0 }
  match Linker.relocField request true, RV64.encodeBytes (.jalRel .ra offset) with
  | .ok field, some bytes => field == bytes
  | _, _ => false

#guard [0, 4, -4, 2046, -2048, 0x7fffe, 0xffffe, -0x100000, 0x12344, -0x56788].all callFieldAgrees

end Millipede.Tests.RV64Run

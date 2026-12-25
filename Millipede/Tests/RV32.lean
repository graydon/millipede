module

public import Millipede.Target.RV32.LinkFacts
meta import Millipede.Target.RV32.LinkFacts

/-!
# Tests for RISC-V 32

Checks the RV32IM selector, assembler, linker relocation, frame-size guard, and `SelProof`
theorem (`RV32.select_correct` and `RV32.link_facts`).
-/

@[expose] public section

namespace Millipede.Tests.RV32Run

/-- A placement of a function at `0x10000` whose every callee is placed `0x1000` bytes on. -/
def testPlacement : Backend.Placement :=
  { codeBase := 0x10000, symbolAddr := fun _ => some 0x11000, symbolStack := fun _ => 16 }

/-- A sample Lin function exercising arithmetic, `rol32`, frame address, store, load,
and conditional branch. -/
def sampleLinFn : Lin.Fn Nat :=
  { name := "sample32",
    params := [0, 1],
    results := 1,
    dataBytes := 8,
    stackSlots := 0,
    code := [
      .bin 2 .add (.loc 0) (.loc 1),
      .bin 3 .rol32 (.loc 2) (.imm 5),
      .frameAddr 4 0,
      .store .w4 (.loc 4) 0 (.loc 3),
      .load 5 .w4 (.loc 4) 0,
      .jnz (.loc 5) 1,
      .ret [(.imm 0)],
      .label 1,
      .ret [(.loc 5)]
    ] }

/-- Whether `sampleLinFn` allocates, selects, assembles, and patches on RV32. -/
def sampleSelectOk : Bool :=
  match Backend.runFn RV32.regConv 32 sampleLinFn with
  | .error _ => false
  | .ok allocated =>
    match RV32.select allocated with
    | .error _ => false
    | .ok instrs =>
      match RV32.assemble instrs with
      | .error _ => false
      | .ok asm => (Backend.patchedBytes testPlacement asm).isSome

#guard sampleSelectOk

/-- Selection refuses an 8-byte load or store on RV32. -/
def w8LoadFn : Lin.Fn (Lin.Loc RV32.Reg) :=
  { name := "w8load", params := [.reg .a0], results := 1, dataBytes := 0, stackSlots := 0,
    code := [.load (.reg .a0) .w8 (.loc (.reg .a0)) 0, .ret [.loc (.reg .a0)]] }

#guard match RV32.select w8LoadFn with
  | .error _ => true
  | .ok _ => false

/-- A function whose data block alone takes `2^31` bytes. Selection refuses a function whose frame
and parameter words reach `2^31` bytes, where the caller's stack words of the parameters would wrap
around memory onto the callee's spill slots. -/
def huge : Lin.Fn (Lin.Loc RV32.Reg) :=
  { name := "huge", params := [.reg .a0], results := 0, dataBytes := 2 ^ 31, stackSlots := 0,
    code := [.ret []] }

#guard match RV32.select huge with
  | .error message => message.endsWith "wrap around memory"
  | .ok _ => false

/-! ## Constants -/

/-- The value `RV32.movImm` leaves in `a0` when run on the model from a state whose `a0` is
undefined, or `none` when a step is stuck. -/
def movImmValue (value : Nat) : Option (BitVec 32) := do
  let env : RV32.MachEnv :=
    { code := [], cEntries := [], syscalls := SyscallSpec.linux, oracle := fun _ _ => default }
  let start : RV32.MachState :=
    { regs := fun _ => none, pc := 0, mem := { bytes := fun _ => 0, regions := [] }, world := [] }
  let final ← (RV32.movImm .a0 value).foldlM (init := start) fun state instr =>
    RV32.execPlain env state 0 instr
  final.get .a0

/-- Constants at the edges of each way `movImm` builds one. -/
def constants : List Nat :=
  [0, 1, 2047, 2048, 4095, 4096, 0x7ffff7ff, 0x7ffff800, 0x7fffffff, 0x80000000, 0xffffffff,
   0x12345678, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32 - 2048, 2 ^ 32 - 2049,
   0x80000001, 2 ^ 32 + 5]

#guard constants.all fun value => movImmValue value == some (BitVec.ofNat 32 value)
#guard constants.all fun value => (RV32.movImm .a0 value).length ≤ 5

/-! ## The call relocation -/

/-- Whether the field the linker writes for a `jal` relocation reaching `offset` bytes away is
the word the encoder gives for `jal ra` with that offset. -/
def callFieldAgrees (offset : Int) : Bool :=
  let request : Linker.FieldRequest :=
    { kind := .jal, target := (0x200000 + offset).toNat, place := 0x200000, addend := 0 }
  match Linker.relocField request true, RV32.encodeBytes (.jalRel .ra offset) with
  | .ok field, some bytes => field == bytes
  | _, _ => false

#guard [0, 4, -4, 2046, -2048, 0x7fffe, 0xffffe, -0x100000, 0x12344, -0x56788].all callFieldAgrees

/-! ## Selection and link facts -/

example : RV32.target.SelectCorrect := RV32.select_correct
example : RV32.link.Facts := RV32.link_facts

end Millipede.Tests.RV32Run

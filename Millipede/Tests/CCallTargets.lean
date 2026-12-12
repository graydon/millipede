module

public import Millipede.Target.A64.SelProof
public import Millipede.Target.RV64.SelProof
meta import Millipede.Target.A64.SelProof
meta import Millipede.Target.RV64.SelProof

/-!
# A call of C on the AArch64 and RISC-V machine models

A sample function that calls the C function `c_take10` with ten words, eight in the argument
registers and two on the stack, selected, assembled and patched for each target, placed in the
memory of a machine whose `c_take10` is a C entry that `CEntry.ofSig` makes, and run from an entry
under the target's convention until it returns. The oracle answers the sum of the argument words
plus 1000. A check passes when the machine's return has the stack pointer and the kept registers
of the entry, the result in the first result register, and as its world the one event that the call
of the oracle makes with the ten words in order. The function keeps its parameter in a callee-saved
register across the call, so a machine that does not keep the callee-saved registers fails.

The checks are non-vacuous: an entry of nine argument words changes the outcome, and an entry whose
result goes through a hidden pointer is no entry on either target. `scripts/test-abi.sh` runs the same shapes of call
against gcc-compiled C under qemu.
-/

@[expose] public section

namespace Millipede.Tests.CCallTargets

open Millipede.Backend (Placement SelTarget patchedBytes)
open Millipede.Lin (Loc Operand Instr Fn)

/-- `mp_call10(x) = c_take10(x + 1, …, x + 10) + x`, from the registers `args`, the first eight
argument registers of a target, and its callee-saved register `keep`, which holds `x` across the
call. The ninth and tenth words are in stack slots. -/
def call10 {R : Type} (args : List R) (keep : R) : Fn (Loc R) where
  name := "mp_call10"
  params := [.reg keep]
  results := 1
  dataBytes := 0
  stackSlots := 2
  code :=
    (args.zipIdx.map fun (r, i) => Instr.bin (.reg r) .add (.loc (.reg keep)) (.imm (i + 1))) ++
    [.bin (.stack 0) .add (.loc (.reg keep)) (.imm 9), .bin (.stack 1) .add (.loc (.reg keep)) (.imm 10),
     .call "c_take10" (args.map (fun r => .loc (.reg r)) ++ [.loc (.stack 0), .loc (.stack 1)])
       [.reg (args.headD keep)],
     .bin (.reg (args.headD keep)) .add (.loc (.reg (args.headD keep))) (.loc (.reg keep)),
     .ret [.loc (.reg (args.headD keep))]]

/-- Where the sample places its code and `c_take10`. -/
def placement : Placement :=
  { codeBase := 0x1000, symbolAddr := fun sym => if sym == "c_take10" then some 0x5000 else none,
    symbolStack := fun _ => 64 }

/-- The oracle: every extern call answers the sum of its argument words plus 1000. -/
def oracle : Oracle := fun _ call => { result := call.args.foldl (· + ·) 1000, bytesOut := [] }

/-- The signature of `c_take10`, ten words in and one word out. -/
def take10Sig : Core.Sig := ⟨List.replicate 10 .u64, .u64⟩

/-- The signature of a C function whose result of three words goes through a hidden pointer. -/
def hiddenSig : Core.Sig := ⟨[.u64], .struct (Core.TyList.ofList [.u64, .u64, .u64]) false⟩

/-- The C entry of `c_take10` that `CEntry.ofSig` makes. -/
def take10 : Option CEntry := (CEntry.ofSig 0x5000 "c_take10" take10Sig).toOption

/-- The stack pointer at entry, a multiple of 16, and the return address. -/
def entrySp : BitVec 64 := 0x7F00
@[inherit_doc entrySp] def retAddr : BitVec 64 := 0x9998

/-- The machine memory at entry: the code, and the writable stack. -/
def entryMem (bytes : List UInt8) : Memory :=
  { bytes := fun a => if 0x1000 ≤ a ∧ a < 0x1000 + bytes.length then bytes.getD (a - 0x1000) 0 else 0,
    regions := [{ base := 0x1000, size := bytes.length, writable := false },
                { base := 0x7000, size := 0x1100, writable := true }] }

/-- Step the machine until its next address is `retAddr`, at most `fuel` steps. -/
def runToReturn (t : SelTarget) (env : t.Env) : Nat → t.State → Option t.State
  | 0, _ => none
  | fuel + 1, state => if t.pc state = retAddr then some state else (t.step env state).bind (runToReturn t env fuel)

/-- The value the sample returns for `x`. -/
def expected (x : Nat) : Nat := (List.range 10).foldl (fun sum i => sum + x + i + 1) 1000 + x

/-- The world the call leaves: one event, the call of the oracle with the ten words in order. -/
def expectedWorld (x : Nat) : World :=
  (World.callExtern oracle []
    { name := .cfn "c_take10", args := (List.range 10).map (fun i => x + i + 1), bytesIn := [] }).world

/-- Whether the sample, selected for `t`, run from the entry state `entry` on the memory of `bytes`
with the entry `take` for `c_take10`, returns as the model says: the stack pointer and the kept
registers as at entry, `expected x` in the first result register, and `expectedWorld x`. -/
def holds (t : SelTarget) (mkEnv : List UInt8 → CEntry → t.Env)
    (mkEntry : List UInt8 → BitVec 64 → t.State) (fn : Fn (Loc t.Reg)) (take : Option CEntry)
    (x : Nat) : Bool :=
  match take, t.kit.select fn >>= t.assemble with
  | some take, .ok asm =>
    match t.patch placement asm with
    | none => false
    | some bytes =>
      let entry := mkEntry bytes (BitVec.ofNat 64 x)
      match runToReturn t (mkEnv bytes take) 400 entry with
      | none => false
      | some final =>
        t.regs final t.sp == t.regs entry t.sp &&
          t.keptRegs.all (fun r => t.regs final r == t.regs entry r) &&
          (t.kit.conv.results[0]?.bind (t.regs final)) == some (BitVec.ofNat 64 (expected x)) &&
          t.world final == expectedWorld x && t.exitStatus final == none
  | _, _ => false

/-! ## AArch64 -/

/-- The AArch64 machine of the sample. -/
def a64Env (bytes : List UInt8) (take : CEntry) : A64.MachEnv :=
  { code := [{ base := 0x1000, size := bytes.length, writable := false }], cEntries := [take],
    syscalls := SyscallSpec.linux, oracle }

/-- The entry state: `x` in `x0`, the return address in `x30`, every other register defined. -/
def a64Entry (bytes : List UInt8) (x : BitVec 64) : A64.MachState :=
  { regs := fun r =>
      if r = .sp then some entrySp else if r = .x0 then some x else if r = .x30 then some retAddr
      else some (BitVec.ofNat 64 (0x5000 + r.num)),
    pc := BitVec.ofNat 64 placement.codeBase, flags := A64.Flags.undefined, mem := entryMem bytes,
    world := [] }

/-- The sample for AArch64, with `x19` holding `x` across the call. -/
def a64Fn : Fn (Loc A64.Reg) := call10 A64.cArgRegs .x19

-- the sample returns as the model says, for several words
#guard [0, 1, 0xFFFFFFFFFFFFFFF0].all fun x => holds A64.target (fun b e => a64Env b e) a64Entry a64Fn take10 x

-- the ten words are read in order, so an entry that reads nine does not match the events
#guard !holds A64.target (fun b e => a64Env b { e with arity := 9 }) a64Entry a64Fn take10 5

-- an entry whose result goes through a hidden pointer is no entry on this target
#guard (CEntry.ofSig 0x5000 "c_hidden" hiddenSig).toOption.map
  (fun e => (a64Env [] e).cEntryAt 0x5000 |>.isNone) == some true
#guard (CEntry.ofSig 0x5000 "c_take10" take10Sig).toOption.map
  (fun e => (a64Env [] e).cEntryAt 0x5000 |>.isSome) == some true

/-! ## RISC-V 64 -/

/-- The RISC-V machine of the sample. -/
def rv64Env (bytes : List UInt8) (take : CEntry) : RV64.MachEnv :=
  { code := [{ base := 0x1000, size := bytes.length, writable := false }], cEntries := [take],
    syscalls := SyscallSpec.linux, oracle }

/-- The entry state: `x` in `a0`, the return address in `ra`, every other register defined. -/
def rv64Entry (bytes : List UInt8) (x : BitVec 64) : RV64.MachState :=
  { regs := fun r =>
      if r = .sp then some entrySp else if r = .a0 then some x else if r = .ra then some retAddr
      else some (BitVec.ofNat 64 (0x5000 + r.num)),
    pc := BitVec.ofNat 64 placement.codeBase, mem := entryMem bytes, world := [] }

/-- The sample for RISC-V, with `s1` holding `x` across the call. -/
def rv64Fn : Fn (Loc RV64.Reg) := call10 RV64.cArgRegs .s1

-- the sample returns as the model says, for several words
#guard [0, 1, 0xFFFFFFFFFFFFFFF0].all fun x => holds RV64.target (fun b e => rv64Env b e) rv64Entry rv64Fn take10 x

-- the ten words are read in order, so an entry that reads nine does not match the events
#guard !holds RV64.target (fun b e => rv64Env b { e with arity := 9 }) rv64Entry rv64Fn take10 5

-- an entry whose result goes through a hidden pointer is no entry on this target
#guard (CEntry.ofSig 0x5000 "c_hidden" hiddenSig).toOption.map
  (fun e => (rv64Env [] e).cEntryAt 0x5000 |>.isNone) == some true
#guard (CEntry.ofSig 0x5000 "c_take10" take10Sig).toOption.map
  (fun e => (rv64Env [] e).cEntryAt 0x5000 |>.isSome) == some true

end Millipede.Tests.CCallTargets

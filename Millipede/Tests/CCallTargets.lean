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

A second sample calls `c_hidden`, whose result of three words goes through a hidden pointer into
the caller's frame, and returns the second word plus its parameter. A check passes when the call
places the pointer where the target's convention passes it, `x8` on AArch64 and `a0` on RISC-V,
so the entry writes the words into the frame, and the function returns without reading the pointer
back, which neither convention gives.

The checks are non-vacuous: an entry of nine argument words changes the outcome, and the second
sample selected without its list of such calls, so under the word convention, fails on both
targets. `scripts/test-abi.sh` runs the same shapes of call against gcc-compiled C under qemu.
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

/-- Where the samples place their code and their C function, `c_take10` or `c_hidden`. -/
def placement : Placement :=
  { codeBase := 0x1000,
    symbolAddr := fun sym => if sym == "c_take10" || sym == "c_hidden" then some 0x5000 else none,
    symbolStack := fun _ => 64 }

/-- The oracle: every extern call answers the sum of its argument words plus 1000. -/
def oracle : Oracle := fun _ call => { result := call.args.foldl (· + ·) 1000, bytesOut := [] }

/-- The signature of `c_take10`, ten words in and one word out. -/
def take10Sig : Core.Sig := ⟨List.replicate 10 .u64, .u64⟩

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

/-- `mp_hidden3(x)` calls `c_hidden(&block, x)`, whose three result words go through the hidden
pointer `&block` into its data block, and returns the second word plus `x`. It computes the
pointer in `scratch` and again after the call, so the call's result location is dead; `keep`
holds `x` across the call. With `listed` false the function does not list `c_hidden` as such a
call, so selection calls it under the word convention. -/
def hidden3 {R : Type} (scratch keep : R) (listed : Bool) : Fn (Loc R) where
  name := "mp_hidden3"
  params := [.reg keep]
  results := 1
  dataBytes := 24
  stackSlots := 0
  code :=
    [.frameAddr (.reg scratch) 0,
     .call "c_hidden" [.loc (.reg scratch), .loc (.reg keep)] [.reg scratch],
     .frameAddr (.reg scratch) 0,
     .load (.reg scratch) .w8 (.loc (.reg scratch)) 8,
     .bin (.reg scratch) .add (.loc (.reg scratch)) (.loc (.reg keep)),
     .ret [.loc (.reg scratch)]]
  hiddenCalls := if listed then ["c_hidden"] else []

/-- The signature of `c_hidden`: a word in, and three words out through a hidden pointer. -/
def hiddenSig : Core.Sig := ⟨[.u64], .struct (Core.TyList.ofList [.u64, .u64, .u64]) false⟩

/-- The C entry of `c_hidden` that `CEntry.ofSig` makes. -/
def hiddenEntry : Option CEntry := (CEntry.ofSig 0x5000 "c_hidden" hiddenSig).toOption

/-- The oracle of `c_hidden`: the three words `x + 1`, `x + 2` and `x + 3` for the word `x`, the
only word of the call that is no address. -/
def hiddenOracle : Oracle := fun _ call =>
  { result := 0,
    bytesOut := (List.range 3).flatMap fun k =>
      (List.range 8).map fun j => UInt8.ofNat ((call.args.foldl (· + ·) 0 + k + 1) / 256 ^ j) }

/-- Whether `mp_hidden3`, selected for `t`, run from the entry state `entry` with the C entry
`c_hidden`, returns `2 x + 2` with the stack pointer and the kept registers as at entry. -/
def hiddenHolds (t : SelTarget) (mkEnv : List UInt8 → CEntry → t.Env)
    (mkEntry : List UInt8 → BitVec 64 → t.State) (fn : Fn (Loc t.Reg)) (x : Nat) : Bool :=
  match hiddenEntry, t.kit.select fn >>= t.assemble with
  | some entry, .ok asm =>
    match t.patch placement asm with
    | none => false
    | some bytes =>
      let start := mkEntry bytes (BitVec.ofNat 64 x)
      match runToReturn t (mkEnv bytes entry) 100 start with
      | none => false
      | some final =>
        t.regs final t.sp == t.regs start t.sp &&
          t.keptRegs.all (fun r => t.regs final r == t.regs start r) &&
          (t.kit.conv.results[0]?.bind (t.regs final)) == some (BitVec.ofNat 64 (2 * x + 2)) &&
          (t.world final).length == 1 && t.exitStatus final == none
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

-- a call of C through a hidden pointer passes it in `x8`, and under the word convention fails
#guard [0, 7, 0xFFFFFFFFFFFFFFF0].all fun x =>
  hiddenHolds A64.target (fun b e => { a64Env b e with oracle := hiddenOracle }) a64Entry
    (hidden3 .x0 .x19 true) x
#guard !hiddenHolds A64.target (fun b e => { a64Env b e with oracle := hiddenOracle }) a64Entry
  (hidden3 .x0 .x19 false) 7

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

-- a call of C through a hidden pointer passes it in `a0` and does not read it back, and under
-- the word convention, which reads it back, fails
#guard [0, 7, 0xFFFFFFFFFFFFFFF0].all fun x =>
  hiddenHolds RV64.target (fun b e => { rv64Env b e with oracle := hiddenOracle }) rv64Entry
    (hidden3 .a1 .s1 true) x
#guard !hiddenHolds RV64.target (fun b e => { rv64Env b e with oracle := hiddenOracle }) rv64Entry
  (hidden3 .a1 .s1 false) 7

end Millipede.Tests.CCallTargets

module

public import Millipede.Target.RV32.Decode
public import Millipede.Target.RV64.Exec

@[expose] public section

/-!
# RV32 machine state and execution

The register file `Regs` holds the 32 integer registers as one map `x : Reg → UInt32` together
with the program counter `pc`. Every register is a `UInt32`, so a value never exceeds 32 bits, and
the shared interface sees each register zero-extended to 64 bits. Register `x0` reads as zero
through `Regs.get`, and `Regs.set` discards a write to it. Under RV32E the registers `x16` to `x31`
stay in the file, but no valid instruction names them.

The function `exec trap i len s` executes instruction `i` at `s.regs.pc` and returns `none` on a
fault. It follows the RV64 model at 32 bits. A shift takes its amount modulo 32, `mulh`, `mulhsu`
and `mulhu` give the high 32 bits of the 64-bit product, and division never traps: dividing by
zero gives all ones for `div` and `divu` and the dividend for `rem` and `remu`, and dividing the
most negative value by `-1` gives the dividend for `div` and zero for `rem`. `lui` places its
immediate in the upper 20 bits, and `auipc` adds that value to `pc`.

Addresses are computed modulo 2³² and zero-extended to the 64-bit addresses of `Memory`. Loads and
stores are little-endian, need readable or writable pages and may be misaligned, `lb` and `lh`
sign-extend and `lbu` and `lhu` zero-extend. An instruction whose access width RV32 lacks faults,
although no such instruction decodes. A jump or a taken branch faults when its target is not a
multiple of 4, and so does an instruction at a `pc` that is not a multiple of 4. `jalr` clears
bit 0 of its target and reads its base before it writes the link register. `ecall` hands the
state to `trap` and continues at `pc + 4`.
-/

namespace Millipede.RV32

open Millipede.RV64 (Reg AluOp MulOp ImmOp ShOp BrCond Width)

/-- The register file, which holds `x0` to `x31` and `pc`. -/
structure Regs where
  x : Reg → UInt32
  pc : UInt32

namespace Regs

/-- Read register `k`, where `x0` is zero. -/
def get (r : Regs) (k : Reg) : UInt32 := if k = 0 then 0 else r.x k

/-- Write register `k`, where a write to `x0` is discarded. -/
def set (r : Regs) (k : Reg) (v : UInt32) : Regs :=
  if k = 0 then r else { r with x := fun k' => if k' = k then v else r.x k' }

@[simp] theorem set_pc (r : Regs) (k : Reg) (v : UInt32) : (r.set k v).pc = r.pc := by
  unfold set; split <;> rfl

theorem set_x (r : Regs) (k k' : Reg) (v : UInt32) :
    (r.set k v).x k' = if k ≠ 0 ∧ k' = k then v else r.x k' := by
  unfold set; split <;> simp_all

@[simp] theorem get_set (r : Regs) (k k' : Reg) (v : UInt32) :
    (r.set k v).get k' = if k' ≠ 0 ∧ k' = k then v else r.get k' := by
  unfold get set; split <;> split <;> simp_all <;> grind

@[simp] theorem get_zero (r : Regs) : r.get 0 = 0 := rfl

end Regs

/-- The RV32 machine state. -/
abbrev State := MState Regs

/-- Sign-extend a field to 32 bits. -/
def sext {n : Nat} (x : BitVec n) : UInt32 := UInt32.ofBitVec (x.signExtend 32)

/-- The register-register operations at 32 bits. A shift takes the amount modulo 32, and the
comparisons give 1 or 0. -/
def eval : AluOp → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< (b % 32)
  | .slt, a, b => if a.toBitVec.slt b.toBitVec then 1 else 0
  | .sltu, a, b => if a < b then 1 else 0
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> (b % 32)
  | .sra, a, b => UInt32.ofBitVec (a.toBitVec.sshiftRight (b % 32).toNat)
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

/-- The high 32 bits of the 64-bit product of `a` and `b`, each read as signed when its flag is
set. -/
def mulHigh (sa sb : Bool) (a b : UInt32) : UInt32 :=
  let ext (s : Bool) (v : UInt32) : BitVec 64 :=
    if s then v.toBitVec.signExtend 64 else v.toBitVec.setWidth 64
  UInt32.ofBitVec ((ext sa a * ext sb b).extractLsb' 32 32)

/-- The operations of the M extension at 32 bits, which never trap. -/
def mulEval : MulOp → UInt32 → UInt32 → UInt32
  | .mul, a, b => a * b
  | .mulh, a, b => mulHigh true true a b
  | .mulhsu, a, b => mulHigh true false a b
  | .mulhu, a, b => mulHigh false false a b
  | .div, a, b => if b = 0 then 0xFFFFFFFF else UInt32.ofBitVec (a.toBitVec.sdiv b.toBitVec)
  | .divu, a, b => if b = 0 then 0xFFFFFFFF else a / b
  | .rem, a, b => UInt32.ofBitVec (a.toBitVec.srem b.toBitVec)
  | .remu, a, b => a % b

/-- Whether a branch condition holds of the two source values. -/
def holds : BrCond → UInt32 → UInt32 → Bool
  | .beq, a, b => a == b
  | .bne, a, b => a != b
  | .blt, a, b => a.toBitVec.slt b.toBitVec
  | .bge, a, b => !a.toBitVec.slt b.toBitVec
  | .bltu, a, b => decide (a < b)
  | .bgeu, a, b => decide (b ≤ a)

/-- A loaded value of this width, sign-extended to 32 bits. -/
def sextLoad (wd : Width) (v : UInt32) : UInt32 :=
  match wd with
  | .b => sext (v.toBitVec.setWidth 8)
  | .h => sext (v.toBitVec.setWidth 16)
  | _ => v

/-- The value of `lui` with immediate `imm`, which is `imm << 12`. -/
def upper (imm : BitVec 20) : UInt32 := UInt32.ofBitVec (imm ++ (0 : BitVec 12))

/-- Replace the registers by `r` with `pc := a`, keeping memory and world. -/
def State.goto (s : State) (r : Regs) (a : UInt32) : State := { s with regs := { r with pc := a } }

/-- Jump to `t` with the registers `r`, which faults unless `t` is a multiple of 4. -/
def State.jump (s : State) (r : Regs) (t : UInt32) : Option State :=
  if t % 4 = 0 then some (s.goto r t) else none

theorem State.jump_eq_some {s s' : State} {r : Regs} {t : UInt32} :
    s.jump r t = some s' ↔ t % 4 = 0 ∧ s.goto r t = s' := by
  unfold State.jump; split <;> simp_all

/-- Execute instruction `i`, with `none` for a fault. -/
def exec (trap : State → Option State) (i : Instr) (_len : Nat) (s : State) : Option State :=
  let r := s.regs
  let next := r.pc + 4
  let fin (r' : Regs) : Option State := some (s.goto r' next)
  if r.pc % 4 ≠ 0 ∨ i.widthOk = false then none else
  match i with
  | .lui d imm => fin (r.set d (upper imm))
  | .auipc d imm => fin (r.set d (r.pc + upper imm))
  | .opImm o d a imm => fin (r.set d (eval o.alu (r.get a) (sext imm)))
  | .shImm o d a sh => fin (r.set d (eval o.alu (r.get a) sh.toNat.toUInt32))
  | .op o d a b => fin (r.set d (eval o (r.get a) (r.get b)))
  | .mop o d a b => fin (r.set d (mulEval o (r.get a) (r.get b)))
  | .load wd u d a imm =>
    (s.mem.readWord (r.get a + sext imm).toUInt64 wd.bytes).bind fun v =>
      fin (r.set d (if u then v.toUInt32 else sextLoad wd v.toUInt32))
  | .store wd t a imm =>
    (s.mem.writeWord (r.get a + sext imm).toUInt64 wd.bytes (r.get t).toUInt64).map fun m =>
      { s.goto r next with mem := m }
  | .jal d imm => s.jump (r.set d next) (r.pc + (sext imm <<< 1))
  | .jalr d a imm => s.jump (r.set d next) ((r.get a + sext imm) &&& ~~~1)
  | .branch c a b imm =>
    s.jump r (if holds c (r.get a) (r.get b) then r.pc + (sext imm <<< 1) else next)
  | .ecall => (trap s).map fun s' => s'.goto s'.regs next

end Millipede.RV32

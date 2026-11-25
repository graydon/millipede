module

public import Millipede.Target.RV64.Decode
public import Millipede.Target.Machine

@[expose] public section

/-!
# RV64 machine state and execution

The register file `Regs` holds the 32 integer registers as one map `x : Reg → UInt64` together
with the program counter `pc`. Register `x0` reads as zero through `Regs.get`, and `Regs.set`
discards a write to it, so no instruction changes the stored value of `x0`. A machine state adds
the shared memory and world of `MState`.

The function `exec trap i len s` executes instruction `i` at `s.regs.pc` and returns `none` on a
fault. Every instruction is 4 bytes, so the fall-through address is `pc + 4` whatever `len` says.
Arithmetic follows the unprivileged specification. A shift takes its amount modulo 64, `slt` and
`slti` compare as signed numbers and `sltu` and `sltiu` as unsigned ones, after the immediate is
sign-extended. Division never traps: dividing by zero gives all ones for `div` and `divu` and the
dividend for `rem` and `remu`, and dividing the most negative value by `-1` gives the dividend for
`div` and zero for `rem`.

Loads and stores are little-endian, need readable or writable pages, and `lb`, `lh` and `lw`
sign-extend while `lbu`, `lhu` and `lwu` zero-extend. Addresses wrap modulo 2⁶⁴, and no loader
model maps a page outside the 38-bit user space of the smallest Linux configuration, so an access
beyond it is refused as unmapped. A misaligned load or store is allowed, since Linux completes
such accesses from user code, in hardware or by emulating them in the kernel.

A jump or a taken branch faults when its target is not a multiple of 4, which is the instruction
address check of a machine without compressed instructions, and so does an instruction at a `pc`
that is not a multiple of 4, so a branch that is not taken never faults. `jalr` clears bit 0 of its target first, and it reads its base
before it writes the link register. `ecall` hands the state to `trap` and continues at `pc + 4`.
Linux takes the call number in `a7` and the arguments in `a0` to `a5`, returns the result in
`a0` and preserves every other register.

The model leaves out every instruction outside the subset, which does not decode, as well as
privilege levels, the control and status registers, `fence`, the atomic extension and memory
ordering, since a program runs as one thread.
-/

namespace Millipede.RV64

/-- The register file, which holds `x0` to `x31` and `pc`. -/
structure Regs where
  x : Reg → UInt64
  pc : UInt64

namespace Regs

/-- Read register `k`, where `x0` is zero. -/
def get (r : Regs) (k : Reg) : UInt64 := if k = 0 then 0 else r.x k

/-- Write register `k`, where a write to `x0` is discarded. -/
def set (r : Regs) (k : Reg) (v : UInt64) : Regs :=
  if k = 0 then r else { r with x := fun k' => if k' = k then v else r.x k' }

@[simp] theorem set_pc (r : Regs) (k : Reg) (v : UInt64) : (r.set k v).pc = r.pc := by
  unfold set; split <;> rfl

theorem set_x (r : Regs) (k k' : Reg) (v : UInt64) :
    (r.set k v).x k' = if k ≠ 0 ∧ k' = k then v else r.x k' := by
  unfold set; split <;> simp_all

@[simp] theorem get_set (r : Regs) (k k' : Reg) (v : UInt64) :
    (r.set k v).get k' = if k' ≠ 0 ∧ k' = k then v else r.get k' := by
  unfold get set; split <;> split <;> simp_all <;> grind

@[simp] theorem get_zero (r : Regs) : r.get 0 = 0 := rfl

end Regs

/-- The RV64 machine state. -/
abbrev State := MState Regs

/-- Sign-extend a field to 64 bits. -/
def sext {n : Nat} (x : BitVec n) : UInt64 := UInt64.ofBitVec (x.signExtend 64)

/-- The register-register operations on the two source values. A shift takes the amount
modulo 64, and the comparisons give 1 or 0. -/
def AluOp.eval : AluOp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< (b % 64)
  | .slt, a, b => if a.toBitVec.slt b.toBitVec then 1 else 0
  | .sltu, a, b => if a < b then 1 else 0
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> (b % 64)
  | .sra, a, b => UInt64.ofBitVec (a.toBitVec.sshiftRight (b % 64).toNat)
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

/-- The register operation that an immediate operation performs on the sign-extended
immediate. -/
def ImmOp.alu : ImmOp → AluOp
  | .addi => .add | .slti => .slt | .sltiu => .sltu | .xori => .xor | .ori => .or | .andi => .and

/-- The register shift that an immediate shift performs. -/
def ShOp.alu : ShOp → AluOp
  | .slli => .sll | .srli => .srl | .srai => .sra

/-- The high 64 bits of the 128-bit product of `a` and `b`, each read as signed when its flag is
set. -/
def mulHigh (sa sb : Bool) (a b : UInt64) : UInt64 :=
  let ext (s : Bool) (v : UInt64) : BitVec 128 :=
    if s then v.toBitVec.signExtend 128 else v.toBitVec.setWidth 128
  UInt64.ofBitVec ((ext sa a * ext sb b).extractLsb' 64 64)

/-- The operations of the M extension, which never trap. -/
def MulOp.eval : MulOp → UInt64 → UInt64 → UInt64
  | .mul, a, b => a * b
  | .mulh, a, b => mulHigh true true a b
  | .mulhsu, a, b => mulHigh true false a b
  | .mulhu, a, b => mulHigh false false a b
  | .div, a, b => if b = 0 then 0xFFFFFFFFFFFFFFFF else UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec)
  | .divu, a, b => if b = 0 then 0xFFFFFFFFFFFFFFFF else a / b
  | .rem, a, b => UInt64.ofBitVec (a.toBitVec.srem b.toBitVec)
  | .remu, a, b => a % b

/-- Whether a branch condition holds of the two source values. -/
def BrCond.holds : BrCond → UInt64 → UInt64 → Bool
  | .beq, a, b => a == b
  | .bne, a, b => a != b
  | .blt, a, b => a.toBitVec.slt b.toBitVec
  | .bge, a, b => !a.toBitVec.slt b.toBitVec
  | .bltu, a, b => decide (a < b)
  | .bgeu, a, b => decide (b ≤ a)

/-- A loaded value of this width, sign-extended. -/
def Width.sext (wd : Width) (v : UInt64) : UInt64 :=
  match wd with
  | .b => RV64.sext (v.toBitVec.setWidth 8)
  | .h => RV64.sext (v.toBitVec.setWidth 16)
  | .w => RV64.sext (v.toBitVec.setWidth 32)
  | .d => v

/-- The value of `lui` with immediate `imm`, which is `imm << 12` sign-extended from 32 bits. -/
def upper (imm : BitVec 20) : UInt64 := sext (imm ++ (0 : BitVec 12))

/-- Replace the registers by `r` with `pc := a`, keeping memory and world. -/
def State.goto (s : State) (r : Regs) (a : UInt64) : State := { s with regs := { r with pc := a } }

/-- Jump to `t` with the registers `r`, which faults unless `t` is a multiple of 4. -/
def State.jump (s : State) (r : Regs) (t : UInt64) : Option State :=
  if t % 4 = 0 then some (s.goto r t) else none

theorem State.jump_eq_some {s s' : State} {r : Regs} {t : UInt64} :
    s.jump r t = some s' ↔ t % 4 = 0 ∧ s.goto r t = s' := by
  unfold State.jump; split <;> simp_all

/-- Execute instruction `i`, with `none` for a fault. -/
def exec (trap : State → Option State) (i : Instr) (_len : Nat) (s : State) : Option State :=
  let r := s.regs
  let next := r.pc + 4
  let fin (r' : Regs) : Option State := some (s.goto r' next)
  if r.pc % 4 ≠ 0 then none else
  match i with
  | .lui d imm => fin (r.set d (upper imm))
  | .auipc d imm => fin (r.set d (r.pc + upper imm))
  | .opImm op d a imm => fin (r.set d (op.alu.eval (r.get a) (sext imm)))
  | .shImm op d a sh => fin (r.set d (op.alu.eval (r.get a) sh.toNat.toUInt64))
  | .addiw d a imm => fin (r.set d (sext ((r.get a + sext imm).toBitVec.setWidth 32)))
  | .op op d a b => fin (r.set d (op.eval (r.get a) (r.get b)))
  | .mop op d a b => fin (r.set d (op.eval (r.get a) (r.get b)))
  | .load wd u d a imm =>
    (s.mem.readWord (r.get a + sext imm) wd.bytes).bind fun v =>
      fin (r.set d (if u then v else wd.sext v))
  | .store wd t a imm =>
    (s.mem.writeWord (r.get a + sext imm) wd.bytes (r.get t)).map fun m =>
      { s.goto r next with mem := m }
  | .jal d imm => s.jump (r.set d next) (r.pc + (sext imm <<< 1))
  | .jalr d a imm => s.jump (r.set d next) ((r.get a + sext imm) &&& ~~~1)
  | .branch c a b imm =>
    s.jump r (if c.holds (r.get a) (r.get b) then r.pc + (sext imm <<< 1) else next)
  | .ecall => (trap s).map fun s' => s'.goto s'.regs next

end Millipede.RV64

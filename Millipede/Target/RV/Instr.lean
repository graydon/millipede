module

public import Std.Tactic.Do

/-!
# Shared RISC-V instructions

Registers, branch conditions, register and immediate operations, and the instruction type
parameterized by the memory-access width type (`Flat.Width` for RV64, `RV32.MemWidth` for RV32).
-/

namespace Millipede.RV

/-- `Reg` enumerates the 32 RISC-V registers in encoding order, naming `zero`, `ra`, `sp`, `gp`,
`tp`, temporaries `t0` to `t6`, saved registers `s0` to `s11` with `s0` as the frame pointer, and
argument registers `a0` to `a7`. -/
public inductive Reg where
  | zero
  | ra
  | sp
  | gp
  | tp
  | t0
  | t1
  | t2
  | s0
  | s1
  | a0
  | a1
  | a2
  | a3
  | a4
  | a5
  | a6
  | a7
  | s2
  | s3
  | s4
  | s5
  | s6
  | s7
  | s8
  | s9
  | s10
  | s11
  | t3
  | t4
  | t5
  | t6
  deriving DecidableEq, Repr, Inhabited

/-- The register's number in the encoding, 0 to 31, which is its position in `Reg`. -/
@[expose]
public def Reg.num (reg : Reg) : Nat :=
  reg.ctorIdx

/-- The register with a number from 0 to 31; a larger number gives `t6`. -/
@[expose]
public def Reg.ofNum (n : Nat) : Reg :=
  Reg.ofNat n

/-- The condition of a conditional branch, which compares two registers. -/
public inductive Cond where
  /-- `beq`, equal -/
  | eq
  /-- `bne`, unequal -/
  | ne
  /-- `bltu`, unsigned lower -/
  | ltu
  /-- `bgeu`, unsigned higher or same -/
  | geu
  deriving DecidableEq, Repr, Inhabited

/-- The condition that holds exactly when this one does not. -/
@[expose]
public def Cond.invert : Cond → Cond
  | .eq => .ne
  | .ne => .eq
  | .ltu => .geu
  | .geu => .ltu

/-- An operation on two registers into a third. -/
public inductive RegOp where
  | add
  | sub
  | and
  | or
  | xor
  /-- `sll`, a left shift by the low XLEN-log2 bits of the second operand -/
  | sll
  /-- `srl`, a logical right shift by the low XLEN-log2 bits of the second operand -/
  | srl
  /-- `sltu` returns 1 when the first operand is below the second unsigned, and 0 otherwise -/
  | sltu
  /-- `mul`, the low XLEN bits of the product -/
  | mul
  /-- `mulhu`, the high XLEN bits of the unsigned product -/
  | mulhu
  /-- `divu`, unsigned division, which gives all ones for a zero divisor -/
  | divu
  /-- `remu`, unsigned remainder, which gives the dividend for a zero divisor -/
  | remu
  /-- `sra`, an arithmetic right shift by the low XLEN-log2 bits of the second operand -/
  | sra
  /-- `slt` returns 1 when the first operand is below the second signed, and 0 otherwise -/
  | slt
  /-- `div`, signed division truncating toward zero, which gives all ones for a zero divisor -/
  | div
  /-- `rem`, signed remainder, which gives the dividend for a zero divisor -/
  | rem
  deriving DecidableEq, Repr, Inhabited

/-- An operation on a register and a sign-extended 12-bit immediate into a register. -/
public inductive ImmOp where
  | addi
  | xori
  /-- `sltiu` returns 1 when the register is below the sign-extended immediate unsigned, and 0
  otherwise -/
  | sltiu
  deriving DecidableEq, Repr, Inhabited

/-- A RISC-V instruction parameterized by the memory-access width type `W`. A branch names a label
local to its function, and a call names a symbol, which the assembler turns into a relocation. A
load or store of `width` bytes addresses `base + offset`, where `offset` is a signed 12-bit
number. -/
public inductive Instr (W : Type) where
  /-- `op dst, lhs, rhs` on registers -/
  | reg (op : RegOp) (dst lhs rhs : Reg)
  /-- `op dst, src, imm` with `imm` a signed 12-bit number -/
  | imm (op : ImmOp) (dst src : Reg) (imm : Int)
  /-- `slli dst, src, shamt` -/
  | slli (dst src : Reg) (shamt : Nat)
  /-- `lui dst, imm` sets `dst` to `imm * 4096` for a signed 20-bit immediate `imm` -/
  | lui (dst : Reg) (imm : Int)
  /-- a load of `width` bytes at `base + offset` -/
  | load (width : W) (dst base : Reg) (offset : Int)
  /-- a store of the low `width` bytes of `src` at `base + offset` -/
  | store (width : W) (src base : Reg) (offset : Int)
  /-- a label, which encodes to no bytes -/
  | label (l : Nat)
  /-- `j label`, which is `jal zero, label` -/
  | j (l : Nat)
  /-- a conditional branch `bcond lhs, rhs, label` -/
  | branch (cond : Cond) (lhs rhs : Reg) (l : Nat)
  /-- `call sym`, which is `jal ra, sym` relocated against the symbol -/
  | call (sym : String)
  /-- `ret`, which is `jalr zero, 0(ra)` -/
  | ret
  /-- `ecall`, a system call -/
  | ecall
  deriving DecidableEq, Repr, Inhabited

end Millipede.RV

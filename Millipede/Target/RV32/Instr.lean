module

public import Std.Tactic.Do
public import Millipede.Compile.FlatSyntax

/-!
# RISC-V 32 instructions

The subset of RV32IM instructions that the selector emits, with symbolic branch targets and call
symbols, on 32-bit registers except the loads and stores of fewer bytes, none compressed. Register
`zero` reads as 0 and ignores writes, and an immediate is a signed number, as the instruction
sign-extends it.
-/

namespace Millipede.RV32

/-- A register, by its name in the standard calling convention, in the order of its number:
`zero`, the return address `ra`, the stack pointer `sp`, the global and thread pointers `gp` and
`tp`, the temporaries `t0` to `t6`, the saved registers `s0` to `s11`, of which `s0` is the frame
pointer, and the argument registers `a0` to `a7`. -/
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
@[expose] public def Reg.num (reg : Reg) : Nat :=
  reg.ctorIdx

/-- The register with a number from 0 to 31; a larger number gives `t6`. -/
@[expose] public def Reg.ofNum (n : Nat) : Reg :=
  Reg.ofNat n

/-- The condition of a conditional branch, which compares two registers. -/
public inductive Cond where
  /-- `beq`, equal -/
  | eq
  /-- `bne`, not equal -/
  | ne
  /-- `bltu`, unsigned lower -/
  | ltu
  /-- `bgeu`, unsigned higher or same -/
  | geu
  deriving DecidableEq, Repr, Inhabited

/-- The condition that holds exactly when this one does not. -/
@[expose] public def Cond.invert : Cond → Cond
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
  /-- `sll`, a left shift by the low five bits of the second operand -/
  | sll
  /-- `srl`, a logical right shift by the low five bits of the second operand -/
  | srl
  /-- `sltu`: 1 when the first operand is below the second, unsigned, else 0 -/
  | sltu
  /-- `mul`, the low 32 bits of the product -/
  | mul
  /-- `mulhu`, the high 32 bits of the unsigned product -/
  | mulhu
  /-- `divu`, unsigned division, which gives all ones for a zero divisor -/
  | divu
  /-- `remu`, unsigned remainder, which gives the dividend for a zero divisor -/
  | remu
  /-- `sra`, an arithmetic right shift by the low five bits of the second operand -/
  | sra
  /-- `slt`: 1 when the first operand is below the second, signed, else 0 -/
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
  /-- `sltiu`: 1 when the register is below the sign-extended immediate, unsigned, else 0 -/
  | sltiu
  deriving DecidableEq, Repr, Inhabited

/-- The width of a memory access on RV32: 1, 2, or 4 bytes. -/
public inductive MemWidth where
  | w1
  | w2
  | w4
  deriving DecidableEq, Repr, Inhabited

/-- The number of bytes of a 32-bit memory access width. -/
@[expose] public def MemWidth.bytes : MemWidth → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4

/-- Convert a `Flat.Width` to an RV32 memory width, refusing 8-byte accesses. -/
@[expose] public def MemWidth.ofFlat? : Flat.Width → Option MemWidth
  | .w1 => some .w1
  | .w2 => some .w2
  | .w4 => some .w4
  | .w8 => none

/-- `MemWidth.ofFlat?` agrees with `Flat.Width.bytes` whenever it succeeds. -/
public theorem MemWidth.ofFlat?_bytes {fw : Flat.Width} {mw : MemWidth}
    (h : MemWidth.ofFlat? fw = some mw) : mw.bytes = fw.bytes := by
  cases fw <;> cases h <;> rfl

/-- A RISC-V 32 instruction. A branch names a label local to its function, and a call names a
symbol, which the assembler turns into a relocation. A load or store of `width` bytes addresses
`base + offset`, where `offset` is a signed 12-bit number. -/
public inductive Instr where
  /-- `op dst, lhs, rhs` on registers -/
  | reg (op : RegOp) (dst lhs rhs : Reg)
  /-- `op dst, src, imm` with `imm` a signed 12-bit number -/
  | imm (op : ImmOp) (dst src : Reg) (imm : Int)
  /-- `slli dst, src, shamt` with `shamt` below 32 -/
  | slli (dst src : Reg) (shamt : Nat)
  /-- `lui dst, imm`: `dst := imm * 4096`, `imm` signed 20-bit -/
  | lui (dst : Reg) (imm : Int)
  /-- the load of `width` bytes at `base + offset`: `lbu`, `lhu`, or `lw` -/
  | load (width : MemWidth) (dst base : Reg) (offset : Int)
  /-- the store of the low `width` bytes of `src` at `base + offset`: `sb`, `sh`, or `sw` -/
  | store (width : MemWidth) (src base : Reg) (offset : Int)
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

end Millipede.RV32

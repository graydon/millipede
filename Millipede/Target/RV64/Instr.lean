module

public import Std.Tactic.Do
public import Millipede.Compile.FlatSyntax

/-!
# RISC-V 64 instructions

The subset of RV64IM instructions that the selector emits, with symbolic branch targets and call
symbols. Every instruction works on 64-bit registers except the loads and stores of fewer bytes,
and none is compressed, so every instruction is one 32-bit word. The encoder in
`Millipede.Target.RV64.Encode` gives the word of each instruction, and the semantics in
`Millipede.Target.RV64.Sem` gives its effect.

Register `zero` reads as 0 and ignores writes, and every one of the 32 register numbers names a
register, so a register field has one meaning in every operand position. An immediate is a
signed number, as the instruction sign-extends it, and the encoder refuses one its field cannot
hold.
-/

@[expose] public section

namespace Millipede.RV64

/-- A register, by its name in the standard calling convention, in the order of its number:
`zero`, the return address `ra`, the stack pointer `sp`, the global and thread pointers `gp` and
`tp`, the temporaries `t0` to `t6`, the saved registers `s0` to `s11`, of which `s0` is the frame
pointer, and the argument registers `a0` to `a7`. -/
inductive Reg where
  | zero | ra | sp | gp | tp | t0 | t1 | t2 | s0 | s1 | a0 | a1 | a2 | a3 | a4 | a5
  | a6 | a7 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | t3 | t4 | t5 | t6
  deriving DecidableEq, Repr, Inhabited

/-- The register's number in the encoding, 0 to 31. -/
def Reg.num : Reg → Nat
  | .zero => 0 | .ra => 1 | .sp => 2 | .gp => 3 | .tp => 4 | .t0 => 5 | .t1 => 6 | .t2 => 7
  | .s0 => 8 | .s1 => 9 | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13 | .a4 => 14
  | .a5 => 15 | .a6 => 16 | .a7 => 17 | .s2 => 18 | .s3 => 19 | .s4 => 20 | .s5 => 21
  | .s6 => 22 | .s7 => 23 | .s8 => 24 | .s9 => 25 | .s10 => 26 | .s11 => 27 | .t3 => 28
  | .t4 => 29 | .t5 => 30 | .t6 => 31

/-- The register with a number from 0 to 31; a larger number gives `t6`. -/
def Reg.ofNum : Nat → Reg
  | 0 => .zero | 1 => .ra | 2 => .sp | 3 => .gp | 4 => .tp | 5 => .t0 | 6 => .t1 | 7 => .t2
  | 8 => .s0 | 9 => .s1 | 10 => .a0 | 11 => .a1 | 12 => .a2 | 13 => .a3 | 14 => .a4
  | 15 => .a5 | 16 => .a6 | 17 => .a7 | 18 => .s2 | 19 => .s3 | 20 => .s4 | 21 => .s5
  | 22 => .s6 | 23 => .s7 | 24 => .s8 | 25 => .s9 | 26 => .s10 | 27 => .s11 | 28 => .t3
  | 29 => .t4 | 30 => .t5 | _ => .t6

/-- The condition of a conditional branch, which compares two registers. -/
inductive Cond where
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
def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq | .ltu => .geu | .geu => .ltu

/-- An operation on two registers into a third. -/
inductive RegOp where
  /-- `add` -/
  | add
  /-- `sub` -/
  | sub
  /-- `and` -/
  | and
  /-- `or` -/
  | or
  /-- `xor` -/
  | xor
  /-- `sll`, a left shift by the low six bits of the second operand -/
  | sll
  /-- `srl`, a logical right shift by the low six bits of the second operand -/
  | srl
  /-- `sltu`: 1 when the first operand is below the second, unsigned, else 0 -/
  | sltu
  /-- `mul`, the low 64 bits of the product -/
  | mul
  /-- `divu`, unsigned division, which gives all ones for a zero divisor -/
  | divu
  /-- `remu`, unsigned remainder, which gives the dividend for a zero divisor -/
  | remu
  deriving DecidableEq, Repr, Inhabited

/-- An operation on a register and a sign-extended 12-bit immediate into a register. -/
inductive ImmOp where
  /-- `addi` -/
  | addi
  /-- `xori` -/
  | xori
  /-- `sltiu`: 1 when the register is below the sign-extended immediate, unsigned, else 0 -/
  | sltiu
  deriving DecidableEq, Repr, Inhabited

/-- A RISC-V instruction. A branch names a label local to its function, and a call names a
symbol, which the assembler turns into a relocation. A load or store of `width` bytes addresses
`base + offset`, where `offset` is a signed 12-bit number. -/
inductive Instr where
  /-- `op dst, lhs, rhs` on registers -/
  | reg (op : RegOp) (dst lhs rhs : Reg)
  /-- `op dst, src, imm` with `imm` a signed 12-bit number -/
  | imm (op : ImmOp) (dst src : Reg) (imm : Int)
  /-- `slli dst, src, shamt` with `shamt` below 64 -/
  | slli (dst src : Reg) (shamt : Nat)
  /-- `lui dst, imm`: `dst := imm * 4096`, sign-extended from 32 bits, with `imm` a signed
  20-bit number -/
  | lui (dst : Reg) (imm : Int)
  /-- the zero-extending load of `width` bytes at `base + offset`: `lbu`, `lhu`, `lwu` or `ld` -/
  | load (width : Flat.Width) (dst base : Reg) (offset : Int)
  /-- the store of the low `width` bytes of `src` at `base + offset`: `sb`, `sh`, `sw` or `sd` -/
  | store (width : Flat.Width) (src base : Reg) (offset : Int)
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

end Millipede.RV64

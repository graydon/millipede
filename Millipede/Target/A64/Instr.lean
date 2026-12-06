module

public import Std.Tactic.Do
public import Millipede.Compile.FlatSyntax

/-!
# AArch64 instructions

The subset of AArch64 instructions that the selector emits, with symbolic branch targets and call
symbols. Every instruction works on 64-bit registers except the loads and stores of fewer bytes.
The encoder in `Millipede.Target.A64.Encode` gives the word of each instruction, and the semantics
in `Millipede.Target.A64.Sem` gives its effect.

Register number 31 names the stack pointer in some operand positions and the zero register
`xzr` in others. `Reg` holds the 31 general-purpose registers and `sp`, and an instruction whose
operand position reads 31 as `xzr` takes no `sp` there: the encoder refuses one, so every word it
gives has one meaning. Where an instruction needs `xzr`, such as `cmp`, which writes the flags and
discards its result into `xzr`, the instruction is its own form with the 31 fixed.
-/

@[expose] public section

namespace Millipede.A64

/-- A register: the general-purpose registers `x0` to `x30`, numbered as the encoding numbers
them, and the stack pointer `sp`, number 31. -/
inductive Reg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30
  | sp
  deriving DecidableEq, Repr, Inhabited

/-- The register's number in the encoding, 0 to 31. -/
def Reg.num : Reg → Nat
  | .x0 => 0 | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14
  | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21
  | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28
  | .x29 => 29 | .x30 => 30 | .sp => 31

/-- The register with a number from 0 to 31, where 31 is `sp`. -/
def Reg.ofNum : Nat → Reg
  | 0 => .x0 | 1 => .x1 | 2 => .x2 | 3 => .x3 | 4 => .x4 | 5 => .x5 | 6 => .x6 | 7 => .x7
  | 8 => .x8 | 9 => .x9 | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13 | 14 => .x14
  | 15 => .x15 | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20 | 21 => .x21
  | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27 | 28 => .x28
  | 29 => .x29 | 30 => .x30 | _ => .sp

/-- A condition, as `b.cond` and `cset` test the flags after a compare. -/
inductive Cond where
  /-- equal, Z -/
  | eq
  /-- not equal -/
  | ne
  /-- unsigned higher or same, C -/
  | hs
  /-- unsigned lower -/
  | lo
  /-- unsigned higher -/
  | hi
  /-- unsigned lower or same -/
  | ls
  deriving DecidableEq, Repr, Inhabited

/-- The condition's number in the encoding. -/
def Cond.code : Cond → Nat
  | .eq => 0 | .ne => 1 | .hs => 2 | .lo => 3 | .hi => 8 | .ls => 9

/-- The condition with a number, among those of the subset. -/
def Cond.ofCode : Nat → Option Cond
  | 0 => some .eq | 1 => some .ne | 2 => some .hs | 3 => some .lo | 8 => some .hi
  | 9 => some .ls | _ => none

/-- The condition that holds exactly when this one does not, whose code differs in its low
bit. -/
def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs | .hi => .ls | .ls => .hi

/-- An operation on two registers into a third, which leaves the flags alone. -/
inductive RegOp where
  /-- `add` -/
  | add
  /-- `sub` -/
  | sub
  /-- `and` -/
  | and
  /-- `orr` -/
  | orr
  /-- `eor` -/
  | eor
  /-- `mul`, the low 64 bits of the product -/
  | mul
  /-- `udiv`, unsigned division, which gives zero for a zero divisor -/
  | udiv
  /-- `lslv`, a left shift by the low six bits of the second operand -/
  | lslv
  /-- `lsrv`, a logical right shift by the low six bits of the second operand -/
  | lsrv
  deriving DecidableEq, Repr, Inhabited

/-- An AArch64 instruction. A branch names a label local to its function, and a call names a
symbol, which the assembler turns into a relocation. A load or store of `width` bytes addresses
`[base + offset]`, where `offset` is a multiple of the width below `4096` times the width. -/
inductive Instr where
  /-- `op dst, lhs, rhs` on registers -/
  | reg (op : RegOp) (dst lhs rhs : Reg)
  /-- `mvn dst, src`, the bitwise complement -/
  | mvn (dst src : Reg)
  /-- `msub dst, lhs, rhs, acc`: `acc - lhs * rhs` -/
  | msub (dst lhs rhs acc : Reg)
  /-- `add dst, src, #imm` with `imm` below `4096`; `dst` and `src` may be `sp` -/
  | addImm (dst src : Reg) (imm : Nat)
  /-- `sub dst, src, #imm` with `imm` below `4096`; `dst` and `src` may be `sp` -/
  | subImm (dst src : Reg) (imm : Nat)
  /-- `cmp lhs, rhs`, which sets the flags as `lhs - rhs` -/
  | cmp (lhs rhs : Reg)
  /-- `cmp lhs, #imm` with `imm` below `4096` -/
  | cmpImm (lhs : Reg) (imm : Nat)
  /-- `movz dst, #imm, lsl #(16 * shift)`, which clears the other bits -/
  | movz (dst : Reg) (imm shift : Nat)
  /-- `movk dst, #imm, lsl #(16 * shift)`, which keeps the other bits -/
  | movk (dst : Reg) (imm shift : Nat)
  /-- `cset dst, cond`: `dst := 1` when the condition holds, else 0 -/
  | cset (dst : Reg) (cond : Cond)
  /-- the zero-extending load of `width` bytes at `[base + offset]` -/
  | ldr (width : Flat.Width) (dst base : Reg) (offset : Nat)
  /-- the store of the low `width` bytes of `src` at `[base + offset]` -/
  | str (width : Flat.Width) (src base : Reg) (offset : Nat)
  /-- a label, which encodes to no bytes -/
  | label (l : Nat)
  /-- `b label` -/
  | b (l : Nat)
  /-- `b.cond label` -/
  | bcond (cond : Cond) (l : Nat)
  /-- `bl sym`, a call relocated against the symbol -/
  | bl (sym : String)
  /-- `ret`, a return to the address in `x30` -/
  | ret
  /-- `svc #0`, a system call -/
  | svc
  deriving DecidableEq, Repr, Inhabited

end Millipede.A64

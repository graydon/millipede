module

public import Std.Tactic.Do
public import Millipede.Compile.FlatSyntax

/-!
# AArch64 instructions

The subset of AArch64 instructions that the selector emits, with symbolic branch targets and call
symbols, on 64-bit registers except the loads and stores of fewer bytes.

Register number 31 names `sp` in some operand positions and the zero register `xzr` in others.
`Reg` holds the 31 general-purpose registers and `sp`, the encoder refuses `sp` where 31 reads as
`xzr`, and an instruction that needs `xzr`, such as `cmp`, is its own form with the 31 fixed.
-/

namespace Millipede.A64

/-- A register: the general-purpose registers `x0` to `x30`, numbered as the encoding numbers
them, and the stack pointer `sp`, number 31. -/
public inductive Reg where
  | x0
  | x1
  | x2
  | x3
  | x4
  | x5
  | x6
  | x7
  | x8
  | x9
  | x10
  | x11
  | x12
  | x13
  | x14
  | x15
  | x16
  | x17
  | x18
  | x19
  | x20
  | x21
  | x22
  | x23
  | x24
  | x25
  | x26
  | x27
  | x28
  | x29
  | x30
  | sp
  deriving DecidableEq, Repr, Inhabited

/-- The register's number in the encoding, 0 to 31, which is its position in `Reg`. -/
@[expose]
public def Reg.num (reg : Reg) : Nat :=
  reg.ctorIdx

/-- The register with a number from 0 to 31, where 31 and above give `sp`. -/
@[expose]
public def Reg.ofNum (n : Nat) : Reg :=
  Reg.ofNat n

/-- A condition, as `b.cond` and `cset` test the flags after a compare. -/
public inductive Cond where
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
  /-- signed greater or equal, N = V -/
  | ge
  /-- signed less, N ≠ V -/
  | lt
  /-- signed greater -/
  | gt
  /-- signed less or equal -/
  | le
  deriving DecidableEq, Repr, Inhabited

/-- The condition's number in the encoding. -/
@[expose]
public def Cond.code : Cond → Nat
  | .eq => 0
  | .ne => 1
  | .hs => 2
  | .lo => 3
  | .hi => 8
  | .ls => 9
  | .ge => 10
  | .lt => 11
  | .gt => 12
  | .le => 13

/-- The condition with a number, among those of the subset. -/
@[expose]
public def Cond.ofCode : Nat → Option Cond
  | 0 => some .eq
  | 1 => some .ne
  | 2 => some .hs
  | 3 => some .lo
  | 8 => some .hi
  | 9 => some .ls
  | 10 => some .ge
  | 11 => some .lt
  | 12 => some .gt
  | 13 => some .le
  | _ => none

/-- The condition that holds exactly when this one does not, whose code differs in its low bit. -/
@[expose]
public def Cond.invert : Cond → Cond
  | .eq => .ne
  | .ne => .eq
  | .hs => .lo
  | .lo => .hs
  | .hi => .ls
  | .ls => .hi
  | .ge => .lt
  | .lt => .ge
  | .gt => .le
  | .le => .gt

/-- An operation on two registers into a third, which leaves the flags alone. -/
public inductive RegOp where
  | add
  | sub
  | and
  | orr
  | eor
  /-- `mul`, the low 64 bits of the product -/
  | mul
  /-- `umulh`, the high 64 bits of the unsigned product -/
  | umulh
  /-- `udiv`, unsigned division, which gives zero for a zero divisor -/
  | udiv
  /-- `sdiv`, signed division truncating toward zero, which gives zero for a zero divisor -/
  | sdiv
  /-- `lslv`, a left shift by the low six bits of the second operand -/
  | lslv
  /-- `lsrv`, a logical right shift by the low six bits of the second operand -/
  | lsrv
  /-- `asrv`, an arithmetic right shift by the low six bits of the second operand -/
  | asrv
  deriving DecidableEq, Repr, Inhabited

/-- An AArch64 instruction. A branch names a label local to its function, and a call names a
symbol, which the assembler turns into a relocation. A load or store of `width` bytes addresses
`[base + offset]`, where `offset` is a multiple of the width below `4096` times the width, or
`[base + index]` with the index shifted by the log2 of the width or by nothing. -/
public inductive Instr where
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
  /-- the zero-extending load of `width` bytes at `[base, index, lsl #k]`, where `k` is the log2
  of the width when `scaled` holds and 0 otherwise -/
  | ldrIdx (width : Flat.Width) (dst base index : Reg) (scaled : Bool)
  /-- the store of the low `width` bytes of `src` at `[base, index, lsl #k]`, with `k` as for
  `ldrIdx` -/
  | strIdx (width : Flat.Width) (src base index : Reg) (scaled : Bool)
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

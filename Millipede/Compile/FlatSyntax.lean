module

/-!
# Flat

Flat is the language between Core and Lin. It has untyped machine words of the target's width
held in numbered frame slots, byte-addressed memory and structured control in the manner of
WebAssembly, where `block` and `loop` are left by `br` with a depth. `lower` translates Core to
Flat and `linearize` translates Flat to Lin.

The syntax does not depend on the width of a word, which the semantics takes as a parameter.
-/

namespace Millipede.Flat

/-- An operand: the word in a frame slot, or an immediate taken modulo the width. -/
public inductive Operand where
  /-- the word held in frame slot `n` -/
  | slot (n : Nat)
  /-- an immediate word -/
  | imm (value : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The width of a memory access in bytes. -/
public inductive Width where
  | w1
  | w2
  | w4
  | w8
  deriving DecidableEq, Repr, Inhabited

/-- The number of bytes of an access width. -/
@[expose]
public def Width.bytes : Width → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4
  | .w8 => 8

/-- The binary operations on words, all of which are total. Division by zero gives zero, and
`lower` emits a division only where Core proved the divisor nonzero. `mulhu` gives the high word
of the unsigned product. The `s` forms read the words as two's-complement integers: `sdiv` and
`srem` truncate toward zero, `sar` shifts right arithmetically, and `slt` and `sle` compare.
Comparisons give 0 or 1, and `rol32` rotates the low 32 bits left by the right operand modulo 32,
zero-extended. -/
public inductive BinOp where
  | add
  | sub
  | mul
  | mulhu
  | udiv
  | urem
  | band
  | bor
  | bxor
  | shl
  | shr
  | eq
  | ne
  | ult
  | ule
  | sdiv
  | srem
  | sar
  | slt
  | sle
  | rol32
  deriving DecidableEq, Repr, Inhabited

/-- A Flat statement. -/
public inductive Stmt where
  /-- do nothing -/
  | skip
  /-- `dst := src` -/
  | mov (dst : Nat) (src : Operand)
  /-- `dst := lhs op rhs` -/
  | bin (dst : Nat) (op : BinOp) (lhs rhs : Operand)
  /-- `dst := the address of byte `offset` of the frame's data block` -/
  | frameAddr (dst : Nat) (offset : Nat)
  /-- `dst := zero-extended load of `width` bytes at `addr + offset`` -/
  | load (dst : Nat) (width : Width) (addr : Operand) (offset : Nat)
  /-- store the low `width` bytes of `src` at `addr + offset` -/
  | store (width : Width) (addr : Operand) (offset : Nat) (src : Operand)
  /-- call a function by symbol with argument words, putting its result words in `dsts`; `cCall`
  holds for a call of C -/
  | call (sym : String) (args : List Operand) (dsts : List Nat) (cCall : Bool := false)
  /-- a system call with argument words, putting its result in `dst` -/
  | syscall (args : List Operand) (dst : Nat)
  /-- run two statements in order -/
  | seq (first second : Stmt)
  /-- run `thenBranch` when `cond` is not zero and `elseBranch` otherwise -/
  | ite (cond : Operand) (thenBranch elseBranch : Stmt)
  /-- a block, which `br 0` inside it leaves -/
  | block (body : Stmt)
  /-- a loop, whose body `br 0` restarts; falling off the end of the body leaves the loop -/
  | loop (body : Stmt)
  /-- branch to the `depth`th enclosing `block` or `loop` -/
  | br (depth : Nat)
  /-- leave the function with result words -/
  | ret (vals : List Operand)
  /-- charge `n` units of cost, for the cost model; compiles to nothing -/
  | tick (n : Nat)
  deriving Repr, Inhabited

/-- A Flat function: the number of parameter words, which arrive in slots `0` to `params - 1`,
the number of slots, the size of the data block and the body. This is data. -/
public structure Fn where
  /-- the function's symbol -/
  name : String
  /-- the number of parameter words -/
  params : Nat
  /-- the number of result words -/
  results : Nat
  /-- the number of frame slots, parameters included -/
  slots : Nat
  /-- the size in bytes of the frame's data block, which holds values kept in memory -/
  dataBytes : Nat
  /-- the alignment in bytes of the data block -/
  dataAlign : Nat := 8
  /-- the body -/
  body : Stmt
  /-- a bound on the units of cost the copy and zero loops of the body charge for one node of
  the Core term it was lowered from, which `Lower.tickBound` reads -/
  work : Nat := 0
  /-- whether its result goes through a hidden pointer, which decides its argument registers -/
  hiddenResult : Bool := false
  /-- the symbols it calls at a signature whose result goes through a hidden pointer -/
  hiddenCalls : List String := []
  deriving Repr, Inhabited

/-- A Flat module: its functions and the symbols of the functions it calls but does not
define. This is data. -/
public structure Module where
  /-- the module's name -/
  name : String
  /-- the functions -/
  fns : List Fn
  /-- the external symbols the functions call -/
  externs : List String
  deriving Repr, Inhabited

end Millipede.Flat

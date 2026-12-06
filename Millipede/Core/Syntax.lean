module

public import Millipede.Core.Ty

/-!
# Core terms

The Core term language, which `mp def` builds while it elaborates a body and which the compiler
translates. A Core term is in administrative normal form: the operands of every operation are
atoms, which are variables and literals, so the order of evaluation is explicit in the term.

Variables are de Bruijn indices into the function's context, innermost first. A `let`, the
counter of a loop and the payload of a `match` arm each bind index 0 in their body. Every
variable is a place that may be assigned, and the checks enforce that only `let mut` variables
are.
-/

@[expose] public section

namespace Millipede.Core

/-- An atom, the operand of an operation: a variable or a literal of a scalar type. -/
inductive Atom where
  /-- the variable with de Bruijn index `idx` -/
  | var (idx : Nat)
  /-- a literal of scalar type `ty`; a `Bool` literal is 0 or 1 -/
  | lit (ty : Scalar) (value : Nat)
  /-- the unit value `()` -/
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- The binary operations on scalars. The plain arithmetic forms carry an obligation that the
result fits, the `W` forms wrap, and the comparisons return `Bool`. -/
inductive BinOp where
  /-- `+`, defined when the result fits -/
  | add
  /-- `-`, defined when the result is not negative -/
  | sub
  /-- `*`, defined when the result fits -/
  | mul
  /-- `/`, defined when the divisor is not zero -/
  | div
  /-- `%`, defined when the divisor is not zero -/
  | mod
  /-- `+%`, which wraps -/
  | addW
  /-- `-%`, which wraps -/
  | subW
  /-- `*%`, which wraps -/
  | mulW
  /-- bitwise and, also `&&` on `Bool` operands already evaluated -/
  | band
  /-- bitwise or -/
  | bor
  /-- bitwise exclusive or -/
  | bxor
  /-- shift left, defined when the shift is below the width -/
  | shl
  /-- logical shift right, defined when the shift is below the width -/
  | shr
  /-- `==` -/
  | eq
  /-- `!=` -/
  | ne
  /-- unsigned `<` -/
  | lt
  /-- unsigned `≤` -/
  | le
  deriving DecidableEq, Repr, Inhabited

/-- The checked forms of arithmetic, which test at run time and return a `Result`. -/
inductive CheckedOp where
  /-- `+?` -/
  | add
  /-- `-?` -/
  | sub
  /-- `*?` -/
  | mul
  deriving DecidableEq, Repr, Inhabited

/-- The unary operations on scalars, among them the conversions between scalar types. -/
inductive UnOp where
  /-- bitwise not on words and bytes, logical not on `Bool` -/
  | not
  /-- `toUInt64`, which never fails -/
  | toU64
  /-- `toUInt8`, defined when the value is below 256 -/
  | toU8
  /-- `toUInt8` that keeps the low byte, which wraps -/
  | toU8W
  /-- `toUsize`, defined when the value is at most `Word.max` -/
  | toUsize
  deriving DecidableEq, Repr, Inhabited

/-- The signature of a function, which is all that a caller sees of it besides its contract and
its bounds. The calling convention is computed from it. -/
structure Sig where
  /-- the types of the parameters; a reference or slice parameter has a `ref` or `slice` type -/
  params : List Ty
  /-- the type of the result -/
  result : Ty
  deriving DecidableEq, Repr, Inhabited

/-- What a call calls: a Millipede function by symbol, or an extern. -/
inductive Callee where
  /-- a Millipede function, of this module or an import, named by its symbol -/
  | fn (sym : String)
  /-- a C function declared with `mp extern c` -/
  | externC (sym : String)
  /-- a direct system call with this number -/
  | syscall (number : Nat)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- A place, a variable or a part of one. -/
inductive Place where
  /-- a variable -/
  | var (idx : Nat)
  /-- field `k` of a structure -/
  | field (base : Place) (k : Nat)
  /-- element `index` of an array or slice, defined when the index is in range -/
  | index (base : Place) (index : Atom)
  /-- the place a reference points at -/
  | deref (base : Place)

/-- A Core term. Its value is the value of the term, and a statement has the value `()`. -/
inductive Exp where
  /-- the value of an atom -/
  | atom (a : Atom)
  /-- a binary operation on two atoms -/
  | bin (op : BinOp) (ty : Scalar) (lhs rhs : Atom)
  /-- a checked operation, whose value is a `Result` -/
  | checked (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom)
  /-- a unary operation; `ty` is the operand's type -/
  | un (op : UnOp) (ty : Scalar) (arg : Atom)
  /-- read a place, which copies a value that is not linear and moves one that is -/
  | read (p : Place)
  /-- a shared or exclusive reference to a place -/
  | borrow (exclusive : Bool) (p : Place)
  /-- two exclusive references at once, with the obligation that the places are disjoint;
  its value is a pair of references -/
  | borrow2 (p q : Place)
  /-- the slice `&p[lo...<hi]` of an array or slice place -/
  | slice (exclusive : Bool) (p : Place) (lo hi : Atom)
  /-- the length of a slice -/
  | len (p : Place)
  /-- a structure or array built from its fields or elements -/
  | mk (ty : Ty) (args : List Atom)
  /-- constructor `tag` of an enum type, with its payload -/
  | ctor (ty : Ty) (tag : Nat) (payload : Atom)
  /-- a call, which carries the callee's signature -/
  | call (callee : Callee) (sig : Sig) (args : List Atom)
  /-- `let x : ty := bound; body`, which binds index 0 in `body` -/
  | letIn (ty : Ty) (bound : Exp) (body : Exp)
  /-- assign the value of `rhs` to a place -/
  | assign (p : Place) (rhs : Exp)
  /-- run `first`, then `second`, whose value is the value of the sequence -/
  | seq (first second : Exp)
  /-- run one of two branches on a `Bool` atom -/
  | ite (cond : Atom) (thenBranch elseBranch : Exp)
  /-- run the arm of an enum place's constructor; each arm binds the payload at index 0 -/
  | matchEnum (scrut : Place) (arms : ExpList)
  /-- compare a scalar atom with numerals and run the first matching arm or else `dflt` -/
  | switch (scrut : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp)
  /-- `for i in lo...<hi do body`, whose counter of type `ty` is index 0 in `body`; the bound
  `hi` is evaluated once, and `limit` is the static bound on the number of iterations -/
  | loop (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp)
  /-- leave the innermost loop -/
  | brk
  /-- end the current iteration of the innermost loop -/
  | cont
  /-- leave the function with the value of an atom -/
  | ret (a : Atom)

/-- A list of Core terms, the arms of a `match`. -/
inductive ExpList where
  | nil
  | cons (head : Exp) (tail : ExpList)
end

/-- Convert a Lean list of terms to an `ExpList`. -/
def ExpList.ofList : List Exp → ExpList
  | [] => .nil
  | e :: es => .cons e (ExpList.ofList es)

/-- A Millipede function as Core: its symbol, its signature and its body. The body sees the
parameters as variables, the last parameter at index 0. This is data the compiler
translates. -/
structure Fn where
  /-- the symbol under which the function is compiled and called -/
  name : String
  /-- the function's signature -/
  sig : Sig
  /-- the body, a Core term -/
  body : Exp
  /-- whether the function publishes its body for inlining -/
  inline : Bool := false

/-- A Millipede module as Core: its functions in order of definition, and the signatures of the
functions it imports. A function calls only functions before it or imports. This is data, the
input of the compiler. -/
structure Module where
  /-- the module's name, used for its object file -/
  name : String
  /-- the functions defined by the module, in order of definition -/
  fns : List Fn
  /-- the imported functions, by symbol, with their signatures -/
  imports : List (String × Sig)

end Millipede.Core

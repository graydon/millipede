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

namespace Millipede.Core

/-- An atom, the operand of an operation: a variable or a literal of a scalar type. -/
public inductive Atom where
  /-- the variable with de Bruijn index `idx` -/
  | var (idx : Nat)
  /-- a literal of scalar type `ty`; a `Bool` literal is 0 or 1 -/
  | lit (ty : Scalar) (value : Nat)
  /-- the unit value `()` -/
  | unit
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The binary operations on scalars. The plain arithmetic forms carry an obligation that the
result fits, the `W` forms wrap, and the comparisons return `Bool`. -/
public inductive BinOp where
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
  /-- `mulHi`, the high word of the unsigned product of two words, defined on `UInt64` only -/
  | mulHi
  /-- bitwise and, also `&&` on `Bool` operands already evaluated -/
  | band
  /-- bitwise or -/
  | bor
  /-- bitwise exclusive or -/
  | bxor
  /-- shift left, defined when the shift is below the width -/
  | shl
  /-- shift right, logical on an unsigned type and arithmetic on a signed one, defined when the
  shift is below the width -/
  | shr
  /-- `==` -/
  | eq
  /-- `!=` -/
  | ne
  /-- `<`, signed on a signed type -/
  | lt
  /-- `≤`, signed on a signed type -/
  | le
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The checked forms of arithmetic, which test at run time and return a `Result`. -/
public inductive CheckedOp where
  /-- `+?` -/
  | add
  /-- `-?` -/
  | sub
  /-- `*?` -/
  | mul
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The unary operations on scalars, among them the conversions between scalar types. -/
public inductive UnOp where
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
  /-- a conversion to `target` that keeps the integer a value stands for, defined when the target
  holds it; Core's checks admit it only where the operand or the target is a signed or 32-bit
  type -/
  | conv (target : Scalar)
  /-- a conversion to `target` that keeps the integer modulo the target's size, which reinterprets
  the bits between types of one width and keeps the low bits when narrowing -/
  | convW (target : Scalar)
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The signature of a function, which is all that a caller sees of it besides its contract and
its bounds. The calling convention is computed from it. -/
public structure Sig where
  /-- the types of the parameters; a reference or slice parameter has a `ref` or `slice` type -/
  params : List Ty
  /-- the type of the result -/
  result : Ty
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- What a call calls: a Millipede function by symbol, or an extern. -/
public inductive Callee where
  /-- a Millipede function, of this module or an import, named by its symbol -/
  | fn (sym : String)
  /-- a C function declared with `mp extern c` -/
  | externC (sym : String)
  /-- a direct system call with this number -/
  | syscall (number : Nat)
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- A label of a function's signature over the two labels public and secret, which Core's label
check reads: secret when `secret` is, or when one of the function's label variables `vars` is
instantiated secret. This is data. -/
public structure SigLabel where
  /-- whether the label is secret whatever its variables are -/
  secret : Bool := false
  /-- the label variables it joins, by number -/
  vars : List Nat := []
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The label at an instantiation `inst` of the label variables. -/
@[expose] public def SigLabel.at (inst : Nat → Bool) (label : SigLabel) : Bool :=
  label.secret || label.vars.any inst

/-- The labels of a function's parameters and results, which its declaration publishes to callers.
This is data. -/
public structure FnLabels where
  /-- the number of label variables -/
  vars : Nat := 0
  /-- the label of each parameter, in order -/
  params : List SigLabel := []
  /-- the label of the final value of each exclusive reference or slice parameter, in order -/
  finals : List SigLabel := []
  /-- the label of the result -/
  result : SigLabel := {}
  /-- whether a call may append events to the world -/
  effectful : Bool := true
  /-- whether each parameter is a slice, whose length is public whatever its elements' label -/
  slices : List Bool := []
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- What Core's label check reads of a function: its own labels, the labels the declaration of
each function and extern it calls publishes, and whether it releases information with `declassify`
or `endorse`, which makes its labels trusted as an extern's are. This is data. -/
public structure LabelInfo where
  /-- the function's own labels -/
  own : FnLabels
  /-- the labels of each callee, as the elaborator read them from its declaration -/
  callees : List (Callee × FnLabels)
  /-- whether the body releases information, so that Core does not check it -/
  releases : Bool := false
  /-- whether the function uses per-field struct labels, which the elaborator checks per field -/
  perField : Bool := false
  deriving Repr, Inhabited

mutual
/-- A place, a variable or a part of one. -/
public inductive Place where
    /-- a variable -/
  | var (idx : Nat)
    /-- field `k` of a structure -/
  | field (base : Place) (k : Nat)
    /-- element `index` of an array or slice, defined when the index is in range -/
  | index (base : Place) (index : Atom)
    /-- the place a reference points at -/
  | deref (base : Place)
/-- A Core term. Its value is the value of the term, and a statement has the value `()`. -/
public inductive Exp where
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
public inductive ExpList where
  | nil
  | cons (head : Exp) (tail : ExpList)
end

/-- Convert a Lean list of terms to an `ExpList`. -/
@[expose] public def ExpList.ofList : List Exp → ExpList
  | [] => .nil
  | e :: es => .cons e (ExpList.ofList es)

/-- A parameter of a generic function: a type or a size, named as the program names it. -/
public inductive GenericParam where
  /-- a type parameter, which stands for a type that is not linear -/
  | type (name : String)
  /-- a size parameter, which stands for a number known before the program runs -/
  | size (name : String)
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- An argument of an instance of a generic function, given for one of its parameters. -/
public inductive GenericArg where
  /-- the type given for a type parameter -/
  | type (ty : Ty)
  /-- the number given for a size parameter -/
  | size (n : Nat)
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- An instance of a generic function that a module calls: the generic function's symbol and an
argument for each of its parameters. This is data. -/
public structure Instance where
  /-- the symbol of the generic function -/
  generic : String
  /-- the arguments, one for each parameter, in order -/
  args : List GenericArg
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- A Millipede function as Core: its symbol, its signature and its body. The body sees the
parameters as variables, the last parameter at index 0. This is data the compiler
translates. -/
public structure Fn where
  /-- the symbol under which the function is compiled and called -/
  name : String
  /-- the function's signature -/
  sig : Sig
  /-- the body, a Core term -/
  body : Exp
  /-- whether the function publishes its body for inlining -/
  inline : Bool := false
  /-- the parameters of a generic function, empty for one that is not generic; the signature and
  body name type parameter `k` as `Generic.typeHole k` and size parameter `k` as
  `Generic.sizeHole k`, and the function is compiled only as its instances -/
  params : List GenericParam := []
  /-- the labels the label check reads, none for a function that names no label -/
  labels : Option LabelInfo := none

/-- A Millipede module as Core: its functions in order of definition, and the signatures of the
functions it imports. A function calls only functions before it or imports. This is data, the
input of the compiler. -/
public structure Module where
  /-- the module's name, used for its object file -/
  name : String
  /-- the functions defined by the module, in order of definition -/
  fns : List Fn
  /-- the imported functions, by symbol, with their signatures -/
  imports : List (String × Sig)
  /-- the instances of generic functions, of this module or imported, that the functions call,
  each under the symbol `Generic.instanceSymbol` gives it -/
  instances : List Instance := []

end Millipede.Core

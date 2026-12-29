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
  deriving @[expose]DecidableEq, Repr, Inhabited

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
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The checked forms of arithmetic, which test at run time and return a `Result`. -/
public inductive CheckedOp where
  /-- `+?` -/
  | add
  /-- `-?` -/
  | sub
  /-- `*?` -/
  | mul
  deriving @[expose]DecidableEq, Repr, Inhabited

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
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The signature of a function, which is all that a caller sees of it besides its contract and
its bounds. The calling convention is computed from it. -/
public structure Sig where
  /-- the types of the parameters; a reference or slice parameter has a `ref` or `slice` type -/
  params : List Ty
  /-- the type of the result -/
  result : Ty
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- What a call calls: a Millipede function by symbol, or an extern. -/
public inductive Callee where
  /-- a Millipede function, of this module or an import, named by its symbol -/
  | fn (sym : String)
  /-- a C function declared with `mp extern c` -/
  | externC (sym : String)
  /-- a direct system call with this number -/
  | syscall (number : Nat)
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- A label of a function's signature over the two labels public and secret, which Core's label
check reads: secret when `secret` is, or when one of the function's label variables `vars` is
instantiated secret. This is data. -/
public structure SigLabel where
  /-- whether the label is secret whatever its variables are -/
  secret : Bool := false
  /-- the label variables it joins, by number -/
  vars : List Nat := []
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The label at an instantiation `inst` of the label variables. -/
@[expose]
public def SigLabel.at (inst : Nat → Bool) (label : SigLabel) : Bool :=
  label.secret || label.vars.any inst

/-- A tree of boolean labels for a value: a leaf holds one boolean label, and a structure node
holds its own label together with one tree per field. This is data. -/
public inductive LabelTree where
  /-- a single boolean label -/
  | leaf (secret : Bool)
  /-- a structure node with its own label and one tree per field -/
  | node (secret : Bool) (fields : List LabelTree)
  deriving Inhabited

mutual
@[expose]
public def LabelTree.decEq : (a b : LabelTree) → Decidable (a = b)
  | .leaf s, .leaf s' =>
    if h : s = s' then isTrue (by rw [h])
    else
      isFalse
        (by
          intro e; cases e; exact h rfl)
  | .node s fs, .node s' fs' =>
    if hs : s = s' then
      match LabelTree.decEqList fs fs' with
      | isTrue h => isTrue (by rw [hs, h])
      | isFalse h =>
        isFalse
          (by
            intro e; cases e; exact h rfl)
    else
      isFalse
        (by
          intro e; cases e; exact hs rfl)
  | .leaf _, .node _ _ =>
    isFalse
      (by
        intro e; cases e)
  | .node _ _, .leaf _ =>
    isFalse
      (by
        intro e; cases e)
@[expose]
public def LabelTree.decEqList : (a b : List LabelTree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match LabelTree.decEq x y, LabelTree.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ =>
      isFalse
        (by
          intro e; cases e; exact h1 rfl)
    | _, isFalse h2 =>
      isFalse
        (by
          intro e; cases e; exact h2 rfl)
  | [], _ :: _ =>
    isFalse
      (by
        intro e; cases e)
  | _ :: _, [] =>
    isFalse
      (by
        intro e; cases e)
end

public instance : DecidableEq LabelTree :=
  LabelTree.decEq

public partial def LabelTree.repr : LabelTree → Std.Format
  | .leaf s => f!"LabelTree.leaf {s}"
  | .node s fs => f!"LabelTree.node {s} [{Std.Format.joinSep (fs.map LabelTree.repr) ", "}]"

public instance : Repr LabelTree :=
  ⟨fun t _ => LabelTree.repr t⟩

mutual
/-- Whether any part of `t` is secret. -/
@[expose]
public def LabelTree.isSecret : LabelTree → Bool
  | .leaf s => s
  | .node s fs => s || LabelTree.anySecretList fs
/-- Whether any tree in `fs` has a secret part. -/
@[expose]
public def LabelTree.anySecretList : List LabelTree → Bool
  | [] => false
  | f :: fs => f.isSecret || LabelTree.anySecretList fs
end

mutual
/-- Whether every part of `t` is secret. -/
@[expose]
public def LabelTree.allSecret : LabelTree → Bool
  | .leaf s => s
  | .node s fs => s || (!fs.isEmpty && LabelTree.allSecretList fs)
/-- Whether every tree in `fs` is all-secret. -/
@[expose]
public def LabelTree.allSecretList : List LabelTree → Bool
  | [] => true
  | f :: fs => f.allSecret && LabelTree.allSecretList fs
end

/-- Raise a `LabelTree` by `pc`. -/
@[expose]
public def LabelTree.raise (pc : Bool) : LabelTree → LabelTree
  | .leaf s => .leaf (s || pc)
  | .node s fs => .node (s || pc) fs

/-- The `LabelTree` of field `k` of a `LabelTree`. -/
@[expose]
public def LabelTree.field (t : LabelTree) (k : Nat) : LabelTree :=
  match t with
  | .leaf s => .leaf s
  | .node _ fs => if t.allSecret then .leaf true else fs.getD k (.leaf false)

/-- The `LabelTree` at field path `sel` within `t`. -/
@[expose]
public def LabelTree.atPath (t : LabelTree) : List Nat → LabelTree
  | [] => t
  | k :: ks => (t.field k).atPath ks

mutual
/-- The join of two `LabelTree`s. -/
@[expose]
public def LabelTree.join : LabelTree → LabelTree → LabelTree
  | .leaf false, b => b
  | a, .leaf false => a
  | .leaf true, _ => .leaf true
  | _, .leaf true => .leaf true
  | .node x xs, .node y ys =>
    if LabelTree.allSecret (.node x xs) || LabelTree.allSecret (.node y ys) then .leaf true
    else .node (x || y) (LabelTree.joinList xs ys)
/-- Pointwise join of two lists of `LabelTree`s, padding the shorter with public leaves. -/
@[expose]
public def LabelTree.joinList : List LabelTree → List LabelTree → List LabelTree
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => LabelTree.join x y :: LabelTree.joinList xs ys
end

mutual
/-- Whether `a` flows to `b`. -/
@[expose]
public def LabelTree.le : LabelTree → LabelTree → Bool
  | .leaf x, .leaf y => !x || y
  | .leaf x, .node y ys => !x || LabelTree.allSecret (.node y ys)
  | .node x xs, .leaf y => y || !LabelTree.isSecret (.node x xs)
  | .node x xs, .node y ys =>
    LabelTree.allSecret (.node y ys) ||
      (!LabelTree.allSecret (.node x xs) && !x && LabelTree.leList xs ys)
/-- Pointwise flow check of two lists of `LabelTree`s. -/
@[expose]
public def LabelTree.leList : List LabelTree → List LabelTree → Bool
  | [], _ => true
  | x :: xs, [] => !x.isSecret && LabelTree.leList xs []
  | x :: xs, y :: ys => LabelTree.le x y && LabelTree.leList xs ys
end

/-- Update element `k` of a list of `LabelTree`s, padding with public leaves if needed. -/
@[expose]
public def LabelTree.updateAt : List LabelTree → Nat → (LabelTree → LabelTree) → List LabelTree
  | [], 0, f => [f (.leaf false)]
  | [], k + 1, f => .leaf false :: LabelTree.updateAt [] k f
  | x :: xs, 0, f => f x :: xs
  | x :: xs, k + 1, f => x :: LabelTree.updateAt xs k f

/-- Raise `t` at field path `sel` to at least `need`. -/
@[expose]
public def LabelTree.raiseAt : LabelTree → List Nat → LabelTree → LabelTree
  | t, [], need => t.join need
  | .leaf s, k :: ks, need =>
    if s then .leaf true else .node false (LabelTree.updateAt [] k (LabelTree.raiseAt · ks need))
  | .node s fs, k :: ks, need =>
    if LabelTree.allSecret (.node s fs) then .leaf true
    else .node false (LabelTree.updateAt fs k (LabelTree.raiseAt · ks need))

/-- Raise field `k` of `fs` at remaining path `ks` to at least `need`. -/
public abbrev LabelTree.raiseAtList (fs : List LabelTree) (k : Nat) (ks : List Nat)
    (need : LabelTree) : List LabelTree :=
  LabelTree.updateAt fs k (LabelTree.raiseAt · ks need)

/-- A tree of signature labels for a parameter or result, which may have per-field labels on a
structure. This is data. -/
public inductive SigLabelTree where
  /-- a single signature label -/
  | leaf (label : SigLabel)
  /-- a structure node with its own signature label and one tree per field -/
  | node (label : SigLabel) (fields : List SigLabelTree)
  deriving Inhabited

mutual
@[expose]
public def SigLabelTree.decEq : (a b : SigLabelTree) → Decidable (a = b)
  | .leaf l, .leaf l' =>
    if h : l = l' then isTrue (by rw [h])
    else
      isFalse
        (by
          intro e; cases e; exact h rfl)
  | .node l fs, .node l' fs' =>
    if hl : l = l' then
      match SigLabelTree.decEqList fs fs' with
      | isTrue h => isTrue (by rw [hl, h])
      | isFalse h =>
        isFalse
          (by
            intro e; cases e; exact h rfl)
    else
      isFalse
        (by
          intro e; cases e; exact hl rfl)
  | .leaf _, .node _ _ =>
    isFalse
      (by
        intro e; cases e)
  | .node _ _, .leaf _ =>
    isFalse
      (by
        intro e; cases e)
@[expose]
public def SigLabelTree.decEqList : (a b : List SigLabelTree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match SigLabelTree.decEq x y, SigLabelTree.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ =>
      isFalse
        (by
          intro e; cases e; exact h1 rfl)
    | _, isFalse h2 =>
      isFalse
        (by
          intro e; cases e; exact h2 rfl)
  | [], _ :: _ =>
    isFalse
      (by
        intro e; cases e)
  | _ :: _, [] =>
    isFalse
      (by
        intro e; cases e)
end

public instance : DecidableEq SigLabelTree :=
  SigLabelTree.decEq

public partial def SigLabelTree.repr : SigLabelTree → Std.Format
  | .leaf l => f!"SigLabelTree.leaf {Repr.reprPrec l 0}"
  | .node l fs =>
    f!"SigLabelTree.node {Repr.reprPrec l 0} [{Std.Format.joinSep (fs.map SigLabelTree.repr) ", "}]"

public instance : Repr SigLabelTree :=
  ⟨fun t _ => SigLabelTree.repr t⟩

mutual
/-- Instantiate a `SigLabelTree` at `inst`. -/
@[expose]
public def SigLabelTree.at (inst : Nat → Bool) : SigLabelTree → LabelTree
  | .leaf l => .leaf (l.at inst)
  | .node l fs => .node (l.at inst) (SigLabelTree.atList inst fs)
/-- Instantiate a list of `SigLabelTree`s at `inst`. -/
@[expose]
public def SigLabelTree.atList (inst : Nat → Bool) : List SigLabelTree → List LabelTree
  | [] => []
  | f :: fs => f.at inst :: SigLabelTree.atList inst fs
end

mutual
/-- Whether every label variable in `t` is below `vars`. -/
@[expose]
public def SigLabelTree.closed (vars : Nat) : SigLabelTree → Bool
  | .leaf l => l.vars.all (· < vars)
  | .node l fs => l.vars.all (· < vars) && SigLabelTree.closedList vars fs
/-- Whether every label variable in `fs` is below `vars`. -/
@[expose]
public def SigLabelTree.closedList (vars : Nat) : List SigLabelTree → Bool
  | [] => true
  | f :: fs => f.closed vars && SigLabelTree.closedList vars fs
end

mutual
/-- Whether `t` names no label variable. -/
@[expose]
public def SigLabelTree.fixed : SigLabelTree → Bool
  | .leaf l => l.vars.isEmpty
  | .node l fs => l.vars.isEmpty && SigLabelTree.fixedList fs
/-- Whether every tree in `fs` names no label variable. -/
@[expose]
public def SigLabelTree.fixedList : List SigLabelTree → Bool
  | [] => true
  | f :: fs => f.fixed && SigLabelTree.fixedList fs
end

mutual
/-- Whether `t` names label variable `var`. -/
@[expose]
public def SigLabelTree.hasVar (var : Nat) : SigLabelTree → Bool
  | .leaf l => l.vars.contains var
  | .node l fs => l.vars.contains var || SigLabelTree.hasVarList var fs
/-- Whether any tree in `fs` names `var`. -/
@[expose]
public def SigLabelTree.hasVarList (var : Nat) : List SigLabelTree → Bool
  | [] => false
  | f :: fs => f.hasVar var || SigLabelTree.hasVarList var fs
end

mutual
/-- Whether `var` must be secret so that `arg` flows to `param`. -/
@[expose]
public def SigLabelTree.instOf (var : Nat) : SigLabelTree → LabelTree → Bool
  | .leaf l, arg => arg.isSecret && l.vars.contains var
  | .node l fs, .leaf s => s && (l.vars.contains var || SigLabelTree.hasVarList var fs)
  | .node l fs, .node s afs =>
    (s && (l.vars.contains var || SigLabelTree.hasVarList var fs)) ||
      SigLabelTree.instOfList var fs afs
/-- Pairwise `instOf` over field lists. -/
@[expose]
public def SigLabelTree.instOfList (var : Nat) : List SigLabelTree → List LabelTree → Bool
  | [], _ => false
  | _ :: _, [] => false
  | pf :: pfs, af :: afs => SigLabelTree.instOf var pf af || SigLabelTree.instOfList var pfs afs
end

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
  /-- per-field label tree of each parameter, when any parameter is a struct with per-field labels -/
  paramTrees : List (Option SigLabelTree) := []
  /-- per-field label tree of each exclusive parameter's final value -/
  finalTrees : List (Option SigLabelTree) := []
  /-- per-field label tree of the result -/
  resultTree : Option SigLabelTree := none
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The `SigLabelTree` of parameter `k` of `own`. -/
@[expose]
public def FnLabels.paramTree (own : FnLabels) (k : Nat) : SigLabelTree :=
  (own.paramTrees[k]?.join).getD (.leaf (own.params.getD k {}))

/-- The `SigLabelTree`s of all parameters of `own`. -/
@[expose]
public def FnLabels.paramTreesList (own : FnLabels) : List SigLabelTree :=
  (List.range own.params.length).map own.paramTree

/-- The `SigLabelTree` of final value `k` of `own`. -/
@[expose]
public def FnLabels.finalTree (own : FnLabels) (k : Nat) : SigLabelTree :=
  (own.finalTrees[k]?.join).getD (.leaf (own.finals.getD k {}))

/-- The `SigLabelTree`s of all final values of `own`. -/
@[expose]
public def FnLabels.finalTreesList (own : FnLabels) : List SigLabelTree :=
  (List.range own.finals.length).map own.finalTree

/-- The `SigLabelTree` of the result of `own`. -/
@[expose]
public def FnLabels.resTree (own : FnLabels) : SigLabelTree :=
  own.resultTree.getD (.leaf own.result)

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
@[expose]
public def ExpList.ofList : List Exp → ExpList
  | [] => .nil
  | e :: es => .cons e (ExpList.ofList es)

/-- A parameter of a generic function: a type or a size, named as the program names it. -/
public inductive GenericParam where
  /-- a type parameter, which stands for a type that is not linear -/
  | type (name : String)
  /-- a size parameter, which stands for a number known before the program runs -/
  | size (name : String)
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- An argument of an instance of a generic function, given for one of its parameters. -/
public inductive GenericArg where
  /-- the type given for a type parameter -/
  | type (ty : Ty)
  /-- the number given for a size parameter -/
  | size (n : Nat)
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- An instance of a generic function that a module calls: the generic function's symbol and an
argument for each of its parameters. This is data. -/
public structure Instance where
  /-- the symbol of the generic function -/
  generic : String
  /-- the arguments, one for each parameter, in order -/
  args : List GenericArg
  deriving @[expose]DecidableEq, Repr, Inhabited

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

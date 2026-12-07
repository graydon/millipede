module

public import Millipede.Meta.Loop

/-!
# Typed terms of a body

A typed term is a Core term whose variables and values carry Lean types, so that it has two
meanings. Its erasure `Exp.erase` forgets the types and is the Core term the compiler translates,
and its denotation `Exp.den` runs it on Lean values in the `Option` monad. `mp def` writes the
typed term of a body, and the normal form of the function is the denotation partially evaluated
at that term, so the normal form and the denotation are equal by definition.

The denotation is written in continuation-passing style, so that each node of the term becomes
the node of the normal form that a programmer would write: a `let` for each named variable, a
`bind` after each partial operation and call, and an `if` whose branches run the rest of the
body. An `if` followed by more statements is a join: its branches give back the variables they
assign, and the rest of the body runs once after a `bind`, so the normal form does not double
with each `if`.

A type code `Code` is a Lean type with its `Data` instance, which gives the Core type and value.
The functions that compute Lean types from codes, `Store` and `Fun`, are unfolded only by the
partial evaluation, never in a proof about a program.
-/

@[expose] public section

namespace Millipede.Typed

open Millipede.Core (BinOp UnOp Width)

/-- A type code: a Lean type and its encoding as a Core value. This is data. -/
structure Code where
  /-- the Lean type -/
  lean : Type
  /-- its Core type and the Core value of each of its values -/
  data : Data lean

namespace Code

/-- The Core type of a code. -/
abbrev ty (c : Code) : Core.Ty := @Data.ty c.lean c.data

/-- The Core value of a Lean value of a code. -/
abbrev val (c : Code) (x : c.lean) : Core.Val := @Data.toVal c.lean c.data x

/-- `Unit`. -/
def unit : Code := ⟨Unit, inferInstance⟩

end Code

/-- The Lean type of a scalar. -/
abbrev _root_.Millipede.Core.Scalar.lean : Core.Scalar → Type
  | .u64 => UInt64
  | .u8 => UInt8
  | .bool => Bool
  | .usize => usize

/-- The code of a scalar. -/
abbrev _root_.Millipede.Core.Scalar.code : Core.Scalar → Code
  | .u64 => ⟨UInt64, inferInstance⟩
  | .u8 => ⟨UInt8, inferInstance⟩
  | .bool => ⟨Bool, inferInstance⟩
  | .usize => ⟨usize, inferInstance⟩

/-- The value of a numeral of a scalar type; a `Bool` numeral is 0 or 1. -/
def ofNat : (s : Core.Scalar) → Nat → s.code.lean
  | .u64, n => (OfNat.ofNat n : UInt64)
  | .u8, n => (OfNat.ofNat n : UInt8)
  | .bool, n => match n with
    | 0 => false
    | _ => true
  | .usize, n => (OfNat.ofNat n : usize)

/-- The values of a list of codes, the innermost variable first. A store of the cells a body
sees, and the tuple a join gives back. -/
def Store : List Code → Type
  | [] => Unit
  | c :: cs => c.lean × Store cs

/-- The Core cells that hold a store's values, innermost first. -/
def Store.cells : {codes : List Code} → Store codes → List Core.Val
  | [], _ => []
  | c :: _, s => c.val s.1 :: Store.cells s.2

/-- A variable of a scope, by de Bruijn index, with its code. -/
inductive Var : List Code → Code → Type 1
  /-- the innermost variable -/
  | zero {c : Code} {scope : List Code} : Var (c :: scope) c
  /-- a variable bound outside the innermost one -/
  | succ {c d : Code} {scope : List Code} : Var scope c → Var (d :: scope) c

namespace Var

/-- The de Bruijn index of a variable. -/
def idx {scope : List Code} {c : Code} : Var scope c → Nat
  | .zero => 0
  | .succ v => v.idx + 1

/-- The value of a variable in a store. -/
def get {scope : List Code} {c : Code} : Var scope c → Store scope → c.lean
  | .zero, s => s.1
  | .succ v, s => v.get s.2

/-- A store with a variable's value replaced. -/
def set {scope : List Code} {c : Code} : Var scope c → Store scope → c.lean → Store scope
  | .zero, s, x => (x, s.2)
  | .succ v, s, x => (s.1, v.set s.2 x)

end Var

/-- `named n x` is `x`. The denotation binds each variable of the program as `let y := named n x`,
and `mp def` gives the `let` the variable's name `n` and drops `named`. -/
@[reducible] def named {α : Type} (_name : String) (x : α) : α := x

/-- Run `k` on `x`, bound by a `let` that carries the name of a variable of the program, or passed
as it is for a temporary. -/
def bindName {α β : Type} (name : Option String) (x : α) (k : α → β) : β :=
  match name with
  | some n => let y := named n x; k y
  | none => k x

/-- An atom of a typed term: a variable, a numeral that fits its type on every target, or `()`. -/
inductive Atom (scope : List Code) : Code → Type 1
  /-- a variable -/
  | var {c : Code} (v : Var scope c) : Atom scope c
  /-- a numeral of a scalar type -/
  | lit (s : Core.Scalar) (n : Nat) (fits : n < s.size Width.w32) : Atom scope s.code
  /-- `()` -/
  | unit : Atom scope Code.unit

namespace Atom

/-- The Core atom. -/
def erase {scope : List Code} {c : Code} : Atom scope c → Core.Atom
  | .var v => .var v.idx
  | .lit s n _ => .lit s n
  | .unit => .unit

/-- The value of an atom in a store. -/
def den {scope : List Code} {c : Code} : Atom scope c → Store scope → c.lean
  | .var v, s => v.get s
  | .lit s n _, _ => ofNat s n
  | .unit, _ => ()

end Atom

/-- `Arr`, the code of an array of `n` values of code `c`. -/
def Code.arr (c : Code) (n : Nat) : Code := ⟨Arr c.lean n, @instDataArr c.lean n c.data⟩

/-- A field of a structure of code `c`, of code `d`: its number, its projection and its update,
with the evidence that they select and update the same field of the encoding as Core does. This
is a mix: `idx`, `get` and `set` are data and the rest is evidence. -/
structure Field (c d : Code) where
  /-- the field's number, which Core selects -/
  idx : Nat
  /-- the field's value -/
  get : c.lean → d.lean
  /-- the structure with the field replaced -/
  set : c.lean → d.lean → c.lean
  /-- Core selects the field's encoding -/
  get_val : ∀ x, (c.val x).get [idx] = some (d.val (get x))
  /-- Core replaces the field's encoding -/
  set_val : ∀ x y, (c.val x).set [idx] (d.val y) = some (c.val (set x y))

/-- A function that builds a value of code `c` from values of the codes `cs`, curried. -/
def Build : List Code → Code → Type
  | [], c => c.lean
  | p :: ps, c => p.lean → Build ps c

/-- Apply a function that builds a value to the values of a store, first value first. -/
def Build.apply {c : Code} : {cs : List Code} → Build cs c → Store cs → c.lean
  | [], f, _ => f
  | _ :: _, f, s => Build.apply (f s.1) s.2

/-- How a value of code `c` is built from values of the codes `cs`, a structure from its fields or
an array from its elements, with the evidence that its encoding is the aggregate of theirs. This
is a mix: `build` is data and `build_val` evidence. -/
structure Shape (cs : List Code) (c : Code) where
  /-- the constructor, curried -/
  build : Build cs c
  /-- the encoding of a value built is the aggregate of its parts' -/
  build_val : ∀ s, c.val (build.apply s) = .agg s.cells

/-- A place of a typed term: a variable, which carries its name, a field of a structure place, or
an element of an array place. -/
inductive Place (scope : List Code) : Code → Type 1
  /-- a variable and its name -/
  | var {c : Code} (name : String) (v : Var scope c) : Place scope c
  /-- a field of a structure place -/
  | field {c d : Code} (base : Place scope c) (f : Field c d) : Place scope d
  /-- an element of an array place, at the index an atom holds -/
  | elem {c : Code} {n : Nat} (base : Place scope (Code.arr c n))
      (i : Atom scope (Core.Scalar.code .usize)) : Place scope c

namespace Place

variable {scope : List Code}

/-- The Core place. -/
def erase {c : Code} : Place scope c → Core.Place
  | .var _ v => .var v.idx
  | .field base f => .field base.erase f.idx
  | .elem base i => .index base.erase i.erase

/-- The de Bruijn index of the place's variable. -/
def root {c : Code} : Place scope c → Nat
  | .var _ v => v.idx
  | .field base _ => base.root
  | .elem base _ => base.root

/-- Pass the place's value in a store to `k`; an element out of range has none. -/
def getK {A : Type} {c : Code} : Place scope c → Store scope → (c.lean → Option A) → Option A
  | .var _ v, s, k => k (v.get s)
  | .field base f, s, k => base.getK s fun x => k (f.get x)
  | .elem base i, s, k => base.getK s fun a => bind (Op.idx a (i.den s)) k

/-- Pass the store with the place's value replaced by `y` to `k`, binding the variable's new value
by a `let` that carries its name; an element out of range has none. -/
def setK {A : Type} {c : Code} : Place scope c → Store scope → c.lean → (Store scope → Option A) →
    Option A
  | .var n v, s, y, k => let x := named n y; k (v.set s x)
  | .field base f, s, y, k => base.getK s fun x => base.setK s (f.set x y) k
  | .elem base i, s, y, k =>
    base.getK s fun a => bind (Op.set a (i.den s) y) fun a' => base.setK s a' k

end Place


/-- The atoms passed to a call, one for each parameter code. -/
inductive Atoms (scope : List Code) : List Code → Type 1
  /-- no atoms -/
  | nil : Atoms scope []
  /-- an atom, then the rest -/
  | cons {c : Code} {cs : List Code} (a : Atom scope c) (rest : Atoms scope cs) :
      Atoms scope (c :: cs)

/-- The Core atoms of a call. -/
def Atoms.erase {scope : List Code} {cs : List Code} : Atoms scope cs → List Core.Atom
  | .nil => []
  | .cons a rest => a.erase :: rest.erase

/-- The store of the atoms' values, first atom first. -/
def Atoms.store {scope cs : List Code} : Atoms scope cs → Store scope → Store cs
  | .nil, _ => ()
  | .cons a rest, s => (a.den s, rest.store s)

/-- A function of the normal form, curried over its parameters' codes. -/
def Fun : List Code → Code → Type
  | [], result => Option result.lean
  | p :: ps, result => p.lean → Fun ps result

/-- Apply a function to the values of a call's atoms. -/
def Atoms.apply {scope : List Code} {result : Code} {cs : List Code} :
    Atoms scope cs → Store scope → Fun cs result → Option result.lean
  | .nil, _, f => f
  | .cons a rest, s, f => rest.apply s (f (a.den s))

/-- The function whose body is `body`, on the store of its parameters, the last innermost, over
the store `outer`. -/
def Fun.lam {result : Code} : (params : List Code) → {scope : List Code} →
    (Store (params.reverseAux scope) → Option result.lean) → Store scope → Fun params result
  | [], _, body, outer => body outer
  | _ :: ps, _, body, outer => fun x => Fun.lam ps body (x, outer)

/-- Whether every parameter of a list of codes is passed by value, as a scalar or a structure is,
so that a call passes its arguments as they are and gives back no final values. -/
def byValue (params : List Code) : Bool := params.all fun p => !p.ty.isByRef

/-- A function that a body calls: its normal form, which a call names as a constant, and its
symbol. This is a mix: `byValueParams` is evidence and the rest is data. -/
structure Callee where
  /-- the codes of the parameters -/
  params : List Code
  /-- the code of the result -/
  result : Code
  /-- the callee's normal form -/
  fn : Fun params result
  /-- the symbol a Core call names -/
  sym : String
  /-- every parameter is passed by value -/
  byValueParams : byValue params = true

/-- The Core signature of a callee. -/
def Callee.sig (g : Callee) : Core.Sig := ⟨g.params.map Code.ty, g.result.ty⟩

/-- The result type of a binary operation on a scalar type: `Bool` for a comparison. -/
abbrev binResult : BinOp → Core.Scalar → Core.Scalar
  | .eq, _ | .ne, _ | .lt, _ | .le, _ => .bool
  | _, s => s

/-- The result type of a unary operation on a scalar type. -/
abbrev unResult : UnOp → Core.Scalar → Core.Scalar
  | .not, s => s
  | .toU64, _ => .u64
  | .toU8, _ | .toU8W, _ => .u8
  | .toUsize, _ => .usize

/-- A binary operation on Lean values, passed to `k`: a partial one through `bind`, and `none`
for an operation a type does not have. -/
def binK {A : Type} (op : BinOp) (s : Core.Scalar) (a b : s.code.lean)
    (k : (binResult op s).code.lean → Option A) : Option A :=
  match op with
  | .add =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.add (α := UInt64) a b) k
    | .u8, a, b, k => bind (Op.add (α := UInt8) a b) k
    | .bool, _, _, _ => none
    | .usize, a, b, k => bind (Op.add (α := usize) a b) k
  | .sub =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.sub (α := UInt64) a b) k
    | .u8, a, b, k => bind (Op.sub (α := UInt8) a b) k
    | .bool, _, _, _ => none
    | .usize, a, b, k => bind (Op.sub (α := usize) a b) k
  | .mul =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.mul (α := UInt64) a b) k
    | .u8, a, b, k => bind (Op.mul (α := UInt8) a b) k
    | .bool, _, _, _ => none
    | .usize, a, b, k => bind (Op.mul (α := usize) a b) k
  | .div =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.div (α := UInt64) a b) k
    | .u8, a, b, k => bind (Op.div (α := UInt8) a b) k
    | .bool, _, _, _ => none
    | .usize, a, b, k => bind (Op.div (α := usize) a b) k
  | .mod =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.mod (α := UInt64) a b) k
    | .u8, a, b, k => bind (Op.mod (α := UInt8) a b) k
    | .bool, _, _, _ => none
    | .usize, a, b, k => bind (Op.mod (α := usize) a b) k
  | .addW =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) + b)
    | .u8, a, b, k => k ((a : UInt8) + b)
    | .bool, _, _, _ => none
    | .usize, _, _, _ => none
  | .subW =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) - b)
    | .u8, a, b, k => k ((a : UInt8) - b)
    | .bool, _, _, _ => none
    | .usize, _, _, _ => none
  | .mulW =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) * b)
    | .u8, a, b, k => k ((a : UInt8) * b)
    | .bool, _, _, _ => none
    | .usize, _, _, _ => none
  | .band =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) &&& b)
    | .u8, a, b, k => k ((a : UInt8) &&& b)
    | .bool, a, b, k => k ((a : Bool) && b)
    | .usize, _, _, _ => none
  | .bor =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) ||| b)
    | .u8, a, b, k => k ((a : UInt8) ||| b)
    | .bool, a, b, k => k ((a : Bool) || b)
    | .usize, _, _, _ => none
  | .bxor =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) ^^^ b)
    | .u8, a, b, k => k ((a : UInt8) ^^^ b)
    | .bool, a, b, k => k ((a : Bool) ^^ b)
    | .usize, _, _, _ => none
  | .shl =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.shl (α := UInt64) 64 a b) k
    | .u8, a, b, k => bind (Op.shl (α := UInt8) 8 a b) k
    | .bool, _, _, _ => none
    | .usize, _, _, _ => none
  | .shr =>
    match s, a, b, k with
    | .u64, a, b, k => bind (Op.shr (α := UInt64) 64 a b) k
    | .u8, a, b, k => bind (Op.shr (α := UInt8) 8 a b) k
    | .bool, _, _, _ => none
    | .usize, _, _, _ => none
  | .eq =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) == b)
    | .u8, a, b, k => k ((a : UInt8) == b)
    | .bool, a, b, k => k ((a : Bool) == b)
    | .usize, a, b, k => k ((a : usize) == b)
  | .ne =>
    match s, a, b, k with
    | .u64, a, b, k => k ((a : UInt64) != b)
    | .u8, a, b, k => k ((a : UInt8) != b)
    | .bool, a, b, k => k ((a : Bool) != b)
    | .usize, a, b, k => k ((a : usize) != b)
  | .lt =>
    match s, a, b, k with
    | .u64, a, b, k => k (decide ((a : UInt64) < b))
    | .u8, a, b, k => k (decide ((a : UInt8) < b))
    | .bool, _, _, _ => none
    | .usize, a, b, k => k (decide ((a : usize) < b))
  | .le =>
    match s, a, b, k with
    | .u64, a, b, k => k (decide ((a : UInt64) ≤ b))
    | .u8, a, b, k => k (decide ((a : UInt8) ≤ b))
    | .bool, _, _, _ => none
    | .usize, a, b, k => k (decide ((a : usize) ≤ b))

/-- A unary operation on a Lean value, passed to `k`: a partial one through `bind`, and `none` for
an operation a type does not have. -/
def unK {A : Type} (op : UnOp) (s : Core.Scalar) (a : s.code.lean)
    (k : (unResult op s).code.lean → Option A) : Option A :=
  match op with
  | .not =>
    match s, a, k with
    | .u64, a, k => k (~~~(a : UInt64))
    | .u8, a, k => k (~~~(a : UInt8))
    | .bool, a, k => k (!(a : Bool))
    | .usize, _, _ => none
  | .toU64 =>
    match s, a, k with
    | .u64, a, k => k (a : UInt64)
    | .u8, a, k => k (UInt8.toUInt64 a)
    | .bool, _, _ | .usize, _, _ => none
  | .toU8 =>
    match s, a, k with
    | .u64, a, k => bind (Op.wordToU8 a) k
    | .usize, a, k => bind (Op.usizeToU8 a) k
    | .u8, _, _ | .bool, _, _ => none
  | .toU8W =>
    match s, a, k with
    | .u64, a, k => k (UInt64.toUInt8 a)
    | .u8, _, _ | .bool, _, _ | .usize, _, _ => none
  | .toUsize =>
    match s, a, k with
    | .u64, a, k => bind (Op.wordToUsize a) k
    | .u8, a, k => k (UInt8.toNat a)
    | .bool, _, _ | .usize, _, _ => none

/-- The variables an `if` or a loop assigns, each with the name the program gives it, which a join
gives back and a loop carries from one iteration to the next. -/
inductive Vars (scope : List Code) : List Code → Type 1
  /-- no variables -/
  | nil : Vars scope []
  /-- a variable and its name, then the rest -/
  | cons {c : Code} {cs : List Code} (name : String) (v : Var scope c) (rest : Vars scope cs) :
      Vars scope (c :: cs)

namespace Vars

/-- The de Bruijn indices of the variables. -/
def idxs {scope cs : List Code} : Vars scope cs → List Nat
  | .nil => []
  | .cons _ v rest => v.idx :: rest.idxs

/-- The variables' values in a store. -/
def pick {scope cs : List Code} : Vars scope cs → Store scope → Store cs
  | .nil, _ => ()
  | .cons _ v rest, s => (v.get s, rest.pick s)

/-- Run `k` on a store with the variables' values replaced by those of a tuple, each bound by a
`let` that carries its name. -/
def unpick {scope cs : List Code} {A : Type} : Vars scope cs → Store cs → Store scope →
    (Store scope → Option A) → Option A
  | .nil, _, s, k => k s
  | .cons n v rest, p, s, k => let y := named n p.1; rest.unpick p.2 (v.set s y) k

/-- Whether each variable of the scope is one of the variables or one that `keeps` holds of, so
that a term which keeps the others changes nothing but the variables. -/
def covers {scope cs : List Code} (vars : Vars scope cs) (keeps : Nat → Bool) : Bool :=
  (List.range scope.length).all fun i => vars.idxs.contains i || keeps i

end Vars

/-- The values of a list of codes as a program writes their tuple: `()`, the value, or the first
value paired with the tuple of the rest. A join gives back the variables it assigns as a tuple,
and a loop carries them as one. -/
def Tuple : List Code → Type
  | [] => Unit
  | [c] => c.lean
  | c :: cs => c.lean × Tuple cs

namespace Tuple

/-- The tuple of a store's values. -/
def ofStore : {cs : List Code} → Store cs → Tuple cs
  | [], _ => ()
  | [_], s => s.1
  | _ :: _ :: _, s => (s.1, ofStore s.2)

/-- The store of a tuple's values. -/
def toStore : {cs : List Code} → Tuple cs → Store cs
  | [], _ => ()
  | [_], x => (x, ())
  | _ :: _ :: _, x => (x.1, toStore x.2)

end Tuple

/-- What a run of a term goes on to from the store where it leaves the term: a `return` with its
value, a `break`, a `continue`, or the end of the term with its value. This is data. -/
structure Kont (result : Code) (scope : List Code) (c : Code) (A : Type) where
  /-- what a `return` goes on to -/
  ret : Store scope → result.lean → Option A
  /-- what a `break` goes on to -/
  brk : Store scope → Option A
  /-- what a `continue` goes on to -/
  cont : Store scope → Option A
  /-- what the end of the term goes on to -/
  next : Store scope → c.lean → Option A

/-- `Empty`, the type of what a loop without `return` returns. -/
def Code.empty : Code := ⟨Empty, inferInstance⟩

/-- The code of the value with which a loop leaves the function: the result's, or `Empty` for a
loop without `return`. -/
def retCode (returns : Bool) (result : Code) : Code :=
  match returns with
  | true => result
  | false => Code.empty

/-- The step with which an iteration returns `x` with the carried state `s`, in a loop that
returns; a loop without `return` has none. -/
def retStep {result : Code} {β : Type} : (returns : Bool) → result.lean → β →
    Option (Loop.Step (retCode returns result).lean β)
  | true, x, s => pure (.ret x s)
  | false, _, _ => none

/-- What follows a loop: the function's return when the loop returned, and otherwise `next`. -/
def afterLoop {result : Code} {A : Type} : (returns : Bool) → Option (retCode returns result).lean →
    (result.lean → Option A) → Option A → Option A
  | true, r, ret, next => Loop.after r ret next
  | false, _, _, next => next

/-- The value a joined branch gives back: its own, or in a join whose branch may return, either
the value it returns or its own. -/
def joinVal (returns : Bool) (result c : Code) : Type :=
  match returns with
  | false => c.lean
  | true => result.lean ⊕ c.lean

/-- A joined branch's return of `x` with the variables `t`; a join whose branches never return
has none. -/
def joinRet {result c : Code} {β : Type} : (returns : Bool) → result.lean → β →
    Option (joinVal returns result c × β)
  | true, x, t => pure (.inl x, t)
  | false, _, _ => none

/-- A joined branch's own value `x`. -/
def joinNext {result c : Code} : (returns : Bool) → c.lean → joinVal returns result c
  | true, x => .inr x
  | false, x => x

/-- What follows a join: the function's return when the branch returned, and otherwise `next`. -/
def afterJoin {result c : Code} {A : Type} : (returns : Bool) → joinVal returns result c →
    (result.lean → Option A) → (c.lean → Option A) → Option A
  | true, v, ret, next => Loop.afterIf v ret next
  | false, x, _, next => next x

namespace Kont

variable {result : Code} {scope : List Code} {c : Code} {A : Type}

/-- The continuations of a function's body: a `return` and the end of the body give their value. -/
def body (result : Code) (scope : List Code) : Kont result scope result result.lean :=
  ⟨fun _ x => pure x, fun _ => none, fun _ => none, fun _ x => pure x⟩

/-- The continuations inside the binder of one more variable, which they drop. -/
def under {d : Code} (k : Kont result scope c A) : Kont result (d :: scope) c A :=
  ⟨fun s x => k.ret s.2 x, fun s => k.brk s.2, fun s => k.cont s.2, fun s x => k.next s.2 x⟩

/-- The continuations with another end. -/
def withNext {d : Code} (k : Kont result scope c A) (next : Store scope → d.lean → Option A) :
    Kont result scope d A :=
  ⟨k.ret, k.brk, k.cont, next⟩

/-- The continuations of a joined branch, which gives back its value, or the value it returns
when `returns` holds, with the variables `vars`; it neither breaks nor continues. -/
def join {cs : List Code} (vars : Vars scope cs) (returns : Bool) :
    Kont result scope c (joinVal returns result c × Tuple cs) :=
  ⟨fun s x => joinRet returns x (Tuple.ofStore (vars.pick s)), fun _ => none, fun _ => none,
    fun s x => pure (joinNext returns x, Tuple.ofStore (vars.pick s))⟩

/-- The continuations of the body of a loop that carries the variables `vars`, under the binder
of its counter: each iteration ends in a step with the carried variables as it leaves them. -/
def loop {cs : List Code} {d e : Code} (vars : Vars scope cs) (returns : Bool) :
    Kont result (d :: scope) e (Loop.Step (retCode returns result).lean (Tuple cs)) :=
  ⟨fun s x => retStep returns x (Tuple.ofStore (vars.pick s.2)),
    fun s => pure (.brk (Tuple.ofStore (vars.pick s.2))),
    fun s => pure (.next (Tuple.ofStore (vars.pick s.2))),
    fun s _ => pure (.next (Tuple.ofStore (vars.pick s.2)))⟩

end Kont

/-- The counter of a loop over a scalar type, as the normal form steps it. `Bool` is never a
counter, and its instance here only makes the function total. -/
@[instance_reducible] def _root_.Millipede.Core.Scalar.counter : (s : Core.Scalar) → Counter s.code.lean
  | .u64 => inferInstanceAs (Counter UInt64)
  | .u8 => inferInstanceAs (Counter UInt8)
  | .usize => inferInstanceAs (Counter usize)
  | .bool =>
    { toNat := fun b => if b then 1 else 0, bound := 2, ofNat := fun n => n != 0,
      toNat_ofNat := fun n x h => by cases x <;> simp_all <;> omega }

/-- The head of a loop `for name in lo...<hi` over a counter of scalar type `ty`, which runs at
most `limit` times, and whether its body returns. This is data. -/
structure LoopHead (scope : List Code) where
  /-- the counter's type -/
  ty : Core.Scalar
  /-- the counter's first value -/
  lo : Atom scope ty.code
  /-- the counter's bound -/
  hi : Atom scope ty.code
  /-- the static bound on the number of iterations -/
  limit : Nat
  /-- the counter's name -/
  name : String
  /-- whether the body has a `return` -/
  returns : Bool

/-- How an `if` goes on to what follows it. -/
inductive Join (scope : List Code) where
  /-- each branch runs what follows; for an `if` with nothing after it, or with a branch that
  always leaves the block -/
  | copy
  /-- the branches give back the value, or the value a branch returns when `returns` holds, and
  the variables `vars` assign, and what follows runs once after them -/
  | vars {cs : List Code} (vars : Vars scope cs) (returns : Bool)

/-- A typed term over a scope of variables, with a value of code `c`, in a function whose result
has code `result` and which calls the functions `callees`. Each constructor but `guard`, which
erases to its body, is a constructor of `Core.Exp`, and an `if`, a `let` and a loop carry what
the denotation needs to write the normal form. -/
inductive Exp (callees : List Callee) (result : Code) : List Code → Code → Type 1
  /-- the value of an atom -/
  | atom {scope : List Code} {c : Code} (a : Atom scope c) : Exp callees result scope c
  /-- a binary operation on scalars -/
  | bin {scope : List Code} (op : BinOp) (s : Core.Scalar) (a b : Atom scope s.code) :
      Exp callees result scope (binResult op s).code
  /-- a unary operation on a scalar -/
  | un {scope : List Code} (op : UnOp) (s : Core.Scalar) (a : Atom scope s.code) :
      Exp callees result scope (unResult op s).code
  /-- read a place -/
  | read {scope : List Code} {c : Code} (p : Place scope c) : Exp callees result scope c
  /-- a structure or an array built from atoms -/
  | mk {scope cs : List Code} {c : Code} (shape : Shape cs c) (args : Atoms scope cs) :
      Exp callees result scope c
  /-- a call of a function of `callees` -/
  | call {scope : List Code} (g : Callee) (mem : g ∈ callees) (args : Atoms scope g.params) :
      Exp callees result scope g.result
  /-- `let`, whose variable has a name, or none for a temporary of the Core term -/
  | letIn {scope : List Code} {c d : Code} (name : Option String) (bound : Exp callees result scope c)
      (body : Exp callees result (c :: scope) d) : Exp callees result scope d
  /-- assign a place -/
  | assign {scope : List Code} {c : Code} (p : Place scope c) (rhs : Exp callees result scope c) :
      Exp callees result scope Code.unit
  /-- run `first`, then `second` -/
  | seq {scope : List Code} {c d : Code} (first : Exp callees result scope c)
      (second : Exp callees result scope d) : Exp callees result scope d
  /-- an `if`, and how it goes on to what follows -/
  | ite {scope : List Code} {c : Code} (cond : Atom scope (Core.Scalar.code .bool))
      (thenBranch elseBranch : Exp callees result scope c) (join : Join scope) :
      Exp callees result scope c
  /-- leave the function with the value of an atom -/
  | ret {scope : List Code} {c : Code} (a : Atom scope result) : Exp callees result scope c
  /-- leave the innermost loop -/
  | brk {scope : List Code} {c : Code} : Exp callees result scope c
  /-- go on to the next iteration of the innermost loop -/
  | cont {scope : List Code} {c : Code} : Exp callees result scope c
  /-- the obligation that `pre` holds, a `requires` clause or an accessor's precondition, which
  runs no code; the denotation has no answer where it fails -/
  | guard {scope : List Code} {c : Code} (pre : Store scope → Prop) (dec : ∀ s, Decidable (pre s))
      (body : Exp callees result scope c) : Exp callees result scope c
  /-- a loop, which carries the variables `vars` from one iteration to the next; the body sees
  the counter as its innermost variable -/
  | loop {scope cs : List Code} {d : Code} (head : LoopHead scope) (vars : Vars scope cs)
      (body : Exp callees result (head.ty.code :: scope) d) : Exp callees result scope Code.unit

namespace Exp

variable {callees : List Callee} {result : Code}

/-- The Core term. -/
def erase {scope : List Code} {c : Code} : Exp callees result scope c → Core.Exp
  | .atom a => .atom a.erase
  | .bin op s a b => .bin op s a.erase b.erase
  | .un op s a => .un op s a.erase
  | .read p => .read p.erase
  | .mk (c := c) _ args => .mk c.ty args.erase
  | .call g _ args => .call (.fn g.sym) g.sig args.erase
  | .letIn (c := c) _ bound body => .letIn c.ty bound.erase body.erase
  | .assign p rhs => .assign p.erase rhs.erase
  | .seq first second => .seq first.erase second.erase
  | .ite cond thenBranch elseBranch _ => .ite cond.erase thenBranch.erase elseBranch.erase
  | .ret a => .ret a.erase
  | .brk => .brk
  | .guard _ _ body => body.erase
  | .cont => .cont
  | .loop head _ body => .loop head.ty head.lo.erase head.hi.erase head.limit body.erase

/-- Whether a term never assigns the variable of de Bruijn index `i`; a loop is taken to assign
each variable it carries. -/
def keeps {scope : List Code} {c : Code} : Exp callees result scope c → Nat → Bool
  | .letIn _ bound body, i => bound.keeps i && body.keeps (i + 1)
  | .assign p rhs, i => p.root != i && rhs.keeps i
  | .seq first second, i => first.keeps i && second.keeps i
  | .ite _ thenBranch elseBranch _, i => thenBranch.keeps i && elseBranch.keeps i
  | .loop _ vars body, i => body.keeps (i + 1) && !vars.idxs.contains i
  | .guard _ _ body, i => body.keeps i
  | _, _ => true

/-- Whether the branches of each join, and the body of each loop, assign only the variables the
join gives back or the loop carries among those of the scope. The denotation of a term for which
this fails may lose an assignment. -/
def ok {scope : List Code} {c : Code} : Exp callees result scope c → Bool
  | .letIn _ bound body => bound.ok && body.ok
  | .assign _ rhs => rhs.ok
  | .seq first second => first.ok && second.ok
  | .ite _ thenBranch elseBranch join =>
    thenBranch.ok && elseBranch.ok &&
      match join with
      | .copy => true
      | .vars vars _ => vars.covers fun i => thenBranch.keeps i && elseBranch.keeps i
  | .loop _ vars body => body.ok && vars.covers fun i => body.keeps (i + 1)
  | .guard _ _ body => body.ok
  | _ => true

/-- The denotation in continuation-passing style: run the term on a store, and pass the store
with which it leaves, and its value, to the continuation of `k` for the way it leaves. -/
def den {A : Type} {scope : List Code} {c : Code} : Exp callees result scope c → Store scope →
    Kont result scope c A → Option A
  | .atom a, s, k => k.next s (a.den s)
  | .bin op ty a b, s, k => binK op ty (a.den s) (b.den s) (k.next s)
  | .un op ty a, s, k => unK op ty (a.den s) (k.next s)
  | .read p, s, k => p.getK s (k.next s)
  | .mk shape args, s, k => k.next s (shape.build.apply (args.store s))
  | .call g _ args, s, k => bind (args.apply s g.fn) (k.next s)
  | .letIn name bound body, s, k =>
    bound.den s (k.withNext fun s' x => bindName name x fun y => body.den (y, s') k.under)
  | .assign p rhs, s, k => rhs.den s (k.withNext fun s' x => p.setK s' x fun s'' => k.next s'' ())
  | .seq first second, s, k => first.den s (k.withNext fun s' _ => second.den s' k)
  | .ite cond thenBranch elseBranch .copy, s, k =>
    if cond.den s = true then thenBranch.den s k else elseBranch.den s k
  | .ite cond thenBranch elseBranch (.vars vars returns), s, k =>
    bind (if cond.den s = true then thenBranch.den s (Kont.join vars returns)
      else elseBranch.den s (Kont.join vars returns))
      fun p => vars.unpick (Tuple.toStore p.2) s fun s' => afterJoin returns p.1 (k.ret s') (k.next s')
  | .ret a, s, k => k.ret s (a.den s)
  | .brk, s, k => k.brk s
  | .guard pre dec body, s, k => @_root_.ite _ (pre s) (dec s) (body.den s k) (throw ())
  | .cont, s, k => k.cont s
  | .loop head vars body, s, k =>
    bind (@Loop.run _ _ _ head.ty.counter ⟨head.lo.den s, head.hi.den s⟩ head.limit
        (Tuple.ofStore (vars.pick s))
        (named head.name fun i p => vars.unpick (Tuple.toStore p) s fun s' =>
          body.den (i, s') (Kont.loop vars head.returns)))
      fun r => vars.unpick (Tuple.toStore r.2) s fun s' =>
        afterLoop head.returns r.1 (k.ret s') (k.next s' ())

end Exp

/-- The normal form of a function whose parameters have codes `params` and whose body is `body`:
the denotation on the store of the arguments, which gives back the value the body returns or
finishes with. -/
def normalForm {callees : List Callee} {result : Code} (params : List Code)
    (body : Exp callees result (params.reverseAux []) result) : Fun params result :=
  Fun.lam params (fun s => body.den s (Kont.body result _)) ()

end Millipede.Typed

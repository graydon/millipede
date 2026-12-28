module

public import Millipede.Meta.Effect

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

The denotation threads the world through the run. Only a call of an extern or of an effectful
function changes it, by `Effect.call` against the run's context, as the normal form in `do`
notation does. A join or a loop gives back the world, before its variables, only when its
branches or its body make such a call, so a term without them denotes the normal form it would
without the world, and the partial evaluation drops the world. What follows a join that gives
back the world is `Effect.bindJoin` of the world the join starts from, so that a proof reads the
world the join gives back as that world followed by events.

A reference parameter's own cell holds a reference to its target cell, which Core lays out below
the parameters' cells. So the store of a body holds the target's value in the target cell and `()`
in the parameter's, and a place through the reference reads and writes the target cell. A call
passes places by reference, which its erasure borrows in `let`s next to the call, and the
denotation writes the final values of the callee's exclusive reference parameters back to the
places passed, in order. Several places are allowed only without elements, `Args.ok`, since such
a place resolves to the same path whatever the borrows before it push.

A slice in the store is a `Span`, the positions of its elements in its array, and its code names
the cell of the array, so a read through a slice reads the array as it is when the read runs, as
Core's does. A slice parameter's array is a cell below the parameters', as a reference's target
is. A call passes a slice as the elements it views and writes an exclusive slice's final elements
back into the array with `Op.spanWrite`. A callee whose types name its arguments is seen through
`Fun.via`, which converts the arguments to the callee's types and its results back. A reader's
window has the code `Code.window lo₀ hi₀` of its bounds, and a call recasts it to the callee's
bounds and back with `Window.recastK`.
-/

namespace Millipede.Typed

open Millipede.Core (BinOp CheckedOp UnOp Width)

/-- A type code: a Lean type and its encoding as a Core value. This is data. -/
public structure Code where
  /-- the Lean type -/
  lean : Type
  /-- its Core type and the Core value of each of its values -/
  data : Data lean

namespace Code

/-- The Core type of a code. -/
public abbrev ty (c : Code) : Core.Ty :=
  @Data.ty c.lean c.data

/-- The Core value of a Lean value of a code. -/
public abbrev val (c : Code) (x : c.lean) : Core.Val :=
  @Data.toVal c.lean c.data x

/-- `Unit`. -/
@[expose] public def unit : Code :=
  ⟨Unit, inferInstance⟩

end Code

/-- The Lean type of a scalar. -/
public abbrev _root_.Millipede.Core.Scalar.lean : Core.Scalar → Type
  | .u64 => UInt64
  | .u8 => UInt8
  | .bool => Bool
  | .usize => usize
  | .i64 => Int64
  | .u32 => UInt32
  | .i32 => Int32

/-- The code of a scalar. -/
public abbrev _root_.Millipede.Core.Scalar.code : Core.Scalar → Code
  | .u64 => ⟨UInt64, inferInstance⟩
  | .u8 => ⟨UInt8, inferInstance⟩
  | .bool => ⟨Bool, inferInstance⟩
  | .usize => ⟨usize, inferInstance⟩
  | .i64 => ⟨Int64, inferInstance⟩
  | .u32 => ⟨UInt32, inferInstance⟩
  | .i32 => ⟨Int32, inferInstance⟩

/-- The value of a numeral of a scalar type; a `Bool` numeral is 0 or 1. The `Bool` cases are
equations, which `dsimp` rewrites with at a literal, where it leaves a `match` on one as it is. -/
@[expose] public def ofNat : (s : Core.Scalar) → Nat → s.code.lean
  | .u64, n => (OfNat.ofNat n : UInt64)
  | .u8, n => (OfNat.ofNat n : UInt8)
  | .bool, 0 => false
  | .bool, _ + 1 => true
  | .usize, n => (OfNat.ofNat n : usize)
  | .i64, n => Int64.ofNat n
  | .u32, n => (OfNat.ofNat n : UInt32)
  | .i32, n => Int32.ofNat n

/-- The values of a list of codes, the innermost variable first. A store of the cells a body
sees, and the tuple a join gives back. -/
@[expose] public def Store : List Code → Type
  | [] => Unit
  | c :: cs => c.lean × Store cs

/-- The Core cells that hold a store's values, innermost first. -/
@[expose] public def Store.cells : {codes : List Code} → Store codes → List Core.Val
  | [], _ => []
  | c :: _, s => c.val s.1 :: Store.cells s.2

/-- The code of the payload of a constructor of several fields: the store of their values, which
Core lays out as a structure of the fields. -/
@[expose] public def Code.fields (cs : List Code) : Code :=
  ⟨Store cs, ⟨.struct (Core.TyList.ofList (cs.map Code.ty)) false, fun s => .agg s.cells⟩⟩

/-- A variable of a scope, by de Bruijn index, with its code. -/
public inductive Var : List Code → Code → Type 1
  /-- the innermost variable -/
  | zero {c : Code} {scope : List Code} : Var (c :: scope) c
  /-- a variable bound outside the innermost one -/
  | succ {c d : Code} {scope : List Code} : Var scope c → Var (d :: scope) c

namespace Var

/-- The de Bruijn index of a variable. -/
@[expose] public def idx {scope : List Code} {c : Code} : Var scope c → Nat
  | .zero => 0
  | .succ v => v.idx + 1

/-- The value of a variable in a store. -/
@[expose] public def get {scope : List Code} {c : Code} : Var scope c → Store scope → c.lean
  | .zero, s => s.1
  | .succ v, s => v.get s.2

/-- A store with a variable's value replaced. -/
@[expose] public def set {scope : List Code} {c : Code} : Var scope c → Store scope → c.lean → Store scope
  | .zero, s, x => (x, s.2)
  | .succ v, s, x => (s.1, v.set s.2 x)

end Var

/-- `named n x` is `x`. The denotation binds each variable of the program as `let y := named n x`,
and `mp def` gives the `let` the variable's name `n` and drops `named`. -/
@[expose, reducible]
public def named {α : Type} (_name : String) (x : α) : α :=
  x

/-- Run `k` on `x`, bound by a `let` that carries the name of a variable of the program, or passed
as it is for a temporary. -/
@[expose] public def bindName {α β : Type} (name : Option String) (x : α) (k : α → β) : β :=
  match name with
  | some n =>
    let y := named n x;
    k y
  | none => k x

/-- An atom of a typed term: a variable, a numeral that fits its type on every target, or `()`. -/
public inductive Atom (scope : List Code) : Code → Type 1
  /-- a variable -/
  | var {c : Code} (v : Var scope c) : Atom scope c
  /-- a numeral of a scalar type -/
  | lit (s : Core.Scalar) (n : Nat) (fits : n < s.size Width.w32) : Atom scope s.code
  /-- `()` -/
  | unit : Atom scope Code.unit

namespace Atom

/-- The Core atom. -/
@[expose] public def erase {scope : List Code} {c : Code} : Atom scope c → Core.Atom
  | .var v => .var v.idx
  | .lit s n _ => .lit s n
  | .unit => .unit

/-- The value of an atom in a store. -/
@[expose] public def den {scope : List Code} {c : Code} : Atom scope c → Store scope → c.lean
  | .var v, s => v.get s
  | .lit s n _, _ => ofNat s n
  | .unit, _ => ()

end Atom

/-- `Arr`, the code of an array of `n` values of code `c`. -/
@[expose] public def Code.arr (c : Code) (n : Nat) : Code :=
  ⟨Arr c.lean n, @instDataArr c.lean n c.data⟩

/-- A function of the normal form, curried over its parameters' codes, with values in `T`. -/
@[expose] public def Fun : List Code → Type → Type
  | [], T => T
  | p :: ps, T => p.lean → Fun ps T

/-- Apply a function to the values of a store, first value first. -/
@[expose] public def Fun.apply {T : Type} : {cs : List Code} → Fun cs T → Store cs → T
  | [], f, _ => f
  | _ :: _, f, s => Fun.apply (f s.1) s.2

/-- A field of a structure of code `c`, of code `d`: its number, its projection and its update,
with the evidence that they select and update the same field of the encoding as Core does. The
update passes the structure with the field replaced to a continuation, and has no answer where the
new value breaks a proposition of the structure's ghost data. This is a mix: `idx`, `get` and
`setK` are data and the rest is evidence. -/
public structure Field (c d : Code) where
  /-- the field's number, which Core selects -/
  idx : Nat
  /-- the field's value -/
  get : c.lean → d.lean
  /-- pass the structure with the field replaced to the continuation -/
  setK : {A : Type} → c.lean → d.lean → (c.lean → Option A) → Option A
  /-- Core selects the field's encoding -/
  get_val : ∀ x, (c.val x).get [idx] = some (d.val (get x))
  /-- where the update has an answer, Core replaces the field's encoding by the new value's -/
  setK_val :
    ∀ {A : Type} (x : c.lean) (y : d.lean) (k : c.lean → Option A) {a : A},
      setK x y k = some a → ∃ z, (c.val x).set [idx] (d.val y) = some (c.val z) ∧ k z = some a

namespace Field

variable {c d : Code}

/-- The update by `set`, which always succeeds. -/
@[expose] public def totalK (set : c.lean → d.lean → c.lean) {A : Type} (x : c.lean) (y : d.lean)
    (k : c.lean → Option A) : Option A :=
  k (set x y)

/-- The update by `upd`, which builds the structure again and fails where a proposition of its
ghost data does. -/
@[expose] public def partialK (upd : c.lean → d.lean → Option c.lean) {A : Type} (x : c.lean) (y : d.lean)
    (k : c.lean → Option A) : Option A :=
  bind (upd x y) k

public theorem totalK_val {idx : Nat} {set : c.lean → d.lean → c.lean}
    (h : ∀ x y, (c.val x).set [idx] (d.val y) = some (c.val (set x y))) :
    ∀ {A : Type} (x : c.lean) (y : d.lean) (k : c.lean → Option A) {a : A},
      totalK set x y k = some a →
        ∃ z, (c.val x).set [idx] (d.val y) = some (c.val z) ∧ k z = some a :=
  fun x y _ _ hk => ⟨_, h x y, hk⟩

public theorem partialK_val {idx : Nat} {upd : c.lean → d.lean → Option c.lean}
    (h : ∀ x y z, upd x y = some z → (c.val x).set [idx] (d.val y) = some (c.val z)) :
    ∀ {A : Type} (x : c.lean) (y : d.lean) (k : c.lean → Option A) {a : A},
      partialK upd x y k = some a →
        ∃ z, (c.val x).set [idx] (d.val y) = some (c.val z) ∧ k z = some a :=
  fun x y _ _ hk =>
    let ⟨z, hz, hk⟩ := Option.bind_eq_some_iff.mp hk
    ⟨z, h x y z hz, hk⟩

/-- A read-only update, which always fails. -/
@[expose] public def readOnlyK {A : Type} (_ : c.lean) (_ : d.lean) (_ : c.lean → Option A) :
    Option A :=
  none

public theorem readOnlyK_val {idx : Nat} :
    ∀ {A : Type} (x : c.lean) (y : d.lean) (k : c.lean → Option A) {a : A},
      readOnlyK x y k = some a →
        ∃ z, (c.val x).set [idx] (d.val y) = some (c.val z) ∧ k z = some a :=
  fun _ _ _ _ h => by simp [readOnlyK] at h

end Field

/-- A function that builds a value of code `c` from values of the codes `cs`, curried. -/
@[expose] public def Build : List Code → Code → Type
  | [], c => c.lean
  | p :: ps, c => p.lean → Build ps c

/-- Apply a function that builds a value to the values of a store, first value first. -/
@[expose] public def Build.apply {c : Code} : {cs : List Code} → Build cs c → Store cs → c.lean
  | [], f, _ => f
  | _ :: _, f, s => Build.apply (f s.1) s.2

/-- How a value of code `c` is built from values of the codes `cs`, a structure from its fields or
an array from its elements, with the evidence that its encoding is the aggregate of theirs. The
value built is passed to a continuation, and a structure with ghost data has none where a
proposition fails. This is a mix: `buildK` is data and `buildK_val` evidence. -/
public structure Shape (cs : List Code) (c : Code) where
  /-- pass the value built from the parts to the continuation -/
  buildK : {A : Type} → Store cs → (c.lean → Option A) → Option A
  /-- where the value built has an answer, its encoding is the aggregate of its parts' -/
  buildK_val :
    ∀ {A : Type} (s : Store cs) (k : c.lean → Option A) {a : A},
      buildK s k = some a → ∃ z, c.val z = .agg s.cells ∧ k z = some a

namespace Shape

variable {cs : List Code} {c : Code}

/-- Building by the constructor `build`, curried, which always succeeds. -/
@[expose] public def totalK (build : Build cs c) {A : Type} (s : Store cs) (k : c.lean → Option A) : Option A :=
  k (build.apply s)

/-- Building by the checked constructor `mk`, curried, which fails where a proposition of the
ghost data does. -/
@[expose] public def partialK (mk : Fun cs (Option c.lean)) {A : Type} (s : Store cs) (k : c.lean → Option A) :
    Option A :=
  bind (mk.apply s) k

public theorem totalK_val {build : Build cs c} (h : ∀ s, c.val (build.apply s) = .agg s.cells) :
    ∀ {A : Type} (s : Store cs) (k : c.lean → Option A) {a : A},
      totalK build s k = some a → ∃ z, c.val z = .agg s.cells ∧ k z = some a :=
  fun s _ _ hk => ⟨_, h s, hk⟩

public theorem partialK_val {mk : Fun cs (Option c.lean)}
    (h : ∀ s z, mk.apply s = some z → c.val z = .agg s.cells) :
    ∀ {A : Type} (s : Store cs) (k : c.lean → Option A) {a : A},
      partialK mk s k = some a → ∃ z, c.val z = .agg s.cells ∧ k z = some a :=
  fun s _ _ hk =>
    let ⟨z, hz, hk⟩ := Option.bind_eq_some_iff.mp hk
    ⟨z, h s z hz, hk⟩

end Shape

/-- The code of a parameter's cell that holds a reference to the cell at level `level`, whose
value has code `c`. Its one Lean value is `()`, and its Core value is the reference, so the store
of a body holds the referenced value in the cell at that level and nothing in this one. -/
@[expose] public def Code.ref (exclusive : Bool) (level : Nat) (c : Code) : Code :=
  ⟨Unit, ⟨.ref exclusive c.ty, fun _ => .ref ⟨level, []⟩⟩⟩

/-- The code of a slice of the array at `path`, whose elements have code `c`: a span, which Core
holds as a slice value of that path, in a slice parameter's own cell and in a `let`. -/
@[expose] public def Code.span (exclusive : Bool) (path : Core.Path) (c : Code) : Code :=
  ⟨Span, ⟨.slice exclusive c.ty, fun sp => .slice path sp.start sp.len⟩⟩

/-- The code of a reader's window between `lo₀` and `hi₀`. -/
@[expose] public def Code.window (lo₀ hi₀ : Nat) : Code :=
  ⟨Window lo₀ hi₀, inferInstance⟩

/-- The bound `lo` of a window, or `hi` when `hi` holds, replaced by the window's checked
constructor. -/
@[expose] public def Field.window (lo₀ hi₀ : Nat) (hi : Bool) : Field (Code.window lo₀ hi₀) (Core.Scalar.code .usize)
    where
  idx := if hi then 1 else 0
  get w :=
    match hi with
    | false => w.lo
    | true => w.hi
  setK :=
    Field.partialK fun w y =>
      match hi with
      | false => Window.mk? y w.hi
      | true => Window.mk? w.lo y
  get_val w := by cases hi <;> rfl
  setK_val :=
    Field.partialK_val fun w y z h => by
      cases hi <;> obtain ⟨_, h⟩ := Op.ghost_eq_some.mp h <;> cases h <;> rfl

/-- A window built from its two bounds by its checked constructor. -/
@[expose] public def Shape.window (lo₀ hi₀ : Nat) :
    Shape [Core.Scalar.code .usize, Core.Scalar.code .usize] (Code.window lo₀ hi₀)
    where
  buildK :=
    Shape.partialK (cs := [Core.Scalar.code .usize, Core.Scalar.code .usize]) (c :=
      Code.window lo₀ hi₀) fun lo hi => Window.mk? lo hi
  buildK_val :=
    Shape.partialK_val fun s z h => by
      obtain ⟨_, h⟩ := Op.ghost_eq_some.mp h
      cases h
      rfl

/-- A chain of structure fields from a root value of code `c` to a part of code `d`. -/
public inductive Fields : Code → Code → Type 1
  /-- the root value itself -/
  | nil {c : Code} : Fields c c
  /-- a field appended to a chain -/
  | cons {c d e : Code} (base : Fields c d) (f : Field d e) : Fields c e

namespace Fields

/-- The field indices along the chain, outermost first. -/
@[expose] public def sel {c d : Code} : Fields c d → List Nat
  | .nil => []
  | .cons base f => base.sel ++ [f.idx]

/-- Read the part along `fields` from `x`. -/
@[expose] public def get {c d : Code} : Fields c d → c.lean → d.lean
  | .nil, x => x
  | .cons base f, x => f.get (base.get x)

/-- Replace the part along `fields` inside `x` by `y`, passing the updated root value to `k`. -/
@[expose] public def setK {A : Type} {c d : Code} : Fields c d → c.lean → d.lean → (c.lean → Option A) → Option A
  | .nil, _, y, k => k y
  | .cons base f, x, y, k => f.setK (base.get x) y fun x' => base.setK x x' k

end Fields

/-- A place of a typed term: a variable, which carries its name, a field of a structure place, an
element of an array place, the target of a reference parameter, or an element of a slice. -/
public inductive Place (scope : List Code) : Code → Type 1
  /-- a variable and its name -/
  | var {c : Code} (name : String) (v : Var scope c) : Place scope c
  /-- a field of a structure place -/
  | field {c d : Code} (base : Place scope c) (f : Field c d) : Place scope d
  /-- an element of an array place, at the index an atom holds -/
  |
  elem {c : Code} {n : Nat} (base : Place scope (Code.arr c n))
    (i : Atom scope (Core.Scalar.code .usize)) : Place scope c
  /-- the cell at level `level`, named `name`, which the reference parameter `ref` names, read
  through `ref` and held in the store as the variable `target` -/
  |
  deref {c : Code} {exclusive : Bool} {level : Nat} (name : String)
    (ref : Var scope (Code.ref exclusive level c)) (target : Var scope c)
    (located : (target.idx + level + 1 == scope.length) = true) : Place scope c
  /-- the element at an index of the slice `sv`, which views the array at `path`, named `name`
  and reached through the fields `fs` of the cell variable `base` -/
  |
  span {c root : Code} {exclusive : Bool} {path : Core.Path} {n : Nat} (name : String)
    (sv : Var scope (Code.span exclusive path c)) (base : Var scope root)
    (fs : Fields root (Code.arr c n))
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    (i : Atom scope (Core.Scalar.code .usize)) : Place scope c

namespace Place

variable {scope : List Code}

/-- The Core place. -/
@[expose] public def erase {c : Code} : Place scope c → Core.Place
  | .var _ v => .var v.idx
  | .field base f => .field base.erase f.idx
  | .elem base i => .index base.erase i.erase
  | .deref _ ref _ _ => .deref (.var ref.idx)
  | .span _ sv _ _ _ i => .index (.var sv.idx) i.erase

/-- Whether the place has no element, so that Core resolves it to one path, `staticPath`, in
every state that holds a store of the scope. -/
@[expose] public def static {c : Code} : Place scope c → Bool
  | .var .. | .deref .. => true
  | .field base _ => base.static
  | .elem .. | .span .. => false

/-- The path of a place without an element, as a level and the fields below it. -/
@[expose] public def staticPath {c : Code} : Place scope c → Core.Path
  | .var _ v => ⟨scope.length - 1 - v.idx, []⟩
  | .field base f => { base.staticPath with sel := base.staticPath.sel ++ [f.idx] }
  | .elem base _ => base.staticPath
  | .deref _ _ target _ => ⟨scope.length - 1 - target.idx, []⟩
  | .span (path := path) .. => path

/-- The path of a place in a store `s`: for a static place this is `p.staticPath`, and for an
element it includes the index value in `s`. -/
@[expose] public def path {c : Code} : Place scope c → Store scope → Core.Path
  | .var _ v, _ => ⟨scope.length - 1 - v.idx, []⟩
  | .field base f, s =>
    { root := (base.path s).root, sel := (base.path s).sel ++ [f.idx] }
  | .elem base i, s =>
    { root := (base.path s).root, sel := (base.path s).sel ++ [i.den s] }
  | .deref _ _ target _, _ => ⟨scope.length - 1 - target.idx, []⟩
  | .span (path := path) _ sv _ _ _ i, s =>
    { path with sel := path.sel ++ [(sv.get s).start + i.den s] }

/-- The de Bruijn index of an atom when it is a variable. -/
@[expose] public def atomVarIdx? {scope : List Code} {c : Code} : Atom scope c → Option Nat
  | .var x => some x.idx
  | _ => none

/-- The de Bruijn indices of variables that appear as array or slice indices in `p`. -/
@[expose] public def indexVars {c : Code} : Place scope c → List Nat
  | .var .. | .deref .. => []
  | .field base _ => base.indexVars
  | .elem base i => (atomVarIdx? i).toList ++ base.indexVars
  | .span _ sv _ _ _ i => sv.idx :: (atomVarIdx? i).toList

/-- The de Bruijn index of the variable that holds the place's value. -/
@[expose] public def root {c : Code} : Place scope c → Nat
  | .var _ v => v.idx
  | .field base _ => base.root
  | .elem base _ => base.root
  | .deref _ _ target _ => target.idx
  | .span _ _ base _ _ _ => base.idx

/-- Pass the place's value in a store to `k`; an element out of range has none. -/
@[expose] public def getK {A : Type} {c : Code} : Place scope c → Store scope → (c.lean → Option A) → Option A
  | .var _ v, s, k => k (v.get s)
  | .field base f, s, k => base.getK s fun x => k (f.get x)
  | .elem base i, s, k => base.getK s fun a => bind (Op.idx a (i.den s)) k
  | .deref _ _ target _, s, k => k (target.get s)
  | .span _ sv base fs _ i, s, k => bind (Op.spanIdx (fs.get (base.get s)) (sv.get s) (i.den s)) k

/-- Pass the store with the place's value replaced by `y` to `k`, binding the variable's new value
by a `let` that carries its name; an element out of range has none. -/
@[expose] public def setK {A : Type} {c : Code} :
    Place scope c → Store scope → c.lean → (Store scope → Option A) → Option A
  | .var n v, s, y, k =>
    let x := named n y;
    k (v.set s x)
  | .field base f, s, y, k => base.getK s fun x => f.setK x y fun x' => base.setK s x' k
  | .elem base i, s, y, k =>
    base.getK s fun a => bind (Op.set a (i.den s) y) fun a' => base.setK s a' k
  | .deref n _ target _, s, y, k =>
    let x := named n y;
    k (target.set s x)
  | .span n sv base fs _ i, s, y, k =>
    bind (Op.spanSet (fs.get (base.get s)) (sv.get s) (i.den s) y) fun a =>
      fs.setK (base.get s) a fun r =>
        let x := named n r;
        k (base.set s x)

end Place

/-- The atoms that build a structure or an array, one for each part's code. -/
public inductive Atoms (scope : List Code) : List Code → Type 1
  /-- no atoms -/
  | nil : Atoms scope []
  /-- an atom, then the rest -/
  |
  cons {c : Code} {cs : List Code} (a : Atom scope c) (rest : Atoms scope cs) :
    Atoms scope (c :: cs)

/-- The Core atoms of a structure or an array. -/
@[expose] public def Atoms.erase {scope : List Code} {cs : List Code} : Atoms scope cs → List Core.Atom
  | .nil => []
  | .cons a rest => a.erase :: rest.erase

/-- The store of the atoms' values, first atom first. -/
@[expose] public def Atoms.store {scope cs : List Code} : Atoms scope cs → Store scope → Store cs
  | .nil, _ => ()
  | .cons a rest, s => (a.den s, rest.store s)

/-- The code of a slice of elements of code `c`, the value a slice parameter passes. -/
@[expose] public def Code.slice (c : Code) : Code :=
  ⟨Slice c.lean, @instDataSlice c.lean c.data⟩

/-- A parameter: the value it passes and how. A parameter passed by reference or as a slice has a
target cell, which holds the value the body sees, of code `inner`, given by `enter` from the value
passed. The body of a function sees an exclusive slice as an array of its length, and a reader's
window as a window inside the one passed, so their `inner` codes name the parameter's value. This
is data. -/
public inductive Param where
  /-- a value passed by value -/
  | val (code : Code)
  /-- a reference to a value of code `code`, exclusive when `exclusive` holds -/
  | ref (exclusive : Bool) (code inner : Code) (enter : code.lean → inner.lean)
  /-- a slice of elements of code `elem`, exclusive when `exclusive` holds -/
  | slice (exclusive : Bool) (elem inner : Code) (enter : Slice elem.lean → inner.lean)

namespace Param

/-- A reference parameter whose target holds the value passed. -/
public abbrev byRef (exclusive : Bool) (c : Code) : Param :=
  .ref exclusive c c fun x => x

/-- A slice parameter whose target holds the slice passed. -/
public abbrev bySlice (exclusive : Bool) (c : Code) : Param :=
  .slice exclusive c (Code.slice c) fun x => x

/-- The code of the value a parameter passes. -/
@[expose] public def code : Param → Code
  | .val c | .ref _ c _ _ => c
  | .slice _ elem _ _ => Code.slice elem

/-- The Core type of a parameter. -/
@[expose] public def ty : Param → Core.Ty
  | .val c => c.ty
  | .ref exclusive c _ _ => .ref exclusive c.ty
  | .slice exclusive elem _ _ => .slice exclusive elem.ty

/-- The codes of the values the parameters pass. -/
@[expose] public def codes : List Param → List Code
  | [] => []
  | p :: ps => p.code :: codes ps

/-- The codes of the final values of the exclusive reference and slice parameters, which a call
gives back from their target cells. -/
@[expose] public def finals : List Param → List Code
  | [] => []
  | .ref true _ inner _ :: ps | .slice true _ inner _ :: ps => inner :: finals ps
  | _ :: ps => finals ps

/-- The codes of the parameters' own cells, first parameter first: a reference parameter's cell
holds a reference to its target cell, and a slice parameter's the span of all of its target, the
targets numbered from level `next`. -/
@[expose] public def cellCodes : List Param → Nat → List Code
  | [], _ => []
  | .val c :: ps, next => c :: cellCodes ps next
  | .ref exclusive _ inner _ :: ps, next => Code.ref exclusive next inner :: cellCodes ps (next + 1)
  | .slice exclusive elem _ _ :: ps, next =>
    Code.span exclusive ⟨next, []⟩ elem :: cellCodes ps (next + 1)

/-- The codes of the target cells of the reference and slice parameters, first parameter first. -/
@[expose] public def targetCodes : List Param → List Code
  | [] => []
  | .val _ :: ps => targetCodes ps
  | .ref _ _ inner _ :: ps | .slice _ _ inner _ :: ps => inner :: targetCodes ps

/-- The values of the parameters' cells, from the values the parameters pass. -/
@[expose] public def cellsOf : (ps : List Param) → (next : Nat) → Store (codes ps) → Store (cellCodes ps next)
  | [], _, _ => ()
  | .val _ :: ps, next, s => (s.1, cellsOf ps next s.2)
  | .ref .. :: ps, next, s => ((), cellsOf ps (next + 1) s.2)
  | .slice .. :: ps, next, s => (⟨0, Slice.len s.1⟩, cellsOf ps (next + 1) s.2)

/-- The values of the target cells, from the values the parameters pass. -/
@[expose] public def targetsOf : (ps : List Param) → Store (codes ps) → Store (targetCodes ps)
  | [], _ => ()
  | .val _ :: ps, s => targetsOf ps s.2
  | .ref _ _ _ enter :: ps, s => (enter s.1, targetsOf ps s.2)
  | .slice _ _ _ enter :: ps, s => (enter s.1, targetsOf ps s.2)

/-- The final values of the exclusive reference and slice parameters, from the target cells. -/
@[expose] public def finalsOf : (ps : List Param) → Store (targetCodes ps) → Store (finals ps)
  | [], _ => ()
  | .val _ :: ps, t => finalsOf ps t
  | .ref false .. :: ps, t | .slice false .. :: ps, t => finalsOf ps t.2
  | .ref true .. :: ps, t | .slice true .. :: ps, t => (t.1, finalsOf ps t.2)

/-- Whether the target cells start with the encodings of the values passed: `enter` keeps the
encoding of the arguments `xs`. -/
@[expose] public def Enters : (ps : List Param) → Store (codes ps) → Prop
  | [], _ => True
  | .val _ :: ps, xs => Enters ps xs.2
  | .ref _ c inner enter :: ps, xs => inner.val (enter xs.1) = c.val xs.1 ∧ Enters ps xs.2
  | .slice _ elem inner enter :: ps, xs =>
    inner.val (enter xs.1) = (Code.slice elem).val xs.1 ∧ Enters ps xs.2

/-- Whether a parameter passed by value has a type that Core passes by value. -/
@[expose] public def byValueOk : Param → Bool
  | .val c => !c.ty.isByRef
  | _ => true

/-- Whether each parameter passed by value has a type that Core passes by value. -/
@[expose] public def wf (ps : List Param) : Bool :=
  ps.all byValueOk

end Param

/-- The store `a`, last value innermost, on top of the store `b`. -/
@[expose] public def Store.revOnto : {as bs : List Code} → Store as → Store bs → Store (as.reverseAux bs)
  | [], _, _, b => b
  | c :: as, bs, a, b => revOnto (as := as) (bs := c :: bs) a.2 (a.1, b)

/-- Pass a store built by `revOnto` to `k` as its two parts. -/
@[expose] public def Store.unrevK {T : Type} :
    (as : List Code) → {bs : List Code} → Store (as.reverseAux bs) → (Store as → Store bs → T) → T
  | [], _, s, k => k () s
  | _ :: as, _, s, k => unrevK as s fun x y => k (y.1, x) y.2

/-- The scope a body starts in: the parameters' cells, the last innermost, over the target cells
of the reference parameters, the last innermost, as a Core function lays them out. -/
@[expose] public def entryScope (ps : List Param) : List Code :=
  (Param.cellCodes ps 0).reverseAux ((Param.targetCodes ps).reverseAux [])

/-- The store a body starts with, from the values the parameters pass. -/
@[expose] public def entryStore (ps : List Param) (xs : Store (Param.codes ps)) : Store (entryScope ps) :=
  Store.revOnto (Param.cellsOf ps 0 xs) (Store.revOnto (Param.targetsOf ps xs) ())

/-- Pass the final values of the exclusive reference parameters, read from the target cells of a
store of the scope a body starts in, to `k`. -/
@[expose] public def exitK {T : Type} (ps : List Param) (s : Store (entryScope ps))
    (k : Store (Param.finals ps) → T) : T :=
  Store.unrevK _ s fun _ t => Store.unrevK _ t fun targets _ => k (Param.finalsOf ps targets)

/-- The values of a list of codes as a program writes their tuple: `()`, the value, or the first
value paired with the tuple of the rest. A join gives back the variables it assigns as a tuple, and
a loop carries them as one. -/
@[expose] public def Tuple : List Code → Type
  | [] => Unit
  | [c] => c.lean
  | c :: cs => c.lean × Tuple cs

namespace Tuple

/-- The tuple of a store's values. -/
@[expose] public def ofStore : {cs : List Code} → Store cs → Tuple cs
  | [], _ => ()
  | [_], s => s.1
  | _ :: _ :: _, s => (s.1, ofStore s.2)

/-- The store of a tuple's values. -/
@[expose] public def toStore : {cs : List Code} → Tuple cs → Store cs
  | [], _ => ()
  | [_], x => (x, ())
  | _ :: _ :: _, x => (x.1, toStore x.2)

end Tuple

/-- The argument of a call for each parameter: an atom passed by value, or a place passed by
reference, which Core borrows next to the call. -/
public inductive Args (scope : List Code) : List Param → Type 1
  /-- no arguments -/
  | nil : Args scope []
  /-- an atom passed by value, then the rest -/
  |
  val {c : Code} {ps : List Param} (a : Atom scope c) (rest : Args scope ps) :
    Args scope (.val c :: ps)
  /-- a place passed by reference, then the rest -/
  |
  ref {c : Code} {ps : List Param} (exclusive : Bool) (p : Place scope c) (rest : Args scope ps) :
    Args scope (Param.byRef exclusive c :: ps)
  /-- the slice `sv`, which views the array at `path`, reached through `fs` of the cell variable
  `base`, then the rest; Core passes the slice's elements -/
  |
  span {c root : Code} {ps : List Param} {e : Bool} {path : Core.Path} {n : Nat} (exclusive : Bool)
    (sv : Var scope (Code.span e path c)) (base : Var scope root) (fs : Fields root (Code.arr c n))
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    (rest : Args scope ps) : Args scope (Param.bySlice exclusive c :: ps)

/-- A Core atom under `n` more binders. -/
@[expose] public def shiftAtom (n : Nat) : Core.Atom → Core.Atom
  | .var i => .var (i + n)
  | a => a

/-- A Core place under `n` more binders. -/
@[expose] public def shiftPlace (n : Nat) : Core.Place → Core.Place
  | .var i => .var (i + n)
  | .field base k => .field (shiftPlace n base) k
  | .index base a => .index (shiftPlace n base) (shiftAtom n a)
  | .deref base => .deref (shiftPlace n base)

/-- Each borrow of `bs`, whether it is exclusive, its Core type and its place, bound by a `let`
around `body`, the first outermost, each place under the binders of the borrows before it, which
are `n` in all before the first. -/
@[expose] public def borrowLets : Nat → List (Bool × Core.Ty × Core.Place) → Core.Exp → Core.Exp
  | _, [], body => body
  | n, (exclusive, ty, p) :: rest, body =>
    .letIn ty (.borrow exclusive (shiftPlace n p)) (borrowLets (n + 1) rest body)

/-- Wrap `body` in a `borrow2` pair and two projections for two exclusive reference arguments. -/
@[expose] public def borrow2Lets (bs : List (Bool × Core.Ty × Core.Place)) (body : Core.Exp) :
    Core.Exp :=
  match bs with
  | [(true, ty1, p1), (true, ty2, p2)] =>
    .letIn (.pair ty1 ty2) (.borrow2 p1 p2)
      (.letIn ty1 (.read (.field (.var 0) 0))
        (.letIn ty2 (.read (.field (.var 1) 1))
          body))
  | _ => borrowLets 0 bs body

/-- Whether two Core places are syntactically identical. -/
@[expose] public def sameCorePlace : Core.Place → Core.Place → Bool
  | .var i, .var j => i == j
  | .field p k, .field q l => k == l && sameCorePlace p q
  | .index p i, .index q j => decide (i = j) && sameCorePlace p q
  | .deref p, .deref q => sameCorePlace p q
  | _, _ => false

namespace Args

variable {scope : List Code}

/-- The number of arguments passed by reference. -/
@[expose] public def refs {ps : List Param} : Args scope ps → Nat
  | .nil => 0
  | .val _ rest => rest.refs
  | .ref _ _ rest => rest.refs + 1
  | .span _ _ _ _ _ rest => rest.refs

/-- The number of exclusive reference arguments. -/
@[expose] public def exclRefs {ps : List Param} : Args scope ps → Nat
  | .nil => 0
  | .val _ rest | .ref false _ rest | .span _ _ _ _ _ rest => rest.exclRefs
  | .ref true _ rest => rest.exclRefs + 1

/-- The Core atoms of a call whose arguments passed by reference Core binds by `let`s next to the
call, the last innermost, so that the atoms passed by value are `shift` binders further out. -/
@[expose] public def atoms {ps : List Param} (shift : Nat) : Args scope ps → List Core.Atom
  | .nil => []
  | .val a rest => shiftAtom shift a.erase :: rest.atoms shift
  | .ref _ _ rest => .var rest.refs :: rest.atoms shift
  | .span _ sv _ _ _ rest => shiftAtom shift (.var sv.idx) :: rest.atoms shift

/-- The arguments passed by reference, in order: whether each is exclusive, its Core type and its
Core place. -/
@[expose] public def borrows {ps : List Param} : Args scope ps → List (Bool × Core.Ty × Core.Place)
  | .nil => []
  | .val _ rest => rest.borrows
  | .ref (c := c) exclusive p rest => (exclusive, .ref exclusive c.ty, p.erase) :: rest.borrows
  | .span _ _ _ _ _ rest => rest.borrows

/-- Pattern-matching `Bool` conditional for `partialEval` (reduces by `iota` without `= true`). -/
@[expose] public def condBool {A : Type} (b : Bool) (t f : A) : A :=
  Bool.casesOn b f t

/-- Pattern-matching `Bool` conjunction for `partialEval`. -/
@[expose] public def andBool (a b : Bool) : Bool :=
  Bool.casesOn a false b

/-- Pattern-matching `Bool` negation for `partialEval`. -/
@[expose] public def notBool (a : Bool) : Bool :=
  Bool.casesOn a true false

/-- Whether each argument passed by reference is a place without an element. -/
@[expose] public def static {ps : List Param} : Args scope ps → Bool
  | .nil => true
  | .val _ rest => rest.static
  | .ref _ p rest => p.static && rest.static
  | .span _ _ _ _ _ rest => rest.static

/-- Structural version of `static` that `partialEval` reduces by `iota`. -/
@[expose] public def staticEval {ps : List Param} : Args scope ps → Bool
  | .nil => true
  | .val _ rest => rest.staticEval
  | .ref _ p rest => andBool p.static rest.staticEval
  | .span _ _ _ _ _ rest => rest.staticEval

/-- The number of arguments that a call borrows or writes back: the places passed by reference
and the exclusive slices. -/
@[expose] public def lent {ps : List Param} : Args scope ps → Nat
  | .nil => 0
  | .val _ rest | .span false _ _ _ _ rest => rest.lent
  | .ref _ _ rest | .span true _ _ _ _ rest => rest.lent + 1

/-- Whether `args` has two exclusive reference arguments and no shared reference or mutable slice
arguments, tracked with two booleans so `partialEval` reduces it without `Nat` literals. -/
@[expose] public def countExcl2 {ps : List Param} : Args scope ps → Bool → Bool → Bool
  | .nil, _, c2 => c2
  | .val _ rest, c1, c2 => rest.countExcl2 c1 c2
  | .ref b _ rest, c1, c2 =>
    Bool.casesOn b false
      (Bool.casesOn c2 (Bool.casesOn c1 (rest.countExcl2 true false) (rest.countExcl2 true true))
        false)
  | .span b _ _ _ _ rest, c1, c2 =>
    Bool.casesOn b (rest.countExcl2 c1 c2) false

/-- Whether `args` is a double exclusive borrow of two places with at least one element, which
Core encodes with `Exp.borrow2`. -/
@[expose] public def isBorrow2 {ps : List Param} (args : Args scope ps) : Bool :=
  !args.static && args.lent == 2 && args.refs == 2 && args.exclRefs == 2

/-- Structural version of `isBorrow2` that `partialEval` reduces by `iota`. -/
@[expose] public def isBorrow2Eval {ps : List Param} (args : Args scope ps) : Bool :=
  andBool (notBool args.staticEval) (args.countExcl2 false false)

/-- The paths of the exclusive reference arguments in `args` at store `s`. -/
@[expose] public def borrow2Paths {ps : List Param} : Args scope ps → Store scope → List Core.Path
  | .nil, _ => []
  | .val _ rest, s | .ref false _ rest, s | .span _ _ _ _ _ rest, s => rest.borrow2Paths s
  | .ref true p rest, s => p.path s :: rest.borrow2Paths s

/-- Whether a `borrow2` call's two places resolve to disjoint paths in `s`. -/
@[expose] public def disjointOk {ps : List Param} (args : Args scope ps) (s : Store scope) : Bool :=
  if args.isBorrow2 then
    match args.borrow2Paths s with
    | [p1, p2] => p1.disjoint p2
    | _ => false
  else true

/-- Guard `k` by `args.disjointOk s`, reducing directly to `k` in `partialEval` when `args` is not
a `borrow2` call. -/
@[expose] public def withDisjoint {A : Type} {ps : List Param} (args : Args scope ps)
    (s : Store scope) (k : Option A) : Option A :=
  condBool args.isBorrow2Eval (if args.disjointOk s then k else throw ()) k

/-- Whether the two exclusive reference arguments in a `borrow2` call are syntactically
distinct and the first's root does not appear as an index of the second, so writing the first
leaves the second resolving to the same path. -/
@[expose] public def borrow2Check {ps : List Param} :
    Args scope ps → Option (Core.Place × Nat) → Bool
  | .nil, _ => true
  | .val _ rest, st | .ref false _ rest, st | .span _ _ _ _ _ rest, st =>
    rest.borrow2Check st
  | .ref true p rest, none => rest.borrow2Check (some (p.erase, p.root))
  | .ref true q rest, some (pErase, pRoot) =>
    !sameCorePlace pErase q.erase && !(q.indexVars.contains pRoot) &&
      rest.borrow2Check (some (pErase, pRoot))

/-- The Core term of a call `call atoms`, with the arguments passed by reference borrowed by
`let`s around it. -/
@[expose] public def erase {ps : List Param} (args : Args scope ps) (call : List Core.Atom → Core.Exp) : Core.Exp :=
  if args.isBorrow2 then
    borrow2Lets args.borrows (call (args.atoms (args.refs + 1)))
  else
    borrowLets 0 args.borrows (call (args.atoms args.refs))

/-- Whether Core's write-back of the final values and the denotation's agree: there is at most
one argument that is borrowed or written back, each place passed by reference is without an
element, or the call is a valid `borrow2`. -/
@[expose] public def ok {ps : List Param} (args : Args scope ps) : Bool :=
  args.lent ≤ 1 || args.static || (args.isBorrow2 && args.borrow2Check none)

/-- Pass the values the arguments pass, the values of the atoms and of the places, to `k`; a
place out of range has none. -/
@[expose] public def storeK {A : Type} {ps : List Param} :
    Args scope ps → Store scope → (Store (Param.codes ps) → Option A) → Option A
  | .nil, _, k => k ()
  | .val a rest, s, k => rest.storeK s fun xs => k (a.den s, xs)
  | .ref _ p rest, s, k => p.getK s fun x => rest.storeK s fun xs => k (x, xs)
  | .span _ sv base fs _ rest, s, k =>
    bind (Op.spanElems (fs.get (base.get s)) (sv.get s)) fun x => rest.storeK s fun xs => k (x, xs)

/-- Pass the store with the final values `fs` written to the places passed by exclusive
reference and to the arrays of the exclusive slices to `k`, writing each to the store as the ones
before it left it, where the slices are those of the store `s0` of the call. -/
@[expose] public def writeK {A : Type} {ps : List Param} :
    Args scope ps →
      Store scope → Store scope → Store (Param.finals ps) → (Store scope → Option A) → Option A
  | .nil, _, s, _, k => k s
  | .val _ rest, s0, s, fs, k => rest.writeK s0 s fs k
  | .ref false _ rest, s0, s, fs, k => rest.writeK s0 s fs k
  | .ref true p rest, s0, s, fs, k => p.setK s fs.1 fun s' => rest.writeK s0 s' fs.2 k
  | .span false _ _ _ _ rest, s0, s, fs, k => rest.writeK s0 s fs k
  | .span true sv base fs _ rest, s0, s, ys, k =>
    bind (Op.spanWrite (fs.get (base.get s)) (sv.get s0) ys.1) fun a =>
      fs.setK (base.get s) a fun r => rest.writeK s0 (base.set s r) ys.2 k

/-- Whether the arguments keep the variable of de Bruijn index `i`, which a call assigns when it
passes a place of it by exclusive reference. -/
@[expose] public def keeps {ps : List Param} : Args scope ps → Nat → Bool
  | .nil, _ => true
  | .val _ rest, i => rest.keeps i
  | .ref false _ rest, i => rest.keeps i
  | .ref true p rest, i => p.root != i && rest.keeps i
  | .span false _ _ _ _ rest, i => rest.keeps i
  | .span true _ base _ _ rest, i => base.idx != i && rest.keeps i

end Args

/-- The function of its arguments whose body takes them as a store, first argument first. -/
@[expose] public def Fun.collect {T : Type} : (cs : List Code) → (Store cs → T) → Fun cs T
  | [], body => body ()
  | _ :: cs, body => fun x => Fun.collect cs fun xs => body (x, xs)

/-- A callee seen through conversions: the function of the arguments `xs` that converts them to the
callee's arguments, which `pre xs` passes on, calls `call` with them, and converts what the call
gives back with `post`. A callee whose types name its arguments, as the final value of an
exclusive slice and a reader's window do, is called through such a view. -/
@[expose] public def Fun.via {cs : List Code} {T Y : Type} {R : Y → Type}
    (pre : Store cs → (Y → Option T) → Option T) (call : (y : Y) → Option (R y))
    (post : (y : Y) → R y → Option T) : Fun cs (Option T) :=
  Fun.collect cs fun xs => pre xs fun y => bind (call y) (post y)

/-- What a call of a function whose parameters are `ps` gives back: its result, then the final
values of its exclusive reference parameters. -/
public abbrev Out (result : Code) (ps : List Param) : Type :=
  Tuple (result :: Param.finals ps)

/-- The result of what a call gives back. -/
@[expose] public def Out.result {result : Code} {ps : List Param} (o : Out result ps) : result.lean :=
  (Tuple.toStore (cs := result :: Param.finals ps) o).1

/-- The final values of what a call gives back. -/
@[expose] public def Out.finals {result : Code} {ps : List Param} (o : Out result ps) : Store (Param.finals ps) :=
  (Tuple.toStore (cs := result :: Param.finals ps) o).2

/-- What a call of an effectful function gives back: `Out`, then the world after the call. -/
@[expose] public def OutFx : List Code → Type
  | [] => World
  | c :: cs => c.lean × OutFx cs

/-- `OutFx` of a store's values and a world. -/
@[expose] public def OutFx.mk : {cs : List Code} → Store cs → World → OutFx cs
  | [], _, w => w
  | _ :: _, s, w => (s.1, OutFx.mk s.2 w)

/-- A function that a body calls: its normal form, which a call names as a constant, and its
symbol. This is a mix: `paramsWf` is evidence and the rest is data. -/
public structure Callee where
  /-- the parameters -/
  params : List Param
  /-- the code of the result -/
  result : Code
  /-- the callee's normal form -/
  fn : Fun (Param.codes params) (Option (Out result params))
  /-- the symbol a Core call names -/
  sym : String
  /-- the parameters passed by value have types Core passes by value -/
  paramsWf : Param.wf params = true

/-- The Core signature of a callee. -/
@[expose] public def Callee.sig (g : Callee) : Core.Sig :=
  ⟨g.params.map Param.ty, g.result.ty⟩

/-- An extern or an effectful function that a body calls, which a call reaches through the run's
context rather than through a normal form. This is a mix: `sigParams` and `paramsWf` are evidence
and the rest is data. -/
public structure FxCallee where
  /-- the parameters -/
  params : List Param
  /-- the code of the result -/
  result : Code
  /-- what a Core call names -/
  callee : Core.Callee
  /-- the signature a Core call passes -/
  sig : Core.Sig
  /-- the signature's parameters are the parameters' types -/
  sigParams : sig.params = params.map Param.ty
  /-- the parameters passed by value have types Core passes by value -/
  paramsWf : Param.wf params = true

/-- The result type of a binary operation on a scalar type: `Bool` for a comparison. -/
public abbrev binResult : BinOp → Core.Scalar → Core.Scalar
  | .eq, _ | .ne, _ | .lt, _ | .le, _ => .bool
  | _, s => s

/-- The result type of a unary operation on a scalar type. -/
public abbrev unResult : UnOp → Core.Scalar → Core.Scalar
  | .not, s => s
  | .toU64, _ => .u64
  | .toU8, _ | .toU8W, _ => .u8
  | .toUsize, _ => .usize
  | .conv t, _ | .convW t, _ => t

/-- The code of the `Result` returned by a checked operation on a scalar type. -/
public abbrev checkedResult : Core.Scalar → Code
  | .u64 => ⟨Result Unit UInt64, inferInstance⟩
  | .u8 => ⟨Result Unit UInt8, inferInstance⟩
  | .bool => ⟨Result Unit Bool, inferInstance⟩
  | .usize => ⟨Result Unit usize, inferInstance⟩
  | .i64 => ⟨Result Unit Int64, inferInstance⟩
  | .u32 => ⟨Result Unit UInt32, inferInstance⟩
  | .i32 => ⟨Result Unit Int32, inferInstance⟩

/-- A checked operation on Lean values, passed to `k`: a `Result` holding `ok` when the result
fits or `err ()` when it does not, or `none` for a type without checked arithmetic or a size
addition or multiplication that exceeds `sizeMax` and would depend on the width of a word. -/
@[expose] public def checkedK {A : Type} (op : CheckedOp) (s : Core.Scalar) (a b : s.code.lean)
    (k : (checkedResult s).lean → Option A) : Option A :=
  match op, s, a, b, k with
  | .add, .u64, a, b, k => k (if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .err ())
  | .add, .u8, a, b, k => k (if a.toNat + b.toNat < 2 ^ 8 then .ok (a + b) else .err ())
  | .add, .usize, a, b, k => bind (Op.add (α := usize) a b) fun x => k (.ok x)
  | .sub, .u64, a, b, k => k (if b.toNat ≤ a.toNat then .ok (a - b) else .err ())
  | .sub, .u8, a, b, k => k (if b.toNat ≤ a.toNat then .ok (a - b) else .err ())
  | .sub, .usize, a, b, k => k (if b ≤ a then .ok (a - b) else .err ())
  | .mul, .u64, a, b, k => k (if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b) else .err ())
  | .mul, .u8, a, b, k => k (if a.toNat * b.toNat < 2 ^ 8 then .ok (a * b) else .err ())
  | .mul, .usize, a, b, k => bind (Op.mul (α := usize) a b) fun x => k (.ok x)
  | _, _, _, _, _ => none

/-- A binary operation on Lean values, passed to `k`: a partial one through `bind`, and `none`
for an operation a type does not have. -/
@[expose] public def binK {A : Type} (op : BinOp) (s : Core.Scalar) (a b : s.code.lean)
    (k : (binResult op s).code.lean → Option A) : Option A :=
  match op, s, a, b, k with
  | .add, .u64, a, b, k => bind (Op.add (α := UInt64) a b) k
  | .add, .u8, a, b, k => bind (Op.add (α := UInt8) a b) k
  | .add, .usize, a, b, k => bind (Op.add (α := usize) a b) k
  | .add, .i64, a, b, k => bind (Op.sadd (α := Int64) a b) k
  | .add, .i32, a, b, k => bind (Op.sadd (α := Int32) a b) k
  | .add, .u32, a, b, k => bind (Op.add (α := UInt32) a b) k
  | .sub, .u64, a, b, k => bind (Op.sub (α := UInt64) a b) k
  | .sub, .u8, a, b, k => bind (Op.sub (α := UInt8) a b) k
  | .sub, .usize, a, b, k => bind (Op.sub (α := usize) a b) k
  | .sub, .i64, a, b, k => bind (Op.ssub (α := Int64) a b) k
  | .sub, .i32, a, b, k => bind (Op.ssub (α := Int32) a b) k
  | .sub, .u32, a, b, k => bind (Op.sub (α := UInt32) a b) k
  | .mul, .u64, a, b, k => bind (Op.mul (α := UInt64) a b) k
  | .mul, .u8, a, b, k => bind (Op.mul (α := UInt8) a b) k
  | .mul, .usize, a, b, k => bind (Op.mul (α := usize) a b) k
  | .mul, .i64, a, b, k => bind (Op.smul (α := Int64) a b) k
  | .mul, .i32, a, b, k => bind (Op.smul (α := Int32) a b) k
  | .mul, .u32, a, b, k => bind (Op.mul (α := UInt32) a b) k
  | .div, .u64, a, b, k => bind (Op.div (α := UInt64) a b) k
  | .div, .u8, a, b, k => bind (Op.div (α := UInt8) a b) k
  | .div, .usize, a, b, k => bind (Op.div (α := usize) a b) k
  | .div, .i64, a, b, k => bind (Op.sdiv (α := Int64) a b) k
  | .div, .i32, a, b, k => bind (Op.sdiv (α := Int32) a b) k
  | .div, .u32, a, b, k => bind (Op.div (α := UInt32) a b) k
  | .mod, .u64, a, b, k => bind (Op.mod (α := UInt64) a b) k
  | .mod, .u8, a, b, k => bind (Op.mod (α := UInt8) a b) k
  | .mod, .usize, a, b, k => bind (Op.mod (α := usize) a b) k
  | .mod, .i64, a, b, k => bind (Op.smod (α := Int64) a b) k
  | .mod, .i32, a, b, k => bind (Op.smod (α := Int32) a b) k
  | .mod, .u32, a, b, k => bind (Op.mod (α := UInt32) a b) k
  | .addW, .u64, a, b, k => k ((a : UInt64) + b)
  | .addW, .u8, a, b, k => k ((a : UInt8) + b)
  | .addW, .i64, a, b, k => k ((a : Int64) + b)
  | .addW, .i32, a, b, k => k ((a : Int32) + b)
  | .addW, .u32, a, b, k => k ((a : UInt32) + b)
  | .subW, .u64, a, b, k => k ((a : UInt64) - b)
  | .subW, .u8, a, b, k => k ((a : UInt8) - b)
  | .subW, .i64, a, b, k => k ((a : Int64) - b)
  | .subW, .i32, a, b, k => k ((a : Int32) - b)
  | .subW, .u32, a, b, k => k ((a : UInt32) - b)
  | .mulW, .u64, a, b, k => k ((a : UInt64) * b)
  | .mulW, .u8, a, b, k => k ((a : UInt8) * b)
  | .mulW, .i64, a, b, k => k ((a : Int64) * b)
  | .mulW, .i32, a, b, k => k ((a : Int32) * b)
  | .mulW, .u32, a, b, k => k ((a : UInt32) * b)
  | .mulHi, .u64, a, b, k => k (mulHi (a : UInt64) b)
  | .band, .u64, a, b, k => k ((a : UInt64) &&& b)
  | .band, .u8, a, b, k => k ((a : UInt8) &&& b)
  | .band, .bool, a, b, k => k ((a : Bool) && b)
  | .band, .i64, a, b, k => k ((a : Int64) &&& b)
  | .band, .i32, a, b, k => k ((a : Int32) &&& b)
  | .band, .u32, a, b, k => k ((a : UInt32) &&& b)
  | .bor, .u64, a, b, k => k ((a : UInt64) ||| b)
  | .bor, .u8, a, b, k => k ((a : UInt8) ||| b)
  | .bor, .bool, a, b, k => k ((a : Bool) || b)
  | .bor, .i64, a, b, k => k ((a : Int64) ||| b)
  | .bor, .i32, a, b, k => k ((a : Int32) ||| b)
  | .bor, .u32, a, b, k => k ((a : UInt32) ||| b)
  | .bxor, .u64, a, b, k => k ((a : UInt64) ^^^ b)
  | .bxor, .u8, a, b, k => k ((a : UInt8) ^^^ b)
  | .bxor, .bool, a, b, k => k ((a : Bool) ^^ b)
  | .bxor, .i64, a, b, k => k ((a : Int64) ^^^ b)
  | .bxor, .i32, a, b, k => k ((a : Int32) ^^^ b)
  | .bxor, .u32, a, b, k => k ((a : UInt32) ^^^ b)
  | .shl, .u64, a, b, k => bind (Op.shl (α := UInt64) 64 a b) k
  | .shl, .u8, a, b, k => bind (Op.shl (α := UInt8) 8 a b) k
  | .shl, .i64, a, b, k => bind (Op.sshl (α := Int64) 64 a b) k
  | .shl, .i32, a, b, k => bind (Op.sshl (α := Int32) 32 a b) k
  | .shl, .u32, a, b, k => bind (Op.shl (α := UInt32) 32 a b) k
  | .shr, .u64, a, b, k => bind (Op.shr (α := UInt64) 64 a b) k
  | .shr, .u8, a, b, k => bind (Op.shr (α := UInt8) 8 a b) k
  | .shr, .i64, a, b, k => bind (Op.sshr (α := Int64) 64 a b) k
  | .shr, .i32, a, b, k => bind (Op.sshr (α := Int32) 32 a b) k
  | .shr, .u32, a, b, k => bind (Op.shr (α := UInt32) 32 a b) k
  | .eq, .u64, a, b, k => k ((a : UInt64) == b)
  | .eq, .u8, a, b, k => k ((a : UInt8) == b)
  | .eq, .bool, a, b, k => k ((a : Bool) == b)
  | .eq, .usize, a, b, k => k ((a : usize) == b)
  | .eq, .i64, a, b, k => k ((a : Int64) == b)
  | .eq, .i32, a, b, k => k ((a : Int32) == b)
  | .eq, .u32, a, b, k => k ((a : UInt32) == b)
  | .ne, .u64, a, b, k => k ((a : UInt64) != b)
  | .ne, .u8, a, b, k => k ((a : UInt8) != b)
  | .ne, .bool, a, b, k => k ((a : Bool) != b)
  | .ne, .usize, a, b, k => k ((a : usize) != b)
  | .ne, .i64, a, b, k => k ((a : Int64) != b)
  | .ne, .i32, a, b, k => k ((a : Int32) != b)
  | .ne, .u32, a, b, k => k ((a : UInt32) != b)
  | .lt, .u64, a, b, k => k (decide ((a : UInt64) < b))
  | .lt, .u8, a, b, k => k (decide ((a : UInt8) < b))
  | .lt, .usize, a, b, k => k (decide ((a : usize) < b))
  | .lt, .i64, a, b, k => k (decide ((a : Int64) < b))
  | .lt, .i32, a, b, k => k (decide ((a : Int32) < b))
  | .lt, .u32, a, b, k => k (decide ((a : UInt32) < b))
  | .le, .u64, a, b, k => k (decide ((a : UInt64) ≤ b))
  | .le, .u8, a, b, k => k (decide ((a : UInt8) ≤ b))
  | .le, .usize, a, b, k => k (decide ((a : usize) ≤ b))
  | .le, .i64, a, b, k => k (decide ((a : Int64) ≤ b))
  | .le, .i32, a, b, k => k (decide ((a : Int32) ≤ b))
  | .le, .u32, a, b, k => k (decide ((a : UInt32) ≤ b))
  | _, _, _, _, _ => none

/-- A unary operation on a Lean value, passed to `k`: a partial one through `bind`, and `none` for
an operation a type does not have. -/
@[expose] public def unK {A : Type} (op : UnOp) (s : Core.Scalar) (a : s.code.lean)
    (k : (unResult op s).code.lean → Option A) : Option A :=
  match op, s, a, k with
  | .not, .u64, a, k => k (~~~(a : UInt64))
  | .not, .u8, a, k => k (~~~(a : UInt8))
  | .not, .bool, a, k => k (!(a : Bool))
  | .not, .i64, a, k => k (~~~(a : Int64))
  | .not, .i32, a, k => k (~~~(a : Int32))
  | .not, .u32, a, k => k (~~~(a : UInt32))
  | .toU64, .u64, a, k => k (a : UInt64)
  | .toU64, .u8, a, k => k (UInt8.toUInt64 a)
  | .toU64, .usize, a, k => bind (Op.usizeToWord a) k
  | .toU8, .u64, a, k => bind (Op.wordToU8 a) k
  | .toU8, .usize, a, k => bind (Op.usizeToU8 a) k
  | .toU8W, .u64, a, k => k (UInt64.toUInt8 a)
  | .toUsize, .u64, a, k => bind (Op.wordToUsize a) k
  | .toUsize, .u8, a, k => k (UInt8.toNat a)
  | .conv .i64, .u64, a, k => bind (Op.wordToI64 a) k
  | .conv .u64, .i64, a, k => bind (Op.i64ToWord a) k
  | .conv .usize, .i64, a, k => bind (Op.i64ToUsize a) k
  | .conv .i64, .usize, a, k => bind (Op.usizeToI64 a) k
  | .conv .u64, .u32, a, k => k (UInt32.toUInt64 a)
  | .conv .u32, .u64, a, k => bind (Op.wordToU32 a) k
  | .conv .i64, .i32, a, k => k (Int32.toInt64 a)
  | .conv .i32, .i64, a, k => bind (Op.i64ToI32 a) k
  | .conv .u32, .u8, a, k => k (UInt8.toUInt32 a)
  | .conv .u32, .usize, a, k => bind (Op.usizeToU32 a) k
  | .conv .u32, .i64, a, k => bind (Op.i64ToU32 a) k
  | .conv .u32, .i32, a, k => bind (Op.i32ToU32 a) k
  | .conv .i32, .u8, a, k => k (UInt8.toUInt32 a).toInt32
  | .conv .i32, .u32, a, k => bind (Op.u32ToI32 a) k
  | .conv .i32, .u64, a, k => bind (Op.wordToI32 a) k
  | .conv .i32, .usize, a, k => bind (Op.usizeToI32 a) k
  | .conv .i64, .u8, a, k => k (UInt8.toUInt64 a).toInt64
  | .conv .i64, .u32, a, k => k (UInt32.toUInt64 a).toInt64
  | .conv .u64, .i32, a, k => bind (Op.i32ToWord a) k
  | .conv .usize, .i32, a, k => bind (Op.i32ToUsize a) k
  | .conv .usize, .u32, a, k => k (UInt32.toNat a)
  | .conv .u8, .u32, a, k => bind (Op.u32ToU8 a) k
  | .conv .u8, .i32, a, k => bind (Op.i32ToU8 a) k
  | .conv .u8, .i64, a, k => bind (Op.i64ToU8 a) k
  | .convW .i64, .u64, a, k => k (UInt64.toInt64 a)
  | .convW .u64, .i64, a, k => k (Int64.toUInt64 a)
  | .convW .u32, .u64, a, k => k (UInt64.toUInt32 a)
  | .convW .i32, .i64, a, k => k (Int64.toInt32 a)
  | .convW .i32, .u32, a, k => k (UInt32.toInt32 a)
  | .convW .u32, .i32, a, k => k (Int32.toUInt32 a)
  | _, _, _, _ => none

/-- The variables an `if` or a loop assigns, each with the name the program gives it, which a join
gives back and a loop carries from one iteration to the next. -/
public inductive Vars (scope : List Code) : List Code → Type 1
  /-- no variables -/
  | nil : Vars scope []
  /-- a variable and its name, then the rest -/
  |
  cons {c : Code} {cs : List Code} (name : String) (v : Var scope c) (rest : Vars scope cs) :
    Vars scope (c :: cs)

namespace Vars

/-- The de Bruijn indices of the variables. -/
@[expose] public def idxs {scope cs : List Code} : Vars scope cs → List Nat
  | .nil => []
  | .cons _ v rest => v.idx :: rest.idxs

/-- The variables' values in a store. -/
@[expose] public def pick {scope cs : List Code} : Vars scope cs → Store scope → Store cs
  | .nil, _ => ()
  | .cons _ v rest, s => (v.get s, rest.pick s)

/-- Run `k` on a store with the variables' values replaced by those of a tuple, each bound by a
`let` that carries its name. -/
@[expose] public def unpick {scope cs : List Code} {A : Type} :
    Vars scope cs → Store cs → Store scope → (Store scope → Option A) → Option A
  | .nil, _, s, k => k s
  | .cons n v rest, p, s, k =>
    let y := named n p.1;
    rest.unpick p.2 (v.set s y) k

/-- Whether each variable of the scope is one of the variables or one that `keeps` holds of, so
that a term which keeps the others changes nothing but the variables. -/
@[expose] public def covers {scope cs : List Code} (vars : Vars scope cs) (keeps : Nat → Bool) : Bool :=
  (List.range scope.length).all fun i => vars.idxs.contains i || keeps i

end Vars

/-- What a join gives back or a loop carries, `T`, after the world when `world` holds. -/
@[expose] public def Carried : Bool → Type → Type
  | false, T => T
  | true, T => World × T

namespace Carried

variable {T : Type}

/-- `x`, after the world `w` when the state holds the world. -/
@[expose] public def mk : {world : Bool} → World → T → Carried world T
  | false, _, x => x
  | true, w, x => (w, x)

/-- The state without the world. -/
@[expose] public def val : {world : Bool} → Carried world T → T
  | false, x => x
  | true, p => p.2

/-- The world the state holds, or `w` for a state without one. -/
@[expose] public def world : {world : Bool} → Carried world T → World → World
  | false, _, w => w
  | true, p, _ => p.1

end Carried

/-- What follows a join from the world `w` whose branches are `x`: `k` of the world the branches
give back, or `w` when they do not, and the rest of their result. A join that gives back the world
is `Effect.bindJoin`. -/
@[expose] public def joinThen {T B : Type} :
    (world : Bool) → World → Option (Carried world T) → (World → T → Option B) → Option B
  | false, w, x, k => bind x (k w)
  | true, w, x, k => Effect.bindJoin w x k

/-- What a run of a term goes on to from the store and the world with which it leaves the term:
a `return` with its value, a `break`, a `continue`, or the end of the term with its value. This
is data. -/
public structure Kont (result : Code) (scope : List Code) (c : Code) (A : Type) where
  /-- what a `return` goes on to -/
  ret : Store scope → World → result.lean → Option A
  /-- what a `break` goes on to -/
  brk : Store scope → World → Option A
  /-- what a `continue` goes on to -/
  cont : Store scope → World → Option A
  /-- what the end of the term goes on to -/
  next : Store scope → World → c.lean → Option A

/-- `Empty`, the type of what a loop without `return` returns. -/
@[expose] public def Code.empty : Code :=
  ⟨Empty, inferInstance⟩

/-- The code of the value with which a loop leaves the function: the result's, or `Empty` for a
loop without `return`. -/
@[expose] public def retCode (returns : Bool) (result : Code) : Code :=
  match returns with
  | true => result
  | false => Code.empty

/-- The step with which an iteration returns `x` with the carried state `s`, in a loop that
returns; a loop without `return` has none, and fails as a failed check does, which `vcgen` reads
in a branch that never runs. -/
@[expose] public def retStep {result : Code} {β : Type} :
    (returns : Bool) → result.lean → β → Option (Loop.Step (retCode returns result).lean β)
  | true, x, s => pure (.ret x s)
  | false, _, _ => throw ()

/-- What follows a loop: the function's return when the loop returned, and otherwise `next`. -/
@[expose] public def afterLoop {result : Code} {A : Type} :
    (returns : Bool) →
      Option (retCode returns result).lean → (result.lean → Option A) → Option A → Option A
  | true, r, ret, next => Loop.after r ret next
  | false, _, _, next => next

/-- The value a joined branch gives back: its own; in a join whose branch may return, either the
value it returns or its own; and in a join whose branch may `break` or `continue`, either how it
left the block or its own value. -/
@[expose] public def joinVal (returns leaves : Bool) (result c : Code) : Type :=
  match leaves, returns with
  | true, _ => Loop.Leave result.lean ⊕ c.lean
  | false, true => result.lean ⊕ c.lean
  | false, false => c.lean

/-- A joined branch's return of `x`, which `mk` gives back with the variables; a join whose
branches never leave the block has none. -/
@[expose] public def joinRet {result c : Code} {β : Type} :
    (returns leaves : Bool) → result.lean → (joinVal returns leaves result c → β) → Option β
  | _, true, x, mk => pure (mk (.inl (.ret x)))
  | true, false, x, mk => pure (mk (.inl x))
  | false, false, _, _ => none

/-- A joined branch's `break` or `continue`, `l`, which `mk` gives back with the variables; a join
whose branches never `break` or `continue` has none. -/
@[expose] public def joinLeave {result c : Code} {β : Type} {returns : Bool} :
    (leaves : Bool) → Loop.Leave result.lean → (joinVal returns leaves result c → β) → Option β
  | true, l, mk => pure (mk (.inl l))
  | false, _, _ => none

/-- A joined branch's own value `x`. -/
@[expose] public def joinNext {result c : Code} : (returns leaves : Bool) → c.lean → joinVal returns leaves result c
  | _, true, x => .inr x
  | true, false, x => .inr x
  | false, false, x => x

/-- What follows a join: the function's return when the branch returned, the loop's `brk` or
`cont` when it broke or continued, and otherwise `next`. -/
@[expose] public def afterJoin {result c : Code} {A : Type} :
    (returns leaves : Bool) →
      joinVal returns leaves result c →
        (result.lean → Option A) → Option A → Option A → (c.lean → Option A) → Option A
  | _, true, v, ret, brk, cont, next => Loop.afterLeave v ret brk cont next
  | true, false, v, ret, _, _, next => Loop.afterIf v ret next
  | false, false, x, _, _, _, next => next x

namespace Kont

variable {result : Code} {scope : List Code} {c : Code} {A : Type}

/-- The continuations of a function's body: a `return` and the end of the body give `finish` of
their value, the store and the world. -/
@[expose] public def body {T : Type} (result : Code) (scope : List Code)
    (finish : result.lean → Store scope → World → T) : Kont result scope result T :=
  ⟨fun s w x => pure (finish x s w), fun _ _ => none, fun _ _ => none, fun s w x =>
    pure (finish x s w)⟩

/-- The continuations inside the binder of one more variable, which they drop. -/
@[expose] public def under {d : Code} (k : Kont result scope c A) : Kont result (d :: scope) c A :=
  ⟨fun s w x => k.ret s.2 w x, fun s w => k.brk s.2 w, fun s w => k.cont s.2 w, fun s w x =>
    k.next s.2 w x⟩

/-- The continuations with another end. -/
@[expose] public def withNext {d : Code} (k : Kont result scope c A)
    (next : Store scope → World → d.lean → Option A) : Kont result scope d A :=
  ⟨k.ret, k.brk, k.cont, next⟩

/-- The continuations of a joined branch, which gives back the world when `world` holds, then its
value, or the value it returns when `returns` holds, or its `break` or `continue` when `leaves`
holds, with the variables `vars`. -/
@[expose] public def join {cs : List Code} (vars : Vars scope cs) (returns leaves world : Bool) :
    Kont result scope c (Carried world (joinVal returns leaves result c × Tuple cs)) :=
  ⟨fun s w x => joinRet returns leaves x fun v => Carried.mk w (v, Tuple.ofStore (vars.pick s)),
    fun s w => joinLeave leaves .brk fun v => Carried.mk w (v, Tuple.ofStore (vars.pick s)),
    fun s w => joinLeave leaves .cont fun v => Carried.mk w (v, Tuple.ofStore (vars.pick s)),
    fun s w x => pure (Carried.mk w (joinNext returns leaves x, Tuple.ofStore (vars.pick s)))⟩

/-- The continuations of the body of a loop that carries the world when `world` holds and the
variables `vars`, under the binder of its counter: each iteration ends in a step with the carried
state as it leaves it. -/
@[expose] public def loop {cs : List Code} {d e : Code} (vars : Vars scope cs) (returns world : Bool) :
    Kont result (d :: scope) e
      (Loop.Step (retCode returns result).lean (Carried world (Tuple cs))) :=
  ⟨fun s w x => retStep returns x (Carried.mk w (Tuple.ofStore (vars.pick s.2))), fun s w =>
    pure (.brk (Carried.mk w (Tuple.ofStore (vars.pick s.2)))), fun s w =>
    pure (.next (Carried.mk w (Tuple.ofStore (vars.pick s.2)))), fun s w _ =>
    pure (.next (Carried.mk w (Tuple.ofStore (vars.pick s.2))))⟩

end Kont

/-- The counter of a loop over a scalar type, as the normal form steps it. `Bool` is never a
counter, and its instance here only makes the function total. -/
@[expose, instance_reducible]
public def _root_.Millipede.Core.Scalar.counter : (s : Core.Scalar) → Counter s.code.lean
  | .u64 => inferInstanceAs (Counter UInt64)
  | .u8 => inferInstanceAs (Counter UInt8)
  | .usize => inferInstanceAs (Counter usize)
  | .i64 => inferInstanceAs (Counter Int64)
  | .u32 => inferInstanceAs (Counter UInt32)
  | .i32 => inferInstanceAs (Counter Int32)
  | .bool =>
    { toNat := fun b => if b then 1 else 0, bound := 2, ofNat := fun n => n != 0,
      toNat_ofNat := fun n x h => by cases x <;> simp_all <;> omega }

/-- The head of a loop `for name in lo...<hi` over a counter of scalar type `ty`, which runs at
most `limit` times, whether its body returns, and whether it carries the world. This is data. -/
public structure LoopHead (scope : List Code) where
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
  /-- whether the loop carries the world, which it does when its body calls the world -/
  world : Bool

/-- Constructor `tag` of an enum of code `c`, whose payload has code `d`: the constructor, and
`case`, which passes the payload of a value of the constructor to `f` and any other value to `g`,
each of the other constructors in an arm of its own, with the evidence that the encoding of a value of the constructor is the tag and the
payload's. The evidence holds by evaluation of the enum's `Data` instance at each constructor.
This is a mix: `build_val` and `split` are evidence and the rest is data. -/
public structure Ctor (c d : Code) where
  /-- the constructor's tag -/
  tag : Nat
  /-- the arm of the constructor and the rest of a `match`, which takes the value -/
  case : {A : Type} → c.lean → (d.lean → A) → (c.lean → A) → A
  /-- the constructor -/
  build : d.lean → c.lean
  /-- the encoding of a value the constructor builds -/
  build_val : ∀ p, c.val (build p) = .enum tag (d.val p)
  /-- `case` takes the arm of a value of the constructor, and the rest from any other value -/
  split :
    ∀ (x : c.lean) {A : Type} (f : d.lean → A) (g : c.lean → A),
      (∃ p, c.val x = .enum tag (d.val p) ∧ case x f g = f p) ∨
        (∃ t v, t ≠ tag ∧ c.val x = .enum t v ∧ case x f g = g x)

/-- `n` arms that never run, before the arms `arms`, so that the arm at `arms`' head is arm `n`. -/
@[expose] public def padArms : Nat → Core.ExpList → Core.ExpList
  | 0, arms => arms
  | n + 1, arms => .cons .brk (padArms n arms)

/-- The arms of a Core `match` after the first `n`. -/
@[expose] public def dropArms : Nat → Core.ExpList → Core.ExpList
  | 0, arms => arms
  | _ + 1, .nil => .nil
  | n + 1, .cons _ rest => dropArms n rest

/-- The arms after the first `n` of a Core term that is a `match`, and none of any other term. -/
@[expose] public def armsAfter (n : Nat) : Core.Exp → Core.ExpList
  | .matchEnum _ arms => dropArms n arms
  | _ => .nil

/-- A typed term over a scope of variables, with a value of code `c`, in a function whose result
has code `result` and which calls the functions `callees`. Each constructor but `guard` and
`join`, which erase to their bodies, is a constructor of `Core.Exp`, and a join, a `let` and a
loop carry what the denotation needs to write the normal form. The arms of a `match` are a chain
of terms, one for each constructor, each of which erases to the Core `match` whose arms before
its own never run, so that a proof by induction on terms reaches each arm. -/
public inductive Exp (callees : List Callee) (result : Code) : List Code → Code → Type 1
  /-- the value of an atom -/
  | atom {scope : List Code} {c : Code} (a : Atom scope c) : Exp callees result scope c
  /-- a binary operation on scalars -/
  |
  bin {scope : List Code} (op : BinOp) (s : Core.Scalar) (a b : Atom scope s.code) :
    Exp callees result scope (binResult op s).code
  /-- a checked operation on unsigned scalars, whose value is a `Result` -/
  |
  checked {scope : List Code} (op : CheckedOp) (s : Core.Scalar) (a b : Atom scope s.code) :
    Exp callees result scope (checkedResult s)
  /-- a unary operation on a scalar -/
  |
  un {scope : List Code} (op : UnOp) (s : Core.Scalar) (a : Atom scope s.code) :
    Exp callees result scope (unResult op s).code
  /-- read a place -/
  | read {scope : List Code} {c : Code} (p : Place scope c) : Exp callees result scope c
  /-- the slice `lo...<hi` of an array place without elements, which is at `path` -/
  |
  sliceOf {scope : List Code} {c : Code} {n : Nat} {path : Core.Path} (exclusive : Bool)
    (base : Place scope (Code.arr c n)) (located : (base.static && base.staticPath == path) = true)
    (lo hi : Atom scope (Core.Scalar.code .usize)) :
    Exp callees result scope (Code.span exclusive path c)
  /-- the slice `lo...<hi` of the slice `sv` -/
  |
  subspan {scope : List Code} {c : Code} {e : Bool} {path : Core.Path} (exclusive : Bool)
    (sv : Var scope (Code.span e path c)) (lo hi : Atom scope (Core.Scalar.code .usize)) :
    Exp callees result scope (Code.span exclusive path c)
  /-- the length of the slice `sv` -/
  |
  lenOf {scope : List Code} {c : Code} {e : Bool} {path : Core.Path}
    (sv : Var scope (Code.span e path c)) : Exp callees result scope (Core.Scalar.code .usize)
  /-- a structure or an array built from atoms -/
  |
  mk {scope cs : List Code} {c : Code} (shape : Shape cs c) (args : Atoms scope cs) :
    Exp callees result scope c
  /-- a call of a function of `callees` -/
  |
  call {scope : List Code} (g : Callee) (mem : g ∈ callees) (args : Args scope g.params) :
    Exp callees result scope g.result
  /-- a call of an extern or of an effectful function, which changes the world -/
  |
  callFx {scope : List Code} (g : FxCallee) (args : Args scope g.params) :
    Exp callees result scope g.result
  /-- `let`, whose variable has a name, or none for a temporary of the Core term -/
  |
  letIn {scope : List Code} {c d : Code} (name : Option String) (bound : Exp callees result scope c)
    (body : Exp callees result (c :: scope) d) : Exp callees result scope d
  /-- assign a place -/
  |
  assign {scope : List Code} {c : Code} (p : Place scope c) (rhs : Exp callees result scope c) :
    Exp callees result scope Code.unit
  /-- run `first`, then `second` -/
  |
  seq {scope : List Code} {c d : Code} (first : Exp callees result scope c)
    (second : Exp callees result scope d) : Exp callees result scope d
  /-- an `if`, each of whose branches runs what follows it -/
  |
  ite {scope : List Code} {c : Code} (cond : Atom scope (Core.Scalar.code .bool))
    (thenBranch elseBranch : Exp callees result scope c) : Exp callees result scope c
  /-- the arms of a `match` on the enum the variable `v` holds, from the arm of the constructor
  `con`, which binds its payload, to the last; `rest` is the next arm or `armsNil` -/
  |
  armsCons {scope : List Code} {c d e : Code} (v : Var scope c) (con : Ctor c d)
    (first : Exp callees result (d :: scope) e) (rest : Exp callees result scope e) :
    Exp callees result scope e
  /-- the end of the arms of a `match` on the enum the variable `v` holds -/
  | armsNil {scope : List Code} {c e : Code} (v : Var scope c) : Exp callees result scope e
  /-- a value of an enum built by a constructor from its payload -/
  |
  ctor {scope : List Code} {c d : Code} (con : Ctor c d) (a : Atom scope d) :
    Exp callees result scope c
  /-- a term with branches, an `if` or a `match`, which give back the value, or the value a
  branch returns when `returns` holds, or a `break` or `continue` when `leaves` holds, the
  variables `vars` assign, and the world when `world` holds, so that what follows runs once after
  them -/
  |
  join {scope cs : List Code} {c : Code} (vars : Vars scope cs) (returns leaves world : Bool)
    (body : Exp callees result scope c) : Exp callees result scope c
  /-- leave the function with the value of an atom -/
  | ret {scope : List Code} {c : Code} (a : Atom scope result) : Exp callees result scope c
  /-- leave the innermost loop -/
  | brk {scope : List Code} {c : Code} : Exp callees result scope c
  /-- go on to the next iteration of the innermost loop -/
  | cont {scope : List Code} {c : Code} : Exp callees result scope c
  /-- the obligation that `pre` holds, a `requires` clause or an accessor's precondition, which
  runs no code; the denotation has no answer where it fails -/
  |
  guard {scope : List Code} {c : Code} (pre : Store scope → Prop) (dec : ∀ s, Decidable (pre s))
    (body : Exp callees result scope c) : Exp callees result scope c
  /-- a loop, which carries the variables `vars` from one iteration to the next; the body sees
  the counter as its innermost variable -/
  |
  loop {scope cs : List Code} {d : Code} (head : LoopHead scope) (vars : Vars scope cs)
    (body : Exp callees result (head.ty.code :: scope) d) : Exp callees result scope Code.unit

namespace Exp

variable {callees : List Callee} {result : Code}

/-- The Core term. -/
@[expose] public def erase {scope : List Code} {c : Code} : Exp callees result scope c → Core.Exp
  | .atom a => .atom a.erase
  | .bin op s a b => .bin op s a.erase b.erase
  | .checked op s a b => .checked op s a.erase b.erase
  | .un op s a => .un op s a.erase
  | .read p => .read p.erase
  | .sliceOf exclusive base _ lo hi => .slice exclusive base.erase lo.erase hi.erase
  | .subspan exclusive sv lo hi => .slice exclusive (.var sv.idx) lo.erase hi.erase
  | .lenOf sv => .len (.var sv.idx)
  | .mk (c := c) _ args => .mk c.ty args.erase
  | .call g _ args => args.erase (.call (.fn g.sym) g.sig)
  | .callFx g args => args.erase (.call g.callee g.sig)
  | .letIn (c := c) _ bound body => .letIn c.ty bound.erase body.erase
  | .assign p rhs => .assign p.erase rhs.erase
  | .seq first second => .seq first.erase second.erase
  | .ite cond thenBranch elseBranch => .ite cond.erase thenBranch.erase elseBranch.erase
  | .armsCons v con first rest =>
    .matchEnum (.var v.idx)
      (padArms con.tag (.cons first.erase (armsAfter (con.tag + 1) rest.erase)))
  | .armsNil v => .matchEnum (.var v.idx) .nil
  | .ctor (c := c) con a => .ctor c.ty con.tag a.erase
  | .join _ _ _ _ body => body.erase
  | .ret a => .ret a.erase
  | .brk => .brk
  | .guard _ _ body => body.erase
  | .cont => .cont
  | .loop head _ body => .loop head.ty head.lo.erase head.hi.erase head.limit body.erase

/-- Whether a term never assigns the variable of de Bruijn index `i`; a loop is taken to assign
each variable it carries. -/
@[expose] public def keeps {scope : List Code} {c : Code} : Exp callees result scope c → Nat → Bool
  | .letIn _ bound body, i => bound.keeps i && body.keeps (i + 1)
  | .assign p rhs, i => p.root != i && rhs.keeps i
  | .seq first second, i => first.keeps i && second.keeps i
  | .ite _ thenBranch elseBranch, i => thenBranch.keeps i && elseBranch.keeps i
  | .armsCons _ _ first rest, i => first.keeps (i + 1) && rest.keeps i
  | .join _ _ _ _ body, i => body.keeps i
  | .loop _ vars body, i => body.keeps (i + 1) && !vars.idxs.contains i
  | .guard _ _ body, i => body.keeps i
  | .call _ _ args, i => args.keeps i
  | .callFx _ args, i => args.keeps i
  | _, _ => true

/-- Whether a term calls the world, with a call of an extern or of an effectful function. -/
@[expose] public def fx {scope : List Code} {c : Code} : Exp callees result scope c → Bool
  | .callFx .. => true
  | .letIn _ bound body => bound.fx || body.fx
  | .assign _ rhs => rhs.fx
  | .seq first second => first.fx || second.fx
  | .ite _ thenBranch elseBranch => thenBranch.fx || elseBranch.fx
  | .armsCons _ _ first rest => first.fx || rest.fx
  | .join _ _ _ _ body => body.fx
  | .loop _ _ body => body.fx
  | .guard _ _ body => body.fx
  | _ => false

/-- Whether a term is the arms of a `match` on the variable of de Bruijn index `i` from the arm
of the constructor of tag `tag`. -/
@[expose] public def armsAt {scope : List Code} {c : Code} : Exp callees result scope c → Nat → Nat → Bool
  | .armsCons v con _ _, i, tag => v.idx == i && con.tag == tag
  | .armsNil v, i, _ => v.idx == i
  | _, _, _ => false

/-- Whether the branches of each join, and the body of each loop, assign only the variables the
join gives back or the loop carries among those of the scope, and give back the world exactly
when they call it. The denotation of a term for which this fails may lose an assignment. -/
@[expose] public def ok {scope : List Code} {c : Code} : Exp callees result scope c → Bool
  | .letIn _ bound body => bound.ok && body.ok
  | .assign _ rhs => rhs.ok
  | .seq first second => first.ok && second.ok
  | .ite _ thenBranch elseBranch => thenBranch.ok && elseBranch.ok
  | .armsCons v con first rest => first.ok && rest.ok && rest.armsAt v.idx (con.tag + 1)
  | .join vars _ _ world body => body.ok && vars.covers body.keeps && world == body.fx
  | .loop head vars body =>
    body.ok && vars.covers (fun i => body.keeps (i + 1)) && head.world == body.fx
  | .guard _ _ body => body.ok
  | .call _ _ args => args.ok
  | .callFx _ args => args.ok
  | _ => true

/-- The denotation in continuation-passing style, against the context `ctx` of a run: run the
term on a store and a world, and pass the store and the world with which it leaves, and its value,
to the continuation of `k` for the way it leaves. -/
@[expose] public noncomputable def den {A : Type} (ctx : Core.Ctx) {scope : List Code} {c : Code} :
    Exp callees result scope c → Store scope → World → Kont result scope c A → Option A
  | .atom a, s, w, k => k.next s w (a.den s)
  | .bin op ty a b, s, w, k => binK op ty (a.den s) (b.den s) (k.next s w)
  | .checked op ty a b, s, w, k => checkedK op ty (a.den s) (b.den s) (k.next s w)
  | .un op ty a, s, w, k => unK op ty (a.den s) (k.next s w)
  | .read p, s, w, k => p.getK s (k.next s w)
  | .sliceOf (n := n) _ base _ lo hi, s, w, k =>
    base.getK s fun _ => bind (Op.span (lo.den s) (hi.den s) n) (k.next s w)
  | .subspan _ sv lo hi, s, w, k => bind (Op.subspan (sv.get s) (lo.den s) (hi.den s)) (k.next s w)
  | .lenOf sv, s, w, k => k.next s w (sv.get s).len
  | .mk shape args, s, w, k => shape.buildK (args.store s) (k.next s w)
  | .call g _ args, s, w, k =>
    args.withDisjoint s <|
      args.storeK s fun xs =>
        bind (Fun.apply g.fn xs) fun r => args.writeK s s r.finals fun s' => k.next s' w r.result
  | .callFx g args, s, w, k =>
    args.withDisjoint s <|
      args.storeK s fun xs =>
        bind
          (Effect.call ctx g.callee g.sig xs.cells w fun (b : Out g.result g.params) =>
            (g.result.val b.result, b.finals.cells))
          fun r => args.writeK s s r.1.finals fun s' => k.next s' r.2 r.1.result
  | .letIn name bound body, s, w, k =>
    bound.den ctx s w
      (k.withNext fun s' w' x => bindName name x fun y => body.den ctx (y, s') w' k.under)
  | .assign p rhs, s, w, k =>
    rhs.den ctx s w (k.withNext fun s' w' x => p.setK s' x fun s'' => k.next s'' w' ())
  | .seq first second, s, w, k =>
    first.den ctx s w (k.withNext fun s' w' _ => second.den ctx s' w' k)
  | .ite cond thenBranch elseBranch, s, w, k =>
    if cond.den s = true then thenBranch.den ctx s w k else elseBranch.den ctx s w k
  | .armsCons v con first rest, s, w, k =>
    con.case (v.get s) (fun p => first.den ctx (p, s) w k.under)
      (fun x => rest.den ctx (v.set s x) w k)
  | .armsNil _, _, _, _ => none
  | .ctor con a, s, w, k => k.next s w (con.build (a.den s))
  | .join vars returns leaves world body, s, w, k =>
    joinThen world w (body.den ctx s w (Kont.join vars returns leaves world)) fun w' p =>
      vars.unpick (Tuple.toStore p.2) s fun s' =>
        afterJoin returns leaves p.1 (k.ret s' w') (k.brk s' w') (k.cont s' w') (k.next s' w')
  | .ret a, s, w, k => k.ret s w (a.den s)
  | .brk, s, w, k => k.brk s w
  | .guard pre dec body, s, w, k => @_root_.ite _ (pre s) (dec s) (body.den ctx s w k) (throw ())
  | .cont, s, w, k => k.cont s w
  | .loop head vars body, s, w, k =>
    Loop.seq
      (@Loop.run _ _ _ head.ty.counter ⟨head.lo.den s, head.hi.den s⟩ head.limit
        (Carried.mk w (Tuple.ofStore (vars.pick s)))
        (named head.name fun i p =>
          vars.unpick (Tuple.toStore p.val) s fun s' =>
            body.den ctx (i, s') (p.world w) (Kont.loop vars head.returns head.world)))
      fun r =>
      vars.unpick (Tuple.toStore r.2.val) s fun s' =>
        afterLoop head.returns r.1 (k.ret s' (r.2.world w)) (k.next s' (r.2.world w) ())

end Exp

/-- The Core type of field `idx` of a structure type, or `none` for any other type or an out-of-range
field. -/
@[expose] public def _root_.Millipede.Core.Ty.fieldTy (ty : Core.Ty) (idx : Nat) : Option Core.Ty :=
  match ty with
  | .struct fields _ => fields.get? idx
  | _ => none

/-- Whether every field along a chain matches the Core type of its enclosing structure field and
holds no reference or slice. -/
@[expose] public def Fields.tyOk {c d : Code} : Fields c d → Bool
  | .nil => true
  | .cons (d := d) (e := e) base f =>
    Fields.tyOk base && (d.ty.fieldTy f.idx == some e.ty) && !e.ty.isByRef

/-- Whether every field of a place matches the Core type of its enclosing structure field and
elements hold no reference or slice. -/
@[expose] public def Place.tyOk {scope : List Code} {c : Code} : Place scope c → Bool
  | .var _ _ => true
  | .field (c := d) (d := e) base f =>
    base.tyOk && (d.ty.fieldTy f.idx == some e.ty) && !e.ty.isByRef
  | .elem (c := c) base _ => base.tyOk && !c.ty.isByRef
  | .deref _ _ _ _ => true
  | .span (c := c) _ _ _ fs _ _ => fs.tyOk && !c.ty.isByRef

/-- Whether a shape's Core type matches a structure of its field types or an array of its element
type, with no reference or slice fields or elements. -/
@[expose] public def Shape.tyOk (cs : List Code) (c : Code) : Bool :=
  (match c.ty with
  | .struct fields _ => fields.toList == cs.map Code.ty
  | .arr elem n => (cs.length == n) && cs.all (fun d => d.ty == elem)
  | _ => false) && cs.all (fun d => !d.ty.isByRef)

/-- Whether a constructor's enum type has `d.ty` at payload `tag` and `d` is no reference or
slice. -/
@[expose] public def Ctor.tyOk (c d : Code) (tag : Nat) : Bool :=
  (match c.ty with
  | .enum payloads _ => payloads.get? tag == some d.ty
  | _ => false) && !d.ty.isByRef

/-- Whether every place and field chain in a call's arguments matches its Core types. -/
@[expose] public def Args.tyOk {scope : List Code} : {ps : List Param} → Args scope ps → Bool
  | _, .nil => true
  | _, .val _ rest => rest.tyOk
  | _, .ref (c := c) _ p rest => p.tyOk && !c.ty.isByRef && rest.tyOk
  | _, .span (c := c) _ _ _ fs _ rest => fs.tyOk && !c.ty.isByRef && rest.tyOk

/-- Whether every field, shape, constructor and effectful call result in a typed term matches its
Core types. -/
@[expose] public def Exp.fitsOk {callees : List Callee} {result : Code} :
    {scope : List Code} → {c : Code} → Exp callees result scope c → Bool
  | _, _, .read p => p.tyOk
  | _, _, .sliceOf _ base _ _ _ => base.tyOk
  | _, _, .mk (cs := cs) (c := c) _ _ => Shape.tyOk cs c
  | _, _, .call _ _ args => args.tyOk
  | _, _, .callFx g args => (g.sig.result == g.result.ty) && !g.result.ty.isByRef && args.tyOk
  | _, _, .letIn _ bound body => bound.fitsOk && body.fitsOk
  | _, _, .assign p rhs => p.tyOk && rhs.fitsOk
  | _, _, .seq first second => first.fitsOk && second.fitsOk
  | _, _, .ite _ thenBranch elseBranch => thenBranch.fitsOk && elseBranch.fitsOk
  | _, _, .armsCons (c := c) (d := d) _ con first rest =>
    Ctor.tyOk c d con.tag && first.fitsOk && rest.fitsOk
  | _, _, .ctor (c := c) (d := d) con _ => Ctor.tyOk c d con.tag
  | _, _, .join _ _ _ _ body => body.fitsOk
  | _, _, .guard _ _ body => body.fitsOk
  | _, _, .loop _ _ body => body.fitsOk
  | _, _, _ => true

/-- The normal form of a function without effects whose parameters are `params` and whose body is
`body`, at the arguments `xs`: the denotation on the store the arguments lay out, which gives back
the value the body returns or finishes with and the final values of the exclusive reference and
slice parameters. The context and the world are any run's, which the denotation of a body that
calls no extern never reads, so that its partial evaluation leaves them out. `mp def` writes the
normal form over the parameters as Lean variables, which the codes of `params` may name. -/
@[expose] public noncomputable def normalForm {callees : List Callee} {result : Code} (ctx : Core.Ctx)
    (world : World) (params : List Param) (body : Exp callees result (entryScope params) result)
    (xs : Store (Param.codes params)) : Option (Out result params) :=
  body.den ctx (entryStore params xs) world
    (Kont.body result _ fun x s _ => exitK params s fun fs => Tuple.ofStore (x, fs))

/-- The normal form of an effectful function, over the context of a run and the world before the
call: the denotation, which gives back what `normalForm` gives and the world after the call. -/
@[expose] public noncomputable def normalFormFx {callees : List Callee} {result : Code} (params : List Param)
    (body : Exp callees result (entryScope params) result) (ctx : Core.Ctx) (world : World)
    (xs : Store (Param.codes params)) : Option (OutFx (result :: Param.finals params)) :=
  body.den ctx (entryStore params xs) world
    (Kont.body result _ fun x s w => exitK params s fun fs => OutFx.mk (x, fs) w)

end Millipede.Typed

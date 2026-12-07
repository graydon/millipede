module

public import Millipede.Meta.Data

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

/-- The variables an `if` assigns, each with the name the program gives it, which the `if` gives
back when it joins. -/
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

end Vars

/-- How an `if` goes on to what follows it. -/
inductive Join (scope : List Code) where
  /-- each branch runs what follows; for an `if` with nothing after it, whose continuation is
  the function's return -/
  | copy
  /-- the branches give back the value and the variables `vars` assign, and what follows runs
  once after them -/
  | vars {cs : List Code} (vars : Vars scope cs)

/-- A typed term over a scope of variables, with a value of code `c`, in a function whose result
has code `result` and which calls the functions `callees`. Each constructor is a constructor of
`Core.Exp`, and an `if` and a `let` carry what the denotation needs to write the normal form. -/
inductive Exp (callees : List Callee) (result : Code) : List Code → Code → Type 1
  /-- the value of an atom -/
  | atom {scope : List Code} {c : Code} (a : Atom scope c) : Exp callees result scope c
  /-- a binary operation on scalars -/
  | bin {scope : List Code} (op : BinOp) (s : Core.Scalar) (a b : Atom scope s.code) :
      Exp callees result scope (binResult op s).code
  /-- a unary operation on a scalar -/
  | un {scope : List Code} (op : UnOp) (s : Core.Scalar) (a : Atom scope s.code) :
      Exp callees result scope (unResult op s).code
  /-- read a variable -/
  | read {scope : List Code} {c : Code} (v : Var scope c) : Exp callees result scope c
  /-- a call of a function of `callees` -/
  | call {scope : List Code} (g : Callee) (mem : g ∈ callees) (args : Atoms scope g.params) :
      Exp callees result scope g.result
  /-- `let`, whose variable has a name, or none for a temporary of the Core term -/
  | letIn {scope : List Code} {c d : Code} (name : Option String) (bound : Exp callees result scope c)
      (body : Exp callees result (c :: scope) d) : Exp callees result scope d
  /-- assign a variable, which has a name -/
  | assign {scope : List Code} {c : Code} (name : String) (v : Var scope c)
      (rhs : Exp callees result scope c) : Exp callees result scope Code.unit
  /-- run `first`, then `second` -/
  | seq {scope : List Code} {c d : Code} (first : Exp callees result scope c)
      (second : Exp callees result scope d) : Exp callees result scope d
  /-- an `if`, and how it goes on to what follows -/
  | ite {scope : List Code} {c : Code} (cond : Atom scope (Core.Scalar.code .bool))
      (thenBranch elseBranch : Exp callees result scope c) (join : Join scope) :
      Exp callees result scope c
  /-- leave the function with the value of an atom -/
  | ret {scope : List Code} {c : Code} (a : Atom scope result) : Exp callees result scope c

namespace Exp

variable {callees : List Callee} {result : Code}

/-- The Core term. -/
def erase {scope : List Code} {c : Code} : Exp callees result scope c → Core.Exp
  | .atom a => .atom a.erase
  | .bin op s a b => .bin op s a.erase b.erase
  | .un op s a => .un op s a.erase
  | .read v => .read (.var v.idx)
  | .call g _ args => .call (.fn g.sym) g.sig args.erase
  | .letIn (c := c) _ bound body => .letIn c.ty bound.erase body.erase
  | .assign _ v rhs => .assign (.var v.idx) rhs.erase
  | .seq first second => .seq first.erase second.erase
  | .ite cond thenBranch elseBranch _ => .ite cond.erase thenBranch.erase elseBranch.erase
  | .ret a => .ret a.erase

/-- Whether a term never assigns the variable of de Bruijn index `i`. -/
def keeps {scope : List Code} {c : Code} : Exp callees result scope c → Nat → Bool
  | .letIn _ bound body, i => bound.keeps i && body.keeps (i + 1)
  | .assign _ v rhs, i => v.idx != i && rhs.keeps i
  | .seq first second, i => first.keeps i && second.keeps i
  | .ite _ thenBranch elseBranch _, i => thenBranch.keeps i && elseBranch.keeps i
  | _, _ => true

/-- Whether the branches of each join assign only the join's variables among those of the scope.
The denotation of a term for which this fails may lose an assignment. -/
def ok {scope : List Code} {c : Code} : Exp callees result scope c → Bool
  | .letIn _ bound body => bound.ok && body.ok
  | .assign _ _ rhs => rhs.ok
  | .seq first second => first.ok && second.ok
  | .ite _ thenBranch elseBranch join =>
    thenBranch.ok && elseBranch.ok &&
      match join with
      | .copy => true
      | .vars vars => (List.range scope.length).all fun i =>
        vars.idxs.contains i || (thenBranch.keeps i && elseBranch.keeps i)
  | _ => true

/-- The denotation in continuation-passing style: run the term on a store, and pass a returned
value to `kr` and a value it finishes with, with the store after it, to `k`. -/
def den {A : Type} {scope : List Code} {c : Code} : Exp callees result scope c → Store scope →
    (result.lean → Option A) → (Store scope → c.lean → Option A) → Option A
  | .atom a, s, _, k => k s (a.den s)
  | .bin op ty a b, s, _, k => binK op ty (a.den s) (b.den s) (k s)
  | .un op ty a, s, _, k => unK op ty (a.den s) (k s)
  | .read v, s, _, k => k s (v.get s)
  | .call g _ args, s, _, k => bind (args.apply s g.fn) (k s)
  | .letIn name bound body, s, kr, k =>
    bound.den s kr fun s' x => bindName name x fun y => body.den (y, s') kr fun s'' z => k s''.2 z
  | .assign name v rhs, s, kr, k =>
    rhs.den s kr fun s' x => let y := named name x; k (v.set s' y) ()
  | .seq first second, s, kr, k => first.den s kr fun s' _ => second.den s' kr k
  | .ite cond thenBranch elseBranch .copy, s, kr, k =>
    if cond.den s = true then thenBranch.den s kr k else elseBranch.den s kr k
  | .ite (c := c) cond thenBranch elseBranch (.vars (cs := cs) vars), s, _, k =>
    bind (if cond.den s = true then
        thenBranch.den s (fun _ => none) fun s' x => pure ((x, vars.pick s') : c.lean × Store cs)
      else elseBranch.den s (fun _ => none) fun s' x => pure (x, vars.pick s'))
      fun p => vars.unpick p.2 s fun s' => k s' p.1
  | .ret a, s, kr, _ => kr (a.den s)

end Exp

/-- The normal form of a function whose parameters have codes `params` and whose body is `body`:
the denotation on the store of the arguments, which gives back the value the body returns or
finishes with. -/
def normalForm {callees : List Callee} {result : Code} (params : List Code)
    (body : Exp callees result (params.reverseAux []) result) : Fun params result :=
  Fun.lam params (fun s => body.den s pure fun _ x => pure x) ()

end Millipede.Typed

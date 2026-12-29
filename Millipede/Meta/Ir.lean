module

public import Lean
public import Millipede.Core.Generic
public meta import Millipede.Core.Generic

/-!
# The elaborator's typed body and its Core term

`mp def` reads a body in two steps. It first checks the body's syntax and builds a typed body, a
tree of `Ex` expressions and `St` statements in which every variable is named by a unique id and
every operation knows its scalar type. From the typed body it then builds both the Core term and
the normal form, so the two are made from one source and neither is extracted from the other.

This file defines the typed body and `coreOfBody`, which builds the Core term in administrative
normal form. Every operand that is not a variable or a literal is bound to a fresh variable by
a `let`, whose scope is the operation alone, so the binders that the translation adds never
cover a statement that follows. Variables are first numbered by de Bruijn levels, the depth at
which they are bound, and a last pass turns each level into an index.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean
open Millipede.Core

deriving instance ToExpr for Core.Scalar

deriving instance ToExpr for Core.Atom

deriving instance ToExpr for Core.BinOp

deriving instance ToExpr for Core.CheckedOp

deriving instance ToExpr for Core.UnOp

deriving instance ToExpr for Core.Callee

deriving instance ToExpr for Core.Ty, Core.TyList

deriving instance ToExpr for Core.Sig

deriving instance ToExpr for Core.Place, Core.Exp, Core.ExpList

deriving instance Repr for Core.Place, Core.Exp, Core.ExpList

deriving instance ToExpr for Core.GenericParam

deriving instance ToExpr for Core.GenericArg

deriving instance ToExpr for Core.Instance

deriving instance ToExpr for Core.SigLabel

public meta partial def sigLabelTreeToExpr : Core.SigLabelTree → Expr
  | .leaf l => mkApp (mkConst ``Core.SigLabelTree.leaf) (toExpr l)
  | .node l fs =>
    let ty := mkConst ``Core.SigLabelTree
    let listExpr :=
      (fs.map sigLabelTreeToExpr).foldr (fun e acc => mkApp3 (mkConst ``List.cons [0]) ty e acc)
        (mkApp (mkConst ``List.nil [0]) ty)
    mkApp2 (mkConst ``Core.SigLabelTree.node) (toExpr l) listExpr

instance : ToExpr Core.SigLabelTree where
  toExpr := sigLabelTreeToExpr
  toTypeExpr := mkConst ``Core.SigLabelTree

deriving instance ToExpr for Core.FnLabels

deriving instance ToExpr for Core.LabelInfo

deriving instance ToExpr for Core.Fn

deriving instance Repr for Core.Fn

instance : Inhabited Exp :=
  ⟨.atom .unit⟩

instance : Inhabited Fn :=
  ⟨{ name := "", sig := default, body := default }⟩

/-- The head of a user type as the elaborator sees it, which is data: the structure or inductive
that declares it, the arguments it is applied to, and whether it is declared linear. An argument
that no field's type names is a type index, which the elaborator compares and `MTy.core` erases,
so `Door .opened` and `Door .closed`, or `Q ms` and `Q ns`, are different types with one Core
type. An argument that a field's type names is a type or size parameter of the type, as `T` and
`n` are of `Vec T n`, which the fields' types show, so the head leaves it out of `indices`. -/
structure TyHead where
  /-- the Lean structure or inductive -/
  decl : Name
  /-- the arguments the type is applied to, reduced, which two types must share to be equal -/
  indices : List Expr := []
  /-- the Lean type as written, which the normal form names; a parameter of the generic function
  being checked is in it as the loose bound variable of its position, so that the head names it
  alike wherever the parameter is bound -/
  type : Expr := .const decl []
  /-- how the type is written in a message -/
  shown : String := toString decl
  /-- whether the type is declared linear, which sets the `linear` flag of its Core type -/
  linear : Bool := false
  deriving Inhabited, Repr

/-- Two heads are one type when they name one declaration at equal indices. -/
instance : BEq TyHead where
  beq a b := a.decl == b.decl && a.indices == b.indices && a.linear == b.linear

/-- A Millipede type as the elaborator sees it: its Core shape together with the names of the
Lean declarations behind it, which the normal form needs. -/
inductive MTy where
  /-- `Unit` -/
  | unit
  /-- a scalar -/
  | scalar (s : Scalar)
  /-- `Arr elem len` -/
  | arr (elem : MTy) (len : Nat)
  /-- a structure declared with `deriving Data`, with its fields in order -/
  | struct (head : TyHead) (fields : List (Name × MTy))
  /-- an enum declared with `deriving Data`, with each constructor's optional payload; the
  payload of a constructor of several fields is a structure headed by the constructor -/
  | enum (head : TyHead) (ctors : List (Name × Option MTy))
  /-- `Result err ok` -/
  | result (err ok : MTy)
  /-- `a × b` -/
  | pair (a b : MTy)
  /-- `&t` or `&mut t` -/
  | ref (exclusive : Bool) (target : MTy)
  /-- type parameter `idx` of the generic function being defined, named `name` in Lean -/
  | param (name : Name) (idx : Nat)
  /-- `&[T]` or `&mut [T]`, a slice of elements of type `elem` -/
  | slice (exclusive : Bool) (elem : MTy)
  /-- the window of a reader over the slice variable `data`, a structure of two sizes -/
  | window (data : Name)
  /-- the final value of the exclusive slice or reader parameter `param` of type `ty`, whose Lean
  type depends on the parameter's value -/
  | final (param : Name) (ty : MTy)
  deriving BEq, Inhabited, Repr

/-- The parameters of the generic function that `mp def` is defining, by their Lean names, in the
order of `Core.Fn.params`; empty for a function that is not generic. -/
initialize genericScopeExt : EnvExtension (Array Name) ←
  registerEnvExtension (pure #[])

/-- The Lean name of the size parameter for which the placeholder `n` stands, if it is one. -/
def sizeParamName? (n : Nat) : CoreM (Option Name) := do
  if n < Generic.holeBase then
    return none
  return (genericScopeExt.getState (← getEnv))[n - Generic.holeBase]?

namespace MTy

/-- `UInt64` -/
abbrev u64 : MTy :=
  .scalar .u64

/-- `UInt8` -/
abbrev u8 : MTy :=
  .scalar .u8

/-- `Bool` -/
abbrev bool : MTy :=
  .scalar .bool

/-- `usize` -/
abbrev usize : MTy :=
  .scalar .usize

/-- `Int64` -/
abbrev i64 : MTy :=
  .scalar .i64

/-- `UInt32` -/
abbrev u32 : MTy :=
  .scalar .u32

/-- `Int32` -/
abbrev i32 : MTy :=
  .scalar .i32

/-- The Core type of a Millipede type. -/
partial def core : MTy → Ty
  | .unit => .unit
  | .scalar s => .scalar s
  | .arr elem len => .arr elem.core len
  | .struct head fields => .struct (TyList.ofList (fields.map (·.2.core))) head.linear
  | .enum head ctors =>
    .enum (TyList.ofList (ctors.map fun c => (c.2.map core).getD .unit)) head.linear
  | .result err ok => Ty.result err.core ok.core
  | .pair a b => Ty.pair a.core b.core
  | .ref exclusive target => .ref exclusive target.core
  | .param _ idx => Generic.typeHole idx
  | .slice exclusive elem => .slice exclusive elem.core
  | .window _ => .struct (TyList.ofList [.usize, .usize]) false
  | .final _ ty => ty.core

/-- The element type of an array or slice type. -/
def elemTy : MTy → MTy
  | .arr elem _ | .slice _ elem => elem
  | ty => ty

/-- The Lean type a head stands for: its declaration, or the type as written when it has
arguments, printed with full names, in which each parameter of the current generic function is
named by its variable. -/
partial def headTerm (head : TyHead) : MetaM Term :=
  if head.type.getAppNumArgs == 0 then pure (mkCIdent head.decl) else go head.type
where
  /-- The term of a type in which loose bound variables are parameters. -/
  go (e : Expr) : MetaM Term := do
    if let .bvar k := e then
      let some name := (genericScopeExt.getState (← getEnv))[k]?
        | throwError "the type `{head.shown}` names a parameter of no generic function in scope"
      return mkIdent name
    if !e.hasLooseBVars then
      return ← withOptions (·.setBool `pp.fullNames true) (PrettyPrinter.delab e)
    let .const c _ := e.getAppFn | throwError "the type `{head.shown}` is not an application"
    `($(mkCIdent c) $(← e.getAppArgs.mapM go)*)

/-- The Lean type that stands for a Millipede type in the normal form. A reference stands for
the type of its target. -/
partial def lean : MTy → MetaM Term
  | .unit => `(Unit)
  | .scalar .u64 => `(UInt64)
  | .scalar .u8 => `(UInt8)
  | .scalar .bool => `(Bool)
  | .scalar .usize => `(Nat)
  | .scalar .i64 => `(Int64)
  | .scalar .u32 => `(UInt32)
  | .scalar .i32 => `(Int32)
  | .arr elem len => do
    let lenTerm : Term ←
      match ← sizeParamName? len with
      | some name =>
        pure (mkIdent name)
      | none =>
        pure (quote len)
    `($(mkCIdent `Millipede.Arr) $(← elem.lean) $lenTerm)
  | .struct head _ | .enum head _ => headTerm head
  | .result err ok => do
    `($(mkCIdent `Millipede.Result) $(← err.lean) $(← ok.lean))
  | .pair a b => do
    `($(← a.lean) × $(← b.lean))
  | .ref _ target => target.lean
  | .param name _ => pure (mkIdent name)
  | .slice _ elem => do
    `($(mkCIdent `Millipede.Slice) $(← elem.lean))
  | .window data =>
    `($(mkCIdent `Millipede.Window) 0 ($(mkCIdent `Millipede.Slice.len) $(mkIdent data)))
  | .final x (.slice _ elem) => do
    `($(mkCIdent `Millipede.Arr) $(← elem.lean) ($(mkCIdent `Millipede.Slice.len) $(mkIdent x)))
  | .final x (.ref _ (.window _)) =>
    `($(mkCIdent `Millipede.Window) ($(mkIdent x)).lo ($(mkIdent x)).hi)
  | .final _ ty => ty.lean

/-- How a Millipede type is written in a message. -/
partial def display : MTy → String
  | .unit => "Unit"
  | .scalar .u64 => "UInt64"
  | .scalar .u8 => "UInt8"
  | .scalar .bool => "Bool"
  | .scalar .usize => "usize"
  | .scalar .i64 => "Int64"
  | .scalar .u32 => "UInt32"
  | .scalar .i32 => "Int32"
  | .arr elem len => s!"Arr {elem.display} {len}"
  | .struct head _ | .enum head _ => head.shown
  | .result err ok => s!"Result {err.display} {ok.display}"
  | .pair a b => s!"{a.display} × {b.display}"
  | .ref true target => s!"&mut {target.display}"
  | .ref false target => s!"&{target.display}"
  | .param name _ => toString name
  | .slice true elem => s!"&mut [{elem.display}]"
  | .slice false elem => s!"&[{elem.display}]"
  | .window _ => "Reader"
  | .final _ ty => ty.display

end MTy

mutual
/-- A typed expression of a body. Variables are named by unique ids, which `coreOfBody` turns into
de Bruijn indices. -/
inductive Ex where
    /-- the variable with unique id `id` -/
  | var (id : Nat) (name : Name) (ty : MTy)
    /-- a numeral of a scalar type -/
  | lit (s : Scalar) (value : Nat)
    /-- `()` -/
  | unit
    /-- a binary operation on operands of scalar type `s` -/
  | bin (op : BinOp) (s : Scalar) (lhs rhs : Ex)
    /-- a checked operation `+?`, `-?` or `*?`, whose value is a `Result Unit s` -/
  | checked (op : CheckedOp) (s : Scalar) (lhs rhs : Ex)
    /-- a unary operation on an operand of scalar type `s` with a result of scalar type `res` -/
  | un (op : UnOp) (s res : Scalar) (arg : Ex)
    /-- `a && b`, which evaluates `b` only when `a` is true -/
  | and (lhs rhs : Ex)
    /-- `a || b`, which evaluates `b` only when `a` is false -/
  | or (lhs rhs : Ex)
    /-- `min e n` of a scalar `e` and a numeral, the bound of a loop known only at run time -/
  | minLit (arg : Ex) (s : Scalar) (n : Nat)
    /-- read a place -/
  | read (p : Pl)
    /-- a structure, a pair or an array built from its fields or elements -/
  | mk (ty : MTy) (args : List Ex)
    /-- the call of an earlier `mp def` or an extern; `fn` is its Lean name, `callee` what Core calls -/
  | call (fn : Name) (callee : Callee) (sig : Sig) (args : List Ex) (res : MTy)
    /-- an `if` expression with a value -/
  | ite (cond : Ex) (thenBranch elseBranch : Ex) (ty : MTy)
    /-- constructor `tag`, named `ctor`, of an enum type, with its payload -/
  | ctor (ty : MTy) (tag : Nat) (ctor : Name) (payload : Ex)
    /-- `&p` or `&mut p`, a reference passed to a reference parameter -/
  | borrow (exclusive : Bool) (p : Pl)
    /-- field `k`, named `fname`, of a structure value that is not a place, such as a result -/
  | proj (e : Ex) (k : Nat) (fname : Name) (ty : MTy)
    /-- `replace p e`, the value the place `p` held before `e` replaced it, which only the
  right side of a `let` is -/
  | replace (p : Pl) (e : Ex)
    /-- `&p[lo...<hi]` or `&mut p[lo...<hi]`, a slice of an array or slice place -/
  | slice (exclusive : Bool) (p : Pl) (lo hi : Ex)
    /-- `p.len`, the length of a slice place -/
  | len (p : Pl)
    /-- element `i` of a slice `e` that is not a place, such as a reader's window -/
  | elem (e : Ex) (i : Ex) (ty : MTy)
/-- A typed place: a variable, a field of a place or an element of an array place. -/
inductive Pl where
    /-- a variable -/
  | var (id : Nat) (name : Name) (ty : MTy)
    /-- field `k`, named `fname`, of a structure place -/
  | field (base : Pl) (k : Nat) (fname : Name) (ty : MTy)
    /-- element `index` of an array place -/
  | index (base : Pl) (index : Ex) (ty : MTy)
    /-- the place a reference variable names; `ty` is the type of the place -/
  | deref (base : Pl) (ty : MTy)
end

mutual
/-- A typed statement of a body. A `letDecl` binds its variable for the statements that follow it
in the same block, and the value of a block is the value of its last statement. -/
inductive St where
    /-- `let x := rhs` or `let mut x := rhs` -/
  | letDecl (id : Nat) (name : Name) (ty : MTy) (mutable : Bool) (rhs : Ex)
    /-- assignment of a place -/
  | assign (p : Pl) (rhs : Ex)
    /-- an `if` statement -/
  | ite (cond : Ex) (thenBlock elseBlock : List St)
    /-- `for x in lo...<hi do body` over a counter of type `s`; `limit` bounds `hi` and so the
  number of iterations -/
  | loop (id : Nat) (name : Name) (s : Scalar) (lo hi : Ex) (limit : Nat) (body : List St)
    /-- `break` -/
  | brk
    /-- `continue` -/
  | cont
    /-- `return e` -/
  | ret (e : Ex)
    /-- an expression, whose value is the block's value when it comes last -/
  | expr (e : Ex)
    /-- `match` on a value of an enum type; each arm is a constructor, the unique id and name of
  its payload variable, and its block, in the order of the constructors -/
  | matchEnum (scrut : Ex) (arms : List MatchArm)
    /-- the obligation that the Lean predicate `pre` holds of the values of `args`, which runs no
  code; an accessor's precondition at a use of the accessor -/
  | require (pre : Name) (args : List Ex)
/-- One arm of a `match` on an enum: the constructor's name, the unique id and the name of the
payload variable, which is `none` when the arm does not name it, the payload's type, and the
arm's block. -/
inductive MatchArm where
  | mk (ctor : Name) (id : Nat) (name : Option Name) (ty : MTy) (body : List St)
end

instance : Inhabited St :=
  ⟨.brk⟩

mutual
/-- The type of a typed expression. -/
partial def Ex.ty : Ex → MTy
  | .var _ _ ty => ty
  | .lit s _ => .scalar s
  | .unit => .unit
  | .bin op s _ _ =>
    match op with
    | .eq | .ne | .lt | .le => .bool
    | _ => .scalar s
  | .checked _ s _ _ => .result .unit (.scalar s)
  | .un _ _ res _ => .scalar res
  | .and .. | .or .. => .bool
  | .minLit _ s _ => .scalar s
  | .read p => p.ty
  | .mk ty _ => ty
  | .call _ _ _ _ res => res
  | .ite _ _ _ ty => ty
  | .ctor ty .. => ty
  | .borrow x p => .ref x p.ty
  | .proj _ _ _ ty => ty
  | .replace p _ => p.ty
  | .slice x p _ _ => .slice x p.ty.elemTy
  | .len _ => .usize
  | .elem _ _ ty => ty
/-- The type of a typed place. -/
partial def Pl.ty : Pl → MTy
  | .var _ _ ty => ty
  | .field _ _ _ ty => ty
  | .index _ _ ty => ty
  | .deref _ ty => ty
end

/-- The root variable of a place, with its name and unique id. -/
def Pl.root : Pl → Name × Nat
  | .var id name _ => (name, id)
  | .field base .. | .index base .. | .deref base _ => base.root

/-- The unique ids of variables used as array or slice indices in a place. -/
partial def Pl.indexIds : Pl → List Nat
  | .var .. => []
  | .field base .. | .deref base .. => base.indexIds
  | .index base (.var id _ _) _ => id :: base.indexIds
  | .index base _ _ => base.indexIds

/-! ## Building the Core term -/

/-- The state of the Core translation at one point of a body: the depth of the Core context and
the level of each variable in scope, by unique id. -/
structure GenEnv where
  /-- the number of variables bound around this point, temporaries included -/
  depth : Nat
  /-- the de Bruijn level of each variable of the body in scope, by unique id -/
  levels : Std.HashMap Nat Nat

namespace GenEnv

/-- The environment inside one more binder, which binds a temporary. -/
def push (g : GenEnv) : GenEnv :=
  { g with depth := g.depth + 1 }

/-- The environment inside one more binder, which binds the variable with unique id `id`. -/
def bind (g : GenEnv) (id : Nat) : GenEnv :=
  { depth := g.depth + 1, levels := g.levels.insert id g.depth }

/-- The level of the variable with unique id `id`. -/
def level (g : GenEnv) (id : Nat) : Nat :=
  g.levels.getD id 0

end GenEnv

/-- The `Bool` literal for `b`. -/
def boolAtom (b : Bool) : Atom :=
  .lit .bool (if b then 1 else 0)

mutual
/-- Build the Core term of an expression whose operands are bound by `let`s around it. Variables
are numbered by level. -/
partial def genExp (g : GenEnv) : Ex → Exp
  | .var id _ _ => .atom (.var (g.level id))
  | .lit s n => .atom (.lit s n)
  | .unit => .atom .unit
  | .bin op s a b => genAtom g a fun g a => genAtom g b fun _ b => .bin op s a b
  | .checked op s a b => genAtom g a fun g a => genAtom g b fun _ b => .checked op s a b
  | .un op s _ a => genAtom g a fun _ a => .un op s a
  | .and a b => genAtom g a fun g a => .ite a (genExp g b) (.atom (boolAtom false))
  | .or a b => genAtom g a fun g a => .ite a (.atom (boolAtom true)) (genExp g b)
  | .minLit a s n =>
    genAtom g a fun g a =>
      .letIn .bool (.bin .lt s a (.lit s n)) (.ite (.var g.depth) (.atom a) (.atom (.lit s n)))
  | .read p => genPlace g p fun _ p => .read p
  | .mk ty args => genAtoms g args fun _ args => .mk ty.core args
  | .call _ callee sig args _ => genArgs g args fun _ args => .call callee sig args
  | .ite c a b _ => genAtom g c fun g c => .ite c (genExp g a) (genExp g b)
  | .ctor ty tag _ payload => genAtom g payload fun _ a => .ctor ty.core tag a
  | .borrow x p => genPlace g p fun _ p => .borrow x p
  | .proj e k _ _ =>
    genAtom g e fun _ a =>
      match a with
      | .var v => .read (.field (.var v) k)
      | _ => .atom .unit
  | .replace p _ => genPlace g p fun _ p => .read p
  | .slice x p lo hi =>
    genPlace g p fun g p => genAtom g lo fun g lo => genAtom g hi fun _ hi => .slice x p lo hi
  | .len p => genPlace g p fun _ p => .len p
  | .elem e i _ =>
    genAtom g e fun g a =>
      match a with
      | .var v => genAtom g i fun _ i => .read (.index (.var v) i)
      | _ => .atom .unit
/-- Bind an expression to an atom: a variable or literal is its own atom, a slice is bound by a
`let` inside the `let`s of its bounds, since Core's label check reads a slice only as the bound of
a `let`, and anything else is bound by a `let` around the term that `k` builds. -/
partial def genAtom (g : GenEnv) (e : Ex) (k : GenEnv → Atom → Exp) : Exp :=
  match e with
  | .var id _ _ => k g (.var (g.level id))
  | .lit s n => k g (.lit s n)
  | .unit => k g .unit
  | .slice x p lo hi =>
    genPlace g p fun g p =>
      genAtom g lo fun g lo =>
        genAtom g hi fun g hi => .letIn e.ty.core (.slice x p lo hi) (k g.push (.var g.depth))
  | _ => .letIn e.ty.core (genExp g e) (k g.push (.var g.depth))
/-- Bind an expression to an atom whose value cannot change: a literal is its own atom, and
anything else, a variable included, is copied into a fresh variable by a `let`. -/
partial def genSnapshot (g : GenEnv) (e : Ex) (k : GenEnv → Atom → Exp) : Exp :=
  match e with
  | .lit s n => k g (.lit s n)
  | _ => .letIn e.ty.core (genExp g e) (k g.push (.var g.depth))
/-- Bind a list of expressions to atoms, left to right. -/
partial def genAtoms (g : GenEnv) : List Ex → (GenEnv → List Atom → Exp) → Exp
  | [], k => k g []
  | e :: es, k => genAtom g e fun g a => genAtoms g es fun g as => k g (a :: as)
/-- Bind the arguments of a call to atoms: first each argument computed by an expression other
than a borrow, left to right, then the borrows, left to right, next to the call. An argument is
then never computed while a borrow before it is live. -/
partial def genArgs (g : GenEnv) (args : List Ex) (k : GenEnv → List Atom → Exp) : Exp :=
  genAtoms g (args.filter computed) fun g cs =>
    match borrow2Places args with
    | some (p1, p2) =>
      genPlace g p1 fun g cp1 =>
        genPlace g p2 fun g cp2 =>
          let pairTy := Ty.pair (.ref true p1.ty.core) (.ref true p2.ty.core)
          let pairLvl := g.depth
          let r1Lvl := g.depth + 1
          let r2Lvl := g.depth + 2
          let g' := g.push.push.push
          .letIn pairTy (.borrow2 cp1 cp2)
            (.letIn (.ref true p1.ty.core) (.read (.field (.var pairLvl) 0))
              (.letIn (.ref true p2.ty.core) (.read (.field (.var pairLvl) 1))
                (go2 g' args cs [r1Lvl, r2Lvl] [])))
    | none => go g args cs []
where
  /-- Whether a place has no array/slice index. -/
  staticPl : Pl → Bool
    | .var .. => true
    | .field base .. | .deref base .. => staticPl base
    | .index .. => false
  /-- The two places when `args` is a double exclusive borrow with at least one non-static place
  and no other borrows or exclusive slices. -/
  borrow2Places (es : List Ex) : Option (Pl × Pl) :=
    let hasMutSlice :=
      es.any fun
        | .slice true .. => true
        | _ => false
    let hasShared :=
      es.any fun
        | .borrow false _ => true
        | _ => false
    if hasMutSlice || hasShared then none
    else
      match
        es.filterMap fun
          | .borrow true p => some p
          | _ => none with
      | [p1, p2] => if !(staticPl p1 && staticPl p2) then some (p1, p2) else none
      | _ => none
  /-- Whether an argument is computed by an expression other than a borrow. -/
  computed (e : Ex) : Bool := !(e matches .borrow .. | .var .. | .lit .. | .unit)
  /-- Bind the rest of the arguments, whose computed ones are the atoms `cs`. -/
  go (g : GenEnv) : List Ex → List Atom → List Atom → Exp
    | [], _, acc => k g acc.reverse
    | e :: es, cs, acc =>
      match computed e, cs with
      | true, c :: cs => go g es cs (c :: acc)
      | true, [] => .atom .unit
      | false, cs => genAtom g e fun g a => go g es cs (a :: acc)
  /-- Bind the rest of the arguments when the two exclusive borrows are already in `lvls`. -/
  go2 (g : GenEnv) : List Ex → List Atom → List Nat → List Atom → Exp
    | [], _, _, acc => k g acc.reverse
    | .borrow true _ :: es, cs, l :: ls, acc => go2 g es cs ls (.var l :: acc)
    | e :: es, cs, ls, acc =>
      match computed e, cs with
      | true, c :: cs => go2 g es cs ls (c :: acc)
      | true, [] => .atom .unit
      | false, cs => genAtom g e fun g a => go2 g es cs ls (a :: acc)
/-- Build the Core place of a typed place, binding its indices to atoms. -/
partial def genPlace (g : GenEnv) (p : Pl) (k : GenEnv → Place → Exp) : Exp :=
  match p with
  | .var id _ _ => k g (.var (g.level id))
  | .field base n _ _ => genPlace g base fun g base => k g (.field base n)
  | .index base i _ => genPlace g base fun g base => genAtom g i fun g i => k g (.index base i)
  | .deref base _ => genPlace g base fun g base => k g (.deref base)
end

mutual
/-- Build the Core term of a block, whose value is the value of its last statement. -/
partial def genBlock (g : GenEnv) : List St → Exp
  | [] => .atom .unit
  | .require .. :: rest => genBlock g rest
  | .letDecl id _ ty _ (.replace p rhs) :: rest =>
    -- the old value is read and the new one written in one statement, whose indices are atoms
    genPlace g p fun g p =>
      let g := g.bind id
      .letIn ty.core (.read p) (.seq (.assign p (genExp g rhs)) (genBlock g rest))
  | .letDecl id _ ty _ (.slice x p lo hi) :: rest =>
    genPlace g p fun g p =>
      genAtom g lo fun g lo =>
        genAtom g hi fun g hi => .letIn ty.core (.slice x p lo hi) (genBlock (g.bind id) rest)
  | .letDecl id _ ty _ rhs :: rest => .letIn ty.core (genExp g rhs) (genBlock (g.bind id) rest)
  | [s] => genStmt g s
  | s :: rest => .seq (genStmt g s) (genBlock g rest)
/-- Build the Core term of one statement other than a `let`. -/
partial def genStmt (g : GenEnv) : St → Exp
  | .letDecl .. | .require .. => .atom .unit
  | .assign p rhs => genPlace g p fun g p => .assign p (genExp g rhs)
  | .ite c thenBlock elseBlock =>
    genAtom g c fun g c => .ite c (genBlock g thenBlock) (genBlock g elseBlock)
  | .loop id _ s lo (.minLit e _ n) limit body =>
    -- `for i in lo...<min e n` runs to the static bound `n` and leaves when `e ≤ i`, so the
    -- loop's bound is a literal and the interval analysis bounds the counter by it; `e` is
    -- evaluated once, into a fresh variable, before the loop, because the body may assign the
    -- variables it reads
    genAtom g lo fun g lo =>
      genSnapshot g e fun g e =>
        let g' := g.bind id
        let i : Atom := .var (g'.level id)
        let guard : Exp := .letIn .bool (.bin .le s e i) (.ite (.var g'.depth) .brk (.atom .unit))
        .loop s lo (.lit s n) limit (.seq guard (genBlock g' body))
  | .loop id _ s lo hi limit body =>
    genAtom g lo fun g lo =>
      genAtom g hi fun g hi => .loop s lo hi limit (genBlock (g.bind id) body)
  | .brk => .brk
  | .cont => .cont
  | .ret e => genAtom g e fun _ a => .ret a
  | .expr e => genExp g e
  | .matchEnum scrut arms =>
    -- the scrutinee is bound to a variable, whose place the `match` reads
    .letIn scrut.ty.core (genExp g scrut)
      (let g := g.push
       .matchEnum (.var (g.depth - 1))
        (ExpList.ofList
          (arms.map fun
            | .mk _ id _ _ body => genBlock (g.bind id) body)))
end

/-- Turn a level into an index at depth `depth`. -/
def levelToIndex (depth level : Nat) : Nat :=
  depth - 1 - level

/-- Turn the levels of an atom into indices. -/
def atomIdx (depth : Nat) : Atom → Atom
  | .var level => .var (levelToIndex depth level)
  | a => a

mutual
/-- Turn the levels of a place into indices. -/
partial def placeIdx (d : Nat) : Place → Place
  | .var level => .var (levelToIndex d level)
  | .field base k => .field (placeIdx d base) k
  | .index base i => .index (placeIdx d base) (atomIdx d i)
  | .deref base => .deref (placeIdx d base)
/-- Turn the levels of a term into indices, counting the binders passed on the way down. -/
partial def expIdx (d : Nat) : Exp → Exp
  | .atom a => .atom (atomIdx d a)
  | .bin op s a b => .bin op s (atomIdx d a) (atomIdx d b)
  | .checked op s a b => .checked op s (atomIdx d a) (atomIdx d b)
  | .un op s a => .un op s (atomIdx d a)
  | .read p => .read (placeIdx d p)
  | .borrow x p => .borrow x (placeIdx d p)
  | .borrow2 p q => .borrow2 (placeIdx d p) (placeIdx d q)
  | .slice x p lo hi => .slice x (placeIdx d p) (atomIdx d lo) (atomIdx d hi)
  | .len p => .len (placeIdx d p)
  | .mk ty args => .mk ty (args.map (atomIdx d))
  | .ctor ty tag a => .ctor ty tag (atomIdx d a)
  | .call c sig args => .call c sig (args.map (atomIdx d))
  | .letIn ty bound body => .letIn ty (expIdx d bound) (expIdx (d + 1) body)
  | .assign p rhs => .assign (placeIdx d p) (expIdx d rhs)
  | .seq a b => .seq (expIdx d a) (expIdx d b)
  | .ite c a b => .ite (atomIdx d c) (expIdx d a) (expIdx d b)
  | .matchEnum p arms => .matchEnum (placeIdx d p) (expsIdx (d + 1) arms)
  | .switch a cases arms dflt => .switch (atomIdx d a) cases (expsIdx d arms) (expIdx d dflt)
  | .loop s lo hi limit body => .loop s (atomIdx d lo) (atomIdx d hi) limit (expIdx (d + 1) body)
  | .brk => .brk
  | .cont => .cont
  | .ret a => .ret (atomIdx d a)
/-- Turn the levels of a list of terms into indices at one depth. -/
partial def expsIdx (d : Nat) : ExpList → ExpList
  | .nil => .nil
  | .cons e es => .cons (expIdx d e) (expsIdx d es)
end

/-- The Core term of a body whose parameters have the unique ids `params`, first parameter
first, so that the last parameter is index 0. -/
def coreOfBody (params : List Nat) (body : List St) : Exp :=
  let g : GenEnv := params.foldl GenEnv.bind { depth := 0, levels := {} }
  expIdx params.length (genBlock g body)

end Millipede.Meta

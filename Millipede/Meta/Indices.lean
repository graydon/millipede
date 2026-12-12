module

public import Millipede.Meta.Generic
public import Millipede.Meta.Ghost
public import Millipede.Meta.Units
public import Millipede.Meta.Cap
public meta import Millipede.Meta.Generic
public meta import Millipede.Meta.Ghost
public meta import Millipede.Meta.Units

/-!
# User types with indices

A structure or enum may take parameters, such as `structure Door (state : DoorState)` or
`structure Q (u : Measure D)`. An argument of such a type is a type index: `mtyOfExpr` records it
in the type's head, reduced, so two types are equal only when their indices reduce to the same
value, and `MTy.core` erases it, so every index gives one Core type. A field's type may therefore
not depend on an index, and an index must be known before the program runs, so a function
generic over an index is refused.

A type is linear when its own module derives `Linear`, which `deriving Linear, Data` gives every
value of its indices. The head of such a type sets the `linear` flag of its Core type, and so does
its `Data` instance, which is made after it. Both are read from the module that defines the type,
and an index is reduced as every module sees it, so the module that defines a function and its
importers give its parameters the same types.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Meta

/-- Run `k` on the parameters of the inductive `decl`, as local variables, and the type `decl`
applied to them. -/
def withTypeParams {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n]
    {α : Type} (decl : Name) (k : Array Expr → Expr → n α) : n α := do
  let ind ← (getConstInfoInduct decl : MetaM _)
  unless ind.levelParams.isEmpty && ind.numIndices == 0 do
    (throwError "`{decl}` is not a Millipede type, because it has universe levels or indices" :
      MetaM Unit)
  forallBoundedTelescope ind.type ind.numParams fun params _ =>
    k params (mkAppN (mkConst decl) params)

/-- Whether the constants `a` and `b` are declared in the same module. -/
def sameModule (env : Environment) (a b : Name) : Bool :=
  (env.getModuleIdxFor? a).map (·.toNat) == (env.getModuleIdxFor? b).map (·.toNat)

/-- Whether the inductive `decl` is declared linear at every value of its parameters: whether the
module that defines `decl` declares `decl.instLinear`, an instance of `Linear` for it, which
`deriving Linear` makes. Linearity is read from that module alone and not found by instance
search, so another module can neither make a type linear by an instance of its own nor make a
linear type ordinary by erasing its instance. -/
def linearDecl (decl : Name) : MetaM Bool := do
  let env ← getEnv
  let inst := decl ++ `instLinear
  let some info := env.find? inst | return false
  unless sameModule env decl inst do return false
  forallTelescope info.type fun _ body =>
    return body.isAppOfArity ``Millipede.Linear 1 && body.appArg!.isAppOf decl

/-- Refuse the user type `decl` unless the `Data` instance that instance search finds for it is
declared in the module that defines `decl`, so that its layout, which every statement about a
value of the type reads, is the one its module gave it, whatever instances other modules add. -/
def ownedData (decl : Name) : MetaM Unit := do
  -- a capability token has no layout: the elaborator erases it before Core
  if decl == ``Millipede.Cap then return
  withTypeParams decl fun _ self => do
    let some inst ← synthInstance? (mkApp (mkConst ``Millipede.Data) self)
      | throwError "`{decl}` has no `Data` instance; its module derives one with `deriving Data`"
    let env ← getEnv
    unless inst.getAppFn.constName?.any (sameModule env decl) do
      throwError "the `Data` instance of `{decl}` found here,{indentExpr inst}\nis not the one of \
        the module that defines `{decl}`, which alone gives the type its layout"

/-- `ty`, the type of field `field` of `decl` under the parameters `params`, refused when it
depends on a parameter or on another field, because the Core type of `decl` is the same at every
index. -/
def indexFree (decl field : Name) (params : Array Expr) (ty : Expr) : MetaM Expr := do
  if ty.hasLooseBVars || params.any (ty.containsFVar ·.fvarId!) then
    throwError "the field `{field}` of `{decl}` has a type that depends on the type's indices or \
      on another field, but every index of a type has one Core type"
  return ty

/-- The data fields of the structure `decl` with their types, leaving out ghost data. -/
def structFieldTypes (decl : Name) : MetaM (List (Name × Expr)) :=
  withTypeParams decl fun params _ => do
    let fields ← (getStructureFields (← getEnv) decl).toList.filterM fun f =>
      return !(← isGhostField decl f)
    fields.mapM fun f => do
      let proj ← getConstInfo (decl ++ f)
      let ty ← instantiateForall proj.type params
      return (f, ← indexFree decl f params ty.bindingBody!)

/-- The constructors of the inductive `decl`, each with its fields and their types. -/
def ctorFieldTypes (decl : Name) : MetaM (List (Name × List (Name × Expr))) :=
  withTypeParams decl fun params _ => do
    (← getConstInfoInduct decl).ctors.mapM fun ctor => do
      let ty ← instantiateForall (← getConstInfoCtor ctor).type params
      forallTelescope ty fun fields _ => do
        let tys ← fields.toList.mapM fun x => do
          let name ← x.fvarId!.getUserName
          return (name, ← indexFree ctor name params (← inferType x))
        -- a field's type that names an earlier field depends on it
        if tys.any (fun (_, t) => fields.any (t.containsFVar ·.fvarId!)) then
          throwError "a field of `{ctor}` has a type that depends on another field"
        return (ctor, tys)

/-- The head of the user type `ty`, which is `decl` applied to `args`. Each index is reduced by
`reduce`, which refuses a value that depends on the body of a Millipede function. -/
def userHead (decl : Name) (ty : Expr) (args : Array Expr) (reduce : Expr → MetaM Expr) :
    MetaM TyHead := do
  let indices ← args.toList.mapM fun a => do
    let a ← instantiateMVars a
    if a.hasFVar || a.hasMVar then
      throwError "the index{indentExpr a}\nof `{decl}` must be known before the program runs; a \
        function generic over an index is not part of Millipede"
    reduce a
  ownedData decl
  let shown ← if args.isEmpty then pure (toString decl) else pure (toString (← ppExpr ty))
  return { decl, indices, type := ty, shown, linear := ← linearDecl decl }

/-- The payload of the constructor `ctor`, of several fields, as a structure headed by the
constructor. -/
def ctorPayload (ctor : Name) (fields : List (Name × MTy)) : MTy := .struct { decl := ctor } fields

/-- The fields of the payload of the constructor `ctor` when it has several. -/
def ctorFields? (ctor : Name) : MTy → Option (List (Name × MTy))
  | .struct head fields => if head.decl == ctor then some fields else none
  | _ => none

/-- The path of fields from a structure of type `ty` to its field `f`: the field itself, or a
field of a parent that `extends` embeds as a field `toParent`, searched in order. Each step is the
field's position, name and type. -/
partial def fieldPath? (env : Environment) (ty : MTy) (f : Name) :
    Option (List (Nat × Name × MTy)) :=
  match ty with
  | .struct head fields =>
    match fields.findIdx? (·.1 == f) with
    | some k => some [(k, f, fields[k]!.2)]
    | none => fields.zipIdx.findSome? fun ((name, fty), k) =>
      if (isSubobjectField? env head.decl name).isSome then
        (fieldPath? env fty f).map ((k, name, fty) :: ·)
      else none
  | _ => none

end Millipede.Meta

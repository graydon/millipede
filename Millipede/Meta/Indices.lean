module

public import Millipede.Meta.Ghost
public import Millipede.Meta.Cap
public meta import Millipede.Meta.Ghost

/-!
# User types with indices and parameters

A structure or enum may take parameters, such as `structure Door (state : DoorState)`,
`structure Q (u : Measure D)` or `structure Vec (T : Type) (n : Nat)`. A parameter that no data
field's type names is a type index: `mtyOfExpr` records its argument in the type's head, reduced,
so two types are equal only when their indices reduce to the same value, and `MTy.core` erases
it, so every index gives one Core type. An index must be known before the program runs, so a
function generic over an index is refused.

A parameter that a data field's type names is a type parameter, of type `Type`, or a size
parameter, of type `Nat`, and the Core type follows it: `Vec T n` has the fields `Arr T n` and
`usize`, and its `Data` instance, given `Data T`, has the Core type of those fields. The head of
such a type leaves these arguments to the types of its fields, which `mtyOfExpr` reads at the
arguments given, so `Vec UInt64 16` has the field `Arr UInt64 16`, and in a generic function
`Vec T n` has the field whose element and length are the placeholders of `T` and `n`. The Lean
type in the head names a parameter of the generic function by its position, so the head names it
alike wherever the parameter is bound.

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
  unless sameModule env decl inst do
    return false
  forallTelescope info.type fun _ body =>
      return body.isAppOfArity ``Millipede.Linear 1 && body.appArg!.isAppOf decl

/-- The type and size parameters of the inductive `decl` among its parameters `params`: those
that the type of a data field names, each with its position among the parameters and its kind,
`Type` for a type parameter and `Nat` for a size. Every other parameter is a type index. A field's
type that names a parameter of another kind is refused, because a field's Core type may vary only
with the types and sizes an instance gives it. -/
def layoutParamsOf (decl : Name) (params : Array Expr) : MetaM (List (Nat × Core.GenericParam)) :=
  do
  let tys ←
    if isStructure (← getEnv) decl then
      (getStructureFields (← getEnv) decl).toList.filterMapM fun f => do
          if ← isGhostField decl f then
            return none
          return some (← instantiateForall (← getConstInfo (decl ++ f)).type params).bindingBody!
    else
      (← getConstInfoInduct decl).ctors.flatMapM fun ctor => do
          let ty ← instantiateForall (← getConstInfoCtor ctor).type params
          forallTelescope ty fun fields _ => fields.toList.mapM inferType
  params.toList.zipIdx.filterMapM fun (p, k) => do
      unless tys.any (·.containsFVar p.fvarId!) do
        return none
      let name := toString (← p.fvarId!.getUserName)
      let ty ← whnfR (← inferType p)
      if ty.isType0 then
        return some (k, .type name)
      if ty.isConstOf ``Nat then
        return some (k, .size name)
      throwError "a field of `{decl}` has a type that names its parameter `{name}`, but a field's \
      type may vary only with the type's type and size parameters"

/-- The type and size parameters of the inductive `decl`, as `layoutParamsOf` finds them. -/
def layoutParams (decl : Name) : MetaM (List (Nat × Core.GenericParam)) :=
  withTypeParams decl fun params _ => layoutParamsOf decl params

/-- Run `k` on the parameters of the inductive `decl` and the type applied to them, with an
instance of `Data` in scope for each of its type parameters, which the `Data` instance of the
type takes. -/
def withDataParams {α : Type} (decl : Name) (k : Array Expr → Expr → MetaM α) : MetaM α :=
  withTypeParams decl fun params self => do
    let types :=
      (← layoutParamsOf decl params).filterMap fun
        | (i, .type _) => params[i]?
        | _ => none
    let rec go : List Expr → MetaM α
      | [] => k params self
      | t :: ts =>
        withLocalDecl `inst .instImplicit (mkApp (mkConst ``Millipede.Data) t) fun _ => go ts
    go types

/-- Refuse the user type `decl` unless the `Data` instance that instance search finds for it is
declared in the module that defines `decl`, so that its layout, which every statement about a
value of the type reads, is the one its module gave it, whatever instances other modules add. -/
def ownedData (decl : Name) : MetaM Unit := do
  -- a capability token has no layout: the elaborator erases it before Core
  if decl == ``Millipede.Cap then
    return
  withDataParams decl fun _ self => do
      let some inst ←
        synthInstance?
            (mkApp (mkConst ``Millipede.Data)
              self) | throwError "`{decl}` has no `Data` instance; its module derives one with `deriving Data`"
      let env ← getEnv
      unless inst.getAppFn.constName?.any (sameModule env decl) do
        throwError "the `Data` instance of `{decl}` found here,{indentExpr inst}\nis not the one of \
        the module that defines `{decl}`, which alone gives the type its layout"

/-- `ty`, the type of field `field` of `decl`, refused when it depends on another field. -/
def fieldFree (decl field : Name) (ty : Expr) : MetaM Expr := do
  if ty.hasLooseBVars then
    throwError "the field `{field}` of `{decl}` has a type that depends on another field"
  return ty

/-- The data fields of the structure `decl` applied to `args`, with their types, leaving out ghost
data. -/
def structFieldTypesAt (decl : Name) (args : Array Expr) : MetaM (List (Name × Expr)) := do
  let fields ←
    (getStructureFields (← getEnv) decl).toList.filterM fun f => return !(← isGhostField decl f)
  fields.mapM fun f => do
      let proj ← getConstInfo (decl ++ f)
      return (f, ← fieldFree decl f (← instantiateForall proj.type args).bindingBody!)

/-- The constructors of the inductive `decl` applied to `args`, each with its fields and their
types. -/
def ctorFieldTypesAt (decl : Name) (args : Array Expr) : MetaM (List (Name × List (Name × Expr))) :=
  do
  (← getConstInfoInduct decl).ctors.mapM fun ctor => do
      let ty ← instantiateForall (← getConstInfoCtor ctor).type args
      forallTelescope ty fun fields _ => do
          let tys ← fields.toList.mapM fun x => return (← x.fvarId!.getUserName, ← inferType x)
          -- a field's type that names an earlier field depends on it
          if tys.any (fun (_, t) => fields.any (t.containsFVar ·.fvarId!)) then
            throwError "a field of `{ctor}` has a type that depends on another field"
          return (ctor, tys)

/-- The data fields of the structure `decl` at its own parameters, with their types, which may
name the parameters. -/
def structFieldTypes (decl : Name) : MetaM (List (Name × Expr)) :=
  withTypeParams decl fun params _ => structFieldTypesAt decl params

/-- The constructors of the inductive `decl` at its own parameters, each with its fields and their
types, which may name the parameters. -/
def ctorFieldTypes (decl : Name) : MetaM (List (Name × List (Name × Expr))) :=
  withTypeParams decl fun params _ => ctorFieldTypesAt decl params

/-- The variables of the generic parameters in scope, by position: the local of each name of
`genericScopeExt`, or none where no local has the name. -/
def scopeVars : MetaM (Array (Option Expr)) := do
  let lctx ← getLCtx
  return (genericScopeExt.getState (← getEnv)).map fun n =>
      (lctx.findFromUserName? n).map (·.toExpr)

/-- `ty` with each variable of a generic parameter in scope replaced by the loose bound variable of
the parameter's position, as a head records its type. -/
def abstractScope (ty : Expr) : MetaM Expr := do
  let vars := (← scopeVars).zipIdx.filterMap fun (v?, k) => v?.map (·, Expr.bvar k)
  return ty.replaceFVars (vars.map (·.1)) (vars.map (·.2))

/-- The Lean type of a head, with each parameter of the generic function in scope its variable. -/
def TyHead.typeIn (head : TyHead) : MetaM Expr := do
  unless head.type.hasLooseBVars do
    return head.type
  let vars ←
    (← scopeVars).mapIdxM fun k v? =>
        match v? with
        | some v => pure v
        | none =>
          throwError "the type `{head.shown}` names the parameter {k}, which is not in scope"
  return head.type.instantiate vars

/-- The head of the user type `ty`, which is `decl` applied to `args`. Each index is reduced by
`reduce`, which refuses a value that depends on the body of a Millipede function, and the
arguments for its type and size parameters are left to the types of its fields. -/
def userHead (decl : Name) (ty : Expr) (args : Array Expr) (reduce : Expr → MetaM Expr) :
    MetaM TyHead := do
  let layout := (← layoutParams decl).map (·.1)
  let indices ←
    (args.toList.zipIdx.filter (!layout.contains ·.2)).mapM fun (a, _) => do
        let a ← instantiateMVars a
        if a.hasFVar || a.hasMVar then
          throwError "the index{indentExpr a}\nof `{decl}` must be known before the program runs; a \
        function generic over an index is not part of Millipede"
        reduce a
  ownedData decl
  let shown ←
    if args.isEmpty then
      pure (toString decl)
    else
      pure (toString (← ppExpr ty))
  let ty ← abstractScope (← instantiateMVars ty)
  return { decl, indices, type := ty, shown, linear := ← linearDecl decl }

/-- The payload of the constructor `ctor`, of several fields, as a structure headed by the
constructor. -/
def ctorPayload (ctor : Name) (fields : List (Name × MTy)) : MTy :=
  .struct { decl := ctor } fields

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
    | none =>
      fields.zipIdx.findSome? fun ((name, fty), k) =>
        if (isSubobjectField? env head.decl name).isSome then
          (fieldPath? env fty f).map ((k, name, fty) :: ·)
        else none
  | _ => none

end Millipede.Meta

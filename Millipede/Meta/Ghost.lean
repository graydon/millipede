module

public import Millipede.Meta.Ir
public import Millipede.Meta.Refine
public meta import Millipede.Meta.Ir
public meta import Millipede.Meta.Refine

/-!
# Ghost data in structures and refinement types

A field of a `deriving Data` structure whose type is a proposition is ghost data, which states an
invariant of the structure's data fields. A refinement type, an `abbrev` of a Lean `Subtype`, is
the same for a single value, its field `val`, with the proposition `property`. The elaborator
reads both as ordinary structures of their data fields, so Core and every stage after it never
see a proposition.

The proposition is an obligation wherever a value is built. Building a structure with ghost data
calls its checked constructor `T.mk?`, which `deriving Data` makes from `Op.ghost`, and building a
refinement calls `Op.refine`. Assigning a field that a proposition mentions builds the value again
through the same constructor, while assigning any other field keeps the proofs as they are. Where a
value is used, the proposition is a fact about its fields: `deriving Data` tags each ghost field
that mentions a data field for `grind`, so `grind` adds the invariant of every value whose fields a
goal mentions, as it does for `Subtype.property`.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Meta

/-- A field of a structure, as the ghost-data rules read it. -/
structure FieldKind where
  /-- the field's name -/
  name : Name
  /-- whether the field's type is a proposition, so that the field is ghost data -/
  ghost : Bool
  /-- the fields that the field's type mentions -/
  mentions : List Name

/-- The fields of the structure `decl` in order, or none when `decl` is not a structure. -/
def fieldKinds? (decl : Name) : MetaM (Option (List FieldKind)) := do
  let env ← getEnv
  unless isStructure env decl do
    return none
  let fields := (getStructureFields env decl).toList
  let ctor := getStructureCtor env decl
  forallTelescope ctor.type fun xs _ => do
      -- the type's parameters come first, and are indices, not fields
      let named := fields.zip (xs.toList.drop ctor.numParams)
      some <$>
          named.mapM fun (f, x) => do
            let ty ← inferType x
            let mentions :=
              named.filterMap fun (g, y) => if ty.containsFVar y.fvarId! then some g else none
            return { name := f, ghost := ← isProp ty, mentions }

/-- Whether the field `f` of the structure `decl` is ghost data. -/
def isGhostField (decl f : Name) : MetaM Bool := do
  let kinds := (← fieldKinds? decl).getD []
  return kinds.any fun k => k.name == f && k.ghost

/-- The type of the value of a refinement type: `α` when the constant `c` unfolds, by reducible
definitions such as an `abbrev`, to a `Subtype` of `α`. -/
def refinementBase? (c : Name) : MetaM (Option Expr) := do
  let some (.defnInfo info) := (← getEnv).find? c | return none
  unless info.levelParams.isEmpty do
    return none
  let ty ← whnfR (mkConst c)
  return if ty.isAppOfArity ``Subtype 2 then some ty.appFn!.appArg! else none

/-- Whether a value of the structure or refinement type `decl` has ghost data, and so is built
through a checked constructor. -/
def hasGhost (decl : Name) : MetaM Bool := do
  match ← fieldKinds? decl with
  | some kinds =>
    return kinds.any (·.ghost)
  | none =>
    return (← refinementBase? decl).isSome

/-- The normal form of building a value of the structure or refinement type `decl` from the terms
of its data fields, when it has ghost data: a call of its checked constructor, which is `none`
where the proposition fails. -/
def ghostBuild? (decl : Name) (args : Array Term) : MetaM (Option Term) := do
  unless ← hasGhost decl do
    return none
  if isStructure (← getEnv) decl then
    return some (← `(($(mkCIdent (decl ++ `mk?)) $args*)))
  let some a := args[0]? | return none
  return some (← `((Millipede.Op.refine $a : Option $(mkCIdent decl))))

/-- The normal form of the value `b` of type `ty` with its field `f` replaced by `v`, when a ghost
field mentions `f`: `b` built again from its data fields, so that the proposition is an obligation
again. Assigning a field that no proposition mentions keeps the proofs, as `{ b with f := v }`
does, and gives none here. -/
def ghostUpdate? (ty : MTy) (f : Name) (b v : Term) : MetaM (Option Term) := do
  let .struct head fields :=
    (match ty with
    | .ref _ t => t
    | t => t) | return none
  let decl := head.decl
  let mentioned ←
    match ← fieldKinds? decl with
    | some kinds =>
      pure (kinds.any fun k => k.ghost && k.mentions.contains f)
    | none =>
      pure (← hasGhost decl)
  unless mentioned do
    return none
  let args ← fields.toArray.mapM fun (g, _) => if g == f then pure v else `(($b).$(mkIdent g):ident)
  return (← ghostBuild? decl args).map fun t => ⟨t.raw⟩

/-- The commands that `deriving Data` runs for the ghost data of a structure, and the parts of the
checked constructor, which `deriving Data` checks the definition against. -/
structure GhostDecls where
  /-- the definition of the checked constructor `T.mk?` -/
  checkedMk : TSyntax `command
  /-- its parameters, the data fields -/
  mkBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- its type, `Option T` -/
  mkType : Term
  /-- its value, the tests of the propositions around the constructor -/
  mkBody : Term
  /-- the `grind` tag of each ghost field that mentions a data field, with the field's projection -/
  tags : Array (Name × TSyntax `command)

/-- The declarations that `deriving Data` makes for the ghost data of the structure `decl`, when it
has some: its checked constructor `decl.mk?`, which takes the data fields and tests each
proposition with `Op.ghost` in the order of the fields and is reducible, so that `vcgen` and the
proof of `f.denote_eq` read it as `Op.ghost`, and the `grind` tag of each ghost field that
mentions a data field, so that `grind` adds a value's invariant to a goal that mentions the value's
fields. -/
def ghostDecls? (decl : Name) : MetaM (Option GhostDecls) := do
  let some kinds ← fieldKinds? decl | return none
  unless kinds.any (·.ghost) do return none
  let env ← getEnv
  let ctor := getStructureCtor env decl
  -- the type's parameters, as implicit binders, then its data fields
  let (binders, self) ← forallBoundedTelescope ctor.type ctor.numParams fun params _ => do
    let implicit ← params.mapM fun p => do
      `(bracketedBinder| {$(mkIdent (← p.fvarId!.getUserName)) : $(← PrettyPrinter.delab (← inferType p))})
    let data ← kinds.filter (!·.ghost) |>.toArray.mapM fun k => do
      let proj ← getConstInfo (decl ++ k.name)
      let ty ← PrettyPrinter.delab (← instantiateForall proj.type params).bindingBody!
      `(bracketedBinder| ($(mkIdent k.name) : $ty))
    return (implicit ++ data, ← PrettyPrinter.delab (mkAppN (mkConst decl) params))
  -- the constructor's arguments: each data field, and a proof for each ghost field
  let proofs := (List.range kinds.length).toArray.map fun k => mkIdent (.mkSimple s!"__mp_h{k}")
  let args : Array Term := (kinds.toArray.zip proofs).map fun (k, h) =>
    if k.ghost then ⟨h.raw⟩ else ⟨(mkIdent k.name).raw⟩
  let built ← `(pure ($(mkCIdent ctor.name) $args*))
  -- each ghost field's proposition is inferred from the constructor's use of its proof
  let body ← (kinds.toArray.zip proofs).foldrM (init := built) fun (k, h) acc =>
    if k.ghost then `(Millipede.Op.ghost _ fun $h:ident => $acc) else pure acc
  let name := mkIdent (`_root_ ++ decl ++ `mk?)
  let mkType ← `(Option $self)
  let checkedMk ← `(open scoped Classical in @[expose, reducible] public noncomputable def
    $name:ident $binders* : $mkType := $body)
  let isData (g : Name) : Bool := kinds.any fun d => d.name == g && !d.ghost
  let tags ← kinds.filter (fun k => k.ghost && k.mentions.any isData) |>.toArray.mapM fun k =>
    return (decl ++ k.name, ← `(attribute [grind! .] $(mkCIdent (decl ++ k.name))))
  return some { checkedMk, mkBinders := binders, mkType, mkBody := body, tags }

end Millipede.Meta

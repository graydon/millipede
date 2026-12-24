module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command

/-!
# The `mp guard` command

`mp guard T …` declares how the places of the type `T` change, in one of four forms, each of
which `Millipede.Meta.Keeps` builds:

- `mp guard T ops [f, g] rel R` declares a structure that changes only through the functions `f`
  and `g`, defined before it in its module, along the relation `R`;
- `mp guard T step P` declares an enum whose places move by assignment along the transition
  relation `P`;
- `mp guard T once` declares an enum whose first constructor, which has no payload, is an empty
  cell that an assignment fills once;
- `mp guard T frozen [x, y]` declares a structure related field by field, its guarded fields by
  their relations and its frozen fields `x` and `y` by equality.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- The relation and the operations of a type that changes only through them. -/
syntax mpGuardOps := &" ops " "[" ident,* "]" &" rel " term

/-- The transition relation of an enum. -/
syntax mpGuardStep := &" step " ident

/-- The mark of an enum whose first constructor is an empty cell, filled once. -/
syntax mpGuardOnce := &" once"

/-- The frozen fields of a structure. -/
syntax mpGuardFrozen := &" frozen " "[" ident,* "]"

/-- `mp guard T …` declares how the places of `T` change. -/
syntax (name := mpGuard) "mp " "guard " ident
  (mpGuardOps <|> mpGuardStep <|> mpGuardOnce <|> mpGuardFrozen)? : command

@[command_elab mpGuard]
def elabMpGuard : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp guard"
    liftCoreM (refuseTacticBlocks stx "mp guard")
    let
      `(
mp guard $id:ident$[$clause]?) :=
      stx | throwUnsupportedSyntax
    let (c, ty) ← guardedTy id
    match clause with
    | some clause =>
      match clause with
      | `(mpGuardOps| ops [$ops,*] rel $rel) =>
        unless ty matches .struct .. do
          throwErrorAt id "a guard with operations covers a structure"
        guardOps c rel ops.getElems
      | `(mpGuardStep| step $step) =>
        unless ty matches .enum .. do
          throwErrorAt id "a transition relation covers an enum"
        guardTransitions c step
      | `(mpGuardOnce| once) =>
        let .enum _ ((first, none) :: _) := ty
          |
          throwErrorAt id "a write-once cell is an enum whose first constructor, its empty state, \
            has no payload"
        -- the relation is named relative to the current namespace, which its constructor's type
        -- refers to it by
        let fill := mkIdent (c.replacePrefix (← getCurrNamespace) .anonymous ++ `Fill)
        let (t, empty) := (mkCIdent c, mkCIdent first)
        elabGenerated
            (←
              `(
public inductive $fill:ident : $t → $t → Prop where
| fill (b : $t) : $fill $empty b))
        guardTransitions c fill
      | `(mpGuardFrozen| frozen [$fs,*]) =>
        guardFields c ty fs.getElems
      | _ =>
        throwUnsupportedSyntax
    | none =>
      guardFields c ty #[]

end Millipede.Meta

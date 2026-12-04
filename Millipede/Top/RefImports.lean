module

public import Millipede.Core.Program
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Whole views at calls of imports

A reference parameter of an export lends the whole of its type's bytes, so a call of an import of
another module must pass each parameter whose type is laid out as cells a view of all the cells.
`Exp.shortRefCall` finds a call with reference arguments of one of the named imports that passes a
shorter view, or a view whose length is not known when the module is compiled. An argument place
that is not a slice has no extent unless it is a variable of such a type, whose extent comes from
its own caller, so a whole view is a slice `a[0..n]` of an array of `n` elements by literal bounds.
-/

namespace Millipede

/-- Whether an argument place views the whole of its type: it is a slice `a[0..n]` of an array of
`n` elements, or it is not a slice and not a variable of a type laid out as cells. -/
def Place.viewsAll {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .range (n := n) _ (.lit lo) (.lit len) => lo.toNat == 0 && len.toNat == n
  | _, .range _ _ _ => false
  | _, .rangeS _ _ _ => false
  | t, .var _ => match t.data.shape with
    | .slots _ _ => false
    | _ => true
  | _, _ => true

/-- Whether every reference argument of `args` views the whole of its type (`Place.viewsAll`). -/
def RArgs.wholeViews {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.wholeViews
  | _, _, .shr p as | _, _, .mut p as => p.viewsAll && as.wholeViews

/-- The name of a function among `names` that the term calls with reference arguments of which one
does not view the whole of its type, outside the bodies of the functions it calls, if there is one.
This is data. -/
def Exp.shortRefCall (names : List String) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Option String
  | _, _, .let_ e₁ e₂ => e₁.shortRefCall names <|> e₂.shortRefCall names
  | _, _, .ite _ e₁ e₂ => e₁.shortRefCall names <|> e₂.shortRefCall names
  | _, _, .match_ _ eE eO => eE.shortRefCall names <|> eO.shortRefCall names
  | _, _, .extMut _ _ k => k.shortRefCall names
  | _, _, .put _ _ _ k => k.shortRefCall names
  | _, _, .take (dflt := _) _ _ k => k.shortRefCall names
  | _, _, .borrowShr _ body k => body.shortRefCall names <|> k.shortRefCall names
  | _, _, .borrowMut _ body k => body.shortRefCall names <|> k.shortRefCall names
  | _, _, .borrowMut2 _ body k => body.shortRefCall names <|> k.shortRefCall names
  | _, _, .assign _ _ k => k.shortRefCall names
  | _, _, .case _ _ eP eQ => eP.shortRefCall names <|> eQ.shortRefCall names
  | _, _, .callRefB name _ _ args k =>
    (if names.contains name && !args.wholeViews then some name else none) <|> k.shortRefCall names
  | _, _, .loop _ _ _ c body k => c.shortRefCall names <|> body.shortRefCall names <|> k.shortRefCall names
  | _, _, _ => none

/-- The name of a function among `names` that the program `p` or one of the functions `fns` calls
with a reference argument that does not view the whole of its type, if there is one. -/
def Program.shortRefCall (names : List String) (p : Program) (fns : List FnDef) : Option String :=
  p.init.shortRefCall names <|> p.step.shortRefCall names <|>
    fns.findSome? fun f => f.body.shortRefCall names

end Millipede

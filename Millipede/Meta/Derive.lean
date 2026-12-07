module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command

/-!
# `deriving Data`

`deriving Data` makes a Lean structure or enum usable in Millipede. It gives the type an instance
of `Data`, whose Core type lists the structure's fields in declaration order, or the enum's
constructors with their payloads, and whose encoding gives a structure's fields or an enum's tag
and payload. It also proves `T.layout_ty`, which says that the instance's Core type is the type
that `mp def` gives values of `T` in Core terms, so the compiler lays them out by the type the
encoding is made for. A field whose type is a proposition is ghost data, which the instance leaves
out, and a structure with ghost data also gets its checked constructor `T.mk?`, as
`Millipede/Meta/Ghost.lean` describes.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- The `Data` instance of a structure: its fields in order. -/
def structDataInstance (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  -- ghost data takes no space and has no value
  let fields ← liftTermElabM <| (getStructureFields env decl).filterM fun f =>
    return !(← isGhostField decl f)
  let x := mkIdent `x
  let (tys, vals) ← liftTermElabM do
    let tys ← fields.mapM fun f => do
      let proj ← getConstInfo (decl ++ f)
      let t ← PrettyPrinter.delab proj.type.bindingBody!
      `(Millipede.Data.ty $t)
    let vals ← fields.mapM fun f => `(Millipede.Data.toVal ($x).$(mkIdent f):ident)
    return (tys, vals)
  elabCommand (← `(public instance : Millipede.Data $(mkCIdent decl) where
    ty := Millipede.Core.Ty.struct (Millipede.Core.TyList.ofList [$tys,*]) false
    toVal $x:ident := Millipede.Core.Val.agg [$vals,*]))
  -- the encoding as a rewrite rule, which the proofs of `f.denote_eq` use
  elabCommand (← `(@[simp] public theorem $(mkIdent (decl ++ `toVal_eq)) ($x : $(mkCIdent decl)) :
      Millipede.Data.toVal $x = Millipede.Core.Val.agg [$vals,*] := (rfl)))

/-- The `Data` instance of an enum: its constructors' payloads in order, `Unit` for a constructor
without a field, and each value as its constructor's tag with its payload. -/
def enumDataInstance (decl : Name) (ctors : List Name) : CommandElabM Unit := do
  let (tys, pats, vals) ← liftTermElabM do
    let mut tys := #[]
    let mut pats := #[]
    let mut vals := #[]
    for (ctor, tag) in ctors.zipIdx do
      let info ← getConstInfoCtor ctor
      if info.numFields == 0 then
        tys := tys.push (← `(Millipede.Core.Ty.unit))
        pats := pats.push (← `($(mkCIdent ctor):ident))
        vals := vals.push (← `(Millipede.Core.Val.enum $(quote tag) Millipede.Core.Val.unit))
      else
        let t ← PrettyPrinter.delab info.type.bindingDomain!
        tys := tys.push (← `(Millipede.Data.ty $t))
        pats := pats.push (← `($(mkCIdent ctor):ident p))
        vals := vals.push (← `(Millipede.Core.Val.enum $(quote tag) (Millipede.Data.toVal p)))
    return (tys, pats, vals)
  elabCommand (← `(public instance : Millipede.Data $(mkCIdent decl) where
    ty := Millipede.Core.Ty.enum (Millipede.Core.TyList.ofList [$tys,*]) false
    toVal $[| $pats => $vals]*))
  -- the encoding of each constructor as a rewrite rule, which the proofs of `f.denote_eq` use
  for ((pat, val), tag) in (pats.zip vals).zipIdx do
    let hasField := pat.raw.getNumArgs > 0 && pat.raw.isOfKind ``Lean.Parser.Term.app
    let thm := mkIdent (decl ++ Name.appendIndexAfter `toVal_eq tag)
    if hasField then
      let info ← getConstInfoCtor ctors[tag]!
      let t ← liftTermElabM (PrettyPrinter.delab info.type.bindingDomain!)
      elabCommand (← `(@[simp] public theorem $thm (p : $t) :
          Millipede.Data.toVal ($pat) = $val := (rfl)))
    else
      elabCommand (← `(@[simp] public theorem $thm : Millipede.Data.toVal $pat = $val := (rfl)))

/-- The entries that the attribute `grind` has added in this file, the newest first. -/
def grindEntries (env : Environment) : List (ScopedEnvExtension.Entry Grind.Entry) :=
  (Grind.grindExt.ext.getState env).newEntries

/-- The number of declarations this file has added. -/
def localDeclCount (env : Environment) : Nat :=
  env.constants.foldStage2 (fun n _ _ => n + 1) 0

/-- Check that the `grind` tag of the ghost field `field`, which `deriving Data` has just
elaborated in the environment `after` from `before`, did no more than tag `field`: it added only
E-matching theorems of `field`, and no declaration. -/
def checkGhostTag (field : Name) (before after : Environment) : CommandElabM Unit := do
  let added := (grindEntries after).length - (grindEntries before).length
  let ok := (grindEntries after).length ≥ (grindEntries before).length &&
    localDeclCount after == localDeclCount before &&
    ((grindEntries after).take added).all fun
      | .global (.ematch thm) => thm.origin == .decl field
      | _ => false
  unless ok do
    throwError "the `grind` tag of `{field}` is not the one `deriving Data` generated (a macro \
      changed it), so the command is refused"

/-- Make the checked constructor of a structure with ghost data, `decl.mk?`, and tag its ghost
fields for `grind`. A ghost field whose proposition `grind` finds no pattern in is left untagged,
and the message of the failed tag is dropped. The constructor is checked to be exactly what the
term elaborator makes of the parts `deriving Data` built, in the scope of `Classical` that its
command opens, and each tag to tag only its field. -/
def ghostDeclarations (decl : Name) : CommandElabM Unit := do
  let some ghost ← liftTermElabM (ghostDecls? decl) | return
  refuseTaken [decl ++ `mk?] m!"the names of `{decl}`'s checked constructor"
  elabGenerated ghost.checkedMk [decl ++ `mk?]
  pushScope
  try
    activateScoped `Classical
    checkGenerated (decl ++ `mk?) ghost.mkBinders ghost.mkBody ghost.mkType
  finally popScope
  for (field, tag) in ghost.tags do
    let messages := (← get).messages
    let before ← getEnv
    elabCommand tag
    if errorCount (← get).messages > errorCount messages then
      modify fun s => { s with messages }
    checkGhostTag field before (← getEnv)

/-- Derive `Data` for each of `decls`, and prove that each instance's Core type is the type
`mp def` uses. -/
def mkDataInstances (decls : Array Name) : CommandElabM Bool := do
  -- the instance, its rewrite rules and a checked constructor are generated as commands, which a
  -- syntax extension could change, as it could the declarations of `mp def`
  refuseForeignSyntax (← getRef) "deriving Data"
  for decl in decls do
    let env ← getEnv
    if isStructure env decl then
      structDataInstance decl
      ghostDeclarations decl
    else if let some (.inductInfo ind) := env.find? decl then
      enumDataInstance decl ind.ctors
    else
      return false
    -- the instance's Core type is the elaborator's
    let mty ← liftTermElabM (mtyOfExpr (mkConst decl))
    liftTermElabM do
      let ty ← mkEq (← mkAppOptM ``Data.ty #[mkConst decl, none]) (toExpr mty.core)
      let value ← mkEqRefl (toExpr mty.core)
      let thm := decl ++ `layout_ty
      addDecl <| .thmDecl { name := thm, levelParams := [], type := ty, value }
      enableRealizationsForConst thm
  return true

initialize registerDerivingHandler ``Data mkDataInstances

end Millipede.Meta

module

public import Millipede.Meta.Normal
public meta import Millipede.Meta.Normal

/-!
# The `mp def` and `mp prove` commands

`mp def f (params) requires P ensures Q : T := body` checks the body, builds its Core term and its
normal form, and generates the following declarations, in which a word or byte of a contract reads
as the natural number it stands for:

- `f`, the normal form, a Lean function into `Option T` that is `none` when an obligation fails;
- `f.core`, the Core term, a `Core.Fn`;
- `f.Pre` and `f.Post`, the precondition and postcondition;
- `f.SafeGoal`, the statement that `f` meets every obligation when `f.Pre` holds, and
  `f.Contract`, the statement that its result meets `f.Post`;
- `f.spec`, the Hoare triple that implies both, tagged `@[spec]` so that `vcgen` uses it at calls.

`mp def` tries to prove `f.spec` with `vcgen` and `grind`. When it succeeds it also proves
`f.safe : f.SafeGoal` and `f.contract : f.Contract`, and when it fails it reports the goals left,
which `mp prove f by tac` proves.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The `requires` clause of a function, its precondition. -/
syntax mpRequires := " requires " term
/-- The `ensures` clause of a function, its postcondition; `result` names the result. -/
syntax mpEnsures := " ensures " term

/-- `mp def f (params) requires P ensures Q : T := body` defines a Millipede function. -/
syntax (name := mpDef) "mp " "def " ident (ppSpace bracketedBinder)* (mpRequires)? (mpEnsures)?
  " : " term " := " term : command

/-- `mp prove f by tac` proves the specification `f.spec` of a Millipede function. -/
syntax (name := mpProve) "mp " "prove " ident " by " tacticSeq : command

/-- The number of loops in a block, in the order `vcgen` meets them. -/
partial def loopCount (b : List St) : Nat :=
  b.foldl (fun n st => n + match st with
    | .ite _ t e => loopCount t + loopCount e
    | .loop _ _ _ _ _ _ body => 1 + loopCount body
    | _ => 0) 0

mutual
/-- The functions an expression calls. -/
partial def Ex.callees : Ex → List Name
  | .call fn _ _ args _ => fn :: args.flatMap Ex.callees
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b => a.callees ++ b.callees
  | .un _ _ _ a | .minLit a _ _ => a.callees
  | .read p => p.callees
  | .mk _ args => args.flatMap Ex.callees
  | .ite c a b _ => c.callees ++ a.callees ++ b.callees
  | _ => []

/-- The functions the indices of a place call. -/
partial def Pl.callees : Pl → List Name
  | .var .. => []
  | .field base .. => base.callees
  | .index base i _ => base.callees ++ i.callees
end

/-- The functions a block calls. -/
partial def blockCallees (b : List St) : List Name :=
  b.flatMap fun
    | .letDecl _ _ _ _ e | .expr e | .ret e => e.callees
    | .assign p e => p.callees ++ e.callees
    | .ite c t e => c.callees ++ blockCallees t ++ blockCallees e
    | .loop _ _ _ lo hi _ body => lo.callees ++ hi.callees ++ blockCallees body
    | _ => []

/-- The tactic that `mp def` tries on a specification: `decide` for a function without
parameters, else `vcgen` with the invariant `True` for each of the `loops` loops, then `grind`
with the contracts of the function and of its `callees`. -/
def autoTactic (info : FnInfo) (loops : Nat) (callees : List Name) :
    TermElabM (TSyntax `tactic) := do
  let f := mkCIdent info.name
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  let contracts := (callees.eraseDups.flatMap fun c => [mkCIdent (c ++ `Pre), mkCIdent (c ++ `Post)]).toArray
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.grindParam) ← (#[pre, post] ++ contracts ++
      #[mkCIdent ``Millipede.Range.bounds_of_split, mkCIdent ``Millipede.sizeMax]).mapM fun i =>
    `(Lean.Parser.Tactic.grindParam| $i:ident)
  let invs ← (List.replicate loops ()).toArray.mapM fun _ =>
    `(Lean.Parser.Tactic.invariantDotAlt| · fun _ _ _ => True)
  let vc ← if loops == 0 then
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident])
    else
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident] invariants $invs*)
  `(tactic| (intros; first
      | (simp only [$f:ident, $pre:ident, $post:ident]; decide)
      | ($vc <;> grind [$lemmas,*])))

/-- The parameters of a function as binders of the normal form. -/
def paramBinders (params : List (Name × MTy)) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  params.toArray.mapM fun (x, ty) => do `(bracketedBinder| ($(mkIdent x) : $(← ty.lean)))

/-- The term that a contract reads a value of type `ty` as: a word or a byte as its natural number,
and anything else as itself. -/
def contractView (ty : MTy) (v : Expr) : Expr :=
  match ty with
  | .scalar .u64 => mkApp (mkConst ``UInt64.toNat) v
  | .scalar .u8 => mkApp (mkConst ``UInt8.toNat) v
  | _ => v

/-- The Lean type that a contract reads a value of type `ty` as. -/
def contractViewTy (ty : MTy) : TermElabM Expr := do
  match ty with
  | .scalar .u64 | .scalar .u8 => pure (mkConst ``Nat)
  | _ => elabType (← ty.lean)

/-- Elaborate a contract over the values `vars` as a function of them into `Prop`. Inside the
contract each word or byte reads as its natural number. -/
def elabContract (vars : List (Name × MTy)) (prop? : Option Term) : TermElabM Expr := do
  let tys ← vars.mapM fun (_, ty) => do elabType (← ty.lean)
  let decls := (vars.zip tys).toArray.map fun ((x, _), t) => (x, fun _ => pure t)
  withLocalDeclsD decls fun real => do
    let viewTys ← vars.mapM fun (_, ty) => contractViewTy ty
    let viewDecls := (vars.zip viewTys).toArray.map fun ((x, _), t) => (x, fun _ => pure t)
    withLocalDeclsD viewDecls fun views => do
      let body ← match prop? with
        | some p => do
          let e ← elabTermEnsuringType p (some (mkSort .zero))
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        | none => pure (mkConst ``True)
      let viewVals := (vars.zip real.toList).toArray.map fun ((_, ty), v) => contractView ty v
      let body := body.replaceFVars views viewVals
      mkLambdaFVars real body

/-- Add a definition made by `mp def`, with its realizations enabled. -/
def addMpDef (name : Name) (type value : Expr) : TermElabM Unit := do
  addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  enableRealizationsForConst name

/-- The statement `f.spec` of a function: for all arguments, the normal form meets the
postcondition when the precondition holds. -/
def specStatement (info : FnInfo) : TermElabM Term := do
  let binders ← paramBinders info.params
  let xs := info.params.toArray.map fun (x, _) => mkIdent x
  let f := mkCIdent info.name
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  if binders.isEmpty then
    `(Std.WP.Triple $f ($pre) (fun r => $post r) Lean.Order.bot)
  else
    `(∀ $binders*, Std.WP.Triple ($f $xs*) ($pre $xs*) (fun r => $post $xs* r)
        Lean.Order.bot)

/-- Run `x` with the scoped instances of `Std.WP` active, which make `Prop` the assertion lattice
of triples, as `open Std.WP` would. -/
def withStdWP {α : Type} (x : CommandElabM α) : CommandElabM α := do
  pushScope
  activateScoped `Std.WP
  try x finally popScope

/-- Prove `f.spec` with `tac`, and from it `f.safe` and `f.contract`. On failure, return the goals
that are left as a message and add nothing. -/
def proveSpec (info : FnInfo) (tac : TSyntax `tactic) : CommandElabM (Option MessageData) := do
  let specName := info.name ++ `spec
  let result ← withStdWP <| liftTermElabM do
    let ty ← elabType (← specStatement info)
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let goal ← mkFreshExprMVar ty
    let before ← Core.getMessageLog
    Core.resetMessageLog
    let remaining ← try
        Tactic.run goal.mvarId! (Tactic.evalTactic tac)
      catch ex =>
        Core.setMessageLog before
        return some m!"the specification `{specName}` is not proved: {ex.toMessageData}"
    let logged ← Core.getMessageLog
    Core.setMessageLog before
    if logged.hasErrors then
      let errs := logged.toList.filter (·.severity == .error) |>.map (·.data)
      return some m!"the specification `{specName}` is not proved:\n{MessageData.joinSep errs "\n"}"
    unless remaining.isEmpty do
      let goals ← remaining.mapM fun g => do pure m!"{g}"
      return some m!"the specification `{specName}` is not proved; goals left:\n{MessageData.joinSep goals "\n\n"}"
    let value ← instantiateMVars goal
    if value.hasSyntheticSorry || value.hasMVar then
      return some m!"the specification `{specName}` is not proved"
    addDecl <| .thmDecl { name := specName, levelParams := [], type := ty, value }
    enableRealizationsForConst specName
    return none
  if result.isSome then return result
  -- the triple gives both the safety goal and the contract
  let spec := mkCIdent specName
  let safe := mkIdent (info.name ++ `safe)
  let contract := mkIdent (info.name ++ `contract)
  let safeGoal := mkCIdent (info.name ++ `SafeGoal)
  let contractGoal := mkCIdent (info.name ++ `Contract)
  elabCommand (← `(attribute [spec] $spec))
  let xs := info.params.toArray.map fun (x, _) => mkIdent x
  elabCommand (← `(public theorem $safe : $safeGoal := by
      intro $xs* hpre
      obtain ⟨_, hr, _⟩ := Millipede.Triple.option_some ($spec $xs*) hpre
      simp [hr]))
  elabCommand (← `(public theorem $contract : $contractGoal := by
      intro $xs* hpre r hr
      obtain ⟨_, hr', hpost⟩ := Millipede.Triple.option_some ($spec $xs*) hpre
      rw [hr] at hr'
      cases hr'
      exact hpost))
  modifyEnv fun env => fnExt.addEntry env { info with proved := true }
  return none

/-- The statements of a body: the elements of a `do` block, or a term read as a block of
term-level `let`s ending in an expression. -/
partial def bodyElems (body : Term) : TermElabM (List Syntax) := do
  match body with
  | `(do $seq) => return (doElems seq).toList
  | `(let $x:ident : $t := $e; $b) => return (← `(doElem| let $x:ident : $t := $e)) :: (← bodyElems b)
  | `(let $x:ident := $e; $b) => return (← `(doElem| let $x:ident := $e)) :: (← bodyElems b)
  | _ => return [← `(doElem| $body:term)]

/-- The parameters of an `mp def` from its binders, which are explicit and have types. -/
def readParams (binders : Array Syntax) : CheckM (List (Name × MTy)) := do
  let mut out := #[]
  for b in binders do
    unless b.isOfKind ``Lean.Parser.Term.explicitBinder do
      throwErrorAt b "a parameter is written `(x : T)`"
    unless b[2].getNumArgs == 2 do throwErrorAt b "a parameter needs a type"
    let ty ← checkType ⟨b[2][1]⟩
    for x in b[1].getArgs do
      out := out.push (x.getId, ty)
  return out.toList

@[command_elab mpDef] def elabMpDef : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let name := (← getCurrNamespace) ++ id.getId
  let binders := stx[3].getArgs
  let requires? : Option Term := stx[4].getOptional?.map fun r => ⟨r[1]⟩
  let ensures? : Option Term := stx[5].getOptional?.map fun e => ⟨e[1]⟩
  let resultStx : Term := ⟨stx[7]⟩
  let bodyStx : Term := ⟨stx[9]⟩
  -- check the body and build the Core term
  let (info, body) ← liftTermElabM do
    let go : CheckM (FnInfo × List St) := do
      let params ← readParams binders
      let result ← checkType resultStx
      let mut ctx : CheckCtx := { vars := [], result, inLoop := false }
      let mut ids := #[]
      for (x, ty) in params do
        let (v, ctx') ← bindVar ctx x ty (ty matches .ref true _)
        ctx := ctx'
        ids := ids.push v.id
      let body ← checkBlock ctx (← bodyElems bodyStx) result
      let sig : Sig := { params := params.map (·.2.core), result := result.core }
      let fn : Fn := { name := toString name, sig, body := coreOfBody ids.toList body }
      let info : FnInfo :=
        { name, sym := toString name, params, result, sig, proved := false, core := fn }
      return (info, body)
    go.run' 0
  -- the normal form
  let nfBinders ← liftTermElabM (paramBinders info.params)
  let nfResult ← liftTermElabM info.result.lean
  let nfBody ← liftTermElabM do mkDoSeq (← nfBlock body info.result)
  elabCommand (← `(public def $(mkIdent name):ident $nfBinders* : Option $nfResult := do $nfBody))
  -- the Core term, the contract and the safety goal
  liftTermElabM do
    addMpDef (name ++ `core) (mkConst ``Core.Fn) (toExpr info.core)
    let pre ← elabContract info.params requires?
    addMpDef (name ++ `Pre) (← inferType pre) pre
    let post ← elabContract (info.params ++ [(`result, info.result)]) ensures?
    addMpDef (name ++ `Post) (← inferType post) post
  let xs := info.params.toArray.map fun (x, _) => mkIdent x
  let f := mkCIdent name
  let pre := mkCIdent (name ++ `Pre)
  let post := mkCIdent (name ++ `Post)
  let safeGoal := mkIdent (name ++ `SafeGoal)
  let contractGoal := mkIdent (name ++ `Contract)
  if xs.isEmpty then
    elabCommand (← `(public def $safeGoal : Prop := $pre → ($f).isSome = true))
    elabCommand (← `(public def $contractGoal : Prop := $pre → ∀ r, $f = some r → $post r))
  else
    elabCommand (← `(public def $safeGoal : Prop := ∀ $nfBinders*, $pre $xs* → ($f $xs*).isSome = true))
    elabCommand (← `(public def $contractGoal : Prop :=
      ∀ $nfBinders*, $pre $xs* → ∀ r, $f $xs* = some r → $post $xs* r))
  modifyEnv fun env => fnExt.addEntry env info
  -- try to prove the specification
  if let some msg ← proveSpec info (← liftTermElabM (autoTactic info (loopCount body) (blockCallees body))) then
    logInfoAt id m!"{msg}\nProve it with `mp prove {id.getId} by …`."

@[command_elab mpProve] def elabMpProve : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  let some info := findFn? (← getEnv) name
    | throwErrorAt id "`{name}` is not a Millipede function"
  if info.proved then throwErrorAt id "the specification of `{name}` is already proved"
  let tac ← `(tactic| ($(⟨stx[4]⟩):tacticSeq))
  if let some msg ← proveSpec info tac then
    throwErrorAt id msg

end Millipede.Meta

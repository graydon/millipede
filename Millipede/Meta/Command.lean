module

public import Millipede.Meta.Normal
public import Millipede.Meta.Data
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

/-- Run a tactic on a statement and add the theorem `name` when it proves it. On failure, return
the errors or the goals left as a message and add nothing. -/
def tryProve (name : Name) (stmt : Term) (tac : TSyntax `tactic) :
    CommandElabM (Option MessageData) := withStdWP <| liftTermElabM do
  let ty ← elabType stmt
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let goal ← mkFreshExprMVar ty
  let before ← Core.getMessageLog
  Core.resetMessageLog
  let remaining ← try
      Tactic.run goal.mvarId! (Tactic.evalTactic tac)
    catch ex =>
      Core.setMessageLog before
      return some m!"`{name}` is not proved: {ex.toMessageData}"
  let logged ← Core.getMessageLog
  Core.setMessageLog before
  if logged.hasErrors then
    let errs := logged.toList.filter (·.severity == .error) |>.map (·.data)
    return some m!"`{name}` is not proved:\n{MessageData.joinSep errs "\n"}"
  unless remaining.isEmpty do
    let goals := remaining.map fun g => m!"{g}"
    return some m!"`{name}` is not proved; goals left:\n{MessageData.joinSep goals "\n\n"}"
  let value ← instantiateMVars goal
  if value.hasSyntheticSorry || value.hasMVar then
    return some m!"`{name}` is not proved"
  addDecl <| .thmDecl { name, levelParams := [], type := ty, value }
  enableRealizationsForConst name
  return none

/-- The names of the parameters of a function as identifiers. -/
def FnInfo.paramIdents (info : FnInfo) : Array Ident :=
  info.params.toArray.map fun (x, _) => mkIdent x

/-- Whether the theorem `name` exists. -/
def hasTheorem (name : Name) : CommandElabM Bool := return (← getEnv).contains name

/-- The tactic that proves `f.safe` or `f.contract` from the specification of the normal form
and `f.denote_eq`, for a function that calls no other function. The precondition gives the
arguments as encodings of Lean values, the specification gives the normal form's result, and
`f.denote_eq` says that the Core meaning gives the same. -/
def bridgeTactic (info : FnInfo) (contract : Bool) : CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let spec := mkCIdent (info.name ++ `spec)
  let denote := mkCIdent (info.name ++ `denote_eq)
  -- peel the arguments off the precondition, one existential at a time
  let mut tacs : Array (TSyntax `tactic) := #[]
  let goal := mkCIdent (info.name ++ if contract then `Contract else `SafeGoal)
  tacs := tacs.push (← `(tactic| unfold $goal:ident))
  tacs := tacs.push (← if contract then `(tactic| intro width setting res hres)
    else `(tactic| intro width setting))
  tacs := tacs.push (← `(tactic| have hreq := setting.«requires»))
  for x in xs do
    tacs := tacs.push (← `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq))
  tacs := tacs.push (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))
  tacs := tacs.push (← `(tactic|
    obtain ⟨r, hr, hpost⟩ := Millipede.Triple.option_some ($spec $xs*) hpre))
  tacs := tacs.push (← `(tactic|
    have hm := $denote width setting.env setting.oracle $xs* r setting.world hr))
  if contract then
    tacs := tacs.push (← `(tactic|
      simp only [Millipede.Core.Fn.Setting.ctx, hargs, hm, Option.some.injEq] at hres))
    let witnesses ← (xs.map (fun x => (⟨x.raw⟩ : Term)) ++ #[← `(hargs)]).foldrM
      (fun w acc => `(⟨$w, $acc⟩)) (← `(⟨r, hres.symm, hpost⟩))
    tacs := tacs.push (← `(tactic| exact $witnesses))
  else
    tacs := tacs.push (← `(tactic| simp [Millipede.Core.Fn.Setting.ctx, hargs, hm]))
  `(tactic| ($tacs;*))

/-- Whether a Core term contains a loop. -/
partial def expHasLoop : Exp → Bool
  | .loop .. => true
  | .letIn _ bound body => expHasLoop bound || expHasLoop body
  | .assign _ rhs => expHasLoop rhs
  | .seq a b | .ite _ a b => expHasLoop a || expHasLoop b
  | .switch _ _ _ dflt => expHasLoop dflt
  | _ => false

/-- The simp set that evaluates a Core term symbolically. -/
def evalSimpLemmas : List Name :=
  [``Core.Fn.meaning, ``Core.entryCells, ``Core.Exp.eval, ``Core.Atom.evalScalar,
    ``Core.Atom.eval, ``Core.BinOp.apply, ``Core.UnOp.apply, ``Core.Scalar.size,
    ``Core.Scalar.result, ``Core.Scalar.hasWrap, ``Core.Scalar.hasArith, ``Core.Scalar.hasBits,
    ``Core.Signal.result, ``Core.finalValues, ``Data.callResult, ``Data.toVal,
    ``Core.Outcome.value, ``Core.State.tick, ``Core.Ty.isByRef, ``Core.Ctx.call,
    ``Core.State.passArgs, ``Core.State.passArg, ``Core.State.writeBack, ``Core.Outcome.pop,
    ``Core.State.pop, ``Core.State.push]

/-- The tactic that tries to prove `f.DenoteEq` by evaluating the Core term symbolically next to
the normal form. It succeeds on functions without loops. -/
def denoteTactic (info : FnInfo) (callees : List Name) : CommandElabM (TSyntax `tactic) := do
  let simpLemmas (names : Array Name) : CommandElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
    names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let unfold ← simpLemmas (#[info.name ++ `DenoteEq, info.name ++ `Agrees] ++
    (callees.map (· ++ `Agrees)).toArray)
  let lemmas ← simpLemmas (#[info.name, info.name ++ `core] ++ evalSimpLemmas.toArray)
  `(tactic| (
    simp only [$unfold,*]
    intros
    simp_all [$lemmas,*]
    all_goals grind))

/-- Prove what `mp def` can of a function once its normal-form specification `f.spec` is proved
or given up on: `f.denote_eq`, then `f.safe` by the interval analysis or from `f.spec` and
`f.denote_eq`, then `f.contract` from them. Returns the messages of what is left. -/
def proveCore (info : FnInfo) (callees : List Name) : CommandElabM (List MessageData) := do
  let mut left := []
  let denoteName := info.name ++ `denote_eq
  if expHasLoop info.core.body then
    left := left ++ [m!"`{denoteName}` is not proved, because the symbolic evaluation that proves \
      it does not cover loops"]
  else if !(← hasTheorem denoteName) then
    if let some msg ← tryProve denoteName (mkCIdent (info.name ++ `DenoteEq))
        (← denoteTactic info callees) then
      left := left ++ [msg]
  let specProved ← hasTheorem (info.name ++ `spec)
  let bridge := specProved && callees.isEmpty && (← hasTheorem denoteName)
  let safeName := info.name ++ `safe
  if !(← hasTheorem safeName) then
    let core := mkCIdent (info.name ++ `core)
    let checked ← `((by decide : Millipede.Core.Fn.check $core = true))
    let safeGoal := mkCIdent (info.name ++ `SafeGoal)
    let exactCheck ← `(tactic| exact Millipede.Core.Fn.safe_of_check rfl $checked)
    let interval ← `(tactic| (unfold $safeGoal:ident; intro width; $exactCheck:tactic))
    let viaSpec ← bridgeTactic info false
    let tac ← if bridge then `(tactic| first | $interval:tactic | $viaSpec:tactic) else pure interval
    if let some msg ← tryProve safeName (mkCIdent (info.name ++ `SafeGoal)) tac then
      left := left ++ [msg]
  let contractName := info.name ++ `contract
  if !(← hasTheorem contractName) && !info.hasEnsures then
    let contractGoal := mkCIdent (info.name ++ `Contract)
    if let some msg ← tryProve contractName contractGoal
        (← `(tactic| (unfold $contractGoal:ident; intro _ _ _ _; trivial))) then
      left := left ++ [msg]
  if !(← hasTheorem contractName) && bridge then
    if let some msg ← tryProve contractName (mkCIdent (info.name ++ `Contract))
        (← bridgeTactic info true) then
      left := left ++ [msg]
  else if !(← hasTheorem contractName) then
    let reason :=
      if !callees.isEmpty then m!"it follows from `{info.name}.spec` and `{denoteName}` only for \
        a function that calls no other function"
      else if !specProved then m!"`{info.name}.spec` is not proved"
      else m!"`{denoteName}` is not proved"
    left := left ++ [m!"`{contractName}` is not proved, because {reason}"]
  let proved := (← hasTheorem safeName) && (← hasTheorem contractName)
  modifyEnv fun env => fnExt.addEntry env { info with proved }
  return left

/-- Prove the specification `f.spec` of the normal form with `tac` and tag it `@[spec]`. -/
def proveSpec (info : FnInfo) (tac : TSyntax `tactic) : CommandElabM (Option MessageData) := do
  let specName := info.name ++ `spec
  if let some msg ← tryProve specName (← liftTermElabM (specStatement info)) tac then
    return some msg
  elabCommand (← `(attribute [spec] $(mkCIdent specName)))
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
      let callees := (blockCallees body).eraseDups
      let info : FnInfo :=
        { name, sym := toString name, params, result, sig, proved := false, core := fn, callees,
          hasEnsures := ensures?.isSome }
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
  -- the contract and safety goal in the shapes of `Core.Contract`
  let coreSpec := mkIdent (name ++ `coreSpec)
  let valTerms ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
  let argsEq ← `(args = [$valTerms,*])
  let reqBody ← info.params.foldrM (init := ← `($argsEq ∧ $pre $xs*))
    fun (x, ty) acc => do `(∃ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let ensBody ← info.params.foldrM
      (init := ← `($argsEq ∧ ∃ res : $nfResult, r = Millipede.Data.callResult res world ∧ $post $xs* res))
    fun (x, ty) acc => do `(∃ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let ensuresFn ← if ensures?.isSome then `(fun _ args world r => $ensBody) else `(fun _ _ _ _ => True)
  elabCommand (← `(public noncomputable def $coreSpec : Millipede.Core.Spec :=
    { sig := $(mkCIdent (name ++ `core)).sig
      contract := { «requires» := fun _ args => $reqBody, «ensures» := $ensuresFn } }))
  let calleeNames := (blockCallees body).eraseDups
  let specsBody ← calleeNames.foldrM (init := ← `(none)) fun c acc => do
    let sym := (findFn? (← getEnv) c).map (·.sym) |>.getD (toString c)
    `(if sym = $(quote sym) then some $(mkCIdent (c ++ `coreSpec)) else $acc)
  let specs := mkIdent (name ++ `specs)
  elabCommand (← `(public noncomputable def $specs : Millipede.Core.Specs := fun sym => $specsBody))
  let core := mkCIdent (name ++ `core)
  elabCommand (← `(public def $(mkIdent (name ++ `SafeGoal)) : Prop :=
    ∀ width, Millipede.Core.Fn.Safe $core width $specs $coreSpec))
  elabCommand (← `(public def $(mkIdent (name ++ `Contract)) : Prop :=
    ∀ width, Millipede.Core.Fn.Satisfies $core width $specs $coreSpec))
  -- the agreement of the Core meaning with the normal form
  let agrees := mkIdent (name ++ `Agrees)
  elabCommand (← `(public def $agrees (m : Millipede.Core.FnMeaning) : Prop :=
      ∀ $nfBinders*, ∀ (r : $nfResult) (world : Millipede.World), $f $xs* = some r →
        m [$valTerms,*] world = some (Millipede.Data.callResult r world)))
  let callees := (blockCallees body).eraseDups
  let hyps ← callees.toArray.mapM fun c => do
    let sym := (findFn? (← getEnv) c).map (·.sym) |>.getD (toString c)
    `($(mkCIdent (c ++ `Agrees)) (env $(quote sym)))
  let denote := mkIdent (name ++ `DenoteEq)
  let concl ← `($(mkCIdent (name ++ `Agrees))
      (Millipede.Core.Fn.meaning ⟨width, env, oracle⟩ $(mkCIdent (name ++ `core))))
  let stmt ← hyps.foldrM (fun h acc => `($h → $acc)) concl
  elabCommand (← `(public def $denote : Prop :=
      ∀ (width : Millipede.Core.Width) (env : Millipede.Core.Env) (oracle : Millipede.Oracle),
        $stmt))
  modifyEnv fun env => fnExt.addEntry env info
  -- try to prove the specification of the normal form, then the Core statements
  let specMsg ← proveSpec info (← liftTermElabM (autoTactic info (loopCount body) calleeNames))
  let coreMsgs ← proveCore info calleeNames
  let msgs := specMsg.toList ++ coreMsgs
  let hint := if specMsg.isSome then
      [m!"Prove the specification with `mp prove {id.getId} by …`."] else []
  unless msgs.isEmpty do
    logInfoAt id m!"{MessageData.joinSep (msgs ++ hint) "\n\n"}"

@[command_elab mpProve] def elabMpProve : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  let some info := findFn? (← getEnv) name
    | throwErrorAt id "`{name}` is not a Millipede function"
  if ← hasTheorem (name ++ `spec) then
    throwErrorAt id "the specification of `{name}` is already proved"
  let tac ← `(tactic| ($(⟨stx[4]⟩):tacticSeq))
  if let some msg ← proveSpec info tac then
    throwErrorAt id msg
  let msgs ← proveCore info info.callees
  unless msgs.isEmpty do
    logInfoAt id m!"{MessageData.joinSep msgs "\n\n"}"

end Millipede.Meta

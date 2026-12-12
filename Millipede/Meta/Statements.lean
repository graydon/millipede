module

public import Millipede.Core.SemProofs
public import Millipede.Meta.Data
public meta import Millipede.Meta.Data
public import Millipede.Meta.Linear
public meta import Millipede.Meta.Linear
public import Millipede.Meta.Foreign
public meta import Millipede.Meta.Foreign
public import Millipede.Meta.Translate
public meta import Millipede.Meta.Translate

/-!
# The statements and definitions that `mp def` generates

`mp def` generates, for a function `f`, its normal form, its precondition and postcondition, and
the statements of its obligations and contract, `f.coreSpec`, `f.specs`, `f.SafeGoal`,
`f.Contract`, `f.Agrees`, `f.DenoteEq` and `f.CostLe`. This file builds those declarations and the
statements of the theorems `f.spec` and `f.pre_of_isSome`, and adds each definition as `mp def`
publishes it, with its value or by its type alone.

The public part of a module lists the axioms each declaration depends on, so every normal form and
theorem depends on the same three, `standardAxioms`. Lean exports every lemma it makes on demand,
such as the equations of a definition, whatever its name, so `addEqnLemmas` adds the equation
lemmas of each definition whose body is private itself, as private theorems.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The number of errors in a message log. -/
def errorCount (log : MessageLog) : Nat :=
  (log.reportedPlusUnreported.toList.filter (·.severity matches .error)).length

/-- Elaborate a command that `mp` generates, and fail when it logs an error or leaves a constant of
`defines` undeclared. `elabCommand` logs a failure instead of throwing it, so without this check
`mp` would go on to record a function whose generated declarations are missing or hold `sorry`. -/
def elabGenerated (cmd : Syntax) (defines : List Name := []) : CommandElabM Unit := do
  let before := errorCount (← get).messages
  elabCommand cmd
  if errorCount (← get).messages > before then
    throwError "`mp` could not make a declaration it generates, so the command is refused"
  for n in defines do
    unless (← getEnv).contains n do
      throwError "`mp` could not declare `{n}`, so the command is refused"

/-- Check that the definition `name`, which `mp` has just declared by elaborating a command, has
exactly the value that the term elaborator makes of `value` under `binders`, and the type `type?`
under them when it is given, or else that value's type. A command macro can rewrite the
declaration `elabGenerated` elaborates before it is elaborated, but not this term, which is
elaborated directly; so a statement that `mp` records or trusts as its own (`g.Agrees`,
`g.coreSpec`, `g.specs`, `g.SafeGoal`, `g.Contract`, `g.DenoteEq`, `g.CostLe`, a program's
statements) is the one `mp` built. A term macro would change both alike, which is why
`requireModule` refuses every `mp` command while one that `mp` does not admit is in force. -/
def checkGenerated (name : Name) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (value : Term) (type? : Option Term := none) : CommandElabM Unit := liftTermElabM do
  let (expected, type?) ← Term.elabBinders binders fun xs => do
    let ty? ← type?.mapM fun t => Term.elabType t
    let v ← Term.elabTermAndSynthesize value ty?
    let ty? ← ty?.mapM fun ty => do mkForallFVars xs (← instantiateMVars ty)
    return (← mkLambdaFVars xs (← instantiateMVars v), ty?)
  let expected ← instantiateMVars expected
  let type ← match type? with
    | some ty => pure ty
    | none => inferType expected
  let some (.defnInfo info) := ((← getEnv).setExporting false).find? name
    | throwError "`mp` could not find the definition `{name}` it generated, so the command is \
        refused"
  unless info.levelParams.isEmpty && info.value == expected && info.type == type do
    throwError "`{name}` is not the definition `mp` generated (a macro changed it), so the \
      command is refused"

/-- The axioms `propext`, `Classical.choice` and `Quot.sound`. The public part of a module lists the
axioms that each of its declarations depends on, computed from the private bodies too, so `mp def`
makes every normal form and every theorem it proves depend on these three, whatever the body or
the tactic, and an edit of a body leaves the list as it was. No body or proof here uses any other
axiom. -/
def standardAxioms : List Expr :=
  [Lean.mkConst ``propext, Lean.mkConst ``Classical.choice [.one], Lean.mkConst ``Quot.sound [.one]]

/-- `e` with the standard axioms bound in unused `let`s in front of it. -/
def withStandardAxioms (e : Expr) : MetaM Expr :=
  standardAxioms.foldrM (init := e) fun ax body => do
    return mkLet `_axiom (← inferType ax) ax body (nondep := true)

/-- `e` without the `let`s of the standard axioms in front of it. -/
def dropAxiomLets : Expr → Expr
  | e@(.letE _ _ v body _) =>
    if standardAxioms.contains v && !body.hasLooseBVars then dropAxiomLets body else e
  | e => e

/-- Add the equation lemmas `name.eq_1` and `name.eq_def` of the definition `name`, whose body is
private, as private theorems which say that `name` applied to its parameters equals its body.
`simp`, `rw`, `unfold` and `vcgen` find them under these names and use them. Without them, Lean
would make the same lemmas when a proof first unfolds `name`, and it exports a lemma made that
way into the public part of the module with the body in its statement, so an edit of the body
would rebuild every importer. -/
def addEqnLemmas (name : Name) : MetaM Unit := withoutExporting do
  let some (.defnInfo info) := (← getEnv).find? name
    | throwError "`{name}` is not a definition"
  let type ← lambdaTelescope info.value fun xs body => do
    mkForallFVars xs (← mkEq (mkAppN (mkConst name) xs) (dropAxiomLets body))
  let value ← lambdaTelescope info.value fun xs _ => do
    mkLambdaFVars xs (← mkEqRefl (mkAppN (mkConst name) xs))
  for suffix in ["eq_1", "eq_def"] do
    let thm := mkEqLikeNameFor (← getEnv) name suffix
    addDecl <| .thmDecl { name := thm, levelParams := [], type, value }
    inferDefEqAttr thm

/-- Run `x`, which generates the declarations of the function `name`, in a quotation context
named after `name` and `part` only. The hygienic names in what `x` generates are then the same
whatever the text of the command, so an edit of a body leaves the public statements as they
were. -/
def withNamedQuotContext (name : Name) (part : String) (x : CommandElabM Unit) :
    CommandElabM Unit :=
  withInitQuotContext (some (hash (name.str part))) x

/-- The components of a function's result `t` when it has `finals` final values of `&mut`
parameters: `t` itself without any, else its result and each final value, from the right-nested
pairs `(r, f₁, …, fₖ)`. -/
def tupleParts (t : Term) (finals : Nat) : MetaM (Array Term) := do
  if finals == 0 then return #[t]
  let mut parts := #[← `(($t).1)]
  let mut rest ← `(($t).2)
  for _ in [1:finals] do
    parts := parts.push (← `(($rest).1))
    rest ← `(($rest).2)
  return parts.push rest

/-- The names of the parameters of a function as identifiers. -/
def FnDecl.paramIdents (info : FnDecl) : Array Ident :=
  info.params.toArray.map fun (x, _) => mkIdent x

/-- The `&mut` parameters of a function, whose final values it gives back, with the types of their
final values. -/
def FnDecl.finals (info : FnDecl) : List (Name × MTy) := finalsOf info.params

/-- The parameters of a function as binders of the normal form. -/
def paramBinders (params : List (Name × MTy)) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  params.toArray.mapM fun (x, ty) => do `(bracketedBinder| ($(mkIdent x) : $(← ty.lean)))

/-- The callees among `callees` that call no extern, whose normal forms a normal form calls. -/
def pureCallees (env : Environment) (callees : List Name) : List Name :=
  callees.filter fun c => !(findFn? env c).any (·.effectful)

/-- Whether the function has a normal form: every function that calls no extern, and one that
does when it is not generic and has an `ensures` clause, which states its trace contract. A
function that is not generic has the clause `ensures True` when it states none. -/
def FnDecl.hasNormalForm (info : FnDecl) : Bool :=
  !info.effectful || (info.generic.isEmpty && info.hasEnsures)

/-- The variables a normal form takes before the parameters: for an effectful function, the
context of the run and the world before the call. -/
def FnDecl.worldIdents (info : FnDecl) : Array Ident :=
  if info.effectful then #[mkIdent `__mp_ctx, mkIdent `__mp_world] else #[]

/-- The arguments of the normal form: the run's context and the world, for an effectful
function, then the parameters. -/
def FnDecl.nfArgs (info : FnDecl) : Array Ident := info.worldIdents ++ info.paramIdents

/-- The binders of the normal form before the parameters'. -/
def FnDecl.worldBinders (info : FnDecl) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  if info.effectful then
    return #[← `(bracketedBinder| ($(mkIdent `__mp_ctx) : Millipede.Core.Ctx)),
      ← `(bracketedBinder| ($(mkIdent `__mp_world) : Millipede.World))]
  return #[]

/-- The names that the `ensures` clause of an effectful function may use besides its values: the
world before the call, `trace`, the events the call appends, `events`, and the width of a word,
`width`, with their types. -/
def traceNames : TermElabM (List (Name × Expr)) := do
  return [(`trace, mkConst ``Millipede.World),
    (`events, mkApp (mkConst ``List [.zero]) (mkConst ``Millipede.Event)),
    (`width, mkConst ``Millipede.Core.Width)]

/-- The term that a contract reads a value of type `ty` as: a word or a byte as its natural number,
and anything else as itself. -/
def contractView (ty : MTy) (v : Expr) : Expr :=
  match ty with
  | .scalar .u64 | .ref _ (.scalar .u64) => mkApp (mkConst ``UInt64.toNat) v
  | .scalar .u8 | .ref _ (.scalar .u8) => mkApp (mkConst ``UInt8.toNat) v
  | _ => v

/-- The Lean type that a contract reads a value of type `ty` as. -/
def contractViewTy (ty : MTy) : TermElabM Expr := do
  match ty with
  | .scalar .u64 | .scalar .u8 | .ref _ (.scalar .u64) | .ref _ (.scalar .u8) => pure (mkConst ``Nat)
  | _ => elabType (← ty.lean)

/-- Elaborate a contract over the values `vars` as a function of them into `Prop`. Inside the
contract each word or byte reads as its natural number. -/
def elabContract (vars : List (Name × MTy)) (prop? : Option Term)
    (extra : List (Name × Expr) := []) : TermElabM Expr := do
  -- each type is elaborated with the values before it in scope, which the type of a slice's or a
  -- cursor's final value names
  let typeOf (ty : MTy) : Array Expr → TermElabM Expr := fun _ => do elabType (← ty.lean)
  let decls : List (Name × (Array Expr → TermElabM Expr)) :=
    (vars.map fun (x, ty) => (x, typeOf ty)) ++ extra.map fun (x, t) => (x, fun _ => pure t)
  withLocalDeclsD decls.toArray fun real => do
    let viewDecls : Array (Name × (Array Expr → TermElabM Expr)) :=
      vars.toArray.map fun (x, ty) => (x, fun _ => contractViewTy ty)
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

/-- Add a definition made by `mp def`, with its realizations enabled. An importing module sees
its value only when `expose` holds, and otherwise only its type. It is compiled only when
`compile` holds: the compiled code of a module is loaded by every module that imports it with
`meta import`, so a definition that holds a body, which only proofs and the module itself read,
is added to the kernel alone. -/
def addMpDef (name : Name) (type value : Expr) (expose : Bool := false) (compile : Bool := true)
    (unfoldLast := false) : TermElabM Unit := do
  -- a definition with opaque hints is unfolded after any other, so that the kernel compares a
  -- call of a function by its arguments before it looks into the function's body
  let hints := if unfoldLast then .opaque else .abbrev
  withExporting (isExporting := expose) do
    let decl := .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
    if compile then addAndCompile decl else addDecl decl
  enableRealizationsForConst name
  unless expose do addEqnLemmas name

/-- An identifier for the declaration with the full name `name`, which a generated command
defines at that name whatever namespace is open. -/
def rootIdent (name : Name) : Ident := mkIdent (`_root_ ++ name)

/-- The statement `f.spec` of a function: for all arguments, and for every value of the
parameters of a generic function, the normal form meets the postcondition when the precondition
holds. The proofs of the function's own theorems state it of the definition `fn` that holds the
body. -/
def specStatement (info : FnDecl) (fn : Ident := mkCIdent info.name) : TermElabM Term :=
  withParamsOf info do
  let binders ← paramBinders info.params
  let xs := info.paramIdents
  let f := fn
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  let r := mkIdent `__mp_r
  if info.effectful then
    -- for every run whose callees meet their contracts, and every world before the call, the
    -- world after it extends it by the events the postcondition names
    let parts ← tupleParts r (info.finals.length + 1)
    let ctx := mkIdent `__mp_ctx
    let world := mkIdent `__mp_world
    let events := mkIdent `__mp_events
    let post ← `(fun $r:ident => ∃ $events:ident, $(parts.back!) = $world ++ $events ∧
      $post $xs* $(parts.pop)* $world $events ($ctx).width)
    let specs := mkCIdent (info.name ++ `specs)
    let preXs : Term ← if xs.isEmpty then pure pre else `($pre $xs*)
    let vals ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
    -- for arguments of the signature's types, as every call passes
    return ← `(∀ ($ctx : Millipede.Core.Ctx), ($ctx).env.Meets ($ctx).width $specs →
      ∀ ($world : Millipede.World) $binders*,
      Millipede.Core.Sig.admitsArgs $(mkCIdent (info.name ++ `sig)) ($ctx).width [$vals,*] = true →
      Std.WP.Triple ($f $ctx $world $xs*)
        $preXs $post Lean.Order.bot)
  let parts ← tupleParts r info.finals.length
  -- a generic function's specification holds for every value of its parameters
  forallParams info (← if binders.isEmpty then
    `(Std.WP.Triple $f ($pre) (fun $r:ident => $post $parts*) Lean.Order.bot)
  else
    `(∀ $binders*, Std.WP.Triple ($f $xs*) ($pre $xs*) (fun $r:ident => $post $xs* $parts*)
        Lean.Order.bot))

/-- `f` applied to the arguments `xs`, which is `f` itself when there are none. -/
def appIdents {m : Type → Type} [Monad m] [MonadQuotation m] (f : Ident) (xs : Array Ident) :
    m Term :=
  if xs.isEmpty then pure f else `($f $xs*)

/-- The statement `f.pre_of_isSome`: where the normal form `f` gives a result, the precondition
`f.Pre` held of the arguments. A caller reads a callee's contract at a call with it. -/
def preOfSomeStatement (info : FnDecl) : TermElabM Term := withParamsOf info do
  let binders ← paramBinders info.params
  let xs := info.paramIdents
  let f := mkCIdent info.name
  let pre := mkCIdent (info.name ++ `Pre)
  -- a generic function's holds for every value of its parameters
  forallParams info (← if binders.isEmpty then `(($f).isSome = true → $pre)
    else `(∀ $binders*, ($f $xs*).isSome = true → $pre $xs*))

/-- The statement that `mp` gives the contract theorem `thm` of the function `decl`: `f.spec`
states `specStatement`, and `f.safe`, `f.contract`, `f.denote_eq` and `f.cost_le` state
`f.SafeGoal`, `f.Contract`, `f.DenoteEq` and `f.CostLe`. -/
def contractStatement (decl : FnDecl) (thm : Name) : TermElabM (Option Expr) := do
  let goal (part : Name) : TermElabM (Option Expr) := pure (some (mkConst (decl.name ++ part)))
  match thm with
  | .str _ "spec" =>
    let ty ← elabType (← specStatement decl)
    synthesizeSyntheticMVarsNoPostponing
    return some (← instantiateMVars ty)
  | .str _ "pre_of_isSome" =>
    let ty ← elabType (← preOfSomeStatement decl)
    synthesizeSyntheticMVarsNoPostponing
    return some (← instantiateMVars ty)
  | .str _ "safe" => goal `SafeGoal
  | .str _ "contract" => goal `Contract
  | .str _ "denote_eq" => goal `DenoteEq
  | .str _ "cost_le" => goal `CostLe
  | _ => return none

/-- The Lean type of what the normal form gives back: the result, paired with the final values of
the `&mut` parameters when there are any. -/
def FnDecl.nfResult (info : FnDecl) : TermElabM Term := do
  let r ← info.result.lean
  let fs ← info.finals.mapM fun (_, t) => t.lean
  -- an effectful function gives back the world after the call last
  let fs ← if info.effectful then pure (fs ++ [← `(Millipede.World)]) else pure fs
  match fs.reverse with
  | [] => pure r
  | last :: earlier =>
    let tail ← earlier.foldlM (fun acc t => `($t × $acc)) last
    `($r × $tail)

/-- The `CallResult` that the Core meaning gives back for a normal-form result `r` and a world:
the encoded result, the encoded final values of the `&mut` parameters, and the world. -/
def callResultTerm (info : FnDecl) (r world : Term) : TermElabM Term := do
  let k := info.finals.length
  let parts ← tupleParts r (if info.effectful then k + 1 else k)
  let result := parts[0]!
  let finals ← parts[1:k + 1].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  -- the world after the call of an effectful function is the last component
  let world := if info.effectful then parts.back! else world
  `(({ result := Millipede.Data.toVal $result, finals := [$finals,*], world := $world } :
      Millipede.Core.CallResult))

/-- Define the normal form `f` from `typed`, the type and value of the partially evaluated
denotation of its body's typed term. The body is held by a private definition with a hidden name,
which is defined in `f`'s namespace after `let`s of the standard axioms, and `f` is an alias of
it. Both are noncomputable, so that an importer cannot run them either, and the equation lemmas
of `f` give only the alias. -/
def defineNormalForm (info : FnDecl) (typed : Expr × Expr) : CommandElabM Unit := do
  let (binders, result) ← liftTermElabM do
    return ((← info.worldBinders) ++ (← paramBinders info.params), ← info.nfResult)
  let hidden := hiddenName (← getEnv) info.name
  let (type, value) := typed
  liftTermElabM do
    let value ← lambdaTelescope value fun xs b => do mkLambdaFVars xs (← withStandardAxioms b)
    addMpDef hidden type value (compile := false) (unfoldLast := true)
  elabGenerated (← `(@[no_expose] public noncomputable def $(rootIdent info.name):ident $binders* :
    Option $result := $(mkCIdent hidden) $info.nfArgs*)) [info.name]
  liftTermElabM (addEqnLemmas info.name)

/-- The premises of `f.DenoteEq`, in order: the agreement of each callee without effects, and of
each instance called of a generic one, as `calleeStatements` states them. -/
def premisesOf (env : Environment) (info : LocalFn) : List Translate.Premise :=
  (pureCallees env info.callees).flatMap fun c =>
    match findFn? env c with
    | some decl =>
      if decl.generic.isEmpty then [{ fn := c }]
      else (info.instanceCalls.filter (·.fn == c)).map fun call => { fn := c, inst? := some call }
    | none => [{ fn := c }]

/-- The Core contract `f.coreSpec` of an effectful function, `Effect.spec` over the tuple of its
parameters and the tuple of its result and final values: its precondition is `f.Pre`, and its
postcondition is `f.Post` of the world before the call, the events the call appends and the width
of a word. -/
def effectSpecTerm (info : FnDecl) (sig : Term) : TermElabM Term := do
  let p := mkIdent `__mp_p
  let b := mkIdent `__mp_b
  let n := info.params.length
  let tys ← info.params.toArray.mapM (·.2.lean)
  let paramTy ← if tys.isEmpty then `(Unit) else
    tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
  let xs ← if n == 0 then pure #[] else tupleParts p (n - 1)
  let vals ← xs.mapM fun x => `(Millipede.Data.toVal $x)
  let k := info.finals.length
  let outTys ← (info.result :: info.finals.map (·.2)).toArray.mapM (·.lean)
  let outTy ← outTys.pop.foldrM (init := outTys.back!) fun t acc => `($t × $acc)
  let outs ← tupleParts b k
  let finals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  `(Millipede.Effect.spec $sig (fun ($p : $paramTy) => [$vals,*]) (fun ($p : $paramTy) => $pre $xs*)
      (fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finals,*]))
      (fun width ($p : $paramTy) ($b : $outTy) trace events => $post $xs* $outs* trace events width))

/-- Define `f.coreSpec`, `f.specs`, `f.SafeGoal` and `f.Contract`, the statements of the
function's obligations and contract in the shapes of `Core.Fn.Safe` and `Core.Fn.Satisfies`.
The precondition holds of arguments that encode Lean values meeting `f.Pre`, and the
postcondition says that what the call gives back encodes a normal-form result meeting
`f.Post`. A function without `ensures` promises nothing. The statements of a generic function
are about its instance at every value of its parameters, as `forallGeneric` binds them, and its
`coreSpec` takes them as arguments. A call of an instance is read with the callee's spec at the
instance's arguments. -/
def defineCoreStatements (info : LocalFn) : CommandElabM Unit := do
  let name := info.name
  let xs := info.paramIdents
  let pre := mkCIdent (name ++ `Pre)
  let post := mkCIdent (name ++ `Post)
  let (gBinders, core, sig) ← liftTermElabM do
    let core ← statedCore info.toFnDecl (coreIdent (← getEnv) name)
    let sig : Term ← if info.generic.isEmpty then pure (mkCIdent (name ++ `sig))
      else `(Millipede.Core.Sig.inst $(← instArgsTerm info.toFnDecl) $(mkCIdent (name ++ `sig)))
    return (← genericBinders info.toFnDecl, core, sig)
  let valTerms ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
  let args := mkIdent `__mp_args
  let world := mkIdent `__mp_world
  let r := mkIdent `__mp_r
  let argsEq ← `($args = [$valTerms,*])
  let withArgs (body : Term) : CommandElabM Term :=
    info.params.foldrM (init := body) fun (x, ty) acc => do
      `(∃ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let reqBody ← withArgs (← `($argsEq ∧ $pre $xs*))
  let res := mkIdent `__mp_res
  let resParts ← liftTermElabM (tupleParts res info.finals.length)
  let call ← liftTermElabM (callResultTerm info.toFnDecl res world)
  let ensBody ← withArgs (← `($argsEq ∧ ∃ $res:ident : $(← liftTermElabM info.nfResult),
      $r = $call ∧ $post $xs* $resParts*))
  -- a function with a normal form also promises the normal form's result, wherever there is one
  let agree ← info.params.foldrM (init := ← `($argsEq → ∀ $res:ident : $(← liftTermElabM info.nfResult),
      $(← appIdents (mkCIdent name) xs) = some $res → $r = $call)) fun (x, ty) acc => do
    `(∀ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let ensuresFn ← match info.effectful, info.hasEnsures with
    | false, true => `(fun _ $args:ident $world:ident $r:ident => $agree ∧ $ensBody)
    | false, false => `(fun _ $args:ident $world:ident $r:ident => $agree)
    | true, _ => `(fun _ _ _ _ => True)
  let coreSpec := rootIdent (name ++ `coreSpec)
  let specValue ← if info.effectful && info.hasNormalForm then
      liftTermElabM (effectSpecTerm info.toFnDecl sig)
    else `(Millipede.Core.Spec.mk $sig
        (Millipede.Core.Contract.mk (fun _ $args:ident => $reqBody) $ensuresFn))
  elabGenerated (← `(@[expose] public noncomputable def $coreSpec $gBinders* : Millipede.Core.Spec :=
    $specValue)) [name ++ `coreSpec]
  checkGenerated (name ++ `coreSpec) gBinders (← `(($specValue : Millipede.Core.Spec)))
  -- record that `mp` made this `coreSpec`, so that a caller's proof may read it from an importing
  -- module, as it reads `g.Agrees`
  modifyEnv fun env => recordContract env (name ++ `coreSpec) name
  -- externs are answered by the oracle and have no spec in the environment
  let env ← getEnv
  let fnCallees := info.callees.filter fun c => (findFn? env c).all (·.extern?.isNone)
  let calleeSpecs ← liftTermElabM <|
    fnCallees.flatMapM fun c => calleeStatements env info.instanceCalls c `coreSpec
  let specsBody ← calleeSpecs.foldrM (init := ← `(none)) fun (sym, spec) acc => do
    `(if sym = $(quote sym) then some $spec else $acc)
  let specs := rootIdent (name ++ `specs)
  let specsValue ← `(fun sym => $specsBody)
  elabGenerated (← `(@[no_expose] public noncomputable def $specs : Millipede.Core.Specs :=
    $specsValue)) [name ++ `specs]
  checkGenerated (name ++ `specs) #[] specsValue (← `(Millipede.Core.Specs))
  let (safeStmt, contractStmt) ← liftTermElabM do
    let coreSpecApp := appNamed (mkCIdent (name ++ `coreSpec)) (← selfNamedArgs info.toFnDecl)
    return (← forallGeneric info.toFnDecl
        (← `(∀ width, Millipede.Core.Fn.Safe $core width $specs $coreSpecApp)),
      ← forallGeneric info.toFnDecl
        (← `(∀ width, Millipede.Core.Fn.Satisfies $core width $specs $coreSpecApp)))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `SafeGoal)) : Prop :=
    $safeStmt)) [name ++ `SafeGoal]
  checkGenerated (name ++ `SafeGoal) #[] safeStmt (← `(Prop))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `Contract)) : Prop :=
    $contractStmt)) [name ++ `Contract]
  checkGenerated (name ++ `Contract) #[] contractStmt (← `(Prop))
  liftTermElabM do
    for part in [`specs, `SafeGoal, `Contract] do addEqnLemmas (name ++ part)

/-- Define `f.Agrees`, the agreement of a Core meaning with the normal form, and `f.DenoteEq`,
the statement that the meaning of `f.core` agrees with `f` when the callees' meanings agree with
theirs. The `Agrees` of a generic function takes its parameters as `coreSpec` does, and its
`DenoteEq` is about its instance at every value of them; a call of an instance is read with the
callee's `Agrees` at the instance's arguments. -/
def defineDenoteStatement (info : LocalFn) : CommandElabM Unit := do
  let name := info.name
  let xs := info.paramIdents
  let f := mkCIdent name
  let valTerms ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
  let r := mkIdent `__mp_r
  let world := mkIdent `__mp_world
  let (binders, result, call, gBinders) ← liftTermElabM do
    return (← paramBinders info.params, ← info.nfResult, ← callResultTerm info.toFnDecl r world,
      ← genericBinders info.toFnDecl)
  -- the `Agrees` is recorded as `mp`'s below, so a declaration of that name made before must be
  -- refused rather than recorded
  if (← getEnv).contains (name ++ `Agrees) then
    throwError "`{name ++ `Agrees}` is already declared; that name is reserved for the statement \
      `mp def` makes of `{name}`"
  -- stated as an equation with a condition, so that `simp` rewrites a call with it; an effectful
  -- function's agreement is with its normal form against a run's context
  -- the meaning's binder, hygienic as a quotation's `m` is, so that no parameter captures it
  let m := mkIdent (← MonadQuotation.addMacroScope `m)
  let ctx := mkIdent `__mp_ctx
  let nf ← if info.effectful then `($f $ctx $world $xs*) else appIdents f xs
  let ctxBinders ← if info.effectful then
      pure #[← `(bracketedBinder| ($ctx : Millipede.Core.Ctx))] else pure #[]
  let agrees ← `(∀ $binders*, ∀ ($world : Millipede.World), ($nf).isSome = true →
        $m [$valTerms,*] $world = ($nf).map fun ($r : $result) => $call)
  elabGenerated (← `(@[expose] public def $(rootIdent (name ++ `Agrees)) $gBinders* $ctxBinders*
      ($m : Millipede.Core.FnMeaning) : Prop := $agrees)) [name ++ `Agrees]
  checkGenerated (name ++ `Agrees) (gBinders ++ ctxBinders)
    (← `(fun ($m : Millipede.Core.FnMeaning) => ($agrees : Prop)))
  -- record that `mp` made this `Agrees`, now that it is declared, so that a proof may cite it from
  -- an importing module; a definition of that name that `mp` did not make is judged like any other
  modifyEnv fun env => recordContract env (name ++ `Agrees) name
  let env ← getEnv
  let stmt ← liftTermElabM do
    -- an effectful callee is called through the environment, which the normal form reads too
    let agreements ← (pureCallees env info.callees).flatMapM fun c =>
      calleeStatements env info.instanceCalls c `Agrees
    let hyps ← agreements.toArray.mapM fun (sym, agrees) => `($agrees (env $(quote sym)))
    let self := appNamed (mkCIdent (name ++ `Agrees)) (← selfNamedArgs info.toFnDecl)
    let self ← if info.effectful then `($self ⟨width, env, oracle⟩) else pure self
    let concl ← `($self
        (Millipede.Core.Fn.meaning ⟨width, env, oracle⟩
          $(← statedCore info.toFnDecl (coreIdent env name))))
    let stmt ← hyps.foldrM (fun h acc => `($h → $acc)) concl
    forallGeneric info.toFnDecl (← `(∀ (width : Millipede.Core.Width) (env : Millipede.Core.Env)
        (oracle : Millipede.Oracle), $stmt))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `DenoteEq)) : Prop :=
      $stmt)) [name ++ `DenoteEq]
  checkGenerated (name ++ `DenoteEq) #[] stmt (← `(Prop))
  liftTermElabM (addEqnLemmas (name ++ `DenoteEq))

/-- The declared cost bound inferred from an inferred number of instructions: the next power of
two from 64, so that most edits of a body leave the declaration as it was. -/
def roundCost (n : Nat) : Nat := Id.run do
  let mut b := 64
  while b < n do b := 2 * b
  return b

end Millipede.Meta

module

public import Millipede.Core.SemProofs
public import Millipede.Meta.Data
public meta import Millipede.Meta.Data
public import Millipede.Meta.Translate
public meta import Millipede.Meta.Translate

/-!
# The statements and definitions that `mp def` generates

`mp def` generates, for a function `f`, its normal form, its precondition and postcondition, and
the statements of its obligations and contract, `f.coreSpec`, `f.specs`, `f.SafeGoal`,
`f.Contract`, `f.Agrees`, `f.DenoteEq` and `f.CostLe`. This file builds those declarations and the
statements of the theorems `f.spec` and `f.pre_of_isSome`, and adds each definition as `mp def`
publishes it, with its value or by its type alone.

Each statement is built as a term, with `mkForallFVars`, `mkLambdaFVars` and `mkAppM`, from the
parts the user wrote and elaborated, so no macro can change it. The binders are named as the
statements name them in a message, and the hygienic names among them are made in a quotation
context named after the function, so an edit of a body leaves the public statements as they were.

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
elaborated directly; so a statement that `mp` records or trusts as its own and makes from syntax,
a checked constructor or a program's statements, is the one `mp` built. A term macro would change both alike, which is why `requireModule` refuses every `mp`
command while one that `mp` does not admit is in force. The statements that `mp` builds as terms
need no such check. -/
def checkGenerated (name : Name) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (value : Term) (type? : Option Term := none) : CommandElabM Unit :=
  liftTermElabM do
    let (expected, type?) ←
      Term.elabBinders binders fun xs => do
          let ty? ← type?.mapM fun t => Term.elabType t
          let v ← Term.elabTermAndSynthesize value ty?
          let ty? ←
            ty?.mapM fun ty => do
                mkForallFVars xs (← instantiateMVars ty)
          return (← mkLambdaFVars xs (← instantiateMVars v), ty?)
    let expected ← instantiateMVars expected
    let type ←
      match type? with
      | some ty =>
        pure ty
      | none =>
        inferType expected
    let some (.defnInfo info) := ((← getEnv).setExporting false).find? name
      |
      throwError "`mp` could not find the definition `{name}` it generated, so the command is \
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
def addEqnLemmas (name : Name) : MetaM Unit :=
  withoutExporting do
    let some (.defnInfo info) := (← getEnv).find? name
      | throwError "`{name}` is not a definition"
    let type ←
      lambdaTelescope info.value fun xs body => do
          mkForallFVars xs (← mkEq (mkAppN (mkConst name) xs) (dropAxiomLets body))
    let value ←
      lambdaTelescope info.value fun xs _ => do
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
  if finals == 0 then
    return #[t]
  let mut parts := #[← `(($t).1)]
  let mut rest ← `(($t).2)
  for _ in [1:finals] do
    parts := parts.push (← `(($rest).1))
    rest ← `(($rest).2)
  return parts.push rest

/-- The names of the parameters of a function as identifiers. -/
def FnDecl.paramIdents (info : FnDecl) : Array Ident :=
  info.params.toArray.map fun (x, _) => mkIdent x

/-- Identifiers for the parameters of a generic function, which its statements bind first. -/
def FnDecl.genericIdents (info : FnDecl) : Array Ident :=
  info.generic.toArray.map fun (x, _) => mkIdent x

/-- The `&mut` parameters of a function, whose final values it gives back, with the types of their
final values. -/
def FnDecl.finals (info : FnDecl) : List (Name × MTy) :=
  finalsOf info.params

/-- The callees among `callees` that call no extern, whose normal forms a normal form calls. -/
def pureCallees (env : Environment) (callees : List Name) : List Name :=
  callees.filter fun c => !(findFn? env c).any (·.effectful)

/-- Whether the function has a normal form: every function that calls no extern, and one that
does when it is not generic and has an `ensures` clause, which states its trace contract. A
function that is not generic has the clause `ensures True` when it states none. -/
def FnDecl.hasNormalForm (info : FnDecl) : Bool :=
  !info.effectful || (info.generic.isEmpty && info.hasEnsures)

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
  | .scalar .u32 | .ref _ (.scalar .u32) => mkApp (mkConst ``UInt32.toNat) v
  | .scalar .i64 | .ref _ (.scalar .i64) => mkApp (mkConst ``Int64.toInt) v
  | .scalar .i32 | .ref _ (.scalar .i32) => mkApp (mkConst ``Int32.toInt) v
  | _ => v

/-- The Lean type that a contract reads a value of type `ty` as. -/
def contractViewTy (ty : MTy) : TermElabM Expr := do
  match ty with
  | .scalar .u64 | .scalar .u8 | .ref _ (.scalar .u64) | .ref _ (.scalar .u8) =>
    pure (mkConst ``Nat)
  | .scalar .u32 | .ref _ (.scalar .u32) =>
    pure (mkConst ``Nat)
  | .scalar .i64 | .ref _ (.scalar .i64) | .scalar .i32 | .ref _ (.scalar .i32) =>
    pure (mkConst ``Int)
  | _ =>
    elabType (← ty.lean)

/-- Elaborate a contract over the values `vars` as a function of them into `Prop`. Inside the
contract each word or byte reads as its natural number. -/
def elabContract (vars : List (Name × MTy)) (prop? : Option Term)
    (extra : List (Name × Expr) := []) : TermElabM Expr := do
  -- each type is elaborated with the values before it in scope, which the type of a slice's or a
  -- reader's final value names
  let typeOf (ty : MTy) : Array Expr → TermElabM Expr := fun _ => do
    elabType (← ty.lean)
  let decls : List (Name × (Array Expr → TermElabM Expr)) :=
    (vars.map fun (x, ty) => (x, typeOf ty)) ++ extra.map fun (x, t) => (x, fun _ => pure t)
  withLocalDeclsD decls.toArray fun real => do
      let viewDecls : Array (Name × (Array Expr → TermElabM Expr)) :=
        vars.toArray.map fun (x, ty) => (x, fun _ => contractViewTy ty)
      withLocalDeclsD viewDecls fun views => do
          -- a reader's `r.bytes` and a writer's `w.bytes`, `w.written` and `w.ok`
          let writers ← writerViews vars real
          withLocalDeclsD (writers.toArray.map fun (n, v) => (n, fun _ => inferType v))
              fun wviews => do
              let body ←
                match prop? with
                | some p =>
                  do
                    let e ← elabTermEnsuringType p (some (mkSort .zero))
                    synthesizeSyntheticMVarsNoPostponing
                    instantiateMVars e
                | none =>
                  pure (mkConst ``True)
              let viewVals :=
                (vars.zip real.toList).toArray.map fun ((_, ty), v) => contractView ty v
              let body :=
                (body.replaceFVars wviews (writers.toArray.map (·.2))).replaceFVars views viewVals
              -- and that a writer's end stays
              let body ←
                (← writerFacts vars real).foldlM (fun acc fact => mkAppM ``And #[acc, fact]) body
              mkLambdaFVars real body

/-- Add a definition made by `mp def`, with its realizations enabled. An importing module sees
its value only when `expose` holds, and otherwise only its type. It is compiled only when
`compile` holds: the compiled code of a module is loaded by every module that imports it with
`meta import`, so a definition that holds a body, which only proofs and the module itself read,
is added to the kernel alone. -/
def addMpDef (name : Name) (type value : Expr) (expose : Bool := false) (compile : Bool := true)
    (unfoldLast := false) (eqnLemmas : Bool := false) : TermElabM Unit := do
  -- a definition with opaque hints is unfolded after any other, so that the kernel compares a
  -- call of a function by its arguments before it looks into the function's body
  let hints := if unfoldLast then .opaque else .abbrev
  withExporting (isExporting := expose) do
      let decl := .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
      if compile then
        addAndCompile decl
      else
        addDecl decl
  if expose || eqnLemmas || (name matches .str _ "core") then
    enableRealizationsForConst name
    unless expose do
      addEqnLemmas name

/-- An identifier for the declaration with the full name `name`, which a generated command
defines at that name whatever namespace is open. -/
def rootIdent (name : Name) : Ident :=
  mkIdent (`_root_ ++ name)

/-- The premises of `f.DenoteEq`, in order: the agreement of each callee without effects, and of
each instance called of a generic one, as `calleeParts` states them. -/
def premisesOf (env : Environment) (info : LocalFn) : List Translate.Premise :=
  (pureCallees env info.callees).flatMap fun c =>
    match findFn? env c with
    | some decl =>
      if decl.generic.isEmpty then [{ fn := c }]
      else (info.instanceCalls.filter (·.fn == c)).map fun call => { fn := c, inst? := some call }
    | none => [{ fn := c }]

/-! ## The statements as terms -/

/-- A binder name that no name of the user's can capture, `base✝`, which prints as the binder of
a hole or an anonymous instance does. -/
def hiddenBinder (base : Name) : TermElabM Name :=
  MonadQuotation.addMacroScope base

/-- `∀ a✝ : h, body`, the implication `h → body`, with the binder name that Lean's elaborator gives
an arrow, which is the same whatever the text of the command. -/
def mkImp (h body : Expr) : TermElabM Expr :=
  return .forallE (addMacroScope `_internal `a reservedMacroScope) h body .default

/-- Run `k` with the parameters `params` bound as local variables of their Lean types, each type
elaborated with the parameters before it in scope. -/
def withParamVars {α : Type} (params : List (Name × MTy)) (k : Array Expr → TermElabM α) :
    TermElabM α :=
  go params #[]
where go : List (Name × MTy) → Array Expr → TermElabM α
    | [], xs => k xs
    | (x, ty) :: rest, xs => do
      withLocalDeclD x (← ty.leanExpr) fun v => go rest (xs.push v)

/-- Run `k` with the parameters of the generic function `info` bound as implicit local variables,
`{T : Type}` with `[Data T]` when `data` holds for a type parameter and `{n : Nat}` for a size,
and return what `k` gives with the variables, in order. -/
def withGenericVars {α : Type} (info : FnDecl) (data : Bool) (k : Array Expr → TermElabM α) :
    TermElabM α :=
  go info.generic #[]
where go : List (Name × GenericParam) → Array Expr → TermElabM α
    | [], vars => k vars
    | (name, .type _) :: rest, vars =>
      withLocalDecl name .implicit (mkSort Level.one) fun t => do
        if !data then
          return ← go rest (vars.push t)
        withLocalDecl (← hiddenBinder `inst) .instImplicit (mkApp (Lean.mkConst ``Millipede.Data) t)
            fun d => go rest (vars.push t |>.push d)
    | (name, .size _) :: rest, vars =>
      withLocalDecl name .implicit (Lean.mkConst ``Nat) fun n => go rest (vars.push n)

/-- The value of the generic parameter `name` of the current function, a local variable. -/
def genericVar (name : Name) : TermElabM Expr := do
  let some d := (← getLCtx).findFromUserName? name
    | throwError "`mp` lost the parameter `{name}`"
  return d.toExpr

/-- What the Core statements of the generic function `info` assume of the arguments of an
instance: what `typeParamHyps` says of each type parameter, and that each size is below
`2^32`. -/
def genericHyps (info : FnDecl) : TermElabM (Array Expr) :=
  info.generic.toArray.flatMapM fun (name, param) => do
    let x ← genericVar name
    match param with
    | .type _ =>
      do
        let data ← synthInstance (mkApp (Lean.mkConst ``Millipede.Data) x)
        return (← typeParamHyps name x data).map (·.2)
    | .size _ =>
      return #[← mkAppM ``LT.lt #[x, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]]]

/-- `stmt` for every value of the parameters of the function `info` and under the hypotheses
`genericHyps`, or `stmt` itself for a function that is not generic. -/
def forallGeneric (info : FnDecl) (stmt : TermElabM Expr) : TermElabM Expr := do
  if info.generic.isEmpty then
    return ← stmt
  withGenericVars info true fun vars => do
      let body ← (← genericHyps info).foldrM mkImp (← stmt)
      mkForallFVars vars body

/-- The arguments of the instance that the statements of the generic function `info` are about:
`Data.ty T` for a type parameter and `n` for a size. -/
def instArgsExpr (info : FnDecl) : TermElabM Expr := do
  let args ←
    info.generic.toArray.mapM fun (name, param) => do
        match param with
        | .type _ =>
          mkAppM ``Millipede.Core.GenericArg.type
              #[← mkAppOptM ``Millipede.Data.ty #[some (← genericVar name), none]]
        | .size _ =>
          mkAppM ``Millipede.Core.GenericArg.size #[← genericVar name]
  mkListLit (Lean.mkConst ``Millipede.Core.GenericArg) args.toList

/-- The Core term that the statements of the function `info` are about: `core` itself, or for a
generic function its instance under `instArgsExpr`. -/
def statedCoreExpr (info : FnDecl) (core : Expr) : TermElabM Expr := do
  if info.generic.isEmpty then
    return core
  let args ← instArgsExpr info
  let sym ← mkAppM ``Millipede.Core.Generic.instanceSymbol #[mkStrLit info.sym, args]
  mkAppM ``Millipede.Core.Fn.inst #[sym, args, core]

/-- The statement `part` of the generic function `decl` at the arguments `args`, given for its
parameters in order: `@g.part T _ n`, with each `Data` instance found by instance search. -/
def genericPartAt (decl : FnDecl) (part : Name) (args : Array Expr) : TermElabM Expr := do
  let opts :=
    (decl.generic.toArray.zip args).flatMap fun ((_, param), arg) =>
      match param with
      | .type _ => #[some arg, none]
      | .size _ => #[some arg]
  mkAppOptM (decl.name ++ part) opts

/-- The statement `part` of the function `info` at its own parameters, which are local
variables. -/
def selfPart (info : FnDecl) (part : Name) : TermElabM Expr := do
  if info.generic.isEmpty then
    return Lean.mkConst (info.name ++ part)
  genericPartAt info part (← info.generic.toArray.mapM (genericVar ·.1))

/-- The statement `part` of the callee `c` as a caller's statements cite it, with the symbol it
is called by: for a function that is not generic, `c.part` under `c`'s symbol, and for a generic
function, `c.part` at the arguments of each instance among `calls`, under the instance's
symbol. -/
def calleeParts (env : Environment) (calls : List InstanceCall) (c : Name) (part : Name) :
    TermElabM (List (String × Expr)) := do
  let some decl := findFn? env c | return [(toString c, Lean.mkConst (c ++ part))]
  if decl.generic.isEmpty then
    return [(decl.sym, Lean.mkConst (c ++ part))]
  (calls.filter (·.fn == c)).mapM fun call => do
      let args ←
        call.args.toArray.mapM fun
            | .type ty => ty.leanExpr
            | .size n => sizeArgExpr n
      return (call.request.symbol, ← genericPartAt decl part args)

/-- The components of a function's result `t` when it has `finals` final values of `&mut`
parameters: `t` itself without any, else its result and each final value, from the right-nested
pairs `(r, f₁, …, fₖ)`. -/
def tuplePartExprs (t : Expr) (finals : Nat) : TermElabM (Array Expr) := do
  if finals == 0 then
    return #[t]
  let mut parts := #[← mkAppM ``Prod.fst #[t]]
  let mut rest ← mkAppM ``Prod.snd #[t]
  for _ in [1:finals] do
    parts := parts.push (← mkAppM ``Prod.fst #[rest])
    rest ← mkAppM ``Prod.snd #[rest]
  return parts.push rest

/-- The right-nested product `t₁ × (t₂ × … tₙ)` of the nonempty `tys`. -/
def prodExpr (tys : Array Expr) : TermElabM Expr :=
  tys.pop.foldrM (init := tys.back!) fun t acc => mkAppM ``Prod #[t, acc]

/-- The Lean type of what the normal form gives back: the result, paired with the final values of
the `&mut` parameters when there are any, and the world last for an effectful function. -/
def FnDecl.nfResultExpr (info : FnDecl) : TermElabM Expr := do
  let fs ← info.finals.toArray.mapM (·.2.leanExpr)
  let fs := if info.effectful then fs.push (Lean.mkConst ``Millipede.World) else fs
  prodExpr (#[← info.result.leanExpr] ++ fs)

/-- The list of the Core values `[Data.toVal x, …]` of the Lean values `xs`. -/
def valsExpr (xs : Array Expr) : TermElabM Expr := do
  mkListLit (Lean.mkConst ``Millipede.Core.Val)
      (← xs.mapM (mkAppM ``Millipede.Data.toVal #[·])).toList

/-- The `CallResult` that the Core meaning gives back for a normal-form result `r` and a world:
the encoded result, the encoded final values of the `&mut` parameters, and the world. -/
def callResultExpr (info : FnDecl) (r world : Expr) : TermElabM Expr := do
  let k := info.finals.length
  let parts ← tuplePartExprs r (if info.effectful then k + 1 else k)
  -- the world after the call of an effectful function is the last component
  let world := if info.effectful then parts.back! else world
  mkAppM ``Millipede.Core.CallResult.mk
      #[← mkAppM ``Millipede.Data.toVal #[parts[0]!], ← valsExpr parts[1:k + 1].toArray, world]

/-- `Triple x pre (fun __mp_r => post __mp_r) ⊥`, the Hoare triple of `x` in the assertion lattice
of `Prop`, which needs the scoped instances of `Std.WP` active. The instance of `WP` for the type of
`x` fixes the assertion lattices and the type of `__mp_r`, unless `valueType?` gives it, as
elaboration finds it when `post` applies a function to `__mp_r` itself. -/
def tripleExpr (x pre : Expr) (post : Expr → TermElabM Expr) (valueType? : Option Expr := none) :
    TermElabM Expr := do
  let fn ← mkConstWithFreshMVarLevels ``Std.WP.Triple
  let (args, infos, _) ← forallMetaTelescope (← inferType fn)
  let explicit := (args.zip infos).filter (·.2.isExplicit) |>.map (·.1)
  let insts := (args.zip infos).filter (·.2.isInstImplicit) |>.map (·.1)
  let (some prog, some preArg, some postArg, some epost) :=
    (explicit[0]?, explicit[1]?, explicit[2]?, explicit[3]?)
    | throwError "`mp` could not state a triple of `{x}`"
  unless ← isDefEq prog x do
    throwError "`mp` could not state a triple of `{x}`"
  let postFn (value : Expr) : TermElabM Expr :=
    withLocalDeclD `__mp_r value fun r => do
      mkLambdaFVars #[r] (← post r)
  if let some value := valueType? then
    unless ← isDefEq postArg (← postFn value) do
      throwError "`mp` could not state a triple of `{x}`"
  -- the instance of `WP` comes last and fixes the others
  for inst in insts.reverse do
    inst.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType inst)))
  unless ← isDefEq preArg pre do
    throwError "`mp` could not state a triple of `{x}`"
  if valueType?.isNone then
    let .forallE _ value _ _ ←
      instantiateMVars (← inferType postArg) | throwError "`mp` could not state a triple of `{x}`"
    postArg.mvarId!.assign (← postFn value)
  epost.mvarId!.assign (← mkAppOptM ``Lean.Order.bot #[some (← inferType epost), none])
  instantiateMVars (mkAppN fn args)

/-- `f` applied to the arguments `xs`, with its implicit arguments found by unification. -/
def appExpr (f : Expr) (xs : Array Expr) : TermElabM Expr :=
  if xs.isEmpty then pure f
  else do
    let .const n _ := f | return mkAppN f xs
    mkAppM n xs

/-- Add the statement `name` that `mp def` generates, as the `def` command adds a definition: with
regular hints, compiled unless it is noncomputable, and with its realizations enabled. An
importing module sees its value only when `expose` holds, and the equation lemmas of a definition
it does not see are added as private theorems. It has no declaration range, which would change
with the text of the body. -/
def addStatement (name : Name) (type value : Expr) (expose : Bool)
    (noncomputable_ : Bool := false) (eqnLemmas : Bool := false) : TermElabM Unit := do
  let hints := .regular (getMaxHeight (← getEnv) value + 1)
  withExporting (isExporting := expose) do
      let decl := .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
      if noncomputable_ then
        addDecl decl
        modifyEnv (addNoncomputable · name)
      else
        addAndCompile decl
  if expose || eqnLemmas || (name matches .str _ "core") then
    enableRealizationsForConst name
    unless expose do
      addEqnLemmas name

/-- A triple about an effectful function's normal form `fn` from its precondition to `post`, which
reads the run's context, the world before the call, the arguments and the result: for every run
whose callees meet their contracts, every world, and arguments that fit the signature. -/
def effectStatement (info : FnDecl) (fn : Name)
    (post : Expr → Expr → Array Expr → Expr → TermElabM Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_ctx (Lean.mkConst ``Millipede.Core.Ctx) fun ctx => do
    let width ← mkAppM ``Millipede.Core.Ctx.width #[ctx]
    let meets ←
      mkAppM ``Millipede.Core.Env.Meets
          #[← mkAppM ``Millipede.Core.Ctx.env #[ctx], width, Lean.mkConst (info.name ++ `specs)]
    withLocalDeclD `__mp_world (Lean.mkConst ``Millipede.World) fun world =>
        withParamVars info.params fun xs => do
          -- for arguments of the signature's types, as every call passes
          let admits ←
            mkEq
                (←
                  mkAppM ``Millipede.Core.Sig.admitsArgs
                      #[Lean.mkConst (info.name ++ `sig), width, ← valsExpr xs])
                (Lean.mkConst ``Bool.true)
          let triple ←
            tripleExpr (← appExpr (Lean.mkConst fn) (#[ctx, world] ++ xs))
                (← appExpr (Lean.mkConst (info.name ++ `Pre)) xs) (post ctx world xs)
          mkForallFVars #[ctx]
              (← mkImp meets (← mkForallFVars (#[world] ++ xs) (← mkImp admits triple)))

/-- The statement `f.spec` of a function: for all arguments, and for every value of the
parameters of a generic function, the normal form meets the postcondition when the precondition
holds. The proofs of the function's own theorems state it of the definition `fn` that holds the
body. An effectful function's holds for every run whose callees meet their contracts and every
world before the call, and says that the world after the call extends it by the events the
postcondition names. -/
def specStatement (info : FnDecl) (fn : Name := info.name) : TermElabM Expr :=
  withParamsOf info do
    let pre := Lean.mkConst (info.name ++ `Pre)
    let post := Lean.mkConst (info.name ++ `Post)
    if info.effectful then
      return ←
          effectStatement info fn fun ctx world xs r => do
              let width ← mkAppM ``Millipede.Core.Ctx.width #[ctx]
              let parts ← tuplePartExprs r (info.finals.length + 1)
              let events ←
                withLocalDeclD `__mp_events (Lean.mkConst ``Millipede.World) fun events => do
                    let extends_ ← mkEq parts.back! (← mkAppM ``HAppend.hAppend #[world, events])
                    let holds ← appExpr post (xs ++ parts.pop ++ #[world, events, width])
                    mkLambdaFVars #[events] (← mkAppM ``And #[extends_, holds])
              mkAppM ``Exists #[events]
    -- a generic function's specification holds for every value of its parameters
    withGenericVars info false fun gs =>
        withParamVars info.params fun xs => do
          let postFn (r : Expr) : TermElabM Expr := do
            appExpr post (xs ++ (← tuplePartExprs r info.finals.length))
          let valueType? ←
            if info.finals.isEmpty then
              some <$> info.nfResultExpr
            else
              pure none
          let triple ←
            tripleExpr (← appExpr (Lean.mkConst fn) xs) (← appExpr pre xs) postFn valueType?
          mkForallFVars (gs ++ xs) triple

/-- The statement `f.pre_of_isSome`: where the normal form `f` gives a result, the precondition
`f.Pre` held of the arguments. A caller reads a callee's contract at a call with it. -/
def preOfSomeStatement (info : FnDecl) : TermElabM Expr :=
  withParamsOf info do
    withGenericVars info false fun gs =>
        withParamVars info.params fun xs => do
          let some_ ←
            mkEq (← mkAppM ``Option.isSome #[← appExpr (Lean.mkConst info.name) xs])
                (Lean.mkConst ``Bool.true)
          mkForallFVars (gs ++ xs) (← mkImp some_ (← appExpr (Lean.mkConst (info.name ++ `Pre)) xs))

/-- The clause of atomicity of a function marked `atomic`, as a contract over its parameters, its
result and the final values of its exclusive parameters: `∀ e, result = err e → p' = p ∧ …`. -/
def atomicClause (info : FnDecl) : TermElabM Expr := do
  -- an exclusive slice's final value is an array of its length, which holds its elements unchanged
  -- when it is the array `toVector` gives; a reader's final window starts at its parameter's bounds
  let eqs ←
    info.finals.mapM fun (x, ty) =>
        if ty matches .final _ (.slice ..) then
          `($(mkIdent (x.appendAfter "'")) = Millipede.Slice.toVector $(mkIdent x))
        else
          if ty matches .final _ (.ref _ (.window _)) then
            `($(mkIdent (x.appendAfter "'")) = Millipede.Window.start $(mkIdent x))
          else `($(mkIdent (x.appendAfter "'")) = $(mkIdent x))
  let rhs ← eqs.tail.foldlM (init := eqs.head!) fun acc t => `($acc ∧ $t)
  let stx ← `(∀ e, $(mkIdent `result) = Millipede.Result.err e → $rhs)
  let primed := info.finals.map fun (x, t) => (x.appendAfter "'", t)
  elabContract (info.params ++ [(`result, info.result)] ++ primed) stx

/-- The statement `f.atomic` of a function marked `atomic`: where the precondition holds, the
normal form `fn` gives a result that meets the clause of atomicity. An effectful function's is
stated as its specification is, and says nothing of the world, which an `err` may have
advanced. -/
def atomicStatement (info : FnDecl) (fn : Name := info.name) : TermElabM Expr :=
  withParamsOf info do
    -- an effectful function's holds as its specification does, and the world may have advanced
    if info.effectful then
      let atomic ← atomicClause info
      return ←
          effectStatement info fn fun _ _ xs r => do
              let parts ← tuplePartExprs r (info.finals.length + 1)
              return (mkAppN atomic (xs ++ parts.pop)).headBeta
    -- a generic function's holds for every value of its parameters
    withGenericVars info false fun gs => do
        let atomic ← atomicClause info
        withParamVars info.params fun xs => do
            let post (r : Expr) : TermElabM Expr := do
              return (mkAppN atomic (xs ++ (← tuplePartExprs r info.finals.length))).headBeta
            let triple ←
              tripleExpr (← appExpr (mkConst fn) xs) (← appExpr (mkConst (info.name ++ `Pre)) xs)
                  post
            mkForallFVars (gs ++ xs) triple

/-- The statement `f.keeps` that `keepsStatement` gives, which a generic function's states for
every value of its parameters. -/
def keepsStatementOf (info : FnDecl) (fn : Name := info.name) : TermElabM Expr :=
  withParamsOf info (keepsStatement info fn (withGenericVars info false))

/-- `f` applied to the arguments `xs`, which is `f` itself when there are none. -/
def appIdents {m : Type → Type} [Monad m] [MonadQuotation m] (f : Ident) (xs : Array Ident) :
    m Term :=
  if xs.isEmpty then pure f else `($f $xs*)

/-- The statement that `mp` gives the contract theorem `thm` of the function `decl`: `f.spec`
states `specStatement`, `f.atomic` states `atomicStatement`, `f.keeps` states `keepsStatementOf`,
and `f.safe`, `f.contract`, `f.denote_eq` and `f.cost_le` state `f.SafeGoal`, `f.Contract`,
`f.DenoteEq` and `f.CostLe`. -/
def contractStatement (decl : FnDecl) (thm : Name) : TermElabM (Option Expr) := do
  let goal (part : Name) : TermElabM (Option Expr) := pure (some (mkConst (decl.name ++ part)))
  match thm with
  | .str _ "spec" =>
    return some (← specStatement decl)
  | .str _ "pre_of_isSome" =>
    return some (← preOfSomeStatement decl)
  | .str _ "atomic" =>
    if decl.atomic then
      return some (← atomicStatement decl)
    else
      return none
  | .str _ "safe" =>
    goal `SafeGoal
  | .str _ "contract" =>
    goal `Contract
  | .str _ "denote_eq" =>
    goal `DenoteEq
  | .str _ "cost_le" =>
    goal `CostLe
  | .str _ "keeps" =>
    return some (← keepsStatementOf decl)
  | _ =>
    return none

/-- Define the normal form `f` as an alias of `hidden`, the private definition that holds its
body, over the section variables that a generic function's parameters are, as the `def` command
binds them. It is noncomputable, so that an importer cannot run it, and public by its type
only. -/
def defineAlias (info : FnDecl) (hidden : Name) : CommandElabM Unit :=
  runTermElabM fun sectionVars => do
    -- the section variables named by the function's parameters, and the instances among the
    -- others whose types name only those
    let names := info.generic.map (·.1)
    let mut vars := #[]
    for v in sectionVars do
      let d ← v.fvarId!.getDecl
      if names.contains d.userName then
        vars := vars.push v
      else if d.binderInfo.isInstImplicit then
        let type ← instantiateMVars d.type
        unless type.hasAnyFVar (fun f => !vars.any (·.fvarId! == f)) do
          vars := vars.push v
    let worldDecls : Array (Name × (Array Expr → TermElabM Expr)) :=
      if info.effectful then
        #[(`__mp_ctx, fun _ => pure (Lean.mkConst ``Millipede.Core.Ctx)),
          (`__mp_world, fun _ => pure (Lean.mkConst ``Millipede.World))]
      else #[]
    let (type, value) ←
      withLocalDeclsD worldDecls fun world =>
          withParamVars info.params fun xs => do
            let args := vars ++ world ++ xs
            return (← mkForallFVars args (← mkAppM ``Option #[← info.nfResultExpr]),
                ← mkLambdaFVars args (← mkAppM hidden (world ++ xs)))
    addStatement info.name type value (expose := false) (noncomputable_ := true) (eqnLemmas := true)

/-- Define the normal form `f` from `typed`, the type and value of the partially evaluated
denotation of its body's typed term. The body is held by a private definition with a hidden name,
which is defined in `f`'s namespace after `let`s of the standard axioms, and `f` is an alias of
it. Both are noncomputable, so that an importer cannot run them either, and the equation lemmas
of `f` give only the alias. -/
def defineNormalForm (info : FnDecl) (typed : Expr × Expr) : CommandElabM Unit := do
  let hidden := hiddenName (← getEnv) info.name
  let (type, value) := typed
  liftTermElabM do
      let value ←
        lambdaTelescope value fun xs b => do
            mkLambdaFVars xs (← withStandardAxioms b)
      addMpDef hidden type value (compile := false) (unfoldLast := true) (eqnLemmas := true)
  defineAlias info hidden

/-- The Core contract `f.coreSpec` of an effectful function, `Effect.spec` over the tuple of its
parameters and the tuple of its result and final values: its precondition is `f.Pre`, and its
postcondition is `f.Post` of the world before the call, the events the call appends and the width
of a word. -/
def effectSpecExpr (info : FnDecl) (sig : Expr) : TermElabM Expr := do
  let n := info.params.length
  let paramTy ←
    if n == 0 then
      pure (Lean.mkConst ``Unit)
    else
      prodExpr (← info.params.toArray.mapM (·.2.leanExpr))
  let outTy ← prodExpr (← (info.result :: info.finals.map (·.2)).toArray.mapM (·.leanExpr))
  let pre := Lean.mkConst (info.name ++ `Pre)
  let post := Lean.mkConst (info.name ++ `Post)
  let overArgs (k : Array Expr → TermElabM Expr) : TermElabM Expr :=
    withLocalDeclD `__mp_p paramTy fun p => do
      mkLambdaFVars #[p]
          (←
            k
                (←
                  if n == 0 then
                    pure #[]
                  else
                    tuplePartExprs p (n - 1)))
  let overResult (k : Array Expr → TermElabM Expr) : TermElabM Expr :=
    withLocalDeclD `__mp_b outTy fun b => do
      mkLambdaFVars #[b] (← k (← tuplePartExprs b info.finals.length))
  let vals ← overArgs valsExpr
  let preFn ← overArgs (appExpr pre)
  let enc ←
    overResult fun outs => do
        mkAppM ``Prod.mk #[← mkAppM ``Millipede.Data.toVal #[outs[0]!], ← valsExpr outs[1:].toArray]
  -- the names of the clause's `width`, `trace` and `events`, which no parameter captures
  let postFn ←
    withLocalDeclD (← hiddenBinder `width) (Lean.mkConst ``Millipede.Core.Width) fun width => do
        let inner ←
          overArgs fun xs =>
              overResult fun outs => do
                withLocalDeclD (← hiddenBinder `trace) (Lean.mkConst ``Millipede.World) fun trace =>
                    do
                    withLocalDeclD (← hiddenBinder `events)
                        (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Millipede.Event))
                        fun events => do
                        mkLambdaFVars #[trace, events]
                            (← appExpr post (xs ++ outs ++ #[trace, events, width]))
        mkLambdaFVars #[width] inner
  mkAppM ``Millipede.Effect.spec #[sig, vals, preFn, enc, postFn]

/-- `∃ x₁ … xₙ, body xs` over the parameters `params`, each of its Lean type. -/
def existsParams (params : List (Name × MTy)) (body : Array Expr → TermElabM Expr) :
    TermElabM Expr :=
  withParamVars params fun xs => do
    xs.foldrM (init := ← body xs) fun x acc => do
        mkAppM ``Exists #[← mkLambdaFVars #[x] acc]

/-- The postcondition of `f.coreSpec` over the arguments `args`, the world before the call and
what the call gives back, `r`: the call gives the normal form's result wherever there is one, and
with an `ensures` clause, what it gives back encodes a result that meets `f.Post`. A function that
calls an extern without a normal form promises nothing. -/
def ensuresBody (info : FnDecl) (args world r : Expr) : TermElabM Expr := do
  if info.effectful then
    return Lean.mkConst ``True
  let callGives (res : Expr) : TermElabM Expr := do
    mkEq r (← callResultExpr info res world)
  let agree ←
    withParamVars info.params fun xs => do
        withLocalDeclD `__mp_res (← info.nfResultExpr) fun res => do
            let some_ ← mkEq (← appExpr (Lean.mkConst info.name) xs) (← mkAppM ``Option.some #[res])
            let gives ← mkForallFVars #[res] (← mkImp some_ (← callGives res))
            mkForallFVars xs (← mkImp (← mkEq args (← valsExpr xs)) gives)
  if !info.hasEnsures then
    return agree
  let meets ←
    existsParams info.params fun xs => do
        let gives ←
          withLocalDeclD `__mp_res (← info.nfResultExpr) fun res => do
              let holds ←
                appExpr (Lean.mkConst (info.name ++ `Post))
                    (xs ++ (← tuplePartExprs res info.finals.length))
              mkLambdaFVars #[res] (← mkAppM ``And #[← callGives res, holds])
        mkAppM ``And #[← mkEq args (← valsExpr xs), ← mkAppM ``Exists #[gives]]
  mkAppM ``And #[agree, meets]

/-- The `coreSpec` of a function that has no effectful normal form, `Core.Spec.mk` of its signature
`sig` and its contract over Core values: the precondition holds of arguments that encode Lean
values meeting `f.Pre`, and the postcondition is `ensuresBody`. -/
def contractSpecExpr (info : FnDecl) (sig : Expr) : TermElabM Expr := do
  let width := Lean.mkConst ``Millipede.Core.Width
  let valList := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Millipede.Core.Val)
  let requires ←
    withLocalDeclD (← hiddenBinder `x) width fun w => do
        withLocalDeclD `__mp_args valList fun args => do
            mkLambdaFVars #[w, args]
                (←
                  existsParams info.params fun xs => do
                      mkAppM ``And
                          #[← mkEq args (← valsExpr xs),
                            ← appExpr (Lean.mkConst (info.name ++ `Pre)) xs])
  -- a function that promises nothing names none of its binders
  let named (n : Name) : TermElabM Name := if info.effectful then hiddenBinder `x else pure n
  let decls : Array (Name × (Array Expr → TermElabM Expr)) :=
    #[(← hiddenBinder `x, fun _ => pure width), (← named `__mp_args, fun _ => pure valList),
      (← named `__mp_world, fun _ => pure (Lean.mkConst ``Millipede.World)),
      (← named `__mp_r, fun _ => pure (Lean.mkConst ``Millipede.Core.CallResult))]
  let ensures ←
    withLocalDeclsD decls fun vars => do
        mkLambdaFVars vars (← ensuresBody info vars[1]! vars[2]! vars[3]!)
  mkAppM ``Millipede.Core.Spec.mk #[sig, ← mkAppM ``Millipede.Core.Contract.mk #[requires, ensures]]

/-- Define `f.specs`, the callees' specs by symbol, and `f.SafeGoal` and `f.Contract`, the
statements of the function's obligations and contract in the shapes of `Core.Fn.Safe` and
`Core.Fn.Satisfies`, which a generic function states of its instance at every value of its
parameters. -/
def defineObligations (info : LocalFn) : TermElabM Unit := do
  let name := info.name
  let decl := info.toFnDecl
  -- externs are answered by the oracle and have no spec in the environment
  let env ← getEnv
  let fnCallees := info.callees.filter fun c => (findFn? env c).all (·.extern?.isNone)
  let specTy := Lean.mkConst ``Millipede.Core.Spec
  -- a generic function's callees' specs are at its parameters, which `specs` takes
  let (specsTy, specs) ←
    withGenericVars decl true fun gs => do
        let calleeSpecs ← fnCallees.flatMapM fun c => calleeParts env info.instanceCalls c `coreSpec
        let specs ←
          withLocalDeclD (← hiddenBinder `sym) (Lean.mkConst ``String) fun sym => do
              let none_ ← mkAppOptM ``Option.none #[specTy]
              mkLambdaFVars #[sym]
                  (←
                    calleeSpecs.foldrM (init := none_) fun (s, spec) acc => do
                        mkAppM ``ite
                            #[← mkEq sym (mkStrLit s), ← mkAppM ``Option.some #[spec], acc])
        return (← mkForallFVars gs (Lean.mkConst ``Millipede.Core.Specs), ← mkLambdaFVars gs specs)
  addStatement (name ++ `specs) specsTy specs (expose := false) (noncomputable_ := true)
    (eqnLemmas := true)
  let core := Lean.mkConst (coreName env name)
  for (part, pred) in
    [(`SafeGoal, ``Millipede.Core.Fn.Safe), (`Contract, ``Millipede.Core.Fn.Satisfies)] do
    let stmt ←
      forallGeneric decl do
          withLocalDeclD (← hiddenBinder `width) (Lean.mkConst ``Millipede.Core.Width) fun width =>
              do
              mkForallFVars #[width]
                  (←
                    mkAppM pred
                        #[← statedCoreExpr decl core, width, ← selfPart decl `specs,
                          ← selfPart decl `coreSpec])
    addStatement (name ++ part) (mkSort .zero) stmt (expose := false)

/-- Define `f.coreSpec`, the function's contract over Core values, which a generic function takes
its parameters as arguments of, and then `defineObligations`. -/
def defineCoreStatements (info : LocalFn) : CommandElabM Unit := do
  let name := info.name
  let decl := info.toFnDecl
  liftTermElabM do
      let (type, value) ←
        withGenericVars decl true fun gs => do
            let sig := Lean.mkConst (name ++ `sig)
            let sig ←
              if gs.isEmpty then
                pure sig
              else
                mkAppM ``Millipede.Core.Sig.inst #[← instArgsExpr decl, sig]
            let spec ←
              if info.effectful && info.hasNormalForm then
                effectSpecExpr decl sig
              else
                contractSpecExpr decl sig
            return (← mkForallFVars gs (Lean.mkConst ``Millipede.Core.Spec),
                ← mkLambdaFVars gs spec)
      addStatement (name ++ `coreSpec) type value (expose := true) (noncomputable_ := true)
  -- record that `mp` made this `coreSpec`, so that a caller's proof may read it from an importing
  -- module, as it reads `g.Agrees`
  modifyEnv fun env => recordContract env (name ++ `coreSpec) name
  liftTermElabM (defineObligations info)

/-- Define `f.Agrees`, the agreement of a Core meaning with the normal form, and `f.DenoteEq`,
the statement that the meaning of `f.core` agrees with `f` when the callees' meanings agree with
theirs. The `Agrees` of a generic function takes its parameters as `coreSpec` does, and its
`DenoteEq` is about its instance at every value of them; a call of an instance is read with the
callee's `Agrees` at the instance's arguments. -/
def defineDenoteStatement (info : LocalFn) : TermElabM Unit := do
  let name := info.name
  let decl := info.toFnDecl
  -- the `Agrees` is recorded as `mp`'s below, so a declaration of that name made before must be
  -- refused rather than recorded
  if (← getEnv).contains (name ++ `Agrees) then
    throwError "`{name ++ `Agrees}` is already declared; that name is reserved for the statement \
      `mp def` makes of `{name}`"
  let meaningTy := Lean.mkConst ``Millipede.Core.FnMeaning
  -- stated as an equation with a condition, so that `simp` rewrites a call with it; an effectful
  -- function's agreement is with its normal form against a run's context
  let agreesAt (ctx : Array Expr) : TermElabM Expr := do
    -- the meaning's binder is hygienic, so that no parameter captures it
    withLocalDeclD (← hiddenBinder `m) meaningTy fun m => do
        let body ←
          withParamVars info.params fun xs => do
              withLocalDeclD `__mp_world (Lean.mkConst ``Millipede.World) fun world => do
                  let nf ←
                    appExpr (Lean.mkConst name)
                        (ctx ++ (if info.effectful then #[world] else #[]) ++ xs)
                  let isSome ← mkEq (← mkAppM ``Option.isSome #[nf]) (Lean.mkConst ``Bool.true)
                  let call ←
                    withLocalDeclD `__mp_r (← decl.nfResultExpr) fun r => do
                        mkLambdaFVars #[r] (← callResultExpr decl r world)
                  let eq ←
                    mkEq (mkAppN m #[← valsExpr xs, world]) (← mkAppM ``Option.map #[call, nf])
                  mkForallFVars (xs.push world) (← mkImp isSome eq)
        mkLambdaFVars (ctx.push m) body
  let (type, value) ←
    withGenericVars decl true fun gs => do
        let value ←
          if info.effectful then
            withLocalDeclD `__mp_ctx (Lean.mkConst ``Millipede.Core.Ctx) fun ctx => do
                agreesAt #[ctx]
          else
            agreesAt #[]
        return (← mkForallFVars gs (← inferType value), ← mkLambdaFVars gs value)
  addStatement (name ++ `Agrees) type value (expose := true)
  -- record that `mp` made this `Agrees`, now that it is declared, so that a proof may cite it from
  -- an importing module; a definition of that name that `mp` did not make is judged like any other
  modifyEnv fun env => recordContract env (name ++ `Agrees) name
  let env ← getEnv
  let stmt ←
    forallGeneric decl do
        withLocalDeclD (← hiddenBinder `width) (Lean.mkConst ``Millipede.Core.Width) fun width => do
            withLocalDeclD (← hiddenBinder `env) (Lean.mkConst ``Millipede.Core.Env) fun envVar =>
                do
                withLocalDeclD (← hiddenBinder `oracle) (Lean.mkConst ``Millipede.Oracle)
                    fun oracle => do
                    -- an effectful callee is called through the environment, which the normal form reads too
                    let agreements ←
                      (pureCallees env info.callees).flatMapM fun c =>
                          calleeParts env info.instanceCalls c `Agrees
                    let hyps :=
                      agreements.toArray.map fun (sym, agrees) =>
                        mkApp agrees (mkApp envVar (mkStrLit sym))
                    let ctx ← mkAppM ``Millipede.Core.Ctx.mk #[width, envVar, oracle]
                    let self ← selfPart decl `Agrees
                    let self := if info.effectful then mkApp self ctx else self
                    let concl :=
                      mkApp self
                        (←
                          mkAppM ``Millipede.Core.Fn.meaning
                              #[ctx, ← statedCoreExpr decl (Lean.mkConst (coreName env name))])
                    mkForallFVars #[width, envVar, oracle] (← hyps.foldrM mkImp concl)
  addStatement (name ++ `DenoteEq) (mkSort .zero) stmt (expose := false)

/-- The statement `f.CostLe` that the cost bound inferred from the Core term of `f`, with each
callee's cost the number among `calleeCosts`, is at most the declared bound `f.cost`. -/
def costStatement (info : LocalFn) (calleeCosts : Array (String × Nat)) : TermElabM Expr := do
  let pairTy ← mkAppM ``Prod #[Lean.mkConst ``String, Lean.mkConst ``Nat]
  let pairs ←
    mkListLit pairTy
        (← calleeCosts.toList.mapM fun (sym, n) => mkAppM ``Prod.mk #[mkStrLit sym, mkNatLit n])
  let lookup ←
    withLocalDeclD (← hiddenBinder `sym) (Lean.mkConst ``String) fun sym => do
        mkLambdaFVars #[sym]
            (← mkAppM ``Option.getD #[← mkAppM ``List.lookup #[sym, pairs], mkNatLit 0])
  let bound ←
    mkAppM ``Millipede.Core.Fn.costBound
        #[Lean.mkConst ``Millipede.declaredCostModel, Lean.mkConst ``Millipede.Core.Width.w64,
          Lean.mkConst (coreName (← getEnv) info.name)]
  mkAppM ``LE.le
      #[← mkAppM ``Millipede.Core.LinExpr.eval #[bound, lookup], Lean.mkConst (info.name ++ `cost)]

/-- The declared cost bound inferred from an inferred number of instructions: the next power of
two from 64, so that most edits of a body leave the declaration as it was. -/
def roundCost (n : Nat) : Nat :=
  Id.run do
    let mut b := 64
    while b < n do
      b := 2 * b
    return b

end Millipede.Meta

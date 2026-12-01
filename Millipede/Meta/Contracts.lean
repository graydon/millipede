module

public import Lean
public import Millipede.Meta.Elab
public import Millipede.Meta.Spec
public meta import Millipede.Meta.Elab
public meta import Millipede.Meta.Spec

@[expose] public meta section

/-!
# Contracts

`mp def f … requires P ensures Q` states a postcondition `Q` of `f`. `Q` is a Lean proposition
about the parameters, which are their values at the call, about `result`, the value returned, and
for each `&mut` parameter `p` about `p'`, its final value. `mp def` elaborates the function as it
would without `ensures` and then generates two theorems.

- `f.spec : ∀ x…, ⦃P⦄ f x… ⦃fun r => Q⦄`, or `∀ oracle x…, ⦃fun _ => P⦄ f oracle x… ⦃fun r _ => Q⦄` for an
  effectful `f`, tagged `@[spec]`. A caller's `vcgen` uses it at every call and never unfolds
  `f`, so its precondition becomes a verification condition there and its postcondition a
  hypothesis. `P` is the full `requires` of `f.safe`, including what every caller guarantees of
  a slice argument.
- `f.post : ∀ x…, P → Q[(f x…).run]`, or `∀ oracle w x…, P → Q[((f oracle x…).run w).1]` for an effectful
  `f`, which states the same fact about the value. The automatic attempt at a caller's
  obligations and hand proofs cite it.

`requires` is the precondition of both `f.safe` and `f.spec`. `f.safe` says that the obligations
of the body of `f` hold under it, a structural fact about the Core term proved by `mp_safe`, and
`f.spec` says that `ensures` holds of the result under it, a triple about the normal form proved
by `vcgen`. They are separate theorems because the Core term carries the obligations and the
normal form does not. Both use a callee's contract instead of unfolding the callee, since
`mp_safe` closes the callee's `requires` at a call from the caller's context with `g.post` of the
calls before it, and `vcgen` uses `g.spec`. A call whose arguments violate `requires` leaves an
obligation that cannot be discharged in `f.SafeGoal` and in the verification condition of
`f.spec`.

An effectful function's `ensures` may also name `history`, the events before the call, `events`, the
events it appends, and `exited`, whether it ends halted. Such an event contract has the goal
`f.SpecGoal : ∀ oracle x… Q, ⦃fun w => P ∧ w.halted = false ∧ ∀ r evs e, E → Q r ⟨w.events ++ evs, e⟩⦄ f oracle x… ⦃Q⦄`,
about a live world. `f.spec` adds that from a halted world nothing changes (`Spec.EventPreH`,
`fullEventSpec`), and `f.post : ∀ oracle h x…, P → ∃ evs, …` is about a run from the world
`⟨h, false⟩` (`Spec.runE_of_triple`). The conjuncts of `E` that name no events are its state part
`S`, which `f.halt` proves of a run from a halted world, so `f.spec` states `P → S` of the result
there (`Spec.EventPreS`) and a caller keeps a root invariant past a callee that may have exited.
When `f.halt` is not proved automatically, the contract from live worlds is kept as `f.live` until
`mp prove f.halt` adds `f.spec`. The design is in doc/phases/ensures-events.md.

The specification is proved automatically with `vcgen [f]`, which uses the specifications of the
callees that have one and unfolds the others, followed by `grind`. Without a loop, `vcgen` drops a
branch that the facts of its path rule out, and each condition left is proved by `grind` with
only the facts that matter to it (`mp_small`). When that fails, because a loop
needs an invariant or a fact needs a lemma, the goal is left as `f.SpecGoal` with a message, for
`mp prove f.spec := …`, as for `f.safe`. The option `mp.autoSpec false` skips the attempt.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta Std.WP

section
open Lean.Elab.Tactic

/-! ## Small goals

A verification condition after `vcgen`, or a goal left by `mp_safe`, holds every fact gathered on
its path: the `requires`, the branch conditions taken and each callee's contract. Most of them do
not matter to its target, and `grind` slows down with each one it is given, so the tactics below
give `grind` a goal with only the facts that share a variable with the target, and they prove a
goal that recurs, as the same condition does on many paths, once. -/

/-- The variables and hypotheses of the local context that matter to the target of `g`: the free
variables of the target, the hypotheses that mention one of them, and so on until nothing is added,
together with the hypotheses that mention no free variable. Each variable that is kept also keeps
the variables of its type. -/
def relevantFVars (g : MVarId) : MetaM (Std.HashSet FVarId) := g.withContext do
  let lctx ← getLCtx
  let fvarsOf (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
  let mut rel : Std.HashSet FVarId := {}
  let mut todo := fvarsOf (← instantiateMVars (← g.getType))
  let mut decls : Array (LocalDecl × Array FVarId × Bool) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let fvs := fvarsOf ty ++ (d.value?.map fvarsOf).getD #[]
    let prop ← isProp ty
    if prop && fvs.isEmpty then todo := todo.push d.fvarId
    decls := decls.push (d, fvs, prop)
  let mut changed := true
  while changed do
    changed := false
    while !todo.isEmpty do
      let f := todo.back!
      todo := todo.pop
      if rel.contains f then continue
      rel := rel.insert f
      changed := true
      if let some (_, fvs, _) := decls.find? (·.1.fvarId == f) then todo := todo ++ fvs
    for (d, fvs, prop) in decls do
      if prop && !rel.contains d.fvarId && fvs.any rel.contains then todo := todo.push d.fvarId
  return rel

/-- `g` with the hypotheses that do not matter to its target cleared (`relevantFVars`), and whether
any was. -/
def smallGoal (g : MVarId) : MetaM (MVarId × Bool) := g.withContext do
  let rel ← relevantFVars g
  let drop := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || rel.contains d.fvarId then acc else acc.push d.fvarId
  if drop.isEmpty then return (g, false)
  let (g', cleared) ← g.tryClearMany' drop
  return (g', !cleared.isEmpty)

/-- `g` as one closed statement `∀ x…, t` over its local context, which is the key under which its
proof is remembered, with the variables `x…`. It is `none` when the statement has a metavariable,
a variable that is an implementation detail, or the context a `let` variable. -/
def goalStatement (g : MVarId) : MetaM (Option (Expr × Array Expr)) := g.withContext do
  -- A `let` variable is not a binder that an argument fills.
  if (← getLCtx).any fun d => !d.isImplementationDetail && d.value?.isSome then return none
  let xs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr
  let st ← instantiateMVars (← mkForallFVars xs (← instantiateMVars (← g.getType)))
  if st.hasMVar || st.hasFVar then return none
  return some (st, xs)

/-- Run `tac` on the goal `g`, and say whether it closed it. The tactic runs without error
recovery, which would otherwise log the error of a step such as `omega` in `simp <;> omega` and
close its goal with a placeholder, and a proof that still contains a placeholder does not
count. -/
def closesBy (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  try
    let rest ← Elab.Term.withoutErrToSorry <| Elab.Tactic.run g (withoutRecover (evalTactic tac))
    pure (rest.isEmpty && !(← instantiateMVars (.mvar g)).hasSorry)
  catch _ => pure false

/-- A procedure that tries to prove a goal and says whether it did; on failure the goal is left
as it was. -/
abbrev Closer := MVarId → TacticM Bool

/-- `grind [lemmas]` as a `Closer`. The lemmas are elaborated once, and so are `grind`'s other
parameters, for all the goals it runs on. -/
def grindCloser (ps : Array (TSyntax ``Lean.Parser.Tactic.grindParam)) : TacticM Closer := do
  let m ← mkFreshExprMVar (mkConst ``True)
  let params ← Lean.Elab.Tactic.mkGrindParams {} false ps m.mvarId!
  return fun g => do
    let s ← saveState
    let ok ← try
        Grind.withProtectedMCtx params.config g fun g' => do
          return !(← Grind.main g' params).hasFailed
      catch _ => pure false
    unless ok do s.restore
    return ok

/-- The closed statement `st` as an auxiliary theorem with the proof `prf`, applied to its
universe parameters. `mkAuxTheorem` first abstracts the free variables of the proof, whose
traversal costs more than the proof's check when the proof is large, so a closed proof skips
it. -/
def auxTheorem (st prf : Expr) : MetaM Expr := do
  if st.hasFVar || st.hasMVar || prf.hasFVar || prf.hasMVar then return ← mkAuxTheorem st prf
  let ps := ((collectLevelParams {} st).collect prf).params
  let n ← mkAuxLemma ps.toList st prf
  return mkConst n (ps.toList.map mkLevelParam)

/-- Prove the closed statement `st` by `close`, outside any local context, as an auxiliary
theorem, so that the goals that need it share one proof that the kernel checks once. -/
def proveStatement (st : Expr) (n : Nat) (close : Closer) : TacticM (Option Expr) := do
  let m ← withLCtx {} {} (mkFreshExprMVar st)
  let (_, g) ← m.mvarId!.introNP n
  unless ← close g do return none
  let prf ← instantiateMVars m
  if prf.hasMVar || prf.hasSyntheticSorry then return none
  some <$> auxTheorem st prf

/-- Whether `e` is the value of a call of an `mp def`, `(g a…).run` or `(g oracle a…).run w`. -/
def isCallRun (env : Environment) (e : Expr) : Bool :=
  let isFn (f : Expr) : Bool := match f.getAppFn.constName? with
    | some c => match lookupEntry env c with | some (.fn _) => true | _ => false
    | none => false
  !e.hasLooseBVars && ((e.isAppOfArity ``Id.run 2 && isFn (e.getArg! 1)) ||
    (e.isAppOfArity ``StateT.run 6 && isFn (e.getArg! 4)))

/-- Take apart every variable among `xs` whose type is a pair, and the pairs inside it. -/
partial def splitPairs (g : MVarId) : List FVarId → MetaM MVarId
  | [] => pure g
  | x :: rest => g.withContext do
    if (← whnfD (← x.getType)).isAppOfArity ``Prod 2 then
      let #[sg] ← g.cases x | return g
      splitPairs sg.mvarId (sg.fields.toList.filterMap (·.fvarId?) ++ rest)
    else splitPairs g rest

/-- The goal `g` with each call's value replaced by a variable, which is taken apart into the
components of its pairs, then the pairs reduced and the variables defined by an equation
substituted. A chain of calls whose contracts state their results as equations becomes one term,
`v + 1 + 1` for two calls that each add one. It is `none` when this closes the goal. -/
def prepareSmall (g : MVarId) : TacticM (Option MVarId) := do
  let env ← getEnv
  let g ← g.withContext do
    let hyps := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId
    let calls ← IO.mkRef (#[] : Array Expr)
    for t in #[← g.getType] ++ (← hyps.mapM (·.getType)) do
      (← instantiateMVars t).forEachWhere (isCallRun env) fun x =>
        calls.modify fun cs => if cs.contains x then cs else cs.push x
    -- The outer calls first, so that a call's value in the argument of another stays in the
    -- variable of the outer call, as the argument of that call's contract.
    let calls := (← calls.get).qsort fun a b => a.approxDepth > b.approxDepth
    let mut g := g
    for e in calls do
      try
        let hyps := (← g.getDecl).lctx.foldl (init := #[]) fun acc d =>
          if d.isImplementationDetail then acc else acc.push d.fvarId
        let (_, xs, g') ← g.generalizeHyp #[{ expr := e, xName? := `r }] hyps
        g ← splitPairs g' xs.toList
      catch _ => pure ()
    return g
  let prep ← `(tactic| ((try simp only [Id.run] at *); (try subst_vars)))
  let rest ← try Elab.Term.withoutErrToSorry <| Elab.Tactic.run g (evalTactic prep)
    catch _ => pure [g]
  return rest.head?

/-- Prove the goal `g` by `close` with a small context. The facts that do not matter to the target
are cleared, and a goal whose statement was proved before, as the `requires` of one call is in
every goal after the call, is closed by that proof. Otherwise each call's value becomes a
variable and variables defined by an equation are substituted (`prepareSmall`), the facts that do
not matter are cleared again, and `close` proves what is left, whose proof is kept for the
statements before and after this preparation. With `full`, when `close` fails on the small goal it
runs on the goal as it was, since a fact about a call that is lost in a variable or a
contradiction among the cleared facts may close it. On failure the goal is left as it was. -/
def closeSmall (g : MVarId) (close : Closer)
    (cache : IO.Ref (Std.HashMap Expr Expr)) (full := true) : TacticM Bool := do
  let s ← saveState
  let (g0, _) ← smallGoal g
  let key? ← goalStatement g0
  if let some (st, xs) := key? then
    if let some p := (← cache.get)[st]? then
      g0.assign (mkAppN p xs)
      return true
  -- Whether the goal was proved, and whether the goal tried differs from `g`.
  let (closed, changed) ← do
    let some g1 ← prepareSmall g0 | pure (true, true)
    let (g2, _) ← smallGoal g1
    let size (g : MVarId) : MetaM Nat := return (← g.getDecl).lctx.foldl (fun n _ => n + 1) 0
    let changed := (← instantiateMVars (← g2.getType)) != (← instantiateMVars (← g.getType)) ||
      (← size g2) != (← size g)
    match ← goalStatement g2 with
    | some (st, xs) =>
      if let some p := (← cache.get)[st]? then
        g2.assign (mkAppN p xs)
        pure (true, changed)
      else if let some p ← proveStatement st xs.size close then
        cache.modify (·.insert st p)
        g2.assign (mkAppN p xs)
        pure (true, changed)
      else pure (false, changed)
    | none => pure (← close g2, changed)
  if closed then
    -- The proof is kept for the statement before the preparation too.
    if let some (st, xs) := key? then
      let prf ← instantiateMVars (← g0.withContext do mkLambdaFVars xs (mkMVar g0))
      unless prf.hasMVar || prf.hasFVar do
        let p ← auxTheorem st prf
        cache.modify (·.insert st p)
    return true
  s.restore
  if full && changed then
    if ← close g then return true
    s.restore
  return false

/-- `mp_small [lemmas]` proves each goal by `grind [lemmas]` with a small context (`closeSmall`),
and leaves those it does not prove as they were. `mp_small only [lemmas]` does not try again with
all the facts of a goal. -/
syntax (name := mpSmall) "mp_small" (&" only")? (" [" Lean.Parser.Tactic.grindParam,* "]")? : tactic

@[tactic mpSmall] def evalMpSmall : Tactic := fun stx => do
  let ps : Array (TSyntax ``Lean.Parser.Tactic.grindParam) :=
    if stx[2].isNone then #[] else stx[2][1].getSepArgs.map (⟨·⟩)
  let close ← grindCloser ps
  let cache ← IO.mkRef {}
  let mut left := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    unless ← closeSmall g close cache (full := stx[1].isNone) do left := left.push g
  setGoals left.toList

end

/-- Whether one of the definitions `ns` that `vcgen` unfolds has a loop, whose invariant is open
while `vcgen` runs. -/
def unfoldsLoop (env : Environment) (ns : Array Name) : Bool :=
  ns.any fun n => ((env.find? n).bind (·.value?)).any (·.getUsedConstants.contains ``forIn)

/-- The branches (`if` or `match`) of the normal form `f`, and its calls of the constants that
satisfy `p`, each application counted once at the head of its spine. -/
def branchesAndCalls (env : Environment) (f : Name) (p : Name → Bool) : Nat × Nat := Id.run do
  let some v := (env.find? f).bind (·.value?) | return (0, 0)
  let mut branches := 0
  let mut calls := 0
  let mut todo := [v]
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    let e :: rest := todo | break
    todo := rest
    match e with
    | .app .. =>
      let fn := e.getAppFn
      if let some c := fn.constName? then
        if c == ``ite || c == ``dite || isMatcherCore env c then branches := branches + 1
        else if p c then calls := calls + 1
      else todo := fn :: todo
      todo := e.getAppArgs.toList ++ todo
    | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: todo
    | .letE _ t x b _ => todo := t :: x :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return (branches, calls)

/-- Whether the constant `c` is an `mp def` other than `f`. -/
def isCallee (env : Environment) (f c : Name) : Bool :=
  c != f && match lookupEntry env c with
    | some (.fn _) => true
    | _ => false

/-- Whether the normal form `f` has six or more branches or eight or more calls of `mp def`s, the
size from which the automatic attempts at its contract and obligations take the paths that scale:
dropping the branches ruled out on the way, proving each condition with a small context and
threading the callees' contracts through the calls. A smaller function keeps the plain path,
which costs less when there are few conditions. -/
def isLarge (env : Environment) (f : Name) : Bool :=
  let (branches, calls) := branchesAndCalls env f (isCallee env f)
  branches ≥ 6 || calls ≥ 8

/-- Whether the normal form `f` has eight or more calls of `mp def`s, the size from which the
automatic attempts at its obligations thread the callees' contracts through the calls. Branches
alone do not count, since the obligations are split by branch anyway. -/
def hasManyCalls (env : Environment) (f : Name) : Bool :=
  (branchesAndCalls env f (isCallee env f)).2 ≥ 8

/-- `mp def f (x : T) (p : &mut S) requires P ensures Q : R := body` defines a function with a
contract, where `Q` is stated over the parameters, `result`, and `p'`, the final value of `p`. It
generates `f.spec` and `f.post` besides what `mp def` generates. -/
syntax (name := mpDefEns) (docComment)? mpKw "def " ident (ppSpace mpBinder)*
  (&" requires " term)? " ensures " term " : " term " := " term : command

/-- `mp def inline f … ensures Q : R := body`, the contract form of `mp def inline`. -/
syntax (name := mpDefEnsInline) (docComment)? mpKw "def " &"inline " ident (ppSpace mpBinder)*
  (&" requires " term)? " ensures " term " : " term " := " term : command

@[command_elab mpDefEnsInline] def elabMpDefEnsInline : Lean.Elab.Command.CommandElab :=
  elabInlineAs ``mpDefEns

register_option mp.autoSpec : Bool := {
  defValue := true
  descr := "`mp def … ensures` tries to prove the contract (`f.spec`) with `vcgen` and `grind`; \
    when false only `f.SpecGoal` is defined, for `mp prove f.spec`"
}

/-- The type of `f.spec`. The parameters and the `requires` are those of `f.SafeGoal`. -/
def contractOf (info : FnInfo) (ens : Syntax) : TermElabM Expr := do
  let some goalTy := ((← getEnv).find? (info.declName ++ `SafeGoal)).bind (·.value?)
    | throwError "`{info.declName}` has no `SafeGoal`"
  -- A generic function is taken at the variables in scope.
  let gvs ← genVarsRef.get
  let goalTy := goalTy.beta gvs
  let info := if info.nGen > 0 then info.instantiate gvs else info
  let n := info.params.size
  forallTelescope goalTy fun ys _ => do
    let xs := ys.extract 2 (2 + n)
    let R ← match ys[2 + n]? with
      | some h => if (← h.fvarId!.getUserName) == `hwf then pure (Lean.mkConst ``True) else inferType h
      | none => pure (mkConst ``True)
    let fArgs := if info.isPure then xs else #[ys[0]!] ++ xs
    let prog := mkAppN (← gc info.declName) fArgs
    let α := (← inferType prog).appArg!
    let muts := info.params.toList.filterMap fun (x, t, m) =>
      if m == .mut then some (Name.mkSimple (x.toString ++ "'"), t.carrier) else none
    withLocalDeclD `result info.ret.carrier fun res =>
    withLocalDeclsDND muts.toArray fun outs =>
    -- An effectful function's `ensures` may also name the history before the call, the events
    -- it appends and whether it ends halted.
    let evNames := if info.isPure then #[] else
      #[(`history, mkApp (mkConst ``List [.zero]) (mkConst ``Event)),
        (`events, mkApp (mkConst ``List [.zero]) (mkConst ``Event)), (`exited, mkConst ``Bool)]
    withLocalDeclsDND evNames fun evs => do
      let Q ← elabContract ens (facts := #[R])
      withLocalDeclD `r α fun r => do
        -- `r = (result, (pₖ', … (p₁', ())))`, which holds the final values of the `&mut`
        -- parameters in context order, last parameter first.
        let resE ← if info.isRef then mkAppM ``Prod.fst #[r] else pure r
        let mut tup ← if info.isRef then mkAppM ``Prod.snd #[r] else pure r
        let mut vals : Array Expr := #[]
        for _ in muts do
          vals := vals.push (← mkAppM ``Prod.fst #[tup])
          tup ← mkAppM ``Prod.snd #[tup]
        let Qr := Q.replaceFVars (#[res] ++ outs) (#[resE] ++ vals.reverse)
        let (RS, progS) := (← exprToSyntax R, ← exprToSyntax prog)
        if evs.any (Q.containsFVar ·.fvarId!) then
          -- An event contract: `∀ Q, ⦃Spec.EventPre R E Q⦄ f oracle x… ⦃Q⦄`, unfolded.
          let ES ← exprToSyntax (← mkLambdaFVars (#[r] ++ evs) Qr)
          let tri ← `(∀ Q : $(← exprToSyntax α) → Millipede.World → Prop,
            ⦃fun w => $RS ∧ w.halted = false ∧
              ∀ r evs e, $ES r w.events evs e → Q r ⟨w.events ++ evs, e⟩⦄ $progS ⦃Q⦄)
          let tri ← elabTermEnsuringType tri (mkSort .zero)
          synthesizeSyntheticMVarsNoPostponing
          return ← mkForallFVars fArgs (← Core.betaReduce (← instantiateMVars tri))
        let post ← mkLambdaFVars #[r] Qr
        let postS ← exprToSyntax post
        let tri ← if info.isPure then `(⦃$RS⦄ $progS ⦃$postS⦄)
          else `(⦃fun _ => $RS⦄ $progS ⦃fun r _ => $postS r⦄)
        let tri ← elabTermEnsuringType tri (mkSort .zero)
        synthesizeSyntheticMVarsNoPostponing
        mkForallFVars fArgs (← instantiateMVars tri)

/-- The parts of an event contract `⦃fun w => R ∧ w.halted = false ∧ ∀ r evs e, E' → …⦄ prog ⦃Q⦄`,
or of the form of `f.spec`, `⦃fun w => (w.halted = false → R ∧ ∀ r evs e, E' → …) ∧ …⦄ prog ⦃Q⦄`,
under the binder `Q`: the program, the `requires` `R`, and `E := fun r h evs e => E'[h/w.events]`.
-/
def eventParts (tri : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let a := tri.getAppArgs
  unless tri.isAppOf ``Std.WP.Triple && a.size ≥ 5 do return none
  let (prog, pre) := (a[a.size - 5]!, a[a.size - 3]!)
  lambdaTelescope pre fun ws body => do
    let #[w] := ws | return none
    let isLive (e : Expr) : Bool := match e.eq? with
      | some (_, lhs, _) => lhs.isAppOfArity ``World.halted 1 && lhs.appArg! == w
      | none => false
    let some (a, rest) := body.and? | return none
    -- The form of `f.spec`, `Spec.EventPreH`, `(w.halted = false → R ∧ imp) ∧ …`, or that of
    -- `f.SpecGoal`, `Spec.EventPre`, `R ∧ w.halted = false ∧ imp`.
    let (R, imp) ← match a with
      | .forallE _ d b _ =>
        if isLive d && !b.hasLooseBVars then
          let some p := b.and? | return none
          pure p
        else pure (a, rest)
      | _ => pure (a, rest)
    let imp ← if R == a then
        let some (live, imp) := rest.and? | return none
        unless isLive live do return none
        pure imp
      else pure imp
    forallBoundedTelescope imp (some 3) fun rs E' => do
      let #[r, evs, e] := rs | return none
      let E' := E'.bindingDomain!
      withLocalDeclD `history (← inferType evs) fun h => do
        let E' := E'.replace fun x =>
          if x.isAppOfArity ``World.events 1 && x.appArg! == w then some h else none
        return some (prog, R, ← mkLambdaFVars #[r, h, evs, e] E')

/-- The parts of an event contract `f.spec`, under its binders, or `none` for another contract. -/
def eventParts' (specTy : Expr) : MetaM (Option (Expr × Expr × Expr)) :=
  forallTelescope specTy fun _ tri => eventParts tri

open Lean.Elab.Tactic in
/-- `mp_history` begins a proof of an event contract whose body has a loop. It introduces the
binders of the goal, and then turns the triple for every postcondition into a triple about the run
from the live world whose history is `history`, under the `requires` (`Spec.eventSpec_of_hist`).
The postcondition is then `∃ evs, w.events = history ++ evs ∧ E`, and a loop invariant can name
`history`, as in `fun done left acc w => w = ⟨history ++ …, false⟩`. -/
elab "mp_history" : tactic => do
  evalTactic (← `(tactic| intros))
  withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (prog, R, E) ← eventParts tgt
    | throwError "mp_history: the goal is not a contract about events"
  let α := (← inferType prog).appArg!
  let lem := mkAppN (mkConst ``Spec.eventSpec_of_hist) #[α, R, prog, E]
  let gs ← (← getMainGoal).apply lem
  replaceMainGoal gs
  evalTactic (← `(tactic| intro $(mkIdent `history):ident _))

open Lean.Elab.Tactic in
/-- `mp_world_branch` takes a branch `X.halted = b → G` of a callee's event contract (the
precondition `Spec.EventPreH`). It introduces the hypothesis and closes the branch when the
hypotheses contradict it, as after a callee that cannot exit; otherwise `G` is left, as after a
callee that may exit. It fails on a goal of another shape. -/
elab "mp_world_branch" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← getMainTarget))
  let .forallE _ d _ _ := tgt | throwError "mp_world_branch: not a branch on the world"
  let some (_, l, _) := d.eq? | throwError "mp_world_branch: not a branch on the world"
  unless l.isAppOfArity ``World.halted 1 do throwError "mp_world_branch: not a branch on the world"
  evalTactic (← `(tactic| (intro hh; first | (exfalso; simp_all; done) | skip)))

/-- The definitions that an event contract names and that are neither functions of the program
nor predicates (which `contractPreds` finds): the calls and events it states, and functions such
as the events of the first `k` iterations of a loop. The automatic attempt unfolds them. They are
the definitions of the current file, and imported ones that state a call or an event (their type
ends in `Call` or `Event`) or a constant such as the bytes of a message, outside Lean's own
library. -/
def contractDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let isDef (n : Name) : MetaM Bool := do
    let some (.defnInfo v) := env.find? n | return false
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if [`Init, `Std, `Lean].contains mod.getRoot then return false
      let ok ← forallTelescopeReducing v.type fun xs b => do
        let b ← whnfR b
        return b.isConstOf ``Call || b.isConstOf ``Event || (xs.isEmpty && !(← isProp b))
      unless ok do return false
    if n.isInternal || isMatcherCore env n || (lookupEntry env n).isSome then return false
    -- A structural recursion is unfolded by its equations, which fire at a constructor; a
    -- well-founded one is not.
    if v.value.getUsedConstants.any (fun c => c == n || (c.isStr && c.getString! == "fix")) then
      return false
    forallTelescopeReducing v.type fun _ b => return !b.isProp
  -- The definitions found are followed, and so are the auxiliary definitions of this file
  -- that a recursion or a `match` compiles to.
  constClosure e.getUsedConstants.toList (fuel := 1024) fun c => do
    let isAux := (env.getModuleIdxFor? c).isNone && (c.isInternal || isMatcherCore env c)
    if ← isDef c then pure (true, valueConsts env c)
    else if isAux then pure (false, valueConsts env c)
    else pure (false, #[])

/-- The conjuncts of `e`. -/
partial def eventConjuncts (e : Expr) : List Expr := match e.and? with
  | some (a, b) => eventConjuncts a ++ eventConjuncts b
  | none => [e]

/-- The default loop invariant of an event contract `events = t ∧ …` of a function whose loops run
over `upto N`: the events so far are `t` with the bound `N` replaced by the number of iterations
done. For each such `N` that `t` names it gives `fun oracle x… history k => t[N := k]`, closed, for
the invariant `fun done _ _ w => w = ⟨history ++ lam oracle x… history done.length, false⟩`.
-/
def eventLoopInvariants (declName : Name) (specTy : Expr) : MetaM (Array Expr) := do
  let some v := ((← getEnv).find? declName).bind (·.value?) | return #[]
  -- The bounds of the loops.
  let mut bounds : Array Nat := #[]
  let ups := collectApps v ``upto
  for u in ups do
    if let some n ← evalNat (u.getArg! 0) then
      unless bounds.contains n do bounds := bounds.push n
  if bounds.isEmpty then return #[]
  forallTelescope specTy fun args tri => do
    let some (_, _, E) ← eventParts tri | return #[]
    let fArgs := args.pop
    lambdaTelescope E fun rs body => do
      let #[r, h, evs, e] := rs | return #[]
      let rhs (c : Expr) : Option Expr := match c.eq? with
        | some (_, l, t) => if l == evs then some t else none
        | none => none
      let some t := (eventConjuncts body).findSome? rhs | return #[]
      if t.containsFVar r.fvarId! || t.containsFVar e.fvarId! then return #[]
      let mut out := #[]
      for n in bounds do
        let lam ← withLocalDeclD `k (Lean.mkConst ``Nat) fun k => do
          let t' ← Meta.transform t (pre := fun x => do
            if x.isAppOfArity ``OfNat.ofNat 3 && x.getArg! 0 == Lean.mkConst ``Nat then
              if (← evalNat x) == some n then return .done k
            return .continue)
          if t' == t then return none
          return some (← mkLambdaFVars (fArgs ++ #[h, k]) t')
        if let some l := lam then out := out.push l
      return out
where
  -- The applications of `c` in `e`.
  collectApps (e : Expr) (c : Name) : Array Expr := Id.run do
    let mut acc := #[]
    let mut todo := [e]
    let mut fuel := 100000
    while fuel > 0 do
      fuel := fuel - 1
      let x :: rest := todo | break
      todo := rest
      if x.isAppOfArity c 1 then acc := acc.push x
      match x with
      | .app f a => todo := f :: a :: todo
      | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: todo
      | .letE _ t v b _ => todo := t :: v :: b :: todo
      | .mdata _ b | .proj _ _ b => todo := b :: todo
      | _ => pure ()
    return acc

/-- `f.post` of an event contract and its proof as a function of the proof of `f.spec`:
`∀ oracle h x…, R → ∃ evs, ((f oracle x…).run ⟨h, false⟩).2.events = h ++ evs ∧ E …`, by
`Spec.runE_of_triple`. `none` for a contract that is not about events. -/
def postOfEventSpec (specTy : Expr) : TermElabM (Option (Expr × Expr)) :=
  forallTelescope specTy fun args tri => do
    let some (prog, R, E) ← eventParts tri | return none
    let fArgs := args.pop
    let α := (← inferType prog).appArg!
    withLocalDeclD `h (mkApp (mkConst ``List [.zero]) (mkConst ``Event)) fun h =>
    withLocalDeclD `hs specTy fun hs => withLocalDeclD `hr R fun hr => do
      let hasReq := !R.isConstOf ``True
      let hp := if hasReq then hr else mkConst ``True.intro
      let prf := mkAppN (mkConst ``Spec.runE_of_triple) #[α, R, prog, E, mkAppN hs fArgs, hp, h]
      let concl ← Core.betaReduce (← instantiateMVars (← inferType prf))
      let binders := #[fArgs[0]!, h] ++ fArgs.extract 1 fArgs.size ++ (if hasReq then #[hr] else #[])
      return some (← mkForallFVars binders concl,
        ← mkLambdaFVars #[hs] (← mkLambdaFVars binders prf))

/-- `f.post` and its proof as a function of the proof of `f.spec`, from the type of `f.spec`. -/
def postOfSpec (info : FnInfo) (specTy : Expr) : TermElabM (Expr × Expr) := do
  if let some r ← postOfEventSpec specTy then return r
  forallTelescope specTy fun fArgs tri => do
    let a := tri.getAppArgs
    let (prog, pre, post) := (a[a.size - 5]!, a[a.size - 3]!, a[a.size - 2]!)
    let xs := if info.isPure then fArgs else fArgs.extract 1 fArgs.size
    withLocalDeclD `w (mkConst ``World) fun w => do
      let (R, Q) ← if info.isPure then pure (pre, post) else do
        pure ((mkApp pre w).headBeta, ← withLocalDeclD `r (← inferType post).bindingDomain! fun r =>
          do mkLambdaFVars #[r] (mkApp2 post r w).headBeta)
      let val ← if info.isPure then mkAppM ``Id.run #[prog]
        else do mkAppM ``Prod.fst #[← mkAppM ``StateT.run #[prog, w]]
      let concl := (Q.beta #[val]).headBeta
      let binders := if info.isPure then xs else #[fArgs[0]!, w] ++ xs
      let hasReq := !R.isConstOf ``True
      withLocalDeclD `hs specTy fun hs => withLocalDeclD `h R fun h => do
        let hApp := mkAppN hs fArgs
        let prf ← if info.isPure then mkAppM ``Spec.run_of_triple #[hApp, h]
          else mkAppM ``Spec.runM_of_triple #[hApp, h, w]
        let prf := if hasReq then prf else prf.replaceFVar h (mkConst ``True.intro)
        let hb := if hasReq then #[h] else #[]
        return (← mkForallFVars (binders ++ hb) concl,
          ← mkLambdaFVars #[hs] (← mkLambdaFVars (binders ++ hb) prf))

/-- The `mp def`s that a normal form calls, which are the constants of its value that are
registered functions. -/
def calleesOf (declName : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let some v := (env.find? declName).bind (·.value?) | return #[]
  return v.getUsedConstants.filter fun c =>
    c != declName && (match lookupEntry env c with | some (.fn _) => true | _ => false)

/-- The conjuncts of an event relation `E = fun r h evs e => …` that name none of `h`, `evs` and
`e`, as `fun r => S`: the state part of the contract, which `f.spec` also states from a halted
world. `none` when every conjunct names the events. -/
def statePart (E : Expr) : MetaM (Option Expr) :=
  lambdaTelescope E fun xs body => do
    let #[r, h, evs, e] := xs | return none
    let cs := (eventConjuncts body).filter fun c =>
      !(c.containsFVar h.fvarId! || c.containsFVar evs.fvarId! || c.containsFVar e.fvarId!)
    let some last := cs.getLast? | return none
    mkLambdaFVars #[r] (cs.dropLast.foldr (mkApp2 (mkConst ``And)) last)

/-- The goal `f.HaltGoal` of an event contract with a state part `S` (`statePart`):
`∀ oracle x…, ⦃fun w => R ∧ w.halted = true⦄ f oracle x… ⦃fun r _ => S r⦄`, that `S` holds of the
result of a run from a halted world. `none` for another contract. -/
def haltGoalOf (specTy : Expr) : TermElabM (Option Expr) :=
  forallTelescope specTy fun args tri => do
    let some (prog, R, E) ← eventParts tri | return none
    let some S ← statePart E | return none
    let (RS, progS, SS) := (← exprToSyntax R, ← exprToSyntax prog, ← exprToSyntax S)
    let tri ← `(⦃fun w => $RS ∧ w.halted = true⦄ $progS ⦃fun r _ => $SS r⦄)
    let tri ← elabTermEnsuringType tri (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    return some (← mkForallFVars args.pop (← Core.betaReduce (← instantiateMVars tri)))

/-- The automatic attempt at `f.HaltGoal`. From a halted world a callee's event contract gives
only its state part, and the live branch of each callee's contract is closed by the halted
world, so `vcgen` steps through the calls as for an event contract and `grind` proves `S`. -/
def haltTac (declName : Name) (goal : Expr) : TermElabM Syntax := do
  let env ← getEnv
  let unfold := (← calleesOf declName).filter fun g => !env.contains (g ++ `spec)
  let ids ← (#[declName] ++ unfold).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let preds ← (← contractPreds goal).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
  let defs ← #[``World.call, ``World.ask].mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let vc ← `(tactic| repeat' (first | (refine ⟨?_, ?_⟩) | mp_world_branch | intro _ |
    ((try simp only [binderNameHint]); vcgen [$ids,*])))
  let fin ← `(tactic| first | grind [$preds,*] | (simp_all [$defs,*]; done) |
    (simp_all [$defs,*]; grind [$preds,*]))
  `(tactic| (intros; vcgen [$ids,*]; all_goals ($vc:tactic); all_goals ($fin:tactic)))

/-- The `f.spec` of an event contract, which holds from every world, and its proof, from the
contract from live worlds `specTy` (the goal `f.SpecGoal`) and its proof `prf`. Without a state
part the precondition is `Spec.EventPreH`, unfolded, by `Spec.eventSpecH` with `f.exp_denote` and
`Exp.denote_halted`; with a state part `S` it is `Spec.EventPreS`, by `Spec.eventSpecS` with the
proof `halt` of `f.HaltGoal`. `none` for another contract, or a function without `f.exp_denote`. -/
def fullEventSpec (declName : Name) (specTy prf : Expr) (halt : Option Expr) :
    TermElabM (Option (Expr × Expr)) := do
  unless (← getEnv).contains (declName ++ `exp_denote) do return none
  forallTelescope specTy fun args tri => do
    let some (prog, R, E) ← eventParts tri | return none
    let fArgs := args.pop
    let α := (← inferType prog).appArg!
    -- From a halted world the run changes nothing.
    let hhTy ← withLocalDeclD `w (mkConst ``World) fun w => do
      let hw ← mkEq (mkApp (mkConst ``World.halted) w) (mkConst ``Bool.true)
      let concl ← mkEq (← mkAppM ``Prod.snd #[← mkAppM ``StateT.run #[prog, w]]) w
      mkForallFVars #[w] (← mkArrow hw concl)
    let den := mkCIdent (declName ++ `exp_denote)
    let tac ← `(tactic| (intro w hw; rw [← $den:ident]; exact Millipede.Exp.denote_halted _ Millipede.FEnv.halts_nil _ _ _ hw))
    let some hh ← tryProve hhTy tac | return none
    let (prfH, pre) ← match halt, ← statePart E with
      | some hp, some S => pure (mkAppN (mkConst ``Spec.eventSpecS)
          #[α, R, prog, E, S, mkAppN prf fArgs, hh, mkAppN hp fArgs, args.back!], ``Spec.EventPreS)
      | _, _ => pure (mkAppN (mkConst ``Spec.eventSpecH)
          #[α, R, prog, E, mkAppN prf fArgs, hh, args.back!], ``Spec.EventPreH)
    let ty ← deltaExpand (← inferType prfH) (· == pre)
    let ty ← Core.betaReduce (← instantiateMVars ty)
    return some (← mkForallFVars args ty, ← mkLambdaFVars args prfH)

/-- The proof of `f.HaltGoal` for an event contract with a state part: `f.halt`, proved now
automatically when it is not yet. When the attempt fails, the contract from live worlds is kept
as `f.live`, the goal is left as `f.HaltGoal` for `mp prove f.halt := …`, and the result is
`none`. `some none` for a contract without a state part. -/
def haltProof (info : FnInfo) (specTy prf : Expr) : TermElabM (Option (Option Expr)) := do
  let declName := info.declName
  let some hg ← haltGoalOf specTy | return some none
  if (← getEnv).contains (declName ++ `halt) then return some (some (← gc (declName ++ `halt)))
  let opts ← getOptions
  let res ← if !mp.autoSpec.get opts then pure (.error "") else
    withCurrHeartbeats <| withTheReader Core.Context
      (fun c => { c with maxHeartbeats := mp.autoSafe.maxHeartbeats.get opts * 1000 }) <|
      tryProveE hg (← haltTac declName hg)
  match res with
  | .ok p =>
    addThm (declName ++ `halt) hg p
    addDocStringCore (declName ++ `halt) "The conjuncts of the contract that name no events \
      hold of a run from a halted world."
    return some (some (← gc (declName ++ `halt)))
  | .error left =>
    let short := declName.componentsRev.head!
    addDef (declName ++ `HaltGoal) (mkSort .zero) hg (compile := false)
    addDocStringCore (declName ++ `HaltGoal) s!"The conjuncts of the contract of `{short}` that \
      name no events, from a halted world."
    unless (← getEnv).contains (declName ++ `SpecGoal) do
      addDef (declName ++ `SpecGoal) (mkSort .zero) specTy (compile := false)
    addThm (declName ++ `live) specTy prf
    addDocStringCore (declName ++ `live) s!"The contract of `{short}` from live worlds."
    let left := if left.isEmpty then "" else s!"; left:\n{left}"
    logInfo m!"the contract of `{short}` holds from live worlds, but the conjuncts that name no \
      events were not proved of a run from a halted world, which a caller needs after a callee \
      that may have exited; prove them with `mp prove {short}.halt := …` (the goal is \
      `{short}.HaltGoal`){left}"
    return none

/-- Add `f.spec`, tagged `@[spec]`, and `f.post`. For an event contract, `f.spec` holds from every
world (`fullEventSpec`), and `f.post` is derived from it through `Spec.eventSpec_live` or
`Spec.eventSpecS_live`. It returns `false`, and adds nothing, when the state part of an event
contract is left to prove (`haltProof`). -/
def addContractDecls (info : FnInfo) (specTy prf : Expr) : TermElabM Bool := do
  let declName := info.declName
  let short := declName.componentsRev.head!
  let some halt ← haltProof info specTy prf | return false
  let (postTy, postPrf) ← postOfSpec info specTy
  let full ← fullEventSpec declName specTy prf halt
  let (ty, p) := full.getD (specTy, prf)
  addThm (declName ++ `spec) ty p
  addDocStringCore (declName ++ `spec) s!"The contract of `{short}`: under its `requires`, its \
    `ensures` holds (a `vcgen` specification)."
  let spec ← gc (declName ++ `spec)
  -- `f.post` cites `f.spec`, at the contract from live worlds.
  let live ← if full.isNone then pure spec else
    forallTelescope specTy fun args tri => do
      let some (prog, R, E) ← eventParts tri | return spec
      let α := (← inferType prog).appArg!
      match halt, ← statePart E with
      | some _, some S => mkLambdaFVars args.pop (mkAppN (mkConst ``Spec.eventSpecS_live)
          #[α, R, prog, E, S, mkAppN spec args.pop])
      | _, _ => mkLambdaFVars args.pop (mkAppN (mkConst ``Spec.eventSpec_live)
          #[α, R, prog, E, mkAppN spec args.pop])
  addThm (declName ++ `post) postTy (postPrf.beta #[live])
  addDocStringCore (declName ++ `post) s!"The contract of `{short}` as a fact about its value."
  return true

/-- Rejects a parameter of an `mp def … ensures` whose name `ensures` gives a meaning to: `result`,
the names of the events, and the primed name of a `&mut` parameter. -/
def checkEnsuresParams (stx : Syntax) : CommandElabM Unit := do
  let ps := stx[4].getArgs.flatMap fun b => b[1].getArgs.map (·, b[3].getKind == ``mpRefMut)
  for (x, _) in ps do
    if x.getId == `result then
      throwErrorAt x "a function with `ensures` cannot have a parameter named `result`: in \
        `ensures`, `result` is the value returned"
    -- In the `ensures` of a function that makes calls, these name the events.
    if [`history, `events, `exited].contains x.getId then
      throwErrorAt x "a function with `ensures` cannot have a parameter named `{x.getId}`: in \
        the `ensures` of a function that makes calls, `history` is the events before the call, \
        `events` the events it appends and `exited` whether it ends by `exit`"
    if let some (y, _) := ps.find? fun (y, m) => m && x.getId == Name.mkSimple (y.getId.toString ++ "'") then
      throwErrorAt x "a function with `ensures` cannot have a parameter named `{x.getId}`: in \
        `ensures`, `{x.getId}` is the final value of the `&mut` parameter `{y.getId}`"

/-- Tries to prove the contract `specTy` of `declName` automatically: with `vcgen` and `grind`, then
`mp_auto`, then for a large function the path-pruning generator. An event contract over a loop goes
to `mp_auto` with the loop invariants of `eventLoopInvariants`. Returns the proof, or the goal left
by the last attempt (empty when `mp.autoSpec` is off). -/
def ensuresAutoProof (declName : Name) (info : FnInfo) (specTy : Expr) (eventLoop : Bool) :
    TermElabM (Except String Expr) := do
  let opts ← getOptions
  if !mp.autoSpec.get opts then return .error ""
  let env ← getEnv
  let unfold := (← calleesOf declName).filter fun g => !env.contains (g ++ `spec)
  let ids ← (#[declName] ++ unfold).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let preds ← (← contractPreds specTy).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
  let tac ← if (← eventParts' specTy).isNone then
      `(tactic| (intros; vcgen [$ids,*]; all_goals (try grind [$preds,*])))
    else
      -- An event contract: the worlds are reduced and the events compared with `simp_all`,
      -- unfolding the definitions of this file that `ensures` names, such as a call.
      let defs ← (#[``World.call, ``World.ask, ``Call.event, ``fitOut] ++ (← contractDefs specTy)).mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
      let red ← `(tactic| simp_all [$defs,*])
      -- A callee's event contract leaves the rest of the caller under its binders `r evs e`
      -- in the verification condition, where `vcgen` resumes after `intro`.
      let vc ← `(tactic| repeat' (first | (refine ⟨?_, ?_⟩) | mp_world_branch | intro _ |
        ((try simp only [binderNameHint]); vcgen [$ids,*])))
      let fin ← `(tactic| all_goals (try grind [$preds,*]))
      `(tactic| (intros; vcgen [$ids,*]; all_goals ($vc:tactic); all_goals (try $red:tactic); $fin:tactic))
  let budget := mp.autoSafe.maxHeartbeats.get opts * 1000
  let attempt (tac : Syntax) := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) <|
      tryProveE specTy tac
  -- An event contract over a loop goes to `mp_auto`, which states it from the history
  -- before the call: first with the invariant "the events so far are the contract's events
  -- at the number of iterations done" (`eventLoopInvariants`), then with the contract as the
  -- loop's invariant.
  if eventLoop then do
    let xs : Array Ident := #[mkIdent `oracle] ++ info.params.map fun (x, _, _) => mkIdent x
    let xts : Array Term := xs.map fun x => ⟨x.raw⟩
    -- `history` is the name that `mp_history` introduces, outside this quotation.
    let hist := mkIdent `history
    let mut res : Except String Expr := .error ""
    for lam in ← eventLoopInvariants declName specTy do
      let lamS ← exprToSyntax lam
      -- `mp_auto` is defined later (Auto.lean), so its syntax is built by its kind.
      let v ← `(tactic| vcgen invariants
        · fun done _ _ w => w = ⟨$hist ++ $lamS $xts* $hist done.length, false⟩)
      let some alts := v.raw.find? (·.getKind == ``Lean.Parser.Tactic.invariantAlts)
        | continue
      let auto : Syntax := Syntax.node .none `Millipede.Meta.mpAutoTac
        #[Syntax.atom .none "mp_auto", mkNullNode, mkNullNode #[alts]]
      let tac ← `(tactic| (intro $xs*; $(⟨auto⟩):tactic))
      if let .ok p ← attempt tac then
        res := .ok p
        break
    if res matches .ok _ then pure res else attempt mpAutoSyntax
  else do
  match ← attempt tac with
  | .ok p => pure (.ok p)
  | .error left =>
    -- Then `mp_auto`, with the callees' contracts as facts and the `@[mp_auto]` lemmas.
    match ← attempt mpAutoSyntax with
    | .ok p => pure (.ok p)
    | .error _ =>
    -- Then, for a large function (`isLarge`) without a loop, the conditions are generated
    -- with the facts of each path handed to `grind` as they are gathered, so a branch that
    -- the facts so far rule out is dropped where it splits instead of multiplying the paths
    -- after it, and each condition left is proved with a small context (`mp_small`). A
    -- loop's invariant is still open while `vcgen` runs, so a function with a loop, or that
    -- unfolds a callee with one, is left out. Last, `mp_auto` threads the contracts.
    if (← eventParts' specTy).isSome || unfoldsLoop env (#[declName] ++ unfold) ||
        !isLarge env declName then
      pure (.error left)
    else
    match ← attempt (← `(tactic| (intros; vcgen [$ids,*] with skip; mp_small [$preds,*]))) with
    | .ok p => pure (.ok p)
    | .error _ =>
    match ← attempt mpAutoCallsSyntax with
    | .ok p => pure (.ok p)
    | .error _ => pure (.error left)

/-- Logs that the contract of `declName` was not proved automatically, with the shape of the proof
to write by hand (an event loop and an open loop invariant each get their own hint), and adds the
goal `declName.SpecGoal`. `left` is the goal the last attempt left. -/
def reportUnprovedEnsures (stx : Syntax) (declName : Name) (info : FnInfo) (specTy : Expr)
    (eventLoop : Bool) (left : String) : TermElabM Unit := do
  let opts ← getOptions
  let left := if left.isEmpty then "" else s!"; left:\n{left}"
  let goalName := declName ++ `SpecGoal
  addDef goalName (mkSort .zero) specTy (compile := false)
  addDocStringCore goalName s!"The contract of `{stx[3].getId}` (doc/design/obligations.md)."
  let f := stx[3].getId
  if mp.autoSpec.get opts then
    if eventLoop then
      let xs := ["oracle"] ++ info.params.toList.map fun (x, _, _) => x.toString.replace "." "_"
      logInfoAt stx[3] m!"the contract of `{f}` was not proved automatically: a loop needs \
        an invariant (a fact about the counters done, the counters left, the carried value \
        and the world, true before and after every iteration; the contract at the carried \
        value was tried and is not one). Prove it with\n  mp prove {f}.spec := by\n    \
        intro {" ".intercalate xs}; mp_auto invariants\n    \
        · fun done left acc w => w = ⟨history ++ …, false⟩\n\
        (`history`: the events before the call; the goal is `{f}.SpecGoal`){left}"
    else if (left.splitOn "⊢ ?inv").length > 1 then
      -- A loop invariant is open, so the message says so and gives the proof's shape.
      let xs := (if info.isPure then [] else ["oracle"]) ++
        info.params.toList.map fun (x, _, _) => x.toString.replace "." "_"
      let intro := if xs.isEmpty then "" else s!"intro {" ".intercalate xs}; "
      let env ← getEnv
      let unf := (← calleesOf declName).filter fun g => !env.contains (g ++ `spec)
      let ns ← getCurrNamespace
      let unf := ", ".intercalate ((#[f] ++ unf.map (·.replacePrefix ns .anonymous)).toList.map
        toString)
      logInfoAt stx[3] m!"the contract of `{f}` was not proved automatically: a loop needs \
        an invariant (a fact about the counters done, the counters left and the carried \
        value, true before and after every iteration; the postcondition at the carried value \
        was tried and is not one). Prove it with\n  mp prove {f}.spec := by\n    \
        {intro}vcgen [{unf}] invariants\n    · fun done left acc => …\n    \
        all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›); grind\n\
        (`range_split`: the counter is below the bound; the goal is `{f}.SpecGoal`){left}"
    else
      logInfoAt stx[3] m!"the contract of `{f}` was not proved automatically; prove \
        it with `mp prove {f}.spec := …` (the goal is `{f}.SpecGoal`){left}\
        {keyStackHint left}"

/-- Elaborate `mp def … ensures Q`. -/
@[command_elab mpDefEns] def elabMpDefEns : CommandElab := fun stx => do
  -- The triples are stated with the instances of `Std.WP`, which `open Std.WP` brings in, and
  -- proved with `vcgen`.
  unless (← getOpenDecls).any (fun | .simple ns _ => ns == `Std.WP | _ => false) &&
      (← getOptions).getBool `experimental.vcgen do
    return ← elabCommand (← `(set_option experimental.vcgen true in open Std.WP in $(⟨stx⟩):command))
  -- The contract of cursor parameters and of a `view` result, and the lists of slices.
  let stx ← cursorContract stx
  -- `result` and `p'` name the result and the final value of `&mut p` in `ensures`, so a
  -- parameter of that name would be shadowed.
  checkEnsuresParams stx
  -- The `mp def` without `ensures`.
  let a := stx.getArgs
  let base := Syntax.node stx.getHeadInfo ``mpDef ((a.extract 0 6) ++ (a.extract 8 12))
  ensuresStxRef.set (some stx[7])
  try withGenVars stx (elabMpDefCore base)
  catch e =>
    ensuresStxRef.set none
    failedDefs.modify (·.insert ((← getCurrNamespace) ++ stx[3].getId))
    throw e
  ensuresStxRef.set none
  let declName := (← getCurrNamespace) ++ stx[3].getId
  let some (.fn info) := lookupEntry (← getEnv) declName | return
  unless info.hasNf do
    throwErrorAt stx[6] "`ensures` is about the normal form: `{stx[3].getId}` has none \
      (`mp.normalForm false`)"
  let proved ← withGenVars stx (force := info.nGen > 0) do
    withFnGenVars info do
    let gvs ← genVarsRef.get
    let info := if info.nGen > 0 then info.instantiate gvs else info
    let specTy ← contractOf info stx[7]
    let opts ← getOptions
    let hasLoop := ((← getEnv).find? declName).bind (·.value?) |>.any
      (·.getUsedConstants.contains ``forIn)
    let eventLoop := (← eventParts' specTy).isSome && hasLoop
    let prfE ← ensuresAutoProof declName info specTy eventLoop
    match prfE with
    | .ok prf => withCurrHeartbeats <| addContractDecls info specTy prf
    | .error left =>
      reportUnprovedEnsures stx declName info specTy eventLoop left
      return false
  if proved then
    elabCommand (← `(attribute [spec] $(mkCIdent (declName ++ `spec))))

/-- `mp prove f.spec := proof` proves the contract of `f` when `mp def` could not. -/
def elabMpProveSpec (stx : Syntax) : CommandElabM Unit := do
  let target := stx[3].getId
  let fId := mkIdentFrom stx[3] target.getPrefix
  let some (.fn info) ← withGenVars stx ((resolveEntry fId).run' 0) (force := true)
    | throwErrorAt stx[3] "`{target.getPrefix}` is not an `mp def`"
  let declName := info.declName
  if (← getEnv).contains (declName ++ `spec) then
    throwErrorAt stx[3] "`{declName}.spec` is already proved"
  let some goalTy := ((← getEnv).find? (declName ++ `SpecGoal)).bind (·.value?)
    | throwErrorAt stx[3] "`{declName}` has no contract (`ensures`)"
  -- A generic function is proved under the same `variable`s.
  let ok ← withGenVars stx (force := info.nGen > 0) do
    withFnGenVars info do
    let gvs ← genVarsRef.get
    let info := if info.nGen > 0 then info.instantiate gvs else info
    let goalTy := goalTy.beta gvs
    let prf ← elabTermEnsuringType stx[5] goalTy
    synthesizeSyntheticMVarsNoPostponing
    let prf ← instantiateMVars prf
    if prf.hasMVar || prf.hasSorry then throwErrorAt stx[5] "the proof is incomplete"
    addContractDecls info goalTy prf
  unless ok do return
  elabCommand (← `(attribute [spec] $(mkCIdent (declName ++ `spec))))
  -- When `mp def` could not prove the obligations, the contract's loop invariants are offered to
  -- them, so `f.safe` is tried by `mp_auto` with the same invariants, one text serving both.
  unless info.hasSafe do
    let some alts := stx[5].find? (·.getKind == ``Lean.Parser.Tactic.invariantAlts) | return
    let tac : Syntax := Syntax.node .none `Millipede.Meta.mpAutoTac
      #[Syntax.atom .none "mp_auto", mkNullNode, mkNullNode #[alts]]
    let prf ← `(by $(⟨tac⟩):tactic)
    let safeStx := (stx.setArg 3 (mkIdentFrom stx[3] (target.getPrefix ++ `safe))).setArg 5 prf
    let msgs := (← get).messages
    try
      elabMpProveSafe safeStx
      if !msgs.hasErrors && (← get).messages.hasErrors then throwError "not proved"
      logInfoAt stx[3] m!"`{target.getPrefix}.safe` was proved with the contract's loop invariants"
    catch _ => modify fun st => { st with messages := msgs }

/-- `mp prove f.halt := proof` proves the state part of an event contract from a halted world
(`f.HaltGoal`) when `mp def` could not, and then adds `f.spec` from it and `f.live`. -/
def elabMpProveHalt (stx : Syntax) : CommandElabM Unit := do
  let target := stx[3].getId
  let fId := mkIdentFrom stx[3] target.getPrefix
  let some (.fn info) ← withGenVars stx ((resolveEntry fId).run' 0) (force := true)
    | throwErrorAt stx[3] "`{target.getPrefix}` is not an `mp def`"
  let declName := info.declName
  let env ← getEnv
  if env.contains (declName ++ `halt) then
    throwErrorAt stx[3] "`{declName}.halt` is already proved"
  let (some haltTy, some specTy, true) := (((env.find? (declName ++ `HaltGoal)).bind (·.value?)),
      ((env.find? (declName ++ `SpecGoal)).bind (·.value?)), env.contains (declName ++ `live))
    | throwErrorAt stx[3] "`{declName}` has no state part left to prove from a halted world \
      (`mp prove f.halt` follows `f.spec` or the `mp def` that proved it)"
  let ok ← withGenVars stx (force := info.nGen > 0) do
    withFnGenVars info do
    let gvs ← genVarsRef.get
    let info := if info.nGen > 0 then info.instantiate gvs else info
    let (haltTy, specTy) := (haltTy.beta gvs, specTy.beta gvs)
    let prf ← elabTermEnsuringType stx[5] haltTy
    synthesizeSyntheticMVarsNoPostponing
    let prf ← instantiateMVars prf
    if prf.hasMVar || prf.hasSorry then throwErrorAt stx[5] "the proof is incomplete"
    addThm (declName ++ `halt) haltTy prf
    addContractDecls info specTy (← gc (declName ++ `live))
  if ok then elabCommand (← `(attribute [spec] $(mkCIdent (declName ++ `spec))))

end Millipede.Meta

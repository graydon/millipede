module

public import Lean
public import Millipede.Meta.Contracts
public meta import Millipede.Meta.Contracts

@[expose] public meta section

/-!
# `mp_auto`, the usual proof of a contract or of obligations

`mp prove f.spec := by mp_auto` and `mp prove f.safe := by mp_auto` run what a hand proof of a
client usually is, and pass it the facts such a proof usually cites.

For a contract `f.spec`, which is a `Std.WP` triple, `mp_auto` runs `vcgen` with `f` unfolded,
using the `@[spec]` of each callee that has a contract and unfolding the others. It then reduces
tuple projections and calls `grind` with the callees' contracts `g.post`, the lemmas tagged
`@[mp_auto]`, the predicates of the contract defined in the current file, and any lemmas or
definitions given as `mp_auto [lemma, …]`. The tagged lemmas include the facts of the allocator
interface, such as `Alloc.KeyStack.push` and `Alloc.Holds`, and the arenas' contracts stated in
that interface's vocabulary. The predicates are found by `contractPreds`, so that `mp_auto`
unfolds `BrInv` in `requires BrInv r`.

For obligations `f.safe`, `mp_auto` runs `mp_safe` set up exactly as the automatic attempt of
`mp def` sets it up, with the callees' `Safe'`, `req`, `exp_denote` and `post`, and adds the
tagged and given lemmas to its `grind` calls.

`mp_auto_calls` is `mp_auto` for a function with many calls of callees with contracts, where
`grind` would split on every contract at once. On obligations it stops `mp_safe` after splitting,
takes the calls of each goal in order, proves each call's `requires` from the contracts of the
calls before it and proves the goal with only the facts that matter to it (`mp_posts`), and then
runs `mp_safe`'s closing steps on the goals left. On a contract with no loop, `vcgen` drops the
branches that the facts of a path rule out as it splits, and each condition goes through
`mp_posts` before `grind`. The automatic attempts of `mp def` run it after plain `mp_auto` fails.

When `mp_auto` does not close the goal it fails and names the first goal left. That goal can then
be continued by hand, since its steps are ordinary tactics.
-/

namespace Millipede.Meta

open Lean Elab Tactic Meta

/-- The `mp def`s whose constants `f`, `f.exp`, `f.expR`, `f.fn` or `f.fnRef` occur in `e`. -/
def fnsOf (env : Environment) (e : Expr) : Array FnInfo :=
  e.getUsedConstants.foldl (init := #[]) fun acc c =>
    let cands := [c, c.getPrefix]
    match cands.findSome? fun n => match lookupEntry env n with
        | some (.fn f) => some f | _ => none with
    | some f => if acc.any (·.declName == f.declName) then acc else acc.push f
    | none => acc

/-- The `@[mp_auto]` and `@[mp_auto_fwd]` facts as `grind` parameters. -/
def taggedParams : MetaM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let tagged ← (← labelled `mp_auto).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
  return tagged ++ (← (← labelled `mp_auto_fwd).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| → $(mkCIdent n):ident))

/-- `x % n < n` for `0 < n`, at every `x % n`, which bounds the index of modular code such as
`(head + len) % n`. `grind [Nat.mod_lt]` does not instantiate `Nat.mod_lt`, because no pattern is
chosen for it. -/
theorem mod_lt_of_pos {x n : Nat} (h : 0 < n) : x % n < n := Nat.mod_lt x h
grind_pattern mod_lt_of_pos => x % n

/-- Word comparisons as comparisons of naturals, since `requires` and `ensures` use both, and the
bound of a remainder. A size is a word, so these apply to sizes too. -/
def u64Params : MetaM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  return #[← `(Lean.Parser.Tactic.grindParam| UInt64.lt_iff_toNat_lt),
    ← `(Lean.Parser.Tactic.grindParam| UInt64.le_iff_toNat_le),
    ← `(Lean.Parser.Tactic.grindParam| Millipede.Meta.mod_lt_of_pos)]

/-- The closed subterms `g a₁ … aₙ` of `e`, each once, in the order of a traversal that visits a
term before its subterms. The traversal remembers the subterms it has visited: the terms of a
verification condition share subterms heavily, since each call's result is an argument of the
next call, and a traversal of the tree without that memory is exponential in the length of such a
chain. -/
def appsOf (g : Name) (n : Nat) (e : Expr) : MetaM (Array Expr) := do
  let calls ← IO.mkRef (#[] : Array Expr)
  e.forEachWhere (fun x => x.isAppOfArity g n && !x.hasLooseBVars) fun x => calls.modify (·.push x)
  calls.get

/-- A callee with a contract, as `mp_inst_posts` and `mp_posts` find its calls: its name, its
`post` as a constant, its arity, and whether it is effectful. -/
structure PostCallee where
  name : Name
  post : Expr
  arity : Nat
  eff : Bool
  /-- The position of the oracle among the arguments of an effectful callee, after the variables
  of a generic one. -/
  oracle : Nat := 0

/-- The callees among `gs` that have a contract `g.post`. -/
def postCallees (gs : Array Syntax) : TacticM (Array PostCallee) := do
  let env ← getEnv
  let mut out := #[]
  for gId in gs do
    let g ← try realizeGlobalConstNoOverload gId catch _ => pure gId.getId
    let post := g ++ `post
    let some pci := env.find? post | continue
    let some gci := env.find? g | continue
    let arity ← forallTelescope gci.type fun xs _ => pure xs.size
    let nPost ← forallTelescope pci.type fun xs _ => pure xs.size
    -- An effectful `post : ∀ oracle w x…, …` has one binder more than `g oracle x…`, and the call is
    -- `.run w`.
    let eff := nPost > arity && (← forallTelescope gci.type fun _ b => pure (b.isAppOf ``StateT))
    let oracle ← forallTelescope gci.type fun xs _ => do
      let tys : Array Expr ← xs.mapM fun x => inferType x
      return (tys.findIdx? fun t => t.isConstOf ``Oracle).getD 0
    let postC := mkConst post (pci.levelParams.map fun _ => Level.zero)
    out := out.push { name := g, post := postC, arity := arity, eff := eff, oracle := oracle }
  return out

/-- The calls of the callee `c` in `t`, each with the arguments of `c.post` before its premise. For
a pure callee the call is `g a…`; for an effectful one it is `(g oracle a…).run w`, whose `post`
takes `oracle w a…`, after the variables of a generic callee. The calls `e` with `skip e` are left
out. -/
def postCalls (c : PostCallee) (t : Expr) (skip : Expr → Bool := fun _ => false) :
    MetaM (Array (Expr × Array Expr)) := do
  let mut out := #[]
  for e in ← appsOf c.name c.arity t do
    if skip e then continue
    let args := e.getAppArgs
    let call? := if c.eff then
        (t.find? fun x => x.isAppOfArity ``StateT.run 6 && x.getArg! 4 == e).map fun r =>
          (r, args.extract 0 (c.oracle + 1) ++ #[r.getArg! 5] ++ args.extract (c.oracle + 1) args.size)
      else some (e, args)
    let some (call, pargs) := call? | continue
    -- The contract of an effectful callee must apply to these arguments, which it does unless
    -- the call has a form not foreseen here.
    if !c.eff || (← (try check (mkAppN c.post pargs); pure true catch _ => pure false)) then
      out := out.push (call, pargs)
  return out

/-- A proof of a closed `requires` `R`, as `cap ≤ 64` is at `cap := 1`. It is tried by `decide`,
by `omega`, and by `simp` alone or followed by `omega`, as `(k % 10).toNat ≤ 64` needs. -/
def closedPremise (R : Expr) : TacticM (Option Expr) := do
  if R.hasLooseBVars || !(← isProp R) then return none
  let m ← mkFreshExprMVar R
  -- The seeded bug `premise-simp-first` stops at a `simp` that does not close the premise, which
  -- Tests/Usability.lean catches.
  let tac ← if ← doMutant "premise-simp-first" then `(tactic| first | decide | simp | omega)
    else `(tactic| first | decide | omega | (simp; done) | (simp <;> omega))
  if ← closesBy m.mvarId! tac then
    return some (← instantiateMVars m)
  return none

/-- `mp_inst_posts [g, …]` adds a callee's contract at each call. For every call `g a…` of a pure
`g`, or `(g oracle a…).run w` of an effectful one, in the goal or its hypotheses, it adds
`g.post a…` as a hypothesis, with its `requires` discharged when it is closed (`closedPremise`).
`grind` alone instantiates `g.post` only through the pattern of its conclusion, so a closed premise
that it cannot see would keep it from using the contract. `mp_inst_posts keep [g, …]` leaves every
premise in place, for a later tactic to discharge. -/
elab "mp_inst_posts " keep:(&"keep ")? "[" gs:ident,* "]" : tactic => withMainContext do
  for c in ← postCallees gs.getElems do
    let tgt ← instantiateMVars (← getMainTarget)
    let hyps ← (← getLCtx).foldlM (init := #[]) fun acc d =>
      if d.isImplementationDetail then pure acc else return acc.push d.type
    let mut seen : Array (Array Expr) := #[]
    for t in #[tgt] ++ hyps do
      for (_, pargs) in ← postCalls c (← instantiateMVars t) do
        if seen.contains pargs then continue
        seen := seen.push pargs
        let mut p := mkAppN c.post pargs
        if let .forallE _ R _ _ ← whnf (← inferType p) then
          if keep.isNone then
            if let some pr ← closedPremise R then p := mkApp p pr
        let (_, mv) ← (← (← getMainGoal).assert `hpost (← inferType p) p).intro1P
        replaceMainGoal [mv]

/-- The components of a nested product type, with their projections by `Prod.fst` and
`Prod.snd`. -/
partial def prodComps (ty : Expr) (fuel : Nat := 8) : MetaM (List (Expr × (Expr → MetaM Expr))) := do
  let ty ← whnfR ty
  if fuel == 0 || !ty.isAppOfArity ``Prod 2 then return [(ty, pure)]
  let l ← prodComps (ty.getArg! 0) (fuel - 1)
  let r ← prodComps (ty.getArg! 1) (fuel - 1)
  return l.map (fun (t, p) => (t, fun e => do p (← mkAppM ``Prod.fst #[e]))) ++
    r.map (fun (t, p) => (t, fun e => do p (← mkAppM ``Prod.snd #[e])))

/-- The value of the nested product type `ty` whose components are the first of `ls`, with the
components left. -/
partial def tupleOf (ty : Expr) (ls : Array Expr) (fuel : Nat := 8) : MetaM (Expr × Array Expr) := do
  let ty ← whnfR ty
  if fuel == 0 || !ty.isAppOfArity ``Prod 2 then return (ls[0]!, ls.extract 1 ls.size)
  let (a, ls) ← tupleOf (ty.getArg! 0) ls (fuel - 1)
  let (b, ls) ← tupleOf (ty.getArg! 1) ls (fuel - 1)
  return (← mkAppM ``Prod.mk #[a, b], ls)

/-- The statement that the goal `g` follows from the contracts of its calls of the callees `cs`,
with each call's value replaced by variables: `∀ varTypes₀ x₁ h₁ … xₙ hₙ varTypes₁, t`. Here `xᵢ`
are the components of the value of the `i`-th call, inner calls first, `hᵢ : Rᵢ → Qᵢ` is its
contract at the variables of the calls before it, `varTypes₀` is the context of `g` that mentions no
call and `varTypes₁` the hypotheses that do. It comes with the arguments that give back `g`, which
are the context, the components of the calls' values and their contracts `g.post a…`, and with the
size of `varTypes₀` and the number of components of each call. It is `none` when `g` has no such
call, a variable whose type mentions one, or a `let` variable. -/
def postStatement (g : MVarId) (cs : Array PostCallee) :
    MetaM (Option (Expr × Array Expr × Nat × Array Nat)) := g.withContext do
  let decls := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d
  let tgt ← instantiateMVars (← g.getType)
  let tys ← decls.mapM fun d => instantiateMVars d.type
  let mut calls : Array (Expr × Expr) := #[]
  for c in cs do
    for t in #[tgt] ++ tys do
      let found := calls
      for (e, pargs) in ← postCalls c t (fun e => found.any fun (c, _) =>
          c == e || (c.isAppOfArity ``StateT.run 6 && c.getArg! 4 == e)) do
        unless calls.any (·.1 == e) do calls := calls.push (e, mkAppN c.post pargs)
  if calls.isEmpty then return none
  calls := calls.qsort fun a b => a.1.approxDepth < b.1.approxDepth
  let mentions (e : Expr) : Bool := calls.any fun (c, _) => (e.find? (· == c)).isSome
  let mut varTypes₀ := #[]
  let mut varTypes₁ := #[]
  for (d, ty) in decls.zip tys do
    -- A `let` variable is not a binder that the arguments fill.
    if d.value?.isSome then return none
    if mentions ty then
      unless ← isProp ty do return none
      varTypes₁ := varTypes₁.push (d, ty)
    else varTypes₀ := varTypes₀.push d.toExpr
  -- A call's value is `(g a…).run`, or the call itself for an effectful callee; both are replaced,
  -- at the variables of the calls before it.
  let values ← calls.mapM fun (c, _) =>
    if c.isAppOfArity ``StateT.run 6 then pure c else mkAppM ``Id.run #[c]
  -- The components of every call's value, then every call's contract and the hypotheses that
  -- mention a call, each with the calls' values replaced in one pass that meets the outer value
  -- first.
  let leaves ← values.mapIdxM fun i v => do
    return (← prodComps (← inferType v)).toArray.mapIdx fun j (t, _) => (Name.mkSimple s!"r{i}_{j}", t)
  let st ← withLocalDeclsDND leaves.flatten fun ls => do
    let mut reps : Std.HashMap Expr Expr := {}
    let mut k := 0
    let mut groups : Array (Array Expr) := #[]
    for (v, (c, _)) in values.zip calls, l in leaves do
      let g := ls.extract k (k + l.size)
      k := k + l.size
      groups := groups.push g
      let (x, _) ← tupleOf (← inferType v) g
      reps := (reps.insert v x).insert c x
    let rep (e : Expr) : Expr := e.replace fun t => reps[t]?
    let hs ← calls.mapIdxM fun i (_, p) => do
      return (Name.mkSimple s!"hpost{i}", rep (← instantiateMVars (← inferType p)))
    withLocalDeclsDND hs fun hs => do
      let γ := varTypes₁.map fun (d, ty) => (d.userName, rep ty)
      withLocalDeclsDND γ fun γ => do
        let xs := (groups.zip hs).flatMap fun (g, h) => g.push h
        mkForallFVars (varTypes₀ ++ xs ++ γ) (rep tgt)
  let st ← instantiateMVars st
  if st.hasFVar || st.hasMVar then return none
  -- The components of each call's value, and its contract.
  let mut args := varTypes₀
  let mut counts := #[]
  for (v, (_, p)) in values.zip calls do
    let comps ← prodComps (← inferType v)
    args := args ++ (← comps.toArray.mapM fun (_, proj) => proj v) ++ #[p]
    counts := counts.push comps.length
  args := args ++ varTypes₁.map (·.1.toExpr)
  return some (st, args, varTypes₀.size, counts)

/-- `e` with the projections of pairs reduced, `(a, b).1` to `a`, and `Id.run x` to `x`, so that a
contract `(a, b).1 = e` is an equation for the variable `a`. -/
def reducePairs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``Id.run 2 then return .visit x.appArg!
    if (x.isAppOfArity ``Prod.fst 3 || x.isAppOfArity ``Prod.snd 3) &&
        x.appArg!.isAppOfArity ``Prod.mk 4 then
      return .done (x.appArg!.getArg! (if x.isAppOfArity ``Prod.fst 3 then 2 else 3))
    return .continue)

/-- Prove the goal `g` from the contracts of its calls of the callees `cs` (`postStatement`). The
calls are taken in order. Each call's `requires`, which is about the variables of the calls before
it, is proved by `close` with a small context (`closeSmall`, whose proofs `cache` keeps) or by
`closedPremise`, and the call's contract then becomes a fact; a contract that is an equation for
the call's result is substituted at once. A `requires` that is not proved stays the premise of
the contract. The target is last proved by `close` with a small context. The statement is proved
once, as an auxiliary theorem, and `g` is closed by it at the calls and their contracts. -/
def threadClose (g : MVarId) (cs : Array PostCallee) (close : Closer)
    (cache : IO.Ref (Std.HashMap Expr Expr)) : TacticM Bool := do
  let some (st, args, nΓ₀, counts) ← postStatement g cs | return false
  let m ← withLCtx {} {} (mkFreshExprMVar st)
  let (_, w) ← m.mvarId!.introNP nΓ₀
  let mut w := w
  -- The calls in order, each one's `requires` proved before the next call is introduced, so that
  -- the contracts of the calls after it are not among its facts.
  for i in [0:counts.size] do
    -- The `requires` is about the calls before this one, so it is proved before the call's
    -- variables and contract are introduced, in the same context as the target of a goal that
    -- ends at this call, whose proof it can share.
    let pr? ← w.withContext do
      let mut t ← instantiateMVars (← w.getType)
      for _ in [0:counts[i]!] do
        let .forallE _ _ b _ := t | return none
        t := b
      let .forallE _ (.forallE _ R _ _) _ _ := t | return none
      if R.hasLooseBVars then return none
      let mR ← mkFreshExprMVar R
      if ← closeSmall mR.mvarId! close cache (full := false) then
        return some (← instantiateMVars mR)
      if let some pr ← closedPremise R then return some pr
      return none
    let (xs, w') ← w.introNP (counts[i]! + 1)
    w := w'
    let some pr := pr? | continue
    let h := xs.back!
    let .forallE _ _ Q _ ← instantiateMVars (← w.withContext h.getType) | continue
    if Q.hasLooseBVars then continue
    let n ← w.withContext h.getUserName
    -- The `requires` itself is not kept: it follows from the facts already there, and each copy
    -- would grow the context of every later `requires`.
    let Q ← w.withContext (reducePairs Q)
    let (_, w') ← (← w.assert n Q (mkApp (.fvar h) pr)).intro1P
    w ← w'.tryClear h
    -- A contract that states the call's result as an equation substitutes it at once, so the
    -- facts of the calls after it are about one term and stay small.
    w ← try substVars w catch _ => pure w
  let (_, w') ← w.introNP (args.size - nΓ₀ - counts.foldl (· + · + 1) 0)
  unless ← closeSmall w' close cache (full := false) do return false
  let prf ← instantiateMVars m
  if prf.hasMVar then return false
  let aux ← auxTheorem st prf
  let app := mkAppN aux args
  g.withContext do
    -- The arguments must have the types of the statement's binders, which they have unless a
    -- replacement met a term that is not the call's value.
    unless ← (try check app; pure true catch _ => pure false) do return false
    unless ← isDefEq (← inferType app) (← g.getType) do return false
    g.assign app
    return true

/-- `mp_posts [g, …] grind [lemmas]` proves each goal from the contracts of the calls in it. Each
call's value becomes a variable that holds its contract, so that each `requires` is proved from
the facts of the calls before it and a chain of calls whose contracts are equations becomes one
term, and the goal is then proved by `grind [lemmas]` with a small context (`threadClose`). The
proofs of statements that recur, as the `requires` of a call does in every goal after it, are
shared. A goal without such a call, or that it does not prove, is left as it was. -/
syntax (name := mpPosts) "mp_posts " "[" ident,* "]"
  (" grind " "[" Lean.Parser.Tactic.grindParam,* "]")? : tactic

@[tactic mpPosts] def evalMpPosts : Tactic := fun stx => do
  let cs ← postCallees stx[2].getSepArgs
  let ps : Array (TSyntax ``Lean.Parser.Tactic.grindParam) :=
    if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  if cs.isEmpty then return
  -- `grind`'s parameters are elaborated when a goal first needs them.
  let closeRef ← IO.mkRef (none : Option Closer)
  let close : Closer := fun g => do
    let c ← match ← closeRef.get with
      | some c => pure c
      | none => do
        let c ← grindCloser ps
        closeRef.set (some c)
        pure c
    c g
  let cache ← IO.mkRef {}
  let mut left := #[]
  -- The larger goals first: a smaller goal is often a statement proved on the way, as the goal
  -- that the arguments of one call meet its `requires` is proved in every goal after the call.
  let goals ← (← getGoals).filterM fun g => return !(← g.isAssigned)
  let sized ← goals.mapM fun g => return (g, (← instantiateMVars (← g.getType)).approxDepth)
  let order := (sized.toArray.qsort fun a b => a.2 > b.2).map (·.1)
  for g in order do
    -- A failure restores the environment, and with it the cache, whose proofs are auxiliary
    -- theorems of the environment.
    let s ← saveState
    let c0 ← cache.get
    -- A goal without a call of a callee with a contract is left to the `grind` after this
    -- tactic, as is a goal that this tactic does not prove.
    unless ← threadClose g cs close cache do
      s.restore
      cache.set c0
      left := left.push g
  setGoals (goals.filter left.contains)

/-- `mp_vcgen_post [f, …]` takes loop invariants from the contract. It runs `vcgen [f, …]` on a
contract `⦃P⦄ f x ⦃fun r => Q r⦄`, and then sets each loop invariant left open, a metavariable of
type `Invariant α β _`, whose carried value has the result's type to the postcondition at the
carried value, `fun _ _ b => Q b`. That is the right invariant when the loop computes the result
and every iteration keeps `Q`, as a bound such as `result ≤ 3` on an accumulator is kept. When
the loop's state has one carried variable of the result's type, the invariant is the
postcondition at it. For a loop with `return`, whose carried state has one `Bool` component, the
flag, and one of the result's type, the value, the invariant is
`fun _ _ b => flag = true → Q value`, which suits a search loop `for … do if p i then return v`.
Any other invariant is left open, as `vcgen` leaves it. -/
elab "mp_vcgen_post " tt:(&"true ")? "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← getMainTarget))
  let a := tgt.getAppArgs
  let post? := if a.size ≥ 5 then some a[a.size - 2]! else none
  evalTactic (← `(tactic| vcgen [$ls,*]))
  let some post := post? | return
  let post ← instantiateMVars post
  let .lam _ dom _ _ := post | return
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    unless ty.isAppOfArity ``Std.WP.Invariant 3 do continue
    let α := ty.getArg! 0
    let β := ty.getArg! 1
    let lα ← mkAppM ``List #[α]
    if ← isDefEq β dom then
      let inv ← withLocalDeclD `done lα fun d => withLocalDeclD `left lα fun l =>
        withLocalDeclD `b β fun b => mkLambdaFVars #[d, l, b] (post.beta #[b]).headBeta
      if ← isDefEq (← inferType inv) ty then
        g.assign inv
      continue
    -- The state of a loop with `return` holds the return flag, the one `Bool`, and the returned
    -- value, the one component of the result's type. The invariant says that when the loop has
    -- returned the postcondition holds of the value.
    let comps ← prodComps β
    let flags := comps.filter fun (t, _) => t.isConstOf ``Bool
    let vals ← comps.filterM fun (t, _) => do return !t.isConstOf ``Bool && (← isDefEq t dom)
    let inv ← match flags, vals with
      | [(_, flag)], [(_, val)] =>
        withLocalDeclD `done lα fun d => withLocalDeclD `left lα fun l =>
          withLocalDeclD `b β fun b => do
            let f ← flag b
            let v ← val b
            let body ← mkArrow (← mkEq f (mkConst ``Bool.true)) (post.beta #[v]).headBeta
            mkLambdaFVars #[d, l, b] body
      | [], [(_, val)] =>
        -- With one carried variable of the result's type, the postcondition at it.
        withLocalDeclD `done lα fun d => withLocalDeclD `left lα fun l =>
          withLocalDeclD `b β fun b => do
            mkLambdaFVars #[d, l, b] (post.beta #[← val b]).headBeta
      | _, _ => continue
    if ← isDefEq (← inferType inv) ty then
      g.assign inv
  -- `mp_vcgen_post true` sets every invariant still open to `True`, for a loop whose state the
  -- contract does not depend on, as in a callee without a contract.
  if tt.isSome then
    for g in ← getGoals do
      if ← g.isAssigned then continue
      let ty ← instantiateMVars (← g.getType)
      unless ty.isAppOfArity ``Std.WP.Invariant 3 do continue
      let lα ← mkAppM ``List #[ty.getArg! 0]
      let inv ← withLocalDeclD `done lα fun d => withLocalDeclD `left lα fun l =>
        withLocalDeclD `b (ty.getArg! 1) fun b => mkLambdaFVars #[d, l, b] (mkConst ``True)
      if ← isDefEq (← inferType inv) ty then g.assign inv
  setGoals (← (← getGoals).filterM fun g => return !(← g.isAssigned))

/-- `mp_auto [lemmas]` proves a contract or obligations, as the module doc describes. -/
syntax (name := mpAutoTac) "mp_auto" (" [" Lean.Parser.Tactic.grindParam,* "]")?
  (ppSpace Lean.Parser.Tactic.invariantAlts)? : tactic

/-- The message for a goal `g` left by `mp_safe` with loop invariants. It is placed at the
invariant of the loop whose state components are in the context of `g` and names the components
the goal is about. It is `none` when no invariant's loop matches. -/
def invFailure (g : MVarId) (invs : Array Syntax) (left : MessageData) :
    MetaM (Option (Syntax × MessageData)) := g.withContext do
  let lctx ← getLCtx
  let tgt ← instantiateMVars (← g.getType)
  let present (x : String) : Option LocalDecl :=
    if x == "_" then none else lctx.findFromUserName? (Name.mkSimple x)
  let used ← safeInvUsedRef.get
  let scored := used.map fun (k, names) => (k, names, (names.filter (present · |>.isSome)).size)
  let some (k, names, sc) := scored.foldl (fun b c => match b with
      | some b => if c.2.2 ≥ b.2.2 then some c else some b
      | none => some c) none | return none
  let some t := invs[k]? | return none
  if sc == 0 then return none
  -- The components in the goal, or else in its last hypothesis, which is a negated goal.
  let last? := lctx.lastDecl.map (·.type)
  let inE (e : Expr) := names.filter fun x => match present x with
    | some d => e.containsFVar d.fvarId
    | none => false
  let about := if (inE tgt).isEmpty then (last?.map inE).getD #[] else inE tgt
  let about := if about.isEmpty then "" else
    " (about " ++ ", ".intercalate (about.toList.map (s!"`{·}`")) ++ ")"
  return some (t, m!"mp_auto: this loop invariant does not prove the obligations of its loop or \
    is not kept by an iteration{about}; left:\n{left}")

/-- The facts `mp_auto` fixes before it looks at the goal. It is data the tactic computes with. -/
structure AutoCtx where
  /-- Whether this call threads the contracts, as `mp_auto_calls` asks. -/
  calls : Bool
  /-- The `grind` parameters the user gave, with the contract's own predicates. -/
  extra : Array (TSyntax ``Lean.Parser.Tactic.grindParam)
  /-- The loop invariants the user gave, if any. -/
  invs? : Option (TSyntax ``Lean.Parser.Tactic.invariantAlts)
  /-- The environment when the tactic started. -/
  env : Environment
  /-- The goal, with metavariables instantiated. -/
  goal : Expr
  /-- The `grind` parameters of the tagged lemmas. -/
  tagged : Array (TSyntax ``Lean.Parser.Tactic.grindParam)
  /-- The `grind` parameters about `UInt64` parameters. -/
  u64 : Array (TSyntax ``Lean.Parser.Tactic.grindParam)

/-- The `grind` parameter naming the declaration `n`. -/
def autoGparam (n : Name) : TacticM (TSyntax ``Lean.Parser.Tactic.grindParam) :=
  `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)

/-- The `simp` lemma naming the declaration `n`. -/
def autoSimpLemma (n : Name) : TacticM (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
  `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)

/-- `mp_auto` on the obligations of an `mp def`, a goal about `Exp.safe` of `f.exp` or of the
relaxed `f.expR` whose application is `se`: the callees' contracts become `grind` facts, and a
loop invariant that fails is reported at its loop. -/
def autoObligations (ctx : AutoCtx) (se : Expr) : TacticM Unit := do
  let calls := ctx.calls
  let extra := ctx.extra
  let invs? := ctx.invs?
  let env := ctx.env
  let tagged := ctx.tagged
  let u64 := ctx.u64
  let gparam := autoGparam
  let simpLemma := autoSimpLemma
  let term := se.getArg! 5
  let some tn := term.getAppFn.constName? | throwError "mp_auto: the obligations of a term that is not \
    an `mp def`'s"
  -- The function need not be registered yet, since `mp def`'s own attempt runs before.
  let some v := (env.find? tn).bind (·.value?) | throwError "mp_auto: `{tn}` is not an \
    `mp def`'s term"
  let callees := (fnsOf env v).filter (·.declName != tn.getPrefix)
  -- The callees whose contract `grind` can use, which excludes a contract about events, whose
  -- conclusion is `∃`.
  let withPost := callees.filter fun g => match env.find? (g.declName ++ `post) with
    | some ci => !ci.type.getForallBody.isAppOf ``Exists
    | none => false
  -- `mp_safe` runs as the automatic attempt sets it up. Under `mp_auto_calls` it stops after
  -- splitting the obligations, and the goals about the callees' `requires` are first proved
  -- from the contracts of the calls before them, call by call (`mp_posts`): the closing steps
  -- of `mp_safe` give every contract to `grind`, which splits on each one, and calls whose
  -- `requires` depend on the results of the calls before them make the cases multiply. The
  -- closing steps then run on the goals left.
  let lens := #[← simpLemma ``Lens.fst, ← simpLemma ``Lens.snd]
  evalTactic (← safeCall callees tn lens (u64 ++ extra) invs? (split := calls))
  let posts ← withPost.mapM fun g => gparam (g.declName ++ `post)
  let base := u64 ++ extra ++ tagged
  let gs := posts ++ base
  let withPostIds := withPost.map fun g => mkCIdent g.declName
  if let some (t, m) ← safeInvErrRef.get then
    safeInvErrRef.set none
    throwErrorAt t m!"mp_auto: this loop invariant does not elaborate at its loop's state: {m}"
  if calls then
    evalTactic (← `(tactic| mp_posts [$withPostIds,*] grind [$base,*]))
    -- The closing steps, with the simp lemmas and `grind` lemmas of `safeCall`.
    let mut ls := #[← simpLemma tn] ++ lens
    for g in callees do
      if g.hasSafe then ls := ls.push (← simpLemma (g.declName ++ `Safe'))
      if g.isRef then ls := ls.push (← simpLemma (g.declName ++ `req))
    for g in withPost do ls := ls.push (← simpLemma (g.declName ++ `exp_denote))
    let gsSafe := posts ++ u64 ++ extra
    evalTactic (← `(tactic| mp_safe_finish [$ls,*] grind [$gsSafe,*]))
  let withPost := withPostIds
  evalTactic (← `(tactic| all_goals (try mp_inst_posts [$withPost,*])))
  -- With invariants, the goal left is reported at the invariant of its loop.
  if invs?.isSome then
    evalTactic (← `(tactic| all_goals (try (first | grind +splitImp [$gs,*] | grind [$gs,*]))))
  else
    evalTactic (← `(tactic| all_goals (first | grind +splitImp [$gs,*] | grind [$gs,*])))
  if let (some invs, some g) := (invs?, (← getUnsolvedGoals).head?) then
    if let some (t, m) ← invFailure g (invariantTerms invs) (← goalSummary g) then
      throwErrorAt t m

/-- `mp_auto` on a contract, whose triple's program is an `mp def` applied to the parameters: `vcgen`
with the callees' contracts as facts, then `grind`, trying the invariants from the postcondition
and then `True` for those still open. -/
def autoContract (ctx : AutoCtx) : TacticM Unit := do
  let calls := ctx.calls
  let extra := ctx.extra
  let invs? := ctx.invs?
  let env := ctx.env
  let goal := ctx.goal
  let tagged := ctx.tagged
  let u64 := ctx.u64
  let gparam := autoGparam
  let simpLemma := autoSimpLemma
  -- A contract, whose triple's program is an `mp def` applied to the parameters. A generic
  -- module's `M.f`, abstracted over the implementation, is not registered, and is recognised
  -- by its contract's goal `M.f.SpecGoal`.
  let some f := (fnsOf env goal)[0]?.map (·.declName) <|>
      goal.getUsedConstants.find? fun c => env.contains (c ++ `SpecGoal)
    | throwError "mp_auto: the goal is neither a contract nor obligations of an `mp def`"
  let callees ← calleesOf f
  let unfold := callees.filter fun g => !env.contains (g ++ `spec)
  let ids ← (#[f] ++ unfold).mapM simpLemma
  -- The contracts of the functions that `f` calls, registered or generic.
  let called := ((env.find? f).bind (·.value?)).map (·.getUsedConstants) |>.getD #[]
  let posts ← (called.filter fun g => g != f && env.contains (g ++ `post)).mapM fun g =>
    gparam (g ++ `post)
  let base := tagged ++ u64 ++ extra
  let gs := posts ++ base
  let withPost := (called.filter fun g => g != f && env.contains (g ++ `post)).map mkCIdent
  -- Under `mp_auto_calls`, each condition with calls is first proved alone with the callees'
  -- contracts threaded through them, and what is left gets the contracts as lemmas.
  let posts1 ← if calls then `(tactic| mp_posts [$withPost,*] grind [$base,*])
    else `(tactic| skip)
  let run (vc : TSyntax `tactic) : TacticM Unit := do
    evalTactic (← `(tactic| (
      intros
      $vc:tactic
      all_goals (try (set_option linter.unusedSimpArgs false in simp only [Option.getD_some] at *))
      -- In a loop over `List.range n` the counter is below `n`.
      all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›)
      $posts1:tactic
      all_goals (try mp_inst_posts [$withPost,*])
      all_goals (try (first | grind [$gs,*] | grind +splitImp [$gs,*])))))
  -- A contract about events is proved from the live world whose history is `history`
  -- (`mp_history`), so that an invariant can state the events so far. The worlds are reduced
  -- and the events compared with `simp_all`, unfolding the definitions that `ensures` names.
  let isEvent := (← eventParts' goal).isSome
  let runE (vc : TSyntax `tactic) : TacticM Unit := do
    let defs ← (#[``World.call, ``World.ask, ``Call.event, ``fitOut, ``UInt64.ofNat_add_one_sub]
      ++ (← contractDefs goal)).mapM simpLemma
    let gsE := gs.push (← gparam ``vrange_one)
    evalTactic (← `(tactic| (
      mp_history
      $vc:tactic
      -- A callee's event contract leaves the rest under its binders `r evs e`.
      all_goals (try (repeat' (first | (apply And.intro) | mp_world_branch | intro _ |
        ((try simp only [binderNameHint]); vcgen [$ids,*]))))
      all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›)
      all_goals (try subst_vars)
      all_goals (try simp_all [$defs,*])
      all_goals (try (first | grind [$gsE,*] | grind +splitImp [$gsE,*])))))
  match invs? with
  | some i =>
    -- The invariants read words as naturals, as they do for obligations.
    let i : TSyntax ``Lean.Parser.Tactic.invariantAlts := ⟨i.raw.setArg 1 (i.raw[1].modifyArgs
      (·.map fun a => a.setArg 1 (Syntax.node .none ``contractTerm #[Syntax.atom .none "contract%", a[1]])))⟩
    if isEvent then runE (← `(tactic| vcgen [$ids,*] $i))
    else run (← `(tactic| vcgen [$ids,*] $i))
  | none =>
    if isEvent then runE (← `(tactic| mp_vcgen_post [$ids,*]))
    else if calls && !unfoldsLoop env (#[f] ++ unfold) then
      -- Without a loop, `vcgen` drops the branches that the facts of the path rule out as it
      -- splits (as in `mp def`'s attempt).
      run (← `(tactic| vcgen [$ids,*] with skip))
    else
      -- The invariants from the postcondition, then `True` for those still open.
      let s0 ← saveState
      run (← `(tactic| mp_vcgen_post [$ids,*]))
      -- Only when an invariant is still open.
      let openInv ← (← getUnsolvedGoals).anyM fun g => return (← instantiateMVars (← g.getType)).hasExprMVar
      if openInv then
        let s1 ← saveState
        s0.restore
        run (← `(tactic| mp_vcgen_post true [$ids,*]))
        unless (← getUnsolvedGoals).isEmpty do s1.restore

@[tactic mpAutoTac] def evalMpAuto : Tactic := fun stx => do
  -- Whether this call threads the contracts, as `mp_auto_calls` asks (`autoCallsRef`).
  let calls ← autoCallsRef.get
  autoCallsRef.set false
  unfoldGoalDef
  withMainContext do
  let extra : Array (TSyntax ``Lean.Parser.Tactic.grindParam) :=
    if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let invs? : Option (TSyntax ``Lean.Parser.Tactic.invariantAlts) :=
    if stx[2].isNone then none else some ⟨stx[2][0]⟩
  let env ← getEnv
  let goal ← instantiateMVars (← getMainTarget)
  let tagged ← taggedParams
  let u64 ← u64Params
  -- The contract's own predicates, such as `BrInv`, unfolded.
  let extra := extra ++ (← (← contractPreds goal).mapM autoGparam)
  let ctx : AutoCtx := { calls, extra, invs?, env, goal, tagged, u64 }
  -- Obligations, a goal about `Exp.safe` of `f.exp` or of the relaxed `f.expR`.
  let safeOf? := goal.find? isSafeApp
  if let some se := safeOf? then
    autoObligations ctx se
  else
    autoContract ctx
  let gs ← getUnsolvedGoals
  if let some g := gs.head? then
    let left ← goalSummary g
    throwError "mp_auto: a goal is left:\n{left}{keyStackHint left}"

/-- `mp_auto_calls` is `mp_auto` threading the callees' contracts through the calls (`mp_posts`).
It fails at once on obligations with fewer than eight calls (`hasManyCalls`) and on a contract of
a small function (`isLarge`), for which plain `mp_auto` is the same proof.
The automatic attempts run it after plain `mp_auto` fails. -/
syntax (name := mpAutoCallsTac) "mp_auto_calls" : tactic

@[tactic mpAutoCallsTac] def evalMpAutoCalls : Tactic := fun _ => do
  let env ← getEnv
  let goal ← instantiateMVars (← getMainTarget)
  -- The function whose term's obligations, or whose contract, the goal states.
  let f? := ((goal.find? isSafeApp).bind fun se =>
      if se.getAppNumArgs > 5 then (se.getArg! 5).getAppFn.constName?.map Name.getPrefix
      else none) <|> (fnsOf env goal)[0]?.map (·.declName)
  let some f := f? | throwError "mp_auto_calls: the goal is neither a contract nor obligations"
  let isSafe := (goal.find? isSafeApp).isSome
  unless (if isSafe then hasManyCalls env f else isLarge env f) do
    throwError "mp_auto_calls: `{f}` is small, and `mp_auto` is the same proof"
  autoCallsRef.set true
  try evalMpAuto mpAutoSyntax finally autoCallsRef.set false

end Millipede.Meta

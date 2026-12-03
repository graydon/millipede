module

public import Millipede.Meta.Elab.Decls
public meta import Millipede.Meta.Elab.Decls

@[expose] public meta section

/-! # Elaborator of `mp def`: loop invariants for obligations. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Loop invariants for obligations

`mp_safe … invariants · I₁ · I₂`, and `mp_auto invariants …` on obligations, give the `k`-th
invariant to the `k`-th loop in the order of the loops in the source. An invariant is
`fun done left st => …` over the counters done and left, which are lists as in a contract's
invariant so that one text serves both, and the loop state `st`, or it is `fun st => …`. The
state `st` is `(acc, (x₁, (x₂, … ())))`, and a pattern `fun _ _ (acc, x, y, _) => …` names its
parts. Each loop's obligations are split with its invariant, or without one when none is given,
and its state is taken apart into components named after the source variables and the flags
«left the loop», «returned» and «returned value». -/

/-- The loop invariants given to `mp_safe`, one `·` alternative each. The companion references
hold the state names of the function's loops, the index of the next loop, and the loops given an
invariant with their component names, for the message when one fails. -/
initialize safeInvsRef : IO.Ref (Array Syntax) ← IO.mkRef #[]
initialize safeNamesRef : IO.Ref (Array (Array String)) ← IO.mkRef #[]
initialize safeLoopIdxRef : IO.Ref Nat ← IO.mkRef 0
initialize safeInvUsedRef : IO.Ref (Array (Nat × Array String)) ← IO.mkRef #[]
/-- An invariant that did not elaborate, with the error, which `mp_auto` reports. -/
initialize safeInvErrRef : IO.Ref (Option (Syntax × MessageData)) ← IO.mkRef none

/-- The terms of an `invariants · t₁ · t₂ …` clause, which are its `·` alternatives in order. -/
def invariantTerms (alts : Syntax) : Array Syntax :=
  if alts.isMissing || alts.getNumArgs < 2 then #[] else alts[1].getArgs.map (·[1])

/-- `mp_safe_setup [invariants · t …]` starts the loop splitting of `mp_safe` for the obligations
of the `mp def` in the goal, with the invariants given. -/
syntax (name := mpSafeSetup) "mp_safe_setup" (ppSpace Lean.Parser.Tactic.invariantAlts)? : tactic

/-- Whether `e` is an application of `Exp.safe` or `Exp.safeWf`, the two forms of a term's
obligations. -/
def isSafeApp (e : Expr) : Bool := e.isAppOf ``Exp.safe || e.isAppOf ``Exp.safeWf

/-- Unfold a goal `f.SafeGoal …` or `f.SpecGoal …`, as stated for example at a generic
definition's variables, and introduce its binders. -/
def unfoldGoalDef : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some c := (← instantiateMVars (← g.getType)).getAppFn.constName? | return
  unless c.components.getLast? matches some `SafeGoal | some `SpecGoal do return
  let g ← g.deltaTarget (· == c)
  let (_, g) ← g.intros
  Lean.Elab.Tactic.replaceMainGoal [g]

@[tactic mpSafeSetup] def evalMpSafeSetup : Lean.Elab.Tactic.Tactic := fun stx => do
  unfoldGoalDef
  Lean.Elab.Tactic.withMainContext do
  let tgt ← instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let fn? := (tgt.find? isSafeApp).bind fun se => (se.getArg! 5).getAppFn.constName?
  let st := loopNamesExt.getState (← getEnv)
  let names := (fn?.bind fun tn => st.find? tn.getPrefix).getD #[]
  safeNamesRef.set names
  safeLoopIdxRef.set 0
  -- The parameters, which `intros` introduced, by their names, for the invariants' terms.
  let g ← Lean.Elab.Tactic.getMainGoal
  let g ← (← getLCtx).foldlM (init := g) fun g d =>
    if !d.isImplementationDetail && d.userName.hasMacroScopes then
      g.rename d.fvarId d.userName.eraseMacroScopes else pure g
  Lean.Elab.Tactic.replaceMainGoal [g]
  -- The hypothesis that the arguments are well formed becomes a bound on each size.
  let wfIds ← g.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if !d.isImplementationDetail && (← instantiateMVars d.type).isAppOf ``Env.wf then
        return acc.push d.fvarId
      return acc
  let mut gw := g
  let mut wfHyps := #[]
  for i in [0:wfIds.size] do
    let n := if i == 0 then `hwf else Name.mkSimple s!"hwf{i}"
    gw ← gw.rename wfIds[i]! n
    wfHyps := wfHyps.push (mkIdent n)
  Lean.Elab.Tactic.replaceMainGoal [gw]
  for h in wfHyps do
    Lean.Elab.Tactic.evalTactic (← `(tactic| try simp only [Millipede.Env.wf_cons,
      Millipede.Env.wf_nil, Millipede.Data.word_wf, Millipede.Data.wf_u64, Millipede.Data.wf_u8,
      Millipede.Data.wf_bool, Millipede.Data.wf_unit, Millipede.Data.wf_pair, and_true,
      true_and] at $h:ident))
  -- The term `f.exp …` is unfolded, because the goal states its obligations at the unfolded form
  -- of the result type and `simp` cannot work on the folded constant.
  if let some tn := fn? then
    if tn.components.getLast? matches some `exp | some `expR then
      let g ← Lean.Elab.Tactic.getMainGoal
      Lean.Elab.Tactic.replaceMainGoal [← g.deltaTarget (· == tn)]
  safeInvUsedRef.set #[]
  safeInvErrRef.set none
  safeInvsRef.set (if stx[1].isNone then #[] else invariantTerms stx[1][0])

/-- The type `ty` with its nested pairs and their components unfolded, so `(Ty.tup ts).carrier`
becomes `A × (B × …)` and `Ty.u64.carrier` becomes `UInt64`. -/
partial def unfoldProd (ty : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return ty
  let r ← whnfR ty
  if r.isAppOfArity ``Prod 2 then
    return mkApp2 r.getAppFn (← unfoldProd (r.getArg! 0) (fuel - 1))
      (← unfoldProd (r.getArg! 1) (fuel - 1))
  let x? := if ty.isAppOfArity ``Ty.carrier 1 then some ty.appArg!
    else if let .proj ``Ty 0 x := ty then some x else none
  if let some x := x? then
    let x ← whnf x
    if x.isAppOfArity ``Ty.mk 2 then return ← unfoldProd (x.getArg! 0) (fuel - 1)
  return ty

/-- A loop invariant `t` for a loop of `n` iterations with state type `σ`, as the predicate
`fun j st => t (List.range j) ((List.range n).drop j) st` on the counter and the state, or as
`fun _ st => t st`. -/
def elabLoopInv (t : Syntax) (σ n : Expr) : Lean.Elab.Tactic.TacticM Expr := do
  let lN ← mkAppM ``List #[mkConst ``Nat]
  let ty3 ← mkArrow lN (← mkArrow lN (← mkArrow σ (mkSort .zero)))
  let elabAt (ty : Expr) : Lean.Elab.Tactic.TacticM Expr := do
    Term.withoutErrToSorry <| Term.withSynthesize <| elabContract t (some ty) (warn := false)
  let s ← saveState
  let (inv, three) ← try pure (← elabAt ty3, true)
    catch e3 =>
      s.restore
      try pure (← elabAt (← mkArrow σ (mkSort .zero)), false)
      catch _ => s.restore; throw e3
  withLocalDeclD `j (mkConst ``Nat) fun j => withLocalDeclD `st σ fun st => do
    let body ← if three then do
        let done ← mkAppM ``List.range #[j]
        let left ← mkAppM ``List.drop #[j, ← mkAppM ``List.range #[n]]
        pure (mkApp3 inv done left st).headBeta
      else pure (mkApp inv st).headBeta
    mkLambdaFVars #[j, st] body

/-- Take the loop state `st` apart into components named `names`, which are the accumulator, the
carried variables and the flags. The last component is `()`. -/
def destructState (st : Name) (names : Array String) :
    Lean.Elab.Tactic.TacticM (Array String) := Lean.Elab.Tactic.withMainContext do
  if names.isEmpty then return names
  -- A component named like a parameter, which is the current value of a `&mut` parameter, is
  -- primed.
  let lctx ← getLCtx
  let names := names.map fun x =>
    if x != "_" && lctx.any (fun d => !d.isImplementationDetail &&
      d.userName == Name.mkSimple x) then x ++ "'" else x
  let pats : Array (TSyntax ``Lean.Parser.Tactic.rcasesPatLo) ← (names.push "_").mapM fun x => do
    if x == "_" then `(Lean.Parser.Tactic.rcasesPatLo| _) else
      `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent (Name.mkSimple x)):ident)
  Lean.Elab.Tactic.evalTactic (← `(tactic| obtain ⟨$pats,*⟩ := $(mkIdent st)))
  return names

/-- Split the obligations of the next loop and take its state apart by name. The split uses the
loop's invariant if one was given, otherwise the invariant that its slice views' cells stay full
when it carries one, and otherwise covers every state. -/
elab "mp_loop_split" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless tgt.isAppOfArity ``loopSafe 9 do throwError "mp_loop_split: not a loop's obligations"
  let k ← safeLoopIdxRef.get
  let names := (← safeNamesRef.get)[k]?.getD #[]
  let symTab := tgt.getArg! 0
  let symTab' ← unfoldProd symTab
  let n := tgt.getArg! 5
  let stN ← mkFreshUserName `st
  let named (gs : List MVarId) (nIntro : Nat) (stPos : Nat) :
      Lean.Elab.Tactic.TacticM (Array String) := do
    let step := gs.getLast!
    let ns ← (List.range nIntro).mapM fun _ => mkFreshUserName `h
    let (fvs, step) ← step.introN nIntro ns
    let step ← step.replaceLocalDeclDefEq fvs[stPos]! symTab'
    let step ← step.rename fvs[stPos]! stN
    let others := (← Lean.Elab.Tactic.getGoals).drop 1
    Lean.Elab.Tactic.setGoals [step]
    let names ← destructState stN names
    let rest ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals (gs.dropLast ++ rest ++ others)
    return names
  match (← safeInvsRef.get)[k]? with
  | some t =>
    let P ← try withRef t (elabLoopInv t symTab' n)
      catch e =>
        safeInvErrRef.set (some (t, e.toMessageData))
        throw e
    safeLoopIdxRef.set (k + 1)
    let gs ← g.apply (← mkAppOptM ``loopSafe_invJ #[some symTab, some P])
    -- The start, then one iteration, `∀ j a w, i ≤ j → j < i + n → P j a → …`.
    let names ← named gs 6 1
    safeInvUsedRef.modify (·.push (k, names))
  | none =>
    safeLoopIdxRef.set (k + 1)
    if let some gs ← loopInvSlots g then
      Lean.Elab.Tactic.replaceMainGoal gs
    else
      let gs ← g.apply (mkConst ``loopSafe_of_forall_cond)
      -- The form `∀ j, i ≤ j → j < i + n → ∀ a w, …`.
      discard <| named gs 5 3

/-- For a goal about the final state of an inner loop, `… (loopDenote cond body n i acc w).1 …`,
abstract that state and apply `loopDenote_inv_cond`. This leaves the goal for the start state
`acc` and the goal that one iteration of the inner loop keeps it. Such a goal is the invariant of
`mp_loop_inv` for an outer loop whose body runs an inner loop over a carried slice view. The
tactic fails if the goal has no such term outside binders. -/
elab "mp_loop_lift" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some t := tgt.find? fun e =>
      e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``loopDenote 7 && !e.hasLooseBVars
    | throwError "mp_loop_lift: no loop result in the goal"
  let symTab := t.appArg!.getArg! 0
  let abst ← kabstract tgt t
  let P := Expr.lam `st symTab abst .default
  unless ← isTypeCorrect P do throwError "mp_loop_lift: the goal does not abstract over the loop"
  let ld := t.appArg!
  let thm := mkAppN (mkConst ``loopDenote_inv_cond) #[symTab, P, ld.getArg! 1, ld.getArg! 2, ld.getArg! 3,
    ld.getArg! 4, ld.getArg! 5, ld.getArg! 6]
  let gs ← g.apply thm
  let gs ← gs.mapM fun g' => g'.withContext do
    g'.change (← Core.betaReduce (← instantiateMVars (← g'.getType))) (checkDefEq := false)
  Lean.Elab.Tactic.replaceMainGoal gs

/-- `mp_check_terms t, …` elaborates each term and fails on an error such as an unknown
identifier, leaving the goal unchanged. `mp_safe … using` runs it first, because its closers are
tried under `first` and a misspelt one would otherwise be skipped silently. -/
elab "mp_check_terms " ts:term,+ : tactic => Lean.Elab.Tactic.withMainContext do
  for t in ts.getElems do
    let _ ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm t none

/-- `mp_conj_assumption` proves a conjunction whose conjuncts are hypotheses, splitting it only as
deep as needed, since a hypothesis may itself be a conjunction such as a `requires` that the
caller took apart into one hypothesis per conjunct. -/
syntax "mp_conj_assumption" : tactic

macro_rules
  | `(tactic| mp_conj_assumption) =>
    `(tactic| first | assumption | exact trivial | (apply And.intro <;> mp_conj_assumption))

/-- `mp_safe_close [c, …]` closes a goal about the obligations of a callee's term,
`Exp.safeWf oracle g.exp …`, by `apply c` and `mp_conj_assumption` for its hypotheses, with the
closers `c` named `g.Safe'` first, and
only then with the others. A closer whose conclusion is about another callee fails to unify only
after unfolding both callees' terms, so trying every closer at every callee's goal costs time
that grows with the square of the number of callees. A goal with no such term fails at once. -/
elab "mp_safe_close " "[" cs:term,* "]" : tactic => Lean.Elab.Tactic.withMainContext do
  let tgt ← instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some se := tgt.find? isSafeApp | throwError "mp_safe_close: no obligations"
  let callee? : Option Name :=
    if se.getAppNumArgs > 3 then (se.getArg! 5).getAppFn.constName?.map Name.getPrefix else none
  let named (c : Term) : Bool := match c.raw, callee? with
    | .ident _ _ n pre, some g =>
      let n := (pre.findSome? fun | .decl d _ => some d | _ => none).getD n.eraseMacroScopes
      n.getPrefix.isSuffixOf g
    | _, _ => false
  let cs := cs.getElems
  for c in cs.filter named ++ cs.filter (!named ·) do
    let s ← saveState
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic| (apply $c <;> mp_conj_assumption)))
      return
    catch _ => s.restore
  throwError "mp_safe_close: no closer applies"

/-- `mp_safe_intro` introduces one hypothesis, and drops it when it says that the arguments of a
call are well formed. That hypothesis is the premise of a call's `requires` and of a callee
body's obligations, and a caller's proofs use its own parameters' bounds instead. The hypothesis
that an environment variable `env` is well formed is kept, since a callee's `f.Safe'` needs it. -/
elab "mp_safe_intro" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let (h, g) ← g.intro1
  let ty ← g.withContext do instantiateMVars (← h.getType)
  unless ty.isAppOf ``Env.wf && !ty.appArg!.isFVar do
    Lean.Elab.Tactic.replaceMainGoal [g]
    return
  -- A goal `env.wf ∧ req` that the hypothesis starts is reduced to `req`.
  let g ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let_expr And a b := tgt | pure g
    if ← withReducible (isDefEq a ty) then
      let r ← mkFreshExprSyntheticOpaqueMVar b
      g.assign (mkApp4 (mkConst ``And.intro) a b (.fvar h) r)
      pure r.mvarId!
    else pure g
  Lean.Elab.Tactic.replaceMainGoal [← g.clear h]

/-- The definitions and lemmas with which `mp_safe` unfolds a term's obligations and its
denotation into a goal about the values it computes. -/
def safeUnfoldLemmas : List Name :=
  [``Exp.safe, ``Exp.safeWf, ``Exp.denote, ``Place.ok, ``Place.get, ``Place.set, ``Atom.denote, ``Env.get_here,
   ``Env.get_there, ``Env.set_here, ``Env.set_there, ``Args.denote, ``RArgs.ok, ``RArgs.denote,
   ``RArgs.writeBack, ``EArgs.ok, ``EArgs.fill, ``ExtSig.call, ``EArgs.outCaps, ``Guard.denote,
   ``Place.check, ``Prim.ok, ``vrange, ``Ctor.pairMk_build, ``Ctor.pair2Mk_build, ``vview_isFull,
   ``Slots.isFull_setCell, ``sview_isFull, ``sunview_isFull, ``Carry.get, ``Carry.set,
   ``Flat.tupBuild_cons, ``Flat.tupBuild_nil, ``Ctor.tupMk, ``true_and, ``and_true,
   ``imp_self_and, ``imp_self, ``and_imp] ++
  primDenoteLemmas

/-- The simp arguments of `safeUnfoldLemmas` followed by `extra`. -/
def safeUnfoldSyntax {m : Type → Type} [Monad m] [MonadQuotation m]
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    m (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let base ← safeUnfoldLemmas.toArray.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  return base ++ extra

/-- The automatic discharge of obligations. It unfolds the term and its obligations, splits every
loop by its counter and every conjunction, and closes the pieces with `simp`, `omega`, `grind`
and `decide`, using the hypotheses in context such as the `requires` clause. Only `∧` is split,
so a structure such as an invariant `p.Inv` stays whole and can match a hypothesis or a callee's
contract. In `mp_safe [simp lemmas] using closers grind [lemmas]` the `grind` lemmas are the
callees' contracts `g.post`. -/
syntax (name := mpSafeTac) "mp_safe" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" using " term,+)? (" grind " "[" Lean.Parser.Tactic.grindParam,* "]")?
  (ppSpace Lean.Parser.Tactic.invariantAlts)? : tactic

/-- `mp_safe_split …` takes the same arguments as `mp_safe` and does its first part: it unfolds
the obligations, splits them and closes the callees' own obligations, but does not run the
closing steps, which `mp_safe_finish` runs. Between the two, a tactic can prove the goals about
the callees' `requires` from their contracts, call by call, where the closing steps would try
each one with every contract and fail at a cost that grows with the number of calls. -/
syntax (name := mpSafeSplitTac) "mp_safe_split" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" using " term,+)? (" grind " "[" Lean.Parser.Tactic.grindParam,* "]")?
  (ppSpace Lean.Parser.Tactic.invariantAlts)? : tactic

/-- `mp_safe_finish [simp lemmas] grind [lemmas]` runs the closing steps of `mp_safe` on every
goal: `simp_all`, `omega`, `grind`, the splitting of a loop body's branches, and `decide`. -/
syntax (name := mpSafeFinishTac) "mp_safe_finish" " [" Lean.Parser.Tactic.simpLemma,* "]"
  " grind " "[" Lean.Parser.Tactic.grindParam,* "]" : tactic

macro_rules
  | `(tactic| mp_safe_finish [$ls,*] grind [$gs,*]) =>
    `(tactic| set_option maxRecDepth 8192 in (
      all_goals (try (set_option linter.unusedSimpArgs false in
        simp_all [UInt64.toNat_ofNat', Nat.mod_eq_of_lt, $ls,*]))
      -- `omega` gets the bounds on the largest size, which close the obligations of sizes on
      -- every target, and `grind` instantiates them by their patterns.
      all_goals (try (have := Millipede.Word.le_max; have := Millipede.Word.max_le; omega))
      all_goals (try grind [$gs,*])
      -- For the invariant's goal of a loop body that writes a carried slice view, an inner loop's
      -- final state is generalised, since each inner iteration keeps the invariant, and the
      -- body's nested `match` and `if` are split.
      all_goals (try ((repeat' (first | mp_loop_lift | intro _)) <;> (repeat' split) <;>
        (set_option linter.unusedSimpArgs false in
          simp_all [UInt64.toNat_ofNat', Nat.mod_eq_of_lt, $ls,*]) <;> grind [$gs,*]))
      all_goals (try decide)))

macro_rules
  | `(tactic| mp_safe $[[$ls,*]]? $[using $cs,*]? $[grind [$gs,*]]? $[$inv:invariantAlts]?) => do
    let ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := (ls.map (·.getElems)).getD #[]
    let gs : Array (TSyntax ``Lean.Parser.Tactic.grindParam) := (gs.map (·.getElems)).getD #[]
    let split ← match cs, inv with
      | some cs, some i => `(tactic| mp_safe_split [$ls,*] using $cs,* grind [$gs,*] $i)
      | some cs, none => `(tactic| mp_safe_split [$ls,*] using $cs,* grind [$gs,*])
      | none, some i => `(tactic| mp_safe_split [$ls,*] grind [$gs,*] $i)
      | none, none => `(tactic| mp_safe_split [$ls,*] grind [$gs,*])
    `(tactic| ($split:tactic; mp_safe_finish [$ls,*] grind [$gs,*]))

macro_rules
  | `(tactic| mp_safe_split $[[$ls,*]]? $[using $cs,*]? $[grind [$gs,*]]? $[$inv:invariantAlts]?) => do
    let ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := (ls.map (·.getElems)).getD #[]
    let cs : Array Term := (cs.map (·.getElems)).getD #[]
    -- The callees' safety theorems close their obligations, taking their `requires` from context.
    let close ← if cs.isEmpty then `(tactic| fail) else `(tactic| mp_safe_close [$cs,*])
    let check ← if cs.isEmpty then `(tactic| skip) else `(tactic| mp_check_terms $cs,*)
    let setup ← match inv with
      | some i => `(tactic| mp_safe_setup $i)
      | none => `(tactic| mp_safe_setup)
    `(tactic| set_option maxRecDepth 8192 in (
      $check:tactic
      $setup:tactic
      set_option linter.unusedSimpArgs false in
      simp only [$(← safeUnfoldSyntax ls),*] at *
      repeat' (first
        | exact trivial
        | $close:tactic
        | mp_loop_split
        | apply And.intro
        | mp_safe_intro)))

/-- The `mp_safe` call of an automatic attempt at the obligations of `term`, which is `f.exp` or
the relaxed `f.expR`, when it calls `callees`. It passes the callees' `Safe'` as simp lemmas and
closers and their `req`, and for those with a contract their `exp_denote`, so that their results
appear in the goal as normal forms, and their `post` for `grind`. With `contracts := false` the
calls are left as they are, so that `mp_safe` sees the callees' terms instead of contracts that
may say less than the term, as `ensures True` does. With `split := true` it runs `mp_safe_split`
instead of `mp_safe`, leaving the closing steps to the caller. -/
def safeCall (callees : Array FnInfo) (term : Name)
    (extraSimp : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[])
    (extraGrind : Array (TSyntax ``Lean.Parser.Tactic.grindParam) := #[])
    (invs : Option (TSyntax ``Lean.Parser.Tactic.invariantAlts) := none) (contracts := true)
    (split := false) : TermElabM Syntax := do
  let env ← getEnv
  let simpLemma (n : Name) := `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  -- A `post` that concludes with `∃`, as that of a contract about events does, has no pattern
  -- that `grind` can use, and `grind` rejects it.
  let withPost := callees.filter fun g => contracts && match env.find? (g.declName ++ `post) with
    | some ci => !ci.type.getForallBody.isAppOf ``Exists
    | none => false
  let mut lemmas := #[← simpLemma term] ++ extraSimp
  for g in callees do
    if g.hasSafe then lemmas := lemmas.push (← simpLemma (g.declName ++ `Safe'))
    if g.isRef then lemmas := lemmas.push (← simpLemma (g.declName ++ `req))
  for g in withPost do lemmas := lemmas.push (← simpLemma (g.declName ++ `exp_denote))
  let closers : Array Term := callees.filterMap fun g =>
    if g.hasSafe then some (mkCIdent (g.declName ++ `Safe')) else none
  let posts := (← withPost.mapM fun g =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent (g.declName ++ `post)):ident)) ++ extraGrind
  if split then
    if closers.isEmpty then `(tactic| (intros; mp_safe_split [$lemmas,*] grind [$posts,*] $[$invs]?))
    else `(tactic| (intros; mp_safe_split [$lemmas,*] using $closers,* grind [$posts,*] $[$invs]?))
  else if closers.isEmpty then `(tactic| (intros; mp_safe [$lemmas,*] grind [$posts,*] $[$invs]?))
  else `(tactic| (intros; mp_safe [$lemmas,*] using $closers,* grind [$posts,*] $[$invs]?))

/-- The tactic `mp_auto` without arguments, built by its syntax kind, because it is defined later,
in Millipede/Meta/Auto.lean. -/
def mpAutoSyntax : Syntax :=
  Syntax.node .none `Millipede.Meta.mpAutoTac #[Syntax.atom .none "mp_auto", mkNullNode, mkNullNode]

/-- The tactic `mp_auto_calls`, built by its syntax kind like `mpAutoSyntax`: `mp_auto` that
threads the callees' contracts through the calls, which fails at once on a small function. -/
def mpAutoCallsSyntax : Syntax :=
  Syntax.node .none `Millipede.Meta.mpAutoCallsTac #[Syntax.atom .none "mp_auto_calls"]

/-- The tactic of the first automatic attempt at the obligations of the current `mp def`, which
is repeated under `Word.max = 2^64 - 1` for the message when the attempt fails. -/
initialize tac64Ref : IO.Ref (Option Syntax) ← IO.mkRef none

/-- Whether the next `mp_auto` threads the callees' contracts through the calls, which
`mp_auto_calls` sets for the `mp_auto` it runs. -/
initialize autoCallsRef : IO.Ref Bool ← IO.mkRef false

/-- Elaborate the parameters, `requires` clause, result type and body of `mp def`, run the
source-level checkers, and hand back the final values of the `&mut` parameters. -/
def elabHeaderBody (stx : Syntax) :
    M (Array (Name × STy × PMode × Syntax) × STy × AExp × Option Syntax) := do
  let mut params : Array (Name × STy × PMode × Syntax) := #[]
  for b in stx[4].getArgs do
    let inner := if b[3].getKind == ``mpRefMut || b[3].getKind == ``mpRefShr then b[3][1] else b[3]
    if let some st := cursorTy? inner then
      unless b[3].getKind == ``mpRefMut do
        throwErrorAt b[3] "a cursor parameter narrows the caller's cursor: write `&mut cursor {st}`, \
          or take the slice `&{st}`, to which a caller passes `&x` for a cursor `x`, when the \
          function only reads it"
      -- A cursor parameter `c` is the slice `c.root` under it, that slice's length and the
      -- bounds `c.lo` and `c.hi` of `c` in it.
      let t ← elabTy st
      for x in b[1].getArgs do
        unless x.getId.isAtomic do
          throwErrorAt x "a parameter name is a simple identifier"
        if params.any (·.1 == x.getId) then
          throwErrorAt x "duplicate parameter `{x.getId}`"
        let root := Name.str x.getId "root"
        params := params ++ #[(root, t, .shr, x), (lenParamName root, .usize, .own, x),
          (.str x.getId "lo", .usize, .mut, x), (.str x.getId "hi", .usize, .mut, x)]
      continue
    let (t, m) ← elabParamTy b[3]
    for x in b[1].getArgs do
      unless x.getId.isAtomic do
        throwErrorAt x "a parameter name is a simple identifier"
      if params.any (·.1 == x.getId) then
        throwErrorAt x "duplicate parameter `{x.getId}`"
      params := params.push (x.getId, t, m, x)
      -- A slice parameter carries its length in the hidden parameter `x.len` after it.
      if let .slice _ _ := t then
        if m != .own then params := params.push (lenParamName x.getId, .usize, .own, x)
  let req? := if stx[5].getNumArgs == 2 then some stx[5][1] else none
  -- The result `view s` is a pair of bounds in the slice under the parameter `s`.
  let ret ← match viewTy? stx[7] with
    | some s =>
      let sN := s.getId
      let root ← if params.any (·.1 == Name.str sN "root") then pure (Name.str sN "root")
        else if params.any fun (x, t, m, _) => x == sN && m != .own && t matches .slice .. then
          pure sN
        else throwErrorAt s "a result `view s` is a view of a slice or cursor parameter `s`"
      viewRetRef.set (some (sN, root))
      pure (.pair .usize .usize)
    | none => elabTy stx[7]
  let kindOf : PMode → LKind | .own => .own | .shr => .shr | .mut => .mut
  -- The bound `c.hi` of a cursor parameter `c` marks `c` as a cursor over `c.root`.
  let cursorOfParam (x : Name) : Option Name := match x with
    | .str (.str .anonymous c) "hi" =>
      let root := Name.str (.mkSimple c) "root"
      if params.any (·.1 == root) then some root else none
    | _ => none
  for (x, _, _, _) in params do
    if let some root := cursorOfParam x then
      cursorsRef.modify (·.push ((x.getPrefix.str "lo").toString, x.toString, root.toString))
  let ctx : Ctx := params.toList.reverse.map fun (x, t, m, _) =>
    { name := x, ty := t, kind := kindOf m, cursor? := cursorOfParam x,
      len? := if m != .own && t matches .slice _ _ then some (.var (lenParamName x) .missing)
        else none }
  let (body, _) ← if stx[9].getKind == ``Lean.Parser.Term.do then
      elabSeq { ret? := some ret } ctx (doSeqItems stx[9][1]) none (some ret)
    else elabE ctx stx[9] (some ret)
  let isRef := params.any (·.2.2.1 != .own) || req?.isSome
  let muts := params.toList.reverse.filterMap fun (x, t, m, _) =>
    if m == .mut then some (x, t) else none
  let body ← if isRef then mapTail body ret fun a => tupleE ret a muts else pure body
  -- Borrowing by place. A slice parameter is a view binder, since every caller passes a view
  -- place for it.
  let st : List NB := params.toList.reverse.map fun (x, t, m, _) =>
    { NB.fresh x m t with view := m != .own && t matches .slice _ _ }
  match body.check st with
  | .error (r, msg) => throwErrorAt (if r.getPos?.isSome then r else stx[3]) msg
  | .ok st =>
    if let some b := st.find? (!·.done) then
      let ref := (params.find? (·.1 == b.name)).map (·.2.2.2) |>.getD stx[3]
      throwErrorAt ref b.unconsumed
  return (params, ret, body, req?)


end Millipede.Meta

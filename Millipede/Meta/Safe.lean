module

public import Millipede.Meta.Denote
public import Millipede.Core.SemProofs
public meta import Millipede.Meta.Denote

/-!
# The symbolic evaluation that proves a function with extern calls safe

A function that calls an extern and has no normal form, because it states no trace contract, or
whose specification is not proved, is proved safe by `mp_safe` on the Core term alone, by
evaluating it as `mp_eval` does, at every width of a word at once, because the width shows only in
the words of an event and in the size of a `usize`. An extern call that
passes and returns scalars is never stuck, by `Core.externParam_scalar` and
`Core.externResult_scalar`, whatever the oracle answers. A call of a Millipede function `g` is
read with the fact that the environment meets `g`'s spec: the arguments are admitted and meet
`g`'s precondition, so the call gives back a value of `g`'s result type. An `if` splits on its
condition, which is often a fact about an oracle's answer, and a loop whose body keeps the cells
it starts from, as a body that only reads and calls does, is not stuck when one iteration from
those cells is not, by `Core.Exp.iterate_keeps_cells`. The worlds and the oracle's answers become
variables as soon as they appear, so the terms stay small.
-/

@[expose] public section

namespace Millipede.Safe

/-- A number is the number of a `UInt64` exactly when it is below `2^64`, and that word is the
number's. -/
theorem exists_toNat_u64 {n : Nat} {P : UInt64 → Prop} :
    (∃ x : UInt64, n = x.toNat ∧ P x) ↔ n < 2 ^ 64 ∧ P (UInt64.ofNat n) := by
  constructor
  · rintro ⟨x, rfl, p⟩
    exact ⟨x.toNat_lt, by simpa using p⟩
  · rintro ⟨lt, p⟩
    exact ⟨UInt64.ofNat n, by simp [Nat.mod_eq_of_lt lt], p⟩

/-- The number of a `UInt64` is below `2^64`, written as the numeral `simp` leaves. -/
theorem toNat_lt_u64 (x : UInt64) : x.toNat < 18446744073709551616 := x.toNat_lt

/-- A number is the number of a `UInt64` exactly when it is below `2^64`. -/
theorem exists_toNat_u64' {n : Nat} : (∃ x : UInt64, n = x.toNat) ↔ n < 2 ^ 64 := by
  simpa using exists_toNat_u64 (n := n) (P := fun _ => True)

end Millipede.Safe

end

@[expose] public meta section

namespace Millipede.Meta.Safe

open Lean Elab Tactic Meta
open Millipede.Meta.Denote

/-- The lemmas that evaluate an extern call that passes and returns scalars and start a loop,
which `readLoop` goes on with. -/
def safeLemmas : Array Name :=
  #[``Millipede.Core.Ctx.callExtern, ``Millipede.Core.Sig.syscallForm,
    ``Millipede.Core.externParams, ``Millipede.Core.externParam_scalar,
    ``Millipede.Core.externResult_scalar, ``Millipede.Core.externFinals,
    ``Millipede.World.callExtern, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
    ``Millipede.Core.Exp.eval.eq_19, ``Millipede.Safe.toNat_lt_u64,
    ``Nat.mod_lt]

/-- The lemmas that show a callee's arguments admitted and its precondition met, and read the
result it gives back. -/
def calleeLemmas : Array Name :=
  #[``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList,
    ``Millipede.Core.Ty.admitsPassed, ``Millipede.Core.Scalar.size,
    ``Millipede.Core.Sig.admitsResult, ``Millipede.Core.admitsFinalList,
    ``Millipede.Core.Ty.isExclusive, ``Millipede.Core.Ty.admits_scalar_iff,
    ``Millipede.Core.Ty.admits_unit_iff, ``Millipede.Data.toVal_u64,
    ``Millipede.Safe.exists_toNat_u64, ``Millipede.Safe.exists_toNat_u64', ``List.cons.injEq,
    ``Millipede.Core.Val.scalar.injEq,
    ``List.isEmpty_iff, ``Bool.and_eq_true, ``decide_eq_true_eq, ``beq_iff_eq,
    ``Millipede.Safe.toNat_lt_u64, ``Nat.mod_lt, ``Millipede.Effect.spec, ``Prod.exists]

/-- The first call `env sym args world` of the environment `env` in the goal, whose arguments are
not bound variables, with its symbol. -/
def findCall (env : Expr) : TacticM (Option (Expr × String)) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let isCall (t : Expr) : Bool :=
    t.getAppFn == env && t.getAppNumArgs == 3 && !t.hasLooseBVars && (t.getArg! 0).isStringLit
  let some call := target.find? isCall | return none
  let .lit (.strVal sym) := call.getArg! 0 | return none
  return some (call, sym)

/-- Close the main goal with the first of `tacs` that closes it, or fail with `what`. -/
def closeWith (tacs : List (TSyntax `tactic)) (what : MessageData) : TacticM Unit := do
  let goal ← getMainGoal
  for tac in tacs do
    let saved ← saveState
    try
      evalTactic tac
      if (← getGoals).isEmpty then return
    catch _ => pure ()
    saved.restore
  throwError "{what}:{indentD (← ppGoal goal)}"

/-- Replace the call `call` of the Millipede function `sym` by the result its spec gives: the
environment meets `sym`'s spec, `meets`, so for arguments that are admitted and meet `sym`'s
precondition the call gives back a value of its result type. -/
def readCall (meets specs : Ident) (call : Expr) (sym : String) : TacticM Unit :=
    withMainContext do
  let fn := sym.toName
  unless (← getEnv).contains (fn ++ `coreSpec) do
    throwError "the call of {sym} has no spec by that name, as a call of an instance has"
  let coreSpec := mkCIdent (fn ++ `coreSpec)
  let callee ← simpArgs (calleeLemmas ++ #[fn ++ `coreSpec, fn ++ `sig, fn ++ `Pre])
  let args ← Term.exprToSyntax (call.getArg! 1)
  let world ← Term.exprToSyntax (call.getArg! 2)
  let symStx := Syntax.mkStrLit sym
  -- a value passed by reference is admitted as the function's own arguments are, and meets the
  -- precondition as the encoding of one of the Lean values the function was called with
  let values ← withMainContext do
    let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
    -- the Lean values among the locals, those of a type with a `Data` instance
    let decls ← decls.filterM fun d => do
      if !(← inferType d.type).isType then return false
      return (← synthInstance? (mkApp (mkConst ``Millipede.Data) d.type)).isSome
    decls.mapM fun d => Term.exprToSyntax d.toExpr
  let mut witness ← `(tactic| fail "no Lean value is passed")
  for v in values do
    witness ← `(tactic| first | (refine ⟨$v, ?_⟩; simp [$callee,*]; done) | $witness:tactic)
  -- the call's arguments are admitted and meet the precondition, as two goals proved first
  evalTactic (← `(tactic| refine (fun __mp_call => ?_)
    ($meets:ident $symStx $coreSpec (by simp [$specs:ident]) $args $world ?_ ?_)))
  let [main, admits, pre] ← getGoals | throwError "the call of {sym} is not read"
  setGoals [admits]
  closeWith [← `(tactic| (simp (disch := omega) [$callee,*]; try omega)),
    ← `(tactic| ((simp [$callee,*, Millipede.Data.toVal] at *) <;> assumption)),
    ← `(tactic| simp_all [$callee,*, Millipede.Data.toVal])]
    m!"the arguments of the call of {sym} are not shown admitted"
  setGoals [pre]
  closeWith [← `(tactic| (simp (disch := omega) [$callee,*]; try omega)),
    ← `(tactic| (simp (disch := omega) [$callee,*]; $witness:tactic))]
    m!"the precondition of the call of {sym} is not shown met"
  setGoals [main]
  let tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| obtain ⟨⟨__mp_res, __mp_fin, __mp_w⟩, __mp_hr, __mp_ha, -⟩ := __mp_call),
    ← `(tactic| simp [$callee,*] at __mp_ha),
    ← `(tactic| try simp only [__mp_hr])]
  evalTactic (← `(tactic| ($tacs;*)))
  -- the result is a value of the result type, and there are no final values
  splitHyps
  evalTactic (← `(tactic| try subst_vars))
  evalTactic (← `(tactic| try simp only [Nat.reducePow] at *))
  -- a `Bool` result is 0 or 1, and the cases go on separately
  let bool? ← withMainContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isFVar && (ty.getArg! 3).nat? == some 2 then
        return some (← Term.exprToSyntax (ty.getArg! 2))
    return none
  if let some b := bool? then
    evalTactic (← `(tactic|
      (rcases (by omega : $b = 0 ∨ $b = 1) with __mp_hb | __mp_hb) <;> subst __mp_hb))

/-- The first run of a loop in the goal. -/
def findLoop : TacticM (Option Expr) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  return target.find? fun t => t.isAppOfArity ``Millipede.Core.Exp.iterate 4 && !t.hasLooseBVars

/-- Replace the run `loop` of a loop by the state it ends in, whose cells are those it starts
with, by `Core.Exp.iterate_keeps_cells`, and leave the goal that one iteration keeps them, from a
state of those cells with any world, before the main goal. -/
def readLoop (loop : Expr) : TacticM Unit := withMainContext do
  let loopStx ← Term.exprToSyntax loop
  let tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| refine (fun (__mp_loop : ∃ s', $loopStx = some ⟨.normal .unit, s'⟩ ∧ _) => ?_)
      (Millipede.Core.Exp.iterate_keeps_cells ?_)),
    ← `(tactic| rotate_left),
    -- one iteration, from a state with the loop's cells
    ← `(tactic| intro __mp_k ⟨__mp_c, __mp_w, __mp_n⟩ __mp_lo __mp_hi __mp_hc),
    ← `(tactic| simp only at __mp_hc),
    ← `(tactic| subst __mp_hc),
    ← `(tactic| rotate_left),
    -- after the loop, in the state it ends in
    ← `(tactic| obtain ⟨⟨__mp_c, __mp_w, __mp_n⟩, __mp_ran, __mp_hc⟩ := __mp_loop),
    ← `(tactic| simp only at __mp_hc),
    ← `(tactic| subst __mp_hc),
    ← `(tactic| simp only [__mp_ran]),
    ← `(tactic| rotate_left)]
  evalTactic (← `(tactic| ($tacs;*)))

/-- Replace each answer of the oracle and each world that is not a variable, in the goal, by a
variable, so that the terms `simp` goes over stay small. Safety holds for every answer and every
world, so the goal for all of them implies the goal for these. -/
partial def generalizeWorld : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let oracles := (← getLCtx).decls.toList.filterMap id
    |>.filter (·.type.isConstOf ``Millipede.Oracle) |>.map (·.fvarId)
  -- an answer is an application of the oracle, and a world that grew is an append of events
  let isWorld (t : Expr) : Bool :=
    t.isAppOfArity ``HAppend.hAppend 6 && (t.getArg! 0).isAppOf ``List &&
      ((t.getArg! 0).getArg! 0).isConstOf ``Millipede.Event
  let some t := target.find? fun t => !t.hasLooseBVars &&
      ((t.getAppNumArgs == 2 && t.getAppFn.isFVar && oracles.contains t.getAppFn.fvarId!) ||
        isWorld t)
    | return
  let tStx ← Term.exprToSyntax t
  evalTactic (← `(tactic| generalize $tStx = __mp_g at *))
  generalizeWorld

/-- Prove the main goal, that a function's meaning is not stuck, by symbolic evaluation within
`fuel` splits and calls. -/
partial def drive (env meets specs : Ident) (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "the symbolic evaluation took too many steps"
  if mp.eval.trace.get (← getOptions) then
    logInfo m!"mp_safe at fuel {fuel}:\n{← ppGoal (← getMainGoal)}"
  let lemmas ← simpArgs (coreLemmas ++ safeLemmas)
  generalizeWorld
  -- the results of the calls read so far and the facts about numbers, and no other hypothesis,
  -- which would slow `simp` down
  let isNumberFact (ty : Expr) : Bool :=
    let rel (t : Expr) := t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 ||
      (t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Nat)
    rel ty || (ty.not?.map rel).getD false
  let calls ← withMainContext do
    let decls := (← getLCtx).decls.toList.filterMap id |>.filter fun d =>
      !d.isImplementationDetail &&
        (d.userName.eraseMacroScopes == `__mp_hr || isNumberFact d.type)
    decls.toArray.mapM fun d => do
      `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax d.toExpr):term)
  try evalTactic (← `(tactic| simp (maxSteps := 2000000) (disch := first | decide | omega)
      [$(lemmas ++ calls),*, -getElem?_pos]))
  catch ex =>
    if mp.eval.trace.get (← getOptions) then
      logInfo m!"mp_safe: simp: {ex.toMessageData}"
  -- a case whose conditions contradict each other
  evalTactic (← `(tactic| try (first | contradiction | omega)))
  if (← getGoals).isEmpty then return
  let target ← withMainContext do instantiateMVars (← getMainTarget)
  if target.isConstOf ``False then
    evalTactic (← `(tactic| try first
      -- a size is a `usize`, which `omega` reads as a number once it is unfolded
      | (simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Millipede.usize] at *; omega)
      | grind))
    if (← getGoals).isEmpty then return
  let envExpr ← withMainContext (elabTerm env none)
  -- go on with each goal a step leaves
  let rest : TacticM Unit := do
    let mut left := []
    for g in ← getGoals do
      setGoals [g]
      drive env meets specs (fuel - 1)
      left := left ++ (← getGoals)
    setGoals left
  if let some cond ← findIte then
    let (yes, no) ← (← getMainGoal).byCases cond `__mp_hp
    let mut cases := []
    for case in [yes, no] do
      setGoals [case.mvarId]
      simpWithFact case.fvarId
      cases := cases ++ (← getGoals)
    setGoals cases
    rest
    return
  -- an index into a list written out takes each of its values in turn
  if let some (idx, len) ← findLiteralIndex then
    let i ← withMainContext (Term.exprToSyntax idx)
    let cases ← (List.range (len - 1)).foldrM (init := ← `($i = $(quote (len - 1))))
      fun k acc => `($i = $(quote k) ∨ $acc)
    -- `rcases` substitutes each equation of the index as it takes the disjunction apart
    evalTactic (← `(tactic| (rcases (by omega : $cases) with __mp_hk | __mp_hk) <;>
      (repeat' rcases __mp_hk with __mp_hk | __mp_hk)))
    rest
    return
  if let some loop ← findLoop then
    readLoop loop
    rest
    return
  if let some (call, sym) ← findCall envExpr then
    readCall meets specs call sym
    rest
    return
  throwError "the symbolic evaluation is stuck at{indentD (← ppGoal (← getMainGoal))}"

/-- `mp_safe safeGoal coreSpec sig specs core body` proves `f.SafeGoal`, named `safeGoal`, for a
function whose spec is `coreSpec`, whose signature is `sig`, whose callees' specs are `specs`, and
whose Core term is the alias `core` of the definition `body`. It takes the setting apart, names
the arguments by the Lean values the precondition gives, and evaluates the term. -/
elab "mp_safe " safeGoal:ident coreSpec:ident sig:ident specs:ident core:ident body:ident :
    tactic => do
  let env := mkIdent `__mp_env
  let meets := mkIdent `__mp_meets
  evalTactic (← `(tactic| (
    unfold $safeGoal:ident Millipede.Core.Fn.Safe
    intro __mp_width __mp_setting
    obtain ⟨$env:ident, __mp_oracle, $meets:ident, __mp_args, __mp_world, __mp_admits,
      __mp_pre⟩ := __mp_setting
    simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.exists] at __mp_pre)))
  splitHyps
  evalTactic (← `(tactic| (
    try subst_vars
    simp only [Millipede.Core.Fn.Setting.ctx, $core:ident, $body:ident]
    -- the arguments are admitted, which a callee passed one of them by reference relies on
    simp only [$coreSpec:ident, Millipede.Effect.spec, $sig:ident] at __mp_admits)))
  let mut left := []
  for g in ← getGoals do
    setGoals [g]
    drive env meets specs 64
    left := left ++ (← getGoals)
  setGoals left

end Millipede.Meta.Safe

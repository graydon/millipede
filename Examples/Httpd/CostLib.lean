module

public import Millipede.Core.CostSum
public import Millipede.Meta.SiteName
meta import Millipede.Core.CostSum
meta import Millipede.Meta.SiteName

@[expose] public section

/-!
# Tactics for the server's cost proofs

`ovAt n c` is the cost summary that charges `c` to each call of an instance of the definition `n`,
and `ovAts` charges the calls of several definitions, each its own amount.
`cost_unfold` unfolds the steps of a term and its `Exp.costSum` bound one construct at a time, and
`cost_close` splits the paths that remain and closes each by arithmetic.
-/

namespace Millipede

theorem takeWhile_append_stop {α : Type} (p : α → Bool) (l r : List α) (a : α) (ha : p a = false) :
    (l ++ a :: r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [List.takeWhile, ha]
  | cons x l ih => simp only [List.cons_append, List.takeWhile]; split <;> simp_all

/-- An instance of a definition has the definition's name before its keys. -/
theorem siteBase_instName (b : String) (ks : List String) : siteBase (instName b ks) = siteBase b := by
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih =>
    simp only [instName, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [siteBase, String.toList_append]
    rw [List.append_assoc]
    exact congrArg _ (takeWhile_append_stop _ _ _ _ (by decide))

/-- The summary that charges the calls of every instance of the definition `n` as `c`, and no
others. -/
abbrev ovAt (n : String) (c : Nat) : CostSummary := .at siteBase n c

/-- The summary that charges `c` to each call of an instance of the definition `n`, for each pair
`(n, c)` of the list, and no other call. The first pair whose name matches decides the charge. -/
def CostSummary.ats (base : String → String) : List (String × Nat) → CostSummary
  | [] => fun _ => none
  | (n, c) :: l => fun m => if base m = n then some (fun _ => c) else CostSummary.ats base l m

@[simp] theorem CostSummary.charge_ats_nil (base : String → String) (m : String) (ps : List Ty) (d : Nat) :
    (CostSummary.ats base []).charge m ps d = d := rfl

@[simp] theorem CostSummary.charge_ats_cons (base : String → String) (n : String) (c : Nat)
    (l : List (String × Nat)) (m : String) (ps : List Ty) (d : Nat) :
    (CostSummary.ats base ((n, c) :: l)).charge m ps d =
      if base m = n then c else (CostSummary.ats base l).charge m ps d := by
  by_cases h : base m = n <;> simp [CostSummary.charge, CostSummary.ats, h]

theorem CostSummary.charge_ats_of_not (base : String → String) (l : List (String × Nat)) (m : String)
    (ps : List Ty) (d : Nat) (h : ∀ p ∈ l, (base m == p.1) = false) :
    (CostSummary.ats base l).charge m ps d = d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨n, c⟩ := p
    simp only [List.mem_cons, forall_eq_or_imp, beq_eq_false_iff_ne] at h
    simp only [charge_ats_cons, h.1, ite_false]
    exact ih (fun q hq => by simpa using h.2 q hq)

/-- A term that calls none of the definitions a list names costs its static cost under the
list's summary. -/
theorem Exp.costSum_ats_of_mentions {fnSigs : List FSig} {calleeCosts : CostEnv fnSigs} (costModel : CostModel) (base : String → String)
    (l : List (String × Nat)) {varTypes : List Ty} {t : Ty} (hb : Hb) (e : Exp fnSigs varTypes t)
    (h : ∀ p ∈ l, e.mentions base p.1 = false) :
    e.costSum costModel calleeCosts (.ats base l) hb = e.cost costModel calleeCosts hb := by
  induction e generalizing hb with
  | callB name body _ ih =>
    simp only [Exp.mentions, Bool.or_eq_false_iff] at h
    simp only [Exp.costSum, Exp.cost, ih .copy (fun p hp => (h p hp).2),
      CostSummary.charge_ats_of_not base l name _ _ (fun p hp => (h p hp).1)]
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.mentions, Bool.or_eq_false_iff] at h
    simp only [Exp.costSum, Exp.cost, ihb _ (fun p hp => (h p hp).1.2), ihk _ (fun p hp => (h p hp).2),
      CostSummary.charge_ats_of_not base l name _ _ (fun p hp => (h p hp).1.1)]
  | _ =>
    simp only [Exp.mentions, Bool.or_eq_false_iff] at h
    simp_all [Exp.costSum, Exp.cost]

/-- The summary of the calls of the instances of several definitions, each with its charge. -/
abbrev ovAts (l : List (String × Nat)) : CostSummary := .ats siteBase l

/-! ## Bounds by a summary, one construct at a time

The lemmas below bound a run of a term by its `costSum` under the summary `.at base n c`, peeling
one construct at a time, so that a proof follows the path of a run only through the calls of `n`
and charges the rest of the term its static cost. -/

section
variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}

/-- A term that makes no call of `n` takes at most its cost under the summary of `n`. -/
theorem Exp.steps_le_costSum_at (oracle : Oracle) (costModel : CostModel) (base : String → String) (n : String)
    (c : Nat) {varTypes : List Ty} {t : Ty} (hb : Hb) (e : Exp fnSigs varTypes t) (h : e.mentions base n = false)
    (env : Env varTypes) (w : World) :
    (e.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ e.costSum costModel calleeCosts (.at base n c) hb := by
  rw [Exp.costSum_at_of_mentions costModel base n c hb e h]; exact e.exec_steps_le oracle costModel env w

/-- A `let` whose bound term and scope are each bounded by their `costSum`, the scope at the bound
value. -/
theorem Exp.let_steps_le_costSum {varTypes : List Ty} {s t : Ty} (oracle : Oracle) (costModel : CostModel)
    (summary : CostSummary) (hb : Hb) (e₁ : Exp fnSigs varTypes s) (e₂ : Exp fnSigs (s :: varTypes) t) (env : Env varTypes) (w : World)
    (h₁ : (e₁.exec oracle calleeSems costModel calleeCosts .copy env w).steps ≤ e₁.costSum costModel calleeCosts summary .copy)
    (h₂ : (e₂.exec oracle calleeSems costModel calleeCosts hb.up (.cons (e₁.denote oracle calleeSems env w).1 env) (e₁.denote oracle calleeSems env w).2).steps ≤
      e₂.costSum costModel calleeCosts summary hb.up) :
    ((Exp.let_ e₁ e₂).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (Exp.let_ e₁ e₂).costSum costModel calleeCosts summary hb := by
  simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]; omega

/-- An `if` whose taken branch is bounded by its `costSum`. -/
theorem Exp.ite_steps_le_costSum {varTypes : List Ty} {t : Ty} (oracle : Oracle) (costModel : CostModel)
    (summary : CostSummary) (hb : Hb) (a : Atom varTypes .bool) (e₁ e₂ : Exp fnSigs varTypes t) (env : Env varTypes) (w : World)
    (h₁ : a.denote env = true → (e₁.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ e₁.costSum costModel calleeCosts summary hb)
    (h₂ : a.denote env = false → (e₂.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ e₂.costSum costModel calleeCosts summary hb) :
    ((Exp.ite a e₁ e₂).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (Exp.ite a e₁ e₂).costSum costModel calleeCosts summary hb := by
  simp only [Exp.exec, Exp.costSum]
  split
  · have := h₁ ‹_›; simp only; omega
  · have := h₂ ‹_›; simp only; omega

/-- A call of `n` that takes at most `c` steps, with its continuation bounded at the call's result.
-/
theorem Exp.callRefB_steps_le_costSum_at {varTypes ps os : List Ty} {r u : Ty} (oracle : Oracle) (costModel : CostModel)
    (base : String → String) (n : String) (c : Nat) (hb : Hb) (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (env : Env varTypes) (w : World) (hn : base name = n)
    (hc : (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).steps ≤ c)
    (hk : (k.exec oracle calleeSems costModel calleeCosts hb.up
      (.cons (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).world).steps ≤
        k.costSum costModel calleeCosts (.at base n c) hb.up) :
    ((Exp.callRefB name req body args k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      (Exp.callRefB name req body args k).costSum costModel calleeCosts (.at base n c) hb := by
  simp only [Exp.exec, Exp.costSum, CostSummary.charge_at, hn, ite_true]; omega

/-- A call of a function other than `n` whose body is bounded by its `costSum`, with its
continuation bounded at the call's result. -/
theorem Exp.callRefB_steps_le_costSum_body {varTypes ps os : List Ty} {r u : Ty} (oracle : Oracle)
    (costModel : CostModel) (base : String → String) (n : String) (c : Nat) (hb : Hb) (name : String)
    (req : Env ps → Prop) (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) (env : Env varTypes) (w : World) (hn : base name ≠ n)
    (hc : (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).steps ≤
      body.costSum costModel calleeCosts (.at base n c) (Hb.of !os.isEmpty))
    (hk : (k.exec oracle calleeSems costModel calleeCosts hb.up
      (.cons (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).world).steps ≤
        k.costSum costModel calleeCosts (.at base n c) hb.up) :
    ((Exp.callRefB name req body args k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      (Exp.callRefB name req body args k).costSum costModel calleeCosts (.at base n c) hb := by
  simp only [Exp.exec, Exp.costSum, CostSummary.charge_at, hn, ite_false]; omega

end

end Millipede

/-- Unfolds the steps of a term and its `costSum` bound one construct at a time, with the values
of calls rewritten by the lemmas given. -/
macro "cost_unfold" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Millipede.Exp.exec, Millipede.Exp.exec_val, Millipede.Exp.exec_world,
    Millipede.Exp.costSum, Millipede.RArgs.denote, Millipede.RArgs.writeBack, Millipede.Args.denote,
    Millipede.Atom.denote, Millipede.Env.get, Millipede.Place.get, Millipede.Prim.denote,
    Millipede.ovAt, Millipede.CostSummary.charge_at, Millipede.ovAts, Millipede.CostSummary.charge_ats_cons,
    Millipede.CostSummary.charge_ats_nil, Millipede.siteBase_instName, ne_eq, not_false_eq_true,
    Option.getD_some, Option.getD_none, Millipede.Hb.of, Bool.not_true, Bool.not_false,
    List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ite_true, ite_false,
    Millipede.Hb.up_copy, Millipede.RArgs.cost, Millipede.Prim.cost,
    Millipede.RArgs.depth, Millipede.RArgs.refs, Millipede.RArgs.ownWords, Millipede.Place.depth,
    Millipede.Place.set, Millipede.Env.set_here, Millipede.Env.set_there,
    $ls,*] <;>
    try simp only [Millipede.siteBase, String.reduceToList, Char.reduceBNe, Bool.and_self,
      List.takeWhile_cons_of_pos, List.takeWhile_nil, String.ofList_cons, String.reduceSingleton,
      String.ofList_nil, String.append_empty, String.reduceAppend, String.reduceEq, ite_true,
      ite_false, Option.getD_some, Option.getD_none])

/-- Splits the paths of an unfolded term and closes each by `omega` with the bounds in context. -/
macro "cost_close" : tactic =>
  `(tactic| (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at * <;> omega))

/-- `cost_close` with `grind`, which also bounds the calls left by their static costs. -/
macro "cost_close_grind" : tactic =>
  `(tactic| (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at * <;> grind [Millipede.Exp.exec_steps_le]))

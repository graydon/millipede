module

public import Millipede.Core.CostSum
public import Millipede.Meta.SiteName
meta import Millipede.Core.CostSum
meta import Millipede.Meta.SiteName

@[expose] public section

/-!
# Tactics for the server's cost proofs

`ovAt n c` is the cost summary that charges `c` to each call of an instance of the definition `n`.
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

/-! ## Bounds by a summary, one construct at a time

The lemmas below bound a run of a term by its `costSum` under the summary `.at base n c`, peeling
one construct at a time, so that a proof follows the path of a run only through the calls of `n`
and charges the rest of the term its static cost. -/

section
variable {Δ : List FSig} {S : FEnv Δ} {C : CostEnv Δ}

/-- A term that makes no call of `n` takes at most its cost under the summary of `n`. -/
theorem Exp.steps_le_costSum_at (ω : Oracle) (κ : CostModel) (base : String → String) (n : String)
    (c : Nat) {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Δ Γ t) (h : e.mentions base n = false)
    (env : Env Γ) (w : World) :
    (e.exec ω S κ C hb env w).steps ≤ e.costSum κ C (.at base n c) hb := by
  rw [Exp.costSum_at_of_mentions κ base n c hb e h]; exact e.exec_steps_le ω κ env w

/-- A `let` whose bound term and scope are each bounded by their `costSum`, the scope at the bound
value. -/
theorem Exp.let_steps_le_costSum {Γ : List Ty} {s t : Ty} (ω : Oracle) (κ : CostModel)
    (σ : CostSummary) (hb : Hb) (e₁ : Exp Δ Γ s) (e₂ : Exp Δ (s :: Γ) t) (env : Env Γ) (w : World)
    (h₁ : (e₁.exec ω S κ C .copy env w).steps ≤ e₁.costSum κ C σ .copy)
    (h₂ : (e₂.exec ω S κ C hb.up (.cons (e₁.denote ω S env w).1 env) (e₁.denote ω S env w).2).steps ≤
      e₂.costSum κ C σ hb.up) :
    ((Exp.let_ e₁ e₂).exec ω S κ C hb env w).steps ≤ (Exp.let_ e₁ e₂).costSum κ C σ hb := by
  simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]; omega

/-- An `if` whose taken branch is bounded by its `costSum`. -/
theorem Exp.ite_steps_le_costSum {Γ : List Ty} {t : Ty} (ω : Oracle) (κ : CostModel)
    (σ : CostSummary) (hb : Hb) (a : Atom Γ .bool) (e₁ e₂ : Exp Δ Γ t) (env : Env Γ) (w : World)
    (h₁ : a.denote env = true → (e₁.exec ω S κ C hb env w).steps ≤ e₁.costSum κ C σ hb)
    (h₂ : a.denote env = false → (e₂.exec ω S κ C hb env w).steps ≤ e₂.costSum κ C σ hb) :
    ((Exp.ite a e₁ e₂).exec ω S κ C hb env w).steps ≤ (Exp.ite a e₁ e₂).costSum κ C σ hb := by
  simp only [Exp.exec, Exp.costSum]
  split
  · have := h₁ ‹_›; simp only; omega
  · have := h₂ ‹_›; simp only; omega

/-- A call of `n` that takes at most `c` steps, with its continuation bounded at the call's result. -/
theorem Exp.callRefB_steps_le_costSum_at {Γ ps os : List Ty} {r u : Ty} (ω : Oracle) (κ : CostModel)
    (base : String → String) (n : String) (c : Nat) (hb : Hb) (name : String) (req : Env ps → Prop)
    (body : Exp Δ ps (.pair r (.tup os))) (args : RArgs Γ ps os) (k : Exp Δ (r :: Γ) u)
    (env : Env Γ) (w : World) (hn : base name = n)
    (hc : (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).steps ≤ c)
    (hk : (k.exec ω S κ C hb.up
      (.cons (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).world).steps ≤
        k.costSum κ C (.at base n c) hb.up) :
    ((Exp.callRefB name req body args k).exec ω S κ C hb env w).steps ≤
      (Exp.callRefB name req body args k).costSum κ C (.at base n c) hb := by
  simp only [Exp.exec, Exp.costSum, CostSummary.charge_at, hn, ite_true]; omega

/-- A call of a function other than `n` whose body is bounded by its `costSum`, with its
continuation bounded at the call's result. -/
theorem Exp.callRefB_steps_le_costSum_body {Γ ps os : List Ty} {r u : Ty} (ω : Oracle)
    (κ : CostModel) (base : String → String) (n : String) (c : Nat) (hb : Hb) (name : String)
    (req : Env ps → Prop) (body : Exp Δ ps (.pair r (.tup os))) (args : RArgs Γ ps os)
    (k : Exp Δ (r :: Γ) u) (env : Env Γ) (w : World) (hn : base name ≠ n)
    (hc : (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).steps ≤
      body.costSum κ C (.at base n c) (Hb.of !os.isEmpty))
    (hk : (k.exec ω S κ C hb.up
      (.cons (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).world).steps ≤
        k.costSum κ C (.at base n c) hb.up) :
    ((Exp.callRefB name req body args k).exec ω S κ C hb env w).steps ≤
      (Exp.callRefB name req body args k).costSum κ C (.at base n c) hb := by
  simp only [Exp.exec, Exp.costSum, CostSummary.charge_at, hn, ite_false]; omega

end

end Millipede

/-- Unfolds the steps of a term and its `costSum` bound one construct at a time, with the values
of calls rewritten by the lemmas given. -/
macro "cost_unfold" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Millipede.Exp.exec, Millipede.Exp.exec_val, Millipede.Exp.exec_world,
    Millipede.Exp.costSum, Millipede.RArgs.denote, Millipede.RArgs.writeBack, Millipede.Args.denote,
    Millipede.Atom.denote, Millipede.Env.get, Millipede.Place.get, Millipede.Prim.denote,
    Millipede.ovAt, Millipede.CostSummary.charge_at, Millipede.siteBase_instName, ne_eq, not_false_eq_true,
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

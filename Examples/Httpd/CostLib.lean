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

module

public import Millipede.Meta.Ops

/-!
# The rules of failure atomicity

A function marked `atomic` leaves its exclusive parameters as they were when it returns `err`.
`post_and` lets `mp def` prove that half of its postcondition apart from the `ensures` clause, and
`keeps` is what the guarantee buys a caller: an invariant kept on the paths that give `ok` is kept
on every path.
-/

namespace Millipede.Atomic

open Std.WP in
/-- Two triples of one `Option` program under one precondition give the triple of the conjunction
of their postconditions, because the program has one result. `mp def` proves the specification of
an atomic function from its triple of atomicity and a triple of the `ensures` clause alone. -/
public theorem post_and {α : Type} {x : Option α} {pre : Prop} {ensures atomic : α → Prop}
    (hensures : Std.WP.Triple x pre ensures Lean.Order.bot)
    (hatomic : Std.WP.Triple x pre atomic Lean.Order.bot) :
    Std.WP.Triple x pre (fun r => ensures r ∧ atomic r) Lean.Order.bot := by
  refine ⟨fun hpre => ?_⟩
  obtain ⟨r, hr, hens⟩ := Triple.option_some hensures hpre
  obtain ⟨r', hr', hat⟩ := Triple.option_some hatomic hpre
  cases hr.symm.trans hr'
  subst hr
  exact ⟨hens, hat⟩

/-- The elements before a cut, the cut, and the elements after it make up the list again. When a
callee lent the cut `&mut a[lo...<hi]` gives its elements back unchanged, the caller's write-back
of them is this list, so `grind` reads that the array is as it was. The equation holds for every
`lo` and `len`, because `take` and `drop` are total, so the only fact it needs is that the cut ends
at `hi`. The end is a variable of the pattern, since `grind` folds a sum of numerals such as
`1 + 2` into `3`, and the pattern would not match the sum. -/
public theorem cut_restore {α : Type} (l : List α) (lo len hi : Nat) (h : hi = lo + len) :
    l.take lo ++ (l.drop lo).take len ++ l.drop hi = l := by
  rw [h, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

grind_pattern cut_restore => l.take lo ++ (l.drop lo).take len ++ l.drop hi

/-- An array is determined by its list of elements. The write-back of a slice is stated over the
array's list, so `grind` reads with this that an array whose list is unchanged is unchanged. -/
@[grind inj]
public theorem toList_injective {α : Type} {n : Nat} :
    Function.Injective (Vector.toList : Vector α n → List α) := fun _ _ h => Vector.toList_inj.mp h

/-- A call that leaves the state `s` as it was when it returns `err`, and keeps the invariant
`inv` when it returns `ok`, keeps `inv` whatever it returns. -/
public theorem keeps {ε α σ : Type} {inv : σ → Prop} {r : Result ε α} {s s' : σ}
    (hatomic : ∀ e, r = err e → s' = s) (hok : ∀ a, r = ok a → inv s → inv s') :
    inv s → inv s' := by
  cases r with
  | ok a => exact hok a rfl
  | err e =>
    intro h
    rw [hatomic e rfl]
    exact h

end Millipede.Atomic

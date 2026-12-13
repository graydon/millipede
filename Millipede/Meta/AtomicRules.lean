module

public import Millipede.Meta.Ops

/-!
# The rules of failure atomicity

A function marked `atomic` leaves its exclusive parameters as they were when it returns `err`.
`post_and` lets `mp def` prove that half of its postcondition apart from the `ensures` clause, and
`keeps` is what the guarantee buys a caller: an invariant kept on the paths that give `ok` is kept
on every path.
-/

@[expose] public section

namespace Millipede.Atomic

open Std.WP in
/-- Two triples of one `Option` program under one precondition give the triple of the conjunction
of their postconditions, because the program has one result. `mp def` proves the specification of
an atomic function from its triple of atomicity and a triple of the `ensures` clause alone. -/
theorem post_and {α : Type} {x : Option α} {pre : Prop} {ensures atomic : α → Prop}
    (hensures : Std.WP.Triple x pre ensures Lean.Order.bot)
    (hatomic : Std.WP.Triple x pre atomic Lean.Order.bot) :
    Std.WP.Triple x pre (fun r => ensures r ∧ atomic r) Lean.Order.bot := by
  refine ⟨fun hpre => ?_⟩
  obtain ⟨r, hr, hens⟩ := Triple.option_some hensures hpre
  obtain ⟨r', hr', hat⟩ := Triple.option_some hatomic hpre
  cases hr.symm.trans hr'
  subst hr
  exact ⟨hens, hat⟩

/-- A call that leaves the state `s` as it was when it returns `err`, and keeps the invariant
`inv` when it returns `ok`, keeps `inv` whatever it returns. -/
theorem keeps {ε α σ : Type} {inv : σ → Prop} {r : Result ε α} {s s' : σ}
    (hatomic : ∀ e, r = err e → s' = s) (hok : ∀ a, r = ok a → inv s → inv s') :
    inv s → inv s' := by
  cases r with
  | ok a => exact hok a rfl
  | err e => intro h; rw [hatomic e rfl]; exact h

end Millipede.Atomic

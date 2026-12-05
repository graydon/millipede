module

@[expose] public section

/-!
# The grid of recorded bounds

A module records each bound rounded up to a grid whose step grows with the bound (`Mod.slack`), so
an edit that keeps a bound below the next grid point keeps the recorded value. `Mod.le_slack` says
the rounded value is at least the bound.
-/

namespace Millipede.Mod

/-- The step of the grid on which `slack` rounds a value of magnitude `a`: 8, or an eighth of a
power of two near `a`. -/
def slackStep (a : Nat) : Nat := max 8 (2 ^ (Nat.log2 a - 3))

/-- The value `v` rounded up to the grid of `slackStep`, which is at least `v` and exceeds it by
less than a step, so a change of `v` that stays below the next grid point keeps the result. -/
def slack (v : Int) : Int :=
  let s : Int := slackStep v.natAbs
  Int.neg ((-v) / s) * s

/-- A value is at most its rounded value. -/
theorem le_slack (v : Int) : v ≤ slack v := by
  unfold slack
  have hs : (0 : Int) < slackStep v.natAbs := by
    unfold slackStep; have := Nat.le_max_left 8 (2 ^ (Nat.log2 v.natAbs - 3)); omega
  generalize (slackStep v.natAbs : Int) = s at hs ⊢
  have h1 := Int.emod_add_ediv_mul (-v) s
  have h2 := Int.emod_nonneg (-v) (Int.ne_of_gt hs)
  have h3 := Int.emod_lt_of_pos (-v) hs
  have h4 : Int.neg (-v / s) * s = -(-v / s * s) := Int.neg_mul _ _
  rw [h4]
  omega

end Millipede.Mod

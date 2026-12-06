module

public import Millipede.Meta

/-!
# Tests of what a function sees of another function of its own module

A call to a function of the same module is proved exactly as a call to an import, so once
`mp def g` has made its proofs, the rest of the module sees `g` only through its declaration and
contract. `unfold g`, `simp [g]`, `rfl` and `decide` reach no body of `g` or of `g.core`, and a
proof of another function that relies on `g`'s body by any route, here by unfolding everything
or through a lemma proved that way, is refused by `mp prove`. A proof through `g`'s contract is
accepted.

The tests catch seeded bugs, each of which makes a `#guard_msgs` fail. When `mp def` does not
make the bodies irreducible, the `rfl` and both `decide` examples succeed, and when `tryProve`
does not check a proof again with the other bodies sealed, both `mp prove` commands are
accepted. The `simp [g]` example fails because the equation of `g` gives only the hidden
definition that holds its body.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiSame

mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5

-- a function whose specification follows from `g`'s contract, which `mp def` proves
#guard_msgs (drop warning) in
mp def atLeastTwo ensures result ≥ 2 : UInt64 := g 2
#check (atLeastTwo.spec : _)

/-! ## The bodies of `g` are not visible -/

/--
error: unsolved goals
⊢ g_body✝ 2 = some 7
-/
#guard_msgs in
example : g 2 = some 7 := by simp [g]

/--
error: Tactic `rfl` failed: The left-hand side
  g_body✝ 2
is not definitionally equal to the right-hand side
  some 7

⊢ g_body✝ 2 = some 7
-/
#guard_msgs in
example : g 2 = some 7 := by unfold g; rfl

/-- error: Tactic `decide` failed to reduce -/
#guard_msgs (substring := true) in
example : g 2 = some 7 := by decide

/-- error: Tactic `decide` failed to reduce -/
#guard_msgs (substring := true) in
example : g.core.name = "Millipede.Examples.MultiSame.g" := by simp [g.core]; decide

/-! ## A proof that relies on the body of `g` is refused -/

/-- A lemma that unfolds every body, as no proof of a Millipede function may. -/
theorem g_two : g 2 = pure 7 := by with_unfolding_all decide

-- a function whose specification does not follow from `g`'s contract, which `mp def` leaves
#guard_msgs (drop warning) in
mp def exactlySeven ensures result = 7 : UInt64 := g 2

/--
error: `Millipede.Examples.MultiSame.exactlySeven.spec` is refused: the proof unfolds the body of another function of this module, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove exactlySeven by
  simp only [exactlySeven, exactlySeven.Pre, exactlySeven.Post]
  rw [show g 2 = pure 7 by with_unfolding_all decide]
  vcgen
  all_goals simp

/--
error: `Millipede.Examples.MultiSame.exactlySeven.spec` is refused: the proof uses `Millipede.Examples.MultiSame.g_two`, which unfolds the body of another function of this module, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove exactlySeven by
  simp only [exactlySeven, exactlySeven.Pre, exactlySeven.Post, g_two]
  vcgen
  all_goals simp

end Millipede.Examples.MultiSame

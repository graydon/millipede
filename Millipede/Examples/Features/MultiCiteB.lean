module

public import Millipede.Meta
public import Millipede.Examples.Features.MultiCiteH

/-!
# Tests of what a proof may cite across modules and within one module

A proof that `mp def` or `mp prove` accepts may use a statement about another function only when
it is one of that function's contract theorems as `mp def` and `mp prove` made them, which the
function's module records. In `MultiCiteB`, `atLeastTwo` is proved through `g.spec`, which is
recorded, and is accepted, while `exactlySeven`'s proofs through `g_two` of `MultiCiteA` and through
`MultiCiteH`'s copy of it are refused. `scripts/test-multimodule.sh` checks the same of a copy
proved in a module that imports `MultiCiteA` with `import all`.

In `MultiSame`, a call to a function of the same module sees `g` only through its declaration and
contract once `mp def g` has made its proofs. `unfold g`, `simp [g]`, `rfl` and `decide` reach no
body of `g` or `g.core`, a proof that relies on `g`'s body is refused by `mp prove`, and a
hand-written theorem under the reserved name `h.spec` is neither accepted as a contract nor
replaced by `mp prove h`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiCiteB

open Millipede.Examples.MultiCite

-- a function whose specification follows from `g`'s contract, which `mp def` proves
#guard_msgs (drop warning) in
mp def atLeastTwo ensures result ≥ 2 : UInt64 := g 2
example := atLeastTwo.spec

-- a function whose specification does not follow from `g`'s contract
#guard_msgs (drop warning) in
public mp def exactlySeven ensures result = 7 : UInt64 := g 2

/--
error: `Millipede.Examples.MultiCiteB.exactlySeven.spec` is refused: the proof uses `Millipede.Examples.MultiCite.g_two`, a statement about `Millipede.Examples.MultiCite.g` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove exactlySeven by
  simp only [exactlySeven, exactlySeven.Pre, exactlySeven.Post, g_two]
  vcgen
  all_goals simp

/--
error: `Millipede.Examples.MultiCiteB.exactlySeven.spec` is refused: the proof uses `Millipede.Examples.MultiCiteH.g_two`, a statement about `Millipede.Examples.MultiCite.g` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove exactlySeven by
  simp only [exactlySeven, exactlySeven.Pre, exactlySeven.Post, MultiCiteH.g_two]
  vcgen
  all_goals simp

end Millipede.Examples.MultiCiteB

namespace Millipede.Examples.MultiSame

public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5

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
public mp def exactlySeven ensures result = 7 : UInt64 := g 2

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
error: `Millipede.Examples.MultiSame.exactlySeven.spec` is refused: the proof uses `Millipede.Examples.MultiSame.g_two`, a statement about `Millipede.Examples.MultiSame.g` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove exactlySeven by
  simp only [exactlySeven, exactlySeven.Pre, exactlySeven.Post, g_two]
  vcgen
  all_goals simp

/-! ## A theorem under a contract theorem's name is not a contract -/

-- a function whose specification `mp def` cannot prove, so that it does not make `h.spec`
#guard_msgs (drop warning) in
public mp def h (x : UInt64) ensures result = 0 : UInt64 := x +% 5

/-- A theorem under the name of `h`'s specification, proved from `h`'s body. -/
public theorem h.spec : h 2 = pure 7 := by with_unfolding_all decide

#guard_msgs (drop warning) in
public mp def sevenOfH ensures result = 7 : UInt64 := h 2

/--
error: `Millipede.Examples.MultiSame.sevenOfH.spec` is refused: the proof uses `Millipede.Examples.MultiSame.h.spec`, a statement about `Millipede.Examples.MultiSame.h` that is not one of its contract theorems as `mp def` and `mp prove` made them, which a proof sees only through its declaration and contract
-/
#guard_msgs in
mp prove sevenOfH by
  simp only [sevenOfH, sevenOfH.Pre, sevenOfH.Post, h.spec]
  vcgen
  all_goals simp

/--
error: `Millipede.Examples.MultiSame.h.spec` is refused: a declaration that `mp` did not make has its name, which is reserved for a contract theorem of `Millipede.Examples.MultiSame.h`
-/
#guard_msgs in
mp prove h by
  intro x
  vcgen [h, h.Pre, h.Post]
  all_goals simp

end Millipede.Examples.MultiSame

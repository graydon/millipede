module

public import Millipede.Examples.MultiB
open Millipede

/-!
# Tests of what a module sees of the modules it imports

This module imports `Millipede.Examples.MultiB` and through it `MultiA` without `import all`, so
it sees each function of those modules as a caller does. The declaration and contract of
`digitOf` are visible and reduce, while its normal form and its Core term are not, so a proof
that would unfold either fails. The interface of `MultiA` publishes the body of the `inline`
function `isDigit` and no other body. The proof of `pushDigit.spec` in `MultiB` goes through
`vcgen` with the specifications of `MultiA`'s functions, because their normal forms do not
unfold there either.

The tests of what is hidden catch a seeded bug: when `mp def` gives the normal form without
`@[no_expose]`, or adds `f.core` while exporting, the `unfold` succeeds and `#guard_msgs` fails.
-/

namespace Millipede.Examples.Multi

/-! ## Visible: the declaration and the contract -/

example : digitOf.sig = { params := [.scalar .u64], result := .scalar .u64 } := rfl
example : digitOf.Pre 7 := trivial
#check (pushDigit.spec : ∀ _ _, _)
example : digitOf.cost ≤ 4096 := by decide
example : MultiA.interface.exports.map (·.name) =
    ["Millipede.Examples.Multi.isDigit", "Millipede.Examples.Multi.digitOf"] := by decide
example : MultiA.interface.exports.map (·.inlineBody.isSome) = [true, false] := by decide

/-! ## Hidden: the normal form, the Core term and the proofs -/

/--
error: Tactic `unfold` failed to unfold `digitOf` in
  digitOf 50 = some 2
-/
#guard_msgs in
example : digitOf 50 = some 2 := by unfold digitOf

/--
error: Tactic `unfold` failed to unfold `pushDigit` in
  pushDigit 1 50 = some 12
-/
#guard_msgs in
example : pushDigit 1 50 = some 12 := by unfold pushDigit

/--
error: Tactic `unfold` failed to unfold `digitOf.core` in
  digitOf.core.inline = false
-/
#guard_msgs in
example : digitOf.core.inline = false := by unfold digitOf.core

end Millipede.Examples.Multi

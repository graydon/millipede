module

public import Millipede.Examples.MultiB
meta import Millipede.Examples.MultiA
open Millipede

/-!
# Tests of what a module sees of the modules it imports

This module imports `Millipede.Examples.MultiB` and through it `MultiA` without `import all`, so
it sees each function of those modules as a caller does. The declaration and contract of
`digitOf` are visible and reduce, while its normal form does not unfold and its Core term cannot
be named. The interface of `MultiA` publishes the body of the `inline` function `isDigit` and no
other body. The proof of `pushDigit.spec` in `MultiB` goes through `vcgen` with the
specifications of `MultiA`'s functions, because their normal forms do not unfold there either.
The module also imports `MultiA` for evaluation, as `#eval` would need, and still cannot run the
normal form of `digitOf`, because it is noncomputable. The compiled code that this import loads
holds no Core term either, as `scripts/test-multimodule.sh` checks, because `mp def` adds the
Core term to the kernel without compiling it.

The tests of what is hidden catch seeded bugs, each of which makes a `#guard_msgs` fail: when
`mp def` gives the normal form without `@[no_expose]` the `unfold` succeeds, when it adds `f.core`
under a public name the Core term elaborates and evaluates, and when it gives a computable normal
form `#eval digitOf 50` prints `some 2`.
-/

namespace Millipede.Examples.Multi

/-! ## Visible: the declaration and the contract -/

example : digitOf.sig = { params := [.scalar .u64], result := .scalar .u64 } := rfl
example : digitOf.Pre 7 := trivial
#check (pushDigit.spec : ∀ _ _, _)
example : digitOf.cost ≤ 4096 := by decide
example : MultiA.interface.exports.map (·.name) =
    ["Millipede.Examples.Multi.isDigit", "Millipede.Examples.Multi.digitOf",
      "Millipede.Examples.Multi.orZero"] := by decide
example : MultiA.interface.exports.map (·.inlineBody.isSome) = [true, false, false] := by decide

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

/-- error: Unknown constant `Millipede.Examples.Multi.digitOf.core` -/
#guard_msgs in
example : Core.Fn := digitOf.core

/-- error: Unknown constant `Millipede.Examples.Multi.digitOf.core` -/
#guard_msgs in
#eval digitOf.core

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'digitOf', which is 'noncomputable'
-/
#guard_msgs in
#eval digitOf 50

end Millipede.Examples.Multi

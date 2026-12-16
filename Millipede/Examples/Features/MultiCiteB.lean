module

public import Millipede.Meta
public import Millipede.Examples.Features.MultiCiteH

/-!
# Tests of what a proof may cite of another module's function

A proof that `mp def` or `mp prove` accepts may use a statement about another function only when
it is one of that function's contract theorems as `mp def` and `mp prove` made them, which the
function's module records. `atLeastTwo` is proved through `g.spec`, which is recorded, and is
accepted. `exactlySeven` does not follow from `g`'s contract, and its proofs through `g_two`, a
fact about `g` that `MultiCiteA` proved from `g`'s body, and through `MultiCiteH`'s copy of it,
are refused. `scripts/test-multimodule.sh` checks the same of a copy proved in a module that
imports `MultiCiteA` with `import all`.

The tests catch the seeded bug of `checkSealed` skipping the statements of the constants it does
not check again, the check before this one, which only checked this module's constants: both
`mp prove` commands are then accepted and their `#guard_msgs` fail.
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

module

public import Millipede.Meta

/-!
# A function with a fact about its body that is not its contract

`MultiCiteA` defines `g` and proves `g_two`, a fact about `g`'s normal form, from `g`'s body,
which its own module sees. `g_two` is public, so an importer sees its statement, but it is not one
of the contract theorems that `mp def` made of `g`. `MultiCiteB` checks that a proof of a
Millipede function may use `g.spec` and may not use `g_two`, either from here or through
`MultiCiteH`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiCite

public mp def g (x : UInt64) requires x < 100 ensures result ≥ x : UInt64 := x +% 5

/-- A fact about `g`'s normal form, read off its body by unfolding everything. -/
public theorem g_two : g 2 = pure 7 := by with_unfolding_all decide

end Millipede.Examples.MultiCite

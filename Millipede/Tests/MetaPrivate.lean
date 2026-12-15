module

public import Millipede.Meta.Program

/-!
# Tests of private functions

A private function's names are private to the module, its record is kept from the module's public
part, and its unit's interface leaves it out. A caller in the same module cites its contract as it
would an import's, as `quarter` cites `half`'s. A public `inline` function publishes its body, so
one that calls a private function is refused, and so is a public function whose contract names a
private one, which the module's public part would hold. `MultiPrivA` and `MultiPrivB` test what an
importer sees, and `scripts/test-multimodule.sh` the object, the link and the rebuilds.

Dropping the refusal of a public `inline` function, or of a public contract that names a private
function, makes the `#guard_msgs` of `halfInline` or `namesPrivate` fail.
-/

set_option experimental.vcgen true
set_option mp.privateByDefault true

namespace MetaPrivate

private mp def half (x : UInt64) ensures result ≤ x : UInt64 := x >>> 1

-- a caller in the same module, whose proof cites `half`'s contract
public mp def quarter (x : UInt64) ensures result ≤ x : UInt64 := half (half x)

-- a private function proved by `mp prove`, which finds it by the name the module sees
set_option mp.autoProve false in
private mp def same (x : UInt64) requires x ≤ 7 ensures result ≤ 7 : UInt64 := x

mp prove same by
  intro x
  vcgen [same, same.Pre, same.Post]
  all_goals simp_all [same.Pre, same.Post]

#check (same.spec : ∀ _, _)

/--
error: `halfInline` is public and marked `inline`, so importers substitute its body, but the body calls `MetaPrivate.half`, which is private to this module; make `halfInline` private, or `MetaPrivate.half` public
-/
#guard_msgs in
public mp def inline halfInline (x : UInt64) : UInt64 := half x

-- a private `inline` function may call one
private mp def inline halfAgain (x : UInt64) : UInt64 := half x

/--
error: `namesPrivate` is public, but its postcondition names `MetaPrivate.half`, which is private to this module; make `namesPrivate` private, or `MetaPrivate.half` public
-/
#guard_msgs in
public mp def namesPrivate (x : UInt64) ensures half.Post = half.Post : UInt64 := half x

-- a private function's contract may name one
private mp def namesPrivateToo (x : UInt64) ensures half.Post = half.Post : UInt64 := half x

end MetaPrivate

mp unit

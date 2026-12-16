module

public import Millipede.Meta

/-!
# A module with private functions

`MultiPrivA` exports `twice` and `countDigits`, which are marked `public`, and keeps its helpers
private: `digitVal` by its `private` mark, and `isSep` by default, since it is written without
either. A private function's declaration, contract and theorems are private to this module, so an
importer can neither name nor call it, and an object file holds its symbol as a local one. `countDigits` cites `digitVal`'s
contract as it would an import's. `scripts/test-multimodule.sh` edits the contract of `digitVal` on
the line marked PRIV-A-CONTRACT and checks that the public part of this module stays as it was, so
that Lake rebuilds no importer, and edits the contract of `twice` on the line marked PRIV-A-PUBLIC,
which must change it. It also links `MultiPrivB`'s program, which calls `countDigits`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiPriv

private mp def digitVal (c : UInt64)
    ensures result ≤ 9 : UInt64 := -- PRIV-A-CONTRACT
  if 48 ≤ c && c ≤ 57 then c -% 48 else 0

mp def inline isSep (c : UInt64) : Bool := c == 32

public mp def twice (x : UInt64)
    requires x < 1000 -- PRIV-A-PUBLIC
    ensures result = 2 * x : UInt64 := x +% x

-- the sum of the digit values of the low two bytes of `w`, which the contract of `digitVal`
-- bounds
public mp def countDigits (w : UInt64) ensures result ≤ 18 : UInt64 := do
  let a : UInt64 := w &&& 255
  let b : UInt64 := (w >>> 8) &&& 255
  let s : UInt64 := if isSep a then 0 else digitVal a
  s +% digitVal b

end Millipede.Examples.MultiPriv

mp unit

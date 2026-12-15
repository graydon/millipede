module

public import Millipede.Meta

/-!
# A module with private functions

`MultiPrivA` exports `countDigits` and keeps its helpers private. `digitVal` is private by its
`private` mark, and `isSep` by `mp.privateByDefault`, since it is written without `public` or
`private` outside a `public section`; `twice` is public by its `public` mark, and `inSection` by
the `public section` it is in, whose `privateInSection` is private by its mark. A private function's
declaration, contract and theorems are private to this module, so an importer can neither name nor
call it, and an object file holds its symbol as a local one. `countDigits` cites `digitVal`'s
contract as it would an import's. `scripts/test-multimodule.sh` edits the contract of `digitVal` on
the line marked PRIV-A-CONTRACT and checks that the public part of this module stays as it was, so
that Lake rebuilds no importer, and edits the contract of `twice` on the line marked PRIV-A-PUBLIC,
which must change it. It also links `MultiPrivB`'s program, which calls `countDigits`.
-/

set_option experimental.vcgen true
set_option mp.privateByDefault true

namespace Millipede.Examples.MultiPriv

private mp def digitVal (c : UInt64)
    ensures result ≤ 9 : UInt64 := -- PRIV-A-CONTRACT
  if 48 ≤ c && c ≤ 57 then c -% 48 else 0

mp def inline isSep (c : UInt64) : Bool := c == 32

public mp def twice (x : UInt64)
    requires x < 1000 -- PRIV-A-PUBLIC
    ensures result = 2 * x : UInt64 := x +% x

public section
-- public, as a declaration in a `public section` is, and its neighbour private by its mark
mp def inSection (x : UInt64) : UInt64 := x
private mp def privateInSection (x : UInt64) : UInt64 := x
end

-- the sum of the digit values of the low two bytes of `w`, which the contract of `digitVal`
-- bounds
public mp def countDigits (w : UInt64) ensures result ≤ 18 : UInt64 := do
  let a : UInt64 := w &&& 255
  let b : UInt64 := (w >>> 8) &&& 255
  let s : UInt64 := if isSep a then 0 else digitVal a
  s +% digitVal b

end Millipede.Examples.MultiPriv

mp unit

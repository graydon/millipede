module

public import Millipede.Meta

/-!
# Seeded bugs of the examples

This module holds two functions of the examples with a bug each, under the names, and so the
symbols, of the functions they replace: `kindOf` of `Millipede.Examples.Basic`, whose table holds
92 where the right one holds 91, and `upperOf` of `Millipede.Examples.Upper`, which leaves `z` in
lower case. It is compiled alone by `mp unit` like every module, and no module imports it,
since it shares its names with Basic and Upper. `scripts/test-examples.sh` links its object in
place of the right functions and checks that the runs on the corpus then fail.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

mp def kindOf (c : UInt64) : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 92, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

mp def upperOf (c : UInt64) : UInt64 :=
  if 97 ≤ c && c ≤ 121 then c - 32 else c

end Millipede.Examples

mp unit

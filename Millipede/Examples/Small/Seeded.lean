module

public import Millipede.Meta

/-!
# Seeded bugs of the examples

This module holds three functions of the examples with a bug each, under the names, and so the
symbols, of the functions they replace: `kindOf` of `Millipede.Examples.Small.Basic`, whose table holds
92 where the right one holds 91, `upperOf` of `Millipede.Examples.Small.Upper`, which leaves `z` in
lower case, and `verdict` of `Millipede.Examples.Gzip.Gzip`, which accepts every gzip trailer. It is
compiled alone by `mp unit` like every module, and no module imports it, since it shares its
names with the modules it seeds. The trailer that `verdict` takes by reference is read here as
an array of two words, which is passed as the same pointer. `scripts/test-examples.sh` links its object in
place of the right functions and checks that the runs on the corpus then fail.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

public mp def kindOf (c : UInt64) : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 92, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

public mp def upperOf (c : UInt64) : UInt64 :=
  if 97 ≤ c && c ≤ 121 then c - 32 else c

end Millipede.Examples

namespace Millipede.Examples.Deflate

public mp def verdict (_want : &(Arr UInt64 2)) (_crc : UInt64) (_size : UInt64) : UInt64 := 0

end Millipede.Examples.Deflate

mp unit

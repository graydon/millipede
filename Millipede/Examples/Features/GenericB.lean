module

public import Millipede.Examples.Features.GenericA

/-!
# A module that calls a generic function at one instance

`GenericB` declares the root of the program `generic` and its `init`, which fills the root's four
words with 7 through `fill` at `UInt64` and 4. It sees `fill` only through its declaration, and
its unit lists the instance it calls, which the driver compiles in `GenericA`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Generic

/-- The root of `generic`: four words and sixteen bytes. This is data. -/
public structure GenRoot where
  /-- the words, which `init` and `step` fill with 7 -/
  words : Arr UInt64 4
  /-- the bytes, which `step` fills with 3 -/
  bytes : Arr UInt8 16
  deriving Data

public mp def genInit (r : &mut GenRoot) : Unit := do
  fill (&mut r.words) 7

end Millipede.Examples.Generic

mp unit

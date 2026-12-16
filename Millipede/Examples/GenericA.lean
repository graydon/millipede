module

public import Millipede.Meta

/-!
# A module of generic functions

`GenericA` defines two generic functions on arrays, which the modules `GenericB` and `GenericC`
call at different types and lengths. `fill` is generic over the element type `T` and the length
`n` and writes one value into every element. `total` is generic over the length and sums the words
of an array, wrapping. Each is checked and its specification proved once, for every value of its
variables, and its declaration states its cost and stack as functions of them. The unit of this
module holds their bodies, from which the driver compiles each instance a program calls once, so
an edit of a body that keeps the declarations rebuilds no importer.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Generic

-- the type of the elements of an array
variable {T : Type}
-- the length of an array
variable {n : Nat}

public mp def fill (a : &mut (Arr T n)) (x : T) : Unit := do
  for i in 0...<n do
    a[i] := x

public mp def total (a : &(Arr UInt64 n)) : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<n do
    -- the marked line, which scripts/test-multimodule.sh edits to check that importers stay as
    -- they were when the body of a generic function changes and its declaration does not
    s := s +% a[i] -- GENERIC-A-BODY
  s

end Millipede.Examples.Generic

mp unit

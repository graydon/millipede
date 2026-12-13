module

public import Millipede.Meta

/-!
# A generic helper on arrays

`StackA` defines `put`, which writes one element of an array and is generic over the element type
and the length. `StackB` calls it from its own generic functions at their own type and length, so
the instance of `put` that a program needs is known only once the program's instance of the stack
is, and the driver compiles it here, in this module's unit.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

@[expose] public section

namespace Millipede.Examples.Stack

-- the type of the elements
variable {T : Type}
-- the length of the array
variable {n : Nat}

-- writing an element of an array writes it in the list of the elements
attribute [local grind =] Vector.toList_set

mp def put (a : &mut (Arr T n)) (i : usize) (x : T) requires i < n ensures a'.toList = a.toList.set i x :
    Unit := do
  a[i] := x

end Millipede.Examples.Stack

mp unit

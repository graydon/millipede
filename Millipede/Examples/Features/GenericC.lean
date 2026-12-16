module

public import Millipede.Examples.Features.GenericB

/-!
# A program that calls generic functions at several instances

`generic` is linked from three modules. Its `init`, in `GenericB`, fills the root's words with 7.
Its `step` fills the root's bytes with 3 through `fill` at `UInt8` and 16, fills the words again
through the instance `GenericB` calls, and exits with the total of the words and one byte, 31.
The driver collects the instances that the units of `GenericB` and this module list, removes the
duplicate, and compiles the three instances once each in `GenericA`, from the bodies its unit
holds. The trace contract of `step` says that every call it makes is the exit. `scripts/test-multimodule.sh` links the program and runs it.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Generic

mp extern syscall 60 genExit (status : UInt64) : UInt64

public mp def genStep (r : &mut GenRoot) ensures Trace.Always (Trace.Calls (.syscall 60)) events :
    Unit := do
  fill (&mut r.bytes) 3
  fill (&mut r.words) 7
  let t := total (&r.words)
  let _ := genExit (t +% r.bytes[5].toUInt64)

mp program generic units [Millipede.Examples.Features.GenericA, Millipede.Examples.Features.GenericB]
  (root : GenRoot) init genInit step genStep invariant fun _ => True

end Millipede.Examples.Generic

mp unit

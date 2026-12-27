module

public import Millipede.Meta

/-!
# First sibling module for cross-module extern agreement tests
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.CrossExternA

mp extern c "mp_cross_c" crossPut (b : UInt64) effects [stdio.out] stack 32 cost 64 : UInt64
mp extern syscall 60 crossExit (status : UInt64) effects [proc] : UInt64

public mp def crossInit (r : &mut UInt64) (io : &Cap "stdio.out") effects [stdio.out] : Unit := do
  let _ := crossPut 1

mp unit

end Millipede.Tests.Programs.CrossExternA

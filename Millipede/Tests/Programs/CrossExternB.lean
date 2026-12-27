module

public import Millipede.Meta

/-!
# Conflicting sibling module for cross-module extern agreement tests
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.CrossExternB

mp extern c "mp_cross_c" crossPutB (b : UInt64) effects [net.send] stack 64 cost 128 : UInt64

public mp def crossStepB (r : &mut UInt64) (io : &Cap "net.send") effects [net.send] : Unit := do
  let _ := crossPutB 1

mp unit

end Millipede.Tests.Programs.CrossExternB

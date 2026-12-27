module

public import Millipede.Meta

/-!
# Matching sibling module for cross-module extern agreement tests
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.CrossExternBMatch

mp extern c "mp_cross_c" crossPutOk (b : UInt64) effects [stdio.out] stack 32 cost 64 : UInt64

public mp def crossStepOk (r : &mut UInt64) (io : &Cap "stdio.out") effects [stdio.out] : Unit := do
  let _ := crossPutOk 1

mp unit

end Millipede.Tests.Programs.CrossExternBMatch

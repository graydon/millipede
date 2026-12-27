module

public import Millipede.Tests.Programs.CrossExternA
public import Millipede.Tests.Programs.CrossExternB

/-!
# Negative tests of cross-module extern agreement
-/

namespace Millipede.Tests.Programs.CrossExtern

open Millipede.Tests.Programs.CrossExternA
open Millipede.Tests.Programs.CrossExternB

/--
error: the C function `mp_cross_c` is declared with conflicting bounds across modules (`Millipede.Tests.Programs.CrossExternB.crossPutB` and `Millipede.Tests.Programs.CrossExternA.crossPut`); a C symbol has one pair of bounds
-/
#guard_msgs in
mp program badProg
  units [Millipede.Tests.Programs.CrossExternA, Millipede.Tests.Programs.CrossExternB]
  (root : UInt64) init crossInit step crossStepB invariant fun _ => True

end Millipede.Tests.Programs.CrossExtern

module

public import Millipede.Tests.Programs.CrossExternA
public import Millipede.Tests.Programs.CrossExternBMatch

/-!
# Positive test of cross-module extern agreement
-/

namespace Millipede.Tests.Programs.CrossExternOk

open Millipede.Tests.Programs.CrossExternA
open Millipede.Tests.Programs.CrossExternBMatch

mp program goodProg
  units [Millipede.Tests.Programs.CrossExternA, Millipede.Tests.Programs.CrossExternBMatch]
  (root : UInt64) init crossInit step crossStepOk invariant fun _ => True

mp extern syscall 60 badSyscall (status : UInt64) effects [net] : UInt64

/--
error: the extern `Millipede.Tests.Programs.CrossExternOk.badSyscall` is declared with conflicting event-budget classes across modules (`Millipede.Tests.Programs.CrossExternOk.badSyscall` has [net] and `Millipede.Tests.Programs.CrossExternA.crossExit` has [proc])
-/
#guard_msgs in
mp program badClassProg
  units [Millipede.Tests.Programs.CrossExternA]
  (root : UInt64) init crossInit step crossInit invariant fun _ => True

end Millipede.Tests.Programs.CrossExternOk

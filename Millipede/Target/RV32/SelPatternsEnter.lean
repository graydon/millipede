module

public import Millipede.Target.RV32.SelPatternsFrame
public import Millipede.Target.RV.SelPatternsEnter

/-!
# RISC-V 32's prologue head and epilogue on the machine
-/

namespace Millipede.RV32

open Millipede.Backend (inRange)

public abbrev spIn_of :=
  @RV.spIn_of spec

public abbrev moveSp_runs :=
  @RV.moveSp_runs spec

/-- The RV32 prologue head satisfies `SelTarget.EnterRuns`. -/
public theorem enter_runs : target.EnterRuns :=
  RV.enter_runs spec

/-- The RV32 epilogue before its return satisfies `SelTarget.LeaveRuns`. -/
public theorem leave_runs : target.LeaveRuns :=
  RV.leave_runs spec

end Millipede.RV32

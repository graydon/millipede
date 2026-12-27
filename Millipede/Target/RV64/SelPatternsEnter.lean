module

public import Millipede.Target.RV64.SelPatternsFrame
public import Millipede.Target.RV.SelPatternsEnter

/-!
# RISC-V 64's prologue head and epilogue on the machine
-/

namespace Millipede.RV64

open Millipede.Backend (inRange)

public abbrev spIn_of := @RV.spIn_of _ _ spec
public abbrev moveSp_runs := @RV.moveSp_runs _ _ spec

public theorem enter_runs : RV.EnterRuns spec :=
  RV.enter_runs spec

public theorem leave_runs : RV.LeaveRuns spec :=
  RV.leave_runs spec

end Millipede.RV64

module

public import Millipede.Target.RV32.SelPatternsBody
public import Millipede.Target.RV.SelPatternsFrame

/-!
# RISC-V 32 system call setup and labels on the machine
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src)

/-- System call setup places arguments and the native syscall number for RV32. -/
public theorem setup_runs : target.SetupRunsFor target.trapReady :=
  RV.setup_runs spec

/-- Binary-operation patterns on RV32 define no labels. -/
public theorem bin_labels : RV.BinLabels spec :=
  RV.bin_labels spec (fun _ _ _ => by simp [spec, rol32Code])

/-- Non-binary selection pieces on RV32 define no labels. -/
public theorem pieces_noLabels : RV.PiecesNoLabels spec :=
  RV.pieces_noLabels spec

end Millipede.RV32

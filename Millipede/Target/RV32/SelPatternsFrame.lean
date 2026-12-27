module

public import Millipede.Target.RV32.SelPatternsBody
public import Millipede.Target.RV.SelPatternsFrame

/-!
# RISC-V 32 system call setup and labels on the machine
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src)

public theorem setup_runs : RV.SetupRuns spec :=
  RV.setup_runs spec

public theorem bin_labels : RV.BinLabels spec :=
  RV.bin_labels spec (fun _ _ _ => by simp [spec, rol32Code])

public theorem pieces_noLabels : RV.PiecesNoLabels spec :=
  RV.pieces_noLabels spec

end Millipede.RV32

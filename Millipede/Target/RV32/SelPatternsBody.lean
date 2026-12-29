module

public import Millipede.Target.RV32.SelPatterns
public import Millipede.Target.RV.SelPatternsBody

/-!
# RISC-V 32 patterns of the body on the machine

Instantiates `Millipede.RV.SelPatternsBody` with `RV32.spec`.
-/

namespace Millipede.RV32

/-- Soundness of the RV32 `rol32Code` sequence. -/
public theorem rol32_runs : RV.Rol32Runs spec :=
  RV.rol32_runs_32 spec rfl rfl

end Millipede.RV32

module

public import Millipede.Target.RV64.SelPatterns
public import Millipede.Target.RV.SelPatternsBody

/-!
# RISC-V 64 patterns of the body on the machine

Instantiates `Millipede.RV.SelPatternsBody` with `RV64.spec`.
-/

namespace Millipede.RV64

/-- Soundness of the RV64 `rol32Code` sequence. -/
public theorem rol32_runs : RV.Rol32Runs spec :=
  RV.rol32_runs_64 spec rfl rfl

end Millipede.RV64

module

public import Millipede.Target.RV64.Instr
public import Millipede.Target.RV.Frame

/-!
# The RISC-V 64 convention

LP64 register convention, delegating to `Millipede.RV.Frame`.
-/

namespace Millipede.RV64

public abbrev regConv :=
  RV.regConv

end Millipede.RV64

module

public import Millipede.Target.RV32.Instr
public import Millipede.Target.RV.Frame

/-!
# The RISC-V 32 convention

ILP32 register convention, delegating to `Millipede.RV.Frame`.
-/

namespace Millipede.RV32

public abbrev regConv :=
  RV.regConv

end Millipede.RV32

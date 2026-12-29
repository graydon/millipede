module

public import Millipede.Target.RV.Instr
public import Millipede.Compile.FlatSyntax

/-!
# RISC-V 64 instructions

The subset of RV64IM instructions that the selector emits, with symbolic branch targets and call
symbols, on 64-bit registers except the loads and stores of fewer bytes, none compressed.
-/

namespace Millipede.RV64

public abbrev Reg :=
  RV.Reg

public abbrev Instr :=
  RV.Instr Flat.Width

end Millipede.RV64

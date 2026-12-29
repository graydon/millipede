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

public abbrev Reg.num (r : Reg) : Nat :=
  RV.Reg.num r

public abbrev Reg.ofNum :=
  RV.Reg.ofNum

public abbrev Cond :=
  RV.Cond

public abbrev Cond.invert (c : Cond) : Cond :=
  RV.Cond.invert c

public abbrev RegOp :=
  RV.RegOp

public abbrev ImmOp :=
  RV.ImmOp

public abbrev Instr :=
  RV.Instr Flat.Width

end Millipede.RV64

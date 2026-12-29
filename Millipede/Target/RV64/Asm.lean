module

public import Millipede.Target.RV64.Encode
public import Millipede.Target.RV.Asm

/-!
# The RISC-V 64 assembler

One-pass fixed-width assembler for RV64, delegating to `Millipede.RV.Asm`.
-/

namespace Millipede.RV64

public abbrev machInstrsAt :=
  @RV.machInstrsAt Flat.Width

/-- The assembler of RISC-V as a fixed-width assembler, with long branches when `long` holds. -/
@[expose]
public def fixedAsm (long : Bool) : Backend.FixedAsm Instr MachInstr :=
  RV.fixedAsmWith "rv64" true loadPattern storePattern long

/-- Assemble one function, with long branches when it is 4 KiB or longer with short ones. -/
@[expose]
public def assemble : List Instr → Except String Backend.AsmOut :=
  RV.assembleWith "rv64" true loadPattern storePattern

end Millipede.RV64

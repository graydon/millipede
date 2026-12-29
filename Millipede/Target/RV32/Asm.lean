module

public import Millipede.Target.RV32.Encode
public import Millipede.Target.RV.Asm

/-!
# The RISC-V 32 assembler

One-pass fixed-width assembler for RV32, delegating to `Millipede.RV.Asm`.
-/

namespace Millipede.RV32

public abbrev machInstrsAt :=
  @RV.machInstrsAt MemWidth

/-- The assembler of RISC-V 32 as a fixed-width assembler, with long branches when `long` holds. -/
@[expose]
public def fixedAsm (long : Bool) : Backend.FixedAsm Instr MachInstr :=
  RV.fixedAsmWith "rv32" false loadPattern storePattern long

/-- Assemble one function, with long branches when it is 4 KiB or longer with short ones. -/
@[expose]
public def assemble : List Instr → Except String Backend.AsmOut :=
  RV.assembleWith "rv32" false loadPattern storePattern

end Millipede.RV32

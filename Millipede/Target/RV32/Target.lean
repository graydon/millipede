module

public import Millipede.Target.RV32.Select
public import Millipede.Target.RV32.Asm
public import Millipede.Target.RV.Target

/-!
# RISC-V 32 as a target of selection
-/

namespace Millipede.RV32

public abbrev trapReady :=
  @RV.trapReady 32

/-- RISC-V 32 under its standard convention, as the statement and the proof of selection see it. -/
public abbrev target : Backend.SelTarget :=
  RV.targetWith 32 .w4 4 MemWidth.bytes decode assemble kit

/-- The word width of `RV32.target` is 32 bits. -/
@[simp]
public theorem target_wordBits : target.wordBits = 32 :=
  rfl

/-- The word size of `RV32.target` is 4 bytes. -/
@[simp]
public theorem target_wordBytes : target.wordBytes = 4 :=
  rfl

end Millipede.RV32

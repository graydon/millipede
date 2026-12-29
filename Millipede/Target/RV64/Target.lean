module

public import Millipede.Target.RV64.Select
public import Millipede.Target.RV64.Asm
public import Millipede.Target.RV.Target

/-!
# RISC-V 64 as a target of selection
-/

namespace Millipede.RV64

public abbrev trapReady :=
  @RV.trapReady 64

/-- RISC-V under its standard convention, as the statement and the proof of selection see it. -/
public abbrev target : Backend.SelTarget :=
  RV.targetWith 64 .w8 8 Flat.Width.bytes decode assemble kit

/-- The word width of `RV64.target` is 64 bits. -/
@[simp]
public theorem target_wordBits : target.wordBits = 64 :=
  rfl

/-- The word size of `RV64.target` is 8 bytes. -/
@[simp]
public theorem target_wordBytes : target.wordBytes = 8 :=
  rfl

end Millipede.RV64

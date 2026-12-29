module

public import Millipede.Target.RV32.SelPatterns
public import Millipede.Target.RV32.RoundTripReloc
public import Millipede.Target.RV.SelLaws

/-!
# The laws and machine steps of RISC-V 32 selection
-/

namespace Millipede.RV32

/-- The `RV.LawsSpec` for RV32. -/
@[expose]
public def lawsSpec : RV.LawsSpec spec where
  name := "rv32"
  shamt6 := false
  loadPat := loadPattern
  storePat := storePattern
  asm_eq := rfl
  decode_encodeBytes h rest := decode_encodeBytes h rest
  jal_field h := jal_field h

/-- RV32's machine and registers satisfy `SelTarget.Laws`. -/
public theorem laws : target.Laws :=
  RV.laws lawsSpec

/-- The RV32 fixed-width assembler is sound for both short and long branch modes. -/
public theorem fixedAsm_sound (long : Bool) : (fixedAsm long).Sound :=
  RV.fixedAsm_sound lawsSpec long

public abbrev ret_step :=
  @RV.ret_step spec lawsSpec

public abbrev call_step :=
  @RV.call_step spec lawsSpec

public abbrev ccall_step :=
  @RV.ccall_step_aux spec lawsSpec

public abbrev trap_step :=
  @RV.trap_step spec lawsSpec

end Millipede.RV32

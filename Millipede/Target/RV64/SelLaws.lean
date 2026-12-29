module

public import Millipede.Target.RV64.SelPatterns
public import Millipede.Target.RV64.RoundTripReloc
public import Millipede.Target.RV.SelLaws

/-!
# The laws and machine steps of RISC-V 64 selection
-/

namespace Millipede.RV64

/-- The `RV.LawsSpec` for RV64. -/
@[expose]
public def lawsSpec : RV.LawsSpec spec where
  name := "rv64"
  shamt6 := true
  loadPat := loadPattern
  storePat := storePattern
  asm_eq := rfl
  decode_encodeBytes h rest := decode_encodeBytes h rest
  jal_field h := jal_field h

/-- RV64's machine and registers satisfy `SelTarget.Laws`. -/
public theorem laws : target.Laws :=
  RV.laws lawsSpec

/-- The RV64 fixed-width assembler is sound for both short and long branch modes. -/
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

end Millipede.RV64

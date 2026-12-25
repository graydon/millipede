module

public import Millipede.Target.RV32.SelPatterns
public import Millipede.Target.RV32.RoundTripReloc
public import Millipede.Target.RV.SelLaws

/-!
# The laws and machine steps of RISC-V 32 selection
-/

namespace Millipede.RV32

/-- The `RV.LawsSpec` for RV32. -/
@[expose] public def lawsSpec : RV.LawsSpec spec where
  name := "rv32"
  shamt6 := false
  loadPat := loadPattern
  storePat := storePattern
  asm_eq := rfl
  decode_encodeBytes h rest := decode_encodeBytes h rest
  jal_field h := jal_field h

public theorem laws : target.Laws :=
  RV.laws lawsSpec

public theorem fixedAsm_sound (long : Bool) : (fixedAsm long).Sound :=
  RV.fixedAsm_sound lawsSpec long

public abbrev ret_step := RV.ret_step lawsSpec
public abbrev call_step := RV.call_step lawsSpec
public abbrev ccall_step := RV.ccall_step lawsSpec
public abbrev hccall_step := RV.hccall_step lawsSpec
public abbrev trap_step := RV.trap_step lawsSpec

end Millipede.RV32

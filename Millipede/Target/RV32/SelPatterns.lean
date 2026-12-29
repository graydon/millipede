module

public import Millipede.Target.RV32.Target
public import Millipede.Target.RV.SelPatterns

/-!
# RISC-V 32 moves on the machine

Instantiates `Millipede.RV.SelPatterns` with `RV32.spec`.
-/

namespace Millipede.RV32

/-- The `RV.TargetSpec` for RV32. -/
@[expose]
public def spec : RV.TargetSpec where
  W := MemWidth
  xlen := 32
  nDigits := 3
  wordWidth := .w4
  byteWidth := .w1
  wordBytes := 4
  wBytes := MemWidth.bytes
  decodeBytes := decode
  assemble := assemble
  toWidth ctx w :=
    match MemWidth.ofFlat? w with
    | some mw => .ok mw
    | none => ctx.refuse "an 8-byte memory access on RV32"
  rol32Code := rol32Code
  xlen_eq := Or.inl rfl
  nDigits_eq := rfl
  wordBytes_eq := rfl
  wBytes_word := rfl
  wBytes_byte := rfl
  wBytes_le w := by cases w <;> decide
  wBytes_pos w := by cases w <;> decide
  toWidth_bytes h := by
    split at h <;> cases h
    exact MemWidth.ofFlat?_bytes ‹_›

/-- `RV32.target` is definitionally equal to `spec.target`. -/
public theorem target_eq : target = spec.target :=
  rfl

/-- `RV32.kit` is definitionally equal to `spec.kit`. -/
public theorem kit_eq : kit = spec.kit :=
  rfl

public abbrev Runs :=
  RV.Runs spec

namespace MachState

public abbrev get_zero :=
  @RV.MachState.get_zero 32

public abbrev get_setReg :=
  @RV.MachState.get_setReg 32

public abbrev setReg_pc :=
  @RV.MachState.setReg_pc 32

public abbrev setReg_mem :=
  @RV.MachState.setReg_mem 32

public abbrev setReg_world :=
  @RV.MachState.setReg_world 32

public abbrev setReg_exitStatus :=
  @RV.MachState.setReg_exitStatus 32

public abbrev setReg_withPc :=
  @RV.MachState.setReg_withPc 32

end MachState

public abbrev allocatable_ne :=
  @RV.allocatable_ne

public abbrev movImm_runs :=
  @RV.movImm_runs spec

public abbrev spotValue_slot :=
  RV.spotValue_slot spec

public abbrev addressFor_runs :=
  @RV.addressFor_runs spec

public abbrev loadAt_runs :=
  @RV.loadAt_runs spec

public abbrev storeAt_runs :=
  @RV.storeAt_runs spec

public abbrev storeSlot_runs :=
  @RV.storeSlot_runs spec

public abbrev loadSlot_runs :=
  @RV.loadSlot_runs spec

public abbrev toReg_runs :=
  @RV.toReg_runs spec

/-- RV32 moves satisfy `SelTarget.MoveToRuns`. -/
public theorem moveTo_runs : target.MoveToRuns :=
  RV.moveTo_runs spec

public abbrev NoLabel :=
  @RV.NoLabel MemWidth

public abbrev NoLabel.noLabels :=
  @RV.NoLabel.noLabels spec

/-- An RV32 move defines no label. -/
public theorem moveTo_noLabels (dst : Spot) (src : Src) :
    target.NoLabels (target.kit.moveTo dst src) :=
  RV.moveTo_noLabels spec dst src

end Millipede.RV32

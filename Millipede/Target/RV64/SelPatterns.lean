module

public import Millipede.Target.RV64.Target
public import Millipede.Target.RV.SelPatterns

/-!
# RISC-V 64 moves on the machine

Instantiates `Millipede.RV.SelPatterns` with `RV64.spec`.
-/

namespace Millipede.RV64

/-- The `RV.TargetSpec` for RV64. -/
@[expose]
public def spec : RV.TargetSpec where
  W := Flat.Width
  xlen := 64
  nDigits := 6
  wordWidth := .w8
  byteWidth := .w1
  wordBytes := 8
  wBytes := Flat.Width.bytes
  decodeBytes := decode
  assemble := assemble
  toWidth _ w := .ok w
  rol32Code := rol32Code
  xlen_eq := Or.inr rfl
  nDigits_eq := rfl
  wordBytes_eq := rfl
  wBytes_word := rfl
  wBytes_byte := rfl
  wBytes_le w := by cases w <;> decide
  wBytes_pos w := by cases w <;> decide
  toWidth_bytes h := by
    cases h
    rfl

/-- `RV64.target` is definitionally equal to `spec.target`. -/
public theorem target_eq : target = spec.target :=
  rfl

/-- `RV64.kit` is definitionally equal to `spec.kit`. -/
public theorem kit_eq : kit = spec.kit :=
  rfl

public abbrev Runs :=
  RV.Runs spec

namespace MachState

public abbrev get_zero :=
  @RV.MachState.get_zero 64

public abbrev get_setReg :=
  @RV.MachState.get_setReg 64

public abbrev setReg_pc :=
  @RV.MachState.setReg_pc 64

public abbrev setReg_mem :=
  @RV.MachState.setReg_mem 64

public abbrev setReg_world :=
  @RV.MachState.setReg_world 64

public abbrev setReg_exitStatus :=
  @RV.MachState.setReg_exitStatus 64

public abbrev setReg_withPc :=
  @RV.MachState.setReg_withPc 64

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

/-- RV64 moves satisfy `SelTarget.MoveToRuns`. -/
public theorem moveTo_runs : target.MoveToRuns :=
  RV.moveTo_runs spec

public abbrev NoLabel :=
  @RV.NoLabel Flat.Width

public abbrev NoLabel.noLabels :=
  @RV.NoLabel.noLabels spec

/-- An RV64 move defines no label. -/
public theorem moveTo_noLabels (dst : Spot) (src : Src) :
    target.NoLabels (target.kit.moveTo dst src) :=
  RV.moveTo_noLabels spec dst src

end Millipede.RV64

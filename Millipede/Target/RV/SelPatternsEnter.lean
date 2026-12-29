module

public import Millipede.Target.RV.SelPatternsFrame

/-!
# Shared RISC-V prologue head and epilogue on the machine

This module proves stack-pointer movement (`moveSp_runs`) and instantiates `SelTarget.FrameCode`
to discharge `SelTarget.EnterRuns` and `SelTarget.LeaveRuns` for both RV32 and RV64.

## Theorem map

- `spIn_of` builds `SelTarget.SpIn` from an explicit `sp` value and interval bounds.
- `moveSp_runs` proves that `moveSpWith` shifts `sp` down or up by `bytes` within `[low, low + bytes]`.
- `frameFacts`, `enter_runs`, and `leave_runs` discharge `SelTarget.EnterRuns` and
  `SelTarget.LeaveRuns`.
-/

namespace Millipede.RV

open Millipede.Backend (SelTarget Spot Src inRange)

/-! ## Moving `sp` -/

/-- Bounds placing a stack pointer value inside `[low, high]`. This is proof-only evidence. -/
public structure SpBounds (low high value : Nat) : Prop where
  /-- `value` is at least `low` -/
  lowLe : low ≤ value
  /-- `value` is at most `high` -/
  leHigh : value ≤ high

/-- A stack pointer holding `value` below `2^xlen` and within `[low, high]` satisfies `SpIn`. -/
public theorem spIn_of {spec : TargetSpec} {state : MachState spec.xlen} {low high value : Nat}
    (sp : state.get .sp = some (BitVec.ofNat spec.xlen value)) (lt : value < 2 ^ spec.xlen)
    (bounds : SpBounds low high value) : spec.target.SpIn low high state :=
  ⟨BitVec.ofNat spec.xlen value, sp, by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact bounds.lowLe, by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact bounds.leHigh⟩

/-- Parameters of a single instruction that moves `sp` to `after` within `[low, high]`. This is
data. -/
private structure SetSpStep (spec : TargetSpec) where
  /-- instruction updating `sp` -/
  instr : Instr spec.W
  /-- lower bound on `sp` -/
  low : Nat
  /-- upper bound on `sp` -/
  high : Nat
  /-- resulting unsigned value of `sp` -/
  after : Nat

/-- Preconditions for `runsIn_setSp` at `state`. This is proof-only evidence. -/
private structure SetSpStep.Ready {spec : TargetSpec} (step : SetSpStep spec)
    (state : MachState spec.xlen) : Prop where
  /-- the instruction is plain -/
  plain : spec.target.ctl step.instr = .plain
  /-- executing `step.instr` sets `sp` to `step.after` -/
  exec :
    execBasic spec.xlen spec.wBytes state state.pc step.instr =
      some (state.setReg .sp (BitVec.ofNat spec.xlen step.after))
  /-- the starting stack pointer lies in `[step.low, step.high]` -/
  startIn : spec.target.SpIn step.low step.high state
  /-- the resulting stack pointer lies in `[step.low, step.high]` -/
  afterIn : SpBounds step.low step.high step.after
  /-- the upper bound does not overflow `spec.xlen` bits -/
  highLt : step.high < 2 ^ spec.xlen

/-- A single plain instruction that sets `sp` to an in-bounds value runs inside `[low, high]`. -/
private theorem runsIn_setSp {spec : TargetSpec} {state : MachState spec.xlen}
    (step : SetSpStep spec) (ready : step.Ready state) :
    spec.target.RunsIn step.low step.high [step.instr] state
      (state.setReg .sp (BitVec.ofNat spec.xlen step.after)) :=
  SelTarget.RunsIn.cons (t := spec.target) step.instr [] state
    (state.setReg .sp (BitVec.ofNat spec.xlen step.after))
    (state.setReg .sp (BitVec.ofNat spec.xlen step.after)) ready.startIn ready.plain ready.exec
    (.nil _
      (spIn_of (value := step.after) (by simp)
        (Nat.lt_of_le_of_lt ready.afterIn.leHigh ready.highLt) ready.afterIn))

/-- Outcome of running a stack-pointer adjustment sequence `code` by `bytes` in direction `down`
within `[low, low + bytes]`. This is proof-only evidence. -/
public structure MoveSpOut (spec : TargetSpec) (code : List (Instr spec.W)) (down : Bool)
    (low bytes : Nat) (state next : MachState spec.xlen) : Prop where
  /-- the sequence runs without jumps and keeps `sp` within `[low, low + bytes]` -/
  runsIn : spec.target.RunsIn low (low + bytes) code state next
  /-- only `sp` and `t4` are modified, and no memory -/
  writes : spec.target.Writes [.sp, .t4] [] state next
  /-- `sp` ends at `low` when moving down or `low + bytes` when moving up -/
  spHeld : next.get .sp = some (BitVec.ofNat spec.xlen (if down then low else low + bytes))

/-- Large-offset branch of `moveSp_runs`, building `bytes` in `t4` and adding or subtracting it
from `sp`. -/
private theorem moveSp_large_runs (spec : TargetSpec) {state : MachState spec.xlen} {down : Bool}
    {low bytes : Nat} (fits : low + bytes < 2 ^ spec.xlen)
    (sp : state.get .sp = some (BitVec.ofNat spec.xlen (if down then low + bytes else low))) :
    ∃ next : MachState spec.xlen,
      MoveSpOut spec
        (movImmWith spec.xlen spec.nDigits addrScratch bytes ++
          [.reg (if down then .sub else .add) .sp .sp addrScratch])
        down low bytes state next := by
  have start : spec.target.SpIn low (low + bytes) state :=
    spIn_of sp (by cases down <;> simp <;> omega) ⟨by cases down <;> simp, by cases down <;> simp⟩
  have afterBounds : SpBounds low (low + bytes) (if down then low else low + bytes) :=
    ⟨by cases down <;> simp, by cases down <;> simp⟩
  obtain ⟨mid, run, built⟩ :=
    movImm_runs (spec := spec) (dst := .t4) ⟨by decide, by decide⟩ bytes state
  have hspMid : mid.get .sp = some (BitVec.ofNat spec.xlen (if down then low + bytes else low)) :=
    (run.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans sp
  have hexec :
    execBasic spec.xlen spec.wBytes mid mid.pc
        (.reg (if down then .sub else .add) .sp .sp addrScratch) =
      some (mid.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes))) := by
    simp [execBasic, hspMid, built, addrScratch, RegOp.eval]
    congr 2
    cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
      (rcases spec.xlen_eq with hx | hx <;> rw [hx] at fits ⊢ <;> omega)
  refine
    ⟨mid.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes)),
      { runsIn :=
          (run.straight.runsIn start).append
            (runsIn_setSp
              ⟨.reg (if down then .sub else .add) .sp .sp addrScratch, low, low + bytes,
                if down then low else low + bytes⟩
              ⟨rfl, hexec, start.of_sp run.straight.sp, afterBounds, fits⟩)
        writes :=
          (run.writes.trans (Runs.writes_setReg spec mid .sp _)).mono
            (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp)
        spHeld := by simp }⟩

/-- `moveSpWith` moves `sp` down from `low + bytes` to `low` or up from `low` to `low + bytes`,
writing only `sp` and `t4`. -/
public theorem moveSp_runs (spec : TargetSpec) {state : MachState spec.xlen} {down : Bool}
    {low bytes : Nat} (fits : low + bytes < 2 ^ spec.xlen)
    (sp : state.get .sp = some (BitVec.ofNat spec.xlen (if down then low + bytes else low))) :
    ∃ next : MachState spec.xlen,
      MoveSpOut spec (moveSpWith spec.xlen spec.nDigits down bytes) down low bytes state next := by
  have start : spec.target.SpIn low (low + bytes) state :=
    spIn_of sp (by cases down <;> simp <;> omega) ⟨by cases down <;> simp, by cases down <;> simp⟩
  have afterBounds : SpBounds low (low + bytes) (if down then low else low + bytes) :=
    ⟨by cases down <;> simp, by cases down <;> simp⟩
  by_cases hzero : bytes = 0
  · subst hzero
    exact
      ⟨state,
        { runsIn := by simpa [moveSpWith] using SelTarget.RunsIn.nil (t := spec.target) state start
          writes := (SelTarget.Writes.refl (t := spec.target) state).mono (by simp) (by simp)
          spHeld := by cases down <;> simpa using sp }⟩
  · by_cases hle : bytes < 2048
    · have hexec :
        execBasic spec.xlen spec.wBytes state state.pc
            (.imm .addi .sp .sp (if down then -(bytes : Int) else bytes)) =
          some (state.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes))) := by
        simp [execBasic, sp, ImmOp.eval]
        congr 2
        cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
          (rcases spec.xlen_eq with hx | hx <;> rw [hx] at fits ⊢ <;> omega)
      refine
        ⟨state.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes)),
          { runsIn := by
              simpa [moveSpWith, hzero, hle] using
                runsIn_setSp
                  ⟨.imm .addi .sp .sp (if down then -(bytes : Int) else bytes), low, low + bytes,
                    if down then low else low + bytes⟩
                  ⟨rfl, hexec, start, afterBounds, fits⟩
            writes :=
              (Runs.writes_setReg spec state .sp _).mono
                (show ∀ r ∈ ([.sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp)
            spHeld := by simp }⟩
    · obtain ⟨next, out⟩ := moveSp_large_runs spec fits sp
      exact
        ⟨next,
          { runsIn := by simpa [moveSpWith, hzero, hle] using out.runsIn
            writes := out.writes
            spHeld := out.spHeld }⟩

/-! ## The prologue and the epilogue -/

/-- RISC-V's `FrameRuns` bundles the frame record of `s0` and `ra`, `s0` pointed at the caller's
`sp`, `sp` moved by `moveSpWith`, and registers saved and restored by `storeSlotWith` and
`loadSlotWith`, all through `t4` at most. This is data. -/
private def frameCode (spec : TargetSpec) : spec.target.FrameCode :=
  { ra := .ra
    scratch := [.t4]
    setFp := [.imm .addi .s0 .sp 16]
    moveSp := moveSpWith spec.xlen spec.nDigits
    store := storeSlotWith spec.xlen spec.nDigits spec.wordWidth
    load := loadSlotWith spec.xlen spec.nDigits spec.wordWidth }

/-- `spec.target.kit.enter` expands to the `frameCode` prologue sequence. -/
private theorem frameFacts_enter (spec : TargetSpec) (frame : Frame) :
    spec.target.kit.enter frame =
      (frameCode spec).moveSp true 16 ++
        ([spec.target.fp, (frameCode spec).ra].zipIdx.flatMap fun (r, i) =>
          (frameCode spec).store r (0 + spec.target.wordBytes * i)) ++
        (frameCode spec).setFp ++
        (frameCode spec).moveSp true
          (frame.bodyBytes + spec.target.wordBytes * frame.savedRegs.length) ++
        (frame.savedRegs.zipIdx).flatMap fun (r, i) =>
          (frameCode spec).store r (frame.bodyBytes + spec.target.wordBytes * i) := by
  have hwbLt := spec.wordBytes_lt_2048
  have h16m :
    moveSpWith (W := spec.W) spec.xlen spec.nDigits true 16 = [.imm .addi .sp .sp (-16)] := by
    simp [moveSpWith]
  have h0s :
    storeSlotWith spec.xlen spec.nDigits spec.wordWidth .s0 0 =
      [.store spec.wordWidth .s0 .sp 0] := by
    simp [storeSlotWith, addressForWith]
  have h1s :
    storeSlotWith spec.xlen spec.nDigits spec.wordWidth .ra spec.wordBytes =
      [.store spec.wordWidth .ra .sp spec.wordBytes] := by
    simp [storeSlotWith, addressForWith, hwbLt]
  rw [TargetSpec.target_wordBytes]
  dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith]
  simp only [List.flatMap_cons, List.flatMap_nil, List.zipIdx_cons, List.zipIdx_nil, Nat.mul_zero,
    Nat.mul_one, Nat.zero_add, List.append_nil]
  rw [h16m, h0s, h1s]
  simp only [List.cons_append, List.nil_append]

/-- `spec.target.kit.leave` expands to the `frameCode` epilogue sequence. -/
private theorem frameFacts_leave (spec : TargetSpec) (frame : Frame) :
    spec.target.kit.leave frame =
      (frame.savedRegs.zipIdx).flatMap
          (fun (r, i) => (frameCode spec).load r (frame.bodyBytes + spec.target.wordBytes * i)) ++
        (frameCode spec).moveSp false
          (frame.bodyBytes + spec.target.wordBytes * frame.savedRegs.length) ++
        (([spec.target.fp, (frameCode spec).ra].zipIdx.flatMap fun (r, i) =>
            (frameCode spec).load r (0 + spec.target.wordBytes * i)) ++
          (frameCode spec).moveSp false 16) := by
  have hwbLt := spec.wordBytes_lt_2048
  have h16p :
    moveSpWith (W := spec.W) spec.xlen spec.nDigits false 16 = [.imm .addi .sp .sp 16] := by
    simp [moveSpWith]
  have h0l :
    loadSlotWith spec.xlen spec.nDigits spec.wordWidth .s0 0 =
      [.load spec.wordWidth .s0 .sp 0] := by
    simp [loadSlotWith, addressForWith]
  have h1l :
    loadSlotWith spec.xlen spec.nDigits spec.wordWidth .ra spec.wordBytes =
      [.load spec.wordWidth .ra .sp spec.wordBytes] := by
    simp [loadSlotWith, addressForWith, hwbLt]
  rw [TargetSpec.target_wordBytes]
  dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, leaveWith]
  simp only [List.flatMap_cons, List.flatMap_nil, List.zipIdx_cons, List.zipIdx_nil, Nat.mul_zero,
    Nat.mul_one, Nat.zero_add, List.append_nil]
  rw [h16p, h0l, h1l]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- RISC-V's frame code satisfies `SelTarget.FrameCode.Facts` for both the prologue and epilogue.
-/
private theorem frameFacts (spec : TargetSpec) : (frameCode spec).Facts :=
  { enter := fun frame _ => frameFacts_enter spec frame
    leave := fun frame _ => frameFacts_leave spec frame
    retBytes := rfl
    retAt := fun _ _ h => h.1
    wordBytes_le := by
      simp only [TargetSpec.target_wordBytes]
      exact spec.wordBytes_le_8
    retAt_of := fun _ _ _ h h' => ⟨h', h.2⟩
    scratch := by simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv]
    raReserved := by
      simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv]
    kept := by
      simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] <;> decide
    callee := by
      simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] <;> decide
    setFp := fun (_ : MachState spec.xlen) _ held =>
      ⟨_,
        Runs.imm (spec := spec) (step := ⟨.addi, .s0, .sp, 16, _⟩)
          ⟨held, show Reg.s0 ≠ .sp by decide⟩,
        by simp⟩
    moveSp := fun _ _ _ (_ : MachState spec.xlen) fits sp => by
      obtain ⟨next, out⟩ := moveSp_runs spec fits sp
      exact ⟨next, out.runsIn, out.writes, out.spHeld⟩
    store :=
      fun _ _ (_ : MachState spec.xlen) (r : Reg) _ _ body fits held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      storeSlot_runs (spec := spec) ⟨_, _, _, r, _⟩
        { body
          srcNotT4 := by
            rintro rfl
            revert ok
            decide
          srcHeld := held
          fits := by simpa [TargetSpec.target_wordBytes] using fits }
    load :=
      fun _ _ (_ : MachState spec.xlen) (r : Reg) _ _ _ held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      loadSlot_runs (spec := spec) ⟨r, _, _⟩
        ⟨by
          rintro rfl
          revert ok
          decide, by
          rintro rfl
          revert ok
          decide⟩
        held }

/-- The head of the prologue runs as `SelTarget.EnterRuns` specifies for RISC-V. -/
public theorem enter_runs (spec : TargetSpec) : spec.target.EnterRuns :=
  (frameFacts spec).enter_runs

/-- The epilogue before its return runs as `SelTarget.LeaveRuns` specifies for RISC-V. -/
public theorem leave_runs (spec : TargetSpec) : spec.target.LeaveRuns :=
  (frameFacts spec).leave_runs

end Millipede.RV

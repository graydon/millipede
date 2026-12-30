module

public import Millipede.Target.RV.SelPatternsFrame

/-!
# Shared RISC-V prologue head and epilogue on the machine

This module proves stack-pointer movement (`moveSp_runs`) and instantiates `SelTarget.FrameCode`
to discharge `SelTarget.EnterRuns` and `SelTarget.LeaveRuns` for both RV32 and RV64.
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

/-- Preconditions for stepping a single plain instruction that updates `sp` within `[low, high]`.
This is proof-only evidence. -/
private structure SetSpReady {spec : TargetSpec} (state : MachState spec.xlen)
    (instr : Instr spec.W) (low high after : Nat) : Prop where
  /-- the instruction is plain -/
  plain : spec.target.ctl instr = .plain
  /-- executing `instr` sets `sp` to `after` -/
  exec :
    execBasic spec.xlen spec.wBytes state state.pc instr =
      some (state.setReg .sp (BitVec.ofNat spec.xlen after))
  /-- `state`'s stack pointer lies in `[low, high]` -/
  startIn : spec.target.SpIn low high state
  /-- `after` lies in `[low, high]` -/
  afterIn : SpBounds low high after
  /-- `high` fits below `2^xlen` -/
  highLt : high < 2 ^ spec.xlen

/-- A single plain instruction that sets `sp` to an in-bounds value runs inside `[low, high]`. -/
private theorem runsIn_setSp {spec : TargetSpec} {state : MachState spec.xlen}
    {low high after : Nat} (instr : Instr spec.W) (ready : SetSpReady state instr low high after) :
    spec.target.RunsIn low high [instr] state (state.setReg .sp (BitVec.ofNat spec.xlen after)) :=
  SelTarget.RunsIn.cons (t := spec.target) instr [] state
    (state.setReg .sp (BitVec.ofNat spec.xlen after))
    (state.setReg .sp (BitVec.ofNat spec.xlen after)) ready.startIn ready.plain ready.exec
    (.nil _
      (spIn_of (value := after) (by simp) (Nat.lt_of_le_of_lt ready.afterIn.leHigh ready.highLt)
        ready.afterIn))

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
        ⟨by simpa [moveSpWith] using SelTarget.RunsIn.nil (t := spec.target) state start,
          (SelTarget.Writes.refl (t := spec.target) state).mono (by simp) (by simp), by
          cases down <;> simpa using sp⟩⟩
  · by_cases hle : bytes < 2048
    · have hexec :
        execBasic spec.xlen spec.wBytes state state.pc
            (.imm .addi .sp .sp (if down then -(bytes : Int) else bytes)) =
          some (state.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes))) := by
        simp [execBasic, sp, ImmOp.eval]
        congr 2
        cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
          (rcases spec.xlen_eq with hx | hx <;> rw [hx] at fits ⊢ <;> omega)
      exact
        ⟨state.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes)),
          ⟨by
            simpa [moveSpWith, hzero, hle] using
              runsIn_setSp (.imm .addi .sp .sp (if down then -(bytes : Int) else bytes))
                ⟨rfl, hexec, start, afterBounds, fits⟩,
            (Runs.writes_setReg spec state .sp _).mono (by simp) (by simp), by simp⟩⟩
    · obtain ⟨mid, run, built⟩ :=
        movImm_runs (spec := spec) (dst := .t4) ⟨by decide, by decide⟩ bytes state
      have hspMid :
        mid.get .sp = some (BitVec.ofNat spec.xlen (if down then low + bytes else low)) :=
        (run.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans sp
      have hexec :
        execBasic spec.xlen spec.wBytes mid mid.pc
            (.reg (if down then .sub else .add) .sp .sp addrScratch) =
          some (mid.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes))) := by
        simp [execBasic, hspMid, built, addrScratch, RegOp.eval]
        congr 2
        cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
          (rcases spec.xlen_eq with hx | hx <;> rw [hx] at fits ⊢ <;> omega)
      exact
        ⟨mid.setReg .sp (BitVec.ofNat spec.xlen (if down then low else low + bytes)),
          ⟨by
            simpa [moveSpWith, addrScratch, hzero, hle] using
              (run.straight.runsIn start).append
                (runsIn_setSp (.reg (if down then .sub else .add) .sp .sp addrScratch)
                  ⟨rfl, hexec, start.of_sp run.straight.sp, afterBounds, fits⟩),
            (run.writes.trans (Runs.writes_setReg spec mid .sp _)).mono
              (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp),
            by simp⟩⟩

/-! ## The prologue and the epilogue -/

/-- RISC-V's `FrameCode` bundles the frame record of `s0` and `ra`, `s0` pointed at the caller's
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
  have hwbLt : spec.wordBytes < 2048 := Nat.lt_of_le_of_lt spec.wordBytes_le_8 (by decide)
  rw [TargetSpec.target_wordBytes]
  dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith]
  simp [moveSpWith, storeSlotWith, addressForWith, hwbLt]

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
  have hwbLt : spec.wordBytes < 2048 := Nat.lt_of_le_of_lt spec.wordBytes_le_8 (by decide)
  rw [TargetSpec.target_wordBytes]
  dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, leaveWith]
  simp [moveSpWith, loadSlotWith, addressForWith, hwbLt]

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
      storeSlot_runs (spec := spec) body
        (by
          rintro rfl
          revert ok
          decide)
        held (by simpa [TargetSpec.target_wordBytes] using fits)
    load :=
      fun _ _ (_ : MachState spec.xlen) (r : Reg) _ _ _ held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      loadSlot_runs (spec := spec) _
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

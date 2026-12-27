module

public import Millipede.Target.RV.SelPatternsFrame

/-!
# Shared RISC-V prologue head and epilogue on the machine

`spIn_of`, `moveSp_runs`, `enter_runs`, and `leave_runs` for any `TargetSpec W xlen`.
-/

namespace Millipede.RV

open Millipede.Backend (SelTarget Spot Src inRange)

/-! ## Moving `sp` -/

/-- A stack pointer at `value` between `low` and `high` is in bounds. -/
public theorem spIn_of {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {state : MachState xlen}
    {low high value : Nat} (sp : state.get .sp = some (BitVec.ofNat xlen value))
    (lt : value < 2 ^ xlen) (bounds : low ≤ value ∧ value ≤ high) :
    spec.target.SpIn low high state :=
  ⟨_, sp, by simp [Nat.mod_eq_of_lt lt]; omega, by simp [Nat.mod_eq_of_lt lt]; omega⟩

/-- An instruction that sets `sp` to a value in bounds runs in them from a state in them. -/
private theorem runsIn_setSp {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {instr : Instr W} {low high after : Nat}
    (plain : spec.target.ctl instr = .plain)
    (exec : execBasic xlen spec.wBytes state state.pc instr =
      some (state.setReg .sp (BitVec.ofNat xlen after)))
    (start : spec.target.SpIn low high state) (bounds : low ≤ after ∧ after ≤ high ∧ high < 2 ^ xlen) :
    spec.target.RunsIn low high [instr] state (state.setReg .sp (BitVec.ofNat xlen after)) :=
  .cons _ _ _ _ _ start plain exec
    (.nil _ (spIn_of (value := after) (by simp) (by omega) (by omega)))

/-- **`moveSp` moves the stack pointer** by `bytes`, down from `low + bytes` to `low` or up from
`low` to `low + bytes`, by `addi` or through `t4`, writing only `sp` and `t4`. -/
public theorem moveSp_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {state : MachState xlen} {down : Bool} {low bytes : Nat}
    (fits : low + bytes < 2 ^ xlen)
    (sp : state.get .sp = some (BitVec.ofNat xlen (if down then low + bytes else low))) :
    ∃ next : MachState xlen,
      spec.target.RunsIn low (low + bytes) (moveSpWith xlen spec.nDigits down bytes) state next ∧
        spec.target.Writes [.sp, .t4] [] state next ∧
        next.get .sp = some (BitVec.ofNat xlen (if down then low else low + bytes)) := by
  have start : spec.target.SpIn low (low + bytes) state :=
    spIn_of sp (by cases down <;> simp <;> omega) (by cases down <;> simp)
  have after :
    low ≤ (if down then low else low + bytes) ∧
      (if down then low else low + bytes) ≤ low + bytes ∧ low + bytes < 2 ^ xlen := by
    cases down <;> simp [fits]
  unfold moveSpWith; split
  · rename_i zero; subst zero
    exact
      ⟨state, .nil _ start, (SelTarget.Writes.refl (t := spec.target) state).mono (by simp) (by simp),
        by cases down <;> simpa using sp⟩
  · split
    · refine
        ⟨_,
          runsIn_setSp (instr := .imm .addi .sp .sp (if down then -(bytes : Int) else bytes)) rfl
            ?_ start after,
          (Runs.writes_setReg spec state .sp _).mono
            (show ∀ r ∈ ([.sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp),
          by simp⟩
      simp [execBasic, sp, ImmOp.eval]; congr 2
      cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
        (rcases spec.xlen_eq with rfl | rfl <;> omega)
    · obtain ⟨mid, run, built⟩ :=
        movImm_runs (spec := spec) (dst := .t4) (by decide) (by decide) bytes state
      refine
        ⟨_,
          (run.straight.runsIn start).append
            (runsIn_setSp rfl ?_ (start.of_sp run.straight.sp) after),
          (run.writes.trans (Runs.writes_setReg spec mid .sp _)).mono
            (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp),
          by simp⟩
      simp [execBasic, (run.get (by decide)).trans sp, built, addrScratch, RegOp.eval]
      congr 2; cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;>
        (rcases spec.xlen_eq with rfl | rfl <;> omega)

/-! ## The prologue and the epilogue -/

/-- RISC-V's frame code: the record of `s0` and `ra`, `s0` pointed at the caller's `sp`, `sp` moved
by `moveSp`, and the registers saved and restored by `storeSlot` and `loadSlot`, all through `t4`
at most. This is data. -/
private def frameCode {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.FrameCode :=
  { ra := .ra, scratch := [.t4], setFp := [.imm .addi .s0 .sp 16],
    moveSp := moveSpWith xlen spec.nDigits,
    store := storeSlotWith xlen spec.nDigits spec.wordWidth,
    load := loadSlotWith xlen spec.nDigits spec.wordWidth }

/-- **RISC-V's frame code runs as the shared proofs of the prologue and the epilogue need.** -/
private theorem frameFacts {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    (frameCode spec).Facts :=
  have hwb_lt : spec.wordBytes < 2048 := by
    rcases spec.xlen_eq with rfl | rfl <;> rw [spec.wordBytes_eq] <;> decide
  have h16m : moveSpWith (W := W) xlen spec.nDigits true 16 = [.imm .addi .sp .sp (-16)] := by
    simp [moveSpWith]
  have h16p : moveSpWith (W := W) xlen spec.nDigits false 16 = [.imm .addi .sp .sp 16] := by
    simp [moveSpWith]
  have h0s : storeSlotWith xlen spec.nDigits spec.wordWidth .s0 0 =
      [.store spec.wordWidth .s0 .sp 0] := by simp [storeSlotWith, addressForWith]
  have h1s : storeSlotWith xlen spec.nDigits spec.wordWidth .ra spec.wordBytes =
      [.store spec.wordWidth .ra .sp spec.wordBytes] := by
    simp [storeSlotWith, addressForWith, hwb_lt]
  have h0l : loadSlotWith xlen spec.nDigits spec.wordWidth .s0 0 =
      [.load spec.wordWidth .s0 .sp 0] := by simp [loadSlotWith, addressForWith]
  have h1l : loadSlotWith xlen spec.nDigits spec.wordWidth .ra spec.wordBytes =
      [.load spec.wordWidth .ra .sp spec.wordBytes] := by
    simp [loadSlotWith, addressForWith, hwb_lt]
  { enter := fun frame _ => by
      dsimp only
      rw [TargetSpec.target_wordBytes]
      dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith]
      simp only [List.flatMap_cons, List.flatMap_nil, List.zipIdx_cons, List.zipIdx_nil,
        Nat.mul_zero, Nat.mul_one, Nat.zero_add, List.append_nil]
      rw [h16m, h0s, h1s]
      simp only [List.cons_append, List.nil_append],
    leave := fun frame _ => by
      dsimp only
      rw [TargetSpec.target_wordBytes]
      dsimp only [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, leaveWith]
      simp only [List.flatMap_cons, List.flatMap_nil, List.zipIdx_cons, List.zipIdx_nil,
        Nat.mul_zero, Nat.mul_one, Nat.zero_add, List.append_nil]
      rw [h16p, h0l, h1l]
      simp only [List.cons_append, List.nil_append, List.append_assoc],
    retBytes := rfl, retAt := fun _ _ h => h.1,
    wordBytes_le := by
      simp only [TargetSpec.target_wordBytes]
      rcases spec.xlen_eq with rfl | rfl <;> rw [spec.wordBytes_eq] <;> decide,
    retAt_of := fun _ _ _ h h' => ⟨h', h.2⟩,
    scratch := by simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv],
    raReserved := by simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv],
    kept := by simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] <;> decide,
    callee := by simp [frameCode, TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] <;> decide,
    setFp := fun (_ : MachState xlen) _ held =>
      ⟨_, Runs.imm (spec := spec) (op := .addi) (dst := .s0) (imm := 16) held (by decide),
        by simp⟩,
    moveSp := fun _ _ _ (_ : MachState xlen) fits sp => moveSp_runs spec fits sp,
    store :=
      fun _ _ (_ : MachState xlen) (r : Reg) _ _ body fits held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      storeSlot_runs (spec := spec) body
        (by rintro rfl; revert ok; decide)
        held (by simpa [TargetSpec.target_wordBytes] using fits),
    load :=
      fun _ _ (_ : MachState xlen) (r : Reg) _ _ _ held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      loadSlot_runs (spec := spec)
        (by rintro rfl; revert ok; decide)
        (by rintro rfl; revert ok; decide)
        held }

/-- Shared signature of `enter_runs` for any RISC-V `TargetSpec`. -/
public abbrev EnterRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec xlen),
    frame.wordBytes = spec.target.wordBytes →
      spec.target.regs state spec.target.sp = some (BitVec.ofNat xlen (top - spec.target.retBytes)) →
      spec.target.retAt state retAddr →
      top < 2 ^ xlen →
      frame.stackBytes ≤ top →
      top % 16 = 0 →
      (spec.target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
      (∀ a, spec.target.undef state a = false) →
      (∀ r ∈ spec.target.keptRegs, (spec.target.regs state r).isSome) →
      (∀ r ∈ frame.savedRegs, r ∈ spec.target.kit.conv.calleeSaved) →
      ∃ next,
        spec.target.RunsIn (top - frame.stackBytes) top (spec.target.kit.enter frame) state next ∧
          spec.target.regs next spec.target.sp = some (BitVec.ofNat xlen (top - frame.stackBytes)) ∧
          (spec.target.regs next spec.target.fp).isSome ∧
          (∀ r,
            r ≠ spec.target.sp →
              r ≠ spec.target.fp →
              r ∉ spec.target.kit.conv.scratch →
              spec.target.regs next r = spec.target.regs state r) ∧
          (∀ r, (spec.target.regs state r).isSome → (spec.target.regs next r).isSome) ∧
          (∀ a,
            inRange (top - frame.stackBytes + frame.bodyBytes)
                  (frame.stackBytes - frame.bodyBytes) a =
                false →
              (spec.target.mem next).bytes a = (spec.target.mem state).bytes a) ∧
          (spec.target.mem next).regions = (spec.target.mem state).regions ∧
          (∀ a, spec.target.undef next a = false) ∧
          spec.target.world next = spec.target.world state ∧
          spec.target.exitStatus next = spec.target.exitStatus state

/-- **The head of the prologue runs**, as `Patterns.enter_runs` says for RISC-V. -/
public theorem enter_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    EnterRuns spec :=
  (frameFacts spec).enter_runs

/-- Shared signature of `leave_runs` for any RISC-V `TargetSpec`. -/
public abbrev LeaveRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec xlen),
    frame.wordBytes = spec.target.wordBytes →
      spec.target.regs entry spec.target.sp = some (BitVec.ofNat xlen (top - spec.target.retBytes)) →
      top < 2 ^ xlen →
      frame.stackBytes ≤ top →
      top % 16 = 0 →
      (spec.target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
      (∀ a, spec.target.undef entry a = false) →
      (∀ r ∈ spec.target.keptRegs, (spec.target.regs entry r).isSome) →
      (∀ r ∈ frame.savedRegs, r ∈ spec.target.kit.conv.calleeSaved) →
      spec.target.retAt entry retAddr →
      spec.target.RunsIn (top - frame.stackBytes) top (spec.target.kit.enter frame) entry headed →
      spec.target.regs state spec.target.sp = some (BitVec.ofNat xlen (top - frame.stackBytes)) →
      (∀ a,
        inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
              a =
            true →
          (spec.target.mem state).bytes a = (spec.target.mem headed).bytes a) →
      (spec.target.mem state).regions = (spec.target.mem entry).regions →
      (∀ a, spec.target.undef state a = false) →
      ∃ next,
        spec.target.RunsIn (top - frame.stackBytes) top (spec.target.kit.leave frame) state next ∧
          spec.target.regs next spec.target.sp = some (BitVec.ofNat xlen (top - spec.target.retBytes)) ∧
          spec.target.retAt next retAddr ∧
          (∀ r ∈ spec.target.fp :: frame.savedRegs, spec.target.regs next r = spec.target.regs entry r) ∧
          (∀ r,
            r ≠ spec.target.sp →
              r ∉ spec.target.fp :: frame.savedRegs →
              r ∉ spec.target.kit.conv.scratch →
              r ∉ spec.target.kit.conv.reserved →
              spec.target.regs next r = spec.target.regs state r) ∧
          spec.target.mem next = spec.target.mem state ∧
          (∀ a, spec.target.undef next a = false) ∧
          spec.target.world next = spec.target.world state ∧
          spec.target.exitStatus next = spec.target.exitStatus state

/-- **The epilogue but its return runs**, as `Patterns.leave_runs` says for RISC-V. -/
public theorem leave_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    LeaveRuns spec :=
  (frameFacts spec).leave_runs

end Millipede.RV

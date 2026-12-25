module

public import Millipede.Target.RV32.SelPatternsFrame

/-!
# RISC-V 32's prologue head and epilogue on the machine

`enter_runs` and `leave_runs` of RISC-V 32's `Backend.SelTarget.Patterns`, the shared
`Backend.SelTarget.FrameCode.Facts.enter_runs` and `leave_runs` for `frameCode`: the record of `s0`
and `ra` pushed and popped, `sp` moved by `moveSp_runs`, and the registers saved and restored by
`storeSlot_runs` and `loadSlot_runs`.
-/

namespace Millipede.RV32

open Millipede.Backend (SelTarget Spot Src inRange loadWord_writeNat)

/-! ## Moving the stack pointer -/

/-- A stack pointer at `value` between `low` and `high` is in bounds. -/
public theorem spIn_of {state : MachState} {low high value : Nat}
    (sp : state.get .sp = some (BitVec.ofNat 32 value)) (lt : value < 2 ^ 32)
    (bounds : low ≤ value ∧ value ≤ high) : target.SpIn low high state :=
  ⟨_, sp, by
    simp [Nat.mod_eq_of_lt lt]; omega, by
    simp [Nat.mod_eq_of_lt lt]; omega⟩

/-- An instruction that sets `sp` to a value in bounds runs in them from a state in them. -/
private theorem runsIn_setSp {state : MachState} {instr : Instr} {low high after : Nat}
    (plain : target.ctl instr = .plain)
    (exec : execBasic state state.pc instr = some (state.setReg .sp (BitVec.ofNat 32 after)))
    (start : target.SpIn low high state) (bounds : low ≤ after ∧ after ≤ high ∧ high < 2 ^ 32) :
    target.RunsIn low high [instr] state (state.setReg .sp (BitVec.ofNat 32 after)) :=
  .cons _ _ _ _ _ start plain exec
    (.nil _ (spIn_of (value := after) (by simp) (by omega) (by omega)))

/-- **`moveSp` moves the stack pointer** by `bytes`, down from `low + bytes` to `low` or up from
`low` to `low + bytes`, by `addi` or through `t4`, writing only `sp` and `t4`. -/
public theorem moveSp_runs {state : MachState} {down : Bool} {low bytes : Nat}
    (fits : low + bytes < 2 ^ 32)
    (sp : state.get .sp = some (BitVec.ofNat 32 (if down then low + bytes else low))) :
    ∃ next : MachState,
      target.RunsIn low (low + bytes) (moveSp down bytes) state next ∧
        target.Writes [.sp, .t4] [] state next ∧
        next.get .sp = some (BitVec.ofNat 32 (if down then low else low + bytes)) := by
  have start : target.SpIn low (low + bytes) state :=
    spIn_of sp (by cases down <;> simp <;> omega) (by cases down <;> simp)
  have after :
    low ≤ (if down then low else low + bytes) ∧
      (if down then low else low + bytes) ≤ low + bytes ∧ low + bytes < 2 ^ 32 := by
    cases down <;> simp [fits]
  unfold moveSp; split
  · rename_i zero; subst zero;
    exact
      ⟨state, .nil _ start, (SelTarget.Writes.refl (t := target) state).mono (by simp) (by simp), by
        cases down <;> simpa using sp⟩
  split
  · refine
      ⟨_,
        runsIn_setSp (instr := .imm .addi .sp .sp (if down then -(bytes : Int) else bytes)) rfl ?_
          start after,
        (Runs.writes_setReg _ _ _).mono
          (show ∀ r ∈ ([.sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp),
        by simp⟩
    simp [execBasic, sp, ImmOp.eval]; congr 2;
    cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega
  · obtain ⟨built, run, value⟩ := movImm_runs (dst := .t4) (by decide) (by decide) bytes state
    refine
      ⟨_,
        (run.straight.runsIn start).append
          (runsIn_setSp rfl ?_ (start.of_sp run.straight.sp) after),
        (run.writes.trans (Runs.writes_setReg _ _ _)).mono
          (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg) by decide) (by simp),
        by simp⟩
    simp [execBasic, (run.get (by decide)).trans sp, value, addrScratch, RegOp.eval]
    congr 2; cases down <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega

/-! ## The prologue and the epilogue -/

/-- RISC-V 32's frame code: the record of `s0` and `ra`, `s0` pointed at the caller's `sp`, `sp`
moved by `moveSp`, and the registers saved and restored by `storeSlot` and `loadSlot`, all through
`t4` at most. This is data. -/
private def frameCode : target.FrameCode :=
  { ra := .ra, scratch := [.t4], setFp := [.imm .addi .s0 .sp 16], moveSp, store := storeSlot,
    load := loadSlot }

/-- **RISC-V 32's frame code runs as the shared proofs of the prologue and the epilogue need.** -/
private theorem frameFacts : frameCode.Facts :=
  { enter := fun _ _ => rfl, leave := fun _ _ => rfl, retBytes := rfl, retAt := fun _ _ h => h.1,
    wordBytes_le := by decide, retAt_of := fun _ _ _ h h' => ⟨h', h.2⟩, scratch := by decide,
    raReserved := by decide, kept := by decide, callee := by decide,
    setFp := fun (_ : MachState) _ held =>
      ⟨_, Runs.imm (op := .addi) (dst := .s0) (imm := 16) held (by decide), by simp⟩,
    moveSp := fun _ _ _ (_ : MachState) fits sp => moveSp_runs fits sp,
    store :=
      fun _ _ (_ : MachState) (r : Reg) _ _ body fits held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      storeSlot_runs body
        (by
          rintro rfl; revert ok; decide)
        held fits,
    load :=
      fun _ _ (_ : MachState) (r : Reg) _ _ _ held
        (ok : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved) =>
      loadSlot_runs
        (by
          rintro rfl; revert ok; decide)
        (by
          rintro rfl; revert ok; decide)
        held }

/-- **The head of the prologue runs**, as `Patterns.enter_runs` says for RISC-V 32. -/
public theorem enter_runs :
    ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec 32),
      frame.wordBytes = target.wordBytes →
        target.regs state target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) →
        target.retAt state retAddr →
        top < 2 ^ 32 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 32 (top - frame.stackBytes)) ∧
            (target.regs next target.fp).isSome ∧
            (∀ r,
              r ≠ target.sp →
                r ≠ target.fp →
                r ∉ target.kit.conv.scratch → target.regs next r = target.regs state r) ∧
            (∀ r, (target.regs state r).isSome → (target.regs next r).isSome) ∧
            (∀ a,
              inRange (top - frame.stackBytes + frame.bodyBytes)
                    (frame.stackBytes - frame.bodyBytes) a =
                  false →
                (target.mem next).bytes a = (target.mem state).bytes a) ∧
            (target.mem next).regions = (target.mem state).regions ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧
            target.exitStatus next = target.exitStatus state :=
  frameFacts.enter_runs

/-- **The epilogue but its return runs**, as `Patterns.leave_runs` says for RISC-V 32: it restores
the saved registers from the saved area, moves `sp` up to the frame record, reloads `s0` and `ra`
from it and pops it. -/
public theorem leave_runs :
    ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec 32),
      frame.wordBytes = target.wordBytes →
        target.regs entry target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) →
        top < 2 ^ 32 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef entry a = false) →
        (∀ r ∈ target.keptRegs, (target.regs entry r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        target.retAt entry retAddr →
        target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) entry headed →
        target.regs state target.sp = some (BitVec.ofNat 32 (top - frame.stackBytes)) →
        (∀ a,
          inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                a =
              true →
            (target.mem state).bytes a = (target.mem headed).bytes a) →
        (target.mem state).regions = (target.mem entry).regions →
        (∀ a, target.undef state a = false) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.leave frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 32 (top - target.retBytes)) ∧
            target.retAt next retAddr ∧
            (∀ r ∈ target.fp :: frame.savedRegs, target.regs next r = target.regs entry r) ∧
            (∀ r,
              r ≠ target.sp →
                r ∉ target.fp :: frame.savedRegs →
                r ∉ target.kit.conv.scratch →
                r ∉ target.kit.conv.reserved → target.regs next r = target.regs state r) ∧
            target.mem next = target.mem state ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧
            target.exitStatus next = target.exitStatus state :=
  frameFacts.leave_runs

end Millipede.RV32

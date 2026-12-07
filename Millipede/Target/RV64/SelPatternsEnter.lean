module

public import Millipede.Target.RV64.SelPatternsFrame

/-!
# RISC-V's prologue head and epilogue on the machine

`enter_runs` and `leave_runs` of RISC-V's `Backend.SelTarget.Patterns`, the shared
`Backend.SelTarget.FrameCode.Facts.enter_runs` and `leave_runs` for `frameCode`: the record of `s0`
and `ra` pushed and popped, `sp` moved by `moveSp_runs`, and the registers saved and restored by
`storeSlot_runs` and `loadSlot_runs`.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (SelTarget Spot Src inRange loadWord_writeNat)

/-! ## Moving the stack pointer -/

/-- A stack pointer at `value` between `low` and `high` is in bounds. -/
theorem spIn_of {state : MachState} {low high value : Nat}
    (sp : state.get .sp = some (BitVec.ofNat 64 value)) (lt : value < 2 ^ 64)
    (bounds : low ≤ value ∧ value ≤ high) : target.SpIn low high state :=
  ⟨_, sp, by simp [Nat.mod_eq_of_lt lt]; omega, by simp [Nat.mod_eq_of_lt lt]; omega⟩

/-- An instruction that sets `sp` from one value in bounds to another runs in them. -/
theorem runsIn_setSp {state : MachState} {instr : Instr} {low high before after : Nat}
    (plain : target.ctl instr = .plain)
    (exec : execBasic state state.pc instr = some (state.setReg .sp (BitVec.ofNat 64 after)))
    (sp : state.get .sp = some (BitVec.ofNat 64 before))
    (bounds : low ≤ before ∧ before ≤ high ∧ low ≤ after ∧ after ≤ high ∧ high < 2 ^ 64) :
    target.RunsIn low high [instr] state (state.setReg .sp (BitVec.ofNat 64 after)) :=
  .cons _ _ _ _ _ (spIn_of sp (by omega) (by omega)) plain exec
    (.nil _ (spIn_of (value := after) (by simp) (by omega) (by omega)))

/-- **`moveSp` moves the stack pointer** by `bytes`, down from `low + bytes` to `low` or up from
`low` to `low + bytes`, by `addi` or through `t4`, writing only `sp` and `t4`. -/
theorem moveSp_runs {state : MachState} {down : Bool} {low bytes : Nat} (fits : low + bytes < 2 ^ 64)
    (sp : state.get .sp = some (BitVec.ofNat 64 (if down then low + bytes else low))) :
    ∃ next : MachState, target.RunsIn low (low + bytes) (moveSp down bytes) state next ∧
      target.Writes [.t4, .sp] [] state next ∧
      next.get .sp = some (BitVec.ofNat 64 (if down then low else low + bytes)) := by
  have range : ∀ v, v = (if down then low + bytes else low) ∨ v = (if down then low else low + bytes) →
      low ≤ v ∧ v ≤ low + bytes := by intro v h; cases down <;> simp at h <;> omega
  have lt : (if down then low + bytes else low) < 2 ^ 64 := by cases down <;> simp <;> omega
  -- the new value, by `addi`, `sub` or `add`
  have moved : ∀ imm : Int, imm = (if down then -(bytes : Int) else bytes) →
      BitVec.ofNat 64 (if down then low + bytes else low) + BitVec.ofInt 64 imm =
        BitVec.ofNat 64 (if down then low else low + bytes) ∧
      RegOp.eval (if down then .sub else .add) (BitVec.ofNat 64 (if down then low + bytes else low))
        (BitVec.ofNat 64 bytes) = BitVec.ofNat 64 (if down then low else low + bytes) := by
    rintro imm rfl
    cases down <;> constructor <;> apply BitVec.eq_of_toNat_eq <;> simp [RegOp.eval] <;> omega
  have bounds := fun v w (hv : v = _ ∨ v = _) (hw : w = _ ∨ w = _) =>
    And.intro (range v hv).1 (And.intro (range v hv).2 (And.intro (range w hw).1
      (And.intro (range w hw).2 fits)))
  unfold moveSp
  split
  · rename_i zero; subst zero
    exact ⟨state, .nil _ (spIn_of sp lt (range _ (.inl rfl))),
      (SelTarget.Writes.refl (t := target) state).mono (by simp) (by simp), by cases down <;> simpa using sp⟩
  split
  · -- one `addi`
    refine ⟨_, runsIn_setSp (instr := .imm .addi .sp .sp (if down then -(bytes : Int) else bytes))
      rfl (by simp [execBasic, sp, ImmOp.eval, (moved _ rfl).1]) sp
      (bounds _ _ (.inl rfl) (.inr rfl)), (Runs.writes_setReg _ _ _).mono
        (fun _ h => List.mem_cons_of_mem _ h) (by simp), by simp⟩
  · -- `t4`, then `sub` or `add`
    obtain ⟨built, run, value⟩ := movImm_runs (dst := .t4) (by decide) (by decide) bytes state
    have spBuilt := (run.get (by decide)).trans sp
    have exec : execBasic built built.pc (.reg (if down then .sub else .add) .sp .sp addrScratch) =
        some (built.setReg .sp (BitVec.ofNat 64 (if down then low else low + bytes))) := by
      rw [← (moved _ rfl).2]; simp [execBasic, spBuilt, value, addrScratch]
    refine ⟨_, (run.straight.runsIn (spIn_of sp lt (range _ (.inl rfl)))).append
      (runsIn_setSp rfl exec spBuilt (bounds _ _ (.inl rfl) (.inr rfl))),
      (run.writes.trans (Runs.writes_setReg _ _ _)).mono (fun _ h => h) (by simp), by simp⟩

/-! ## The prologue and the epilogue -/

/-- RISC-V's frame code: the record of `s0` and `ra`, `s0` pointed at the caller's `sp`, `sp` moved
by `moveSp`, and the registers saved and restored by `storeSlot` and `loadSlot`, all through `t4`
at most. This is data. -/
def frameCode : target.FrameCode where
  ra := .ra
  scratch := [.t4]
  setFp := [.imm .addi .s0 .sp 16]
  moveSp := moveSp
  store := storeSlot
  load := loadSlot

/-- **RISC-V's frame code runs as the shared proofs of the prologue and the epilogue need.** -/
theorem frameFacts : frameCode.Facts where
  enter _ := rfl
  leave _ := rfl
  retBytes := rfl
  retAt _ _ h := h.1
  retAt_of _ _ _ h h' := ⟨h', h.2⟩
  scratch := show ∀ r ∈ ([.t4] : List Reg), r ∈ regConv.scratch by decide
  raReserved := show Reg.ra ∈ regConv.reserved by decide
  kept := show ∀ r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved, r ≠ .sp ∧ r ∉ ([.t4] : List Reg) by
    decide
  callee := show ∀ r ∈ regConv.calleeSaved, r ≠ .s0 ∧ r ≠ .ra by decide
  setFp (_ : MachState) _ held := ⟨_, Runs.imm (op := .addi) (dst := .s0) (imm := 16) held (by decide), by simp⟩
  moveSp _ _ _ (state : MachState) fits sp := by
    obtain ⟨next, run, writes, spNext⟩ := moveSp_runs fits sp
    exact ⟨next, run, writes.mono (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg)
      by decide) (by simp), spNext⟩
  store _ _ (state : MachState) (r : Reg) _ _ body fits held callee :=
    storeSlot_runs body (by rintro rfl; exact (show Reg.t4 ∉ Reg.s0 :: Reg.ra :: regConv.calleeSaved by decide) callee)
      held fits
  load _ _ (state : MachState) (r : Reg) _ _ _ held callee := by
    have callee : r ∈ Reg.s0 :: Reg.ra :: regConv.calleeSaved := callee
    obtain ⟨next, run, loaded⟩ := loadSlot_runs (dst := r) (by rintro rfl; revert callee; decide)
      (by rintro rfl; revert callee; decide) held
    exact ⟨next, run.mono (show ∀ x ∈ ([.t4, r] : List Reg), x ∈ ([r, .t4] : List Reg) by simp)
      (by simp), loaded⟩

/-- **The head of the prologue runs**, as `Patterns.enter_runs` says for RISC-V. -/
theorem enter_runs : ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec 64),
    target.regs state target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) →
    target.retAt state retAddr → top < 2 ^ 64 →
    frame.stackBytes ≤ top → top % 16 = 0 →
    (target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
    ∃ next, target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) state next ∧
      target.regs next target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
      (target.regs next target.fp).isSome ∧
      (∀ r, r ≠ target.sp → r ≠ target.fp → r ∉ target.kit.conv.scratch →
        target.regs next r = target.regs state r) ∧
      (∀ r, (target.regs state r).isSome → (target.regs next r).isSome) ∧
      (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
          (frame.stackBytes - frame.bodyBytes) a = false →
        (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧ (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = target.exitStatus state :=
  frameFacts.enter_runs

/-- **The epilogue but its return runs**, as `Patterns.leave_runs` says for RISC-V: it restores
the saved registers from the saved area, moves `sp` up to the frame record, reloads `s0` and `ra`
from it and pops it. -/
theorem leave_runs : ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec 64),
    target.regs entry target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) → top < 2 ^ 64 →
    frame.stackBytes ≤ top → top % 16 = 0 →
    (target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, target.undef entry a = false) → (∀ r ∈ target.keptRegs, (target.regs entry r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) → target.retAt entry retAddr →
    target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) entry headed →
    target.regs state target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) →
    (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
        (frame.stackBytes - frame.bodyBytes) a = true →
      (target.mem state).bytes a = (target.mem headed).bytes a) →
    (target.mem state).regions = (target.mem entry).regions → (∀ a, target.undef state a = false) →
    ∃ next, target.RunsIn (top - frame.stackBytes) top (target.kit.leave frame) state next ∧
      target.regs next target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) ∧
      target.retAt next retAddr ∧
      (∀ r ∈ target.fp :: frame.savedRegs, target.regs next r = target.regs entry r) ∧
      (∀ r, r ≠ target.sp → r ∉ target.fp :: frame.savedRegs → r ∉ target.kit.conv.scratch →
        r ∉ target.kit.conv.reserved → target.regs next r = target.regs state r) ∧
      target.mem next = target.mem state ∧ (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = target.exitStatus state :=
  frameFacts.leave_runs

end Millipede.RV64

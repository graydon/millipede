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

/-- Adding a negative immediate subtracts, without wrapping. -/
theorem ofNat_add_ofInt_neg {x n : Nat} (le : n ≤ x) :
    BitVec.ofNat 64 x + BitVec.ofInt 64 (-(n : Int)) = BitVec.ofNat 64 (x - n) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Adding a nonnegative immediate adds, without wrapping. -/
theorem ofNat_add_ofInt_nat (x k : Nat) :
    BitVec.ofNat 64 x + BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (x + k) := by
  apply BitVec.eq_of_toNat_eq; simp

/-- What `addi` computes. -/
theorem exec_addi {state : MachState} {dst src : Reg} {imm : Int} {x : BitVec 64}
    (hx : state.get src = some x) : execBasic state state.pc (.imm .addi dst src imm) =
      some (state.setReg dst (ImmOp.addi.eval x imm)) := by
  simp [execBasic, hx]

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

/-- RISC-V's frame code: the record of `s0` and `ra`, `sp` moved by `moveSp`, and the registers
saved and restored by `storeSlot` and `loadSlot`, all through `t4` at most. This is data. -/
def frameCode : target.FrameCode where
  ra := .ra
  scratch := [.t4]
  push := pushRecord
  pop := [.load .w8 .s0 .sp 0, .load .w8 .ra .sp 8, .imm .addi .sp .sp 16]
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
  fpOk := show Reg.s0 ≠ .sp ∧ Reg.s0 ∉ ([.t4] : List Reg) by decide
  callee := show ∀ r ∈ regConv.calleeSaved, r ≠ .sp ∧ r ≠ .s0 ∧ r ≠ .ra ∧ r ∉ ([.t4] : List Reg) by
    decide
  push frame top (state : MachState) start := by
    have size : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
      simp only [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    obtain ⟨fits, noWrap⟩ := start.fits
    have sp : state.get .sp = some (BitVec.ofNat 64 top) := start.sp
    obtain ⟨fpValue, fp⟩ : ∃ v, state.get .s0 = some v :=
      Option.isSome_iff_exists.mp (start.held .s0 (List.mem_cons_self ..))
    obtain ⟨raValue, ra⟩ : ∃ v, state.get .ra = some v :=
      Option.isSome_iff_exists.mp (start.held .ra (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have writable : ∀ a, top - 16 ≤ a → a + 8 ≤ top → state.mem.writable a 8 = true := fun a lo hi =>
      SelTarget.writable_sub (at_ := a) (size := 8) start.writable (by omega) (by omega)
    -- `sp` down 16, store `s0` and `ra`, point `s0` at the caller's `sp`
    have down : BitVec.ofNat 64 top + BitVec.ofInt 64 (-16) = BitVec.ofNat 64 (top - 16) :=
      ofNat_add_ofInt_neg (n := 16) (by omega)
    have push := runsIn_setSp (low := top - frame.stackBytes) (high := top) (after := top - 16)
      (instr := .imm .addi .sp .sp (-16)) rfl (by
        simp only [execBasic, sp, ImmOp.eval, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, MachState.setReg_mem, MachState.setReg_world,
          MachState.setReg_exitStatus, MachState.setReg_withPc, down])
      sp (by omega)
    let pushed := state.setReg .sp (BitVec.ofNat 64 (top - 16))
    have spPushed : pushed.get .sp = some (BitVec.ofNat 64 (top - 16)) := by simp [pushed]
    have addr0 : (BitVec.ofNat 64 (top - 16) + BitVec.ofInt 64 0).toNat = top - 16 := by simp; omega
    have addr8 : (BitVec.ofNat 64 (top - 16) + BitVec.ofInt 64 8).toNat = top - 8 := by simp; omega
    let fpStored : MachState := { pushed with mem := pushed.mem.writeNat (top - 16) 8 fpValue.toNat }
    let raStored : MachState := { fpStored with mem := fpStored.mem.writeNat (top - 8) 8 raValue.toNat }
    have fpWritable : fpStored.mem.writable (top - 8) 8 = true := by
      simpa [fpStored, pushed] using (SelTarget.access_of_regions (mem := state.mem)
        (mem' := state.mem.writeNat (top - 16) 8 fpValue.toNat) rfl _ _).2.trans
          (writable _ (by omega) (by omega))
    have storeFp : Runs [.store .w8 .s0 .sp 0] [] [top - 16] pushed fpStored := by
      have := Runs.store (width := .w8) (offset := 0) (src := .s0) (base := .sp) (state := pushed)
        (value := fpValue) (by simpa [pushed] using fp) spPushed
        (by rw [addr0]; exact writable _ (by omega) (by omega))
      rwa [addr0] at this
    have storeRa : Runs [.store .w8 .ra .sp 8] [] [top - 8] fpStored raStored := by
      have := Runs.store (width := .w8) (offset := 8) (src := .ra) (base := .sp) (state := fpStored)
        (value := raValue) (show pushed.get .ra = some raValue by simpa [pushed] using ra) spPushed
        (by rw [addr8]; exact fpWritable)
      rwa [addr8] at this
    have setFp := Runs.imm (op := .addi) (dst := .s0) (imm := 16) (src := .sp) (state := raStored)
      spPushed (by decide)
    have up : ImmOp.addi.eval (BitVec.ofNat 64 (top - 16)) 16 = BitVec.ofNat 64 top := by
      simp only [ImmOp.eval]; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [up] at setFp
    have rest := (storeFp.append storeRa).append setFp
    refine ⟨_, push.append (rest.straight.runsIn (spIn_of spPushed (by omega) (by omega))),
      ((Runs.writes_setReg state .sp _).trans rest.writes).mono
        (show ∀ r ∈ ([.sp, .s0] : List Reg), r ∈ ([.sp, .s0, .t4] : List Reg) by decide) (by simp),
      show (raStored.setReg .s0 (BitVec.ofNat 64 top)).get .sp = _ by
        simp only [MachState.get_setReg, reduceCtorEq, false_and, ite_false]; exact spPushed,
      show ((raStored.setReg .s0 (BitVec.ofNat 64 top)).get .s0).isSome by simp, ?_, ?_⟩
    · show loadWord 64 raStored.mem 8 (top - 16) = state.get .s0
      rw [fp, ← loadWord_writeNat (mem := pushed.mem) (addr := top - 16)
        (by simpa [pushed] using writable _ (by omega) (by omega)) fpValue]
      exact SelTarget.loadWord_kept (addr := top - 16) storeRa.writes (by simp; omega)
    · show loadWord 64 (fpStored.mem.writeNat (top - 8) 8 raValue.toNat) 8 (top - 8) = state.get .ra
      rw [ra]; exact loadWord_writeNat fpWritable raValue
  pop top (state : MachState) vfp vra body range fp ra := by
    have sp : state.get .sp = some (BitVec.ofNat 64 (top - 16)) := body.sp
    have load : ∀ s : MachState, s.get .sp = state.get .sp → s.mem = state.mem → ∀ k : Nat,
        s.load .w8 .sp (k : Int) = target.spotValue state (.slot k) := fun s spS memS k => by
      rw [spotValue_slot, sp, Option.bind_some]
      simp only [MachState.load, MachState.addr, spS, sp, memS, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Flat.Width.bytes, ofNat_add_ofInt_nat, BitVec.ofNat_add_ofNat]
    have loadFp := Runs.load (dst := .s0) (offset := (0 : Nat)) ((load state rfl rfl 0).trans fp)
      (by decide)
    have loadRa := Runs.load (state := state.setReg .s0 vfp) (dst := .ra) (offset := (8 : Nat))
      ((load _ (by simp) (by simp) 8).trans ra) (by decide)
    have spRecord : ((state.setReg .s0 vfp).setReg .ra vra).get .sp =
        some (BitVec.ofNat 64 (top - 16)) := by simp [sp]
    have up : BitVec.ofNat 64 (top - 16) + BitVec.ofInt 64 16 = BitVec.ofNat 64 top := by
      rw [show (16 : Int) = ((16 : Nat) : Int) from rfl, ofNat_add_ofInt_nat]; congr 1; omega
    have popRun := runsIn_setSp (low := top - 16) (high := top) (after := top)
      (instr := .imm .addi .sp .sp 16) rfl ((exec_addi spRecord).trans (by simp only [ImmOp.eval, up]))
      spRecord (by omega)
    have both := loadFp.append loadRa
    exact ⟨_, (both.straight.runsIn (spIn_of sp (by omega) (by omega))).append popRun,
      (both.writes.trans (Runs.writes_setReg _ .sp _)).mono
        (show ∀ r ∈ ([.s0, .ra, .sp] : List Reg), r ∈ ([.sp, .s0, .ra, .t4] : List Reg) by decide)
        (by simp),
      by simp, by simp, by simp [frameCode]⟩
  moveSp _ _ _ (state : MachState) fits sp := by
    obtain ⟨next, run, writes, spNext⟩ := moveSp_runs fits sp
    exact ⟨next, run, writes.mono (show ∀ r ∈ ([.t4, .sp] : List Reg), r ∈ ([.sp, .t4] : List Reg)
      by decide) (by simp), spNext⟩
  store _ _ (state : MachState) (r : Reg) _ _ body fits held callee :=
    storeSlot_runs body (by rintro rfl; exact (show Reg.t4 ∉ regConv.calleeSaved by decide) callee)
      held fits
  load _ _ (state : MachState) (r : Reg) _ _ _ held callee := by
    have callee : r ∈ regConv.calleeSaved := callee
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

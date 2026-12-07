module

public import Millipede.Target.RV64.SelPatternsFrame

/-!
# RISC-V's prologue head and epilogue on the machine

`enter_runs` and `leave_runs` of RISC-V's `Backend.SelTarget.Patterns`. `enter_spec` runs the head
of the prologue: it pushes the frame record of `s0` and `ra`, moves `sp` to the body's with
`moveSp_runs`, and saves the callee-saved registers with `saves_runs`, and it says what the saved
area then holds. `leave_runs` reads the saved area back with `restores_runs`; the run of the head
it is given is the one `enter_spec` describes, because runs are deterministic, `RunsIn.det`.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (SelTarget Spot Src inRange)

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
theorem moveSp_runs {state : MachState} {down : Bool} {low bytes before after : Nat}
    (fits : low + bytes < 2 ^ 64)
    (ends : (before, after) = if down then (low + bytes, low) else (low, low + bytes))
    (sp : state.get .sp = some (BitVec.ofNat 64 before)) :
    ∃ next, target.RunsIn low (low + bytes) (moveSp down bytes) state next ∧
      target.Writes [.t4, .sp] [] state next ∧ next.get .sp = some (BitVec.ofNat 64 after) := by
  have range : low ≤ before ∧ before ≤ low + bytes ∧ low ≤ after ∧ after ≤ low + bytes ∧
      low + bytes < 2 ^ 64 := by cases down <;> simp at ends <;> omega
  -- the new value, by `addi`, `sub` or `add`
  have moved : ∀ imm : Int, imm = (if down then -(bytes : Int) else bytes) →
      BitVec.ofNat 64 before + BitVec.ofInt 64 imm = BitVec.ofNat 64 after ∧
      RegOp.eval (if down then .sub else .add) (BitVec.ofNat 64 before) (BitVec.ofNat 64 bytes) =
        BitVec.ofNat 64 after := by
    rintro imm rfl
    cases down <;> simp at ends <;> obtain ⟨rfl, rfl⟩ := ends <;>
      constructor <;> apply BitVec.eq_of_toNat_eq <;> simp [RegOp.eval] <;> omega
  unfold moveSp
  split
  · rename_i zero; subst zero
    have same : after = before := by omega
    subst same
    exact ⟨state, .nil _ (spIn_of sp (by omega) (by omega)),
      (SelTarget.Writes.refl (t := target) state).mono (by simp) (by simp), sp⟩
  split
  · -- one `addi`
    refine ⟨_, runsIn_setSp (instr := .imm .addi .sp .sp (if down then -(bytes : Int) else bytes))
      rfl (by simp [execBasic, sp, ImmOp.eval, (moved _ rfl).1]) sp range,
      (Runs.writes_setReg _ _ _).mono (fun _ h => List.mem_cons_of_mem _ h) (by simp), by simp⟩
  · -- `t4`, then `sub` or `add`
    obtain ⟨built, run, value⟩ := movImm_runs (dst := .t4) (by decide) (by decide) bytes state
    have spBuilt : built.get .sp = some (BitVec.ofNat 64 before) := (run.get (by decide)).trans sp
    have exec : execBasic built built.pc (.reg (if down then .sub else .add) .sp .sp addrScratch) =
        some (built.setReg .sp (BitVec.ofNat 64 after)) := by
      rw [← (moved _ rfl).2]; simp [execBasic, spBuilt, value, addrScratch]
    refine ⟨_, (run.straight.runsIn (spIn_of sp (by omega) (by omega))).append
      (runsIn_setSp rfl exec spBuilt range), (run.writes.trans (Runs.writes_setReg _ _ _)).mono
        (fun _ h => h) (by simp), by simp⟩


/-! ## The saved area -/

/-- **The saves of the prologue** store each register at its word of the saved area, writing only
`t4` and those words. -/
theorem saves_runs {frame : Frame} {base : BitVec 64} : ∀ (regs : List Reg) (k : Nat)
    (state : MachState), target.InBody base frame.stackBytes state →
    (∀ r ∈ regs, r ∈ regConv.calleeSaved ∧ (state.get r).isSome) →
    frame.bodyBytes + 8 * (k + regs.length) ≤ frame.stackBytes →
    ∃ next, Runs ((regs.zipIdx k).flatMap fun (r, i) => storeSlot r (frame.bodyBytes + 8 * i)) [.t4]
        ((List.range regs.length).map fun j => base.toNat + (frame.bodyBytes + 8 * (k + j)))
        state next ∧
      ∀ j (h : j < regs.length),
        target.spotValue next (.slot (frame.bodyBytes + 8 * (k + j))) = state.get regs[j]
  | [], k, state, _, _, _ => ⟨state, (Runs.nil state).mono (by simp) (by simp), by simp⟩
  | r :: rest, k, state, body, ok, fits => by
    simp only [List.length_cons] at fits
    obtain ⟨callee, defined⟩ := ok r (List.mem_cons_self ..)
    obtain ⟨value, holds⟩ := Option.isSome_iff_exists.mp defined
    have notT4 : r ≠ .t4 := by rintro rfl; revert callee; decide
    obtain ⟨stored, store, kept⟩ := storeSlot_runs (offset := frame.bodyBytes + 8 * k) body notT4
      holds (by omega)
    have restKept : ∀ r ∈ rest, stored.get r = state.get r := fun r' h => store.get (by
      have := (ok r' (List.mem_cons_of_mem _ h)).1; simp; rintro rfl; revert this; decide)
    obtain ⟨next, run, values⟩ := saves_runs rest (k + 1) stored
      (body.of_writes store.writes store.straight.sp)
      (fun r' h => ⟨(ok r' (List.mem_cons_of_mem _ h)).1, by
        rw [restKept r' h]; exact (ok r' (List.mem_cons_of_mem _ h)).2⟩) (by omega)
    have noWrap := body.noWrap
    have both := (store.append run).mono (regs' := [.t4]) (words' := (List.range (rest.length + 1)).map
      fun j => base.toNat + (frame.bodyBytes + 8 * (k + j))) (by simp) (fun w hw => by
        simp at hw ⊢; rcases hw with rfl | ⟨j, hj, rfl⟩
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨j + 1, by omega, by omega⟩)
    refine ⟨next, by simpa using both, fun j h => ?_⟩
    cases j with
    | zero =>
      show target.spotValue next (.slot (frame.bodyBytes + 8 * k)) = state.get r
      rw [holds, ← kept]
      refine run.writes.slot_apart (run.straight.sp.trans (store.straight.sp.trans body.sp))
        (store.straight.sp.trans body.sp) (fun _ => rfl) fun w hw => ?_
      simp at hw; obtain ⟨j, -, rfl⟩ := hw
      rw [SelTarget.wordAt_addr _ (by omega)]; omega
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega, values j (by simpa using h)]
      exact restKept _ (List.getElem_mem _)

/-- **The restores of the epilogue** load each register from its word of the saved area, writing
only `t4` and those registers, so each register holds what its word holds. -/
theorem restores_runs {frame : Frame} {entry : MachState} : ∀ (regs : List Reg) (k : Nat)
    (state : MachState), (∀ r ∈ regs, r ∈ regConv.calleeSaved ∧ (entry.get r).isSome) →
    (∀ j (h : j < regs.length),
      target.spotValue state (.slot (frame.bodyBytes + 8 * (k + j))) = entry.get regs[j]) →
    ∃ next, Runs ((regs.zipIdx k).flatMap fun (r, i) => loadSlot r (frame.bodyBytes + 8 * i))
        (.t4 :: regs) [] state next ∧ ∀ r ∈ regs, next.get r = entry.get r
  | [], k, state, _, _ => ⟨state, (Runs.nil state).mono (by simp) (by simp), by simp⟩
  | r :: rest, k, state, ok, holds => by
    obtain ⟨callee, defined⟩ := ok r (List.mem_cons_self ..)
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp defined
    have notT4 : r ≠ .t4 := by rintro rfl; revert callee; decide
    obtain ⟨loaded, load, holdsR⟩ := loadSlot_runs (dst := r) (state := state)
      (offset := frame.bodyBytes + 8 * k) (by rintro rfl; revert callee; decide)
      (by rintro rfl; revert callee; decide) ((holds 0 (by simp)).trans hvalue)
    have sp : loaded.get .sp = state.get .sp := load.straight.sp
    have mem : loaded.mem = state.mem := load.writes.mem_eq
    obtain ⟨next, run, values⟩ := restores_runs rest (k + 1) loaded
      (fun r' h => ok r' (List.mem_cons_of_mem _ h)) (fun j h => by
        rw [spotValue_slot, sp, mem, ← spotValue_slot, show k + 1 + j = k + (j + 1) by omega]
        exact holds (j + 1) (by simp; omega))
    refine ⟨next, (load.append run).mono (by simp; grind) (by simp), fun r' hr' => ?_⟩
    by_cases inRest : r' ∈ rest
    · exact values r' inRest
    · obtain rfl : r' = r := by simpa [inRest] using hr'
      rw [run.get (by simp [inRest, notT4]), holdsR, hvalue]

end Millipede.RV64

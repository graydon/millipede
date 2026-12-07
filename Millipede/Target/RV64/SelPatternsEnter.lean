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

/-- Adding a negative immediate subtracts, without wrapping. -/
theorem ofNat_add_ofInt_neg {x n : Nat} (le : n ≤ x) :
    BitVec.ofNat 64 x + BitVec.ofInt 64 (-(n : Int)) = BitVec.ofNat 64 (x - n) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Adding a nonnegative immediate adds, without wrapping. -/
theorem ofNat_add_ofInt_nat (x k : Nat) :
    BitVec.ofNat 64 x + BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (x + k) := by
  apply BitVec.eq_of_toNat_eq; simp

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

/-! ## The head of the prologue -/

/-- An eight-byte load reads the same after code that writes words apart from it. -/
theorem loadWord_kept {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) {addr : Nat}
    (apart : ∀ w ∈ words, addr + 8 ≤ w ∨ w + 8 ≤ addr) :
    loadWord 64 next.mem 8 addr = loadWord 64 state.mem 8 addr := by
  have regions : next.mem.regions = state.mem.regions := writes.regions
  have bytes : next.mem.readNat addr 8 = state.mem.readNat addr 8 :=
    SelTarget.readNat_congr fun i lt => writes.bytes _ fun w hw => by have := apart w hw; omega
  simp only [loadWord, (SelTarget.access_of_regions regions _ _).1, bytes]

/-- The state the head of a prologue runs from, as `enter_runs` assumes it: the stack pointer at
`top`, a multiple of 16 below the end of the address space with the frame below it writable, and
the frame pointer, the return address and the callee-saved registers to save defined. This is
proof-only evidence. -/
structure FrameStart (frame : Frame) (state : MachState) (top : Nat) : Prop where
  /-- the stack pointer is at `top` -/
  sp : state.get .sp = some (BitVec.ofNat 64 top)
  /-- which is below the end of the address space -/
  noWrap : top < 2 ^ 64
  /-- and a multiple of 16 above the frame -/
  fits : frame.stackBytes ≤ top
  aligned : top % 16 = 0
  /-- the frame may be written -/
  writable : state.mem.writable (top - frame.stackBytes) frame.stackBytes = true
  /-- the frame pointer and the return address are defined -/
  fp : (state.get .s0).isSome
  ra : (state.get .ra).isSome
  /-- the registers to save are callee-saved and defined -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ regConv.calleeSaved ∧ (state.get r).isSome

/-- What the saved area holds after the head of the prologue: the frame pointer and the return
address at entry in the frame record, and each saved register's value at entry in its word. -/
def SavedArea (frame : Frame) (entry next : MachState) : Prop :=
  target.spotValue next (.slot (frame.stackBytes - 16)) = entry.get .s0 ∧
    target.spotValue next (.slot (frame.stackBytes - 8)) = entry.get .ra ∧
    ∀ j (h : j < frame.savedRegs.length),
      target.spotValue next (.slot (frame.bodyBytes + 8 * j)) = entry.get frame.savedRegs[j]

/-- **The head of the prologue runs**: it pushes the frame record, moves `sp` down to the body's
and saves the registers, writing only `sp`, `s0`, `t4` and words of the saved area, which then
holds what `SavedArea` says. -/
theorem enter_spec {frame : Frame} {state : MachState} {top : Nat}
    (start : FrameStart frame state top) :
    ∃ next, target.RunsIn (top - frame.stackBytes) top (enter frame) state next ∧
      (∃ regs words, target.Writes regs words state next ∧
        (∀ r, r ≠ .sp → r ≠ .s0 → r ≠ .t4 → next.get r = state.get r) ∧
        ∀ w ∈ words, top - frame.stackBytes + frame.bodyBytes ≤ w ∧ w + 8 ≤ top) ∧
      next.get .sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
      next.get .s0 = some (BitVec.ofNat 64 top) ∧ SavedArea frame state next := by
  have size : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := by
    simp only [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
  have := start.fits; have := start.noWrap
  have aligned := Backend.Frame.stackBytes_aligned frame
  have := start.aligned
  obtain ⟨fpValue, fp⟩ := Option.isSome_iff_exists.mp start.fp
  obtain ⟨raValue, ra⟩ := Option.isSome_iff_exists.mp start.ra
  have writable : ∀ a, top - 16 ≤ a → a + 8 ≤ top → state.mem.writable a 8 = true := fun a lo hi =>
    SelTarget.writable_sub start.writable (by omega) (by omega)
  -- push the frame record: `sp` down 16, store `s0` and `ra`, point `s0` at the caller's `sp`
  have down : BitVec.ofNat 64 top + BitVec.ofInt 64 (-16) = BitVec.ofNat 64 (top - 16) :=
    ofNat_add_ofInt_neg (n := 16) (by omega)
  have push := runsIn_setSp (low := top - frame.stackBytes) (high := top) (after := top - 16)
    (instr := .imm .addi .sp .sp (-16)) rfl (by
      simp only [execBasic, start.sp, ImmOp.eval, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, MachState.setReg_mem, MachState.setReg_world, MachState.setReg_exitStatus,
        MachState.setReg_withPc, down])
    start.sp (by omega)
  let pushed := state.setReg .sp (BitVec.ofNat 64 (top - 16))
  have spPushed : pushed.get .sp = some (BitVec.ofNat 64 (top - 16)) := by simp [pushed]
  have addr0 : (BitVec.ofNat 64 (top - 16) + BitVec.ofInt 64 0).toNat = top - 16 := by simp; omega
  have addr8 : (BitVec.ofNat 64 (top - 16) + BitVec.ofInt 64 8).toNat = top - 8 := by simp; omega
  let fpStored : MachState := { pushed with mem := pushed.mem.writeNat (top - 16) 8 fpValue.toNat }
  let raStored : MachState := { fpStored with mem := fpStored.mem.writeNat (top - 8) 8 raValue.toNat }
  have storeFp : Runs [.store .w8 .s0 .sp 0] [] [top - 16] pushed fpStored := by
    have := Runs.store (width := .w8) (offset := 0) (src := .s0) (base := .sp) (state := pushed)
      (value := fpValue) (by simpa [pushed] using fp) spPushed (by rw [addr0]; exact writable _ (by omega) (by omega))
    rwa [addr0] at this
  have storeRa : Runs [.store .w8 .ra .sp 8] [] [top - 8] fpStored raStored := by
    have := Runs.store (width := .w8) (offset := 8) (src := .ra) (base := .sp) (state := fpStored)
      (value := raValue) (show pushed.get .ra = some raValue by simpa [pushed] using ra) spPushed
      (by rw [addr8]; exact writable _ (by omega) (by omega))
    rwa [addr8] at this
  have setFp := Runs.imm (op := .addi) (dst := .s0) (imm := 16) (src := .sp) (state := raStored)
    spPushed (by decide)
  have up : ImmOp.addi.eval (BitVec.ofNat 64 (top - 16)) 16 = BitVec.ofNat 64 top := by
    simp only [ImmOp.eval]; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [up] at setFp
  have pushRest := (storeFp.append storeRa).append setFp
  -- move `sp` down to the body's, then save the registers
  obtain ⟨moved, moveRun, moveWrites, spMoved⟩ := moveSp_runs (down := true)
    (low := top - frame.stackBytes) (bytes := frame.bodyBytes + 8 * frame.savedRegs.length)
    (before := top - 16) (after := top - frame.stackBytes) (by omega) (by simp; omega)
    (state := raStored.setReg .s0 (BitVec.ofNat 64 top))
    (by have spRa : raStored.get .sp = some (BitVec.ofNat 64 (top - 16)) := spPushed; simpa using spRa)
  have toMoved := ((Runs.writes_setReg state .sp _).trans pushRest.writes).trans moveWrites
  have keptMoved : ∀ r ∈ regConv.calleeSaved, moved.get r = state.get r := fun r h =>
    toMoved.regs r fun hm => by
      have ne : r ≠ .sp ∧ r ≠ .s0 ∧ r ≠ .t4 := by
        simp only [regConv, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rcases List.mem_append.mp hm with h | h
      · rcases List.mem_append.mp h with h | h
        · exact ne.1 (List.mem_singleton.mp h)
        · rcases List.mem_append.mp h with h | h
          · exact absurd h List.not_mem_nil
          · exact ne.2.1 (List.mem_singleton.mp h)
      · rcases List.mem_cons.mp h with h | h
        · exact ne.2.2 h
        · exact ne.1 (List.mem_singleton.mp h)
  have low : (BitVec.ofNat 64 (top - frame.stackBytes)).toNat = top - frame.stackBytes := by
    simp; omega
  have body : target.InBody (BitVec.ofNat 64 (top - frame.stackBytes)) frame.stackBytes moved :=
    ⟨spMoved, by rw [low]; omega,
      by rw [low]; exact (SelTarget.access_of_regions toMoved.regions _ _).2.trans start.writable,
      by rw [low]; omega, fun _ => rfl⟩
  obtain ⟨next, saves, values⟩ := saves_runs frame.savedRegs 0 moved body (fun r h => by
    rw [keptMoved r (start.saved r h).1]; exact start.saved r h) (by omega)
  -- the whole run, what it writes, and what the saved area holds
  have spNext : next.get .sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) :=
    saves.straight.sp.trans spMoved
  have code : enter frame = [.imm .addi .sp .sp (-16)] ++ (([.store .w8 .s0 .sp 0] ++
      [.store .w8 .ra .sp 8]) ++ [.imm .addi .s0 .sp 16]) ++ (moveSp true (frame.bodyBytes +
      8 * frame.savedRegs.length) ++ (frame.savedRegs.zipIdx 0).flatMap fun (r, i) =>
        storeSlot r (frame.bodyBytes + 8 * i)) := by simp [enter, pushRecord]
  have writes := toMoved.trans saves.writes
  have slot : ∀ o, o ≤ frame.stackBytes → target.spotValue next (.slot o) =
      loadWord 64 next.mem 8 (top - frame.stackBytes + o) := fun o le => by
    rw [spotValue_slot, spNext, Option.bind_some, SelTarget.wordAt_addr _ (by rw [low]; omega), low]
  have fromFp := ((storeRa.writes.trans setFp.writes).trans moveWrites).trans saves.writes
  have fromRa := (setFp.writes.trans moveWrites).trans saves.writes
  have kept : ∀ r, r ≠ .sp → r ≠ .s0 → r ≠ .t4 → next.get r = state.get r :=
    fun r h1 h2 h3 => writes.regs r fun hm => by
      have hm : r ∈ ([Reg.sp] ++ (([] : List Reg) ++ [] ++ [Reg.s0]) ++ [Reg.t4, Reg.sp] ++
        [Reg.t4] : List Reg) := hm
      simp [h1, h2, h3] at hm
  refine ⟨next, ?_, ⟨_, _, writes, kept, fun w hw => by
    simp [low] at hw; rcases hw with rfl | rfl | ⟨j, hj, rfl⟩ <;> omega⟩,
    spNext, ?_, ?_, ?_, fun j h => ?_⟩
  · rw [code]
    exact (push.append (pushRest.straight.runsIn (spIn_of spPushed (by omega) (by omega)))).append
      ((moveRun.widen (by omega) (by omega)).append
        (saves.straight.runsIn (spIn_of spMoved (by omega) (by omega))))
  · rw [saves.get (r := .s0) (by simp)]
    refine (moveWrites.regs .s0 fun hm => ?_).trans (by simp)
    have hm : Reg.s0 ∈ ([Reg.t4, Reg.sp] : List Reg) := hm
    simp at hm
  · rw [slot _ (by omega), loadWord_kept fromFp (fun w hw => by simp [low] at hw; omega)]
    rw [show top - frame.stackBytes + (frame.stackBytes - 16) = top - 16 by omega]
    rw [loadWord_writeNat fpValue (by simpa [pushed] using writable _ (by omega) (by omega)), fp]
  · rw [slot _ (by omega), loadWord_kept fromRa (fun w hw => by simp [low] at hw; omega)]
    rw [show top - frame.stackBytes + (frame.stackBytes - 8) = top - 8 by omega]
    exact (loadWord_writeNat raValue (by simpa [fpStored, pushed] using
      ((SelTarget.access_of_regions (mem := state.mem)
        (mem' := state.mem.writeNat (top - 16) 8 fpValue.toNat) rfl _ _).2.trans
          (writable _ (by omega) (by omega))))).trans ra.symm
  · have := values j h
    rw [Nat.zero_add] at this
    rw [this, keptMoved _ (start.saved _ (List.getElem_mem h)).1]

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
      target.world next = target.world state ∧ target.exitStatus next = target.exitStatus state := by
  intro frame (state : MachState) top retAddr sp retAt noWrap fits aligned writable _ kept saved
  have sp : state.get .sp = some (BitVec.ofNat 64 top) := sp
  obtain ⟨next, run, ⟨regs, words, writes, keptNext, bounds⟩, spNext, fpNext, -⟩ := enter_spec
    { sp := sp, noWrap, fits, aligned, writable, fp := kept .s0 (List.mem_cons_self ..)
      ra := by rw [retAt.1]; rfl
      saved := fun r h => ⟨saved r h, kept r (List.mem_cons_of_mem _ (saved r h))⟩ }
  refine ⟨next, run, spNext, by simp [fpNext], fun (r : Reg) h1 h2 h3 => keptNext r h1 h2 fun e =>
    h3 (e ▸ show Reg.t4 ∈ [Reg.t5, .t6, .t4] by decide), writes.defRegs,
    fun a h => writes.bytes a fun w hw => ?_, writes.regions, fun _ => rfl, writes.world,
    writes.exitStatus⟩
  have := bounds w hw
  have := Backend.SelTarget.dataOffset_le frame
  simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  omega

/-- Runs of the same code from the same state end in the same state. -/
theorem RunsIn.det {low high low' high' : Nat} {code : List target.Instr}
    {state one two : target.State}
    (first : target.RunsIn low high code state one) (second : target.RunsIn low' high' code state two) :
    one = two := by
  induction first generalizing two with
  | nil => cases second; rfl
  | cons _ _ _ _ _ _ _ exec _ ih =>
    cases second with
    | cons _ _ _ _ _ _ _ exec' rest => rw [exec] at exec'; cases exec'; exact ih rest

end Millipede.RV64

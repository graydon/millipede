module

public import Millipede.Target.A64.SelPatternsOps

/-!
# The AArch64 prologue, epilogue and system-call setup

`enter_runs` and `leave_runs` prove the head of the prologue and the epilogue before its return via
`Backend.SelTarget.FrameCode.Facts`. `setup_runs` proves the setup of a system call via
`Backend.genericSyscallSetup_ok` and `Backend.SelTarget.SetupFacts.runs`, and `pieces_noLabels`
shows that no piece other than a binary operation defines a label.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)

/-! ## Moving `sp` -/

/-- A subtraction that does not wrap. -/
public theorem ofNat_sub_ofNat {v k : Nat} (le : k ≤ v) (_ : v < 2 ^ 64) :
    BitVec.ofNat 64 v - BitVec.ofNat 64 k = BitVec.ofNat 64 (v - k) :=
  BitVec.eq_of_toNat_eq
    (by
      simp [BitVec.toNat_sub]
      omega)

/-- Steps that move `sp` down or up keep it between its two ends. -/
private theorem RunsIn.spSteps (down : Bool) (low high : Nat) (bound : high < 2 ^ 64) :
    ∀ (steps : List Nat) (state : MachState) (v : Nat),
      state.regs .sp = some (BitVec.ofNat 64 v) →
        (if down then low + steps.sum ≤ v ∧ v ≤ high else low ≤ v ∧ v + steps.sum ≤ high) →
        target.RunsIn low high
          (steps.map fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) state
          (state.setReg .sp (BitVec.ofNat 64 (if down then v - steps.sum else v + steps.sum)))
  | [], state, v, spAt, hwithin => by
    have hbounds : low ≤ v ∧ v ≤ high := by cases down <;> simp at hwithin <;> omega
    simpa [MachState.setReg_self spAt] using
      SelTarget.RunsIn.nil (t := target) state
        ⟨_, spAt, by
          simp
          omega, by
          simp
          omega⟩
  | k :: rest, state, v, spAt, hwithin => by
    have hbounds : low ≤ v ∧ v ≤ high := by cases down <;> simp at hwithin <;> omega
    let moved := if down then v - k else v + k
    have next :=
      RunsIn.spSteps down low high bound rest (state.setReg .sp (BitVec.ofNat 64 moved)) moved
        (by simp) (by cases down <;> simp [moved] at hwithin ⊢ <;> omega)
    rw [MachState.setReg_setReg,
      show
        (if down then moved - rest.sum else moved + rest.sum) =
          (if down then v - (k :: rest).sum else v + (k :: rest).sum)
        by cases down <;> simp [moved] <;> omega] at next
    refine
      SelTarget.RunsIn.cons (t := target) (if down then .subImm .sp .sp k else .addImm .sp .sp k) _
        state (state.setReg .sp (BitVec.ofNat 64 moved)) _
        ⟨_, spAt, by
          simp
          omega, by
          simp
          omega⟩
        (by cases down <;> rfl) ?_ next
    cases down <;> simp at hwithin
    · simp [execBasic, spAt, moved, BitVec.ofNat_add]
      rfl
    · simp [execBasic, spAt, moved, ofNat_sub_ofNat (show k ≤ v by omega) (by omega)]
      rfl

/-- The steps `moveSp` moves `sp` by: steps of 4080 bytes and the rest. -/
public def spStepsOf (bytes : Nat) : List Nat :=
  List.replicate (bytes / 4080) 4080 ++ if bytes % 4080 = 0 then [] else [bytes % 4080]

/-- `moveSp` moves `sp` by its steps, which add up to `bytes`. -/
public theorem moveSp_eq (down : Bool) (bytes : Nat) :
    moveSp down bytes =
        (spStepsOf bytes).map (fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) ∧
      (spStepsOf bytes).sum = bytes :=
  ⟨by
    cases down <;> by_cases h : bytes % 4080 = 0 <;>
      simp [moveSp, spStepsOf, List.map_replicate, h],
    by
    simp only [spStepsOf]
    split <;> simp <;> omega⟩

/-! ## The prologue and the epilogue -/

/-- AArch64's frame code: the record of `x29` and `x30`, `x29` pointed at it, `sp` moved by
`moveSp`, and the registers saved and restored by `str` and `ldr` through `sp`. This is data. -/
private def frameCode : target.FrameCode where
  ra := .x30
  scratch := []
  setFp := [.addImm .x29 .sp 0]
  moveSp := moveSp
  store r offset := [.str .w8 r .sp offset]
  load r offset := [.ldr .w8 r .sp offset]

/-- AArch64's frame code runs as the shared proofs of the prologue and the epilogue need. -/
private theorem frameFacts : frameCode.Facts where
  enter _ _ := rfl
  leave _ _ := rfl
  retBytes := rfl
  retAt _ _ h := h
  retAt_of state next addr _ h := h
  wordBytes_le := by decide
  scratch := by simp [frameCode]
  raReserved := by decide
  kept := by decide
  callee := by decide
  setFp state sp held :=
    ⟨_,
      Runs.setReg (u := ⟨.addImm .x29 .sp 0, .x29, sp + BitVec.ofNat 64 0⟩) (state := state)
        ⟨rfl, by
          simp [execBasic, show state.regs .sp = some sp from held]
          rfl, show Reg.x29 ≠ .sp by decide⟩,
      by simp⟩
  moveSp down low bytes state noWrap held := by
    obtain ⟨code, sum⟩ := moveSp_eq down bytes
    have run :=
      RunsIn.spSteps down low (low + bytes) noWrap (spStepsOf bytes) state _ held
        (by cases down <;> simp [sum])
    rw [← code, sum] at run
    refine
      ⟨state.setReg .sp (BitVec.ofNat 64 (if down then low else low + bytes)), by
        cases down <;> simpa [frameCode] using run,
        (writes_setReg state .sp _).mono (by simp [frameCode]) (by simp), by simp⟩
  store base size state reg offset value body fits held _ := ⟨_, Runs.strSlot body held fits⟩
  load base size state reg offset value body held callee :=
    ⟨_,
      Runs.ldrSlot body
        (by
          rintro rfl
          revert callee
          decide)
        held,
      by simp⟩

/-- The head of the prologue moves `sp` to the body's, writes only the saved area at the top of
the frame, and changes no register except `sp`, `x29`, and scratch registers. -/
public theorem enter_runs : target.EnterRuns :=
  frameFacts.enter_runs

/-- The epilogue before its return restores `x29` and the saved registers to their entry values,
moves `sp` back to the caller's, and writes no memory. -/
public theorem leave_runs : target.LeaveRuns :=
  frameFacts.leave_runs

/-! ## The setup of a system call -/

/-- `A64.syscallSetupWith` agrees with the shared `genericSyscallSetup`. -/
private theorem syscallSetup_eq (ctx : SelCtx) (args : List Src) :
    target.kit.syscallSetup ctx args =
      genericSyscallSetup (t := target) syscallArgRegs (movImm .x8) ctx args := by
  unfold target kit syscallSetupWith genericSyscallSetup
  rcases args with _ | ⟨(_ | _) | _, _⟩ <;> rfl

/-- The setup of a system call puts its number and arguments where `svc` reads them, changing
only registers of the save order and scratch registers. -/
public theorem setup_runs : target.SetupRunsFor target.trapReady :=
  SelTarget.SetupFacts.runs (t := target) (argRegs := syscallArgRegs) (numReg := .x8) (numCode :=
    movImm .x8)
    { moveLaws := ⟨moveTo_runs, by decide, by decide, by decide, by decide⟩
      accepts := fun ctx args code selected => by
        rw [syscallSetup_eq] at selected
        obtain ⟨p, out⟩ := genericSyscallSetup_ok selected
        exact
          ⟨p.number, p.rest, p.native, p.argCode, out.argsEq, out.nativeEq, out.arityEq, out.moveOk,
            out.codeEq⟩
      regsOk := by decide
      nodup := by decide
      numSaved := by decide
      alloc := by decide
      number := fun n st => ⟨_, Runs.movImm (by decide) st n, by simp⟩ }

/-! ## Labels -/

/-- A move has no label instruction. -/
@[simp]
private theorem label_not_mem_moveTo (dst : Spot) (src : Src) (l : Nat) :
    Instr.label l ∉ moveTo dst src := fun h => moveTo_plain dst src _ h l rfl

/-- Code without a label instruction defines no label. -/
public theorem noLabels_of {code : List Instr} (none : ∀ l, Instr.label l ∉ code) :
    target.NoLabels code := fun instr mem l e =>
  none l
    (by
      rw [target_ctl_label] at e
      rw [← e]
      exact mem)

/-- The pieces other than binary operations and labels define no label. -/
public theorem pieces_noLabels (ctx : SelCtx) :
    (∀ dst total code, target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
      (∀ dst width addr offset code,
        target.kit.load ctx dst width addr offset = .ok code → target.NoLabels code) ∧
      (∀ width addr offset src code,
        target.kit.store ctx width addr offset src = .ok code → target.NoLabels code) ∧
      (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
      target.NoLabels target.kit.trapPost ∧
      (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
      (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  have notMoveSp (down : Bool) (bytes l : Nat) : Instr.label l ∉ A64.moveSp down bytes := by
    rw [(moveSp_eq down bytes).1]
    cases down <;> simp
  refine
    ⟨fun dst total code s =>
      noLabels_of fun l => by
        cases s
        simp only [selectFrameAddr]
        split <;> simp,
      fun dst width addr offset code s =>
      noLabels_of fun l => by
        cases s
        simp [selectLoad],
      fun width addr offset src code s =>
      noLabels_of fun l => by
        cases s
        simp [selectStore],
      fun src l => noLabels_of fun l' => by simp [kit], fun cmp lhs rhs l =>
      noLabels_of fun l' => by simp [kit], fun args code s =>
      genericSyscallSetup_noLabels moveTo_noLabels
        (fun n => noLabels_of (label_not_mem_movImm .x8 n)) (by rwa [← syscallSetup_eq]),
      noLabels_of fun l => by simp [kit], fun frame =>
      noLabels_of fun l => by simp [kit, A64.enter, pushRecord, notMoveSp], fun frame =>
      noLabels_of fun l => by simp [kit, A64.leave, notMoveSp]⟩

end Millipede.A64

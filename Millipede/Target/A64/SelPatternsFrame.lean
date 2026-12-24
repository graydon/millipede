module

public import Millipede.Target.A64.SelPatternsOps

/-!
# The AArch64 prologue, epilogue and system-call setup

`enter_runs` and `leave_runs` prove the head of the prologue and the epilogue but its return,
`setup_runs` the setup of a system call, and `pieces_noLabels` that no piece but a binary
operation defines a label.

The prologue and the epilogue are the shared `Backend.SelTarget.FrameCode.Facts.enter_runs` and
`leave_runs` for `frameCode`: the record of `x29` and `x30` pushed and popped, `sp` moved in steps
of at most 4080 bytes, `RunsIn.spSteps`, and the registers saved and restored by `str` and `ldr`
through `sp`. The setup of a system call is the shared `Backend.SelTarget.SetupFacts.runs`: a
parallel move to `x0` to `x5`, then the number into `x8`.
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
      simp [BitVec.toNat_sub]; omega)

/-- Steps that move `sp` down, or up, keep it between its two ends. -/
private theorem RunsIn.spSteps (down : Bool) {low high : Nat} (bound : high < 2 ^ 64) (steps : List Nat) :
    ∀ (state : MachState) (v : Nat),
      state.regs .sp = some (BitVec.ofNat 64 v) →
        (if down then low + steps.sum ≤ v ∧ v ≤ high else low ≤ v ∧ v + steps.sum ≤ high) →
        target.RunsIn low high
          (steps.map fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) state
          (state.setReg .sp (BitVec.ofNat 64 (if down then v - steps.sum else v + steps.sum))) := by
  intro state v held within
  induction steps generalizing state v with
  | nil =>
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    simpa [MachState.setReg_self held] using
      SelTarget.RunsIn.nil (t := target) state
        ⟨_, held, by
          simp; omega, by
          simp; omega⟩
  | cons k rest
    ih =>
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    let moved := if down then v - k else v + k
    have next :=
      ih (state.setReg .sp (BitVec.ofNat 64 moved)) moved (by simp)
        (by cases down <;> simp [moved] at within ⊢ <;> omega)
    rw [MachState.setReg_setReg,
      show
        (if down then moved - rest.sum else moved + rest.sum) =
          (if down then v - (k :: rest).sum else v + (k :: rest).sum)
        by cases down <;> simp [moved] <;> omega] at next
    refine
      .cons _ _ _ _ _
        ⟨_, held, by
          simp; omega, by
          simp; omega⟩
        (by cases down <;> rfl) ?_ next
    cases down <;> simp at within <;>
      first
      | (simp [execBasic, held, moved, BitVec.ofNat_add]; rfl)
      | (simp [execBasic, held, moved, ofNat_sub_ofNat (show k ≤ v by omega) (by omega)]; rfl)

/-- The steps `moveSp` moves `sp` by: steps of 4080 bytes and the rest. -/
public def spStepsOf (bytes : Nat) : List Nat :=
  List.replicate (bytes / 4080) 4080 ++ if bytes % 4080 = 0 then [] else [bytes % 4080]

/-- `moveSp` moves `sp` by its steps, which add up to the bytes. -/
public theorem moveSp_eq (down : Bool) (bytes : Nat) :
    moveSp down bytes =
        (spStepsOf bytes).map (fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) ∧
      (spStepsOf bytes).sum = bytes :=
  ⟨by
    cases down <;> by_cases h : bytes % 4080 = 0 <;>
      simp [moveSp, spStepsOf, List.map_replicate, h],
    by
    simp only [spStepsOf]; split <;> simp <;> omega⟩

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

/-- **AArch64's frame code runs as the shared proofs of the prologue and the epilogue need.** -/
private theorem frameFacts : frameCode.Facts where
  enter _ _ := rfl; leave _ _ := rfl; retBytes := rfl; retAt _ _ h := h; retAt_of _ _ _ _ h := h
  wordBytes_le := by decide
  scratch := (by simp [frameCode]); raReserved := (by decide); kept := (by decide);
  callee := (by decide)
  setFp state sp held :=
    ⟨_,
      Runs.setReg (value := sp + BitVec.ofNat 64 0) rfl
        (by
          simp [execBasic, show state.regs .sp = some sp from held]; rfl)
        (by decide),
      by simp⟩
  moveSp down low bytes state noWrap held := by
    obtain ⟨code, sum⟩ := moveSp_eq down bytes
    have run :=
      RunsIn.spSteps down (low := low) (high := low + bytes) noWrap (spStepsOf bytes) state _ held
        (by cases down <;> simp [sum])
    rw [← code, sum] at run
    refine
      ⟨state.setReg .sp (BitVec.ofNat 64 (if down then low else low + bytes)), by
        cases down <;> simpa [frameCode] using run,
        (writes_setReg state .sp _).mono (by simp [frameCode]) (by simp), by simp⟩
  store _ _ _ _ _ _ body fits held _ := ⟨_, Runs.strSlot body held fits⟩
  load _ _ _ _ _ _ body held callee :=
    ⟨_,
      Runs.ldrSlot body
        (by
          rintro rfl; revert callee; decide)
        held,
      by simp⟩

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top
of the frame, and changes no register but `sp`, `x29` and scratch registers. -/
public theorem enter_runs :
    ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec 64),
      frame.wordBytes = target.wordBytes →
        target.regs state target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) →
        target.retAt state retAddr →
        top < 2 ^ 64 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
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

/-- **The epilogue but its return gives `x29` and the saved registers their values at entry
back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds what
the head of the prologue left there. -/
public theorem leave_runs :
    ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec 64),
      frame.wordBytes = target.wordBytes →
        target.regs entry target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) →
        top < 2 ^ 64 →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, target.undef entry a = false) →
        (∀ r ∈ target.keptRegs, (target.regs entry r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
        target.retAt entry retAddr →
        target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) entry headed →
        target.regs state target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) →
        (∀ a,
          inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                a =
              true →
            (target.mem state).bytes a = (target.mem headed).bytes a) →
        (target.mem state).regions = (target.mem entry).regions →
        (∀ a, target.undef state a = false) →
        ∃ next,
          target.RunsIn (top - frame.stackBytes) top (target.kit.leave frame) state next ∧
            target.regs next target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) ∧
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

/-! ## The setup of a system call -/

/-- What the setup of a system call accepts: a constant number the model supports with as many
arguments as the call passes, and moves of the arguments that the parallel move makes. -/
private theorem syscallSetupWith_ok (ctx : SelCtx) (args : List Src) (code : List Instr)
    (selected : syscallSetupWith ctx args = .ok code) :
    ∃ number rest native argCode,
      args = .imm number :: rest ∧
        genericNumber number = some native ∧
        linuxSyscallArity number = some rest.length ∧
        kit.parallelMove kit.temp (regMoves syscallArgRegs rest) = .ok argCode ∧
        code = argCode ++ movImm .x8 native := by
  rcases args with _ | ⟨(_ | _) | number, rest⟩ <;>
    simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
  (split at selected <;> try (cases selected; done)); rename_i native arity hnative harity
  (split at selected <;> try (cases selected; done)); rename_i same
  cases hmove : moves.parallelMove scratch0 (regMoves syscallArgRegs rest) <;>
    simp [hmove, pure, Except.pure] at selected
  exact ⟨number, rest, native, _, rfl, hnative, same ▸ harity, hmove, selected.symm⟩

/-- What a parallel move needs of AArch64. -/
private theorem moveLaws : target.MoveLaws :=
  ⟨fun b s st d src v body ok _ h => moveTo_runs b s st d src v body ok h, by decide, by decide, by
    decide, by decide⟩

/-- **The setup of a system call puts its number and arguments where `svc` reads them**,
changing only registers of the save order and scratch registers. -/
public theorem setup_runs :
    ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
      ctx.frame.wordBytes = target.wordBytes →
        target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
        (args.map ctx.src).mapM (target.srcValue state) = some vals →
        ∃ next,
          target.Straight code state next ∧
            target.trapReady next vals ∧
            ∃ regs,
              target.Writes regs [] state next ∧
                ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch :=
  SelTarget.SetupFacts.runs (t := target) (argRegs := syscallArgRegs) (numReg := .x8) (numCode :=
    movImm .x8)
    { moveLaws, accepts := syscallSetupWith_ok, regsOk := by decide, nodup := by decide,
      numSaved := by decide, alloc := by decide,
      number := fun n st => ⟨_, Runs.movImm (by decide) st n, by simp⟩ }

/-! ## Labels -/

/-- A move has no label instruction. -/
@[simp]
private theorem label_not_mem_moveTo (dst : Spot) (src : Src) (l : Nat) : Instr.label l ∉ moveTo dst src :=
  fun h => moveTo_plain dst src _ h l rfl

/-- Code without a label instruction defines no label. -/
public theorem noLabels_of {code : List Instr} (none : ∀ l, Instr.label l ∉ code) : target.NoLabels code :=
  fun instr mem l e =>
  none l
    (by
      rw [target_ctl_label] at e; exact e ▸ mem)

/-- **The pieces other than binary operations and labels define no label.** -/
public theorem pieces_noLabels :
    ∀ (ctx : SelCtx),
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
        (∀ frame, target.NoLabels (target.kit.leave frame)) :=
  fun _ => by
  have notMoveSp (down : Bool) (bytes l : Nat) : Instr.label l ∉ A64.moveSp down bytes := by
    rw [(moveSp_eq down bytes).1]; cases down <;> simp
  refine
    ⟨fun _ _ _ s =>
      noLabels_of fun _ => by
        cases s; simp only [selectFrameAddr]; split <;> simp,
      fun _ _ _ _ _ s =>
      noLabels_of fun _ => by
        cases s; simp [selectLoad],
      fun _ _ _ _ _ s =>
      noLabels_of fun _ => by
        cases s; simp [selectStore],
      fun _ _ => noLabels_of fun _ => by simp [kit], fun _ _ _ _ =>
      noLabels_of fun _ => by simp [kit], fun _ _ s =>
      noLabels_of fun _ => by
        obtain ⟨_, _, _, _, _, _, _, m, rfl⟩ := syscallSetupWith_ok _ _ _ s
        obtain ⟨_, -, rfl⟩ := SelTarget.parallelMove_seq (t := target) m; simp [MoveKit.movesCode],
      noLabels_of fun _ => by simp [kit], fun _ =>
      noLabels_of fun _ => by simp [kit, A64.enter, pushRecord, notMoveSp], fun _ =>
      noLabels_of fun _ => by simp [kit, A64.leave, notMoveSp]⟩

end Millipede.A64

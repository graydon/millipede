module

public import Millipede.Target.A64.SelPatternsOps
public import Millipede.Backend.SelReturn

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

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)

/-! ## Moving `sp` -/

/-- A subtraction that does not wrap. -/
theorem ofNat_sub_ofNat {v k : Nat} (le : k ≤ v) (_ : v < 2 ^ 64) :
    BitVec.ofNat 64 v - BitVec.ofNat 64 k = BitVec.ofNat 64 (v - k) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; omega)

/-- Steps that move `sp` down, or up, keep it between its two ends. -/
theorem RunsIn.spSteps (down : Bool) {low high : Nat} (bound : high < 2 ^ 64) (steps : List Nat) :
    ∀ (state : MachState) (v : Nat), state.regs .sp = some (BitVec.ofNat 64 v) →
    (if down then low + steps.sum ≤ v ∧ v ≤ high else low ≤ v ∧ v + steps.sum ≤ high) →
    target.RunsIn low high (steps.map fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k)
      state (state.setReg .sp (BitVec.ofNat 64 (if down then v - steps.sum else v + steps.sum))) := by
  induction steps with
  | nil =>
    intro state v held within
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    simpa [MachState.setReg_self held] using SelTarget.RunsIn.nil (t := target) (low := low)
      (high := high) state ⟨_, held, by simp; omega, by simp; omega⟩
  | cons k rest ih =>
    intro state v held within
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    -- one step, then the rest from where it leaves `sp`
    let moved := if down then v - k else v + k
    have next := ih (state.setReg .sp (BitVec.ofNat 64 moved)) moved (by simp)
      (by cases down <;> simp [moved] at within ⊢ <;> omega)
    have sum : (if down then moved - rest.sum else moved + rest.sum) =
        (if down then v - (k :: rest).sum else v + (k :: rest).sum) := by
      cases down <;> simp [moved] <;> omega
    rw [MachState.setReg_setReg, sum] at next
    refine .cons _ _ _ _ _ ⟨_, held, by simp; omega, by simp; omega⟩ (by cases down <;> rfl) ?_ next
    cases down <;> simp at within
    · simp [execBasic, held, moved, BitVec.ofNat_add]; rfl
    · simp [execBasic, held, moved, ofNat_sub_ofNat (show k ≤ v by omega) (show v < 2 ^ 64 by omega)]
      rfl

/-- The steps `moveSp` moves `sp` by: steps of 4080 bytes and the rest. -/
def spStepsOf (bytes : Nat) : List Nat :=
  List.replicate (bytes / 4080) 4080 ++ if bytes % 4080 = 0 then [] else [bytes % 4080]

/-- `moveSp` moves `sp` by its steps, which add up to the bytes. -/
theorem moveSp_eq (down : Bool) (bytes : Nat) :
    moveSp down bytes =
      (spStepsOf bytes).map (fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) ∧
    (spStepsOf bytes).sum = bytes := by
  constructor
  · cases down <;> by_cases h : bytes % 4080 = 0 <;> simp [moveSp, spStepsOf, List.map_replicate, h]
  · simp only [spStepsOf]; split <;> simp <;> omega

/-! ## The prologue and the epilogue -/

/-- AArch64's frame code: the record of `x29` and `x30`, `sp` moved by `moveSp`, and the registers
saved and restored by `str` and `ldr` through `sp`. This is data. -/
def frameCode : target.FrameCode where
  ra := .x30
  scratch := []
  push := pushRecord
  pop := [.ldr .w8 .x29 .sp 0, .ldr .w8 .x30 .sp 8, .addImm .sp .sp 16]
  moveSp := moveSp
  store r offset := [.str .w8 r .sp offset]
  load r offset := [.ldr .w8 r .sp offset]

/-- **AArch64's frame code runs as the shared proofs of the prologue and the epilogue need.** -/
theorem frameFacts : frameCode.Facts where
  enter _ := rfl
  leave _ := rfl
  retBytes := rfl
  retAt _ _ h := h
  retAt_of _ _ _ _ h := h
  scratch := by simp [frameCode]
  raReserved := by decide
  fpOk := by decide
  callee := by decide
  push frame top entry start := by
    have size : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
    have := frame.stackBytes_aligned
    obtain ⟨fits, noWrap⟩ := start.fits
    have := start.aligned
    obtain ⟨v29, h29⟩ : ∃ v, entry.regs .x29 = some v :=
      Option.isSome_iff_exists.mp (start.held .x29 (by simp))
    obtain ⟨v30, h30⟩ : ∃ v, entry.regs .x30 = some v :=
      Option.isSome_iff_exists.mp (start.held .x30 (by simp [frameCode]))
    have record : (BitVec.ofNat 64 (top - 16)).toNat = top - 16 := by simp; omega
    have writable := SelTarget.writable_sub (at_ := top - 16) (size := 16) start.writable (by omega)
      (by omega)
    -- `sp` down by 16, the two stores, and `x29` at the record
    have sub := RunsIn.spSteps true (low := top - frame.stackBytes) noWrap [16] entry top start.sp
      (by simp; omega)
    simp only [List.map_cons, List.map_nil, ite_true, List.sum_cons, List.sum_nil,
      Nat.add_zero] at sub
    let e1 := entry.setReg .sp (BitVec.ofNat 64 (top - 16))
    have body1 : InBody target (BitVec.ofNat 64 (top - 16)) 16 e1 :=
      ⟨by simp [e1], by rw [record]; omega, by rw [record]; exact writable, by omega, fun _ => rfl⟩
    have st29 := Runs.strSlot body1 (src := .x29) (value := v29) (by simp [e1, h29]) (offset := 0)
      (by omega)
    have st30 := Runs.strSlot (body1.of_writes st29.1.2 st29.1.1.sp) (src := .x30)
      (value := v30) (by simp [e1, MachState.stored, h30]) (offset := 8) (by omega)
    simp only [record, Nat.add_zero, show top - 16 + 8 = top - 8 by omega] at st29 st30
    let e3 := (e1.stored (top - 16) v29).stored (top - 8) v30
    have fp := Runs.setReg (instr := .addImm .x29 .sp 0) (state := e3)
      (value := BitVec.ofNat 64 (top - 16)) rfl (by simp [execBasic, e3, e1, MachState.stored]; rfl)
      (by decide)
    have rest := st29.1.append (st30.1.append fp)
    have restIn := rest.1.runsIn (low := top - frame.stackBytes) (high := top)
      ⟨BitVec.ofNat 64 (top - 16), by simp [e1], by rw [record]; omega, by rw [record]; omega⟩
    have stored : ∀ a, top - 16 ≤ a → a + 8 ≤ top → (e1.stored (top - 16) v29).mem.writable a 8 :=
      fun a lo hi => (SelTarget.access_of_regions (mem := entry.mem) rfl _ _).2.trans
        (SelTarget.writable_sub (at_ := a) (size := 8) start.writable (by omega) (by omega))
    refine ⟨_, sub.append restIn, ((writes_setReg entry .sp _).trans rest.2).mono (by simp)
      (by simp), by simp [e3, e1, MachState.stored], by simp, ?_, ?_⟩
    · show loadWord 64 e3.mem 8 (top - 16) = entry.regs .x29
      rw [h29, ← loadWord_writeNat (mem := e1.mem) (addr := top - 16) (SelTarget.writable_sub
        (at_ := top - 16) (size := 8) start.writable (by omega) (by omega)) v29]
      exact SelTarget.loadWord_kept (addr := top - 16) st30.1.2 (by simp; omega)
    · show loadWord 64 ((e1.stored (top - 16) v29).mem.writeNat (top - 8) 8 v30.toNat) 8 (top - 8) =
        entry.regs .x30
      rw [h30]
      exact loadWord_writeNat (stored _ (by omega) (by omega)) v30
  pop top state vfp vra body range fp ra := by
    have record : (BitVec.ofNat 64 (top - 16)).toNat = top - 16 := by simp; omega
    have ld29 := Runs.ldrSlot body (dst := .x29) (by decide) fp
    have ld30 := Runs.ldrSlot (body.of_writes ld29.2 ld29.1.sp) (dst := .x30) (by decide)
      (value := vra) (by rw [spotValue_slot] at ra ⊢; simpa using ra)
    have add := RunsIn.spSteps false (low := top - 16) (high := top) range.2 [16]
      ((state.setReg .x29 vfp).setReg .x30 vra) (top - 16) (by simpa using body.sp) (by simp; omega)
    simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, show top - 16 + 16 = top by omega] at add
    exact ⟨_, ((ld29.append ld30).1.runsIn ⟨_, body.sp, by omega, by omega⟩).append add,
      ((ld29.append ld30).2.trans (writes_setReg _ .sp _)).mono (by simp [frameCode]) (by simp),
      by simp, by simp, by simp [frameCode]⟩
  moveSp down low bytes state noWrap held := by
    obtain ⟨code, sum⟩ := moveSp_eq down bytes
    have run := RunsIn.spSteps down (low := low) (high := low + bytes) noWrap (spStepsOf bytes) state
      _ held (by cases down <;> simp [sum])
    rw [← code, sum] at run
    refine ⟨state.setReg .sp (BitVec.ofNat 64 (if down then low else low + bytes)), ?_,
      (writes_setReg state .sp _).mono (by simp [frameCode]) (by simp), by simp⟩
    cases down <;> simpa [frameCode] using run
  store _ _ _ _ _ _ body fits held _ := ⟨_, Runs.strSlot body held fits⟩
  load _ _ _ r _ _ body held callee :=
    ⟨_, Runs.ldrSlot body (by rintro rfl; revert callee; decide) held, by simp⟩

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top
of the frame, and changes no register but `sp`, `x29` and scratch registers. -/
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

/-- **The epilogue but its return gives `x29` and the saved registers their values at entry
back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds what
the head of the prologue left there. -/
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

/-! ## The setup of a system call -/

/-- What the setup of a system call accepts: a constant number the model supports with as many
arguments as the call passes, and moves of the arguments that the parallel move makes. -/
theorem syscallSetupWith_ok (ctx : SelCtx) (args : List Src) (code : List Instr)
    (selected : syscallSetupWith ctx args = .ok code) :
    ∃ number rest native argCode, args = .imm number :: rest ∧
      genericNumber number = some native ∧ linuxSyscallArity number = some rest.length ∧
      kit.parallelMove kit.temp (regMoves syscallArgRegs rest) = .ok argCode ∧
      code = argCode ++ movImm .x8 native := by
  rcases args with _ | ⟨(_ | _) | number, rest⟩ <;>
    simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
  split at selected <;> try (cases selected; done)
  rename_i native arity hnative harity
  split at selected <;> try (cases selected; done)
  rename_i same
  cases hmove : moves.parallelMove scratch0 (regMoves syscallArgRegs rest) <;>
    simp [hmove, pure, Except.pure] at selected
  exact ⟨number, rest, native, _, rfl, hnative, same ▸ harity, hmove, selected.symm⟩

/-- What a parallel move needs of AArch64. -/
theorem moveLaws : target.MoveLaws :=
  ⟨fun base size state dst src value body ok _ held => moveTo_runs base size state dst src value body ok held,
    by decide, by decide, by decide⟩

/-- **The setup of a system call puts its number and arguments where `svc` reads them**,
changing only registers of the save order and scratch registers. -/
theorem setup_runs : ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
    target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
    target.InBody base ctx.frame.stackBytes state → (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
    (args.map ctx.src).mapM (target.srcValue state) = some vals →
    ∃ next, target.Straight code state next ∧ target.trapReady next vals ∧
      ∃ regs, target.Writes regs [] state next ∧
        ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch :=
  SelTarget.SetupFacts.runs (t := target) (argRegs := syscallArgRegs) (numReg := Reg.x8)
    (numCode := movImm .x8)
    { moveLaws, accepts := syscallSetupWith_ok, regsOk := by decide, nodup := by decide,
      numSaved := by decide, alloc := by decide
      number := fun native state => ⟨_, Runs.movImm (by decide) state native, by simp⟩ }

/-! ## Labels -/

/-- A move has no label instruction. -/
theorem label_not_mem_moveTo (dst : Spot) (src : Src) (l : Nat) : Instr.label l ∉ moveTo dst src :=
  fun h => moveTo_plain dst src _ h l rfl

/-- Code without a label instruction defines no label. -/
theorem noLabels_of {code : List Instr} (none : ∀ l, Instr.label l ∉ code) : target.NoLabels code :=
  fun instr mem l e => none l (by rw [target_ctl_label] at e; exact e ▸ mem)

/-- **The pieces other than binary operations and labels define no label.** -/
theorem pieces_noLabels : ∀ (ctx : SelCtx), (∀ dst total code,
      target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
    (∀ dst width addr offset code, target.kit.load ctx dst width addr offset = .ok code →
      target.NoLabels code) ∧
    (∀ width addr offset src code, target.kit.store ctx width addr offset src = .ok code →
      target.NoLabels code) ∧
    (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
    (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
    (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
    target.NoLabels target.kit.trapPost ∧ (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
    (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  intro ctx
  have notToReg := label_not_mem_toReg
  have notMove := label_not_mem_moveTo
  have notAddress : ∀ width base offset l, Instr.label l ∉ (addressFor width base offset).code := by
    intro width base offset l; simp only [addressFor]; split <;> (try split) <;> simp [A64.movImm]
  have notCompare : ∀ lhs rhs l, Instr.label l ∉ A64.compare lhs rhs := by
    intro lhs rhs l; simp only [A64.compare]; split <;> (try split) <;> simp [A64.movImm, notToReg]
  have notMoveSp : ∀ down bytes l, Instr.label l ∉ A64.moveSp down bytes := by
    intro down bytes l; rw [(moveSp_eq down bytes).1]; cases down <;> simp
  refine ⟨fun dst total code sel => ?_, fun dst width addr offset code sel => ?_,
    fun width addr offset src code sel => ?_, fun src l => noLabels_of fun l' => ?_,
    fun cmp lhs rhs l => noLabels_of fun l' => ?_, fun args code sel => ?_,
    noLabels_of fun l => by simp [kit], fun frame => noLabels_of fun l => ?_,
    fun frame => noLabels_of fun l => ?_⟩
  · cases sel; exact noLabels_of fun l => by
      simp only [selectFrameAddr, finish]; split <;> simp [A64.movImm, notMove]
  · cases sel; exact noLabels_of fun l => by simp [selectLoad, finish, notToReg, notMove, notAddress]
  · cases sel; exact noLabels_of fun l => by simp [selectStore, notToReg, notAddress]
  · simp [kit, notToReg]
  · simp [kit, notToReg, notCompare]
  · obtain ⟨_, _, native, _, _, _, _, moved, rfl⟩ := syscallSetupWith_ok _ _ _ sel
    obtain ⟨seq, -, rfl⟩ := SelTarget.parallelMove_seq (t := target) moved
    exact noLabels_of fun l => by simp [MoveKit.movesCode, notMove, A64.movImm]
  · simp [kit, A64.enter, pushRecord, notMoveSp]
  · simp [kit, A64.leave, notMoveSp]

end Millipede.A64

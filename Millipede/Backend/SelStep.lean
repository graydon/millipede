module

public import Millipede.Backend.SelMoves

/-!
# The patterns that neither call nor return

`selectStep` proves that the pattern of a Lin instruction that neither calls nor returns runs in
`stepCode` from a state that agrees with Lin to the start of the pattern Lin goes to next, in a
state that agrees with Lin's state after its step. Each pattern runs as the target's `Patterns`
says, and two lemmas turn what it writes into agreement: `StepAt.reachesDef` for a pattern that
writes one destination, as `StepDone` allows, and `StepAt.reachesFlow` for one that writes only
scratch registers. `StepAt.cond` serves the conditional jumps.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## The frame -/

/-- The save slots lie below the spill slots, the spill slots apart and below the data block. -/
theorem frame_words {R : Type} (frame : Frame R) :
    (∀ i n, frame.saveOffset i + 8 ≤ frame.spillOffset n ∨ i ≥ frame.saveSlots) ∧
    (∀ n n', n ≠ n' → frame.spillOffset n + 8 ≤ frame.spillOffset n' ∨
      frame.spillOffset n' + 8 ≤ frame.spillOffset n) ∧
    (∀ i, i < frame.saveSlots → frame.saveOffset i + 8 ≤ frame.dataOffset) ∧
    frame.dataOffset ≤ frame.stackBytes := by
  have := dataOffset_le frame
  refine ⟨fun i n => ?_, fun n n' ne => ?_, fun i lt => ?_, by omega⟩ <;>
    simp only [Frame.saveOffset, Frame.spillOffset, Frame.dataOffset, roundUp16] <;> omega

/-- The frame of a function's selection context is its layout. -/
theorem ctxOf_frame {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).frame = t.frameOf fn := rfl

/-- A state that agrees with Lin is in the body of the frame. -/
theorem Agrees.inBody {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {mach : t.State} (agrees : t.Agrees ctx frameAt lin mach) :
    t.InBody frameAt.sp ctx.frame.stackBytes mach := by
  have := agrees.frameTop; have := agrees.aligned; have := ctx.frame.stackBytes_aligned
  exact ⟨agrees.sp, by omega, writable_sub agrees.stackWritable.2 agrees.stackWritable.1 (by omega),
    by have := agrees.noWrap; omega, agrees.defined⟩

/-- The stack pointer of a state that agrees with Lin is within the call's stack. -/
theorem Agrees.spIn {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {mach : t.State} (agrees : t.Agrees ctx frameAt lin mach) :
    t.SpIn frameAt.low frameAt.top mach :=
  ⟨frameAt.sp, agrees.sp, agrees.stackWritable.1, by have := agrees.frameTop; omega⟩

/-- A state that agrees with Lin agrees with it at any next address. -/
theorem Agrees.withPc {t : SelTarget} (laws : t.Laws) {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {mach : t.State} (agrees : t.Agrees ctx frameAt lin mach)
    (addr : BitVec 64) : t.Agrees ctx frameAt lin (t.withPc mach addr) := by
  have spot : ∀ s, t.spotValue (t.withPc mach addr) s = t.spotValue mach s := fun s => by
    cases s <;> simp [spotValue, wordAt, load8, anyUndef, laws.regs_withPc, laws.mem_withPc,
      laws.undef_withPc]
  exact { agrees with
    live := fun loc h => (spot _).trans (agrees.live loc h)
    sp := by rw [laws.regs_withPc]; exact agrees.sp
    mem := by rw [laws.mem_withPc]; exact agrees.mem
    callerKept := by rw [laws.mem_withPc]; exact agrees.callerKept
    savedKept := by rw [laws.mem_withPc]; exact agrees.savedKept
    stackWritable := by rw [laws.mem_withPc]; exact agrees.stackWritable
    regions := by rw [laws.mem_withPc]; exact agrees.regions
    world := by rw [laws.world_withPc]; exact agrees.world
    running := by rw [laws.exitStatus_withPc]; exact agrees.running
    defined := by rw [laws.undef_withPc]; exact agrees.defined
    keptDefined := by rw [laws.regs_withPc]; exact agrees.keptDefined
    unsavedKept := by rw [laws.regs_withPc]; exact agrees.unsavedKept }

/-- A location selection accepts: an allocatable register, which is neither scratch nor
reserved nor callee-saved and caller-saved at once, or a spill slot inside the frame. -/
theorem locOk_spot {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {loc : Loc t.Reg}
    (ok : t.kit.locOk fn loc = true) :
    t.DstOk (t.frameOf fn).stackBytes ((t.kit.ctxOf fn).spot loc) ∧
      (∀ r, loc = .reg r → r ∉ t.kit.conv.scratch ∧ r ∉ t.kit.conv.reserved) ∧
      (∀ n, loc = .stack n → n < (t.frameOf fn).spillSlots ∧
        (t.frameOf fn).spillOffset n + 8 ≤ (t.frameOf fn).dataOffset) := by
  have words := frame_words (t.frameOf fn)
  cases loc with
  | reg r =>
    simp only [SelKit.locOk, List.contains_iff_mem] at ok
    refine ⟨.inl ok, fun r' e => ?_, fun _ e => ?_⟩
    · cases e; exact ⟨(laws.allocatable_ok r ok).2, (laws.allocatable_ok r ok).1⟩
    · cases e
  | stack n =>
    simp only [SelKit.locOk, decide_eq_true_eq] at ok
    have below := (t.frameOf fn).spill_below_data n ok
    have := words.2.2.2
    refine ⟨show (t.frameOf fn).spillOffset n + 8 ≤ (t.frameOf fn).stackBytes by omega,
      fun _ e => ?_, fun n' e => ?_⟩
    · cases e
    · cases e; exact ⟨ok, below⟩

/-! ## What a pattern writes -/

/-- What a pattern of the instruction at `pc` that writes `dst` changes: registers as `RegOk`
allows, frame words as `WordOk` allows, and not the stack pointer. -/
def StepDone (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat) (base : BitVec 64) (dst : Spot t.Reg)
    (state next : t.State) : Prop :=
  ∃ regs words, t.Writes regs words state next ∧ t.regs next t.sp = t.regs state t.sp ∧
    (∀ r ∈ regs, t.RegOk ctx pc dst state next r) ∧ (∀ w ∈ words, t.WordOk ctx.frame base dst w)

theorem PatDone.stepDone {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat} {base : BitVec 64}
    {dst : Spot t.Reg} {state next : t.State} (done : t.PatDone ctx pc base dst state next) :
    t.StepDone ctx pc base dst state next :=
  let ⟨regs, words, writes, noSp, regOk, wordOk⟩ := done
  ⟨regs, words, writes, writes.regs _ noSp, regOk, wordOk⟩

/-- What a move to `dst` writes is what a pattern that writes `dst` may write. -/
theorem moveTo_stepDone {t : SelTarget} (laws : t.Laws) {ctx : SelCtx t.Reg} {pc : Nat}
    {base : BitVec 64} {dst : Spot t.Reg} {state next : t.State} {regs : List t.Reg}
    (writes : t.Writes regs (t.spotWords base dst) state next)
    (which : ∀ r ∈ regs, r ∈ t.spotRegs dst ∨ (r = t.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
      (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch))
    (sp : t.regs next t.sp = t.regs state t.sp) : t.StepDone ctx pc base dst state next :=
  ⟨regs, _, writes, sp, fun r hr => by
    rcases which r hr with h | ⟨rfl, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr (.inl laws.moveScratch_scratch)
    · exact .inr (.inl h), fun w hw => .inl hw⟩

/-- Selection's facts at an instruction of a function it accepts. -/
structure StepAt (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (mach : t.State) (instr : Lin.Instr (Loc t.Reg))
    (pat : List t.Instr) : Prop where
  /-- the function is selected -/
  sel : t.kit.select fn = .ok instrs
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach
  /-- Lin's next instruction -/
  get : fn.code[lin.pc]? = some instr
  /-- its pattern -/
  selected : t.kit.selectInstr (t.kit.ctxOf fn) lin.pc instr = .ok pat
  /-- the pattern sits at its start -/
  at_ : PieceAt instrs pat (t.patternStart fn lin.pc)
  /-- the next pattern starts after it -/
  next : t.patternStart fn (lin.pc + 1) = t.patternStart fn lin.pc + pat.length

/-- What each case of the step concludes: `stepCode` runs from the pattern of `lin`'s instruction,
in `mach`, to the pattern of `lin'`'s, in a state that agrees with `lin'`. -/
def Reaches (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) 64) (mach : t.State) : Prop :=
  ∃ mach', t.CodeStepsIn instrs frameAt.low frameAt.top (t.patternStart fn lin.pc) mach
    (t.patternStart fn lin'.pc) mach' ∧ t.Agrees (t.kit.ctxOf fn) frameAt lin' mach'

/-- Lin's state after an instruction that falls through and sets `dst` to `value`. -/
def setNext {R : Type} [DecidableEq R] (lin : Lin.State (Loc R) 64) (dst : Loc R)
    (value : BitVec 64) : Lin.State (Loc R) 64 :=
  { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value }

namespace StepAt

variable {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} {frameAt : t.FrameAt}
  {lin : Lin.State (Loc t.Reg) 64} {mach : t.State} {instr : Lin.Instr (Loc t.Reg)}
  {pat : List t.Instr}

/-- Every location the instruction reads or writes is one selection accepts. -/
theorem locOk (h : t.StepAt fn instrs frameAt lin mach instr pat) {loc : Loc t.Reg}
    (mem : loc ∈ usesOf instr ∨ loc ∈ defsOf instr) : t.kit.locOk fn loc = true :=
  (select_ok h.sel).locs _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instr, List.mem_of_getElem? h.get, List.mem_append.mpr mem⟩))

/-- An operand the instruction reads holds Lin's word in the machine. -/
theorem srcValue (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    (op : Lin.Operand (Loc t.Reg)) (mem : ∀ loc, op = .loc loc → loc ∈ usesOf instr) :
    t.srcValue mach ((t.kit.ctxOf fn).src op) = some (op.eval lin.vals) := by
  cases op with
  | loc loc => exact h.agrees.live loc ((liveAt laws (select_ok h.sel) h.get).reads loc (mem loc rfl))
  | imm value => rfl

/-- An operand the instruction reads is one selection accepts. -/
theorem operandOk (h : t.StepAt fn instrs frameAt lin mach instr pat) (op : Lin.Operand (Loc t.Reg))
    (mem : ∀ loc, op = .loc loc → loc ∈ usesOf instr) : t.OperandOk (t.frameOf fn) op := by
  cases op with
  | loc loc =>
    have ok := h.locOk (.inl (mem loc rfl))
    cases loc with
    | reg r => simpa [OperandOk, LocOk, SelKit.locOk] using ok
    | stack n => simpa [OperandOk, LocOk, SelKit.locOk, frameOf, Frame.layout] using ok
  | imm _ => trivial

/-- The destination of the instruction is a location selection accepts. -/
theorem dstOk (h : t.StepAt fn instrs frameAt lin mach instr pat) {dst : Loc t.Reg}
    (mem : dst ∈ defsOf instr) : t.LocOk (t.frameOf fn) dst := by
  have ok := h.locOk (.inr mem)
  cases dst with
  | reg r => simpa [LocOk, SelKit.locOk] using ok
  | stack n => simpa [LocOk, SelKit.locOk, frameOf, Frame.layout] using ok

/-- A spot of a live location that the code writes neither as a register nor in a word keeps its
word. -/
theorem spotKept (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {next : t.State} {regs : List t.Reg} {words : List Nat} (writes : t.Writes regs words mach next)
    (sp : t.regs next t.sp = t.regs mach t.sp) {loc : Loc t.Reg}
    (ok : t.kit.locOk fn loc = true) (notReg : ∀ r, loc = .reg r → t.regs next r = t.regs mach r)
    (apart : ∀ n, loc = .stack n → ∀ w ∈ words,
      frameAt.sp.toNat + (t.frameOf fn).spillOffset n + 8 ≤ w ∨
        w + 8 ≤ frameAt.sp.toNat + (t.frameOf fn).spillOffset n) :
    t.spotValue next ((t.kit.ctxOf fn).spot loc) = t.spotValue mach ((t.kit.ctxOf fn).spot loc) := by
  cases loc with
  | reg r => exact notReg r rfl
  | stack n =>
    have := ((locOk_spot laws ok).2.2 n rfl).2
    have := (frame_words (t.frameOf fn)).2.2.2
    have := h.agrees.frameTop; have := h.agrees.noWrap
    exact writes.slot_apart (sp.trans h.agrees.sp) h.agrees.sp h.agrees.defined
      (by simp only [ctxOf_frame] at *; omega) (apart n rfl)

/-- The stack pointer of a state is the body's, so within the call's stack. -/
theorem spIn (h : t.StepAt fn instrs frameAt lin mach instr pat) {state : t.State}
    (sp : t.regs state t.sp = t.regs mach t.sp) : t.SpIn frameAt.low frameAt.top state :=
  h.agrees.spIn.of_sp sp

/-- **A pattern that writes only scratch registers keeps agreement across a Lin step that writes
no location and goes to a successor.** -/
theorem reachesFlow (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {lin' : Lin.State (Loc t.Reg) 64} {next : t.State} (noDefs : defsOf instr = [])
    (succ : lin'.pc ∈ successors (t.kit.ctxOf fn).live.code lin.pc
      (instrIndex t.kit.locIndex instr))
    (same : lin'.vals = lin.vals ∧ lin'.mem = lin.mem ∧ lin'.world = lin.world)
    (run : t.CodeStepsIn instrs frameAt.low frameAt.top (t.patternStart fn lin.pc) mach
      (t.patternStart fn lin'.pc) next)
    (writes : ∃ regs, t.Writes regs [] mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch)
    (sp : t.regs next t.sp = t.regs mach t.sp) : t.Reaches fn instrs frameAt lin lin' mach := by
  obtain ⟨regs, writes, scratch⟩ := writes
  refine ⟨next, run, h.agrees.of_writes ⟨⟨regs, [], writes, fun r hr callee => absurd (scratch r hr)
    (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2, by simp⟩, sp⟩ ⟨same.2.1, same.2.2⟩
    fun loc live => ?_⟩
  -- a live location was live before, and the pattern wrote none
  have before := ((liveAt laws (select_ok h.sel) h.get).after _ succ loc live).resolve_left
    (by simp [noDefs])
  have ok := live_locOk laws (select_ok h.sel) before
  rw [same.1, h.spotKept laws writes sp ok (fun r e => writes.regs r fun hr =>
    ((locOk_spot laws ok).2.1 r e).1 (scratch r hr)) (by simp), h.agrees.live loc before]

/-- **A pattern that writes one destination simulates Lin's step.** When the pattern runs from
its start to the next pattern's, writing as `StepDone` allows and leaving `value` in the
destination's spot, Lin's step to the next instruction with `dst` set to `value` is simulated. -/
theorem reachesDef (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {dst : Loc t.Reg} {value : BitVec 64} {next : t.State} (defs : defsOf instr = [dst])
    (falls : successors (t.kit.ctxOf fn).live.code lin.pc (instrIndex t.kit.locIndex instr) =
      [lin.pc + 1])
    (run : t.CodeStepsIn instrs frameAt.low frameAt.top (t.patternStart fn lin.pc) mach
      (t.patternStart fn (lin.pc + 1)) next)
    (done : t.StepDone (t.kit.ctxOf fn) lin.pc frameAt.sp ((t.kit.ctxOf fn).spot dst) mach next)
    (holds : t.spotValue next ((t.kit.ctxOf fn).spot dst) = some value) :
    t.Reaches fn instrs frameAt lin (setNext lin dst value) mach := by
  obtain ⟨regs, words, writes, sp, regOk, wordOk⟩ := done
  have ok := select_ok h.sel
  have dstOk := h.locOk (loc := dst) (.inr (by simp [defs]))
  have fw := frame_words (t.frameOf fn)
  have frameTop := h.agrees.frameTop
  -- a callee-saved register written is the destination, which the prologue saves, or kept
  have callee : ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved →
      r ∈ (t.kit.ctxOf fn).frame.savedRegs ∨ t.regs next r = t.regs mach r := by
    intro r hr isCallee
    have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r isCallee)
    rcases regOk r hr with h' | h' | h' | h' | h'
    · left
      cases dst with
      | reg d =>
        simp only [SelCtx.spot, spotRegs, List.mem_singleton] at h'; subst h'
        simp only [SelKit.ctxOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
          List.mem_append, List.mem_flatMap]
        refine ⟨by rw [laws.frameConv_calleeSaved]; exact isCallee, .inr ⟨instr,
          List.mem_of_getElem? h.get, ?_⟩⟩
        cases instr <;> simp_all [defsOf, instrWrittenRegs, locRegs]
      | stack _ => simp [SelCtx.spot, spotRegs] at h'
    · exact absurd h' alloc.2
    · exact absurd h'.1 alloc.1
    · exact absurd isCallee h'.2
    · exact .inr h'
  -- the words written are the destination's spill slot and the save slots, below the data block
  have wordIn : ∀ w ∈ words, (∃ n, dst = .stack n ∧ w = frameAt.sp.toNat + (t.frameOf fn).spillOffset n) ∨
      ∃ i, i < (t.frameOf fn).saveSlots ∧ w = frameAt.sp.toNat + (t.frameOf fn).saveOffset i := by
    intro w hw
    rcases wordOk w hw with hw | hw
    · cases dst with
      | reg _ => simp [SelCtx.spot, spotWords] at hw
      | stack n => simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; exact .inl ⟨n, rfl, hw⟩
    · exact .inr hw
  refine ⟨next, run, h.agrees.of_writes ⟨⟨regs, words, writes, callee, fun w hw => ?_⟩, sp⟩
    ⟨rfl, rfl⟩ fun loc live => ?_⟩
  · rcases wordIn w hw with ⟨n, rfl, rfl⟩ | ⟨i, lt, rfl⟩
    · have := ((locOk_spot laws dstOk).2.2 n rfl).2
      exact ⟨by omega, by rw [ctxOf_frame]; omega⟩
    · have := fw.2.2.1 i lt
      exact ⟨by omega, by rw [ctxOf_frame]; omega⟩
  -- a live location is the destination, or was live before and is untouched
  by_cases isDst : loc = dst
  · subst isDst; simpa [setNext, Lin.setVal] using holds
  have before := ((liveAt laws ok h.get).after _ (by simp [falls, setNext]) loc live).resolve_left
    (by simp [defs, isDst])
  have locOk := live_locOk laws ok before
  simp only [setNext, Lin.setVal, isDst, ite_false]
  rw [← h.agrees.live loc before]
  refine h.spotKept laws writes sp locOk (fun r e => ?_) (fun n e w hw => ?_)
  · subst e
    by_cases hr : r ∉ regs
    · exact writes.regs r hr
    rw [Classical.not_not] at hr
    have notIn := (locOk_spot laws locOk).2.1 r rfl
    rcases regOk r hr with h' | h' | h' | h' | h'
    · cases dst with
      | reg d =>
        simp only [SelCtx.spot, spotRegs, List.mem_singleton] at h'; exact (isDst (by rw [h'])).elim
      | stack _ => simp [SelCtx.spot, spotRegs] at h'
    · exact (notIn.1 h').elim
    · exact (notIn.2 h'.1).elim
    · have := liveAfterAt_of_succ h.get (by simp [falls, setNext]) live
      rw [show t.kit.locIndex (.reg r) = t.kit.regNum r from rfl, h'.1] at this
      cases this
    · exact h'
  · subst e
    have spill := (locOk_spot laws locOk).2.2 n rfl
    rcases wordIn w hw with ⟨n', rfl, rfl⟩ | ⟨i, lt, rfl⟩
    · have := fw.2.1 n n' (fun e => isDst (by rw [e])); omega
    · have := (fw.1 i n).resolve_right (by omega); omega

end StepAt

end SelTarget

end Millipede.Backend

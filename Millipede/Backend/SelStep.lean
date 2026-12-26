module

public import Millipede.Backend.SelMoves

/-!
# The patterns that neither call nor return

`selectStep` proves that the pattern of a Lin instruction that neither calls nor returns runs in
`stepCode` from a state that agrees with Lin to the start of the pattern Lin goes to next, in a
state that agrees with Lin's state after its step. `StepAt.reachesDef` gives agreement after a
pattern that writes one destination, `StepAt.reachesFlow` after one that writes only scratch
registers, and `StepAt.cond` serves the conditional jumps.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## The frame -/

/-- A state that agrees with Lin is in the body of the frame. -/
public theorem Agrees.inBody {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees ctx frameAt lin mach) : t.InBody frameAt.sp ctx.frame.stackBytes mach := by
  have := agrees.frameTop; have := agrees.aligned; have := ctx.frame.stackBytes_aligned
  exact
    ⟨agrees.sp, by omega, writable_sub agrees.stackWritable.2 agrees.stackWritable.1 (by omega), by
      have := agrees.noWrap; omega, agrees.defined⟩

/-- The stack pointer of a state that agrees with Lin is within the call's stack. -/
public theorem Agrees.spIn {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees ctx frameAt lin mach) : t.SpIn frameAt.low frameAt.top mach :=
  ⟨frameAt.sp, agrees.sp, agrees.stackWritable.1, by
    have := agrees.frameTop; omega⟩

/-- A state that agrees with Lin agrees with it at any next address. -/
public theorem Agrees.withPc {t : SelTarget} (laws : t.Laws) {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees ctx frameAt lin mach) (addr : BitVec t.wordBits) :
    t.Agrees ctx frameAt lin (t.withPc mach addr) := by
  have spot : ∀ s, t.spotValue (t.withPc mach addr) s = t.spotValue mach s := fun s => by
    cases s <;>
      (simp only [spotValue, wordAt, load8, anyUndef, laws.regs_withPc, laws.mem_withPc,
         laws.undef_withPc];
       try rfl)
  exact
    { agrees with
      live := fun loc h => (spot (ctx.spot loc)).trans (agrees.live loc h)
      sp := (laws.regs_withPc mach addr).symm ▸ agrees.sp
      world := (laws.world_withPc mach addr).symm ▸ agrees.world
      running := (laws.exitStatus_withPc mach addr).symm ▸ agrees.running
      mem := (laws.mem_withPc mach addr).symm ▸ agrees.mem
      callerKept := (laws.mem_withPc mach addr).symm ▸ agrees.callerKept
      savedKept := (laws.mem_withPc mach addr).symm ▸ agrees.savedKept
      stackWritable := (laws.mem_withPc mach addr).symm ▸ agrees.stackWritable
      regions := (laws.mem_withPc mach addr).symm ▸ agrees.regions
      defined := fun a => laws.undef_withPc mach addr ▸ agrees.defined a
      keptDefined := fun r hr => laws.regs_withPc mach addr ▸ agrees.keptDefined r hr
      unsavedKept := fun r hr hn => laws.regs_withPc mach addr ▸ agrees.unsavedKept r hr hn }

/-- An allocatable register is neither the stack nor the frame pointer, nor scratch, nor reserved. -/
public theorem Laws.allocatable_ne {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (alloc : r ∈ t.kit.conv.allocatable) :
    r ≠ t.sp ∧ r ≠ t.fp ∧ r ∉ t.kit.conv.scratch ∧ r ∉ t.kit.conv.reserved :=
  have ok := laws.allocatable_ok r alloc
  ⟨fun e => ok.1 (e ▸ laws.sp_reserved), fun e => ok.1 (e ▸ laws.fp_reserved), ok.2, ok.1⟩

/-! ## What a pattern writes -/

/-- What a pattern of the instruction at `pc` that writes `dst` changes: registers as `RegOk`
allows, frame words as `WordOk` allows, and not the stack pointer. -/
private def StepDone (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat) (base : BitVec t.wordBits)
    (dst : Spot t.Reg) (state next : t.State) : Prop :=
  ∃ regs words,
    t.Writes regs words state next ∧
      t.regs next t.sp = t.regs state t.sp ∧
      (∀ r ∈ regs, t.RegOk ctx pc dst state next r) ∧ (∀ w ∈ words, t.WordOk ctx.frame base dst w)

/-- A pattern done as `PatDone` says is done as `StepDone` says. -/
private theorem PatDone.stepDone {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat} {base : BitVec t.wordBits}
    {dst : Spot t.Reg} {state next : t.State} (done : t.PatDone ctx pc base dst state next) :
    t.StepDone ctx pc base dst state next :=
  let ⟨regs, words, writes, noSp, regOk, wordOk⟩ := done
  ⟨regs, words, writes, writes.regs _ noSp, regOk, wordOk⟩

/-- Selection's facts at an instruction of a function it accepts. -/
public structure StepAt (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr)
    (frameAt : t.FrameAt) (lin : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State)
    (instr : Lin.Instr (Loc t.Reg)) (pat : List t.Instr) : Prop where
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
in `mach`, to the pattern of `lin'`'s, in at most as many steps as the longest pattern of any Lin
instruction of `fn`, in a state that agrees with `lin'`. -/
@[expose] public def Reaches (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) : Prop :=
  ∃ mach' steps,
    steps ≤ t.kit.maxInstrLen fn ∧
      t.CodeStepsIn instrs frameAt.low frameAt.top steps (t.patternStart fn lin.pc) mach
        (t.patternStart fn lin'.pc) mach' ∧
      t.Agrees (t.kit.ctxOf fn) frameAt lin' mach'

/-- Lin's state after an instruction that falls through and sets `dst` to `value`. -/
public def setNext {R : Type} {wordBits : Nat} [DecidableEq R] (lin : Lin.State (Loc R) wordBits)
    (dst : Loc R) (value : BitVec wordBits) : Lin.State (Loc R) wordBits :=
  { lin with
    pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value }

/-- The successors of an instruction that falls through are the next instruction. -/
public theorem StepAt.successors_next {R : Type} (index : Loc R → Nat) (code : List (Lin.Instr Nat))
    (pc : Nat) (instr : Lin.Instr (Loc R))
    (falls :
      match instr with
      | .jmp _ | .jnz _ _ | .jcmp _ _ _ _ | .ret _ => False
      | _ => True) :
    successors code pc (instrIndex index instr) = [pc + 1] := by
  cases instr <;>
    first
    | exact False.elim falls
    | simp [successors, instrIndex]

/-- A callee-saved register an instruction writes is one the prologue saves. -/
public theorem defs_saved {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (hget : fn.code[pc]? = some instr) {r : t.Reg}
    (mem : Loc.reg r ∈ defsOf instr) (callee : r ∈ t.kit.conv.calleeSaved) :
    r ∈ (t.frameOf fn).savedRegs := by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
    List.mem_append, List.mem_flatMap]
  refine
    ⟨by
      rw [laws.frameConv_calleeSaved]; exact callee, .inr ⟨instr, List.mem_of_getElem? hget, ?_⟩⟩
  cases instr <;> simp only [defsOf, List.mem_singleton, List.not_mem_nil] at mem <;>
    first
    | (subst mem; simp [instrWrittenRegs, locRegs])
    | (exact List.mem_flatMap.mpr ⟨_, mem, by simp [locRegs]⟩)

private theorem successors_of_defs {R : Type} (index : Loc R → Nat) (code : List (Lin.Instr Nat))
    (pc : Nat) {instr : Lin.Instr (Loc R)} {d : Loc R} (defs : defsOf instr = [d]) :
    successors code pc (instrIndex index instr) = [pc + 1] := by
  cases instr <;>
    first
    | exact StepAt.successors_next _ _ _ _ trivial
    | (simp [defsOf] at defs)

namespace StepAt

variable {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} {frameAt : t.FrameAt}
  {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State} {instr : Lin.Instr (Loc t.Reg)}
  {pat : List t.Instr}

/-- The pattern of `h`'s instruction is at most `t.kit.maxInstrLen fn` instructions long. -/
private theorem pat_le (h : t.StepAt fn instrs frameAt lin mach instr pat) :
    pat.length ≤ t.kit.maxInstrLen fn :=
  t.kit.maxInstrLen_ge fn h.get h.selected

/-- Every location the instruction reads or writes is one selection accepts. -/
public theorem locOk (h : t.StepAt fn instrs frameAt lin mach instr pat) {loc : Loc t.Reg}
    (mem : loc ∈ usesOf instr ∨ loc ∈ defsOf instr) : t.kit.locOk fn loc = true :=
  (select_ok h.sel).locs _
    (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? h.get, List.mem_append.mpr mem⟩))

/-- An operand the instruction reads holds Lin's word in the machine. -/
public theorem srcValue (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    (op : Lin.Operand (Loc t.Reg)) (mem : ∀ loc, op = .loc loc → loc ∈ usesOf instr) :
    t.srcValue mach ((t.kit.ctxOf fn).src op) = some (op.eval lin.vals) := by
  cases op with
  | loc loc =>
    exact h.agrees.live loc ((liveAt laws (select_ok h.sel) h.get).reads loc (mem loc rfl))
  | imm value => rfl

/-- A location the instruction reads or writes is one selection accepts. -/
public theorem dstOk (h : t.StepAt fn instrs frameAt lin mach instr pat) {dst : Loc t.Reg}
    (mem : dst ∈ usesOf instr ∨ dst ∈ defsOf instr) : t.LocOk (t.frameOf fn) dst := by
  have ok := h.locOk mem
  cases dst <;> simpa [LocOk, SelKit.locOk, frameOf, Frame.layout] using ok

/-- An operand the instruction reads is one selection accepts. -/
public theorem operandOk (h : t.StepAt fn instrs frameAt lin mach instr pat) (op : Lin.Operand (Loc t.Reg))
    (mem : ∀ loc, op = .loc loc → loc ∈ usesOf instr) : t.OperandOk (t.frameOf fn) op := by
  cases op with
  | loc loc => exact h.dstOk (.inl (mem loc rfl))
  | imm _ => trivial

/-- An operand whose locations the instruction reads is one selection accepts and holds Lin's
word. -/
public theorem operand (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    (op : Lin.Operand (Loc t.Reg)) (mem : operandLocs op ⊆ usesOf instr) :
    t.OperandOk (t.frameOf fn) op ∧
      t.srcValue mach ((t.kit.ctxOf fn).src op) = some (op.eval lin.vals) :=
  have used : ∀ loc, op = .loc loc → loc ∈ usesOf instr := fun loc e =>
    mem (by simp [e, operandLocs])
  ⟨h.operandOk op used, h.srcValue laws op used⟩

/-- A spot of a live location that the code writes neither as a register nor in a word keeps its
word. -/
public theorem spotKept (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {next : t.State} {regs : List t.Reg} {words : List Nat} (writes : t.Writes regs words mach next)
    (sp : t.regs next t.sp = t.regs mach t.sp) {loc : Loc t.Reg} (ok : t.kit.locOk fn loc = true)
    (notReg : ∀ r, loc = .reg r → t.regs next r = t.regs mach r)
    (apart :
      ∀ n,
        loc = .stack n →
          ∀ w ∈ words,
            frameAt.sp.toNat + (t.frameOf fn).spillOffset n + t.wordBytes ≤ w ∨
              w + t.wordBytes ≤ frameAt.sp.toNat + (t.frameOf fn).spillOffset n) :
    t.spotValue next ((t.kit.ctxOf fn).spot loc) =
      t.spotValue mach ((t.kit.ctxOf fn).spot loc) := by
  cases loc with
  | reg r => exact notReg r rfl
  | stack n =>
    have := ((locOk_spot laws ok).2.2 n rfl).2
    have := (frame_words (t.frameOf fn)).2.2.2
    have := h.agrees.frameTop; have := h.agrees.noWrap
    exact
      writes.slot_apart (sp.trans h.agrees.sp) h.agrees.sp h.agrees.defined
        (by
          rw [ctxOf_frame,
            wordAt_addr _
              (by
                rw [ctxOf_frame] at *; omega)];
          exact apart n rfl)

/-- **A pattern that writes only scratch registers keeps agreement across a Lin step that writes
no location and goes to a successor.** -/
private theorem reachesFlow (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} {next : t.State} (noDefs : defsOf instr = [])
    (succ :
      lin'.pc ∈ successors (t.kit.ctxOf fn).live.code lin.pc (instrIndex t.kit.locIndex instr))
    (same : lin'.vals = lin.vals ∧ lin'.mem = lin.mem ∧ lin'.world = lin.world) {steps : Nat}
    (le : steps ≤ pat.length)
    (run :
      t.CodeStepsIn instrs frameAt.low frameAt.top steps (t.patternStart fn lin.pc) mach
        (t.patternStart fn lin'.pc) next)
    (writes : ∃ regs, t.Writes regs [] mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch)
    (sp : t.regs next t.sp = t.regs mach t.sp) : t.Reaches fn instrs frameAt lin lin' mach := by
  obtain ⟨regs, writes, scratch⟩ := writes
  refine
    ⟨next, steps, Nat.le_trans le h.pat_le, run,
      h.agrees.of_writes
        ⟨⟨regs, [], writes, fun r hr callee =>
            absurd (scratch r hr) (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2, by
            simp⟩,
          sp⟩
        ⟨same.2.1, same.2.2⟩ fun loc live => ?_⟩
  -- a live location was live before, and the pattern wrote none
  have before :=
    ((liveAt laws (select_ok h.sel) h.get).after _ succ loc live).resolve_left (by simp [noDefs])
  have ok := live_locOk laws (select_ok h.sel) before
  rw [same.1,
    h.spotKept laws writes sp ok
      (fun r e => writes.regs r fun hr => ((locOk_spot laws ok).2.1 r e).1 (scratch r hr))
      (by simp),
    h.agrees.live loc before]

/-- **A pattern that writes one destination simulates Lin's step.** When the pattern runs from
its start to the next pattern's, writing as `StepDone` allows and leaving `value` in the
destination's spot, Lin's step to the next instruction with `dst` set to `value` is simulated. -/
private theorem reachesDef (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {dst : Loc t.Reg} {value : BitVec t.wordBits} {next : t.State} (defs : defsOf instr = [dst])
    {steps : Nat} (le : steps ≤ pat.length)
    (run :
      t.CodeStepsIn instrs frameAt.low frameAt.top steps (t.patternStart fn lin.pc) mach
        (t.patternStart fn (lin.pc + 1)) next)
    (done : t.StepDone (t.kit.ctxOf fn) lin.pc frameAt.sp ((t.kit.ctxOf fn).spot dst) mach next)
    (holds : t.spotValue next ((t.kit.ctxOf fn).spot dst) = some value) :
    t.Reaches fn instrs frameAt lin (setNext lin dst value) mach := by
  obtain ⟨regs, words, writes, sp, regOk, wordOk⟩ := done
  have ok := select_ok h.sel
  have dstOk := h.locOk (loc := dst) (.inr (by simp [defs]))
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have fw := frame_words (t.frameOf fn)
  simp only [hwb] at fw
  have frameTop := h.agrees.frameTop
  have succ :
    lin.pc + 1 ∈
      successors (t.kit.ctxOf fn).live.code lin.pc (instrIndex t.kit.locIndex instr) := by
    rw [successors_of_defs _ _ _ defs]; simp
  have wordIn :
    ∀ w ∈ words,
      (∃ n, dst = .stack n ∧ w = frameAt.sp.toNat + (t.frameOf fn).spillOffset n) ∨
        ∃ i, i < (t.frameOf fn).saveSlots ∧ w = frameAt.sp.toNat + (t.frameOf fn).saveOffset i :=
    fun w hw =>
    (wordOk w hw).imp_left fun hw => by
      cases dst with
      | reg _ => simp [SelCtx.spot, spotWords] at hw
      | stack n =>
        simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; exact ⟨n, rfl, hw⟩
  refine
    ⟨next, steps, Nat.le_trans le h.pat_le, run,
      h.agrees.of_writes
        ⟨⟨regs, words, writes, fun r hr isCallee =>
            let alloc := laws.allocatable_ok r (laws.calleeSaved_ok r isCallee)
            match regOk r hr with
            | .inl h' =>
              .inl
                (ctxOf_frame fn ▸
                  defs_saved laws h.get (mem_spotRegs_spot h' ▸ defs ▸ List.mem_singleton.mpr rfl)
                    isCallee)
            | .inr (.inl h') => absurd h' alloc.2
            | .inr (.inr (.inl h')) => absurd h'.1 alloc.1
            | .inr (.inr (.inr (.inl h'))) => absurd isCallee h'.2
            | .inr (.inr (.inr (.inr h'))) => .inr h',
            fun w hw =>
            (wordIn w hw).elim
              (fun ⟨n, hdst, _⟩ =>
                let _ := ((locOk_spot laws dstOk).2.2 n hdst).2;
                ⟨by
                  simp only [hwb] at *; omega, by
                  rw [ctxOf_frame]; simp only [hwb] at *; omega⟩)
              (fun ⟨i, lt, _⟩ =>
                let _ := fw.2.2.1 i lt;
                ⟨by
                  simp only [hwb] at *; omega, by
                  rw [ctxOf_frame]; simp only [hwb] at *; omega⟩)⟩,
          sp⟩
        ⟨rfl, rfl⟩ fun loc live => ?_⟩
  by_cases isDst : loc = dst
  · subst isDst; simpa [setNext, Lin.setVal] using holds
  have before := ((liveAt laws ok h.get).after _ succ loc live).resolve_left (by simp [defs, isDst])
  have locOk := live_locOk laws ok before
  simp only [setNext, Lin.setVal, isDst, ite_false]
  rw [← h.agrees.live loc before]
  refine h.spotKept laws writes sp locOk (fun r e => ?_) (fun n e w hw => ?_)
  · subst e
    refine Classical.byContradiction fun changed => ?_
    have hr : r ∈ regs := Classical.byContradiction fun hr => changed (writes.regs r hr)
    have notIn := (locOk_spot laws locOk).2.1 r rfl
    rcases regOk r hr with h' | h' | h' | h' | h'
    · exact absurd (mem_spotRegs_spot h') isDst
    · exact notIn.1 h'
    · exact notIn.2 h'.1
    · have := liveAfterAt_of_succ h.get succ live
      rw [show t.kit.locIndex (.reg r) = (t.kit.ctxOf fn).regNum r from rfl, h'.1] at this;
      cases this
    · exact changed h'
  · subst e
    have spill := (locOk_spot laws locOk).2.2 n rfl
    rcases wordIn w hw with ⟨n', rfl, rfl⟩ | ⟨i, lt, rfl⟩
    · have := fw.2.1 n n' fun e => isDst (e ▸ rfl); simp only [hwb] at *; omega
    · have :=
        (fw.1 i n).resolve_right
          (by
            simp only [hwb] at *; omega);
      simp only [hwb] at *; omega

/-- A register live after the instruction holds a value, unless the instruction writes it. -/
public theorem keptHeld (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    {dst : Loc t.Reg} (defs : defsOf instr = [dst]) :
    t.KeptHeld (t.kit.ctxOf fn) lin.pc ((t.kit.ctxOf fn).spot dst) mach := by
  intro r keeps
  simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true'] at keeps
  obtain ⟨liveAfter, notDst⟩ := keeps
  have code : (t.kit.ctxOf fn).live.code[lin.pc]? = some (instrIndex t.kit.locIndex instr) := by
    simp [ctxOf_live_code, h.get]
  simp only [LiveInfo.liveAfterAt, code, LiveInfo.liveAfter, List.contains_iff_mem,
    List.mem_flatMap] at liveAfter
  obtain ⟨q, succ, live⟩ := liveAfter
  rcases
    (liveAt laws (select_ok h.sel) h.get).after q succ (.reg r)
      (List.contains_iff_mem.mpr live) with
    isDef | before
  · rw [defs, List.mem_singleton] at isDef; subst isDef
    simp [SelCtx.spot, Spot.isReg] at notDst
  · have := h.agrees.live _ before
    simp only [SelCtx.spot, spotValue] at this; simp [this]

/-- An instruction whose pattern needs the save slots has them in the frame. -/
public theorem saveSlots (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    (needs : t.kit.frameConv.needsSaves instr = true) :
    (t.kit.ctxOf fn).frame.saveSlots = t.kit.saveOrder.length := by
  have : fn.code.any t.kit.frameConv.needsSaves = true :=
    List.any_eq_true.mpr ⟨instr, List.mem_of_getElem? h.get, needs⟩
  simp [SelKit.ctxOf, Frame.layout, this, laws.frameConv_saves]

/-- A straight pattern runs from its start to the next pattern's. -/
private theorem straightRun (h : t.StepAt fn instrs frameAt lin mach instr pat) {next : t.State}
    (run : t.Straight pat mach next) :
    t.CodeStepsIn instrs frameAt.low frameAt.top pat.length (t.patternStart fn lin.pc) mach
      (t.patternStart fn (lin.pc + 1)) next := by
  rw [h.next]; exact run.codeSteps h.at_ h.agrees.spIn

/-- **The pattern of `mov` simulates Lin's step.** -/
public theorem step_mov (laws : t.Laws) (patterns : t.Patterns) {dst : Loc t.Reg}
    {src : Lin.Operand (Loc t.Reg)} (h : t.StepAt fn instrs frameAt lin mach (.mov dst src) pat) :
    t.Reaches fn instrs frameAt lin (setNext lin dst (src.eval lin.vals)) mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected; subst selected
  obtain ⟨next, run, value, regs, writes, which⟩ :=
    patterns.moveTo_runs _ _ mach _ _ _ h.agrees.inBody
      (locOk_spot laws (h.locOk (loc := dst) (.inr (by simp [defsOf])))).1
      (fun r e => by
        rcases src with (_ | n) | _ <;> simp [SelCtx.src, SelCtx.spot] at e
        subst e
        exact fun hs =>
          absurd hs
            ((locOk_spot laws (h.locOk (.inl (by simp [usesOf, operandLocs])))).2.1 _ rfl).1)
      (h.srcValue laws src fun loc e => by simp [usesOf, e, operandLocs])
  -- a move writes its destination, the register of moves into memory and scratch registers
  refine
    h.reachesDef laws rfl (Nat.le_refl _) (h.straightRun run)
      ⟨regs, _, writes, run.sp, fun r hr => ?_, fun w hw => .inl hw⟩ value
  rcases which r hr with h' | ⟨rfl, -⟩ | ⟨h', -⟩
  · exact .inl h'
  · exact .inr (.inl laws.moveScratch_scratch)
  · exact .inr (.inl h')

/-- **The pattern of a binary operation simulates Lin's step.** -/
public theorem step_bin (laws : t.Laws) (patterns : t.Patterns) {dst : Loc t.Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc t.Reg)}
    (h : t.StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) :
    t.Reaches fn instrs frameAt lin
      (setNext lin dst (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals))) mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have x := h.operand laws lhs (by simp [usesOf])
  have y := h.operand laws rhs (by simp [usesOf])
  obtain ⟨steps, next, le, run, sp, value, done⟩ :=
    patterns.bin_runs (t.kit.ctxOf fn) lin.pc frameAt.sp mach dst op lhs rhs _ _ h.agrees.inBody
      (h.dstOk (.inr (List.mem_singleton.mpr rfl))) x.1 y.1 x.2 y.2 (h.keptHeld laws rfl)
      (h.saveSlots laws) laws.frameConv_wordBytes
  rw [selected] at run
  -- the pattern's run over its own list runs in the selected code, with its labels where it put them
  have lifted :=
    (run.lift h.at_ (pattern_labels laws patterns h.sel h.get (by simp) h.selected)).widen (low' :=
      frameAt.low) (high' := frameAt.top) h.agrees.stackWritable.1
      (by
        have := h.agrees.frameTop; omega)
  rw [Nat.add_zero, ← h.next] at lifted
  exact
    h.reachesDef laws rfl (steps := steps)
      (by
        rw [← selected]; exact le)
      lifted done.stepDone value

/-- **The pattern of `frameAddr` simulates Lin's step.** -/
public theorem step_frameAddr (laws : t.Laws) (patterns : t.Patterns) {dst : Loc t.Reg} {offset : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.frameAddr dst offset) pat) :
    t.Reaches fn instrs frameAt lin
      (setNext lin dst
        (BitVec.ofNat t.wordBits
          (frameAt.top - (t.frameOf fn).stackBytes + (t.frameOf fn).dataOffset + offset)))
      mach := by
  obtain ⟨next, run, value, done⟩ :=
    patterns.frameAddr_runs (t.kit.ctxOf fn) lin.pc frameAt.sp mach dst _ pat h.selected
      h.agrees.inBody (h.dstOk (.inr (List.mem_singleton.mpr rfl)))
  have frameTop := h.agrees.frameTop
  rw [show
      frameAt.sp.toNat + ((t.kit.ctxOf fn).frame.dataOffset + offset) =
        frameAt.top - (t.frameOf fn).stackBytes + (t.frameOf fn).dataOffset + offset
      by
      rw [ctxOf_frame] at *; omega] at value
  exact h.reachesDef laws rfl (Nat.le_refl _) (h.straightRun run) done.stepDone value

/-- **The pattern of a load simulates Lin's step.** -/
public theorem step_load (laws : t.Laws) (patterns : t.Patterns) {dst : Loc t.Reg} {width : Width}
    {addr : Lin.Operand (Loc t.Reg)} {offset : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.load dst width addr offset) pat)
    {value : BitVec t.wordBits}
    (load :
      loadWord t.wordBits lin.mem width.bytes (effectiveAddr (addr.eval lin.vals) offset) =
        some value) :
    t.Reaches fn instrs frameAt lin (setNext lin dst value) mach := by
  have a := h.operand laws addr (by simp [usesOf])
  obtain ⟨next, run, held, done⟩ :=
    patterns.load_runs (t.kit.ctxOf fn) lin.pc frameAt.sp mach dst width addr offset pat _ value
      h.selected h.agrees.inBody (h.dstOk (.inr (List.mem_singleton.mpr rfl))) a.1 a.2
      (MemView.loadWord_eq h.agrees.mem load)
  exact h.reachesDef laws rfl (Nat.le_refl _) (h.straightRun run) done.stepDone held

/-- **The pattern of an indexed load simulates Lin's step.** -/
public theorem step_loadIdx (laws : t.Laws) (patterns : t.Patterns) {dst : Loc t.Reg} {width : Width}
    {b i : Lin.Operand (Loc t.Reg)} {scale offset : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.loadIdx dst width b i scale offset) pat)
    {value : BitVec t.wordBits}
    (load :
      loadWord t.wordBits lin.mem width.bytes
          (Lin.indexedAddr (b.eval lin.vals) (i.eval lin.vals) scale offset) =
        some value) :
    t.Reaches fn instrs frameAt lin (setNext lin dst value) mach := by
  have x := h.operand laws b (by simp [usesOf])
  have y := h.operand laws i (by simp [usesOf])
  obtain ⟨next, run, held, done⟩ :=
    patterns.loadIdx_runs (t.kit.ctxOf fn) lin.pc frameAt.sp mach dst width b i scale offset pat _ _
      value h.selected h.agrees.inBody (h.dstOk (.inr (List.mem_singleton.mpr rfl))) x.1 y.1 x.2 y.2
      (MemView.loadWord_eq h.agrees.mem load)
  exact h.reachesDef laws rfl (Nat.le_refl _) (h.straightRun run) done.stepDone held

/-- A pattern that writes memory as a Lin instruction that falls through, defines nothing and
stores `value` at `addr` does, and changes only scratch registers, simulates its step. -/
private theorem step_storeAt (laws : t.Laws) (h : t.StepAt fn instrs frameAt lin mach instr pat)
    (defs : defsOf instr = [])
    (falls :
      ∀ (index : Loc t.Reg → Nat) code pc, successors code pc (instrIndex index instr) = [pc + 1])
    {width : Width} {addr : Nat} {value : BitVec t.wordBits} {linMem : Memory}
    (store : storeWord lin.mem width.bytes addr value = some linMem)
    (runs :
      ∀ machMem,
        storeWord (t.mem mach) width.bytes addr value = some machMem →
          ∃ next,
            t.Straight pat mach next ∧
              t.mem next = machMem ∧
              (∀ a, t.undef next a = false) ∧
              ∃ regs, t.RegWrites regs mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch) :
    t.Reaches fn instrs frameAt lin
      { lin with
        pc := lin.pc + 1, mem := linMem }
      mach := by
  obtain ⟨machMem, machStore, hiddenKept, cont⟩ :=
    h.agrees.of_linStore (lin' :=
      { lin with
        pc := lin.pc + 1, mem := linMem })
      store
  obtain ⟨next, run, mem, defined, regs, writes, scratch⟩ := runs machMem machStore
  refine
    ⟨next, pat.length, h.pat_le, h.straightRun run,
      cont next regs mem writes run.sp
        (fun r hr callee => (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2 (scratch r hr))
        defined rfl fun loc live => ?_⟩
  have before :=
    ((liveAt laws (select_ok h.sel) h.get).after _ (by simp [falls]) loc live).resolve_left
      (by simp [defs])
  have ok := live_locOk laws (select_ok h.sel) before
  rw [← h.agrees.live loc before]
  cases loc with
  | reg r => exact writes.regs r fun hr => ((locOk_spot laws ok).2.1 r rfl).1 (scratch r hr)
  | stack n =>
    have spill := ((locOk_spot laws ok).2.2 n rfl).2
    have := (frame_words (t.frameOf fn)).2.2.2; have frameTop := h.agrees.frameTop;
    have := h.agrees.noWrap
    have priv :
      frameAt.Private (t.kit.ctxOf fn).frame (frameAt.sp.toNat + (t.frameOf fn).spillOffset n) :=
      ⟨by omega, by
        rw [ctxOf_frame]; omega⟩
    simp only [SelCtx.spot, ctxOf_frame, spotValue, run.sp.trans h.agrees.sp, h.agrees.sp,
      Option.bind_some, wordAt,
      wordAt_addr frameAt.sp
          (show frameAt.sp.toNat + (t.frameOf fn).spillOffset n < 2 ^ t.wordBits by
            rw [ctxOf_frame] at frameTop; omega)]
    exact
      load8_congr
        (by
          rw [mem, storeWord_some.mp machStore |>.2]; rfl)
        (fun i lt => by
          rw [mem];
          exact
            hiddenKept _
              (FrameAt.private_byte priv (by omega) (by omega) frameTop
                  h.agrees.stackWritable.1).2.1)
        (fun i _ => by simp [defined, h.agrees.defined])

/-- **The pattern of a store simulates Lin's step.** -/
public theorem step_store (laws : t.Laws) (patterns : t.Patterns) {width : Width}
    {addr : Lin.Operand (Loc t.Reg)} {offset : Nat} {src : Lin.Operand (Loc t.Reg)}
    (h : t.StepAt fn instrs frameAt lin mach (.store width addr offset src) pat) {linMem : Memory}
    (store :
      storeWord lin.mem width.bytes (effectiveAddr (addr.eval lin.vals) offset)
          (src.eval lin.vals) =
        some linMem) :
    t.Reaches fn instrs frameAt lin
      { lin with
        pc := lin.pc + 1, mem := linMem }
      mach := by
  have a := h.operand laws addr (by simp [usesOf])
  have v := h.operand laws src (by simp [usesOf])
  exact
    h.step_storeAt laws rfl (fun _ _ _ => successors_next _ _ _ _ trivial) store
      fun machMem machStore =>
      patterns.store_runs (t.kit.ctxOf fn) frameAt.sp mach width addr offset src pat _ _ machMem
        h.selected h.agrees.inBody a.1 v.1 a.2 v.2 machStore

/-- **The pattern of an indexed store simulates Lin's step.** -/
public theorem step_storeIdx (laws : t.Laws) (patterns : t.Patterns) {width : Width}
    {b i : Lin.Operand (Loc t.Reg)} {scale offset : Nat} {src : Lin.Operand (Loc t.Reg)}
    (h : t.StepAt fn instrs frameAt lin mach (.storeIdx width b i scale offset src) pat)
    {linMem : Memory}
    (store :
      storeWord lin.mem width.bytes
          (Lin.indexedAddr (b.eval lin.vals) (i.eval lin.vals) scale offset) (src.eval lin.vals) =
        some linMem) :
    t.Reaches fn instrs frameAt lin
      { lin with
        pc := lin.pc + 1, mem := linMem }
      mach := by
  have x := h.operand laws b (by simp [usesOf])
  have y := h.operand laws i (by simp [usesOf])
  have v := h.operand laws src (by simp [usesOf])
  exact
    h.step_storeAt laws rfl (fun _ _ _ => successors_next _ _ _ _ trivial) store
      fun machMem machStore =>
      patterns.storeIdx_runs (t.kit.ctxOf fn) frameAt.sp mach width b i scale offset src pat _ _ _
        machMem h.selected h.agrees.inBody x.1 y.1 v.1 x.2 y.2 v.2 machStore

/-- **The pattern of a label simulates Lin's step.** -/
public theorem step_label (laws : t.Laws) {l : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.label l) pat) :
    t.Reaches fn instrs frameAt lin { lin with pc := lin.pc + 1 } mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected; subst selected
  have at0 : instrs[t.patternStart fn lin.pc]? = some (t.kit.label l) := by
    simpa using h.at_ 0 (by simp)
  exact
    h.reachesFlow laws rfl (by simp [successors_next _ _ _ (Lin.Instr.label l) trivial])
      ⟨rfl, rfl, rfl⟩ (steps := 0 + 1) (by simp)
      (.step _ _ _ { pc := t.patternStart fn lin.pc + 1, state := mach } _ _ h.agrees.spIn
        (by simp [stepCode, at0, laws.ctl_label])
        (by
          rw [h.next]; exact .refl _ _))
      ⟨[], .refl _, by simp⟩ rfl

/-- **The pattern of a tick, which is empty, simulates Lin's step.** -/
public theorem step_tick (laws : t.Laws) {n : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.tick n) pat) :
    t.Reaches fn instrs frameAt lin
      { lin with
        pc := lin.pc + 1, cost := lin.cost + n }
      mach := by
  have empty : pat = [] := by simpa [SelKit.selectInstr] using h.selected.symm
  exact
    h.reachesFlow laws rfl (by simp [successors_next _ _ _ (Lin.Instr.tick n) trivial])
      ⟨rfl, rfl, rfl⟩ (Nat.zero_le _)
      (by
        rw [h.next, empty]; exact .refl _ _)
      ⟨[], .refl _, by simp⟩ rfl

/-- **A conditional or unconditional jump simulates Lin's branch.** When the pattern is straight
code that writes only scratch registers and then a jump or branch to `l` that goes to `l`
exactly when Lin does, the pattern goes where Lin goes. -/
public theorem cond (laws : t.Laws) (patterns : t.Patterns)
    (h : t.StepAt fn instrs frameAt lin mach instr pat) {l q : Nat} {taken : Bool}
    (jumps :
      (instr = .jmp l ∧ taken) ∨
        (∃ c, instr = .jnz c l) ∨ ∃ cmp lhs rhs, instr = .jcmp cmp lhs rhs l)
    (ran :
      ∃ pre branch next,
        pat = pre ++ [branch] ∧
          t.Straight pre mach next ∧
          ((∃ holds, t.ctl branch = .branch holds l ∧ holds next = some taken) ∨
            (t.ctl branch = .jump l ∧ taken)) ∧
          ∃ regs, t.Writes regs [] mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch)
    (target : if taken then Lin.findLabel fn.code l = some q else q = lin.pc + 1) :
    t.Reaches fn instrs frameAt lin { lin with pc := q } mach := by
  obtain ⟨pre, branch, next, rfl, run, ctl, writes⟩ := ran
  have shape :
    l ∈ SelKit.instrLabels instr ∧
      defsOf instr = [] ∧
      (Lin.findLabel (t.kit.ctxOf fn).live.code l).toList ⊆
        successors (t.kit.ctxOf fn).live.code lin.pc (instrIndex t.kit.locIndex instr) ∧
      (¬taken →
        lin.pc + 1 ∈
          successors (t.kit.ctxOf fn).live.code lin.pc (instrIndex t.kit.locIndex instr)) := by
    rcases jumps with ⟨rfl, htaken⟩ | ⟨c, rfl⟩ | ⟨cmp, lhs, rhs, rfl⟩ <;>
      simp [SelKit.instrLabels, defsOf, successors, instrIndex]
    exact fun h => by cases htaken.symm.trans h
  have parts := PieceAt.append h.at_
  have atBranch : instrs[t.patternStart fn lin.pc + pre.length]? = some branch := by
    simpa using parts.2 0 (by simp)
  have hnext := h.next; simp only [List.length_append, List.length_singleton] at hnext
  refine
    h.reachesFlow laws shape.2.1 ?_ ⟨rfl, rfl, rfl⟩ (steps := 0 + 1 + pre.length)
      (by
        simp; omega)
      ((run.codeSteps parts.1 h.agrees.spIn).trans
        (.step _ _ _ { pc := t.patternStart fn q, state := next } _ _ (h.agrees.spIn.of_sp run.sp)
          ?_ (.refl _ _)))
      writes run.sp
  · cases taken <;> simp only [ite_true, Bool.false_eq_true, ite_false] at target
    · exact target ▸ shape.2.2.2 (by simp)
    · exact shape.2.2.1 (by simp [ctxOf_live_code, findLabel_instrIndex, target])
  · cases taken <;> simp only [ite_true, Bool.false_eq_true, ite_false] at target
    · rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨-, ⟨⟩⟩
      simp [stepCode, atBranch, ctl, holdsEq, target, hnext, Nat.add_assoc]
    · have found := labelIndex_lin laws patterns h.sel h.get shape.1 target
      rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨ctl, -⟩ <;> simp [stepCode, *]

/-- **The pattern of a jump simulates Lin's step.** -/
public theorem step_jmp (laws : t.Laws) (patterns : t.Patterns) {l : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.jmp l) pat) {q : Nat}
    (found : Lin.findLabel fn.code l = some q) :
    t.Reaches fn instrs frameAt lin { lin with pc := q } mach :=
  h.cond laws patterns (.inl ⟨rfl, rfl⟩)
    ⟨[], t.kit.jmp l, mach, by simpa [SelKit.selectInstr] using h.selected.symm, .nil _,
      .inr ⟨laws.ctl_jmp _, rfl⟩, [], .refl _, by simp⟩
    (by simpa using found)

/-- **The pattern of `jnz` simulates Lin's step.** -/
public theorem step_jnz (laws : t.Laws) (patterns : t.Patterns) {cond : Lin.Operand (Loc t.Reg)} {l : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.jnz cond l) pat) {next : Nat}
    (target :
      if cond.eval lin.vals ≠ 0 then Lin.findLabel fn.code l = some next else next = lin.pc + 1) :
    t.Reaches fn instrs frameAt lin { lin with pc := next } mach := by
  have selected := h.selected
  cases cond with
  | imm value =>
    simp only [SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
    have word : (BitVec.ofNat t.wordBits value = 0) ↔ wordOf value t.wordBits = 0 := by
      simp [BitVec.toNat_eq, wordOf]
    split at selected
    · -- the condition is zero: no code, and Lin falls through
      rename_i zero
      have pcNext : next = lin.pc + 1 := by
        simpa [Lin.Operand.eval, word.mpr (laws.wordBits_kit ▸ zero)] using target
      subst pcNext
      exact
        h.reachesFlow laws rfl (by simp [successors, instrIndex]) ⟨rfl, rfl, rfl⟩ (Nat.zero_le _)
          (by
            rw [h.next, ← selected]; exact .refl _ _)
          ⟨[], .refl _, by simp⟩ rfl
    · rename_i nonzero
      have nz : ¬BitVec.ofNat t.wordBits value = 0 := fun e =>
        nonzero (laws.wordBits_kit.symm ▸ word.mp e)
      exact
        h.cond laws patterns (taken := true) (.inr (.inl ⟨_, rfl⟩))
          ⟨[], t.kit.jmp l, mach, selected.symm, .nil _, .inr ⟨laws.ctl_jmp _, rfl⟩, [], .refl _, by
            simp⟩
          (by
            simp only [Lin.Operand.eval, ne_eq, nz, not_false_eq_true, ite_true] at target
            simpa using target)
  | loc loc =>
    simp only [SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
    have used : loc ∈ usesOf (Lin.Instr.jnz (.loc loc) l) := by simp [usesOf, operandLocs]
    obtain ⟨pre, branch, holds, mid, shape, ctl, run, holdsEq, writes⟩ :=
      patterns.jnz_runs (t.kit.ctxOf fn) frameAt.sp mach loc l _ h.agrees.inBody
        (h.dstOk (.inl used))
        (h.agrees.live loc ((liveAt laws (select_ok h.sel) h.get).reads loc used))
    exact
      h.cond laws patterns (.inr (.inl ⟨_, rfl⟩))
        ⟨pre, branch, mid, selected.symm.trans shape, run, .inl ⟨holds, ctl, holdsEq⟩, writes⟩
        (by
          by_cases z : lin.vals loc = 0 <;>
            simp only [Lin.Operand.eval, ne_eq, bne_iff_ne, z, not_true_eq_false, not_false_eq_true,
              ite_false, ite_true] at target ⊢ <;>
            exact target)

/-- **The pattern of `jcmp` simulates Lin's step.** -/
public theorem step_jcmp (laws : t.Laws) (patterns : t.Patterns) {cmp : Lin.Cmp}
    {lhs rhs : Lin.Operand (Loc t.Reg)} {l : Nat}
    (h : t.StepAt fn instrs frameAt lin mach (.jcmp cmp lhs rhs l) pat) {next : Nat}
    (target :
      if cmp.eval (lhs.eval lin.vals) (rhs.eval lin.vals) then Lin.findLabel fn.code l = some next
      else next = lin.pc + 1) :
    t.Reaches fn instrs frameAt lin { lin with pc := next } mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have x := h.operand laws lhs (by simp [usesOf])
  have y := h.operand laws rhs (by simp [usesOf])
  obtain ⟨pre, branch, holds, mid, shape, ctl, run, holdsEq, writes⟩ :=
    patterns.jcmp_runs (t.kit.ctxOf fn) frameAt.sp mach cmp lhs rhs l _ _ h.agrees.inBody x.1 y.1
      x.2 y.2
  exact
    h.cond laws patterns (.inr (.inr ⟨_, _, _, rfl⟩))
      ⟨pre, branch, mid, selected.symm.trans shape, run, .inl ⟨holds, ctl, holdsEq⟩, writes⟩ target

end StepAt

/-- Whether a Lin instruction neither calls nor returns, so its pattern runs in `stepCode`. -/
@[expose] public def instrStraight {L : Type} : Lin.Instr L → Bool
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .label _ | .jmp _ | .jnz .. | .jcmp .. | .tick _ => true
  | .call .. | .syscall .. | .ret _ => false

/-- **A pattern that neither calls nor returns simulates Lin's step.** From a machine state that
agrees with a Lin state at the start of the pattern of Lin's next instruction, `stepCode` runs
the selected instructions to the start of the pattern of the instruction after Lin's step, in a
state that agrees with Lin's state there. -/
public theorem selectStep {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (frameAt : t.FrameAt) (junk : Nat → Loc t.Reg → Word t.wordBits)
    {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (sel : t.kit.select image.fn = .ok image.instrs)
    (agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin mach)
    (straight : (image.fn.code[lin.pc]?).any instrStraight = true)
    (step :
      Lin.step (t.frameSetting image.env image.calls image.fn frameAt junk) image.fn.code lin =
        some (.running lin')) :
    t.Reaches image.fn image.instrs frameAt lin lin' mach := by
  cases hget : image.fn.code[lin.pc]? with
  | none => simp [hget] at straight
  | some instr =>
    obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at sel hget
    have h : t.StepAt image.fn image.instrs frameAt lin mach instr pat :=
      ⟨sel, agrees, hget, hpat, hat, hnext⟩
    simp only [hget, Option.any_some] at straight
    -- each instruction's step, taken apart, is one of the step lemmas
    have ofNext :
      ∀ {vals},
        some (lin.next vals) = some (.running lin') →
          lin' =
            { lin with
              pc := lin.pc + 1, vals } :=
      fun e => by
      simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at e; exact e.symm
    have ofMap :
      ∀ {α} {o : Option α} {f : α → Lin.State (Loc t.Reg) t.wordBits},
        o.map (fun x => Lin.Config.running (f x)) = some (.running lin') →
          ∃ x, o = some x ∧ lin' = f x :=
      fun e => by
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp e; cases h; exact ⟨x, hx, rfl⟩
    have ofBranch :
      ∀ {P : Prop} [Decidable P] {l : Nat},
        (if P then Lin.State.jump image.fn.code lin l else some (lin.next lin.vals)) =
            some (.running lin') →
          ∃ q,
            (if P then Lin.findLabel image.fn.code l = some q else q = lin.pc + 1) ∧
              lin' = { lin with pc := q } := by
      intro P _ l e; by_cases hP : P <;> simp only [hP, ↓reduceIte, Lin.State.jump] at e ⊢
      · obtain ⟨q, hq, h⟩ := ofMap e; cases h; exact ⟨q, hq, rfl⟩
      · exact ⟨lin.pc + 1, rfl, ofNext e⟩
    cases instr
    case call | syscall | ret => simp [instrStraight] at straight
    case mov =>
      rw [Backend.step_mov _ hget] at step; rw [ofNext step]; exact h.step_mov laws patterns
    case bin =>
      rw [Backend.step_bin _ hget] at step; rw [ofNext step]; exact h.step_bin laws patterns
    case frameAddr =>
      rw [Backend.step_frameAddr _ hget] at step; rw [ofNext step];
      exact h.step_frameAddr laws patterns
    case label =>
      rw [Backend.step_label _ hget] at step; rw [ofNext step]; exact h.step_label laws
    case tick =>
      rw [Backend.step_tick _ hget, Option.some.injEq, Lin.Config.running.injEq] at step;
      subst step; exact h.step_tick laws
    case load =>
      rw [Backend.step_load _ hget] at step; obtain ⟨_, f, rfl⟩ := ofMap step;
      exact h.step_load laws patterns f
    case store =>
      rw [Backend.step_store _ hget] at step; obtain ⟨_, f, rfl⟩ := ofMap step;
      exact h.step_store laws patterns f
    case loadIdx =>
      rw [Backend.step_loadIdx _ hget] at step; obtain ⟨_, f, rfl⟩ := ofMap step;
      exact h.step_loadIdx laws patterns f
    case storeIdx =>
      rw [Backend.step_storeIdx _ hget] at step; obtain ⟨_, f, rfl⟩ := ofMap step;
      exact h.step_storeIdx laws patterns f
    case jmp =>
      rw [Backend.step_jmp _ hget] at step; obtain ⟨_, f, rfl⟩ := ofMap step;
      exact h.step_jmp laws patterns f
    case jnz =>
      rw [Backend.step_jnz _ hget] at step; obtain ⟨_, f, rfl⟩ := ofBranch step;
      exact h.step_jnz laws patterns f
    case jcmp =>
      rw [Backend.step_jcmp _ hget] at step; obtain ⟨_, f, rfl⟩ := ofBranch step;
      exact h.step_jcmp laws patterns f

end SelTarget

end Millipede.Backend

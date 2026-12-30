module

public import Millipede.Backend.SelMoves

/-!
# The patterns that neither call nor return

`selectStep` proves that the pattern of every non-call, non-return Lin instruction runs in
`stepCode` from an agreeing state to the start of the next pattern in an agreeing state. Pure
definitions (`mov`, `bin`, `frameAddr`, `load`, and `loadIdx`) use `StepAt.reachesDef`, memory
stores (`store` and `storeIdx`) use `StepAt.reachesStore`, and control-flow instructions (`label`,
`tick`, `jmp`, `jnz`, and `jcmp`) use `StepAt.reachesFlow`, `StepAt.reachesNoop`, and
`StepAt.reachesBranch`.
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
  have := agrees.frameTop
  have := agrees.aligned
  have := ctx.frame.stackBytes_aligned
  exact
    ⟨agrees.sp, by omega, writable_sub agrees.stackWritable.2 agrees.stackWritable.1 (by omega), by
      have := agrees.noWrap
      omega, agrees.defined⟩

/-- The stack pointer of a state that agrees with Lin is within the call's stack. -/
public theorem Agrees.spIn {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees ctx frameAt lin mach) : t.SpIn frameAt.low frameAt.top mach :=
  ⟨frameAt.sp, agrees.sp, agrees.stackWritable.1, by
    have := agrees.frameTop
    omega⟩

/-- Context for re-indexing agreement at a different machine program counter. This is data. -/
public structure AgreesSite (t : SelTarget) where
  /-- selection context for the function -/
  ctx : SelCtx t.Reg
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state -/
  mach : t.State

/-- A state that agrees with Lin agrees with it at any next address. -/
public theorem Agrees.withPc {t : SelTarget} (laws : t.Laws) {a : t.AgreesSite}
    (agrees : t.Agrees a.ctx a.frameAt a.lin a.mach) (addr : BitVec t.wordBits) :
    t.Agrees a.ctx a.frameAt a.lin (t.withPc a.mach addr) := by
  have spot : ∀ s, t.spotValue (t.withPc a.mach addr) s = t.spotValue a.mach s := fun s => by
    cases s <;>
      simp only [spotValue, wordAt, load8, anyUndef, laws.regs_withPc, laws.mem_withPc,
        laws.undef_withPc] <;>
      try rfl
  exact
    { agrees with
      live := fun loc h => (spot (a.ctx.spot loc)).trans (agrees.live loc h)
      sp := by simpa [laws.regs_withPc] using agrees.sp
      world := by simpa [laws.world_withPc] using agrees.world
      running := by simpa [laws.exitStatus_withPc] using agrees.running
      mem := by simpa [laws.mem_withPc] using agrees.mem
      callerKept := by simpa [laws.mem_withPc] using agrees.callerKept
      savedKept := by simpa [laws.mem_withPc] using agrees.savedKept
      stackWritable := by simpa [laws.mem_withPc] using agrees.stackWritable
      regions := by simpa [laws.mem_withPc] using agrees.regions
      defined := fun _ => by simpa [laws.undef_withPc] using agrees.defined _
      keptDefined := fun r hr => by simpa [laws.regs_withPc] using agrees.keptDefined r hr
      unsavedKept := fun r hr hn => by simpa [laws.regs_withPc] using agrees.unsavedKept r hr hn }

/-- An allocatable register is neither the stack nor the frame pointer, nor scratch, nor reserved. -/
public theorem Laws.allocatable_ne {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (alloc : r ∈ t.kit.conv.allocatable) :
    r ≠ t.sp ∧ r ≠ t.fp ∧ r ∉ t.kit.conv.scratch ∧ r ∉ t.kit.conv.reserved := by
  have ok := laws.allocatable_ok r alloc
  refine ⟨fun e => ok.1 ?_, fun e => ok.1 ?_, ok.2, ok.1⟩
  · rw [e]
    exact laws.sp_reserved
  · rw [e]
    exact laws.fp_reserved

/-! ## Step sites, agreement targets, and shared `StepAt` lemmas -/

/-- The data at one step of simulating a selected Lin function, holding the function, its selected
instructions, frame placement, Lin and machine states, current Lin instruction, and its selected
pattern. This is data. -/
public structure StepCtx (t : SelTarget) where
  /-- the Lin function being executed -/
  fn : Lin.Fn (Loc t.Reg)
  /-- the selected instructions for `fn` -/
  instrs : List t.Instr
  /-- where the running function's frame sits in memory -/
  frameAt : t.FrameAt
  /-- Lin's current state -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- the machine's current state -/
  mach : t.State
  /-- the current Lin instruction at `lin.pc` -/
  instr : Lin.Instr (Loc t.Reg)
  /-- the selected pattern for `instr` -/
  pat : List t.Instr

/-- Selection's facts at an instruction of a function it accepts. This is proof-only evidence. -/
public structure StepAt {t : SelTarget} (sc : t.StepCtx) : Prop where
  /-- the function is selected -/
  sel : t.kit.select sc.fn = .ok sc.instrs
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf sc.fn) sc.frameAt sc.lin sc.mach
  /-- Lin's next instruction -/
  get : sc.fn.code[sc.lin.pc]? = some sc.instr
  /-- its pattern -/
  selected : t.kit.selectInstr (t.kit.ctxOf sc.fn) sc.lin.pc sc.instr = .ok sc.pat
  /-- the pattern sits at its start -/
  at_ : PieceAt sc.instrs sc.pat (t.patternStart sc.fn sc.lin.pc)
  /-- the next pattern starts after it -/
  next : t.patternStart sc.fn (sc.lin.pc + 1) = t.patternStart sc.fn sc.lin.pc + sc.pat.length

/-- Evidence that `stepCode` reaches `lin'`'s pattern in `mach'` in `steps` steps while maintaining
agreement with `lin'`. This is proof-only evidence. -/
public structure ReachesAt (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr)
    (frameAt : t.FrameAt) (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach mach' : t.State)
    (steps : Nat) : Prop where
  /-- the step count is bounded by the longest instruction pattern of `fn` -/
  stepsLe : steps ≤ t.kit.maxInstrLen fn
  /-- `stepCode` runs within the call's stack from `lin.pc`'s pattern to `lin'.pc`'s pattern -/
  codeRun :
    t.CodeStepsIn instrs frameAt.low frameAt.top steps (t.patternStart fn lin.pc) mach
      (t.patternStart fn lin'.pc) mach'
  /-- the resulting machine state agrees with `lin'` -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin' mach'

/-- What each case of the step concludes: `stepCode` runs from the pattern of `lin`'s instruction,
in `mach`, to the pattern of `lin'`'s, in at most as many steps as the longest pattern of any Lin
instruction of `fn`, in a state that agrees with `lin'`. -/
@[expose]
public def Reaches (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr)
    (frameAt : t.FrameAt) (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) : Prop :=
  ∃ mach' steps, t.ReachesAt fn instrs frameAt lin lin' mach mach' steps

/-- Lin's state after an instruction that falls through and sets `dst` to `value`. -/
public def setNext {R : Type} {wordBits : Nat} [DecidableEq R] (lin : Lin.State (Loc R) wordBits)
    (dst : Loc R) (value : BitVec wordBits) : Lin.State (Loc R) wordBits :=
  { lin with
    pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value }

/-- The successors of an instruction that falls through are the next instruction. -/
public theorem StepAt.successors_next {R : Type} {index : Loc R → Nat} {code : List (Lin.Instr Nat)}
    {pc : Nat} {instr : Lin.Instr (Loc R)}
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
public theorem defs_saved {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {r : t.Reg}
    (written : ∃ instr ∈ fn.code, Loc.reg r ∈ defsOf instr) (callee : r ∈ t.kit.conv.calleeSaved) :
    r ∈ (t.frameOf fn).savedRegs := by
  obtain ⟨instr, hmem, mem⟩ := written
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
    List.mem_append, List.mem_flatMap]
  refine
    ⟨by
      rw [laws.frameConv_calleeSaved]
      exact callee, .inr ⟨instr, hmem, ?_⟩⟩
  cases instr <;> simp only [defsOf, List.mem_singleton, List.not_mem_nil] at mem <;>
    first
    | ( subst mem
        simp [instrWrittenRegs, locRegs])
    | (exact List.mem_flatMap.mpr ⟨_, mem, by simp [locRegs]⟩)

/-- An instruction that defines a single destination has only the fall-through successor. -/
private theorem successors_of_defs {R : Type} {index : Loc R → Nat} {code : List (Lin.Instr Nat)}
    {pc : Nat} {instr : Lin.Instr (Loc R)} (defs : ∃ d, defsOf instr = [d]) :
    successors code pc (instrIndex index instr) = [pc + 1] := by
  obtain ⟨_, defs⟩ := defs
  cases instr <;>
    first
    | exact StepAt.successors_next trivial
    | (simp [defsOf] at defs)

namespace StepAt

/-- The pattern of `h`'s instruction is at most `t.kit.maxInstrLen sc.fn` instructions long. -/
private theorem pat_le {t : SelTarget} {sc : t.StepCtx} (h : StepAt sc) :
    sc.pat.length ≤ t.kit.maxInstrLen sc.fn :=
  t.kit.maxInstrLen_ge sc.fn h.get h.selected

/-- Every location the instruction reads or writes is one selection accepts. -/
public theorem locOk {t : SelTarget} {sc : t.StepCtx} (h : StepAt sc) {loc : Loc t.Reg}
    (mem : loc ∈ usesOf sc.instr ∨ loc ∈ defsOf sc.instr) : t.kit.locOk sc.fn loc = true :=
  (select_ok h.sel).locs _
    (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨sc.instr, List.mem_of_getElem? h.get, List.mem_append.mpr mem⟩))

/-- An operand the instruction reads holds Lin's word in the machine. -/
public theorem srcValue {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    (op : Lin.Operand (Loc t.Reg)) (mem : ∀ loc, op = .loc loc → loc ∈ usesOf sc.instr) :
    t.srcValue sc.mach ((t.kit.ctxOf sc.fn).src op) = some (op.eval sc.lin.vals) := by
  cases op with
  | loc loc =>
    exact
      h.agrees.live loc
        ((liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).reads loc
          (mem loc rfl))
  | imm _ => rfl

/-- A location the instruction reads or writes is one selection accepts. -/
public theorem dstOk {t : SelTarget} {sc : t.StepCtx} (h : StepAt sc) {dst : Loc t.Reg}
    (mem : dst ∈ usesOf sc.instr ∨ dst ∈ defsOf sc.instr) : t.LocOk (t.frameOf sc.fn) dst := by
  have ok := h.locOk mem
  cases dst <;> simpa [LocOk, SelKit.locOk, frameOf, Frame.layout] using ok

/-- An operand the instruction reads is one selection accepts. -/
public theorem operandOk {t : SelTarget} {sc : t.StepCtx} (h : StepAt sc)
    (op : Lin.Operand (Loc t.Reg)) (mem : ∀ loc, op = .loc loc → loc ∈ usesOf sc.instr) :
    t.OperandOk (t.frameOf sc.fn) op := by
  cases op with
  | loc loc => exact h.dstOk (.inl (mem loc rfl))
  | imm _ => trivial

/-- An operand whose locations the instruction reads is one selection accepts and holds Lin's
word. -/
public theorem operand {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    (op : Lin.Operand (Loc t.Reg)) (mem : operandLocs op ⊆ usesOf sc.instr) :
    t.OperandOk (t.frameOf sc.fn) op ∧
      t.srcValue sc.mach ((t.kit.ctxOf sc.fn).src op) = some (op.eval sc.lin.vals) :=
  have used : ∀ loc, op = .loc loc → loc ∈ usesOf sc.instr := fun loc e =>
    mem (by simp [e, operandLocs])
  ⟨h.operandOk op used, h.srcValue laws op used⟩

/-- Parameters identifying a post-step state, written registers and words, and location to preserve.
This is data. -/
public structure SpotKeptTarget (t : SelTarget) where
  /-- machine state after the run -/
  next : t.State
  /-- registers written by the run -/
  regs : List t.Reg
  /-- frame words written by the run -/
  words : List Nat
  /-- Lin location whose spot is preserved -/
  loc : Loc t.Reg

/-- Evidence that a run from `sc.mach` to `k.next` keeps `k.loc`'s spot untouched. This is
proof-only evidence. -/
public structure SpotKeptEvidence {t : SelTarget} (sc : t.StepCtx) (k : SpotKeptTarget t) :
    Prop where
  /-- the run writes only `k.regs` and `k.words` -/
  writes : t.Writes k.regs k.words sc.mach k.next
  /-- the stack pointer is unchanged -/
  sp : t.regs k.next t.sp = t.regs sc.mach t.sp
  /-- `k.loc` is accepted by selection -/
  ok : t.kit.locOk sc.fn k.loc = true
  /-- if `k.loc` is a register, it keeps its value -/
  notReg : ∀ r, k.loc = .reg r → t.regs k.next r = t.regs sc.mach r
  /-- if `k.loc` is a spill slot, it is apart from every written word -/
  apart :
    ∀ n,
      k.loc = .stack n →
        ∀ w ∈ k.words,
          sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n + t.wordBytes ≤ w ∨
            w + t.wordBytes ≤ sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n

/-- A spot of a live location that the code writes neither as a register nor in a word keeps its
word. -/
public theorem spotKept {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {k : SpotKeptTarget t} (ev : SpotKeptEvidence sc k) :
    t.spotValue k.next ((t.kit.ctxOf sc.fn).spot k.loc) =
      t.spotValue sc.mach ((t.kit.ctxOf sc.fn).spot k.loc) := by
  cases hl : k.loc with
  | reg r => exact ev.notReg r hl
  | stack
    n =>
    have hok : t.kit.locOk sc.fn (.stack n) = true := by
      rw [← hl]
      exact ev.ok
    have := ((locOk_spot laws hok).2.2 n rfl).2
    have := (frame_words (t.frameOf sc.fn)).2.2.2
    have := h.agrees.frameTop
    have := h.agrees.noWrap
    have hfit : sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n < 2 ^ t.wordBits := by
      rw [ctxOf_frame] at *
      omega
    exact
      ev.writes.slot_apart
        ⟨_, ev.sp.trans h.agrees.sp, h.agrees.sp, h.agrees.defined, by
          rw [ctxOf_frame, wordAt_addr _ hfit]
          exact ev.apart n hl⟩

/-- A register live after the instruction holds a value, unless the instruction writes it. -/
public theorem keptHeld {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {dst : Loc t.Reg} (defs : defsOf sc.instr = [dst]) :
    t.KeptHeld (t.kit.ctxOf sc.fn) sc.lin.pc ((t.kit.ctxOf sc.fn).spot dst) sc.mach := by
  intro r keeps
  simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true'] at keeps
  obtain ⟨liveAfter, notDst⟩ := keeps
  have code :
    (t.kit.ctxOf sc.fn).live.code[sc.lin.pc]? = some (instrIndex t.kit.locIndex sc.instr) := by
    simp [ctxOf_live_code, h.get]
  simp only [LiveInfo.liveAfterAt, code, LiveInfo.liveAfter, List.contains_iff_mem,
    List.mem_flatMap] at liveAfter
  obtain ⟨q, succ, live⟩ := liveAfter
  rcases
    (liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).after q succ
      (.reg r) (List.contains_iff_mem.mpr live) with
    isDef | before
  · rw [defs, List.mem_singleton] at isDef
    subst isDef
    simp [SelCtx.spot, Spot.isReg] at notDst
  · have hval := h.agrees.live _ before
    simp only [SelCtx.spot, spotValue] at hval
    simp [hval]

/-- An instruction whose pattern needs the save slots has them in the frame. -/
public theorem saveSlots {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    (needs : t.kit.frameConv.needsSaves sc.instr = true) :
    (t.kit.ctxOf sc.fn).frame.saveSlots = t.kit.saveOrder.length := by
  have : sc.fn.code.any t.kit.frameConv.needsSaves = true :=
    List.any_eq_true.mpr ⟨sc.instr, List.mem_of_getElem? h.get, needs⟩
  simp [SelKit.ctxOf, Frame.layout, this, laws.frameConv_saves]

/-- A straight pattern runs from its start to the next pattern's. -/
private theorem straightRun {t : SelTarget} {sc : t.StepCtx} (h : StepAt sc) {next : t.State}
    (run : t.Straight sc.pat sc.mach next) :
    t.CodeStepsIn sc.instrs sc.frameAt.low sc.frameAt.top sc.pat.length
      (t.patternStart sc.fn sc.lin.pc) sc.mach (t.patternStart sc.fn (sc.lin.pc + 1)) next := by
  rw [h.next]
  exact run.codeSteps ⟨h.at_, h.agrees.spIn⟩

/-! ## Effect Class 1: Pure definitions (`mov`, `bin`, `frameAddr`, `load`, `loadIdx`) -/

/-- Evidence that a pattern writing `regs` and `words` preserves the stack pointer and writes only
registers and words allowed by `RegOk` and `WordOk`. This is proof-only evidence. -/
private structure StepDoneWith (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat)
    (base : BitVec t.wordBits) (dst : Spot t.Reg) (state next : t.State) (regs : List t.Reg)
    (words : List Nat) : Prop where
  /-- only `regs` and `words` were written -/
  writes : t.Writes regs words state next
  /-- the stack pointer is unchanged -/
  sp : t.regs next t.sp = t.regs state t.sp
  /-- every written register is allowed by `RegOk` -/
  regOk : ∀ r ∈ regs, t.RegOk ctx pc dst state next r
  /-- every written word is allowed by `WordOk` -/
  wordOk : ∀ w ∈ words, t.WordOk ctx.frame base dst w

/-- Evidence for a pattern that defines one destination `dst` to `value` and falls through. This is
proof-only evidence. -/
private structure DefRun {t : SelTarget} (sc : t.StepCtx) (dst : Loc t.Reg)
    (value : BitVec t.wordBits) (next : t.State) (steps : Nat) : Prop where
  /-- the instruction defines exactly `[dst]` -/
  defs : defsOf sc.instr = [dst]
  /-- the pattern executes in at most `sc.pat.length` steps -/
  le : steps ≤ sc.pat.length
  /-- `stepCode` reaches the next pattern in `next` -/
  run :
    t.CodeStepsIn sc.instrs sc.frameAt.low sc.frameAt.top steps (t.patternStart sc.fn sc.lin.pc)
      sc.mach (t.patternStart sc.fn (sc.lin.pc + 1)) next
  /-- the pattern writes only allowed registers and frame words -/
  done :
    ∃ regs words,
      StepDoneWith t (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp ((t.kit.ctxOf sc.fn).spot dst)
        sc.mach next regs words
  /-- `dst`'s spot holds `value` in `next` -/
  holds : t.spotValue next ((t.kit.ctxOf sc.fn).spot dst) = some value

/-- A `DefRun` yields `PrivateWrites` for a single-definition instruction. -/
private theorem defRun_privateWrites {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx}
    (h : StepAt sc) :
    ∀ {dst value next steps},
      DefRun sc dst value next steps →
        t.PrivateWrites (t.kit.ctxOf sc.fn) sc.frameAt sc.mach next := by
  intro dst value next steps defR
  obtain ⟨regs, words, d⟩ := defR.done
  have dstOk := h.locOk (loc := dst) (.inr (by simp [defR.defs]))
  have hwb : (t.frameOf sc.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have fw := frame_words (t.frameOf sc.fn)
  simp only [hwb] at fw
  refine ⟨⟨regs, words, d.writes, fun r hr isCallee => ?_, fun w hw => ?_⟩, d.sp⟩
  · have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r isCallee)
    rcases d.regOk r hr with h' | h' | h' | h' | h'
    · have hmem : Loc.reg r ∈ defsOf sc.instr := by
        rw [defR.defs, List.mem_singleton, mem_spotRegs_spot h']
      refine .inl ?_
      rw [ctxOf_frame]
      exact defs_saved laws ⟨sc.instr, List.mem_of_getElem? h.get, hmem⟩ isCallee
    · exact absurd h' alloc.2
    · exact absurd h'.1 alloc.1
    · exact absurd isCallee h'.2
    · exact .inr h'
  · rcases d.wordOk w hw with hw | ⟨i, lt, rfl⟩
    · cases hdst : dst with
      | reg _ => simp [hdst, SelCtx.spot, spotWords] at hw
      | stack
        n =>
        simp only [hdst, SelCtx.spot, spotWords, List.mem_singleton, ctxOf_frame] at hw
        have hbelow := ((locOk_spot laws dstOk).2.2 n hdst).2
        unfold FrameAt.Private
        rw [ctxOf_frame]
        omega
    · rw [ctxOf_frame] at lt ⊢
      have hbelow := fw.2.2.1 i lt
      unfold FrameAt.Private
      omega

/-- A pattern that writes one destination simulates Lin's step falling through with `dst` updated
to `value`. -/
private theorem reachesDef {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc) :
    ∀ {dst value next steps},
      DefRun sc dst value next steps →
        t.Reaches sc.fn sc.instrs sc.frameAt sc.lin (setNext sc.lin dst value) sc.mach := by
  intro dst value next steps defR
  obtain ⟨regs, words, d⟩ := defR.done
  have ok := select_ok h.sel
  have hwb : (t.frameOf sc.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have fw := frame_words (t.frameOf sc.fn)
  simp only [hwb] at fw
  have succ :
    sc.lin.pc + 1 ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) := by
    rw [successors_of_defs ⟨dst, defR.defs⟩]
    simp
  refine
    ⟨next, steps, Nat.le_trans defR.le h.pat_le, defR.run,
      h.agrees.of_writes (ps :=
        ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, setNext sc.lin dst value, sc.mach, next⟩)
        ⟨defRun_privateWrites laws h defR, rfl, rfl, fun loc live => ?_⟩⟩
  by_cases isDst : loc = dst
  · subst isDst
    simpa [setNext, Lin.setVal] using defR.holds
  have before :=
    ((liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) ok h.get).after _ succ loc
          live).resolve_left
      (by simp [defR.defs, isDst])
  have locOk := live_locOk laws ok before
  simp only [setNext, Lin.setVal, isDst, ite_false]
  rw [← h.agrees.live loc before]
  refine
    h.spotKept laws (k := ⟨next, regs, words, loc⟩)
      { writes := d.writes, sp := d.sp, ok := locOk, notReg := fun r e => ?_,
        apart := fun n e w hw => ?_ }
  · subst e
    refine Classical.byContradiction fun changed => ?_
    have hr : r ∈ regs := Classical.byContradiction fun hr => changed (d.writes.regs r hr)
    have notIn := (locOk_spot laws locOk).2.1 r rfl
    rcases d.regOk r hr with h' | h' | h' | h' | h'
    · exact absurd (mem_spotRegs_spot h') isDst
    · exact notIn.1 h'
    · exact notIn.2 h'.1
    · have hlive := liveAfterAt_of_succ ⟨h.get, succ, live⟩
      rw [show t.kit.locIndex (.reg r) = (t.kit.ctxOf sc.fn).regNum r from rfl, h'.1] at hlive
      cases hlive
    · exact changed h'
  · subst e
    rcases d.wordOk w hw with hw | ⟨i, lt, rfl⟩
    · cases hdst : dst with
      | reg _ => simp [hdst, SelCtx.spot, spotWords] at hw
      | stack
        n' =>
        simp only [hdst, SelCtx.spot, spotWords, List.mem_singleton, ctxOf_frame] at hw
        have hapart := fw.2.1 n n' (fun e => isDst (by rw [hdst, e]))
        omega
    · rw [ctxOf_frame] at lt ⊢
      have hapart := (fw.1 i n).resolve_right (by omega)
      omega

/-- A `PatDone` witness unpacks directly into the `StepDoneWith` footprint of `DefRun`. -/
private theorem patDone_stepDone {t : SelTarget} {sc : t.StepCtx} {dst : Loc t.Reg} {next : t.State}
    (p :
      t.PatDone (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp ((t.kit.ctxOf sc.fn).spot dst) sc.mach
        next) :
    ∃ regs words,
      StepDoneWith t (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp ((t.kit.ctxOf sc.fn).spot dst)
        sc.mach next regs words :=
  let ⟨regs, words, d⟩ := p
  ⟨regs, words, d.1, d.1.regs _ d.2.1, d.2.2.1, d.2.2.2⟩

/-! ## Effect Class 2: Memory stores (`store`, `storeIdx`) -/

/-- Evidence for a store pattern mirroring a Lin memory store. This is proof-only evidence. -/
private structure StoreAtReq {t : SelTarget} (sc : t.StepCtx) (width : Width) (addr : Nat)
    (value : BitVec t.wordBits) (linMem : Memory) : Prop where
  /-- the instruction defines no Lin locations -/
  defs : defsOf sc.instr = []
  /-- the instruction falls through to `pc + 1` -/
  succ :
    sc.lin.pc + 1 ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr)
  /-- the Lin store produces `linMem` -/
  store : storeWord sc.lin.mem width.bytes addr value = some linMem
  /-- the pattern runs straight, writes `machMem`, leaves bytes defined, and writes only scratch
  registers -/
  runs :
    ∀ machMem,
      storeWord (t.mem sc.mach) width.bytes addr value = some machMem →
        ∃ next,
          t.Straight sc.pat sc.mach next ∧
            t.mem next = machMem ∧
            (∀ a, t.undef next a = false) ∧
            ∃ regs, t.RegWrites regs sc.mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- A pattern that writes memory as a fall-through Lin store does, modifying only scratch
registers, simulates its step. -/
private theorem reachesStore {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc) :
    ∀ {width addr value linMem},
      StoreAtReq sc width addr value linMem →
        t.Reaches sc.fn sc.instrs sc.frameAt sc.lin
          { sc.lin with
            pc := sc.lin.pc + 1, mem := linMem }
          sc.mach := by
  intro width addr value linMem req
  let lin' : Lin.State (Loc t.Reg) t.wordBits :=
    { sc.lin with
      pc := sc.lin.pc + 1, mem := linMem }
  obtain ⟨machMem, storeRes⟩ :=
    h.agrees.of_linStore (s :=
      ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, lin', sc.mach, width.bytes, addr, value⟩) req.store
  obtain ⟨next, hnext⟩ := req.runs machMem storeRes.machStore
  obtain ⟨regs, writes, scratch⟩ := hnext.2.2.2
  refine
    ⟨next, sc.pat.length, h.pat_le, h.straightRun hnext.1,
      storeRes.agrees next
        { memEq := hnext.2.1
          regWrites :=
            ⟨regs, writes, fun r hr callee =>
              (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2 (scratch r hr)⟩
          sp := hnext.1.sp, defined := hnext.2.2.1, worldEq := rfl
          live := fun loc live => by
            have before :=
              ((liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).after _
                    req.succ loc live).resolve_left
                (by simp [req.defs])
            have ok := live_locOk laws (select_ok h.sel) before
            rw [← h.agrees.live loc before]
            cases loc with
            | reg r =>
              exact writes.regs r fun hr => ((locOk_spot laws ok).2.1 r rfl).1 (scratch r hr)
            | stack n =>
              have spill := ((locOk_spot laws ok).2.2 n rfl).2
              dsimp only at spill
              have := (frame_words (t.frameOf sc.fn)).2.2.2
              have frameTop := h.agrees.frameTop
              have := h.agrees.noWrap
              have hfit :
                sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n < 2 ^ t.wordBits := by
                rw [ctxOf_frame] at frameTop
                omega
              simp only [SelCtx.spot, ctxOf_frame, spotValue, hnext.1.sp.trans h.agrees.sp,
                h.agrees.sp, Option.bind_some, wordAt, wordAt_addr sc.frameAt.sp hfit]
              refine
                load8_congr
                  (by
                    rw [hnext.2.1, (storeWord_some.mp storeRes.machStore).2]
                    rfl)
                  (fun i lt => by
                    rw [hnext.2.1]
                    exact
                      storeRes.hiddenKept _
                        (FrameAt.private_byte (w :=
                            sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n)
                            ⟨⟨by omega, by
                                rw [ctxOf_frame]
                                omega⟩,
                              by omega, by omega, frameTop, h.agrees.stackWritable.1⟩).2.1)
                  (fun _ _ => by simp [hnext.2.2.1, h.agrees.defined]) }⟩

/-! ## Effect Class 3: Control flow (`label`, `tick`, `jmp`, `jnz`, `jcmp`) -/

/-- Evidence for a control-flow pattern that defines no Lin location and writes only scratch
registers. This is proof-only evidence. -/
private structure FlowRun {t : SelTarget} (sc : t.StepCtx) (lin' : Lin.State (Loc t.Reg) t.wordBits)
    (next : t.State) (steps : Nat) : Prop where
  /-- the instruction defines no Lin locations -/
  noDefs : defsOf sc.instr = []
  /-- `lin'.pc` is a control-flow successor of `sc.lin.pc` -/
  succ :
    lin'.pc ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr)
  /-- Lin's values, memory, and world are unchanged -/
  same : lin'.vals = sc.lin.vals ∧ lin'.mem = sc.lin.mem ∧ lin'.world = sc.lin.world
  /-- the pattern executes in at most `sc.pat.length` steps -/
  le : steps ≤ sc.pat.length
  /-- `stepCode` reaches `patternStart sc.fn lin'.pc` in `next` -/
  run :
    t.CodeStepsIn sc.instrs sc.frameAt.low sc.frameAt.top steps (t.patternStart sc.fn sc.lin.pc)
      sc.mach (t.patternStart sc.fn lin'.pc) next
  /-- only scratch registers were written and no memory -/
  writes : ∃ regs, t.Writes regs [] sc.mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- the stack pointer is unchanged -/
  sp : t.regs next t.sp = t.regs sc.mach t.sp

/-- A pattern that writes only scratch registers keeps agreement across a Lin step that defines no
location and moves to a control-flow successor. -/
private theorem reachesFlow {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc) :
    ∀ {lin' next steps},
      FlowRun sc lin' next steps → t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro lin' next steps flow
  obtain ⟨regs, writes, scratch⟩ := flow.writes
  refine
    ⟨next, steps, Nat.le_trans flow.le h.pat_le, flow.run,
      h.agrees.of_writes (ps := ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, lin', sc.mach, next⟩) ?_⟩
  refine
    { writes :=
        ⟨⟨regs, [], writes, fun r hr callee =>
            absurd (scratch r hr) (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2, by
            simp⟩,
          flow.sp⟩
      memEq := flow.same.2.1
      worldEq := flow.same.2.2
      live := fun loc live => by
        have before :=
          ((liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).after _
                flow.succ loc live).resolve_left
            (by simp [flow.noDefs])
        have ok := live_locOk laws (select_ok h.sel) before
        rw [flow.same.1,
          h.spotKept laws (k := ⟨next, regs, [], loc⟩)
            { writes, sp := flow.sp, ok
              notReg := fun r e =>
                writes.regs r fun hr => ((locOk_spot laws ok).2.1 r e).1 (scratch r hr)
              apart := by simp },
          h.agrees.live loc before] }

/-- Decomposition and proof of a jump or conditional branch pattern into its straight prefix and
trailing branch instruction. This is a mix: `pre`, `branch`, and `next` are data, and the remaining
fields are proof-only evidence. -/
private structure CondRun {t : SelTarget} (sc : t.StepCtx) (label nextPc : Nat) (taken : Bool) where
  /-- straight prefix instructions before the branch -/
  pre : List t.Instr
  /-- trailing jump or conditional branch instruction -/
  branch : t.Instr
  /-- machine state after running `pre` -/
  next : t.State
  /-- `sc.instr` is a jump or conditional branch to `label` -/
  jumps :
    (sc.instr = .jmp label ∧ taken) ∨
      (∃ c, sc.instr = .jnz c label) ∨ ∃ cmp lhs rhs, sc.instr = .jcmp cmp lhs rhs label
  /-- the pattern splits into `pre ++ [branch]` -/
  patEq : sc.pat = pre ++ [branch]
  /-- the prefix runs straight from `sc.mach` to `next` -/
  run : t.Straight pre sc.mach next
  /-- the trailing instruction jumps or branches to `label` with outcome `taken` -/
  ctl :
    (∃ holds, t.ctl branch = .branch holds label ∧ holds next = some taken) ∨
      (t.ctl branch = .jump label ∧ taken)
  /-- the prefix writes only scratch registers and no memory -/
  writes : ∃ regs, t.Writes regs [] sc.mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- Lin's next PC `nextPc` matches `taken` -/
  target : if taken then Lin.findLabel sc.fn.code label = some nextPc else nextPc = sc.lin.pc + 1

/-- A jump or conditional branch pattern whose straight prefix writes only scratch registers and
whose trailing branch agrees with Lin simulates Lin's branch. -/
private theorem reachesBranch {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx}
    (h : StepAt sc) :
    ∀ {label nextPc taken},
      CondRun sc label nextPc taken →
        t.Reaches sc.fn sc.instrs sc.frameAt sc.lin { sc.lin with pc := nextPc } sc.mach := by
  intro label nextPc taken cr
  have shape :
    label ∈ SelKit.instrLabels sc.instr ∧
      defsOf sc.instr = [] ∧
      (Lin.findLabel (t.kit.ctxOf sc.fn).live.code label).toList ⊆
        successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) ∧
      (¬taken →
        sc.lin.pc + 1 ∈
          successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc
            (instrIndex t.kit.locIndex sc.instr)) := by
    rcases cr.jumps with ⟨e, htaken⟩ | ⟨c, e⟩ | ⟨cmp, lhs, rhs, e⟩ <;>
      simp [e, SelKit.instrLabels, defsOf, successors, instrIndex]
    exact fun hnot => by cases htaken.symm.trans hnot
  have patAt := h.at_
  rw [cr.patEq] at patAt
  have parts := PieceAt.append patAt
  have atBranch : sc.instrs[t.patternStart sc.fn sc.lin.pc + cr.pre.length]? = some cr.branch := by
    simpa using parts.2 0 (by simp)
  have hnext := h.next
  rw [cr.patEq] at hnext
  simp only [List.length_append, List.length_singleton] at hnext
  have ⟨branchStep, succ⟩ :
    t.stepCode sc.instrs (t.patternStart sc.fn sc.lin.pc + cr.pre.length) cr.next =
        some { pc := t.patternStart sc.fn nextPc, state := cr.next } ∧
      nextPc ∈
        successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) :=
    by
    have target := cr.target
    have ctl := cr.ctl
    rcases Bool.eq_false_or_eq_true taken with ht | ht <;>
      simp only [ht, ite_true, Bool.false_eq_true, ite_false] at target ctl
    · have found :=
        labelIndex_lin tp.laws tp.patterns (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩)
          ⟨h.sel, ⟨sc.instr, h.get, shape.1⟩, target⟩
      refine ⟨?_, shape.2.2.1 (by simp [ctxOf_live_code, findLabel_instrIndex, target])⟩
      rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨ctl, -⟩ <;> simp [stepCode, *]
    · rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨-, ⟨⟩⟩
      exact
        ⟨by simp [stepCode, atBranch, ctl, holdsEq, target, hnext, Nat.add_assoc], by
          simpa [target] using shape.2.2.2 (by simp [ht])⟩
  exact
    h.reachesFlow tp.laws
      { noDefs := shape.2.1, succ, same := ⟨rfl, rfl, rfl⟩
        le := by
          rw [cr.patEq]
          simp
          omega
        run :=
          (cr.run.codeSteps ⟨parts.1, h.agrees.spIn⟩).trans
            (CodeStepsIn.single (h.agrees.spIn.of_sp cr.run.sp) branchStep)
        writes := cr.writes, sp := cr.run.sp }

/-- Preconditions for simulating a fall-through Lin step whose selected pattern is empty. This is
proof-only evidence. -/
private structure NoopRun {t : SelTarget} (sc : t.StepCtx) : Prop where
  /-- the selected pattern is empty -/
  empty : sc.pat = []
  /-- the instruction defines no Lin locations -/
  noDefs : defsOf sc.instr = []
  /-- `sc.lin.pc + 1` is a control-flow successor -/
  succ :
    sc.lin.pc + 1 ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr)

/-- An empty pattern simulates a Lin step that defines nothing, keeps values, memory, and world
unchanged, and falls through to `pc + 1`. -/
private theorem reachesNoop {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {cost : Nat} (req : NoopRun sc) :
    t.Reaches sc.fn sc.instrs sc.frameAt sc.lin
      { sc.lin with
        pc := sc.lin.pc + 1, cost }
      sc.mach :=
  h.reachesFlow laws
    { noDefs := req.noDefs
      succ := req.succ
      same := ⟨rfl, rfl, rfl⟩
      le := Nat.zero_le _
      run := by
        have hnext := h.next
        simp only [req.empty, List.length_nil, Nat.add_zero] at hnext
        rw [hnext]
        exact .refl _ _
      writes := ⟨[], .refl _, by simp⟩
      sp := rfl }

end StepAt

/-! ## Three-class dispatch and `selectStep` -/

/-- Whether a Lin instruction neither calls nor returns, so its pattern runs in `stepCode`. -/
@[expose]
public def instrStraight {L : Type} : Lin.Instr L → Bool
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .label _ | .jmp _ | .jnz .. | .jcmp .. | .tick _ => true
  | .call .. | .syscall .. | .ret _ => false

/-- A running `Lin.State.next` step fixes the successor state. -/
private theorem running_of_next {L : Type} {wordBits : Nat} {lin lin' : Lin.State L wordBits}
    {vals : L → Word wordBits} (e : some (lin.next vals) = some (.running lin')) :
    lin' =
      { lin with
        pc := lin.pc + 1, vals } := by
  simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at e
  exact e.symm

/-- A running mapped Lin step exposes its underlying value and successor state. -/
private theorem running_of_map {α L : Type} {wordBits : Nat} {o : Option α}
    {f : α → Lin.State L wordBits} {lin' : Lin.State L wordBits}
    (e : o.map (fun x => Lin.Config.running (f x)) = some (.running lin')) :
    ∃ x, o = some x ∧ lin' = f x := by
  obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp e
  cases h
  exact ⟨x, hx, rfl⟩

/-- A running conditional branch step determines the target PC and successor state. -/
private theorem running_of_branch {t : SelTarget} {sc : t.StepCtx}
    {lin' : Lin.State (Loc t.Reg) t.wordBits} {l : Nat} (taken : Bool)
    (e :
      (if taken then Lin.State.jump sc.fn.code sc.lin l else some (sc.lin.next sc.lin.vals)) =
        some (.running lin')) :
    ∃ q,
      (if taken then Lin.findLabel sc.fn.code l = some q else q = sc.lin.pc + 1) ∧
        lin' = { sc.lin with pc := q } := by
  cases taken <;> simp only [Bool.false_eq_true, ↓reduceIte, Lin.State.jump] at e ⊢
  · exact ⟨sc.lin.pc + 1, rfl, running_of_next e⟩
  · exact running_of_map e

/-- Running Lin step from `sc.lin` to `lin'` under a setting whose `dataAddr` matches the frame's
data block. This is a mix: `setting` is data, and `dataAddr` and `step` are proof-only evidence. -/
private structure LinStepAt {t : SelTarget} (sc : t.StepCtx)
    (lin' : Lin.State (Loc t.Reg) t.wordBits) where
  /-- execution setting used by Lin -/
  setting : Lin.Setting (Loc t.Reg) t.wordBits
  /-- `setting.dataAddr` matches the frame data block -/
  dataAddr :
    setting.dataAddr = sc.frameAt.top - (t.frameOf sc.fn).stackBytes + (t.frameOf sc.fn).dataOffset
  /-- Lin steps from `sc.lin` to `lin'` -/
  step : Lin.step setting sc.fn.code sc.lin = some (.running lin')

/-- A `bin` instruction simulates Lin's step via `StepAt.reachesDef` and `CodeStepsIn.lift`. -/
private theorem step_bin {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .bin .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  cases hinstr : sc.instr with
  | bin dst op lhs rhs =>
    have hstep := ls.step
    rw [Backend.step_bin _ (by simpa [hinstr] using h.get)] at hstep
    rw [running_of_next hstep]
    have selected := h.selected
    simp only [hinstr, SelKit.selectInstr, Except.ok.injEq] at selected
    have hdefs : defsOf sc.instr = [dst] := by simp [hinstr, defsOf]
    have x := h.operand tp.laws lhs (by simp [hinstr, usesOf])
    have y := h.operand tp.laws rhs (by simp [hinstr, usesOf])
    have hsaves :
      t.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
        (t.kit.ctxOf sc.fn).frame.saveSlots = t.kit.saveOrder.length := by
      rw [← hinstr]
      exact h.saveSlots tp.laws
    obtain ⟨steps, next, hnext⟩ :=
      tp.patterns.bin_runs (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp sc.mach dst op lhs rhs _ _
        h.agrees.inBody (h.dstOk (.inr (by simp [hdefs]))) x.1 y.1 x.2 y.2
        (h.keptHeld tp.laws hdefs) hsaves tp.laws.frameConv_wordBytes
    have run := hnext.2.1
    rw [selected] at run
    have hnotLabel : ∀ l, sc.instr ≠ .label l := fun _ e => by
      rw [hinstr] at e
      cases e
    have lifted :=
      (run.lift
            ⟨h.at_, fun l k first =>
              pattern_labels tp.laws tp.patterns (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩)
                ⟨h.sel, sc.instr, sc.pat, h.get, hnotLabel, h.selected, first⟩⟩).widen
        (low' := sc.frameAt.low) (high' := sc.frameAt.top)
        ⟨h.agrees.stackWritable.1, by
          have := h.agrees.frameTop
          omega⟩
    rw [Nat.add_zero, ← h.next] at lifted
    exact
      h.reachesDef tp.laws
        { defs := hdefs
          le := by
            rw [← selected]
            exact hnext.1
          run := lifted
          done := StepAt.patDone_stepDone hnext.2.2.2.2
          holds := hnext.2.2.2.1 }
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- A `mov` instruction simulates Lin's step via `StepAt.reachesDef`. -/
private theorem step_mov {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .mov .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  cases hinstr : sc.instr with
  | mov dst src =>
    have hstep := ls.step
    rw [Backend.step_mov _ (by simpa [hinstr] using h.get)] at hstep
    rw [running_of_next hstep]
    have selected :
      t.kit.moveTo ((t.kit.ctxOf sc.fn).spot dst) ((t.kit.ctxOf sc.fn).src src) = sc.pat := by
      simpa [hinstr, SelKit.selectInstr] using h.selected
    have hdefs : defsOf sc.instr = [dst] := by simp [hinstr, defsOf]
    obtain ⟨next, hnext⟩ :=
      tp.patterns.moveTo_runs sc.frameAt.sp (t.frameOf sc.fn).stackBytes sc.mach
        ((t.kit.ctxOf sc.fn).spot dst) ((t.kit.ctxOf sc.fn).src src) (src.eval sc.lin.vals)
        h.agrees.inBody (locOk_spot tp.laws (h.locOk (.inr (by simp [hdefs])))).1
        (fun r e hs => by
          rcases src with (r' | n) | _ <;> simp [SelCtx.src, SelCtx.spot] at e
          subst e
          exact
            absurd hs
              ((locOk_spot tp.laws (h.locOk (.inl (by simp [hinstr, usesOf, operandLocs])))).2.1 _
                  rfl).1)
        (h.srcValue tp.laws src fun loc e => by simp [hinstr, usesOf, e, operandLocs])
    have run := hnext.1
    obtain ⟨regs, writes, which⟩ := hnext.2.2
    rw [selected] at run
    refine
      h.reachesDef tp.laws
        { defs := hdefs, le := Nat.le_refl _, run := h.straightRun run, holds := hnext.2.1
          done := ⟨regs, _, writes, run.sp, fun r hr => ?_, fun _ hw => .inl hw⟩ }
    rcases which r hr with h' | ⟨rfl, -⟩ | ⟨h', -⟩
    · exact .inl h'
    · exact .inr (.inl tp.laws.moveScratch_scratch)
    · exact .inr (.inl h')
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- A conditional `jnz` instruction simulates Lin's step via `reachesNoop` and `reachesBranch`. -/
private theorem step_jnz {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .jnz .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  cases hinstr : sc.instr with
  | jnz cond l =>
    have hstep := ls.step
    rw [Backend.step_jnz _ (by simpa [hinstr] using h.get)] at hstep
    have htaken : (cond.eval sc.lin.vals ≠ 0) ↔ (cond.eval sc.lin.vals != 0) = true := by simp
    obtain ⟨q, target, rfl⟩ :=
      running_of_branch (sc := sc) (cond.eval sc.lin.vals != 0) (by simpa [htaken] using hstep)
    have selected := h.selected
    cases cond with
    | imm value =>
      simp only [hinstr, SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
      have word : (BitVec.ofNat t.wordBits value = 0) ↔ wordOf value t.wordBits = 0 := by
        simp [BitVec.toNat_eq, wordOf]
      split at selected
      · rename_i zero
        have hzero : wordOf value t.wordBits = 0 := by
          rw [← tp.laws.wordBits_kit]
          exact zero
        have hq : q = sc.lin.pc + 1 := by simpa [Lin.Operand.eval, word.mpr hzero] using target
        rw [hq]
        exact
          h.reachesNoop tp.laws
            ⟨selected.symm, by simp [hinstr, defsOf], by simp [hinstr, successors, instrIndex]⟩
      · rename_i nonzero
        have nz : ¬BitVec.ofNat t.wordBits value = 0 := fun e => by
          have hzero := word.mp e
          rw [← tp.laws.wordBits_kit] at hzero
          exact nonzero hzero
        exact
          h.reachesBranch tp
            ⟨[], t.kit.jmp l, sc.mach, .inr (.inl ⟨_, hinstr⟩), selected.symm, .nil _,
              .inr ⟨tp.laws.ctl_jmp _, rfl⟩, ⟨[], .refl _, by simp⟩, by
              simp only [Lin.Operand.eval, bne_iff_ne, ne_eq, nz, not_false_eq_true,
                ite_true] at target
              simpa using target⟩
    | loc loc =>
      simp only [hinstr, SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
      have used : loc ∈ usesOf sc.instr := by simp [hinstr, usesOf, operandLocs]
      match
        tp.patterns.jnz_runs (t.kit.ctxOf sc.fn) sc.frameAt.sp sc.mach loc l _ h.agrees.inBody
          (h.dstOk (.inl used))
          (h.agrees.live loc
            ((liveAt tp.laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).reads
              loc used)) with
      | ⟨pre, branch, holds, mid, hcode, hholds, hrunPre, hwrites, hstepPre⟩ =>
        exact
          h.reachesBranch tp
            ⟨pre, branch, mid, .inr (.inl ⟨_, hinstr⟩), selected.symm.trans hcode, hrunPre,
              .inl ⟨holds, hholds, hwrites⟩, hstepPre, target⟩
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- Pure-definition instructions with straight `PatDone` patterns (`frameAddr`, `load`, and
`loadIdx`) simulate Lin's step via `StepAt.reachesDef`. -/
private theorem step_pureDef_straight {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx}
    (h : StepAt sc) {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .frameAddr .. | .load .. | .loadIdx .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  have hstep := ls.step
  cases hinstr : sc.instr with
  | frameAddr dst
    offset =>
    rw [Backend.step_frameAddr _ (by simpa [hinstr] using h.get)] at hstep
    rw [running_of_next hstep, ls.dataAddr]
    have hdefs : defsOf sc.instr = [dst] := by simp [hinstr, defsOf]
    obtain ⟨next, hnext⟩ :=
      tp.patterns.frameAddr_runs (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp sc.mach dst _ sc.pat
        (by simpa [hinstr, SelKit.selectInstr] using h.selected) h.agrees.inBody
        (h.dstOk (.inr (by simp [hdefs])))
    have frameTop := h.agrees.frameTop
    have haddr :
      sc.frameAt.sp.toNat + ((t.kit.ctxOf sc.fn).frame.dataOffset + offset) =
        sc.frameAt.top - (t.frameOf sc.fn).stackBytes + (t.frameOf sc.fn).dataOffset + offset := by
      rw [ctxOf_frame] at *
      omega
    exact
      h.reachesDef tp.laws
        ⟨hdefs, Nat.le_refl _, h.straightRun hnext.1, StepAt.patDone_stepDone hnext.2.2, by
          rw [← haddr]
          exact hnext.2.1⟩
  | load dst width addr
    offset =>
    rw [Backend.step_load _ (by simpa [hinstr] using h.get)] at hstep
    obtain ⟨v, f, rfl⟩ := running_of_map hstep
    have hdefs : defsOf sc.instr = [dst] := by simp [hinstr, defsOf]
    have a := h.operand tp.laws addr (by simp [hinstr, usesOf])
    obtain ⟨next, hnext⟩ :=
      tp.patterns.load_runs (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp sc.mach dst width addr
        offset sc.pat _ v (by simpa [hinstr, SelKit.selectInstr] using h.selected) h.agrees.inBody
        (h.dstOk (.inr (by simp [hdefs]))) a.1 a.2 (MemView.loadWord_eq h.agrees.mem f)
    exact
      h.reachesDef tp.laws
        ⟨hdefs, Nat.le_refl _, h.straightRun hnext.1, StepAt.patDone_stepDone hnext.2.2, hnext.2.1⟩
  | loadIdx dst width base idx scale
    offset =>
    rw [Backend.step_loadIdx _ (by simpa [hinstr] using h.get)] at hstep
    obtain ⟨v, f, rfl⟩ := running_of_map hstep
    have hdefs : defsOf sc.instr = [dst] := by simp [hinstr, defsOf]
    have x := h.operand tp.laws base (by simp [hinstr, usesOf])
    have y := h.operand tp.laws idx (by simp [hinstr, usesOf])
    obtain ⟨next, hnext⟩ :=
      tp.patterns.loadIdx_runs (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp sc.mach dst width base
        idx scale offset sc.pat _ _ v (by simpa [hinstr, SelKit.selectInstr] using h.selected)
        h.agrees.inBody (h.dstOk (.inr (by simp [hdefs]))) x.1 y.1 x.2 y.2
        (MemView.loadWord_eq h.agrees.mem f)
    exact
      h.reachesDef tp.laws
        ⟨hdefs, Nat.le_refl _, h.straightRun hnext.1, StepAt.patDone_stepDone hnext.2.2, hnext.2.1⟩
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- A conditional `jcmp` instruction simulates Lin's step via `reachesBranch`. -/
private theorem step_jcmp {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .jcmp .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  cases hinstr : sc.instr with
  | jcmp cmp lhs rhs l =>
    have hstep := ls.step
    rw [Backend.step_jcmp _ (by simpa [hinstr] using h.get)] at hstep
    obtain ⟨q, target, rfl⟩ :=
      running_of_branch (sc := sc) (cmp.eval (lhs.eval sc.lin.vals) (rhs.eval sc.lin.vals)) hstep
    have x := h.operand tp.laws lhs (by simp [hinstr, usesOf])
    have y := h.operand tp.laws rhs (by simp [hinstr, usesOf])
    match
      tp.patterns.jcmp_runs (t.kit.ctxOf sc.fn) sc.frameAt.sp sc.mach cmp lhs rhs l _ _
        h.agrees.inBody x.1 y.1 x.2 y.2 with
    | ⟨pre, branch, holds, mid, hcode, hholds, hrunPre, hwrites, hstepPre⟩ =>
      exact
        h.reachesBranch tp
          ⟨pre, branch, mid, .inr (.inr ⟨_, _, _, hinstr⟩), by
            rw [← hcode]
            simpa [hinstr, SelKit.selectInstr] using h.selected.symm, hrunPre,
            .inl ⟨holds, hholds, hwrites⟩, hstepPre, target⟩
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- Control-flow instructions (`label`, `tick`, `jmp`, `jnz`, and `jcmp`) simulate Lin's step via
`reachesFlow`, `reachesNoop`, and `reachesBranch`. -/
private theorem step_ctrlFlow {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (ls : LinStepAt sc lin') :
    (match sc.instr with
      | .label _ | .tick _ | .jmp _ | .jnz .. | .jcmp .. => True
      | _ => False) →
      t.Reaches sc.fn sc.instrs sc.frameAt sc.lin lin' sc.mach := by
  intro hkind
  have hstep := ls.step
  cases hinstr : sc.instr with
  | label l =>
    rw [Backend.step_label _ (by simpa [hinstr] using h.get)] at hstep
    rw [running_of_next hstep]
    have selected : [t.kit.label l] = sc.pat := by
      simpa [hinstr, SelKit.selectInstr] using h.selected
    exact
      h.reachesFlow tp.laws (steps := 1)
        { noDefs := by simp [hinstr, defsOf]
          succ := by simp [hinstr, StepAt.successors_next (instr := Lin.Instr.label l) trivial]
          same := ⟨rfl, rfl, rfl⟩, le := by simp [← selected]
          run := by
            rw [h.next, ← selected]
            exact
              CodeStepsIn.single h.agrees.spIn
                (by
                  simp [stepCode,
                    show sc.instrs[t.patternStart sc.fn sc.lin.pc]? = some (t.kit.label l) by
                        simpa [← selected] using h.at_ 0 (by simp [← selected]),
                    tp.laws.ctl_label])
          writes := ⟨[], .refl _, by simp⟩, sp := rfl }
  | tick
    n =>
    rw [Backend.step_tick _ (by simpa [hinstr] using h.get), Option.some.injEq,
      Lin.Config.running.injEq] at hstep
    rw [← hstep]
    exact
      h.reachesNoop tp.laws
        ⟨by simpa [hinstr, SelKit.selectInstr] using h.selected.symm, by simp [hinstr, defsOf], by
          simp [hinstr, StepAt.successors_next (instr := Lin.Instr.tick n) trivial]⟩
  | jmp l =>
    rw [Backend.step_jmp _ (by simpa [hinstr] using h.get)] at hstep
    obtain ⟨q, found, rfl⟩ := running_of_map hstep
    exact
      h.reachesBranch tp
        ⟨[], t.kit.jmp l, sc.mach, .inl ⟨hinstr, rfl⟩, by
          simpa [hinstr, SelKit.selectInstr] using h.selected.symm, .nil _,
          .inr ⟨tp.laws.ctl_jmp _, rfl⟩, ⟨[], .refl _, by simp⟩, by simpa using found⟩
  | jnz => exact step_jnz tp h ls (by simp [hinstr])
  | jcmp => exact step_jcmp tp h ls (by simp [hinstr])
  | _ =>
    rw [hinstr] at hkind
    exact False.elim hkind

/-- Parameters of a single non-call, non-return Lin step from an agreeing state of a selected
image. This is data. -/
public structure StraightStepCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the step -/
  mach : t.State

/-- Evidence that Lin takes one straight-line or branching step from an agreeing state of a
selected image, excluding calls, syscalls, and returns. This is proof-only evidence. -/
public structure StraightStepAt (t : SelTarget) (c : t.StraightStepCtx) : Prop where
  /-- the function is selected -/
  sel : t.kit.select c.image.fn = .ok c.image.instrs
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin c.mach
  /-- Lin's current instruction is straight or a jump -/
  straight : (c.image.fn.code[c.lin.pc]?).any instrStraight = true
  /-- Lin steps from `c.lin` to `c.lin'` with some junk words -/
  step :
    ∃ junk,
      Lin.step (t.frameSetting c.image.env c.image.calls c.image.fn c.frameAt junk) c.image.fn.code
          c.lin =
        some (.running c.lin')

/-- A pattern that neither calls nor returns simulates Lin's step. From a machine state that
agrees with a Lin state at the start of the pattern of Lin's next instruction, `stepCode` runs
the selected instructions to the start of the pattern of the instruction after Lin's step, in a
state that agrees with Lin's state there. -/
public theorem selectStep {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.StraightStepCtx} (req : t.StraightStepAt c) :
    t.Reaches c.image.fn c.image.instrs c.frameAt c.lin c.lin' c.mach := by
  obtain ⟨junk, step⟩ := req.step
  cases hget : c.image.fn.code[c.lin.pc]? with
  | none => exact absurd req.straight (by simp [hget])
  | some
    instr =>
    obtain ⟨pat, pAt⟩ := pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.sel hget
    let sc : t.StepCtx := ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, instr, pat⟩
    have h : StepAt sc := ⟨req.sel, req.agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
    have ls : LinStepAt sc c.lin' := ⟨_, rfl, step⟩
    cases hinstr : instr with
    | mov => exact step_mov ⟨laws, patterns⟩ h ls (by simp [sc, hinstr])
    | bin => exact step_bin ⟨laws, patterns⟩ h ls (by simp [sc, hinstr])
    | frameAddr
    | load
    | loadIdx => exact step_pureDef_straight ⟨laws, patterns⟩ h ls (by simp [sc, hinstr])
    | store width addr offset
      src =>
      rw [Backend.step_store _ (by simpa [hinstr] using hget)] at step
      obtain ⟨m, store, hlin'⟩ := running_of_map step
      rw [hlin']
      have a := h.operand laws addr (by simp [sc, hinstr, usesOf])
      have v := h.operand laws src (by simp [sc, hinstr, usesOf])
      exact
        h.reachesStore laws
          ⟨by simp [sc, hinstr, defsOf], by simp [sc, hinstr, successors, instrIndex], store,
            fun machMem machStore =>
            patterns.store_runs (t.kit.ctxOf sc.fn) sc.frameAt.sp sc.mach width addr offset src
              sc.pat _ _ machMem (by simpa [sc, hinstr, SelKit.selectInstr] using h.selected)
              h.agrees.inBody a.1 v.1 a.2 v.2 machStore⟩
    | storeIdx width base idx scale offset
      src =>
      rw [Backend.step_storeIdx _ (by simpa [hinstr] using hget)] at step
      obtain ⟨m, store, hlin'⟩ := running_of_map step
      rw [hlin']
      have x := h.operand laws base (by simp [sc, hinstr, usesOf])
      have y := h.operand laws idx (by simp [sc, hinstr, usesOf])
      have v := h.operand laws src (by simp [sc, hinstr, usesOf])
      exact
        h.reachesStore laws
          ⟨by simp [sc, hinstr, defsOf], by simp [sc, hinstr, successors, instrIndex], store,
            fun machMem machStore =>
            patterns.storeIdx_runs (t.kit.ctxOf sc.fn) sc.frameAt.sp sc.mach width base idx scale
              offset src sc.pat _ _ _ machMem
              (by simpa [sc, hinstr, SelKit.selectInstr] using h.selected) h.agrees.inBody x.1 y.1
              v.1 x.2 y.2 v.2 machStore⟩
    | label
    | tick
    | jmp
    | jnz
    | jcmp => exact step_ctrlFlow ⟨laws, patterns⟩ h ls (by simp [sc, hinstr])
    | call
    | syscall
    | ret => exact absurd req.straight (by simp [hget, hinstr, instrStraight])

end SelTarget

end Millipede.Backend

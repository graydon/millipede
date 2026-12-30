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
      sp := by
        rw [laws.regs_withPc]
        exact agrees.sp
      world := by
        rw [laws.world_withPc]
        exact agrees.world
      running := by
        rw [laws.exitStatus_withPc]
        exact agrees.running
      mem := by
        rw [laws.mem_withPc]
        exact agrees.mem
      callerKept := by
        rw [laws.mem_withPc]
        exact agrees.callerKept
      savedKept := by
        rw [laws.mem_withPc]
        exact agrees.savedKept
      stackWritable := by
        rw [laws.mem_withPc]
        exact agrees.stackWritable
      regions := by
        rw [laws.mem_withPc]
        exact agrees.regions
      defined := fun addr' => by
        rw [laws.undef_withPc]
        exact agrees.defined addr'
      keptDefined := fun r hr => by
        rw [laws.regs_withPc]
        exact agrees.keptDefined r hr
      unsavedKept := fun r hr hn => by
        rw [laws.regs_withPc]
        exact agrees.unsavedKept r hr hn }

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

/-! ## What a pattern writes -/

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

/-- What a pattern of the instruction at `pc` that writes `dst` changes: registers as `RegOk`
allows, frame words as `WordOk` allows, and not the stack pointer. -/
private def StepDone (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat) (base : BitVec t.wordBits)
    (dst : Spot t.Reg) (state next : t.State) : Prop :=
  ∃ regs words, StepDoneWith t ctx pc base dst state next regs words

/-- Context for converting `PatDone` into `StepDone`. This is data. -/
private structure PatStepCtx (t : SelTarget) where
  /-- selection context for the function -/
  ctx : SelCtx t.Reg
  /-- Lin program counter of the instruction -/
  pc : Nat
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- destination spot of the pattern -/
  dst : Spot t.Reg
  /-- machine state before the pattern -/
  state : t.State
  /-- machine state after the pattern -/
  next : t.State

/-- A pattern done as `PatDone` says is done as `StepDone` says. -/
private theorem PatDone.stepDone {t : SelTarget} {c : PatStepCtx t}
    (done : t.PatDone c.ctx c.pc c.base c.dst c.state c.next) :
    t.StepDone c.ctx c.pc c.base c.dst c.state c.next := by
  obtain ⟨regs, words, h⟩ := done
  exact ⟨regs, words, h.1, h.1.regs _ h.2.1, h.2.2.1, h.2.2.2⟩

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

/-- Context shared across instruction-case lemmas before specializing the current Lin instruction.
This is data. -/
private structure StepBase (t : SelTarget) where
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
  /-- the selected pattern for the current instruction -/
  pat : List t.Instr

/-- The `StepCtx` obtained by supplying the current Lin instruction. -/
@[reducible]
private def StepBase.withInstr {t : SelTarget} (b : StepBase t) (instr : Lin.Instr (Loc t.Reg)) :
    t.StepCtx :=
  ⟨b.fn, b.instrs, b.frameAt, b.lin, b.mach, instr, b.pat⟩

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
  obtain ⟨d, defs⟩ := defs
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

/-- Target state and step count for a control-flow pattern run. This is data. -/
private structure FlowTarget (t : SelTarget) where
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state after the pattern -/
  next : t.State
  /-- number of machine steps taken -/
  steps : Nat

/-- Evidence for a control-flow pattern that defines no Lin location and writes only scratch
registers. This is proof-only evidence. -/
private structure FlowRun {t : SelTarget} (sc : t.StepCtx) (ft : FlowTarget t) : Prop where
  /-- the instruction defines no Lin locations -/
  noDefs : defsOf sc.instr = []
  /-- `ft.lin'.pc` is a control-flow successor of `sc.lin.pc` -/
  succ :
    ft.lin'.pc ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr)
  /-- Lin's values, memory, and world are unchanged -/
  same : ft.lin'.vals = sc.lin.vals ∧ ft.lin'.mem = sc.lin.mem ∧ ft.lin'.world = sc.lin.world
  /-- the pattern executes in at most `sc.pat.length` steps -/
  le : ft.steps ≤ sc.pat.length
  /-- `stepCode` reaches `patternStart sc.fn ft.lin'.pc` in `ft.next` -/
  run :
    t.CodeStepsIn sc.instrs sc.frameAt.low sc.frameAt.top ft.steps (t.patternStart sc.fn sc.lin.pc)
      sc.mach (t.patternStart sc.fn ft.lin'.pc) ft.next
  /-- only scratch registers were written and no memory -/
  writes : ∃ regs, t.Writes regs [] sc.mach ft.next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- the stack pointer is unchanged -/
  sp : t.regs ft.next t.sp = t.regs sc.mach t.sp

/-- **A pattern that writes only scratch registers keeps agreement across a Lin step that writes
no location and goes to a successor.** -/
private theorem reachesFlow {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {ft : FlowTarget t} (flow : FlowRun sc ft) :
    t.Reaches sc.fn sc.instrs sc.frameAt sc.lin ft.lin' sc.mach := by
  obtain ⟨regs, writes, scratch⟩ := flow.writes
  refine
    ⟨ft.next, ft.steps, Nat.le_trans flow.le h.pat_le, flow.run,
      h.agrees.of_writes (ps := ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, ft.lin', sc.mach, ft.next⟩)
        ?_⟩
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
          h.spotKept laws (k := ⟨ft.next, regs, [], loc⟩)
            { writes, sp := flow.sp, ok
              notReg := fun r e =>
                writes.regs r fun hr => ((locOk_spot laws ok).2.1 r e).1 (scratch r hr)
              apart := by simp },
          h.agrees.live loc before] }

/-- Target destination, value, state, and step count for a single-definition pattern run. This is
data. -/
private structure DefTarget (t : SelTarget) where
  /-- destination location written by the instruction -/
  dst : Loc t.Reg
  /-- word written to `dst` -/
  value : BitVec t.wordBits
  /-- machine state after the pattern -/
  next : t.State
  /-- number of machine steps taken -/
  steps : Nat

/-- Evidence for a pattern that defines one destination `dt.dst` to `dt.value` and falls through.
This is proof-only evidence. -/
private structure DefRun {t : SelTarget} (sc : t.StepCtx) (dt : DefTarget t) : Prop where
  /-- the instruction defines exactly `[dt.dst]` -/
  defs : defsOf sc.instr = [dt.dst]
  /-- the pattern executes in at most `sc.pat.length` steps -/
  le : dt.steps ≤ sc.pat.length
  /-- `stepCode` reaches the next pattern in `dt.next` -/
  run :
    t.CodeStepsIn sc.instrs sc.frameAt.low sc.frameAt.top dt.steps (t.patternStart sc.fn sc.lin.pc)
      sc.mach (t.patternStart sc.fn (sc.lin.pc + 1)) dt.next
  /-- the pattern writes only allowed registers and frame words -/
  done :
    t.StepDone (t.kit.ctxOf sc.fn) sc.lin.pc sc.frameAt.sp ((t.kit.ctxOf sc.fn).spot dt.dst) sc.mach
      dt.next
  /-- `dt.dst`'s spot holds `dt.value` in `dt.next` -/
  holds : t.spotValue dt.next ((t.kit.ctxOf sc.fn).spot dt.dst) = some dt.value

/-- A `StepDone` run yields `PrivateWrites` for a single-definition instruction. -/
private theorem defRun_privateWrites {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx}
    (h : StepAt sc) {dt : DefTarget t} (defR : DefRun sc dt) :
    t.PrivateWrites (t.kit.ctxOf sc.fn) sc.frameAt sc.mach dt.next := by
  obtain ⟨regs, words, d⟩ := defR.done
  have dstOk := h.locOk (loc := dt.dst) (.inr (by simp [defR.defs]))
  have hwb : (t.frameOf sc.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have fw := frame_words (t.frameOf sc.fn)
  simp only [hwb] at fw
  refine ⟨⟨regs, words, d.writes, fun r hr isCallee => ?_, fun w hw => ?_⟩, d.sp⟩
  · have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r isCallee)
    rcases d.regOk r hr with h' | h' | h' | h' | h'
    · have hmem : Loc.reg r ∈ defsOf sc.instr := by
        rw [defR.defs, List.mem_singleton, mem_spotRegs_spot h']
      have hsaved := defs_saved laws ⟨sc.instr, List.mem_of_getElem? h.get, hmem⟩ isCallee
      refine .inl ?_
      rw [ctxOf_frame]
      exact hsaved
    · exact absurd h' alloc.2
    · exact absurd h'.1 alloc.1
    · exact absurd isCallee h'.2
    · exact .inr h'
  · rcases d.wordOk w hw with hw | ⟨i, lt, rfl⟩
    · cases hdst : dt.dst with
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

/-- A pattern that writes one destination simulates Lin's step. When the pattern runs from its
start to the next pattern's, writing as `StepDone` allows and leaving `dt.value` in the
destination's spot, Lin's step to the next instruction with `dt.dst` set to `dt.value` is
simulated. -/
private theorem reachesDef {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {dt : DefTarget t} (defR : DefRun sc dt) :
    t.Reaches sc.fn sc.instrs sc.frameAt sc.lin (setNext sc.lin dt.dst dt.value) sc.mach := by
  obtain ⟨regs, words, d⟩ := defR.done
  have ok := select_ok h.sel
  have hwb : (t.frameOf sc.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have fw := frame_words (t.frameOf sc.fn)
  simp only [hwb] at fw
  have succ :
    sc.lin.pc + 1 ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) := by
    rw [successors_of_defs ⟨dt.dst, defR.defs⟩]
    simp
  refine
    ⟨dt.next, dt.steps, Nat.le_trans defR.le h.pat_le, defR.run,
      h.agrees.of_writes (ps :=
        ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, setNext sc.lin dt.dst dt.value, sc.mach, dt.next⟩)
        ⟨defRun_privateWrites laws h defR, rfl, rfl, fun loc live => ?_⟩⟩
  by_cases isDst : loc = dt.dst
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
    h.spotKept laws (k := ⟨dt.next, regs, words, loc⟩)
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
    have spill := (locOk_spot laws locOk).2.2 n rfl
    rcases d.wordOk w hw with hw | ⟨i, lt, rfl⟩
    · cases hdst : dt.dst with
      | reg _ => simp [hdst, SelCtx.spot, spotWords] at hw
      | stack
        n' =>
        simp only [hdst, SelCtx.spot, spotWords, List.mem_singleton, ctxOf_frame] at hw
        have hne : n ≠ n' := fun e => isDst (by rw [hdst, e])
        have hapart := fw.2.1 n n' hne
        omega
    · rw [ctxOf_frame] at lt ⊢
      have hapart := (fw.1 i n).resolve_right (by omega)
      omega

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

/-- **The pattern of `mov` simulates Lin's step.** -/
private theorem step_mov {t : SelTarget} (tp : t.TargetProof) {b : StepBase t} {dst : Loc t.Reg}
    {src : Lin.Operand (Loc t.Reg)} (h : StepAt (b.withInstr (.mov dst src))) :
    t.Reaches b.fn b.instrs b.frameAt b.lin (setNext b.lin dst (src.eval b.lin.vals)) b.mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have dstOk := (locOk_spot tp.laws (h.locOk (loc := dst) (.inr (by simp [defsOf])))).1
  have srcOk :
    ∀ r,
      (t.kit.ctxOf b.fn).src src = .loc (.reg r) →
        r ∈ t.kit.conv.scratch → r = t.kit.temp ∨ r = t.kit.moveScratch := by
    intro r e
    rcases src with (_ | n) | _ <;> simp [SelCtx.src, SelCtx.spot] at e
    subst e
    exact fun hs =>
      absurd hs ((locOk_spot tp.laws (h.locOk (.inl (by simp [usesOf, operandLocs])))).2.1 _ rfl).1
  have srcVal := h.srcValue tp.laws src fun loc e => by simp [usesOf, e, operandLocs]
  have hrun := tp.patterns.moveTo_runs _ _ b.mach _ _ _ h.agrees.inBody dstOk srcOk srcVal
  obtain ⟨next, hnext⟩ := hrun
  have run := hnext.1
  have value := hnext.2.1
  obtain ⟨regs, writes, which⟩ := hnext.2.2
  rw [selected] at run
  refine
    h.reachesDef tp.laws (dt := ⟨dst, src.eval b.lin.vals, next, b.pat.length⟩)
      { defs := by simp [defsOf]
        le := Nat.le_refl _
        run := h.straightRun run
        done := ⟨regs, _, writes, run.sp, fun r hr => ?_, fun w hw => .inl hw⟩
        holds := value }
  rcases which r hr with h' | ⟨rfl, -⟩ | ⟨h', -⟩
  · exact .inl h'
  · exact .inr (.inl tp.laws.moveScratch_scratch)
  · exact .inr (.inl h')

/-- Operands of a Lin binary instruction. This is data. -/
private structure BinSpec (R : Type) where
  /-- destination location -/
  dst : Loc R
  /-- binary operation -/
  op : BinOp
  /-- left operand -/
  lhs : Lin.Operand (Loc R)
  /-- right operand -/
  rhs : Lin.Operand (Loc R)

/-- **The pattern of a binary operation simulates Lin's step.** -/
private theorem step_bin {t : SelTarget} (tp : t.TargetProof) {b : StepBase t} {s : BinSpec t.Reg}
    (h : StepAt (b.withInstr (.bin s.dst s.op s.lhs s.rhs))) :
    t.Reaches b.fn b.instrs b.frameAt b.lin
      (setNext b.lin s.dst (s.op.eval (s.lhs.eval b.lin.vals) (s.rhs.eval b.lin.vals))) b.mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have x := h.operand tp.laws s.lhs (by simp [usesOf])
  have y := h.operand tp.laws s.rhs (by simp [usesOf])
  have hdstOk := h.dstOk (dst := s.dst) (.inr (by simp [defsOf]))
  have hkept := h.keptHeld tp.laws (dst := s.dst) (by simp [defsOf])
  have hsaves :
    t.kit.frameConv.needsSaves (.bin s.dst s.op s.lhs s.rhs) = true →
      (t.kit.ctxOf b.fn).frame.saveSlots = t.kit.saveOrder.length :=
    h.saveSlots tp.laws
  have hrun :=
    tp.patterns.bin_runs (t.kit.ctxOf b.fn) b.lin.pc b.frameAt.sp b.mach s.dst s.op s.lhs s.rhs _ _
      h.agrees.inBody hdstOk x.1 y.1 x.2 y.2 hkept hsaves tp.laws.frameConv_wordBytes
  obtain ⟨steps, next, hnext⟩ := hrun
  have le := hnext.1
  have run := hnext.2.1
  have value := hnext.2.2.2.1
  have done := hnext.2.2.2.2
  rw [selected] at run
  have hnotLabel : ∀ l, (b.withInstr (.bin s.dst s.op s.lhs s.rhs)).instr ≠ .label l := fun _ e =>
    by cases e
  have lifted :=
    (run.lift
          ⟨h.at_, fun l k first =>
            pattern_labels tp.laws tp.patterns (ps := ⟨b.fn, b.instrs, b.lin.pc⟩)
              ⟨h.sel, _, b.pat, h.get, hnotLabel, h.selected, first⟩⟩).widen
      (low' := b.frameAt.low) (high' := b.frameAt.top)
      ⟨h.agrees.stackWritable.1, by
        have := h.agrees.frameTop
        dsimp only [StepBase.withInstr] at this
        omega⟩
  rw [Nat.add_zero, ← h.next] at lifted
  refine
    h.reachesDef tp.laws (dt := ⟨s.dst, _, next, steps⟩)
      { defs := by simp [defsOf]
        le := by
          dsimp only [StepBase.withInstr]
          rw [← selected]
          exact le
        run := lifted
        done := done.stepDone (c := ⟨t.kit.ctxOf b.fn, b.lin.pc, b.frameAt.sp, _, b.mach, next⟩)
        holds := value }

/-- **The pattern of `frameAddr` simulates Lin's step.** -/
private theorem step_frameAddr {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {dst : Loc t.Reg} {offset : Nat} (h : StepAt (b.withInstr (.frameAddr dst offset))) :
    t.Reaches b.fn b.instrs b.frameAt b.lin
      (setNext b.lin dst
        (BitVec.ofNat t.wordBits
          (b.frameAt.top - (t.frameOf b.fn).stackBytes + (t.frameOf b.fn).dataOffset + offset)))
      b.mach := by
  have hdstOk := h.dstOk (dst := dst) (.inr (by simp [defsOf]))
  have hrun :=
    tp.patterns.frameAddr_runs (t.kit.ctxOf b.fn) b.lin.pc b.frameAt.sp b.mach dst _ b.pat
      h.selected h.agrees.inBody hdstOk
  obtain ⟨next, hnext⟩ := hrun
  have run := hnext.1
  have value := hnext.2.1
  have done := hnext.2.2
  have frameTop := h.agrees.frameTop
  dsimp only [StepBase.withInstr] at frameTop
  have haddr :
    b.frameAt.sp.toNat + ((t.kit.ctxOf b.fn).frame.dataOffset + offset) =
      b.frameAt.top - (t.frameOf b.fn).stackBytes + (t.frameOf b.fn).dataOffset + offset := by
    rw [ctxOf_frame] at *
    omega
  rw [haddr] at value
  exact
    h.reachesDef tp.laws (dt := ⟨dst, _, next, b.pat.length⟩)
      { defs := by simp [defsOf]
        le := Nat.le_refl _
        run := h.straightRun run
        done := done.stepDone (c := ⟨t.kit.ctxOf b.fn, b.lin.pc, b.frameAt.sp, _, b.mach, next⟩)
        holds := value }

/-- Operands and loaded word of a Lin load instruction. This is data. -/
private structure LoadSpec (R : Type) (wordBits : Nat) where
  /-- destination location -/
  dst : Loc R
  /-- access width -/
  width : Width
  /-- base address operand -/
  addr : Lin.Operand (Loc R)
  /-- byte offset -/
  offset : Nat
  /-- loaded word -/
  value : BitVec wordBits

/-- **The pattern of a load simulates Lin's step.** -/
private theorem step_load {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {s : LoadSpec t.Reg t.wordBits} (h : StepAt (b.withInstr (.load s.dst s.width s.addr s.offset)))
    (load :
      loadWord t.wordBits b.lin.mem s.width.bytes
          (effectiveAddr (s.addr.eval b.lin.vals) s.offset) =
        some s.value) :
    t.Reaches b.fn b.instrs b.frameAt b.lin (setNext b.lin s.dst s.value) b.mach := by
  have a := h.operand tp.laws s.addr (by simp [usesOf])
  have hdstOk := h.dstOk (dst := s.dst) (.inr (by simp [defsOf]))
  have hrun :=
    tp.patterns.load_runs (t.kit.ctxOf b.fn) b.lin.pc b.frameAt.sp b.mach s.dst s.width s.addr
      s.offset b.pat _ s.value h.selected h.agrees.inBody hdstOk a.1 a.2
      (MemView.loadWord_eq h.agrees.mem load)
  obtain ⟨next, hnext⟩ := hrun
  have run := hnext.1
  have held := hnext.2.1
  have done := hnext.2.2
  exact
    h.reachesDef tp.laws (dt := ⟨s.dst, s.value, next, b.pat.length⟩)
      { defs := by simp [defsOf]
        le := Nat.le_refl _
        run := h.straightRun run
        done := done.stepDone (c := ⟨t.kit.ctxOf b.fn, b.lin.pc, b.frameAt.sp, _, b.mach, next⟩)
        holds := held }

/-- Operands and loaded word of a Lin indexed load instruction. This is data. -/
private structure LoadIdxSpec (R : Type) (wordBits : Nat) where
  /-- destination location -/
  dst : Loc R
  /-- access width -/
  width : Width
  /-- base address operand -/
  base : Lin.Operand (Loc R)
  /-- index operand -/
  idx : Lin.Operand (Loc R)
  /-- index scale factor -/
  scale : Nat
  /-- byte offset -/
  offset : Nat
  /-- loaded word -/
  value : BitVec wordBits

/-- **The pattern of an indexed load simulates Lin's step.** -/
private theorem step_loadIdx {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {s : LoadIdxSpec t.Reg t.wordBits}
    (h : StepAt (b.withInstr (.loadIdx s.dst s.width s.base s.idx s.scale s.offset)))
    (load :
      loadWord t.wordBits b.lin.mem s.width.bytes
          (Lin.indexedAddr (s.base.eval b.lin.vals) (s.idx.eval b.lin.vals) s.scale s.offset) =
        some s.value) :
    t.Reaches b.fn b.instrs b.frameAt b.lin (setNext b.lin s.dst s.value) b.mach := by
  have x := h.operand tp.laws s.base (by simp [usesOf])
  have y := h.operand tp.laws s.idx (by simp [usesOf])
  have hdstOk := h.dstOk (dst := s.dst) (.inr (by simp [defsOf]))
  have hrun :=
    tp.patterns.loadIdx_runs (t.kit.ctxOf b.fn) b.lin.pc b.frameAt.sp b.mach s.dst s.width s.base
      s.idx s.scale s.offset b.pat _ _ s.value h.selected h.agrees.inBody hdstOk x.1 y.1 x.2 y.2
      (MemView.loadWord_eq h.agrees.mem load)
  obtain ⟨next, hnext⟩ := hrun
  have run := hnext.1
  have held := hnext.2.1
  have done := hnext.2.2
  exact
    h.reachesDef tp.laws (dt := ⟨s.dst, s.value, next, b.pat.length⟩)
      { defs := by simp [defsOf]
        le := Nat.le_refl _
        run := h.straightRun run
        done := done.stepDone (c := ⟨t.kit.ctxOf b.fn, b.lin.pc, b.frameAt.sp, _, b.mach, next⟩)
        holds := held }

/-- Parameters of a Lin memory store pattern step. This is data. -/
private structure StoreAtCtx (t : SelTarget) where
  /-- access width -/
  width : Width
  /-- byte address written -/
  addr : Nat
  /-- word written -/
  value : BitVec t.wordBits
  /-- resulting Lin memory -/
  linMem : Memory

/-- Evidence for a store pattern mirroring a Lin memory store. This is proof-only evidence. -/
private structure StoreAtReq {t : SelTarget} (sc : t.StepCtx) (s : StoreAtCtx t) : Prop where
  /-- the instruction defines no Lin locations -/
  defs : defsOf sc.instr = []
  /-- the instruction falls through to `pc + 1` -/
  falls :
    ∀ (index : Loc t.Reg → Nat) code pc, successors code pc (instrIndex index sc.instr) = [pc + 1]
  /-- the Lin store produces `s.linMem` -/
  store : storeWord sc.lin.mem s.width.bytes s.addr s.value = some s.linMem
  /-- the pattern runs straight, writes `machMem`, leaves bytes defined, and writes only scratch
  registers -/
  runs :
    ∀ machMem,
      storeWord (t.mem sc.mach) s.width.bytes s.addr s.value = some machMem →
        ∃ next,
          t.Straight sc.pat sc.mach next ∧
            t.mem next = machMem ∧
            (∀ a, t.undef next a = false) ∧
            ∃ regs, t.RegWrites regs sc.mach next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- A pattern that writes memory as a Lin instruction that falls through, defines nothing and
stores `s.value` at `s.addr` does, and changes only scratch registers, simulates its step. -/
private theorem step_storeAt {t : SelTarget} (laws : t.Laws) {sc : t.StepCtx} (h : StepAt sc)
    {s : StoreAtCtx t} (req : StoreAtReq sc s) :
    t.Reaches sc.fn sc.instrs sc.frameAt sc.lin
      { sc.lin with
        pc := sc.lin.pc + 1, mem := s.linMem }
      sc.mach := by
  let lin' : Lin.State (Loc t.Reg) t.wordBits :=
    { sc.lin with
      pc := sc.lin.pc + 1, mem := s.linMem }
  obtain ⟨machMem, storeRes⟩ :=
    h.agrees.of_linStore (s :=
      ⟨t.kit.ctxOf sc.fn, sc.frameAt, sc.lin, lin', sc.mach, s.width.bytes, s.addr, s.value⟩)
      req.store
  obtain ⟨next, hnext⟩ := req.runs machMem storeRes.machStore
  have run := hnext.1
  have mem := hnext.2.1
  have defined := hnext.2.2.1
  obtain ⟨regs, writes, scratch⟩ := hnext.2.2.2
  refine ⟨next, sc.pat.length, h.pat_le, h.straightRun run, storeRes.agrees next ?_⟩
  refine
    { memEq := mem
      regWrites :=
        ⟨regs, writes, fun r hr callee =>
          (laws.allocatable_ok r (laws.calleeSaved_ok r callee)).2 (scratch r hr)⟩
      sp := run.sp
      defined
      worldEq := rfl
      live := fun loc live => by
        have before :=
          ((liveAt laws (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩) (select_ok h.sel) h.get).after _
                (by simp [req.falls, lin']) loc live).resolve_left
            (by simp [req.defs])
        have ok := live_locOk laws (select_ok h.sel) before
        rw [← h.agrees.live loc before]
        cases loc with
        | reg r => exact writes.regs r fun hr => ((locOk_spot laws ok).2.1 r rfl).1 (scratch r hr)
        | stack n =>
          have spill := ((locOk_spot laws ok).2.2 n rfl).2
          dsimp only at spill
          have := (frame_words (t.frameOf sc.fn)).2.2.2
          have frameTop := h.agrees.frameTop
          have := h.agrees.noWrap
          have priv :
            sc.frameAt.Private (t.kit.ctxOf sc.fn).frame
              (sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n) :=
            ⟨by omega, by
              rw [ctxOf_frame]
              omega⟩
          have hfit : sc.frameAt.sp.toNat + (t.frameOf sc.fn).spillOffset n < 2 ^ t.wordBits := by
            rw [ctxOf_frame] at frameTop
            omega
          simp only [SelCtx.spot, ctxOf_frame, spotValue, run.sp.trans h.agrees.sp, h.agrees.sp,
            Option.bind_some, wordAt, wordAt_addr sc.frameAt.sp hfit]
          refine load8_congr ?_ (fun i lt => ?_) (fun i _ => by simp [defined, h.agrees.defined])
          · rw [mem, (storeWord_some.mp storeRes.machStore).2]
            rfl
          · rw [mem]
            exact
              storeRes.hiddenKept _
                (FrameAt.private_byte
                    ⟨priv, by omega, by omega, frameTop, h.agrees.stackWritable.1⟩).2.1 }

/-- Operands and resulting memory of a Lin store instruction. This is data. -/
private structure StoreSpec (R : Type) where
  /-- access width -/
  width : Width
  /-- base address operand -/
  addr : Lin.Operand (Loc R)
  /-- byte offset -/
  offset : Nat
  /-- value operand -/
  src : Lin.Operand (Loc R)
  /-- resulting Lin memory -/
  linMem : Memory

/-- **The pattern of a store simulates Lin's step.** -/
private theorem step_store {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {s : StoreSpec t.Reg} (h : StepAt (b.withInstr (.store s.width s.addr s.offset s.src)))
    (store :
      storeWord b.lin.mem s.width.bytes (effectiveAddr (s.addr.eval b.lin.vals) s.offset)
          (s.src.eval b.lin.vals) =
        some s.linMem) :
    t.Reaches b.fn b.instrs b.frameAt b.lin
      { b.lin with
        pc := b.lin.pc + 1, mem := s.linMem }
      b.mach := by
  have a := h.operand tp.laws s.addr (by simp [usesOf])
  have v := h.operand tp.laws s.src (by simp [usesOf])
  exact
    h.step_storeAt tp.laws (s := ⟨s.width, _, _, s.linMem⟩)
      { defs := by simp [defsOf]
        falls := fun _ _ _ => successors_next trivial
        store
        runs := fun machMem machStore =>
          tp.patterns.store_runs (t.kit.ctxOf b.fn) b.frameAt.sp b.mach s.width s.addr s.offset
            s.src b.pat _ _ machMem h.selected h.agrees.inBody a.1 v.1 a.2 v.2 machStore }

/-- Operands and resulting memory of a Lin indexed store instruction. This is data. -/
private structure StoreIdxSpec (R : Type) where
  /-- access width -/
  width : Width
  /-- base address operand -/
  base : Lin.Operand (Loc R)
  /-- index operand -/
  idx : Lin.Operand (Loc R)
  /-- index scale factor -/
  scale : Nat
  /-- byte offset -/
  offset : Nat
  /-- value operand -/
  src : Lin.Operand (Loc R)
  /-- resulting Lin memory -/
  linMem : Memory

/-- **The pattern of an indexed store simulates Lin's step.** -/
private theorem step_storeIdx {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {s : StoreIdxSpec t.Reg}
    (h : StepAt (b.withInstr (.storeIdx s.width s.base s.idx s.scale s.offset s.src)))
    (store :
      storeWord b.lin.mem s.width.bytes
          (Lin.indexedAddr (s.base.eval b.lin.vals) (s.idx.eval b.lin.vals) s.scale s.offset)
          (s.src.eval b.lin.vals) =
        some s.linMem) :
    t.Reaches b.fn b.instrs b.frameAt b.lin
      { b.lin with
        pc := b.lin.pc + 1, mem := s.linMem }
      b.mach := by
  have x := h.operand tp.laws s.base (by simp [usesOf])
  have y := h.operand tp.laws s.idx (by simp [usesOf])
  have v := h.operand tp.laws s.src (by simp [usesOf])
  exact
    h.step_storeAt tp.laws (s := ⟨s.width, _, _, s.linMem⟩)
      { defs := by simp [defsOf]
        falls := fun _ _ _ => successors_next trivial
        store
        runs := fun machMem machStore =>
          tp.patterns.storeIdx_runs (t.kit.ctxOf b.fn) b.frameAt.sp b.mach s.width s.base s.idx
            s.scale s.offset s.src b.pat _ _ _ machMem h.selected h.agrees.inBody x.1 y.1 v.1 x.2
            y.2 v.2 machStore }

/-- **The pattern of a label simulates Lin's step.** -/
private theorem step_label {t : SelTarget} (laws : t.Laws) {b : StepBase t} {l : Nat}
    (h : StepAt (b.withInstr (.label l))) :
    t.Reaches b.fn b.instrs b.frameAt b.lin { b.lin with pc := b.lin.pc + 1 } b.mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have at0 : b.instrs[t.patternStart b.fn b.lin.pc]? = some (t.kit.label l) := by
    simpa [← selected] using h.at_ 0 (by simp [← selected])
  have hstep :
    t.stepCode b.instrs (t.patternStart b.fn b.lin.pc) b.mach =
      some { pc := t.patternStart b.fn b.lin.pc + 1, state := b.mach } := by
    simp [stepCode, at0, laws.ctl_label]
  have hrun :
    t.CodeStepsIn b.instrs b.frameAt.low b.frameAt.top 1 (t.patternStart b.fn b.lin.pc) b.mach
      (t.patternStart b.fn (b.lin.pc + 1)) b.mach := by
    have hnext := h.next
    simp only [← selected, List.length_singleton] at hnext
    rw [hnext]
    exact CodeStepsIn.single h.agrees.spIn hstep
  exact
    h.reachesFlow laws (ft := ⟨{ b.lin with pc := b.lin.pc + 1 }, b.mach, 1⟩)
      { noDefs := by simp [defsOf]
        succ := by simp [successors_next (instr := Lin.Instr.label l) trivial]
        same := ⟨rfl, rfl, rfl⟩
        le := by simp [← selected]
        run := hrun
        writes := ⟨[], .refl _, by simp⟩
        sp := rfl }

/-- **The pattern of a tick, which is empty, simulates Lin's step.** -/
private theorem step_tick {t : SelTarget} (laws : t.Laws) {b : StepBase t} {n : Nat}
    (h : StepAt (b.withInstr (.tick n))) :
    t.Reaches b.fn b.instrs b.frameAt b.lin
      { b.lin with
        pc := b.lin.pc + 1, cost := b.lin.cost + n }
      b.mach := by
  have empty : b.pat = [] := by
    have hsel := h.selected
    simpa [SelKit.selectInstr] using hsel.symm
  exact
    h.reachesFlow laws (ft :=
      ⟨{ b.lin with
          pc := b.lin.pc + 1, cost := b.lin.cost + n },
        b.mach, 0⟩)
      { noDefs := by simp [defsOf]
        succ := by simp [successors_next (instr := Lin.Instr.tick n) trivial]
        same := ⟨rfl, rfl, rfl⟩
        le := Nat.zero_le _
        run := by
          have hnext := h.next
          simp only [empty, List.length_nil, Nat.add_zero] at hnext
          rw [hnext]
          exact .refl _ _
        writes := ⟨[], .refl _, by simp⟩
        sp := rfl }

/-- Target label, successor PC, and branch outcome for a jump or conditional branch. This is
data. -/
private structure CondTarget where
  /-- label named by the jump or branch -/
  label : Nat
  /-- successor Lin PC -/
  nextPc : Nat
  /-- whether the branch is taken -/
  taken : Bool

/-- Split of a jump or conditional branch pattern into its straight prefix, trailing branch
instruction, and intermediate machine state. This is data. -/
private structure CondPatData (t : SelTarget) where
  /-- straight prefix instructions before the branch -/
  pre : List t.Instr
  /-- trailing jump or conditional branch instruction -/
  branch : t.Instr
  /-- machine state after running `pre` -/
  next : t.State

/-- Proof that a `CondPatData` split matches the pattern, runs straight writing only scratch
registers, and branches according to `ct.taken`. This is proof-only evidence. -/
private structure CondPatProof {t : SelTarget} (sc : t.StepCtx) (ct : CondTarget)
    (pd : CondPatData t) : Prop where
  /-- the pattern splits into `pd.pre ++ [pd.branch]` -/
  patEq : sc.pat = pd.pre ++ [pd.branch]
  /-- the prefix runs straight from `sc.mach` to `pd.next` -/
  run : t.Straight pd.pre sc.mach pd.next
  /-- the trailing instruction jumps or branches to `ct.label` with outcome `ct.taken` -/
  ctl :
    (∃ holds, t.ctl pd.branch = .branch holds ct.label ∧ holds pd.next = some ct.taken) ∨
      (t.ctl pd.branch = .jump ct.label ∧ ct.taken)
  /-- the prefix writes only scratch registers and no memory -/
  writes : ∃ regs, t.Writes regs [] sc.mach pd.next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- Evidence for a jump or conditional branch pattern. This is proof-only evidence. -/
private structure CondRun {t : SelTarget} (sc : t.StepCtx) (ct : CondTarget) : Prop where
  /-- `sc.instr` is a jump or conditional branch to `ct.label` -/
  jumps :
    (sc.instr = .jmp ct.label ∧ ct.taken) ∨
      (∃ c, sc.instr = .jnz c ct.label) ∨ ∃ cmp lhs rhs, sc.instr = .jcmp cmp lhs rhs ct.label
  /-- the pattern splits into a straight prefix and a trailing jump or branch -/
  ran : ∃ pd : CondPatData t, CondPatProof sc ct pd
  /-- Lin's next PC `ct.nextPc` matches `ct.taken` -/
  target :
    if ct.taken then Lin.findLabel sc.fn.code ct.label = some ct.nextPc
    else ct.nextPc = sc.lin.pc + 1

/-- A conditional or unconditional jump simulates Lin's branch. When the pattern is straight code
that writes only scratch registers and then a jump or branch to `ct.label` that goes there exactly
when Lin does, the pattern goes where Lin goes. -/
private theorem cond {t : SelTarget} (tp : t.TargetProof) {sc : t.StepCtx} (h : StepAt sc)
    {ct : CondTarget} (cr : CondRun sc ct) :
    t.Reaches sc.fn sc.instrs sc.frameAt sc.lin { sc.lin with pc := ct.nextPc } sc.mach := by
  obtain ⟨pd, pp⟩ := cr.ran
  have shape :
    ct.label ∈ SelKit.instrLabels sc.instr ∧
      defsOf sc.instr = [] ∧
      (Lin.findLabel (t.kit.ctxOf sc.fn).live.code ct.label).toList ⊆
        successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) ∧
      (¬ct.taken →
        sc.lin.pc + 1 ∈
          successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc
            (instrIndex t.kit.locIndex sc.instr)) := by
    rcases cr.jumps with ⟨e, htaken⟩ | ⟨c, e⟩ | ⟨cmp, lhs, rhs, e⟩ <;>
      simp [e, SelKit.instrLabels, defsOf, successors, instrIndex]
    exact fun hnot => by cases htaken.symm.trans hnot
  have patAt := h.at_
  rw [pp.patEq] at patAt
  have parts := PieceAt.append patAt
  have atBranch : sc.instrs[t.patternStart sc.fn sc.lin.pc + pd.pre.length]? = some pd.branch := by
    simpa using parts.2 0 (by simp)
  have hnext := h.next
  rw [pp.patEq] at hnext
  simp only [List.length_append, List.length_singleton] at hnext
  have branchStep :
    t.stepCode sc.instrs (t.patternStart sc.fn sc.lin.pc + pd.pre.length) pd.next =
      some { pc := t.patternStart sc.fn ct.nextPc, state := pd.next } := by
    have target := cr.target
    have ctl := pp.ctl
    cases ht : ct.taken <;> simp only [ht, ite_true, Bool.false_eq_true, ite_false] at target ctl
    · rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨-, ⟨⟩⟩
      simp [stepCode, atBranch, ctl, holdsEq, target, hnext, Nat.add_assoc]
    · have found :=
        labelIndex_lin tp.laws tp.patterns (ps := ⟨sc.fn, sc.instrs, sc.lin.pc⟩)
          ⟨h.sel, ⟨sc.instr, h.get, shape.1⟩, target⟩
      rcases ctl with ⟨holds, ctl, holdsEq⟩ | ⟨ctl, -⟩ <;> simp [stepCode, *]
  have succ :
    ct.nextPc ∈
      successors (t.kit.ctxOf sc.fn).live.code sc.lin.pc (instrIndex t.kit.locIndex sc.instr) := by
    have target := cr.target
    cases ht : ct.taken <;> simp only [ht, ite_true, Bool.false_eq_true, ite_false] at target
    · rw [target]
      exact shape.2.2.2 (by simp [ht])
    · exact shape.2.2.1 (by simp [ctxOf_live_code, findLabel_instrIndex, target])
  exact
    h.reachesFlow tp.laws (ft := ⟨{ sc.lin with pc := ct.nextPc }, pd.next, 1 + pd.pre.length⟩)
      { noDefs := shape.2.1
        succ
        same := ⟨rfl, rfl, rfl⟩
        le := by
          rw [pp.patEq]
          simp
          omega
        run :=
          (pp.run.codeSteps ⟨parts.1, h.agrees.spIn⟩).trans
            (CodeStepsIn.single (h.agrees.spIn.of_sp pp.run.sp) branchStep)
        writes := pp.writes
        sp := pp.run.sp }

/-- **The pattern of a jump simulates Lin's step.** -/
private theorem step_jmp {t : SelTarget} (tp : t.TargetProof) {b : StepBase t} {l q : Nat}
    (h : StepAt (b.withInstr (.jmp l))) (found : Lin.findLabel b.fn.code l = some q) :
    t.Reaches b.fn b.instrs b.frameAt b.lin { b.lin with pc := q } b.mach := by
  have hsel := h.selected
  exact
    h.cond tp (ct := ⟨l, q, true⟩)
      { jumps := .inl ⟨rfl, rfl⟩
        ran :=
          ⟨⟨[], t.kit.jmp l, b.mach⟩, by simpa [SelKit.selectInstr] using hsel.symm, .nil _,
            .inr ⟨tp.laws.ctl_jmp _, rfl⟩, [], .refl _, by simp⟩
        target := by simpa using found }

/-- The pattern of `jnz` with an immediate condition simulates Lin's step. -/
private theorem step_jnz_imm {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {value l next : Nat} (h : StepAt (b.withInstr (.jnz (.imm value) l)))
    (target :
      if BitVec.ofNat t.wordBits value ≠ 0 then Lin.findLabel b.fn.code l = some next
      else next = b.lin.pc + 1) :
    t.Reaches b.fn b.instrs b.frameAt b.lin { b.lin with pc := next } b.mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
  have word : (BitVec.ofNat t.wordBits value = 0) ↔ wordOf value t.wordBits = 0 := by
    simp [BitVec.toNat_eq, wordOf]
  split at selected
  · rename_i zero
    have hzero : wordOf value t.wordBits = 0 := by
      rw [← tp.laws.wordBits_kit]
      exact zero
    have pcNext : next = b.lin.pc + 1 := by simpa [word.mpr hzero] using target
    subst pcNext
    exact
      h.reachesFlow tp.laws (ft := ⟨{ b.lin with pc := b.lin.pc + 1 }, b.mach, 0⟩)
        { noDefs := by simp [defsOf]
          succ := by simp [successors, instrIndex]
          same := ⟨rfl, rfl, rfl⟩
          le := Nat.zero_le _
          run := by
            have hnext := h.next
            simp only [← selected, List.length_nil, Nat.add_zero] at hnext
            rw [hnext]
            exact .refl _ _
          writes := ⟨[], .refl _, by simp⟩
          sp := rfl }
  · rename_i nonzero
    have nz : ¬BitVec.ofNat t.wordBits value = 0 := by
      intro e
      have hzero := word.mp e
      rw [← tp.laws.wordBits_kit] at hzero
      exact nonzero hzero
    exact
      h.cond tp (ct := ⟨l, next, true⟩)
        { jumps := .inr (.inl ⟨_, rfl⟩)
          ran :=
            ⟨⟨[], t.kit.jmp l, b.mach⟩, selected.symm, .nil _, .inr ⟨tp.laws.ctl_jmp _, rfl⟩, [],
              .refl _, by simp⟩
          target := by
            simp only [ne_eq, nz, not_false_eq_true, ite_true] at target
            simpa using target }

/-- Operands and successor PC of a Lin `jnz` instruction. This is data. -/
private structure JnzSpec (R : Type) where
  /-- condition operand -/
  cond : Lin.Operand (Loc R)
  /-- branch target label -/
  label : Nat
  /-- successor Lin PC -/
  nextPc : Nat

/-- The pattern of `jnz` simulates Lin's step. -/
private theorem step_jnz {t : SelTarget} (tp : t.TargetProof) {b : StepBase t} {s : JnzSpec t.Reg}
    (h : StepAt (b.withInstr (.jnz s.cond s.label)))
    (target :
      if s.cond.eval b.lin.vals ≠ 0 then Lin.findLabel b.fn.code s.label = some s.nextPc
      else s.nextPc = b.lin.pc + 1) :
    t.Reaches b.fn b.instrs b.frameAt b.lin { b.lin with pc := s.nextPc } b.mach := by
  rcases s with ⟨cond, l, next⟩
  cases cond with
  | imm value => exact step_jnz_imm tp h target
  | loc loc =>
    have selected := h.selected
    simp only [SelKit.selectInstr, SelCtx.src, Except.ok.injEq] at selected
    have used : loc ∈ usesOf (b.withInstr (.jnz (.loc loc) l)).instr := by
      simp [usesOf, operandLocs]
    have hrun :=
      tp.patterns.jnz_runs (t.kit.ctxOf b.fn) b.frameAt.sp b.mach loc l _ h.agrees.inBody
        (h.dstOk (.inl used))
        (h.agrees.live loc
          ((liveAt tp.laws (ps := ⟨b.fn, b.instrs, b.lin.pc⟩) (select_ok h.sel) h.get).reads loc
            used))
    match hrun with
    | ⟨pre, branch, holds, mid, hcode, hholds, hrunPre, hwrites, hstep⟩ =>
      exact
        h.cond tp (ct := ⟨l, next, b.lin.vals loc != 0⟩)
          { jumps := .inr (.inl ⟨_, rfl⟩)
            ran :=
              ⟨⟨pre, branch, mid⟩, selected.symm.trans hcode, hrunPre,
                .inl ⟨holds, hholds, hwrites⟩, hstep⟩
            target := by
              by_cases z : b.lin.vals loc = 0 <;>
                simp only [Lin.Operand.eval, ne_eq, bne_iff_ne, z, not_true_eq_false,
                  not_false_eq_true, ite_false, ite_true] at target ⊢ <;>
                exact target }

/-- Operands and successor PC of a Lin `jcmp` instruction. This is data. -/
private structure JcmpSpec (R : Type) where
  /-- comparison kind -/
  cmp : Lin.Cmp
  /-- left operand -/
  lhs : Lin.Operand (Loc R)
  /-- right operand -/
  rhs : Lin.Operand (Loc R)
  /-- branch target label -/
  label : Nat
  /-- successor Lin PC -/
  nextPc : Nat

/-- The pattern of `jcmp` simulates Lin's step. -/
private theorem step_jcmp {t : SelTarget} (tp : t.TargetProof) {b : StepBase t} {s : JcmpSpec t.Reg}
    (h : StepAt (b.withInstr (.jcmp s.cmp s.lhs s.rhs s.label)))
    (target :
      if s.cmp.eval (s.lhs.eval b.lin.vals) (s.rhs.eval b.lin.vals) then
        Lin.findLabel b.fn.code s.label = some s.nextPc
      else s.nextPc = b.lin.pc + 1) :
    t.Reaches b.fn b.instrs b.frameAt b.lin { b.lin with pc := s.nextPc } b.mach := by
  have selected := h.selected
  simp only [SelKit.selectInstr, Except.ok.injEq] at selected
  have x := h.operand tp.laws s.lhs (by simp [usesOf])
  have y := h.operand tp.laws s.rhs (by simp [usesOf])
  have hrun :=
    tp.patterns.jcmp_runs (t.kit.ctxOf b.fn) b.frameAt.sp b.mach s.cmp s.lhs s.rhs s.label _ _
      h.agrees.inBody x.1 y.1 x.2 y.2
  match hrun with
  | ⟨pre, branch, holds, mid, hcode, hholds, hrunPre, hwrites, hstep⟩ =>
    exact
      h.cond tp (ct :=
        ⟨s.label, s.nextPc, s.cmp.eval (s.lhs.eval b.lin.vals) (s.rhs.eval b.lin.vals)⟩)
        { jumps := .inr (.inr ⟨_, _, _, rfl⟩)
          ran :=
            ⟨⟨pre, branch, mid⟩, selected.symm.trans hcode, hrunPre, .inl ⟨holds, hholds, hwrites⟩,
              hstep⟩
          target }

end StepAt

/-- Whether a Lin instruction neither calls nor returns, so its pattern runs in `stepCode`. -/
@[expose]
public def instrStraight {L : Type} : Lin.Instr L → Bool
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .label _ | .jmp _ | .jnz .. | .jcmp .. | .tick _ => true
  | .call .. | .syscall .. | .ret _ => false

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

/-- Parameters of a conditional Lin branch step. This is data. -/
private structure BranchEval (L : Type) (wordBits : Nat) where
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the branch -/
  lin : Lin.State L wordBits
  /-- Lin state after the branch -/
  lin' : Lin.State L wordBits
  /-- target label of the branch -/
  label : Nat

/-- A running conditional branch step determines the target PC and successor state. -/
private theorem running_of_branch {L : Type} {wordBits : Nat} {b : BranchEval L wordBits} {P : Prop}
    [Decidable P]
    (e :
      (if P then Lin.State.jump b.code b.lin b.label else some (b.lin.next b.lin.vals)) =
        some (.running b.lin')) :
    ∃ q,
      (if P then Lin.findLabel b.code b.label = some q else q = b.lin.pc + 1) ∧
        b.lin' = { b.lin with pc := q } := by
  by_cases hP : P <;> simp only [hP, ↓reduceIte, Lin.State.jump] at e ⊢
  · obtain ⟨q, hq, h⟩ := running_of_map e
    exact ⟨q, hq, h⟩
  · exact ⟨b.lin.pc + 1, rfl, running_of_next e⟩

/-- Environment, call table, junk frame words, and next Lin state for dispatching a single
instruction step. This is data. -/
private structure LinStepCtx (t : SelTarget) where
  /-- machine execution environment -/
  env : t.Env
  /-- call handler -/
  calls : CallEnv t.wordBits
  /-- junk frame words supplied to Lin -/
  junk : Nat → Loc t.Reg → Word t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits

/-- Evidence that `instr` at `b` is a non-call, non-return instruction whose Lin step reaches
`ls.lin'`. This is proof-only evidence. -/
private structure StraightInstrStep (t : SelTarget) (b : StepBase t) (instr : Lin.Instr (Loc t.Reg))
    (ls : LinStepCtx t) : Prop where
  /-- selection and agreement hold at `b.withInstr instr` -/
  at_ : StepAt (b.withInstr instr)
  /-- `instr` is straight or a jump -/
  straight : instrStraight instr = true
  /-- Lin steps from `b.lin` to `ls.lin'` -/
  step :
    Lin.step (t.frameSetting ls.env ls.calls b.fn b.frameAt ls.junk) b.fn.code b.lin =
      some (.running ls.lin')

/-- Preconditions for dispatching memory and control-flow instructions. This is proof-only
evidence. -/
private structure MemCtrlStepReq (t : SelTarget) (b : StepBase t) (instr : Lin.Instr (Loc t.Reg))
    (ls : LinStepCtx t) : Prop where
  /-- straight-line step preconditions hold -/
  base : StraightInstrStep t b instr ls
  /-- `instr` is a memory access or branch -/
  kind :
    match instr with
    | .load .. | .store .. | .loadIdx .. | .storeIdx .. | .jmp _ | .jnz .. | .jcmp .. => True
    | _ => False

/-- Memory and control-flow instruction steps are simulated once `StepAt` is assembled. -/
private theorem selectStep_mem_ctrl {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {instr : Lin.Instr (Loc t.Reg)} {ls : LinStepCtx t} (req : MemCtrlStepReq t b instr ls) :
    t.Reaches b.fn b.instrs b.frameAt b.lin ls.lin' b.mach := by
  have h := req.base.at_
  have step := req.base.step
  cases instr with
  | load dst width addr offset =>
    rw [Backend.step_load _ h.get] at step
    obtain ⟨v, f, hlin⟩ := running_of_map step
    rw [hlin]
    exact StepAt.step_load (b := b) (s := ⟨dst, width, addr, offset, v⟩) tp h f
  | store width addr offset src =>
    rw [Backend.step_store _ h.get] at step
    obtain ⟨m, f, hlin⟩ := running_of_map step
    rw [hlin]
    exact StepAt.step_store (b := b) (s := ⟨width, addr, offset, src, m⟩) tp h f
  | loadIdx dst width base idx scale
    offset =>
    rw [Backend.step_loadIdx _ h.get] at step
    obtain ⟨v, f, hlin⟩ := running_of_map step
    rw [hlin]
    exact StepAt.step_loadIdx (b := b) (s := ⟨dst, width, base, idx, scale, offset, v⟩) tp h f
  | storeIdx width base idx scale offset
    src =>
    rw [Backend.step_storeIdx _ h.get] at step
    obtain ⟨m, f, hlin⟩ := running_of_map step
    rw [hlin]
    exact StepAt.step_storeIdx (b := b) (s := ⟨width, base, idx, scale, offset, src, m⟩) tp h f
  | jmp l =>
    rw [Backend.step_jmp _ h.get] at step
    obtain ⟨q, f, hlin⟩ := running_of_map step
    rw [hlin]
    exact StepAt.step_jmp (b := b) tp h f
  | jnz cond l =>
    rw [Backend.step_jnz _ h.get] at step
    obtain ⟨q, f, hlin⟩ := running_of_branch (b := ⟨b.fn.code, b.lin, ls.lin', l⟩) step
    dsimp only at f hlin
    rw [hlin]
    exact StepAt.step_jnz (b := b) (s := ⟨cond, l, q⟩) tp h f
  | jcmp cmp lhs rhs l =>
    rw [Backend.step_jcmp _ h.get] at step
    obtain ⟨q, f, hlin⟩ := running_of_branch (b := ⟨b.fn.code, b.lin, ls.lin', l⟩) step
    dsimp only at f hlin
    rw [hlin]
    exact StepAt.step_jcmp (b := b) (s := ⟨cmp, lhs, rhs, l, q⟩) tp h f
  | _ => exact False.elim req.kind

/-- Every non-call, non-return instruction step is simulated once `StepAt` is assembled. -/
private theorem selectStep_instr {t : SelTarget} (tp : t.TargetProof) {b : StepBase t}
    {instr : Lin.Instr (Loc t.Reg)} {ls : LinStepCtx t} (st : StraightInstrStep t b instr ls) :
    t.Reaches b.fn b.instrs b.frameAt b.lin ls.lin' b.mach := by
  have h := st.at_
  cases instr with
  | call sym _ _ _ => exact absurd st.straight (by simp [instrStraight])
  | syscall _ _ => exact absurd st.straight (by simp [instrStraight])
  | ret _ => exact absurd st.straight (by simp [instrStraight])
  | tick n =>
    have step := st.step
    rw [Backend.step_tick _ h.get, Option.some.injEq, Lin.Config.running.injEq] at step
    rw [← step]
    exact StepAt.step_tick (b := b) tp.laws h
  | mov dst src =>
    have step := st.step
    rw [Backend.step_mov _ h.get] at step
    rw [running_of_next step]
    exact StepAt.step_mov (b := b) tp h
  | bin dst op lhs rhs =>
    have step := st.step
    rw [Backend.step_bin _ h.get] at step
    rw [running_of_next step]
    exact StepAt.step_bin (b := b) (s := ⟨dst, op, lhs, rhs⟩) tp h
  | frameAddr dst offset =>
    have step := st.step
    rw [Backend.step_frameAddr _ h.get] at step
    rw [running_of_next step]
    exact StepAt.step_frameAddr (b := b) tp h
  | label l =>
    have step := st.step
    rw [Backend.step_label _ h.get] at step
    rw [running_of_next step]
    exact StepAt.step_label (b := b) tp.laws h
  | _ => exact selectStep_mem_ctrl tp ⟨st, trivial⟩

/-- A pattern that neither calls nor returns simulates Lin's step. From a machine state that
agrees with a Lin state at the start of the pattern of Lin's next instruction, `stepCode` runs
the selected instructions to the start of the pattern of the instruction after Lin's step, in a
state that agrees with Lin's state there. -/
public theorem selectStep {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.StraightStepCtx} (req : t.StraightStepAt c) :
    t.Reaches c.image.fn c.image.instrs c.frameAt c.lin c.lin' c.mach := by
  obtain ⟨junk, step⟩ := req.step
  cases hget : c.image.fn.code[c.lin.pc]? with
  | none =>
    have hs := req.straight
    simp [hget] at hs
  | some
    instr =>
    obtain ⟨pat, pAt⟩ := pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.sel hget
    let b : StepBase t := ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, pat⟩
    have h : StepAt (b.withInstr instr) :=
      ⟨req.sel, req.agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
    have hs := req.straight
    simp only [hget, Option.any_some] at hs
    exact
      selectStep_instr ⟨laws, patterns⟩ (b := b) (ls := ⟨c.image.env, c.image.calls, junk, c.lin'⟩)
        ⟨h, hs, step⟩

end SelTarget

end Millipede.Backend

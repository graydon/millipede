module

public import Millipede.Backend.SelReturn

/-!
# The pattern of a call and the shared external-step envelope

`EffectEnvelope.run` proves a shared four-phase simulation envelope for direct calls, hidden-return
calls, and system calls. Phase 1 runs pre-step moves writing below the spill area as `PreWrites`
specifies, Phase 2 executes the external call or trap keeping the frame via `FrameKept` or exiting
early, and Phase 3 runs an optional post-step bridge followed by trailing post-step moves that
restore state and write destinations.

`call_pattern` instantiates `EffectEnvelope.run` once for both direct and hidden-return calls
through `CallMode`. It places stack and register arguments via `call_args_run`, runs the callee or
C-call step via `call_runs_mode`, and moves results when direct via `call_results_run`.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's step at a call or a system call -/

/-- Lin's step at a call or a system call of a placed selected function, from a machine state at
the start of its pattern that agrees with Lin. This is proof-only evidence. -/
public structure CallStepAt (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) : Prop where
  /-- the function is selected, assembled and placed, and its callees realise their meanings -/
  placed : t.SelPlaced image
  /-- the machine is at the start of the pattern of Lin's next instruction and agrees with Lin -/
  at_ : t.AtPattern image frameAt lin mach
  /-- the call's stack holds the function's frame and its callees' stacks -/
  stack : t.stackNeed image.placement image.fn ≤ frameAt.top - frameAt.low
  /-- the call's stack starts at least the stack of a return address above zero -/
  low : t.retBytes ≤ frameAt.low
  /-- Lin steps from `lin` to `lin'`, with some junk words for the destroyed locations -/
  step :
    ∃ junk,
      Lin.step (t.frameSetting image.env image.calls image.fn frameAt junk) image.fn.code lin =
        some (.running lin')

/-- Outcome of simulating one Lin step on the machine. The machine runs from `mach` to `mach'`
within the call's stack, reaching the start of the next pattern agreeing with `lin'` or exiting
early with a prefix of Lin's events, in at most twice the longest pattern of any Lin instruction of
the function plus any callee step charge. This is proof-only evidence. -/
public structure CallStepDone (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (pc : Nat)
    (lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) (steps : Nat) (mach' : t.State) :
    Prop where
  /-- the machine runs from `mach` to `mach'` in `steps` steps -/
  ran : t.stepN image.env steps mach = some mach'
  /-- the stack pointer stays within `[frameAt.low, frameAt.top]` -/
  within : t.SpWithin image.env mach steps frameAt.low frameAt.top
  /-- `mach'` is at the next pattern agreeing with `lin'` or exited early with a prefix of Lin's
  events -/
  outcome :
    t.AtPattern image frameAt lin' mach' ∨
      t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach'
  /-- step count is bounded by twice `maxInstrLen` plus any call charge at `pc` -/
  stepsLe :
    ∀ callCost,
      image.CostsLe callCost → steps ≤ 2 * t.kit.maxInstrLen image.fn + image.callCharge callCost pc

/-- An early exit stays one against an outcome whose events extend the outcome's. -/
public theorem ExitedEarly.extend {t : SelTarget} {outcome outcome' : CallOutcome t.wordBits}
    {final : t.State} (exit : t.ExitedEarly outcome final)
    (world : outcome.world <+: outcome'.world) : t.ExitedEarly outcome' final :=
  ⟨exit.ended, exit.eventsPrefix.trans world, exit.lastExits⟩

/-- A run of the machine from `mach` within the call's stack to `mid`, running at the instruction
`index` of the placed code. This is proof-only evidence. -/
public structure Reached (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (mach : t.State)
    (steps index : Nat) (mid : t.State) : Prop where
  /-- the machine runs from `mach` to `mid` -/
  ran : t.stepN image.env steps mach = some mid
  /-- the stack pointer stays in the call's stack -/
  within : t.SpWithin image.env mach steps frameAt.low frameAt.top
  /-- `mid` is at the instruction -/
  pc : t.pc mid = codeAddr image.placement image.asm index t.wordBits
  /-- the process is running -/
  running : t.exitStatus mid = none
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem mid) image.placement.code

/-- Parameters for completing a reached machine state with a trailing `CodeStepsIn` run. This is
data. -/
public structure ReachedDoneCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- starting machine state -/
  mach : t.State
  /-- intermediate reached machine state -/
  mid : t.State
  /-- final machine state after the trailing code run -/
  after : t.State
  /-- machine steps taken from `mach` to `mid` -/
  steps : Nat
  /-- instruction index at `mid` -/
  index : Nat
  /-- number of `stepCode` steps from `mid` to `after` -/
  count : Nat
  /-- Lin instruction index of the simulated step -/
  pc : Nat

/-- Preconditions for completing a reached machine state into `CallStepDone`. This is proof-only
evidence. -/
public structure ReachedDoneReq (t : SelTarget) (c : t.ReachedDoneCtx) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.image
  /-- `c.mid` is reached from `c.mach` at `c.index` -/
  reached : t.Reached c.image c.frameAt c.mach c.steps c.index c.mid
  /-- `stepCode` runs from `c.mid` to the start of `c.lin'.pc`'s pattern -/
  run :
    t.CodeStepsIn c.image.instrs c.frameAt.low c.frameAt.top c.count c.index c.mid
      (t.patternStart c.image.fn c.lin'.pc) c.after
  /-- `c.after` agrees with `c.lin'` -/
  agrees : t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin' c.after
  /-- total steps stay within the `CallStepDone` bound -/
  bound :
    ∀ callCost,
      c.image.CostsLe callCost →
        c.steps + 2 * c.count ≤ 2 * t.kit.maxInstrLen c.image.fn + c.image.callCharge callCost c.pc

/-- The machine answers Lin's step when a run reaches an instruction from which `stepCode` runs to
the start of the next pattern in a state agreeing with Lin's next state. Each `stepCode` step takes
at most two machine steps, staying within the `CallStepDone` bound. -/
public theorem Reached.done {t : SelTarget} (laws : t.Laws) {c : t.ReachedDoneCtx}
    (req : t.ReachedDoneReq c) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.pc c.lin' c.mach steps mach' := by
  let site : t.MachineSite :=
    ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm, c.frameAt.low, c.frameAt.top⟩
  obtain ⟨more, machRun⟩ :=
    CodeStepsIn.machine laws (site := site)
      ⟨req.run, req.placed.placedIn req.reached.codeIn, req.reached.running, req.agrees.spIn⟩
  have hmore := machRun.ran
  have within := machRun.within
  rw [← req.reached.pc, laws.withPc_pc] at hmore within
  refine
    ⟨c.steps + more,
      t.withPc c.after
        (codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin'.pc) t.wordBits),
      ?_, req.reached.within.append ⟨_, req.reached.ran, within⟩, ?_, fun cost le =>
      Nat.le_trans (Nat.add_le_add_left machRun.stepsLe c.steps) (req.bound cost le)⟩
  · rw [stepN_add, req.reached.ran, Option.bind_some]
    exact hmore
  · exact
      .inl
        ⟨((req.placed.placedIn req.reached.codeIn).of_kept (site :=
              ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm⟩)
              (MemKept.of_stepN laws more hmore)).codeIn,
          req.agrees.withPc laws (a := ⟨t.kit.ctxOf c.image.fn, c.frameAt, c.lin', c.after⟩) _,
          laws.pc_withPc _ _⟩

/-- An index past every instruction of a function, where no location is live. -/
@[expose]
public def pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
  (t.kit.ctxOf fn).live.before.length

/-- No location is live past the code. -/
private theorem liveBefore_pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).live.liveBefore (t.pastCode fn) = [] := by simp [LiveInfo.liveBefore, pastCode]

/-! ## The frame across a call or a system call -/

/-- A caller-saved or scratch register is not callee-saved. -/
public theorem not_callee {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (h : r ∈ t.kit.conv.callerSaved ∨ r ∈ t.kit.conv.scratch) : r ∉ t.kit.conv.calleeSaved :=
  fun callee =>
  let alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
  h.elim (fun h => (laws.saved_ok r alloc.1 alloc.2).2 ⟨h, callee⟩) (alloc.2 ·)

/-- A byte of the call's stack strictly below the current frame is hidden from Lin. -/
private theorem FrameAt.below_hidden {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg}
    {a : Nat} (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top) :
    frameAt.low ≤ a → a < frameAt.sp.toNat → frameAt.hidden frame a = true := by
  intro lo hi
  have := dataOffset_le frame
  exact (FrameAt.inStack_hidden (frame := frame) lo (by omega) (.inl (by omega))).2

/-- A change of the machine from `state` to `next` across a call or a trap that keeps what
agreement past the code needs, with Lin's memory `linMem` a view of the machine's. This is
proof-only evidence. -/
public structure FrameKept (t : SelTarget) (frameAt : t.FrameAt) (frame : Frame t.Reg)
    (state next : t.State) (linMem : Memory) : Prop where
  /-- the stack pointer is kept -/
  sp : t.regs next t.sp = t.regs state t.sp
  /-- the callee-saved registers are kept -/
  callee : ∀ r ∈ t.kit.conv.calleeSaved, t.regs next r = t.regs state r
  /-- a kept register that holds a value still holds one -/
  defRegs : ∀ r ∈ t.keptRegs, (t.regs state r).isSome → (t.regs next r).isSome
  /-- Lin's memory is a view of the machine's -/
  view : MemView linMem (t.mem next) (frameAt.hidden frame)
  /-- a hidden byte outside the stack below the frame is kept -/
  hidden :
    ∀ a,
      frameAt.hidden frame a = true →
        (a < frameAt.low ∨ frameAt.sp.toNat ≤ a) → (t.mem next).bytes a = (t.mem state).bytes a
  /-- the regions are kept -/
  regions : (t.mem next).regions = (t.mem state).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- the process is running -/
  running : t.exitStatus next = none

/-- A frame word below the data block reads the same across a change that keeps the frame. -/
private theorem frameKept_slot {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {state next : t.State} {linMem : Memory}
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) :
    ∀ {lin : Lin.State (Loc t.Reg) t.wordBits} {offset : Nat},
      t.Agrees (t.kit.ctxOf fn) frameAt lin state →
        offset + t.wordBytes ≤ (t.frameOf fn).dataOffset →
        t.spotValue next (.slot offset) = t.spotValue state (.slot offset) := by
  intro lin offset agrees below
  have frameTop := agrees.frameTop
  have := (frame_words (t.frameOf fn)).2.2.2
  have := agrees.noWrap
  rw [ctxOf_frame] at frameTop
  simp only [spotValue, kept.sp, agrees.sp, Option.bind_some, wordAt,
    wordAt_addr _ (show frameAt.sp.toNat + offset < 2 ^ t.wordBits by omega)]
  exact
    load8_congr kept.regions
      (fun _ _ =>
        kept.hidden _
          (FrameAt.private_byte (frame := t.frameOf fn) (w := frameAt.sp.toNat + offset)
              ⟨⟨by omega, by omega⟩, by omega, by omega, frameTop, agrees.stackWritable.1⟩).2.1
          (by omega))
      fun _ _ => by rw [kept.defined, agrees.defined]

/-- Evidence that pre-call or pre-trap code writing `regs` and `words` preserves `sp`, touches no
callee-saved register, and writes only below the spill slots. This is proof-only evidence. -/
public structure PreWritesWith (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (mach mid : t.State) (regs : List t.Reg) (words : List Nat) : Prop where
  /-- only `regs` and `words` were written -/
  writes : t.Writes regs words mach mid
  /-- the stack pointer is unchanged -/
  sp : t.regs mid t.sp = t.regs mach t.sp
  /-- no written register is callee-saved -/
  notCallee : ∀ r ∈ regs, r ∉ t.kit.conv.calleeSaved
  /-- every written word lies between `frameAt.sp` and the first spill slot -/
  below :
    ∀ w ∈ words,
      frameAt.sp.toNat ≤ w ∧ w + t.wordBytes ≤ frameAt.sp.toNat + (t.frameOf fn).spillOffset 0

/-- The code before a call or a trap, from `mach` to `mid`, writes no callee-saved register and
only words of the frame below the spill slots, and keeps the stack pointer. -/
@[expose]
public def PreWrites (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (mach mid : t.State) : Prop :=
  ∃ regs words, t.PreWritesWith fn frameAt mach mid regs words

/-- The state before a call or a trap agrees with Lin past the code, where no location is live. -/
private theorem agrees_at_call {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach mid : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) :
    t.PreWrites fn frameAt mach mid →
      t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn } mid := by
  rintro ⟨regs, words, pw⟩
  refine
    agrees.of_writes (ps :=
      ⟨t.kit.ctxOf fn, frameAt, lin, { lin with pc := t.pastCode fn }, mach, mid⟩)
      { writes :=
          ⟨⟨regs, words, pw.writes, fun _ hr cal => absurd cal (pw.notCallee _ hr), fun _ hw =>
              ⟨(pw.below _ hw).1, by
                have := (pw.below _ hw).2
                simp only [ctxOf_frame, Frame.spillOffset, Frame.dataOffset, roundUp16] at this ⊢
                omega⟩⟩,
            pw.sp⟩
        memEq := rfl
        worldEq := rfl
        live := fun _ h => by
          rw [liveBefore_pastCode] at h
          cases h }

/-- A word the spot of a location of `dsts` names is the spill slot of one of them. -/
private theorem mem_spotWords {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {base : BitVec t.wordBits}
    {dsts : List (Loc t.Reg)} {w : Nat}
    (hw : w ∈ (dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords base)) :
    ∃ n, Loc.stack n ∈ dsts ∧ w = base.toNat + (t.frameOf fn).spillOffset n := by
  obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  cases l <;> simp [SelCtx.spot, spotWords] at hw
  exact ⟨_, hl, hw⟩

/-- Parameters for re-indexing `Writes` at a different program counter. This is data. -/
public structure WritesCtx (t : SelTarget) where
  /-- registers allowed to change -/
  regs : List t.Reg
  /-- memory word addresses allowed to change -/
  words : List Nat
  /-- starting machine state -/
  state : t.State
  /-- ending machine state -/
  next : t.State

/-- Code that writes as `PreWrites` says does so whatever the next address is set to after it. -/
private theorem PreWrites.withPc {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {mach mid : t.State} (pre : t.PreWrites fn frameAt mach mid) :
    ∀ addr, t.PreWrites fn frameAt mach (t.withPc mid addr) := by
  intro addr
  obtain ⟨regs, words, pw⟩ := pre
  refine
    ⟨regs, words,
      ⟨⟨fun x h => by simpa [laws.regs_withPc] using pw.writes.regs x h, fun x h => by
          simpa [laws.regs_withPc] using pw.writes.defRegs x h, by
          simpa [laws.world_withPc] using pw.writes.world, by
          simpa [laws.exitStatus_withPc] using pw.writes.exitStatus⟩,
        fun x h => by simpa [laws.mem_withPc] using pw.writes.bytes x h, by
        simpa [laws.mem_withPc] using pw.writes.regions, fun x => by
        simpa [laws.undef_withPc] using pw.writes.defined x⟩,
      by simpa [laws.regs_withPc] using pw.sp, pw.notCallee, pw.below⟩

/-! ## Four-phase external-step envelope -/

/-- Data of a four-phase external-effect pattern shared by direct calls, hidden-return calls, and
system calls: pre-step moves `pre`, middle instruction `instr`, post-step bridge `postHead`,
trailing post-step moves `postTail`, and destination locations `dsts`. This is data. -/
public structure EffectEnvelope (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the pattern -/
  mach : t.State
  /-- machine state after `pre` -/
  mid : t.State
  /-- straight instructions before the call or trap -/
  pre : List t.Instr
  /-- the call or trap instruction -/
  instr : t.Instr
  /-- straight instructions immediately after `instr` before `FrameKept` holds -/
  postHead : List t.Instr
  /-- straight instructions after `FrameKept` restoring state and writing destinations -/
  postTail : List t.Instr
  /-- destination locations written by the step -/
  dsts : List (Loc t.Reg)

namespace EffectEnvelope

/-- Instruction index of the middle call or trap instruction. -/
public abbrev callIndex {t : SelTarget} (e : t.EffectEnvelope) : Nat :=
  t.patternStart e.image.fn e.lin.pc + e.pre.length

/-- Code address of the middle call or trap instruction. -/
public abbrev callAddr {t : SelTarget} (e : t.EffectEnvelope) : BitVec t.wordBits :=
  codeAddr e.image.placement e.image.asm e.callIndex t.wordBits

/-- Code address of the instruction immediately after the call or trap. -/
public abbrev retAddr {t : SelTarget} (e : t.EffectEnvelope) : BitVec t.wordBits :=
  codeAddr e.image.placement e.image.asm (e.callIndex + 1) t.wordBits

/-- Machine state after `e.pre` positioned at the call or trap address. -/
public abbrev midAtCall {t : SelTarget} (e : t.EffectEnvelope) : t.State :=
  t.withPc e.mid e.callAddr

/-- Full instruction pattern assembled from the four phases. -/
public abbrev pattern {t : SelTarget} (e : t.EffectEnvelope) : List t.Instr :=
  e.pre ++ e.instr :: (e.postHead ++ e.postTail)

end EffectEnvelope

/-- Frame-preservation evidence across an `EffectEnvelope` from `e.mach` through `e.midAtCall`
and `final` to `after`. This is proof-only evidence. -/
public structure EffectAround {t : SelTarget} (e : t.EffectEnvelope) (final after : t.State) :
    Prop where
  /-- the starting machine state agrees with `e.lin` -/
  agrees : t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt e.lin e.mach
  /-- Phase 1 pre-step code satisfies `PreWrites` -/
  pre : t.PreWrites e.image.fn e.frameAt e.mach e.midAtCall
  /-- Phase 2 keeps the frame with `e.lin'.mem` -/
  kept : t.FrameKept e.frameAt (t.frameOf e.image.fn) e.midAtCall final e.lin'.mem
  /-- Phase 3 writes only destination spots and allowed registers -/
  post :
    ∃ regs,
      t.Writes regs ((e.dsts.map (t.kit.ctxOf e.image.fn).spot).flatMap (t.spotWords e.frameAt.sp))
          final after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ e.dsts
  /-- Phase 3 preserves the stack pointer -/
  sp : t.regs after t.sp = t.regs final t.sp

namespace EffectAround

/-- A callee-saved register that is no destination holds after the envelope what it held before. -/
private theorem reg {t : SelTarget} {e : t.EffectEnvelope} {final after : t.State}
    (around : EffectAround e final after) {r : t.Reg} (callee : r ∈ t.kit.conv.calleeSaved) :
    Loc.reg r ∉ e.dsts → t.regs after r = t.regs e.mach r := by
  intro notDst
  obtain ⟨_, _, pw⟩ := around.pre
  obtain ⟨_, postWrites, postIn⟩ := around.post
  rw [postWrites.regs r fun h => notDst (postIn r h callee), around.kept.callee r callee,
    pw.writes.regs r fun h => pw.notCallee r h callee]

/-- A spill slot that is no destination holds after the envelope what it held before. -/
public theorem slot {t : SelTarget} (laws : t.Laws) {e : t.EffectEnvelope} {final after : t.State}
    (around : EffectAround e final after) {n : Nat} :
    Loc.stack n ∉ e.dsts →
      n < (t.frameOf e.image.fn).spillSlots →
      t.spotValue after (.slot ((t.frameOf e.image.fn).spillOffset n)) =
        t.spotValue e.mach (.slot ((t.frameOf e.image.fn).spillOffset n)) := by
  intro notDst hlt
  have agrees := around.agrees
  have := agrees.frameTop
  have := agrees.noWrap
  have fw := frame_words (t.frameOf e.image.fn)
  have hwb : (t.frameOf e.image.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have below :
    (t.frameOf e.image.fn).spillOffset n + t.wordBytes ≤ (t.frameOf e.image.fn).dataOffset := by
    rw [← hwb]
    exact (t.frameOf e.image.fn).spill_below_data n hlt
  obtain ⟨_, _, pw⟩ := around.pre
  rw [hwb] at fw
  obtain ⟨_, postWrites, -⟩ := around.post
  have atCall := agrees_at_call agrees around.pre
  have spMid := atCall.sp
  have fits : e.frameAt.sp.toNat + (t.frameOf e.image.fn).spillOffset n < 2 ^ t.wordBits := by
    simp only [ctxOf_frame] at *
    omega
  rw [postWrites.slot_apart
      ⟨_, around.sp.trans (around.kept.sp.trans spMid), around.kept.sp.trans spMid,
        around.kept.defined, fun w hw => by
        obtain ⟨n', hn', rfl⟩ := mem_spotWords hw
        have hne : n ≠ n' := fun h =>
          notDst
            (by
              rw [h]
              exact hn')
        have := fw.2.1 n n' hne
        rw [wordAt_addr _ fits]
        omega⟩,
    frameKept_slot around.kept atCall below,
    pw.writes.slot_apart
      ⟨_, pw.sp.trans agrees.sp, agrees.sp, agrees.defined, fun w hw => by
        have := pw.below w hw
        rw [wordAt_addr _ fits]
        simp only [Frame.spillOffset] at this ⊢
        omega⟩]

end EffectAround

/-- Guarantees established by Phase 1 (`e.pre`) at the call or trap instruction address. This is
proof-only evidence. -/
public structure EffectMidReady (t : SelTarget) (e : t.EffectEnvelope) : Prop where
  /-- the instruction at `e.callIndex` is `e.instr` -/
  instr : e.image.instrs[e.callIndex]? = some e.instr
  /-- executable code remains placed at `e.midAtCall` -/
  codeIn : t.CodeIn e.image.env (t.mem e.midAtCall) e.image.placement.code
  /-- pre-step writes hold at `e.midAtCall` -/
  pre : t.PreWrites e.image.fn e.frameAt e.mach e.midAtCall
  /-- `e.midAtCall` agrees with Lin past the code -/
  agreesMid :
    t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt { e.lin with pc := t.pastCode e.image.fn }
      e.midAtCall

/-- Evidence that `next` returns to `e.retAddr` and `e.postHead` bridges `next` to `final`,
keeping the frame and updating Lin's memory and event log. This is proof-only evidence. -/
public structure EffectKept (t : SelTarget) (e : t.EffectEnvelope) (next final : t.State) :
    Prop where
  /-- `next` starts at `e.retAddr` -/
  pc : t.pc next = e.retAddr
  /-- `e.postHead` runs straight from `next` to `final` -/
  runHead : t.Straight e.postHead next final
  /-- `final` keeps the frame with Lin's updated memory -/
  kept : t.FrameKept e.frameAt (t.frameOf e.image.fn) e.midAtCall final e.lin'.mem
  /-- machine events at `final` match `e.lin'.world` -/
  world : t.world final = e.lin'.world
  /-- Lin memory regions are preserved -/
  regions : e.lin'.mem.regions = e.lin.mem.regions

/-- A frame slot below the data block reads the same across an `EffectKept` transition. -/
public theorem EffectKept.slot {t : SelTarget} {e : t.EffectEnvelope} {next final : t.State}
    (ek : t.EffectKept e next final) (mid : t.EffectMidReady e) (offset : Nat) :
    offset + t.wordBytes ≤ (t.frameOf e.image.fn).dataOffset →
      t.spotValue final (.slot offset) = t.spotValue e.midAtCall (.slot offset) :=
  frameKept_slot ek.kept mid.agreesMid

/-- Post-step write and liveness evidence establishing agreement after `e.postTail` runs from
`final` to `after`. This is proof-only evidence. -/
public structure EffectPostDone (t : SelTarget) (e : t.EffectEnvelope) (final after : t.State) :
    Prop where
  /-- `e.postTail` runs straight from `final` to `after` -/
  straight : t.Straight e.postTail final after
  /-- `e.postTail` writes only destination spots and non-callee-saved or destination registers -/
  post :
    ∃ regs,
      t.Writes regs ((e.dsts.map (t.kit.ctxOf e.image.fn).spot).flatMap (t.spotWords e.frameAt.sp))
          final after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ e.dsts
  /-- every location live before `e.lin'.pc` holds its new Lin word in `after` -/
  live :
    EffectAround e final after →
      ∀ loc,
        ((t.kit.ctxOf e.image.fn).live.liveBefore e.lin'.pc).contains (t.kit.locIndex loc) = true →
          t.spotValue after ((t.kit.ctxOf e.image.fn).spot loc) = some (e.lin'.vals loc)

/-- Outcome of Phase 2 (`e.instr`): bounded machine steps within `[frameAt.low, frameAt.top]` to
`next`, ending in either a normal return through `EffectKept` and `EffectPostDone` or an early
exit. This is proof-only evidence. -/
public structure EffectStepOut (t : SelTarget) (e : t.EffectEnvelope) (steps : Nat)
    (next : t.State) : Prop where
  /-- step count is bounded by `1 + callCharge` -/
  stepsLe : ∀ callCost, e.image.CostsLe callCost → steps ≤ 1 + e.image.callCharge callCost e.lin.pc
  /-- machine runs from `e.midAtCall` to `next` in `steps` steps -/
  ran : t.stepN e.image.env steps e.midAtCall = some next
  /-- stack pointer stays inside `[e.frameAt.low, e.frameAt.top]` -/
  within : t.SpWithin e.image.env e.midAtCall steps e.frameAt.low e.frameAt.top
  /-- either the step returns normally through `e.postHead ++ e.postTail` or exits early -/
  done :
    (∃ final,
        t.EffectKept e next final ∧
          (t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt
              { e.lin with
                pc := t.pastCode e.image.fn, mem := e.lin'.mem, world := e.lin'.world }
              final →
            ∃ after, t.EffectPostDone e final after)) ∨
      t.ExitedEarly { results := [], mem := e.lin'.mem, world := e.lin'.world } next

/-- Preconditions for simulating a four-phase external-effect pattern via `EffectEnvelope.run`.
This is proof-only evidence. -/
public structure EffectEnvelopeReq (t : SelTarget) (e : t.EffectEnvelope) : Prop where
  /-- the four-phase pattern sits at `patternStart` and ends at the next pattern's start -/
  shape :
    PieceAt e.image.instrs e.pattern (t.patternStart e.image.fn e.lin.pc) ∧
      t.patternStart e.image.fn e.lin'.pc = t.patternStart e.image.fn e.lin.pc + e.pattern.length
  /-- the pattern length is within `maxInstrLen` -/
  patLen : e.pattern.length ≤ t.kit.maxInstrLen e.image.fn
  /-- Phase 1 runs `e.pre` straight and satisfies `PreWrites` -/
  runPre : t.Straight e.pre e.mach e.mid ∧ t.PreWrites e.image.fn e.frameAt e.mach e.mid
  /-- every destination is accepted by selection -/
  dstsOk : ∀ loc ∈ e.dsts, t.kit.locOk e.image.fn loc = true
  /-- every callee-saved destination register is saved by the prologue -/
  dstsSaved :
    ∀ r, Loc.reg r ∈ e.dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf e.image.fn).savedRegs
  /-- Phase 2 and Phase 3 execute `e.instr` and its post-step continuation from `EffectMidReady` -/
  external : t.EffectMidReady e → ∃ steps next, t.EffectStepOut e steps next

/-- Agreement past the code survives an `EffectKept` transition. -/
private theorem agrees_past {t : SelTarget} {e : t.EffectEnvelope} {next final : t.State}
    (agrees :
      t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt { e.lin with pc := t.pastCode e.image.fn }
        e.midAtCall)
    (ek : t.EffectKept e next final) :
    t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt
      { e.lin with
        pc := t.pastCode e.image.fn, mem := e.lin'.mem, world := e.lin'.world }
      final := by
  have kept := ek.kept
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  have dl := dataOffset_le (t.frameOf e.image.fn)
  exact
    { agrees with
      live := fun _ h => by
        rw [liveBefore_pastCode] at h
        cases h
      sp := kept.sp.trans agrees.sp
      mem := kept.view
      world := ek.world
      running := kept.running
      defined := kept.defined
      regions := kept.regions.trans agrees.regions
      keptDefined := fun r hr => kept.defRegs r hr (agrees.keptDefined r hr)
      unsavedKept := fun r cal ns => (kept.callee r cal).trans (agrees.unsavedKept r cal ns)
      stackWritable :=
        ⟨low, by
          rw [(access_of_regions kept.regions _ _).2]
          exact agrees.stackWritable.2⟩
      callerKept := fun a cal o =>
        (kept.hidden a (FrameAt.callerHidden_hidden cal o)
              (by
                rw [FrameAt.inStack, inRange_false_iff] at o
                rw [ctxOf_frame] at frameTop
                omega)).trans
          (agrees.callerKept a cal o)
      savedKept := fun a h =>
        (kept.hidden a (FrameAt.savedArea_hidden h frameTop low)
              (by
                simp only [FrameAt.savedArea, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
                omega)).trans
          (agrees.savedKept a h)
      leaveView := fun a h =>
        agrees.leaveView a (by simpa only [leaveFrame, Memory.readable, ek.regions] using h) }

/-- Completing `EffectPostDone` against `agrees_past` produces post-step `Agrees` for `e.lin'`. -/
private theorem effect_post_agrees {t : SelTarget} (laws : t.Laws) {e : t.EffectEnvelope}
    {next final after : t.State} (req : t.EffectEnvelopeReq e) (mid : t.EffectMidReady e) :
    t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt e.lin e.mach →
      t.EffectKept e next final →
      t.EffectPostDone e final after →
      t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt e.lin' after := by
  intro agrees ek postDone
  obtain ⟨regs, post, postIn⟩ := postDone.post
  have := (frame_words (t.frameOf e.image.fn)).2.2.2
  have past := agrees_past mid.agreesMid ek
  have around : EffectAround e final after :=
    ⟨agrees, mid.pre, ek.kept, ⟨regs, post, postIn⟩, postDone.straight.sp⟩
  refine
    past.of_writes (ps :=
      ⟨t.kit.ctxOf e.image.fn, e.frameAt,
        { e.lin with
          pc := t.pastCode e.image.fn, mem := e.lin'.mem, world := e.lin'.world },
        e.lin', final, after⟩)
      { writes :=
          ⟨⟨regs, _, post, fun r hr cal => .inl (req.dstsSaved r (postIn r hr cal) cal), fun w hw =>
              by
              obtain ⟨n, hn, rfl⟩ := mem_spotWords hw
              have := ((locOk_spot laws (req.dstsOk _ hn)).2.2 n rfl).2
              dsimp only
              refine ⟨by omega, ?_⟩
              rw [ctxOf_frame]
              omega⟩,
            postDone.straight.sp⟩
        memEq := rfl
        worldEq := rfl
        live := postDone.live around }

/-- Four-phase external-step simulation theorem. Runs `e.pre` to `e.midAtCall`, invokes
`req.external` for the middle call or trap, and on normal return composes `e.postHead ++ e.postTail`
via `Reached.done` within the step budget `2 * maxInstrLen + callCharge`. -/
public theorem EffectEnvelope.run {t : SelTarget} (laws : t.Laws) {e : t.EffectEnvelope}
    (at_ : t.CallStepAt e.image e.frameAt e.lin e.lin' e.mach) (req : t.EffectEnvelopeReq e) :
    ∃ steps mach', t.CallStepDone e.image e.frameAt e.lin.pc e.lin' e.mach steps mach' := by
  have agrees := at_.at_.agrees
  have placedIn := at_.placed.placedIn at_.at_.codeIn
  have pieces := PieceAt.append req.shape.1
  obtain ⟨runPre, hpre⟩ := req.runPre
  -- Phase 1: run pre-step moves to `e.midAtCall`.
  let site : t.MachineSite :=
    ⟨e.image.env, e.image.placement, e.image.instrs, e.image.asm, e.frameAt.low, e.frameAt.top⟩
  obtain ⟨first, firstRun⟩ :=
    CodeStepsIn.machine laws (site := site)
      ⟨runPre.codeSteps ⟨pieces.1, agrees.spIn⟩, placedIn, agrees.running,
        agrees.spIn.of_sp runPre.sp⟩
  have hfirst := firstRun.ran
  have withinFirst := firstRun.within
  have firstLe := firstRun.stepsLe
  rw [show
      codeAddr e.image.placement e.image.asm (t.patternStart e.image.fn e.lin.pc) t.wordBits =
        t.pc e.mach
      from at_.at_.pc.symm,
    laws.withPc_pc] at hfirst withinFirst
  have midCodeIn : t.CodeIn e.image.env (t.mem e.midAtCall) e.image.placement.code :=
    (placedIn.of_kept (site := ⟨e.image.env, e.image.placement, e.image.instrs, e.image.asm⟩)
        (MemKept.of_stepN laws first hfirst)).codeIn
  have preAtCall := hpre.withPc laws e.callAddr
  have midReady : t.EffectMidReady e :=
    ⟨pieces.2 0 (Nat.zero_lt_succ _), midCodeIn, preAtCall, agrees_at_call agrees preAtCall⟩
  -- Phase 2: run the external call or trap instruction.
  obtain ⟨steps, next, stepOut⟩ := req.external midReady
  have ran : t.stepN e.image.env (first + steps) e.mach = some next := by
    rw [stepN_add, hfirst, Option.bind_some]
    exact stepOut.ran
  have patLen := req.patLen
  simp only [EffectEnvelope.pattern, List.length_append, List.length_cons] at patLen
  -- Phase 3 & 4: finish normal return via `Reached.done` or propagate early exit.
  rcases stepOut.done with ⟨final, ek, postFn⟩ | early
  · obtain ⟨after, postDone⟩ := postFn (agrees_past midReady.agreesMid ek)
    have runPost := ek.runHead.append postDone.straight
    have agrees' := effect_post_agrees laws req midReady agrees ek postDone
    have cs :=
      runPost.codeSteps
        ⟨(PieceAt.append (first := [e.instr]) pieces.2).2, agrees'.spIn.of_sp runPost.sp.symm⟩
    refine
      Reached.done laws (c :=
        ⟨e.image, e.frameAt, e.lin', e.mach, next, after, first + steps, e.callIndex + 1,
          (e.postHead ++ e.postTail).length, e.lin.pc⟩)
        ⟨at_.placed,
          ⟨ran, withinFirst.append ⟨_, hfirst, stepOut.within⟩, ek.pc,
            (runPost.exitStatus laws).symm.trans agrees'.running,
            (placedIn.of_kept (site :=
                ⟨e.image.env, e.image.placement, e.image.instrs, e.image.asm⟩)
                (MemKept.of_stepN laws _ ran)).codeIn⟩,
          ?_, agrees', fun cost le => by
          have := stepOut.stepsLe cost le
          dsimp only
          simp only [List.length_append] at *
          omega⟩
    rw [req.shape.2]
    simpa only [EffectEnvelope.pattern, EffectEnvelope.callIndex, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc,
      Nat.add_comm (e.postHead.length + e.postTail.length) 1] using cs
  · exact
      ⟨_, _, ran, withinFirst.append ⟨_, hfirst, stepOut.within⟩, .inr early, fun cost le => by
        have := stepOut.stepsLe cost le
        omega⟩

/-! ## Frame-word stores -/

/-- Outcome of storing a list of sources to distinct frame word slots. This is proof-only
evidence. -/
public structure StoresOut (t : SelTarget) (base : BitVec t.wordBits) {α : Type} (offset : α → Nat)
    (src : α → Src (Spot t.Reg)) (xs : List α) (state next : t.State) : Prop where
  /-- the emitted store sequence runs straight to `next` -/
  straight : t.Straight (xs.flatMap fun x => t.kit.moveTo (.slot (offset x)) (src x)) state next
  /-- each slot holds its source word from `state` -/
  stored : ∀ x ∈ xs, t.spotValue next (.slot (offset x)) = t.srcValue state (src x)
  /-- only scratch registers and the target slots were written -/
  writes :
    ∃ written,
      t.Writes written (xs.map fun x => base.toNat + offset x) state next ∧
        ∀ r ∈ written, r ∈ t.kit.conv.scratch

/-- Specification of frame-word stores for `stores_run`. This is data. -/
public structure StoresSpec (t : SelTarget) (α : Type) where
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- frame byte size -/
  size : Nat
  /-- destination slot offset function -/
  offset : α → Nat
  /-- source operand function -/
  src : α → Src (Spot t.Reg)

/-- Preconditions for storing one element `x` inside `stores_run`. This is proof-only evidence. -/
public structure StoreItemOk {t : SelTarget} {α : Type} (sp : t.StoresSpec α) (xs : List α)
    (state : t.State) (x : α) : Prop where
  /-- destination offset is word-aligned -/
  aligned : sp.offset x % t.wordBytes = 0
  /-- destination slot fits in the frame -/
  fits : sp.offset x + t.wordBytes ≤ sp.size
  /-- source holds a defined word in `state` -/
  held : (t.srcValue state (sp.src x)).isSome
  /-- register source is not a scratch register -/
  notScratch : ∀ r, sp.src x = .loc (.reg r) → r ∉ t.kit.conv.scratch
  /-- slot source is word-aligned, fits in the frame, and aliases no destination -/
  slotDisjoint :
    ∀ o,
      sp.src x = .loc (.slot o) →
        o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ sp.size ∧ ∀ y ∈ xs, sp.offset y ≠ o

/-- Starting state and preconditions for `stores_run`. This holds both data and proof-only
evidence. -/
public structure StoresRun {t : SelTarget} {α : Type} (sp : t.StoresSpec α) (xs : List α) where
  /-- machine state before the stores -/
  state : t.State
  /-- `state` is in the body of the frame -/
  body : t.InBody sp.base sp.size state
  /-- every element satisfies `StoreItemOk` -/
  each : ∀ x ∈ xs, StoreItemOk sp xs state x
  /-- destination offsets are distinct -/
  nodup : (xs.map sp.offset).Nodup

/-- Distinct word-aligned offsets are disjoint by at least `t.wordBytes`. -/
private theorem wordBytes_apart {t : SelTarget} (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    {a b : Nat} (ha : a % t.wordBytes = 0) (hb : b % t.wordBytes = 0) (ne : a ≠ b) :
    a + t.wordBytes ≤ b ∨ b + t.wordBytes ≤ a := by
  rcases hbits with h | h <;> simp only [wordBytes, h] at * <;> omega

/-- Result of executing a single frame-slot store inside `stores_run`. This is proof-only
evidence. -/
private structure MoveSlotOut {t : SelTarget} (base : BitVec t.wordBits) (offset : Nat)
    (src : Src (Spot t.Reg)) (state mid : t.State) : Prop where
  /-- the emitted move runs straight from `state` to `mid` -/
  run : t.Straight (t.kit.moveTo (.slot offset) src) state mid
  /-- the destination slot holds the source value in `mid` -/
  held : t.spotValue mid (.slot offset) = t.srcValue state src
  /-- scratch registers written by the store -/
  writes :
    ∃ written,
      t.Writes written [base.toNat + offset] state mid ∧ ∀ r ∈ written, r ∈ t.kit.conv.scratch

/-- One frame-slot store from `patterns.moveTo_runs` unpacks into a `MoveSlotOut` bundle. -/
private theorem moveTo_slot_step {t : SelTarget} {α : Type} (tp : t.TargetProof)
    {sp : t.StoresSpec α} :
    ∀ {x : α} {rest : List α} (req : StoresRun sp (x :: rest)),
      ∃ mid, MoveSlotOut sp.base (sp.offset x) (sp.src x) req.state mid := by
  intro x rest req
  have hx := req.each x List.mem_cons_self
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx.held
  match
    tp.patterns.moveTo_runs sp.base sp.size req.state (.slot (sp.offset x)) (sp.src x) v req.body
      hx.fits (fun r e hs => absurd hs (hx.notScratch r e)) hv with
  |
  ⟨mid, run, held, written, writes,
      which⟩ =>
    refine ⟨mid, run, held.trans hv.symm, written, writes, fun r h => ?_⟩
    rcases which r h with h | ⟨e, _⟩ | h
    · cases h
    · rw [e]
      exact tp.laws.moveScratch_scratch
    · exact h.1

/-- A single frame-word store preserves the source value of every remaining item in `stores_run`. -/
private theorem store_step_keeps {t : SelTarget} {α : Type} (laws : t.Laws) {sp : t.StoresSpec α} :
    ∀ {x : α} {rest : List α} (req : StoresRun sp (x :: rest)) {mid : t.State},
      MoveSlotOut sp.base (sp.offset x) (sp.src x) req.state mid →
        ∀ {y : α}, y ∈ rest → t.srcValue mid (sp.src y) = t.srcValue req.state (sp.src y) := by
  intro x rest req mid ms y hy
  have hx := req.each x List.mem_cons_self
  have yOk := req.each y (List.mem_cons_of_mem _ hy)
  obtain ⟨written, writes, scratch⟩ := ms.writes
  have := req.body.noWrap
  have fits := hx.fits
  cases e : sp.src y with
  | imm _ => rfl
  | loc s =>
    cases s with
    | reg r => exact writes.regs r fun hw => yOk.notScratch r e (scratch r hw)
    | slot o =>
      obtain ⟨h8', _, ne⟩ := yOk.slotDisjoint o e
      exact
        writes.slot_apart
          ⟨_, ms.run.sp.trans req.body.sp, req.body.sp, req.body.defined, fun w hw => by
            simp only [List.mem_singleton] at hw
            subst hw
            rw [wordAt_addr _ (by omega)]
            rcases
                wordBytes_apart laws.wordBits_eq h8' hx.aligned (ne x List.mem_cons_self).symm with
                h | h <;>
              omega⟩

/-- Stores to frame words run straight from a state in the body of a frame. When sources hold
words, are not scratch registers, and alias no written frame word, storing to distinct word-aligned
frame slots leaves each word holding its source's word while writing only scratch registers and
those slots. -/
public theorem stores_run {t : SelTarget} {α : Type} (tp : t.TargetProof) {sp : t.StoresSpec α}
    {xs : List α} (req : StoresRun sp xs) :
    ∃ next, t.StoresOut sp.base sp.offset sp.src xs req.state next := by
  induction xs with
  | nil =>
    exact
      ⟨req.state, .nil _, fun _ h => absurd h List.not_mem_nil, [], Writes.refl _, fun _ h =>
        absurd h List.not_mem_nil⟩
  | cons x rest ih =>
    have hx := req.each x List.mem_cons_self
    obtain ⟨mid, ms⟩ := moveTo_slot_step tp req
    obtain ⟨written, writes, scratch⟩ := ms.writes
    have := req.body.noWrap
    have fits := hx.fits
    have same : ∀ y ∈ rest, t.srcValue mid (sp.src y) = t.srcValue req.state (sp.src y) :=
      fun _ hy => store_step_keeps tp.laws req ms hy
    have nodup := req.nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    obtain ⟨next, restOut⟩ :=
      ih
        ⟨mid, req.body.of_writes ⟨_, _, writes, ms.run.sp⟩, fun y hy =>
          let hyOk := req.each y (List.mem_cons_of_mem _ hy)
          ⟨hyOk.aligned, hyOk.fits, by simpa [same y hy] using hyOk.held, hyOk.notScratch,
            fun o h =>
            let hd := hyOk.slotDisjoint o h
            ⟨hd.1, hd.2.1, fun z hz => hd.2.2 z (List.mem_cons_of_mem _ hz)⟩⟩,
          nodup.2⟩
    obtain ⟨writtenRest, writesRest, whichRest⟩ := restOut.writes
    refine
      ⟨next, ms.run.append restOut.straight, fun y hy => ?_, written ++ writtenRest,
        writes.trans writesRest, fun r h => (List.mem_append.mp h).elim (scratch r) (whichRest r)⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [writesRest.slot_apart
          ⟨_, restOut.straight.sp.trans (ms.run.sp.trans req.body.sp), ms.run.sp.trans req.body.sp,
            writes.defined req.body.defined, fun w hw => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
            rw [wordAt_addr _ (by omega)]
            rcases
                wordBytes_apart tp.laws.wordBits_eq hx.aligned
                  (req.each z (List.mem_cons_of_mem _ hz)).aligned (Ne.symm (nodup.1 z hz)) with
                h | h <;>
              omega⟩,
        ms.held]
    · rw [restOut.stored y hy, same y hy]

/-! ## Call sites, call modes, and Lin call steps -/

/-- Parameters of a Lin `call` site for `call_pattern`. This is data. -/
public structure CallSite (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the call -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call pattern -/
  mach : t.State
  /-- called symbol name -/
  sym : String
  /-- call argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- destination locations -/
  dsts : List (Loc t.Reg)
  /-- C-call flag on the Lin call instruction -/
  cCall : Bool

/-- The Lin `call` instruction at a `CallSite`. -/
private abbrev CallSite.instr {t : SelTarget} (c : t.CallSite) : Lin.Instr (Loc t.Reg) :=
  .call c.sym c.args c.dsts c.cCall

/-- Calling-convention mode of a Lin `call` instruction: direct return in result registers or
hidden-pointer return with dead destinations. This is data. -/
private inductive CallMode where
  /-- ordinary call returning result words in result registers -/
  | direct
  /-- hidden-return call passing a hidden result pointer with dead destinations -/
  | hidden

namespace CallMode

/-- Boolean flag passed to `RegConv.argRegs` and `ArgsAt`. -/
private def isHidden : CallMode → Bool
  | .direct => false
  | .hidden => true

/-- Call outcome expected by `ExitOk` for the call mode. -/
private def exitOutcome {w : Nat} (outcome : CallOutcome w) : CallMode → CallOutcome w
  | .direct => outcome
  | .hidden => { outcome with results := [] }

/-- `exitOutcome` preserves the event log in both modes. -/
private theorem exitOutcome_world {w : Nat} (outcome : CallOutcome w) (mode : CallMode) :
    (mode.exitOutcome outcome).world = outcome.world := by cases mode <;> rfl

end CallMode

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
private def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

/-- Mode-specific calling-convention and destination facts for a selected call pattern. This is
proof-only evidence. -/
private structure CallModeSpec (t : SelTarget) (c : t.CallSite) (resultCode : List t.Instr)
    (mode : CallMode) : Prop where
  /-- argument registers match `conv.argRegs (fn.hiddenCalls.contains sym)` -/
  argRegsEq :
    t.kit.conv.argRegs (c.image.fn.hiddenCalls.contains c.sym) = t.kit.conv.argRegs mode.isHidden
  /-- on a direct call, `hiddenArgs` implies `sym` is not listed as hidden -/
  notHidden :
    mode = .direct → t.kit.conv.hiddenArgs.isSome → c.image.fn.hiddenCalls.contains c.sym = false
  /-- on a hidden call, `hiddenArgs` is set and `sym` is listed as hidden -/
  isHidden :
    mode = .hidden → t.kit.conv.hiddenArgs.isSome ∧ c.image.fn.hiddenCalls.contains c.sym = true
  /-- on a direct call, destinations fit in result registers, are distinct, and select `resultCode` -/
  directResults :
    mode = .direct →
      (c.dsts.map (t.kit.ctxOf c.image.fn).spot).length ≤ t.kit.conv.results.length ∧
        allDistinct (c.dsts.map (t.kit.ctxOf c.image.fn).spot) = true ∧
        t.kit.parallelMove t.kit.temp
            (resultMoves (c.dsts.map (t.kit.ctxOf c.image.fn).spot) t.kit.conv.results) =
          .ok resultCode
  /-- on a hidden call, `resultCode` is empty and no destination is live after `c.lin.pc` -/
  hiddenDead :
    mode = .hidden →
      resultCode = [] ∧
        ∀ dst ∈ c.dsts,
          (t.kit.ctxOf c.image.fn).live.liveAfterAt c.lin.pc (t.kit.locIndex dst) = false

/-- Selected mode and code pieces unpacked from `SelKit.selectCallAt`. This is data. -/
private structure CallDecomp (t : SelTarget) where
  /-- calling-convention mode of the call -/
  mode : CallMode
  /-- instructions emitted for register-argument moves -/
  argCode : List t.Instr
  /-- instructions emitted for result moves, empty when hidden -/
  resultCode : List t.Instr

/-- Four-phase external-step envelope instantiated for a Lin `call` site. -/
private abbrev callEnvelope {t : SelTarget} (c : t.CallSite) (d : CallDecomp t) (mid : t.State) :
    t.EffectEnvelope :=
  ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, mid,
    t.kit.stackArgCode (t.kit.conv.argRegs d.mode.isHidden)
        (c.args.map (t.kit.ctxOf c.image.fn).src) ++
      d.argCode,
    t.kit.call c.sym, [], d.resultCode, c.dsts⟩

/-- Unified decomposition of `SelKit.selectCallAt` for both direct and hidden-return calls. This
is proof-only evidence. -/
private structure CallSelection (t : SelTarget) (c : t.CallSite) (pat : List t.Instr)
    (d : CallDecomp t) : Prop where
  /-- register argument moves select to `d.argCode` -/
  hargs :
    t.kit.parallelMove t.kit.temp
        (regMoves (t.kit.conv.argRegs d.mode.isHidden) (c.args.map (t.kit.ctxOf c.image.fn).src)) =
      .ok d.argCode
  /-- the pattern splits into stack args, register args, call, and `d.resultCode` -/
  patEq :
    pat =
      (t.kit.stackArgCode (t.kit.conv.argRegs d.mode.isHidden)
            (c.args.map (t.kit.ctxOf c.image.fn).src) ++
          d.argCode) ++
        t.kit.call c.sym :: d.resultCode
  /-- mode-specific calling-convention and destination properties -/
  spec : CallModeSpec t c d.resultCode d.mode

/-- Any call pattern accepted by `selectCallAt` decomposes uniformly into a `CallDecomp` and
`CallSelection`. -/
private theorem selectCallAt_decomp {t : SelTarget} {c : t.CallSite} {pat : List t.Instr}
    (h :
      t.kit.selectCallAt (t.kit.ctxOf c.image.fn) c.lin.pc c.sym
          (c.args.map (t.kit.ctxOf c.image.fn).src) c.dsts =
        .ok pat) :
    ∃ d : CallDecomp t, CallSelection t c pat d := by
  let cs : t.CallAtSite :=
    ⟨t.kit.ctxOf c.image.fn, c.lin.pc, c.sym, c.args.map (t.kit.ctxOf c.image.fn).src, c.dsts, pat⟩
  rcases selectCallAt_cases (cs := cs) h with ⟨nh, hsel⟩ | ⟨regs, hcase⟩
  · -- Direct call branch.
    unfold SelKit.selectCall at hsel
    simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at hsel
    split at hsel
    · cases hsel
    rename_i notGt
    split at hsel
    · cases hsel
    rename_i distinct
    split at hsel
    · cases hsel
    rename_i argCode harg
    split at hsel
    · cases hsel
    rename_i resultCode hres
    refine
      ⟨⟨.direct, argCode, resultCode⟩, harg, by
        simpa [CallMode.isHidden, RegConv.argRegs, List.append_assoc] using
          (Except.ok.inj hsel).symm,
        ⟨t.kit.conv.argRegs_ordinary nh, fun _ => nh, (fun e => by cases e), fun _ =>
          ⟨Nat.not_lt.mp notGt, by simpa only [Bool.not_eq_true', Bool.not_eq_false] using distinct,
            hres⟩,
          (fun e => by cases e)⟩⟩
  · -- Hidden-return call branch.
    have hregsEq := t.kit.conv.argRegs_hidden hcase.hiddenArgs
    have hsel := hcase.selected
    rw [← hregsEq] at hsel
    unfold SelKit.selectCallHidden at hsel
    simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at hsel
    split at hsel
    · cases hsel
    rename_i notAny
    split at hsel
    · cases hsel
    rename_i argCode harg
    have hdead :
      ∀ dst ∈ c.dsts,
        (t.kit.ctxOf c.image.fn).live.liveAfterAt c.lin.pc (t.kit.locIndex dst) = false := by
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at notAny
      exact notAny
    have isHid : c.image.fn.hiddenCalls.contains c.sym = true := hcase.isHidden
    refine
      ⟨⟨.hidden, argCode, []⟩, harg, by
        simpa [CallMode.isHidden, List.append_assoc] using (Except.ok.inj hsel).symm,
        ⟨by
          rw [isHid]
          rfl, (fun e => by cases e), fun _ => ⟨by simp [hcase.hiddenArgs], isHid⟩,
          (fun e => by cases e), fun _ => ⟨rfl, hdead⟩⟩⟩

/-- Evidence describing a Lin `call` step at a `CallSite`. This is proof-only evidence. -/
private structure LinCallStep {t : SelTarget} (c : t.CallSite)
    (junk : Nat → Loc t.Reg → Word t.wordBits) (outcome : CallOutcome t.wordBits)
    (vals : Loc t.Reg → Word t.wordBits) : Prop where
  /-- the call environment returns `outcome` -/
  call :
    c.image.calls c.sym c.lin.world (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem =
      some outcome
  /-- setting destinations to `outcome.results` over clobbered state gives `vals` -/
  setVals :
    Lin.setVals
        (fun l => if t.kit.conv.callClobbers l then junk (c.lin.calls + 1) l else c.lin.vals l)
        c.dsts outcome.results =
      some vals
  /-- `c.lin'` advances PC, values, memory, events, and call counter -/
  linEq :
    c.lin' =
      { c.lin with
        pc := c.lin.pc + 1, vals, mem := outcome.mem, world := outcome.world,
        calls := c.lin.calls + 1 }

/-- Lin's step at a call sets destinations to the callee's result words over clobbered state and
updates memory and events. -/
private theorem lin_step_call {t : SelTarget} {c : t.CallSite}
    {junk : Nat → Loc t.Reg → Word t.wordBits} (hget : c.image.fn.code[c.lin.pc]? = some c.instr)
    (h :
      Lin.step (t.frameSetting c.image.env c.image.calls c.image.fn c.frameAt junk) c.image.fn.code
          c.lin =
        some (.running c.lin')) :
    ∃ outcome vals, LinCallStep c junk outcome vals := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  obtain ⟨vals, hvals, hlin⟩ := by
    simpa only [Option.map_eq_some_iff, Lin.Config.running.injEq] using h
  exact ⟨_, vals, by assumption, hvals, hlin.symm⟩

/-- Liveness that passes the check at a call has no location of `clobbered` live after it except
its destinations. -/
private theorem faultAt_call {info : LiveInfo} {clobbered : List Nat} {pc : Nat} {sym : String}
    {args : List (Lin.Operand Nat)} {dsts : List Nat} :
    ∀ {cCall : Bool},
      info.faultAt clobbered pc (.call sym args dsts cCall) = none →
        (info.liveAfter pc (.call sym args dsts cCall)).any
            (fun l => clobbered.contains l && !dsts.contains l) =
          false := by
  intro cCall h
  simp only [LiveInfo.faultAt] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i res
  exact Bool.eq_false_iff.mpr res

/-- A location live after a call is either one of its destinations, or live before the call and not
a caller-saved register. -/
private theorem live_after_call {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    (ok : t.SelectOk c.image.fn c.image.instrs) (hget : c.image.fn.code[c.lin.pc]? = some c.instr) :
    ∀ {loc : Loc t.Reg},
      ((t.kit.ctxOf c.image.fn).live.liveBefore (c.lin.pc + 1)).contains (t.kit.locIndex loc) =
          true →
        loc ∈ c.dsts ∨
          (((t.kit.ctxOf c.image.fn).live.liveBefore c.lin.pc).contains (t.kit.locIndex loc) =
              true ∧
            ∀ r, loc = .reg r → r ∉ t.kit.conv.callerSaved) := by
  intro loc live
  rcases
    (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) ok hget).after (c.lin.pc + 1)
      (by simp only [instrIndex, successors, List.mem_singleton]) loc live with
    h | h
  · exact .inl h
  refine Classical.or_iff_not_imp_left.mpr fun hd => ⟨h, fun r hr hcaller => hd ?_⟩
  subst hr
  have nk :=
    faultAt_call
      (faultAt_of_check ok.live (pc := c.lin.pc) (instr := instrIndex t.kit.locIndex c.instr)
        (by simp only [ctxOf_live_code, List.getElem?_map, hget, Option.map_some]))
  simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false] at nk
  exact
    (contains_map_locIndex laws).mp
      (nk _
        (List.mem_flatMap.mpr
          ⟨c.lin.pc + 1, by simp only [successors, List.mem_singleton],
            List.contains_iff_mem.mp live⟩)
        (List.contains_iff_mem.mpr (List.mem_map_of_mem hcaller)))

/-- The spot of a location selection accepts is a register that is not scratch, or a spill slot at a
multiple of `t.wordBytes` between the save slots and the data block. -/
private theorem spot_of_locOk {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {loc : Loc t.Reg} (ok : t.kit.locOk fn loc = true) :
    (∀ r, (t.kit.ctxOf fn).spot loc = .reg r → r ∉ t.kit.conv.scratch) ∧
      ∀ o,
        (t.kit.ctxOf fn).spot loc = .slot o →
          o % t.wordBytes = 0 ∧
            t.wordBytes * (t.frameOf fn).outArgWords + t.wordBytes * (t.frameOf fn).saveSlots ≤ o ∧
            o + t.wordBytes ≤ (t.frameOf fn).dataOffset :=
  match loc with
  | .reg r =>
    ⟨fun _ e => by
      cases e
      exact ((locOk_spot laws ok).2.1 r rfl).1, fun _ e => by cases e⟩
  | .stack n =>
    ⟨(fun _ e => by cases e), fun _ e => by
      cases e
      have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
      have hmod := spillOffset_mod t (t.frameOf fn) hwb n
      exact
        ⟨by simpa only [ctxOf_frame] using hmod, by
          simp only [ctxOf_frame, Frame.spillOffset, hwb]
          omega, ((locOk_spot laws ok).2.2 n rfl).2⟩⟩

/-- The outgoing words of a call fit in the frame's outgoing area. -/
private theorem outArgWords_le {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    (hget : c.image.fn.code[c.lin.pc]? = some c.instr) :
    c.args.length - t.kit.conv.args.length ≤ (t.frameOf c.image.fn).outArgWords ∧
      t.wordBytes * (t.frameOf c.image.fn).outArgWords ≤ (t.frameOf c.image.fn).dataOffset := by
  refine ⟨?_, ?_⟩
  · rw [← laws.frameConv_argRegCount]
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)
  · have hwb : (t.frameOf c.image.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
    simp only [Frame.dataOffset, roundUp16, hwb]
    omega

/-! ## Placing call arguments -/

/-- Preconditions for placing a call's stack and register arguments for `mode`. This is proof-only
evidence. -/
private structure CallArgsReq (t : SelTarget) (c : t.CallSite) (mode : CallMode)
    (argCode : List t.Instr) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.image.fn c.image.instrs
  /-- machine state agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin c.mach
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some c.instr
  /-- `parallelMove` emitted `argCode` -/
  hcode :
    t.kit.parallelMove t.kit.temp
        (regMoves (t.kit.conv.argRegs mode.isHidden) (c.args.map (t.kit.ctxOf c.image.fn).src)) =
      .ok argCode

/-- Outcome of placing a call's stack and register arguments for `mode`. This is proof-only
evidence. -/
private structure CallArgsOut (t : SelTarget) (c : t.CallSite) (mode : CallMode)
    (argCode : List t.Instr) (mid : t.State) : Prop where
  /-- the stack stores and register moves run straight to `mid` -/
  straight :
    t.Straight
      (t.kit.stackArgCode (t.kit.conv.argRegs mode.isHidden)
          (c.args.map (t.kit.ctxOf c.image.fn).src) ++
        argCode)
      c.mach mid
  /-- argument words sit in `conv.argRegs mode.isHidden` and on the stack from `c.frameAt.sp` up -/
  argsAt : t.ArgsAt mode.isHidden mid c.frameAt.sp (Lin.Operand.evalList c.lin.vals c.args)
  /-- only non-callee-saved registers and outgoing frame slots were written -/
  pre : t.PreWrites c.image.fn c.frameAt c.mach mid

/-- Each outgoing stack-argument offset fits within the frame's outgoing area. -/
private theorem outArg_bound {t : SelTarget} (laws : t.Laws) {c : t.CallSite} {mode : CallMode}
    (hget : c.image.fn.code[c.lin.pc]? = some c.instr) :
    ∀ n < c.args.length - (t.kit.conv.argRegs mode.isHidden).length,
      t.wordBytes * n + t.wordBytes ≤ t.wordBytes * (t.frameOf c.image.fn).outArgWords := by
  intro n hn
  obtain ⟨outLe, -⟩ := outArgWords_le laws hget
  have hlong := laws.argRegs_long mode.isHidden
  rw [← Nat.mul_add_one]
  exact Nat.mul_le_mul_left t.wordBytes (by omega)

/-- Each outgoing stack argument satisfies `StoreItemOk` for storing into the outgoing area. -/
private theorem call_stack_arg_item {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∀
      x ∈
        ((c.args.map (t.kit.ctxOf c.image.fn).src).drop
            (t.kit.conv.argRegs mode.isHidden).length).zipIdx,
      StoreItemOk ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩
        (((c.args.map (t.kit.ctxOf c.image.fn).src).drop
            (t.kit.conv.argRegs mode.isHidden).length).zipIdx)
        c.mach x := by
  intro x hx
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  let srcs := c.args.map ctx.src
  let stack := (srcs.drop argRegs.length).zipIdx
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  obtain ⟨-, outBelow⟩ := outArgWords_le laws req.hget
  have dl := (frame_words (t.frameOf c.image.fn)).2.2.2
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  have inStack : ∀ y ∈ stack, y.1 ∈ srcs ∧ y.2 < c.args.length - argRegs.length := fun y hy =>
    ⟨List.mem_of_mem_drop (List.fst_mem_of_mem_zipIdx hy), by
      have h := List.snd_lt_of_mem_zipIdx hy
      simp only [List.length_drop, srcs, List.length_map] at h
      exact h⟩
  obtain ⟨hsrc, lt⟩ := inStack x hx
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hsrc
  have fits : t.wordBytes * x.2 + t.wordBytes ≤ (t.frameOf c.image.fn).stackBytes :=
    Nat.le_trans (outArg_bound laws (mode := mode) req.hget x.2 lt) (Nat.le_trans outBelow dl)
  cases a with
  | imm _ =>
    refine ⟨Nat.mul_mod_right _ _, fits, ?_, ?_, ?_⟩
    · dsimp only
      rw [← e]
      rfl
    · intro _ er
      cases e.trans er
    · intro _ eo
      cases e.trans eo
  | loc
    l =>
    have used : l ∈ usesOf c.instr := List.mem_flatMap.mpr ⟨.loc l, ha, List.mem_singleton_self _⟩
    have spotAt := spot_of_locOk laws (live_locOk laws req.ok (reads l used))
    refine
      ⟨Nat.mul_mod_right _ _, fits, by
        dsimp only
        rw [← e]
        exact Option.isSome_iff_exists.mpr ⟨_, req.agrees.live l (reads l used)⟩, fun r er =>
        spotAt.1 r (by simpa [SelCtx.src] using e.trans er), fun o eo => ?_⟩
    obtain ⟨h8, hlo, hhi⟩ := spotAt.2 o (by simpa [SelCtx.src] using e.trans eo)
    exact
      ⟨h8, Nat.le_trans hhi dl, fun y hy =>
        Nat.ne_of_lt
          (Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwbPos)
              (Nat.le_trans (outArg_bound laws (mode := mode) req.hget y.2 (inStack y hy).2)
                (Nat.le_add_right _ _)))
            hlo)⟩

/-- Storing outgoing stack arguments preserves every call argument's source value. -/
private theorem call_args_kept {t : SelTarget} (laws : t.Laws) {c : t.CallSite} {mode : CallMode}
    {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∀ {mid1 : t.State},
      t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst
          (((c.args.map (t.kit.ctxOf c.image.fn).src).drop
              (t.kit.conv.argRegs mode.isHidden).length).zipIdx)
          c.mach mid1 →
        ∀ arg ∈ c.args,
          t.srcValue mid1 ((t.kit.ctxOf c.image.fn).src arg) = some (arg.eval c.lin.vals) := by
  intro mid1 stOut arg ha
  let ctx := t.kit.ctxOf c.image.fn
  obtain ⟨regs1, writes1, scratch1⟩ := stOut.writes
  have sp1 := stOut.straight.sp.trans req.agrees.sp
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have htop : c.frameAt.sp.toNat + (t.frameOf c.image.fn).stackBytes = c.frameAt.top :=
    req.agrees.frameTop
  have hnw := req.agrees.noWrap
  cases harg : arg with
  | imm _ => rfl
  | loc
    l =>
    have ha' : Lin.Operand.loc l ∈ c.args := by
      rw [← harg]
      exact ha
    have hl : l ∈ usesOf c.instr := List.mem_flatMap.mpr ⟨.loc l, ha', List.mem_singleton_self _⟩
    have hspot := spot_of_locOk laws (live_locOk laws req.ok (reads l hl))
    simp only [SelCtx.src, srcValue, Lin.Operand.eval]
    rw [← req.agrees.live l (reads l hl)]
    simp only [spotValue]
    rcases e : ctx.spot l with r | o
    · exact writes1.regs r fun h => hspot.1 r e (scratch1 r h)
    · obtain ⟨_, hlo, hhi⟩ := hspot.2 o e
      dsimp only at hlo hhi
      have dl := (frame_words (t.frameOf c.image.fn)).2.2.2
      exact
        writes1.slot_apart
          ⟨_, sp1, req.agrees.sp, req.agrees.defined, fun w hw => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            have hyLt := List.snd_lt_of_mem_zipIdx hy
            simp only [List.length_drop, List.length_map] at hyLt
            have := outArg_bound laws (mode := mode) req.hget y.2 hyLt
            rw [wordAt_addr _ (by omega)]
            omega⟩

/-- Each outgoing stack argument keeps its stored word after register-argument moves. -/
private theorem call_args_stack_word {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∀ {mid1 mid : t.State} {regs2 : List t.Reg},
      t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst
          (((c.args.map (t.kit.ctxOf c.image.fn).src).drop
              (t.kit.conv.argRegs mode.isHidden).length).zipIdx)
          c.mach mid1 →
        t.Writes regs2 [] mid1 mid →
        t.regs mid t.sp = c.frameAt.sp →
        ∀ i (hi : i < (Lin.Operand.evalList c.lin.vals c.args).length),
          (t.kit.conv.argRegs mode.isHidden).length ≤ i →
            t.wordAt mid c.frameAt.sp
                (t.wordBytes * (i - (t.kit.conv.argRegs mode.isHidden).length)) =
              some ((Lin.Operand.evalList c.lin.vals c.args)[i]'hi) := by
  intro mid1 mid regs2 stOut writes2 spMid i hi above
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  let srcs := c.args.map ctx.src
  obtain ⟨_, writes1, -⟩ := stOut.writes
  have evLen : (Lin.Operand.evalList c.lin.vals c.args).length = c.args.length := List.length_map _
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have sp1 := stOut.straight.sp.trans req.agrees.sp
  have hi' : i < c.args.length := by
    rw [← evLen]
    exact hi
  have hv :=
    stOut.stored _
      ((List.mk_mem_zipIdx_iff_getElem? (l := srcs.drop argRegs.length) (x := ctx.src c.args[i])
            (i := i - argRegs.length)).mpr
        (by
          simp only [argRegs, srcs, List.getElem?_drop, List.getElem?_map, Nat.add_sub_of_le above,
            List.getElem?_eq_getElem hi', Option.map_some]))
  have hval : t.srcValue c.mach (ctx.src c.args[i]) = some (c.args[i].eval c.lin.vals) := by
    cases ha : c.args[i] with
    | imm _ => rfl
    | loc
      l =>
      have hl : l ∈ usesOf c.instr :=
        List.mem_flatMap.mpr
          ⟨c.args[i], List.getElem_mem hi', by
            rw [ha]
            exact List.mem_singleton_self _⟩
      exact req.agrees.live l (reads l hl)
  rw [hval] at hv
  have kept :=
    writes2.slot_apart (offset := t.wordBytes * (i - argRegs.length))
      ⟨_, spMid, sp1, writes1.defined req.agrees.defined, fun _ => False.elim ∘ List.not_mem_nil⟩
  simp only [spotValue, spMid, sp1, Option.bind_some, Lin.Operand.evalList,
    List.getElem_map] at kept hv ⊢
  exact kept.trans hv

/-- The outgoing stack arguments of a call are stored into the bottom of the frame. -/
private theorem call_stack_args_run {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∃ mid1,
      t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst
        (((c.args.map (t.kit.ctxOf c.image.fn).src).drop
            (t.kit.conv.argRegs mode.isHidden).length).zipIdx)
        c.mach mid1 := by
  let stack :=
    ((c.args.map (t.kit.ctxOf c.image.fn).src).drop
        (t.kit.conv.argRegs mode.isHidden).length).zipIdx
  have hwbPos : 0 < t.wordBytes := by rcases tp.laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  refine
    stores_run tp (sp :=
      ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩)
      { state := c.mach
        body := req.agrees.inBody
        each := call_stack_arg_item tp.laws req
        nodup := by
          rw [show stack.map (t.wordBytes * ·.2) = (stack.map Prod.snd).map (t.wordBytes * ·) from
              List.map_map.symm,
            List.zipIdx_map_snd]
          exact
            List.Pairwise.map _ (fun _ _ h e => h (Nat.eq_of_mul_eq_mul_left hwbPos e))
              (List.nodup_range' 1) }

/-- The arguments of a call are placed where `mode` expects them by storing outgoing stack
arguments and running the parallel register-argument move. -/
private theorem call_args_run {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∃ mid, CallArgsOut t c mode argCode mid := by
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  have reads :=
    (liveAt tp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have evLen : (Lin.Operand.evalList c.lin.vals c.args).length = c.args.length := List.length_map _
  have hwb : t.kit.frameConv.wordBytes = t.wordBytes := tp.laws.frameConv_wordBytes
  obtain ⟨mid1, stOut⟩ := call_stack_args_run tp req
  obtain ⟨regs1, writes1, scratch1⟩ := stOut.writes
  have sp1 := stOut.straight.sp.trans req.agrees.sp
  let rc : t.RegMovesCtx :=
    ⟨ctx, c.frameAt.sp, mid1, argRegs, c.args, Lin.Operand.evalList c.lin.vals c.args, argCode⟩
  have regReq : t.RegMovesReq rc :=
    { alloc := fun r hr => (tp.laws.allocatable_ok r hr).2
      hwb := tp.laws.frameConv_wordBytes
      body := req.agrees.inBody.of_writes ⟨_, _, writes1, stOut.straight.sp⟩
      nodup := tp.laws.argRegs_nodup mode.isHidden
      dstAlloc := fun r hr => (tp.laws.argRegs_ok mode.isHidden r hr).1
      argsOk := fun arg ha =>
        operandOk_of_live tp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) (op := arg) req.ok
          fun l e =>
          reads l
            (List.mem_flatMap.mpr
              ⟨arg, ha, by
                rw [e]
                exact List.mem_singleton_self _⟩)
      len := evLen.symm
      held := fun i hi _ => by
        simp only [rc, Lin.Operand.evalList, List.getElem_map]
        exact call_args_kept tp.laws req stOut c.args[i] (List.getElem_mem hi)
      hcode := req.hcode }
  obtain ⟨mid, regOut⟩ := regMoves_run (tp.laws.moveLaws tp.patterns) regReq
  obtain ⟨regs2, writes2, which2⟩ := regOut.writes
  have spMid := regOut.straight.sp.trans sp1
  refine
    ⟨mid, by simpa [SelKit.stackArgCode, hwb] using stOut.straight.append regOut.straight,
      ⟨regOut.regsHeld, fun i h above =>
        call_args_stack_word tp.laws req stOut writes2 spMid i h above⟩,
      regs1 ++ regs2, _, writes1.trans writes2, regOut.straight.sp.trans stOut.straight.sp,
      fun r hr =>
      not_callee tp.laws
        ((List.mem_append.mp hr).elim (fun h => .inr (scratch1 r h)) fun h =>
          (which2 r h).imp_left fun h => (tp.laws.argRegs_ok mode.isHidden r h).2),
      fun w hw => by
      rw [List.append_nil] at hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      have hyLt := List.snd_lt_of_mem_zipIdx hy
      simp only [List.length_drop, List.length_map] at hyLt
      have hbound := outArg_bound tp.laws (mode := mode) req.hget y.2 hyLt
      simp only [Frame.spillOffset, show (t.frameOf c.image.fn).wordBytes = t.wordBytes from hwb]
      omega⟩

/-! ## Calling the callee or C-call entry -/

/-- A view of memory survives a change of hidden bytes that keeps the regions. -/
private theorem viewOfHidden {linMem machMem machMem' : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) (regions : machMem'.regions = machMem.regions)
    (bytes : ∀ a, hidden a = false → machMem'.bytes a = machMem.bytes a) :
    MemView linMem machMem' hidden :=
  ⟨fun a h => (bytes a h).trans (view.agree a h), fun a h => by
    rw [(access_of_regions regions _ _).1]
    exact view.readable a h, fun a h => by
    rw [(access_of_regions regions _ _).2]
    exact view.writable a h⟩

/-- Hiding a range that is already hidden hides nothing more. -/
private theorem hide_hidden {hidden : Nat → Bool} {low count : Nat}
    (inside : ∀ a, inRange low count a = true → hidden a = true) :
    (fun a => hidden a || inRange low count a) = hidden :=
  funext fun a => by
    cases e : inRange low count a <;> simp only [e, Bool.or_false, Bool.or_true, inside a]

/-- Parameters for executing a single call instruction from a prepared call state. This is data. -/
private structure CallRunCtx (t : SelTarget) where
  /-- enclosing Lin call site -/
  site : t.CallSite
  /-- instruction index of `t.kit.call site.sym` -/
  index : Nat
  /-- machine state ready at the call instruction -/
  state : t.State
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits

/-- Symbol lookup, stack room, and hidden caller stack range for a call instruction. This is
proof-only evidence. -/
private structure CallSymRoom (t : SelTarget) (c : CallRunCtx t) (addr : Nat) : Prop where
  /-- the placement assigns `sym` to `addr` -/
  haddr : c.site.image.placement.symbolAddr c.site.sym = some addr
  /-- the callee's stack allows at least the return address -/
  room : t.retBytes ≤ c.site.image.placement.symbolStack c.site.sym
  /-- the callee's stack fits between `frameAt.low` and `frameAt.sp` -/
  below :
    c.site.frameAt.low + c.site.image.placement.symbolStack c.site.sym ≤ c.site.frameAt.sp.toNat
  /-- the return-address bytes below `frameAt.sp` are writable -/
  callerWritable : (t.mem c.state).writable (c.site.frameAt.sp.toNat - t.retBytes) t.retBytes = true
  /-- every byte in the callee's stack below `frameAt.sp` is hidden from Lin -/
  stackIn :
    ∀ low ≤ c.site.image.placement.symbolStack c.site.sym,
      ∀ a,
        inRange (c.site.frameAt.sp.toNat - low) low a = true →
          c.site.frameAt.hidden (t.frameOf c.site.image.fn) a = true

/-- The frame stack pointer lies at least `retBytes` above zero. -/
private theorem CallSymRoom.spGeRet {t : SelTarget} {c : CallRunCtx t} {addr : Nat}
    (sr : CallSymRoom t c addr) : t.retBytes ≤ c.site.frameAt.sp.toNat :=
  Nat.le_trans sr.room (Nat.le_trans (Nat.le_add_left _ _) sr.below)

/-- Subtracting `retBytes` from `frameAt.sp` does not wrap. -/
private theorem CallSymRoom.subAddTop {t : SelTarget} {c : CallRunCtx t} {addr : Nat}
    (sr : CallSymRoom t c addr) :
    (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes =
      c.site.frameAt.sp.toNat :=
  sub_ofNat_toNat_add c.site.frameAt.sp sr.spGeRet

/-- Shared preconditions for `call_sym_room`, `call_runs_lin`, and `call_runs_mode`. This is
proof-only evidence. -/
private structure CallRunBase (t : SelTarget) (c : CallRunCtx t) : Prop where
  /-- Lin takes a call step at `c.site.lin` -/
  at_ : t.CallStepAt c.site.image c.site.frameAt c.site.lin c.site.lin' c.site.mach
  /-- the instruction at `c.site.lin.pc` is the call -/
  hget : c.site.image.fn.code[c.site.lin.pc]? = some c.site.instr
  /-- the instruction at `c.index` is `t.kit.call c.site.sym` -/
  instr : c.site.image.instrs[c.index]? = some (t.kit.call c.site.sym)
  /-- `c.state` is at `c.index` -/
  pc : t.pc c.state = codeAddr c.site.image.placement c.site.image.asm c.index t.wordBits
  /-- executable code is placed at `c.state` -/
  codeIn : t.CodeIn c.site.image.env (t.mem c.state) c.site.image.placement.code
  /-- `c.state` agrees with Lin past the code -/
  agrees :
    t.Agrees (t.kit.ctxOf c.site.image.fn) c.site.frameAt
      { c.site.lin with pc := t.pastCode c.site.image.fn } c.state
  /-- argument words are in place for the callee's signature -/
  args :
    t.ArgsAt (c.site.image.fn.hiddenCalls.contains c.site.sym) c.state c.site.frameAt.sp
      (Lin.Operand.evalList c.site.lin.vals c.site.args)
  /-- the call environment returns `c.outcome` -/
  meaning :
    c.site.image.calls c.site.sym c.site.lin.world
        (Lin.Operand.evalList c.site.lin.vals c.site.args) c.site.lin.mem =
      some c.outcome

/-- Outcome of executing a call instruction through its callee or a single C-call step. This is
proof-only evidence. -/
private structure CallRunOut (t : SelTarget) (c : CallRunCtx t) (exitOut : CallOutcome t.wordBits)
    (steps : Nat) (final : t.State) : Prop where
  /-- step count is bounded by `1 + callCost sym` -/
  stepsLe : ∀ callCost, c.site.image.CostsLe callCost → steps ≤ 1 + callCost c.site.sym
  /-- machine runs from `c.state` to `final` in `steps` steps -/
  ran : t.stepN c.site.image.env steps c.state = some final
  /-- stack pointer stays inside `[c.site.frameAt.low, c.site.frameAt.top]` -/
  within : t.SpWithin c.site.image.env c.state steps c.site.frameAt.low c.site.frameAt.top
  /-- either the call returns meeting `ExitOk` and `FrameKept`, or it exits early -/
  res :
    (t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
          (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
          (c.site.image.placement.symbolStack c.site.sym)
          (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) exitOut final ∧
        t.FrameKept c.site.frameAt (t.frameOf c.site.image.fn) c.state final c.outcome.mem) ∨
      t.ExitedEarly c.outcome final

/-- Symbol lookup, stack room, and hidden caller stack range for a call instruction. -/
private theorem call_sym_room {t : SelTarget} (laws : t.Laws) {c : CallRunCtx t}
    (base : CallRunBase t c) : ∃ addr, CallSymRoom t c addr := by
  have agrees := base.agrees
  have frameTop := agrees.frameTop
  rw [ctxOf_frame] at frameTop
  have := base.at_.stack
  have := base.at_.low
  have := agrees.stackWritable.1
  obtain ⟨bytes, hpatch, -⟩ := base.at_.placed.placed
  obtain ⟨addr, haddr⟩ :=
    laws.call_symbol c.site.image.placement c.site.image.instrs c.site.image.asm bytes c.index
      c.site.sym base.at_.placed.assembled hpatch base.instr
  have hneed :
    (t.frameOf c.site.image.fn).stackBytes + c.site.image.placement.symbolStack c.site.sym ≤
      t.stackNeed c.site.image.placement c.site.image.fn := by
    unfold stackNeed
    apply Nat.add_le_add_left
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? base.hget, rfl⟩)
  have room :=
    base.at_.placed.callees.stackRoom c.site.sym (mem_callSyms (List.mem_of_getElem? base.hget) rfl)
      addr c.site.lin.world (Lin.Operand.evalList c.site.lin.vals c.site.args) c.site.lin.mem
      c.outcome haddr base.meaning
  exact
    ⟨addr, haddr, room, by omega, writable_sub agrees.stackWritable.2 (by omega) (by omega),
      fun _ _ _ h => by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
      exact FrameAt.below_hidden frameTop (by omega) (by omega)⟩

/-- A return as `ExitOk` says from a call whose stack lies below the frame keeps the frame. -/
private theorem exitOk_frameKept {t : SelTarget} {c : CallRunCtx t} {addr : Nat} {final : t.State}
    (base : CallRunBase t c) (sr : CallSymRoom t c addr) :
    ∀ {exitOut : CallOutcome t.wordBits},
      exitOut.mem = c.outcome.mem →
        t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
          (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
          (c.site.image.placement.symbolStack c.site.sym)
          (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) exitOut final →
        t.FrameKept c.site.frameAt (t.frameOf c.site.image.fn) c.state final c.outcome.mem := by
  intro exitOut hmem exit
  have agrees := base.agrees
  have room := sr.room
  have below := sr.below
  have top := sr.subAddTop
  have frameTop :
    c.site.frameAt.sp.toNat + (t.frameOf c.site.image.fn).stackBytes = c.site.frameAt.top :=
    agrees.frameTop
  rw [← hmem]
  refine
    ⟨by rw [exit.spKept, BitVec.sub_add_cancel, agrees.sp], fun r h =>
      exit.kept r (List.mem_cons_of_mem _ h), fun r hr h => by
      rw [exit.kept r hr]
      exact h,
      ⟨fun a h => by
        have hmem' :
          inRange
              ((c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes -
                c.site.image.placement.symbolStack c.site.sym)
              (c.site.image.placement.symbolStack c.site.sym) a =
            false := by
          rw [top, inRange_false_iff]
          exact
            (Nat.lt_or_ge a _).imp_right fun _ =>
              Nat.le_of_not_lt fun _ => by
                cases (FrameAt.below_hidden frameTop (by omega) (by omega)).symm.trans h
        rw [exit.mem a hmem', h]
        rfl, exit.readable, exit.writable⟩,
      fun a h out => by
      rw [exit.mem a
          (by
            rw [inRange_false_iff]
            omega),
        h]
      rfl, exit.regions, exit.defined, exit.running⟩

/-- A one-step C-call result packages directly into `CallRunOut`. -/
private theorem ccall_done {t : SelTarget} {c : CallRunCtx t} {addr : Nat} {next : t.State}
    (base : CallRunBase t c) (sr : CallSymRoom t c addr) :
    ∀ {exitOut : CallOutcome t.wordBits},
      exitOut.mem = c.outcome.mem →
        t.step c.site.image.env c.state = some next →
        t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
          (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits) t.retBytes
          (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) exitOut next →
        ∃ steps final, CallRunOut t c exitOut steps final := by
  intro exitOut hmem hstep exit
  have room := sr.room
  have agrees := base.agrees
  have e :
    t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
      (c.site.image.placement.symbolStack c.site.sym)
      (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) exitOut next :=
    { exit with
      mem := fun a out =>
        exit.mem a
          (by
            rw [inRange_false_iff] at out ⊢
            omega) }
  refine
    ⟨1, next, fun _ _ => Nat.le_add_right 1 _, by simp only [stepN, hstep, Option.bind_some],
      SpWithin.one
        ⟨next, agrees.spIn, hstep,
          ⟨c.site.frameAt.sp, by rw [exit.spKept, BitVec.sub_add_cancel], agrees.stackWritable.1, by
            rw [← agrees.frameTop]
            exact Nat.le_add_right _ _⟩⟩,
      .inl ⟨e, exitOk_frameKept base sr hmem e⟩⟩

/-- Evidence produced by `patterns.call_step` for entering a Millipede callee. This is proof-only
evidence. -/
private structure CallEnterStep (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (index : Nat) (addr : Nat) (state next : t.State) : Prop where
  /-- one machine step moves from `state` to `next` -/
  hstep : t.step image.env state = some next
  /-- the program counter is at `addr` -/
  pcN : t.pc next = BitVec.ofNat t.wordBits addr
  /-- the stack pointer moved down by `t.retBytes` -/
  spN : t.regs next t.sp = some (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
  /-- the return address is stored for the callee -/
  retN : t.retAt next (codeAddr image.placement image.asm (index + 1) t.wordBits)
  /-- argument and kept registers are preserved -/
  regsN : ∀ h r, r ∈ t.kit.conv.argRegs h ∨ r ∈ t.keptRegs → t.regs next r = t.regs state r
  /-- bytes outside the return-address slot are unchanged -/
  bytesN :
    ∀ a,
      inRange (frameAt.sp.toNat - t.retBytes) t.retBytes a = false →
        (t.mem next).bytes a = (t.mem state).bytes a
  /-- memory regions are unchanged -/
  regionsN : (t.mem next).regions = (t.mem state).regions
  /-- no memory byte is undefined -/
  undefN : ∀ a, t.undef next a = false
  /-- events are unchanged -/
  worldN : t.world next = t.world state
  /-- the machine is still running -/
  exitN : t.exitStatus next = none

/-- Preconditions for callee-entry helpers after `patterns.call_step`. This is proof-only
evidence. -/
private structure CallEntered (t : SelTarget) (c : CallRunCtx t) (addr : Nat) (next : t.State) :
    Prop where
  /-- base call preconditions hold -/
  base : CallRunBase t c
  /-- symbol room and stack layout hold -/
  sr : CallSymRoom t c addr
  /-- `patterns.call_step` stepped from `c.state` to `next` -/
  es : CallEnterStep t c.site.image c.site.frameAt c.index addr c.state next

/-- The callee entry state after `patterns.call_step` satisfies `ArgsAt`. -/
private theorem call_runs_lin_args {t : SelTarget} (laws : t.Laws) {c : CallRunCtx t} {addr : Nat}
    {next : t.State} (ent : CallEntered t c addr next) :
    t.ArgsAt (c.site.image.fn.hiddenCalls.contains c.site.sym) next
      (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes + BitVec.ofNat t.wordBits t.retBytes)
      (Lin.Operand.evalList c.site.lin.vals c.site.args) := by
  have agrees := ent.base.agrees
  have htop :
    c.site.frameAt.sp.toNat + (t.frameOf c.site.image.fn).stackBytes = c.site.frameAt.top :=
    agrees.frameTop
  have hnw := agrees.noWrap
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws ent.base.hget
  have long := laws.argRegs_long (c.site.image.fn.hiddenCalls.contains c.site.sym)
  rw [BitVec.sub_add_cancel]
  refine
    ⟨fun i h h' =>
      (ent.es.regsN _ _ (.inl (List.getElem_mem h))).trans (ent.base.args.regArgs i h h'),
      fun i h above => ?_⟩
  have hmul :=
    Nat.mul_le_mul_left t.wordBytes
      (show
        i - (t.kit.conv.argRegs (c.site.image.fn.hiddenCalls.contains c.site.sym)).length ≤
          (t.frameOf c.site.image.fn).outArgWords
        by
        rw [Lin.Operand.evalList, List.length_map] at h
        omega)
  have := (frame_words (t.frameOf c.site.image.fn)).2.2.2
  have fits :
    c.site.frameAt.sp.toNat +
        t.wordBytes *
          (i - (t.kit.conv.argRegs (c.site.image.fn.hiddenCalls.contains c.site.sym)).length) <
      2 ^ t.wordBits := by
    omega
  rw [← ent.base.args.stackArgs i h above]
  simp only [wordAt, wordAt_addr c.site.frameAt.sp fits]
  exact
    load8_congr ent.es.regionsN
      (fun _ _ =>
        ent.es.bytesN _
          (by
            rw [inRange_false_iff, Nat.sub_add_cancel ent.sr.spGeRet]
            exact .inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      fun _ _ => by rw [ent.es.undefN, agrees.defined]

/-- The callee entry state after `patterns.call_step` satisfies `EntryOk`. -/
private theorem call_runs_lin_entry {t : SelTarget} (laws : t.Laws) {c : CallRunCtx t} {addr : Nat}
    {next : t.State} (ent : CallEntered t c addr next) :
    t.EntryOk addr (c.site.image.fn.hiddenCalls.contains c.site.sym)
      (Lin.Operand.evalList c.site.lin.vals c.site.args)
      (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
      (c.site.image.placement.symbolStack c.site.sym) next
      (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) := by
  have agrees := ent.base.agrees
  have htop :
    c.site.frameAt.sp.toNat + (t.frameOf c.site.image.fn).stackBytes = c.site.frameAt.top :=
    agrees.frameTop
  have top := ent.sr.subAddTop
  have belowSym := Nat.le_sub_of_add_le ent.sr.below
  exact
    { pc := ent.es.pcN, running := ent.es.exitN, spAt := ent.es.spN
      aligned := by
        rw [top]
        exact agrees.inBody.aligned
      retAt := ent.es.retN
      keptDefined := fun r hr => by
        rw [ent.es.regsN false r (.inr hr)]
        exact agrees.keptDefined r hr
      noWrap := by
        rw [top]
        exact c.site.frameAt.sp.isLt
      stackRoom :=
        ⟨by
          have := ent.base.at_.low
          have := ent.sr.below
          omega, by
          have := ent.sr.below
          rw [top, (access_of_regions ent.es.regionsN _ _).2]
          exact writable_sub agrees.stackWritable.2 belowSym (by omega)⟩
      args := call_runs_lin_args laws ent }

/-- Entering a Millipede callee preserves bytes outside the callee stack and maintains Lin's memory
view. -/
private theorem call_runs_lin_view {t : SelTarget} {c : CallRunCtx t} {addr : Nat} {next : t.State}
    (ent : CallEntered t c addr next) :
    (∀ a,
        inRange (c.site.frameAt.sp.toNat - c.site.image.placement.symbolStack c.site.sym)
              (c.site.image.placement.symbolStack c.site.sym) a =
            false →
          (t.mem next).bytes a = (t.mem c.state).bytes a) ∧
      MemView c.site.lin.mem (t.mem next)
        (fun a =>
          c.site.frameAt.hidden (t.frameOf c.site.image.fn) a ||
            inRange
              ((c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes -
                c.site.image.placement.symbolStack c.site.sym)
              (c.site.image.placement.symbolStack c.site.sym) a) := by
  have agrees := ent.base.agrees
  have symLe : c.site.image.placement.symbolStack c.site.sym ≤ c.site.frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) ent.sr.below
  have outside :
    ∀ a,
      inRange (c.site.frameAt.sp.toNat - c.site.image.placement.symbolStack c.site.sym)
            (c.site.image.placement.symbolStack c.site.sym) a =
          false →
        (t.mem next).bytes a = (t.mem c.state).bytes a :=
    fun a h =>
    ent.es.bytesN a
      (inRange_false_iff.mpr <|
        (inRange_false_iff.mp h).imp (Nat.lt_of_lt_of_le · (Nat.sub_le_sub_left ent.sr.room _))
          fun le => by
          rw [Nat.sub_add_cancel ent.sr.spGeRet]
          rw [Nat.sub_add_cancel symLe] at le
          exact le)
  refine ⟨outside, ?_⟩
  rw [ent.sr.subAddTop, hide_hidden (ent.sr.stackIn _ (Nat.le_refl _))]
  refine
    viewOfHidden agrees.mem ent.es.regionsN fun a h => outside a (Bool.eq_false_iff.mpr fun e => ?_)
  rw [ent.sr.stackIn _ (Nat.le_refl _) a e] at h
  cases h

/-- Re-basing a Millipede callee's `ExitOk` across `patterns.call_step` yields `ExitOk` and
`FrameKept` relative to the caller's pre-call state. -/
private theorem call_runs_lin_exit {t : SelTarget} {c : CallRunCtx t} {addr : Nat}
    {next final : t.State} (ent : CallEntered t c addr next)
    (exit :
      t.ExitOk next (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
        (c.site.image.placement.symbolStack c.site.sym)
        (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) c.outcome final) :
    t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
        (c.site.image.placement.symbolStack c.site.sym)
        (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) c.outcome final ∧
      t.FrameKept c.site.frameAt (t.frameOf c.site.image.fn) c.state final c.outcome.mem := by
  have outside := (call_runs_lin_view ent).1
  let e :
    t.ExitOk c.state (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
      (c.site.image.placement.symbolStack c.site.sym)
      (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) c.outcome final :=
    { exit with
      kept := fun reg hr => (exit.kept reg hr).trans (ent.es.regsN false reg (.inr hr))
      mem := fun a out => by rw [exit.mem a out, outside a (by rwa [ent.sr.subAddTop] at out)]
      regions := exit.regions.trans ent.es.regionsN }
  exact ⟨e, exitOk_frameKept ent.base ent.sr rfl e⟩

/-- A non-C call instruction steps via `patterns.call_step` to a `CallEnterStep` state. -/
private theorem call_enter_step {t : SelTarget} (patterns : t.Patterns) {c : CallRunCtx t}
    {addr : Nat} (base : CallRunBase t c) (sr : CallSymRoom t c addr) :
    t.cCall c.site.image.env addr = none →
      ∃ next, CallEnterStep t c.site.image c.site.frameAt c.index addr c.state next := by
  intro hc
  have agrees := base.agrees
  match
    patterns.call_step c.site.image.env c.site.image.placement c.site.image.instrs c.site.image.asm
      c.state c.index c.site.sym addr c.site.frameAt.sp (base.at_.placed.placedIn base.codeIn)
      base.instr base.pc agrees.running sr.haddr hc agrees.sp agrees.inBody.aligned sr.spGeRet
      sr.callerWritable agrees.defined with
  | ⟨next, step, pc, sp, ret, regs, bytes, regions, undef, world, exit⟩ =>
    exact ⟨next, step, pc, sp, ret, regs, bytes, regions, undef, world, exit⟩

/-- A call to a Millipede function returns meeting `CallRunOut`. -/
private theorem call_runs_lin {t : SelTarget} (cp : t.TargetProof) {c : CallRunCtx t} {addr : Nat}
    (base : CallRunBase t c) (sr : CallSymRoom t c addr) :
    t.cCall c.site.image.env addr = none → ∃ steps final, CallRunOut t c c.outcome steps final := by
  intro hc
  have placed := base.at_.placed
  have agrees := base.agrees
  have called := mem_callSyms (List.mem_of_getElem? base.hget) rfl
  have frameTop :
    c.site.frameAt.sp.toNat + (t.frameOf c.site.image.fn).stackBytes = c.site.frameAt.top :=
    agrees.frameTop
  have placedIn := placed.placedIn base.codeIn
  obtain ⟨next, es⟩ := call_enter_step cp.patterns base sr hc
  have ent : CallEntered t c addr next := ⟨base, sr, es⟩
  have top := sr.subAddTop
  have belowSym := Nat.le_sub_of_add_le sr.below
  obtain ⟨steps, final, hr⟩ :=
    placed.callees.realise c.site.sym called addr sr.haddr hc next
      (c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits)
      (Lin.Operand.evalList c.site.lin.vals c.site.args) c.site.lin.mem
      (c.site.frameAt.hidden (t.frameOf c.site.image.fn)) c.outcome
      (placedIn.of_kept (site :=
          ⟨c.site.image.env, c.site.image.placement, c.site.image.instrs, c.site.image.asm⟩)
          (cp.laws.step_kept _ _ _ es.hstep)).codeIn
      (call_runs_lin_entry cp.laws ent) (call_runs_lin_view ent).2 es.undefN
      (by
        rw [es.worldN, agrees.world]
        exact base.meaning)
  have within := hr.2.2.1
  rw [top] at within
  have one : t.stepN c.site.image.env 1 c.state = some next := by
    simp only [stepN, es.hstep, Option.bind_some]
  refine
    ⟨1 + steps, final, fun _ le =>
      let ⟨b, hb, hbc⟩ := le c.site.sym called
      Nat.add_le_add_left (Nat.le_trans (hr.2.2.2 b hb) hbc) 1,
      by
      rw [stepN_add, one, Option.bind_some]
      exact hr.1,
      (SpWithin.one
            ⟨next, agrees.spIn, es.hstep,
              ⟨_, es.spN,
                Nat.le_of_add_le_add_right
                  (by
                    rw [top]
                    exact Nat.le_trans (Nat.add_le_add_left sr.room _) sr.below),
                Nat.le_trans (Nat.le_add_right _ _)
                  (by
                    rw [top, ← frameTop]
                    exact Nat.le_add_right _ _)⟩⟩).append
        ⟨next, one, fun k s hk hs =>
          (within k s hk hs).widen belowSym
            (by
              rw [← frameTop]
              exact Nat.le_add_right _ _)⟩,
      hr.2.1.imp_left (call_runs_lin_exit ent)⟩

/-- One-step C-call execution for both direct and hidden-return calls via `ccall_step` or
`hccall_step`. -/
private theorem ccall_runs_mode {t : SelTarget} (patterns : t.Patterns) {c : CallRunCtx t}
    {mode : CallMode} {resultCode : List t.Instr} (base : CallRunBase t c) :
    ∀ {addr cMeaning},
      CallSymRoom t c addr →
        t.cCall c.site.image.env addr = some cMeaning →
        CallModeSpec t c.site resultCode mode →
        ∃ steps final, CallRunOut t c (mode.exitOutcome c.outcome) steps final := by
  intro addr cMeaning sr hc spec
  have placed := base.at_.placed
  have agrees := base.agrees
  have called := mem_callSyms (List.mem_of_getElem? base.hget) rfl
  have hmem :
    MemView c.site.lin.mem (t.mem c.state)
      (fun a =>
        c.site.frameAt.hidden (t.frameOf c.site.image.fn) a ||
          inRange (c.site.frameAt.sp.toNat - t.retBytes) t.retBytes a) := by
    rw [hide_hidden (sr.stackIn t.retBytes sr.room)]
    exact agrees.mem
  have hreal :=
    placed.callees.realiseC c.site.sym called addr cMeaning sr.haddr hc (t.world c.state)
      (Lin.Operand.evalList c.site.lin.vals c.site.args) c.site.lin.mem c.outcome
      (by
        rw [agrees.world]
        exact base.meaning)
  cases mode with
  | direct =>
    have notListed := spec.notHidden rfl
    obtain ⟨next, hstep, exit⟩ :=
      patterns.ccall_step c.site.image.env c.site.image.placement c.site.image.instrs
        c.site.image.asm c.state c.index c.site.sym addr c.site.frameAt.sp cMeaning _ c.site.lin.mem
        _ c.outcome (placed.placedIn base.codeIn) base.instr base.pc agrees.running sr.haddr hc
        (fun h => by
          cases e : t.cHiddenAt c.site.image.env addr
          · rfl
          have h' :=
            (placed.callees.hiddenAt h c.site.sym called addr sr.haddr
                  (by
                    rw [hc]
                    rfl)).mpr
              e
          rw [notListed h] at h'
          cases h')
        agrees.sp agrees.inBody.aligned sr.spGeRet sr.callerWritable agrees.defined
        agrees.keptDefined (base.args.congr (t.kit.conv.argRegs_ordinary notListed)) hmem hreal
    exact ccall_done base sr rfl hstep exit
  | hidden =>
    obtain ⟨isSome, isHidden⟩ := spec.isHidden rfl
    have hiddenAt :=
      (placed.callees.hiddenAt isSome c.site.sym called addr sr.haddr
            (by
              rw [hc]
              rfl)).mp
        isHidden
    have argsTrue :
      t.ArgsAt true c.state c.site.frameAt.sp
        (Lin.Operand.evalList c.site.lin.vals c.site.args) := by
      rw [← isHidden]
      exact base.args
    obtain ⟨next, hstep, exit⟩ :=
      patterns.hccall_step c.site.image.env c.site.image.placement c.site.image.instrs
        c.site.image.asm c.state c.index c.site.sym addr c.site.frameAt.sp cMeaning _ c.site.lin.mem
        _ c.outcome isSome (placed.placedIn base.codeIn) base.instr base.pc agrees.running sr.haddr
        hc hiddenAt agrees.sp agrees.inBody.aligned sr.spGeRet sr.callerWritable agrees.defined
        agrees.keptDefined argsTrue hmem hreal
    exact ccall_done base sr rfl hstep exit

/-- Unified call execution for both direct and hidden-return calls: dispatches Millipede callees
through `call_runs_lin` and C-call entries through `ccall_runs_mode`. -/
private theorem call_runs_mode {t : SelTarget} (tp : t.TargetProof) {c : CallRunCtx t}
    {mode : CallMode} {resultCode : List t.Instr} (base : CallRunBase t c) :
    CallModeSpec t c.site resultCode mode →
      ∃ steps final, CallRunOut t c (mode.exitOutcome c.outcome) steps final := by
  intro spec
  obtain ⟨addr, sr⟩ := call_sym_room tp.laws base
  cases hc : t.cCall c.site.image.env addr with
  | none =>
    obtain ⟨steps, final, out⟩ := call_runs_lin tp base sr hc
    cases mode with
    | direct => exact ⟨steps, final, out⟩
    | hidden =>
      exact
        ⟨steps, final, out.stepsLe, out.ran, out.within,
          out.res.imp_left fun ⟨exit, kept⟩ =>
            ⟨{ exit with results := fun _ h => absurd h (Nat.not_lt_zero _) }, kept⟩⟩
  | some cMeaning => exact ccall_runs_mode tp.patterns base sr hc spec

/-! ## Moving call results and completing the call pattern -/

/-- A call's results are ready to move from the result registers to as many distinct accepted
destinations, in the body of the frame. This is proof-only evidence. -/
private structure ResultsReady (t : SelTarget) (c : t.CallSite) (final : t.State)
    (results : List (BitVec t.wordBits)) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody c.frameAt.sp (t.frameOf c.image.fn).stackBytes final
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : (c.dsts.map (t.kit.ctxOf c.image.fn).spot).Nodup
  /-- there are as many destinations as result words, no more than the result registers -/
  count : c.dsts.length = results.length ∧ c.dsts.length ≤ t.kit.conv.results.length
  /-- the result words are in the result registers -/
  held :
    ∀ i (h : i < results.length) (h' : i < t.kit.conv.results.length),
      t.regs final t.kit.conv.results[i] = some results[i]

/-- Outcome of moving a call's result words to their destination spots. This is proof-only
evidence. -/
private structure CallResultsOut (t : SelTarget) (c : t.CallSite) (final after : t.State)
    (results : List (BitVec t.wordBits)) (code : List t.Instr) : Prop where
  /-- the result move code runs straight from `final` to `after` -/
  straight : t.Straight code final after
  /-- only destination spots and non-callee-saved or destination registers were written -/
  writes :
    ∃ regs,
      t.Writes regs ((c.dsts.map (t.kit.ctxOf c.image.fn).spot).flatMap (t.spotWords c.frameAt.sp))
          final after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ c.dsts
  /-- every destination spot holds its result word -/
  holds :
    ∀ j (h : j < c.dsts.length) (h' : j < results.length),
      t.spotValue after ((t.kit.ctxOf c.image.fn).spot c.dsts[j]) = some results[j]

/-- Ready call results yield the `SpotMovesReq` needed by `spotMoves_run`. -/
private theorem call_results_spotReq {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    {final : t.State} {results : List (BitVec t.wordBits)}
    (ready : ResultsReady t c final results) :
    ∀ {code : List t.Instr},
      t.kit.parallelMove t.kit.temp
            (resultMoves (c.dsts.map (t.kit.ctxOf c.image.fn).spot) t.kit.conv.results) =
          .ok code →
        t.SpotMovesReq
          ⟨c.image.fn, c.frameAt.sp, final, c.dsts,
            (t.kit.conv.results.take c.dsts.length).map Spot.reg,
            resultMoves (c.dsts.map (t.kit.ctxOf c.image.fn).spot) t.kit.conv.results, fun s =>
            (t.spotValue final s).getD 0, code⟩ := by
  intro code hcode
  obtain ⟨count, le⟩ := ready.count
  let ctx := t.kit.ctxOf c.image.fn
  let moves := resultMoves (c.dsts.map ctx.spot) t.kit.conv.results
  have len : moves.length = c.dsts.length := by
    simp only [moves, resultMoves, List.length_map, List.length_zip, Nat.min_eq_left le]
  have moveAt :
    ∀ j (h : j < c.dsts.length),
      moves[j]'(by
            rw [len]
            exact h) =
        { dst := ctx.spot c.dsts[j],
          src := .loc (.reg (t.kit.conv.results[j]'(Nat.lt_of_lt_of_le h le))) } :=
    fun j h => by simp only [moves, resultMoves, List.getElem_map, List.getElem_zip]
  change t.SpotMovesReq ⟨c.image.fn, c.frameAt.sp, final, c.dsts, _, moves, _, code⟩
  exact
    { body := ready.body
      dstsOk := ready.ok
      distinct := ready.distinct
      knownRegs := fun r hr => by
        obtain ⟨r', hr', e⟩ := List.mem_map.mp hr
        rw [← Spot.reg.inj e]
        exact (laws.results_ok r' (List.mem_of_mem_take hr')).1
      knownSlots := fun o ho => by
        obtain ⟨r', -, e⟩ := List.mem_map.mp ho
        cases e
      dstsEq :=
        List.ext_getElem (by simp only [List.length_map, len]) fun j h h' => by
          rw [List.length_map] at h'
          simp only [List.getElem_map, moveAt j h']
          rfl
      srcsKnown := fun m hm s e => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        have hj' : j < c.dsts.length := by
          rw [← len]
          exact hj
        rw [moveAt j hj'] at e
        cases e
        exact
          List.mem_map_of_mem
            (List.mem_iff_getElem.mpr
              ⟨j, by
                simp only [List.length_take, Nat.lt_min]
                exact ⟨hj', Nat.lt_of_lt_of_le hj' le⟩, by simp only [List.getElem_take]⟩)
      holds := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        simp only [List.length_take, Nat.lt_min] at hj
        have hjRes : j < results.length := by
          rw [← count]
          exact hj.1
        simp only [List.getElem_take, spotValue, ready.held j hjRes hj.2, Option.getD_some]
      hcode }

/-- After a callee returns, the parallel move of the result words leaves each in its destination's
spot, writing only the destinations' spots and scratch registers. -/
private theorem call_results_run {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {final : t.State} {results : List (BitVec t.wordBits)}
    (ready : ResultsReady t c final results) :
    ∀ {code : List t.Instr},
      t.kit.parallelMove t.kit.temp
            (resultMoves (c.dsts.map (t.kit.ctxOf c.image.fn).spot) t.kit.conv.results) =
          .ok code →
        ∃ after, CallResultsOut t c final after results code := by
  intro code hcode
  obtain ⟨-, le⟩ := ready.count
  let ctx := t.kit.ctxOf c.image.fn
  let moves := resultMoves (c.dsts.map ctx.spot) t.kit.conv.results
  have len : moves.length = c.dsts.length := by
    simp only [moves, resultMoves, List.length_map, List.length_zip, Nat.min_eq_left le]
  obtain ⟨after, out⟩ :=
    spotMoves_run tp.laws tp.patterns (call_results_spotReq tp.laws ready hcode)
  obtain ⟨regs, writes, which⟩ := out.writes
  refine ⟨after, out.straight, ⟨regs, writes, fun r hr cal => ?_⟩, fun j h h' => ?_⟩
  · rcases which r hr with h | h
    · obtain ⟨s, hs, hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      rw [mem_spotRegs_spot hr']
      exact hl
    · exact absurd cal (not_callee tp.laws (.inr h))
  · have hmem :
      moves[j]'(by
            rw [len]
            exact h) ∈
        moves :=
      List.getElem_mem _
    have hheld := out.dstsHeld _ hmem
    simp only [moves, resultMoves, List.getElem_map, List.getElem_zip] at hheld
    simpa only [Src.eval, spotValue, ready.held j h' (Nat.lt_of_lt_of_le h le),
      Option.getD_some] using hheld

/-- Every location live after a call that is not a destination keeps its Lin word in its spot. -/
private theorem call_kept_live {t : SelTarget} (laws : t.Laws) {c : t.CallSite} {d : CallDecomp t}
    {mid final after : t.State} (around : EffectAround (callEnvelope c d mid) final after) :
    ∀ {junk outcome vals},
      t.SelectOk c.image.fn c.image.instrs →
        c.image.fn.code[c.lin.pc]? = some c.instr →
        LinCallStep c junk outcome vals →
        ∀ {loc : Loc t.Reg},
          loc ∉ c.dsts →
            ((t.kit.ctxOf c.image.fn).live.liveBefore (c.lin.pc + 1)).contains
                (t.kit.locIndex loc) =
              true →
            t.spotValue after ((t.kit.ctxOf c.image.fn).spot loc) = some (vals loc) := by
  intro junk outcome vals ok hget linCall loc hdst live
  rcases live_after_call laws ok hget live with h | ⟨before, notCaller⟩
  · exact absurd h hdst
  have locOk := live_locOk laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) ok before
  rw [setVals_other linCall.setVals hdst]
  cases hloc : loc with
  | reg
    r =>
    have locOk' : t.kit.locOk c.image.fn (.reg r) = true := by
      rw [← hloc]
      exact locOk
    obtain ⟨ns, nr⟩ := (locOk_spot laws locOk').2.1 r rfl
    have callee := (laws.saved_ok r nr ns).1.resolve_left (notCaller r hloc)
    have kept : t.kit.conv.callClobbers (.reg r) = false :=
      Bool.eq_false_iff.mpr fun h => notCaller r hloc (List.contains_iff_mem.mp h)
    simp only [kept, Bool.false_eq_true, ite_false]
    have hlive :
      t.spotValue c.mach ((t.kit.ctxOf c.image.fn).spot (.reg r)) = some (c.lin.vals (.reg r)) := by
      rw [← hloc]
      exact around.agrees.live loc before
    rw [← hlive]
    simp only [SelCtx.spot, spotValue]
    exact
      around.reg callee
        (by
          rw [← hloc]
          exact hdst)
  | stack
    n =>
    have locOk' : t.kit.locOk c.image.fn (.stack n) = true := by
      rw [← hloc]
      exact locOk
    simp only [RegConv.callClobbers, Bool.false_eq_true, ite_false]
    have hlive :
      t.spotValue c.mach ((t.kit.ctxOf c.image.fn).spot (.stack n)) =
        some (c.lin.vals (.stack n)) := by
      rw [← hloc]
      exact around.agrees.live loc before
    rw [← hlive]
    simp only [SelCtx.spot, ctxOf_frame]
    exact
      around.slot laws
        (by
          rw [← hloc]
          exact hdst)
        ((locOk_spot laws locOk').2.2 n rfl).1

/-- Unified Phase 3 post-call simulation for both direct and hidden-return calls, producing
`EffectPostDone` for `EffectEnvelope.run`. -/
private theorem call_post_done {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {d : CallDecomp t} {mid final : t.State} :
    t.SelectOk c.image.fn c.image.instrs →
      c.image.fn.code[c.lin.pc]? = some c.instr →
      (∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true) →
      CallModeSpec t c d.resultCode d.mode →
      ∀ {junk outcome vals},
        LinCallStep c junk outcome vals →
          t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
            { c.lin with
              pc := t.pastCode c.image.fn, mem := outcome.mem, world := outcome.world }
            final →
          t.ExitOk (callEnvelope c d mid).midAtCall
            (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) (callEnvelope c d mid).retAddr
            (c.image.placement.symbolStack c.sym) (c.frameAt.hidden (t.frameOf c.image.fn))
            (d.mode.exitOutcome outcome) final →
          ∃ after, t.EffectPostDone (callEnvelope c d mid) final after := by
  intro ok hget dstsOk spec junk outcome vals linCall past exit
  cases hmode : d.mode with
  | direct =>
    obtain ⟨few, hdist, hres⟩ := spec.directResults hmode
    have distinct := allDistinct_nodup hdist
    rw [List.length_map] at few
    obtain ⟨len, hset⟩ :=
      setVals_getElem linCall.setVals
        (List.Pairwise.of_map _ (fun _ _ h e => h (by rw [e])) distinct)
    obtain ⟨after, resOut⟩ :=
      call_results_run tp
        ⟨past.inBody, dstsOk, distinct, ⟨len, few⟩, by
          simpa [hmode, CallMode.exitOutcome] using exit.results⟩
        hres
    refine ⟨after, resOut.straight, resOut.writes, fun around loc live => ?_⟩
    dsimp only [callEnvelope] at live ⊢
    rw [linCall.linEq] at live ⊢
    dsimp only at live ⊢
    by_cases hdst : loc ∈ c.dsts
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst
      have hj' : j < outcome.results.length := by
        rw [← len]
        exact hj
      exact (resOut.holds j hj hj').trans (congrArg some (hset j hj hj').symm)
    · exact call_kept_live tp.laws around ok hget linCall hdst live
  | hidden =>
    obtain ⟨hpostNil, hdead⟩ := spec.hiddenDead hmode
    refine
      ⟨final, by simpa [hpostNil] using Straight.nil final,
        ⟨[], (Writes.refl _).mono (List.nil_subset _) (List.nil_subset _), fun _ h =>
          absurd h List.not_mem_nil⟩,
        fun around loc live => by
        dsimp only [callEnvelope] at live ⊢
        rw [linCall.linEq] at live ⊢
        dsimp only at live ⊢
        exact
          call_kept_live tp.laws around ok hget linCall
            (fun hd =>
              Bool.false_ne_true
                ((hdead loc hd).symm.trans
                  (liveAfterAt_of_succ
                    ⟨hget, by simp only [StepAt.successors_next, List.mem_singleton], live⟩)))
            live⟩

/-- `ArgsAt` is invariant under changing the program counter via `withPc`. -/
private theorem argsAt_withPc {t : SelTarget} (laws : t.Laws) {h : Bool} {state : t.State}
    {top : BitVec t.wordBits} {words : List (BitVec t.wordBits)} :
    t.ArgsAt h state top words → ∀ addr, t.ArgsAt h (t.withPc state addr) top words := by
  intro args addr
  exact
    ⟨fun i hi hi' => by
      rw [laws.regs_withPc]
      exact args.regArgs i hi hi', fun i hi above => by
      have := args.stackArgs i hi above
      simp only [wordAt, load8, anyUndef, laws.mem_withPc, laws.undef_withPc] at this ⊢
      exact this⟩

/-- The pattern of a call simulates Lin's step by placing arguments, calling the target, and moving
results when direct. Each destination holds its result word, and every other location live after the
call is a callee-saved register preserved by the callee or a spill slot kept by the frame. -/
public theorem call_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.CallSite}
    (at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach)
    (hget : c.image.fn.code[c.lin.pc]? = some (.call c.sym c.args c.dsts c.cCall)) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  have ok := select_ok at_.placed.selected
  obtain ⟨pat, pAt⟩ :=
    pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) at_.placed.selected hget
  obtain ⟨junk, hstep⟩ := at_.step
  obtain ⟨outcome, vals, linCall⟩ := lin_step_call hget hstep
  obtain ⟨d, sel⟩ := selectCallAt_decomp pAt.selected
  have stepAt : t.StepAt ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.instr, pat⟩ :=
    ⟨at_.placed.selected, at_.at_.agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
  have dstsOk : ∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true := fun _ hl =>
    stepAt.locOk (.inr hl)
  have dstsSaved :
    ∀ r, Loc.reg r ∈ c.dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf c.image.fn).savedRegs :=
    fun _ hr => defs_saved laws ⟨_, List.mem_of_getElem? hget, hr⟩
  -- Phase 1: place stack and register arguments.
  obtain ⟨mid, argsOut⟩ := call_args_run ⟨laws, patterns⟩ ⟨ok, at_.at_.agrees, hget, sel.hargs⟩
  have patEq : pat = (callEnvelope c d mid).pattern := sel.patEq
  refine
    EffectEnvelope.run laws (e := callEnvelope c d mid) at_
      ⟨⟨by simpa [← patEq] using pAt.at_, by simpa [linCall.linEq, ← patEq] using pAt.next⟩, by
        rw [← patEq]
        exact t.kit.maxInstrLen_ge c.image.fn hget pAt.selected, ⟨argsOut.straight, argsOut.pre⟩,
        dstsOk, dstsSaved, fun midReady => ?_⟩
  -- Phase 2 & 3: execute the call via `call_runs_mode` and complete results via `call_post_done`.
  have regions :=
    at_.placed.callees.keepsRegions c.sym (mem_callSyms (List.mem_of_getElem? hget) rfl) c.lin.world
      (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem outcome linCall.call
  obtain ⟨steps, final, runOut⟩ :=
    call_runs_mode ⟨laws, patterns⟩ (c :=
      ⟨c, (callEnvelope c d mid).callIndex, (callEnvelope c d mid).midAtCall, outcome⟩)
      ⟨at_, hget, midReady.instr, laws.pc_withPc _ _, midReady.codeIn, midReady.agreesMid,
        argsAt_withPc laws (argsOut.argsAt.congr sel.spec.argRegsEq.symm) _, linCall.call⟩
      sel.spec
  refine
    ⟨steps, final, fun cost le => by
      simpa [SelImage.callCharge, hget, Lin.Instr.callCharge] using runOut.stepsLe cost le,
      runOut.ran, runOut.within, ?_⟩
  rcases runOut.res with ⟨exit, kept⟩ | early
  · refine
      .inl
        ⟨final,
          ⟨exit.pc, .nil _, by simpa [linCall.linEq] using kept, by
            simpa [linCall.linEq, CallMode.exitOutcome_world] using exit.world, by
            simpa [linCall.linEq] using regions⟩,
          fun past =>
          call_post_done ⟨laws, patterns⟩ ok hget dstsOk sel.spec linCall
            (by simpa [linCall.linEq] using past) exit⟩
  · exact
      .inr
        (early.extend
          (by
            dsimp only [callEnvelope]
            rw [linCall.linEq]
            exact List.prefix_refl _))

end SelTarget

end Millipede.Backend

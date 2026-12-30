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
  exact
    ⟨regs, words,
      ⟨⟨fun x h => by simpa [laws.regs_withPc] using pw.writes.regs x h, fun x h => by
          simpa [laws.regs_withPc] using pw.writes.defRegs x h,
          (laws.world_withPc mid addr).trans pw.writes.world,
          (laws.exitStatus_withPc mid addr).trans pw.writes.exitStatus⟩,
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

/-- Preconditions for deriving post-step agreement across an `EffectEnvelope`. This is proof-only
evidence. -/
private structure EffectPostReq (t : SelTarget) (e : t.EffectEnvelope)
    (next final after : t.State) : Prop where
  /-- the enclosing envelope preconditions hold -/
  envReq : t.EffectEnvelopeReq e
  /-- Phase 1 established `EffectMidReady` -/
  mid : t.EffectMidReady e
  /-- Phase 2 bridged `next` to `final` meeting `EffectKept` -/
  ek : t.EffectKept e next final
  /-- the starting machine state agrees with `e.lin` -/
  agrees : t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt e.lin e.mach
  /-- Phase 3 completed post-step moves meeting `EffectPostDone` -/
  postDone : t.EffectPostDone e final after

/-- Completing `EffectPostDone` against `agrees_past` produces post-step `Agrees` for `e.lin'`. -/
private theorem effect_post_agrees {t : SelTarget} (laws : t.Laws) {e : t.EffectEnvelope}
    {next final after : t.State} (p : EffectPostReq t e next final after) :
    t.Agrees (t.kit.ctxOf e.image.fn) e.frameAt e.lin' after := by
  obtain ⟨regs, post, postIn⟩ := p.postDone.post
  have := (frame_words (t.frameOf e.image.fn)).2.2.2
  have past := agrees_past p.mid.agreesMid p.ek
  have around : EffectAround e final after :=
    ⟨p.agrees, p.mid.pre, p.ek.kept, ⟨regs, post, postIn⟩, p.postDone.straight.sp⟩
  refine
    past.of_writes (ps :=
      ⟨t.kit.ctxOf e.image.fn, e.frameAt,
        { e.lin with
          pc := t.pastCode e.image.fn, mem := e.lin'.mem, world := e.lin'.world },
        e.lin', final, after⟩)
      { writes :=
          ⟨⟨regs, _, post, fun r hr cal => .inl (p.envReq.dstsSaved r (postIn r hr cal) cal),
              fun w hw => by
              obtain ⟨n, hn, rfl⟩ := mem_spotWords hw
              have := ((locOk_spot laws (p.envReq.dstsOk _ hn)).2.2 n rfl).2
              dsimp only
              refine ⟨by omega, ?_⟩
              rw [ctxOf_frame]
              omega⟩,
            p.postDone.straight.sp⟩
        memEq := rfl
        worldEq := rfl
        live := p.postDone.live around }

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
    have agrees' := effect_post_agrees laws ⟨req, midReady, ek, agrees, postDone⟩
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

/-- Single frame-word store step inside `stores_run`. This is a mix: `x`, `mid`, `written`, and
`req` carry data, and the remaining fields are proof-only evidence. -/
private structure StoreStepDone {t : SelTarget} {α : Type} (sp : t.StoresSpec α)
    (rest : List α) where
  /-- stored head item -/
  x : α
  /-- machine state after storing `x` -/
  mid : t.State
  /-- enclosing `StoresRun` preconditions for `x :: rest` -/
  req : StoresRun sp (x :: rest)
  /-- scratch registers written by storing `x` -/
  written : List t.Reg
  /-- only `written` and `x`'s slot were modified -/
  writes : t.Writes written [sp.base.toNat + sp.offset x] req.state mid
  /-- the stack pointer is unchanged -/
  spEq : t.regs mid t.sp = t.regs req.state t.sp
  /-- every written register is scratch -/
  scratch : ∀ r ∈ written, r ∈ t.kit.conv.scratch

/-- A single frame-word store preserves the source value of every remaining item in `stores_run`. -/
private theorem store_step_keeps {t : SelTarget} {α : Type} (laws : t.Laws) {sp : t.StoresSpec α}
    {rest : List α} (step : StoreStepDone sp rest) :
    ∀ y ∈ rest, t.srcValue step.mid (sp.src y) = t.srcValue step.req.state (sp.src y) := by
  intro y hy
  have hx := step.req.each step.x List.mem_cons_self
  have yOk := step.req.each y (List.mem_cons_of_mem _ hy)
  have := step.req.body.noWrap
  have fits := hx.fits
  cases e : sp.src y with
  | imm _ => rfl
  | loc s =>
    cases s with
    | reg r => exact step.writes.regs r fun hw => yOk.notScratch r e (step.scratch r hw)
    | slot o =>
      obtain ⟨h8', _, ne⟩ := yOk.slotDisjoint o e
      exact
        step.writes.slot_apart
          ⟨_, step.spEq.trans step.req.body.sp, step.req.body.sp, step.req.body.defined, fun w hw =>
            by
            simp only [List.mem_singleton] at hw
            subst hw
            rw [wordAt_addr _ (by omega)]
            rcases
                wordBytes_apart laws.wordBits_eq h8' hx.aligned
                  (ne step.x List.mem_cons_self).symm with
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
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx.held
    obtain ⟨mid, hm⟩ :=
      tp.patterns.moveTo_runs sp.base sp.size req.state (.slot (sp.offset x)) (sp.src x) v req.body
        hx.fits (fun r e hs => absurd hs (hx.notScratch r e)) hv
    obtain ⟨written, writes, which⟩ := hm.2.2
    have scratch : ∀ r ∈ written, r ∈ t.kit.conv.scratch := fun r h =>
      (which r h).elim (fun h' => by cases h') fun h =>
        h.elim (fun ⟨e, _⟩ => by simpa [e] using tp.laws.moveScratch_scratch) (·.1)
    have := req.body.noWrap
    have fits := hx.fits
    have same : ∀ y ∈ rest, t.srcValue mid (sp.src y) = t.srcValue req.state (sp.src y) :=
      store_step_keeps tp.laws ⟨x, mid, req, written, writes, hm.1.sp, scratch⟩
    have nodup := req.nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    obtain ⟨next, restOut⟩ :=
      ih
        ⟨mid, req.body.of_writes ⟨_, _, writes, hm.1.sp⟩, fun y hy =>
          let hyOk := req.each y (List.mem_cons_of_mem _ hy)
          ⟨hyOk.aligned, hyOk.fits, by simpa [same y hy] using hyOk.held, hyOk.notScratch,
            fun o h =>
            let hd := hyOk.slotDisjoint o h
            ⟨hd.1, hd.2.1, fun z hz => hd.2.2 z (List.mem_cons_of_mem _ hz)⟩⟩,
          nodup.2⟩
    obtain ⟨writtenRest, writesRest, whichRest⟩ := restOut.writes
    refine
      ⟨next, hm.1.append restOut.straight, fun y hy => ?_, written ++ writtenRest,
        writes.trans writesRest, fun r h => (List.mem_append.mp h).elim (scratch r) (whichRest r)⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [writesRest.slot_apart
          ⟨_, restOut.straight.sp.trans (hm.1.sp.trans req.body.sp), hm.1.sp.trans req.body.sp,
            writes.defined req.body.defined, fun w hw => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
            rw [wordAt_addr _ (by omega)]
            rcases
                wordBytes_apart tp.laws.wordBits_eq hx.aligned
                  (req.each z (List.mem_cons_of_mem _ hz)).aligned (Ne.symm (nodup.1 z hz)) with
                h | h <;>
              omega⟩,
        hm.2.1.trans hv.symm]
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

end CallMode

/-- Outgoing stack arguments paired with their zero-based stack-slot indices. -/
private abbrev CallSite.stackArgs {t : SelTarget} (c : t.CallSite) (mode : CallMode) :
    List (Src (Spot t.Reg) × Nat) :=
  ((c.args.map (t.kit.ctxOf c.image.fn).src).drop (t.kit.conv.argRegs mode.isHidden).length).zipIdx

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
private def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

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

/-- Unified decomposition and calling-convention facts for a call pattern accepted by
`SelKit.selectCallAt`, covering both direct and hidden-return calls. This is proof-only evidence. -/
private structure CallModeSpec (t : SelTarget) (c : t.CallSite) (pat : List t.Instr)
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
  /-- argument registers match `conv.argRegs (fn.hiddenCalls.contains sym)` -/
  argRegsEq :
    t.kit.conv.argRegs (c.image.fn.hiddenCalls.contains c.sym) = t.kit.conv.argRegs d.mode.isHidden
  /-- on a direct call, `hiddenArgs` implies `sym` is not listed as hidden -/
  notHidden :
    d.mode = .direct → t.kit.conv.hiddenArgs.isSome → c.image.fn.hiddenCalls.contains c.sym = false
  /-- on a hidden call, `hiddenArgs` is set and `sym` is listed as hidden -/
  isHidden :
    d.mode = .hidden → t.kit.conv.hiddenArgs.isSome ∧ c.image.fn.hiddenCalls.contains c.sym = true
  /-- on a direct call, destinations fit in result registers, are distinct, and select `resultCode` -/
  directResults :
    d.mode = .direct →
      (c.dsts.map (t.kit.ctxOf c.image.fn).spot).length ≤ t.kit.conv.results.length ∧
        allDistinct (c.dsts.map (t.kit.ctxOf c.image.fn).spot) = true ∧
        t.kit.parallelMove t.kit.temp
            (resultMoves (c.dsts.map (t.kit.ctxOf c.image.fn).spot) t.kit.conv.results) =
          .ok d.resultCode
  /-- on a hidden call, `resultCode` is empty and no destination is live after `c.lin.pc` -/
  hiddenDead :
    d.mode = .hidden →
      d.resultCode = [] ∧
        ∀ dst ∈ c.dsts,
          (t.kit.ctxOf c.image.fn).live.liveAfterAt c.lin.pc (t.kit.locIndex dst) = false

/-- Any call pattern accepted by `selectCallAt` decomposes uniformly into a `CallDecomp` and
`CallModeSpec`. -/
private theorem selectCallAt_decomp {t : SelTarget} {c : t.CallSite} {pat : List t.Instr}
    (h :
      t.kit.selectCallAt (t.kit.ctxOf c.image.fn) c.lin.pc c.sym
          (c.args.map (t.kit.ctxOf c.image.fn).src) c.dsts =
        .ok pat) :
    ∃ d : CallDecomp t, CallModeSpec t c pat d := by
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
        t.kit.conv.argRegs_ordinary nh, fun _ => nh, (fun e => by cases e), fun _ =>
        ⟨Nat.not_lt.mp notGt, by simpa only [Bool.not_eq_true', Bool.not_eq_false] using distinct,
          hres⟩,
        (fun e => by cases e)⟩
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
        simpa [CallMode.isHidden, List.append_assoc] using (Except.ok.inj hsel).symm, by
        rw [isHid]
        rfl, (fun e => by cases e), fun _ => ⟨by simp [hcase.hiddenArgs], isHid⟩,
        (fun e => by cases e), fun _ => ⟨rfl, hdead⟩⟩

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
  iterate 3 
    split at h
    · cases h
  exact Bool.eq_false_iff.mpr ‹_›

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
    ∀ x ∈ c.stackArgs mode,
      StoreItemOk ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩
        (c.stackArgs mode) c.mach x := by
  intro x hx
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  let srcs := c.args.map ctx.src
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  obtain ⟨-, outBelow⟩ := outArgWords_le laws req.hget
  have dl := (frame_words (t.frameOf c.image.fn)).2.2.2
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  have inStack : ∀ y ∈ c.stackArgs mode, y.1 ∈ srcs ∧ y.2 < c.args.length - argRegs.length :=
    fun y hy =>
    ⟨List.mem_of_mem_drop (List.fst_mem_of_mem_zipIdx hy), by
      have h := List.snd_lt_of_mem_zipIdx hy
      simp only [List.length_drop, List.length_map] at h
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

/-- Every call operand holds its Lin value in `c.mach` before argument placement. -/
private theorem CallArgsReq.argVal {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∀ {arg : Lin.Operand (Loc t.Reg)},
      arg ∈ c.args →
        t.srcValue c.mach ((t.kit.ctxOf c.image.fn).src arg) = some (arg.eval c.lin.vals) := by
  intro arg ha
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  cases arg with
  | imm _ => rfl
  | loc l =>
    exact req.agrees.live l (reads l (List.mem_flatMap.mpr ⟨.loc l, ha, List.mem_singleton_self _⟩))

/-- Storing outgoing stack arguments preserves every call argument's source value. -/
private theorem call_args_kept {t : SelTarget} (laws : t.Laws) {c : t.CallSite} {mode : CallMode}
    {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∀ {mid1 : t.State} {arg : Lin.Operand (Loc t.Reg)},
      t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst (c.stackArgs mode) c.mach mid1 →
        arg ∈ c.args →
        t.srcValue mid1 ((t.kit.ctxOf c.image.fn).src arg) = some (arg.eval c.lin.vals) := by
  intro mid1 arg stOut ha
  obtain ⟨regs1, writes1, scratch1⟩ := stOut.writes
  have reads := (liveAt laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have htop : c.frameAt.sp.toNat + (t.frameOf c.image.fn).stackBytes = c.frameAt.top :=
    req.agrees.frameTop
  have hnw := req.agrees.noWrap
  rw [← req.argVal laws ha]
  cases arg with
  | imm _ => rfl
  | loc
    l =>
    have hl : l ∈ usesOf c.instr := List.mem_flatMap.mpr ⟨.loc l, ha, List.mem_singleton_self _⟩
    have hspot := spot_of_locOk laws (live_locOk laws req.ok (reads l hl))
    simp only [SelCtx.src, srcValue, spotValue]
    rcases e : (t.kit.ctxOf c.image.fn).spot l with r | o
    · exact writes1.regs r fun h => hspot.1 r e (scratch1 r h)
    · obtain ⟨_, hlo, hhi⟩ := hspot.2 o e
      dsimp only at hlo hhi
      have dl := (frame_words (t.frameOf c.image.fn)).2.2.2
      exact
        writes1.slot_apart
          ⟨_, stOut.straight.sp.trans req.agrees.sp, req.agrees.sp, req.agrees.defined, fun w hw =>
            by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            have hyLt := List.snd_lt_of_mem_zipIdx hy
            simp only [List.length_drop, List.length_map] at hyLt
            have := outArg_bound laws (mode := mode) req.hget y.2 hyLt
            rw [wordAt_addr _ (by omega)]
            omega⟩

/-- Context and evidence showing outgoing stack arguments survive the register-argument moves.
This is a mix: `argCode`, `mid1`, `mid`, and `regs2` are data, and the remaining fields are
proof-only evidence. -/
private structure StackWordReq (t : SelTarget) (c : t.CallSite) (mode : CallMode) where
  /-- instructions emitted for register-argument moves -/
  argCode : List t.Instr
  /-- machine state after storing stack arguments -/
  mid1 : t.State
  /-- machine state after register-argument moves -/
  mid : t.State
  /-- registers written by the register-argument moves -/
  regs2 : List t.Reg
  /-- call-argument preconditions hold -/
  req : CallArgsReq t c mode argCode
  /-- outgoing stack arguments were stored into `mid1` -/
  stOut : t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst (c.stackArgs mode) c.mach mid1
  /-- register-argument moves wrote no memory -/
  writes2 : t.Writes regs2 [] mid1 mid
  /-- stack pointer at `mid` equals `c.frameAt.sp` -/
  spMid : t.regs mid t.sp = c.frameAt.sp

/-- Each outgoing stack argument keeps its stored word after register-argument moves. -/
private theorem call_args_stack_word {t : SelTarget} (laws : t.Laws) {c : t.CallSite}
    {mode : CallMode} (sw : StackWordReq t c mode) :
    ∀ i (hi : i < (Lin.Operand.evalList c.lin.vals c.args).length),
      (t.kit.conv.argRegs mode.isHidden).length ≤ i →
        t.wordAt sw.mid c.frameAt.sp
            (t.wordBytes * (i - (t.kit.conv.argRegs mode.isHidden).length)) =
          some (Lin.Operand.evalList c.lin.vals c.args)[i] := by
  intro i hi above
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  obtain ⟨_, writes1, -⟩ := sw.stOut.writes
  have sp1 := sw.stOut.straight.sp.trans sw.req.agrees.sp
  have hi' : i < c.args.length := by simpa [Lin.Operand.evalList] using hi
  have hv :=
    sw.stOut.stored _
      ((List.mk_mem_zipIdx_iff_getElem? (l := (c.args.map ctx.src).drop argRegs.length) (x :=
            ctx.src c.args[i]) (i := i - argRegs.length)).mpr
        (by
          simp only [argRegs, List.getElem?_drop, List.getElem?_map, Nat.add_sub_of_le above,
            List.getElem?_eq_getElem hi', Option.map_some]))
  rw [sw.req.argVal laws (List.getElem_mem hi')] at hv
  have kept :=
    sw.writes2.slot_apart (offset := t.wordBytes * (i - argRegs.length))
      ⟨_, sw.spMid, sp1, writes1.defined sw.req.agrees.defined, fun _ =>
        False.elim ∘ List.not_mem_nil⟩
  simp only [spotValue, sw.spMid, sp1, Option.bind_some, Lin.Operand.evalList,
    List.getElem_map] at kept hv ⊢
  exact kept.trans hv

/-- The word-aligned stack offsets of `c.stackArgs mode` are distinct. -/
private theorem stackArgs_nodup {t : SelTarget} (laws : t.Laws) (c : t.CallSite) (mode : CallMode) :
    ((c.stackArgs mode).map (t.wordBytes * ·.2)).Nodup := by
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  rw [show
      (c.stackArgs mode).map (t.wordBytes * ·.2) =
        ((c.stackArgs mode).map Prod.snd).map (t.wordBytes * ·)
      from List.map_map.symm,
    List.zipIdx_map_snd]
  exact
    List.Pairwise.map _ (fun _ _ h e => h (Nat.eq_of_mul_eq_mul_left hwbPos e))
      (List.nodup_range' 1)

/-- The arguments of a call are placed where `mode` expects them by storing outgoing stack
arguments and running the register-argument `SpotTransfer`. -/
private theorem call_args_run {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {mode : CallMode} {argCode : List t.Instr} (req : CallArgsReq t c mode argCode) :
    ∃ mid, CallArgsOut t c mode argCode mid := by
  let ctx := t.kit.ctxOf c.image.fn
  let argRegs := t.kit.conv.argRegs mode.isHidden
  have reads :=
    (liveAt tp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have hwb : t.kit.frameConv.wordBytes = t.wordBytes := tp.laws.frameConv_wordBytes
  obtain ⟨mid1, stOut⟩ :=
    stores_run tp (sp :=
      ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩)
      ⟨c.mach, req.agrees.inBody, call_stack_arg_item tp.laws req, stackArgs_nodup tp.laws c mode⟩
  obtain ⟨regs1, writes1, scratch1⟩ := stOut.writes
  have sp1 := stOut.straight.sp.trans req.agrees.sp
  have noScratch : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch := fun _ h =>
    (tp.laws.allocatable_ok _ h).2
  let tr : t.SpotTransfer :=
    ⟨c.frameAt.sp, ctx.frame.stackBytes, mid1, argRegs.map Spot.reg, c.args.map ctx.src, fun i =>
      (Lin.Operand.evalList c.lin.vals c.args).getD i 0, argCode⟩
  obtain ⟨mid, regOut⟩ :=
    SpotTransfer.run (tp.laws.moveLaws tp.patterns) (tr := tr)
      { body := req.agrees.inBody.of_writes ⟨_, _, writes1, stOut.straight.sp⟩
        nodup := nodup_regSpots (tp.laws.argRegs_nodup mode.isHidden)
        dstOk := DstSpotOk.of_allocs noScratch fun r hr => (tp.laws.argRegs_ok mode.isHidden r hr).1
        srcOk := fun i _ hs =>
          SrcSpotOk.of_operands tp.laws.frameConv_wordBytes noScratch
            (fun a ha =>
              operandOk_of_live tp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok
                fun l e => reads l (List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩))
            i hs
        held := fun i _ hs => by
          simp only [tr, List.length_map, List.getElem_map, List.getD_eq_getElem?_getD,
            Lin.Operand.evalList] at hs ⊢
          rw [List.getElem?_eq_getElem (by simpa using hs)]
          simpa only [Option.getD_some, List.getElem_map] using
            call_args_kept tp.laws req stOut (List.getElem_mem hs)
        hcode := by
          rw [← regMoves_eq_zipMoves]
          exact req.hcode }
  obtain ⟨regs2, writes2, which2⟩ := regOut.writes.of_regs
  have spMid := regOut.straight.sp.trans sp1
  refine
    ⟨mid, by simpa [SelKit.stackArgCode, hwb] using stOut.straight.append regOut.straight,
      ⟨fun i hi hi' => by
        have hheld :=
          regOut.held i (by simpa [tr] using hi) (by simpa [tr, Lin.Operand.evalList] using hi')
        simpa [tr, List.getElem_map, spotValue, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi'] using hheld,
        call_args_stack_word tp.laws ⟨argCode, mid1, mid, regs2, req, stOut, writes2, spMid⟩⟩,
      regs1 ++ regs2, _, writes1.trans writes2, regOut.straight.sp.trans stOut.straight.sp,
      fun r hr =>
      not_callee tp.laws
        ((List.mem_append.mp hr).elim (fun h => .inr (scratch1 r h)) fun h =>
          (which2 r h).imp_left fun h => (tp.laws.argRegs_ok mode.isHidden r h).2),
      fun w hw => by
      rw [List.append_nil] at hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      have hyLt : y.2 < c.args.length - argRegs.length := by
        simpa [List.length_drop, List.length_map] using List.snd_lt_of_mem_zipIdx hy
      have hbound := outArg_bound tp.laws (mode := mode) req.hget y.2 hyLt
      simp only [Frame.spillOffset, show (t.frameOf c.image.fn).wordBytes = t.wordBytes from hwb]
      omega⟩

/-! ## Calling the callee or C-call entry -/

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

namespace CallRunCtx

/-- Callee entry stack pointer after pushing the return address. -/
private abbrev entrySp {t : SelTarget} (c : CallRunCtx t) : BitVec t.wordBits :=
  c.site.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes

/-- Return address immediately following the call instruction. -/
private abbrev retAddr {t : SelTarget} (c : CallRunCtx t) : BitVec t.wordBits :=
  codeAddr c.site.image.placement c.site.image.asm (c.index + 1) t.wordBits

/-- Stack budget reserved for the callee symbol. -/
private abbrev symStack {t : SelTarget} (c : CallRunCtx t) : Nat :=
  c.site.image.placement.symbolStack c.site.sym

/-- Caller's hidden-byte predicate. -/
private abbrev hidden {t : SelTarget} (c : CallRunCtx t) : Nat → Bool :=
  c.site.frameAt.hidden (t.frameOf c.site.image.fn)

/-- Evaluated argument words passed to the callee. -/
private abbrev argVals {t : SelTarget} (c : CallRunCtx t) : List (BitVec t.wordBits) :=
  Lin.Operand.evalList c.site.lin.vals c.site.args

end CallRunCtx

/-- Symbol lookup, stack room, and hidden caller stack range for a call instruction. This is
proof-only evidence. -/
private structure CallSymRoom (t : SelTarget) (c : CallRunCtx t) (addr : Nat) : Prop where
  /-- the placement assigns `sym` to `addr` -/
  haddr : c.site.image.placement.symbolAddr c.site.sym = some addr
  /-- the callee's stack allows at least the return address -/
  room : t.retBytes ≤ c.symStack
  /-- the callee's stack fits between `frameAt.low` and `frameAt.sp` -/
  below : c.site.frameAt.low + c.symStack ≤ c.site.frameAt.sp.toNat
  /-- the return-address bytes below `frameAt.sp` are writable -/
  callerWritable : (t.mem c.state).writable (c.site.frameAt.sp.toNat - t.retBytes) t.retBytes = true
  /-- every byte in the callee's stack below `frameAt.sp` is hidden from Lin -/
  stackIn :
    ∀ low ≤ c.symStack,
      ∀ a, inRange (c.site.frameAt.sp.toNat - low) low a = true → c.hidden a = true

/-- The frame stack pointer lies at least `retBytes` above zero. -/
private theorem CallSymRoom.spGeRet {t : SelTarget} {c : CallRunCtx t} {addr : Nat}
    (sr : CallSymRoom t c addr) : t.retBytes ≤ c.site.frameAt.sp.toNat :=
  Nat.le_trans sr.room (Nat.le_trans (Nat.le_add_left _ _) sr.below)

/-- Subtracting `retBytes` from `frameAt.sp` does not wrap. -/
private theorem CallSymRoom.subAddTop {t : SelTarget} {c : CallRunCtx t} {addr : Nat}
    (sr : CallSymRoom t c addr) : c.entrySp.toNat + t.retBytes = c.site.frameAt.sp.toNat :=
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
    t.ArgsAt (c.site.image.fn.hiddenCalls.contains c.site.sym) c.state c.site.frameAt.sp c.argVals
  /-- the call environment returns `c.outcome` -/
  meaning : c.site.image.calls c.site.sym c.site.lin.world c.argVals c.site.lin.mem = some c.outcome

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
    (t.ExitOk c.state c.entrySp c.retAddr c.symStack c.hidden exitOut final ∧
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
    (t.frameOf c.site.image.fn).stackBytes + c.symStack ≤
      t.stackNeed c.site.image.placement c.site.image.fn := by
    unfold stackNeed
    apply Nat.add_le_add_left
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? base.hget, rfl⟩)
  have room : t.retBytes ≤ c.symStack :=
    base.at_.placed.callees.stackRoom c.site.sym (mem_callSyms (List.mem_of_getElem? base.hget) rfl)
      addr c.site.lin.world c.argVals c.site.lin.mem c.outcome haddr base.meaning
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
        t.ExitOk c.state c.entrySp c.retAddr c.symStack c.hidden exitOut final →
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
        have hmem' : inRange (c.entrySp.toNat + t.retBytes - c.symStack) c.symStack a = false := by
          rw [top, inRange_false_iff]
          exact
            (Nat.lt_or_ge a _).imp_right fun _ =>
              Nat.le_of_not_lt fun _ => by
                cases (FrameAt.below_hidden frameTop (by omega) (by omega)).symm.trans h
        rw [exit.mem a hmem', CallRunCtx.hidden, h]
        rfl, exit.readable, exit.writable⟩,
      fun a h out => by
      rw [exit.mem a
          (by
            rw [inRange_false_iff]
            omega),
        CallRunCtx.hidden, h]
      rfl, exit.regions, exit.defined, exit.running⟩

/-- A one-step C-call result packages directly into `CallRunOut`. -/
private theorem ccall_done {t : SelTarget} {c : CallRunCtx t} {addr : Nat} (base : CallRunBase t c)
    (sr : CallSymRoom t c addr) :
    ∀ {mode : CallMode} {next : t.State},
      t.step c.site.image.env c.state = some next →
        t.ExitOk c.state c.entrySp c.retAddr t.retBytes c.hidden (mode.exitOutcome c.outcome) next →
        ∃ steps final, CallRunOut t c (mode.exitOutcome c.outcome) steps final := by
  intro mode next hstep exit
  have room := sr.room
  have agrees := base.agrees
  have e :
    t.ExitOk c.state c.entrySp c.retAddr c.symStack c.hidden (mode.exitOutcome c.outcome) next :=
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
      .inl ⟨e, exitOk_frameKept base sr (by cases mode <;> rfl) e⟩⟩

/-- Preconditions and step postconditions after `patterns.call_step` enters a Millipede callee.
This is proof-only evidence. -/
private structure CallEntered (t : SelTarget) (c : CallRunCtx t) (addr : Nat) (next : t.State) :
    Prop where
  /-- base call preconditions hold -/
  base : CallRunBase t c
  /-- symbol room and stack layout hold -/
  sr : CallSymRoom t c addr
  /-- one machine step moves from `c.state` to `next` -/
  hstep : t.step c.site.image.env c.state = some next
  /-- the program counter is at `addr` -/
  pcN : t.pc next = BitVec.ofNat t.wordBits addr
  /-- the stack pointer moved down by `t.retBytes` -/
  spN : t.regs next t.sp = some c.entrySp
  /-- the return address is stored for the callee -/
  retN : t.retAt next c.retAddr
  /-- argument and kept registers are preserved -/
  regsN : ∀ h r, r ∈ t.kit.conv.argRegs h ∨ r ∈ t.keptRegs → t.regs next r = t.regs c.state r
  /-- bytes outside the return-address slot are unchanged -/
  bytesN :
    ∀ a,
      inRange (c.site.frameAt.sp.toNat - t.retBytes) t.retBytes a = false →
        (t.mem next).bytes a = (t.mem c.state).bytes a
  /-- memory regions are unchanged -/
  regionsN : (t.mem next).regions = (t.mem c.state).regions
  /-- no memory byte is undefined -/
  undefN : ∀ a, t.undef next a = false
  /-- events are unchanged -/
  worldN : t.world next = t.world c.state
  /-- the machine is still running -/
  exitN : t.exitStatus next = none

/-- The callee entry state after `patterns.call_step` satisfies `EntryOk`. -/
private theorem call_runs_lin_entry {t : SelTarget} (laws : t.Laws) {c : CallRunCtx t} {addr : Nat}
    {next : t.State} (ent : CallEntered t c addr next) :
    t.EntryOk addr (c.site.image.fn.hiddenCalls.contains c.site.sym) c.argVals c.retAddr c.symStack
      next c.entrySp := by
  have agrees := ent.base.agrees
  have htop :
    c.site.frameAt.sp.toNat + (t.frameOf c.site.image.fn).stackBytes = c.site.frameAt.top :=
    agrees.frameTop
  have hnw := agrees.noWrap
  have top := ent.sr.subAddTop
  have belowSym := Nat.le_sub_of_add_le ent.sr.below
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws ent.base.hget
  have long := laws.argRegs_long (c.site.image.fn.hiddenCalls.contains c.site.sym)
  have dl := (frame_words (t.frameOf c.site.image.fn)).2.2.2
  refine
    { pc := ent.pcN, running := ent.exitN, spAt := ent.spN
      aligned := by
        rw [top]
        exact agrees.inBody.aligned
      retAt := ent.retN
      keptDefined := fun r hr => by
        rw [ent.regsN false r (.inr hr)]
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
          rw [top, (access_of_regions ent.regionsN _ _).2]
          exact writable_sub agrees.stackWritable.2 belowSym (by omega)⟩
      args := ?_ }
  rw [BitVec.sub_add_cancel]
  refine
    ⟨fun i h h' => (ent.regsN _ _ (.inl (List.getElem_mem h))).trans (ent.base.args.regArgs i h h'),
      fun i h above => ?_⟩
  have hmul :=
    Nat.mul_le_mul_left t.wordBytes
      (show
        i - (t.kit.conv.argRegs (c.site.image.fn.hiddenCalls.contains c.site.sym)).length ≤
          (t.frameOf c.site.image.fn).outArgWords
        by
        rw [CallRunCtx.argVals, Lin.Operand.evalList, List.length_map] at h
        omega)
  have waddr :=
    wordAt_addr c.site.frameAt.sp (offset :=
      t.wordBytes *
        (i - (t.kit.conv.argRegs (c.site.image.fn.hiddenCalls.contains c.site.sym)).length))
      (by omega)
  rw [← ent.base.args.stackArgs i h above]
  simp only [wordAt, waddr]
  exact
    load8_congr ent.regionsN
      (fun _ _ =>
        ent.bytesN _
          (by
            rw [inRange_false_iff, Nat.sub_add_cancel ent.sr.spGeRet]
            exact .inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      fun _ _ => by rw [ent.undefN, agrees.defined]

/-- Entering a Millipede callee preserves bytes outside the callee stack and maintains Lin's memory
view. -/
private theorem call_runs_lin_view {t : SelTarget} {c : CallRunCtx t} {addr : Nat} {next : t.State}
    (ent : CallEntered t c addr next) :
    (∀ a,
        inRange (c.site.frameAt.sp.toNat - c.symStack) c.symStack a = false →
          (t.mem next).bytes a = (t.mem c.state).bytes a) ∧
      MemView c.site.lin.mem (t.mem next)
        (fun a =>
          c.hidden a || inRange (c.entrySp.toNat + t.retBytes - c.symStack) c.symStack a) := by
  have agrees := ent.base.agrees
  have symLe : c.symStack ≤ c.site.frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) ent.sr.below
  have outside :
    ∀ a,
      inRange (c.site.frameAt.sp.toNat - c.symStack) c.symStack a = false →
        (t.mem next).bytes a = (t.mem c.state).bytes a :=
    fun a h =>
    ent.bytesN a
      (inRange_false_iff.mpr <|
        (inRange_false_iff.mp h).imp (Nat.lt_of_lt_of_le · (Nat.sub_le_sub_left ent.sr.room _))
          fun le => by
          rw [Nat.sub_add_cancel ent.sr.spGeRet]
          rw [Nat.sub_add_cancel symLe] at le
          exact le)
  refine ⟨outside, ?_⟩
  rw [ent.sr.subAddTop, hide_hidden (ent.sr.stackIn _ (Nat.le_refl _))]
  exact
    ⟨fun a h =>
      (outside a
            (Bool.eq_false_iff.mpr fun e => by
              rw [ent.sr.stackIn _ (Nat.le_refl _) a e] at h
              cases h)).trans
        (agrees.mem.agree a h),
      fun a h => by
      rw [(access_of_regions ent.regionsN _ _).1]
      exact agrees.mem.readable a h, fun a h => by
      rw [(access_of_regions ent.regionsN _ _).2]
      exact agrees.mem.writable a h⟩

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
  match
    cp.patterns.call_step c.site.image.env c.site.image.placement c.site.image.instrs
      c.site.image.asm c.state c.index c.site.sym addr c.site.frameAt.sp placedIn base.instr base.pc
      agrees.running sr.haddr hc agrees.sp agrees.inBody.aligned sr.spGeRet sr.callerWritable
      agrees.defined with
  |
  ⟨next, step, pc, sp, ret, regs, bytes, regions, undef, world,
      exit⟩ =>
    have ent : CallEntered t c addr next :=
      ⟨base, sr, step, pc, sp, ret, regs, bytes, regions, undef, world, exit⟩
    obtain ⟨outside, hview⟩ := call_runs_lin_view ent
    have top := sr.subAddTop
    have hroom := sr.room
    have hbelow := sr.below
    dsimp only [CallRunCtx.entrySp, CallRunCtx.symStack] at top hroom hbelow
    obtain ⟨steps, final, hr⟩ :=
      placed.callees.realise c.site.sym called addr sr.haddr hc next c.entrySp c.retAddr c.argVals
        c.site.lin.mem c.hidden c.outcome
        (placedIn.of_kept (site :=
            ⟨c.site.image.env, c.site.image.placement, c.site.image.instrs, c.site.image.asm⟩)
            (cp.laws.step_kept _ _ _ step)).codeIn
        (call_runs_lin_entry cp.laws ent) hview undef
        (by simpa [world, agrees.world] using base.meaning)
    have within := hr.2.2.1
    rw [top] at within
    have one : t.stepN c.site.image.env 1 c.state = some next := by
      simp only [stepN, step, Option.bind_some]
    refine
      ⟨1 + steps, final, fun _ le =>
        let ⟨b, hb, hbc⟩ := le c.site.sym called
        Nat.add_le_add_left (Nat.le_trans (hr.2.2.2 b hb) hbc) 1,
        by
        rw [stepN_add, one, Option.bind_some]
        exact hr.1,
        (SpWithin.one ⟨next, agrees.spIn, step, ⟨_, sp, by omega, by omega⟩⟩).append
          ⟨next, one, fun k s hk hs => (within k s hk hs).widen (by omega) (by omega)⟩,
        hr.2.1.imp_left fun exit =>
          let e : t.ExitOk c.state c.entrySp c.retAddr c.symStack c.hidden c.outcome final :=
            { exit with
              kept := fun reg hr => (exit.kept reg hr).trans (regs false reg (.inr hr))
              mem := fun a out => by rw [exit.mem a out, outside a (by rwa [top] at out)]
              regions := exit.regions.trans regions }
          ⟨e, exitOk_frameKept base sr rfl e⟩⟩

/-- Preconditions for a one-step C-call execution. This is a mix: `addr` and `cMeaning` are data,
and the remaining fields are proof-only evidence. -/
private structure CCallReq (t : SelTarget) (c : CallRunCtx t) (pat : List t.Instr)
    (d : CallDecomp t) where
  /-- target symbol address -/
  addr : Nat
  /-- C-call semantic meaning at `addr` -/
  cMeaning : World → List (BitVec t.wordBits) → Memory → Option (CallOutcome t.wordBits)
  /-- base call preconditions hold -/
  base : CallRunBase t c
  /-- symbol room and stack layout hold -/
  sr : CallSymRoom t c addr
  /-- `addr` is registered as a C-call entry with `cMeaning` -/
  hc : t.cCall c.site.image.env addr = some cMeaning
  /-- calling-convention decomposition of `pat` -/
  spec : CallModeSpec t c.site pat d

/-- One-step C-call execution for both direct and hidden-return calls via `ccall_step` or
`hccall_step`. -/
private theorem ccall_runs_mode {t : SelTarget} (patterns : t.Patterns) {c : CallRunCtx t}
    {pat : List t.Instr} {d : CallDecomp t} (req : CCallReq t c pat d) :
    ∃ steps final, CallRunOut t c (d.mode.exitOutcome c.outcome) steps final := by
  have base := req.base
  have sr := req.sr
  have hc := req.hc
  have placed := base.at_.placed
  have agrees := base.agrees
  have called := mem_callSyms (List.mem_of_getElem? base.hget) rfl
  have hmem :
    MemView c.site.lin.mem (t.mem c.state)
      (fun a => c.hidden a || inRange (c.site.frameAt.sp.toNat - t.retBytes) t.retBytes a) := by
    rw [hide_hidden (sr.stackIn t.retBytes sr.room)]
    exact agrees.mem
  have hreal :=
    placed.callees.realiseC c.site.sym called req.addr req.cMeaning sr.haddr hc (t.world c.state)
      c.argVals c.site.lin.mem c.outcome
      (by
        rw [agrees.world]
        exact base.meaning)
  cases hm : d.mode with
  | direct =>
    have notListed := req.spec.notHidden hm
    obtain ⟨next, hstep, exit⟩ :=
      patterns.ccall_step c.site.image.env c.site.image.placement c.site.image.instrs
        c.site.image.asm c.state c.index c.site.sym req.addr c.site.frameAt.sp req.cMeaning _
        c.site.lin.mem _ c.outcome (placed.placedIn base.codeIn) base.instr base.pc agrees.running
        sr.haddr hc
        (fun h => by
          cases e : t.cHiddenAt c.site.image.env req.addr
          · rfl
          have h' :=
            (placed.callees.hiddenAt h c.site.sym called req.addr sr.haddr (by simp [hc])).mpr e
          rw [notListed h] at h'
          cases h')
        agrees.sp agrees.inBody.aligned sr.spGeRet sr.callerWritable agrees.defined
        agrees.keptDefined (base.args.congr (t.kit.conv.argRegs_ordinary notListed)) hmem hreal
    exact ccall_done (mode := .direct) base sr hstep exit
  | hidden =>
    obtain ⟨isSome, isHidden⟩ := req.spec.isHidden hm
    have hiddenAt :=
      (placed.callees.hiddenAt isSome c.site.sym called req.addr sr.haddr (by simp [hc])).mp
        isHidden
    obtain ⟨next, hstep, exit⟩ :=
      patterns.hccall_step c.site.image.env c.site.image.placement c.site.image.instrs
        c.site.image.asm c.state c.index c.site.sym req.addr c.site.frameAt.sp req.cMeaning _
        c.site.lin.mem _ c.outcome isSome (placed.placedIn base.codeIn) base.instr base.pc
        agrees.running sr.haddr hc hiddenAt agrees.sp agrees.inBody.aligned sr.spGeRet
        sr.callerWritable agrees.defined agrees.keptDefined
        (by simpa only [isHidden] using base.args) hmem hreal
    exact ccall_done (mode := .hidden) base sr hstep exit

/-- Unified call execution for both direct and hidden-return calls: dispatches Millipede callees
through `call_runs_lin` and C-call entries through `ccall_runs_mode`. -/
private theorem call_runs_mode {t : SelTarget} (tp : t.TargetProof) {c : CallRunCtx t}
    {pat : List t.Instr} {d : CallDecomp t} (base : CallRunBase t c) :
    CallModeSpec t c.site pat d →
      ∃ steps final, CallRunOut t c (d.mode.exitOutcome c.outcome) steps final := by
  intro spec
  obtain ⟨addr, sr⟩ := call_sym_room tp.laws base
  cases hc : t.cCall c.site.image.env addr with
  | none =>
    obtain ⟨steps, final, out⟩ := call_runs_lin tp base sr hc
    cases d.mode with
    | direct => exact ⟨steps, final, out⟩
    | hidden =>
      exact
        ⟨steps, final, out.stepsLe, out.ran, out.within,
          out.res.imp_left fun ⟨exit, kept⟩ =>
            ⟨{ exit with results := fun _ h => absurd h (Nat.not_lt_zero _) }, kept⟩⟩
  | some cMeaning => exact ccall_runs_mode tp.patterns ⟨addr, cMeaning, base, sr, hc, spec⟩

/-! ## Moving call results and completing the call pattern -/

/-- `resultMoves` is `zipMoves` reading from the result registers. -/
private theorem resultMoves_eq_zipMoves {R : Type} (dsts : List (Spot R)) (regs : List R) :
    resultMoves dsts regs = zipMoves dsts (regs.map fun r => .loc (.reg r)) := by
  induction dsts generalizing regs with
  | nil => rfl
  | cons d ds ih =>
    cases regs with
    | nil => rfl
    | cons r rs =>
      simp only [resultMoves, zipMoves, List.map_cons, List.zip_cons_cons] at ih ⊢
      rw [ih rs]

/-- The `SpotTransfer` moving call result words from `conv.results` into `c.dsts`. -/
private abbrev callResultsTransfer {t : SelTarget} (c : t.CallSite) (final : t.State)
    (results : List (BitVec t.wordBits)) (code : List t.Instr) : t.SpotTransfer :=
  ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, final, c.dsts.map (t.kit.ctxOf c.image.fn).spot,
    t.kit.conv.results.map fun r => .loc (.reg r), fun i => results.getD i 0, code⟩

/-- Preconditions for running the direct call-result `SpotTransfer`. This is a mix: `pat` and `d`
are data, and the remaining fields are proof-only evidence. -/
private structure ResultsReady (t : SelTarget) (c : t.CallSite) (final : t.State)
    (results : List (BitVec t.wordBits)) where
  /-- selected call pattern -/
  pat : List t.Instr
  /-- unpacked call mode and code pieces -/
  d : CallDecomp t
  /-- every destination location is accepted by selection -/
  dstsOk : ∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true
  /-- calling-convention decomposition of `pat` -/
  spec : CallModeSpec t c pat d
  /-- the call uses direct register returns -/
  hmode : d.mode = .direct
  /-- destination count matches returned result count -/
  hlen : c.dsts.length = results.length
  /-- `final` is in the body of the caller's frame -/
  body : t.InBody c.frameAt.sp (t.frameOf c.image.fn).stackBytes final
  /-- each result register holds its returned word in `final` -/
  held :
    ∀ i (h : i < results.length) (h' : i < t.kit.conv.results.length),
      t.regs final t.kit.conv.results[i] = some results[i]

/-- After a callee returns, the result `SpotTransfer` leaves each destination holding its result
word and writes only destination spots and non-callee-saved or destination registers. -/
private theorem call_results_run {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {final : t.State} {results : List (BitVec t.wordBits)}
    (ready : ResultsReady t c final results) :
    ∃ after, (callResultsTransfer c final results ready.d.resultCode).Out after := by
  obtain ⟨_, hdist, hres⟩ := ready.spec.directResults ready.hmode
  refine
    SpotTransfer.run (tp.laws.moveLaws tp.patterns) (tr :=
      callResultsTransfer c final results ready.d.resultCode)
      { body := ready.body
        nodup := allDistinct_nodup hdist
        dstOk := DstSpotOk.of_locs tp.laws ready.dstsOk
        srcOk := fun i _ hs s he => by
          simp only [List.length_map, List.getElem_map, Lin.Operand.loc.injEq] at hs he
          subst he
          exact (tp.laws.allocatable_ok _ (tp.laws.results_ok _ (List.getElem_mem hs)).1).2
        held := fun i hd hs => by
          simp only [List.length_map] at hd hs
          have hiRes : i < results.length := by
            rw [← ready.hlen]
            exact hd
          simp only [List.getElem_map, srcValue, spotValue, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hiRes, Option.getD_some]
          exact ready.held i hiRes hs
        hcode := by
          rw [resultMoves_eq_zipMoves] at hres
          exact hres }

/-- Selection and Lin-step facts shared by `call_kept_live` and `call_post_done`. This is
proof-only evidence. -/
private structure CallLinInfo (t : SelTarget) (c : t.CallSite)
    (junk : Nat → Loc t.Reg → Word t.wordBits) (outcome : CallOutcome t.wordBits)
    (vals : Loc t.Reg → Word t.wordBits) : Prop where
  /-- selection accepted the enclosing function -/
  ok : t.SelectOk c.image.fn c.image.instrs
  /-- the Lin instruction at `c.lin.pc` is `c.instr` -/
  hget : c.image.fn.code[c.lin.pc]? = some c.instr
  /-- Lin stepped the call yielding `outcome` and `vals` -/
  linCall : LinCallStep c junk outcome vals

/-- Context and evidence showing a non-destination live location keeps its Lin value across a call.
This is a mix: `mid`, `final`, `after`, `loc`, `junk`, `outcome`, and `vals` are data, and the
remaining fields are proof-only evidence. -/
private structure CallKeptReq (t : SelTarget) (c : t.CallSite) (d : CallDecomp t) where
  /-- state after pre-call argument moves -/
  mid : t.State
  /-- state after callee return -/
  final : t.State
  /-- state after post-call result moves -/
  after : t.State
  /-- live non-destination location -/
  loc : Loc t.Reg
  /-- junk word generator for clobbered registers -/
  junk : Nat → Loc t.Reg → Word t.wordBits
  /-- callee outcome -/
  outcome : CallOutcome t.wordBits
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- frame-preservation evidence across the envelope -/
  around : EffectAround (callEnvelope c d mid) final after
  /-- selection and Lin-step facts for `c` -/
  info : CallLinInfo t c junk outcome vals
  /-- `loc` is not one of the call's destinations -/
  notDst : loc ∉ c.dsts
  /-- `loc` is live after the call -/
  live :
    ((t.kit.ctxOf c.image.fn).live.liveBefore (c.lin.pc + 1)).contains (t.kit.locIndex loc) = true

/-- Every location live after a call that is not a destination keeps its Lin word in its spot. -/
private theorem call_kept_live {t : SelTarget} (laws : t.Laws) {c : t.CallSite} {d : CallDecomp t}
    (req : CallKeptReq t c d) :
    t.spotValue req.after ((t.kit.ctxOf c.image.fn).spot req.loc) = some (req.vals req.loc) := by
  rcases live_after_call laws req.info.ok req.info.hget req.live with h | ⟨before, notCaller⟩
  · exact absurd h req.notDst
  have locOk := live_locOk laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.info.ok before
  have hlive := req.around.agrees.live req.loc before
  rw [setVals_other req.info.linCall.setVals req.notDst]
  cases hloc : req.loc with
  | reg
    r =>
    have hok : t.kit.locOk c.image.fn (.reg r) = true := by
      rw [← hloc]
      exact locOk
    obtain ⟨ns, nr⟩ := (locOk_spot laws hok).2.1 r rfl
    have callee := (laws.saved_ok r nr ns).1.resolve_left (notCaller r hloc)
    have kept : t.kit.conv.callClobbers (.reg r) = false :=
      Bool.eq_false_iff.mpr fun h => notCaller r hloc (List.contains_iff_mem.mp h)
    simp only [kept, Bool.false_eq_true, ite_false]
    rw [hloc] at hlive
    rw [← hlive]
    exact req.around.reg callee (by simpa [hloc] using req.notDst)
  | stack
    n =>
    have hok : t.kit.locOk c.image.fn (.stack n) = true := by
      rw [← hloc]
      exact locOk
    simp only [RegConv.callClobbers, Bool.false_eq_true, ite_false]
    rw [hloc] at hlive
    rw [← hlive]
    exact
      req.around.slot laws (by simpa [hloc] using req.notDst) ((locOk_spot laws hok).2.2 n rfl).1

/-- Preconditions for Phase 3 post-call simulation. This is a mix: `pat`, `junk`, `outcome`, and
`vals` are data, and the remaining fields are proof-only evidence. -/
private structure CallPostReq (t : SelTarget) (c : t.CallSite) (d : CallDecomp t)
    (mid final : t.State) where
  /-- selected call pattern -/
  pat : List t.Instr
  /-- junk word generator for clobbered registers -/
  junk : Nat → Loc t.Reg → Word t.wordBits
  /-- callee outcome -/
  outcome : CallOutcome t.wordBits
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- selection and Lin-step facts for `c` -/
  info : CallLinInfo t c junk outcome vals
  /-- every destination location is accepted by selection -/
  dstsOk : ∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true
  /-- calling-convention decomposition of `pat` -/
  spec : CallModeSpec t c pat d
  /-- post-return state agrees with Lin past the code -/
  past :
    t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
      { c.lin with
        pc := t.pastCode c.image.fn, mem := outcome.mem, world := outcome.world }
      final
  /-- callee exit satisfies `ExitOk` -/
  exit :
    t.ExitOk (callEnvelope c d mid).midAtCall (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (callEnvelope c d mid).retAddr (c.image.placement.symbolStack c.sym)
      (c.frameAt.hidden (t.frameOf c.image.fn)) (d.mode.exitOutcome outcome) final

/-- Unified Phase 3 post-call simulation for both direct and hidden-return calls, producing
`EffectPostDone` for `EffectEnvelope.run`. -/
private theorem call_post_done {t : SelTarget} (tp : t.TargetProof) {c : t.CallSite}
    {d : CallDecomp t} {mid final : t.State} (req : CallPostReq t c d mid final) :
    ∃ after, t.EffectPostDone (callEnvelope c d mid) final after := by
  cases hmode : d.mode with
  | direct =>
    obtain ⟨few, hdist, -⟩ := req.spec.directResults hmode
    have distinct := allDistinct_nodup hdist
    rw [List.length_map] at few
    obtain ⟨len, hset⟩ :=
      setVals_getElem req.info.linCall.setVals
        (List.Pairwise.of_map _ (fun _ _ h e => h (by rw [e])) distinct)
    obtain ⟨after, resOut⟩ :=
      call_results_run tp
        ⟨req.pat, d, req.dstsOk, req.spec, hmode, len, req.past.inBody, by
          simpa [hmode, CallMode.exitOutcome] using req.exit.results⟩
    obtain ⟨wregs, wwrites, wcallee⟩ := resOut.writes.calleeIn tp.laws
    refine ⟨after, resOut.straight, ⟨wregs, wwrites, fun r hr cal => ?_⟩, fun around loc live => ?_⟩
    · obtain ⟨loc, hloc, he⟩ := List.mem_map.mp (wcallee r hr cal)
      have hreg : Loc.reg r = loc :=
        mem_spotRegs_spot
          (by
            rw [he]
            exact List.mem_singleton_self _)
      rwa [hreg]
    · simp only [req.info.linCall.linEq] at live ⊢
      by_cases hdst : loc ∈ c.dsts
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst
        have hj' : j < req.outcome.results.length := by rwa [← len]
        have hheld := resOut.held j (by simpa using hj) (by simpa using Nat.lt_of_lt_of_le hj few)
        simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
          Option.getD_some] at hheld
        exact hheld.trans (congrArg some (hset j hj hj').symm)
      · exact
          call_kept_live tp.laws
            ⟨mid, final, after, loc, req.junk, req.outcome, req.vals, around, req.info, hdst, live⟩
  | hidden =>
    obtain ⟨hpostNil, hdead⟩ := req.spec.hiddenDead hmode
    refine
      ⟨final, by simpa [hpostNil] using Straight.nil final,
        ⟨[], (Writes.refl _).mono (List.nil_subset _) (List.nil_subset _), fun _ h =>
          absurd h List.not_mem_nil⟩,
        fun around loc live => by
        simp only [req.info.linCall.linEq] at live ⊢
        exact
          call_kept_live tp.laws
            ⟨mid, final, final, loc, req.junk, req.outcome, req.vals, around, req.info, fun hd =>
              Bool.false_ne_true
                ((hdead loc hd).symm.trans
                  (liveAfterAt_of_succ
                    ⟨req.info.hget, by simp only [StepAt.successors_next, List.mem_singleton],
                      live⟩)),
              live⟩⟩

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
  obtain ⟨d, spec⟩ := selectCallAt_decomp pAt.selected
  have stepAt : t.StepAt ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.instr, pat⟩ :=
    ⟨at_.placed.selected, at_.at_.agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
  have dstsOk : ∀ loc ∈ c.dsts, t.kit.locOk c.image.fn loc = true := fun _ hl =>
    stepAt.locOk (.inr hl)
  have dstsSaved :
    ∀ r, Loc.reg r ∈ c.dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf c.image.fn).savedRegs :=
    fun _ hr => defs_saved laws ⟨_, List.mem_of_getElem? hget, hr⟩
  -- Phase 1: place stack and register arguments.
  obtain ⟨mid, argsOut⟩ := call_args_run ⟨laws, patterns⟩ ⟨ok, at_.at_.agrees, hget, spec.hargs⟩
  have patEq : pat = (callEnvelope c d mid).pattern := spec.patEq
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
  have argsAtMid := argsOut.argsAt.congr spec.argRegsEq.symm
  obtain ⟨steps, final, runOut⟩ :=
    call_runs_mode ⟨laws, patterns⟩ (c :=
      ⟨c, (callEnvelope c d mid).callIndex, (callEnvelope c d mid).midAtCall, outcome⟩)
      ⟨at_, hget, midReady.instr, laws.pc_withPc _ _, midReady.codeIn, midReady.agreesMid,
        ⟨fun i hi hi' => by simpa [laws.regs_withPc] using argsAtMid.regArgs i hi hi',
          fun i hi above => by
          have h := argsAtMid.stackArgs i hi above
          simp only [wordAt, load8, anyUndef, laws.mem_withPc, laws.undef_withPc] at h ⊢
          exact h⟩,
        linCall.call⟩
      spec
  refine
    ⟨steps, final, fun cost le => by
      simpa [SelImage.callCharge, hget, Lin.Instr.callCharge] using runOut.stepsLe cost le,
      runOut.ran, runOut.within, ?_⟩
  rcases runOut.res with ⟨exit, kept⟩ | early
  · refine
      .inl
        ⟨final,
          ⟨exit.pc, .nil _, by simpa [linCall.linEq] using kept, by
            simpa [linCall.linEq,
              show (d.mode.exitOutcome outcome).world = outcome.world by cases d.mode <;> rfl] using
              exit.world,
            by simpa [linCall.linEq] using regions⟩,
          fun past =>
          call_post_done ⟨laws, patterns⟩
            ⟨pat, junk, outcome, vals, ⟨ok, hget, linCall⟩, dstsOk, spec, by
              simpa [linCall.linEq] using past, exit⟩⟩
  · exact
      .inr
        (early.extend
          (by
            dsimp only [callEnvelope]
            rw [linCall.linEq]
            exact List.prefix_refl _))

end SelTarget

end Millipede.Backend

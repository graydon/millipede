module

public import Millipede.Backend.SelReturn

/-!
# The pattern of a call

`call_pattern` proves that the pattern of a Lin `call` simulates Lin's step on the machine: the
stack arguments are stored and the register arguments moved (`call_args_run`), the symbol is called
(`call_runs`, reaching the callee only through `CalleesRealise`), and the results are moved
(`call_results_run`). What a call shares with a system call is here too: `around_done` runs code
before a call or a trap, the call or trap, and code after it, and `Around.agrees_after` gives
agreement with Lin after it when the call or trap keeps the frame (`FrameKept`).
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

/-- **The machine answers Lin's step** when a run reaches an instruction from which `stepCode`
runs to the start of the next pattern, in a state that agrees with Lin's state after the step. The
run takes at most two machine steps for each step of `stepCode`, which together with the steps
before it stay within the bound of `CallStepDone`. -/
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

/-- Evidence that byte `a` lies in the call's stack strictly below the current frame. This is
proof-only evidence. -/
private structure BelowFrame {t : SelTarget} (frameAt : t.FrameAt) (frame : Frame t.Reg) (a : Nat) :
    Prop where
  /-- the frame sits immediately below `frameAt.top` -/
  frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top
  /-- `a` is at or above `frameAt.low` -/
  lo : frameAt.low ≤ a
  /-- `a` is strictly below `frameAt.sp` -/
  hi : a < frameAt.sp.toNat

/-- A byte of the call's stack below the frame is hidden from Lin. -/
private theorem FrameAt.below_hidden {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg}
    {a : Nat} (h : BelowFrame frameAt frame a) : frameAt.hidden frame a = true := by
  have := dataOffset_le frame
  have htop := h.frameTop
  have hhi := h.hi
  exact (FrameAt.inStack_hidden (frame := frame) h.lo (by omega) (.inl (by omega))).2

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

/-- Parameters for carrying agreement past the code across a `FrameKept` transition. This is
data. -/
public structure PastCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call or trap -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call or trap -/
  state : t.State
  /-- machine state after the call or trap -/
  next : t.State
  /-- Lin memory after the call or trap -/
  linMem : Memory
  /-- event log after the call or trap -/
  world : World

/-- Preconditions for `Agrees.past`. This is proof-only evidence. -/
public structure PastReq (t : SelTarget) (c : t.PastCtx) : Prop where
  /-- `c.state` agrees with `c.lin` -/
  agrees : t.Agrees (t.kit.ctxOf c.fn) c.frameAt c.lin c.state
  /-- the call or trap keeps the frame -/
  kept : t.FrameKept c.frameAt (t.frameOf c.fn) c.state c.next c.linMem
  /-- the machine event log matches `c.world` -/
  sameWorld : t.world c.next = c.world
  /-- Lin memory regions are preserved -/
  regions : c.linMem.regions = c.lin.mem.regions

/-- **Agreement past the code survives a change that keeps the frame**, with Lin's memory and
events those the change gives, when Lin's memory keeps its regions. -/
public theorem Agrees.past {t : SelTarget} {c : t.PastCtx} (req : t.PastReq c) :
    t.Agrees (t.kit.ctxOf c.fn) c.frameAt
      { c.lin with
        pc := t.pastCode c.fn, mem := c.linMem, world := c.world }
      c.next := by
  have agrees := req.agrees
  have kept := req.kept
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  have dl := dataOffset_le (t.frameOf c.fn)
  exact
    { agrees with
      live := fun _ h => by
        rw [liveBefore_pastCode] at h
        cases h
      sp := kept.sp.trans agrees.sp
      mem := kept.view
      world := req.sameWorld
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
        agrees.leaveView a (by simpa only [leaveFrame, Memory.readable, req.regions] using h) }

/-- Parameters for reading a private frame slot across a `FrameKept` transition. This is data. -/
public structure KeptSlotCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call or trap -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call or trap -/
  state : t.State
  /-- machine state after the call or trap -/
  next : t.State
  /-- Lin memory after the call or trap -/
  linMem : Memory
  /-- byte offset of the frame slot -/
  offset : Nat

/-- Preconditions for `FrameKept.slot`. This is proof-only evidence. -/
public structure KeptSlotReq (t : SelTarget) (c : t.KeptSlotCtx) : Prop where
  /-- `c.state` agrees with `c.lin` -/
  agrees : t.Agrees (t.kit.ctxOf c.fn) c.frameAt c.lin c.state
  /-- the call or trap keeps the frame -/
  kept : t.FrameKept c.frameAt (t.frameOf c.fn) c.state c.next c.linMem
  /-- the slot lies below the data block -/
  below : c.offset + t.wordBytes ≤ (t.frameOf c.fn).dataOffset

/-- A frame word below the data block reads the same across a change that keeps the frame. -/
public theorem FrameKept.slot {t : SelTarget} {c : t.KeptSlotCtx} (req : t.KeptSlotReq c) :
    t.spotValue c.next (.slot c.offset) = t.spotValue c.state (.slot c.offset) := by
  have agrees := req.agrees
  have kept := req.kept
  have below := req.below
  have frameTop := agrees.frameTop
  have := (frame_words (t.frameOf c.fn)).2.2.2
  have := agrees.noWrap
  rw [ctxOf_frame] at frameTop
  simp only [spotValue, kept.sp, agrees.sp, Option.bind_some, wordAt,
    wordAt_addr _ (show c.frameAt.sp.toNat + c.offset < 2 ^ t.wordBits by omega)]
  exact
    load8_congr kept.regions
      (fun _ _ =>
        kept.hidden _
          (FrameAt.private_byte (frame := t.frameOf c.fn) (w := c.frameAt.sp.toNat + c.offset)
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

/-- Parameters for carrying agreement past the code across `PreWrites`. This is data. -/
public structure AtCallCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call or trap -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before pre-call code -/
  mach : t.State
  /-- machine state after pre-call code -/
  mid : t.State

/-- **The state before a call or a trap agrees with Lin but for the locations**, which Lin's state
past the code does not hold. -/
public theorem agrees_at_call {t : SelTarget} {c : t.AtCallCtx}
    (agrees : t.Agrees (t.kit.ctxOf c.fn) c.frameAt c.lin c.mach)
    (pre : t.PreWrites c.fn c.frameAt c.mach c.mid) :
    t.Agrees (t.kit.ctxOf c.fn) c.frameAt { c.lin with pc := t.pastCode c.fn } c.mid := by
  obtain ⟨regs, words, pw⟩ := pre
  refine
    agrees.of_writes (ps :=
      ⟨t.kit.ctxOf c.fn, c.frameAt, c.lin, { c.lin with pc := t.pastCode c.fn }, c.mach, c.mid⟩)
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

/-- The states and metadata around one call or system call pattern. This is data. -/
public structure AroundCtx (t : SelTarget) where
  /-- the Lin function being executed -/
  fn : Lin.Fn (Loc t.Reg)
  /-- where the running function's frame sits in memory -/
  frameAt : t.FrameAt
  /-- Lin's state before the call or system call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- the destination locations written by the call or system call -/
  dsts : List (Loc t.Reg)
  /-- machine state before the pattern -/
  mach : t.State
  /-- machine state after pre-call setup -/
  mid : t.State
  /-- machine state after the call or trap -/
  final : t.State
  /-- machine state after post-call moves -/
  after : t.State
  /-- Lin's memory after the call or trap -/
  linMem : Memory

/-- A run around a call or a trap from `ac.mach`, which agrees with Lin: code writing as `PreWrites`
says up to `ac.mid`, the call or trap keeping the frame up to `ac.final`, and code writing the
spots of the destinations `ac.dsts` and no other callee-saved register up to `ac.after`. This is
proof-only evidence. -/
public structure Around {t : SelTarget} (ac : t.AroundCtx) : Prop where
  /-- the state before agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf ac.fn) ac.frameAt ac.lin ac.mach
  /-- the code before the call or trap -/
  pre : t.PreWrites ac.fn ac.frameAt ac.mach ac.mid
  /-- the call or trap keeps the frame -/
  kept : t.FrameKept ac.frameAt (t.frameOf ac.fn) ac.mid ac.final ac.linMem
  /-- the code after it writes the destinations, and no other callee-saved register -/
  post :
    ∃ regs,
      t.Writes regs ((ac.dsts.map (t.kit.ctxOf ac.fn).spot).flatMap (t.spotWords ac.frameAt.sp))
          ac.final ac.after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ ac.dsts
  /-- the code after it keeps the stack pointer -/
  sp : t.regs ac.after t.sp = t.regs ac.final t.sp
  /-- the destinations are locations selection accepts -/
  dstsOk : ∀ loc ∈ ac.dsts, t.kit.locOk ac.fn loc = true
  /-- a callee-saved register among them is one the prologue saves -/
  dstsSaved :
    ∀ r, Loc.reg r ∈ ac.dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf ac.fn).savedRegs

namespace Around

/-- A callee-saved register that is no destination holds after the run what it held before. -/
public theorem reg {t : SelTarget} {ac : t.AroundCtx} (around : Around ac) {r : t.Reg}
    (callee : r ∈ t.kit.conv.calleeSaved) (notDst : Loc.reg r ∉ ac.dsts) :
    t.regs ac.after r = t.regs ac.mach r := by
  obtain ⟨_, _, pw⟩ := around.pre
  obtain ⟨_, postWrites, postIn⟩ := around.post
  rw [postWrites.regs r fun h => notDst (postIn r h callee), around.kept.callee r callee,
    pw.writes.regs r fun h => pw.notCallee r h callee]

/-- Evidence that spill slot `n` of `fn` is valid and is not written by any destination in `dsts`.
This is proof-only evidence. -/
public structure SpillKept {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) (dsts : List (Loc t.Reg))
    (n : Nat) : Prop where
  /-- spill slot `n` is not a destination -/
  notDst : Loc.stack n ∉ dsts
  /-- `n` lies within `fn`'s spill slots -/
  inSpills : n < (t.frameOf fn).spillSlots

/-- A spill slot that is no destination holds after the run what it held before. -/
public theorem slot {t : SelTarget} (laws : t.Laws) {ac : t.AroundCtx} (around : Around ac)
    {n : Nat} (hn : SpillKept ac.fn ac.dsts n) :
    t.spotValue ac.after (.slot ((t.frameOf ac.fn).spillOffset n)) =
      t.spotValue ac.mach (.slot ((t.frameOf ac.fn).spillOffset n)) := by
  have notDst := hn.notDst
  have hlt := hn.inSpills
  have agrees := around.agrees
  have := agrees.frameTop
  have := agrees.noWrap
  have fw := frame_words (t.frameOf ac.fn)
  have hwb : (t.frameOf ac.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have below : (t.frameOf ac.fn).spillOffset n + t.wordBytes ≤ (t.frameOf ac.fn).dataOffset := by
    rw [← hwb]
    exact (t.frameOf ac.fn).spill_below_data n hlt
  obtain ⟨_, _, pw⟩ := around.pre
  rw [hwb] at fw
  obtain ⟨_, postWrites, -⟩ := around.post
  have atCall :=
    agrees_at_call (c := ⟨ac.fn, ac.frameAt, ac.lin, ac.mach, ac.mid⟩) agrees around.pre
  have spMid := atCall.sp
  have fits : ac.frameAt.sp.toNat + (t.frameOf ac.fn).spillOffset n < 2 ^ t.wordBits := by
    simp only [ctxOf_frame] at *
    omega
  rw [postWrites.slot_apart
      ⟨_, around.sp.trans (around.kept.sp.trans spMid), around.kept.sp.trans spMid,
        around.kept.defined, fun w hw => by
        obtain ⟨n', hn', rfl⟩ := mem_spotWords hw
        have hne : n ≠ n' := fun e =>
          notDst
            (by
              rw [e]
              exact hn')
        have := fw.2.1 n n' hne
        rw [wordAt_addr _ fits]
        omega⟩,
    FrameKept.slot (c :=
      ⟨ac.fn, ac.frameAt, { ac.lin with pc := t.pastCode ac.fn }, ac.mid, ac.final, ac.linMem,
        (t.frameOf ac.fn).spillOffset n⟩)
      ⟨atCall, around.kept, below⟩,
    pw.writes.slot_apart
      ⟨_, pw.sp.trans agrees.sp, agrees.sp, agrees.defined, fun w hw => by
        have := pw.below w hw
        rw [wordAt_addr _ fits]
        simp only [Frame.spillOffset] at this ⊢
        omega⟩]

/-- Preconditions for establishing post-call or post-syscall agreement via `Around.agrees_after`.
This is proof-only evidence. -/
public structure AgreesAfterReq (t : SelTarget) (ac : t.AroundCtx)
    (lin' : Lin.State (Loc t.Reg) t.wordBits) : Prop where
  /-- the post-call event log matches `lin'.world` -/
  world : t.world ac.final = lin'.world
  /-- `lin'.mem` equals `ac.linMem` -/
  mem : lin'.mem = ac.linMem
  /-- memory regions are preserved -/
  regions : ac.linMem.regions = ac.lin.mem.regions
  /-- every location live before `lin'.pc` holds its new Lin word -/
  live :
    ∀ loc,
      ((t.kit.ctxOf ac.fn).live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
        t.spotValue ac.after ((t.kit.ctxOf ac.fn).spot loc) = some (lin'.vals loc)

/-- **Agreement after a call or a system call.** Lin's state after it, with the memory and the
events the call gives, agrees with the state after the run when every location live in it holds
its word there. -/
public theorem agrees_after {t : SelTarget} (laws : t.Laws) {ac : t.AroundCtx} (around : Around ac)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (req : AgreesAfterReq t ac lin') :
    t.Agrees (t.kit.ctxOf ac.fn) ac.frameAt lin' ac.after := by
  obtain ⟨regs, post, postIn⟩ := around.post
  have := (frame_words (t.frameOf ac.fn)).2.2.2
  have atCall :=
    agrees_at_call (c := ⟨ac.fn, ac.frameAt, ac.lin, ac.mach, ac.mid⟩) around.agrees around.pre
  have past :=
    Agrees.past (c :=
      ⟨ac.fn, ac.frameAt, { ac.lin with pc := t.pastCode ac.fn }, ac.mid, ac.final, ac.linMem,
        lin'.world⟩)
      ⟨atCall, around.kept, req.world, req.regions⟩
  refine
    past.of_writes (ps :=
      ⟨t.kit.ctxOf ac.fn, ac.frameAt,
        { ac.lin with
          pc := t.pastCode ac.fn, mem := ac.linMem, world := lin'.world },
        lin', ac.final, ac.after⟩)
      { writes :=
          ⟨⟨regs, _, post, fun r hr cal => .inl (around.dstsSaved r (postIn r hr cal) cal),
              fun w hw => by
              obtain ⟨n, hn, rfl⟩ := mem_spotWords hw
              have := ((locOk_spot laws (around.dstsOk _ hn)).2.2 n rfl).2
              dsimp only
              refine ⟨by omega, ?_⟩
              rw [ctxOf_frame]
              omega⟩,
            around.sp⟩
        memEq := req.mem
        worldEq := rfl
        live := req.live }

end Around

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

/-- What code writes it writes whatever the next address is set to after it. -/
public theorem Writes.withPc {t : SelTarget} (laws : t.Laws) {c : t.WritesCtx}
    (writes : t.Writes c.regs c.words c.state c.next) (addr : BitVec t.wordBits) :
    t.Writes c.regs c.words c.state (t.withPc c.next addr) :=
  ⟨⟨fun x h => by
      rw [laws.regs_withPc]
      exact writes.regs x h, fun x h => by
      rw [laws.regs_withPc]
      exact writes.defRegs x h, by
      rw [laws.world_withPc]
      exact writes.world, by
      rw [laws.exitStatus_withPc]
      exact writes.exitStatus⟩,
    fun x h => by
    rw [laws.mem_withPc]
    exact writes.bytes x h, by
    rw [laws.mem_withPc]
    exact writes.regions, fun x => by
    rw [laws.undef_withPc]
    exact writes.defined x⟩

/-- Parameters for re-indexing `PreWrites` at a different program counter. This is data. -/
public structure PreWritesCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- starting machine state -/
  mach : t.State
  /-- ending machine state -/
  mid : t.State

/-- Code that writes as `PreWrites` says does so whatever the next address is set to after it. -/
public theorem PreWrites.withPc {t : SelTarget} (laws : t.Laws) {c : t.PreWritesCtx}
    (pre : t.PreWrites c.fn c.frameAt c.mach c.mid) (addr : BitVec t.wordBits) :
    t.PreWrites c.fn c.frameAt c.mach (t.withPc c.mid addr) := by
  obtain ⟨regs, words, pw⟩ := pre
  refine
    ⟨regs, words, pw.writes.withPc laws (c := ⟨regs, words, c.mach, c.mid⟩) addr, ?_, pw.notCallee,
      pw.below⟩
  rw [laws.regs_withPc]
  exact pw.sp

/-- Parameters of a split call or trap pattern run by `around_done`. This is data. -/
public structure AroundDoneCtx (t : SelTarget) where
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
  /-- machine state after the prefix `pre` -/
  mid : t.State
  /-- straight instructions before the call or trap -/
  pre : List t.Instr
  /-- straight instructions after the call or trap -/
  post : List t.Instr
  /-- the call or trap instruction itself -/
  instr : t.Instr

/-- Normal return continuation of a call or trap step inside `around_done`. This is proof-only
evidence. -/
public structure AroundContinue (t : SelTarget) (c : t.AroundDoneCtx) (final : t.State) : Prop where
  /-- `final` begins at the first instruction after the call or trap -/
  pc :
    t.pc final =
      codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc + c.pre.length + 1)
        t.wordBits
  /-- `c.post` runs straight to a state agreeing with `c.lin'` -/
  post :
    ∃ after,
      t.Straight c.post final after ∧ t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin' after

/-- Outcome of the middle call or trap step inside `around_done`. This is proof-only evidence. -/
public structure AroundMiddleOut (t : SelTarget) (c : t.AroundDoneCtx) (steps : Nat)
    (final : t.State) : Prop where
  /-- step count is bounded by `1 + callCharge` -/
  stepsLe : ∀ callCost, c.image.CostsLe callCost → steps ≤ 1 + c.image.callCharge callCost c.lin.pc
  /-- machine runs from `c.mid` at the call/trap address to `final` -/
  ran :
    t.stepN c.image.env steps
        (t.withPc c.mid
          (codeAddr c.image.placement c.image.asm
            (t.patternStart c.image.fn c.lin.pc + c.pre.length) t.wordBits)) =
      some final
  /-- stack pointer stays inside `[c.frameAt.low, c.frameAt.top]` -/
  within :
    t.SpWithin c.image.env
      (t.withPc c.mid
        (codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc + c.pre.length)
          t.wordBits))
      steps c.frameAt.low c.frameAt.top
  /-- either the call/trap returns to `c.post` and reaches agreement, or the process exits early -/
  done :
    t.AroundContinue c final ∨
      t.ExitedEarly { results := [], mem := c.lin'.mem, world := c.lin'.world } final

/-- Evidence for executing the middle call or trap instruction and post-call code inside
`around_done`. This is proof-only evidence. -/
public structure AroundDoneReq (t : SelTarget) (c : t.AroundDoneCtx) : Prop where
  /-- the split pattern sits at `patternStart` and ends at the next pattern's start -/
  shape :
    PieceAt c.image.instrs (c.pre ++ c.instr :: c.post) (t.patternStart c.image.fn c.lin.pc) ∧
      t.patternStart c.image.fn c.lin'.pc =
        t.patternStart c.image.fn c.lin.pc + (c.pre ++ c.instr :: c.post).length
  /-- the pattern length is within `maxInstrLen` -/
  patLen : (c.pre ++ c.instr :: c.post).length ≤ t.kit.maxInstrLen c.image.fn
  /-- the prefix runs straight and satisfies `PreWrites` -/
  runPre : t.Straight c.pre c.mach c.mid ∧ t.PreWrites c.image.fn c.frameAt c.mach c.mid
  /-- the middle call or trap runs to `final`, after which either `c.post` finishes or the process
  exits early -/
  middle :
    c.image.instrs[t.patternStart c.image.fn c.lin.pc + c.pre.length]? = some c.instr →
      t.CodeIn c.image.env (t.mem c.mid) c.image.placement.code →
      t.PreWrites c.image.fn c.frameAt c.mach
        (t.withPc c.mid
          (codeAddr c.image.placement c.image.asm
            (t.patternStart c.image.fn c.lin.pc + c.pre.length) t.wordBits)) →
      ∃ steps final, t.AroundMiddleOut c steps final

/-- A pattern around a call or a trap answers Lin's step when the code before the call or trap runs
straight to `c.mid` as `PreWrites` says, and from the call or trap the machine runs to the code
after it, which runs straight to a state that agrees with `c.lin'`, or ends the process. -/
public theorem around_done {t : SelTarget} (laws : t.Laws) {c : t.AroundDoneCtx}
    (at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach) (req : t.AroundDoneReq c) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  have agrees := at_.at_.agrees
  have placedIn := at_.placed.placedIn at_.at_.codeIn
  have pieces := PieceAt.append req.shape.1
  obtain ⟨runPre, hpre⟩ := req.runPre
  let site : t.MachineSite :=
    ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm, c.frameAt.low, c.frameAt.top⟩
  obtain ⟨first, firstRun⟩ :=
    CodeStepsIn.machine laws (site := site)
      ⟨runPre.codeSteps ⟨pieces.1, agrees.spIn⟩, placedIn, agrees.running,
        agrees.spIn.of_sp runPre.sp⟩
  have hfirst := firstRun.ran
  have withinFirst := firstRun.within
  have firstLe := firstRun.stepsLe
  rw [show
      codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc) t.wordBits =
        t.pc c.mach
      from at_.at_.pc.symm,
    laws.withPc_pc] at hfirst withinFirst
  have midCodeIn : t.CodeIn c.image.env (t.mem c.mid) c.image.placement.code := by
    have hkept :=
      (placedIn.of_kept (site := ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm⟩)
          (MemKept.of_stepN laws first hfirst)).codeIn
    rwa [laws.mem_withPc] at hkept
  obtain ⟨steps, final, midOut⟩ :=
    req.middle (pieces.2 0 (Nat.zero_lt_succ _)) midCodeIn
      (hpre.withPc laws (c := ⟨c.image.fn, c.frameAt, c.mach, c.mid⟩) _)
  have ran : t.stepN c.image.env (first + steps) c.mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]
    exact midOut.ran
  have patLen := req.patLen
  simp only [List.length_append, List.length_cons] at patLen
  rcases midOut.done with cont | early
  · obtain ⟨after, runPost, agrees'⟩ := cont.post
    have cs :=
      runPost.codeSteps
        ⟨(PieceAt.append (first := [c.instr]) pieces.2).2, agrees'.spIn.of_sp runPost.sp.symm⟩
    refine
      Reached.done laws (c :=
        ⟨c.image, c.frameAt, c.lin', c.mach, final, after, first + steps,
          t.patternStart c.image.fn c.lin.pc + c.pre.length + 1, c.post.length, c.lin.pc⟩)
        ⟨at_.placed,
          ⟨ran, withinFirst.append ⟨_, hfirst, midOut.within⟩, cont.pc,
            (runPost.exitStatus laws).symm.trans agrees'.running,
            (placedIn.of_kept (site :=
                ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm⟩)
                (MemKept.of_stepN laws _ ran)).codeIn⟩,
          ?_, agrees', fun cost le => by
          have := midOut.stepsLe cost le
          dsimp only
          omega⟩
    rw [req.shape.2]
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc,
      Nat.add_comm c.post.length 1] using cs
  · exact
      ⟨_, _, ran, withinFirst.append ⟨_, hfirst, midOut.within⟩, .inr early, fun cost le => by
        have := midOut.stepsLe cost le
        omega⟩

/-! ## The moves of a call -/

/-- Fields of a Lin `call` instruction. This is data. -/
private structure CallInstrData (L : Type) where
  /-- called symbol name -/
  sym : String
  /-- argument operands -/
  args : List (Lin.Operand L)
  /-- destination locations -/
  dsts : List L
  /-- whether the call uses the C calling convention flag -/
  cCall : Bool

/-- Parameters of a Lin `call` step. This is data. -/
private structure LinCallCtx (L : Type) (wordBits : Nat) where
  /-- Lin execution setting -/
  setting : Lin.Setting L wordBits
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the call -/
  lin : Lin.State L wordBits
  /-- Lin state after the call -/
  lin' : Lin.State L wordBits
  /-- fields of the `call` instruction -/
  call : CallInstrData L

/-- Evidence describing a Lin `call` step. This is proof-only evidence. -/
private structure LinCallStep {L : Type} [DecidableEq L] {wordBits : Nat}
    (setting : Lin.Setting L wordBits) (lin lin' : Lin.State L wordBits) (sym : String)
    (args : List (Lin.Operand L)) (dsts : List L) (outcome : CallOutcome wordBits)
    (vals : L → Word wordBits) : Prop where
  /-- the call environment returns `outcome` -/
  call : setting.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome
  /-- setting destinations to `outcome.results` over clobbered state gives `vals` -/
  setVals :
    Lin.setVals
        (fun l => if setting.clobbered l then setting.junk (lin.calls + 1) l else lin.vals l) dsts
        outcome.results =
      some vals
  /-- `lin'` advances PC, values, memory, events, and call counter -/
  linEq :
    lin' =
      { lin with
        pc := lin.pc + 1, vals, mem := outcome.mem, world := outcome.world, calls := lin.calls + 1 }

/-- Lin's step at a call: the destinations take the outcome's result words over the kept or junk
words, and the memory and the events are the outcome's. -/
private theorem lin_step_call {L : Type} [DecidableEq L] {wordBits : Nat}
    {c : LinCallCtx L wordBits}
    (hget : c.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall))
    (h : Lin.step c.setting c.code c.lin = some (.running c.lin')) :
    ∃ outcome vals,
      LinCallStep c.setting c.lin c.lin' c.call.sym c.call.args c.call.dsts outcome vals := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  obtain ⟨vals, hvals, hlin⟩ := by
    simpa only [Option.map_eq_some_iff, Lin.Config.running.injEq] using h
  exact ⟨_, vals, by assumption, hvals, hlin.symm⟩

/-- Liveness that passes the check at a call has no location of `clobbered` live after it but
its destinations. -/
private theorem faultAt_call {info : LiveInfo} {clobbered : List Nat} {pc : Nat}
    {d : CallInstrData Nat}
    (h : info.faultAt clobbered pc (.call d.sym d.args d.dsts d.cCall) = none) :
    (info.liveAfter pc (.call d.sym d.args d.dsts d.cCall)).any
        (fun l => clobbered.contains l && !d.dsts.contains l) =
      false := by
  simp only [LiveInfo.faultAt] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i res
  exact Bool.eq_false_iff.mpr res

/-- Preconditions for `live_after_call`. This is proof-only evidence. -/
private structure LiveAfterCallReq (t : SelTarget) (ps : t.PcSite) (d : CallInstrData (Loc t.Reg))
    (loc : Loc t.Reg) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk ps.fn ps.instrs
  /-- the instruction at `ps.pc` is the call -/
  hget : ps.fn.code[ps.pc]? = some (.call d.sym d.args d.dsts d.cCall)
  /-- `loc` is live before `ps.pc + 1` -/
  live : ((t.kit.ctxOf ps.fn).live.liveBefore (ps.pc + 1)).contains (t.kit.locIndex loc) = true

/-- **What is live after a call.** A location live after a call is one of its destinations, or it
was live before the call and is not a caller-saved register, which the liveness check refuses. -/
private theorem live_after_call {t : SelTarget} (laws : t.Laws) {ps : t.PcSite}
    {d : CallInstrData (Loc t.Reg)} {loc : Loc t.Reg} (req : LiveAfterCallReq t ps d loc) :
    loc ∈ d.dsts ∨
      (((t.kit.ctxOf ps.fn).live.liveBefore ps.pc).contains (t.kit.locIndex loc) = true ∧
        ∀ r, loc = .reg r → r ∉ t.kit.conv.callerSaved) := by
  rcases
    (liveAt laws req.ok req.hget).after (ps.pc + 1)
      (by simp only [instrIndex, successors, List.mem_singleton]) loc req.live with
    h | h
  · exact .inl h
  refine Classical.or_iff_not_imp_left.mpr fun hd => ⟨h, fun r hr hcaller => hd ?_⟩
  subst hr
  have nk :=
    faultAt_call (d :=
      ⟨d.sym, d.args.map (operandIndex t.kit.locIndex), d.dsts.map t.kit.locIndex, d.cCall⟩)
      (faultAt_of_check req.ok.live (pc := ps.pc) (instr :=
        instrIndex t.kit.locIndex (.call d.sym d.args d.dsts d.cCall))
        (by simp only [ctxOf_live_code, List.getElem?_map, req.hget, Option.map_some]))
  simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false] at nk
  exact
    (contains_map_locIndex laws).mp
      (nk _
        (List.mem_flatMap.mpr
          ⟨ps.pc + 1, by simp only [successors, List.mem_singleton],
            List.contains_iff_mem.mp req.live⟩)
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

/-- Distinct word-aligned offsets are disjoint by at least `t.wordBytes`. -/
private theorem wordBytes_apart {t : SelTarget} (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    {a b : Nat} (ha : a % t.wordBytes = 0) (hb : b % t.wordBytes = 0) (ne : a ≠ b) :
    a + t.wordBytes ≤ b ∨ b + t.wordBytes ≤ a := by
  rcases hbits with h | h <;> simp only [wordBytes, h] at * <;> omega

/-! ## The arguments -/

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

/-- Data and proof-only evidence for showing one frame-word store preserves a remaining source
value. This holds both data and proof-only evidence. -/
private structure StoreKeep (t : SelTarget) (α : Type) where
  /-- store specification -/
  sp : t.StoresSpec α
  /-- element currently being stored -/
  x : α
  /-- remaining element whose source is preserved -/
  y : α
  /-- tail of elements to store -/
  xs : List α
  /-- machine state before the store -/
  state : t.State
  /-- machine state after the store -/
  mid : t.State
  /-- scratch registers written by the store -/
  written : List t.Reg
  /-- `state` is in the body of the frame -/
  body : t.InBody sp.base sp.size state
  /-- destination offset of `x` is word-aligned -/
  h8 : sp.offset x % t.wordBytes = 0
  /-- destination slot of `x` fits in the frame -/
  fits : sp.offset x + t.wordBytes ≤ sp.size
  /-- the store preserves the stack pointer -/
  hsp : t.regs mid t.sp = t.regs state t.sp
  /-- the store writes only `written` and the target slot -/
  writes : t.Writes written [sp.base.toNat + sp.offset x] state mid
  /-- every written register is a scratch register -/
  scratch : ∀ r ∈ written, r ∈ t.kit.conv.scratch
  /-- `y` satisfies `StoreItemOk` in `state` -/
  yOk : StoreItemOk sp (x :: xs) state y

/-- A single frame-word store preserves the source value of every remaining source in `stores_run`. -/
private theorem store_step_keeps {t : SelTarget} (laws : t.Laws) {α : Type} (k : StoreKeep t α) :
    t.srcValue k.mid (k.sp.src k.y) = t.srcValue k.state (k.sp.src k.y) := by
  have := k.body.noWrap
  have fits := k.fits
  cases e : k.sp.src k.y with
  | imm _ => rfl
  | loc s =>
    cases s with
    | reg r => exact k.writes.regs r fun hw => k.yOk.notScratch r e (k.scratch r hw)
    | slot o =>
      obtain ⟨h8', _, ne⟩ := k.yOk.slotDisjoint o e
      exact
        k.writes.slot_apart
          ⟨_, k.hsp.trans k.body.sp, k.body.sp, k.body.defined, fun w hw => by
            simp only [List.mem_singleton] at hw
            subst hw
            rw [wordAt_addr _ (by omega)]
            rcases wordBytes_apart laws.wordBits_eq h8' k.h8 (ne k.x List.mem_cons_self).symm with
                h | h <;>
              omega⟩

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

/-- Inputs for executing a single frame-slot store inside `stores_run`. This holds both data and
proof-only evidence. -/
private structure MoveSlotIn (t : SelTarget) (α : Type) where
  /-- store specification for the list of items -/
  sp : t.StoresSpec α
  /-- full list of items being stored -/
  xs : List α
  /-- machine state before the store -/
  state : t.State
  /-- item being stored in this step -/
  x : α
  /-- `state` is in the body of the frame -/
  body : t.InBody sp.base sp.size state
  /-- `x` satisfies the per-item store preconditions -/
  hx : StoreItemOk sp xs state x

/-- One frame-slot store from `patterns.moveTo_runs` unpacks into a `MoveSlotOut` bundle. -/
private theorem moveTo_slot_step {t : SelTarget} {α : Type} (tp : t.TargetProof)
    (m : MoveSlotIn t α) :
    ∃ mid, MoveSlotOut m.sp.base (m.sp.offset m.x) (m.sp.src m.x) m.state mid := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp m.hx.held
  match
    tp.patterns.moveTo_runs m.sp.base m.sp.size m.state (.slot (m.sp.offset m.x)) (m.sp.src m.x) v
      m.body m.hx.fits (fun r e hs => absurd hs (m.hx.notScratch r e)) hv with
  |
  ⟨mid, run, held, written, writes,
      which⟩ =>
    refine ⟨mid, run, held.trans hv.symm, written, writes, fun r h => ?_⟩
    rcases which r h with h | ⟨e, _⟩ | h
    · cases h
    · rw [e]
      exact tp.laws.moveScratch_scratch
    · exact h.1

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
    obtain ⟨mid, ms⟩ := moveTo_slot_step tp ⟨sp, x :: rest, req.state, x, req.body, hx⟩
    obtain ⟨written, writes, scratch⟩ := ms.writes
    have := req.body.noWrap
    have fits := hx.fits
    have same : ∀ y ∈ rest, t.srcValue mid (sp.src y) = t.srcValue req.state (sp.src y) :=
      fun y hy =>
      store_step_keeps tp.laws
        ⟨sp, x, y, rest, req.state, mid, written, req.body, hx.aligned, hx.fits, ms.run.sp, writes,
          scratch, req.each y (List.mem_cons_of_mem _ hy)⟩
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

/-- The outgoing words of a call fit in the frame's outgoing area. -/
private theorem outArgWords_le {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {d : CallInstrData (Loc t.Reg)}
    (hget : fn.code[pc]? = some (.call d.sym d.args d.dsts d.cCall)) :
    d.args.length - t.kit.conv.args.length ≤ (t.frameOf fn).outArgWords ∧
      t.wordBytes * (t.frameOf fn).outArgWords ≤ (t.frameOf fn).dataOffset := by
  refine ⟨?_, ?_⟩
  · rw [← laws.frameConv_argRegCount]
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)
  · have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
    simp only [Frame.dataOffset, roundUp16, hwb]
    omega

/-- Parameters for placing a call's stack and register arguments. This is data. -/
private structure CallArgsCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected instructions for `fn` -/
  instrs : List t.Instr
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call pattern -/
  mach : t.State
  /-- fields of the `call` instruction -/
  call : CallInstrData (Loc t.Reg)
  /-- instructions emitted for register argument moves -/
  argCode : List t.Instr
  /-- argument registers for the callee's signature -/
  argRegs : List t.Reg

/-- Preconditions for placing a call's stack and register arguments. This is proof-only
evidence. -/
private structure CallArgsReq (t : SelTarget) (c : CallArgsCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.fn c.instrs
  /-- machine state agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf c.fn) c.frameAt c.lin c.mach
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.fn.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall)
  /-- argument registers are distinct -/
  nodup : c.argRegs.Nodup
  /-- every argument register is allocatable and caller-saved -/
  argOk : ∀ r ∈ c.argRegs, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.conv.callerSaved
  /-- there are at least as many argument registers as standard calls use -/
  long : t.kit.conv.args.length ≤ c.argRegs.length
  /-- `parallelMove` emitted `c.argCode` -/
  hcode :
    t.kit.parallelMove t.kit.temp (regMoves c.argRegs (c.call.args.map (t.kit.ctxOf c.fn).src)) =
      .ok c.argCode

/-- Outcome of placing a call's stack and register arguments. This is proof-only evidence. -/
private structure CallArgsOut (t : SelTarget) (c : CallArgsCtx t) (mid : t.State) : Prop where
  /-- the stack stores and register moves run straight to `mid` -/
  straight :
    t.Straight (t.kit.stackArgCode c.argRegs (c.call.args.map (t.kit.ctxOf c.fn).src) ++ c.argCode)
      c.mach mid
  /-- argument words sit in `c.argRegs` and on the stack from `c.frameAt.sp` up -/
  argsAt :
    (∀ i (h : i < c.argRegs.length) (h' : i < (Lin.Operand.evalList c.lin.vals c.call.args).length),
        t.regs mid c.argRegs[i] = some (Lin.Operand.evalList c.lin.vals c.call.args)[i]) ∧
      ∀ i (h : i < (Lin.Operand.evalList c.lin.vals c.call.args).length),
        c.argRegs.length ≤ i →
          t.wordAt mid c.frameAt.sp (t.wordBytes * (i - c.argRegs.length)) =
            some (Lin.Operand.evalList c.lin.vals c.call.args)[i]
  /-- only non-callee-saved registers and outgoing frame slots were written -/
  pre : t.PreWrites c.fn c.frameAt c.mach mid

/-- Each outgoing stack argument satisfies `StoreItemOk` for storing into the outgoing area. -/
private theorem call_stack_arg_item {t : SelTarget} (laws : t.Laws) {c : CallArgsCtx t}
    (req : CallArgsReq t c) {x : Src (Spot t.Reg) × Nat}
    (hx : x ∈ ((c.call.args.map (t.kit.ctxOf c.fn).src).drop c.argRegs.length).zipIdx) :
    StoreItemOk ⟨c.frameAt.sp, (t.frameOf c.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩
      (((c.call.args.map (t.kit.ctxOf c.fn).src).drop c.argRegs.length).zipIdx) c.mach x := by
  let ctx := t.kit.ctxOf c.fn
  let srcs := c.call.args.map ctx.src
  let stack := (srcs.drop c.argRegs.length).zipIdx
  have reads := (liveAt laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) req.ok req.hget).reads
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws req.hget
  have dl := (frame_words (t.frameOf c.fn)).2.2.2
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  have hlong := req.long
  have bound :
    ∀ n,
      n < c.call.args.length - c.argRegs.length →
        t.wordBytes * n + t.wordBytes ≤ t.wordBytes * (t.frameOf c.fn).outArgWords :=
    fun n hn => by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left t.wordBytes (by omega)
  have inStack : ∀ y ∈ stack, y.1 ∈ srcs ∧ y.2 < c.call.args.length - c.argRegs.length :=
    fun y hy =>
    ⟨List.mem_of_mem_drop (List.fst_mem_of_mem_zipIdx hy), by
      have h := List.snd_lt_of_mem_zipIdx hy
      simp only [List.length_drop, srcs, List.length_map] at h
      exact h⟩
  obtain ⟨hsrc, lt⟩ := inStack x hx
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hsrc
  have fits : t.wordBytes * x.2 + t.wordBytes ≤ (t.frameOf c.fn).stackBytes :=
    Nat.le_trans (bound x.2 lt) (Nat.le_trans outBelow dl)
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
    have used : l ∈ usesOf (.call c.call.sym c.call.args c.call.dsts c.call.cCall) :=
      List.mem_flatMap.mpr ⟨.loc l, ha, List.mem_singleton_self _⟩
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
              (Nat.le_trans (bound y.2 (inStack y hy).2) (Nat.le_add_right _ _)))
            hlo)⟩

/-- The outgoing stack arguments of a call are stored into the bottom of the frame. -/
private theorem call_stack_args_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallArgsCtx t} (req : CallArgsReq t c) :
    let srcs := c.call.args.map (t.kit.ctxOf c.fn).src
    let stack := (srcs.drop c.argRegs.length).zipIdx
    ∃ mid1, t.StoresOut c.frameAt.sp (t.wordBytes * ·.2) Prod.fst stack c.mach mid1 := by
  intro srcs stack
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  refine
    stores_run ⟨laws, patterns⟩ (sp :=
      ⟨c.frameAt.sp, (t.frameOf c.fn).stackBytes, (t.wordBytes * ·.2), Prod.fst⟩)
      { state := c.mach
        body := req.agrees.inBody
        each := fun _ hx => call_stack_arg_item laws req hx
        nodup := by
          rw [show stack.map (t.wordBytes * ·.2) = (stack.map Prod.snd).map (t.wordBytes * ·) from
              List.map_map.symm,
            List.zipIdx_map_snd]
          exact
            List.Pairwise.map _ (fun _ _ h e => h (Nat.eq_of_mul_eq_mul_left hwbPos e))
              (List.nodup_range' 1) }

/-- Data and proof-only evidence for showing outgoing stack-argument stores preserve a call
argument's source value. This holds both data and proof-only evidence. -/
private structure CallArgsKept (t : SelTarget) where
  /-- call-argument placement context -/
  argsCtx : CallArgsCtx t
  /-- machine state after storing outgoing stack arguments -/
  mid1 : t.State
  /-- scratch registers written by stack stores -/
  regs1 : List t.Reg
  /-- argument operand whose source value is preserved -/
  arg : Lin.Operand (Loc t.Reg)
  /-- call-argument placement preconditions hold -/
  req : CallArgsReq t argsCtx
  /-- stack pointer at `mid1` equals `argsCtx.frameAt.sp` -/
  sp1 : t.regs mid1 t.sp = argsCtx.frameAt.sp
  /-- stack stores wrote only `regs1` and outgoing stack slots -/
  writes1 :
    t.Writes regs1
      (((argsCtx.call.args.map (t.kit.ctxOf argsCtx.fn).src).drop argsCtx.argRegs.length).zipIdx.map
        fun x => argsCtx.frameAt.sp.toNat + t.wordBytes * x.2)
      argsCtx.mach mid1
  /-- every register written by stack stores is scratch -/
  scratch1 : ∀ r ∈ regs1, r ∈ t.kit.conv.scratch
  /-- `arg` is one of the call's arguments -/
  ha : arg ∈ argsCtx.call.args

/-- Storing the outgoing stack arguments preserves every call argument's source value. -/
private theorem call_args_kept {t : SelTarget} (laws : t.Laws) (k : CallArgsKept t) :
    t.srcValue k.mid1 ((t.kit.ctxOf k.argsCtx.fn).src k.arg) =
      some (k.arg.eval k.argsCtx.lin.vals) := by
  let c := k.argsCtx
  let ctx := t.kit.ctxOf c.fn
  have reads := (liveAt laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) k.req.ok k.req.hget).reads
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws k.req.hget
  have htop : c.frameAt.sp.toNat + (t.frameOf c.fn).stackBytes = c.frameAt.top :=
    k.req.agrees.frameTop
  have hnw := k.req.agrees.noWrap
  have hlong := k.req.long
  have bound :
    ∀ n,
      n < c.call.args.length - c.argRegs.length →
        t.wordBytes * n + t.wordBytes ≤ t.wordBytes * (t.frameOf c.fn).outArgWords :=
    fun n hn => by
    rw [← Nat.mul_add_one]
    dsimp only [c] at hn ⊢
    exact Nat.mul_le_mul_left t.wordBytes (by omega)
  cases harg : k.arg with
  | imm _ => rfl
  | loc
    l =>
    have ha : Lin.Operand.loc l ∈ c.call.args := by
      rw [← harg]
      exact k.ha
    have hl : l ∈ usesOf (.call c.call.sym c.call.args c.call.dsts c.call.cCall) :=
      List.mem_flatMap.mpr ⟨.loc l, ha, List.mem_singleton_self _⟩
    have hspot := spot_of_locOk laws (live_locOk laws k.req.ok (reads l hl))
    simp only [SelCtx.src, srcValue, Lin.Operand.eval]
    rw [← k.req.agrees.live l (reads l hl)]
    simp only [spotValue]
    rcases e : ctx.spot l with r | o
    · exact k.writes1.regs r fun h => hspot.1 r e (k.scratch1 r h)
    · obtain ⟨_, hlo, hhi⟩ := hspot.2 o e
      have dl := (frame_words (t.frameOf c.fn)).2.2.2
      exact
        k.writes1.slot_apart
          ⟨_, k.sp1, k.req.agrees.sp, k.req.agrees.defined, fun w hw => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            have hyLt := List.snd_lt_of_mem_zipIdx hy
            simp only [List.length_drop, List.length_map] at hyLt
            have := bound y.2 hyLt
            dsimp only [c] at *
            rw [wordAt_addr _ (by omega)]
            omega⟩

/-- Data and proof-only evidence for reading an outgoing stack argument after register-argument
moves. This holds both data and proof-only evidence. -/
private structure CallStackWord (t : SelTarget) where
  /-- call-argument placement context -/
  argsCtx : CallArgsCtx t
  /-- machine state after storing outgoing stack arguments -/
  mid1 : t.State
  /-- machine state after moving register arguments -/
  mid : t.State
  /-- scratch registers written by stack stores -/
  regs1 : List t.Reg
  /-- registers written by register moves -/
  regs2 : List t.Reg
  /-- index of the stack argument -/
  i : Nat
  /-- call-argument placement preconditions hold -/
  req : CallArgsReq t argsCtx
  /-- outgoing stack stores completed to `mid1` -/
  stOut :
    t.StoresOut argsCtx.frameAt.sp (t.wordBytes * ·.2) Prod.fst
      (((argsCtx.call.args.map (t.kit.ctxOf argsCtx.fn).src).drop argsCtx.argRegs.length).zipIdx)
      argsCtx.mach mid1
  /-- stack stores wrote `regs1` and the outgoing stack slots -/
  writes1 :
    t.Writes regs1
      (((argsCtx.call.args.map (t.kit.ctxOf argsCtx.fn).src).drop argsCtx.argRegs.length).zipIdx.map
        fun x => argsCtx.frameAt.sp.toNat + t.wordBytes * x.2)
      argsCtx.mach mid1
  /-- register moves wrote `regs2` and no memory -/
  writes2 : t.Writes regs2 [] mid1 mid
  /-- stack pointer at `mid` equals `argsCtx.frameAt.sp` -/
  spMid : t.regs mid t.sp = argsCtx.frameAt.sp
  /-- `i` is a valid argument index -/
  hi : i < (Lin.Operand.evalList argsCtx.lin.vals argsCtx.call.args).length
  /-- `i` is at or above the register-argument count -/
  above : argsCtx.argRegs.length ≤ i

/-- Each outgoing stack argument keeps its stored word after register-argument moves. -/
private theorem call_args_stack_word {t : SelTarget} (laws : t.Laws) (k : CallStackWord t) :
    t.wordAt k.mid k.argsCtx.frameAt.sp (t.wordBytes * (k.i - k.argsCtx.argRegs.length)) =
      some ((Lin.Operand.evalList k.argsCtx.lin.vals k.argsCtx.call.args)[k.i]'(k.hi)) := by
  let c := k.argsCtx
  let ctx := t.kit.ctxOf c.fn
  let srcs := c.call.args.map ctx.src
  have evLen : (Lin.Operand.evalList c.lin.vals c.call.args).length = c.call.args.length :=
    List.length_map _
  have reads := (liveAt laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) k.req.ok k.req.hget).reads
  have sp1 := k.stOut.straight.sp.trans k.req.agrees.sp
  have hi : k.i < c.call.args.length := by
    rw [← evLen]
    exact k.hi
  have hv :=
    k.stOut.stored _
      ((List.mk_mem_zipIdx_iff_getElem? (l := srcs.drop c.argRegs.length) (x :=
            ctx.src c.call.args[k.i]) (i := k.i - c.argRegs.length)).mpr
        (by
          simp only [c, srcs, List.getElem?_drop, List.getElem?_map, Nat.add_sub_of_le k.above,
            List.getElem?_eq_getElem hi, Option.map_some]))
  have hval :
    t.srcValue c.mach (ctx.src c.call.args[k.i]) = some (c.call.args[k.i].eval c.lin.vals) := by
    cases ha : c.call.args[k.i] with
    | imm _ => rfl
    | loc
      l =>
      have hl : l ∈ usesOf (.call c.call.sym c.call.args c.call.dsts c.call.cCall) :=
        List.mem_flatMap.mpr
          ⟨c.call.args[k.i], List.getElem_mem hi, by
            rw [ha]
            exact List.mem_singleton_self _⟩
      exact k.req.agrees.live l (reads l hl)
  rw [hval] at hv
  have kept :=
    k.writes2.slot_apart (offset := t.wordBytes * (k.i - c.argRegs.length))
      ⟨_, k.spMid, sp1, k.writes1.defined k.req.agrees.defined, fun _ =>
        False.elim ∘ List.not_mem_nil⟩
  simp only [spotValue, k.spMid, sp1, Option.bind_some, Lin.Operand.evalList,
    List.getElem_map] at kept hv ⊢
  exact kept.trans hv

/-- The arguments of a call are placed where the convention puts them, by stores of the stack
arguments, which read Lin's locations above the outgoing words, and the parallel move of the
register arguments to the registers `c.argRegs`, which writes no word. -/
private theorem call_args_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallArgsCtx t} (req : CallArgsReq t c) : ∃ mid, CallArgsOut t c mid := by
  let ctx := t.kit.ctxOf c.fn
  have reads := (liveAt laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) req.ok req.hget).reads
  obtain ⟨outLe, -⟩ := outArgWords_le laws req.hget
  have evLen : (Lin.Operand.evalList c.lin.vals c.call.args).length = c.call.args.length :=
    List.length_map _
  have body : t.InBody c.frameAt.sp (t.frameOf c.fn).stackBytes c.mach := req.agrees.inBody
  have hwb : t.kit.frameConv.wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have hlong := req.long
  obtain ⟨mid1, stOut⟩ := call_stack_args_run laws patterns req
  obtain ⟨regs1, writes1, scratch1⟩ := stOut.writes
  have sp1 := stOut.straight.sp.trans req.agrees.sp
  let rc : t.RegMovesCtx :=
    ⟨ctx, c.frameAt.sp, mid1, c.argRegs, c.call.args, Lin.Operand.evalList c.lin.vals c.call.args,
      c.argCode⟩
  have regReq : t.RegMovesReq rc :=
    { alloc := fun r hr => (laws.allocatable_ok r hr).2
      hwb := laws.frameConv_wordBytes
      body := body.of_writes ⟨_, _, writes1, stOut.straight.sp⟩
      nodup := req.nodup
      dstAlloc := fun r hr => (req.argOk r hr).1
      argsOk := fun arg ha =>
        operandOk_of_live laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) (op := arg) req.ok fun l e =>
          reads l
            (List.mem_flatMap.mpr
              ⟨arg, ha, by
                rw [e]
                exact List.mem_singleton_self _⟩)
      len := evLen.symm
      held := fun i hi _ => by
        simp only [rc, Lin.Operand.evalList, List.getElem_map]
        exact
          call_args_kept laws
            ⟨c, mid1, regs1, c.call.args[i], req, sp1, writes1, scratch1, List.getElem_mem hi⟩
      hcode := req.hcode }
  obtain ⟨mid, regOut⟩ := regMoves_run (laws.moveLaws patterns) regReq
  obtain ⟨regs2, writes2, which2⟩ := regOut.writes
  have spMid := regOut.straight.sp.trans sp1
  refine
    ⟨mid, by simpa [SelKit.stackArgCode, hwb] using stOut.straight.append regOut.straight,
      ⟨regOut.regsHeld, fun i h above =>
        call_args_stack_word laws
          ⟨c, mid1, mid, regs1, regs2, i, req, stOut, writes1, writes2, spMid, h, above⟩⟩,
      regs1 ++ regs2, _, writes1.trans writes2, regOut.straight.sp.trans stOut.straight.sp,
      fun r hr =>
      not_callee laws
        ((List.mem_append.mp hr).elim (fun h => .inr (scratch1 r h)) fun h =>
          (which2 r h).imp_left fun h => (req.argOk r h).2),
      fun w hw => by
      rw [List.append_nil] at hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      have hyLt := List.snd_lt_of_mem_zipIdx hy
      simp only [List.length_drop, List.length_map] at hyLt
      have hbound :
        t.wordBytes * y.2 + t.wordBytes ≤ t.wordBytes * (t.frameOf c.fn).outArgWords := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left t.wordBytes (by omega)
      simp only [Frame.spillOffset, show (t.frameOf c.fn).wordBytes = t.wordBytes from hwb]
      omega⟩

/-- Parameters for re-indexing `ArgsAt` at a different program counter. This is data. -/
public structure ArgsSite (t : SelTarget) where
  /-- whether the callee uses a hidden result pointer -/
  hiddenResult : Bool
  /-- machine state -/
  state : t.State
  /-- stack pointer at the call boundary -/
  top : BitVec t.wordBits
  /-- argument words -/
  words : List (BitVec t.wordBits)

/-- The argument words of a call stay in place whatever the next address is set to. -/
public theorem ArgsAt.withPc {t : SelTarget} (laws : t.Laws) {a : t.ArgsSite}
    (args : t.ArgsAt a.hiddenResult a.state a.top a.words) (addr : BitVec t.wordBits) :
    t.ArgsAt a.hiddenResult (t.withPc a.state addr) a.top a.words :=
  ⟨fun i h h' => by
    rw [laws.regs_withPc]
    exact args.regArgs i h h', fun i h above => by
    have := args.stackArgs i h above
    simp only [wordAt, load8, anyUndef, laws.mem_withPc, laws.undef_withPc] at this ⊢
    exact this⟩

/-! ## The call and the callee -/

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

/-- Data and proof-only evidence for re-basing `ExitOk` to another entry state and wider stack
budget. This holds both data and proof-only evidence. -/
private structure Reenter (t : SelTarget) where
  /-- original entry state -/
  entry : t.State
  /-- target entry state -/
  entry' : t.State
  /-- final returned machine state -/
  final : t.State
  /-- stack pointer at entry -/
  sp : BitVec t.wordBits
  /-- return address -/
  retAddr : BitVec t.wordBits
  /-- original stack budget -/
  need : Nat
  /-- wider stack budget -/
  need' : Nat
  /-- caller-hidden byte predicate -/
  hidden : Nat → Bool
  /-- expected call outcome -/
  outcome : CallOutcome t.wordBits
  /-- `final` satisfies `ExitOk` relative to `entry` and `need` -/
  exit : t.ExitOk entry sp retAddr need hidden outcome final
  /-- `need'` is at least `need` -/
  wider : need ≤ need'
  /-- kept registers agree between `entry` and `entry'` -/
  kept : ∀ r ∈ t.keptRegs, t.regs entry r = t.regs entry' r
  /-- memory regions agree between `entry` and `entry'` -/
  regions : (t.mem entry).regions = (t.mem entry').regions
  /-- bytes outside the wider stack agree between `entry` and `entry'` -/
  bytes :
    ∀ a,
      inRange (sp.toNat + t.retBytes - need') need' a = false →
        (t.mem entry).bytes a = (t.mem entry').bytes a

/-- A return as `ExitOk` says from one entry is one from another entry with the same kept
registers and regions and the same bytes outside a wider stack. -/
private theorem ExitOk.reenter {t : SelTarget} (r : Reenter t) :
    t.ExitOk r.entry' r.sp r.retAddr r.need' r.hidden r.outcome r.final :=
  { r.exit with
    kept := fun reg hr => (r.exit.kept reg hr).trans (r.kept reg hr)
    mem := fun a out => by
      have hwider := r.wider
      rw [r.exit.mem a
          (by
            rw [inRange_false_iff] at out ⊢
            omega),
        r.bytes a out]
    regions := r.exit.regions.trans r.regions }

/-- Data and proof-only evidence for deriving `FrameKept` from `ExitOk`. This holds both data and
proof-only evidence. -/
private structure FrameKeptIn (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call -/
  state : t.State
  /-- machine state after the call -/
  final : t.State
  /-- return address -/
  retAddr : BitVec t.wordBits
  /-- callee stack budget -/
  need : Nat
  /-- call outcome -/
  outcome : CallOutcome t.wordBits
  /-- `state` agrees with `lin` -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state
  /-- `final` satisfies `ExitOk` for the callee -/
  exit :
    t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) retAddr need
      (frameAt.hidden (t.frameOf fn)) outcome final
  /-- callee stack holds at least the return address -/
  room : t.retBytes ≤ need
  /-- callee stack fits between `frameAt.low` and `frameAt.sp` -/
  below : frameAt.low + need ≤ frameAt.sp.toNat

/-- A return as `ExitOk` says, from a call whose stack holds a return address and lies below the
frame, which is hidden from Lin, keeps the frame, with Lin's memory the outcome's. -/
private theorem ExitOk.frameKept {t : SelTarget} (f : FrameKeptIn t) :
    t.FrameKept f.frameAt (t.frameOf f.fn) f.state f.final f.outcome.mem := by
  have agrees := f.agrees
  have exit := f.exit
  have room := f.room
  have below := f.below
  have top :
    (f.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = f.frameAt.sp.toNat :=
    sub_ofNat_toNat_add f.frameAt.sp (by omega)
  have frameTop : f.frameAt.sp.toNat + (t.frameOf f.fn).stackBytes = f.frameAt.top :=
    agrees.frameTop
  refine
    ⟨by rw [exit.spKept, BitVec.sub_add_cancel, agrees.sp], fun r h =>
      exit.kept r (List.mem_cons_of_mem _ h), fun r hr h => by
      rw [exit.kept r hr]
      exact h,
      ⟨fun a h => by
        have hmem :
          inRange ((f.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes - f.need)
              f.need a =
            false := by
          rw [top, inRange_false_iff]
          exact
            (Nat.lt_or_ge a _).imp_right fun _ =>
              Nat.le_of_not_lt fun _ => by
                cases (FrameAt.below_hidden ⟨frameTop, by omega, by omega⟩).symm.trans h
        rw [exit.mem a hmem, h]
        rfl, exit.readable, exit.writable⟩,
      fun a h out => by
      rw [exit.mem a
          (by
            rw [inRange_false_iff]
            omega),
        h]
      rfl, exit.regions, exit.defined, exit.running⟩

/-- A call instruction of a placed selected function, reached with the argument words `words` in
place for the callee's signature in a state `state` that agrees with Lin past the code. This is
proof-only evidence. -/
public structure CallAt (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (index : Nat) (sym : String)
    (words : List (BitVec t.wordBits)) (state : t.State) : Prop where
  /-- the instruction is a call of the symbol -/
  instr : image.instrs[index]? = some (t.kit.call sym)
  /-- the state is at the instruction -/
  pc : t.pc state = codeAddr image.placement image.asm index t.wordBits
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem state) image.placement.code
  /-- the state agrees with Lin past the code -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt { lin with pc := t.pastCode image.fn } state
  /-- the argument words are where a call at the callee's signature puts them -/
  args : t.ArgsAt (image.fn.hiddenCalls.contains sym) state frameAt.sp words

/-- Symbol lookup, stack room, and hidden caller stack range for a call instruction. This is
proof-only evidence. -/
private structure CallSymRoom (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (sym : String) (state : t.State) (addr : Nat) : Prop where
  /-- the placement assigns `sym` to `addr` -/
  haddr : image.placement.symbolAddr sym = some addr
  /-- the callee's stack allows at least the return address -/
  room : t.retBytes ≤ image.placement.symbolStack sym
  /-- the callee's stack fits between `frameAt.low` and `frameAt.sp` -/
  below : frameAt.low + image.placement.symbolStack sym ≤ frameAt.sp.toNat
  /-- the return-address bytes below `frameAt.sp` are writable -/
  callerWritable : (t.mem state).writable (frameAt.sp.toNat - t.retBytes) t.retBytes = true
  /-- every byte in the callee's stack below `frameAt.sp` is hidden from Lin -/
  stackIn :
    ∀ low ≤ image.placement.symbolStack sym,
      ∀ a,
        inRange (frameAt.sp.toNat - low) low a = true → frameAt.hidden (t.frameOf image.fn) a = true

/-- Parameters for executing a single call instruction from a prepared `CallAt` state. This is
data. -/
public structure CallRunCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the call -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state at the start of the call pattern -/
  mach : t.State
  /-- called symbol name -/
  sym : String
  /-- argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- destination locations -/
  dsts : List (Loc t.Reg)
  /-- C-call flag on the Lin call instruction -/
  cCall : Bool
  /-- instruction index of `t.kit.call sym` -/
  index : Nat
  /-- machine state ready at the call instruction -/
  state : t.State
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits

/-- Shared preconditions for `call_sym_room`, `call_runs_lin`, `call_runs`, and `hcall_runs`. This
is proof-only evidence. -/
public structure CallRunBase (t : SelTarget) (c : t.CallRunCtx) : Prop where
  /-- Lin takes a call step at `c.lin` -/
  at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some (.call c.sym c.args c.dsts c.cCall)
  /-- `c.state` is ready at `c.index` with arguments in place -/
  call :
    t.CallAt c.image c.frameAt c.lin c.index c.sym (Lin.Operand.evalList c.lin.vals c.args) c.state
  /-- the call environment returns `c.outcome` -/
  meaning :
    c.image.calls c.sym c.lin.world (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem =
      some c.outcome

/-- Symbol lookup, stack room and hidden caller stack range for `call_runs` and `hcall_runs`. -/
private theorem call_sym_room {t : SelTarget} (laws : t.Laws) {c : t.CallRunCtx}
    (base : t.CallRunBase c) : ∃ addr, CallSymRoom t c.image c.frameAt c.sym c.state addr := by
  have agrees := base.call.agrees
  have frameTop := agrees.frameTop
  rw [ctxOf_frame] at frameTop
  have := base.at_.stack
  have := base.at_.low
  have := agrees.stackWritable.1
  obtain ⟨bytes, hpatch, -⟩ := base.at_.placed.placed
  obtain ⟨addr, haddr⟩ :=
    laws.call_symbol c.image.placement c.image.instrs c.image.asm bytes c.index c.sym
      base.at_.placed.assembled hpatch base.call.instr
  have hneed :
    (t.frameOf c.image.fn).stackBytes + c.image.placement.symbolStack c.sym ≤
      t.stackNeed c.image.placement c.image.fn := by
    unfold stackNeed
    apply Nat.add_le_add_left
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? base.hget, rfl⟩)
  have room :=
    base.at_.placed.callees.stackRoom c.sym (mem_callSyms (List.mem_of_getElem? base.hget) rfl) addr
      c.lin.world (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem c.outcome haddr base.meaning
  exact
    ⟨addr, haddr, room, by omega, writable_sub agrees.stackWritable.2 (by omega) (by omega),
      fun _ _ _ h => by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
      exact FrameAt.below_hidden ⟨frameTop, by omega, by omega⟩⟩

/-- Outcome of executing a call instruction through its callee or a single C-call step. This is
proof-only evidence. -/
public structure CallRunOut (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (index : Nat)
    (sym : String) (state : t.State) (exitOut outcome : CallOutcome t.wordBits) (steps : Nat)
    (final : t.State) : Prop where
  /-- step count is bounded by `1 + callCost sym` -/
  stepsLe : ∀ callCost, image.CostsLe callCost → steps ≤ 1 + callCost sym
  /-- machine runs from `state` to `final` in `steps` steps -/
  ran : t.stepN image.env steps state = some final
  /-- stack pointer stays inside `[frameAt.low, frameAt.top]` -/
  within : t.SpWithin image.env state steps frameAt.low frameAt.top
  /-- either the call returns meeting `ExitOk` and `FrameKept`, or it exits early -/
  res :
    (t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
          (codeAddr image.placement image.asm (index + 1) t.wordBits)
          (image.placement.symbolStack sym) (frameAt.hidden (t.frameOf image.fn)) exitOut final ∧
        t.FrameKept frameAt (t.frameOf image.fn) state final outcome.mem) ∨
      t.ExitedEarly outcome final

/-- Data and proof-only evidence for packaging a one-step C-call result into `CallRunOut`. This
holds both data and proof-only evidence. -/
private structure CCallDoneIn (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- called symbol name -/
  sym : String
  /-- instruction index of the call -/
  index : Nat
  /-- machine state before the C call -/
  state : t.State
  /-- machine state after the C call -/
  next : t.State
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits
  /-- `ExitOk` call outcome -/
  outcome' : CallOutcome t.wordBits
  /-- both outcomes carry the same memory -/
  hmem : outcome'.mem = outcome.mem
  /-- `state` agrees with `lin` -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin state
  /-- callee stack holds at least the return address -/
  room : t.retBytes ≤ image.placement.symbolStack sym
  /-- callee stack fits below `frameAt.sp` -/
  below : frameAt.low + image.placement.symbolStack sym ≤ frameAt.sp.toNat
  /-- one machine step moves from `state` to `next` -/
  hstep : t.step image.env state = some next
  /-- `next` satisfies `ExitOk` for the C call -/
  exit :
    t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (codeAddr image.placement image.asm (index + 1) t.wordBits) t.retBytes
      (frameAt.hidden (t.frameOf image.fn)) outcome' next

/-- A one-step C-call result yields `CallRunOut`. -/
private theorem ccall_done {t : SelTarget} (c : CCallDoneIn t) :
    ∃ steps final,
      CallRunOut t c.image c.frameAt c.index c.sym c.state c.outcome' c.outcome steps final := by
  have e :=
    ExitOk.reenter
      ⟨c.state, c.state, c.next, c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes,
        codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits, t.retBytes,
        c.image.placement.symbolStack c.sym, c.frameAt.hidden (t.frameOf c.image.fn), c.outcome',
        c.exit, c.room, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have fk : t.FrameKept c.frameAt (t.frameOf c.image.fn) c.state c.next c.outcome.mem := by
    rw [← c.hmem]
    exact
      ExitOk.frameKept
        ⟨c.image.fn, c.frameAt, c.lin, c.state, c.next,
          codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits,
          c.image.placement.symbolStack c.sym, c.outcome', c.agrees, e, c.room, c.below⟩
  refine
    ⟨1, c.next, fun _ _ => Nat.le_add_right 1 _, by simp only [stepN, c.hstep, Option.bind_some],
      SpWithin.one
        ⟨c.next, c.agrees.spIn, c.hstep,
          ⟨c.frameAt.sp, by rw [c.exit.spKept, BitVec.sub_add_cancel], c.agrees.stackWritable.1, by
            rw [← c.agrees.frameTop]
            exact Nat.le_add_right _ _⟩⟩,
      .inl ⟨e, fk⟩⟩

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

/-- Preconditions for the callee-entry helpers after `patterns.call_step`. This is proof-only
evidence. -/
private structure CallEntered (t : SelTarget) (c : t.CallRunCtx) (addr : Nat) (next : t.State) :
    Prop where
  /-- base call preconditions hold -/
  base : t.CallRunBase c
  /-- symbol room and stack layout hold -/
  sr : CallSymRoom t c.image c.frameAt c.sym c.state addr
  /-- `patterns.call_step` stepped from `c.state` to `next` -/
  es : CallEnterStep t c.image c.frameAt c.index addr c.state next

/-- The callee entry state after `patterns.call_step` satisfies `ArgsAt`. -/
private theorem call_runs_lin_args {t : SelTarget} (laws : t.Laws) {c : t.CallRunCtx} {addr : Nat}
    {next : t.State} (ent : CallEntered t c addr next) :
    t.ArgsAt (c.image.fn.hiddenCalls.contains c.sym) next
      (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes + BitVec.ofNat t.wordBits t.retBytes)
      (Lin.Operand.evalList c.lin.vals c.args) := by
  have agrees := ent.base.call.agrees
  have htop : c.frameAt.sp.toNat + (t.frameOf c.image.fn).stackBytes = c.frameAt.top :=
    agrees.frameTop
  have hnw := agrees.noWrap
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat :=
    Nat.le_trans ent.sr.room (Nat.le_trans (Nat.le_add_left _ _) ent.sr.below)
  obtain ⟨outLe, outBelow⟩ :=
    outArgWords_le laws (d := ⟨c.sym, c.args, c.dsts, c.cCall⟩) ent.base.hget
  dsimp only at outLe outBelow
  have long := laws.argRegs_long (c.image.fn.hiddenCalls.contains c.sym)
  rw [BitVec.sub_add_cancel]
  refine
    ⟨fun i h h' =>
      (ent.es.regsN _ _ (.inl (List.getElem_mem h))).trans (ent.base.call.args.regArgs i h h'),
      fun i h above => ?_⟩
  have hmul :=
    Nat.mul_le_mul_left t.wordBytes
      (show
        i - (t.kit.conv.argRegs (c.image.fn.hiddenCalls.contains c.sym)).length ≤
          (t.frameOf c.image.fn).outArgWords
        by
        rw [Lin.Operand.evalList, List.length_map] at h
        omega)
  have := (frame_words (t.frameOf c.image.fn)).2.2.2
  have fits :
    c.frameAt.sp.toNat +
        t.wordBytes * (i - (t.kit.conv.argRegs (c.image.fn.hiddenCalls.contains c.sym)).length) <
      2 ^ t.wordBits := by
    omega
  rw [← ent.base.call.args.stackArgs i h above]
  simp only [wordAt, wordAt_addr c.frameAt.sp fits]
  exact
    load8_congr ent.es.regionsN
      (fun _ _ =>
        ent.es.bytesN _
          (by
            rw [inRange_false_iff, Nat.sub_add_cancel spGeRet]
            exact .inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      fun _ _ => by rw [ent.es.undefN, agrees.defined]

/-- The callee entry state after `patterns.call_step` satisfies `EntryOk`. -/
private theorem call_runs_lin_entry {t : SelTarget} (laws : t.Laws) {c : t.CallRunCtx} {addr : Nat}
    {next : t.State} (ent : CallEntered t c addr next) :
    t.EntryOk addr (c.image.fn.hiddenCalls.contains c.sym) (Lin.Operand.evalList c.lin.vals c.args)
      (codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits)
      (c.image.placement.symbolStack c.sym) next
      (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) := by
  have agrees := ent.base.call.agrees
  have htop : c.frameAt.sp.toNat + (t.frameOf c.image.fn).stackBytes = c.frameAt.top :=
    agrees.frameTop
  have symLe : c.image.placement.symbolStack c.sym ≤ c.frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) ent.sr.below
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat := Nat.le_trans ent.sr.room symLe
  have top :
    (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = c.frameAt.sp.toNat :=
    sub_ofNat_toNat_add c.frameAt.sp spGeRet
  have belowSym : c.frameAt.low ≤ c.frameAt.sp.toNat - c.image.placement.symbolStack c.sym :=
    Nat.le_sub_of_add_le ent.sr.below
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
        exact c.frameAt.sp.isLt
      stackRoom :=
        ⟨by
          have := ent.base.at_.low
          have := ent.sr.below
          omega, by
          rw [top, (access_of_regions ent.es.regionsN _ _).2]
          exact writable_sub agrees.stackWritable.2 belowSym (by omega)⟩
      args := call_runs_lin_args laws ent }

/-- Preconditions for calling a Millipede function whose target address is not a C-call entry.
This is proof-only evidence. -/
private structure CallLinReq (t : SelTarget) (c : t.CallRunCtx) (addr : Nat) : Prop where
  /-- base call preconditions hold -/
  base : t.CallRunBase c
  /-- symbol lookup and stack room hold -/
  sr : CallSymRoom t c.image c.frameAt c.sym c.state addr
  /-- the target address is not a C-call entry -/
  hc : t.cCall c.image.env addr = none

/-- A non-C call instruction steps via `patterns.call_step` to a `CallEnterStep` state. -/
private theorem call_enter_step {t : SelTarget} (patterns : t.Patterns) {c : t.CallRunCtx}
    {addr : Nat} (req : CallLinReq t c addr) :
    ∃ next, CallEnterStep t c.image c.frameAt c.index addr c.state next := by
  have agrees := req.base.call.agrees
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat :=
    Nat.le_trans req.sr.room (Nat.le_trans (Nat.le_add_left _ _) req.sr.below)
  have hstep :=
    patterns.call_step c.image.env c.image.placement c.image.instrs c.image.asm c.state c.index
      c.sym addr c.frameAt.sp (req.base.at_.placed.placedIn req.base.call.codeIn)
      req.base.call.instr req.base.call.pc agrees.running req.sr.haddr req.hc agrees.sp
      agrees.inBody.aligned spGeRet req.sr.callerWritable agrees.defined
  match hstep with
  | ⟨next, step, pc, sp, ret, regs, bytes, regions, undef, world, exit⟩ =>
    exact ⟨next, step, pc, sp, ret, regs, bytes, regions, undef, world, exit⟩

/-- Entering a Millipede callee preserves bytes outside the callee stack and maintains Lin's memory
view. -/
private theorem call_runs_lin_view {t : SelTarget} {c : t.CallRunCtx} {addr : Nat} {next : t.State}
    (ent : CallEntered t c addr next) :
    (∀ a,
        inRange (c.frameAt.sp.toNat - c.image.placement.symbolStack c.sym)
              (c.image.placement.symbolStack c.sym) a =
            false →
          (t.mem next).bytes a = (t.mem c.state).bytes a) ∧
      MemView c.lin.mem (t.mem next)
        (fun a =>
          c.frameAt.hidden (t.frameOf c.image.fn) a ||
            inRange
              ((c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes -
                c.image.placement.symbolStack c.sym)
              (c.image.placement.symbolStack c.sym) a) := by
  have agrees := ent.base.call.agrees
  have symLe : c.image.placement.symbolStack c.sym ≤ c.frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) ent.sr.below
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat := Nat.le_trans ent.sr.room symLe
  have top :
    (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = c.frameAt.sp.toNat :=
    sub_ofNat_toNat_add c.frameAt.sp spGeRet
  have outside :
    ∀ a,
      inRange (c.frameAt.sp.toNat - c.image.placement.symbolStack c.sym)
            (c.image.placement.symbolStack c.sym) a =
          false →
        (t.mem next).bytes a = (t.mem c.state).bytes a :=
    fun a h =>
    ent.es.bytesN a
      (inRange_false_iff.mpr <|
        (inRange_false_iff.mp h).imp (Nat.lt_of_lt_of_le · (Nat.sub_le_sub_left ent.sr.room _))
          fun le => by
          rw [Nat.sub_add_cancel spGeRet]
          rw [Nat.sub_add_cancel symLe] at le
          exact le)
  refine ⟨outside, ?_⟩
  rw [top, hide_hidden (ent.sr.stackIn _ (Nat.le_refl _))]
  refine
    viewOfHidden agrees.mem ent.es.regionsN fun a h => outside a (Bool.eq_false_iff.mpr fun e => ?_)
  rw [ent.sr.stackIn _ (Nat.le_refl _) a e] at h
  cases h

/-- Re-basing a Millipede callee's `ExitOk` across `patterns.call_step` yields `ExitOk` and
`FrameKept` relative to the caller's pre-call state. -/
private theorem call_runs_lin_exit {t : SelTarget} {c : t.CallRunCtx} {addr : Nat}
    {next final : t.State} (ent : CallEntered t c addr next)
    (exit :
      t.ExitOk next (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits)
        (c.image.placement.symbolStack c.sym) (c.frameAt.hidden (t.frameOf c.image.fn)) c.outcome
        final) :
    t.ExitOk c.state (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits)
        (c.image.placement.symbolStack c.sym) (c.frameAt.hidden (t.frameOf c.image.fn)) c.outcome
        final ∧
      t.FrameKept c.frameAt (t.frameOf c.image.fn) c.state final c.outcome.mem := by
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat :=
    Nat.le_trans ent.sr.room (Nat.le_trans (Nat.le_add_left _ _) ent.sr.below)
  have top :
    (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = c.frameAt.sp.toNat :=
    sub_ofNat_toNat_add c.frameAt.sp spGeRet
  have outside := (call_runs_lin_view ent).1
  let e :=
    ExitOk.reenter
      ⟨next, c.state, final, c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes,
        codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits,
        c.image.placement.symbolStack c.sym, c.image.placement.symbolStack c.sym,
        c.frameAt.hidden (t.frameOf c.image.fn), c.outcome, exit, Nat.le_refl _, fun r hr =>
        ent.es.regsN false r (.inr hr), ent.es.regionsN, fun a h => outside a (by rwa [top] at h)⟩
  exact
    ⟨e,
      ExitOk.frameKept
        ⟨c.image.fn, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.state, final,
          codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits,
          c.image.placement.symbolStack c.sym, c.outcome, ent.base.call.agrees, e, ent.sr.room,
          ent.sr.below⟩⟩

/-- A call to a Millipede function returns meeting `CallRunOut`. -/
private theorem call_runs_lin {t : SelTarget} (cp : t.TargetProof) {c : t.CallRunCtx} {addr : Nat}
    (req : CallLinReq t c addr) :
    ∃ steps final,
      CallRunOut t c.image c.frameAt c.index c.sym c.state c.outcome c.outcome steps final := by
  have placed := req.base.at_.placed
  have agrees := req.base.call.agrees
  have called := mem_callSyms (List.mem_of_getElem? req.base.hget) rfl
  have frameTop : c.frameAt.sp.toNat + (t.frameOf c.image.fn).stackBytes = c.frameAt.top :=
    agrees.frameTop
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat :=
    Nat.le_trans req.sr.room (Nat.le_trans (Nat.le_add_left _ _) req.sr.below)
  have placedIn := placed.placedIn req.base.call.codeIn
  obtain ⟨next, es⟩ := call_enter_step cp.patterns req
  have ent : CallEntered t c addr next := ⟨req.base, req.sr, es⟩
  have top :
    (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = c.frameAt.sp.toNat :=
    sub_ofNat_toNat_add c.frameAt.sp spGeRet
  have belowSym : c.frameAt.low ≤ c.frameAt.sp.toNat - c.image.placement.symbolStack c.sym :=
    Nat.le_sub_of_add_le req.sr.below
  have hreal :=
    placed.callees.realise c.sym called addr req.sr.haddr req.hc next
      (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
      (codeAddr c.image.placement c.image.asm (c.index + 1) t.wordBits)
      (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem (c.frameAt.hidden (t.frameOf c.image.fn))
      c.outcome
      (placedIn.of_kept (site := ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm⟩)
          (cp.laws.step_kept _ _ _ es.hstep)).codeIn
      (call_runs_lin_entry cp.laws ent) (call_runs_lin_view ent).2 es.undefN
      (by
        rw [es.worldN, agrees.world]
        exact req.base.meaning)
  obtain ⟨steps, final, hr⟩ := hreal
  have within := hr.2.2.1
  rw [top] at within
  have one : t.stepN c.image.env 1 c.state = some next := by
    simp only [stepN, es.hstep, Option.bind_some]
  refine
    ⟨1 + steps, final, fun _ le =>
      let ⟨b, hb, hbc⟩ := le c.sym called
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
                    exact Nat.le_trans (Nat.add_le_add_left req.sr.room _) req.sr.below),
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

/-- **A call returns as `ExitOk` says**, keeping the frame, or ends the process on the way, within
the call's stack. A C function's call is one step (`ccall_step`), when the symbol is not one the
target calls its own way at a C entry; otherwise `call_step` enters the callee, whose code realises
its meaning under the convention of its signature. -/
public theorem call_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.CallRunCtx}
    (base : t.CallRunBase c)
    (notHidden :
      t.kit.conv.hiddenArgs.isSome →
        c.image.fn.hiddenCalls.contains c.sym = true →
        ∀ addr, c.image.placement.symbolAddr c.sym = some addr → t.cCall c.image.env addr = none) :
    ∃ steps final,
      CallRunOut t c.image c.frameAt c.index c.sym c.state c.outcome c.outcome steps final := by
  have placed := base.at_.placed
  have agrees := base.call.agrees
  have called := mem_callSyms (List.mem_of_getElem? base.hget) rfl
  obtain ⟨addr, sr⟩ := call_sym_room laws base
  have symLe : c.image.placement.symbolStack c.sym ≤ c.frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) sr.below
  have spGeRet : t.retBytes ≤ c.frameAt.sp.toNat := Nat.le_trans sr.room symLe
  cases hc : t.cCall c.image.env addr with
  | some
    cMeaning =>
    have notListed : t.kit.conv.hiddenArgs.isSome → c.image.fn.hiddenCalls.contains c.sym = false :=
      fun h =>
      Bool.eq_false_iff.mpr fun l => by
        rw [notHidden h l addr sr.haddr] at hc
        cases hc
    obtain ⟨next, hstep, exit⟩ :=
      patterns.ccall_step c.image.env c.image.placement c.image.instrs c.image.asm c.state c.index
        c.sym addr c.frameAt.sp cMeaning _ c.lin.mem _ c.outcome (placed.placedIn base.call.codeIn)
        base.call.instr base.call.pc agrees.running sr.haddr hc
        (fun h => by
          cases e : t.cHiddenAt c.image.env addr
          · rfl
          have h' :=
            (placed.callees.hiddenAt h c.sym called addr sr.haddr
                  (by
                    rw [hc]
                    rfl)).mpr
              e
          rw [notListed h] at h'
          cases h')
        agrees.sp agrees.inBody.aligned spGeRet sr.callerWritable agrees.defined agrees.keptDefined
        (base.call.args.congr (t.kit.conv.argRegs_ordinary notListed))
        (by
          rw [hide_hidden (sr.stackIn _ sr.room)]
          exact agrees.mem)
        (placed.callees.realiseC c.sym called addr cMeaning sr.haddr hc (t.world c.state)
          (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem c.outcome
          (by
            rw [agrees.world]
            exact base.meaning))
    exact
      ccall_done
        ⟨c.image, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.sym, c.index, c.state,
          next, c.outcome, c.outcome, rfl, agrees, sr.room, sr.below, hstep, exit⟩
  | none => exact call_runs_lin ⟨laws, patterns⟩ ⟨base, sr, hc⟩

/-- Evidence that `sym` in `fn` takes the hidden-result calling convention on a target that
supports hidden-result calls. This is proof-only evidence. -/
public structure HiddenCallSpec (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (sym : String) :
    Prop where
  /-- the target convention defines hidden-result argument registers -/
  hasHiddenArgs : t.kit.conv.hiddenArgs.isSome
  /-- `sym` is listed in `fn.hiddenCalls` -/
  isHidden : fn.hiddenCalls.contains sym = true

/-- A call of a function whose result goes through a hidden pointer returns as `ExitOk` says,
except for the result words, keeping the frame, or ends the process on the way, on a target that
calls such a function its own way. A C function's call is one step (`hccall_step`), and any other
callee returns as `call_runs` says, with result words the caller does not read. -/
public theorem hcall_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.CallRunCtx}
    (base : t.CallRunBase c) (hidden : t.HiddenCallSpec c.image.fn c.sym) :
    ∃ steps final,
      CallRunOut t c.image c.frameAt c.index c.sym c.state { c.outcome with results := [] }
        c.outcome steps final := by
  have isSome := hidden.hasHiddenArgs
  have isHidden := hidden.isHidden
  have placed := base.at_.placed
  have agrees := base.call.agrees
  have called := mem_callSyms (List.mem_of_getElem? base.hget) rfl
  obtain ⟨addr, sr⟩ := call_sym_room laws base
  cases hc : t.cCall c.image.env addr with
  | none =>
    obtain ⟨steps, final, out⟩ :=
      call_runs laws patterns base fun _ _ addr' found => by
        rw [sr.haddr] at found
        cases found
        exact hc
    exact
      ⟨steps, final, out.stepsLe, out.ran, out.within,
        out.res.imp_left fun ⟨exit, kept⟩ =>
          ⟨{ exit with results := fun _ h => absurd h (Nat.not_lt_zero _) }, kept⟩⟩
  | some
    cMeaning =>
    have hiddenAt :=
      (placed.callees.hiddenAt isSome c.sym called addr sr.haddr
            (by
              rw [hc]
              rfl)).mp
        isHidden
    have argsTrue :
      t.ArgsAt true c.state c.frameAt.sp (Lin.Operand.evalList c.lin.vals c.args) := by
      rw [← isHidden]
      exact base.call.args
    obtain ⟨next, hstep, exit⟩ :=
      patterns.hccall_step c.image.env c.image.placement c.image.instrs c.image.asm c.state c.index
        c.sym addr c.frameAt.sp cMeaning _ c.lin.mem _ c.outcome isSome
        (placed.placedIn base.call.codeIn) base.call.instr base.call.pc agrees.running sr.haddr hc
        hiddenAt agrees.sp agrees.inBody.aligned
        (Nat.le_trans sr.room (Nat.le_trans (Nat.le_add_left _ _) sr.below)) sr.callerWritable
        agrees.defined agrees.keptDefined argsTrue
        (by
          rw [hide_hidden (sr.stackIn t.retBytes sr.room)]
          exact agrees.mem)
        (placed.callees.realiseC c.sym called addr cMeaning sr.haddr hc (t.world c.state)
          (Lin.Operand.evalList c.lin.vals c.args) c.lin.mem c.outcome
          (by
            rw [agrees.world]
            exact base.meaning))
    exact
      ccall_done
        ⟨c.image, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.sym, c.index, c.state,
          next, c.outcome, { c.outcome with results := [] }, rfl, agrees, sr.room, sr.below, hstep,
          exit⟩

/-! ## The results -/

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
private def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

/-- Parameters for moving a call's result words to their destination spots. This is data. -/
private structure CallResultsCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- machine state immediately after the call returns -/
  final : t.State
  /-- destination locations of the call -/
  dsts : List (Loc t.Reg)
  /-- result words returned by the call -/
  results : List (BitVec t.wordBits)
  /-- instructions emitted for the result moves -/
  code : List t.Instr

/-- A call's results are ready to move from the result registers to as many distinct accepted
destinations, in the body of the frame. This is proof-only evidence. -/
private structure ResultsReady (t : SelTarget) (c : CallResultsCtx t) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody c.frameAt.sp (t.frameOf c.fn).stackBytes c.final
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ c.dsts, t.kit.locOk c.fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : (c.dsts.map (t.kit.ctxOf c.fn).spot).Nodup
  /-- there are as many destinations as result words, no more than the result registers -/
  count : c.dsts.length = c.results.length ∧ c.dsts.length ≤ t.kit.conv.results.length
  /-- the result words are in the result registers -/
  held :
    ∀ i (h : i < c.results.length) (h' : i < t.kit.conv.results.length),
      t.regs c.final t.kit.conv.results[i] = some c.results[i]

/-- Outcome of moving a call's result words to their destination spots. This is proof-only
evidence. -/
private structure CallResultsOut (t : SelTarget) (c : CallResultsCtx t) (after : t.State) :
    Prop where
  /-- the result move code runs straight from `c.final` to `after` -/
  straight : t.Straight c.code c.final after
  /-- the stack pointer is unchanged -/
  sp : t.regs after t.sp = t.regs c.final t.sp
  /-- only destination spots and non-callee-saved registers or destination callee-saved registers
  were written -/
  writes :
    ∃ regs,
      t.Writes regs ((c.dsts.map (t.kit.ctxOf c.fn).spot).flatMap (t.spotWords c.frameAt.sp))
          c.final after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ c.dsts
  /-- every destination spot holds its result word -/
  holds :
    ∀ j (h : j < c.dsts.length) (h' : j < c.results.length),
      t.spotValue after ((t.kit.ctxOf c.fn).spot c.dsts[j]) = some c.results[j]

/-- Ready call results yield the `SpotMovesReq` needed by `spotMoves_run`. -/
private theorem call_results_spotReq {t : SelTarget} (laws : t.Laws) {c : CallResultsCtx t}
    (ready : ResultsReady t c)
    (hcode :
      t.kit.parallelMove t.kit.temp
          (resultMoves (c.dsts.map (t.kit.ctxOf c.fn).spot) t.kit.conv.results) =
        .ok c.code) :
    t.SpotMovesReq
      ⟨c.fn, c.frameAt.sp, c.final, c.dsts, (t.kit.conv.results.take c.dsts.length).map Spot.reg,
        resultMoves (c.dsts.map (t.kit.ctxOf c.fn).spot) t.kit.conv.results, fun s =>
        (t.spotValue c.final s).getD 0, c.code⟩ := by
  obtain ⟨count, le⟩ := ready.count
  let ctx := t.kit.ctxOf c.fn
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
  change t.SpotMovesReq ⟨c.fn, c.frameAt.sp, c.final, c.dsts, _, moves, _, c.code⟩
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
        have hjRes : j < c.results.length := by
          rw [← count]
          exact hj.1
        simp only [List.getElem_take, spotValue, ready.held j hjRes hj.2, Option.getD_some]
      hcode }

/-- **The result moves place the result words.** After a callee returns, the parallel move of the
result words leaves each in its destination's spot, writing only the destinations' spots and
scratch registers and keeping the stack pointer. -/
private theorem call_results_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallResultsCtx t} (ready : ResultsReady t c)
    (hcode :
      t.kit.parallelMove t.kit.temp
          (resultMoves (c.dsts.map (t.kit.ctxOf c.fn).spot) t.kit.conv.results) =
        .ok c.code) :
    ∃ after, CallResultsOut t c after := by
  obtain ⟨-, le⟩ := ready.count
  let ctx := t.kit.ctxOf c.fn
  let moves := resultMoves (c.dsts.map ctx.spot) t.kit.conv.results
  have len : moves.length = c.dsts.length := by
    simp only [moves, resultMoves, List.length_map, List.length_zip, Nat.min_eq_left le]
  obtain ⟨after, out⟩ := spotMoves_run laws patterns (call_results_spotReq laws ready hcode)
  obtain ⟨regs, writes, which⟩ := out.writes
  refine
    ⟨after, out.straight, out.straight.sp, ⟨regs, writes, fun r hr cal => ?_⟩, fun j h h' => ?_⟩
  · rcases which r hr with h | h
    · obtain ⟨s, hs, hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      rw [mem_spotRegs_spot hr']
      exact hl
    · exact absurd cal (not_callee laws (.inr h))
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

/-! ## The call -/

/-- Parameters of `SelKit.selectCall`. This is data. -/
private structure SelectCallCtx (t : SelTarget) where
  /-- selection context -/
  ctx : SelCtx t.Reg
  /-- called symbol name -/
  sym : String
  /-- source spots for arguments -/
  srcs : List (Src (Spot t.Reg))
  /-- destination spots -/
  dsts : List (Spot t.Reg)
  /-- selected call pattern -/
  pat : List t.Instr

/-- Decomposition of `selectCall`. This is proof-only evidence. -/
private structure SelectCallOk (t : SelTarget) (c : SelectCallCtx t)
    (argCode resultCode : List t.Instr) : Prop where
  /-- destination count fits the result registers -/
  few : c.dsts.length ≤ t.kit.conv.results.length
  /-- destinations are distinct -/
  distinct : allDistinct c.dsts = true
  /-- register argument moves select to `argCode` -/
  hargs : t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.args c.srcs) = .ok argCode
  /-- result moves select to `resultCode` -/
  hresults : t.kit.parallelMove t.kit.temp (resultMoves c.dsts t.kit.conv.results) = .ok resultCode
  /-- the call pattern concatenates stack args, register args, call, and results -/
  patEq :
    c.pat = t.kit.stackArgCode t.kit.conv.args c.srcs ++ argCode ++ [t.kit.call c.sym] ++ resultCode

/-- The pattern of a call has no more result words than result registers, at distinct spots, with
the stack arguments, the register arguments, and the results moved at once around the call. -/
private theorem selectCall_ok {t : SelTarget} {c : SelectCallCtx t}
    (h : t.kit.selectCall c.ctx c.sym c.srcs c.dsts = .ok c.pat) :
    ∃ argCode resultCode, SelectCallOk t c argCode resultCode := by
  unfold SelKit.selectCall at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i notGt
  split at h
  · cases h
  rename_i distinct
  split at h
  · cases h
  rename_i argCode harg
  split at h
  · cases h
  rename_i resultCode hres
  exact
    ⟨argCode, resultCode, Nat.not_lt.mp notGt, by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using distinct, harg, hres,
      (Except.ok.inj h).symm⟩

/-- Parameters of `SelKit.selectCallHidden`. This is data. -/
private structure SelectCallHiddenCtx (t : SelTarget) where
  /-- selection context -/
  ctx : SelCtx t.Reg
  /-- Lin instruction index -/
  pc : Nat
  /-- argument registers for hidden-result calls -/
  regs : List t.Reg
  /-- called symbol name -/
  sym : String
  /-- source spots for arguments -/
  srcs : List (Src (Spot t.Reg))
  /-- destination locations -/
  dsts : List (Loc t.Reg)
  /-- selected call pattern -/
  pat : List t.Instr

/-- Decomposition of `selectCallHidden`. This is proof-only evidence. -/
private structure SelectCallHiddenOk (t : SelTarget) (c : SelectCallHiddenCtx t)
    (argCode : List t.Instr) : Prop where
  /-- no destination is live after the call -/
  dead : ∀ dst ∈ c.dsts, c.ctx.live.liveAfterAt c.pc (t.kit.locIndex dst) = false
  /-- register argument moves select to `argCode` -/
  hargs : t.kit.parallelMove t.kit.temp (regMoves c.regs c.srcs) = .ok argCode
  /-- the hidden-call pattern concatenates stack args, register args, and call -/
  patEq : c.pat = t.kit.stackArgCode c.regs c.srcs ++ argCode ++ [t.kit.call c.sym]

/-- The pattern of a call of a function that returns through a hidden pointer has no destination
live after the call, moves the stack arguments and register arguments at once, and calls. -/
private theorem selectCallHidden_ok {t : SelTarget} {c : SelectCallHiddenCtx t}
    (h : t.kit.selectCallHidden c.ctx c.pc c.regs c.sym c.srcs c.dsts = .ok c.pat) :
    ∃ argCode, SelectCallHiddenOk t c argCode := by
  unfold SelKit.selectCallHidden at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i notAny
  split at h
  · cases h
  rename_i argCode harg
  exact
    ⟨argCode, by
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at notAny
      exact notAny, harg, (Except.ok.inj h).symm⟩

/-- Data and proof-only evidence for showing a non-destination location live after a call keeps
its Lin word. This holds both data and proof-only evidence. -/
private structure CallKeptLive (t : SelTarget) where
  /-- around-call state context -/
  ac : t.AroundCtx
  /-- selected instructions for `ac.fn` -/
  instrs : List t.Instr
  /-- called symbol name -/
  sym : String
  /-- call argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- C-call flag on the Lin call instruction -/
  cCall : Bool
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- returned result words -/
  results : List (Word t.wordBits)
  /-- live non-destination location -/
  loc : Loc t.Reg
  /-- Lin execution setting -/
  setting : Lin.Setting (Loc t.Reg) t.wordBits
  /-- around-call preservation evidence -/
  around : Around ac
  /-- selection accepted the function -/
  ok : t.SelectOk ac.fn instrs
  /-- the instruction at `ac.lin.pc` is the call -/
  hget : ac.fn.code[ac.lin.pc]? = some (.call sym args ac.dsts cCall)
  /-- the setting clobbers standard call-clobbered registers -/
  clob : setting.clobbered = t.kit.conv.callClobbers
  /-- `vals` sets `ac.dsts` to `results` over clobbered pre-call values -/
  hvals :
    Lin.setVals
        (fun l => if setting.clobbered l then setting.junk (ac.lin.calls + 1) l else ac.lin.vals l)
        ac.dsts results =
      some vals
  /-- `loc` is not one of the call destinations -/
  hdst : loc ∉ ac.dsts
  /-- `loc` is live after the call -/
  live : ((t.kit.ctxOf ac.fn).live.liveBefore (ac.lin.pc + 1)).contains (t.kit.locIndex loc) = true

/-- Every location live after a call that is not a destination keeps its Lin word in its spot. -/
private theorem call_kept_live {t : SelTarget} (laws : t.Laws) (k : CallKeptLive t) :
    t.spotValue k.ac.after ((t.kit.ctxOf k.ac.fn).spot k.loc) = some (k.vals k.loc) := by
  rcases
    live_after_call laws (ps := ⟨k.ac.fn, k.instrs, k.ac.lin.pc⟩) (d :=
      ⟨k.sym, k.args, k.ac.dsts, k.cCall⟩) ⟨k.ok, k.hget, k.live⟩ with
    h | ⟨before, notCaller⟩
  · exact absurd h k.hdst
  have locOk := live_locOk laws k.ok before
  rw [setVals_other k.hvals k.hdst, k.clob]
  cases hloc : k.loc with
  | reg
    r =>
    have locOk' : t.kit.locOk k.ac.fn (.reg r) = true := by
      rw [← hloc]
      exact locOk
    obtain ⟨ns, nr⟩ := (locOk_spot laws locOk').2.1 r rfl
    have callee := (laws.saved_ok r nr ns).1.resolve_left (notCaller r hloc)
    have kept : t.kit.conv.callClobbers (.reg r) = false :=
      Bool.eq_false_iff.mpr fun h => notCaller r hloc (List.contains_iff_mem.mp h)
    simp only [kept, Bool.false_eq_true, ite_false]
    have hlive :
      t.spotValue k.ac.mach ((t.kit.ctxOf k.ac.fn).spot (.reg r)) =
        some (k.ac.lin.vals (.reg r)) := by
      rw [← hloc]
      exact k.around.agrees.live k.loc before
    rw [← hlive]
    exact
      k.around.reg callee
        (by
          rw [← hloc]
          exact k.hdst)
  | stack
    n =>
    have locOk' : t.kit.locOk k.ac.fn (.stack n) = true := by
      rw [← hloc]
      exact locOk
    simp only [RegConv.callClobbers, Bool.false_eq_true, ite_false]
    have hlive :
      t.spotValue k.ac.mach ((t.kit.ctxOf k.ac.fn).spot (.stack n)) =
        some (k.ac.lin.vals (.stack n)) := by
      rw [← hloc]
      exact k.around.agrees.live k.loc before
    rw [← hlive]
    exact
      k.around.slot laws
        ⟨by
          rw [← hloc]
          exact k.hdst, ((locOk_spot laws locOk').2.2 n rfl).1⟩

/-- Parameters for establishing post-call agreement after an ordinary or hidden-result call. This
is data. -/
private structure CallPostCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the call -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the call pattern -/
  mach : t.State
  /-- machine state immediately before the call instruction -/
  mid : t.State
  /-- machine state immediately after the call returns -/
  final : t.State
  /-- fields of the Lin `call` instruction -/
  call : CallInstrData (Loc t.Reg)
  /-- selected call pattern -/
  pat : List t.Instr
  /-- register argument move instructions -/
  argCode : List t.Instr
  /-- post-call result move instructions -/
  resultCode : List t.Instr
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- return address expected after the call -/
  retAddr : BitVec t.wordBits
  /-- Lin execution setting -/
  setting : Lin.Setting (Loc t.Reg) t.wordBits

/-- Preconditions for `call_ordinary_post`. This is proof-only evidence. -/
private structure CallOrdPostReq (t : SelTarget) (c : CallPostCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.image.fn c.image.instrs
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall)
  /-- `c.mach` agrees with `c.lin` -/
  agrees : t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin c.mach
  /-- every destination is accepted by selection -/
  dstOk : ∀ loc ∈ c.call.dsts, t.kit.locOk c.image.fn loc = true
  /-- pre-call setup satisfies `PreWrites` -/
  pre : t.PreWrites c.image.fn c.frameAt c.mach c.mid
  /-- the callee preserves memory regions -/
  regions : c.outcome.mem.regions = c.lin.mem.regions
  /-- the setting clobbers standard call-clobbered registers -/
  clob : c.setting.clobbered = t.kit.conv.callClobbers
  /-- `selectCall` decomposed the pattern into `c.argCode` and `c.resultCode` -/
  callOk :
    SelectCallOk t
      ⟨t.kit.ctxOf c.image.fn, c.call.sym, c.call.args.map (t.kit.ctxOf c.image.fn).src,
        c.call.dsts.map (t.kit.ctxOf c.image.fn).spot, c.pat⟩
      c.argCode c.resultCode
  /-- Lin's call step matches `c.outcome` and `c.vals` -/
  linCall :
    LinCallStep c.setting c.lin
      { c.lin with
        pc := c.lin.pc + 1, vals := c.vals, mem := c.outcome.mem, world := c.outcome.world,
        calls := c.lin.calls + 1 }
      c.call.sym c.call.args c.call.dsts c.outcome c.vals
  /-- the callee returned meeting `ExitOk` -/
  exit :
    t.ExitOk c.mid (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) c.retAddr
      (c.image.placement.symbolStack c.call.sym) (c.frameAt.hidden (t.frameOf c.image.fn)) c.outcome
      c.final
  /-- the callee kept the caller's frame -/
  kept : t.FrameKept c.frameAt (t.frameOf c.image.fn) c.mid c.final c.outcome.mem

/-- The post-call result moves of an ordinary call run straight and establish agreement with Lin's
next state. -/
private theorem call_ordinary_post {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallPostCtx t} (req : CallOrdPostReq t c) :
    t.pc c.final = c.retAddr ∧
      ∃ after,
        t.Straight c.resultCode c.final after ∧
          t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
            { c.lin with
              pc := c.lin.pc + 1, vals := c.vals, mem := c.outcome.mem, world := c.outcome.world,
              calls := c.lin.calls + 1 }
            after := by
  have distinct := allDistinct_nodup req.callOk.distinct
  have few := req.callOk.few
  rw [List.length_map] at few
  obtain ⟨len, hset⟩ :=
    setVals_getElem req.linCall.setVals
      (List.Pairwise.of_map _ (fun _ _ h e => h (by rw [e])) distinct)
  have atCall :=
    agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, c.mid⟩) req.agrees req.pre
  have past :=
    Agrees.past (c :=
      ⟨c.image.fn, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.mid, c.final,
        c.outcome.mem, c.outcome.world⟩)
      ⟨atCall, req.kept, req.exit.world, req.regions⟩
  obtain ⟨after, resOut⟩ :=
    call_results_run laws patterns (c :=
      ⟨c.image.fn, c.frameAt, c.final, c.call.dsts, c.outcome.results, c.resultCode⟩)
      ⟨past.inBody, req.dstOk, distinct, ⟨len, few⟩, req.exit.results⟩ req.callOk.hresults
  let ac : t.AroundCtx :=
    ⟨c.image.fn, c.frameAt, c.lin, c.call.dsts, c.mach, c.mid, c.final, after, c.outcome.mem⟩
  have around : Around ac :=
    ⟨req.agrees, req.pre, req.kept, resOut.writes, resOut.sp, req.dstOk, fun _ hr =>
      defs_saved laws ⟨_, List.mem_of_getElem? req.hget, hr⟩⟩
  refine
    ⟨req.exit.pc, after, resOut.straight,
      around.agrees_after laws ⟨req.exit.world, rfl, req.regions, fun loc live => ?_⟩⟩
  by_cases hdst : loc ∈ c.call.dsts
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst
    have hj' : j < c.outcome.results.length := by
      rw [← len]
      exact hj
    exact (resOut.holds j hj hj').trans (congrArg some (hset j hj hj').symm)
  · exact
      call_kept_live laws
        ⟨ac, c.image.instrs, c.call.sym, c.call.args, c.call.cCall, c.vals, c.outcome.results, loc,
          c.setting, around, req.ok, req.hget, req.clob, req.linCall.setVals, hdst, live⟩

/-- Parameters of a single call-pattern simulation step. This is data. -/
private structure CallPatCtx (t : SelTarget) where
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
  /-- fields of the Lin `call` instruction -/
  call : CallInstrData (Loc t.Reg)
  /-- selected call pattern -/
  pat : List t.Instr

/-- Preconditions for the ordinary-call branch of `call_pattern`. This is proof-only evidence. -/
private structure CallOrdPatReq (t : SelTarget) (c : CallPatCtx t) : Prop where
  /-- Lin takes a call step at `c.lin` -/
  at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall)
  /-- `c.pat` sits at `patternStart` -/
  pAt :
    t.PatternAt c.image.fn c.image.instrs c.lin.pc
      (.call c.call.sym c.call.args c.call.dsts c.call.cCall) c.pat
  /-- the callee is not a hidden-result call when `hiddenArgs` is set -/
  nh : t.kit.conv.hiddenArgs.isSome → c.image.fn.hiddenCalls.contains c.call.sym = false
  /-- `selectCall` produced `c.pat` -/
  hselCall :
    t.kit.selectCall (t.kit.ctxOf c.image.fn) c.call.sym
        (c.call.args.map (t.kit.ctxOf c.image.fn).src)
        (c.call.dsts.map (t.kit.ctxOf c.image.fn).spot) =
      .ok c.pat

/-- Parameters of the middle call step for an ordinary call pattern. This is data. -/
private structure CallOrdMidCtx (t : SelTarget) where
  /-- call pattern context -/
  patCtx : CallPatCtx t
  /-- machine state after pre-call argument placement -/
  mid : t.State
  /-- register argument move instructions -/
  argCode : List t.Instr
  /-- post-call result move instructions -/
  resultCode : List t.Instr
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- junk words supplied to Lin -/
  junk : Nat → Loc t.Reg → Word t.wordBits

/-- Preconditions for the middle call step of an ordinary call pattern. This is proof-only
evidence. -/
private structure CallOrdMidReq (t : SelTarget) (m : CallOrdMidCtx t) : Prop where
  /-- ordinary call pattern preconditions hold -/
  req : CallOrdPatReq t m.patCtx
  /-- `selectCall` decomposed the pattern into `m.argCode` and `m.resultCode` -/
  callOk :
    SelectCallOk t
      ⟨t.kit.ctxOf m.patCtx.image.fn, m.patCtx.call.sym,
        m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src,
        m.patCtx.call.dsts.map (t.kit.ctxOf m.patCtx.image.fn).spot, m.patCtx.pat⟩
      m.argCode m.resultCode
  /-- Lin's call step matches `m.outcome` and `m.vals` -/
  linCall :
    LinCallStep
      (t.frameSetting m.patCtx.image.env m.patCtx.image.calls m.patCtx.image.fn m.patCtx.frameAt
        m.junk)
      m.patCtx.lin m.patCtx.lin' m.patCtx.call.sym m.patCtx.call.args m.patCtx.call.dsts m.outcome
      m.vals
  /-- arguments are placed in `m.mid` -/
  argsOut :
    CallArgsOut t
      ⟨m.patCtx.image.fn, m.patCtx.image.instrs, m.patCtx.frameAt, m.patCtx.lin, m.patCtx.mach,
        m.patCtx.call, m.argCode, t.kit.conv.args⟩
      m.mid
  /-- the call instruction sits after the argument prefix -/
  instr :
    m.patCtx.image.instrs[t.patternStart m.patCtx.image.fn m.patCtx.lin.pc +
          (t.kit.stackArgCode t.kit.conv.args
                (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
              m.argCode).length]? =
      some (t.kit.call m.patCtx.call.sym)
  /-- executable code remains placed at `m.mid` -/
  codeIn : t.CodeIn m.patCtx.image.env (t.mem m.mid) m.patCtx.image.placement.code
  /-- pre-call writes hold at the call instruction address -/
  pre :
    t.PreWrites m.patCtx.image.fn m.patCtx.frameAt m.patCtx.mach
      (t.withPc m.mid
        (codeAddr m.patCtx.image.placement m.patCtx.image.asm
          (t.patternStart m.patCtx.image.fn m.patCtx.lin.pc +
            (t.kit.stackArgCode t.kit.conv.args
                  (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
                m.argCode).length)
          t.wordBits))

/-- Destination locations of a selected call instruction pass `locOk`. -/
private theorem call_dsts_ok {t : SelTarget} {c : CallPatCtx t}
    (req :
      t.StepAt
        ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach,
          .call c.call.sym c.call.args c.call.dsts c.call.cCall, c.pat⟩) :
    ∀ loc ∈ c.call.dsts, t.kit.locOk c.image.fn loc = true := fun _ hl => req.locOk (.inr hl)

/-- The middle call and post-call result moves of an ordinary call pattern satisfy
`AroundMiddleOut`. -/
private theorem call_ordinary_middle {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {m : CallOrdMidCtx t} (mr : CallOrdMidReq t m) :
    ∃ steps final,
      t.AroundMiddleOut
        ⟨m.patCtx.image, m.patCtx.frameAt, m.patCtx.lin, m.patCtx.lin', m.patCtx.mach, m.mid,
          t.kit.stackArgCode t.kit.conv.args
              (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
            m.argCode,
          m.resultCode, t.kit.call m.patCtx.call.sym⟩
        steps final := by
  let c := m.patCtx
  have hlin' := mr.linCall.linEq
  have placed := mr.req.at_.placed
  have agrees := mr.req.at_.at_.agrees
  have dstOk :=
    call_dsts_ok (c := c)
      ⟨placed.selected, agrees, mr.req.hget, mr.req.pAt.selected, mr.req.pAt.at_, mr.req.pAt.next⟩
  have regions :=
    placed.callees.keepsRegions c.call.sym (mem_callSyms (List.mem_of_getElem? mr.req.hget) rfl)
      c.lin.world (Lin.Operand.evalList c.lin.vals c.call.args) c.lin.mem m.outcome mr.linCall.call
  let preLen :=
    (t.kit.stackArgCode t.kit.conv.args (c.call.args.map (t.kit.ctxOf c.image.fn).src) ++
        m.argCode).length
  let callState :=
    t.withPc m.mid
      (codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc + preLen)
        t.wordBits)
  let rc : t.CallRunCtx :=
    ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, c.call.sym, c.call.args, c.call.dsts, c.call.cCall,
      t.patternStart c.image.fn c.lin.pc + preLen, callState, m.outcome⟩
  obtain ⟨steps, final, runOut⟩ :=
    call_runs laws patterns (c := rc)
      ⟨mr.req.at_, mr.req.hget,
        ⟨mr.instr, laws.pc_withPc _ _, by simpa [rc, callState, laws.mem_withPc] using mr.codeIn,
          agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, callState⟩) agrees mr.pre,
          ((show t.ArgsAt false m.mid _ _ from ⟨mr.argsOut.argsAt.1, mr.argsOut.argsAt.2⟩).congr
              (t.kit.conv.argRegs_ordinary mr.req.nh).symm |>.withPc
            laws (a := ⟨_, m.mid, _, _⟩) _)⟩,
        mr.linCall.call⟩
      fun isSome listed => by
      rw [mr.req.nh isSome] at listed
      cases listed
  refine
    ⟨steps, final, fun cost le => by
      simpa [SelImage.callCharge, mr.req.hget, Lin.Instr.callCharge] using runOut.stepsLe cost le,
      runOut.ran, runOut.within,
      runOut.res.imp
        (fun ⟨exit, kept⟩ =>
          let post :=
            call_ordinary_post laws patterns (c :=
              ⟨c.image, c.frameAt, c.lin, c.mach, callState, final, c.call, c.pat, m.argCode,
                m.resultCode, m.outcome, m.vals,
                codeAddr c.image.placement c.image.asm
                  (t.patternStart c.image.fn c.lin.pc + preLen + 1) t.wordBits,
                t.frameSetting c.image.env c.image.calls c.image.fn c.frameAt m.junk⟩)
              ⟨select_ok placed.selected, mr.req.hget, agrees, dstOk, mr.pre, regions, rfl,
                mr.callOk, by simpa [hlin'] using mr.linCall, exit, kept⟩
          ⟨post.1, by simpa [hlin'] using post.2⟩)
        (fun early =>
          early.extend
            (by
              rw [hlin']
              exact List.prefix_refl _))⟩

/-- The ordinary-call pattern simulates Lin's call step. -/
private theorem call_pattern_ordinary {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallPatCtx t} (req : CallOrdPatReq t c) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  have placed := req.at_.placed
  have agrees := req.at_.at_.agrees
  obtain ⟨junk, hstep⟩ := req.at_.step
  have ok := select_ok placed.selected
  have hpatLen : c.pat.length ≤ t.kit.maxInstrLen c.image.fn :=
    t.kit.maxInstrLen_ge c.image.fn req.hget req.pAt.selected
  obtain ⟨outcome, vals, linCall⟩ :=
    lin_step_call (c := ⟨_, c.image.fn.code, c.lin, c.lin', c.call⟩) req.hget hstep
  obtain ⟨argCode, resultCode, callOk⟩ :=
    selectCall_ok (c := ⟨t.kit.ctxOf c.image.fn, c.call.sym, _, _, c.pat⟩) req.hselCall
  obtain ⟨mid, argsOut⟩ :=
    call_args_run laws patterns (c :=
      ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.call, argCode, t.kit.conv.args⟩)
      ⟨ok, agrees, req.hget, laws.argRegs_nodup false, laws.argRegs_ok false,
        laws.argRegs_long false, callOk.hargs⟩
  have patEq := callOk.patEq
  have hlin' := linCall.linEq
  dsimp only at patEq hlin'
  have hat := req.pAt.at_
  have hnext := req.pAt.next
  rw [patEq, List.append_assoc] at hat hnext
  rw [patEq] at hpatLen
  exact
    around_done laws (c :=
      ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, mid,
        t.kit.stackArgCode t.kit.conv.args (c.call.args.map (t.kit.ctxOf c.image.fn).src) ++
          argCode,
        resultCode, t.kit.call c.call.sym⟩)
      req.at_
      ⟨⟨hat, by
          dsimp only
          rw [hlin']
          exact hnext⟩,
        by simpa [List.append_assoc] using hpatLen, ⟨argsOut.straight, argsOut.pre⟩,
        fun instr codeIn pre =>
        call_ordinary_middle laws patterns (m := ⟨c, mid, argCode, resultCode, outcome, vals, junk⟩)
          ⟨req, callOk, linCall, argsOut, instr, codeIn, pre⟩⟩

/-- Preconditions for `call_hidden_post`. This is proof-only evidence. -/
private structure CallHidPostReq (t : SelTarget) (c : CallPostCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.image.fn c.image.instrs
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall)
  /-- `c.mach` agrees with `c.lin` -/
  agrees : t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt c.lin c.mach
  /-- every destination is accepted by selection -/
  dstOk : ∀ loc ∈ c.call.dsts, t.kit.locOk c.image.fn loc = true
  /-- pre-call setup satisfies `PreWrites` -/
  pre : t.PreWrites c.image.fn c.frameAt c.mach c.mid
  /-- the callee preserves memory regions -/
  regions : c.outcome.mem.regions = c.lin.mem.regions
  /-- the setting clobbers standard call-clobbered registers -/
  clob : c.setting.clobbered = t.kit.conv.callClobbers
  /-- `selectCallHidden` decomposed the pattern into `c.argCode` -/
  hidOk :
    SelectCallHiddenOk t
      ⟨t.kit.ctxOf c.image.fn, c.lin.pc, t.kit.conv.argRegs true, c.call.sym,
        c.call.args.map (t.kit.ctxOf c.image.fn).src, c.call.dsts, c.pat⟩
      c.argCode
  /-- Lin's call step matches `c.outcome` and `c.vals` -/
  linCall :
    LinCallStep c.setting c.lin
      { c.lin with
        pc := c.lin.pc + 1, vals := c.vals, mem := c.outcome.mem, world := c.outcome.world,
        calls := c.lin.calls + 1 }
      c.call.sym c.call.args c.call.dsts c.outcome c.vals
  /-- the callee returned meeting `ExitOk` with empty results -/
  exit :
    t.ExitOk c.mid (c.frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) c.retAddr
      (c.image.placement.symbolStack c.call.sym) (c.frameAt.hidden (t.frameOf c.image.fn))
      { c.outcome with results := [] } c.final
  /-- the callee kept the caller's frame -/
  kept : t.FrameKept c.frameAt (t.frameOf c.image.fn) c.mid c.final c.outcome.mem

/-- A hidden-result C call establishes agreement with Lin's next state with all destinations dead. -/
private theorem call_hidden_post {t : SelTarget} (laws : t.Laws) {c : CallPostCtx t}
    (req : CallHidPostReq t c) :
    t.pc c.final = c.retAddr ∧
      ∃ after,
        t.Straight [] c.final after ∧
          t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
            { c.lin with
              pc := c.lin.pc + 1, vals := c.vals, mem := c.outcome.mem, world := c.outcome.world,
              calls := c.lin.calls + 1 }
            after := by
  let ac : t.AroundCtx :=
    ⟨c.image.fn, c.frameAt, c.lin, c.call.dsts, c.mach, c.mid, c.final, c.final, c.outcome.mem⟩
  have around : Around ac :=
    ⟨req.agrees, req.pre, req.kept,
      ⟨[], (Writes.refl _).mono (List.nil_subset _) (List.nil_subset _), fun _ h =>
        absurd h List.not_mem_nil⟩,
      rfl, req.dstOk, fun _ hr => defs_saved laws ⟨_, List.mem_of_getElem? req.hget, hr⟩⟩
  refine
    ⟨req.exit.pc, c.final, .nil _,
      around.agrees_after laws ⟨req.exit.world, rfl, req.regions, fun loc live => ?_⟩⟩
  refine
    call_kept_live laws
      ⟨ac, c.image.instrs, c.call.sym, c.call.args, c.call.cCall, c.vals, c.outcome.results, loc,
        c.setting, around, req.ok, req.hget, req.clob, req.linCall.setVals, fun hd => ?_, live⟩
  exact
    Bool.false_ne_true
      ((req.hidOk.dead loc hd).symm.trans
        (liveAfterAt_of_succ
          ⟨req.hget, by simp only [StepAt.successors_next, List.mem_singleton], live⟩))

/-- Preconditions for the hidden-result branch of `call_pattern`. This is proof-only evidence. -/
private structure CallHidPatReq (t : SelTarget) (c : CallPatCtx t) (regs : List t.Reg) : Prop where
  /-- Lin takes a call step at `c.lin` -/
  at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach
  /-- the instruction at `c.lin.pc` is the call -/
  hget : c.image.fn.code[c.lin.pc]? = some (.call c.call.sym c.call.args c.call.dsts c.call.cCall)
  /-- `c.pat` sits at `patternStart` -/
  pAt :
    t.PatternAt c.image.fn c.image.instrs c.lin.pc
      (.call c.call.sym c.call.args c.call.dsts c.call.cCall) c.pat
  /-- the call took the hidden-result selection path with registers `regs` -/
  hcase :
    t.HiddenCallCase (t.kit.ctxOf c.image.fn) c.lin.pc c.call.sym
      (c.call.args.map (t.kit.ctxOf c.image.fn).src) c.call.dsts c.pat regs

/-- Parameters of the middle call step for a hidden-result C-call pattern. This is data. -/
private structure CallHidMidCtx (t : SelTarget) where
  /-- call pattern context -/
  patCtx : CallPatCtx t
  /-- argument registers for hidden-result calls -/
  regs : List t.Reg
  /-- machine state after pre-call argument placement -/
  mid : t.State
  /-- register argument move instructions -/
  argCode : List t.Instr
  /-- Lin call outcome -/
  outcome : CallOutcome t.wordBits
  /-- post-call Lin value map -/
  vals : Loc t.Reg → Word t.wordBits
  /-- junk words supplied to Lin -/
  junk : Nat → Loc t.Reg → Word t.wordBits

/-- Preconditions for the middle call step of a hidden-result C-call pattern. This is proof-only
evidence. -/
private structure CallHidMidReq (t : SelTarget) (m : CallHidMidCtx t) : Prop where
  /-- hidden-result call pattern preconditions hold -/
  req : CallHidPatReq t m.patCtx m.regs
  /-- `selectCallHidden` decomposed the pattern into `m.argCode` -/
  hidOk :
    SelectCallHiddenOk t
      ⟨t.kit.ctxOf m.patCtx.image.fn, m.patCtx.lin.pc, t.kit.conv.argRegs true, m.patCtx.call.sym,
        m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src, m.patCtx.call.dsts,
        m.patCtx.pat⟩
      m.argCode
  /-- Lin's call step matches `m.outcome` and `m.vals` -/
  linCall :
    LinCallStep
      (t.frameSetting m.patCtx.image.env m.patCtx.image.calls m.patCtx.image.fn m.patCtx.frameAt
        m.junk)
      m.patCtx.lin m.patCtx.lin' m.patCtx.call.sym m.patCtx.call.args m.patCtx.call.dsts m.outcome
      m.vals
  /-- arguments are placed in `m.mid` -/
  argsOut :
    CallArgsOut t
      ⟨m.patCtx.image.fn, m.patCtx.image.instrs, m.patCtx.frameAt, m.patCtx.lin, m.patCtx.mach,
        m.patCtx.call, m.argCode, t.kit.conv.argRegs true⟩
      m.mid
  /-- the call instruction sits after the argument prefix -/
  instr :
    m.patCtx.image.instrs[t.patternStart m.patCtx.image.fn m.patCtx.lin.pc +
          (t.kit.stackArgCode (t.kit.conv.argRegs true)
                (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
              m.argCode).length]? =
      some (t.kit.call m.patCtx.call.sym)
  /-- executable code remains placed at `m.mid` -/
  codeIn : t.CodeIn m.patCtx.image.env (t.mem m.mid) m.patCtx.image.placement.code
  /-- pre-call writes hold at the call instruction address -/
  pre :
    t.PreWrites m.patCtx.image.fn m.patCtx.frameAt m.patCtx.mach
      (t.withPc m.mid
        (codeAddr m.patCtx.image.placement m.patCtx.image.asm
          (t.patternStart m.patCtx.image.fn m.patCtx.lin.pc +
            (t.kit.stackArgCode (t.kit.conv.argRegs true)
                  (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
                m.argCode).length)
          t.wordBits))

/-- The middle call step of a hidden-result C-call pattern satisfies `AroundMiddleOut`. -/
private theorem call_hidden_middle {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {m : CallHidMidCtx t} (mr : CallHidMidReq t m) :
    ∃ steps final,
      t.AroundMiddleOut
        ⟨m.patCtx.image, m.patCtx.frameAt, m.patCtx.lin, m.patCtx.lin', m.patCtx.mach, m.mid,
          t.kit.stackArgCode (t.kit.conv.argRegs true)
              (m.patCtx.call.args.map (t.kit.ctxOf m.patCtx.image.fn).src) ++
            m.argCode,
          [], t.kit.call m.patCtx.call.sym⟩
        steps final := by
  let c := m.patCtx
  have hlin' := mr.linCall.linEq
  have placed := mr.req.at_.placed
  have agrees := mr.req.at_.at_.agrees
  have dstOk :=
    call_dsts_ok (c := c)
      ⟨placed.selected, agrees, mr.req.hget, mr.req.pAt.selected, mr.req.pAt.at_, mr.req.pAt.next⟩
  have regions :=
    placed.callees.keepsRegions c.call.sym (mem_callSyms (List.mem_of_getElem? mr.req.hget) rfl)
      c.lin.world (Lin.Operand.evalList c.lin.vals c.call.args) c.lin.mem m.outcome mr.linCall.call
  have isHid : c.image.fn.hiddenCalls.contains c.call.sym = true := mr.req.hcase.isHidden
  have argsMid :
    t.ArgsAt (c.image.fn.hiddenCalls.contains c.call.sym) m.mid c.frameAt.sp
      (Lin.Operand.evalList c.lin.vals c.call.args) := by
    rw [isHid]
    exact ⟨mr.argsOut.argsAt.1, mr.argsOut.argsAt.2⟩
  let preLen :=
    (t.kit.stackArgCode (t.kit.conv.argRegs true) (c.call.args.map (t.kit.ctxOf c.image.fn).src) ++
        m.argCode).length
  let callState :=
    t.withPc m.mid
      (codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc + preLen)
        t.wordBits)
  let rc : t.CallRunCtx :=
    ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, c.call.sym, c.call.args, c.call.dsts, c.call.cCall,
      t.patternStart c.image.fn c.lin.pc + preLen, callState, m.outcome⟩
  obtain ⟨steps, final, runOut⟩ :=
    hcall_runs laws patterns (c := rc)
      ⟨mr.req.at_, mr.req.hget,
        ⟨mr.instr, laws.pc_withPc _ _, by simpa [rc, callState, laws.mem_withPc] using mr.codeIn,
          agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, callState⟩) agrees mr.pre,
          argsMid.withPc laws (a := ⟨_, m.mid, _, _⟩) _⟩,
        mr.linCall.call⟩
      ⟨by simp [mr.req.hcase.hiddenArgs], isHid⟩
  refine
    ⟨steps, final, fun cost le => by
      simpa [SelImage.callCharge, mr.req.hget, Lin.Instr.callCharge] using runOut.stepsLe cost le,
      runOut.ran, runOut.within,
      runOut.res.imp
        (fun ⟨exit, kept⟩ =>
          let post :=
            call_hidden_post laws (c :=
              ⟨c.image, c.frameAt, c.lin, c.mach, callState, final, c.call, c.pat, m.argCode, [],
                m.outcome, m.vals,
                codeAddr c.image.placement c.image.asm
                  (t.patternStart c.image.fn c.lin.pc + preLen + 1) t.wordBits,
                t.frameSetting c.image.env c.image.calls c.image.fn c.frameAt m.junk⟩)
              ⟨select_ok placed.selected, mr.req.hget, agrees, dstOk, mr.pre, regions, rfl,
                mr.hidOk, by simpa [hlin'] using mr.linCall, exit, kept⟩
          ⟨post.1, by simpa [hlin'] using post.2⟩)
        (fun early =>
          early.extend
            (by
              rw [hlin']
              exact List.prefix_refl _))⟩

/-- The hidden-result C-call pattern simulates Lin's call step. -/
private theorem call_pattern_hidden {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : CallPatCtx t} {regs : List t.Reg} (req : CallHidPatReq t c regs) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  have placed := req.at_.placed
  have agrees := req.at_.at_.agrees
  obtain ⟨junk, hstep⟩ := req.at_.step
  have ok := select_ok placed.selected
  have hpatLen : c.pat.length ≤ t.kit.maxInstrLen c.image.fn :=
    t.kit.maxInstrLen_ge c.image.fn req.hget req.pAt.selected
  obtain ⟨outcome, vals, linCall⟩ :=
    lin_step_call (c := ⟨_, c.image.fn.code, c.lin, c.lin', c.call⟩) req.hget hstep
  have hregsEq := t.kit.conv.argRegs_hidden req.hcase.hiddenArgs
  subst hregsEq
  obtain ⟨argCode, hidOk⟩ :=
    selectCallHidden_ok (c :=
      ⟨t.kit.ctxOf c.image.fn, c.lin.pc, t.kit.conv.argRegs true, c.call.sym, _, c.call.dsts,
        c.pat⟩)
      req.hcase.selected
  obtain ⟨mid, argsOut⟩ :=
    call_args_run laws patterns (c :=
      ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.call, argCode,
        t.kit.conv.argRegs true⟩)
      ⟨ok, agrees, req.hget, laws.argRegs_nodup true, laws.argRegs_ok true, laws.argRegs_long true,
        hidOk.hargs⟩
  have patEq := hidOk.patEq
  have hlin' := linCall.linEq
  dsimp only at patEq hlin'
  have hat := req.pAt.at_
  have hnext := req.pAt.next
  rw [patEq] at hat hnext hpatLen
  exact
    around_done laws (c :=
      ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, mid,
        t.kit.stackArgCode (t.kit.conv.argRegs true)
            (c.call.args.map (t.kit.ctxOf c.image.fn).src) ++
          argCode,
        [], t.kit.call c.call.sym⟩)
      req.at_
      ⟨⟨hat, by
          dsimp only
          rw [hlin']
          exact hnext⟩,
        hpatLen, ⟨argsOut.straight, argsOut.pre⟩, fun instr codeIn pre =>
        call_hidden_middle laws patterns (m :=
          ⟨c, t.kit.conv.argRegs true, mid, argCode, outcome, vals, junk⟩)
          ⟨req, hidOk, linCall, argsOut, instr, codeIn, pre⟩⟩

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

/-- **The pattern of a call simulates Lin's step**: it places the arguments, calls, and moves the
results. A destination holds its result word, and every other location live after the call is a
callee-saved register, which the callee gives back, or a spill slot, which the callee keeps. -/
public theorem call_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.CallSite}
    (at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach)
    (hget : c.image.fn.code[c.lin.pc]? = some (.call c.sym c.args c.dsts c.cCall)) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  obtain ⟨pat, pAt⟩ :=
    pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) at_.placed.selected hget
  let cs : t.CallAtSite :=
    ⟨t.kit.ctxOf c.image.fn, c.lin.pc, c.sym, c.args.map (t.kit.ctxOf c.image.fn).src, c.dsts, pat⟩
  let pc : CallPatCtx t :=
    ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, ⟨c.sym, c.args, c.dsts, c.cCall⟩, pat⟩
  rcases selectCallAt_cases (cs := cs) pAt.selected with ⟨nh, hsel⟩ | ⟨regs, hcase⟩
  · exact call_pattern_ordinary laws patterns (c := pc) ⟨at_, hget, pAt, nh, hsel⟩
  · exact call_pattern_hidden laws patterns (c := pc) ⟨at_, hget, pAt, hcase⟩

end SelTarget

end Millipede.Backend

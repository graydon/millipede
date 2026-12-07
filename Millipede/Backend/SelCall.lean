module

public import Millipede.Backend.SelReturn

/-!
# The pattern of a call

`call_pattern` proves that the pattern of a Lin `call` simulates Lin's step on the machine. The
pattern stores the arguments past the argument registers to the outgoing words of the frame,
moves the others to the argument registers at once, calls the symbol, and moves the result words
to the destinations at once. `call_args_run` places the arguments, `call_runs` runs the call and
the callee with `Patterns.call_step` or `Patterns.ccall_step`, reaching the callee only through
`CalleesRealise`, and `call_results_run` moves the results.

What a call shares with a system call is here too: `around_done` runs a pattern made of code
before a call or a trap, the call or trap, and code after it, and `Around.agrees_after` gives
agreement with Lin after it when the call or trap keeps the frame (`FrameKept`).
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's step at a call or a system call -/

/-- Lin's step at a call or a system call of a placed selected function, from a machine state at
the start of the instruction's pattern that agrees with Lin's state. This is proof-only
evidence. -/
structure CallStepAt (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) 64) (mach : t.State) : Prop where
  /-- the function is selected, assembled and placed, and its callees realise their meanings -/
  placed : t.SelPlaced image
  /-- the machine is at the start of the pattern of Lin's next instruction and agrees with Lin -/
  at_ : t.AtPattern image frameAt lin mach
  /-- the call's stack holds the function's frame and its callees' stacks -/
  stack : t.stackNeed image.placement image.fn ≤ frameAt.top - frameAt.low
  /-- the call's stack starts at least the stack of a return address above zero -/
  low : t.retBytes ≤ frameAt.low
  /-- Lin steps from `lin` to `lin'`, with some junk words for the destroyed locations -/
  step : ∃ junk, Lin.step (t.frameSetting image.env image.calls image.fn frameAt junk)
    image.fn.code lin = some (.running lin')

/-- The machine answers Lin's step at a call or a system call: it runs `steps` steps from `mach`
to `mach'`, keeping the stack pointer in the call's stack, and reaches the start of the next
pattern in a state that agrees with Lin's state after the step, or ends the process at an `exit`
whose events begin Lin's. -/
def CallStepDone (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin' : Lin.State (Loc t.Reg) 64) (mach : t.State) (steps : Nat) (mach' : t.State) : Prop :=
  t.stepN image.env steps mach = some mach' ∧
    t.SpWithin image.env mach steps frameAt.low frameAt.top ∧
    (t.AtPattern image frameAt lin' mach' ∨
      t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach')

/-- An early exit stays one against an outcome whose events extend the outcome's. -/
theorem ExitedEarly.extend {t : SelTarget} {outcome outcome' : CallOutcome 64} {final : t.State}
    (exit : t.ExitedEarly outcome final) (world : outcome.world <+: outcome'.world) :
    t.ExitedEarly outcome' final :=
  ⟨exit.ended, exit.eventsPrefix.trans world, exit.lastExits⟩

/-- A run of the machine from `mach` to `mid`, running at the instruction of index `index` of the
placed selected code, with the stack pointer in the call's stack. This is proof-only evidence. -/
structure Reached (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (mach : t.State)
    (steps index : Nat) (mid : t.State) : Prop where
  /-- the machine runs from `mach` to `mid` -/
  ran : t.stepN image.env steps mach = some mid
  /-- the stack pointer stays in the call's stack -/
  within : t.SpWithin image.env mach steps frameAt.low frameAt.top
  /-- `mid` is at the instruction -/
  pc : t.pc mid = codeAddr image.placement image.asm index
  /-- the process is running -/
  running : t.exitStatus mid = none
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem mid) image.placement.code

/-- **The machine answers Lin's step** when a run reaches an instruction from which `stepCode`
runs to the start of the next pattern, in a state that agrees with Lin's state after the step. -/
theorem Reached.done {t : SelTarget} (laws : t.Laws) {image : t.SelImage} (placed : t.SelPlaced image)
    {frameAt : t.FrameAt} {lin' : Lin.State (Loc t.Reg) 64} {mach mid after : t.State}
    {steps index : Nat} (reached : t.Reached image frameAt mach steps index mid)
    (run : t.CodeStepsIn image.instrs frameAt.low frameAt.top index mid
      (t.patternStart image.fn lin'.pc) after)
    (agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin' after) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨more, hmore, within⟩ := run.machine laws (placed.placedIn reached.codeIn)
    reached.running agrees.spIn
  rw [← reached.pc, laws.withPc_pc] at hmore within
  exact ⟨steps + more, _, by rw [stepN_add, reached.ran, Option.bind_some]; exact hmore,
    reached.within.append reached.ran within,
    .inl ⟨((placed.placedIn reached.codeIn).of_kept (MemKept.of_stepN laws more hmore)).codeIn,
      agrees.withPc laws _, laws.pc_withPc _ _⟩⟩

/-- An index past every instruction of a function, where no location is live. -/
def pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
  (t.kit.ctxOf fn).live.before.length

/-- No location is live past the code. -/
theorem liveBefore_pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).live.liveBefore (t.pastCode fn) = [] := by
  simp [LiveInfo.liveBefore, pastCode]

/-! ## The frame across a call or a system call -/

/-- A caller-saved or scratch register is not callee-saved. -/
theorem not_callee {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (h : r ∈ t.kit.conv.callerSaved ∨ r ∈ t.kit.conv.scratch) : r ∉ t.kit.conv.calleeSaved :=
  fun callee => by
    have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
    exact h.elim (fun h => (laws.saved_ok r alloc.1 alloc.2).2 ⟨h, callee⟩) (alloc.2 ·)

/-- A callee-saved register an instruction writes is one the prologue saves. -/
theorem defs_saved {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (hget : fn.code[pc]? = some instr) {r : t.Reg}
    (mem : Loc.reg r ∈ defsOf instr) (callee : r ∈ t.kit.conv.calleeSaved) :
    r ∈ (t.frameOf fn).savedRegs := by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
    List.mem_append, List.mem_flatMap]
  refine ⟨by rw [laws.frameConv_calleeSaved]; exact callee, .inr ⟨instr, List.mem_of_getElem? hget, ?_⟩⟩
  cases instr <;> simp only [defsOf, List.mem_singleton, List.not_mem_nil] at mem <;>
    first
    | (subst mem; simp [instrWrittenRegs, locRegs])
    | exact List.mem_flatMap.mpr ⟨_, mem, by simp [locRegs]⟩

/-- A byte of the call's stack below the frame is hidden from Lin. -/
theorem FrameAt.below_hidden {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top) (low : frameAt.low ≤ a)
    (high : a < frameAt.sp.toNat) : frameAt.hidden frame a = true := by
  have := dataOffset_le frame
  have range : frameAt.inStack a = true := by simp [FrameAt.inStack, inRange]; omega
  simp only [FrameAt.hidden, range, ite_true]; simp [FrameAt.inData, inRange]; omega

/-- A change of the machine from `state` to `next` across a call or a trap that keeps what
agreement past the code needs: the stack pointer, the callee-saved registers, the regions, and every
hidden byte outside the stack below the frame, with the kept registers holding values, every byte
defined, the process running and Lin's memory `linMem` a view of the machine's. This is proof-only
evidence. -/
structure FrameKept (t : SelTarget) (frameAt : t.FrameAt) (frame : Frame t.Reg)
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
  hidden : ∀ a, frameAt.hidden frame a = true → (a < frameAt.low ∨ frameAt.sp.toNat ≤ a) →
    (t.mem next).bytes a = (t.mem state).bytes a
  /-- the regions are kept -/
  regions : (t.mem next).regions = (t.mem state).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- the process is running -/
  running : t.exitStatus next = none

/-- **Agreement past the code survives a change that keeps the frame**, with Lin's memory and
events those the change gives, when Lin's memory keeps its regions. -/
theorem Agrees.past {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {state next : t.State} {linMem : Memory} {world : World}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) (sameWorld : t.world next = world)
    (regions : linMem.regions = lin.mem.regions) :
    t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn, mem := linMem, world } next := by
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  have dl := dataOffset_le (t.frameOf fn)
  exact
    { live := fun loc h => by simp [liveBefore_pastCode] at h
      sp := kept.sp.trans agrees.sp
      mem := kept.view
      callerKept := fun a caller outside => by
        rw [kept.hidden a (FrameAt.callerHidden_hidden caller outside) (by
          simp [FrameAt.inStack, inRange] at outside; rw [ctxOf_frame] at frameTop; omega)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [kept.hidden a (FrameAt.savedArea_hidden inSaved frameTop low) (by
          simp [FrameAt.savedArea, inRange] at inSaved; omega)]
        exact agrees.savedKept a inSaved
      world := sameWorld
      running := kept.running
      frameTop := frameTop
      stackWritable := ⟨low, by
        rw [(access_of_regions kept.regions _ _).2]; exact agrees.stackWritable.2⟩
      noWrap := agrees.noWrap
      defined := kept.defined
      regions := kept.regions.trans agrees.regions
      aligned := agrees.aligned
      keptDefined := fun r hr => kept.defRegs r hr (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [kept.callee r callee]; exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h => agrees.leaveView a (by
        simpa [leaveFrame, Memory.readable, regions] using h)
      entered := agrees.entered }

/-- A frame word below the data block reads the same across a change that keeps the frame. -/
theorem FrameKept.slot {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {state next : t.State} {linMem : Memory}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) {o : Nat}
    (below : o + 8 ≤ (t.frameOf fn).dataOffset) :
    t.spotValue next (.slot o) = t.spotValue state (.slot o) := by
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := agrees.frameTop
  have := (frame_words (t.frameOf fn)).2.2.2
  have := agrees.noWrap
  simp only [spotValue, kept.sp, agrees.sp, Option.bind_some, wordAt,
    wordAt_addr _ (show frameAt.sp.toNat + o < 2 ^ 64 by omega)]
  exact load8_congr kept.regions (fun i lt => kept.hidden _ (FrameAt.private_byte
      (frame := t.frameOf fn) (w := frameAt.sp.toNat + o) ⟨by omega, by omega⟩ (by omega)
      (by omega) frameTop agrees.stackWritable.1).2.1 (by omega))
    (fun i _ => by rw [kept.defined, agrees.defined])

/-- The code before a call or a trap, from `mach` to `mid`, writes no callee-saved register and
only words of the frame below the spill slots, and keeps the stack pointer. -/
def PreWrites (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt) (mach mid : t.State) :
    Prop :=
  ∃ regs words, t.Writes regs words mach mid ∧ t.regs mid t.sp = t.regs mach t.sp ∧
    (∀ r ∈ regs, r ∉ t.kit.conv.calleeSaved) ∧
    ∀ w ∈ words, frameAt.sp.toNat ≤ w ∧ w + 8 ≤ frameAt.sp.toNat + (t.frameOf fn).spillOffset 0

/-- **The state before a call or a trap agrees with Lin but for the locations**, which Lin's state
past the code does not hold. -/
theorem agrees_at_call {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {mach mid : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) (pre : t.PreWrites fn frameAt mach mid) :
    t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn } mid := by
  obtain ⟨regs, words, writes, sp, notCallee, below⟩ := pre
  exact agrees.of_writes ⟨⟨regs, words, writes, fun r hr callee => absurd callee (notCallee r hr),
    fun w hw => ⟨(below w hw).1, by
      have := (below w hw).2; simp only [ctxOf_frame, Frame.spillOffset, Frame.dataOffset,
        roundUp16] at this ⊢; omega⟩⟩, sp⟩
    ⟨rfl, rfl⟩ fun loc h => by simp [liveBefore_pastCode] at h

/-- A word the spot of a location of `dsts` names is the spill slot of one of them. -/
theorem mem_spotWords {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {base : BitVec 64}
    {dsts : List (Loc t.Reg)} {w : Nat}
    (hw : w ∈ (dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords base)) :
    ∃ n, Loc.stack n ∈ dsts ∧ w = base.toNat + (t.frameOf fn).spillOffset n := by
  obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  cases l with
  | reg _ => simp [SelCtx.spot, spotWords] at hw
  | stack n => simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; exact ⟨n, hl, hw⟩

/-- A run around a call or a trap from a state `mach` that agrees with Lin: the code before it
writes as `PreWrites` says up to `mid`, the call or trap keeps the frame up to `final` with Lin's
memory `linMem`, and the code after it writes the spots of the destinations `dsts`, which are
locations selection accepts, and no other callee-saved register, up to `after`. This is
proof-only evidence. -/
structure Around (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (dsts : List (Loc t.Reg)) (mach mid final after : t.State)
    (linMem : Memory) : Prop where
  /-- the state before agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach
  /-- the code before the call or trap -/
  pre : t.PreWrites fn frameAt mach mid
  /-- the call or trap keeps the frame -/
  kept : t.FrameKept frameAt (t.frameOf fn) mid final linMem
  /-- the code after it writes the destinations, and no other callee-saved register -/
  post : ∃ regs, t.Writes regs ((dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords frameAt.sp))
    final after ∧ ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ dsts
  /-- the code after it keeps the stack pointer -/
  sp : t.regs after t.sp = t.regs final t.sp
  /-- the destinations are locations selection accepts -/
  dstsOk : ∀ loc ∈ dsts, t.kit.locOk fn loc = true
  /-- a callee-saved register among them is one the prologue saves -/
  dstsSaved : ∀ r, Loc.reg r ∈ dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf fn).savedRegs

namespace Around

variable {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
  {lin : Lin.State (Loc t.Reg) 64} {dsts : List (Loc t.Reg)} {mach mid final after : t.State}
  {linMem : Memory}

/-- A callee-saved register that is no destination holds after the run what it held before. -/
theorem reg (around : t.Around fn frameAt lin dsts mach mid final after linMem) {r : t.Reg}
    (callee : r ∈ t.kit.conv.calleeSaved) (notDst : Loc.reg r ∉ dsts) :
    t.regs after r = t.regs mach r := by
  obtain ⟨regs, _, writes, _, notCallee, _⟩ := around.pre
  obtain ⟨post, postWrites, postIn⟩ := around.post
  rw [postWrites.regs r fun h => notDst (postIn r h callee), around.kept.callee r callee,
    writes.regs r fun h => notCallee r h callee]

/-- A spill slot that is no destination holds after the run what it held before. -/
theorem slot (around : t.Around fn frameAt lin dsts mach mid final after linMem)
    {n : Nat} (notDst : Loc.stack n ∉ dsts) (hn : n < (t.frameOf fn).spillSlots) :
    t.spotValue after (.slot ((t.frameOf fn).spillOffset n)) =
      t.spotValue mach (.slot ((t.frameOf fn).spillOffset n)) := by
  obtain ⟨regs, words, pre, preSp, -, preWords⟩ := around.pre
  obtain ⟨post, postWrites, -⟩ := around.post
  have agrees := around.agrees
  have spMid := (agrees_at_call agrees around.pre).sp
  have fw := frame_words (t.frameOf fn)
  have below := (t.frameOf fn).spill_below_data n hn
  have := agrees.frameTop; have := agrees.noWrap
  have fits : frameAt.sp.toNat + (t.frameOf fn).spillOffset n < 2 ^ 64 := by
    simp only [ctxOf_frame] at *; omega
  rw [postWrites.slot_apart (around.sp.trans (around.kept.sp.trans spMid))
      (around.kept.sp.trans spMid) around.kept.defined fun w hw => ?_,
    around.kept.slot (agrees_at_call agrees around.pre) below,
    pre.slot_apart (preSp.trans agrees.sp) agrees.sp agrees.defined fun w hw => ?_]
  · have := preWords w hw
    rw [wordAt_addr _ fits]; simp only [Frame.spillOffset] at this ⊢; omega
  · obtain ⟨n', hn', rfl⟩ := mem_spotWords hw
    have := fw.2.1 n n' fun e => notDst (e ▸ hn')
    rw [wordAt_addr _ fits]; omega

/-- **Agreement after a call or a system call.** Lin's state after it, with the memory and the
events the call gives, agrees with the state after the run when every location live in it holds
its word there. -/
theorem agrees_after (laws : t.Laws)
    (around : t.Around fn frameAt lin dsts mach mid final after linMem)
    {lin' : Lin.State (Loc t.Reg) 64} (world : t.world final = lin'.world) (mem : lin'.mem = linMem)
    (regions : linMem.regions = lin.mem.regions)
    (live : ∀ loc, ((t.kit.ctxOf fn).live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
      t.spotValue after ((t.kit.ctxOf fn).spot loc) = some (lin'.vals loc)) :
    t.Agrees (t.kit.ctxOf fn) frameAt lin' after := by
  obtain ⟨regs, post, postIn⟩ := around.post
  have back := (agrees_at_call around.agrees around.pre).past around.kept world regions
  have := (frame_words (t.frameOf fn)).2.2.2
  refine back.of_writes ⟨⟨regs, _, post, fun r hr callee =>
    .inl (around.dstsSaved r (postIn r hr callee) callee), fun w hw => ?_⟩, around.sp⟩ ⟨mem, rfl⟩
    live
  obtain ⟨n, hn, rfl⟩ := mem_spotWords hw
  have := ((locOk_spot laws (around.dstsOk _ hn)).2.2 n rfl).2
  exact ⟨by omega, by rw [ctxOf_frame]; omega⟩

end Around

/-- What code writes it writes whatever the next address is set to after it. -/
theorem Writes.withPc {t : SelTarget} (laws : t.Laws) {regs : List t.Reg} {words : List Nat}
    {state next : t.State} (writes : t.Writes regs words state next) (addr : BitVec 64) :
    t.Writes regs words state (t.withPc next addr) := by
  refine ⟨⟨fun r h => ?_, fun r h => ?_, ?_, ?_⟩, fun a h => ?_, ?_, fun h a => ?_⟩ <;>
    simp only [laws.regs_withPc, laws.world_withPc, laws.exitStatus_withPc, laws.mem_withPc,
      laws.undef_withPc]
  · exact writes.regs r h
  · exact writes.defRegs r h
  · exact writes.world
  · exact writes.exitStatus
  · exact writes.bytes a h
  · exact writes.regions
  · exact writes.defined h a

/-- Code that writes as `PreWrites` says does so whatever the next address is set to after it. -/
theorem PreWrites.withPc {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {mach mid : t.State} (pre : t.PreWrites fn frameAt mach mid)
    (addr : BitVec 64) : t.PreWrites fn frameAt mach (t.withPc mid addr) := by
  obtain ⟨regs, words, writes, sp, rest⟩ := pre
  exact ⟨regs, words, writes.withPc laws addr, by rw [laws.regs_withPc]; exact sp, rest⟩

/-- **A pattern around a call or a trap answers Lin's step.** The pattern is code before the call
or trap, which runs straight from the pattern's start to `mid` writing as `PreWrites` says, the call
or trap, and code after it. When from `mid` at the call or trap the machine runs to the code after, which runs straight to
a state that agrees with Lin's state after the step, or ends the process, the machine answers
Lin's step. -/
theorem around_done {t : SelTarget} (laws : t.Laws) {image : t.SelImage} {frameAt : t.FrameAt}
    {lin lin' : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {pre post : List t.Instr} {instr : t.Instr}
    {mid : t.State}
    (shape : PieceAt image.instrs (pre ++ instr :: post) (t.patternStart image.fn lin.pc) ∧
      t.patternStart image.fn lin'.pc =
        t.patternStart image.fn lin.pc + (pre ++ instr :: post).length)
    (runPre : t.Straight pre mach mid ∧ t.PreWrites image.fn frameAt mach mid)
    (middle : image.instrs[t.patternStart image.fn lin.pc + pre.length]? = some instr →
      t.CodeIn image.env (t.mem mid) image.placement.code →
      t.PreWrites image.fn frameAt mach (t.withPc mid (codeAddr image.placement image.asm
        (t.patternStart image.fn lin.pc + pre.length))) →
      ∃ steps final, t.stepN image.env steps (t.withPc mid (codeAddr image.placement image.asm
          (t.patternStart image.fn lin.pc + pre.length))) = some final ∧
        t.SpWithin image.env (t.withPc mid (codeAddr image.placement image.asm
          (t.patternStart image.fn lin.pc + pre.length))) steps frameAt.low frameAt.top ∧
        ((t.pc final = codeAddr image.placement image.asm
            (t.patternStart image.fn lin.pc + pre.length + 1) ∧
          ∃ after, t.Straight post final after ∧ t.Agrees (t.kit.ctxOf image.fn) frameAt lin' after) ∨
        t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } final)) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  have agrees := at_.at_.agrees
  have placedIn := at_.placed.placedIn at_.at_.codeIn
  have pieces := PieceAt.append shape.1
  obtain ⟨runPre, pre⟩ := runPre
  obtain ⟨first, hfirst, withinFirst⟩ := (runPre.codeSteps pieces.1 agrees.spIn).machine laws
    placedIn agrees.running (agrees.spIn.of_sp runPre.sp)
  rw [show codeAddr image.placement image.asm (t.patternStart image.fn lin.pc) = t.pc mach from
    at_.at_.pc.symm, laws.withPc_pc] at hfirst withinFirst
  have codeIn := (placedIn.of_kept (MemKept.of_stepN laws first hfirst)).codeIn
  rw [laws.mem_withPc] at codeIn
  obtain ⟨steps, final, run, within, done⟩ := middle (pieces.2 0 (by simp)) codeIn
    (pre.withPc laws _)
  have ran : t.stepN image.env (first + steps) mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]; exact run
  have within := withinFirst.append hfirst within
  rcases done with ⟨pc, after, runPost, agrees'⟩ | early
  · have running := (runPost.exitStatus laws).symm.trans agrees'.running
    refine Reached.done laws at_.placed ⟨ran, within, pc, running,
      (placedIn.of_kept (MemKept.of_stepN laws _ ran)).codeIn⟩ ?_ agrees'
    have := runPost.codeSteps (PieceAt.append (first := [instr]) pieces.2).2
      (agrees'.spIn.of_sp runPost.sp.symm)
    rw [shape.2]; simpa [Nat.add_assoc, Nat.add_comm post.length 1] using this
  · exact ⟨_, _, ran, within, .inr early⟩

/-! ## The moves of a call -/

/-- What Lin's step at a call does: the call environment gives an outcome, the destinations take
its result words over the words a call keeps or the junk words of the call, and the memory and the
events are the outcome's. -/
theorem lin_step_call {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {lin lin' : Lin.State L 64} {sym : String}
    {args : List (Lin.Operand L)} {dsts : List L} (hget : code[lin.pc]? = some (.call sym args dsts))
    (h : Lin.step setting code lin = some (.running lin')) :
    ∃ outcome vals, setting.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem =
        some outcome ∧
      Lin.setVals (fun l => if setting.clobbered l then setting.junk (lin.calls + 1) l
        else lin.vals l) dsts outcome.results = some vals ∧
      lin' = { lin with pc := lin.pc + 1, vals, mem := outcome.mem, world := outcome.world,
                        calls := lin.calls + 1 } := by
  simp only [Lin.step, hget] at h
  split at h; · cases h
  simp only [Option.map_eq_some_iff, Lin.Config.running.injEq] at h
  obtain ⟨vals, hvals, rfl⟩ := h
  exact ⟨_, vals, by assumption, hvals, rfl⟩

/-- Liveness that passes the check at a call has no location of `clobbered` live after the call
unless the call writes it. -/
theorem faultAt_call {info : LiveInfo} {clobbered : List Nat} {pc : Nat} {sym : String}
    {args : List (Lin.Operand Nat)} {dsts : List Nat}
    (h : info.faultAt clobbered pc (.call sym args dsts) = none) :
    (info.liveAfter pc (.call sym args dsts)).any
      (fun l => clobbered.contains l && !dsts.contains l) = false := by
  revert h
  simp only [LiveInfo.faultAt]
  cases (info.liveAfter pc (.call sym args dsts)).any (fun l => clobbered.contains l && !dsts.contains l)
  · simp
  · intro h; split at h; · cases h
    split at h <;> simp at h

/-- **What is live after a call.** A location live after a call is one of its destinations, or it
was live before the call and is not a caller-saved register, which the liveness check refuses. -/
theorem live_after_call {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {pc : Nat} {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) {loc : Loc t.Reg}
    (live : ((t.kit.ctxOf fn).live.liveBefore (pc + 1)).contains (t.kit.locIndex loc) = true) :
    loc ∈ dsts ∨ (((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true ∧
      ∀ r, loc = .reg r → r ∉ t.kit.conv.callerSaved) := by
  have succ : pc + 1 ∈ successors (t.kit.ctxOf fn).live.code pc
      (instrIndex t.kit.locIndex (.call sym args dsts)) := by simp [instrIndex, successors]
  rcases (liveAt laws ok hget).after (pc + 1) succ loc live with hdef | hbefore
  · exact .inl (by simpa [defsOf] using hdef)
  by_cases hd : loc ∈ dsts
  · exact .inl hd
  refine .inr ⟨hbefore, fun r hr hcaller => hd ?_⟩
  subst hr
  -- the liveness check refuses a caller-saved register live after the call and not written by it
  have noKill := faultAt_call (faultAt_of_check ok.live (pc := pc)
    (instr := instrIndex t.kit.locIndex (.call sym args dsts)) (by simp [ctxOf_live_code, hget]))
  simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false] at noKill
  have := noKill (t.kit.locIndex (.reg r))
    (List.mem_flatMap.mpr ⟨pc + 1, by simp [successors], List.contains_iff_mem.mp live⟩)
    (List.contains_iff_mem.mpr (List.mem_map_of_mem hcaller))
  exact (contains_map_locIndex laws).mp this

/-- The spot of a location selection accepts: an allocatable register, or a spill slot at a
multiple of eight above the outgoing words and the save slots and below the data block. -/
theorem spot_of_locOk {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {loc : Loc t.Reg}
    (ok : t.kit.locOk fn loc = true) :
    (∀ r, (t.kit.ctxOf fn).spot loc = .reg r → loc = .reg r ∧ r ∈ t.kit.conv.allocatable) ∧
    ∀ o, (t.kit.ctxOf fn).spot loc = .slot o → ∃ n, loc = .stack n ∧ o % 8 = 0 ∧
      8 * (t.frameOf fn).outArgWords + 8 * (t.frameOf fn).saveSlots ≤ o ∧
      o + 8 ≤ (t.frameOf fn).dataOffset := by
  cases loc with
  | reg r =>
    refine ⟨fun r' e => ?_, fun o e => (by cases e)⟩
    simp only [SelCtx.spot, Spot.reg.injEq] at e; subst e; exact ⟨rfl, by simpa [SelKit.locOk] using ok⟩
  | stack n =>
    refine ⟨fun r e => (by cases e), fun o e => ?_⟩
    simp only [SelCtx.spot, Spot.slot.injEq] at e; subst e
    exact ⟨n, rfl, by simp only [ctxOf_frame, Frame.spillOffset]; omega,
      by simp only [ctxOf_frame, Frame.spillOffset]; omega, ((locOk_spot laws ok).2.2 n rfl).2⟩

/-- **Spots of moves around a call are apart**: the temporary, the spots of locations selection
accepts, and further allocatable registers and frame words at multiples of eight below the data
block. -/
theorem SpotsApart.of_locs {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {base : BitVec 64} {locs : List (Loc t.Reg)} {extra known : List (Spot t.Reg)}
    (noWrap : base.toNat + (t.frameOf fn).stackBytes < 2 ^ 64)
    (ok : ∀ l ∈ locs, t.kit.locOk fn l = true)
    (regs : ∀ r, Spot.reg r ∈ extra → r ∈ t.kit.conv.allocatable)
    (slots : ∀ o, Spot.slot o ∈ extra → o % 8 = 0 ∧ o + 8 ≤ (t.frameOf fn).dataOffset) :
    t.SpotsApart ⟨base, (t.frameOf fn).stackBytes,
      .reg t.kit.temp :: (locs.map (t.kit.ctxOf fn).spot ++ extra), known⟩ := by
  have := (frame_words (t.frameOf fn)).2.2.2
  have slot : ∀ o, Spot.slot o ∈ (.reg t.kit.temp :: (locs.map (t.kit.ctxOf fn).spot ++ extra) :
      List (Spot t.Reg)) → o % 8 = 0 ∧ o + 8 ≤ (t.frameOf fn).stackBytes := fun o ho => by
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨l, hl, e⟩ | ho
    · obtain ⟨_, -, h8, -, hle⟩ := (spot_of_locOk laws (ok l hl)).2 o e; exact ⟨h8, by omega⟩
    · have := slots o ho; omega
  refine ⟨fun r hr => ?_, fun o o' ho ho' ne _ => ?_⟩
  · simp only [List.mem_cons, Spot.reg.injEq, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | ⟨l, hl, e⟩ | hr
    · exact .inr rfl
    · exact .inl (laws.allocatable_ok r ((spot_of_locOk laws (ok l hl)).1 r e).2).2
    · exact .inl (laws.allocatable_ok r (regs r hr)).2
  · dsimp only at *
    have := slot o ho; have := slot o' ho'
    rw [wordAt_addr _ (by omega)]; omega

/-- Moves none of which reads a destination of another, with distinct destinations, leave each
destination holding its source's word and every other spot as it was. -/
theorem execMoves_apart {S : Type} [DecidableEq S] (store : S → BitVec 64) :
    ∀ (seq : List (Move S)), (∀ m ∈ seq, ∀ m' ∈ seq, m.src.reads m'.dst = false) →
      (seq.map (·.dst)).Nodup →
      (∀ m ∈ seq, execMoves store seq m.dst = m.src.eval store) ∧
        ∀ s, s ∉ seq.map (·.dst) → execMoves store seq s = store s
  | [], _, _ => ⟨by simp, fun _ _ => rfl⟩
  | m :: rest, noReads, nodup => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨restDsts, restOthers⟩ := execMoves_apart (m.exec store) rest
      (fun a ha b hb => noReads a (by simp [ha]) b (by simp [hb])) nodup.2
    have unread : ∀ a ∈ rest, a.src.eval (m.exec store) = a.src.eval store := fun a ha =>
      Src.eval_set store m.dst _ a.src (noReads a (by simp [ha]) m (by simp))
    refine ⟨fun a ha => ?_, fun s hs => ?_⟩
    · simp only [execMoves, List.foldl_cons] at restDsts restOthers ⊢
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [restOthers _ nodup.1]; simp [Move.exec]
      · rw [restDsts a ha, unread a ha]
    · simp only [execMoves, List.foldl_cons, List.map_cons, List.mem_cons, not_or] at restOthers hs ⊢
      rw [restOthers s hs.2]; simp [Move.exec, hs.1]

/-- Every source of a sequence of moves is known when every source is among `known`. -/
theorem SpotsKnown.of_all {S : Type} :
    ∀ (seq : List (Move S)) (known : List S), (∀ m ∈ seq, ∀ s, m.src = .loc s → s ∈ known) →
      SpotsKnown known seq
  | [], _, _ => trivial
  | m :: rest, known, all =>
    ⟨all m (by simp), SpotsKnown.of_all rest _ fun m' hm s hs =>
      List.mem_cons_of_mem _ (all m' (by simp [hm]) s hs)⟩

/-- A move of sources to registers moves the source of an index to the register of that index. -/
theorem mem_regMoves {R : Type} {regs : List R} {srcs : List (Src (Spot R))} {m : Move (Spot R)} :
    m ∈ regMoves regs srcs ↔
      ∃ i, ∃ (h : i < regs.length) (h' : i < srcs.length), m = { dst := .reg regs[i], src := srcs[i] } := by
  refine ⟨fun hm => ?_, fun ⟨i, h, h', e⟩ => e ▸ List.mem_map.mpr
    ⟨(regs[i], srcs[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩⟩
  obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, Nat.lt_min] at hi
  exact ⟨i, hi.1, hi.2, by rw [← e.1, ← e.2]⟩

/-! ## The arguments -/

/-- The moves of the arguments past the argument registers to the outgoing words of the frame. -/
def stackMoves (t : SelTarget) (srcs : List (Src (Spot t.Reg))) : List (Move (Spot t.Reg)) :=
  ((srcs.drop t.kit.conv.args.length).zipIdx).map fun (src, i) => { dst := .slot (8 * i), src }

/-- There is a stack move for each argument past the argument registers. -/
theorem stackMoves_length (t : SelTarget) (srcs : List (Src (Spot t.Reg))) :
    (t.stackMoves srcs).length = srcs.length - t.kit.conv.args.length := by
  simp [stackMoves]

/-- Stack move `i` stores the argument of index `i` past the argument registers to word `i`. -/
theorem stackMoves_getElem (t : SelTarget) (srcs : List (Src (Spot t.Reg))) (i : Nat)
    (h : i < (t.stackMoves srcs).length) :
    (t.stackMoves srcs)[i] = ⟨.slot (8 * i),
      srcs[t.kit.conv.args.length + i]'(by rw [stackMoves_length] at h; omega)⟩ := by
  simp [stackMoves, List.getElem_zipIdx]

/-- A stack move stores an argument to an outgoing word. -/
theorem mem_stackMoves {t : SelTarget} {srcs : List (Src (Spot t.Reg))} {m : Move (Spot t.Reg)}
    (hm : m ∈ t.stackMoves srcs) :
    ∃ i, i < srcs.length - t.kit.conv.args.length ∧ m.dst = .slot (8 * i) ∧ m.src ∈ srcs := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hm
  rw [stackMoves_getElem]
  exact ⟨i, by rw [stackMoves_length] at h; exact h, rfl, List.getElem_mem _⟩

/-- The outgoing words of a call fit in the frame's outgoing area. -/
theorem outArgWords_le {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {sym : String} {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) :
    args.length - t.kit.conv.args.length ≤ (t.frameOf fn).outArgWords ∧
      8 * (t.frameOf fn).outArgWords ≤ (t.frameOf fn).dataOffset := by
  refine ⟨?_, by simp only [Frame.dataOffset, roundUp16]; omega⟩
  rw [← laws.frameConv_argRegCount]
  exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)

/-- **The arguments of a call are placed.** From a state that agrees with Lin at a call, the stores
of the stack arguments and the parallel move of the register arguments leave every argument word
where the convention puts it, writing only argument and scratch registers and outgoing words. The
stores read only Lin's locations, which no store writes, and the parallel move writes no word. -/
theorem call_args_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[lin.pc]? = some (.call sym args dsts)) {argCode : List t.Instr}
    (hcode : t.kit.parallelMove t.kit.temp
      (regMoves t.kit.conv.args (args.map (t.kit.ctxOf fn).src)) = .ok argCode) :
    ∃ mid, t.Straight (t.kit.stackArgCode (args.map (t.kit.ctxOf fn).src) ++ argCode) mach mid ∧
      t.ArgsAt mid frameAt.sp (Lin.Operand.evalList lin.vals args) ∧
      t.PreWrites fn frameAt mach mid := by
  let ctx := t.kit.ctxOf fn
  let srcs := args.map ctx.src
  let uses := usesOf (Lin.Instr.call sym args dsts)
  let known := uses.map ctx.spot
  let outs : List (Spot t.Reg) :=
    (List.range (args.length - t.kit.conv.args.length)).map fun i => Spot.slot (8 * i)
  have reads := (liveAt laws ok hget).reads
  have usesOk : ∀ l ∈ uses, t.kit.locOk fn l = true := fun l hl => live_locOk laws ok (reads l hl)
  have srcsLen : srcs.length = args.length := by simp [srcs]
  have outsEq : (t.stackMoves srcs).map (·.dst) = outs :=
    List.ext_getElem (by simp [stackMoves_length, outs, srcsLen]) fun i h h' => by
      simp [stackMoves_getElem, outs]
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws hget
  have dataLe := (frame_words (t.frameOf fn)).2.2.2
  have body := agrees.inBody
  have outAt : ∀ s ∈ outs, ∃ i, i < args.length - t.kit.conv.args.length ∧ s = .slot (8 * i) := by
    intro s hs; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs; exact ⟨i, List.mem_range.mp hi, rfl⟩
  -- the spots of Lin's locations lie above the outgoing words
  have knownNotOut : ∀ s ∈ known, s ∉ outs := by
    intro s hs hout
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, lt, e⟩ := outAt _ hout
    obtain ⟨_, -, -, above, -⟩ := (spot_of_locOk laws (usesOk l hl)).2 _ e
    omega
  -- the words Lin's arguments hold
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue mach s).getD 0
  have argAt : ∀ a ∈ args, (ctx.src a).eval store = a.eval lin.vals ∧
      ∀ s, ctx.src a = .loc s → s ∈ known := by
    intro a ha
    have used : ∀ l, a = .loc l → l ∈ uses := fun l e =>
      List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
    cases a with
    | imm _ => exact ⟨rfl, fun _ e => by cases e⟩
    | loc l =>
      refine ⟨by simp [store, ctx, Src.eval, SelCtx.src, Lin.Operand.eval,
        agrees.live l (reads l (used l rfl))], fun s e => ?_⟩
      cases e; exact List.mem_map_of_mem (used l rfl)
  have srcKnown : ∀ src ∈ srcs, ∀ s, src = .loc s → s ∈ known := fun src hsrc s e => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsrc
    exact (argAt a ha).2 s e
  have srcEq : ∀ i (h : i < srcs.length), srcs[i].eval store = (Lin.Operand.evalList lin.vals args)[i]'
      (by simpa [Lin.Operand.evalList, srcsLen] using h) := fun i h => by
    simp [srcs, (argAt _ (List.getElem_mem _)).1, Lin.Operand.evalList]
  -- the spots the moves name are apart
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (known ++ (outs ++ t.kit.conv.args.map Spot.reg))
      known := known }
  have apart : t.SpotsApart place := SpotsApart.of_locs laws body.noWrap usesOk
    (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨i, -, e⟩ := outAt _ hr; cases e
      · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact (laws.args_ok r hr').1)
    (fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨i, lt, e⟩ := outAt _ ho; cases e; exact ⟨by omega, by omega⟩
      · obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e)
  have knownIn : ∀ s ∈ place.known, s ∈ place.spots := fun s hs =>
    List.mem_cons_of_mem _ (List.mem_append_left _ hs)
  -- the stack arguments, which read only Lin's locations
  obtain ⟨mid1, run1, holds1, regs1, writes1, which1⟩ := movesCode_runs (laws.moveLaws patterns) place
    (t.stackMoves srcs) mach store
    { apart := apart
      knownIn := knownIn
      body := body
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (outsEq ▸ List.mem_map_of_mem hm)))
      dstOk := fun m hm => by
        obtain ⟨i, lt, e, -⟩ := mem_stackMoves hm
        rw [e]; show 8 * i + 8 ≤ (t.frameOf fn).stackBytes; rw [srcsLen] at lt; omega
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        simp [store, ctx, agrees.live l (reads l hl)] }
    (SpotsKnown.of_all _ _ fun m hm s e => let ⟨_, _, _, hsrc⟩ := mem_stackMoves hm; srcKnown _ hsrc s e)
  have noReads : ∀ m ∈ t.stackMoves srcs, ∀ m' ∈ t.stackMoves srcs, m.src.reads m'.dst = false :=
    fun m hm m' hm' => Bool.eq_false_iff.mpr fun h => let ⟨_, _, _, hsrc⟩ := mem_stackMoves hm
      knownNotOut _ (srcKnown _ hsrc _ ((Src.reads_iff _ _).mp h))
      (outsEq ▸ List.mem_map_of_mem (f := (·.dst)) hm')
  obtain ⟨stackDone, stackOthers⟩ := execMoves_apart store _ noReads (by
    rw [outsEq]; exact List.Pairwise.map _ (fun a b h e => h (by simp at e; omega)) List.nodup_range)
  -- the register arguments, from spots the stores kept
  obtain ⟨mid, run2, done2⟩ := parallelMove_runs (laws.moveLaws patterns) place
    (regMoves t.kit.conv.args srcs)
    { tempIn := List.mem_cons_self ..
      distinct := by
        simpa [regMoves, Function.comp_def, List.Nodup] using
          List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e)) (nodup_zip_fst laws.args_nodup srcs)
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves.mp hm
        exact (laws.allocatable_ok _ (laws.args_ok _ (List.getElem_mem h)).1).2
          (by rw [Spot.reg.inj e]; exact laws.temp_scratch)
      srcsKnown := fun m hm s e => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves.mp hm
        exact srcKnown _ (List.getElem_mem h') s e }
    (state := mid1) (store := store)
    { apart := apart
      knownIn := knownIn
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves.mp hm
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem (List.getElem_mem h))))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves.mp hm
        exact .inl (laws.args_ok _ (List.getElem_mem h)).1
      holds := fun s hs => by
        rw [holds1 s (List.mem_append_left _ hs),
          stackOthers s fun h => knownNotOut s hs (outsEq ▸ h)]
      body := body.of_writes writes1 run1.sp }
    hcode
  obtain ⟨regs2, writes2, which2⟩ := done2.writes
  rw [show ((regMoves t.kit.conv.args srcs).map (·.dst)).flatMap (t.spotWords frameAt.sp) = [] by
    simp only [regMoves, List.map_map, List.flatMap_map, List.flatMap_eq_nil_iff]; intro _ _; rfl]
    at writes2
  have sp1 : t.regs mid1 t.sp = some frameAt.sp := run1.sp.trans agrees.sp
  have spMid : t.regs mid t.sp = some frameAt.sp := run2.sp.trans sp1
  refine ⟨mid, by
      rw [show t.kit.stackArgCode srcs = t.kit.movesCode (t.stackMoves srcs) by
        simp [SelKit.stackArgCode, MoveKit.movesCode, stackMoves, List.flatMap_map]]
      exact run1.append run2,
    ⟨fun i h h' => ?_, fun i h above => ?_⟩, ?_⟩
  · -- the first words are in the argument registers
    simp only [Lin.Operand.evalList, List.length_map] at h'
    have := done2.dsts _ (mem_regMoves.mpr ⟨i, h, by rw [srcsLen]; exact h', rfl⟩)
    simp only [spotValue] at this
    rw [this, srcEq]
  · -- the other words are in the outgoing words, which the parallel move does not write
    simp only [Lin.Operand.evalList, List.length_map] at h
    have lt : i - t.kit.conv.args.length < (t.stackMoves srcs).length := by
      rw [stackMoves_length, srcsLen]; omega
    have stored := holds1 _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem lt)))
    rw [stackDone _ (List.getElem_mem lt), stackMoves_getElem] at stored
    simp only [Nat.add_sub_cancel' above, srcEq] at stored
    have kept := writes2.slot_apart spMid sp1 (writes1.defined agrees.defined)
      (offset := 8 * (i - t.kit.conv.args.length)) (by simp)
    simp only [spotValue, spMid, sp1, Option.bind_some] at kept stored
    rw [kept, stored]
  · -- only argument and scratch registers and the outgoing words are written
    refine ⟨regs1 ++ regs2, _, writes1.trans writes2, run2.sp.trans run1.sp,
      fun r hr => not_callee laws ?_, fun w hw => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · refine (which1 r hr).imp_left fun h => ?_
        obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp h
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
        obtain ⟨_, _, e, -⟩ := mem_stackMoves hm
        rw [e] at hr; simp [spotRegs] at hr
      · refine (which2 r hr).imp_left fun h => ?_
        obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp h
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
        obtain ⟨i, hi, hi', rfl⟩ := mem_regMoves.mp hm
        simp only [spotRegs, List.mem_singleton] at hr; subst hr
        exact (laws.args_ok _ (List.getElem_mem hi)).2
    · simp only [List.append_nil, outsEq, outs, List.flatMap_map, List.mem_flatMap, List.mem_range,
        spotWords, List.mem_singleton] at hw
      obtain ⟨i, lt, rfl⟩ := hw
      dsimp only [place]; simp only [Frame.spillOffset]; omega

/-- The argument words of a call stay in place whatever the next address is set to. -/
theorem ArgsAt.withPc {t : SelTarget} (laws : t.Laws) {state : t.State} {top : BitVec 64}
    {words : List (BitVec 64)} (args : t.ArgsAt state top words) (addr : BitVec 64) :
    t.ArgsAt (t.withPc state addr) top words :=
  ⟨fun i h h' => by rw [laws.regs_withPc]; exact args.regArgs i h h', fun i h above => by
    have := args.stackArgs i h above
    simp only [wordAt, load8, anyUndef, laws.mem_withPc, laws.undef_withPc] at this ⊢
    exact this⟩

/-! ## The call and the callee -/

/-- A view of memory survives a change of hidden bytes that keeps the regions. -/
theorem viewOfHidden {linMem machMem machMem' : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) (regions : machMem'.regions = machMem.regions)
    (bytes : ∀ a, hidden a = false → machMem'.bytes a = machMem.bytes a) :
    MemView linMem machMem' hidden :=
  ⟨fun a h => (bytes a h).trans (view.agree a h),
   fun a h => by rw [(access_of_regions regions _ _).1]; exact view.readable a h,
   fun a h => by rw [(access_of_regions regions _ _).2]; exact view.writable a h⟩

/-- Hiding a range that is already hidden hides nothing more. -/
theorem hide_hidden {hidden : Nat → Bool} {low count : Nat}
    (inside : ∀ a, inRange low count a = true → hidden a = true) :
    (fun a => hidden a || inRange low count a) = hidden :=
  funext fun a => by cases e : inRange low count a <;> simp [inside a, e]

/-- A return as `ExitOk` says from one entry is one from another entry with the same kept
registers and regions and the same bytes outside a wider stack. -/
theorem ExitOk.reenter {t : SelTarget} {entry entry' final : t.State} {sp retAddr : BitVec 64}
    {need need' : Nat} {hidden : Nat → Bool} {outcome : CallOutcome 64}
    (exit : t.ExitOk entry sp retAddr need hidden outcome final) (wider : need ≤ need')
    (kept : ∀ r ∈ t.keptRegs, t.regs entry r = t.regs entry' r)
    (regions : (t.mem entry).regions = (t.mem entry').regions)
    (bytes : ∀ a, inRange (sp.toNat + t.retBytes - need') need' a = false →
      (t.mem entry).bytes a = (t.mem entry').bytes a) :
    t.ExitOk entry' sp retAddr need' hidden outcome final :=
  { exit with
    kept := fun r hr => (exit.kept r hr).trans (kept r hr)
    mem := fun a outside => by
      rw [exit.mem a (by rw [inRange_false_iff] at outside ⊢; omega), bytes a outside]
    regions := exit.regions.trans regions }

/-- A return as `ExitOk` says, from a call whose stack holds a return address and lies below the
frame, which is hidden from Lin, keeps the frame, with Lin's memory the outcome's. -/
theorem ExitOk.frameKept {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {state final : t.State} {retAddr : BitVec 64} {need : Nat}
    {outcome : CallOutcome 64} (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (exit : t.ExitOk state (frameAt.sp - BitVec.ofNat 64 t.retBytes) retAddr need
      (frameAt.hidden (t.frameOf fn)) outcome final)
    (room : t.retBytes ≤ need) (below : frameAt.low + need ≤ frameAt.sp.toNat) :
    t.FrameKept frameAt (t.frameOf fn) state final outcome.mem := by
  have top : (frameAt.sp - BitVec.ofNat 64 t.retBytes).toNat + t.retBytes = frameAt.sp.toNat := by
    have := frameAt.sp.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := agrees.frameTop
  refine ⟨by rw [exit.spKept, BitVec.sub_add_cancel, agrees.sp],
    fun r h => exit.kept r (List.mem_cons_of_mem _ h), fun r hr h => by rw [exit.kept r hr]; exact h,
    ⟨fun a h => ?_, exit.readable, exit.writable⟩,
    fun a h out => by rw [exit.mem a (by rw [inRange_false_iff]; omega)]; simp [h],
    exit.regions, exit.defined, exit.running⟩
  -- a byte Lin sees is outside the callee's stack, which is hidden, so it is the outcome's
  have notIn : inRange (frameAt.sp.toNat - need) need a = false := by
    cases e : inRange (frameAt.sp.toNat - need) need a
    · rfl
    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at e
      cases (FrameAt.below_hidden frameTop (by omega) (by omega)).symm.trans h
  rw [exit.mem a (by rw [top]; exact notIn)]
  simp [h]

/-- A call instruction of a placed selected function, reached with the argument words `words` in
place in a state `state` that agrees with Lin past the code. This is proof-only evidence. -/
structure CallAt (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (index : Nat) (sym : String) (words : List (BitVec 64))
    (state : t.State) : Prop where
  /-- the instruction is a call of the symbol -/
  instr : image.instrs[index]? = some (t.kit.call sym)
  /-- the state is at the instruction -/
  pc : t.pc state = codeAddr image.placement image.asm index
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem state) image.placement.code
  /-- the state agrees with Lin past the code -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt { lin with pc := t.pastCode image.fn } state
  /-- the argument words are in place -/
  args : t.ArgsAt state frameAt.sp words

/-- **A call returns as `ExitOk` says.** From the call instruction of a Lin `call`, with the
argument words in place, the machine runs the call of the symbol to a return as `ExitOk` says,
keeping the frame, or to an `exit` on the way, keeping the stack pointer in the call's stack. At
the entry of a C function the machine makes the call in one step, as `ccall_step` says; otherwise
it enters the callee with `call_step`, whose code realises its meaning. -/
theorem call_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts)) {index : Nat} {state : t.State}
    (call : t.CallAt image frameAt lin index sym (Lin.Operand.evalList lin.vals args) state)
    {outcome : CallOutcome 64}
    (meaning : image.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome) :
    ∃ steps final, t.stepN image.env steps state = some final ∧
      t.SpWithin image.env state steps frameAt.low frameAt.top ∧
      ((t.ExitOk state (frameAt.sp - BitVec.ofNat 64 t.retBytes)
          (codeAddr image.placement image.asm (index + 1)) (image.placement.symbolStack sym)
          (frameAt.hidden (t.frameOf image.fn)) outcome final ∧
        t.FrameKept frameAt (t.frameOf image.fn) state final outcome.mem) ∨
        t.ExitedEarly outcome final) := by
  have placed := at_.placed
  have agrees := call.agrees
  have frameTop : frameAt.sp.toNat + (t.frameOf image.fn).stackBytes = frameAt.top := agrees.frameTop
  have := at_.stack; have := at_.low; have := agrees.stackWritable.1; have spLt := frameAt.sp.isLt
  have symStack : (t.frameOf image.fn).stackBytes + image.placement.symbolStack sym ≤
      t.stackNeed image.placement image.fn := by
    unfold stackNeed; apply Nat.add_le_add_left; apply le_foldr_max
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩
  obtain ⟨bytes, hpatch, -⟩ := placed.placed
  obtain ⟨addr, haddr⟩ := laws.call_symbol image.placement image.instrs image.asm bytes index
    sym placed.assembled hpatch call.instr
  have called := mem_callSyms hget
  have room := placed.callees.stackRoom sym called addr _ _ _ _ haddr meaning
  have world : t.world state = lin.world := agrees.world
  have aligned := agrees.inBody.aligned
  have callerWritable : (t.mem state).writable (frameAt.sp.toNat - t.retBytes) t.retBytes = true :=
    writable_sub agrees.stackWritable.2 (by omega) (by omega)
  have stackIn : ∀ low, low ≤ image.placement.symbolStack sym → ∀ a,
      inRange (frameAt.sp.toNat - low) low a = true → frameAt.hidden (t.frameOf image.fn) a = true :=
    fun low le a h => by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
      exact FrameAt.below_hidden frameTop (by omega) (by omega)
  have placedIn := placed.placedIn call.codeIn
  have done : ∀ final, t.ExitOk state (frameAt.sp - BitVec.ofNat 64 t.retBytes)
      (codeAddr image.placement image.asm (index + 1)) (image.placement.symbolStack sym)
      (frameAt.hidden (t.frameOf image.fn)) outcome final →
      t.ExitOk state _ _ _ _ outcome final ∧ t.FrameKept frameAt (t.frameOf image.fn) state final
        outcome.mem := fun final exit => ⟨exit, exit.frameKept agrees room (by omega)⟩
  cases hc : t.cCall image.env addr with
  | some cMeaning =>
    -- a C function: the machine makes the call in this one step
    obtain ⟨next, hstep, exit⟩ := patterns.ccall_step image.env image.placement image.instrs
      image.asm state index sym addr frameAt.sp cMeaning _ lin.mem _ outcome placedIn call.instr
      call.pc agrees.running haddr hc agrees.sp aligned (by omega) callerWritable agrees.defined
      agrees.keptDefined call.args (by rw [hide_hidden (stackIn _ room)]; exact agrees.mem)
      (placed.callees.realiseC sym called addr cMeaning haddr hc _ _ _ _ (world ▸ meaning))
    refine ⟨1, next, by simp [stepN, hstep], SpWithin.one agrees.spIn hstep
      ⟨frameAt.sp, by rw [exit.spKept, BitVec.sub_add_cancel], by omega, by omega⟩,
      .inl (done _ (exit.reenter room (fun _ _ => rfl) rfl fun _ _ => rfl))⟩
  | none =>
    -- the callee's code: the call enters it, and it realises its meaning from there
    obtain ⟨next, hstep, pcN, spN, retN, regsN, bytesN, regionsN, undefN, worldN, exitN⟩ :=
      patterns.call_step image.env image.placement image.instrs image.asm state index sym addr
        frameAt.sp placedIn call.instr call.pc agrees.running haddr hc agrees.sp aligned (by omega)
        callerWritable agrees.defined
    have top : (frameAt.sp - BitVec.ofNat 64 t.retBytes).toNat + t.retBytes = frameAt.sp.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have outside : ∀ a, inRange (frameAt.sp.toNat - image.placement.symbolStack sym)
        (image.placement.symbolStack sym) a = false →
        (t.mem next).bytes a = (t.mem state).bytes a := fun a h =>
      bytesN a (by rw [inRange_false_iff] at h ⊢; omega)
    obtain ⟨steps, final, hrun, hexit, within⟩ := placed.callees.realise sym called
      addr haddr hc next (frameAt.sp - BitVec.ofNat 64 t.retBytes)
      (codeAddr image.placement image.asm (index + 1)) (Lin.Operand.evalList lin.vals args) lin.mem
      (frameAt.hidden (t.frameOf image.fn)) outcome (placedIn.of_kept (laws.step_kept _ _ _ hstep)).codeIn
      { pc := pcN
        running := exitN
        spAt := spN
        aligned := by rw [top]; exact aligned
        retAt := retN
        args := by
          rw [BitVec.sub_add_cancel]
          refine ⟨fun i h h' => ?_, fun i h above => ?_⟩
          · rw [regsN _ (.inl (List.getElem_mem h))]; exact call.args.regArgs i h h'
          · have := (outArgWords_le laws hget).2
            have := (frame_words (t.frameOf image.fn)).2.2.2
            have fits : frameAt.sp.toNat + 8 * (i - t.kit.conv.args.length) < 2 ^ 64 := by
              have := (outArgWords_le laws hget).1; have := agrees.noWrap
              simp only [Lin.Operand.evalList, List.length_map] at h; omega
            rw [← call.args.stackArgs i h above]
            simp only [wordAt, wordAt_addr frameAt.sp fits]
            exact load8_congr regionsN (fun j _ => bytesN _ (by rw [inRange_false_iff]; omega))
              (fun j _ => by rw [undefN, agrees.defined])
        keptDefined := fun r hr => by rw [regsN r (.inr hr)]; exact agrees.keptDefined r hr
        stackRoom := ⟨by omega, by
          rw [top, (access_of_regions regionsN _ _).2]
          exact writable_sub agrees.stackWritable.2 (by omega) (by omega)⟩
        noWrap := by rw [top]; exact spLt }
      (by
        rw [top, hide_hidden (stackIn _ (Nat.le_refl _))]
        exact viewOfHidden agrees.mem regionsN fun a h => outside a (by
          cases e : inRange _ _ a
          · rfl
          · rw [stackIn _ (Nat.le_refl _) a e] at h; cases h))
      undefN (by rw [worldN, world]; exact meaning)
    rw [top] at within
    have one : t.stepN image.env 1 state = some next := by simp [stepN, hstep]
    refine ⟨1 + steps, final, by rw [stepN_add, one, Option.bind_some]; exact hrun,
      (SpWithin.one agrees.spIn hstep ⟨_, spN, by omega, by omega⟩).append one
        fun k s hk hs => (within k s hk hs).widen (by omega) (by omega),
      hexit.imp_left fun exit => done _ (exit.reenter (Nat.le_refl _)
        (fun r hr => regsN r (.inr hr)) regionsN fun a h => outside a (by rwa [top] at h))⟩

/-! ## The results -/

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

/-- A call's results are ready to move: the state is in the body of the frame, the destinations
are distinct locations selection accepts, as many as the result words and no more than the result
registers, and the result words are in the result registers. This is proof-only evidence. -/
structure ResultsReady (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (final : t.State) (dsts : List (Loc t.Reg)) (results : List (BitVec 64)) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody frameAt.sp (t.frameOf fn).stackBytes final
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ dsts, t.kit.locOk fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : (dsts.map (t.kit.ctxOf fn).spot).Nodup
  /-- there are as many destinations as result words, no more than the result registers -/
  count : dsts.length = results.length ∧ dsts.length ≤ t.kit.conv.results.length
  /-- the result words are in the result registers -/
  held : ∀ i (h : i < results.length) (h' : i < t.kit.conv.results.length),
    t.regs final t.kit.conv.results[i] = some results[i]

/-- **The result moves place the result words.** After a callee returns, the parallel move of the
result words leaves each in its destination's spot, writing only the destinations' spots and
scratch registers and keeping the stack pointer. -/
theorem call_results_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt} {final : t.State} {dsts : List (Loc t.Reg)}
    {results : List (BitVec 64)} (ready : t.ResultsReady fn frameAt final dsts results)
    {code : List t.Instr} (hcode : t.kit.parallelMove t.kit.temp
      (resultMoves (dsts.map (t.kit.ctxOf fn).spot) t.kit.conv.results) = .ok code) :
    ∃ after, t.Straight code final after ∧ t.regs after t.sp = t.regs final t.sp ∧
      (∃ regs, t.Writes regs ((dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords frameAt.sp))
        final after ∧ ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ dsts) ∧
      ∀ j (h : j < dsts.length) (h' : j < results.length),
        t.spotValue after ((t.kit.ctxOf fn).spot dsts[j]) = some results[j] := by
  let ctx := t.kit.ctxOf fn
  let spots := dsts.map ctx.spot
  let moves := resultMoves spots t.kit.conv.results
  obtain ⟨count, few⟩ := ready.count
  have len : moves.length = dsts.length := by simp [moves, resultMoves, spots]; omega
  have moveAt : ∀ j (h : j < moves.length), moves[j] =
      { dst := ctx.spot (dsts[j]'(by omega)), src := .loc (.reg (t.kit.conv.results[j]'(by omega))) } :=
    fun j h => by simp [moves, resultMoves, spots]
  have moveOf : ∀ m ∈ moves, ∃ j, ∃ (h : j < moves.length), m = moves[j] := fun m hm =>
    let ⟨j, h, e⟩ := List.mem_iff_getElem.mp hm; ⟨j, h, e.symm⟩
  have dstsEq : moves.map (·.dst) = spots :=
    List.ext_getElem (by simp [len, spots]) fun j h h' => by simp [moveAt, spots]
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (spots ++ t.kit.conv.results.map Spot.reg)
      known := (t.kit.conv.results.take dsts.length).map Spot.reg }
  have apart : t.SpotsApart place := SpotsApart.of_locs laws ready.body.noWrap ready.ok
    (fun r hr => by obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact (laws.results_ok r hr').1)
    (fun o ho => by obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e)
  obtain ⟨after, run, done⟩ := parallelMove_runs (laws.moveLaws patterns) place moves
    { tempIn := List.mem_cons_self ..
      distinct := dstsEq ▸ ready.distinct
      noTemp := fun m hm e => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt] at e
        obtain ⟨-, alloc⟩ := (spot_of_locOk laws (ready.ok _ (List.getElem_mem _))).1 _ e
        exact (laws.allocatable_ok _ alloc).2 laws.temp_scratch
      srcsKnown := fun m hm s e => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt] at e; cases e
        exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩) }
    (state := final) (store := fun s => (t.spotValue final s).getD 0)
    { apart := apart
      knownIn := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_of_mem_take hr)))
      dstsIn := fun m hm => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
      dstOk := fun m hm => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt]; exact (locOk_spot laws (ready.ok _ (List.getElem_mem _))).1
      holds := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        simp only [List.length_take] at hj
        simp [spotValue, ready.held j (by omega) (by omega)]
      body := ready.body }
    hcode
  obtain ⟨regs, writes, which⟩ := done.writes
  rw [dstsEq] at writes which
  refine ⟨after, run, run.sp, ⟨regs, writes, fun r hr callee => ?_⟩, fun j h h' => ?_⟩
  · -- a callee-saved register written is a destination's
    rcases which r hr with h | h
    · obtain ⟨s, hs, hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      cases l with
      | reg _ => simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr'; subst hr'; exact hl
      | stack _ => simp [SelCtx.spot, spotRegs] at hr'
    · exact absurd callee (not_callee laws (.inr h))
  · have := done.dsts _ (List.getElem_mem (l := moves) (show j < moves.length by omega))
    rw [moveAt] at this
    simpa [Src.eval, spotValue, ready.held j h' (by omega)] using this

/-! ## The call -/

/-- What `selectCall` gave: no more result words than result registers, at distinct spots, the
code of the register arguments and of the results, and the pattern made of them. This is
proof-only evidence. -/
structure CallPattern (t : SelTarget) (sym : String) (srcs : List (Src (Spot t.Reg)))
    (dsts : List (Spot t.Reg)) (argCode resultCode pat : List t.Instr) : Prop where
  /-- no more result words than result registers -/
  few : dsts.length ≤ t.kit.conv.results.length
  /-- the result spots are distinct -/
  distinct : allDistinct dsts = true
  /-- the register arguments move at once -/
  args : t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.args srcs) = .ok argCode
  /-- the results move at once -/
  results : t.kit.parallelMove t.kit.temp (resultMoves dsts t.kit.conv.results) = .ok resultCode
  /-- the pattern -/
  shape : pat = t.kit.stackArgCode srcs ++ argCode ++ [t.kit.call sym] ++ resultCode

/-- The pattern of a call is as `CallPattern` says. -/
theorem selectCall_ok {t : SelTarget} {ctx : SelCtx t.Reg} {sym : String}
    {srcs : List (Src (Spot t.Reg))} {dsts : List (Spot t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectCall ctx sym srcs dsts = .ok pat) :
    ∃ argCode resultCode, t.CallPattern sym srcs dsts argCode resultCode pat := by
  simp only [SelKit.selectCall, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h; · cases h
  rename_i few
  split at h; · cases h
  rename_i distinct
  split at h; · cases h
  rename_i argCode hargs
  split at h; · cases h
  rename_i resultCode hresults
  cases h
  exact ⟨argCode, resultCode, by simp at few; omega, by simpa using distinct, hargs, hresults, rfl⟩

/-- **The pattern of a call simulates Lin's step.** From a state that agrees with Lin at a `call`,
at the start of its pattern, the machine places the arguments, runs the call and the callee, and
moves the results, reaching the start of the next pattern in a state that agrees with Lin's state
after the call, or the callee ends the process at an `exit`. A destination holds its result word,
and every other location live after the call is a callee-saved register, which the callee gives
back, or a spill slot, which the callee keeps. -/
theorem call_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts)) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have ok := select_ok at_.placed.selected
  have agrees := at_.at_.agrees
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at at_.placed.selected hget
  have h : t.StepAt image.fn image.instrs frameAt lin mach _ pat :=
    ⟨at_.placed.selected, agrees, hget, hpat, hat, hnext⟩
  obtain ⟨argCode, resultCode, shape⟩ := selectCall_ok hpat
  obtain ⟨outcome, vals, hcall, hvals, rfl⟩ := lin_step_call hget hstep
  obtain ⟨mid, runArgs, argsAt, pre⟩ := call_args_run laws patterns ok agrees hget shape.args
  rw [shape.shape] at hat hnext
  refine around_done laws at_ ⟨by simpa using hat, by simpa using hnext⟩ ⟨runArgs, pre⟩
    fun instr codeIn pre => ?_
  -- the call and the callee
  obtain ⟨steps, final, run, within, ⟨exit, kept⟩ | early⟩ := call_runs laws patterns at_ hget
    ⟨instr, laws.pc_withPc _ _, by rwa [laws.mem_withPc], agrees_at_call agrees pre,
      argsAt.withPc laws _⟩ hcall
  · -- the callee returned: the results move, and the state agrees with Lin's after the call
    have dstOk : ∀ loc ∈ dsts, t.kit.locOk image.fn loc = true := fun loc hl =>
      h.locOk (.inr (by simpa [defsOf] using hl))
    have distinct := allDistinct_nodup shape.distinct
    have regions := at_.placed.callees.keepsRegions sym (mem_callSyms hget) _ _ _ _ hcall
    obtain ⟨len, hset⟩ := setVals_getElem hvals (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl))
      distinct)
    obtain ⟨after, runResults, sp, writes, holds⟩ := call_results_run laws patterns
      ⟨((agrees_at_call agrees pre).past kept exit.world regions).inBody, dstOk, distinct,
        ⟨len, by simpa using shape.few⟩, exit.results⟩ shape.results
    have around : t.Around image.fn frameAt lin dsts mach _ final after outcome.mem :=
      ⟨agrees, pre, kept, writes, sp, dstOk, fun r hr callee =>
        defs_saved laws hget (by simpa [defsOf] using hr) callee⟩
    refine ⟨steps, final, run, within, .inl ⟨exit.pc, after, runResults,
      around.agrees_after laws exit.world rfl regions fun loc live => ?_⟩⟩
    -- a destination holds its word, and another live location is one the call keeps
    by_cases hdst : loc ∈ dsts
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst
      show t.spotValue after _ = some (vals dsts[j])
      rw [hset j hj (by omega)]; exact holds j hj (by omega)
    rcases live_after_call laws ok hget live with h | ⟨before, notCaller⟩
    · exact absurd h hdst
    have locOk := live_locOk laws ok before
    show t.spotValue after _ = some (vals loc)
    have kept : t.kit.conv.callClobbers loc = false := by
      cases loc <;> simp_all [RegConv.callClobbers]
    rw [setVals_other hvals hdst]
    simp only [frameSetting, kept, Bool.false_eq_true, ite_false]
    rw [← agrees.live loc before]
    cases loc with
    | reg r =>
      obtain ⟨notScratch, notReserved⟩ := (locOk_spot laws locOk).2.1 r rfl
      exact around.reg ((laws.saved_ok r notReserved notScratch).1.resolve_left (notCaller r rfl))
        hdst
    | stack n => exact around.slot hdst ((locOk_spot laws locOk).2.2 n rfl).1
  · exact ⟨steps, final, run, within, .inr (early.extend (List.prefix_refl _))⟩

end SelTarget

end Millipede.Backend

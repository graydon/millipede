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

/-- The machine answers Lin's step: it runs from `mach` to `mach'` within the call's stack, to the
start of the next pattern agreeing with `lin'`, or to an `exit` whose events begin Lin's. It takes
at most twice the longest pattern of any Lin instruction of the function, and when Lin's
instruction at `pc` is a call, as many more as its callee takes. -/
@[expose] public def CallStepDone (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (pc : Nat)
    (lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) (steps : Nat) (mach' : t.State) :
    Prop :=
  t.stepN image.env steps mach = some mach' ∧
    t.SpWithin image.env mach steps frameAt.low frameAt.top ∧
    (t.AtPattern image frameAt lin' mach' ∨
      t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach') ∧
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

/-- **The machine answers Lin's step** when a run reaches an instruction from which `stepCode`
runs to the start of the next pattern, in a state that agrees with Lin's state after the step. The
run takes at most two machine steps for each step of `stepCode`, which together with the steps
before it stay within the bound of `CallStepDone`. -/
public theorem Reached.done {t : SelTarget} (laws : t.Laws) {image : t.SelImage}
    (placed : t.SelPlaced image) {frameAt : t.FrameAt} {lin' : Lin.State (Loc t.Reg) t.wordBits}
    {mach mid after : t.State} {steps index count pc : Nat}
    (reached : t.Reached image frameAt mach steps index mid)
    (run :
      t.CodeStepsIn image.instrs frameAt.low frameAt.top count index mid
        (t.patternStart image.fn lin'.pc) after)
    (agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin' after)
    (bound :
      ∀ callCost,
        image.CostsLe callCost →
          steps + 2 * count ≤ 2 * t.kit.maxInstrLen image.fn + image.callCharge callCost pc) :
    ∃ steps mach', t.CallStepDone image frameAt pc lin' mach steps mach' := by
  obtain ⟨more, hm, hmore, within⟩ :=
    run.machine laws (placed.placedIn reached.codeIn) reached.running agrees.spIn
  rw [← reached.pc, laws.withPc_pc] at hmore within
  exact
    ⟨steps + more, _, by
      rw [stepN_add, reached.ran, Option.bind_some]; exact hmore,
      reached.within.append reached.ran within,
      .inl
        ⟨((placed.placedIn reached.codeIn).of_kept (MemKept.of_stepN laws more hmore)).codeIn,
          agrees.withPc laws _, laws.pc_withPc _ _⟩,
      fun c le => Nat.le_trans (Nat.add_le_add_left hm steps) (bound c le)⟩

/-- An index past every instruction of a function, where no location is live. -/
@[expose] public def pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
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

/-- A byte of the call's stack below the frame is hidden from Lin. -/
private theorem FrameAt.below_hidden {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top) (low : frameAt.low ≤ a)
    (high : a < frameAt.sp.toNat) : frameAt.hidden frame a = true :=
  have := dataOffset_le frame
  (FrameAt.inStack_hidden (frame := frame) low (by omega) (.inl (by omega))).2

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

/-- **Agreement past the code survives a change that keeps the frame**, with Lin's memory and
events those the change gives, when Lin's memory keeps its regions. -/
public theorem Agrees.past {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {state next : t.State} {linMem : Memory}
    {world : World} (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) (sameWorld : t.world next = world)
    (regions : linMem.regions = lin.mem.regions) :
    t.Agrees (t.kit.ctxOf fn) frameAt
      { lin with
        pc := t.pastCode fn, mem := linMem, world }
      next := by
  have frameTop := agrees.frameTop; have low := agrees.stackWritable.1;
  have dl := dataOffset_le (t.frameOf fn)
  exact
    { agrees with
      live := fun _ h => by cases liveBefore_pastCode t fn ▸ h
      sp := kept.sp.trans agrees.sp, mem := kept.view, world := sameWorld, running := kept.running,
      defined := kept.defined
      regions := kept.regions.trans agrees.regions,
      keptDefined := fun r hr => kept.defRegs r hr (agrees.keptDefined r hr)
      unsavedKept := fun r c ns => (kept.callee r c).trans (agrees.unsavedKept r c ns)
      stackWritable :=
        ⟨low, by
          rw [(access_of_regions kept.regions _ _).2]; exact agrees.stackWritable.2⟩
      callerKept := fun a c o =>
        (kept.hidden a (FrameAt.callerHidden_hidden c o)
              (by
                rw [FrameAt.inStack, inRange_false_iff] at o; rw [ctxOf_frame] at frameTop;
                omega)).trans
          (agrees.callerKept a c o)
      savedKept := fun a h =>
        (kept.hidden a (FrameAt.savedArea_hidden h frameTop low)
              (by
                simp only [FrameAt.savedArea, inRange, Bool.and_eq_true, decide_eq_true_eq] at h;
                omega)).trans
          (agrees.savedKept a h)
      leaveView := fun a h =>
        agrees.leaveView a (by simpa only [leaveFrame, Memory.readable, regions] using h) }

/-- A frame word below the data block reads the same across a change that keeps the frame. -/
public theorem FrameKept.slot {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {state next : t.State} {linMem : Memory}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) {o : Nat}
    (below : o + t.wordBytes ≤ (t.frameOf fn).dataOffset) :
    t.spotValue next (.slot o) = t.spotValue state (.slot o) := by
  have frameTop := agrees.frameTop; have := (frame_words (t.frameOf fn)).2.2.2;
  have := agrees.noWrap; rw [ctxOf_frame] at frameTop
  simp only [spotValue, kept.sp, agrees.sp, Option.bind_some, wordAt,
    wordAt_addr _ (show frameAt.sp.toNat + o < 2 ^ t.wordBits by omega)]
  exact
    load8_congr kept.regions
      (fun _ _ =>
        kept.hidden _
          (FrameAt.private_byte (frame := t.frameOf fn) (w := frameAt.sp.toNat + o)
              ⟨by omega, by omega⟩ (by omega) (by omega) frameTop agrees.stackWritable.1).2.1
          (by omega))
      fun _ _ => by rw [kept.defined, agrees.defined]

/-- The code before a call or a trap, from `mach` to `mid`, writes no callee-saved register and
only words of the frame below the spill slots, and keeps the stack pointer. -/
@[expose] public def PreWrites (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt) (mach mid : t.State) :
    Prop :=
  ∃ regs words,
    t.Writes regs words mach mid ∧
      t.regs mid t.sp = t.regs mach t.sp ∧
      (∀ r ∈ regs, r ∉ t.kit.conv.calleeSaved) ∧
      ∀ w ∈ words,
        frameAt.sp.toNat ≤ w ∧ w + t.wordBytes ≤ frameAt.sp.toNat + (t.frameOf fn).spillOffset 0

/-- **The state before a call or a trap agrees with Lin but for the locations**, which Lin's state
past the code does not hold. -/
public theorem agrees_at_call {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach mid : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) (pre : t.PreWrites fn frameAt mach mid) :
    t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn } mid :=
  let ⟨regs, words, writes, sp, notCallee, below⟩ := pre
  agrees.of_writes
    ⟨⟨regs, words, writes, fun _ hr c => absurd c (notCallee _ hr), fun _ hw =>
        ⟨(below _ hw).1, by
          have := (below _ hw).2;
          simp only [ctxOf_frame, Frame.spillOffset, Frame.dataOffset, roundUp16] at this ⊢;
          omega⟩⟩,
      sp⟩
    ⟨rfl, rfl⟩ fun _ h => by cases liveBefore_pastCode t fn ▸ h

/-- A word the spot of a location of `dsts` names is the spill slot of one of them. -/
private theorem mem_spotWords {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {base : BitVec t.wordBits}
    {dsts : List (Loc t.Reg)} {w : Nat}
    (hw : w ∈ (dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords base)) :
    ∃ n, Loc.stack n ∈ dsts ∧ w = base.toNat + (t.frameOf fn).spillOffset n := by
  obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  cases l <;> simp [SelCtx.spot, spotWords] at hw; exact ⟨_, hl, hw⟩

/-- A run around a call or a trap from `mach`, which agrees with Lin: code writing as `PreWrites`
says up to `mid`, the call or trap keeping the frame up to `final`, and code writing the spots of
the destinations `dsts` and no other callee-saved register up to `after`. Proof-only evidence. -/
public structure Around (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (dsts : List (Loc t.Reg))
    (mach mid final after : t.State) (linMem : Memory) : Prop where
  /-- the state before agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach
  /-- the code before the call or trap -/
  pre : t.PreWrites fn frameAt mach mid
  /-- the call or trap keeps the frame -/
  kept : t.FrameKept frameAt (t.frameOf fn) mid final linMem
  /-- the code after it writes the destinations, and no other callee-saved register -/
  post :
    ∃ regs,
      t.Writes regs ((dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords frameAt.sp)) final
          after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ dsts
  /-- the code after it keeps the stack pointer -/
  sp : t.regs after t.sp = t.regs final t.sp
  /-- the destinations are locations selection accepts -/
  dstsOk : ∀ loc ∈ dsts, t.kit.locOk fn loc = true
  /-- a callee-saved register among them is one the prologue saves -/
  dstsSaved : ∀ r, Loc.reg r ∈ dsts → r ∈ t.kit.conv.calleeSaved → r ∈ (t.frameOf fn).savedRegs

namespace Around

variable {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
  {lin : Lin.State (Loc t.Reg) t.wordBits} {dsts : List (Loc t.Reg)}
  {mach mid final after : t.State} {linMem : Memory}

/-- A callee-saved register that is no destination holds after the run what it held before. -/
public theorem reg (around : t.Around fn frameAt lin dsts mach mid final after linMem) {r : t.Reg}
    (callee : r ∈ t.kit.conv.calleeSaved) (notDst : Loc.reg r ∉ dsts) :
    t.regs after r = t.regs mach r :=
  let ⟨_, _, writes, _, notCallee, _⟩ := around.pre;
  let ⟨_, postWrites, postIn⟩ := around.post
  by
  rw [postWrites.regs r fun h => notDst (postIn r h callee), around.kept.callee r callee,
    writes.regs r fun h => notCallee r h callee]

/-- A spill slot that is no destination holds after the run what it held before. -/
public theorem slot (around : t.Around fn frameAt lin dsts mach mid final after linMem) (laws : t.Laws)
    {n : Nat} (notDst : Loc.stack n ∉ dsts) (hn : n < (t.frameOf fn).spillSlots) :
    t.spotValue after (.slot ((t.frameOf fn).spillOffset n)) =
      t.spotValue mach (.slot ((t.frameOf fn).spillOffset n)) := by
  have agrees := around.agrees; have := agrees.frameTop; have := agrees.noWrap;
  have fw := frame_words (t.frameOf fn)
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have below := hwb ▸ (t.frameOf fn).spill_below_data n hn;
  obtain ⟨_, _, pre, preSp, -, preWords⟩ := around.pre
  rw [hwb] at fw
  obtain ⟨_, postWrites, -⟩ := around.post; have spMid := (agrees_at_call agrees around.pre).sp
  have fits : frameAt.sp.toNat + (t.frameOf fn).spillOffset n < 2 ^ t.wordBits := by
    simp only [ctxOf_frame] at *; omega
  rw [postWrites.slot_apart (around.sp.trans (around.kept.sp.trans spMid))
      (around.kept.sp.trans spMid) around.kept.defined
      (fun w hw => by
        obtain ⟨n', hn', rfl⟩ := mem_spotWords hw; have := fw.2.1 n n' (notDst <| · ▸ hn');
        rw [wordAt_addr _ fits]; omega),
    around.kept.slot (agrees_at_call agrees around.pre) below,
    pre.slot_apart (preSp.trans agrees.sp) agrees.sp agrees.defined fun w hw => by
      have := preWords w hw; rw [wordAt_addr _ fits]; simp only [Frame.spillOffset] at this ⊢;
      omega]

/-- **Agreement after a call or a system call.** Lin's state after it, with the memory and the
events the call gives, agrees with the state after the run when every location live in it holds
its word there. -/
public theorem agrees_after (laws : t.Laws)
    (around : t.Around fn frameAt lin dsts mach mid final after linMem)
    {lin' : Lin.State (Loc t.Reg) t.wordBits} (world : t.world final = lin'.world)
    (mem : lin'.mem = linMem) (regions : linMem.regions = lin.mem.regions)
    (live :
      ∀ loc,
        ((t.kit.ctxOf fn).live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
          t.spotValue after ((t.kit.ctxOf fn).spot loc) = some (lin'.vals loc)) :
    t.Agrees (t.kit.ctxOf fn) frameAt lin' after :=
  let ⟨regs, post, postIn⟩ := around.post;
  have := (frame_words (t.frameOf fn)).2.2.2
  ((agrees_at_call around.agrees around.pre).past around.kept world regions).of_writes
    ⟨⟨regs, _, post, fun r hr c => .inl (around.dstsSaved r (postIn r hr c) c), fun w hw => by
        obtain ⟨n, hn, rfl⟩ := mem_spotWords hw;
        have := ((locOk_spot laws (around.dstsOk _ hn)).2.2 n rfl).2
        exact
          ⟨by omega, by
            rw [ctxOf_frame]; omega⟩⟩,
      around.sp⟩
    ⟨mem, rfl⟩ live

end Around

/-- What code writes it writes whatever the next address is set to after it. -/
public theorem Writes.withPc {t : SelTarget} (laws : t.Laws) {regs : List t.Reg} {words : List Nat}
    {state next : t.State} (writes : t.Writes regs words state next) (addr : BitVec t.wordBits) :
    t.Writes regs words state (t.withPc next addr) :=
  let ⟨⟨r, d, w, e⟩, b, rg, u⟩ := writes
  ⟨⟨fun x h => by
      rw [laws.regs_withPc]; exact r x h, fun x h => by
      rw [laws.regs_withPc]; exact d x h, by
      rw [laws.world_withPc]; exact w, by
      rw [laws.exitStatus_withPc]; exact e⟩,
    fun x h => by
    rw [laws.mem_withPc]; exact b x h, by
    rw [laws.mem_withPc]; exact rg, fun x => by
    rw [laws.undef_withPc]; exact u x⟩

/-- Code that writes as `PreWrites` says does so whatever the next address is set to after it. -/
public theorem PreWrites.withPc {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {mach mid : t.State} (pre : t.PreWrites fn frameAt mach mid)
    (addr : BitVec t.wordBits) : t.PreWrites fn frameAt mach (t.withPc mid addr) :=
  let ⟨_, _, w, sp, rest⟩ := pre;
  ⟨_, _, w.withPc laws addr, by
    rw [laws.regs_withPc]; exact sp, rest⟩

/-- **A pattern around a call or a trap answers Lin's step** when the code before the call or trap
runs straight to `mid` as `PreWrites` says, and from the call or trap the machine runs to the code
after it, which runs straight to a state that agrees with `lin'`, or ends the process. -/
public theorem around_done {t : SelTarget} (laws : t.Laws) {image : t.SelImage} {frameAt : t.FrameAt}
    {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {pre post : List t.Instr} {instr : t.Instr}
    {mid : t.State}
    (shape :
      PieceAt image.instrs (pre ++ instr :: post) (t.patternStart image.fn lin.pc) ∧
        t.patternStart image.fn lin'.pc =
          t.patternStart image.fn lin.pc + (pre ++ instr :: post).length)
    (patLen : (pre ++ instr :: post).length ≤ t.kit.maxInstrLen image.fn)
    (runPre : t.Straight pre mach mid ∧ t.PreWrites image.fn frameAt mach mid)
    (middle :
      image.instrs[t.patternStart image.fn lin.pc + pre.length]? = some instr →
        t.CodeIn image.env (t.mem mid) image.placement.code →
        t.PreWrites image.fn frameAt mach
          (t.withPc mid
            (codeAddr image.placement image.asm (t.patternStart image.fn lin.pc + pre.length)
              t.wordBits)) →
        ∃ steps final,
          (∀ callCost, image.CostsLe callCost → steps ≤ 1 + image.callCharge callCost lin.pc) ∧
            t.stepN image.env steps
                (t.withPc mid
                  (codeAddr image.placement image.asm (t.patternStart image.fn lin.pc + pre.length)
                    t.wordBits)) =
              some final ∧
            t.SpWithin image.env
              (t.withPc mid
                (codeAddr image.placement image.asm (t.patternStart image.fn lin.pc + pre.length)
                  t.wordBits))
              steps frameAt.low frameAt.top ∧
            ((t.pc final =
                  codeAddr image.placement image.asm
                    (t.patternStart image.fn lin.pc + pre.length + 1) t.wordBits ∧
                ∃ after,
                  t.Straight post final after ∧
                    t.Agrees (t.kit.ctxOf image.fn) frameAt lin' after) ∨
              t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } final)) :
    ∃ steps mach', t.CallStepDone image frameAt lin.pc lin' mach steps mach' := by
  have agrees := at_.at_.agrees; have placedIn := at_.placed.placedIn at_.at_.codeIn
  have pieces := PieceAt.append shape.1; obtain ⟨runPre, hpre⟩ := runPre
  obtain ⟨first, firstLe, hfirst, withinFirst⟩ :=
    (runPre.codeSteps pieces.1 agrees.spIn).machine laws placedIn agrees.running
      (agrees.spIn.of_sp runPre.sp)
  rw [show
      codeAddr image.placement image.asm (t.patternStart image.fn lin.pc) t.wordBits = t.pc mach
      from at_.at_.pc.symm,
    laws.withPc_pc] at hfirst withinFirst
  obtain ⟨steps, final, stepsLe, run, within, done⟩ :=
    middle (pieces.2 0 (Nat.zero_lt_succ _))
      (laws.mem_withPc _ _ ▸ (placedIn.of_kept (MemKept.of_stepN laws first hfirst)).codeIn)
      (hpre.withPc laws _)
  have ran : t.stepN image.env (first + steps) mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]; exact run
  simp only [List.length_append, List.length_cons] at patLen
  rcases done with ⟨pc, after, runPost, agrees'⟩ | early
  · have cs :=
      runPost.codeSteps (PieceAt.append (first := [instr]) pieces.2).2
        (agrees'.spIn.of_sp runPost.sp.symm)
    exact
      Reached.done laws at_.placed
        ⟨ran, withinFirst.append hfirst within, pc,
          (runPost.exitStatus laws).symm.trans agrees'.running,
          (placedIn.of_kept (MemKept.of_stepN laws _ ran)).codeIn⟩
        (by
          rw [shape.2];
          simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
            Nat.add_assoc, Nat.add_comm post.length 1] using cs)
        agrees' fun c le => by
        have := stepsLe c le; omega
  · exact
      ⟨_, _, ran, withinFirst.append hfirst within, .inr early, fun c le => by
        have := stepsLe c le; omega⟩

/-! ## The moves of a call -/

/-- Lin's step at a call: the destinations take the outcome's result words over the kept or junk
words, and the memory and the events are the outcome's. -/
private theorem lin_step_call {L : Type} [DecidableEq L] {wordBits : Nat} {setting : Lin.Setting L wordBits}
    {code : List (Lin.Instr L)} {lin lin' : Lin.State L wordBits} {sym : String}
    {args : List (Lin.Operand L)} {dsts : List L} {cCall : Bool}
    (hget : code[lin.pc]? = some (.call sym args dsts cCall))
    (h : Lin.step setting code lin = some (.running lin')) :
    ∃ outcome vals,
      setting.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome ∧
        Lin.setVals
            (fun l => if setting.clobbered l then setting.junk (lin.calls + 1) l else lin.vals l)
            dsts outcome.results =
          some vals ∧
        lin' =
          { lin with
            pc := lin.pc + 1, vals, mem := outcome.mem, world := outcome.world,
            calls := lin.calls + 1 } := by
  simp only [Lin.step, hget] at h; (split at h; · cases h)
  obtain ⟨vals, hvals, rfl⟩ := by
    simpa only [Option.map_eq_some_iff, Lin.Config.running.injEq] using h
  exact ⟨_, vals, by assumption, hvals, rfl⟩

/-- Liveness that passes the check at a call has no location of `clobbered` live after it but
its destinations. -/
private theorem faultAt_call {info : LiveInfo} {clobbered : List Nat} {pc : Nat} {sym : String}
    {args : List (Lin.Operand Nat)} {dsts : List Nat} {cCall : Bool}
    (h : info.faultAt clobbered pc (.call sym args dsts cCall) = none) :
    (info.liveAfter pc (.call sym args dsts cCall)).any
        (fun l => clobbered.contains l && !dsts.contains l) =
      false := by
  simp only [LiveInfo.faultAt] at h; (split at h; · cases h); (split at h; · cases h); split at h
  · cases h
  · rename_i res; exact Bool.eq_false_iff.mpr res

/-- **What is live after a call.** A location live after a call is one of its destinations, or it
was live before the call and is not a caller-saved register, which the liveness check refuses. -/
private theorem live_after_call {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {pc : Nat} {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : fn.code[pc]? = some (.call sym args dsts cCall)) {loc : Loc t.Reg}
    (live : ((t.kit.ctxOf fn).live.liveBefore (pc + 1)).contains (t.kit.locIndex loc) = true) :
    loc ∈ dsts ∨
      (((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true ∧
        ∀ r, loc = .reg r → r ∉ t.kit.conv.callerSaved) := by
  rcases
    (liveAt laws ok hget).after (pc + 1) (by simp only [instrIndex, successors, List.mem_singleton])
      loc live with
    h | h;
  · exact .inl h
  refine Classical.or_iff_not_imp_left.mpr fun hd => ⟨h, fun r hr hcaller => hd ?_⟩; subst hr
  have nk :=
    faultAt_call
      (faultAt_of_check ok.live (pc := pc) (instr :=
        instrIndex t.kit.locIndex (.call sym args dsts cCall))
        (by simp only [ctxOf_live_code, List.getElem?_map, hget, Option.map_some]))
  simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false] at nk
  exact
    (contains_map_locIndex laws).mp
      (nk _
        (List.mem_flatMap.mpr
          ⟨pc + 1, by simp only [successors, List.mem_singleton], List.contains_iff_mem.mp live⟩)
        (List.contains_iff_mem.mpr (List.mem_map_of_mem hcaller)))

/-- The spot of a location selection accepts is a register that is not scratch, or a spill slot at a
multiple of eight between the save slots and the data block. -/
private theorem spot_of_locOk {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {loc : Loc t.Reg}
    (ok : t.kit.locOk fn loc = true) :
    (∀ r, (t.kit.ctxOf fn).spot loc = .reg r → r ∉ t.kit.conv.scratch) ∧
      ∀ o,
        (t.kit.ctxOf fn).spot loc = .slot o →
          o % t.wordBytes = 0 ∧
            t.wordBytes * (t.frameOf fn).outArgWords + t.wordBytes * (t.frameOf fn).saveSlots ≤ o ∧
            o + t.wordBytes ≤ (t.frameOf fn).dataOffset :=
  match loc with
  | .reg r =>
    ⟨fun _ e =>
      (by
        cases e; exact ((locOk_spot laws ok).2.1 r rfl).1),
      fun _ e => by cases e⟩
  | .stack n =>
    ⟨fun _ e => (by cases e), fun _ e => by
      cases e
      have hlo := ((locOk_spot laws ok).2.2 n rfl).2
      have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
      have hwbEq : t.wordBytes = 4 ∨ t.wordBytes = 8 := by
        rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
      refine ⟨?_, ?_, hlo⟩
      · simp only [ctxOf_frame, Frame.spillOffset, hwb]
        rcases hwbEq with hwb' | hwb' <;> rw [hwb'] <;> omega
      · simp only [ctxOf_frame, Frame.spillOffset, hwb]; omega⟩

/-- **Spots of moves around a call are apart**: the temporary, the spots of locations selection
accepts, and further allocatable registers and frame words at multiples of `t.wordBytes` below the
data block. -/
private theorem SpotsApart.of_locs {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {base : BitVec t.wordBits} {locs : List (Loc t.Reg)} {extra known : List (Spot t.Reg)}
    (noWrap : base.toNat + (t.frameOf fn).stackBytes < 2 ^ t.wordBits)
    (ok : ∀ l ∈ locs, t.kit.locOk fn l = true)
    (regs : ∀ r, Spot.reg r ∈ extra → r ∈ t.kit.conv.allocatable)
    (slots :
      ∀ o,
        Spot.slot o ∈ extra → o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ (t.frameOf fn).dataOffset) :
    t.SpotsApart
      ⟨base, (t.frameOf fn).stackBytes,
        .reg t.kit.temp :: (locs.map (t.kit.ctxOf fn).spot ++ extra), known⟩ :=
  have := (frame_words (t.frameOf fn)).2.2.2
  SpotsApart.of_words laws.wordBits_eq noWrap
    (fun r hr =>
      (List.mem_cons.mp hr).elim (fun e => .inr (Spot.reg.inj e)) fun hr =>
        (List.mem_append.mp hr).elim
          (fun h =>
            let ⟨l, hl, e⟩ := List.mem_map.mp h
            .inl ((spot_of_locOk laws (ok l hl)).1 r e))
          fun h => .inl (laws.allocatable_ok r (regs r h)).2)
    (fun o ho =>
      (List.mem_cons.mp ho).elim (fun e => by cases e) fun ho =>
        (List.mem_append.mp ho).elim
          (fun h =>
            let ⟨l, hl, e⟩ := List.mem_map.mp h
            let ⟨h8, _, _⟩ := (spot_of_locOk laws (ok l hl)).2 o e;
            ⟨h8,
              .inl
                (by
                  dsimp only; omega)⟩)
          fun h =>
          ⟨(slots o h).1,
            .inl
              (by
                have := (slots o h).2; dsimp only; omega)⟩)

/-! ## The arguments -/

/-- **Stores to frame words run**: from a state in the body of a frame, the moves of sources that
hold words, are not scratch registers and are no frame word a move writes, to distinct frame
words at multiples of eight, leave each word holding its source's word, writing only scratch
registers and those words. -/
public theorem stores_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {base : BitVec t.wordBits} {size : Nat} {α : Type} (offset : α → Nat)
    (src : α → Src (Spot t.Reg)) :
    ∀ (xs : List α) (state : t.State),
      t.InBody base size state →
        (∀ x ∈ xs,
          offset x % t.wordBytes = 0 ∧
            offset x + t.wordBytes ≤ size ∧
            (t.srcValue state (src x)).isSome ∧
            (∀ r, src x = .loc (.reg r) → r ∉ t.kit.conv.scratch) ∧
            ∀ o,
              src x = .loc (.slot o) →
                o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ size ∧ ∀ y ∈ xs, offset y ≠ o) →
        (xs.map offset).Nodup →
        ∃ next,
          t.Straight (xs.flatMap fun x => t.kit.moveTo (.slot (offset x)) (src x)) state next ∧
            (∀ x ∈ xs, t.spotValue next (.slot (offset x)) = t.srcValue state (src x)) ∧
            ∃ written,
              t.Writes written (xs.map fun x => base.toNat + offset x) state next ∧
                ∀ r ∈ written, r ∈ t.kit.conv.scratch
  | [], state, _, _, _ =>
    ⟨state, .nil _, fun _ h => absurd h List.not_mem_nil, [], Writes.refl _, fun _ h =>
      absurd h List.not_mem_nil⟩
  | x :: rest, state, body, each, nodup => by
    obtain ⟨h8, fits, held, notScratch, -⟩ := each x List.mem_cons_self;
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨mid, run, value, written, writes, which⟩ :=
      patterns.moveTo_runs base size state (.slot (offset x)) (src x) v body fits
        (fun r e hs => absurd hs (notScratch r e)) hv
    have scratch r (h : r ∈ written) : r ∈ t.kit.conv.scratch :=
      (which r h).elim (fun h => by cases h)
        (·.elim (fun ⟨e, _⟩ => e ▸ laws.moveScratch_scratch) (·.1))
    have := body.noWrap
    have same y (hy : y ∈ rest) : t.srcValue mid (src y) = t.srcValue state (src y) := by
      obtain ⟨-, -, -, ns', apart⟩ := each y (List.mem_cons_of_mem _ hy)
      cases e : src y with
      | imm _ => rfl
      | loc s =>
        cases s with
        | reg r => exact writes.regs r fun hw => ns' r e (scratch r hw)
        | slot o =>
          obtain ⟨_, _, ne⟩ := apart o e; have := ne x List.mem_cons_self
          exact
            writes.slot_apart (run.sp.trans body.sp) body.sp body.defined fun w hw => by
              simp only [spotWords, List.mem_singleton] at hw; subst hw;
              rw [wordAt_addr _ (by omega)]
              rcases laws.wordBits_eq with hbits | hbits <;>
                simp only [SelTarget.wordBytes, hbits] at * <;>
                omega
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    obtain ⟨next, runRest, valuesRest, writtenRest, writesRest, whichRest⟩ :=
      stores_run laws patterns offset src rest mid (body.of_writes writes run.sp)
        (fun y hy =>
          let ⟨a, b, c, d, e⟩ := each y (List.mem_cons_of_mem _ hy)
          ⟨a, b, same y hy ▸ c, d, fun o h =>
            ⟨(e o h).1, (e o h).2.1, fun z hz => (e o h).2.2 z (List.mem_cons_of_mem _ hz)⟩⟩)
        nodup.2
    refine
      ⟨next, run.append runRest, fun y hy => ?_, written ++ writtenRest, writes.trans writesRest,
        fun r h => (List.mem_append.mp h).elim (scratch r) (whichRest r)⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [writesRest.slot_apart (runRest.sp.trans (run.sp.trans body.sp)) (run.sp.trans body.sp)
          (writes.defined body.defined)
          (fun w hw => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw; have := each z (List.mem_cons_of_mem _ hz);
            have := nodup.1 z hz; rw [wordAt_addr _ (by omega)]
            rcases laws.wordBits_eq with hbits | hbits <;>
              simp only [SelTarget.wordBytes, hbits] at * <;>
              omega),
        value, hv]
    · rw [valuesRest y hy, same y hy]

/-- The outgoing words of a call fit in the frame's outgoing area. -/
private theorem outArgWords_le {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {sym : String} {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : fn.code[pc]? = some (.call sym args dsts cCall)) :
    args.length - t.kit.conv.args.length ≤ (t.frameOf fn).outArgWords ∧
      t.wordBytes * (t.frameOf fn).outArgWords ≤ (t.frameOf fn).dataOffset :=
  ⟨by
    rw [← laws.frameConv_argRegCount];
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩), by
    have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
    simp only [Frame.dataOffset, roundUp16, hwb]; omega⟩

/-- **The arguments of a call are placed** where the convention puts them, by stores of the stack
arguments, which read Lin's locations above the outgoing words, and the parallel move of the
register arguments to the registers `argRegs`, which writes no word. -/
private theorem call_args_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : fn.code[lin.pc]? = some (.call sym args dsts cCall)) {argCode : List t.Instr}
    {argRegs : List t.Reg} (nodup : argRegs.Nodup)
    (argOk : ∀ r ∈ argRegs, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.conv.callerSaved)
    (long : t.kit.conv.args.length ≤ argRegs.length)
    (hcode :
      t.kit.parallelMove t.kit.temp (regMoves argRegs (args.map (t.kit.ctxOf fn).src)) =
        .ok argCode) :
    ∃ mid,
      t.Straight (t.kit.stackArgCode argRegs (args.map (t.kit.ctxOf fn).src) ++ argCode) mach mid ∧
        ((∀ i (h : i < argRegs.length) (h' : i < (Lin.Operand.evalList lin.vals args).length),
            t.regs mid argRegs[i] = some (Lin.Operand.evalList lin.vals args)[i]) ∧
          ∀ i (h : i < (Lin.Operand.evalList lin.vals args).length),
            argRegs.length ≤ i →
              t.wordAt mid frameAt.sp (t.wordBytes * (i - argRegs.length)) =
                some (Lin.Operand.evalList lin.vals args)[i]) ∧
        t.PreWrites fn frameAt mach mid := by
  let ctx := t.kit.ctxOf fn; let srcs := args.map ctx.src;
  let stack := (srcs.drop argRegs.length).zipIdx
  have reads := (liveAt laws ok hget).reads; obtain ⟨outLe, outBelow⟩ := outArgWords_le laws hget
  have dl := (frame_words (t.frameOf fn)).2.2.2;
  have evLen : (Lin.Operand.evalList lin.vals args).length = args.length := List.length_map _
  have body : t.InBody frameAt.sp (t.frameOf fn).stackBytes mach := agrees.inBody;
  have := body.noWrap
  have hwb : t.kit.frameConv.wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have hwbPos : 0 < t.wordBytes := by rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  have bound n (hn : n < args.length - argRegs.length) :
    t.wordBytes * n + t.wordBytes ≤ t.wordBytes * (t.frameOf fn).outArgWords := by
    have := Nat.mul_le_mul_left t.wordBytes (show n + 1 ≤ (t.frameOf fn).outArgWords by omega)
    rwa [Nat.mul_add_one] at this
  have used a (ha : a ∈ args) l (e : a = .loc l) : l ∈ usesOf (.call sym args dsts cCall) :=
    List.mem_flatMap.mpr ⟨a, ha, e ▸ List.mem_singleton_self _⟩
  have argAt :
    ∀ a ∈ args,
      t.srcValue mach (ctx.src a) = some (a.eval lin.vals) ∧
        ∀ s, ctx.src a = .loc s → ∃ l ∈ usesOf (.call sym args dsts cCall), s = ctx.spot l :=
    fun
    | .imm _, _ => ⟨rfl, fun _ e => by cases e⟩
    | .loc l, ha =>
      ⟨agrees.live l (reads l (used _ ha l rfl)), fun s e =>
        ⟨l, used _ ha l rfl, by
          cases e; rfl⟩⟩
  have spotAt l hl := spot_of_locOk laws (live_locOk laws ok (reads l hl))
  have inStack x (hx : x ∈ stack) :=
    And.intro (List.mem_of_mem_drop (List.fst_mem_of_mem_zipIdx hx))
      (by
        have h := List.snd_lt_of_mem_zipIdx hx;
        simp only [List.length_drop, srcs, List.length_map] at h; exact h)
  obtain ⟨mid1, run1, stored, regs1, writes1, scratch1⟩ :=
    stores_run laws patterns (t.wordBytes * ·.2) Prod.fst stack mach body
      (by
        intro x hx; obtain ⟨hsrc, lt⟩ := inStack x hx; obtain ⟨a, ha, e⟩ := List.mem_map.mp hsrc;
        obtain ⟨val, spotOf⟩ := argAt a ha
        refine
          ⟨Nat.mul_mod_right _ _, Nat.le_trans (bound x.2 lt) (Nat.le_trans outBelow dl), by
            rw [← e, val]; rfl, fun r er =>
            let ⟨l, hl, el⟩ := spotOf _ (e.trans er);
            (spotAt l hl).1 r el.symm,
            fun o eo =>
            let ⟨l, hl, el⟩ := spotOf _ (e.trans eo);
            let ⟨h8, hlo, hhi⟩ := (spotAt l hl).2 o el.symm
            ⟨h8, Nat.le_trans hhi dl, fun y hy =>
              Nat.ne_of_lt
                (Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hwbPos)
                    (Nat.le_trans (bound y.2 (inStack y hy).2) (Nat.le_add_right _ _)))
                  hlo)⟩⟩)
      (by
        rw [show stack.map (t.wordBytes * ·.2) = (stack.map Prod.snd).map (t.wordBytes * ·) from
            List.map_map.symm,
          List.zipIdx_map_snd]
        exact
          List.Pairwise.map _ (fun _ _ h e => h (Nat.eq_of_mul_eq_mul_left hwbPos e))
            (List.nodup_range' 1))
  have sp1 := run1.sp.trans agrees.sp
  have argKept a (ha : a ∈ args) : t.srcValue mid1 (ctx.src a) = some (a.eval lin.vals) := by
    rw [← (argAt a ha).1];
    cases a with
    | imm _ => rfl
    | loc l =>
      have hl := used _ ha l rfl; simp only [SelCtx.src, srcValue, spotValue];
      rcases e : ctx.spot l with r | o
      · exact writes1.regs r fun h => (spotAt l hl).1 r e (scratch1 r h)
      · obtain ⟨_, hlo, hhi⟩ := (spotAt l hl).2 o e;
        exact
          writes1.slot_apart sp1 agrees.sp agrees.defined fun w hw => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw; have := bound y.2 (inStack y hy).2;
            rw [wordAt_addr _ (by omega)]; omega
  have argsOk arg (ha : arg ∈ args) : t.OperandOk ctx.frame arg := by
    cases arg with
    | imm _ => trivial
    | loc l =>
      have hok := live_locOk laws ok (reads l (used _ ha l rfl));
      cases l <;>
        simp only [OperandOk, LocOk, SelKit.locOk, ctx, ctxOf_frame, frameOf, Frame.layout,
          List.contains_iff_mem, decide_eq_true_eq] at hok ⊢ <;>
        exact hok
  obtain ⟨mid, run2, regsHeld, regs2, writes2, which2⟩ :=
    regMoves_run (laws.moveLaws patterns) (fun r hr => (laws.allocatable_ok r hr).2) ctx
      laws.frameConv_wordBytes (body.of_writes writes1 run1.sp) nodup (fun r hr => (argOk r hr).1)
      argsOk (vals := Lin.Operand.evalList lin.vals args) evLen.symm
      (fun i hi _ => by
        simp only [Lin.Operand.evalList, List.getElem_map]; exact argKept _ (List.getElem_mem hi))
      hcode
  have spMid := run2.sp.trans sp1
  refine
    ⟨mid, by simpa [SelKit.stackArgCode, hwb] using run1.append run2,
      ⟨regsHeld, fun i h above => ?_⟩, regs1 ++ regs2, _, writes1.trans writes2,
      run2.sp.trans run1.sp, fun r hr =>
      not_callee laws
        ((List.mem_append.mp hr).elim (fun h => .inr (scratch1 r h)) fun h =>
          (which2 r h).imp_left fun h => (argOk r h).2),
      fun w hw => by
      rw [List.append_nil] at hw; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw;
      have := bound y.2 (inStack y hy).2;
      simp only [Frame.spillOffset, show (t.frameOf fn).wordBytes = t.wordBytes from hwb]; omega⟩
  rw [evLen] at h;
  have hv :=
    stored _
      ((List.mk_mem_zipIdx_iff_getElem? (l := srcs.drop argRegs.length) (x := ctx.src args[i]) (i :=
            i - argRegs.length)).mpr
        (by
          simp only [srcs, List.getElem?_drop, List.getElem?_map, Nat.add_sub_of_le above,
            List.getElem?_eq_getElem h, Option.map_some]))
  rw [(argAt _ (List.getElem_mem h)).1] at hv;
  have kept :=
    writes2.slot_apart spMid sp1 (writes1.defined agrees.defined) (offset :=
      t.wordBytes * (i - argRegs.length)) fun _ => False.elim ∘ List.not_mem_nil
  simp only [spotValue, spMid, sp1, Option.bind_some, Lin.Operand.evalList,
    List.getElem_map] at kept hv ⊢;
  exact kept.trans hv

/-- The argument words of a call stay in place whatever the next address is set to. -/
public theorem ArgsAt.withPc {t : SelTarget} (laws : t.Laws) {hiddenResult : Bool} {state : t.State}
    {top : BitVec t.wordBits} {words : List (BitVec t.wordBits)}
    (args : t.ArgsAt hiddenResult state top words) (addr : BitVec t.wordBits) :
    t.ArgsAt hiddenResult (t.withPc state addr) top words :=
  ⟨fun i h h' => by
    rw [laws.regs_withPc]; exact args.regArgs i h h', fun i h above => by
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
    rw [(access_of_regions regions _ _).1]; exact view.readable a h, fun a h => by
    rw [(access_of_regions regions _ _).2]; exact view.writable a h⟩

/-- Hiding a range that is already hidden hides nothing more. -/
private theorem hide_hidden {hidden : Nat → Bool} {low count : Nat}
    (inside : ∀ a, inRange low count a = true → hidden a = true) :
    (fun a => hidden a || inRange low count a) = hidden :=
  funext fun a => by
    cases e : inRange low count a <;> simp only [e, Bool.or_false, Bool.or_true, inside a]

/-- A return as `ExitOk` says from one entry is one from another entry with the same kept
registers and regions and the same bytes outside a wider stack. -/
private theorem ExitOk.reenter {t : SelTarget} {entry entry' final : t.State}
    {sp retAddr : BitVec t.wordBits} {need need' : Nat} {hidden : Nat → Bool}
    {outcome : CallOutcome t.wordBits} (exit : t.ExitOk entry sp retAddr need hidden outcome final)
    (wider : need ≤ need') (kept : ∀ r ∈ t.keptRegs, t.regs entry r = t.regs entry' r)
    (regions : (t.mem entry).regions = (t.mem entry').regions)
    (bytes :
      ∀ a,
        inRange (sp.toNat + t.retBytes - need') need' a = false →
          (t.mem entry).bytes a = (t.mem entry').bytes a) :
    t.ExitOk entry' sp retAddr need' hidden outcome final :=
  { exit with
    kept := fun r hr => (exit.kept r hr).trans (kept r hr)
    mem := fun a out => by
      rw [exit.mem a
          (by
            rw [inRange_false_iff] at out ⊢; omega),
        bytes a out]
    regions := exit.regions.trans regions }

/-- A return as `ExitOk` says, from a call whose stack holds a return address and lies below the
frame, which is hidden from Lin, keeps the frame, with Lin's memory the outcome's. -/
private theorem ExitOk.frameKept {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) t.wordBits} {state final : t.State} {retAddr : BitVec t.wordBits}
    {need : Nat} {outcome : CallOutcome t.wordBits}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (exit :
      t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes) retAddr need
        (frameAt.hidden (t.frameOf fn)) outcome final)
    (room : t.retBytes ≤ need) (below : frameAt.low + need ≤ frameAt.sp.toNat) :
    t.FrameKept frameAt (t.frameOf fn) state final outcome.mem := by
  have top :
    (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = frameAt.sp.toNat :=
    sub_ofNat_toNat_add frameAt.sp (by omega)
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := agrees.frameTop
  refine
    ⟨by rw [exit.spKept, BitVec.sub_add_cancel, agrees.sp], fun r h =>
      exit.kept r (List.mem_cons_of_mem _ h), fun r hr h => by
      rw [exit.kept r hr]; exact h,
      ⟨fun a h => by
        rw [exit.mem a
            (by
              rw [top, inRange_false_iff];
              exact
                (Nat.lt_or_ge a _).imp_right fun _ =>
                  Nat.le_of_not_lt fun _ => by
                    cases (FrameAt.below_hidden frameTop (by omega) (by omega)).symm.trans h),
          h];
        rfl, exit.readable, exit.writable⟩,
      fun a h out => by
      rw [exit.mem a
          (by
            rw [inRange_false_iff]; omega),
        h];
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

/-- Symbol lookup, stack room and hidden caller stack range for `call_runs` and `hcall_runs`. -/
private theorem call_sym_room {t : SelTarget} (laws : t.Laws)
    {image frameAt lin lin' mach sym args dsts cCall index state outcome}
    (at_ : t.CallStepAt image frameAt lin lin' mach)
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts cCall))
    (call : t.CallAt image frameAt lin index sym (Lin.Operand.evalList lin.vals args) state)
    (meaning :
      image.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome) :
    ∃ addr,
      image.placement.symbolAddr sym = some addr ∧
        t.retBytes ≤ image.placement.symbolStack sym ∧
        frameAt.low + image.placement.symbolStack sym ≤ frameAt.sp.toNat ∧
        (t.mem state).writable (frameAt.sp.toNat - t.retBytes) t.retBytes = true ∧
        ∀ low ≤ image.placement.symbolStack sym,
          ∀ a,
            inRange (frameAt.sp.toNat - low) low a = true →
              frameAt.hidden (t.frameOf image.fn) a = true := by
  have agrees := call.agrees; have frameTop := agrees.frameTop; rw [ctxOf_frame] at frameTop
  have := at_.stack; have := at_.low; have := agrees.stackWritable.1;
  obtain ⟨bytes, hpatch, -⟩ := at_.placed.placed
  obtain ⟨addr, haddr⟩ :=
    laws.call_symbol image.placement image.instrs image.asm bytes index sym at_.placed.assembled
      hpatch call.instr
  have :
    (t.frameOf image.fn).stackBytes + image.placement.symbolStack sym ≤
      t.stackNeed image.placement image.fn := by
    unfold stackNeed; apply Nat.add_le_add_left;
    exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)
  have room := at_.placed.callees.stackRoom sym (mem_callSyms hget) addr _ _ _ _ haddr meaning
  exact
    ⟨addr, haddr, room, by omega, writable_sub agrees.stackWritable.2 (by omega) (by omega),
      fun _ _ _ h => by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h;
      exact FrameAt.below_hidden frameTop (by omega) (by omega)⟩

/-- Packages a one-step C-call result into the `call_runs` / `hcall_runs` conclusion. -/
private theorem ccall_done {t : SelTarget} {image : t.SelImage} {frameAt lin} {sym : String}
    {index state next outcome outcome'} (hmem : outcome'.mem = outcome.mem)
    (agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin state)
    (room : t.retBytes ≤ image.placement.symbolStack sym)
    (below : frameAt.low + image.placement.symbolStack sym ≤ frameAt.sp.toNat)
    (hstep : t.step image.env state = some next)
    (exit :
      t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr image.placement image.asm (index + 1) t.wordBits) t.retBytes
        (frameAt.hidden (t.frameOf image.fn)) outcome' next) :
    ∃ steps final,
      (∀ callCost, image.CostsLe callCost → steps ≤ 1 + callCost sym) ∧
        t.stepN image.env steps state = some final ∧
        t.SpWithin image.env state steps frameAt.low frameAt.top ∧
        ((t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
              (codeAddr image.placement image.asm (index + 1) t.wordBits)
              (image.placement.symbolStack sym) (frameAt.hidden (t.frameOf image.fn)) outcome'
              final ∧
            t.FrameKept frameAt (t.frameOf image.fn) state final outcome.mem) ∨
          t.ExitedEarly outcome final) :=
  let e := exit.reenter room (fun _ _ => rfl) rfl fun _ _ => rfl
  ⟨1, next, fun _ _ => Nat.le_add_right 1 _, by simp only [stepN, hstep, Option.bind_some],
    SpWithin.one agrees.spIn hstep
      ⟨frameAt.sp, by rw [exit.spKept, BitVec.sub_add_cancel], agrees.stackWritable.1,
        agrees.frameTop ▸ Nat.le_add_right _ _⟩,
    .inl ⟨e, hmem ▸ e.frameKept agrees room below⟩⟩

/-- **A call returns as `ExitOk` says**, keeping the frame, or ends the process on the way, within
the call's stack. A C function's call is one step (`ccall_step`), when the symbol is not one the
target calls its own way at a C entry; otherwise `call_step` enters the callee, whose code realises
its meaning under the convention of its signature. -/
public theorem call_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts cCall)) {index : Nat}
    {state : t.State}
    (call : t.CallAt image frameAt lin index sym (Lin.Operand.evalList lin.vals args) state)
    (notHidden :
      t.kit.conv.hiddenArgs.isSome →
        image.fn.hiddenCalls.contains sym = true →
        ∀ addr, image.placement.symbolAddr sym = some addr → t.cCall image.env addr = none)
    {outcome : CallOutcome t.wordBits}
    (meaning :
      image.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome) :
    ∃ steps final,
      (∀ callCost, image.CostsLe callCost → steps ≤ 1 + callCost sym) ∧
        t.stepN image.env steps state = some final ∧
        t.SpWithin image.env state steps frameAt.low frameAt.top ∧
        ((t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
              (codeAddr image.placement image.asm (index + 1) t.wordBits)
              (image.placement.symbolStack sym) (frameAt.hidden (t.frameOf image.fn)) outcome
              final ∧
            t.FrameKept frameAt (t.frameOf image.fn) state final outcome.mem) ∨
          t.ExitedEarly outcome final) := by
  have placed := at_.placed; have agrees := call.agrees; have called := mem_callSyms hget;
  have frameTop : frameAt.sp.toNat + (t.frameOf image.fn).stackBytes = frameAt.top :=
    agrees.frameTop
  obtain ⟨addr, haddr, room, below, callerWritable, stackIn⟩ :=
    call_sym_room laws at_ hget call meaning
  have symLe : image.placement.symbolStack sym ≤ frameAt.sp.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) below
  have spGeRet : t.retBytes ≤ frameAt.sp.toNat := Nat.le_trans room symLe;
  have aligned := agrees.inBody.aligned; have placedIn := placed.placedIn call.codeIn
  cases hc : t.cCall image.env addr with
  | some
    cMeaning =>
    have notListed h :=
      Bool.eq_false_iff.mpr fun l => by
        rw [notHidden h l addr haddr] at hc; cases hc
    obtain ⟨next, hstep, exit⟩ :=
      patterns.ccall_step image.env image.placement image.instrs image.asm state index sym addr
        frameAt.sp cMeaning _ lin.mem _ outcome placedIn call.instr call.pc agrees.running haddr hc
        (fun h => by
          cases e : t.cHiddenAt image.env addr; rfl;
          have h' := (placed.callees.hiddenAt h sym called addr haddr (hc ▸ rfl)).mpr e;
          rw [notListed h] at h'; cases h')
        agrees.sp aligned spGeRet callerWritable agrees.defined agrees.keptDefined
        (call.args.congr (t.kit.conv.argRegs_ordinary notListed))
        (by
          rw [hide_hidden (stackIn _ room)]; exact agrees.mem)
        (placed.callees.realiseC sym called addr cMeaning haddr hc _ _ _ _ (agrees.world ▸ meaning))
    exact ccall_done rfl agrees room below hstep exit
  | none =>
    obtain ⟨next, hstep, pcN, spN, retN, regsN, bytesN, regionsN, undefN, worldN, exitN⟩ :=
      patterns.call_step image.env image.placement image.instrs image.asm state index sym addr
        frameAt.sp placedIn call.instr call.pc agrees.running haddr hc agrees.sp aligned spGeRet
        callerWritable agrees.defined
    have top :
      (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes).toNat + t.retBytes = frameAt.sp.toNat :=
      sub_ofNat_toNat_add frameAt.sp spGeRet
    have belowSym : frameAt.low ≤ frameAt.sp.toNat - image.placement.symbolStack sym :=
      Nat.le_sub_of_add_le below
    have outside a
      (h :
        inRange (frameAt.sp.toNat - image.placement.symbolStack sym)
            (image.placement.symbolStack sym) a =
          false) :=
      bytesN a
        (inRange_false_iff.mpr <|
          (inRange_false_iff.mp h).imp (Nat.lt_of_lt_of_le · (Nat.sub_le_sub_left room _)) fun le =>
            by
            rw [Nat.sub_add_cancel spGeRet]; rw [Nat.sub_add_cancel symLe] at le; exact le)
    have ⟨outLe, outBelow⟩ := outArgWords_le laws hget;
    have long := laws.argRegs_long (image.fn.hiddenCalls.contains sym)
    obtain ⟨steps, final, hrun, hexit, within, stepsLe⟩ :=
      placed.callees.realise sym called addr haddr hc next
        (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
        (codeAddr image.placement image.asm (index + 1) t.wordBits)
        (Lin.Operand.evalList lin.vals args) lin.mem (frameAt.hidden (t.frameOf image.fn)) outcome
        (placedIn.of_kept (laws.step_kept _ _ _ hstep)).codeIn
        { pc := pcN, running := exitN, spAt := spN,
          aligned := by
            rw [top]; exact aligned,
          retAt := retN,
          keptDefined := fun r hr => regsN false r (.inr hr) ▸ agrees.keptDefined r hr,
          noWrap := by
            rw [top]; exact frameAt.sp.isLt,
          stackRoom :=
            ⟨by
              have h :=
                Nat.le_sub_of_add_le
                  (top ▸
                    Nat.add_comm t.retBytes _ ▸
                    Nat.le_trans (Nat.add_le_add_right at_.low _) below);
              rwa [Nat.add_sub_cancel] at h, by
              rw [top, (access_of_regions regionsN _ _).2];
              exact
                writable_sub agrees.stackWritable.2 belowSym
                  (by
                    rw [Nat.add_sub_of_le
                        (Nat.le_trans agrees.stackWritable.1 (frameTop ▸ Nat.le_add_right _ _)),
                      Nat.sub_add_cancel symLe, ← frameTop];
                    exact Nat.le_add_right _ _)⟩,
          args := by
            rw [BitVec.sub_add_cancel];
            refine
              ⟨fun i h h' =>
                (regsN _ _ (.inl (List.getElem_mem h))).trans (call.args.regArgs i h h'),
                fun i h above => ?_⟩
            have fits :
              frameAt.sp.toNat +
                  t.wordBytes *
                    (i - (t.kit.conv.argRegs (image.fn.hiddenCalls.contains sym)).length) <
                2 ^ t.wordBits :=
              Nat.lt_of_le_of_lt
                (Nat.add_le_add_left
                  (Nat.le_trans
                    (Nat.mul_le_mul_left t.wordBytes
                      (Nat.le_trans (Nat.sub_le_sub_left long i)
                        (Nat.le_trans
                          (Nat.sub_le_sub_right
                            (Nat.le_of_lt
                              (by
                                rw [Lin.Operand.evalList, List.length_map] at h; exact h))
                            _)
                          outLe)))
                    (Nat.le_trans outBelow (frame_words (t.frameOf image.fn)).2.2.2))
                  _)
                (frameTop ▸ agrees.noWrap)
            rw [← call.args.stackArgs i h above]; simp only [wordAt, wordAt_addr frameAt.sp fits];
            apply load8_congr regionsN
            · exact fun _ _ =>
                bytesN _
                  (by
                    rw [inRange_false_iff, Nat.sub_add_cancel spGeRet];
                    exact .inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            · exact fun _ _ => by rw [undefN, agrees.defined] }
        (by
          rw [top, hide_hidden (stackIn _ (Nat.le_refl _))];
          exact
            viewOfHidden agrees.mem regionsN fun a h =>
              outside a
                (Bool.eq_false_iff.mpr fun e => by
                  rw [stackIn _ (Nat.le_refl _) a e] at h; cases h))
        undefN
        (by
          rw [worldN, agrees.world]; exact meaning)
    rw [top] at within;
    have one : t.stepN image.env 1 state = some next := by
      simp only [stepN, hstep, Option.bind_some]
    refine
      ⟨1 + steps, final, fun _ le =>
        let ⟨b, hb, hbc⟩ := le sym called;
        Nat.add_le_add_left (Nat.le_trans (stepsLe b hb) hbc) 1,
        by
        rw [stepN_add, one, Option.bind_some]; exact hrun,
        (SpWithin.one agrees.spIn hstep
              ⟨_, spN,
                Nat.le_of_add_le_add_right (top ▸ Nat.le_trans (Nat.add_le_add_left room _) below),
                Nat.le_trans (Nat.le_add_right _ _)
                  (by
                    rw [top, ← frameTop]; exact Nat.le_add_right _ _)⟩).append
          one fun k s hk hs => (within k s hk hs).widen belowSym (frameTop ▸ Nat.le_add_right _ _),
        hexit.imp_left fun exit =>
          let e :=
            exit.reenter (Nat.le_refl _) (fun r hr => regsN false r (.inr hr)) regionsN
              (fun a h => outside a (by rwa [top] at h));
          ⟨e, e.frameKept agrees room below⟩⟩

/-- **A call of a function whose result goes through a hidden pointer returns as `ExitOk` says**
but for the result words, keeping the frame, or ends the process on the way, on a target that calls
such a function its own way. A C function's call is one step (`hccall_step`), and any other callee
returns as `call_runs` says, with result words the caller does not read. -/
public theorem hcall_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts cCall))
    (isSome : t.kit.conv.hiddenArgs.isSome) (isHidden : image.fn.hiddenCalls.contains sym = true)
    {index : Nat} {state : t.State}
    (call : t.CallAt image frameAt lin index sym (Lin.Operand.evalList lin.vals args) state)
    {outcome : CallOutcome t.wordBits}
    (meaning :
      image.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem = some outcome) :
    ∃ steps final,
      (∀ callCost, image.CostsLe callCost → steps ≤ 1 + callCost sym) ∧
        t.stepN image.env steps state = some final ∧
        t.SpWithin image.env state steps frameAt.low frameAt.top ∧
        ((t.ExitOk state (frameAt.sp - BitVec.ofNat t.wordBits t.retBytes)
              (codeAddr image.placement image.asm (index + 1) t.wordBits)
              (image.placement.symbolStack sym) (frameAt.hidden (t.frameOf image.fn))
              { outcome with results := [] } final ∧
            t.FrameKept frameAt (t.frameOf image.fn) state final outcome.mem) ∨
          t.ExitedEarly outcome final) := by
  have placed := at_.placed; have agrees := call.agrees; have called := mem_callSyms hget
  obtain ⟨addr, haddr, room, below, callerWritable, stackIn⟩ :=
    call_sym_room laws at_ hget call meaning
  cases hc : t.cCall image.env addr with
  | none =>
    obtain ⟨steps, final, stepsLe, run, within, exit⟩ :=
      call_runs laws patterns at_ hget call
        (fun _ _ addr' found => by
          rw [haddr] at found; cases found; exact hc)
        meaning
    exact
      ⟨steps, final, stepsLe, run, within,
        exit.imp_left fun ⟨exit, kept⟩ =>
          ⟨{ exit with results := fun _ h => absurd h (Nat.not_lt_zero _) }, kept⟩⟩
  | some
    cMeaning =>
    have hiddenAt := (placed.callees.hiddenAt isSome sym called addr haddr (hc ▸ rfl)).mp isHidden
    obtain ⟨next, hstep, exit⟩ :=
      patterns.hccall_step image.env image.placement image.instrs image.asm state index sym addr
        frameAt.sp cMeaning _ lin.mem _ outcome isSome (placed.placedIn call.codeIn) call.instr
        call.pc agrees.running haddr hc hiddenAt agrees.sp agrees.inBody.aligned
        (Nat.le_trans room (Nat.le_trans (Nat.le_add_left _ _) below)) callerWritable agrees.defined
        agrees.keptDefined (isHidden ▸ call.args)
        (by
          rw [hide_hidden (stackIn t.retBytes room)]; exact agrees.mem)
        (placed.callees.realiseC sym called addr cMeaning haddr hc _ _ _ _ (agrees.world ▸ meaning))
    exact ccall_done rfl agrees room below hstep exit

/-! ## The results -/

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
private def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

/-- A call's results are ready to move from the result registers to as many distinct accepted
destinations, in the body of the frame. This is proof-only evidence. -/
private structure ResultsReady (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (final : t.State) (dsts : List (Loc t.Reg)) (results : List (BitVec t.wordBits)) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody frameAt.sp (t.frameOf fn).stackBytes final
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ dsts, t.kit.locOk fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : (dsts.map (t.kit.ctxOf fn).spot).Nodup
  /-- there are as many destinations as result words, no more than the result registers -/
  count : dsts.length = results.length ∧ dsts.length ≤ t.kit.conv.results.length
  /-- the result words are in the result registers -/
  held :
    ∀ i (h : i < results.length) (h' : i < t.kit.conv.results.length),
      t.regs final t.kit.conv.results[i] = some results[i]

/-- **The result moves place the result words.** After a callee returns, the parallel move of the
result words leaves each in its destination's spot, writing only the destinations' spots and
scratch registers and keeping the stack pointer. -/
private theorem call_results_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt} {final : t.State} {dsts : List (Loc t.Reg)}
    {results : List (BitVec t.wordBits)} (ready : t.ResultsReady fn frameAt final dsts results)
    {code : List t.Instr}
    (hcode :
      t.kit.parallelMove t.kit.temp
          (resultMoves (dsts.map (t.kit.ctxOf fn).spot) t.kit.conv.results) =
        .ok code) :
    ∃ after,
      t.Straight code final after ∧
        t.regs after t.sp = t.regs final t.sp ∧
        (∃ regs,
          t.Writes regs ((dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords frameAt.sp)) final
              after ∧
            ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ dsts) ∧
        ∀ j (h : j < dsts.length) (h' : j < results.length),
          t.spotValue after ((t.kit.ctxOf fn).spot dsts[j]) = some results[j] := by
  have ⟨count, le⟩ := ready.count; let ctx := t.kit.ctxOf fn;
  let moves := resultMoves (dsts.map ctx.spot) t.kit.conv.results
  have len : moves.length = dsts.length := by
    simp only [moves, resultMoves, List.length_map, List.length_zip, Nat.min_eq_left le]
  have moveAt j (h : j < dsts.length) :
    moves[j]'(len ▸ h) =
      { dst := ctx.spot dsts[j],
        src := .loc (.reg (t.kit.conv.results[j]'(Nat.lt_of_lt_of_le h le))) } := by
    simp only [moves, resultMoves, List.getElem_map, List.getElem_zip]
  obtain ⟨after, run, dstsHeld, ⟨regs, writes, which⟩⟩ :=
    spotMoves_run laws patterns ready.body ready.ok ready.distinct
      ((t.kit.conv.results.take dsts.length).map Spot.reg)
      (fun r hr =>
        let ⟨r', hr', e⟩ := List.mem_map.mp hr;
        Spot.reg.inj e ▸ (laws.results_ok r' (List.mem_of_mem_take hr')).1)
      (fun o ho => by
        obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e)
      moves
      (List.ext_getElem (by simp only [List.length_map, len]) fun j h h' => by
        rw [List.length_map] at h'; simp only [List.getElem_map, moveAt j h']; rfl)
      (fun m hm s e => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm; rw [moveAt j (len ▸ hj)] at e; cases e
        exact
          List.mem_map_of_mem
            (List.mem_iff_getElem.mpr
              ⟨j, by
                simp only [List.length_take, Nat.lt_min];
                exact ⟨len ▸ hj, Nat.lt_of_lt_of_le (len ▸ hj) le⟩, by
                simp only [List.getElem_take]⟩))
      (store := fun s => (t.spotValue final s).getD 0)
      (fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        simp only [List.length_take, Nat.lt_min] at hj;
        simp only [List.getElem_take, spotValue, ready.held j (count ▸ hj.1) hj.2,
          Option.getD_some])
      hcode
  exact
    ⟨after, run, run.sp,
      ⟨regs, writes, fun r hr c =>
        (which r hr).elim
          (fun h => by
            obtain ⟨s, hs, hr'⟩ := List.mem_flatMap.mp h; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs;
            exact mem_spotRegs_spot hr' ▸ hl)
          fun h => absurd c (not_callee laws (.inr h))⟩,
      fun j h h' => by
      have := dstsHeld _ (List.getElem_mem (l := moves) (len ▸ h)); rw [moveAt j h] at this
      simpa only [Src.eval, spotValue, ready.held j h' (Nat.lt_of_lt_of_le h le),
        Option.getD_some] using this⟩

/-! ## The call -/

/-- The pattern of a call: no more result words than result registers, at distinct spots, the
stack arguments, the register arguments and the results moved at once around the call. -/
private theorem selectCall_ok {t : SelTarget} {ctx : SelCtx t.Reg} {sym : String}
    {srcs : List (Src (Spot t.Reg))} {dsts : List (Spot t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectCall ctx sym srcs dsts = .ok pat) :
    ∃ argCode resultCode,
      dsts.length ≤ t.kit.conv.results.length ∧
        allDistinct dsts = true ∧
        t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.args srcs) = .ok argCode ∧
        t.kit.parallelMove t.kit.temp (resultMoves dsts t.kit.conv.results) = .ok resultCode ∧
        pat =
          t.kit.stackArgCode t.kit.conv.args srcs ++ argCode ++ [t.kit.call sym] ++ resultCode := by
  unfold SelKit.selectCall at h;
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  (split at h; · cases h); rename_i notGt; (split at h; · cases h); rename_i distinct
  (split at h; · cases h); rename_i argCode harg; (split at h; · cases h); rename_i resultCode hres;
  cases h
  exact
    ⟨argCode, resultCode, Nat.not_lt.mp notGt, by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using distinct, harg, hres, rfl⟩

/-- The pattern of a call of a function that returns through a hidden pointer: no destination live
after the call, the stack arguments and the register arguments moved at once, and the call. -/
private theorem selectCallHidden_ok {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat} {regs : List t.Reg}
    {sym : String} {srcs : List (Src (Spot t.Reg))} {dsts : List (Loc t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectCallHidden ctx pc regs sym srcs dsts = .ok pat) :
    ∃ argCode,
      (∀ dst ∈ dsts, ctx.live.liveAfterAt pc (t.kit.locIndex dst) = false) ∧
        t.kit.parallelMove t.kit.temp (regMoves regs srcs) = .ok argCode ∧
        pat = t.kit.stackArgCode regs srcs ++ argCode ++ [t.kit.call sym] := by
  unfold SelKit.selectCallHidden at h;
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  (split at h; · cases h); rename_i notAny; (split at h; · cases h); rename_i argCode harg; cases h
  exact
    ⟨argCode, by
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at notAny; exact notAny,
      harg, rfl⟩

/-- Every location live after a call that is not a destination keeps its Lin word in its spot. -/
private theorem call_kept_live {t : SelTarget} (laws : t.Laws)
    {fn instrs frameAt lin mach mid final after sym args dsts cCall outMem vals results loc}
    {setting : Lin.Setting (Loc t.Reg) t.wordBits} (ok : t.SelectOk fn instrs)
    (hget : fn.code[lin.pc]? = some (.call sym args dsts cCall))
    (clob : setting.clobbered = t.kit.conv.callClobbers)
    (hvals :
      Lin.setVals
          (fun l => if setting.clobbered l then setting.junk (lin.calls + 1) l else lin.vals l) dsts
          results =
        some vals)
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach)
    (around : t.Around fn frameAt lin dsts mach mid final after outMem) (hdst : loc ∉ dsts)
    (live : ((t.kit.ctxOf fn).live.liveBefore (lin.pc + 1)).contains (t.kit.locIndex loc) = true) :
    t.spotValue after ((t.kit.ctxOf fn).spot loc) = some (vals loc) := by
  rcases live_after_call laws ok hget live with h | ⟨before, notCaller⟩; · exact absurd h hdst
  have locOk := live_locOk laws ok before; rw [setVals_other hvals hdst, clob]
  cases loc with
  | reg r =>
    obtain ⟨ns, nr⟩ := (locOk_spot laws locOk).2.1 r rfl;
    have callee := (laws.saved_ok r nr ns).1.resolve_left (notCaller r rfl)
    have kept : t.kit.conv.callClobbers (.reg r) = false :=
      Bool.eq_false_iff.mpr fun h => notCaller r rfl (List.contains_iff_mem.mp h)
    simp only [kept, Bool.false_eq_true, ite_false]; rw [← agrees.live (.reg r) before];
    exact around.reg callee hdst
  | stack n =>
    simp only [RegConv.callClobbers, Bool.false_eq_true, ite_false]
    rw [← agrees.live (.stack n) before];
    exact around.slot laws hdst ((locOk_spot laws locOk).2.2 n rfl).1

/-- **The pattern of a call simulates Lin's step**: it places the arguments, calls, and moves the
results. A destination holds its result word, and every other location live after the call is a
callee-saved register, which the callee gives back, or a spill slot, which the callee keeps. -/
public theorem call_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)} {cCall : Bool}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts cCall)) :
    ∃ steps mach', t.CallStepDone image frameAt lin.pc lin' mach steps mach' := by
  have placed := at_.placed; have agrees := at_.at_.agrees; obtain ⟨_, hstep⟩ := at_.step;
  have ok := select_ok placed.selected
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at placed.selected hget
  have hpatLen : pat.length ≤ t.kit.maxInstrLen image.fn := t.kit.maxInstrLen_ge image.fn hget hpat
  have dstOk loc (hl : loc ∈ dsts) :=
    (⟨placed.selected, agrees, hget, hpat, hat, hnext⟩ :
          t.StepAt image.fn image.instrs frameAt lin mach _ pat).locOk
      (.inr hl)
  obtain ⟨outcome, vals, hcall, hvals, rfl⟩ := lin_step_call hget hstep
  have charge c : image.callCharge c lin.pc = c sym := by
    simp only [SelImage.callCharge, hget, Option.map_some, Lin.Instr.callCharge, Option.getD_some]
  have regions := placed.callees.keepsRegions sym (mem_callSyms hget) _ _ _ _ hcall
  rcases selectCallAt_cases hpat with ⟨nh, hpat⟩ | ⟨regs, hk, isHidden, hpat⟩
  · obtain ⟨argCode, resultCode, few, distinct, hargs, hresults, rfl⟩ := selectCall_ok hpat
    have nh : t.kit.conv.hiddenArgs.isSome → image.fn.hiddenCalls.contains sym = false := nh
    obtain ⟨mid, runArgs, argsAt, pre⟩ :=
      call_args_run (argRegs := t.kit.conv.args) laws patterns ok agrees hget
        (laws.argRegs_nodup false) (laws.argRegs_ok false) (laws.argRegs_long false) hargs
    refine
      around_done laws at_
        ⟨by
          rw [List.append_assoc] at hat; exact hat, by
          rw [List.append_assoc] at hnext; exact hnext⟩
        (by simpa [List.append_assoc] using hpatLen)
        ⟨runArgs, pre⟩ fun instr codeIn pre => ?_
    obtain ⟨steps, final, stepsLe, run, within, res⟩ :=
      call_runs laws patterns at_ hget
        ⟨instr, laws.pc_withPc _ _, by
          rw [laws.mem_withPc]; exact codeIn, agrees_at_call agrees pre,
          ((show t.ArgsAt false mid _ _ from ⟨argsAt.1, argsAt.2⟩).congr
              (t.kit.conv.argRegs_ordinary nh).symm |>.withPc
            laws _)⟩
        (fun isSome listed => by
          rw [nh isSome] at listed; cases listed)
        hcall
    refine
      ⟨steps, final, fun c le => charge c ▸ stepsLe c le, run, within,
        res.imp (fun ⟨exit, kept⟩ => ?_) (·.extend (List.prefix_refl _))⟩
    have distinct := allDistinct_nodup distinct; rw [List.length_map] at few
    obtain ⟨len, hset⟩ :=
      setVals_getElem hvals (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) distinct)
    obtain ⟨after, runResults, sp, writes, holds⟩ :=
      call_results_run laws patterns
        ⟨((agrees_at_call agrees pre).past kept exit.world regions).inBody, dstOk, distinct,
          ⟨len, few⟩, exit.results⟩
        hresults
    have around : t.Around image.fn frameAt lin dsts mach _ final after outcome.mem :=
      ⟨agrees, pre, kept, writes, sp, dstOk, fun _ hr => defs_saved laws hget hr⟩
    exact
      ⟨exit.pc, after, runResults,
        around.agrees_after laws exit.world rfl regions fun loc live => by
          by_cases hdst : loc ∈ dsts
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst;
            exact (holds j hj (len ▸ hj)).trans (congrArg some (hset j hj (len ▸ hj)).symm)
          exact call_kept_live laws ok hget rfl hvals agrees around hdst live⟩
  · obtain ⟨argCode, dead, hargs, rfl⟩ := selectCallHidden_ok hpat;
    obtain rfl := t.kit.conv.argRegs_hidden hk
    obtain ⟨mid, runArgs, argsAt, pre⟩ :=
      call_args_run laws patterns ok agrees hget (laws.argRegs_nodup true) (laws.argRegs_ok true)
        (laws.argRegs_long true) hargs
    refine
      around_done laws at_ (post := []) ⟨hat, hnext⟩ hpatLen
        ⟨runArgs, pre⟩ fun instr codeIn pre => ?_
    obtain ⟨steps, final, stepsLe, run, within, res⟩ :=
      hcall_runs laws patterns at_ hget (hk ▸ rfl) isHidden
        ⟨instr, laws.pc_withPc _ _, by
          rw [laws.mem_withPc]; exact codeIn, agrees_at_call agrees pre,
          (show t.ArgsAt (image.fn.hiddenCalls.contains sym) mid _ _ from
                isHidden ▸ ⟨argsAt.1, argsAt.2⟩).withPc
            laws _⟩
        hcall
    refine
      ⟨steps, final, fun c le => charge c ▸ stepsLe c le, run, within,
        res.imp (fun ⟨exit, kept⟩ => ?_) (·.extend (List.prefix_refl _))⟩
    have around : t.Around image.fn frameAt lin dsts mach _ final final outcome.mem :=
      ⟨agrees, pre, kept,
        ⟨[], (Writes.refl _).mono (List.nil_subset _) (List.nil_subset _), fun _ h =>
          absurd h List.not_mem_nil⟩,
        rfl, dstOk, fun _ hr => defs_saved laws hget hr⟩
    exact
      ⟨exit.pc, final, .nil _,
        around.agrees_after laws exit.world rfl regions fun loc live =>
          call_kept_live laws ok hget rfl hvals agrees around
            (fun hd =>
              Bool.false_ne_true
                ((dead loc hd).symm.trans
                  (liveAfterAt_of_succ hget
                    (by simp only [StepAt.successors_next, List.mem_singleton]) live)))
            live⟩

end SelTarget

end Millipede.Backend

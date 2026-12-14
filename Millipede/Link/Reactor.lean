module

public import Millipede.Link.Compose
public import Millipede.Link.ReactorCode
public import Millipede.Link.Machine
public import Millipede.Backend.SelMem
public import Millipede.Backend.SelRuns

/-!
# The reactor simulated by a machine

`reactorSim` proves `ReactorSim` for a Linux target from `ReactorCode.Holds L`, which says what the
build and the loader place: the reactor's code at the entry, patched to reach `init` and `step`,
and the code of `init` and `step`, which realises their Core meanings within their declared stack
and cost, and from a `ReactorRun L`, which says what the target proves about running its own
reactor. The simulation matches the reactor before `init` with the state the loader starts the
program in, the reactor between calls of `step` with the machine at the loop's address, the root in
the reactor's frame, and an ended reactor with an ended machine.

Each call of `init` or `step` is answered by the reactor's own instructions, which the target's
`ReactorRun` runs up to the callee's entry and back to the loop, and the callee's run, which its
realisation gives. The callee returns with the root's final value in the frame, or ends the process
on the way, and the process ends at the first event that ends it, by `stepN_events`, as the source
reactor cuts the call's events. `call_answers` is the call, `after_call` the matching of its end,
`answers` one step of the reactor and `reactorSim` the simulation.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Backend (Placement CodePiece MemView inRange)
open Millipede.Backend.SelTarget (SpWithin)

namespace HeadlineRun

variable (run : HeadlineRun) (L : LinkTarget)

/-- The address of the root, where the reactor's stack pointer sits between its calls: the
reactor's frame lies between it and the top of the stack. -/
def rootAddr : Nat := run.config.stackTop - L.stubStack run.rootBytes

/-- The bottom of the stack region. -/
def stackLow : Nat := run.config.stackTop - run.config.stackSize

/-- The stack pointer of a callee at its entry: the root's address less the stack a call takes for
its return address. -/
def entrySp : BitVec 64 := BitVec.ofNat 64 (run.rootAddr L) - BitVec.ofNat 64 L.retBytes

end HeadlineRun

/-- Where the stack the loader gives and the reactor's frame lie: the frame lies in the region, the
root in the frame, and the region above the first page and at or below `2^47`. This is proof-only
evidence. -/
structure StackFits (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the region is no larger than the address of its top -/
  sized : run.config.stackSize ≤ run.config.stackTop
  /-- the region lies above the first page -/
  above : 8 ≤ run.stackLow
  /-- the top of the stack is at or below `2^47` -/
  below : run.config.stackTop ≤ 2 ^ 47
  /-- the reactor's frame lies in the region -/
  frame : run.stackLow ≤ run.rootAddr L
  /-- the root lies in the reactor's frame -/
  root : run.rootAddr L + run.rootBytes ≤ run.config.stackTop

/-- A run that keeps the stack pointer in bounds keeps it in wider bounds. -/
theorem _root_.Millipede.Backend.SelTarget.SpWithin.widen {t : Backend.SelTarget} {env : t.Env} {state : t.State}
    {steps low high low' high' : Nat} (within : t.SpWithin env state steps low high)
    (lower : low' ≤ low) (higher : high ≤ high') : t.SpWithin env state steps low' high' :=
  fun k reached le ran =>
    Backend.SelTarget.SpIn.widen (within k reached le ran) lower higher

/-! ## The reactor's frame and its calls -/

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- A state inside the reactor's frame, between its calls: the process runs, the stack pointer is
at the root, the registers a call keeps hold values, the stack region may be written, no byte is
undefined, and the program's code is placed. This is proof-only evidence. -/
structure InFrame (code : ReactorCode L run) (state : L.State) : Prop where
  /-- the process runs -/
  running : L.exitStatus state = none
  /-- the stack pointer is at the root -/
  sp : L.regs state L.sp = some (BitVec.ofNat 64 (run.rootAddr L))
  /-- the registers a call keeps hold values -/
  kept : ∀ r ∈ L.keptRegs, (L.regs state r).isSome
  /-- the stack may be written -/
  stack : (L.mem state).writable run.stackLow (run.config.stackTop - run.stackLow) = true
  /-- no byte is undefined -/
  defined : ∀ a, L.undef state a = false
  /-- the code is placed -/
  code : L.CodeIn (run.env L) (L.mem state) code.placement.code

/-- The machine at the entry of a callee the reactor has called with the root's address: the entry
is under the C convention with the root's address as the one argument and the stack pointer of
`entrySp`, no byte is undefined, the stack may be written, and the code is placed. This is
proof-only evidence. -/
structure Entered (code : ReactorCode L run) (callee : Callee) (ret : BitVec 64)
    (entry : L.State) : Prop where
  /-- the entry is under the C convention, returning to `ret` -/
  entryOk : L.EntryOk callee.addr false [BitVec.ofNat 64 (run.rootAddr L)] ret callee.need entry
    (run.entrySp L)
  /-- no byte is undefined -/
  defined : ∀ a, L.undef entry a = false
  /-- the stack may be written -/
  stack : (L.mem entry).writable run.stackLow (run.config.stackTop - run.stackLow) = true
  /-- the code is placed -/
  code : L.CodeIn (run.env L) (L.mem entry) code.placement.code

/-- What the reactor's call of a callee needs: the symbol is placed at the callee's address and is
not the entry of a C function, the callee's stack holds at least the return address and lies in the
stack region below the root, and the region starts above its eighth byte. This is proof-only
evidence. -/
structure CallReaches (code : ReactorCode L run) (callee : Callee) : Prop where
  /-- the symbol's address -/
  placed : code.placement.symbolAddr callee.sym = some callee.addr
  /-- the address is no entry of a C function -/
  noC : L.cCall (run.env L) callee.addr = none
  /-- the callee's stack holds the return address -/
  room : L.retBytes ≤ callee.need
  /-- the callee's stack lies in the stack region, below the root -/
  fits : run.stackLow + callee.need ≤ run.rootAddr L
  /-- the stack region starts above address `8` -/
  above : 8 ≤ run.stackLow

/-- What the reactor needs of a callee whose parameter is the root: the call reaches its code,
which realises its meaning, and the root passes by reference. This is proof-only evidence. -/
structure Callee.Ok (code : ReactorCode L run) (callee : Callee) : Prop where
  /-- the call reaches the code -/
  reaches : code.CallReaches callee
  /-- the code realises the meaning -/
  realises : RealisesCore L (run.env L) code.placement.code callee.addr callee.need callee.cost
    run.entry.reactorSig callee.meaning
  /-- the root passes by reference -/
  conv : Lower.Convention.ofSig .w64 run.entry.reactorSig = .ok reactorConvention

/-- The lowest stack pointer of the program: below the root by the larger callee stack. -/
def lowest (code : ReactorCode L run) : Nat :=
  run.rootAddr L - max code.init.need code.step.need

/-- How a call of `init` or `step` from the reactor ends, as the callee's meaning `r` says: back at
the return address `ret`, inside the reactor's frame, with the call's events and the root's final
value in the frame, or with the process ended at a prefix of the call's events. -/
def CallEnds (code : ReactorCode L run) (ret : BitVec 64) (r : Core.CallResult)
    (final : L.State) : Prop :=
  (code.InFrame final ∧ L.pc final = ret ∧ L.world final = r.world ∧
    ∀ root', r.finals = [root'] → ∃ bytes, run.entry.root.encode .w64 root' = some bytes ∧
      (L.mem final).readBytes (run.rootAddr L) bytes.length = bytes) ∨
  ((L.exitStatus final).isSome ∧ L.world final <+: r.world)

end ReactorCode

/-! ## What a target proves of running its own reactor -/

section Statements

variable {L : LinkTarget} {run : HeadlineRun}

/-- The state the loader starts the machine in: the process runs, no event has happened and the
stack pointer is at the top of the stack. This is proof-only evidence. -/
structure StartOk (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the process runs -/
  running : L.exitStatus (L.start run.loaded) = none
  /-- no event has happened -/
  world : L.world (L.start run.loaded) = []
  /-- the stack pointer is at the top of the stack -/
  sp : L.regs (L.start run.loaded) L.sp = some (BitVec.ofNat 64 run.config.stackTop)

/-- **The reactor's prologue and first call**: from the state the loader starts the machine in, its
own instructions, at most as many as the reactor runs before `init`, set the root to zero and
enter `init` with the root's address, returning to `ret`, and keep the stack pointer between the
callee's entry and the top of the stack. -/
def InitEnters (code : ReactorCode L run) (ret : BitVec 64) : Prop :=
  ∃ (steps : Nat) (entry : L.State), 0 < steps ∧ steps ≤ (L.stubSteps run.rootBytes).1 ∧
    L.stepN (run.env L) steps (L.start run.loaded) = some entry ∧ code.Entered code.init ret entry ∧
    L.world entry = L.world (L.start run.loaded) ∧
    (L.mem entry).readBytes (run.rootAddr L) run.rootBytes = List.replicate run.rootBytes 0 ∧
    L.SpWithin (run.env L) (L.start run.loaded) steps (run.rootAddr L - L.retBytes)
      run.config.stackTop

/-- **The reactor's call of `step`**: from a state in the reactor's frame at the loop's address,
its own instructions enter `step` with the root's address, returning to `ret`, keeping the events
and every byte from the root up, and the stack pointer between the callee's entry and the root. The
instructions to the entry and the `tail` after the return add up to at most the reactor's own
instructions of a round. -/
def StepEnters (code : ReactorCode L run) (loop ret : BitVec 64) (tail : Nat) : Prop :=
  ∀ state, code.InFrame state → L.pc state = loop →
    ∃ (steps : Nat) (entry : L.State), 0 < steps ∧ steps + tail ≤ (L.stubSteps run.rootBytes).2 ∧
      L.stepN (run.env L) steps state = some entry ∧ code.Entered code.step ret entry ∧
      L.world entry = L.world state ∧
      (∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a) ∧
      L.SpWithin (run.env L) state steps (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- **The reactor's return to its loop**: from a state in the reactor's frame at the address `step`
returns to, at most `tail` of its own instructions reach the loop's address, in the frame, with the
same events and memory, keeping the stack pointer at the root. -/
def StepReturns (code : ReactorCode L run) (ret loop : BitVec 64) (tail : Nat) : Prop :=
  ∀ state, code.InFrame state → L.pc state = ret →
    ∃ (steps : Nat) (next : L.State), steps ≤ tail ∧ L.stepN (run.env L) steps state = some next ∧
      code.InFrame next ∧ L.pc next = loop ∧ L.world next = L.world state ∧
      L.mem next = L.mem state ∧
      L.SpWithin (run.env L) state steps (run.rootAddr L) (run.rootAddr L)

end Statements

/-- What a Linux target proves about running its own reactor, the instructions of
`LinkTarget.reactorInstrs`, once for every run of every program. This is data, the addresses the
reactor's instructions reach, with proof-only evidence about running them. -/
structure ReactorRun (L : LinkTarget) where
  /-- the address of the reactor's loop, which the call of `init` returns to and the call of `step`
  starts from -/
  loopAddr : ∀ {run : HeadlineRun}, ReactorCode L run → BitVec 64
  /-- the address the call of `step` returns to -/
  stepRet : ∀ {run : HeadlineRun}, ReactorCode L run → BitVec 64
  /-- the instructions that run between the return of `step` and the loop's address -/
  tailSteps : Nat → Nat
  /-- the reactor's frame holds the root -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes
  /-- the loader starts the machine as `StartOk` says -/
  start : ∀ {run : HeadlineRun}, run.Assumptions L.target → StartOk L run
  /-- the reactor's prologue and call of `init` are run -/
  initEnters : ∀ {run : HeadlineRun}, run.Assumptions L.target → (code : ReactorCode L run) →
    code.CallReaches code.init → InitEnters code (loopAddr code)
  /-- the reactor's call of `step` is run -/
  stepEnters : ∀ {run : HeadlineRun}, run.Assumptions L.target → (code : ReactorCode L run) →
    code.CallReaches code.step →
      StepEnters code (loopAddr code) (stepRet code) (tailSteps run.rootBytes)
  /-- the reactor's return to its loop is run -/
  stepReturns : ∀ {run : HeadlineRun}, run.Assumptions L.target → (code : ReactorCode L run) →
    StepReturns code (stepRet code) (loopAddr code) (tailSteps run.rootBytes)

/-! ## A call of the reactor -/

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- The stack the loader gives and the reactor's frame lie as `StackFits` says, when the frame
holds the root. -/
theorem stackFits (holds : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes)
    (assumptions : run.Assumptions L.target) (code : ReactorCode L run) : StackFits L run := by
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := L) assumptions.loads
  have fits := code.initCode.fits
  have holds := holds run.rootBytes
  refine ⟨sized, ?_, below, ?_, ?_⟩ <;> simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow] at * <;>
    omega

/-- A callee of the reactor, as the build places it, is what the reactor needs. -/
theorem callee_ok (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) {stubSteps : Nat} {callee : Callee}
    (entryCode : EntryCode L run code.placement stubSteps callee) : Callee.Ok code callee := by
  obtain ⟨-, -, -, linked⟩ := linkUnits_root assumptions.links
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := L) assumptions.loads
  have fits := entryCode.fits
  refine ⟨⟨entryCode.placed, entryCode.noC, entryCode.room, ?_, ?_⟩,
    entryCode.realises, linked⟩ <;> simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow] at * <;>
    omega

/-- **A call of the reactor is answered by the callee's run.** From the callee's entry, with the
root's encoding at the root's address, the machine runs the callee to a return to the reactor's
frame or to the end of the process, as `CallEnds` says, within the callee's cost, keeping the stack
pointer within the callee's stack and the root's address. -/
theorem call_answers (proved : L.Facts) {code : ReactorCode L run} (fits : StackFits L run)
    {callee : Callee} (ok : Callee.Ok code callee) {ret : BitVec 64} {entry : L.State}
    (entered : code.Entered callee ret entry) {root : Core.Val} {bytes : List UInt8}
    (encoded : run.entry.root.encode .w64 root = some bytes)
    (held : (L.mem entry).readBytes (run.rootAddr L) bytes.length = bytes) {r : Core.CallResult}
    (called : callee.meaning [root] (L.world entry) = some r) :
    ∃ (steps : Nat) (final : L.State), L.stepN (run.env L) steps entry = some final ∧
      (∀ c, callee.cost = some c → steps ≤ c) ∧
      L.SpWithin (run.env L) entry steps (run.rootAddr L - callee.need) (run.rootAddr L) ∧
      code.CallEnds ret r final := by
  have rootFits := fits.root
  have below := fits.below
  have room := ok.reaches.room
  have calleeFits := ok.reaches.fits
  have rootNat : (BitVec.ofNat 64 (run.rootAddr L)).toNat = run.rootAddr L := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have spNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes := by
    simp only [HeadlineRun.entrySp]
    rw [ofNat_sub_ofNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have spTop : (run.entrySp L).toNat + L.retBytes = run.rootAddr L := by omega
  have length : bytes.length = run.rootBytes :=
    (Core.Layout.roundTrip .w64 run.entry.root root bytes encoded).1
  -- the callee's view: the root alone, which lies above the callee's stack
  let linMem : Memory := rootView (L.mem entry) (run.rootAddr L) run.rootBytes
  have inRoot : ∀ a, linMem.readable a 1 = true →
      run.rootAddr L ≤ a ∧ a < run.rootAddr L + run.rootBytes := by
    intro a readable
    simpa [linMem, rootView, Memory.readable, Region.contains] using readable
  have machWritable : ∀ a, run.rootAddr L ≤ a → a < run.rootAddr L + run.rootBytes →
      (L.mem entry).writable a 1 = true :=
    fun a lo hi => Backend.SelTarget.writable_sub entered.stack (by simp only [HeadlineRun.stackLow] at *; omega)
      (by simp only [HeadlineRun.stackLow] at *; omega)
  have view : MemView linMem (L.mem entry) (fun a => false || callStack L (run.entrySp L) callee.need a) := by
    refine ⟨fun _ _ => rfl, fun a readable => ?_, fun a writable => ?_⟩
    · obtain ⟨lo, hi⟩ := inRoot a readable
      refine ⟨Memory.readable_of_writable (machWritable a lo hi), ?_⟩
      simp only [callStack, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    · obtain ⟨lo, hi⟩ := inRoot a (Memory.readable_of_writable writable)
      exact machWritable a lo hi
  have writableRoot : linMem.writable (run.rootAddr L) bytes.length = true := by
    simp [linMem, rootView, Memory.writable, Region.contains, length]
  have heldView : linMem.readBytes (run.rootAddr L) bytes.length = bytes :=
    (Memory.readBytes_congr (mem' := linMem) (mem := L.mem entry) fun i _ => rfl).trans held
  have viewIs : Lower.callView .w64 run.entry.reactorSig reactorConvention [root]
      [run.rootAddr L] linMem = ⟨true, [⟨run.rootAddr L, bytes.length, true⟩]⟩ :=
    callView_root (rootTy := run.entry.root) encoded heldView writableRoot
      (by rw [length]; simp only [Core.Width.w64]; unfold HeadlineRun.rootBytes at *; omega)
  have argsNat : [BitVec.ofNat 64 (run.rootAddr L)].map BitVec.toNat = [run.rootAddr L] := by
    simp [rootNat]
  -- the root passes by reference and the result is `Unit`, so no hidden result pointer is passed
  have notHidden : Lower.Convention.hiddenOf .w64 run.entry.reactorSig = false := by
    simp [Lower.Convention.hiddenOf, ok.conv, reactorConvention, Lower.ResultClass.isHidden]
  obtain ⟨outcome, steps, final, represents, ran, exit, within, cost⟩ :=
    ok.realises entry (run.entrySp L) ret [BitVec.ofNat 64 (run.rootAddr L)] linMem (fun _ => false)
      reactorConvention [root] r entered.code (notHidden ▸ entered.entryOk) view entered.defined ok.conv
      (by rw [argsNat, viewIs]) called
  rw [argsNat, viewIs] at represents
  refine ⟨steps, final, ran, cost, by rw [spTop] at within; exact within, ?_⟩
  rcases exit with returned | ended
  · refine Or.inl ⟨⟨returned.running, ?_, fun reg member => ?_, ?_, returned.defined, ?_⟩,
      returned.pc, returned.world.trans represents.world, fun root' finals => ?_⟩
    · rw [returned.spKept]
      simp [HeadlineRun.entrySp, BitVec.sub_add_cancel]
    · rw [returned.kept reg member]
      exact entered.entryOk.keptDefined reg member
    · simpa [Memory.writable, returned.regions] using entered.stack
    · exact proved.codeKept _ steps entry final _ ran entered.code
    · have finalsHeld := represents.finals
      rw [finals] at finalsHeld
      obtain ⟨bytes', encoded', held'⟩ := finalsRepresent_root finalsHeld
      refine ⟨bytes', encoded', ?_⟩
      refine Eq.trans (Memory.readBytes_congr (mem := outcome.mem) fun i _ => ?_) held'
      rw [returned.mem _ (by simp only [Backend.inRange, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]; omega)]
      rfl
  · exact Or.inr ⟨ended.ended, represents.world ▸ ended.eventsPrefix⟩

end ReactorCode

/-! ## The simulation -/

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- How the source reactor's states match the machine's: before `init`, the machine is in the
state the loader starts the program in and the root is the zero value; between calls of `step`, the
machine is inside the reactor's frame at the loop's address `loop`, with the reactor's events and
the root's encoding in the frame; and an ended reactor matches an ended machine with its events. -/
def Match (code : ReactorCode L run) (loop : BitVec 64) : Reactor.State → L.State → Prop
  | .beforeInit root world, state => state = L.start run.loaded ∧ world = [] ∧
      run.entry.root.encode .w64 root = some (List.replicate run.rootBytes 0)
  | .running root world, state => code.InFrame state ∧ L.pc state = loop ∧ L.world state = world ∧
      ∃ bytes, run.entry.root.encode .w64 root = some bytes ∧
        (L.mem state).readBytes (run.rootAddr L) bytes.length = bytes
  | .ended world, state => (L.exitStatus state).isSome ∧ L.world state = world ∧
      L.SpIn code.lowest run.config.stackTop state

/-- **After a call of `init` or `step`, the machine matches the reactor's next state.** A run of
the machine from a running state with the reactor's events, which returns to the loop's address
with the call's events and the final root in the frame, or ends the process at a prefix of the
call's events, has the events of the reactor's transition, cut at the first that ends the process,
and reaches a state that matches the reactor's next one. -/
theorem after_call (proved : L.Facts) (adds : L.StepsAddEvent (run.env L))
    (code : ReactorCode L run) {loop : BitVec 64}
    {state last : L.State} {steps : Nat} {root' : Core.Val} {world world' : World}
    (ran : L.stepN (run.env L) steps state = some last) (running : L.exitStatus state = none)
    (atWorld : L.world state = world)
    (ends : (code.InFrame last ∧ L.pc last = loop ∧ L.world last = world' ∧
        ∃ bytes, run.entry.root.encode .w64 root' = some bytes ∧
          (L.mem last).readBytes (run.rootAddr L) bytes.length = bytes) ∨
      ((L.exitStatus last).isSome ∧ L.world last <+: world'))
    (lastIn : L.SpIn code.lowest run.config.stackTop last) :
    (run.machine L).StarN steps state
        (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1 last ∧
      code.Match loop (if (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).2 then
          .ended (world ++ (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1)
        else .running root' world') last := by
  obtain ⟨events, grown, cut⟩ := stepN_events proved adds running ran
  obtain ⟨events', grown', star⟩ := starN_of_stepN adds ran
  have same : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  subst same
  rw [atWorld] at grown
  rcases ends with ⟨frame, atLoop, lastWorld, held⟩ | ⟨ended, grows⟩
  · have isCut : Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) = (events', false) := by
      rw [← lastWorld, grown, List.drop_left, cut, frame.running]; rfl
    rw [isCut]
    exact ⟨star, frame, atLoop, lastWorld, held⟩
  · obtain ⟨others, othersIs⟩ := grows
    have isCut : Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) = (events', true) := by
      rw [← othersIs, grown, List.append_assoc, List.drop_left]
      exact cutAtExit_ended_append others (by rw [cut, ended])
    rw [isCut]
    exact ⟨star, ended, grown, lastIn⟩

/-- The bounds of `rsp` along the program: the lowest is above the bottom of the stack bound. -/
theorem lowest_le (code : ReactorCode L run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) :
    run.config.stackTop - bound ≤ code.lowest := by
  have initStack := code.initCode.stack bound hasBound
  have stepStack := code.stepCode.stack bound hasBound
  simp only [lowest, HeadlineRun.rootAddr]
  omega

/-- **Each step of the reactor is answered by the machine.** From matched states, each call of
`init` or `step` is answered by a run of at least one step with the call's events, cut at the
first that ends the process, to matched states, within the step bound, keeping the stack pointer
between the lowest the program reaches and the top of the stack. -/
theorem answers (proved : L.Facts) (adds : L.StepsAddEvent (run.env L)) (runs : ReactorRun L)
    (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) {source next : Reactor.State} {state : L.State}
    {events : List Event} (matched : code.Match (runs.loopAddr code) source state)
    (stepped : Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
      some { events, next }) :
    ∃ (steps : Nat) (state' : L.State), 0 < steps ∧
      (run.machine L).StarN steps state events state' ∧
      code.Match (runs.loopAddr code) next state' ∧
      (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
      L.SpWithin (run.env L) state steps code.lowest run.config.stackTop := by
  have fits := code.stackFits runs.frameHoldsRoot assumptions
  have rootBelow : run.rootAddr L ≤ run.config.stackTop := by
    have := fits.root; omega
  have lowestBelow : code.lowest ≤ run.rootAddr L - code.init.need ∧
      code.lowest ≤ run.rootAddr L - code.step.need := by
    simp only [lowest]; omega
  have initOk := callee_ok assumptions code code.initCode
  have stepOk := callee_ok assumptions code code.stepCode
  -- the stack pointer of a callee's run lies between the lowest and the top
  have inBounds : ∀ {callee : Callee} (room : L.retBytes ≤ callee.need),
      callee.need ≤ max code.init.need code.step.need →
        run.rootAddr L - L.retBytes ≥ code.lowest := by
    intro callee room le; simp only [lowest]; omega
  have lastIn : ∀ {callee : Callee} {entry final : L.State} {steps : Nat},
      L.SpWithin (run.env L) entry steps (run.rootAddr L - callee.need) (run.rootAddr L) →
      L.stepN (run.env L) steps entry = some final → callee.need ≤ max code.init.need code.step.need →
        L.SpIn code.lowest run.config.stackTop final := by
    intro callee entry final steps within ran le
    obtain ⟨sp, held, above, below⟩ := within steps final (Nat.le_refl _) ran
    exact ⟨sp, held, by simp only [lowest]; omega, by omega⟩
  cases source with
  | ended world => simp [Reactor.transition] at stepped
  | beforeInit root world =>
    obtain ⟨rfl, rfl, zero⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Reactor.call_some stepped
    simp only [Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    have started := runs.start assumptions
    obtain ⟨steps1, entry, positive, fewer1, ran1, entered, world1, zeroBytes, within1⟩ :=
      runs.initEnters assumptions code initOk.reaches
    have held : (L.mem entry).readBytes (run.rootAddr L)
        (List.replicate run.rootBytes (0 : UInt8)).length = List.replicate run.rootBytes 0 := by
      rw [List.length_replicate]; exact zeroBytes
    have called' : code.init.meaning [root] (L.world entry) =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.initCode.meaning, code.initSym, world1, started.world]; exact called
    obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
      call_answers proved fits initOk entered zero held called'
    have ran : L.stepN (run.env L) (steps1 + steps2) (L.start run.loaded) = some final := by
      rw [Backend.SelTarget.stepN_add, ran1, Option.bind_some]; exact ran2
    have finalIn := lastIn within2 ran2 (Nat.le_max_left _ _)
    obtain ⟨star, matched'⟩ := code.after_call proved adds ran started.running started.world
      (ends.imp (fun ⟨frame, atLoop, lastWorld, finals⟩ =>
        ⟨frame, atLoop, lastWorld, finals root' rfl⟩) id) finalIn
    refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, ?_⟩
    · obtain ⟨cost, costIs, fits⟩ := code.initCode.steps bound hasBound
      have := cost2 cost costIs
      omega
    · exact SpWithin.append (SpWithin.widen within1 (by have := initOk.reaches.room; omega)
        (Nat.le_refl _)) ran1 (SpWithin.widen within2 lowestBelow.1 rootBelow)
  | running root world =>
    obtain ⟨frame, atLoop, atWorld, bytes, encoded, held⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Reactor.call_some stepped
    simp only [Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    obtain ⟨steps1, entry, positive, fewer1, ran1, entered, world1, bytesKept, within1⟩ :=
      runs.stepEnters assumptions code stepOk.reaches state frame atLoop
    have heldEntry : (L.mem entry).readBytes (run.rootAddr L) bytes.length = bytes :=
      (Memory.readBytes_congr (mem' := L.mem entry) (mem := L.mem state)
        fun i _ => bytesKept (run.rootAddr L + i) (Nat.le_add_right _ _)).trans held
    have called' : code.step.meaning [root] (L.world entry) =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.stepCode.meaning, code.stepSym, world1, atWorld]; exact called
    obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
      call_answers proved fits stepOk entered encoded heldEntry called'
    have ran12 : L.stepN (run.env L) (steps1 + steps2) state = some final := by
      rw [Backend.SelTarget.stepN_add, ran1, Option.bind_some]; exact ran2
    have within12 : L.SpWithin (run.env L) state (steps1 + steps2) code.lowest run.config.stackTop :=
      SpWithin.append (SpWithin.widen within1 (by have := stepOk.reaches.room; omega) rootBelow)
        ran1 (SpWithin.widen within2 lowestBelow.2 rootBelow)
    rcases ends with ⟨frame2, rip2, world2, finals2⟩ | ended
    · -- back after the call: the jump to the loop's address
      obtain ⟨steps3, next, fewer3, ran3, frame3, atLoop3, world3, mem3, within3⟩ :=
        runs.stepReturns assumptions code final frame2 rip2
      have ran : L.stepN (run.env L) (steps1 + steps2 + steps3) state = some next := by
        rw [Backend.SelTarget.stepN_add, ran12, Option.bind_some]; exact ran3
      have nextIn : L.SpIn code.lowest run.config.stackTop next := by
        have rootNat : (BitVec.ofNat 64 (run.rootAddr L)).toNat = run.rootAddr L := by
          simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by have := fits.below; omega)]
        refine ⟨_, frame3.sp, ?_, ?_⟩ <;> rw [rootNat]
        · simp only [lowest]; omega
        · exact rootBelow
      obtain ⟨star, matched'⟩ := code.after_call proved adds ran frame.running atWorld
        (Or.inl ⟨frame3, atLoop3, world3.trans world2, finals2 root' rfl |>.imp fun bytes ⟨encoded, held⟩ =>
          ⟨encoded, by rw [mem3]; exact held⟩⟩) nextIn
      refine ⟨steps1 + steps2 + steps3, next, by omega, star, matched', fun bound hasBound => ?_, ?_⟩
      · obtain ⟨cost, costIs, fits⟩ := code.stepCode.steps bound hasBound
        have := cost2 cost costIs
        omega
      · exact SpWithin.append within12 ran12 (SpWithin.widen within3 (by omega) rootBelow)
    · have finalIn := lastIn within2 ran2 (Nat.le_max_right _ _)
      obtain ⟨star, matched'⟩ := code.after_call proved adds ran12 frame.running atWorld (Or.inr ended)
        finalIn
      refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, within12⟩
      obtain ⟨cost, costIs, fits⟩ := code.stepCode.steps bound hasBound
      have := cost2 cost costIs
      omega

end ReactorCode

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- The simulation of the source reactor by the machine, with one index: a matched pair answers
each step with at least one step of the machine. -/
def sim (proved : L.Facts) (adds : L.StepsAddEvent (run.env L)) (runs : ReactorRun L)
    (code : ReactorCode L run) (assumptions : run.Assumptions L.target) :
    Sim.ForwardSim (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L) where
  Index := Unit
  order _ _ := False
  wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
  Match _ := code.Match (runs.loopAddr code)
  halted := by
    intro _ source state matched halted
    obtain ⟨world, rfl⟩ := halted
    exact matched.1
  step := by
    intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, ran, matched', -, -⟩ :=
      code.answers proved adds runs assumptions matched stepped
    exact ⟨(), steps, state', ran, matched', Or.inl positive⟩

/-- A matched machine state has the stack pointer between the lowest the program reaches and the
top of the stack. -/
theorem match_spIn (runs : ReactorRun L) (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) {source : Reactor.State} {state : L.State}
    (matched : code.Match (runs.loopAddr code) source state) :
    L.SpIn code.lowest run.config.stackTop state := by
  have fits := code.stackFits runs.frameHoldsRoot assumptions
  have rootBelow : run.rootAddr L ≤ run.config.stackTop := by have := fits.root; omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr L)).toNat = run.rootAddr L := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by have := fits.below; omega)]
  have topNat : (BitVec.ofNat 64 run.config.stackTop).toNat = run.config.stackTop := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by have := fits.below; omega)]
  have lowestBelow : code.lowest ≤ run.rootAddr L := by simp only [lowest]; omega
  cases source with
  | beforeInit root world =>
    obtain ⟨rfl, -, -⟩ := matched
    refine ⟨_, (runs.start assumptions).sp, ?_, ?_⟩ <;> rw [topNat] <;> omega
  | running root world =>
    refine ⟨_, matched.1.sp, ?_, ?_⟩ <;> rw [rootNat] <;> omega
  | ended world => exact matched.2.2

/-- The stack pointer within the bounds of the program lies within the stack bound. -/
theorem stackWithin_of_spIn (code : ReactorCode L run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) {state : L.State}
    (inBounds : L.SpIn code.lowest run.config.stackTop state) :
    StackWithin run.config.stackTop bound (((L.regs state L.sp).map BitVec.toNat).getD 0) := by
  obtain ⟨sp, held, above, below⟩ := inBounds
  have lowest := code.lowest_le hasBound
  rw [held]
  unfold StackWithin
  simp only [Option.map_some, Option.getD_some]
  omega

end ReactorCode

/-- **The machine simulates the source reactor**, for a Linux target, when the build and the loader
place every program's reactor and the code of its `init` and `step` as `ReactorCode` says, and the
target runs its own reactor as `ReactorRun` says. The simulation starts matched, answers each step
of the reactor within the step bound and keeps the stack pointer within the stack bound at matched
states and along every answer. -/
theorem reactorSim {L : LinkTarget} (proved : L.Facts) (runs : ReactorRun L)
    (placed : ReactorCode.Holds L) : ReactorSim L := by
  intro run assumptions linked
  obtain ⟨code⟩ := placed run assumptions linked
  have adds := linked.stepEvents
  refine ⟨code.sim proved adds runs assumptions, (), ?_, fun bound hasBound => ?_,
    fun bound hasBound => ⟨?_, ?_⟩⟩
  · -- the reactor's first state matches the machine's
    obtain ⟨root, found, zero, -⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts
    simp only [Reactor.start, found, Option.map_some, Option.some.injEq] at starts
    rw [← starts]
    exact ⟨rfl, rfl, zero⟩
  · intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, ran, matched', fewer, -⟩ :=
      code.answers proved adds runs assumptions matched stepped
    exact ⟨(), steps, state', ran, matched', Or.inl positive, fewer bound hasBound⟩
  · intro _ source state matched
    exact code.stackWithin_of_spIn hasBound (code.match_spIn runs assumptions matched)
  · intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, ran, matched', -, within⟩ :=
      code.answers proved adds runs assumptions matched stepped
    refine ⟨(), steps, state', ran, matched', Or.inl positive, fun k trace reached le star => ?_⟩
    obtain ⟨sp, held, above, below⟩ := within k reached le (stepN_of_starN star)
    exact code.stackWithin_of_spIn hasBound ⟨sp, held, above, below⟩

end Millipede.Link

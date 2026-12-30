module

public import Millipede.Link.Compose
public import Millipede.Link.ReactorCode
import Millipede.Core.LayoutProofs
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

namespace Millipede.Link

open Millipede.Backend (Placement CodePiece MemView inRange)
open Millipede.Backend.SelTarget (SpWithin)

namespace HeadlineRun

variable (run : HeadlineRun) (L : LinkTarget)

/-- The address of the root, where the reactor's stack pointer sits between its calls: the
reactor's frame lies between it and the top of the stack. -/
@[expose]
public def rootAddr : Nat :=
  run.config.stackTop - L.stubStack (run.rootBytes L.width)

/-- The bottom of the stack region. -/
@[expose]
public def stackLow : Nat :=
  run.config.stackTop - run.config.stackSize

/-- The stack pointer of a callee at its entry: the root's address less the stack a call takes for
its return address. -/
@[expose]
public def entrySp : BitVec L.wordBits :=
  BitVec.ofNat L.wordBits (run.rootAddr L) - BitVec.ofNat L.wordBits L.retBytes

end HeadlineRun

/-- Where the stack the loader gives and the reactor's frame lie: the frame lies in the region, the
root in the frame, and the region above the first page and at or below `2^47`. This is proof-only
evidence. -/
public structure StackFits (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the region is no larger than the address of its top -/
  sized : run.config.stackSize ≤ run.config.stackTop
  /-- the region lies above the first page -/
  above : 8 ≤ run.stackLow
  /-- the top of the stack is at or below `2^47` -/
  below : run.config.stackTop ≤ 2 ^ 47
  /-- the top of the stack fits in a machine word -/
  belowBits : run.config.stackTop < 2 ^ L.wordBits
  /-- the reactor's frame lies in the region -/
  frame : run.stackLow ≤ run.rootAddr L
  /-- the root lies in the reactor's frame -/
  root : run.rootAddr L + run.rootBytes L.width ≤ run.config.stackTop

/-- A run that keeps the stack pointer in bounds keeps it in wider bounds. -/
-- readability-allow: binders (public dot-notation method on 6-parameter SpWithin)
public theorem _root_.Millipede.Backend.SelTarget.SpWithin.widen {t : Backend.SelTarget}
    {env : t.Env} {state : t.State} {steps low high low' high' : Nat}
    (within : t.SpWithin env state steps low high) (lower : low' ≤ low) (higher : high ≤ high') :
    t.SpWithin env state steps low' high' := fun k reached le ran =>
  Backend.SelTarget.SpIn.widen (within k reached le ran) lower higher

/-! ## The reactor's frame and its calls -/

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- A state inside the reactor's frame, between its calls: the process runs, the stack pointer is
at the root, the registers a call keeps hold values, the stack region may be written, no byte is
undefined, and the program's code is placed. This is proof-only evidence. -/
public structure InFrame (code : ReactorCode L run) (state : L.State) : Prop where
  /-- the process runs -/
  running : L.exitStatus state = none
  /-- the stack pointer is at the root -/
  sp : L.regs state L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L))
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
public structure Entered (code : ReactorCode L run) (callee : Callee) (ret : BitVec L.wordBits)
    (entry : L.State) : Prop where
  /-- the entry is under the C convention, returning to `ret` -/
  entryOk :
    L.EntryOk callee.addr false [BitVec.ofNat L.wordBits (run.rootAddr L)] ret callee.need entry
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
public structure CallReaches (code : ReactorCode L run) (callee : Callee) : Prop where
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
public structure Callee.Ok (code : ReactorCode L run) (callee : Callee) : Prop where
  /-- the call reaches the code -/
  reaches : code.CallReaches callee
  /-- the word width matches `L.width.bits` -/
  hbits : L.width.bits = L.wordBits
  /-- the code realises the meaning -/
  realises :
    RealisesCore
      { env := run.env L, code := code.placement.code, addr := callee.addr, need := callee.need,
        sig := run.entry.reactorSig, hbits := hbits }
      callee.cost callee.meaning
  /-- the root passes by reference -/
  conv : Lower.Convention.ofSig L.width run.entry.reactorSig = .ok reactorConvention

/-- The lowest stack pointer of the program: below the root by the larger callee stack. -/
@[expose]
public def lowest (code : ReactorCode L run) : Nat :=
  run.rootAddr L - max code.init.need code.step.need

/-- How a call of `init` or `step` from the reactor ends, as the callee's meaning `r` says: back at
the return address `ret`, inside the reactor's frame, with the call's events and the root's final
value in the frame, or with the process ended at a prefix of the call's events. -/
@[expose]
public def CallEnds (code : ReactorCode L run) (ret : BitVec L.wordBits) (r : Core.CallResult)
    (final : L.State) : Prop :=
  (code.InFrame final ∧
      L.pc final = ret ∧
      L.world final = r.world ∧
      ∀ root',
        r.finals = [root'] →
          ∃ bytes,
            run.entry.root.encode L.width root' = some bytes ∧
              (L.mem final).readBytes (run.rootAddr L) bytes.length = bytes) ∨
    ((L.exitStatus final).isSome ∧ L.world final <+: r.world)

end ReactorCode

/-! ## What a target proves of running its own reactor -/

section Statements

variable {L : LinkTarget} {run : HeadlineRun}

/-- The state the loader starts the machine in: the process runs, no event has happened and the
stack pointer is at the top of the stack. This is proof-only evidence. -/
public structure StartOk (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the process runs -/
  running : L.exitStatus (L.start run.loaded) = none
  /-- no event has happened -/
  world : L.world (L.start run.loaded) = []
  /-- the stack pointer is at the top of the stack -/
  sp : L.regs (L.start run.loaded) L.sp = some (BitVec.ofNat L.wordBits run.config.stackTop)

/-- **The reactor's prologue and first call**: from the state the loader starts the machine in, its
own instructions, at most as many as the reactor runs before `init`, set the root to zero and
enter `init` with the root's address, returning to `ret`, and keep the stack pointer between the
callee's entry and the top of the stack. -/
@[expose]
public def InitEnters (code : ReactorCode L run) (ret : BitVec L.wordBits) : Prop :=
  ∃ (steps : Nat) (entry : L.State),
    0 < steps ∧
      steps ≤ (L.stubSteps (run.rootBytes L.width)).1 ∧
      L.stepN (run.env L) steps (L.start run.loaded) = some entry ∧
      code.Entered code.init ret entry ∧
      L.world entry = L.world (L.start run.loaded) ∧
      (L.mem entry).readBytes (run.rootAddr L) (run.rootBytes L.width) =
        List.replicate (run.rootBytes L.width) 0 ∧
      L.SpWithin (run.env L) (L.start run.loaded) steps (run.rootAddr L - L.retBytes)
        run.config.stackTop

/-- **The reactor's call of `step`**: from a state in the reactor's frame at the loop's address,
its own instructions enter `step` with the root's address, returning to `ret`, keeping the events
and every byte from the root up, and the stack pointer between the callee's entry and the root. The
instructions to the entry and the `tail` after the return add up to at most the reactor's own
instructions of a round. -/
@[expose]
public def StepEnters (code : ReactorCode L run) (loop ret : BitVec L.wordBits) (tail : Nat) :
    Prop :=
  ∀ state,
    code.InFrame state →
      L.pc state = loop →
      ∃ (steps : Nat) (entry : L.State),
        0 < steps ∧
          steps + tail ≤ (L.stubSteps (run.rootBytes L.width)).2 ∧
          L.stepN (run.env L) steps state = some entry ∧
          code.Entered code.step ret entry ∧
          L.world entry = L.world state ∧
          (∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a) ∧
          L.SpWithin (run.env L) state steps (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- **The reactor's return to its loop**: from a state in the reactor's frame at the address `step`
returns to, at most `tail` of its own instructions reach the loop's address, in the frame, with the
same events and memory, keeping the stack pointer at the root. -/
@[expose]
public def StepReturns (code : ReactorCode L run) (ret loop : BitVec L.wordBits) (tail : Nat) :
    Prop :=
  ∀ state,
    code.InFrame state →
      L.pc state = ret →
      ∃ (steps : Nat) (next : L.State),
        steps ≤ tail ∧
          L.stepN (run.env L) steps state = some next ∧
          code.InFrame next ∧
          L.pc next = loop ∧
          L.world next = L.world state ∧
          L.mem next = L.mem state ∧
          L.SpWithin (run.env L) state steps (run.rootAddr L) (run.rootAddr L)

end Statements

/-- What a Linux target proves about running its own reactor, the instructions of
`LinkTarget.reactorInstrs`, once for every run of every program. This is data, the addresses the
reactor's instructions reach, with proof-only evidence about running them. -/
public structure ReactorRun (L : LinkTarget) where
  /-- the address of the reactor's loop, which the call of `init` returns to and the call of `step`
  starts from -/
  loopAddr : ∀ {run : HeadlineRun}, ReactorCode L run → BitVec L.wordBits
  /-- the address the call of `step` returns to -/
  stepRet : ∀ {run : HeadlineRun}, ReactorCode L run → BitVec L.wordBits
  /-- the instructions that run between the return of `step` and the loop's address -/
  tailSteps : Nat → Nat
  /-- the reactor's frame holds the root -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes
  /-- the loader starts the machine as `StartOk` says -/
  start : ∀ {run : HeadlineRun}, run.Assumptions L.target → StartOk L run
  /-- the reactor's prologue and call of `init` are run -/
  initEnters :
    ∀ {run : HeadlineRun},
      run.Assumptions L.target →
        (code : ReactorCode L run) → code.CallReaches code.init → InitEnters code (loopAddr code)
  /-- the reactor's call of `step` is run -/
  stepEnters :
    ∀ {run : HeadlineRun},
      run.Assumptions L.target →
        (code : ReactorCode L run) →
          code.CallReaches code.step →
            StepEnters code (loopAddr code) (stepRet code) (tailSteps (run.rootBytes L.width))
  /-- the reactor's return to its loop is run -/
  stepReturns :
    ∀ {run : HeadlineRun},
      run.Assumptions L.target →
        (code : ReactorCode L run) →
          StepReturns code (stepRet code) (loopAddr code) (tailSteps (run.rootBytes L.width))

/-! ## A call of the reactor -/

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- A natural number below `2 ^ wordBits` round-trips through `BitVec.ofNat` and `BitVec.toNat`. -/
private theorem ofNat_toNat_lt {wordBits n : Nat} (lt : n < 2 ^ wordBits) :
    (BitVec.ofNat wordBits n).toNat = n := by simp [Nat.mod_eq_of_lt lt]

/-- A machine state whose stack pointer holds `BitVec.ofNat wordBits n` in `[low, high]` satisfies
`SpIn low high`. -/
private theorem spIn_ofNat {low high n : Nat} {state : L.State}
    (sp : L.regs state L.sp = some (BitVec.ofNat L.wordBits n)) (lt : n < 2 ^ L.wordBits)
    (lo : low ≤ n) (hi : n ≤ high) : L.SpIn low high state := by
  refine ⟨BitVec.ofNat L.wordBits n, sp, ?_, ?_⟩
  · rw [ofNat_toNat_lt lt]
    exact lo
  · rw [ofNat_toNat_lt lt]
    exact hi

/-- Composing two `stepN` runs yields a single `stepN` run of `n + m` steps. -/
private theorem stepN_add_eq {env : L.Env} {n m : Nat} {s mid last : L.State}
    (h1 : L.stepN env n s = some mid) (h2 : L.stepN env m mid = some last) :
    L.stepN env (n + m) s = some last := by
  rw [Backend.SelTarget.stepN_add, h1, Option.bind_some]
  exact h2

/-- A reactor round's prologue, callee, and epilogue steps fit within the program's step bound. -/
private theorem step_bound_le {placement : Backend.Placement}
    {stubSteps steps1 steps2 steps3 bound : Nat} {callee : Callee}
    (entryCode : EntryCode L run placement stubSteps callee)
    (hasBound : run.built.stepBound = some bound)
    (hBounds : (∀ c, callee.cost = some c → steps2 ≤ c) ∧ steps1 + steps3 ≤ stubSteps) :
    steps1 + steps2 + steps3 ≤ bound := by
  obtain ⟨c, costIs, fits⟩ := entryCode.steps bound hasBound
  have := hBounds.1 c costIs
  omega

/-- Loader stack-placement property parameterized over any object format of `L`. -/
public abbrev LoadStackProp (L : LinkTarget) : Prop :=
  ∀ config file loaded,
    L.objectFormat.load config file = .ok loaded →
      Loader.StackPlaced L.objectFormat.stackResidue config loaded L.stackMaxTop

/-- Proof-only bundle of target facts, loader stack placement, and reactor frame sizing needed to
derive `StackFits L run`. -/
public structure StackBoundsReady (L : LinkTarget) : Prop where
  /-- target composition facts -/
  proved : L.Facts
  /-- loader stack placement for `L`'s object format -/
  loadStack : LoadStackProp L
  /-- the reactor's frame holds the root -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes

/-- The stack the loader gives and the reactor's frame lie as `StackFits` says, when `ready`
holds. -/
public theorem stackFits_of (ready : StackBoundsReady L) (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) : StackFits L run := by
  obtain ⟨-, sized, hBounds⟩ := ready.loadStack _ _ _ assumptions.loads
  obtain ⟨⟨low, below⟩, -⟩ := hBounds
  have := code.initCode.fits
  have := ready.frameHoldsRoot (run.rootBytes L.width)
  have h47 := ready.proved.stackMaxTop_le_47
  have hbits := ready.proved.stackMaxTop_lt
  cases h : L.textLayout.machine.width <;>
    simp only [LinkTarget.stackMaxTop, h] at below h47 hbits <;>
    refine ⟨sized, ?_, by omega, by omega, ?_, ?_⟩ <;>
    simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow] at * <;>
    omega

/-- `LoadStackProp` for a Linux ELF target. -/
public theorem LoadStackProp.linux {L : LinkTarget} (elf : IsElfLinux L) : LoadStackProp L :=
  fun config file loaded loads => by
  have hRes : L.objectFormat.stackResidue = 0 := by
    rw [elf.objectFormat_eq]
    rfl
  rw [hRes]
  exact load_stack (L := L) loads elf

/-- `StackBoundsReady` for a Linux ELF target whose reactor frame holds the root. -/
public theorem StackBoundsReady.linux {L : LinkTarget} (proved : L.Facts)
    (holds : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes) (elf : IsElfLinux L) :
    StackBoundsReady L :=
  ⟨proved, LoadStackProp.linux elf, holds⟩

/-- A callee of the reactor, as the build places it, is what the reactor needs. -/
theorem callee_ok (hStack : LoadStackProp L) (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) {stubSteps : Nat} {callee : Callee}
    (entryCode : EntryCode L run code.placement stubSteps callee) : Callee.Ok code callee := by
  obtain ⟨_, rootChk⟩ := linkUnits_root assumptions.links
  obtain ⟨-, sized, hBounds⟩ := hStack _ _ _ assumptions.loads
  obtain ⟨⟨low, -⟩, -⟩ := hBounds
  have := entryCode.fits
  refine
      ⟨⟨entryCode.placed, entryCode.noC, entryCode.room, ?_, ?_⟩, entryCode.hbits,
        entryCode.realises, rootChk.conv⟩ <;>
    simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow] at * <;>
    omega

/-- Proof-only outcome of running one callee from its entry state inside the reactor. -/
private structure CallAnswer (code : ReactorCode L run) (callee : Callee) (ret : BitVec L.wordBits)
    (entry : L.State) (r : Core.CallResult) (steps : Nat) (final : L.State) : Prop where
  /-- the machine steps from `entry` to `final` in `steps` steps -/
  ran : L.stepN (run.env L) steps entry = some final
  /-- `steps` stays within the callee's declared cost bound -/
  cost : ∀ c, callee.cost = some c → steps ≤ c
  /-- the stack pointer stays between `rootAddr - callee.need` and `rootAddr` -/
  within : L.SpWithin (run.env L) entry steps (run.rootAddr L - callee.need) (run.rootAddr L)
  /-- the call either returns to the reactor frame or ends the process -/
  ends : code.CallEnds ret r final

/-- Inputs for running one callee from its entry state in `call_answers`. This is a mix of data
and proof-only evidence. -/
private structure CallEntryCtx (L : LinkTarget) (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode L run
  /-- target callee, `init` or `step` -/
  callee : Callee
  /-- return address in the reactor -/
  ret : BitVec L.wordBits
  /-- machine state at callee entry -/
  entry : L.State
  /-- Core call result returned by `callee` -/
  r : Core.CallResult
  /-- the target facts -/
  proved : L.Facts
  /-- the stack fits the target bounds -/
  fits : StackFits L run
  /-- the callee satisfies `Callee.Ok` -/
  ok : Callee.Ok code callee
  /-- the initial Core root value -/
  root : Core.Val
  /-- the encoded bytes of `root` -/
  bytes : List UInt8
  /-- the machine is at callee entry -/
  entered : code.Entered callee ret entry
  /-- `root` encodes to `bytes` -/
  encoded : run.entry.root.encode L.width root = some bytes
  /-- `entry`'s memory holds `bytes` at `rootAddr` -/
  held : (L.mem entry).readBytes (run.rootAddr L) bytes.length = bytes
  /-- the callee's Core meaning returns `r` -/
  called : callee.meaning [root] (L.world entry) = some r

/-- `rootView` forms a `MemView` of the machine memory at callee entry. -/
private theorem rootView_memView (ctx : CallEntryCtx L run)
    (spNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes) :
    MemView (rootView (L.mem ctx.entry) (run.rootAddr L) (run.rootBytes L.width)) (L.mem ctx.entry)
      (fun a => false || callStack L (run.entrySp L) ctx.callee.need a) := by
  have hRoot := ctx.fits.root
  have hFrame := ctx.fits.frame
  have hRoom := ctx.ok.reaches.room
  have hFits := ctx.ok.reaches.fits
  have memOk :
    ∀ {a},
      (rootView (L.mem ctx.entry) (run.rootAddr L) (run.rootBytes L.width)).readable a 1 = true →
        (run.rootAddr L ≤ a ∧ a < run.rootAddr L + run.rootBytes L.width) ∧
          (L.mem ctx.entry).writable a 1 = true := by
    intro a hr
    have hBounds : run.rootAddr L ≤ a ∧ a < run.rootAddr L + run.rootBytes L.width := by
      simpa [rootView, Memory.readable, Region.contains] using hr
    exact ⟨hBounds, Backend.SelTarget.writable_sub ctx.entered.stack (by omega) (by omega)⟩
  refine ⟨fun _ _ => rfl, fun a hr => ?_, fun a w => (memOk (Memory.readable_of_writable w)).2⟩
  have hOk := memOk hr
  refine ⟨Memory.readable_of_writable hOk.2, ?_⟩
  simp only [callStack, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, spNat]
  omega

/-- Outcome of executing a callee to `final`, packaged for conversion to `CallEnds`. This is a mix
of data and proof-only evidence. -/
private structure CallExitOutcome (ctx : CallEntryCtx L run) where
  /-- step count of the callee run -/
  steps : Nat
  /-- call outcome produced by the callee -/
  outcome : CallOutcome L.wordBits
  /-- machine state at callee exit -/
  final : L.State
  /-- the entry stack pointer equals `rootAddr - retBytes` -/
  spNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes
  /-- the machine steps from `ctx.entry` to `final` -/
  ran : L.stepN (run.env L) steps ctx.entry = some final
  /-- the outcome world matches `ctx.r.world` -/
  repWorld : outcome.world = ctx.r.world
  /-- the outcome memory represents `ctx.r.finals` at `rootAddr` -/
  repFinals :
    Lower.finalsRepresent L.width outcome.mem [.ref true run.entry.root]
        [⟨run.rootAddr L, ctx.bytes.length, true⟩] ctx.r.finals =
      true
  /-- the callee exited cleanly or ended early -/
  exit :
    L.ExitOk ctx.entry (run.entrySp L) ctx.ret ctx.callee.need (fun _ => false) outcome final ∨
      L.ExitedEarly outcome final

/-- A callee's `ExitOk` or `ExitedEarly` exit yields `ReactorCode.CallEnds`. -/
private theorem callEnds_of_exit {ctx : CallEntryCtx L run} (out : CallExitOutcome ctx) :
    ctx.code.CallEnds ctx.ret ctx.r out.final := by
  have hRoom := ctx.ok.reaches.room
  have hFits := ctx.ok.reaches.fits
  have hFrame := ctx.fits.frame
  rcases out.exit with returned | ended
  · refine
      .inl
        ⟨⟨returned.running, ?_, ?_, ?_, returned.defined, ?_⟩, returned.pc,
          returned.world.trans out.repWorld, ?_⟩
    · simp [returned.spKept, HeadlineRun.entrySp, BitVec.sub_add_cancel]
    · intro reg m
      rw [returned.kept reg m]
      exact ctx.entered.entryOk.keptDefined reg m
    · simpa [Memory.writable, returned.regions] using ctx.entered.stack
    · exact ctx.proved.codeKept _ out.steps ctx.entry out.final _ out.ran ctx.entered.code
    · intro root' finals
      have repFinals' :
        Lower.finalsRepresent L.width out.outcome.mem [.ref true run.entry.root]
            [⟨run.rootAddr L, ctx.bytes.length, true⟩] [root'] =
          true := by
        rw [← finals]
        exact out.repFinals
      obtain ⟨bytes', encoded', held'⟩ := finalsRepresent_root repFinals'
      refine
        ⟨bytes', encoded',
          (Memory.readBytes_congr (mem := out.outcome.mem) fun _ _ => ?_).trans held'⟩
      rw [returned.mem _
          (by
            simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not, out.spNat]
            omega)]
      rfl
  · refine .inr ⟨ended.ended, ?_⟩
    rw [← out.repWorld]
    exact ended.eventsPrefix

/-- **A call of the reactor is answered by the callee's run.** From the callee's entry, with the
root's encoding at the root's address, the machine runs the callee to a return to the reactor's
frame or to the end of the process, as `CallEnds` says, within the callee's cost, keeping the stack
pointer within the callee's stack and the root's address. -/
private theorem call_answers (ctx : CallEntryCtx L run) :
    ∃ (steps : Nat) (final : L.State),
      CallAnswer ctx.code ctx.callee ctx.ret ctx.entry ctx.r steps final := by
  have hRoot := ctx.fits.root
  have hBelow := ctx.fits.below
  have belowBits := ctx.fits.belowBits
  have hFrame := ctx.fits.frame
  have hRoom := ctx.ok.reaches.room
  have hFits := ctx.ok.reaches.fits
  have spNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes := by
    simp only [HeadlineRun.entrySp]
    rw [ofNat_sub_ofNat (by omega) (by omega), ofNat_toNat_lt (by omega)]
  have length : ctx.bytes.length = run.rootBytes L.width :=
    (Core.Layout.roundTrip L.width run.entry.root ctx.root ctx.bytes ctx.encoded).1
  let linMem := rootView (L.mem ctx.entry) (run.rootAddr L) (run.rootBytes L.width)
  have view := rootView_memView ctx spNat
  have argsNat :
    [BitVec.ofNat L.wordBits (run.rootAddr L)].map BitVec.toNat = [run.rootAddr L] := by
    simp [ofNat_toNat_lt (wordBits := L.wordBits) (n := run.rootAddr L) (by omega)]
  have viewIs :
    Lower.callView L.width run.entry.reactorSig reactorConvention [ctx.root] [run.rootAddr L]
        linMem =
      ⟨true, [⟨run.rootAddr L, ctx.bytes.length, true⟩]⟩ :=
    callView_root
      ⟨run.entry.root, ctx.root, ctx.bytes, linMem, run.rootAddr L, ctx.encoded,
        (Memory.readBytes_congr fun _ _ => rfl).trans ctx.held, by
        simp [linMem, rootView, Memory.writable, Region.contains, length], by
        rw [length, L.width_bits ctx.proved.wordBits_eq]
        omega⟩
  have notHidden : Lower.Convention.hiddenOf L.width run.entry.reactorSig = false := by
    simp only [Lower.Convention.hiddenOf, ctx.ok.conv]
    rfl
  have entryOk' :
    L.EntryOk ctx.callee.addr (Lower.Convention.hiddenOf L.width run.entry.reactorSig)
      [BitVec.ofNat L.wordBits (run.rootAddr L)] ctx.ret ctx.callee.need ctx.entry
      (run.entrySp L) := by
    rw [notHidden]
    exact ctx.entered.entryOk
  obtain ⟨outcome, steps, hRun⟩ :=
    ctx.ok.realises ctx.entry (run.entrySp L) ctx.ret [BitVec.ofNat L.wordBits (run.rootAddr L)]
      linMem (fun _ => false) reactorConvention [ctx.root] ctx.r ctx.entered.code entryOk' view
      ctx.entered.defined ctx.ok.conv (by rw [argsNat, viewIs]) ctx.called
  obtain ⟨final, represents, hBody⟩ := hRun
  obtain ⟨ran, exit, hTail⟩ := hBody
  obtain ⟨within, cost⟩ := hTail
  rw [argsNat, viewIs] at represents
  rw [spNat, Nat.sub_add_cancel (by omega : L.retBytes ≤ run.rootAddr L)] at within
  have repWorld : outcome.world = ctx.r.world := by
    simpa only [cast_outcome_world] using represents.world
  have repFinals :
    Lower.finalsRepresent L.width outcome.mem [.ref true run.entry.root]
        [⟨run.rootAddr L, ctx.bytes.length, true⟩] ctx.r.finals =
      true := by
    simpa only [cast_outcome_mem, ProgramEntry.reactorSig] using represents.finals
  exact
    ⟨steps, final,
      ⟨ran, cost, within,
        callEnds_of_exit ⟨steps, outcome, final, spNat, ran, repWorld, repFinals, exit⟩⟩⟩

/-! ## The simulation -/

/-- How the source reactor's states match the machine's: before `init`, the machine is in the
state the loader starts the program in and the root is the zero value; between calls of `step`, the
machine is inside the reactor's frame at the loop's address `loop`, with the reactor's events and
the root's encoding in the frame; and an ended reactor matches an ended machine with its events. -/
@[expose]
public def Match (code : ReactorCode L run) (loop : BitVec L.wordBits) :
    Reactor.State → L.State → Prop
  | .beforeInit root world, state =>
    state = L.start run.loaded ∧
      world = [] ∧
      run.entry.root.encode L.width root = some (List.replicate (run.rootBytes L.width) 0)
  | .running root world, state =>
    code.InFrame state ∧
      L.pc state = loop ∧
      L.world state = world ∧
      ∃ bytes,
        run.entry.root.encode L.width root = some bytes ∧
          (L.mem state).readBytes (run.rootAddr L) bytes.length = bytes
  | .ended world, state =>
    (L.exitStatus state).isSome ∧
      L.world state = world ∧ L.SpIn code.lowest run.config.stackTop state

/-- Inputs for matching the machine state after a reactor call of `init` or `step`. This is data
and proof-only evidence bundled together. -/
private structure AfterCallCtx (code : ReactorCode L run) (loop : BitVec L.wordBits) where
  /-- target facts -/
  proved : L.Facts
  /-- each machine step adds at most one event -/
  adds : L.StepsAddEvent (run.env L)
  /-- starting machine state -/
  state : L.State
  /-- ending machine state -/
  last : L.State
  /-- machine step count -/
  steps : Nat
  /-- final Core root value -/
  root' : Core.Val
  /-- world before the call -/
  world : World
  /-- world returned by the call -/
  world' : World
  /-- the machine steps from `state` to `last` -/
  ran : L.stepN (run.env L) steps state = some last
  /-- `state` is running -/
  running : L.exitStatus state = none
  /-- `state` has world `world` -/
  atWorld : L.world state = world
  /-- `last` returns to `loop` with `root'` or ends at a prefix of `world'` -/
  ends :
    (code.InFrame last ∧
        L.pc last = loop ∧
        L.world last = world' ∧
        ∃ bytes,
          run.entry.root.encode L.width root' = some bytes ∧
            (L.mem last).readBytes (run.rootAddr L) bytes.length = bytes) ∨
      ((L.exitStatus last).isSome ∧ L.world last <+: world')
  /-- `last` has its stack pointer within the program's bounds -/
  lastIn : L.SpIn code.lowest run.config.stackTop last

/-- **After a call of `init` or `step`, the machine matches the reactor's next state.** A run of
the machine from a running state with the reactor's events, which returns to the loop's address
with the call's events and the final root in the frame, or ends the process at a prefix of the
call's events, has the events of the reactor's transition, cut at the first that ends the process,
and reaches a state that matches the reactor's next one. -/
private theorem after_call {code : ReactorCode L run} {loop : BitVec L.wordBits}
    (ctx : AfterCallCtx code loop) :
    (run.machine L).StarN ctx.steps ctx.state
        (Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).1 ctx.last ∧
      code.Match loop
        (if (Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).2 then
          .ended
            (ctx.world ++
              (Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).1)
        else .running ctx.root' ctx.world')
        ctx.last := by
  obtain ⟨events, grown, cut⟩ := stepN_events ctx.proved ctx.adds ctx.running ctx.ran
  obtain ⟨events', grown', star⟩ := starN_of_stepN ctx.adds ctx.ran
  obtain rfl : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  rw [ctx.atWorld] at grown
  rcases ctx.ends with ⟨frame, atLoop, lastWorld, held⟩ | ⟨ended, others, othersIs⟩
  · have cutEq :
      Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length) =
        (events', false) := by
      rw [← lastWorld, grown, List.drop_left, cut, frame.running]
      rfl
    rw [cutEq]
    exact ⟨star, frame, atLoop, lastWorld, held⟩
  · have cutEq :
      Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length) =
        (events', true) := by
      rw [← othersIs, grown, List.append_assoc, List.drop_left]
      exact cutAtExit_ended_append others (by rw [cut, ended])
    rw [cutEq]
    exact ⟨star, ended, grown, ctx.lastIn⟩

/-- The bounds of `rsp` along the program: the lowest is above the bottom of the stack bound. -/
theorem lowest_le (code : ReactorCode L run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) : run.config.stackTop - bound ≤ code.lowest := by
  have := code.initCode.stack bound hasBound
  have := code.stepCode.stack bound hasBound
  simp only [lowest, HeadlineRun.rootAddr]
  omega

/-- Proof-only outcome of answering one source reactor step by a machine run. -/
public structure StepAnswer (code : ReactorCode L run) (runs : ReactorRun L) (state : L.State)
    (events : List Event) (next : Reactor.State) (steps : Nat) (state' : L.State) : Prop where
  /-- the answering machine run takes at least one step -/
  pos : 0 < steps
  /-- the machine run emits `events` and reaches `state'` -/
  star : (run.machine L).StarN steps state events state'
  /-- the resulting state matches `next` -/
  matched : code.Match (runs.loopAddr code) next state'
  /-- when a step bound is present, `steps` stays within it -/
  withinBound : ∀ bound, run.built.stepBound = some bound → steps ≤ bound
  /-- the stack pointer stays within the program's stack bounds throughout -/
  withinStack : L.SpWithin (run.env L) state steps code.lowest run.config.stackTop

/-- Shared context for answering a source reactor transition from a matched state. This is data
and proof-only evidence bundled together. -/
public structure AnswerCtx (L : LinkTarget) (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode L run
  /-- target reactor run proofs -/
  runs : ReactorRun L
  /-- current source reactor state -/
  source : Reactor.State
  /-- current machine state -/
  state : L.State
  /-- events emitted by the source transition -/
  events : List Event
  /-- next source reactor state -/
  next : Reactor.State
  /-- target facts -/
  proved : L.Facts
  /-- loader stack-placement guarantee for `L`'s object format -/
  hStack : LoadStackProp L
  /-- each machine step adds at most one event -/
  adds : L.StepsAddEvent (run.env L)
  /-- headline assumptions for the run -/
  assumptions : run.Assumptions L.target
  /-- the source and machine states match -/
  matched : code.Match (runs.loopAddr code) source state
  /-- the source reactor takes a transition -/
  stepped :
    Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
      some { events, next }

/-- Answering a source reactor transition from `beforeInit` runs the prologue and `init` to reach
a matched state. -/
private theorem answers_beforeInit (ctx : AnswerCtx L run) {root : Core.Val} {world : World}
    (hSrc : ctx.source = .beforeInit root world) :
    ∃ (steps : Nat) (state' : L.State),
      StepAnswer ctx.code ctx.runs ctx.state ctx.events ctx.next steps state' := by
  have hMatched := ctx.matched
  have hStepped := ctx.stepped
  rw [hSrc] at hMatched hStepped
  have fits :=
    ctx.code.stackFits_of ⟨ctx.proved, ctx.hStack, ctx.runs.frameHoldsRoot⟩ ctx.assumptions
  have rootBelow : run.rootAddr L ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have initLow : ctx.code.lowest ≤ run.rootAddr L - ctx.code.init.need :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  obtain ⟨stateEq, rfl, zero⟩ := hMatched
  obtain ⟨root', world', callInfo⟩ :=
    Reactor.call_some ⟨Backend.linuxExits, run.meaning run.oracle, run.entry.init, root, []⟩
      hStepped
  obtain ⟨called, tr⟩ := callInfo
  have started := ctx.runs.start ctx.assumptions
  have initOk := callee_ok ctx.hStack ctx.assumptions ctx.code ctx.code.initCode
  obtain ⟨steps1, entry, hInit⟩ := ctx.runs.initEnters ctx.assumptions ctx.code initOk.reaches
  obtain ⟨pos, fewer, hInit⟩ := hInit
  obtain ⟨ran1, entered, hInit⟩ := hInit
  obtain ⟨world1, zeroBytes, within1⟩ := hInit
  obtain ⟨steps2, final, callAns⟩ :=
    call_answers
      ⟨ctx.code, ctx.code.init, ctx.runs.loopAddr ctx.code, entry, ⟨Core.Val.unit, [root'], world'⟩,
        ctx.proved, fits, initOk, root, _, entered, zero, by
        rw [List.length_replicate]
        exact zeroBytes, by
        rw [ctx.code.initCode.meaning, ctx.code.initSym, world1, started.world]
        exact called⟩
  obtain ⟨star, matched'⟩ :=
    after_call (code := ctx.code) (loop := ctx.runs.loopAddr ctx.code)
      ⟨ctx.proved, ctx.adds, L.start run.loaded, final, steps1 + steps2, root', [], world',
        stepN_add_eq ran1 callAns.ran, started.running, started.world,
        callAns.ends.imp (fun ⟨f, l, w, fn⟩ => ⟨f, l, w, fn root' rfl⟩) id,
        (callAns.within steps2 final (Nat.le_refl _) callAns.ran).widen initLow rootBelow⟩
  have hTr := tr
  injection hTr with hEv hNext
  rw [stateEq, hEv, hNext]
  exact
    ⟨steps1 + steps2, final,
      ⟨by omega, star, matched', fun _ hb =>
        step_bound_le (steps3 := 0) ctx.code.initCode hb ⟨callAns.cost, by omega⟩,
        SpWithin.append
          (within1.widen (Nat.le_trans initLow (Nat.sub_le_sub_left initOk.reaches.room _))
            (Nat.le_refl _))
          ⟨_, ran1, callAns.within.widen initLow rootBelow⟩⟩⟩

/-- Context for the returning branch of `answers_running` after `step` returns to the reactor's
return address. This is a mix of data and proof-only evidence. -/
private structure RunningReturn (ctx : AnswerCtx L run) (root' : Core.Val)
    (world world' : World) where
  /-- stack fits the target bounds -/
  fits : StackFits L run
  /-- machine state after `step` returns -/
  final : L.State
  /-- prologue step count -/
  steps1 : Nat
  /-- callee step count -/
  steps2 : Nat
  /-- starting state is in the reactor's frame -/
  frame : ctx.code.InFrame ctx.state
  /-- starting state has world `world` -/
  atWorld : L.world ctx.state = world
  /-- prologue took at least one step -/
  pos : 0 < steps1
  /-- prologue plus tail steps fit the round stub bound -/
  fewer :
    steps1 + ctx.runs.tailSteps (run.rootBytes L.width) ≤ (L.stubSteps (run.rootBytes L.width)).2
  /-- combined prologue and callee run reaches `final` -/
  ran12 : L.stepN (run.env L) (steps1 + steps2) ctx.state = some final
  /-- combined stack-pointer bound for prologue and callee -/
  within12 : L.SpWithin (run.env L) ctx.state (steps1 + steps2) ctx.code.lowest run.config.stackTop
  /-- callee step count fits its declared cost -/
  cost : ∀ c, ctx.code.step.cost = some c → steps2 ≤ c
  /-- `final` is back in the reactor's frame -/
  frame2 : ctx.code.InFrame final
  /-- `final` is at `stepRet` -/
  rip2 : L.pc final = ctx.runs.stepRet ctx.code
  /-- `final` has world `world'` -/
  world2 : L.world final = world'
  /-- `final` holds the final root encoding -/
  finals2 :
    ∃ bytes,
      run.entry.root.encode L.width root' = some bytes ∧
        (L.mem final).readBytes (run.rootAddr L) bytes.length = bytes

/-- Returning to the loop after `step` completes a `StepAnswer` for `answers_running`. -/
private theorem answers_running_return {ctx : AnswerCtx L run} {root' : Core.Val}
    {world world' : World} (r : RunningReturn ctx root' world world') :
    ∃ (steps : Nat) (state' : L.State),
      StepAnswer ctx.code ctx.runs ctx.state
        (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1
        (if (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).2 then
          .ended (world ++ (Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1)
        else .running root' world')
        steps state' := by
  have rootBelow : run.rootAddr L ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) r.fits.root
  obtain ⟨steps3, nextState, hRet⟩ :=
    ctx.runs.stepReturns ctx.assumptions ctx.code r.final r.frame2 r.rip2
  obtain ⟨retFewer, retRan, hRet⟩ := hRet
  obtain ⟨retFrame, retAtLoop, hRet⟩ := hRet
  obtain ⟨retWorld, retMem, retWithin⟩ := hRet
  obtain ⟨star, matched'⟩ :=
    after_call (code := ctx.code) (loop := ctx.runs.loopAddr ctx.code)
      ⟨ctx.proved, ctx.adds, ctx.state, nextState, r.steps1 + r.steps2 + steps3, root', world,
        world', stepN_add_eq r.ran12 retRan, r.frame.running, r.atWorld,
        .inl
          ⟨retFrame, retAtLoop, retWorld.trans r.world2,
            r.finals2.imp fun _ ⟨e, h'⟩ =>
              ⟨e, by
                rw [retMem]
                exact h'⟩⟩,
        spIn_ofNat retFrame.sp (Nat.lt_of_le_of_lt rootBelow r.fits.belowBits) (Nat.sub_le _ _)
          rootBelow⟩
  have hPos := r.pos
  have hFewer := r.fewer
  exact
    ⟨r.steps1 + r.steps2 + steps3, nextState,
      ⟨by omega, star, matched', fun _ hb => step_bound_le ctx.code.stepCode hb ⟨r.cost, by omega⟩,
        SpWithin.append r.within12 ⟨_, r.ran12, retWithin.widen (Nat.sub_le _ _) rootBelow⟩⟩⟩

/-- Answering a source reactor transition from `running` enters `step`, runs it, and returns to
the loop or exits. -/
private theorem answers_running (ctx : AnswerCtx L run) {root : Core.Val} {world : World}
    (hSrc : ctx.source = .running root world) :
    ∃ (steps : Nat) (state' : L.State),
      StepAnswer ctx.code ctx.runs ctx.state ctx.events ctx.next steps state' := by
  have hMatched := ctx.matched
  have hStepped := ctx.stepped
  rw [hSrc] at hMatched hStepped
  have fits :=
    ctx.code.stackFits_of ⟨ctx.proved, ctx.hStack, ctx.runs.frameHoldsRoot⟩ ctx.assumptions
  have rootBelow : run.rootAddr L ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : ctx.code.lowest ≤ run.rootAddr L - ctx.code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  obtain ⟨frame, atLoop, hMatchTail⟩ := hMatched
  obtain ⟨atWorld, hBytes⟩ := hMatchTail
  obtain ⟨bytes, encoded, held⟩ := hBytes
  obtain ⟨root', world', callInfo⟩ :=
    Reactor.call_some ⟨Backend.linuxExits, run.meaning run.oracle, run.entry.step, root, world⟩
      hStepped
  obtain ⟨called, tr⟩ := callInfo
  have stepOk := callee_ok ctx.hStack ctx.assumptions ctx.code ctx.code.stepCode
  obtain ⟨steps1, entry, hEnter⟩ :=
    ctx.runs.stepEnters ctx.assumptions ctx.code stepOk.reaches ctx.state frame atLoop
  obtain ⟨pos, fewer, hEnter⟩ := hEnter
  obtain ⟨ran1, entered, hEnter⟩ := hEnter
  obtain ⟨world1, bytesKept, within1⟩ := hEnter
  obtain ⟨steps2, final, callAns⟩ :=
    call_answers
      ⟨ctx.code, ctx.code.step, ctx.runs.stepRet ctx.code, entry, ⟨Core.Val.unit, [root'], world'⟩,
        ctx.proved, fits, stepOk, root, bytes, entered, encoded,
        (Memory.readBytes_congr fun i _ =>
              bytesKept (run.rootAddr L + i) (Nat.le_add_right _ _)).trans
          held,
        by
        rw [ctx.code.stepCode.meaning, ctx.code.stepSym, world1, atWorld]
        exact called⟩
  have ran12 := stepN_add_eq ran1 callAns.ran
  have within12 :=
    SpWithin.append
      (within1.widen (Nat.le_trans stepLow (Nat.sub_le_sub_left stepOk.reaches.room _)) rootBelow)
      ⟨_, ran1, callAns.within.widen stepLow rootBelow⟩
  have hTr := tr
  injection hTr with hEv hNext
  rw [hEv, hNext]
  rcases callAns.ends with ⟨frame2, rip2, world2, finals2⟩ | ended
  · exact
      answers_running_return
        ⟨fits, final, steps1, steps2, frame, atWorld, pos, fewer, ran12, within12, callAns.cost,
          frame2, rip2, world2, finals2 root' rfl⟩
  · obtain ⟨star, matched'⟩ :=
      after_call (code := ctx.code) (loop := ctx.runs.loopAddr ctx.code)
        ⟨ctx.proved, ctx.adds, ctx.state, final, steps1 + steps2, root', world, world', ran12,
          frame.running, atWorld, .inr ended,
          (callAns.within steps2 final (Nat.le_refl _) callAns.ran).widen stepLow rootBelow⟩
    exact
      ⟨steps1 + steps2, final,
        ⟨by omega, star, matched', fun _ hb =>
          step_bound_le (steps3 := 0) ctx.code.stepCode hb ⟨callAns.cost, by omega⟩, within12⟩⟩

/-- **Each step of the reactor is answered by the machine.** From matched states, each call of
`init` or `step` is answered by a run of at least one step with the call's events, cut at the
first that ends the process, to matched states, within the step bound, keeping the stack pointer
between the lowest the program reaches and the top of the stack. -/
public theorem answers (ctx : AnswerCtx L run) :
    ∃ (steps : Nat) (state' : L.State),
      StepAnswer ctx.code ctx.runs ctx.state ctx.events ctx.next steps state' := by
  cases hSrc : ctx.source with
  | ended =>
    have hStep := ctx.stepped
    rw [hSrc] at hStep
    simp [Reactor.transition] at hStep
  | beforeInit root world => exact answers_beforeInit ctx hSrc
  | running root world => exact answers_running ctx hSrc

/-- The simulation of the source reactor by the machine, with one index: a matched pair answers
each step with at least one step of the machine. -/
@[expose]
public def sim (proved : L.Facts) (hStack : LoadStackProp L) (adds : L.StepsAddEvent (run.env L))
    (runs : ReactorRun L) (code : ReactorCode L run) (assumptions : run.Assumptions L.target) :
    Sim.ForwardSim (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
    where
  Index := Unit; order _ _ := False; wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
  Match _ := code.Match (runs.loopAddr code); halted := fun matched ⟨_, eq⟩ => (eq ▸ matched).1
  step := fun {_ source next state events} matched stepped =>
    let ⟨steps, state', ans⟩ :=
      ReactorCode.answers
        ⟨code, runs, source, state, events, next, proved, hStack, adds, assumptions, matched,
          stepped⟩
    ⟨(), steps, state', ans.star, ans.matched, .inl ans.pos⟩

/-- The stack pointer within the bounds of the program lies within the stack bound. -/
public theorem stackWithin_of_spIn (code : ReactorCode L run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) {state : L.State}
    (inBounds : L.SpIn code.lowest run.config.stackTop state) :
    StackWithin run.config.stackTop bound (((L.regs state L.sp).map BitVec.toNat).getD 0) := by
  obtain ⟨sp, held, bounds⟩ := inBounds
  have above := bounds.1
  have below := bounds.2
  have := code.lowest_le hasBound
  rw [held]
  unfold StackWithin
  simp only [Option.map_some, Option.getD_some]
  omega

end ReactorCode

/-- Inputs for proving `BoundedSim` from a single run's placed `ReactorCode`. This is a mix of data
and proof-only evidence. -/
public structure ReactorSimCodeCtx (L : LinkTarget) (run : HeadlineRun) where
  /-- target facts -/
  proved : L.Facts
  /-- loader stack-placement guarantee for `L`'s object format -/
  hStack : ReactorCode.LoadStackProp L
  /-- target reactor run proofs -/
  runs : ReactorRun L
  /-- headline assumptions for the run -/
  assumptions : run.Assumptions L.target
  /-- each machine step adds at most one event -/
  adds : L.StepsAddEvent (run.env L)
  /-- placed reactor code for the run -/
  code : ReactorCode L run

/-- A matched machine state has the stack pointer between the lowest the program reaches and the
top of the stack. -/
private theorem match_spIn {L : LinkTarget} {run : HeadlineRun} (ctx : ReactorSimCodeCtx L run)
    {source : Reactor.State} {state : L.State}
    (matched : ctx.code.Match (ctx.runs.loopAddr ctx.code) source state) :
    L.SpIn ctx.code.lowest run.config.stackTop state := by
  have fits :=
    ctx.code.stackFits_of ⟨ctx.proved, ctx.hStack, ctx.runs.frameHoldsRoot⟩ ctx.assumptions
  have hi : run.rootAddr L ≤ run.config.stackTop := Nat.le_trans (Nat.le_add_right _ _) fits.root
  cases source with
  | beforeInit _
    _ =>
    have spAt : L.regs state L.sp = some (BitVec.ofNat L.wordBits run.config.stackTop) := by
      rw [matched.1]
      exact (ctx.runs.start ctx.assumptions).sp
    exact
      ReactorCode.spIn_ofNat spAt fits.belowBits (Nat.le_trans (Nat.sub_le _ _) hi) (Nat.le_refl _)
  | running _ _ =>
    exact
      ReactorCode.spIn_ofNat matched.1.sp (Nat.lt_of_le_of_lt hi fits.belowBits) (Nat.sub_le _ _) hi
  | ended _ => exact matched.2.2

/-- **The machine simulates the source reactor for one run**, given its placed `ReactorCode`,
`L`'s facts, loader stack placement `hStack`, per-step event tracking `adds`, and target reactor
run proofs `runs`. -/
public theorem reactorSim_of_code {L : LinkTarget} {run : HeadlineRun}
    (ctx : ReactorSimCodeCtx L run) :
    BoundedSim (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
      run.sourceStart (L.start run.loaded)
      (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
      run.built.stackBound run.built.stepBound := by
  refine ⟨ctx.code.sim ctx.proved ctx.hStack ctx.adds ctx.runs ctx.assumptions, (), ?_, ?_, ?_⟩
  · obtain ⟨_, rootChk⟩ := linkUnits_root ctx.assumptions.links
    have starts := ctx.assumptions.starts
    simp only [Reactor.start, rootChk.found, Option.map_some, Option.some.injEq] at starts
    rw [← starts]
    exact ⟨rfl, rfl, rootChk.encoded⟩
  · intro bound hasBound idx src next tgt evs matched stepped
    obtain ⟨steps, state', ans⟩ :=
      ReactorCode.answers
        ⟨ctx.code, ctx.runs, src, tgt, evs, next, ctx.proved, ctx.hStack, ctx.adds, ctx.assumptions,
          matched, stepped⟩
    exact ⟨(), steps, state', ans.star, ans.matched, .inl ans.pos, ans.withinBound bound hasBound⟩
  · intro bound hasBound
    refine ⟨fun {idx src state} matched => ?_, fun {idx src next tgt evs} matched stepped => ?_⟩
    · exact ctx.code.stackWithin_of_spIn hasBound (match_spIn ctx matched)
    · obtain ⟨steps, state', ans⟩ :=
        ReactorCode.answers
          ⟨ctx.code, ctx.runs, src, tgt, evs, next, ctx.proved, ctx.hStack, ctx.adds,
            ctx.assumptions, matched, stepped⟩
      exact
        ⟨(), steps, state', ans.star, ans.matched, .inl ans.pos, fun k _ reached le star =>
          ctx.code.stackWithin_of_spIn hasBound
            (ans.withinStack k reached le (stepN_of_starN star))⟩

/-- **The machine simulates the source reactor**, for any target whose loader places the stack as
`hStack` says, when the build and the loader place every program's reactor and the code of its
`init` and `step` as `ReactorCode` says, and the target runs its own reactor as `ReactorRun` says.
The simulation starts matched, answers each step of the reactor within the step bound and keeps
the stack pointer within the stack bound at matched states and along every answer. -/
public theorem reactorSim_of {L : LinkTarget} (proved : L.Facts)
    (hStack : ReactorCode.LoadStackProp L) (runs : ReactorRun L) (placed : ReactorCode.Holds L) :
    ReactorSim L := by
  intro run assumptions linked
  obtain ⟨code⟩ := placed run assumptions linked
  exact reactorSim_of_code ⟨proved, hStack, runs, assumptions, linked.stepEvents, code⟩

/-- The machine simulates the source reactor for a Linux ELF target. -/
public theorem reactorSim {L : LinkTarget} (proved : L.Facts) (runs : ReactorRun L)
    (placed : ReactorCode.Holds L) (elf : IsElfLinux L) : ReactorSim L :=
  reactorSim_of proved (ReactorCode.LoadStackProp.linux elf) runs placed

end Millipede.Link

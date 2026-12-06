module

public import Millipede.Link.Stub
public import Millipede.Link.CoreChain
public import Millipede.Object.LoaderProofs

/-!
# The reactor simulated by the machine

`reactorSim` proves `ReactorSim` for x86-64 Linux from `Pending.ReactorCode.Statement`,
which says what the build and the loader place: the reactor's code at the entry, patched to reach
`init` and `step`, and the code of `init` and `step`, which realises their Core meanings within
their declared stack and cost. The simulation matches the reactor before `init` with the state
Linux starts the program in, the reactor between calls of `step` with the machine at the loop's
label, the root in the reactor's frame, and an ended reactor with an ended machine.

Each call of `init` or `step` is answered by the reactor's own instructions, which
`Millipede.Link.Stub` runs, and the callee's run, which its realisation gives. The callee returns
with the root's final value in the frame, or ends the process on the way, and the process ends at
the first event that ends it, by `stepN_events`, as the source reactor cuts the call's events.
-/

@[expose] public section

namespace Millipede.Link

open X64
open Millipede.Backend (roundUp16 Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## A call of `init` or `step` from the reactor -/

/-- What the root's value shows of a memory that holds only the root: the encoding of the root at
its address, which the call may write. -/
def rootView (mem : Memory) (addr bytes : Nat) : Memory :=
  { bytes := mem.bytes, regions := [{ base := addr, size := bytes, writable := true }] }

/-- What a call of a function of the reactor's signature shows when the root's address is its
argument and the root's bytes hold its value: the argument represents the root, and the one span
is the root's. -/
theorem callView_root {rootTy : Core.Ty} {root : Core.Val} {bytes : List UInt8} {mem : Memory}
    {addr : Nat} (encoded : rootTy.encode .w64 root = some bytes)
    (held : mem.readBytes addr bytes.length = bytes) (writable : mem.writable addr bytes.length = true) :
    Lower.callView .w64 { params := [.ref true rootTy], result := .unit } reactorConvention [root]
        [addr] mem = ⟨true, [⟨addr, bytes.length, true⟩]⟩ := by
  simp [Lower.callView, Lower.argsView, Lower.paramView, Lower.holdsBytes, encoded, held, writable,
    reactorConvention, Lower.paramWords, Lower.hiddenSpan, Lower.exclusiveApart,
    Lower.Convention.argWords, Lower.ParamClass.wordCount]

/-- Memory holds the final value of the root, the one exclusive reference of the reactor's
signature, when it holds its encoding at the root's span. -/
theorem finalsRepresent_root {rootTy : Core.Ty} {mem : Memory} {span : Lower.Span}
    {root : Core.Val}
    (represents : Lower.finalsRepresent .w64 mem [.ref true rootTy] [span] [root] = true) :
    ∃ bytes, rootTy.encode .w64 root = some bytes ∧ mem.readBytes span.addr bytes.length = bytes := by
  simp only [Lower.finalsRepresent, ite_true, Bool.and_eq_true] at represents
  obtain ⟨found, -⟩ := represents
  split at found
  · rename_i bytes encoded
    exact ⟨bytes, encoded, by simpa using found⟩
  · cases found

/-- Two memories that hold the same bytes at a run read the same bytes there. -/
theorem Memory.readBytes_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes]
  exact List.map_congr_left fun i member => same i (List.mem_range.mp member)

/-- A callee of the reactor: its symbol, where its code sits, the stack and the instructions a
call of it may take, and its Core meaning. This is data, with a proof-only meaning. -/
structure Callee where
  /-- the symbol -/
  sym : String
  /-- the address of its code -/
  addr : Nat
  /-- the stack bytes a call may use below the root, its return address included -/
  need : Nat
  /-- the instructions a call may take, when they are bounded by a number -/
  cost : Option Nat
  /-- its Core meaning -/
  meaning : Core.FnMeaning

/-- What the reactor needs of a callee whose parameter is the root of type `rootTy`: the call
reaches its code, which realises its meaning, and the root passes by reference. This is
proof-only evidence. -/
structure Callee.Ok (callee : Callee) (layout : ReactorLayout) (rootTy : Core.Ty) : Prop where
  /-- the call reaches the code within the stack -/
  call : layout.CallOk callee.sym callee.addr callee.need
  /-- the code realises the meaning -/
  realises : RealisesCore layout.env layout.placement.code callee.addr callee.need callee.cost
    { params := [.ref true rootTy], result := .unit } callee.meaning
  /-- the root passes by reference -/
  conv : Lower.Convention.ofSig .w64 { params := [.ref true rootTy], result := .unit } =
    .ok reactorConvention
  /-- the root's size is the reactor's -/
  size : rootTy.size .w64 = layout.stub.rootBytes

/-- A run whose states keep `rsp` within bounds keeps it within wider bounds. -/
theorem RspWithin.widen {env : MachEnv} {state : MachState} {steps low high low' high' : Nat}
    (within : RspWithin env state steps low high) (lower : low' ≤ low) (higher : high ≤ high') :
    RspWithin env state steps low' high' := by
  intro k reached le run
  obtain ⟨rsp, held, above, below⟩ := within k reached le run
  exact ⟨rsp, held, by omega, by omega⟩

/-- How a call of `init` or `step` from the reactor ends: back after the call, inside the reactor's
frame, with the call's events and the root's final value in the frame, or with the process
ended at a prefix of the call's events. This is a `Prop`. -/
def CallEnds (layout : ReactorLayout) (rootTy : Core.Ty) (pc : Nat) (r : Core.CallResult)
    (final : MachState) : Prop :=
  (layout.InFrame final ∧ final.rip = layout.addr (pc + 2) ∧ final.world = r.world ∧
    ∀ root', r.finals = [root'] → ∃ bytes, rootTy.encode .w64 root' = some bytes ∧
      final.mem.readBytes layout.rootAddr bytes.length = bytes) ∨
  (final.exitStatus.isSome ∧ final.world <+: r.world)

/-- **A call of the reactor is answered by the callee's run.** From a state inside the reactor's
frame at the move before a call, with the root's encoding in the frame, the machine moves the
root's address, calls, and runs the callee to a return after the call or to the end of the
process, as `CallEnds` says, within the callee's cost and two more instructions, keeping `rsp`
within the callee's stack and the root's address. -/
theorem call_answers {layout : ReactorLayout} (placed : layout.Placed) {rootTy : Core.Ty}
    {callee : Callee} (ok : callee.Ok layout rootTy) {state : MachState} {pc : Nat}
    (frame : layout.InFrame state) (rip : state.rip = layout.addr pc)
    (moveAt : layout.instrs[pc]? = some (.movRR .rdi .rsp))
    (callAt : layout.instrs[pc + 1]? = some (.call callee.sym)) {root : Core.Val}
    {bytes : List UInt8} (encoded : rootTy.encode .w64 root = some bytes)
    (held : state.mem.readBytes layout.rootAddr bytes.length = bytes) {r : Core.CallResult}
    (called : callee.meaning [root] state.world = some r) :
    ∃ (steps : Nat) (final : MachState), 0 < steps ∧ stepN layout.env steps state = some final ∧
      (∀ c, callee.cost = some c → steps ≤ 2 + c) ∧
      RspWithin layout.env state steps (layout.rootAddr - callee.need) layout.rootAddr ∧
      CallEnds layout rootTy pc r final := by
  have frameFits := placed.frame
  have below := placed.below
  have fits := ok.call.fits
  have above := ok.call.above
  have room := ok.call.room
  have rootBelow : layout.rootAddr ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr]; omega
  have rootNat : (BitVec.ofNat 64 layout.rootAddr).toNat = layout.rootAddr := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have length : bytes.length = layout.stub.rootBytes :=
    (Core.Layout.roundTrip .w64 rootTy root bytes encoded).1.trans ok.size
  have rootFits : layout.rootAddr + layout.stub.rootBytes ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr, reactorStack, rootReserve, roundUp16] at frameFits ⊢; omega
  obtain ⟨first, entry, positive, fewer, entered, entryOk, world1, defined1, regions1, regsKept, bytesKept,
    within1⟩ := call_enters placed frame rip moveAt callAt ok.call
  -- the callee's view: the root alone, which lies above the callee's stack
  let rsp : BitVec 64 := BitVec.ofNat 64 layout.rootAddr - 8
  have rspTop : rsp.toNat + 8 = layout.rootAddr := by
    simp only [rsp]; rw [toNat_sub_eight (by omega), rootNat]; omega
  let linMem : Memory := rootView entry.mem layout.rootAddr layout.stub.rootBytes
  have inRoot : ∀ a, linMem.readable a 1 = true →
      layout.rootAddr ≤ a ∧ a < layout.rootAddr + layout.stub.rootBytes := by
    intro a readable
    simpa [linMem, rootView, Memory.readable, Region.contains] using readable
  have stackEntry : entry.mem.writable layout.stackLow (layout.stackTop - layout.stackLow) = true := by
    simpa [Memory.writable, regions1] using frame.stack
  have machWritable : ∀ a, layout.rootAddr ≤ a → a < layout.rootAddr + layout.stub.rootBytes →
      entry.mem.writable a 1 = true :=
    fun a lo hi => Memory.writable_sub stackEntry (by omega) (by omega)
  have view : MemView linMem entry.mem (fun a => false || callStack rsp callee.need a) := by
    refine ⟨fun _ _ => rfl, fun a readable => ?_, fun a writable => ?_⟩
    · obtain ⟨lo, hi⟩ := inRoot a readable
      refine ⟨Memory.readable_of_writable (machWritable a lo hi), ?_⟩
      simp only [callStack, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · obtain ⟨lo, hi⟩ := inRoot a (Memory.readable_of_writable writable)
      exact machWritable a lo hi
  have heldEntry : linMem.readBytes layout.rootAddr bytes.length = bytes := by
    exact (Memory.readBytes_congr (mem' := linMem) (mem := state.mem)
      fun i _ => bytesKept (layout.rootAddr + i) (Nat.le_add_right _ _)).trans held
  have writableRoot : linMem.writable layout.rootAddr bytes.length = true := by
    simp [linMem, rootView, Memory.writable, Region.contains, length]
  have viewIs := callView_root (rootTy := rootTy) encoded heldEntry writableRoot
  have argsNat : [BitVec.ofNat 64 layout.rootAddr].map BitVec.toNat = [layout.rootAddr] := by
    simp [rootNat]
  obtain ⟨outcome, second, final, represents, ran, exit, within2, cost2⟩ :=
    ok.realises entry rsp (layout.addr (pc + 2)) [BitVec.ofNat 64 layout.rootAddr] linMem
      (fun _ => false) reactorConvention [root] r
      (CodeIn.of_kept frame.code (MemKept.of_stepN first entered)) entryOk view defined1 ok.conv
      (by rw [argsNat, viewIs]) (by rw [world1]; exact called)
  rw [argsNat, viewIs] at represents
  refine ⟨first + second, final, by omega, by rw [stepN_add, entered, Option.bind_some]; exact ran,
    fun c costIs => by have := cost2 c costIs; omega, ?_, ?_⟩
  · refine RspWithin.append (RspWithin.widen within1 (by omega) (Nat.le_refl _)) entered ?_
    rw [rspTop] at within2
    exact within2
  · rcases exit with returned | ended
    · refine Or.inl ⟨⟨returned.running, ?_, fun reg member => ?_, ?_, returned.defined, ?_⟩,
        returned.rip, returned.world.trans represents.world, fun root' finals => ?_⟩
      · rw [returned.rspPopped]
        simp [rsp, BitVec.sub_add_cancel]
      · have notRsp : reg ≠ .rsp := by
          simp [calleeSaved] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have notRdi : reg ≠ .rdi := by
          simp [calleeSaved] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [returned.saved reg member, regsKept reg notRsp notRdi]
        exact frame.saved reg member
      · simpa [Memory.writable, returned.regions] using stackEntry
      · exact CodeIn.of_kept frame.code (MemKept.of_stepN _
          (by rw [stepN_add, entered, Option.bind_some]; exact ran))
      · have finalsHeld := represents.finals
        rw [finals] at finalsHeld
        obtain ⟨bytes', encoded', held'⟩ := finalsRepresent_root finalsHeld
        refine ⟨bytes', encoded', ?_⟩
        refine Eq.trans (Memory.readBytes_congr (mem := outcome.mem) fun i _ => ?_) held'
        rw [returned.mem _ (by simp only [Backend.inRange, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]; omega)]
        rfl
    · exact Or.inr ⟨ended.ended, represents.world ▸ ended.eventsPrefix⟩

/-! ## What the loader gives -/

/-- When the loader loads a file, the top of the stack is aligned to 16 bytes and above the
stack's size, `rsp` starts there, and the stack region may be written. -/
theorem load_stack {machine : Obj.Machine} {config : Loader.LoadConfig} {file : List UInt8}
    {loaded : Loader.Loaded} (loads : Loader.load machine config file = .ok loaded) :
    config.stackTop % 16 = 0 ∧ config.stackSize ≤ config.stackTop ∧
      loaded.stackPointer = config.stackTop ∧
      loaded.memory.writable (config.stackTop - config.stackSize) config.stackSize = true := by
  have shape := Loader.load_ok loads
  unfold Loader.load at loads
  simp only [Loader.ite_eq_ok, Loader.bind_eq_ok, Loader.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at loads
  obtain ⟨-, -, -, -, -, -, -, -, sized, aligned, -, -⟩ := loads
  refine ⟨by omega, by omega, by rw [shape], ?_⟩
  rw [shape]
  simp only [Memory.writable, List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_map,
    List.mem_append, List.mem_singleton]
  intro i lt
  exact ⟨_, ⟨_, Or.inr rfl, rfl⟩, by simp [Region.contains]; omega⟩

/-! ## Runs and the reactor's cut -/

/-- A run of the machine's semantics is a run of `X64.stepN`. -/
theorem stepN_of_starN {oracle : Oracle} {loaded : Loader.Loaded} :
    ∀ {steps : Nat} {state last : MachState} {trace : List Event},
      (machineSemantics oracle loaded).StarN steps state trace last →
      stepN (machEnv oracle loaded) steps state = some last
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .step head rest => by
    obtain ⟨stepped, -⟩ := head
    simp only [stepN, stepped, Option.bind_some]
    exact stepN_of_starN rest

/-- A call of the reactor that goes on is a call of the function's meaning that gives back a unit
result and one final root, and its transition cuts the call's events at the first that ends the
process. -/
theorem Reactor.call_some {exits : ExternCall → Bool} {env : Core.Env} {sym : String}
    {root : Core.Val} {world : World} {transition : Reactor.Transition}
    (called : Reactor.call exits env sym root world = some transition) :
    ∃ root' world', env sym [root] world =
        some { result := .unit, finals := [root'], world := world' } ∧
      transition =
        { events := (Reactor.cutAtExit exits (world'.drop world.length)).1,
          next := if (Reactor.cutAtExit exits (world'.drop world.length)).2 then
              .ended (world ++ (Reactor.cutAtExit exits (world'.drop world.length)).1)
            else .running root' world' } := by
  unfold Reactor.call at called
  split at called
  · rename_i root' world' found
    exact ⟨root', world', found, (Option.some.inj called).symm⟩
  · cases called

/-- Events cut at an event that ends the process stay cut there whatever follows them. -/
theorem cutAtExit_ended_append {exits : ExternCall → Bool} :
    ∀ {events : List Event} (rest : List Event),
      Reactor.cutAtExit exits events = (events, true) →
        Reactor.cutAtExit exits (events ++ rest) = (events, true)
  | [], _, cut => by simp [Reactor.cutAtExit] at cut
  | event :: events, rest, cut => by
    rw [List.cons_append]
    simp only [Reactor.cutAtExit] at cut ⊢
    split
    · rename_i ends
      simp only [ends, ite_true, Prod.mk.injEq, List.cons.injEq, true_and] at cut
      simp [cut.1]
    · rename_i goesOn
      simp only [goesOn, Bool.false_eq_true, ite_false, Prod.mk.injEq, List.cons.injEq,
        true_and] at cut
      simp only [cutAtExit_ended_append rest (Prod.ext cut.1 cut.2), Prod.mk.injEq, true_and]

/-- The loop's label takes no bytes, so it sits where the move after it does. -/
theorem ReactorLayout.addr_loop {layout : ReactorLayout} (placed : layout.Placed) :
    layout.addr layout.loopIndex = layout.addr (layout.loopIndex + 1) := by
  have asmLayout := layout.asm.layout_of_holds layout.instrs
    (assemble_holds layout.instrs layout.asm placed.assembled)
  have ok := asmLayout.instrOk layout.loopIndex (.label 0) (layout.instrs_tail 2)
  simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [ReactorLayout.addr, codeAddr, ok.1]

/-! ## What the link gives -/

/-- When the units link, the root has a starting value, written as zero bytes, and passes by
reference to `init` and `step`. -/
theorem linkUnits_root {toolchain : Toolchain} {units : List CompiledUnit} {entry : ProgramEntry}
    {built : Build} (links : linkUnits toolchain units entry = .ok built) :
    ∃ root, entry.rootStart toolchain.width = some root ∧
      entry.root.encode toolchain.width root =
        some (List.replicate (entry.root.size toolchain.width) 0) ∧
      Lower.Convention.ofSig toolchain.width entry.reactorSig = .ok reactorConvention := by
  have checked : checkRoot toolchain.width entry = .ok () := by
    simp only [linkUnits, bind, Except.bind] at links
    split at links
    · cases links
    · rename_i ok; exact ok
  unfold checkRoot at checked
  split at checked
  · rename_i root found
    simp only [bind, Except.bind] at checked
    split at checked
    · cases checked
    · rename_i encodes
      split at checked
      · cases checked
      · rename_i passes
        refine ⟨root, found, by simpa using encodes, ?_⟩
        simp only [ne_eq, Decidable.not_not] at passes
        revert passes
        cases Lower.Convention.ofSig toolchain.width entry.reactorSig <;> simp [Except.toOption]
  · cases checked

/-! ## What the build places -/

/-- One run the headline theorem is about: the program's source meanings and units, its entry,
what the link built, the oracle, how the loader starts it and the state it starts in, and the
reactor's first state. This is data. -/
structure HeadlineRun where
  /-- the source meanings -/
  meaning : Oracle → Core.Env
  /-- the compiled units -/
  units : List CompiledUnit
  /-- the program's entry -/
  entry : ProgramEntry
  /-- what the link built -/
  built : Build
  /-- the oracle -/
  oracle : Oracle
  /-- how the loader starts the program -/
  config : Loader.LoadConfig
  /-- the state the loader gives -/
  loaded : Loader.Loaded
  /-- the reactor's first state -/
  sourceStart : Reactor.State

namespace HeadlineRun

/-- The headline's assumptions about the run, for a target. -/
abbrev Assumptions (target : Target) (run : HeadlineRun) : Prop :=
  Headline.Assumptions target run.meaning run.units run.entry run.built run.oracle run.config
    run.loaded run.sourceStart

/-- The size of the root on x86-64. -/
abbrev rootBytes (run : HeadlineRun) : Nat := run.entry.root.size .w64

/-- The reactor's stub of the run's program. -/
abbrev stub (run : HeadlineRun) : ReactorStub :=
  { init := run.entry.init, step := run.entry.step, rootBytes := run.rootBytes }

/-- The machine the run runs on. -/
abbrev env (run : HeadlineRun) : MachEnv := machEnv run.oracle run.loaded

end HeadlineRun

/-- What the build places for `init` or `step`, which the reactor reaches after `stubSteps` of its
own instructions: the symbol's meaning is the source's, its code sits where the reactor's call
reaches and realises that meaning within a stack that fits the stack region and the stack bound,
and within the step bound. This is proof-only evidence. -/
structure EntryCode (run : HeadlineRun) (placement : Placement) (stubSteps : Nat) (callee : Callee) :
    Prop where
  /-- the meaning is the source's -/
  meaning : callee.meaning = run.meaning run.oracle callee.sym
  /-- the call reaches the code -/
  placed : placement.symbolAddr callee.sym = some callee.addr
  /-- the code realises the meaning -/
  realises : RealisesCore run.env placement.code callee.addr callee.need callee.cost
    run.entry.reactorSig callee.meaning
  /-- the stack holds at least the return address -/
  room : 8 ≤ callee.need
  /-- the reactor's frame and the callee's stack fit the stack region -/
  fits : reactorStack run.rootBytes + callee.need ≤ run.config.stackSize
  /-- they fit the stack bound -/
  stack : ∀ bound, run.built.stackBound = some bound → reactorStack run.rootBytes + callee.need ≤ bound
  /-- the reactor's instructions and the callee's fit the step bound -/
  steps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, callee.cost = some cost ∧ stubSteps + cost ≤ bound

/-- What the build and the loader place for the reactor: its code assembled, patched to reach
`init` and `step` and placed at the entry among the pieces of the program's code, which the loaded
memory holds, and the code of `init` and `step` as `EntryCode` says. This is data, with
proof-only facts. -/
structure ReactorCode (run : HeadlineRun) where
  /-- where the reactor's code sits, what its calls reach, and the program's code -/
  placement : Placement
  /-- the assembled reactor -/
  asm : AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- `init` -/
  init : Callee
  /-- `step` -/
  step : Callee
  /-- the reactor assembles -/
  assembled : assemble (reactorInstrs run.stub) = .ok asm
  /-- its calls are patched -/
  patched : patchedBytes placement asm = some bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- its first instruction is the entry -/
  start : codeAddr placement asm 0 = BitVec.ofNat 64 run.loaded.entry
  /-- the loaded memory holds the program's code -/
  codeIn : CodeIn run.env run.loaded.memory placement.code
  /-- `init`'s symbol -/
  initSym : init.sym = run.entry.init
  /-- `step`'s symbol -/
  stepSym : step.sym = run.entry.step
  /-- `init`'s code -/
  initCode : EntryCode run placement (reactorSteps run.rootBytes).1 init
  /-- `step`'s code -/
  stepCode : EntryCode run placement (reactorSteps run.rootBytes).2 step

/-- The claim that the build and the loader place every program's reactor and the code of its
`init` and `step` as `ReactorCode` says. -/
def Pending.ReactorCode.Statement : Prop :=
  ∀ run : HeadlineRun, run.Assumptions X64.linux → Nonempty (ReactorCode run)

namespace ReactorCode

variable {run : HeadlineRun}

/-- The reactor's layout. -/
def layout (code : ReactorCode run) : ReactorLayout :=
  { env := run.env, stub := run.stub, asm := code.asm, bytes := code.bytes,
    placement := code.placement, stackTop := run.config.stackTop,
    stackLow := run.config.stackTop - run.config.stackSize }

/-- The lowest `rsp` of the program: below the root by the larger callee stack. -/
def lowest (code : ReactorCode run) : Nat :=
  code.layout.rootAddr - max code.init.need code.step.need

/-- The reactor's layout is placed. -/
theorem placed (code : ReactorCode run) (assumptions : run.Assumptions X64.linux) :
    code.layout.Placed := by
  obtain ⟨aligned, sized, -, -⟩ := load_stack assumptions.loads
  have fits := code.initCode.fits
  have placed := assumptions.stackPlaced
  exact ⟨code.assembled, code.patched, code.piece, aligned, by
    show run.config.stackTop < 2 ^ 63; omega, by
    show run.config.stackTop - run.config.stackSize + reactorStack run.rootBytes ≤ run.config.stackTop
    omega⟩

/-- A callee of the reactor, as the build places it, is what the reactor needs. -/
theorem callee_ok (code : ReactorCode run) (assumptions : run.Assumptions X64.linux)
    {stubSteps : Nat} {callee : Callee} (entryCode : EntryCode run code.placement stubSteps callee) :
    callee.Ok code.layout run.entry.root := by
  obtain ⟨-, -, -, conv⟩ := linkUnits_root assumptions.links
  have fits := entryCode.fits
  have placed := assumptions.stackPlaced
  refine ⟨⟨entryCode.placed, rfl, entryCode.room, ?_, ?_⟩, entryCode.realises, conv, rfl⟩
  · show run.config.stackTop - run.config.stackSize + callee.need ≤
      run.config.stackTop - reactorStack run.rootBytes
    omega
  · show 8 ≤ run.config.stackTop - run.config.stackSize
    omega

end ReactorCode


/-! ## The simulation -/

namespace ReactorCode

variable {run : HeadlineRun}

/-- How the source reactor's states match the machine's: before `init`, the machine is in the
state Linux starts the program in and the root is the zero value; between calls of `step`, the
machine is inside the reactor's frame at the loop's label, with the reactor's events and the
root's encoding in the frame; and an ended reactor matches an ended machine with its events. -/
def Match (code : ReactorCode run) : Reactor.State → MachState → Prop
  | .beforeInit root world, state => state = startState run.loaded ∧ world = [] ∧
      run.entry.root.encode .w64 root = some (List.replicate run.rootBytes 0)
  | .running root world, state => code.layout.InFrame state ∧
      state.rip = code.layout.addr code.layout.loopIndex ∧ state.world = world ∧
      ∃ bytes, run.entry.root.encode .w64 root = some bytes ∧
        state.mem.readBytes code.layout.rootAddr bytes.length = bytes
  | .ended world, state => state.exitStatus.isSome ∧ state.world = world ∧
      RspIn code.lowest run.config.stackTop state

/-- **After a call of `init` or `step`, the machine matches the reactor's next state.** A run of
the machine from a running state with the reactor's events, which returns to the loop's label
with the call's events and the final root in the frame, or ends the process at a prefix of the
call's events, has the events of the reactor's transition, cut at the first that ends the process,
and reaches a state that matches the reactor's next one. -/
theorem after_call (code : ReactorCode run) {state last : MachState} {steps : Nat}
    {root' : Core.Val} {world world' : World} (ran : stepN run.env steps state = some last)
    (running : state.exitStatus = none) (atWorld : state.world = world)
    (ends : (code.layout.InFrame last ∧ last.rip = code.layout.addr code.layout.loopIndex ∧
        last.world = world' ∧ ∃ bytes, run.entry.root.encode .w64 root' = some bytes ∧
          last.mem.readBytes code.layout.rootAddr bytes.length = bytes) ∨
      (last.exitStatus.isSome ∧ last.world <+: world'))
    (lastIn : RspIn code.lowest run.config.stackTop last) :
    (machineSemantics run.oracle run.loaded).StarN steps state
        (Reactor.cutAtExit linuxExits (world'.drop world.length)).1 last ∧
      code.Match (if (Reactor.cutAtExit linuxExits (world'.drop world.length)).2 then
          .ended (world ++ (Reactor.cutAtExit linuxExits (world'.drop world.length)).1)
        else .running root' world') last := by
  obtain ⟨events, grown, cut⟩ := stepN_events rfl running ran
  obtain ⟨events', grown', star⟩ := starN_of_stepN ran
  have same : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  subst same
  rw [atWorld] at grown
  rcases ends with ⟨frame, atLoop, lastWorld, held⟩ | ⟨ended, grows⟩
  · have isCut : Reactor.cutAtExit linuxExits (world'.drop world.length) = (events', false) := by
      rw [← lastWorld, grown, List.drop_left, cut, frame.running]; rfl
    rw [isCut]
    exact ⟨star, frame, atLoop, lastWorld, held⟩
  · obtain ⟨others, othersIs⟩ := grows
    have isCut : Reactor.cutAtExit linuxExits (world'.drop world.length) = (events', true) := by
      rw [← othersIs, grown, List.append_assoc, List.drop_left]
      exact cutAtExit_ended_append others (by rw [cut, ended])
    rw [isCut]
    exact ⟨star, ended, grown, lastIn⟩

end ReactorCode

namespace ReactorCode

variable {run : HeadlineRun}

/-- The state Linux starts the program in is at the reactor's first instruction, with `rsp` at the
top of the stack, the stack writable, no byte undefined and the program's code placed. -/
theorem start_facts (code : ReactorCode run) (assumptions : run.Assumptions X64.linux) :
    (startState run.loaded).rip = code.layout.addr 0 ∧
      (startState run.loaded).regs .rsp = some (BitVec.ofNat 64 run.config.stackTop) ∧
      (startState run.loaded).mem.writable code.layout.stackLow
        (code.layout.stackTop - code.layout.stackLow) = true := by
  obtain ⟨-, sized, pointer, writable⟩ := load_stack assumptions.loads
  refine ⟨code.start.symm, by simp [startState, pointer], ?_⟩
  show run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
    (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true
  rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
    run.config.stackSize by omega]
  exact writable

/-- The bounds of `rsp` along the program: the lowest is above the bottom of the stack bound. -/
theorem lowest_le (code : ReactorCode run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) :
    run.config.stackTop - bound ≤ code.lowest := by
  have initStack := code.initCode.stack bound hasBound
  have stepStack := code.stepCode.stack bound hasBound
  simp only [lowest, layout, ReactorLayout.rootAddr]
  omega

/-- **Each step of the reactor is answered by the machine.** From matched states, each call of
`init` or `step` is answered by a run of at least one step with the call's events, cut at the
first that ends the process, to matched states, within the step bound, keeping `rsp` between the
lowest the program reaches and the top of the stack. -/
theorem answers (code : ReactorCode run) (assumptions : run.Assumptions X64.linux)
    {source next : Reactor.State} {state : MachState} {events : List Event}
    (matched : code.Match source state)
    (stepped : Reactor.transition linuxExits (run.meaning run.oracle) run.entry source =
      some { events, next }) :
    ∃ (steps : Nat) (state' : MachState), 0 < steps ∧
      (machineSemantics run.oracle run.loaded).StarN steps state events state' ∧
      code.Match next state' ∧ (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
      RspWithin run.env state steps code.lowest run.config.stackTop := by
  have placed := code.placed assumptions
  have frameFits := placed.frame
  have rootBelow : code.layout.rootAddr ≤ run.config.stackTop := by
    simp only [ReactorLayout.rootAddr]; exact Nat.sub_le _ _
  have lowestBelow : code.lowest ≤ code.layout.rootAddr - code.init.need ∧
      code.lowest ≤ code.layout.rootAddr - code.step.need := by
    simp only [lowest]; omega
  have zeroLength := zeroRoot_length run.rootBytes
  cases source with
  | ended world => simp [Reactor.transition] at stepped
  | beforeInit root world =>
    obtain ⟨rfl, rfl, zero⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Reactor.call_some stepped
    simp only [Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    obtain ⟨atStart, rspStart, stackStart⟩ := code.start_facts assumptions
    obtain ⟨steps1, s1, fewer1, ran1, rip1, frame1, world1, zeroBytes, within1⟩ :=
      prologue_runs placed atStart rfl rspStart stackStart (fun _ => rfl) code.codeIn
    have moveAt : code.layout.instrs[code.layout.initIndex]? = some (.movRR .rdi .rsp) := by
      simpa using code.layout.instrs_tail 0
    have callAt : code.layout.instrs[code.layout.initIndex + 1]? = some (.call code.init.sym) := by
      rw [code.initSym]; exact code.layout.instrs_tail 1
    have held : s1.mem.readBytes code.layout.rootAddr (List.replicate run.rootBytes (0 : UInt8)).length =
        List.replicate run.rootBytes 0 := by
      rw [List.length_replicate]; exact zeroBytes
    have called' : code.init.meaning [root] s1.world =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.initCode.meaning, code.initSym, world1]; exact called
    obtain ⟨steps2, final, positive, ran2, cost2, within2, ends⟩ :=
      call_answers placed (code.callee_ok assumptions code.initCode) frame1 rip1 moveAt callAt zero
        held called'
    have ran1' : stepN run.env steps1 (startState run.loaded) = some s1 := ran1
    have ran : stepN run.env (steps1 + steps2) (startState run.loaded) = some final := by
      rw [stepN_add, ran1', Option.bind_some]; exact ran2
    have lastIn : RspIn code.lowest run.config.stackTop final := by
      obtain ⟨rsp, heldRsp, above, below⟩ := within2 steps2 final (Nat.le_refl _) ran2
      exact ⟨rsp, heldRsp, by omega, by omega⟩
    obtain ⟨star, matched'⟩ := code.after_call (root' := root') ran rfl rfl
      (by
        rcases ends with ⟨frame, atLoop, lastWorld, finals⟩ | ended
        · exact Or.inl ⟨frame, atLoop, lastWorld, finals root' rfl⟩
        · exact Or.inr ended) lastIn
    refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, ?_⟩
    · obtain ⟨cost, costIs, fits⟩ := code.initCode.steps bound hasBound
      have := cost2 cost costIs
      have stores : (zeroRoot code.layout.stub.rootBytes).length =
          run.rootBytes / 8 + run.rootBytes % 8 := zeroRoot_length _
      simp only [reactorSteps] at fits
      omega
    · refine RspWithin.append (RspWithin.widen within1 (by omega) (Nat.le_refl _)) ran1
        (RspWithin.widen within2 (by omega) rootBelow)
  | running root world =>
    obtain ⟨frame, atLoop, atWorld, bytes, encoded, held⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Reactor.call_some stepped
    simp only [Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    have moveAt : code.layout.instrs[code.layout.loopIndex + 1]? = some (.movRR .rdi .rsp) :=
      code.layout.instrs_tail 3
    have callAt : code.layout.instrs[code.layout.loopIndex + 1 + 1]? =
        some (.call code.step.sym) := by
      rw [code.stepSym]; exact code.layout.instrs_tail 4
    have called' : code.step.meaning [root] state.world =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.stepCode.meaning, code.stepSym, atWorld]; exact called
    obtain ⟨steps2, final, positive, ran2, cost2, within2, ends⟩ :=
      call_answers placed (code.callee_ok assumptions code.stepCode) frame
        (atLoop.trans (ReactorLayout.addr_loop placed)) moveAt callAt encoded held called'
    have finalIn : RspIn code.lowest run.config.stackTop final := by
      obtain ⟨rsp, heldRsp, above, below⟩ := within2 steps2 final (Nat.le_refl _) ran2
      exact ⟨rsp, heldRsp, by omega, by omega⟩
    have within2' := RspWithin.widen within2 (low' := code.lowest) (high' := run.config.stackTop)
      (by omega) rootBelow
    rcases ends with ⟨frame2, rip2, world2, finals2⟩ | ended
    · -- back after the call: the jump to the loop's label
      have jumpAt : code.layout.instrs[code.layout.loopIndex + 3]? = some (.jmp 0) :=
        code.layout.instrs_tail 5
      have stepped' : X64.stepCode code.layout.instrs (code.layout.loopIndex + 3) final =
          some { pc := code.layout.loopIndex, state := final } := by
        simp [X64.stepCode, jumpAt, ReactorLayout.labelIndex_loop]
      obtain ⟨steps3, fewer3, ran3, within3⟩ := CodeRun.machine (env := run.env)
        placed.assembled placed.patched placed.piece (CodeRun.single finalIn stepped')
        frame2.code frame2.running finalIn
      have rip2' : final.rip =
          codeAddr code.layout.placement code.layout.asm (code.layout.loopIndex + 3) := rip2
      have finalIs :
          { final with
            rip := (codeAddr code.layout.placement code.layout.asm (code.layout.loopIndex + 3)) } =
            final := by rw [← rip2']
      rw [finalIs] at ran3 within3
      have ran : stepN run.env (steps2 + steps3) state =
          some { final with rip := code.layout.addr code.layout.loopIndex } := by
        have ran2' : stepN run.env steps2 state = some final := ran2
        rw [stepN_add, ran2', Option.bind_some]; exact ran3
      obtain ⟨star, matched'⟩ := code.after_call (root' := root') ran frame.running atWorld
        (Or.inl ⟨⟨frame2.running, frame2.rsp, frame2.saved, frame2.stack, frame2.defined,
          frame2.code⟩, rfl, world2, finals2 root' rfl⟩) ⟨_, frame2.rsp, by
            have := frame2.rsp
            obtain ⟨rsp, heldRsp, above, below⟩ := finalIn
            rw [this, Option.some.injEq] at heldRsp
            subst heldRsp
            exact ⟨above, below⟩⟩
      refine ⟨steps2 + steps3, _, by omega, star, matched', fun bound hasBound => ?_, ?_⟩
      · obtain ⟨cost, costIs, fits⟩ := code.stepCode.steps bound hasBound
        have := cost2 cost costIs
        simp only [reactorSteps] at fits
        omega
      · exact RspWithin.append within2' ran2 within3
    · obtain ⟨star, matched'⟩ := code.after_call (root' := root') ran2 frame.running atWorld
        (Or.inr ended) finalIn
      refine ⟨steps2, final, positive, star, matched', fun bound hasBound => ?_, within2'⟩
      obtain ⟨cost, costIs, fits⟩ := code.stepCode.steps bound hasBound
      have := cost2 cost costIs
      simp only [reactorSteps] at fits
      omega

end ReactorCode

namespace ReactorCode

variable {run : HeadlineRun}

/-- The simulation of the source reactor by the machine, with one index: a matched pair answers
each step with at least one step of the machine. -/
def sim (code : ReactorCode run) (assumptions : run.Assumptions X64.linux) :
    Sim.ForwardSim (sourceReactor X64.linux run.meaning run.entry run.oracle)
      (X64.linux.machine.semantics run.oracle run.loaded) where
  Index := Unit
  order _ _ := False
  wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
  Match _ := code.Match
  halted := by
    intro _ source state matched halted
    obtain ⟨world, rfl⟩ := halted
    exact matched.1
  step := by
    intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, run, matched', -, -⟩ := code.answers assumptions matched stepped
    exact ⟨(), steps, state', run, matched', Or.inl positive⟩

/-- A matched machine state has `rsp` between the lowest the program reaches and the top of the
stack. -/
theorem match_rspIn (code : ReactorCode run) (assumptions : run.Assumptions X64.linux)
    {source : Reactor.State} {state : MachState} (matched : code.Match source state) :
    RspIn code.lowest run.config.stackTop state := by
  have placed := code.placed assumptions
  have below : run.config.stackTop < 2 ^ 63 := placed.below
  have rootBelow : code.layout.rootAddr ≤ run.config.stackTop := by
    simp only [ReactorLayout.rootAddr]; exact Nat.sub_le _ _
  have lowestBelow : code.lowest ≤ code.layout.rootAddr := by simp only [lowest]; omega
  cases source with
  | beforeInit root world =>
    obtain ⟨rfl, -, -⟩ := matched
    obtain ⟨-, rsp, -⟩ := code.start_facts assumptions
    refine ⟨_, rsp, ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;>
      rw [Nat.mod_eq_of_lt (by show run.config.stackTop < 2 ^ 64; omega)] <;> omega
  | running root world =>
    refine ⟨_, matched.1.rsp, ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;>
      rw [Nat.mod_eq_of_lt (by show code.layout.rootAddr < 2 ^ 64; omega)] <;> omega
  | ended world => exact matched.2.2

/-- `rsp` within the bounds of the program lies within the stack bound. -/
theorem stackWithin_of_rspIn (code : ReactorCode run) {bound : Nat}
    (hasBound : run.built.stackBound = some bound) {state : MachState}
    (inBounds : RspIn code.lowest run.config.stackTop state) :
    StackWithin X64.linux run.oracle run.loaded run.config.stackTop bound state := by
  obtain ⟨rsp, held, above, below⟩ := inBounds
  have lowest := code.lowest_le hasBound
  simp only [StackWithin, X64.linux, X64.machineModel, held, Option.map_some, Option.getD_some]
  omega

end ReactorCode

/-- **The machine simulates the source reactor**, for x86-64 Linux, when the build and the loader
place every program's reactor and the code of its `init` and `step` as `ReactorCode` says. The
simulation starts matched, answers each step of the reactor within the step bound and keeps the
stack pointer within the stack bound at matched states and along every answer. -/
theorem reactorSim (placed : Pending.ReactorCode.Statement) :
    ReactorSim X64.linux := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  let run : HeadlineRun := ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart⟩
  obtain ⟨code⟩ := placed run assumptions
  refine ⟨code.sim assumptions, (), ?_, fun bound hasBound => ?_, fun bound hasBound => ⟨?_, ?_⟩⟩
  · -- the reactor's first state matches the machine's
    obtain ⟨root, found, zero, -⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts
    simp only [Reactor.start, found, Option.map_some, Option.some.injEq] at starts
    subst starts
    exact ⟨rfl, rfl, zero⟩
  · intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, run, matched', fewer, -⟩ :=
      code.answers assumptions matched stepped
    exact ⟨(), steps, state', run, matched', Or.inl positive, fewer bound hasBound⟩
  · intro _ source state matched
    exact code.stackWithin_of_rspIn hasBound (code.match_rspIn assumptions matched)
  · intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, ran, matched', -, within⟩ :=
      code.answers assumptions matched stepped
    refine ⟨(), steps, state', ran, matched', Or.inl positive, fun k trace reached le run => ?_⟩
    obtain ⟨rsp, held, above, below⟩ := within k reached le (stepN_of_starN run)
    exact code.stackWithin_of_rspIn hasBound ⟨rsp, held, above, below⟩

/-- The headline theorem of x86-64 Linux follows from the claim that the build and the loader
place the reactor and the code of `init` and `step` as `ReactorCode` says, because the machine
then simulates the source reactor and is deterministic. -/
theorem Compose.x64_headline (placed : Pending.ReactorCode.Statement) :
    Headline.Statement X64.linux :=
  Compose.headline X64.linux (reactorSim placed) X64.machineSemantics_deterministic

end Millipede.Link

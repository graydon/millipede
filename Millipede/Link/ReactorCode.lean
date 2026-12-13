module

public import Millipede.Link.Headline
public import Millipede.Link.CoreChain
public import Millipede.Link.Target
public import Millipede.Link.Machine
public import Millipede.Object.ElfReadProofs

/-!
# What the reactor is given

The reactor is the program's entry, whose own code a target supplies. `ReactorCode` says what the
build and the loader place for a run of the headline theorem: the reactor's code at the entry,
patched to reach `init` and `step`, and the code of `init` and `step`, which realises their Core
meanings within their declared stack and cost. A target's proof that its machine simulates the
reactor, `ReactorSim`, starts from `ReactorCode.Holds`, and `Millipede.Link.reactorCode_holds`
proves it from the theorems of the passes.

The file holds what any such proof needs of the call of a callee from the reactor: the root's view
in memory, when the root passes by reference, what a source call of the reactor gives, and what the
link gives the root.
-/

@[expose] public section

namespace Millipede.Link

/-- What the root's value shows of a memory that holds only the root: the encoding of the root at
its address, which the call may write. -/
def rootView (mem : Memory) (addr bytes : Nat) : Memory :=
  { bytes := mem.bytes, regions := [{ base := addr, size := bytes, writable := true }] }

/-- What a call of a function of the reactor's signature shows when the root's address is its
argument and the root's bytes hold its value: the argument represents the root, and the one span
is the root's. -/
theorem callView_root {rootTy : Core.Ty} {root : Core.Val} {bytes : List UInt8} {mem : Memory}
    {addr : Nat} (encoded : rootTy.encode .w64 root = some bytes)
    (held : mem.readBytes addr bytes.length = bytes) (writable : mem.writable addr bytes.length = true)
    (fits : addr + bytes.length ≤ 2 ^ Core.Width.w64.bits) :
    Lower.callView .w64 { params := [.ref true rootTy], result := .unit } reactorConvention [root]
        [addr] mem = ⟨true, [⟨addr, bytes.length, true⟩]⟩ := by
  simp [Lower.callView, Lower.argsView, Lower.paramView, Lower.holdsBytes, encoded, held, writable,
    fits, reactorConvention, Lower.paramWords, Lower.hiddenSpan, Lower.exclusiveApart,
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

/-! ## What the loader gives -/

/-- When the loader of a Linux target loads a file, the top of the stack is aligned to 16 bytes
and above the stack's size, the stack lies above the first page and below `2^47`, the stack
pointer starts at its top, and the stack region may be written, as every verified object format's
loader guarantees. -/
theorem load_stack {L : LinkTarget} {config : Loader.LoadConfig} {file : List UInt8}
    {loaded : Loader.Loaded}
    (loads : L.toolchain.objectFormat.load config file = .ok loaded) :
    Loader.StackPlaced 0 config loaded :=
  (ObjectFormat.elf_verified L.textLayout.machine).loadStack config file loaded loads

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

/-- The size of the root. -/
abbrev rootBytes (run : HeadlineRun) : Nat := run.entry.root.size .w64

/-- The reactor's stub of the run's program. -/
abbrev stub (run : HeadlineRun) : ReactorStub :=
  { init := run.entry.init, step := run.entry.step, rootBytes := run.rootBytes }

/-- The machine the run runs on. -/
abbrev env (run : HeadlineRun) (L : LinkTarget) : L.Env := L.loadEnv run.oracle run.loaded

end HeadlineRun

/-- What the build places for `init` or `step`, which the reactor reaches after `stubSteps` of its
own instructions: the symbol's meaning is the source's, its code sits where the reactor's call
reaches and realises that meaning within a stack that fits the stack region and the stack bound,
and within the step bound. This is proof-only evidence. -/
structure EntryCode (L : LinkTarget) (run : HeadlineRun) (placement : Backend.Placement)
    (stubSteps : Nat) (callee : Callee) : Prop where
  /-- the meaning is the source's -/
  meaning : callee.meaning = run.meaning run.oracle callee.sym
  /-- the call reaches the code -/
  placed : placement.symbolAddr callee.sym = some callee.addr
  /-- the code realises the meaning -/
  realises : RealisesCore L (run.env L) placement.code callee.addr callee.need callee.cost
    run.entry.reactorSig callee.meaning
  /-- the stack holds at least the return address -/
  room : L.retBytes ≤ callee.need
  /-- the reactor's frame and the callee's stack fit the stack region -/
  fits : L.stubStack run.rootBytes + callee.need ≤ run.config.stackSize
  /-- they fit the stack bound -/
  stack : ∀ bound, run.built.stackBound = some bound → L.stubStack run.rootBytes + callee.need ≤ bound
  /-- the reactor's instructions and the callee's fit the step bound -/
  steps : ∀ bound, run.built.stepBound = some bound →
    ∃ cost, callee.cost = some cost ∧ stubSteps + cost ≤ bound

/-- What the build and the loader place for the reactor: its code assembled, patched to reach
`init` and `step` and placed at the entry among the pieces of the program's code, which the loaded
memory holds, and the code of `init` and `step` as `EntryCode` says. This is data, with
proof-only facts. -/
structure ReactorCode (L : LinkTarget) (run : HeadlineRun) where
  /-- where the reactor's code sits, what its calls reach, and the program's code -/
  placement : Backend.Placement
  /-- the assembled reactor -/
  asm : Backend.AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- `init` -/
  init : Callee
  /-- `step` -/
  step : Callee
  /-- the reactor assembles -/
  assembled : L.assemble (L.reactorInstrs run.stub) = .ok asm
  /-- it is at an address the code's alignment divides -/
  aligned : placement.codeBase % L.codeAlign = 0
  /-- its calls are patched -/
  patched : L.patch placement asm = some bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- its first instruction is the entry -/
  start : Backend.SelTarget.codeAddr placement asm 0 = BitVec.ofNat 64 run.loaded.entry
  /-- the loaded memory holds the program's code -/
  codeIn : L.CodeIn (run.env L) run.loaded.memory placement.code
  /-- `init`'s symbol -/
  initSym : init.sym = run.entry.init
  /-- `step`'s symbol -/
  stepSym : step.sym = run.entry.step
  /-- `init`'s code -/
  initCode : EntryCode L run placement (L.stubSteps run.rootBytes).1 init
  /-- `step`'s code -/
  stepCode : EntryCode L run placement (L.stubSteps run.rootBytes).2 step

/-- The build and the loader place every program's reactor and the code of its `init` and `step`
as `ReactorCode` says. `Millipede.Link.reactorCode_holds` proves it from the claims of the
passes. -/
def ReactorCode.Holds (L : LinkTarget) : Prop :=
  ∀ run : HeadlineRun, run.Assumptions L.target → Nonempty (ReactorCode L run)


end Millipede.Link

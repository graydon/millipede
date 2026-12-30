module

public import Millipede.Link.CoreChain
public import Millipede.Link.Machine
public import Millipede.Link.CTable
import Millipede.Object.ElfReadProofs

/-!
# What the reactor is given

The reactor is the program's entry, whose own code a target supplies. `ReactorCode` says what the
build and the loader place for a run of the headline theorem: the reactor's code at the entry,
patched to reach `init` and `step`, and the code of `init` and `step`, which realises their Core
meanings within their declared stack and cost. A target's proof that its machine simulates the
reactor, `ReactorSim`, starts from `ReactorCode.Holds`, and `Millipede.Link.reactorCode_holds`
proves it from the theorems of the passes.

A run, `HeadlineRun`, may call C functions, whose entries its machine holds, `withC`.
`HeadlineRun.CLinked` is what the proofs need of that machine: it runs the loaded program's code
against the loaded program's oracle and system calls, a step adds at most one event, no symbol a
unit declares is a C entry, and each C function a compile calls has its entry, whose call is
Core's extern call.

The file holds what any such proof needs of the call of a callee from the reactor: the root's view
in memory, when the root passes by reference, what a source call of the reactor gives, and what the
link gives the root.
-/

namespace Millipede.Link

/-- What the root's value shows of a memory that holds only the root: the encoding of the root at
its address, which the call may write. -/
@[expose]
public def rootView (mem : Memory) (addr bytes : Nat) : Memory :=
  { bytes := mem.bytes, regions := [{ base := addr, size := bytes, writable := true }] }

/-- A reactor root value encoded as bytes and stored in writable memory without wrapping the
address space. This is a mix: the first five fields are data, and the last four are proof-only
evidence. -/
public structure RootStored (width : Core.Width) where
  /-- the Core type of the reactor root -/
  rootTy : Core.Ty
  /-- the reactor root value -/
  root : Core.Val
  /-- the encoded bytes of `root` -/
  bytes : List UInt8
  /-- the memory holding the root -/
  mem : Memory
  /-- the address of the root in `mem` -/
  addr : Nat
  /-- `root` encodes as `bytes` under `rootTy` -/
  encoded : rootTy.encode width root = some bytes
  /-- `mem` holds `bytes` at `addr` -/
  held : mem.readBytes addr bytes.length = bytes
  /-- `mem` is writable across the root's bytes -/
  writable : mem.writable addr bytes.length = true
  /-- the root's bytes do not wrap past `2 ^ width.bits` -/
  fits : addr + bytes.length ≤ 2 ^ width.bits

/-- What a call of a function of the reactor's signature shows when the root's address is its
argument and the root's bytes hold its value: the argument represents the root, and the one span
is the root's. -/
public theorem callView_root {width : Core.Width} (stored : RootStored width) :
    Lower.callView width { params := [.ref true stored.rootTy], result := .unit } reactorConvention
        [stored.root] [stored.addr] stored.mem =
      ⟨true, [⟨stored.addr, stored.bytes.length, true⟩]⟩ := by
  simp [Lower.callView, Lower.argsView, Lower.paramView, Lower.holdsBytes, stored.encoded,
    stored.held, stored.writable, stored.fits, reactorConvention, Lower.paramWords,
    Lower.hiddenSpan, Lower.exclusiveApart, Lower.Convention.argWords, Lower.ParamClass.wordCount]

/-- Memory holds the final value of the root, the one exclusive reference of the reactor's
signature, when it holds its encoding at the root's span. -/
public theorem finalsRepresent_root {width : Core.Width} {rootTy : Core.Ty} {mem : Memory}
    {span : Lower.Span} {root : Core.Val}
    (represents : Lower.finalsRepresent width mem [.ref true rootTy] [span] [root] = true) :
    ∃ bytes,
      rootTy.encode width root = some bytes ∧ mem.readBytes span.addr bytes.length = bytes := by
  simp only [Lower.finalsRepresent, ite_true, Bool.and_eq_true] at represents
  obtain ⟨found, -⟩ := represents
  split at found
  · rename_i bytes encoded
    exact ⟨bytes, encoded, by simpa using found⟩
  · cases found

/-- Two memories that hold the same bytes at a run read the same bytes there. -/
public theorem Memory.readBytes_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes]
  exact List.map_congr_left fun i member => same i (List.mem_range.mp member)

/-- A callee of the reactor: its symbol, where its code sits, the stack and the instructions a
call of it may take, and its Core meaning. This is data, with a proof-only meaning. -/
public structure Callee where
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

/-- When the loader of a Linux ELF target loads a file, the top of the stack is aligned to 16 bytes
and above the stack's size, the stack lies above the first page and below `2^32` (for 32-bit) or
`2^47` (for 64-bit), the stack pointer starts at its top, and the stack region may be written, as
every verified object format's loader guarantees. -/
public theorem load_stack {L : LinkTarget} {config : Loader.LoadConfig}
    {file : List UInt8} {loaded : Loader.Loaded}
    (loads : L.toolchain.objectFormat.load config file = .ok loaded)
    (elf : IsElfLinux L := by exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Loader.StackPlaced 0 config loaded L.stackMaxTop := by
  have loads' : (ObjectFormat.elf L.textLayout.machine).load config file = .ok loaded := by
    simpa [LinkTarget.toolchain, elf.objectFormat_eq] using loads
  exact (ObjectFormat.elf_verified L.textLayout.machine).loadStack config file loaded loads'

/-! ## What the link gives -/

/-- `linkUnits` checks that the root has a starting value whose encoding is all zero bytes and
whose reactor signature passes by reference. This is proof-only evidence. -/
public structure RootChecked (width : Core.Width) (entry : ProgramEntry) (root : Core.Val) :
    Prop where
  /-- the root's starting value exists -/
  found : entry.rootStart width = some root
  /-- the starting value encodes as zero bytes -/
  encoded : entry.root.encode width root = some (List.replicate (entry.root.size width) 0)
  /-- the reactor signature passes by reference -/
  conv : Lower.Convention.ofSig width entry.reactorSig = .ok reactorConvention

/-- When the units link, the root has a starting value, written as zero bytes, and passes by
reference to `init` and `step`. -/
public theorem linkUnits_root {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    ∃ root, RootChecked toolchain.width entry root := by
  have checked : checkRoot toolchain.width entry = .ok () := by
    simp only [linkUnits, bind, Except.bind] at links
    split at links
    · cases links
    · rename_i ok
      exact ok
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

/-- Inputs of one reactor step call `Reactor.call`. This is data. -/
public structure Reactor.CallInput where
  /-- predicate identifying extern calls that end the process -/
  exits : ExternCall → Bool
  /-- Core function environment -/
  env : Core.Env
  /-- called reactor entry symbol -/
  sym : String
  /-- current root value -/
  root : Core.Val
  /-- world at entry to the call -/
  world : World

/-- A call of the reactor that goes on is a call of the function's meaning that gives back a unit
result and one final root, and its transition cuts the call's events at the first that ends the
process. -/
public theorem Reactor.call_some (input : Reactor.CallInput) {transition : Reactor.Transition}
    (called :
      Reactor.call input.exits input.env input.sym input.root input.world = some transition) :
    ∃ root' world',
      input.env input.sym [input.root] input.world =
          some { result := .unit, finals := [root'], world := world' } ∧
        transition =
          { events := (Reactor.cutAtExit input.exits (world'.drop input.world.length)).1,
            next :=
              if (Reactor.cutAtExit input.exits (world'.drop input.world.length)).2 then
                .ended
                  (input.world ++
                    (Reactor.cutAtExit input.exits (world'.drop input.world.length)).1)
              else .running root' world' } := by
  unfold Reactor.call at called
  split at called
  · rename_i root' world' found
    exact ⟨root', world', found, (Option.some.inj called).symm⟩
  · cases called

/-- Events cut at an event that ends the process stay cut there whatever follows them. -/
public theorem cutAtExit_ended_append {exits : ExternCall → Bool} :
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
      simp only [cutAtExit_ended_append rest (Prod.ext cut.1 cut.2)]

/-! ## What the build places -/

/-- One run the headline theorem is about: the program's source meanings, its C units and units,
its entry, what the link built, the oracle, how the loader starts it and the state it starts in, the
reactor's first state, and the entries of the C functions it calls, which the machine holds. This
is data. -/
public structure HeadlineRun where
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
  /-- the units of the C functions, which declare nothing and are linked before the units -/
  cUnits : List CompiledUnit
  /-- the C functions given with their addresses -/
  cSymbols : List (String × Nat)
  /-- the entries of the C functions the units call -/
  entries : List CEntry

namespace HeadlineRun

/-- The headline's assumptions about the run, for a target. -/
public abbrev Assumptions (target : Target) (run : HeadlineRun) : Prop :=
  Headline.CAssumptions target run.meaning run.cUnits run.units run.cSymbols run.entry run.built
    run.oracle run.config run.loaded run.sourceStart

/-- The size of the root. -/
public abbrev rootBytes (run : HeadlineRun) (width : Core.Width := .w64) : Nat :=
  run.entry.root.size width

/-- The reactor's stub of the run's program. -/
public abbrev stub (run : HeadlineRun) (width : Core.Width := .w64) : ReactorStub :=
  { init := run.entry.init, step := run.entry.step, rootBytes := run.rootBytes width }

/-- The machine the run runs on: the loaded program's, with the entries of its C functions. -/
public abbrev env (run : HeadlineRun) (L : LinkTarget) : L.Env :=
  L.withC (L.loadEnv run.oracle run.loaded) run.entries

/-- The machine the run runs on, as a semantics. -/
public abbrev machine (run : HeadlineRun) (L : LinkTarget) : Sim.Semantics :=
  L.semanticsC run.oracle run.loaded run.entries

end HeadlineRun

/-- What the composition needs of the machine a run runs on and of the C functions its units call:
the machine runs against the run's oracle and the system calls of Linux and fetches from the loaded
executable regions; a step adds at most one event; no symbol a unit declares is at an address
whose call is a call of C; each C function a function of a compile calls, at the signature it calls
it, has the entry the table makes at its symbol's address; and the machine's call of such an entry
is Core's extern call. This is proof-only evidence, which a run without C has by the target's
`Facts` and a run with C by the hypotheses of `Headline.CStatement`. -/
public structure HeadlineRun.CLinked (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the machine runs against the run's oracle -/
  oracle : L.oracle (run.env L) = run.oracle
  /-- and the system calls of Linux -/
  syscalls : L.syscalls (run.env L) = SyscallSpec.linux
  /-- it fetches from the loaded executable regions as `L.execAt` describes them -/
  executable : ∀ addr count, L.executable (run.env L) addr count = L.execAt run.loaded addr count
  /-- a step adds at most one event -/
  stepEvents : L.StepsAddEvent (run.env L)
  /-- no symbol a unit declares is at a C entry -/
  apart :
    ∀ sym ∈ declaredSymbols (run.cUnits ++ run.units),
      ∀ addr,
        run.built.cAddress L.toolchain run.config sym = some addr →
          addr < 2 ^ L.wordBits → L.cCall (run.env L) addr = none
  /-- no OS service symbol is at a C entry -/
  osApart :
    ∀ sym ∈ serviceSymbols L.toolchain,
      ∀ addr,
        run.built.cAddress L.toolchain run.config sym = some addr →
          addr < 2 ^ L.wordBits → L.cCall (run.env L) addr = none
  /-- each C function a compile calls has its entry at its symbol's address -/
  sites :
    ∀ steps,
      Steps L.toolchain run.units steps →
        ∀ step ∈ steps,
          ∀ parts : Driver.UnitParts L.toolchain,
            Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
              ∀ fn ∈ parts.rewritten.fns,
                ∀ site ∈ Lower.externSites fn.body,
                  ∃ addr,
                    run.built.cAddress L.toolchain run.config site.1 = some addr ∧
                      L.cMade (run.env L) addr site.1 site.2 ∧
                      ∃ meaning, L.cCall (run.env L) addr = some meaning
  /-- the word width matches `L.width.bits` -/
  hbits : L.width.bits = L.wordBits
  /-- the machine's call of a C entry is Core's extern call -/
  agrees :
    ∀ (addr : Nat) (sym : String) (sig : Core.Sig) (meaning) (core : Core.Env) (free : Nat → Bool),
      L.cMade (run.env L) addr sym sig →
        L.cCall (run.env L) addr = some meaning →
        Lower.RealisesC L.width free sig
          (({ width := L.width, env := core, oracle := L.oracle (run.env L) } : Core.Ctx).callExtern
            (.cfn sym) sig)
          fun world words mem out =>
          meaning world (words.map (BitVec.ofNat L.wordBits)) mem = some (hbits ▸ out)

/-- What the build places for `init` or `step`, which the reactor reaches after `stubSteps` of its
own instructions: the symbol's meaning is the source's, its code sits where the reactor's call
reaches, where no C entry sits, and realises that meaning within a stack that fits the stack region
and the stack bound, and within the step bound. This is proof-only evidence. -/
public structure EntryCode (L : LinkTarget) (run : HeadlineRun) (placement : Backend.Placement)
    (stubSteps : Nat) (callee : Callee) : Prop where
  /-- the meaning is the source's -/
  meaning : callee.meaning = run.meaning run.oracle callee.sym
  /-- the call reaches the code -/
  placed : placement.symbolAddr callee.sym = some callee.addr
  /-- the word width matches `L.width.bits` -/
  hbits : L.width.bits = L.wordBits
  /-- the code realises the meaning -/
  realises :
    RealisesCore
      { env := run.env L, code := placement.code, addr := callee.addr, need := callee.need,
        sig := run.entry.reactorSig, hbits := hbits }
      callee.cost callee.meaning
  /-- the stack holds at least the return address -/
  room : L.retBytes ≤ callee.need
  /-- the reactor's frame and the callee's stack fit the stack region -/
  fits : L.stubStack (run.rootBytes L.width) + callee.need ≤ run.config.stackSize
  /-- they fit the stack bound -/
  stack :
    ∀ bound,
      run.built.stackBound = some bound → L.stubStack (run.rootBytes L.width) + callee.need ≤ bound
  /-- the reactor's instructions and the callee's fit the step bound -/
  steps :
    ∀ bound,
      run.built.stepBound = some bound → ∃ cost, callee.cost = some cost ∧ stubSteps + cost ≤ bound
  /-- no C entry sits at the code -/
  noC : L.cCall (run.env L) callee.addr = none

/-- What the build and the loader place for the reactor: its code assembled, patched to reach
`init` and `step` and placed at the entry among the pieces of the program's code, which the loaded
memory holds, and the code of `init` and `step` as `EntryCode` says. This is data, with
proof-only facts. -/
public structure ReactorCode (L : LinkTarget) (run : HeadlineRun) where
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
  assembled : L.assemble (L.reactorInstrs (run.stub L.width)) = .ok asm
  /-- it is at an address the code's alignment divides -/
  aligned : placement.codeBase % L.codeAlign = 0
  /-- its calls are patched -/
  patched : L.patch placement asm = some bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- its first instruction is the entry -/
  start :
    Backend.SelTarget.codeAddr placement asm 0 L.wordBits = BitVec.ofNat L.wordBits run.loaded.entry
  /-- the loaded memory holds the program's code -/
  codeIn : L.CodeIn (run.env L) run.loaded.memory placement.code
  /-- `init`'s symbol -/
  initSym : init.sym = run.entry.init
  /-- `step`'s symbol -/
  stepSym : step.sym = run.entry.step
  /-- `init`'s code -/
  initCode : EntryCode L run placement (L.stubSteps (run.rootBytes L.width)).1 init
  /-- `step`'s code -/
  stepCode : EntryCode L run placement (L.stubSteps (run.rootBytes L.width)).2 step

/-- The build and the loader place every program's reactor and the code of its `init` and `step`
as `ReactorCode` says. `Millipede.Link.reactorCode_holds` proves it from the claims of the
passes. -/
@[expose]
public def ReactorCode.Holds (L : LinkTarget) : Prop :=
  ∀ run : HeadlineRun, run.Assumptions L.target → run.CLinked L → Nonempty (ReactorCode L run)

/-- The machine of a target simulates the source reactor: for every run the headline is about, a
simulation of the reactor by the run's machine keeps the headline's bounds, as `BoundedSim` says. -/
@[expose]
public def ReactorSim (L : LinkTarget) : Prop :=
  ∀ run : HeadlineRun,
    run.Assumptions L.target →
      run.CLinked L →
      BoundedSim (sourceReactor L.target run.meaning run.entry run.oracle) (run.machine L)
        run.sourceStart (L.start run.loaded)
        (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) run.config.stackTop
        run.built.stackBound run.built.stepBound

end Millipede.Link

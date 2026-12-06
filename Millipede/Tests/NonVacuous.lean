module

public import Millipede.Link.CoreChain
public import Millipede.Link.Canonical
public import Millipede.Tests.E2EPrograms
meta import Millipede.Link.CoreChain
meta import Millipede.Link.Canonical
meta import Millipede.Tests.E2EPrograms

/-!
# The composed theorems are not vacuous

A composed theorem whose premises cannot hold together proves nothing. This file shows, for
`Link.flat_realises` and `Link.core_realises`, that every premise holds together on the function
`countdown_step` of the program `countdown`, compiled, linked and loaded as `scripts/test-e2e.sh`
runs it, at the state the machine model reaches when the reactor first calls it.

Each premise is a `Prop`. For each, a `Bool` check computes it on concrete data and a theorem,
proved once for all data, says that the check implies the premise as the theorem states it, with
every quantifier as written. The guards then evaluate the checks on the example. A premise that
cannot hold, such as code placed in every memory, cannot be implied by a check on one memory, so
its theorem stops compiling.
-/

@[expose] public section

namespace Millipede.Tests.NonVacuous

open Millipede Link

/-! ## Checks and what they imply -/

/-- Whether code is placed in a memory as `X64.CodePlaced` says. -/
def codePlacedCheck (env : X64.MachEnv) (mem : Memory) (placement : X64.Placement)
    (bytes : List UInt8) : Bool :=
  mem.readBytes placement.codeBase bytes.length == bytes &&
    X64.executable env placement.codeBase bytes.length &&
    (List.range bytes.length).all (fun i => !mem.writable (placement.codeBase + i) 1) &&
    decide (placement.codeBase + bytes.length < 2 ^ 64)

theorem codePlaced_of_check {env : X64.MachEnv} {mem : Memory} {placement : X64.Placement}
    {bytes : List UInt8} (check : codePlacedCheck env mem placement bytes = true) :
    X64.CodePlaced env mem placement bytes := by
  simp only [codePlacedCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq] at check
  obtain ⟨⟨⟨bytesAt, fetchable⟩, readOnly⟩, noWrap⟩ := check
  exact ⟨bytesAt, fetchable, readOnly, noWrap⟩

/-- Whether every piece of code is placed in a memory, as `X64.CodeIn` says. -/
def codeInCheck (env : X64.MachEnv) (mem : Memory) (code : List X64.CodePiece) : Bool :=
  code.all fun piece => codePlacedCheck env mem
    { codeBase := piece.base, symbolAddr := fun _ => none, symbolStack := fun _ => 0 } piece.bytes

theorem codeIn_of_check {env : X64.MachEnv} {mem : Memory} {code : List X64.CodePiece}
    (check : codeInCheck env mem code = true) : X64.CodeIn env mem code := by
  simp only [codeInCheck, List.all_eq_true] at check
  exact fun piece member => codePlaced_of_check (check piece member)

/-- The allocated function, when the stages after `lower` accept a Flat function and its patched
bytes are among the placement's code, as `Link.FlatCompiled` says. -/
def flatCompiledCheck (flatFn : Flat.Fn) (placement : X64.Placement) :
    Option (Lin.Fn (Lin.Loc X64.Reg)) :=
  match Backend.runFn (Linearize.fn flatFn) with
  | .error _ => none
  | .ok allocated =>
    match X64.select allocated with
    | .error _ => none
    | .ok instrs =>
      match X64.assemble instrs with
      | .error _ => none
      | .ok asm =>
        match X64.patchedBytes placement asm with
        | none => none
        | some bytes =>
          if (⟨placement.codeBase, bytes⟩ : X64.CodePiece) ∈ placement.code then some allocated
          else none

theorem flatCompiled_of_check {flatFn : Flat.Fn} {placement : X64.Placement}
    {allocated : Lin.Fn (Lin.Loc X64.Reg)} (env : X64.MachEnv)
    (check : flatCompiledCheck flatFn placement = some allocated) :
    FlatCompiled flatFn allocated env placement := by
  unfold flatCompiledCheck at check
  split at check
  · cases check
  · rename_i allocated' backend
    split at check
    · cases check
    · rename_i instrs selected
      split at check
      · cases check
      · rename_i asm assembled
        split at check
        · cases check
        · rename_i bytes patched
          split at check
          · rename_i member
            cases check
            exact ⟨backend, instrs, asm, bytes, selected, assembled, patched, member⟩
          · cases check

/-- Whether `lower`'s premises other than the system calls hold of a function that calls no
Millipede function and no C function: the checks accept it, and its data block's alignment
divides 16, which every frame's data block is aligned to, and its size is the frame's. -/
def corePremisesCheck (f : Core.Fn) (flatFn : Flat.Fn) (allocated : Lin.Fn (Lin.Loc X64.Reg)) :
    Bool :=
  (Lower.callSites f.body).isEmpty && (Lower.externSites f.body).isEmpty &&
    (match Check.fn .w64 (Lower.callSites f.body) f with | .ok () => true | .error _ => false) &&
    (match Borrow.fn .w64 f with | .ok () => true | .error _ => false) &&
    16 % flatFn.dataAlign == 0 && flatFn.dataBytes == (X64.Frame.ofFn allocated).dataBytes

/-- The data block of a frame entered with an aligned stack is aligned to 16 bytes. -/
theorem dataAddrAt_aligned {frame : X64.Frame} {rsp : BitVec 64} {need : Nat}
    (fits : frame.stackBytes ≤ need) (room : need ≤ rsp.toNat)
    (aligned : (rsp.toNat + 8) % 16 = 0) : X64.dataAddrAt frame rsp % 16 = 0 := by
  simp only [X64.dataAddrAt, X64.Frame.stackBytes, X64.Frame.rbpOffset, X64.Frame.bodyBytes,
    X64.Frame.dataOffset, X64.roundUp16] at fits ⊢
  omega

theorem coreCompiled_of_check {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc X64.Reg)} {env : X64.MachEnv} {placement : X64.Placement}
    (calls : CallEnv 64) (lowered : Lower.lowerFn .w64 f = .ok flatFn)
    (flat : flatCompiledCheck flatFn placement = some allocated)
    (check : corePremisesCheck f flatFn allocated = true) (width : core.width = .w64)
    (oracle : env.oracle = core.oracle)
    (syscalls : ∀ number sig, (number, sig) ∈ Lower.syscallSites f.body →
      Lower.SyscallAgrees .w64 env.syscalls number sig) :
    CoreCompiled core f flatFn allocated env placement calls := by
  simp only [corePremisesCheck, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨noCalls, noExterns⟩, checked⟩, borrowed⟩, divides⟩, sameBytes⟩ := check
  refine ⟨lowered, flatCompiled_of_check env flat, fun rsp aligned room => ?_⟩
  have fits := stackBytes_le_stackNeed placement allocated
  refine { sameWidth := width, sameOracle := oracle, placed := ⟨?_, ?_⟩, callees := ?_,
           externs := ?_, syscalls := syscalls, checked := ⟨?_, ?_⟩ }
  · -- the block is aligned to 16 bytes, which its alignment divides
    have sixteen := dataAddrAt_aligned fits room aligned
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divides)
      (Nat.dvd_of_mod_eq_zero sixteen))
  · exact fun _ above below => dataBlock_in_callStack fits room above (sameBytes ▸ below)
  · intro sym sig member; simp [noCalls] at member
  · intro sym sig member; simp [noExterns] at member
  · split at checked
    · rename_i ok; exact ok
    · cases checked
  · split at borrowed
    · rename_i ok; exact ok
    · cases borrowed

/-- Linux's model of `exit` agrees with Core's view of a call that passes one word. -/
theorem syscallAgrees_exit :
    Lower.SyscallAgrees .w64 SyscallSpec.linux 60 { params := [.u64], result := .u64 } := by
  intro conv _ words _
  cases hparams : conv.params with
  | nil => simp [SyscallSpec.linux]
  | cons cls rest => simp [SyscallSpec.linux]

/-- Whether a machine state is at the entry of the code at `addr` as `X64.EntryOk` says. -/
def entryOkCheck (addr : Nat) (args : List (BitVec 64)) (retAddr : BitVec 64) (need : Nat)
    (state : X64.MachState) (rsp : BitVec 64) : Bool :=
  state.rip == BitVec.ofNat 64 addr && state.exitStatus.isNone && state.regs .rsp == some rsp &&
    (rsp.toNat + 8) % 16 == 0 && state.load 8 (X64.rspMem 0) == some retAddr &&
    (List.range args.length).all (fun i =>
      if i < X64.argRegs.length then state.regs (X64.argRegs.getD i .rax) == some (args.getD i 0)
      else state.load 8 (X64.rspMem (8 * (i - X64.argRegs.length + 1))) == some (args.getD i 0)) &&
    (X64.Reg.rbp :: X64.calleeSaved).all (fun r => (state.regs r).isSome) &&
    decide (need ≤ rsp.toNat) && state.mem.writable (rsp.toNat + 8 - need) need &&
    decide (rsp.toNat + 8 < 2 ^ 64)

theorem entryOk_of_check {addr : Nat} {args : List (BitVec 64)} {retAddr : BitVec 64}
    {need : Nat} {state : X64.MachState} {rsp : BitVec 64}
    (check : entryOkCheck addr args retAddr need state rsp = true) :
    X64.EntryOk addr args retAddr need state rsp := by
  simp only [entryOkCheck, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, List.mem_cons] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rip, running⟩, rspAt⟩, aligned⟩, retAt⟩, argsOk⟩, saved⟩, room⟩, writable⟩,
    noWrap⟩ := check
  refine ⟨rip, running, rspAt, aligned, retAt, fun i lt lt' => ?_, fun i lt ge => ?_,
    fun r member => saved r (List.mem_cons.mp member), ⟨room, writable⟩, noWrap⟩
  · have := argsOk i lt'
    simp only [lt, ite_true, beq_iff_eq] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt']
      using this
  · have := argsOk i lt
    simp only [Nat.not_lt.mpr ge, ite_false, beq_iff_eq] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] using this

/-- The memory Lin sees at a call whose only accessible bytes are a run at `base`, which the
call may write. -/
def runView (mem : Memory) (base count : Nat) : Memory :=
  { bytes := mem.bytes, regions := [{ base, size := count, writable := true }] }

/-- Whether the machine may read and write every byte of the run, and none lies in `stack`. -/
def runViewCheck (mem : Memory) (base count : Nat) (stack : Nat → Bool) : Bool :=
  (List.range count).all fun i =>
    mem.readable (base + i) 1 && mem.writable (base + i) 1 && !stack (base + i)

theorem memView_of_check {mem : Memory} {base count : Nat} {stack : Nat → Bool}
    (check : runViewCheck mem base count stack = true) :
    X64.MemView (runView mem base count) mem
      (fun a => !X64.inRange base count a || stack a) := by
  simp only [runViewCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at check
  -- an address Lin may access lies in the run
  have inRun : ∀ a, (runView mem base count).readable a 1 = true →
      base ≤ a ∧ a < base + count := by
    intro a readable
    simpa [runView, Memory.readable, Region.contains] using readable
  refine ⟨fun _ _ => rfl, fun a readable => ?_, fun a writable => ?_⟩
  · obtain ⟨above, below⟩ := inRun a readable
    obtain ⟨⟨machReadable, -⟩, notStack⟩ := check (a - base) (by omega)
    rw [Nat.add_sub_cancel' above] at machReadable notStack
    simp [X64.inRange, above, below, machReadable, notStack]
  · obtain ⟨above, below⟩ := inRun a (Memory.readable_of_writable writable)
    obtain ⟨⟨-, machWritable⟩, -⟩ := check (a - base) (by omega)
    rwa [Nat.add_sub_cancel' above] at machWritable

/-! ## The example -/

open Millipede.Tests.E2E

/-- The address the linker gives a symbol of objects linked in order at the default base. -/
def linkedAddr (objects : List Obj.Object) (sym : String) : Option Nat := do
  let runs := Linker.layoutRuns (Linker.sectionRefs objects) 0x400000 Linker.kindOrder
  let resolution ← (Linker.resolve runs [] 0 [] objects).toOption
  (resolution.exports.find? (·.name = sym)).map (·.addr)

/-- The piece of code that an instruction list of the symbol `name` gives once linked. -/
def pieceOf (objects : List Obj.Object) (name : String) (instrs : List X64.Instr) :
    Option X64.CodePiece := do
  let asm ← (X64.assemble instrs).toOption
  let base ← linkedAddr objects name
  let bytes ← X64.patchedBytes
    { codeBase := base, symbolAddr := linkedAddr objects, symbolStack := fun _ => 0 } asm
  return ⟨base, bytes⟩

/-- Run the machine until it is about to run the instruction at `target`. -/
def runUntil (env : X64.MachEnv) (target : Nat) : Nat → X64.MachState → Option X64.MachState
  | 0, _ => none
  | fuel + 1, state =>
    if state.rip.toNat = target then some state
    else (X64.step env state).bind (runUntil env target fuel)

/-- The data of the example: `countdown_step` lowered, compiled and placed as the build places
it, the machine of the loaded executable, and the state at the first call of `countdown_step`,
with its `rsp`, its return address and the root's address. This is data. -/
structure Example where
  /-- the Flat function `lower` gives -/
  flatFn : Flat.Fn
  /-- where the code sits -/
  placement : X64.Placement
  /-- the machine -/
  env : X64.MachEnv
  /-- the state at entry -/
  entry : X64.MachState
  /-- `rsp` at entry -/
  rsp : BitVec 64
  /-- the return address -/
  retAddr : BitVec 64
  /-- the root's address, the argument -/
  root : BitVec 64

/-- Run the machine to its `calls`-th arrival at `target`, counting from zero. -/
def runToCall (env : X64.MachEnv) (target : Nat) : Nat → X64.MachState → Option X64.MachState
  | 0, state => runUntil env target 10000 state
  | calls + 1, state => do
    let arrived ← runUntil env target 10000 state
    runToCall env target calls (← X64.step env arrived)

/-- The example at the `calls`-th call of `countdown_step`, computed the way the compile of its
one module and the link compute it, or `none` if the recomputed objects are not the link's. -/
def stepExample (calls : Nat) : Option Example := do
  let compiled ← (Driver.compileUnitParts X64.linuxToolchain [] countdownModule).toOption
  let units ← countdown.units.toOption
  let stubSpec : ReactorStub :=
    { init := countdown.entry.init, step := countdown.entry.step, rootBytes := 8 }
  let stub ← (X64.reactorObject stubSpec).toOption
  let objects : List Obj.Object := [compiled.object, stub]
  let built ← (Link.linkUnits X64.linuxToolchain units countdown.entry).toOption
  if built.objects ≠ objects then none
  let fnPieces ← compiled.allocated.fns.mapM fun fn => do
    pieceOf objects fn.name (← (X64.select fn).toOption)
  let stubPiece ← pieceOf objects "_start" (X64.reactorInstrs stubSpec)
  let flatFn ← (Lower.lowerFn .w64 countdownStep).toOption
  let base ← linkedAddr objects countdownStep.name
  let placement : X64.Placement :=
    { codeBase := base, symbolAddr := linkedAddr objects, symbolStack := fun _ => 0,
      code := fnPieces ++ [stubPiece] }
  let loaded ← (Loader.load loadConfig built.executable).toOption
  let env : X64.MachEnv := X64.machEnv zeroOracle loaded
  let entry ← runToCall env base calls (X64.startState loaded)
  let rsp ← entry.regs .rsp
  let retAddr ← entry.load 8 (X64.rspMem 0)
  let root ← entry.regs .rdi
  return { flatFn, placement, env, entry, rsp, retAddr, root }

/-- The Core context of the example: no callee, and the machine's oracle. -/
def exampleCore : Core.Ctx := { width := .w64, env := fun _ _ _ => none, oracle := zeroOracle }

/-- Whether every premise of `core_realises`, and of `flat_realises` within it, and every premise
of the `RealisesCore` it concludes holds on the example, at the `calls`-th call of
`countdown_step`, where the root holds `root`: the stages accept the function and place its code, `lower`'s premises
hold, the code is in the entry's memory, the entry is a C call with the root's address as its
argument, Lin's view of memory is the root alone, no stack byte is undefined, the argument
represents the root, and the Core call returns. -/
def premisesHold (calls root : Nat) : Bool :=
  match stepExample calls with
  | none => false
  | some ex =>
    match flatCompiledCheck ex.flatFn ex.placement with
    | none => false
    | some allocated =>
      let need : Nat := X64.stackNeed ex.placement allocated
      let stack : Nat → Bool := callStack ex.rsp need
      let linMem : Memory := runView ex.entry.mem ex.root.toNat 8
      corePremisesCheck countdownStep ex.flatFn allocated &&
        codeInCheck ex.env ex.entry.mem ex.placement.code &&
        entryOkCheck ex.placement.codeBase [ex.root] ex.retAddr need ex.entry ex.rsp &&
        runViewCheck ex.entry.mem ex.root.toNat 8 stack &&
        (List.range loadConfig.stackSize).all (fun i =>
          !ex.entry.undef (loadConfig.stackTop - loadConfig.stackSize + i)) &&
        (match Lower.Convention.ofSig .w64 countdownStep.sig with
          | .error _ => false
          | .ok conv =>
            (Lower.callView .w64 countdownStep.sig conv [.u64 root] [ex.root.toNat] linMem).represents
              && (countdownStep.meaning exampleCore [.u64 root] ex.entry.world).isSome)

#guard premisesHold 0 40
#guard premisesHold 1 41
#guard !premisesHold 0 41

/-- The system calls `countdown_step` makes agree with Linux's model, the premise of `lower` that
the guard cannot evaluate. -/
theorem countdownStep_syscalls : ∀ number sig, (number, sig) ∈ Lower.syscallSites countdownStep.body →
    Lower.SyscallAgrees .w64 SyscallSpec.linux number sig := by
  intro number sig member
  simp [countdownStep, Lower.syscallSites] at member
  obtain ⟨rfl, rfl⟩ := member
  exact syscallAgrees_exit

/-! ## A call of a function of the program -/

/-- The functions of `bumper`. -/
def bumperFns : List Core.Fn := bumperModule.fns

/-- The canonical call environment of `bumper`'s functions. -/
def bumperCalls : CallEnv 64 :=
  canonicalCalls .w64 (bumper.meaning zeroOracle)
    fun sym => (bumperFns.find? (·.name = sym)).map (·.sig)

/-- The data of a real call of `bumper_bump` from `bumper_step`: where the caller's code sits,
with each symbol's stack its compiled need, the machine, the state at the callee's entry, its
`rsp`, return address and argument, and the state the machine returns in. This is data. -/
structure CallExample where
  /-- the symbols the caller's compiled `call` instructions name -/
  callerCalls : List String
  /-- where the caller's code sits -/
  placement : X64.Placement
  /-- the machine -/
  env : X64.MachEnv
  /-- the state at the callee's entry -/
  entry : X64.MachState
  /-- `rsp` at the callee's entry -/
  rsp : BitVec 64
  /-- the return address -/
  retAddr : BitVec 64
  /-- the argument, the root's address -/
  root : BitVec 64
  /-- the state at the return address -/
  final : X64.MachState

/-- The example of a call, computed the way the compile of `bumper`'s one module and the link
compute it. Each symbol's stack is the one its declaration in the unit's interface gives. -/
def callExample : Option CallExample := do
  let compiled ← (Driver.compileUnitParts X64.linuxToolchain [] bumperModule).toOption
  let units ← bumper.units.toOption
  let unit ← units.head?
  let stubSpec : ReactorStub :=
    { init := bumper.entry.init, step := bumper.entry.step, rootBytes := 8 }
  let stub ← (X64.reactorObject stubSpec).toOption
  let objects : List Obj.Object := [compiled.object, stub]
  let built ← (Link.linkUnits X64.linuxToolchain units bumper.entry).toOption
  if built.objects ≠ objects then none
  let fnPieces ← compiled.allocated.fns.mapM fun fn => do
    pieceOf objects fn.name (← (X64.select fn).toOption)
  let stubPiece ← pieceOf objects "_start" (X64.reactorInstrs stubSpec)
  let caller ← compiled.allocated.fns.find? (·.name = bumperStep.name)
  let placement : X64.Placement :=
    { codeBase := ← linkedAddr objects bumperStep.name, symbolAddr := linkedAddr objects,
      symbolStack := fun sym =>
        ((Core.Decl.find? unit.interface.exports sym).map (·.stack)).getD 0,
      code := fnPieces ++ [stubPiece] }
  let loaded ← (Loader.load loadConfig built.executable).toOption
  let env : X64.MachEnv := X64.machEnv zeroOracle loaded
  let entry ← runToCall env (← linkedAddr objects bump.name) 0 (X64.startState loaded)
  let rsp ← entry.regs .rsp
  let retAddr ← entry.load 8 (X64.rspMem 0)
  let root ← entry.regs .rdi
  let final ← runUntil env retAddr.toNat 10000 (← X64.step env entry)
  return { callerCalls := X64.callSyms caller.code, placement, env, entry, rsp, retAddr, root,
           final }

/-- Whether the facts `X64.CalleesRealise` asks of the canonical environment hold at a real call
with a nonempty outcome: the callee is among the symbols the caller's code calls, which are the
only ones `CalleesRealise` speaks of, the canonical environment gives an outcome, in which the
root holds 41, that outcome extends the world and keeps the regions, the callee may use at least
the word of its return address, and the machine returns from the callee as `X64.ExitOk` says of
that outcome, with Lin seeing only the root. -/
def calleeFactsHold : Bool :=
  match callExample with
  | none => false
  | some ex =>
    let linMem : Memory := runView ex.entry.mem ex.root.toNat 8
    match bumperCalls bump.name ex.entry.world [ex.root] linMem with
    | none => false
    | some outcome =>
      ex.callerCalls.contains bump.name &&
        outcome.mem.readBytes ex.root.toNat 8 == natToBytes 41 8 &&
        ex.entry.world.isPrefixOf outcome.world && outcome.mem.regions == linMem.regions &&
        decide (8 ≤ ex.placement.symbolStack bump.name) &&
        ex.final.rip == ex.retAddr && ex.final.exitStatus.isNone &&
        ex.final.regs .rsp == some (ex.rsp + 8) &&
        (X64.Reg.rbp :: X64.calleeSaved).all (fun r => ex.final.regs r == ex.entry.regs r) &&
        ex.final.world == outcome.world &&
        ex.final.mem.readBytes ex.root.toNat 8 == outcome.mem.readBytes ex.root.toNat 8 &&
        ex.final.mem.regions == ex.entry.mem.regions

#guard calleeFactsHold

/-! ## The headline's assumptions -/

/-- The event of `countdown`'s `exit(42)`, answered by the zero oracle. -/
def exitEvent : Event :=
  { call := { name := .syscall 60, args := [42], bytesIn := [] },
    answer := { result := 0, bytesOut := [] } }

/-- The source reactor of `countdown`. -/
abbrev countdownSource : Sim.Semantics :=
  Reactor.semantics X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry

/-- The states the source reactor of `countdown` reaches under the zero oracle. -/
def countdownStates : List countdownSource.State :=
  [.beforeInit (.u64 0) [], .running (.u64 40) [], .running (.u64 41) [], .ended [exitEvent]]

/-- A state of `countdownStates` is one of its four. -/
theorem mem_countdownStates {state : countdownSource.State} (member : state ∈ countdownStates) :
    state = .beforeInit (.u64 0) [] ∨ state = .running (.u64 40) [] ∨
      state = .running (.u64 41) [] ∨ state = .ended [exitEvent] := by
  unfold countdownStates at member
  rcases List.mem_cons.mp member with first | member
  · exact Or.inl first
  rcases List.mem_cons.mp member with second | member
  · exact Or.inr (Or.inl second)
  rcases List.mem_cons.mp member with third | member
  · exact Or.inr (Or.inr (Or.inl third))
  rcases List.mem_cons.mp member with fourth | member
  · exact Or.inr (Or.inr (Or.inr fourth))
  cases member

/-- Every step from a state of `countdownStates` reaches one of them. Each transition is computed
by the kernel. -/
theorem countdownStates_closed {state next : countdownSource.State} {events : List Event}
    (member : state ∈ countdownStates) (step : countdownSource.Step state events next) :
    next ∈ countdownStates := by
  change Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry state =
    some { events, next } at step
  rcases mem_countdownStates member with rfl | rfl | rfl | rfl
  · rw [show Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry
        (.beforeInit (.u64 0) []) = some { events := [], next := .running (.u64 40) [] } by decide]
      at step
    cases step; unfold countdownStates; simp
  · rw [show Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry
        (.running (.u64 40) []) = some { events := [], next := .running (.u64 41) [] } by decide]
      at step
    cases step; unfold countdownStates; simp
  · rw [show Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry
        (.running (.u64 41) []) = some { events := [exitEvent], next := .ended [exitEvent] } by
        decide] at step
    cases step; unfold countdownStates; simp
  · simp [Reactor.transition] at step

/-- The source reactor of `countdown` never gets stuck under the zero oracle: it reaches only the
states of `countdownStates`, each of which steps or has ended. This is the assumption of the
headline theorem that the guard below cannot evaluate. -/
theorem countdown_safe : countdownSource.Safe (.beforeInit (.u64 0) []) := by
  intro steps trace last run
  -- every state the run reaches is one of the four
  have invariant : Semantics.Invariant countdownSource (.beforeInit (.u64 0) [])
      (fun state => state ∈ countdownStates) :=
    ⟨List.Mem.head _, fun member step => countdownStates_closed member step⟩
  have reached : last ∈ countdownStates :=
    invariant.holds_of_starN invariant.atStart run
  rcases mem_countdownStates reached with rfl | rfl | rfl | rfl
  · refine Or.inr ⟨[], .running (.u64 40) [], ?_⟩
    change Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry _ = _
    decide
  · refine Or.inr ⟨[], .running (.u64 41) [], ?_⟩
    change Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry _ = _
    decide
  · refine Or.inr ⟨[exitEvent], .ended [exitEvent], ?_⟩
    change Reactor.transition X64.linuxToolchain.exits (countdown.meaning zeroOracle) countdown.entry _ = _
    decide
  · exact Or.inl ⟨[exitEvent], rfl⟩

/-- Whether the assumptions of the headline theorem other than the source's safety hold for
`countdown` under the test's load: its one module compiles and its unit links, its reactor starts
where `countdown_safe` starts, the loader loads it, and the stack fits. -/
def headlineAssumptionsHold : Bool :=
  match countdown.units.bind fun units => Link.linkUnits X64.linuxToolchain units countdown.entry with
  | .error _ => false
  | .ok built =>
    Reactor.start .w64 countdown.entry == some (.beforeInit (.u64 0) []) &&
      (Loader.load loadConfig built.executable).toOption.isSome &&
      match built.stackBound with
      | some bound => decide (bound ≤ loadConfig.stackSize)
      | none => true

#guard headlineAssumptionsHold

/-- The premise of the headline theorem that `countdown`'s module is compiled one at a time holds
of the unit its compile gives, with the meanings the source reactor of `countdown` runs. -/
theorem countdown_separate {unit : CompiledUnit} (compiled : countdown.units = .ok [unit]) :
    Separate X64.linuxToolchain countdown.meaning [unit] := by
  have compiledUnit : Driver.compileUnit X64.linuxToolchain [] countdownModule = .ok unit := by
    revert compiled
    simp only [countdown, TestProgram.single]
    cases Driver.compileUnit X64.linuxToolchain [] countdownModule <;>
      simp [Except.map]
  exact .add [] countdownModule unit .empty (by simp) compiledUnit

/-- `countdown`'s one module compiles, so `countdown_separate` applies. -/
def countdownCompiles : Bool :=
  match countdown.units with
  | .ok [_] => true
  | _ => false

#guard countdownCompiles

end Millipede.Tests.NonVacuous

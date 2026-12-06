module

public import Millipede.Link.CoreChain
public import Millipede.Link.Compiled
public import Millipede.Link.Canonical
public import Millipede.Link.Reactor
public import Millipede.Tests.E2EPrograms
public import Millipede.Core.LayoutProofs
meta import Millipede.Link.CoreChain
meta import Millipede.Link.Canonical
meta import Millipede.Link.Reactor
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

The headline theorem's assumptions are shown to hold for `bumper`, its source obligations by
proofs of each function against the specs of its callees, and the rest by guards on `countdown`,
`bumper` and `multi`.
-/

@[expose] public section

namespace Millipede.Tests.NonVacuous

open Millipede Link

/-! ## Checks and what they imply -/

/-- Whether code is placed in a memory as `X64.CodePlaced` says. -/
def codePlacedCheck (env : X64.MachEnv) (mem : Memory) (placement : Backend.Placement)
    (bytes : List UInt8) : Bool :=
  mem.readBytes placement.codeBase bytes.length == bytes &&
    X64.executable env placement.codeBase bytes.length &&
    (List.range bytes.length).all (fun i => !mem.writable (placement.codeBase + i) 1) &&
    decide (placement.codeBase + bytes.length < 2 ^ 64)

theorem codePlaced_of_check {env : X64.MachEnv} {mem : Memory} {placement : Backend.Placement}
    {bytes : List UInt8} (check : codePlacedCheck env mem placement bytes = true) :
    X64.CodePlaced env mem placement bytes := by
  simp only [codePlacedCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq] at check
  obtain ⟨⟨⟨bytesAt, fetchable⟩, readOnly⟩, noWrap⟩ := check
  exact ⟨bytesAt, fetchable, readOnly, noWrap⟩

/-- Whether every piece of code is placed in a memory, as `X64.CodeIn` says. -/
def codeInCheck (env : X64.MachEnv) (mem : Memory) (code : List Backend.CodePiece) : Bool :=
  code.all fun piece => codePlacedCheck env mem
    { codeBase := piece.base, symbolAddr := fun _ => none, symbolStack := fun _ => 0 } piece.bytes

theorem codeIn_of_check {env : X64.MachEnv} {mem : Memory} {code : List Backend.CodePiece}
    (check : codeInCheck env mem code = true) : X64.CodeIn env mem code := by
  simp only [codeInCheck, List.all_eq_true] at check
  exact fun piece member => codePlaced_of_check (check piece member)

/-- The allocated function, when the stages after `lower` accept a Flat function and its patched
bytes are among the placement's code, as `Link.FlatCompiled` says. -/
def flatCompiledCheck (flatFn : Flat.Fn) (placement : Backend.Placement) :
    Option (Lin.Fn (Lin.Loc X64.Reg)) :=
  match Backend.runFn X64.regConv (Linearize.fn flatFn) with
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
          if (⟨placement.codeBase, bytes⟩ : Backend.CodePiece) ∈ placement.code then some allocated
          else none

theorem flatCompiled_of_check {flatFn : Flat.Fn} {placement : Backend.Placement}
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
  simp only [X64.dataAddrAt, Backend.Frame.stackBytes, Backend.Frame.rbpOffset, Backend.Frame.bodyBytes,
    Backend.Frame.dataOffset, Backend.roundUp16] at fits ⊢
  omega

theorem coreCompiled_of_check {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc X64.Reg)} {env : X64.MachEnv} {placement : Backend.Placement}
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
  refine { sameWidth := width, sameOracle := oracle, placed := ⟨?_, ?_, ?_⟩, callees := ?_,
           externs := ?_, syscalls := syscalls, checked := ⟨?_, ?_⟩, calleesRefFree := ?_ }
  · -- the block is aligned to 16 bytes, which its alignment divides
    have sixteen := dataAddrAt_aligned fits room aligned
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divides)
      (Nat.dvd_of_mod_eq_zero sixteen))
  · exact fun _ above below => dataBlock_in_callStack fits room above (sameBytes ▸ below)
  · have := dataBlock_below fits room
    rw [sameBytes]; simp only [Core.Width.w64]; omega
  · intro sym sig member; simp [noCalls] at member
  · intro sym sig member; simp [noExterns] at member
  · split at checked
    · rename_i ok; exact ok
    · cases checked
  · split at borrowed
    · rename_i ok; exact ok
    · cases borrowed
  · intro sym member
    rw [← Driver.callSites_callees, noCalls] at member
    cases member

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
    Backend.MemView (runView mem base count) mem
      (fun a => !Backend.inRange base count a || stack a) := by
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
    simp [Backend.inRange, above, below, machReadable, notStack]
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
    Option Backend.CodePiece := do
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
  placement : Backend.Placement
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
  let placement : Backend.Placement :=
    { codeBase := base, symbolAddr := linkedAddr objects, symbolStack := fun _ => 0,
      code := fnPieces ++ [stubPiece] }
  let loaded ← (Loader.load .x86_64 loadConfig built.executable).toOption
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
  placement : Backend.Placement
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
  let placement : Backend.Placement :=
    { codeBase := ← linkedAddr objects bumperStep.name, symbolAddr := linkedAddr objects,
      symbolStack := fun sym =>
        ((Core.Decl.find? unit.interface.exports sym).map (·.stack)).getD 0,
      code := fnPieces ++ [stubPiece] }
  let loaded ← (Loader.load .x86_64 loadConfig built.executable).toOption
  let env : X64.MachEnv := X64.machEnv zeroOracle loaded
  let entry ← runToCall env (← linkedAddr objects bump.name) 0 (X64.startState loaded)
  let rsp ← entry.regs .rsp
  let retAddr ← entry.load 8 (X64.rspMem 0)
  let root ← entry.regs .rdi
  let final ← runUntil env retAddr.toNat 10000 (← X64.step env entry)
  return { callerCalls := Backend.callSyms caller.code, placement, env, entry, rsp, retAddr, root,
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

/-! ## The headline's assumptions

The headline theorem assumes of the source only what the proofs of each function give against
the specs of the functions it calls, as `Link.SourceObligations` says. They are proved here for
`bumper`, whose `step` calls a function of its own module and sees it only through its spec, so
`Link.SourceObligations.safe` gives that its source reactor never gets stuck under every oracle.
The other assumptions are computed for `countdown`, `bumper` and `multi`. Changing
`bumpContract` to promise that `bumper_bump` adds two makes `bump_realizes` and
`bumperStep_realizes` fail. -/

section SourceObligations

open Core

/-- Unfold Core's evaluation of a call of a function, with the facts and definitions `extra`. -/
syntax "core_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules | `(tactic| core_eval [$extra,*]) => `(tactic| simp [$extra,*,
      Fn.meaning, entryCells, Exp.eval, Atom.eval, Atom.evalScalar, Place.resolve, State.get,
      State.set, State.tick, State.push, State.pop, State.cellAt, Outcome.pop, Outcome.value, BinOp.apply,
      finalValues, Val.get, Val.set, Signal.result, Scalar.result, Scalar.size, Ty.isByRef,
      Ty.isExclusive, Ctx.call, State.passArgs, State.passArg, State.writeBack, State.writeArg,
      Scalar.hasArith, Ctx.callExtern, Sig.syscallForm, externFinals, World.callExtern])

/-- The bytes of a number are the bytes of its remainder modulo the bytes' range. -/
theorem natBytes_mod (value count : Nat) :
    Memory.natBytes (value % 256 ^ count) count = Memory.natBytes value count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih =>
    rw [Memory.natBytes_succ, Memory.natBytes_succ, Nat.pow_succ', Nat.mod_mul_right_div_self,
      ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 (256 ^ count))]

/-- An extern call whose result is a `u64` gives back the answer's word, whatever it is. -/
theorem externResult_u64 (answer : ExternAnswer) (rest : List UInt8) :
    externResult .w64 (.scalar .u64) answer rest =
      some (.scalar .u64 (answer.result % 2 ^ 64)) := by
  have fits : answer.result % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have size : (Ty.scalar .u64).size .w64 = 8 := rfl
  have scalarBytes : Scalar.u64.bytes .w64 = 8 := rfl
  have scalarSize : Scalar.u64.size .w64 = 2 ^ 64 := rfl
  simp only [externResult, size, Ty.ofBytes?, Ty.decode, Ty.encode, scalarBytes, scalarSize,
    List.take_of_length_le (Nat.le_of_eq (Memory.natBytes_length _ _)),
    Layout.bytesToNat_natBytes, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, fits]
  have eight : 8 ≤ 2 * Width.w64.bytes := by decide
  have modEq : Memory.natBytes (answer.result % 18446744073709551616) 8 =
      Memory.natBytes answer.result 8 := natBytes_mod answer.result 8
  simp only [eight, modEq, ite_true, Nat.mod_lt _ (by decide : 0 < 18446744073709551616),
    and_self]

/-- The arguments of a call of a function of the reactor's signature: one `u64`. -/
theorem args_of_admits {args : List Val}
    (admits : Sig.admitsArgs ⟨[.ref true .u64], .unit⟩ .w64 args = true) :
    ∃ n, args = [.scalar .u64 n] := by
  match args, admits with
  | [.scalar .u64 n], _ => exact ⟨n, rfl⟩
  | [], admits | _ :: _ :: _, admits => simp [Sig.admitsArgs, admitsArgList] at admits
  | [v], admits =>
    cases v <;> simp [Sig.admitsArgs, admitsArgList, Ty.admitsPassed, Ty.admits] at admits
    rename_i s n
    cases s <;> simp at admits
    exact ⟨n, rfl⟩

/-- A `u64` below `2 ^ 64` is what a call of a function of the reactor's signature passes. -/
theorem admits_u64 {n : Nat} (lt : n < 2 ^ 64) :
    Sig.admitsArgs ⟨[.ref true .u64], .unit⟩ .w64 [.scalar .u64 n] = true := by
  simp [Sig.admitsArgs, admitsArgList, Ty.admitsPassed, Ty.admits, Scalar.size]
  exact decide_eq_true lt

/-- The `exit` call `bumper_step` makes with the value `v`. -/
def exitCall (v : Nat) : ExternCall := { name := .syscall 60, args := [v], bytesIn := [] }

/-- The contract of `bumper_init`: it sets the root to 40. -/
def initContract : Contract :=
  ⟨fun _ _ => True, fun _ _ _ r => r.finals = [.scalar .u64 40]⟩

/-- The contract of `bumper_bump`: on a root below 42 it adds one and makes no extern call. -/
def bumpContract : Contract :=
  ⟨fun _ args => ∃ n, args = [.scalar .u64 n] ∧ n < 42,
   fun _ args world r => ∀ n, args = [.scalar .u64 n] →
     r = { result := .unit, finals := [.scalar .u64 (n + 1)], world }⟩

/-- The contract of `bumper_step`: on a root below 42 it adds one, and when the sum reaches 42 it
calls `exit`. -/
def stepContract : Contract :=
  ⟨fun _ args => ∃ n, args = [.scalar .u64 n] ∧ n < 42,
   fun _ args world r => ∀ n, args = [.scalar .u64 n] →
     r.finals = [.scalar .u64 (n + 1)] ∧
       (n + 1 < 42 ∨ ∃ answer, r.world = world ++ [{ call := exitCall (n + 1), answer }])⟩

/-- The contracts of `bumper`'s functions. -/
def bumperContracts (sym : String) : Contract :=
  if sym = bumperStep.name then stepContract
  else if sym = bumperInit.name then initContract
  else if sym = bump.name then bumpContract
  else Contract.trivial

/-- The specs and contracts of `bumper`, and its invariant: the root stays below 42. -/
def bumperSpecs : ProgramSpecs where
  contracts := bumperContracts
  specs := extendSpecs bumperContracts (fun _ => none) bumperModule.fns
  invariant root := ∃ n, root = .scalar .u64 n ∧ n < 42

theorem bump_meaning (env : Env) (oracle : Oracle) (n : Nat) (world : World) (lt : n < 42) :
    bump.meaning ⟨.w64, env, oracle⟩ [.scalar .u64 n] world =
      some { result := .unit, finals := [.scalar .u64 (n + 1)], world := world } := by
  have small : n + 1 < 18446744073709551616 := by omega
  core_eval [small, bump, Width.w64]

/-- A run of `bumper_step` on a root below 41, where `bumper_bump` adds one. -/
theorem bumperStep_meaning (env : Env) (oracle : Oracle) (n : Nat) (world : World)
    (lt : n < 41)
    (called : env "bumper_bump" [.scalar .u64 n] world =
      some { result := .unit, finals := [.scalar .u64 (n + 1)], world }) :
    bumperStep.meaning ⟨.w64, env, oracle⟩ [.scalar .u64 n] world =
      some { result := .unit, finals := [.scalar .u64 (n + 1)], world := world } := by
  have below : n + 1 < 42 := by omega
  core_eval [called, below, bumperStep, Width.w64]

/-- A run of `bumper_step` on the root 41, which calls `exit`. -/
theorem bumperStep_meaning_exit (env : Env) (oracle : Oracle) (world : World)
    (called : env "bumper_bump" [.scalar .u64 41] world =
      some { result := .unit, finals := [.scalar .u64 42], world }) :
    bumperStep.meaning ⟨.w64, env, oracle⟩ [.scalar .u64 41] world =
      some
        { result := .unit, finals := [.scalar .u64 42],
          world := world ++ [{ call := exitCall 42, answer := oracle world (exitCall 42) }] } := by
  have params : externParams .w64 [.u64] [.scalar .u64 42] = some [⟨[42], none, [], false⟩] := rfl
  core_eval [called, params, bumperStep, externResult_u64, exitCall]

theorem bump_realizes :
    bump.Realizes .w64 (calleeSpecs bump (importSpecs bumperContracts []))
      (fnSpec bumperContracts bump) := by
  intro env oracle _ args world _ requires
  obtain ⟨n, rfl, lt⟩ := requires
  refine ⟨_, bump_meaning env oracle n world lt, ?_, fun m same => ?_⟩
  · simp [fnSpec, bump, Sig.admitsResult, Ty.admits, admitsFinalList, Ty.isExclusive,
      Ty.admitsPassed, Scalar.size]
    exact decide_eq_true (by omega)
  · simp only [List.cons.injEq, Val.scalar.injEq, true_and, and_true] at same
    subst same
    rfl

theorem bumperInit_realizes :
    bumperInit.Realizes .w64
      (calleeSpecs bumperInit (extendSpecs bumperContracts (importSpecs bumperContracts []) [bump]))
      (fnSpec bumperContracts bumperInit) := by
  intro env oracle _ args world admits _
  obtain ⟨n, rfl⟩ := args_of_admits admits
  exact ⟨_, rfl, rfl, rfl⟩

/-- `bumper_step` realises its spec, seeing `bumper_bump` only through its spec. -/
theorem bumperStep_realizes :
    bumperStep.Realizes .w64
      (calleeSpecs bumperStep
        (extendSpecs bumperContracts (importSpecs bumperContracts []) [bump, bumperInit]))
      (fnSpec bumperContracts bumperStep) := by
  intro env oracle meets args world _ requires
  obtain ⟨n, rfl, lt⟩ := requires
  -- `bumper_bump` adds one, as its spec says
  obtain ⟨r, called, -, ensures⟩ := meets "bumper_bump" (fnSpec bumperContracts bump) rfl
    [.scalar .u64 n] world (admits_u64 (by omega)) ⟨n, rfl, lt⟩
  rw [ensures n rfl] at called
  by_cases below : n < 41
  · refine ⟨_, bumperStep_meaning env oracle n world below called, ?_, fun m same => ?_⟩
    · simp [fnSpec, bumperStep, Sig.admitsResult, Ty.admits, admitsFinalList, Ty.isExclusive,
        Ty.admitsPassed, Scalar.size]
      exact decide_eq_true (by omega)
    · simp only [List.cons.injEq, Val.scalar.injEq, true_and, and_true] at same
      subst same
      exact ⟨rfl, Or.inl (by omega)⟩
  · obtain rfl : n = 41 := by omega
    refine ⟨_, bumperStep_meaning_exit env oracle world called, rfl, fun m same => ?_⟩
    simp only [List.cons.injEq, Val.scalar.injEq, true_and, and_true] at same
    subst same
    exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩

/-- The source obligations of `bumper` hold: each of its functions realises its spec against the
specs of the functions before it, and `init` and `step` keep the root below 42. -/
theorem bumper_obligations :
    SourceObligations X64.linuxToolchain bumper.meaning bumper.entry bumperSpecs where
  functions := .add bumperModule .empty (by intro sym spec found; cases found)
    ⟨bump_realizes, bumperInit_realizes, bumperStep_realizes, trivial⟩
  initSpec := rfl
  stepSpec := rfl
  initRequires root starts := by
    have zero : bumper.entry.rootStart .w64 = some (Val.scalar .u64 0) := rfl
    rw [show X64.linuxToolchain.width = .w64 from rfl, zero] at starts
    cases starts
    exact ⟨rfl, trivial⟩
  initEstablishes root root' world r _ ensures finals _ := by
    have := ensures.symm.trans finals
    simp only [List.cons.injEq, and_true] at this
    exact ⟨40, this.symm, by decide⟩
  stepRequires _ known := let ⟨n, same, lt⟩ := known; ⟨n, by rw [same], lt⟩
  stepPreserves root root' world r known ensures finals continues := by
    obtain ⟨n, rfl, lt⟩ := known
    obtain ⟨finals', grows⟩ := ensures n rfl
    have := finals'.symm.trans finals
    simp only [List.cons.injEq, and_true] at this
    subst this
    rcases grows with below | ⟨answer, extended⟩
    · exact ⟨n + 1, rfl, below⟩
    · simp [Reactor.Continues, extended, Reactor.cutAtExit, X64.linuxToolchain, exitCall,
        linuxSyscallExits] at continues

/-- The source reactor of `bumper` never gets stuck, under every oracle. -/
theorem bumper_safe (oracle : Oracle) :
    (Reactor.semantics X64.linuxToolchain.exits (bumper.meaning oracle) bumper.entry).Safe
      (.beforeInit (.scalar .u64 0) []) :=
  bumper_obligations.safe oracle rfl

end SourceObligations

/-- Whether the assumptions of the headline theorem other than the source obligations hold for a
program under the test's load: its modules compile and its units link, its reactor starts with
the root zero, the loader loads it, and the stack fits and lies where Linux places a stack. -/
def headlineAssumptionsHold (program : TestProgram) : Bool :=
  match program.units.bind fun units => Link.linkUnits X64.linuxToolchain units program.entry with
  | .error _ => false
  | .ok built =>
    Reactor.start .w64 program.entry == some (.beforeInit (.u64 0) []) &&
      (Loader.load .x86_64 loadConfig built.executable).toOption.isSome &&
      decide (4096 ≤ loadConfig.stackTop - loadConfig.stackSize ∧ loadConfig.stackTop ≤ 2 ^ 47) &&
      match built.stackBound with
      | some bound => decide (bound ≤ loadConfig.stackSize)
      | none => true

#guard headlineAssumptionsHold countdown
#guard headlineAssumptionsHold bumper
#guard headlineAssumptionsHold multi

/-- The premise of the headline theorem that `bumper`'s module is compiled one at a time holds
of the unit its compile gives, with the meanings the source reactor of `bumper` runs. -/
theorem bumper_separate {unit : CompiledUnit} (compiled : bumper.units = .ok [unit]) :
    Separate X64.linuxToolchain bumper.meaning [unit] := by
  have compiledUnit : Driver.compileUnit X64.linuxToolchain [] bumperModule = .ok unit := by
    revert compiled
    simp only [bumper, TestProgram.single, TestProgram.units]
    cases Driver.compileUnit X64.linuxToolchain [] bumperModule <;>
      simp [Except.map]
  exact .add { imports := [], module := bumperModule, unit } .empty
    { concrete := rfl, imports := by simp, compiled := compiledUnit }

/-- `bumper`'s one module compiles, so `bumper_separate` applies. -/
def bumperCompiles : Bool :=
  match bumper.units with
  | .ok [_] => true
  | _ => false

#guard bumperCompiles


/-! ## What the build places for the reactor

`ReactorCode.Holds` asks of the build and the loader that they place the reactor's code and the
code of `init` and `step`. Every premise of `ReactorCode` but the realisations of
`init` and `step` is a fact about data, which `reactorCodeHolds` computes on `countdown`, `bumper`
and `multi`, with `init` and `step` given the stack and cost their declarations state.
`entryCode_of_check` and `stubPlaced_of_check` show that the checks imply the premises. -/

/-- The callee the reactor's call of `sym` reaches, as the build places it: its linked address,
and the stack and cost its declaration states. -/
def placedCallee (objects : List Obj.Object) (decls : List Core.Decl) (meaning : Core.FnMeaning)
    (sym : String) : Option Callee := do
  let decl ← Core.Decl.find? decls sym
  return { sym, addr := ← linkedAddr objects sym, need := decl.stack, meaning,
           cost := if decl.cost.terms.isEmpty then some decl.cost.const else none }

/-- Whether a callee is placed for a run as `EntryCode` asks, but for its realisation. -/
def entryCodeCheck (run : HeadlineRun) (placement : Backend.Placement) (stubSteps : Nat)
    (callee : Callee) : Bool :=
  placement.symbolAddr callee.sym == some callee.addr && decide (8 ≤ callee.need) &&
    decide (X64.reactorStack run.rootBytes + callee.need ≤ run.config.stackSize) &&
    (match run.built.stackBound with
      | some bound => decide (X64.reactorStack run.rootBytes + callee.need ≤ bound)
      | none => true) &&
    match run.built.stepBound with
    | some bound => match callee.cost with
      | some cost => decide (stubSteps + cost ≤ bound)
      | none => false
    | none => true

theorem entryCode_of_check {run : HeadlineRun} {placement : Backend.Placement} {stubSteps : Nat}
    {callee : Callee} (check : entryCodeCheck run placement stubSteps callee = true)
    (meaning : callee.meaning = run.meaning run.oracle callee.sym)
    (realises : RealisesCore run.env placement.code callee.addr callee.need callee.cost
      run.entry.reactorSig callee.meaning) :
    EntryCode run placement stubSteps callee := by
  simp only [entryCodeCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨placed, room⟩, fits⟩, stack⟩, steps⟩ := check
  refine ⟨meaning, placed, realises, room, fits, fun bound hasBound => ?_, fun bound hasBound => ?_⟩
  · simpa [hasBound] using stack
  · rw [hasBound] at steps
    cases costIs : callee.cost with
    | none => simp [costIs] at steps
    | some cost => exact ⟨cost, rfl, by simpa [costIs] using steps⟩

/-- Whether the reactor's code is placed as `ReactorCode` asks: assembled to `asm`, patched to
`bytes`, a piece of the placement's code, which the memory holds, and at the entry. -/
def stubPlacedCheck (run : HeadlineRun) (placement : Backend.Placement) (asm : X64.AsmOut)
    (bytes : List UInt8) : Bool :=
  (X64.assemble (X64.reactorInstrs run.stub)).toOption == some asm && X64.patchedBytes placement asm == some bytes &&
    decide ((⟨placement.codeBase, bytes⟩ : Backend.CodePiece) ∈ placement.code) &&
    X64.codeAddr placement asm 0 == BitVec.ofNat 64 run.loaded.entry &&
    codeInCheck run.env run.loaded.memory placement.code

theorem stubPlaced_of_check {run : HeadlineRun} {placement : Backend.Placement} {asm : X64.AsmOut}
    {bytes : List UInt8} (check : stubPlacedCheck run placement asm bytes = true) :
    X64.assemble (X64.reactorInstrs run.stub) = .ok asm ∧ X64.patchedBytes placement asm = some bytes ∧
      (⟨placement.codeBase, bytes⟩ : Backend.CodePiece) ∈ placement.code ∧
      X64.codeAddr placement asm 0 = BitVec.ofNat 64 run.loaded.entry ∧
      X64.CodeIn run.env run.loaded.memory placement.code := by
  simp only [stubPlacedCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨assembled, patched⟩, piece⟩, start⟩, code⟩ := check
  refine ⟨?_, patched, piece, start, codeIn_of_check code⟩
  revert assembled
  cases X64.assemble (X64.reactorInstrs run.stub) <;> simp [Except.toOption]

/-- Whether every premise of `ReactorCode` but the realisations of `init` and `step` holds for a
program under the test's load, its reactor placed as the link places it. The placement's code is
the reactor's piece, read from the linked objects alone. -/
def reactorCodeHolds (program : TestProgram) : Bool := Option.isSome do
  let units ← program.units.toOption
  let built ← (Link.linkUnits X64.linuxToolchain units program.entry).toOption
  let loaded ← (Loader.load .x86_64 loadConfig built.executable).toOption
  let run : HeadlineRun := ⟨program.meaning, units, program.entry, built, zeroOracle, loadConfig,
    loaded, .ended []⟩
  let objects := built.objects
  let asm ← (X64.assemble (X64.reactorInstrs run.stub)).toOption
  let codeBase ← linkedAddr objects "_start"
  let placement : Backend.Placement :=
    { codeBase := codeBase, symbolAddr := linkedAddr objects, symbolStack := fun _ => 0 }
  let bytes ← X64.patchedBytes placement asm
  let placement := { placement with code := [⟨codeBase, bytes⟩] }
  let decls := CompiledUnit.exports units
  let init ← placedCallee objects decls (program.meaning zeroOracle program.entry.init)
    program.entry.init
  let step ← placedCallee objects decls (program.meaning zeroOracle program.entry.step)
    program.entry.step
  if stubPlacedCheck run placement asm bytes &&
      entryCodeCheck run placement (X64.reactorSteps run.rootBytes).1 init &&
      entryCodeCheck run placement (X64.reactorSteps run.rootBytes).2 step
  then some () else none

#guard reactorCodeHolds countdown
#guard reactorCodeHolds bumper
#guard reactorCodeHolds multi

end Millipede.Tests.NonVacuous

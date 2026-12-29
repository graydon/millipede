module

public import Millipede.Compile.LinCalls
public import Millipede.Backend.Realise
public import Millipede.Backend.SelectKit

/-!
# What selection is to achieve, for every target

A `SelTarget` bundles what the statement and the proof of selection need of a target: its machine
model, its selector as a `SelKit`, and its assembler. `SelTarget.SelectCorrect` says what
selection achieves: the patched bytes of a selected and assembled Lin function, placed in memory
and run by the machine from an entry under the C convention, return to the caller as the Lin
function returns, for every placement of the stack, provided the symbols its calls name realise
their meanings. To return as Lin does is to come back to the return address with the stack pointer
as the caller left it, the results in the result registers, the kept registers kept, the same
extern calls, and memory changed as Lin changes it, except for the stack the call may use.

A call either leaves its return address on the stack, as on x86-64, or in a link register, as on
AArch64 and RISC-V. `retBytes` is the stack a call takes for it and `retAt` says where a return
finds it, so the stack pointer at entry is the caller's less `retBytes`. A symbol may be the
entry of a C function, which the machine calls in one step that the target's `cCall` describes.

`SelTarget.Laws` and `SelTarget.Patterns` are what a target proves of its model and its pieces
of selection, and `Backend.select_correct` derives `SelectCorrect` from them.
-/

namespace Millipede.Backend

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-- How an instruction of a selected list moves control when it is run on its own, before it is
assembled: it runs and falls through, it is a label, it jumps to a label, it jumps to a label
when a condition the state gives holds, or it calls, returns or traps, which only the machine
runs. This is data. -/
public inductive Ctl (State : Type) where
  | plain
  | label (l : Nat)
  | jump (l : Nat)
  | branch (holds : State → Option Bool) (l : Nat)
  | stop

/-- What the statement and the proof of selection need of a target: its machine model, its
selector and its assembler. This is data, one value per target. -/
public structure SelTarget where
  /-- the registers -/
  Reg : Type
  [decEq : DecidableEq Reg]
  [repr : Repr Reg]
  /-- the selector's instructions -/
  Instr : Type
  /-- the machine states -/
  State : Type
  /-- what the machine runs against -/
  Env : Type
  /-- the oracle that answers extern calls -/
  oracle : Env → Oracle
  /-- which buffers each system call reads and writes -/
  syscalls : Env → SyscallSpec
  /-- whether every byte of a range may be fetched -/
  executable : Env → Nat → Nat → Bool
  /-- the word width in bits -/
  wordBits : Nat := 64
  /-- what a call of the C function whose entry is at an address does, if one is there -/
  cCall :
    Env → Nat → Option (World → List (BitVec wordBits) → Memory → Option (CallOutcome wordBits))
  /-- whether the C function whose entry is at an address returns its result through a hidden
  pointer -/
  cHiddenAt : Env → Nat → Bool := fun _ _ => false
  /-- one step of the machine, `none` when it is stuck or the process has ended -/
  step : Env → State → Option State
  /-- the address of the next instruction -/
  pc : State → BitVec wordBits
  /-- the state with the address of the next instruction replaced -/
  withPc : State → BitVec wordBits → State
  /-- each register's value, `none` when undefined -/
  regs : State → Reg → Option (BitVec wordBits)
  /-- the memory -/
  mem : State → Memory
  /-- the addresses whose bytes are undefined -/
  undef : State → Nat → Bool
  /-- the events so far -/
  world : State → World
  /-- the exit status, once the process has ended -/
  exitStatus : State → Option Nat
  /-- the state after an instruction that runs and falls through, the next address left as it is -/
  exec : State → Instr → Option State
  /-- how an instruction moves control -/
  ctl : Instr → Ctl State
  /-- the stack pointer -/
  sp : Reg
  /-- the frame pointer -/
  fp : Reg
  /-- the stack a call takes for its return address -/
  retBytes : Nat
  /-- whether a return from the state goes to an address -/
  retAt : State → BitVec wordBits → Prop
  /-- the registers that hold a system call's number and arguments, as the trap reads them -/
  trapReady : State → List (BitVec wordBits) → Prop
  /-- the selector -/
  kit : SelKit Reg Instr
  /-- the alignment in bytes the code of a function needs -/
  codeAlign : Nat
  /-- the assembler -/
  assemble : List Instr → Except String AsmOut
  /-- the bytes of an assembled function with its relocations applied as the linker applies them -/
  patch : Placement → AsmOut → Option (List UInt8)

namespace SelTarget

variable (t : SelTarget)

attribute [instance] SelTarget.decEq SelTarget.repr

/-- The bytes per machine word. -/
@[expose]
public def wordBytes : Nat :=
  t.wordBits / 8

/-! ## Runs of the machine and of instruction lists -/

/-- Run `steps` machine steps, or `none` when a step is stuck. -/
@[expose]
public def stepN (env : t.Env) : Nat → t.State → Option t.State
  | 0, state => some state
  | steps + 1, state => (t.step env state).bind (stepN env steps)

/-- The index of the first label `l` in a list of instructions. -/
@[expose]
public def labelIndex (code : List t.Instr) (l : Nat) : Option Nat :=
  code.findIdx? fun instr =>
    match t.ctl instr with
    | .label l' => l' == l
    | _ => false

/-- Where one step of `stepCode` leaves a run: the index of the next instruction and the state.
This is data. -/
public structure CodeStep where
  /-- the index of the next instruction -/
  pc : Nat
  /-- the state after the step -/
  state : t.State

/-- Run the instruction at index `pc` of `code` on its own: a plain instruction as `exec` gives it,
a label as nothing, and a jump to the index of its label. It is `none` past the code, on a stuck
instruction or a missing label, and at a call, a return or a trap. -/
@[expose]
public def stepCode (code : List t.Instr) (pc : Nat) (state : t.State) : Option t.CodeStep :=
  match code[pc]? with
  | none => none
  | some instr =>
    match t.ctl instr with
    | .plain => (t.exec state instr).map fun next => { pc := pc + 1, state := next }
    | .label _ => some { pc := pc + 1, state }
    | .jump l => (t.labelIndex code l).map fun target => { pc := target, state }
    | .branch holds l =>
      (holds state).bind fun taken =>
        if taken then (t.labelIndex code l).map fun target => { pc := target, state }
        else some { pc := pc + 1, state }
    | .stop => none

/-- The stack pointer holds a value in `[low, high]`. -/
@[expose]
public def SpIn (low high : Nat) (state : t.State) : Prop :=
  ∃ sp : BitVec t.wordBits, t.regs state t.sp = some sp ∧ low ≤ sp.toNat ∧ sp.toNat ≤ high

/-- Runs of `stepCode` over a list of instructions, from an index and a state to another, with the
stack pointer in `[low, high]` before every step. The count `steps` is the number of steps of
`stepCode` the run takes. -/
public inductive CodeStepsIn (code : List t.Instr) (low high : Nat) :
    Nat → Nat → t.State → Nat → t.State → Prop
  /-- no step -/
  | refl (pc : Nat) (state : t.State) : CodeStepsIn code low high 0 pc state pc state
  /-- one step from a state whose stack pointer is in bounds, then more -/
  |
  step (steps pc : Nat) (state : t.State) (next : t.CodeStep) (pc' : Nat) (state' : t.State) :
    t.SpIn low high state →
      t.stepCode code pc state = some next →
      CodeStepsIn code low high steps next.pc next.state pc' state' →
      CodeStepsIn code low high (steps + 1) pc state pc' state'

/-- Straight-line code runs: every instruction is plain, runs, and keeps the stack pointer. -/
public inductive Straight : List t.Instr → t.State → t.State → Prop
  /-- no instruction -/
  | nil (state : t.State) : Straight [] state state
  /-- one instruction, then the rest -/
  |
  cons (instr : t.Instr) (rest : List t.Instr) (state middle final : t.State) :
    t.ctl instr = .plain →
      t.exec state instr = some middle →
      t.regs middle t.sp = t.regs state t.sp →
      Straight rest middle final → Straight (instr :: rest) state final

/-- Code without jumps runs: every instruction is plain and runs, and the stack pointer is in
`[low, high]` before every instruction and at the end. -/
public inductive RunsIn (low high : Nat) : List t.Instr → t.State → t.State → Prop
  /-- no instruction, from a state whose stack pointer is in bounds -/
  | nil (state : t.State) : t.SpIn low high state → RunsIn low high [] state state
  /-- one instruction from a state whose stack pointer is in bounds, then the rest -/
  |
  cons (instr : t.Instr) (rest : List t.Instr) (state middle final : t.State) :
    t.SpIn low high state →
      t.ctl instr = .plain →
      t.exec state instr = some middle →
      RunsIn low high rest middle final → RunsIn low high (instr :: rest) state final

/-- No instruction of the code is a label. -/
@[expose]
public def NoLabels (code : List t.Instr) : Prop :=
  ∀ instr ∈ code, ∀ l, t.ctl instr ≠ .label l

/-! ## Reading the state -/

/-- Whether any of the `count` bytes from `addr` is undefined. -/
@[expose]
public def anyUndef (state : t.State) (addr count : Nat) : Bool :=
  (List.range count).any fun i => t.undef state (addr + i)

/-- The word of `t.wordBytes` bytes at `addr`, or `none` when one is unreadable or undefined. -/
@[expose]
public def load8 (state : t.State) (addr : Nat) : Option (BitVec t.wordBits) :=
  (loadWord t.wordBits (t.mem state) t.wordBytes addr).bind fun value =>
    if t.anyUndef state addr t.wordBytes then none else some value

/-- The word at `offset` bytes from `base`, the address wrapping at `t.wordBits` bits. -/
@[expose]
public def wordAt (state : t.State) (base : BitVec t.wordBits) (offset : Nat) :
    Option (BitVec t.wordBits) :=
  t.load8 state (base + BitVec.ofNat t.wordBits offset).toNat

/-- The word at a spot: a register's, or the frame word at its offset from the stack pointer. -/
@[expose]
public def spotValue (state : t.State) : Spot t.Reg → Option (BitVec t.wordBits)
  | .reg r => t.regs state r
  | .slot offset => (t.regs state t.sp).bind fun sp => t.wordAt state sp offset

/-- The word a source denotes, an immediate taken modulo `2^t.wordBits`. -/
@[expose]
public def srcValue (state : t.State) : Src (Spot t.Reg) → Option (BitVec t.wordBits)
  | .loc spot => t.spotValue state spot
  | .imm value => some (BitVec.ofNat t.wordBits value)

/-- The registers a spot names. -/
@[expose]
public def spotRegs : Spot t.Reg → List t.Reg
  | .reg r => [r]
  | .slot _ => []

/-- The address of the frame word a spot names, with the stack pointer at `base`. -/
@[expose]
public def spotWords (base : BitVec t.wordBits) : Spot t.Reg → List Nat
  | .reg _ => []
  | .slot offset => [base.toNat + offset]

/-- What a run of code changes of the registers: those of `regs`, keeping each register that
holds a value defined, and nothing of the events and the exit status. This is proof-only
evidence. -/
public structure RegWrites (regs : List t.Reg) (state next : t.State) : Prop where
  /-- every register outside `regs` is unchanged -/
  regs : ∀ r, r ∉ regs → t.regs next r = t.regs state r
  /-- a register that holds a value still holds one -/
  defRegs : ∀ r, (t.regs state r).isSome → (t.regs next r).isSome
  /-- the events are unchanged -/
  world : t.world next = t.world state
  /-- the exit status is unchanged -/
  exitStatus : t.exitStatus next = t.exitStatus state

/-- What a run of code changes: the registers of `regs` as `RegWrites` says, and the eight-byte
words at the addresses of `words`. A state whose bytes are all defined stays so. This is
proof-only evidence. -/
public structure Writes (regs : List t.Reg) (words : List Nat) (state next : t.State) : Prop extends
    t.RegWrites regs state next where
  /-- every byte outside the words is unchanged -/
  bytes :
    ∀ a, (∀ w ∈ words, a < w ∨ w + t.wordBytes ≤ a) → (t.mem next).bytes a = (t.mem state).bytes a
  /-- the regions are unchanged -/
  regions : (t.mem next).regions = (t.mem state).regions
  /-- a state whose bytes are all defined stays so -/
  defined : (∀ a, t.undef state a = false) → ∀ a, t.undef next a = false

/-! ## The statement -/

/-- A function's patched bytes lie in executable, read-only memory. This is proof-only evidence. -/
public structure CodePlaced (env : t.Env) (mem : Memory) (piece : CodePiece) : Prop where
  /-- the bytes are in memory at the piece's address -/
  bytesAt : mem.readBytes piece.base piece.bytes.length = piece.bytes
  /-- the machine may fetch them -/
  fetchable : t.executable env piece.base piece.bytes.length = true
  /-- no address the machine may write holds them -/
  readOnly : ∀ i, i < piece.bytes.length → mem.writable (piece.base + i) 1 = false
  /-- the bytes end below the end of the address space -/
  noWrap : piece.base + piece.bytes.length < 2 ^ t.wordBits

/-- Every piece of `code` lies in executable, read-only memory at its address. -/
@[expose]
public def CodeIn (env : t.Env) (mem : Memory) (code : List CodePiece) : Prop :=
  ∀ piece ∈ code, t.CodePlaced env mem piece

/-- The frame of a function after register allocation. -/
@[expose]
public def frameOf (fn : Lin.Fn (Loc t.Reg)) : Frame t.Reg :=
  Frame.layout t.kit.frameConv fn

/-- The stack bytes one call of a selected function may use below its caller's stack pointer: its
own frame and the most that any call it makes uses below that. -/
@[expose]
public def stackNeed (placement : Placement) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
  (t.frameOf fn).stackBytes +
    (fn.code.map fun
          | .call sym _ _ _ => placement.symbolStack sym
          | _ => 0).foldr
      max 0

/-- The registers a call keeps: the frame pointer and the callee-saved registers. -/
@[expose]
public def keptRegs : List t.Reg :=
  t.fp :: t.kit.conv.calleeSaved

/-- The argument words of a call of a function whose result goes through a hidden pointer or not,
as `hiddenResult` says, with the first in the argument registers the convention gives such a call
and the rest in the words from `top`, the caller's stack pointer, up. This is proof-only
evidence. -/
public structure ArgsAt (hiddenResult : Bool) (state : t.State) (top : BitVec t.wordBits)
    (args : List (BitVec t.wordBits)) : Prop where
  /-- the first argument words are in the argument registers -/
  regArgs :
    ∀ i (h : i < (t.kit.conv.argRegs hiddenResult).length) (h' : i < args.length),
      t.regs state (t.kit.conv.argRegs hiddenResult)[i] = some args[i]
  /-- the other argument words are on the stack from `top` up, in order -/
  stackArgs :
    ∀ i (h : i < args.length),
      (t.kit.conv.argRegs hiddenResult).length ≤ i →
        t.wordAt state top (t.wordBytes * (i - (t.kit.conv.argRegs hiddenResult).length)) =
          some args[i]

variable {t} in
/-- Argument words in place for one kind of call are in place for another kind that takes them in
the same registers. -/
public theorem ArgsAt.congr {hiddenResult hiddenResult' : Bool}
    (same : t.kit.conv.argRegs hiddenResult = t.kit.conv.argRegs hiddenResult') {state : t.State}
    {top : BitVec t.wordBits} {args : List (BitVec t.wordBits)}
    (at_ : t.ArgsAt hiddenResult state top args) : t.ArgsAt hiddenResult' state top args :=
  { regArgs := by
      rw [← same]
      exact at_.regArgs
    stackArgs := by
      rw [← same]
      exact at_.stackArgs }

/-- A machine state at the entry of the code at `addr` under the C convention for a function
whose result goes through a hidden pointer or not, as `hiddenResult` says, called with `args` to
return to `retAddr`, with the stack pointer at `sp` and `need` bytes of writable stack below the
caller's. This is proof-only evidence. -/
public structure EntryOk (addr : Nat) (hiddenResult : Bool) (args : List (BitVec t.wordBits))
    (retAddr : BitVec t.wordBits) (need : Nat) (state : t.State) (sp : BitVec t.wordBits) :
    Prop where
  /-- the next instruction is the first of the code -/
  pc : t.pc state = BitVec.ofNat t.wordBits addr
  /-- the process is running -/
  running : t.exitStatus state = none
  /-- the stack pointer is as given -/
  spAt : t.regs state t.sp = some sp
  /-- the caller's stack pointer is a multiple of 16, as at every call -/
  aligned : (sp.toNat + t.retBytes) % 16 = 0
  /-- a return goes to the return address -/
  retAt : t.retAt state retAddr
  /-- the argument words are where the convention puts them -/
  args : t.ArgsAt hiddenResult state (sp + BitVec.ofNat t.wordBits t.retBytes) args
  /-- the registers the call keeps hold values -/
  keptDefined : ∀ r, r ∈ t.keptRegs → (t.regs state r).isSome
  /-- the `need` bytes below the caller's stack pointer may be written, without wrapping -/
  stackRoom : need ≤ sp.toNat ∧ (t.mem state).writable (sp.toNat + t.retBytes - need) need = true
  /-- the stack does not reach the end of the address space -/
  noWrap : sp.toNat + t.retBytes < 2 ^ t.wordBits

/-- The machine state a call from `entry` with the stack pointer at `sp` returns in, as
`outcome` says, but for hidden addresses and the `need` bytes below the caller's stack pointer.
This is proof-only evidence. -/
public structure ExitOk (entry : t.State) (sp retAddr : BitVec t.wordBits) (need : Nat)
    (hidden : Nat → Bool) (outcome : CallOutcome t.wordBits) (final : t.State) : Prop where
  /-- the next instruction is at the return address -/
  pc : t.pc final = retAddr
  /-- the process is running -/
  running : t.exitStatus final = none
  /-- the stack pointer is the caller's -/
  spKept : t.regs final t.sp = some (sp + BitVec.ofNat t.wordBits t.retBytes)
  /-- the kept registers are as at entry -/
  kept : ∀ r, r ∈ t.keptRegs → t.regs final r = t.regs entry r
  /-- the result words are in the result registers -/
  results :
    ∀ i (h : i < outcome.results.length) (h' : i < t.kit.conv.results.length),
      t.regs final t.kit.conv.results[i] = some outcome.results[i]
  /-- the events are the outcome's -/
  world : t.world final = outcome.world
  /-- every byte outside the call's stack is the outcome's, or the entry's when hidden -/
  mem :
    ∀ addr,
      inRange (sp.toNat + t.retBytes - need) need addr = false →
        (t.mem final).bytes addr =
          if hidden addr then (t.mem entry).bytes addr else outcome.mem.bytes addr
  /-- the accessible memory is as at entry -/
  regions : (t.mem final).regions = (t.mem entry).regions
  /-- no byte is undefined -/
  defined : ∀ addr, t.undef final addr = false
  /-- every byte the outcome's memory may read the machine may read, and it is not hidden -/
  readable :
    ∀ addr,
      outcome.mem.readable addr 1 = true →
        (t.mem final).readable addr 1 = true ∧ hidden addr = false
  /-- every byte the outcome's memory may write the machine may write -/
  writable : ∀ addr, outcome.mem.writable addr 1 = true → (t.mem final).writable addr 1 = true

/-- Every state of the first `steps` steps of the machine from `entry`, both ends included, has
its stack pointer in `[low, high]`, so the run uses no stack below `low`. -/
@[expose]
public def SpWithin (env : t.Env) (entry : t.State) (steps low high : Nat) : Prop :=
  ∀ k state, k ≤ steps → t.stepN env k entry = some state → t.SpIn low high state

/-- The process has ended by a system call during the call, after the events of the outcome up to
that system call. This is proof-only evidence. -/
public structure ExitedEarly (outcome : CallOutcome t.wordBits) (final : t.State) : Prop where
  /-- the process has ended -/
  ended : (t.exitStatus final).isSome
  /-- the machine's events begin the outcome's -/
  eventsPrefix : t.world final <+: outcome.world
  /-- the last event is a system call that ends the process -/
  lastExits :
    ∃ number,
      ((t.world final).getLast?.map (·.call.name)) = some (.syscall number) ∧
        linuxSyscallExits number = true

/-- The code at `addr` realises `meaning` using `need` bytes of stack: from every entry under the
convention of a function whose result goes through a hidden pointer or not, as `hiddenResult` says,
whose memory Lin views as `linMem`, with the call's stack hidden and no byte undefined,
the machine returns as the meaning's outcome says, or ends the process at an `exit` on the way,
and the stack pointer stays within the `need` bytes below the caller's. The meaning may depend on
the stack pointer at entry and on the machine's memory at entry. -/
@[expose]
public def Realises (env : t.Env) (code : List CodePiece) (addr need : Nat) (hiddenResult : Bool)
    (meaning :
      BitVec t.wordBits →
        Memory → World → List (BitVec t.wordBits) → Memory → CallOutcome t.wordBits → Prop) :
    Prop :=
  ∀ (entry : t.State) (sp retAddr : BitVec t.wordBits) (args : List (BitVec t.wordBits))
    (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome t.wordBits),
    t.CodeIn env (t.mem entry) code →
      t.EntryOk addr hiddenResult args retAddr need entry sp →
      MemView linMem (t.mem entry)
        (fun a => hidden a || inRange (sp.toNat + t.retBytes - need) need a) →
      (∀ addr, t.undef entry addr = false) →
      meaning sp (t.mem entry) (t.world entry) args linMem outcome →
      ∃ (steps : Nat) (final : t.State),
        t.stepN env steps entry = some final ∧
          (t.ExitOk entry sp retAddr need hidden outcome final ∨ t.ExitedEarly outcome final) ∧
          t.SpWithin env entry steps (sp.toNat + t.retBytes - need) (sp.toNat + t.retBytes)

/-- The code at `addr` realises `meaning` as `Realises` says, and when `cost` is a number, in at most
that many machine steps. -/
@[expose]
public def RealisesWithin (env : t.Env) (code : List CodePiece) (addr need : Nat)
    (hiddenResult : Bool) (cost : Option Nat)
    (meaning :
      BitVec t.wordBits →
        Memory → World → List (BitVec t.wordBits) → Memory → CallOutcome t.wordBits → Prop) :
    Prop :=
  ∀ (entry : t.State) (sp retAddr : BitVec t.wordBits) (args : List (BitVec t.wordBits))
    (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome t.wordBits),
    t.CodeIn env (t.mem entry) code →
      t.EntryOk addr hiddenResult args retAddr need entry sp →
      MemView linMem (t.mem entry)
        (fun a => hidden a || inRange (sp.toNat + t.retBytes - need) need a) →
      (∀ addr, t.undef entry addr = false) →
      meaning sp (t.mem entry) (t.world entry) args linMem outcome →
      ∃ (steps : Nat) (final : t.State),
        t.stepN env steps entry = some final ∧
          (t.ExitOk entry sp retAddr need hidden outcome final ∨ t.ExitedEarly outcome final) ∧
          t.SpWithin env entry steps (sp.toNat + t.retBytes - need) (sp.toNat + t.retBytes) ∧
          ∀ bound, cost = some bound → steps ≤ bound

/-- Code that realises a meaning within a cost realises it. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem RealisesWithin.realises {env : t.Env} {code : List CodePiece} {addr need : Nat}
    {hiddenResult : Bool} {cost : Option Nat}
    {meaning :
      BitVec t.wordBits →
        Memory → World → List (BitVec t.wordBits) → Memory → CallOutcome t.wordBits → Prop}
    (within : t.RealisesWithin env code addr need hiddenResult cost meaning) :
    t.Realises env code addr need hiddenResult meaning :=
  fun entry sp retAddr args linMem hidden outcome c e v d h =>
  let ⟨s, f, r, ex, i, _⟩ := within entry sp retAddr args linMem hidden outcome c e v d h;
  ⟨s, f, r, ex, i⟩

/-- Code that realises a meaning realises it within no cost. -/
public theorem Realises.within {env : t.Env} {code : List CodePiece} {addr need : Nat}
    {hiddenResult : Bool}
    {meaning :
      BitVec t.wordBits →
        Memory → World → List (BitVec t.wordBits) → Memory → CallOutcome t.wordBits → Prop}
    (realises : t.Realises env code addr need hiddenResult meaning) :
    t.RealisesWithin env code addr need hiddenResult none meaning :=
  fun entry sp retAddr args linMem hidden outcome c e v d h =>
  let ⟨s, f, r, ex, i⟩ := realises entry sp retAddr args linMem hidden outcome c e v d h;
  ⟨s, f, r, ex, i, fun _ none => by cases none⟩

/-- **Code that realises a meaning within some bytes of stack realises it within more.** A call
allowed more stack hides more of the caller's memory from the meaning, which the smaller
realisation reads as hidden bytes that keep their values, and its stack pointer stays within the
smaller region, which the larger contains. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem RealisesWithin.mono_need {env : t.Env} {code : List CodePiece}
    {addr need need' : Nat} {hiddenResult : Bool} {cost : Option Nat}
    {meaning :
      BitVec t.wordBits →
        Memory → World → List (BitVec t.wordBits) → Memory → CallOutcome t.wordBits → Prop}
    (more : need ≤ need')
    (realises : t.RealisesWithin env code addr need hiddenResult cost meaning) :
    t.RealisesWithin env code addr need' hiddenResult cost meaning := by
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined holds
  let hidden' a := hidden a || inRange (sp.toNat + t.retBytes - need') need' a
  have hneed := entryOk.stackRoom.1
  have inside :
    ∀ a,
      inRange (sp.toNat + t.retBytes - need) need a = true →
        inRange (sp.toNat + t.retBytes - need') need' a = true := by
    intro a w
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at w ⊢
    omega
  have stackWritable : (t.mem entry).writable (sp.toNat + t.retBytes - need) need = true := by
    have room := entryOk.stackRoom.2
    simp only [Memory.writable, List.all_eq_true, List.mem_range] at room ⊢
    intro i lt
    have idxEq :
      sp.toNat + t.retBytes - need + i = sp.toNat + t.retBytes - need' + (i + (need' - need)) := by
      omega
    rw [idxEq]
    exact room _ (by omega)
  have hiddenEq :
    (fun a => hidden' a || inRange (sp.toNat + t.retBytes - need) need a) = hidden' := by
    funext a
    cases e : inRange (sp.toNat + t.retBytes - need) need a
    · exact Bool.or_false _
    · simp only [hidden', inside a e, Bool.or_true]
  obtain ⟨steps, final, hreal⟩ :=
    realises entry sp retAddr args linMem hidden' outcome codeIn
      { entryOk with stackRoom := ⟨Nat.le_trans more hneed, stackWritable⟩ }
      (by
        rw [hiddenEq]
        exact view)
      defined holds
  refine ⟨steps, final, hreal.1, hreal.2.1.imp_left fun exit => ?_, ?_, hreal.2.2.2⟩
  · refine
      { exit with
        mem := fun a out => by
          have notIn : inRange (sp.toNat + t.retBytes - need) need a = false := by
            refine Bool.eq_false_iff.mpr fun h => ?_
            have h' := inside a h
            rw [out] at h'
            exact Bool.false_ne_true h'
          rw [exit.mem a notIn]
          simp only [hidden', out, Bool.or_false]
        readable := fun a r => by
          obtain ⟨rd, nh⟩ := exit.readable a r
          exact ⟨rd, (Bool.or_eq_false_iff.mp nh).1⟩ }
  · intro k s le hr
    obtain ⟨sp', hsp, bounds⟩ := hreal.2.2.1 k s le hr
    exact ⟨sp', hsp, Nat.le_trans (Nat.sub_le_sub_left more _) bounds.1, bounds.2⟩

/-- The address of the data block of a selected function whose stack pointer at entry is `sp`. -/
@[expose]
public def dataAddrAt (frame : Frame t.Reg) (sp : BitVec t.wordBits) : Nat :=
  sp.toNat + t.retBytes - frame.stackBytes + frame.dataOffset

/-- The meaning a Lin function gives a call from `sp` on the machine memory `machMem`: Lin, with
calls clobbering the caller-saved registers, runs the function with its data block where the
selected frame puts it, holding the machine's bytes there. The junk words are any. -/
@[expose]
public def linMeaning (oracle : Oracle) (syscalls : SyscallSpec) (calls : CallEnv t.wordBits)
    (fn : Lin.Fn (Loc t.Reg)) (sp : BitVec t.wordBits) (machMem : Memory) (world : World)
    (args : List (BitVec t.wordBits)) (linMem : Memory) (outcome : CallOutcome t.wordBits) : Prop :=
  let frame : Frame t.Reg := t.frameOf fn
  let dataAddr : Nat := t.dataAddrAt frame sp
  ∃ (junk : Nat → Loc t.Reg → Word t.wordBits) (out : Lin.Returned t.wordBits),
    Lin.Fn.Runs { oracle, syscalls, calls, dataAddr, junk, clobbered := t.kit.conv.callClobbers } fn
        args (withMachineBlock linMem machMem dataAddr frame.dataBytes) world out ∧
      outcome = out.outcome

/-- `linMeaning` for a run of at most `steps` steps of Lin that charges at most `ticks` units of
cost: the function returns within that many instructions of Lin. -/
@[expose]
public def linMeaningWithin (oracle : Oracle) (syscalls : SyscallSpec) (calls : CallEnv t.wordBits)
    (fn : Lin.Fn (Loc t.Reg)) (steps ticks : Nat) (sp : BitVec t.wordBits) (machMem : Memory)
    (world : World) (args : List (BitVec t.wordBits)) (linMem : Memory)
    (outcome : CallOutcome t.wordBits) : Prop :=
  let frame : Frame t.Reg := t.frameOf fn
  let dataAddr : Nat := t.dataAddrAt frame sp
  ∃ (junk : Nat → Loc t.Reg → Word t.wordBits) (out : Lin.Returned t.wordBits),
    Lin.Fn.run { oracle, syscalls, calls, dataAddr, junk, clobbered := t.kit.conv.callClobbers } fn
          args (withMachineBlock linMem machMem dataAddr frame.dataBytes) world steps =
        some (.returned out) ∧
      out.outcome.results.length = fn.results ∧ outcome = out.outcome ∧ out.cost ≤ ticks

/-- The machine meets Lin's call environment at the symbols `syms` a function calls, of which those
in `hidden` it calls at a signature whose result goes through a hidden pointer: each one's code
realises its meaning under the convention of its signature, or it is the entry of a C function whose call means what the
environment gives, and a call of each only appends events, keeps the accessible regions and may
use at least the stack of its return address. This is proof-only evidence. -/
public structure CalleesRealise (env : t.Env) (placement : Placement) (calls : CallEnv t.wordBits)
    (syms hidden : List String) : Prop where
  /-- the code at each called symbol's address that is not a C entry realises its meaning -/
  realise :
    ∀ sym ∈ syms,
      ∀ addr,
        placement.symbolAddr sym = some addr →
          t.cCall env addr = none →
          t.Realises env placement.code addr (placement.symbolStack sym) (hidden.contains sym)
            fun _ _ world args mem outcome => calls sym world args mem = some outcome
  /-- a called symbol at a C entry means what a call of that C function does -/
  realiseC :
    ∀ sym ∈ syms,
      ∀ addr meaning,
        placement.symbolAddr sym = some addr →
          t.cCall env addr = some meaning →
          ∀ world args mem outcome,
            calls sym world args mem = some outcome → meaning world args mem = some outcome
  /-- a call's world extends the world it starts from -/
  appends :
    ∀ sym ∈ syms,
      ∀ world args mem outcome, calls sym world args mem = some outcome → world <+: outcome.world
  /-- a call keeps the accessible regions of the memory it starts from -/
  keepsRegions :
    ∀ sym ∈ syms,
      ∀ world args mem outcome,
        calls sym world args mem = some outcome → outcome.mem.regions = mem.regions
  /-- a called symbol that a call can reach may use at least the stack of its return address -/
  stackRoom :
    ∀ sym ∈ syms,
      ∀ addr world args mem outcome,
        placement.symbolAddr sym = some addr →
          calls sym world args mem = some outcome → t.retBytes ≤ placement.symbolStack sym
  /-- on a target that calls a function returning through a hidden pointer its own way, a called
symbol at a C entry is in `hidden` exactly when the entry returns through a hidden pointer -/
  hiddenAt :
    t.kit.conv.hiddenArgs.isSome →
      ∀ sym ∈ syms,
        ∀ addr,
          placement.symbolAddr sym = some addr →
            (t.cCall env addr).isSome → (hidden.contains sym = true ↔ t.cHiddenAt env addr = true)

/-- The machine meets Lin's call environment at the symbols `syms` a function calls, as
`CalleesRealise` says, and the code of each realises its meaning within the cost the symbol's
declaration bounds a call by, `cost`. This is proof-only evidence. -/
public structure CalleesWithin (env : t.Env) (placement : Placement) (calls : CallEnv t.wordBits)
    (cost : String → Option Nat) (syms hidden : List String) : Prop where
  /-- the code at each called symbol's address that is not a C entry realises its meaning within
  its cost -/
  realise :
    ∀ sym ∈ syms,
      ∀ addr,
        placement.symbolAddr sym = some addr →
          t.cCall env addr = none →
          t.RealisesWithin env placement.code addr (placement.symbolStack sym) (hidden.contains sym)
            (cost sym) fun _ _ world args mem outcome => calls sym world args mem = some outcome
  /-- a called symbol at a C entry means what a call of that C function does -/
  realiseC :
    ∀ sym ∈ syms,
      ∀ addr meaning,
        placement.symbolAddr sym = some addr →
          t.cCall env addr = some meaning →
          ∀ world args mem outcome,
            calls sym world args mem = some outcome → meaning world args mem = some outcome
  /-- a call's world extends the world it starts from -/
  appends :
    ∀ sym ∈ syms,
      ∀ world args mem outcome, calls sym world args mem = some outcome → world <+: outcome.world
  /-- a call keeps the accessible regions of the memory it starts from -/
  keepsRegions :
    ∀ sym ∈ syms,
      ∀ world args mem outcome,
        calls sym world args mem = some outcome → outcome.mem.regions = mem.regions
  /-- a called symbol that a call can reach may use at least the stack of its return address -/
  stackRoom :
    ∀ sym ∈ syms,
      ∀ addr world args mem outcome,
        placement.symbolAddr sym = some addr →
          calls sym world args mem = some outcome → t.retBytes ≤ placement.symbolStack sym
  /-- on a target that calls a function returning through a hidden pointer its own way, a called
symbol at a C entry is in `hidden` exactly when the entry returns through a hidden pointer -/
  hiddenAt :
    t.kit.conv.hiddenArgs.isSome →
      ∀ sym ∈ syms,
        ∀ addr,
          placement.symbolAddr sym = some addr →
            (t.cCall env addr).isSome → (hidden.contains sym = true ↔ t.cHiddenAt env addr = true)

/-- Callees that realise their meanings within costs realise them. -/
public theorem CalleesWithin.toRealise {env : t.Env} {placement : Placement}
    {calls : CallEnv t.wordBits} {cost : String → Option Nat} {syms hidden : List String}
    (within : t.CalleesWithin env placement calls cost syms hidden) :
    t.CalleesRealise env placement calls syms hidden :=
  ⟨fun sym m addr found noC => (within.realise sym m addr found noC).realises, within.realiseC,
    within.appends, within.keepsRegions, within.stackRoom, within.hiddenAt⟩

/-- Callees that realise their meanings realise them within no costs. -/
public theorem CalleesRealise.within {env : t.Env} {placement : Placement}
    {calls : CallEnv t.wordBits} {syms hidden : List String}
    (callees : t.CalleesRealise env placement calls syms hidden) :
    t.CalleesWithin env placement calls (fun _ => none) syms hidden :=
  ⟨fun sym m addr found noC => (callees.realise sym m addr found noC).within, callees.realiseC,
    callees.appends, callees.keepsRegions, callees.stackRoom, callees.hiddenAt⟩

/-- What selection achieves: when the selector accepts a Lin function and the assembler assembles
its instructions, the patched bytes placed at an aligned address in executable memory realise the function's Lin
meaning, with the stack `stackNeed` gives, provided the symbols its calls name realise theirs. -/
@[expose]
public def SelectCorrect : Prop :=
  ∀ (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (asm : AsmOut) (env : t.Env)
    (placement : Placement) (bytes : List UInt8) (calls : CallEnv t.wordBits),
    t.kit.select fn = .ok instrs →
      t.assemble instrs = .ok asm →
      placement.codeBase % t.codeAlign = 0 →
      t.patch placement asm = some bytes →
      ⟨placement.codeBase, bytes⟩ ∈ placement.code →
      t.CalleesRealise env placement calls (callSyms fn.code) fn.hiddenCalls →
      t.Realises env placement.code placement.codeBase (t.stackNeed placement fn) fn.hiddenResult
        (t.linMeaning (t.oracle env) (t.syscalls env) calls fn)

/-- What selection achieves in machine steps: when the selector accepts a Lin function, the
patched bytes run it as `SelectCorrect` says, and whenever Lin runs it in `steps` instructions that
charge `ticks` units of cost, the machine takes at most twice the selected code for the prologue,
plus for each Lin step twice the longest pattern of any Lin instruction of the function, and for
each call as many more as its callee takes. The calls are counted by a potential of the code,
`Lin.CallsBounded`, against costs `callCost` at least those of the callees: at most the potential
at the entry, `perTick` for each unit of cost and `perStep` for each instruction of Lin. -/
@[expose]
public def SelectCorrectWithin : Prop :=
  ∀ (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (asm : AsmOut) (env : t.Env)
    (placement : Placement) (bytes : List UInt8) (calls : CallEnv t.wordBits)
    (cost : String → Option Nat) (linSteps ticks : Nat),
    t.kit.select fn = .ok instrs →
      t.assemble instrs = .ok asm →
      placement.codeBase % t.codeAlign = 0 →
      t.patch placement asm = some bytes →
      ⟨placement.codeBase, bytes⟩ ∈ placement.code →
      t.CalleesWithin env placement calls cost (callSyms fn.code) fn.hiddenCalls →
      ∀ (entry : t.State) (sp retAddr : BitVec t.wordBits) (args : List (BitVec t.wordBits))
        (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome t.wordBits),
        t.CodeIn env (t.mem entry) placement.code →
          t.EntryOk placement.codeBase fn.hiddenResult args retAddr (t.stackNeed placement fn) entry
            sp →
          MemView linMem (t.mem entry)
            (fun a =>
              hidden a ||
                inRange (sp.toNat + t.retBytes - t.stackNeed placement fn)
                  (t.stackNeed placement fn) a) →
          (∀ addr, t.undef entry addr = false) →
          t.linMeaningWithin (t.oracle env) (t.syscalls env) calls fn linSteps ticks sp
            (t.mem entry) (t.world entry) args linMem outcome →
          ∃ (steps : Nat) (final : t.State),
            t.stepN env steps entry = some final ∧
              (t.ExitOk entry sp retAddr (t.stackNeed placement fn) hidden outcome final ∨
                t.ExitedEarly outcome final) ∧
              t.SpWithin env entry steps (sp.toNat + t.retBytes - t.stackNeed placement fn)
                (sp.toNat + t.retBytes) ∧
              ∀ (callCost : String → Nat) (potential : Nat → Nat) (perTick perStep : Nat),
                (∀ sym ∈ callSyms fn.code, ∃ bound, cost sym = some bound ∧ bound ≤ callCost sym) →
                  Lin.CallsBounded fn.code callCost potential perTick perStep →
                  steps ≤
                    2 * instrs.length + linSteps * (2 * t.kit.maxInstrLen fn) + potential 0 +
                      perTick * ticks +
                      perStep * linSteps

/-- Selection correct in few steps is selection correct. -/
public theorem SelectCorrectWithin.selectCorrect (within : t.SelectCorrectWithin) :
    t.SelectCorrect :=
  fun fn instrs asm env placement bytes calls hsel hasm haligned hpatch hpiece hcallees entry sp
    retAddr args linMem hidden outcome hcode hentry hview hdefined hmeaning =>
    let ⟨junk, out, ⟨⟨linSteps, ran⟩, results⟩, same⟩ := hmeaning
    let ⟨steps, final, h⟩ :=
    within fn instrs asm env placement bytes calls _ linSteps out.cost hsel hasm haligned hpatch
      hpiece hcallees.within entry sp retAddr args linMem hidden outcome hcode hentry hview hdefined
      ⟨junk, out, ran, results, same, Nat.le_refl _⟩
    ⟨steps, final, h.1, h.2.1, h.2.2.1⟩

/-! ## What a target proves -/

/-- The address of the instruction of index `pc` of an assembled function in placed code. -/
@[expose]
public def codeAddr (placement : Placement) (asm : AsmOut) (pc : Nat) (wordBits : Nat := 64) :
    BitVec wordBits :=
  BitVec.ofNat wordBits (placement.codeBase + asm.offsets.getD pc 0)

/-- An assembled function placed in memory: its instructions assembled to `asm`, patched for the
placement, and a piece of the code in executable memory. This is proof-only evidence. -/
public structure Placed (env : t.Env) (placement : Placement) (instrs : List t.Instr) (asm : AsmOut)
    (mem : Memory) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : t.assemble instrs = .ok asm
  /-- the code is aligned -/
  aligned : placement.codeBase % t.codeAlign = 0
  /-- the patched bytes are a piece of the code -/
  placed :
    ∃ bytes, t.patch placement asm = some bytes ∧ ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- the code is in executable memory -/
  codeIn : t.CodeIn env mem placement.code

/-- A change of memory that keeps the accessible regions and every byte that may not be written,
so code placed in memory stays placed. This is proof-only evidence. -/
public structure MemKept (before after : Memory) : Prop where
  /-- the regions are the same -/
  regions : after.regions = before.regions
  /-- a byte that may not be written keeps its value -/
  bytes : ∀ addr, before.writable addr 1 = false → after.bytes addr = before.bytes addr

/-- The laws of a target's machine model and registers that the proof of selection uses. This
is proof-only evidence. -/
public structure Laws : Prop where
  /-- setting the next address sets `pc` to that address -/
  pc_withPc : ∀ state addr, t.pc (t.withPc state addr) = addr
  /-- setting the next address leaves every register unchanged -/
  regs_withPc : ∀ state addr, t.regs (t.withPc state addr) = t.regs state
  /-- setting the next address leaves memory unchanged -/
  mem_withPc : ∀ state addr, t.mem (t.withPc state addr) = t.mem state
  /-- setting the next address leaves undefined byte marks unchanged -/
  undef_withPc : ∀ state addr, t.undef (t.withPc state addr) = t.undef state
  /-- setting the next address leaves the event log unchanged -/
  world_withPc : ∀ state addr, t.world (t.withPc state addr) = t.world state
  /-- setting the next address leaves the exit status unchanged -/
  exitStatus_withPc : ∀ state addr, t.exitStatus (t.withPc state addr) = t.exitStatus state
  /-- setting the next address twice keeps only the second address -/
  withPc_withPc : ∀ state addr addr', t.withPc (t.withPc state addr) addr' = t.withPc state addr'
  /-- setting the next address to its current value changes nothing -/
  withPc_pc : ∀ state, t.withPc state (t.pc state) = state
  /-- running a plain instruction does not depend on the next address, and keeps it -/
  exec_withPc :
    ∀ state addr instr,
      t.ctl instr = .plain →
        t.exec (t.withPc state addr) instr = (t.exec state instr).map (t.withPc · addr)
  /-- where a return goes does not depend on the next address -/
  retAt_withPc : ∀ state addr retAddr, t.retAt (t.withPc state addr) retAddr ↔ t.retAt state retAddr
  /-- what a trap reads does not depend on the next address -/
  trapReady_withPc :
    ∀ state addr vals, t.trapReady (t.withPc state addr) vals ↔ t.trapReady state vals
  /-- a condition does not depend on the next address -/
  branch_withPc :
    ∀ instr holds l state addr,
      t.ctl instr = .branch holds l → holds (t.withPc state addr) = holds state
  /-- running a plain instruction keeps the exit status -/
  exec_exitStatus :
    ∀ state instr next, t.exec state instr = some next → t.exitStatus next = t.exitStatus state
  /-- running a plain instruction keeps the regions and every read-only byte -/
  exec_kept :
    ∀ state instr next, t.exec state instr = some next → MemKept (t.mem state) (t.mem next)
  /-- a step of the machine keeps the regions and every byte that may not be written -/
  step_kept : ∀ env state next, t.step env state = some next → MemKept (t.mem state) (t.mem next)
  /-- the assembled bytes run as the instructions: from the address of an instruction, the
  machine takes the step `stepCode` takes, in at most two steps that keep the stack pointer -/
  assembledRuns :
    ∀ env placement instrs asm state pc (next : t.CodeStep),
      t.Placed env placement instrs asm (t.mem state) →
        t.exitStatus state = none →
        t.pc state = codeAddr placement asm pc t.wordBits →
        t.stepCode instrs pc state = some next →
        ∃ steps,
          steps ≤ 2 ∧
            t.stepN env steps state =
              some (t.withPc next.state (codeAddr placement asm next.pc t.wordBits)) ∧
            ∀ k inner,
              k < steps → t.stepN env k state = some inner → t.regs inner t.sp = t.regs state t.sp
  /-- an assembled function's first instruction is at its first byte -/
  offset_zero : ∀ instrs asm, t.assemble instrs = .ok asm → asm.offsets.getD 0 0 = 0
  /-- a symbol that a call of an assembled function names has an address in every placement that
  patches the function -/
  call_symbol :
    ∀ placement instrs asm bytes (i : Nat) sym,
      t.assemble instrs = .ok asm →
        t.patch placement asm = some bytes →
        instrs[i]? = some (t.kit.call sym) → ∃ addr, placement.symbolAddr sym = some addr
  /-- distinct registers receive distinct liveness numbers -/
  regNum_inj : ∀ r r', t.kit.regNum r = t.kit.regNum r' → r = r'
  /-- every register's liveness number is below `regCount` -/
  regNum_lt : ∀ r, t.kit.regNum r < t.kit.regCount
  /-- the stack pointer is reserved -/
  sp_reserved : t.sp ∈ t.kit.conv.reserved
  /-- the frame pointer is reserved -/
  fp_reserved : t.fp ∈ t.kit.conv.reserved
  /-- the frame pointer is not the stack pointer -/
  fp_ne_sp : t.fp ≠ t.sp
  /-- no allocatable register is reserved or scratch -/
  allocatable_ok : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.reserved ∧ r ∉ t.kit.conv.scratch
  /-- a register is caller-saved or callee-saved, never both, unless it is reserved or scratch -/
  saved_ok :
    ∀ r,
      r ∉ t.kit.conv.reserved →
        r ∉ t.kit.conv.scratch →
        (r ∈ t.kit.conv.callerSaved ∨ r ∈ t.kit.conv.calleeSaved) ∧
          ¬(r ∈ t.kit.conv.callerSaved ∧ r ∈ t.kit.conv.calleeSaved)
  /-- every argument register is allocatable and caller-saved -/
  argRegs_ok :
    ∀ hiddenResult,
      ∀ r ∈ t.kit.conv.argRegs hiddenResult, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.conv.callerSaved
  /-- every result register is allocatable and caller-saved -/
  results_ok : ∀ r ∈ t.kit.conv.results, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.conv.callerSaved
  /-- every save-order register is allocatable and caller-saved -/
  saveOrder_ok : ∀ r ∈ t.kit.saveOrder, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.conv.callerSaved
  /-- the save-order registers are distinct -/
  saveOrder_nodup : t.kit.saveOrder.Nodup
  /-- the argument registers are distinct -/
  argRegs_nodup : ∀ hiddenResult, (t.kit.conv.argRegs hiddenResult).Nodup
  /-- the result registers are distinct -/
  results_nodup : t.kit.conv.results.Nodup
  /-- the callee-saved registers may be allocated -/
  calleeSaved_ok : ∀ r ∈ t.kit.conv.calleeSaved, r ∈ t.kit.conv.allocatable
  /-- the parallel-move cycle-breaking temporary is a scratch register -/
  temp_scratch : t.kit.temp ∈ t.kit.conv.scratch
  /-- the result computation scratch register is a scratch register -/
  resultScratch_scratch : t.kit.resultScratch ∈ t.kit.conv.scratch
  /-- the memory-move scratch register is a scratch register -/
  moveScratch_scratch : t.kit.moveScratch ∈ t.kit.conv.scratch
  /-- the parallel-move temporary differs from the memory-move scratch register -/
  temp_ne_moveScratch : t.kit.temp ≠ t.kit.moveScratch
  /-- the result of a system call waits in the temporary or in `moveScratch`, which a move to a
  register does not write, while the saved registers come back -/
  resultScratch_kept : t.kit.resultScratch = t.kit.temp ∨ t.kit.resultScratch = t.kit.moveScratch
  /-- the frame convention uses the same callee-saved registers as the calling convention -/
  frameConv_calleeSaved : t.kit.frameConv.calleeSaved = t.kit.conv.calleeSaved
  /-- the frame convention's argument register count matches the calling convention -/
  frameConv_argRegCount : t.kit.frameConv.argRegCount = t.kit.conv.args.length
  /-- a call whose result goes through a hidden pointer has at least as many argument registers as
  any other, so its stack words fit the outgoing words the frame reserves -/
  argRegs_long : ∀ hiddenResult, t.kit.conv.args.length ≤ (t.kit.conv.argRegs hiddenResult).length
  /-- the frame convention reserves one save slot per register in `saveOrder` -/
  frameConv_saves : t.kit.frameConv.syscallSaves = t.kit.saveOrder.length
  /-- every system call instruction requests save slots in the frame convention -/
  frameConv_syscall : ∀ args dst, t.kit.frameConv.needsSaves (.syscall args dst) = true
  /-- the selector's word width matches the target's -/
  wordBits_kit : t.kit.wordBits = t.wordBits
  /-- the word width is 32 or 64 bits -/
  wordBits_eq : t.wordBits = 32 ∨ t.wordBits = 64
  /-- the frame's word size matches the target's -/
  frameConv_wordBytes : t.kit.frameConv.wordBytes = t.wordBytes
  /-- a label instruction has label control flow -/
  ctl_label : ∀ l, t.ctl (t.kit.label l) = .label l
  /-- a jump instruction has jump control flow -/
  ctl_jmp : ∀ l, t.ctl (t.kit.jmp l) = .jump l
  /-- a call instruction stops `stepCode` -/
  ctl_call : ∀ sym, t.ctl (t.kit.call sym) = .stop
  /-- a trap instruction stops `stepCode` -/
  ctl_trap : t.ctl t.kit.trap = .stop
  /-- a return instruction stops `stepCode` -/
  ctl_ret : t.ctl t.kit.ret = .stop

/-- A state in the body of a selected function: the stack pointer at `base`, a multiple of 16, the
`size` bytes from it writable and below the end of the address space, and no byte undefined. This
is proof-only evidence. -/
public structure InBody (base : BitVec t.wordBits) (size : Nat) (state : t.State) : Prop where
  /-- the stack pointer is at `base` -/
  sp : t.regs state t.sp = some base
  /-- it is a multiple of 16 -/
  aligned : base.toNat % 16 = 0
  /-- the bytes from it may be written -/
  writable : (t.mem state).writable base.toNat size = true
  /-- they end below the end of the address space -/
  noWrap : base.toNat + size < 2 ^ t.wordBits
  /-- no byte is undefined -/
  defined : ∀ a, t.undef state a = false

/-- A spot a move may write in a frame of `size` bytes: an allocatable register, the temporary that
breaks a cycle of moves, or a word of the frame. -/
@[expose]
public def DstOk (size : Nat) : Spot t.Reg → Prop
  | .reg r => r ∈ t.kit.conv.allocatable ∨ r = t.kit.temp
  | .slot offset => offset + t.wordBytes ≤ size

/-- A location selection accepts in a function with frame `frame`: an allocatable register or a
spill slot. -/
@[expose]
public def LocOk (frame : Frame t.Reg) : Loc t.Reg → Prop
  | .reg r => r ∈ t.kit.conv.allocatable
  | .stack n => n < frame.spillSlots

/-- An operand whose location selection accepts. -/
@[expose]
public def OperandOk (frame : Frame t.Reg) : Lin.Operand (Loc t.Reg) → Prop
  | .loc l => t.LocOk frame l
  | .imm _ => True

/-- The registers a pattern of the instruction at `pc` that writes `dst` may change: its
destination's, the scratch and reserved registers but the stack pointer, and the registers that
are dead after the instruction and not callee-saved, besides those it gives back. -/
@[expose]
public def RegOk (ctx : SelCtx t.Reg) (pc : Nat) (dst : Spot t.Reg) (state next : t.State)
    (r : t.Reg) : Prop :=
  r ∈ t.spotRegs dst ∨
    r ∈ t.kit.conv.scratch ∨
    (r ∈ t.kit.conv.reserved ∧ r ≠ t.sp) ∨
    (ctx.live.liveAfterAt pc (ctx.regNum r) = false ∧ r ∉ t.kit.conv.calleeSaved) ∨
    t.regs next r = t.regs state r

/-- The frame words a pattern that writes `dst` may change: its destination's and the save slots. -/
@[expose]
public def WordOk (frame : Frame t.Reg) (base : BitVec t.wordBits) (dst : Spot t.Reg) (w : Nat) :
    Prop :=
  w ∈ t.spotWords base dst ∨ ∃ i, i < frame.saveSlots ∧ w = base.toNat + frame.saveOffset i

/-- What a pattern that writes `dst` changes, as `RegOk` and `WordOk` allow it. -/
@[expose]
public def PatDone (ctx : SelCtx t.Reg) (pc : Nat) (base : BitVec t.wordBits) (dst : Spot t.Reg)
    (state next : t.State) : Prop :=
  ∃ regs words,
    t.Writes regs words state next ∧
      t.sp ∉ regs ∧
      (∀ r ∈ regs, t.RegOk ctx pc dst state next r) ∧ (∀ w ∈ words, t.WordOk ctx.frame base dst w)

/-- The registers a pattern of the instruction at `pc` that writes `dst` gives back hold values. -/
@[expose]
public def KeptHeld (ctx : SelCtx t.Reg) (pc : Nat) (dst : Spot t.Reg) (state : t.State) : Prop :=
  ∀ r, ctx.keeps pc dst r = true → (t.regs state r).isSome

/-- A move puts its source's word in its destination, writing nothing but the destination,
`moveScratch` for a destination in memory, and scratch registers other than `temp`, when its
source is no scratch register but `temp` or `moveScratch`: a move may use the others to reach
the destination. -/
@[expose]
public def MoveToRuns : Prop :=
  ∀ base size state dst src value,
    t.InBody base size state →
      t.DstOk size dst →
      (∀ r, src = .loc (.reg r) → r ∈ t.kit.conv.scratch → r = t.kit.temp ∨ r = t.kit.moveScratch) →
      t.srcValue state src = some value →
      ∃ next,
        t.Straight (t.kit.moveTo dst src) state next ∧
          t.spotValue next dst = some value ∧
          ∃ regs,
            t.Writes regs (t.spotWords base dst) state next ∧
              ∀ r ∈ regs,
                r ∈ t.spotRegs dst ∨
                  (r = t.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
                  (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch)

/-- Contract for the head of the prologue, which moves the stack pointer to the body, writes only
the saved area at the top of the frame, and changes no register other than `sp`, `fp`, and scratch
registers. -/
@[expose]
public def EnterRuns : Prop :=
  ∀ (frame : Frame t.Reg) state (top : Nat) (retAddr : BitVec t.wordBits),
    frame.wordBytes = t.wordBytes →
      t.regs state t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) →
      t.retAt state retAddr →
      top < 2 ^ t.wordBits →
      frame.stackBytes ≤ top →
      top % 16 = 0 →
      (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
      (∀ a, t.undef state a = false) →
      (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
      (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
      ∃ next,
        t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) state next ∧
          t.regs next t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes)) ∧
          (t.regs next t.fp).isSome ∧
          (∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs next r = t.regs state r) ∧
          (∀ r, (t.regs state r).isSome → (t.regs next r).isSome) ∧
          (∀ a,
            inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                  a =
                false →
              (t.mem next).bytes a = (t.mem state).bytes a) ∧
          (t.mem next).regions = (t.mem state).regions ∧
          (∀ a, t.undef next a = false) ∧
          t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state

/-- Contract for the epilogue before its return, which restores `fp` and saved registers from the
saved area, moves the stack pointer back to the return position, and writes no memory. -/
@[expose]
public def LeaveRuns : Prop :=
  ∀ (frame : Frame t.Reg) entry headed state (top : Nat) (retAddr : BitVec t.wordBits),
    frame.wordBytes = t.wordBytes →
      t.regs entry t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) →
      top < 2 ^ t.wordBits →
      frame.stackBytes ≤ top →
      top % 16 = 0 →
      (t.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
      (∀ a, t.undef entry a = false) →
      (∀ r ∈ t.keptRegs, (t.regs entry r).isSome) →
      (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
      t.retAt entry retAddr →
      t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed →
      t.regs state t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes)) →
      (∀ a,
        inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) a =
            true →
          (t.mem state).bytes a = (t.mem headed).bytes a) →
      (t.mem state).regions = (t.mem entry).regions →
      (∀ a, t.undef state a = false) →
      ∃ next,
        t.RunsIn (top - frame.stackBytes) top (t.kit.leave frame) state next ∧
          t.regs next t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) ∧
          t.retAt next retAddr ∧
          (∀ r ∈ t.fp :: frame.savedRegs, t.regs next r = t.regs entry r) ∧
          (∀ r,
            r ≠ t.sp →
              r ∉ t.fp :: frame.savedRegs →
              r ∉ t.kit.conv.scratch → r ∉ t.kit.conv.reserved → t.regs next r = t.regs state r) ∧
          t.mem next = t.mem state ∧
          (∀ a, t.undef next a = false) ∧
          t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state

/-- Contract for system call setup establishing predicate `ready` on the post-setup state while
modifying only save-order and scratch registers. -/
@[expose]
public def SetupRunsFor (ready : t.State → List (BitVec t.wordBits) → Prop) : Prop :=
  ∀ (ctx : SelCtx t.Reg) base state (args : List (Lin.Operand (Loc t.Reg))) code vals,
    ctx.frame.wordBytes = t.wordBytes →
      t.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
      t.InBody base ctx.frame.stackBytes state →
      (∀ arg ∈ args, t.OperandOk ctx.frame arg) →
      (args.map ctx.src).mapM (t.srcValue state) = some vals →
      ∃ next,
        t.Straight code state next ∧
          ready next vals ∧
          ∃ regs,
            t.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ t.kit.saveOrder ∨ r ∈ t.kit.conv.scratch

/-- What a target proves of the pieces of its selector, each on the machine model. Each piece runs
on its own from a state in the body of a function, or for the call, the return and the trap, one
step of the machine at an assembled instruction. This is proof-only evidence. -/
public structure Patterns : Prop where
  /-- a move runs, as `MoveToRuns` says -/
  moveTo_runs : t.MoveToRuns
  /-- a move defines no label -/
  moveTo_noLabels : ∀ dst src, t.NoLabels (t.kit.moveTo dst src)
  /-- a binary operation puts its value in its destination, in at most as many steps as its code
  has instructions; its code may jump only to labels of its own, `freshBase + pc` -/
  bin_runs :
    ∀ (ctx : SelCtx t.Reg) pc base state dst op lhs rhs x y,
      t.InBody base ctx.frame.stackBytes state →
        t.LocOk ctx.frame dst →
        t.OperandOk ctx.frame lhs →
        t.OperandOk ctx.frame rhs →
        t.srcValue state (ctx.src lhs) = some x →
        t.srcValue state (ctx.src rhs) = some y →
        t.KeptHeld ctx pc (ctx.spot dst) state →
        (t.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
          ctx.frame.saveSlots = t.kit.saveOrder.length) →
        ctx.frame.wordBytes = t.wordBytes →
        ∃ steps next,
          steps ≤ (t.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length ∧
            t.CodeStepsIn (t.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
              base.toNat base.toNat steps 0 state
              (t.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
            t.regs next t.sp = some base ∧
            t.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
            t.PatDone ctx pc base (ctx.spot dst) state next
  /-- a binary operation pattern defines only its own fresh label `freshBase + pc` -/
  bin_labels :
    ∀ (ctx : SelCtx t.Reg) pc dst op lhs rhs,
      ∀ instr ∈ t.kit.bin ctx pc dst op lhs rhs,
        ∀ l, t.ctl instr = .label l → l = ctx.freshBase + pc
  /-- the address of a frame word goes to the destination -/
  frameAddr_runs :
    ∀ (ctx : SelCtx t.Reg) pc base state dst total code,
      t.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        t.LocOk ctx.frame dst →
        ∃ next,
          t.Straight code state next ∧
            t.spotValue next (ctx.spot dst) = some (BitVec.ofNat t.wordBits (base.toNat + total)) ∧
            t.PatDone ctx pc base (ctx.spot dst) state next
  /-- a load puts the word it reads in the destination -/
  load_runs :
    ∀ (ctx : SelCtx t.Reg) pc base state dst width addr offset code a value,
      t.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        t.LocOk ctx.frame dst →
        t.OperandOk ctx.frame addr →
        t.srcValue state (ctx.src addr) = some a →
        loadWord t.wordBits (t.mem state) width.bytes (effectiveAddr a offset) = some value →
        ∃ next,
          t.Straight code state next ∧
            t.spotValue next (ctx.spot dst) = some value ∧
            t.PatDone ctx pc base (ctx.spot dst) state next
  /-- a store writes the memory as Lin's store does, and changes only scratch registers -/
  store_runs :
    ∀ (ctx : SelCtx t.Reg) base state width addr offset src code a value mem,
      t.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        t.OperandOk ctx.frame addr →
        t.OperandOk ctx.frame src →
        t.srcValue state (ctx.src addr) = some a →
        t.srcValue state (ctx.src src) = some value →
        storeWord (t.mem state) width.bytes (effectiveAddr a offset) value = some mem →
        ∃ next,
          t.Straight code state next ∧
            t.mem next = mem ∧
            (∀ a, t.undef next a = false) ∧
            ∃ regs, t.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- an indexed load puts the word it reads in the destination -/
  loadIdx_runs :
    ∀ (ctx : SelCtx t.Reg) pc base state dst width b i scale offset code x y value,
      t.kit.loadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        t.LocOk ctx.frame dst →
        t.OperandOk ctx.frame b →
        t.OperandOk ctx.frame i →
        t.srcValue state (ctx.src b) = some x →
        t.srcValue state (ctx.src i) = some y →
        loadWord t.wordBits (t.mem state) width.bytes (Lin.indexedAddr x y scale offset) =
          some value →
        ∃ next,
          t.Straight code state next ∧
            t.spotValue next (ctx.spot dst) = some value ∧
            t.PatDone ctx pc base (ctx.spot dst) state next
  /-- an indexed store writes the memory as Lin's does, and changes only scratch registers -/
  storeIdx_runs :
    ∀ (ctx : SelCtx t.Reg) base state width b i scale offset src code x y value mem,
      t.kit.storeIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        t.OperandOk ctx.frame b →
        t.OperandOk ctx.frame i →
        t.OperandOk ctx.frame src →
        t.srcValue state (ctx.src b) = some x →
        t.srcValue state (ctx.src i) = some y →
        t.srcValue state (ctx.src src) = some value →
        storeWord (t.mem state) width.bytes (Lin.indexedAddr x y scale offset) value = some mem →
        ∃ next,
          t.Straight code state next ∧
            t.mem next = mem ∧
            (∀ a, t.undef next a = false) ∧
            ∃ regs, t.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- the indexed accesses define no label -/
  idx_noLabels :
    ∀ (ctx : SelCtx t.Reg),
      (∀ dst width b i scale offset code,
          t.kit.loadIdx ctx dst width b i scale offset = .ok code → t.NoLabels code) ∧
        (∀ width b i scale offset src code,
          t.kit.storeIdx ctx width b i scale offset src = .ok code → t.NoLabels code)
  /-- a conditional jump on a register or frame word ends in a branch taken when it is nonzero -/
  jnz_runs :
    ∀ (ctx : SelCtx t.Reg) base state loc l value,
      t.InBody base ctx.frame.stackBytes state →
        t.LocOk ctx.frame loc →
        t.spotValue state (ctx.spot loc) = some value →
        ∃ pre branch holds next,
          t.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
            t.ctl branch = .branch holds l ∧
            t.Straight pre state next ∧
            holds next = some (value != 0) ∧
            ∃ regs, t.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- a comparison and jump ends in a branch taken when the comparison holds -/
  jcmp_runs :
    ∀ (ctx : SelCtx t.Reg) base state cmp lhs rhs l x y,
      t.InBody base ctx.frame.stackBytes state →
        t.OperandOk ctx.frame lhs →
        t.OperandOk ctx.frame rhs →
        t.srcValue state (ctx.src lhs) = some x →
        t.srcValue state (ctx.src rhs) = some y →
        ∃ pre branch holds next,
          t.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
            t.ctl branch = .branch holds l ∧
            t.Straight pre state next ∧
            holds next = some (cmp.eval x y) ∧
            ∃ regs, t.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch
  /-- the pieces other than binary operations and labels define no label -/
  pieces_noLabels :
    ∀ (ctx : SelCtx t.Reg),
      (∀ dst total code, t.kit.frameAddr ctx dst total = .ok code → t.NoLabels code) ∧
        (∀ dst width addr offset code,
          t.kit.load ctx dst width addr offset = .ok code → t.NoLabels code) ∧
        (∀ width addr offset src code,
          t.kit.store ctx width addr offset src = .ok code → t.NoLabels code) ∧
        (∀ src l, t.NoLabels (t.kit.jnz src l)) ∧
        (∀ cmp lhs rhs l, t.NoLabels (t.kit.jcmp cmp lhs rhs l)) ∧
        (∀ args code, t.kit.syscallSetup ctx args = .ok code → t.NoLabels code) ∧
        t.NoLabels t.kit.trapPost ∧
        (∀ frame, t.NoLabels (t.kit.enter frame)) ∧ (∀ frame, t.NoLabels (t.kit.leave frame))
  /-- the head of the prologue runs as `EnterRuns` specifies -/
  enter_runs : t.EnterRuns
  /-- the epilogue before its return runs as `LeaveRuns` specifies -/
  leave_runs : t.LeaveRuns
  /-- a return goes to the return address and gives the stack its return address back -/
  ret_step :
    ∀ env placement instrs asm state i retAddr (sp : BitVec t.wordBits),
      t.Placed env placement instrs asm (t.mem state) →
        instrs[i]? = some t.kit.ret →
        t.pc state = codeAddr placement asm i t.wordBits →
        t.exitStatus state = none →
        t.retAt state retAddr →
        t.regs state t.sp = some sp →
        ∃ next,
          t.step env state = some next ∧
            t.pc next = retAddr ∧
            t.regs next t.sp = some (sp + BitVec.ofNat t.wordBits t.retBytes) ∧
            (∀ r, r ≠ t.sp → t.regs next r = t.regs state r) ∧
            t.mem next = t.mem state ∧
            t.undef next = t.undef state ∧ t.world next = t.world state ∧ t.exitStatus next = none
  /-- a call of a symbol whose address is not a C entry enters it under the convention, its
  return address taking the `retBytes` below the stack pointer -/
  call_step :
    ∀ env placement instrs asm state i sym target (sp : BitVec t.wordBits),
      t.Placed env placement instrs asm (t.mem state) →
        instrs[i]? = some (t.kit.call sym) →
        t.pc state = codeAddr placement asm i t.wordBits →
        t.exitStatus state = none →
        placement.symbolAddr sym = some target →
        t.cCall env target = none →
        t.regs state t.sp = some sp →
        sp.toNat % 16 = 0 →
        t.retBytes ≤ sp.toNat →
        (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
        (∀ a, t.undef state a = false) →
        ∃ next,
          t.step env state = some next ∧
            t.pc next = BitVec.ofNat t.wordBits target ∧
            t.regs next t.sp = some (sp - BitVec.ofNat t.wordBits t.retBytes) ∧
            t.retAt next (codeAddr placement asm (i + 1) t.wordBits) ∧
            (∀ hiddenResult r,
              r ∈ t.kit.conv.argRegs hiddenResult ∨ r ∈ t.keptRegs →
                t.regs next r = t.regs state r) ∧
            (∀ a,
              inRange (sp.toNat - t.retBytes) t.retBytes a = false →
                (t.mem next).bytes a = (t.mem state).bytes a) ∧
            (t.mem next).regions = (t.mem state).regions ∧
            (∀ a, t.undef next a = false) ∧ t.world next = t.world state ∧ t.exitStatus next = none
  /-- a call of a C entry makes the call in one step, returning as its meaning says, unless the
  target calls it its own way because it returns through a hidden pointer -/
  ccall_step :
    ∀ env placement instrs asm state i sym target (sp : BitVec t.wordBits) meaning args linMem
      hidden outcome,
      t.Placed env placement instrs asm (t.mem state) →
        instrs[i]? = some (t.kit.call sym) →
        t.pc state = codeAddr placement asm i t.wordBits →
        t.exitStatus state = none →
        placement.symbolAddr sym = some target →
        t.cCall env target = some meaning →
        (t.kit.conv.hiddenArgs.isSome → t.cHiddenAt env target = false) →
        t.regs state t.sp = some sp →
        sp.toNat % 16 = 0 →
        t.retBytes ≤ sp.toNat →
        (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
        (∀ a, t.undef state a = false) →
        (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
        t.ArgsAt false state sp args →
        MemView linMem (t.mem state)
          (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a) →
        meaning (t.world state) args linMem = some outcome →
        ∃ next,
          t.step env state = some next ∧
            t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes)
              (codeAddr placement asm (i + 1) t.wordBits) t.retBytes hidden outcome next
  /-- a call of a C entry that returns through a hidden pointer, on a target that calls it its own
  way, makes the call in one step from the argument words where the convention of such a call puts
  them, and returns as its meaning says but for the result words, which it does not give back -/
  hccall_step :
    ∀ env placement instrs asm state i sym target (sp : BitVec t.wordBits) meaning args linMem
      hidden outcome,
      t.kit.conv.hiddenArgs.isSome →
        t.Placed env placement instrs asm (t.mem state) →
        instrs[i]? = some (t.kit.call sym) →
        t.pc state = codeAddr placement asm i t.wordBits →
        t.exitStatus state = none →
        placement.symbolAddr sym = some target →
        t.cCall env target = some meaning →
        t.cHiddenAt env target = true →
        t.regs state t.sp = some sp →
        sp.toNat % 16 = 0 →
        t.retBytes ≤ sp.toNat →
        (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
        (∀ a, t.undef state a = false) →
        (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
        t.ArgsAt true state sp args →
        MemView linMem (t.mem state)
          (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a) →
        meaning (t.world state) args linMem = some outcome →
        ∃ next,
          t.step env state = some next ∧
            t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes)
              (codeAddr placement asm (i + 1) t.wordBits) t.retBytes hidden
              { outcome with results := [] } next
  /-- the setup of a system call puts its number and arguments where the trap reads them,
  changing only registers of the save order and scratch registers -/
  setup_runs : t.SetupRunsFor t.trapReady
  /-- the trap makes the system call, keeping the stack pointer: it ends the process at an
  `exit`, and otherwise the trap and the code after it leave the result in `resultScratch`, memory
  and events as the call gives them, and every register outside the save order and the scratch
  registers as it was -/
  trap_step :
    ∀ env placement instrs asm state i vals outcome,
      t.Placed env placement instrs asm (t.mem state) →
        instrs[i]? = some t.kit.trap →
        t.pc state = codeAddr placement asm i t.wordBits →
        t.exitStatus state = none →
        t.trapReady state vals →
        (∀ a, t.undef state a = false) →
        (t.syscalls env).perform (t.oracle env) (t.world state) (t.mem state) vals = some outcome →
        ∃ next,
          t.step env state = some next ∧
            t.regs next t.sp = t.regs state t.sp ∧
            t.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (t.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              t.exitStatus next = none ∧
                t.pc next = codeAddr placement asm (i + 1) t.wordBits ∧
                ∃ final,
                  t.Straight t.kit.trapPost next final ∧
                    t.regs final t.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ t.kit.saveOrder →
                        r ∉ t.kit.conv.scratch → t.regs final r = t.regs state r) ∧
                    (∀ r, (t.regs state r).isSome → (t.regs final r).isSome) ∧
                    t.mem final = outcome.mem ∧
                    (∀ a, t.undef final a = false) ∧
                    t.world final = outcome.world ∧ t.exitStatus final = none)

/-- Combined target laws and pattern soundness for a selection target. This is proof-only
evidence. -/
public structure TargetProof : Prop where
  /-- target machine and convention laws -/
  laws : t.Laws
  /-- soundness of emitted target patterns -/
  patterns : t.Patterns

end SelTarget

end Millipede.Backend

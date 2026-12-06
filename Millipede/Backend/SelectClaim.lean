module

public import Millipede.Compile.LinSem
public import Millipede.Backend.Realise
public import Millipede.Backend.Frame
public import Millipede.Backend.Regs
public import Millipede.Backend.Machine

/-!
# What selection for a register machine is to achieve

`ClaimTarget.SelectCorrect` says what a target's selection is to achieve, in the shape of
`X64.SelectCorrect`, which x86-64 proves: the assembled code of a selected Lin function, placed in
memory and run by the target's machine model from an entry under its convention, returns to its
caller as the Lin function returns, for every placement of the stack, provided the symbols its
calls name are placed at code that realises their meanings. AArch64 and RISC-V state their open
claims as instances of it.

To return as Lin does is to come back to the address the link register held at entry with the
stack pointer as it was, to put the result words in the result registers, keep the callee-saved
registers and the frame pointer, make the same extern calls, and change memory as Lin changes
it, except for the stack below the stack pointer, which the call may use. Lin sees memory through
`MemView`, with the call's stack hidden, and its data block holds the machine's bytes at entry.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- The patched bytes of a function lie in executable memory at its address and cannot be
written. This is proof-only evidence. -/
structure CodePlaced (env : MachEnv) (mem : Memory) (piece : CodePiece) : Prop where
  /-- the bytes are in memory at the piece's address -/
  bytesAt : mem.readBytes piece.base piece.bytes.length = piece.bytes
  /-- the machine may fetch them -/
  fetchable : env.executable piece.base piece.bytes.length = true
  /-- no address the machine may write holds them -/
  readOnly : ∀ i, i < piece.bytes.length → mem.writable (piece.base + i) 1 = false
  /-- the bytes end below the end of the address space -/
  noWrap : piece.base + piece.bytes.length < 2 ^ 64

/-- Every piece of `code` lies in executable, read-only memory at its address. -/
def CodeIn (env : MachEnv) (mem : Memory) (code : List CodePiece) : Prop :=
  ∀ piece ∈ code, CodePlaced env mem piece

/-- What the statement of selection needs of a target whose return address arrives in a link
register: its machine, its convention and its selector. This is data, one value per target. -/
structure ClaimTarget where
  /-- the registers -/
  Reg : Type
  [decEq : DecidableEq Reg]
  /-- the machine states -/
  State : Type
  /-- the selector's instructions -/
  Instr : Type
  /-- one step of the machine, `none` when it is stuck or the process has ended -/
  step : MachEnv → State → Option State
  /-- the address of the next instruction -/
  pc : State → BitVec 64
  /-- the exit status, once the process has ended -/
  exitStatus : State → Option Nat
  /-- each register's value, `none` when undefined -/
  regs : State → Reg → Option (BitVec 64)
  /-- the memory -/
  mem : State → Memory
  /-- the events so far -/
  world : State → World
  /-- the word at an offset from the stack pointer -/
  stackWord : State → Nat → Option (BitVec 64)
  /-- the stack pointer, the register that holds the return address and the frame pointer -/
  sp : Reg
  link : Reg
  fp : Reg
  /-- the convention, as register allocation sees it -/
  regConv : RegConv Reg
  /-- the frame of a function after register allocation -/
  frameOf : Lin.Fn (Loc Reg) → Frame Reg
  /-- the selector and the assembler -/
  select : Lin.Fn (Loc Reg) → Except String (List Instr)
  assemble : List Instr → Except String AsmOut

namespace ClaimTarget

variable (t : ClaimTarget)

attribute [instance] ClaimTarget.decEq

/-- Run `steps` machine steps, or `none` when a step is stuck. -/
def stepN (env : MachEnv) : Nat → t.State → Option t.State
  | 0, state => some state
  | steps + 1, state => (t.step env state).bind (stepN env steps)

/-- The stack bytes one call of a selected function may use below its caller's stack pointer: its
own frame and the most that any call it makes uses below that. -/
def stackNeed (placement : Placement) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
  (t.frameOf fn).stackBytes +
    (fn.code.map fun | .call sym _ _ => placement.symbolStack sym | _ => 0).foldr max 0

/-- The registers a call keeps: the callee-saved registers and the frame pointer. -/
def keptRegs : List t.Reg := t.fp :: t.regConv.calleeSaved

/-- A machine state at the entry of the code at `addr`, called with `args` and returning to
`retAddr`, with `need` bytes of writable stack below the stack pointer `sp`. This is proof-only
evidence. -/
structure EntryOk (addr : Nat) (args : List (BitVec 64)) (retAddr : BitVec 64) (need : Nat)
    (state : t.State) (sp : BitVec 64) : Prop where
  /-- the next instruction is the first of the code -/
  pc : t.pc state = BitVec.ofNat 64 addr
  /-- the process is running -/
  running : t.exitStatus state = none
  /-- the stack pointer is as given -/
  spAt : t.regs state t.sp = some sp
  /-- the stack pointer is a multiple of 16, as at every call -/
  aligned : sp.toNat % 16 = 0
  /-- the return address is in the link register -/
  retAt : t.regs state t.link = some retAddr
  /-- the first argument words are in the argument registers -/
  regArgs : ∀ i (h : i < t.regConv.args.length) (h' : i < args.length),
    t.regs state t.regConv.args[i] = some args[i]
  /-- the other argument words are on the stack from the stack pointer up, in order -/
  stackArgs : ∀ i (h : i < args.length), t.regConv.args.length ≤ i →
    t.stackWord state (8 * (i - t.regConv.args.length)) = some args[i]
  /-- the registers the call keeps hold values -/
  keptDefined : ∀ r, r ∈ t.keptRegs → (t.regs state r).isSome
  /-- the `need` bytes below the stack pointer may be written, without wrapping below zero -/
  stackRoom : need ≤ sp.toNat ∧ (t.mem state).writable (sp.toNat - need) need = true

/-- The machine state a call returns in, from the entry state `entry` with the stack pointer at
`sp`: at the return address with the stack pointer and the kept registers as at entry, the result
words in the result registers, the world of the outcome, and memory changed as Lin changed it
into `outcome.mem`, except for hidden addresses, which keep their bytes, and the `need` bytes of
stack below `sp`, which the call may use. This is proof-only evidence. -/
structure ExitOk (entry : t.State) (sp retAddr : BitVec 64) (need : Nat) (hidden : Nat → Bool)
    (outcome : CallOutcome 64) (final : t.State) : Prop where
  /-- the next instruction is at the return address -/
  pc : t.pc final = retAddr
  /-- the process is running -/
  running : t.exitStatus final = none
  /-- the stack pointer is as at entry -/
  spKept : t.regs final t.sp = some sp
  /-- the kept registers are as at entry -/
  kept : ∀ r, r ∈ t.keptRegs → t.regs final r = t.regs entry r
  /-- the result words are in the result registers -/
  results : ∀ i (h : i < outcome.results.length) (h' : i < t.regConv.results.length),
    t.regs final t.regConv.results[i] = some outcome.results[i]
  /-- the events are the outcome's -/
  world : t.world final = outcome.world
  /-- every byte outside the call's stack is the outcome's, or the entry's when hidden -/
  mem : ∀ addr, inRange (sp.toNat - need) need addr = false →
    (t.mem final).bytes addr =
      if hidden addr then (t.mem entry).bytes addr else outcome.mem.bytes addr
  /-- the accessible memory is as at entry -/
  regions : (t.mem final).regions = (t.mem entry).regions

/-- Every state of the first `steps` steps of the machine from `entry`, both ends included, has
its stack pointer in `[low, high]`, so the run uses no stack below `low`. -/
def SpWithin (env : MachEnv) (entry : t.State) (steps low high : Nat) : Prop :=
  ∀ k state, k ≤ steps → t.stepN env k entry = some state →
    ∃ sp : BitVec 64, t.regs state t.sp = some sp ∧ low ≤ sp.toNat ∧ sp.toNat ≤ high

/-- The process has ended by a system call during the call, after the events of the outcome up
to that system call. This is proof-only evidence. -/
structure ExitedEarly (outcome : CallOutcome 64) (final : t.State) : Prop where
  /-- the process has ended -/
  ended : (t.exitStatus final).isSome
  /-- the machine's events begin the outcome's -/
  eventsPrefix : t.world final <+: outcome.world
  /-- the last event is a system call that ends the process -/
  lastExits : ∃ number, ((t.world final).getLast?.map (·.call.name)) = some (.syscall number) ∧
    linuxSyscallExits number = true

/-- The code at `addr` realises `meaning` using `need` bytes of stack: from every entry whose
memory Lin views as `linMem`, with the call's stack hidden, the machine returns as the meaning's
outcome says, or ends the process at an `exit` on the way, and the stack pointer stays within the
`need` bytes below its entry value in every state of the run. -/
def Realises (env : MachEnv) (code : List CodePiece) (addr need : Nat)
    (meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop) :
    Prop :=
  ∀ (entry : t.State) (sp retAddr : BitVec 64) (args : List (BitVec 64)) (linMem : Memory)
    (hidden : Nat → Bool) (outcome : CallOutcome 64),
    CodeIn env (t.mem entry) code →
    t.EntryOk addr args retAddr need entry sp →
    MemView linMem (t.mem entry) (fun a => hidden a || inRange (sp.toNat - need) need a) →
    meaning sp (t.mem entry) (t.world entry) args linMem outcome →
    ∃ (steps : Nat) (final : t.State), t.stepN env steps entry = some final ∧
      (t.ExitOk entry sp retAddr need hidden outcome final ∨ t.ExitedEarly outcome final) ∧
      t.SpWithin env entry steps (sp.toNat - need) sp.toNat

/-- The meaning a Lin function gives a call from `sp` on the machine memory `machMem`: Lin, with
calls clobbering the caller-saved registers, runs the function with its data block where the
selected frame puts it, holding the machine's bytes there. -/
def linMeaning (oracle : Oracle) (syscalls : SyscallSpec) (calls : CallEnv 64)
    (fn : Lin.Fn (Loc t.Reg)) (sp : BitVec 64) (machMem : Memory) (world : World)
    (args : List (BitVec 64)) (linMem : Memory) (outcome : CallOutcome 64) : Prop :=
  let frame : Frame t.Reg := t.frameOf fn
  let dataAddr : Nat := sp.toNat - frame.stackBytes + frame.dataOffset
  ∃ (junk : Nat → Loc t.Reg → Word 64) (out : Lin.Returned 64),
    Lin.Fn.Runs { oracle, syscalls, calls, dataAddr, junk, clobbered := t.regConv.callClobbers }
      fn args (withMachineBlock linMem machMem dataAddr frame.dataBytes) world out ∧
    outcome = out.outcome

/-- The machine meets Lin's call environment at the symbols `syms` a function calls: each is
placed at an address whose code realises the meaning the environment gives it, within the stack
the placement allows it, and a call of each only appends events to the world and keeps the
accessible regions. This is proof-only evidence. -/
structure CalleesRealise (env : MachEnv) (placement : Placement) (calls : CallEnv 64)
    (syms : List String) : Prop where
  /-- the code at each called symbol's address realises the symbol's meaning -/
  realise : ∀ sym ∈ syms, ∀ addr, placement.symbolAddr sym = some addr →
    t.Realises env placement.code addr (placement.symbolStack sym)
      fun _ _ world args mem outcome => calls sym world args mem = some outcome
  /-- a call's world extends the world it starts from -/
  appends : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    world <+: outcome.world
  /-- a call keeps the accessible regions of the memory it starts from -/
  keepsRegions : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    outcome.mem.regions = mem.regions

/-- What the target's selection is to achieve: when `select` accepts a Lin function and the
assembler assembles its instructions, the bytes patched for a placement and placed in executable
memory realise the function's Lin meaning, with the stack `stackNeed` gives, provided the symbols
its `call` instructions name realise theirs. -/
def SelectCorrect : Prop :=
  ∀ (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) (asm : AsmOut) (env : MachEnv)
    (placement : Placement) (bytes : List UInt8) (calls : CallEnv 64),
    t.select fn = .ok instrs → t.assemble instrs = .ok asm →
    patchedBytes placement asm = some bytes →
    ⟨placement.codeBase, bytes⟩ ∈ placement.code →
    t.CalleesRealise env placement calls (callSyms fn.code) →
    t.Realises env placement.code placement.codeBase (t.stackNeed placement fn)
      (t.linMeaning env.oracle env.syscalls calls fn)

end ClaimTarget

end Millipede.Backend

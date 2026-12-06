module

public import Millipede.Target.A64.Toolchain
public import Millipede.Compile.LinSem
public import Millipede.Backend.Realise

/-!
# What AArch64 selection achieves

`SelectCorrect.Statement` says what selection for AArch64 is to achieve, in the shape of
`X64.SelectCorrect`, which x86-64 proves: the assembled code of a selected Lin function, placed in
memory and run by the AArch64 machine model from an entry under AAPCS64, returns to its caller
as the Lin function returns, for every placement of the stack, provided the symbols its `bl`
instructions name are placed at code that realises their meanings. It is an open claim, listed in
`doc/claims/a64.md`, whose evidence is the runs of compiled programs on the model and under qemu.

To return as Lin does is to come back to the address in `x30` at entry with `sp` as it was, to put
the result words in `x0` and `x1`, keep `x19` to `x29`, make the same extern calls, and change
memory as Lin changes it, except for the stack below `sp`, which the call may use. Lin sees
memory through `Backend.MemView`, with the call's stack hidden, and its data block holds the
machine's bytes at entry, as on x86-64.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Lin (Loc)
open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-- Run `steps` machine steps, or `none` when a step is stuck. -/
def stepN (env : MachEnv) : Nat → MachState → Option MachState
  | 0, state => some state
  | steps + 1, state => (step env state).bind (stepN env steps)

/-- The bytes of an assembled function with each call's relocation applied as the linker applies
it, against the symbol's address in the placement, or `none` when a symbol has no address or
the linker would refuse the relocation. -/
def patchedBytes (placement : Placement) (asm : Backend.AsmOut) : Option (List UInt8) :=
  asm.relocs.foldlM (init := asm.bytes) fun bytes reloc => do
    let target ← placement.symbolAddr reloc.symbol
    let request : Linker.FieldRequest :=
      { kind := reloc.kind, target, place := placement.codeBase + reloc.offset,
        addend := reloc.addend }
    let field ← (Linker.relocField request true).toOption
    some (Linker.patch bytes reloc.offset field)

/-- The patched bytes of a function lie in executable memory at its address and cannot be
written. This is proof-only evidence. -/
structure CodePlaced (env : MachEnv) (mem : Memory) (piece : CodePiece) : Prop where
  /-- the bytes are in memory at the piece's address -/
  bytesAt : mem.readBytes piece.base piece.bytes.length = piece.bytes
  /-- the machine may fetch them -/
  fetchable : executable env piece.base piece.bytes.length = true
  /-- no address the machine may write holds them -/
  readOnly : ∀ i, i < piece.bytes.length → mem.writable (piece.base + i) 1 = false
  /-- the bytes end below the end of the address space -/
  noWrap : piece.base + piece.bytes.length < 2 ^ 64

/-- Every piece of `code` lies in executable, read-only memory at its address. -/
def CodeIn (env : MachEnv) (mem : Memory) (code : List CodePiece) : Prop :=
  ∀ piece ∈ code, CodePlaced env mem piece

/-- The stack bytes one call of a selected function may use below its caller's `sp`: its own
frame and the most that any call it makes uses below that. -/
def stackNeed (placement : Placement) (fn : Lin.Fn (Loc Reg)) : Nat :=
  (Frame.ofFn fn).stackBytes +
    (fn.code.map fun | .call sym _ _ => placement.symbolStack sym | _ => 0).foldr max 0

/-- The registers a call keeps: the callee-saved registers and the frame pointer. -/
def keptRegs : List Reg := .x29 :: calleeSaved

/-- A machine state at the entry of the code at `addr` under AAPCS64, called with `args` and
returning to `retAddr`, with `need` bytes of writable stack below `sp`. This is proof-only
evidence. -/
structure EntryOk (addr : Nat) (args : List (BitVec 64)) (retAddr : BitVec 64) (need : Nat)
    (state : MachState) (sp : BitVec 64) : Prop where
  /-- the next instruction is the first of the code -/
  pc : state.pc = BitVec.ofNat 64 addr
  /-- the process is running -/
  running : state.exitStatus = none
  /-- `sp` is as given, a multiple of 16 -/
  spAt : state.regs .sp = some sp
  /-- `sp` is a multiple of 16, as at every call -/
  aligned : sp.toNat % 16 = 0
  /-- the return address is in `x30` -/
  retAt : state.regs .x30 = some retAddr
  /-- the first eight argument words are in the argument registers -/
  regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
    state.regs argRegs[i] = some args[i]
  /-- the other argument words are on the stack from `sp` up, in order -/
  stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
    state.load .w8 .sp (8 * (i - argRegs.length)) = some args[i]
  /-- the registers the call keeps hold values -/
  keptDefined : ∀ r, r ∈ keptRegs → (state.regs r).isSome
  /-- the `need` bytes below `sp` may be written, without wrapping below zero -/
  stackRoom : need ≤ sp.toNat ∧ state.mem.writable (sp.toNat - need) need = true

/-- The machine state a call returns in, from the entry state `entry` with `sp` at `sp`: at the
return address with `sp` as at entry, the kept registers as at entry, the result words in `x0`
and `x1`, the world of the outcome, and memory changed as Lin changed it into `outcome.mem`,
except for hidden addresses, which keep their bytes, and the `need` bytes of stack below `sp`,
which the call may use. This is proof-only evidence. -/
structure ExitOk (entry : MachState) (sp retAddr : BitVec 64) (need : Nat) (hidden : Nat → Bool)
    (outcome : CallOutcome 64) (final : MachState) : Prop where
  /-- the next instruction is at the return address -/
  pc : final.pc = retAddr
  /-- the process is running -/
  running : final.exitStatus = none
  /-- `sp` is as at entry -/
  spKept : final.regs .sp = some sp
  /-- the kept registers are as at entry -/
  kept : ∀ r, r ∈ keptRegs → final.regs r = entry.regs r
  /-- the result words are in `x0` and `x1` -/
  results : ∀ i (h : i < outcome.results.length) (h' : i < resultRegs.length),
    final.regs resultRegs[i] = some outcome.results[i]
  /-- the events are the outcome's -/
  world : final.world = outcome.world
  /-- every byte outside the call's stack is the outcome's, or the entry's when hidden -/
  mem : ∀ addr, inRange (sp.toNat - need) need addr = false →
    final.mem.bytes addr = if hidden addr then entry.mem.bytes addr else outcome.mem.bytes addr
  /-- the accessible memory is as at entry -/
  regions : final.mem.regions = entry.mem.regions

/-- Every state of the first `steps` steps of the machine from `entry`, both ends included, has
`sp` in `[low, high]`, so the run uses no stack below `low`. -/
def SpWithin (env : MachEnv) (entry : MachState) (steps low high : Nat) : Prop :=
  ∀ k state, k ≤ steps → stepN env k entry = some state →
    ∃ sp : BitVec 64, state.regs .sp = some sp ∧ low ≤ sp.toNat ∧ sp.toNat ≤ high

/-- The process has ended by a system call during the call, after the events of the outcome up
to that system call. This is proof-only evidence. -/
structure ExitedEarly (outcome : CallOutcome 64) (final : MachState) : Prop where
  /-- the process has ended -/
  ended : final.exitStatus.isSome
  /-- the machine's events begin the outcome's -/
  eventsPrefix : final.world <+: outcome.world
  /-- the last event is a system call that ends the process -/
  lastExits : ∃ number, (final.world.getLast?.map (·.call.name)) = some (.syscall number) ∧
    linuxSyscallExits number = true

/-- The code at `addr` realises `meaning` using `need` bytes of stack: from every entry under
AAPCS64 whose memory Lin views as `linMem`, with the call's stack hidden, the machine returns as
the meaning's outcome says, or ends the process at an `exit` on the way, and `sp` stays within
the `need` bytes below its entry value in every state of the run. -/
def Realises (env : MachEnv) (code : List CodePiece) (addr need : Nat)
    (meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop) :
    Prop :=
  ∀ (entry : MachState) (sp retAddr : BitVec 64) (args : List (BitVec 64)) (linMem : Memory)
    (hidden : Nat → Bool) (outcome : CallOutcome 64),
    CodeIn env entry.mem code →
    EntryOk addr args retAddr need entry sp →
    MemView linMem entry.mem (fun a => hidden a || inRange (sp.toNat - need) need a) →
    meaning sp entry.mem entry.world args linMem outcome →
    ∃ (steps : Nat) (final : MachState), stepN env steps entry = some final ∧
      (ExitOk entry sp retAddr need hidden outcome final ∨ ExitedEarly outcome final) ∧
      SpWithin env entry steps (sp.toNat - need) sp.toNat

/-- The address of the data block of a selected function whose entry `sp` is `sp`. -/
def dataAddrAt (frame : Frame) (sp : BitVec 64) : Nat :=
  sp.toNat - frame.stackBytes + frame.dataOffset

/-- The meaning a Lin function gives a call from `sp` on the machine memory `machMem`: Lin, with
calls clobbering the caller-saved registers of AAPCS64, runs the function with its data block
where the selected frame puts it, holding the machine's bytes there. -/
def linMeaning (oracle : Oracle) (syscalls : SyscallSpec) (calls : CallEnv 64)
    (fn : Lin.Fn (Loc Reg)) (sp : BitVec 64) (machMem : Memory) (world : World)
    (args : List (BitVec 64)) (linMem : Memory) (outcome : CallOutcome 64) : Prop :=
  let frame : Frame := Frame.ofFn fn
  let dataAddr : Nat := dataAddrAt frame sp
  ∃ (junk : Nat → Loc Reg → Word 64) (out : Lin.Returned 64),
    Lin.Fn.Runs { oracle, syscalls, calls, dataAddr, junk, clobbered := regConv.callClobbers } fn
      args (withMachineBlock linMem machMem dataAddr frame.dataBytes) world out ∧
    outcome = out.outcome

/-- The machine meets Lin's call environment at the symbols `syms` a function calls: each is
placed at an address whose code realises the meaning the environment gives it, within the stack
the placement allows it, and a call of each only appends events to the world and keeps the
accessible regions. This is proof-only evidence. -/
structure CalleesRealise (env : MachEnv) (placement : Placement) (calls : CallEnv 64)
    (syms : List String) : Prop where
  /-- the code at each called symbol's address realises the symbol's meaning -/
  realise : ∀ sym ∈ syms, ∀ addr, placement.symbolAddr sym = some addr →
    Realises env placement.code addr (placement.symbolStack sym)
      fun _ _ world args mem outcome => calls sym world args mem = some outcome
  /-- a call's world extends the world it starts from -/
  appends : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    world <+: outcome.world
  /-- a call keeps the accessible regions of the memory it starts from -/
  keepsRegions : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    outcome.mem.regions = mem.regions

/-- **What AArch64 selection is to achieve**, an open claim: when `select` accepts a Lin function
and the assembler assembles its instructions, the bytes patched for a placement and placed in
executable memory realise the function's Lin meaning, with the stack `stackNeed` gives, provided
the symbols its `call` instructions name realise theirs. -/
def SelectCorrect.Statement : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (asm : Backend.AsmOut) (env : MachEnv)
    (placement : Placement) (bytes : List UInt8) (calls : CallEnv 64),
    select fn = .ok instrs → assemble instrs = .ok asm →
    patchedBytes placement asm = some bytes →
    ⟨placement.codeBase, bytes⟩ ∈ placement.code →
    CalleesRealise env placement calls (callSyms fn.code) →
    Realises env placement.code placement.codeBase (stackNeed placement fn)
      (linMeaning env.oracle env.syscalls calls fn)

end Millipede.A64

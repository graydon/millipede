module

public import Millipede.Target.X64.Emit
public import Millipede.Target.X64.SelRun
public import Millipede.Compile.LinSem

/-!
# The correctness of selection

`SelectCorrect` says what selection achieves, and `select_correct` in `SelCompose.lean` proves
it: the assembled code of a selected Lin function, placed in memory and run by the machine model
from an entry under the C convention, returns to its caller as the Lin function returns, for every
placement of the stack. To return as Lin does is
to put the result words in `rax` and `rdx`, keep `rsp`, `rbp` and the callee-saved registers, make
the same extern calls, and change memory as Lin changes it, except for the stack below the return
address, which the call may use. A function realises a meaning when it does this from every entry
for which the meaning gives an outcome, and `Realises` says so. The statement assumes that each
symbol the function's own `call` instructions name, and no other, is placed at an address whose
code realises the meaning Lin's call environment gives it, or at the entry of a C function whose
call, made by the machine in one step, means what `cCallMeaning` gives.

Lin sees memory through a view, `MemView`: Lin's bytes are the machine's outside a set of hidden
addresses, which hold the private parts of the frames, and every address Lin may access the machine
may access too. The private part of a frame is everything in it except its data block: the
return address, the saved registers, the spill and save slots and the outgoing arguments. Lin's
run adds a fresh writable region for the data block at entry and removes it at return, and its
bytes there are the machine's at entry, which `withMachineBlock` puts in Lin's memory.

The proof rests on `Millipede.X64.assembledRuns`, which proves that the machine running the
assembled bytes runs the instruction list as `stepCode` does, and on the trusted model of the
machine, whose call of a C function and whose system calls are each one step.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-! ## Machine runs -/

/-- Run `steps` machine steps, or `none` when a step is stuck. -/
def stepN (env : MachEnv) : Nat → MachState → Option MachState
  | 0, state => some state
  | steps + 1, state => (step env state).bind (stepN env steps)

/-- The memory operand `[rsp + disp]`. -/
def rspMem (disp : Nat) : Mem := { base := .rsp, disp := disp }

/-! ## Placing code -/

/-- A piece of loaded code: its address and its bytes. This is data. -/
structure CodePiece where
  /-- the address of the first byte -/
  base : Nat
  /-- the bytes -/
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- Where a function's code sits, what its calls reach, and the code of the program as the loader
placed it. This is data the linker and loader fix. -/
structure Placement where
  /-- the address of the function's first byte -/
  codeBase : Nat
  /-- the address of each symbol the function may call -/
  symbolAddr : String → Option Nat
  /-- the stack bytes a call of each symbol may use below the caller's `rsp`, its return address
  included -/
  symbolStack : String → Nat
  /-- the pieces of code loaded in memory: this function's and its callees' -/
  code : List CodePiece := []

/-- The bytes of an assembled function with each call's field patched to reach its symbol: the
symbol's address plus the addend, less the address of the field, as a signed 32-bit number. It
is `none` when a symbol has no address or the field does not fit, as a linker refuses a
relocation that overflows, because the processor sign-extends the field. -/
def patchedBytes (placement : Placement) (asm : AsmOut) : Option (List UInt8) :=
  asm.relocs.foldlM (init := asm.bytes) fun bytes reloc => do
    let target ← placement.symbolAddr reloc.symbol
    let field : Int := target + reloc.addend - (placement.codeBase + reloc.offset)
    if fitsSigned 32 field then
      some (bytes.take reloc.offset ++ Memory.natBytes (field % 2 ^ 32).toNat 4 ++
        bytes.drop (reloc.offset + 4))
    else none

/-- The patched bytes of a function lie in executable memory at its address. -/
structure CodePlaced (env : MachEnv) (mem : Memory) (placement : Placement) (bytes : List UInt8) :
    Prop where
  /-- the bytes are in memory at the function's address -/
  bytesAt : mem.readBytes placement.codeBase bytes.length = bytes
  /-- the machine may fetch them -/
  fetchable : executable env placement.codeBase bytes.length = true
  /-- no address the machine may write holds them -/
  readOnly : ∀ i, i < bytes.length → mem.writable (placement.codeBase + i) 1 = false
  /-- the bytes end below the end of the address space -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64

/-- Every piece of `code` lies in executable, read-only memory at its address. The machine cannot
write a byte that is not writable, so this holds all along a run once it holds at the start. -/
def CodeIn (env : MachEnv) (mem : Memory) (code : List CodePiece) : Prop :=
  ∀ piece ∈ code, CodePlaced env mem
    { codeBase := piece.base, symbolAddr := fun _ => none, symbolStack := fun _ => 0 } piece.bytes

/-- The stack bytes one call of a selected function may use below its caller's `rsp`: its own
frame and the most that any call it makes uses below that. -/
def stackNeed (placement : Placement) (fn : Lin.Fn (Loc Reg)) : Nat :=
  (Frame.ofFn fn).stackBytes +
    (fn.code.map fun | .call sym _ _ => placement.symbolStack sym | _ => 0).foldr max 0

/-! ## Entry, exit and the view of memory -/

/-- A machine state at the entry of the code at `addr` under the C convention, called with
`args` and returning to `retAddr`, with `need` bytes of writable stack below `rsp`. This is
proof-only evidence. -/
structure EntryOk (addr : Nat) (args : List (BitVec 64)) (retAddr : BitVec 64) (need : Nat)
    (state : MachState) (rsp : BitVec 64) : Prop where
  /-- the next instruction is the first of the code -/
  rip : state.rip = BitVec.ofNat 64 addr
  /-- the process is running -/
  running : state.exitStatus = none
  /-- `rsp` points at the return address -/
  rspAt : state.regs .rsp = some rsp
  /-- `rsp` was 16-byte aligned before the `call` pushed the return address -/
  aligned : (rsp.toNat + 8) % 16 = 0
  /-- the return address is on top of the stack -/
  retAt : state.load 8 (rspMem 0) = some retAddr
  /-- the first six argument words are in the argument registers -/
  regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
    state.regs argRegs[i] = some args[i]
  /-- the other argument words are above the return address, in order -/
  stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
    state.load 8 (rspMem (8 * (i - argRegs.length + 1))) = some args[i]
  /-- `rbp` and the callee-saved registers hold values -/
  savedDefined : ∀ r, r ∈ .rbp :: calleeSaved → (state.regs r).isSome
  /-- the `need` bytes below the return address and the return address itself may be written,
  without wrapping below zero -/
  stackRoom : need ≤ rsp.toNat ∧ state.mem.writable (rsp.toNat + 8 - need) need = true
  /-- the stack does not reach the end of the address space -/
  noWrap : rsp.toNat + 8 < 2 ^ 64

/-- Lin's view of the machine's memory: outside the `hidden` addresses Lin's bytes are the
machine's, Lin can access no hidden address, and every address Lin may read or write the machine
may read or write. This is proof-only evidence. -/
structure MemView (linMem machMem : Memory) (hidden : Nat → Bool) : Prop where
  /-- the bytes agree outside the hidden addresses -/
  agree : ∀ addr, hidden addr = false → machMem.bytes addr = linMem.bytes addr
  /-- Lin reads only what the machine reads, and nothing hidden -/
  readable : ∀ addr, linMem.readable addr 1 = true →
    machMem.readable addr 1 = true ∧ hidden addr = false
  /-- Lin writes only what the machine writes -/
  writable : ∀ addr, linMem.writable addr 1 = true → machMem.writable addr 1 = true

/-- Whether an address lies in `[low, low + count)`. -/
def inRange (low count addr : Nat) : Bool := low ≤ addr && addr < low + count

/-- The machine state a call returns in, from the entry state `entry` with `rsp` at `rsp`: back at
the return address with `rsp` popped, `rbp` and the callee-saved registers as at entry, the result
words in `rax` and `rdx`, the world of the outcome, and memory changed as Lin changed `linMem`
into `outcome.mem`, except for hidden addresses, which keep their bytes, and the `need` bytes of
stack below the return address, which the call may use. This is proof-only evidence. -/
structure ExitOk (entry : MachState) (rsp retAddr : BitVec 64) (need : Nat) (hidden : Nat → Bool)
    (outcome : CallOutcome 64) (final : MachState) : Prop where
  /-- the next instruction is at the return address -/
  rip : final.rip = retAddr
  /-- the process is running -/
  running : final.exitStatus = none
  /-- the return address has been popped -/
  rspPopped : final.regs .rsp = some (rsp + 8)
  /-- `rbp` and the callee-saved registers are as at entry -/
  saved : ∀ r, r ∈ .rbp :: calleeSaved → final.regs r = entry.regs r
  /-- the result words are in `rax` and `rdx` -/
  results : ∀ i (h : i < outcome.results.length) (h' : i < resultRegs.length),
    final.regs resultRegs[i] = some outcome.results[i]
  /-- the events are the outcome's -/
  world : final.world = outcome.world
  /-- every byte outside the call's stack is the outcome's, or the entry's when hidden -/
  mem : ∀ addr, inRange (rsp.toNat + 8 - need) need addr = false →
    final.mem.bytes addr = if hidden addr then entry.mem.bytes addr else outcome.mem.bytes addr
  /-- the accessible memory is as at entry -/
  regions : final.mem.regions = entry.mem.regions
  /-- no byte is undefined -/
  defined : ∀ addr, final.undef addr = false
  /-- every byte the outcome's memory may read the machine may read, and it is not hidden -/
  readable : ∀ addr, outcome.mem.readable addr 1 = true →
    final.mem.readable addr 1 = true ∧ hidden addr = false
  /-- every byte the outcome's memory may write the machine may write -/
  writable : ∀ addr, outcome.mem.writable addr 1 = true → final.mem.writable addr 1 = true

/-- Every state of the first `steps` steps of the machine from `entry`, both ends included, has
`rsp` in `[low, high]`, so the run uses no stack below `low`. This is a `Prop`. -/
def RspWithin (env : MachEnv) (entry : MachState) (steps low high : Nat) : Prop :=
  ∀ k state, k ≤ steps → stepN env k entry = some state →
    ∃ rsp : BitVec 64, state.regs .rsp = some rsp ∧ low ≤ rsp.toNat ∧ rsp.toNat ≤ high

/-- The process has ended by a system call during the call, after the events of the outcome up
to that system call: the machine's events are a prefix of the outcome's, and the last of them is
an `exit` or `exit_group`. Lin goes on after such a system call, and the machine does not. This is
proof-only evidence. -/
structure ExitedEarly (outcome : CallOutcome 64) (final : MachState) : Prop where
  /-- the process has ended -/
  ended : final.exitStatus.isSome
  /-- the machine's events begin the outcome's -/
  eventsPrefix : final.world <+: outcome.world
  /-- the last event is a system call that ends the process -/
  lastExits : ∃ number, (final.world.getLast?.map (·.call.name)) = some (.syscall number) ∧
    linuxSyscallExits number = true

/-- The code at `addr` realises `meaning` using `need` bytes of stack: from every entry under the
C convention whose memory Lin views as `linMem`, with the call's stack hidden, and with no byte
undefined, the machine returns as the meaning's outcome says, or ends the process at a system call `exit` on the way,
and `rsp` stays within the `need` bytes below the return address and the return address itself
in every state of the run. The meaning may depend on `rsp` at entry, which places the callee's frame, and on the machine's
memory at entry, whose bytes in the callee's stack are what the callee's data block starts with.
This is a `Prop`. -/
def Realises (env : MachEnv) (code : List CodePiece) (addr need : Nat)
    (meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop) :
    Prop :=
  ∀ (entry : MachState) (rsp retAddr : BitVec 64) (args : List (BitVec 64)) (linMem : Memory)
    (hidden : Nat → Bool) (outcome : CallOutcome 64),
    CodeIn env entry.mem code →
    EntryOk addr args retAddr need entry rsp →
    MemView linMem entry.mem (fun a => hidden a || inRange (rsp.toNat + 8 - need) need a) →
    (∀ addr, entry.undef addr = false) →
    meaning rsp entry.mem entry.world args linMem outcome →
    ∃ (steps : Nat) (final : MachState), stepN env steps entry = some final ∧
      (ExitOk entry rsp retAddr need hidden outcome final ∨ ExitedEarly outcome final) ∧
      RspWithin env entry steps (rsp.toNat + 8 - need) (rsp.toNat + 8)

/-! ## Lin's meaning -/

/-- The address of the data block of a selected function whose entry `rsp` is `rsp`. -/
def dataAddrAt (frame : Frame) (rsp : BitVec 64) : Nat :=
  rsp.toNat + 8 - frame.stackBytes + frame.dataOffset

/-- The caller's memory with the bytes of the data block taken from the machine's memory at
entry. Those bytes lie in the stack below the caller's `rsp`, which the caller's memory does not
constrain, and Lin's entry adds the block's region over them, so a read of the block before a
write gives the word the machine reads. -/
def withMachineBlock (linMem machMem : Memory) (addr bytes : Nat) : Memory :=
  { linMem with bytes := fun a => if addr ≤ a ∧ a < addr + bytes then machMem.bytes a
                                  else linMem.bytes a }

/-- The meaning a Lin function gives a call from `rsp` on the machine memory `machMem`: Lin, with
calls clobbering the caller-saved registers, runs the function with its data block where the
selected frame puts it, holding the machine's bytes there. Lin's entry adds the block's region
and its return removes it. The junk words are any. -/
def linMeaning (oracle : Oracle) (syscalls : SyscallSpec) (calls : CallEnv 64)
    (fn : Lin.Fn (Loc Reg)) (rsp : BitVec 64) (machMem : Memory) (world : World)
    (args : List (BitVec 64)) (linMem : Memory) (outcome : CallOutcome 64) : Prop :=
  let frame : Frame := Frame.ofFn fn
  let dataAddr : Nat := dataAddrAt frame rsp
  ∃ (junk : Nat → Loc Reg → Word 64) (out : Lin.Returned 64),
    Lin.Fn.Runs { oracle, syscalls, calls, dataAddr, junk,
                  clobbered := Backend.x64Regs.callClobbers } fn args
      (withMachineBlock linMem machMem dataAddr frame.dataBytes) world out ∧
    outcome = out.outcome

/-- The symbols the `call` instructions of Lin code name, in order. -/
def callSyms {L : Type} (code : List (Lin.Instr L)) : List String :=
  code.filterMap fun | .call sym _ _ => some sym | _ => none

/-- The symbol of a `call` instruction of the code is among the code's `callSyms`. -/
theorem mem_callSyms {L : Type} {code : List (Lin.Instr L)} {pc : Nat} {sym : String}
    {args : List (Lin.Operand L)} {dsts : List L} (found : code[pc]? = some (.call sym args dsts)) :
    sym ∈ callSyms code :=
  List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? found, rfl⟩

/-! ## Calls of C -/

/-- The C entry the machine finds at the target of a call of `addr`, if any. A call of such an
address is one step of the machine, `callC`, rather than a run of code. -/
def cEntryAt (env : MachEnv) (addr : Nat) : Option CEntry :=
  env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat)

/-- The memory after the answer's bytes `out` are written over the buffers `bufs` in order, each
taking at most its length, as `MachState.writeBuffers` writes the machine's memory. -/
def _root_.Millipede.Memory.writeBuffers (mem : Memory) (args : List Nat) : List Buffer → List UInt8 → Memory
  | [], _ => mem
  | buf :: bufs, out =>
    (mem.writeBytes (buf.addr args) (out.take buf.len)).writeBuffers args bufs (out.drop buf.len)

/-- The result words a call of the C function `entry` leaves in `rax` and `rdx`, as `callC`
sets them from the oracle's result: the hidden pointer, or the result's low word and, for a
result of two words, its high word. -/
def cResults (entry : CEntry) (argWords : List Nat) (result : Nat) : List (BitVec 64) :=
  if entry.hiddenResult then [BitVec.ofNat 64 (argWords.headD 0)].take entry.resultWords
  else if entry.resultWords = 2 then [BitVec.ofNat 64 result, BitVec.ofNat 64 (result / 2 ^ 64)]
  else [BitVec.ofNat 64 result].take entry.resultWords

/-- What a call of the C function `entry` with the argument words `args` does to the memory
`mem` and the world, as the machine's `callC` does it, read on Lin's memory: the call reads its
input buffers, the oracle answers one extern call, the answer's bytes fill the buffers the call
writes, and the result words are what `callC` leaves in `rax` and `rdx`. A result word holds the
oracle's whole result; Core compares it with a narrower result on its value bytes only. The call
is stuck when the number of words is not the entry's or a buffer is not accessible. -/
def cCallMeaning (oracle : Oracle) (entry : CEntry) (world : World) (args : List (BitVec 64))
    (mem : Memory) : Option (CallOutcome 64) :=
  let argWords : List Nat := args.map (·.toNat)
  let buffers : SyscallBuffers := entry.buffers argWords
  if args.length = entry.arity ∧ buffers.accessible argWords mem = true then
    let bytesIn : List UInt8 :=
      buffers.inputs.flatMap fun buf => mem.readBytes (buf.addr argWords) buf.len
    let outcome : ExternOutcome := World.callExtern oracle world
      { name := .cfn entry.symbol, args := keepWords buffers.addrArgs 0
          (maskWords entry.argBytes argWords), bytesIn }
    some { results := cResults entry argWords outcome.answer.result,
           mem := mem.writeBuffers argWords buffers.writes outcome.answer.bytesOut,
           world := outcome.world }
  else none

/-! ## The statement -/

/-- The machine meets Lin's call environment at the symbols `syms` a function calls: each is
placed at an address whose code realises the meaning the environment gives it, within the stack
the placement allows it, or at the entry of a C function whose call means what the environment
gives, and a call of each only appends events to the world and keeps the accessible regions.
Nothing is asked of any other symbol. This is proof-only evidence. -/
structure CalleesRealise (env : MachEnv) (placement : Placement) (calls : CallEnv 64)
    (syms : List String) : Prop where
  /-- the code at each called symbol's address that is not a C entry realises the symbol's
  meaning -/
  realise : ∀ sym ∈ syms, ∀ addr, placement.symbolAddr sym = some addr →
    cEntryAt env addr = none →
    Realises env placement.code addr (placement.symbolStack sym)
      fun _ _ world args mem outcome =>
      calls sym world args mem = some outcome
  /-- a called symbol at a C entry means what a call of that C function does -/
  realiseC : ∀ sym ∈ syms, ∀ addr entry, placement.symbolAddr sym = some addr →
    cEntryAt env addr = some entry → ∀ world args mem outcome,
    calls sym world args mem = some outcome →
      cCallMeaning env.oracle entry world args mem = some outcome
  /-- a call's world extends the world it starts from -/
  appends : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    world <+: outcome.world
  /-- a call keeps the accessible regions of the memory it starts from -/
  keepsRegions : ∀ sym ∈ syms, ∀ world args mem outcome, calls sym world args mem = some outcome →
    outcome.mem.regions = mem.regions
  /-- a called symbol that a call can reach may use at least the word of its return address -/
  stackRoom : ∀ sym ∈ syms, ∀ addr world args mem outcome, placement.symbolAddr sym = some addr →
    calls sym world args mem = some outcome → 8 ≤ placement.symbolStack sym

/-- What selection achieves: when `select` accepts a Lin function and the assembler assembles
its instructions, the patched bytes placed in executable memory realise the function's Lin
meaning, with the stack `stackNeed` gives, provided the symbols its `call` instructions name
realise theirs. `select_correct` proves it. -/
def SelectCorrect : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (asm : AsmOut) (env : MachEnv)
    (placement : Placement) (bytes : List UInt8) (calls : CallEnv 64),
    select fn = .ok instrs → assemble instrs = .ok asm →
    patchedBytes placement asm = some bytes →
    ⟨placement.codeBase, bytes⟩ ∈ placement.code →
    CalleesRealise env placement calls (callSyms fn.code) →
    Realises env placement.code placement.codeBase (stackNeed placement fn)
      (linMeaning env.oracle env.syscalls calls fn)

end Millipede.X64

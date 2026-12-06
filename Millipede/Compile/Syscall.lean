module

public import Millipede.Core.World
public import Millipede.Core.Memory
public import Millipede.Compile.FlatSyntax

/-!
# Words, memory access, calls and system calls

The semantics of Flat and of Lin share the meaning of everything that is not control: the
arithmetic on machine words, the loads and stores of byte memory, calls by symbol and system
calls. This file defines that meaning once, so a pass that keeps a word operation, an access, a
call or a system call in place has nothing to prove about it.

A word is a `BitVec` of the target's width. A call names a symbol, and its meaning comes from a
call environment, which gives every symbol a function on argument words, memory and the world, so
a call to a function of the same module means exactly what a call to an import means. A system
call passes its number as its first argument word, and a syscall specification says which
buffers in memory each system call reads and writes, which fixes the bytes of its event.
-/

@[expose] public section

namespace Millipede

/-- A machine word of `width` bits. -/
abbrev Word (width : Nat) := BitVec width

namespace Flat

/-- The value of a binary operation on two words. Division and remainder by zero give zero, and a
shift takes its count modulo the width, as x86-64 does. Comparisons are unsigned and give 0 or
1. -/
def BinOp.eval {width : Nat} : BinOp → Word width → Word width → Word width
  | .add, lhs, rhs => lhs + rhs
  | .sub, lhs, rhs => lhs - rhs
  | .mul, lhs, rhs => lhs * rhs
  | .udiv, lhs, rhs => if rhs = 0 then 0 else lhs / rhs
  | .urem, lhs, rhs => if rhs = 0 then 0 else lhs % rhs
  | .band, lhs, rhs => lhs &&& rhs
  | .bor, lhs, rhs => lhs ||| rhs
  | .bxor, lhs, rhs => lhs ^^^ rhs
  | .shl, lhs, rhs => lhs <<< (rhs.toNat % width)
  | .shr, lhs, rhs => lhs >>> (rhs.toNat % width)
  | .eq, lhs, rhs => if lhs = rhs then 1 else 0
  | .ne, lhs, rhs => if lhs = rhs then 0 else 1
  | .ult, lhs, rhs => if lhs.toNat < rhs.toNat then 1 else 0
  | .ule, lhs, rhs => if lhs.toNat ≤ rhs.toNat then 1 else 0

end Flat

/-- The address `offset` bytes past the word `base`, wrapping at the width as the machine
does. -/
def effectiveAddr {width : Nat} (base : Word width) (offset : Nat) : Nat :=
  (base + BitVec.ofNat width offset).toNat

/-- The zero-extended load of `bytes` bytes at `addr`, or `none` when they are not readable. -/
def loadWord (width : Nat) (mem : Memory) (bytes addr : Nat) : Option (Word width) :=
  if mem.readable addr bytes then some (BitVec.ofNat width (mem.readNat addr bytes)) else none

/-- The memory after storing the low `bytes` bytes of `value` at `addr`, or `none` when they are
not writable. -/
def storeWord {width : Nat} (mem : Memory) (bytes addr : Nat) (value : Word width) :
    Option Memory :=
  if mem.writable addr bytes then some (mem.writeNat addr bytes value.toNat) else none

/-- The writable region of a function's data block of `bytes` bytes at `addr`. -/
def frameRegion (addr bytes : Nat) : Region := { base := addr, size := bytes, writable := true }

/-- The memory at a function's entry, with the fresh writable region of its data block of `bytes`
bytes at `addr`, or `none` when a region of the caller's memory overlaps that range. The stack
oracle chooses `addr`, and the region exists only while the function runs, so what a callee keeps
in its frame is never reachable from its caller. -/
def enterFrame (mem : Memory) (addr bytes : Nat) : Option Memory :=
  if mem.regions.all fun region => region.base + region.size ≤ addr || addr + bytes ≤ region.base
  then some { mem with regions := frameRegion addr bytes :: mem.regions }
  else none

/-- The memory at a function's return, without the region of its data block. -/
def leaveFrame (mem : Memory) (addr bytes : Nat) : Memory :=
  { mem with regions := mem.regions.erase (frameRegion addr bytes) }

/-- A buffer of a system call: which of its argument words holds the buffer's address, and the
buffer's length. This is data. -/
structure Buffer where
  /-- the index, among the argument words after the number, of the word that holds the address -/
  addrArg : Nat
  /-- the number of bytes -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The buffers one system call reads and writes. This is data. -/
structure SyscallBuffers where
  /-- the buffers the call reads, whose bytes form the event's input bytes in this order -/
  inputs : List Buffer
  /-- the buffer the call may write, whose length caps the bytes written -/
  output : Option Buffer
  /-- the further buffers a call of C writes after `output`, in order, each taking the answer's
  bytes that follow those of the buffer before it; a system call has none -/
  outputs : List Buffer := []
  deriving DecidableEq, Repr, Inhabited

/-- Every buffer a call writes, in the order the answer's bytes fill them. -/
def SyscallBuffers.writes (buffers : SyscallBuffers) : List Buffer :=
  buffers.output.toList ++ buffers.outputs

/-- Which buffers each system call reads and writes, given its number and its other argument
words. This is the trusted model of the kernel's interface that the semantics of every level
share. -/
structure SyscallSpec where
  /-- the buffers of the call with this number and these argument words -/
  buffers : (number : Nat) → (args : List Nat) → SyscallBuffers

/-- The system calls of Linux on x86-64 that Millipede's tests use: `read`, number 0, writes
its buffer, and `write`, number 1, reads its buffer. Every other call touches no memory. -/
def SyscallSpec.linux : SyscallSpec where
  buffers
    | 0, [_, _, len] => { inputs := [], output := some { addrArg := 1, len } }
    | 1, [_, _, len] => { inputs := [{ addrArg := 1, len }], output := none }
    | _, _ => { inputs := [], output := none }

/-- The number of argument words of each modelled Linux system call, by its number on x86-64,
which Core and every level down to Lin use to name a system call on every target. -/
def linuxSyscallArity : Nat → Option Nat
  | 0 => some 3
  | 1 => some 3
  | 60 => some 1
  | 231 => some 1
  | _ => none

/-- Whether a system call, by its number on x86-64, ends the process. -/
def linuxSyscallExits (number : Nat) : Bool := number = 60 || number = 231

/-- What a system call or a call by symbol leaves behind: result words, memory and world. This is
data. -/
structure CallOutcome (width : Nat) where
  /-- the result words -/
  results : List (Word width)
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call, which extends the world before it by the call's events -/
  world : World

/-- The address of a buffer of a system call with argument words `args`. -/
def Buffer.addr (buf : Buffer) (args : List Nat) : Nat := args.getD buf.addrArg 0

/-- The indices of the argument words that hold the addresses of the buffers. -/
def SyscallBuffers.addrArgs (buffers : SyscallBuffers) : List Nat :=
  buffers.inputs.map (·.addrArg) ++ buffers.writes.map (·.addrArg)

/-- Whether every input buffer is readable and every buffer the call writes is writable. -/
def SyscallBuffers.accessible (buffers : SyscallBuffers) (args : List Nat) (mem : Memory) :
    Bool :=
  buffers.inputs.all (fun buf => mem.readable (buf.addr args) buf.len) &&
    buffers.writes.all fun buf => mem.writable (buf.addr args) buf.len

/-- The argument words from index `index` on, without those whose index is in `dropped`. -/
def keepWords (dropped : List Nat) : (index : Nat) → List Nat → List Nat
  | _, [] => []
  | index, word :: words =>
    if index ∈ dropped then keepWords dropped (index + 1) words
    else word :: keepWords dropped (index + 1) words

/-- Make a system call whose argument words, number first, are `args`. The call reads its input
buffers, the oracle answers it, at most the output buffer's length of the answer's bytes are
written to the output buffer, and the result word is the only result. The call is stuck when a
buffer is not accessible or there is no number.

The event records every argument word except the addresses of the buffers, in order, so
`write(fd, buf, len)` records `[fd, len]`. An address depends on where the stack is placed and
the trace must not, and the bytes stand in for the buffer: the event's input bytes are what the
call reads and its output bytes are what the oracle writes. -/
def SyscallSpec.perform {width : Nat} (spec : SyscallSpec) (oracle : Oracle) (world : World)
    (mem : Memory) (args : List (Word width)) : Option (CallOutcome width) :=
  match args with
  | [] => none
  | number :: rest =>
    let argNats : List Nat := rest.map (·.toNat)
    let buffers : SyscallBuffers := spec.buffers number.toNat argNats
    if buffers.accessible argNats mem then
      let bytesIn : List UInt8 :=
        buffers.inputs.flatMap fun buf => mem.readBytes (buf.addr argNats) buf.len
      let eventArgs : List Nat := keepWords buffers.addrArgs 0 argNats
      let outcome : ExternOutcome :=
        World.callExtern oracle world { name := .syscall number.toNat, args := eventArgs, bytesIn }
      let mem' : Memory := match buffers.output with
        | none => mem
        | some buf => mem.writeBytes (buf.addr argNats) (outcome.answer.bytesOut.take buf.len)
      some { results := [BitVec.ofNat width outcome.answer.result], mem := mem',
             world := outcome.world }
    else none

/-- The meaning of every symbol a function may call: given the world, the argument words and the
memory, what the call leaves behind, or `none` when it is stuck. A call environment is closed over
the oracle, so it answers the extern calls the callee makes. -/
abbrev CallEnv (width : Nat) := String → World → List (Word width) → Memory →
  Option (CallOutcome width)

end Millipede

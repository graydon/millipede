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

/-- A run of bytes in memory. This is data. -/
structure Buffer where
  /-- the first address -/
  addr : Nat
  /-- the number of bytes -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The buffers one system call reads and writes. This is data. -/
structure SyscallBuffers where
  /-- the buffers the call reads, whose bytes form the event's input bytes in this order -/
  inputs : List Buffer
  /-- the buffer the call may write, whose length caps the bytes written -/
  output : Option Buffer
  deriving DecidableEq, Repr, Inhabited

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
    | 0, [_, addr, len] => { inputs := [], output := some { addr, len } }
    | 1, [_, addr, len] => { inputs := [{ addr, len }], output := none }
    | _, _ => { inputs := [], output := none }

/-- What a system call or a call by symbol leaves behind: result words, memory and world. This is
data. -/
structure CallOutcome (width : Nat) where
  /-- the result words -/
  results : List (Word width)
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call, which extends the world before it by the call's events -/
  world : World

/-- Whether every input buffer is readable and the output buffer, if any, is writable. -/
def SyscallBuffers.accessible (buffers : SyscallBuffers) (mem : Memory) : Bool :=
  buffers.inputs.all (fun buf => mem.readable buf.addr buf.len) &&
    match buffers.output with
    | none => true
    | some buf => mem.writable buf.addr buf.len

/-- Make a system call whose argument words, number first, are `args`. The call reads its input
buffers, the oracle answers it, at most the output buffer's length of the answer's bytes are
written to the output buffer, and the result word is the only result. The call is stuck when a
buffer is not accessible or there is no number. -/
def SyscallSpec.perform {width : Nat} (spec : SyscallSpec) (oracle : Oracle) (world : World)
    (mem : Memory) (args : List (Word width)) : Option (CallOutcome width) :=
  match args with
  | [] => none
  | number :: rest =>
    let argNats : List Nat := rest.map (·.toNat)
    let buffers : SyscallBuffers := spec.buffers number.toNat argNats
    if buffers.accessible mem then
      let bytesIn : List UInt8 := buffers.inputs.flatMap fun buf => mem.readBytes buf.addr buf.len
      let outcome : ExternOutcome :=
        World.callExtern oracle world { name := .syscall number.toNat, args := argNats, bytesIn }
      let mem' : Memory := match buffers.output with
        | none => mem
        | some buf => mem.writeBytes buf.addr (outcome.answer.bytesOut.take buf.len)
      some { results := [BitVec.ofNat width outcome.answer.result], mem := mem',
             world := outcome.world }
    else none

/-- The meaning of every symbol a function may call: given the world, the argument words and the
memory, what the call leaves behind, or `none` when it is stuck. A call environment is closed over
the oracle, so it answers the extern calls the callee makes. -/
abbrev CallEnv (width : Nat) := String → World → List (Word width) → Memory →
  Option (CallOutcome width)

end Millipede

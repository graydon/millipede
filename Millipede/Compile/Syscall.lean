module

public import Millipede.Core.World
public import Millipede.Core.Memory
public import Millipede.Compile.FlatSyntax

/-!
# Words, memory access, calls and system calls

The semantics of Flat and of Lin share the meaning of everything that is not control, which this
file defines once: arithmetic on words, which are `BitVec`s of the target's width, loads and stores
of byte memory, calls by symbol and system calls. A pass that keeps such an instruction in place
has nothing to prove about it. A call's meaning comes from a call environment, so a call within a
module means what a call to an import means, and a syscall specification says which buffers each
system call reads and writes, which fixes the bytes of its event.
-/

namespace Millipede

/-- A machine word of `width` bits. -/
public abbrev Word (width : Nat) :=
  BitVec width

namespace Flat

/-- The value of a binary operation on two words. `mulhu` is the high word of the unsigned
product, division by zero gives zero, a shift takes its count modulo the width as x86-64 does, and
a comparison gives 0 or 1. Signed division keeps the quotient of the smallest integer by -1 as
the smallest integer, which it is modulo the width. -/
@[expose] public def BinOp.eval {width : Nat} : BinOp → Word width → Word width → Word width
  | .add, lhs, rhs => lhs + rhs
  | .sub, lhs, rhs => lhs - rhs
  | .mul, lhs, rhs => lhs * rhs
  | .mulhu, lhs, rhs => BitVec.ofNat width (lhs.toNat * rhs.toNat / 2 ^ width)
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
  | .sdiv, lhs, rhs => if rhs = 0 then 0 else lhs.sdiv rhs
  | .srem, lhs, rhs => if rhs = 0 then 0 else lhs.srem rhs
  | .sar, lhs, rhs => lhs.sshiftRight (rhs.toNat % width)
  | .slt, lhs, rhs => if lhs.slt rhs then 1 else 0
  | .sle, lhs, rhs => if lhs.sle rhs then 1 else 0
  | .rol32, lhs, rhs =>
    let x := lhs.toNat % 2 ^ 32
    let k := rhs.toNat % 32
    BitVec.ofNat width (((x <<< k) % 2 ^ 32) ||| (x >>> (32 - k)))

end Flat

/-- The address `offset` bytes past the word `base`, wrapping at the width as a machine does. -/
@[expose] public def effectiveAddr {width : Nat} (base : Word width) (offset : Nat) : Nat :=
  (base + BitVec.ofNat width offset).toNat

/-- The zero-extended load of `bytes` bytes at `addr`, or `none` when they are not readable. -/
@[expose] public def loadWord (width : Nat) (mem : Memory) (bytes addr : Nat) : Option (Word width) :=
  if mem.readable addr bytes then some (BitVec.ofNat width (mem.readNat addr bytes)) else none

/-- The memory after storing the low `bytes` bytes of `value` at `addr`, if they are writable. -/
@[expose] public def storeWord {width : Nat} (mem : Memory) (bytes addr : Nat) (value : Word width) :
    Option Memory :=
  if mem.writable addr bytes then some (mem.writeNat addr bytes value.toNat) else none

/-- The writable region of a function's data block of `bytes` bytes at `addr`. -/
@[expose] public def frameRegion (addr bytes : Nat) : Region :=
  { base := addr, size := bytes, writable := true }

/-- The memory at a function's entry, with the fresh writable region of its data block of `bytes`
bytes at `addr`, or `none` when a region of the caller's memory overlaps it, sharing an address
with it. An empty block or region shares none. The region exists only while the function runs, so
what a callee keeps in its frame is never reachable from its caller. -/
@[expose] public def enterFrame (mem : Memory) (addr bytes : Nat) : Option Memory :=
  if
      mem.regions.all fun region =>
        region.size == 0 || bytes == 0 || region.base + region.size ≤ addr ||
          addr + bytes ≤ region.base then
    some { mem with regions := frameRegion addr bytes :: mem.regions }
  else none

/-- The memory at a function's return, without the region of its data block. -/
@[expose] public def leaveFrame (mem : Memory) (addr bytes : Nat) : Memory :=
  { mem with regions := mem.regions.erase (frameRegion addr bytes) }

/-- A buffer of a system call, which is data: the word holding its address, and its length. -/
public structure Buffer where
  /-- the index, among the argument words after the number, of the word that holds the address -/
  addrArg : Nat
  /-- the number of bytes -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The buffers one system call reads and writes. This is data. -/
public structure SyscallBuffers where
  /-- the buffers the call reads, whose bytes form the event's input bytes in this order -/
  inputs : List Buffer
  /-- the buffer the call may write, whose length caps the bytes written -/
  output : Option Buffer
  /-- the further buffers a call of C writes after `output`, in order, each taking the answer's
  bytes that follow those of the buffer before it; a system call has none -/
  outputs : List Buffer := []
  deriving DecidableEq, Repr, Inhabited

/-- Every buffer a call writes, in the order the answer's bytes fill them. -/
@[expose] public def SyscallBuffers.writes (buffers : SyscallBuffers) : List Buffer :=
  buffers.output.toList ++ buffers.outputs

/-- Which buffers each system call reads and writes, given its number and other argument words:
the trusted model of the kernel's interface that the semantics of every level share. -/
public structure SyscallSpec where
  /-- the buffers of the call with this number and these argument words -/
  buffers : (number : Nat) → (args : List Nat) → SyscallBuffers

/-- The buffers of the Linux system calls Millipede models, by their numbers on x86-64, as the
argument words the call takes after its number and the buffers among them: each buffer as the
index of the word that holds its address, which the next word follows with its length, and
whether the call writes it. `read`, `pread64`, `getdents64` and `getrandom` write their buffer;
`write`, `pwrite64`, `connect`, `bind` and `sendto` read theirs, `sendto` its data and then the
peer's address; `close`, `lseek`, `socket`, `listen`, `exit`, `setsid`, `exit_group` and `dup3`
pass none. -/
@[expose] public def linuxBufferSlots : Nat → Option (Nat × List (Nat × Bool))
  | 0 => some (3, [(1, true)])
  | 1 => some (3, [(1, false)])
  | 3 => some (1, [])
  | 8 => some (3, [])
  | 17 => some (4, [(1, true)])
  | 18 => some (4, [(1, false)])
  | 41 => some (3, [])
  | 42 => some (3, [(1, false)])
  | 44 => some (6, [(1, false), (4, false)])
  | 49 => some (3, [(1, false)])
  | 50 => some (2, [])
  | 60 => some (1, [])
  | 112 => some (0, [])
  | 217 => some (3, [(1, true)])
  | 231 => some (1, [])
  | 292 => some (3, [])
  | 318 => some (3, [(0, true)])
  | _ => none

/-- The buffer of a system call whose address is word `addrArg` of `args` and whose length is the
word after it. -/
@[expose] public def Buffer.ofSlot (args : List Nat) (addrArg : Nat) : Buffer :=
  { addrArg, len := args.getD (addrArg + 1) 0 }

/-- The system calls of Linux on x86-64 that Millipede models: a call that `linuxBufferSlots`
lists, made with as many words as it takes, reads the buffers it does not write and writes the
one it writes, and every other call touches no memory. -/
@[expose] public def SyscallSpec.linux : SyscallSpec where
  buffers number args :=
    match linuxBufferSlots number with
    | some (count, slots) =>
      if args.length = count then
        { inputs := (slots.filter (!·.2)).map (Buffer.ofSlot args ·.1),
          output := ((slots.filter (·.2)).map (Buffer.ofSlot args ·.1)).head? }
      else { inputs := [], output := none }
    | none => { inputs := [], output := none }

/-- The number of argument words of each modelled Linux system call, by its number on x86-64,
which Core and every level down to Lin use to name a system call on every target. It is the count
`linuxBufferSlots` gives, as `linuxSyscallArity_slots` checks. -/
@[expose] public def linuxSyscallArity : Nat → Option Nat
  | 0 => some 3
  | 1 => some 3
  | 3 => some 1
  | 8 => some 3
  | 17 => some 4
  | 18 => some 4
  | 41 => some 3
  | 42 => some 3
  | 44 => some 6
  | 49 => some 3
  | 50 => some 2
  | 60 => some 1
  | 112 => some 0
  | 217 => some 3
  | 231 => some 1
  | 292 => some 3
  | 318 => some 3
  | _ => none

/-- The arity of each modelled system call is the count of its words in `linuxBufferSlots`. -/
private theorem linuxSyscallArity_slots (number : Nat) :
    linuxSyscallArity number = (linuxBufferSlots number).map (·.1) := by
  unfold linuxSyscallArity linuxBufferSlots
  split <;> rfl

/-- Every modelled system call has an x86-64 number below `2 ^ 32` and at most six arguments. -/
public theorem linuxSyscallArity_bounds {number arity : Nat}
    (h : linuxSyscallArity number = some arity) : number < 2 ^ 32 ∧ arity ≤ 6 := by
  unfold linuxSyscallArity at h; split at h <;> cases h <;> decide

/-- Whether a system call, by its number on x86-64, ends the process. -/
@[expose] public def linuxSyscallExits (number : Nat) : Bool :=
  number = 60 || number = 231

/-- What a system call or a call by symbol leaves behind: result words, memory and world. This is
data. -/
public structure CallOutcome (width : Nat) where
  /-- the result words -/
  results : List (Word width)
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call, which extends the world before it by the call's events -/
  world : World

/-- The address of a buffer of a system call with argument words `args`. -/
@[expose] public def Buffer.addr (buf : Buffer) (args : List Nat) : Nat :=
  args.getD buf.addrArg 0

/-- The indices of the argument words that hold the addresses of the buffers. -/
@[expose] public def SyscallBuffers.addrArgs (buffers : SyscallBuffers) : List Nat :=
  buffers.inputs.map (·.addrArg) ++ buffers.writes.map (·.addrArg)

/-- Whether every input buffer is readable and every buffer the call writes is writable. -/
@[expose] public def SyscallBuffers.accessible (buffers : SyscallBuffers) (args : List Nat) (mem : Memory) : Bool :=
  buffers.inputs.all (fun buf => mem.readable (buf.addr args) buf.len) &&
    buffers.writes.all fun buf => mem.writable (buf.addr args) buf.len

/-- The argument words from index `index` on, without those whose index is in `dropped`. -/
@[expose] public def keepWords (dropped : List Nat) : (index : Nat) → List Nat → List Nat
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
@[expose] public def SyscallSpec.perform {width : Nat} (spec : SyscallSpec) (oracle : Oracle) (world : World)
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
      let mem' : Memory :=
        match buffers.output with
        | none => mem
        | some buf => mem.writeBytes (buf.addr argNats) (outcome.answer.bytesOut.take buf.len)
      some
        { results := [BitVec.ofNat width outcome.answer.result], mem := mem',
          world := outcome.world }
    else none

/-- The meaning of every symbol a function may call: given the world, the argument words and the
memory, what the call leaves behind, or `none` when it is stuck. A call environment is closed over
the oracle, so it answers the extern calls the callee makes. -/
public abbrev CallEnv (width : Nat) :=
  String → World → List (Word width) → Memory → Option (CallOutcome width)

end Millipede

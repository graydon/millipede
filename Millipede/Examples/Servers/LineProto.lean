module

public import Millipede.Meta

/-!
# The protocol of a line server

A line server greets its client, then answers each line the client sends with exactly one reply,
and when the client's input ends it writes a closing message and exits, after which it writes
nothing. This module states that protocol as a monitor over the server's events, and declares the
externs the server reaches the world through, which `Millipede.Examples.Servers.LineServer` uses.

The server reads and writes one byte per extern call, so a message is a run of write events, and
the protocol fixes the length of each: the greeting `hi\n` is three bytes, each reply four, a
count of three digits and a newline, and the closing message `bye\n` four. The monitor reads a
read event by its answer, a byte below 256 or the end of input as 256, and refuses any other
answer. The C function `mp_readbyte` never gives another, which is what the contract of
`readByte` states. It is an assumption about the world, which the ledger of every program that
declares this module's externs lists.

`writeCount` writes a count as a reply. Its trace contract says that it makes four calls, all
writes, so that a caller in another module reads the monitor's run over them from the contract
alone, with `protocol_run_writes`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Line

mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 ensures result ≤ 256 : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) stack 32 cost 64 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

/-- The descriptor of standard input. -/
public abbrev stdinFd : UInt64 := 0

/-- The descriptor of standard output. -/
public abbrev stdoutFd : UInt64 := 1

/-- What `readByte` gives at the end of input, one more than the largest byte. -/
public abbrev endOfInput : UInt64 := 256

/-- The state of the protocol: writing the greeting, waiting for a line, writing a reply, writing
the closing message, or closed. A writing state counts the bytes left to write. This is
proof-only data. -/
public inductive Phase where
  /-- the greeting is being written, with `left` bytes to go -/
  | greeting (left : Nat)
  /-- the server reads the client's line -/
  | reading
  /-- a reply is being written, with `left` bytes to go -/
  | replying (left : Nat)
  /-- the closing message is being written, with `left` bytes to go -/
  | closing (left : Nat)
  /-- the closing message is written, and only the exit may follow -/
  | closed
  deriving @[expose] DecidableEq

/-- The phase after one written byte, or `none` where the protocol writes nothing. -/
@[expose] public def Phase.write : Phase → Option Phase
  | .greeting (n + 2) => some (.greeting (n + 1))
  | .greeting 1 => some .reading
  | .replying (n + 2) => some (.replying (n + 1))
  | .replying 1 => some .reading
  | .closing (n + 2) => some (.closing (n + 1))
  | .closing 1 => some .closed
  | _ => none

/-- The phase after `count` written bytes. -/
@[expose] public def Phase.writes : Nat → Phase → Option Phase
  | 0, phase => some phase
  | count + 1, phase => phase.write.bind (Phase.writes count)

/-- The phase after a read whose answer is `answer`: a newline starts a reply, another byte
continues the line, and the end of input starts the closing message. -/
@[expose] public def Phase.read (answer : Nat) : Phase → Option Phase
  | .reading =>
    if answer = 10 then some (.replying 4)
    else if answer < 256 then some .reading
    else if answer = 256 then some (.closing 4)
    else none
  | _ => none

/-- The name of the C function that reads a byte. -/
public abbrev readName : ExternName := .cfn "mp_readbyte"

/-- The name of the C function that writes a byte. -/
public abbrev writeName : ExternName := .cfn "mp_writebyte"

/-- The protocol of the line server as a monitor: it starts writing the three bytes of the
greeting, reads a read by its answer as the C function's word gives it, a write as one byte of
the current message, and an exit only once the closing message is written. -/
@[expose] public def protocol : Trace.Monitor Phase where
  start := .greeting 3
  step phase e :=
    if e.call.name = readName then phase.read (e.answer.result % 2 ^ 64)
    else if e.call.name = writeName then phase.write
    else if e.call.name = .syscall 60 ∧ phase = .closed then some .closed
    else none

/-- The monitor reads a write as one written byte. -/
public theorem protocol_step_write {phase : Phase} {e : Event} (write : e.call.name = writeName) :
    protocol.step phase e = phase.write := by
  simp [protocol, write]

/-- The monitor reads a read by its answer. -/
public theorem protocol_step_read {phase : Phase} {e : Event} (read : e.call.name = readName) :
    protocol.step phase e = phase.read (e.answer.result % 2 ^ 64) := by
  simp [protocol, read]

/-- The monitor's run over writes is the phase after as many written bytes. -/
public theorem protocol_run_writes (phase : Phase) :
    ∀ events : List Event, Trace.Always (Trace.Calls writeName) events →
      protocol.run phase events = phase.writes events.length
  | [], _ => rfl
  | e :: rest, writes => by
    simp only [Trace.always_cons, Trace.Calls] at writes
    rw [Trace.Monitor.run_cons, protocol_step_write writes.1, List.length_cons, Phase.writes]
    cases phase.write with
    | none => rfl
    | some next => exact protocol_run_writes next rest writes.2

/- `writeCount n` writes the count `n` modulo 1000 as three digits and a newline, which is one
reply of the protocol. -/
public mp def writeCount (n : UInt64) ensures events.length = 4 ∧
    Trace.Always (Trace.Calls writeName) events : Unit := do
  let _ := writeByte stdoutFd ('0' +% (n / 100) % 10)
  let _ := writeByte stdoutFd ('0' +% (n / 10) % 10)
  let _ := writeByte stdoutFd ('0' +% n % 10)
  let _ := writeByte stdoutFd '\n'

end Millipede.Examples.Line

mp unit

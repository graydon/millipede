module

/-!
# The world

A program reaches the world only through extern calls, which are system calls and calls of C
functions. Every semantics in Millipede, from Core down to the machine, is given with respect to
an oracle, which answers each extern call given the events that came before it, and a world,
which records those events. The correctness theorem compares the traces of events of the source
and of the compiled program.
-/

namespace Millipede

/-- What is called by an extern call: a system call by number, or a C function by symbol. -/
public inductive ExternName where
  | syscall (number : Nat)
  | cfn (sym : String)
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- One extern call as the caller makes it: what is called, the argument words, and the bytes the
call reads from the buffers passed to it. This is data. -/
public structure ExternCall where
  /-- what is called -/
  name : ExternName
  /-- the argument words, as natural numbers below the word size -/
  args : List Nat
  /-- the bytes the call reads, in the order of its input buffers -/
  bytesIn : List UInt8
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The answer to an extern call: its result word and the bytes it writes to its output
buffer. This is data. -/
public structure ExternAnswer where
  /-- the result word -/
  result : Nat
  /-- the bytes written to the call's output buffer -/
  bytesOut : List UInt8
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The record of one extern call: the call and its answer. -/
public structure Event where
  /-- the call made -/
  call : ExternCall
  /-- the answer given -/
  answer : ExternAnswer
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The world records the events of a run so far, oldest first. -/
public abbrev World :=
  List Event

/-- An oracle answers every extern call, given the events that came before it. Every theorem
holds for every oracle. -/
public abbrev Oracle :=
  World → ExternCall → ExternAnswer

/-- The outcome of one extern call: the oracle's answer and the world after the call. -/
public structure ExternOutcome where
  /-- the oracle's answer -/
  answer : ExternAnswer
  /-- the world with the call's event appended -/
  world : World

/-- Make an extern call against an oracle, appending its event to the world. -/
@[expose] public def World.callExtern (oracle : Oracle) (world : World) (call : ExternCall) : ExternOutcome :=
  let answer := oracle world call
  { answer, world := world ++ [{ call, answer }] }

end Millipede

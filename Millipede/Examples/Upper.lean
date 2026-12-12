module

public import Millipede.Meta

/-!
# A reactor that echoes its input in upper case

`upper` is a program that copies standard input to standard output with each lower-case ASCII
letter replaced by its capital, and ends with the number of lines it read, modulo 256, as its
exit status. Its root counts the lines, and each `step` handles one byte, so the program has no
loop of its own and the reactor's repetition of `step` reads the whole input.

The program reads and writes bytes through two C functions declared with `mp extern c`, which
`scripts/examples/sys.c` implements with the `read` and `write` system calls, and it ends with
the `exit` system call. Each C function declares the stack it uses and the instructions of a call,
which are trusted and which the ledger lists, so `upperStep` has a declared cost and stack. `mp def`
proves the safety of `upperStep` by evaluating its Core term against every oracle. Its normal form
takes the run's context and the world, and its contract is a trace contract: a step makes at most
two calls, each a read, a write or the exit. `scripts/test-examples.sh`
links the program with `mp build`, and with gcc, and compares the executables' runs with those of
`scripts/examples/reference.py` on the inputs of `scripts/examples/upper`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

/-- The root of `upper`: the number of lines read so far. This is data. -/
public structure UpperRoot where
  /-- the number of newlines read -/
  lines : UInt64
  deriving Data

mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) stack 32 cost 64 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def upperOf (c : UInt64) ensures (97 ≤ c ∧ c ≤ 122 → result = c - 32) ∧
    (¬(97 ≤ c ∧ c ≤ 122) → result = c) : UInt64 :=
  if 97 ≤ c && c ≤ 122 then c - 32 else c

mp def upperInit (r : &mut UpperRoot) : Unit := do
  r.lines := 0

mp def upperStep (r : &mut UpperRoot)
    ensures events.length ≤ 2 ∧ Trace.Always (fun e => e.call.name = .cfn "mp_readbyte" ∨
      e.call.name = .cfn "mp_writebyte" ∨ e.call.name = .syscall 60) events : Unit := do
  let c := readByte 0
  if c > 255 then
    let _ := exit (r.lines % 256)
  else
    if c == 10 then r.lines := r.lines +% 1
    let _ := writeByte 1 (upperOf c)

mp program upper (root : UpperRoot) init upperInit step upperStep invariant fun _ => True

end Millipede.Examples

mp unit

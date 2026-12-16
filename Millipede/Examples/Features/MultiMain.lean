module

public import Millipede.Examples.Features.MultiB

/-!
# A program of three modules

`multi` reads lines of text from standard input and, for each line, writes the number its
decimal digits spell, modulo 1000, as three digits and a newline. It ignores every byte that is
not a digit, ignores a last line without a newline, and ends with the number of lines it read,
modulo 256, as its exit status.

The program is made of three modules, each compiled on its own by `mp unit`. This module calls
`isDigit` of `MultiA` and `pushDigit` and `writeNumber` of `MultiB`, and its compile reads only
the interfaces of those two modules. `mp program` names the units the program links, and
`scripts/test-multimodule.sh` links them, with Millipede's linker and with gcc, and runs the
executables on the inputs of `scripts/examples/multi`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Multi

/-- The root of `multi`: the number the current line spells so far and the lines read. This is
data. -/
public structure MultiRoot where
  /-- the number the digits of the current line spell, wrapping -/
  acc : UInt64
  /-- the number of lines read -/
  lines : UInt64
  deriving Data

public mp def multiInit (r : &mut MultiRoot) : Unit := do
  r.acc := 0
  r.lines := 0

public mp def multiStep (r : &mut MultiRoot) ensures events.length ≤ 5 : Unit := do
  let c := readByte 0
  if c > 255 then
    let _ := exit (r.lines % 256)
  else if c == 10 then
    writeNumber (r.acc % 1000)
    r.acc := 0
    r.lines := r.lines +% 1
  else if isDigit c then
    r.acc := pushDigit r.acc c

mp program multi units [Millipede.Examples.Features.MultiA, Millipede.Examples.Features.MultiB]
  (root : MultiRoot) init multiInit step multiStep invariant fun _ => True

end Millipede.Examples.Multi

mp unit

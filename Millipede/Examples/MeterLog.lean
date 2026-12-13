module

public import Millipede.Meta

/-!
# A log writer with event budgets

`MeterLog` is the log writer of the program `meter`. A record is a tag byte, a number as two
hexadecimal digits and a newline, written to standard error through `logPut`, an extern of the
class `log.out`. `logRecord` declares that one call writes at most four events of that class, so a
caller in another module reads that number from its declaration and never this body. An edit of
`logRecord` that keeps it within four writes changes nothing its importers read.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Meter

mp extern c "mp_writebyte" logPut (fd : UInt64) (b : UInt64) effects [log.out] stack 32 cost 64 :
  UInt64

-- The hexadecimal digit of a number below 16.
mp def hexDigit (d : UInt64) : UInt64 :=
  if d < 10 then d % 10 + 48 else d % 16 + 87

-- Write the low byte of `b` as two hexadecimal digits.
mp def logHex (out : &Cap "log.out") (b : UInt64) events [log.out ≤ 2] : Unit := do
  let _ := logPut 2 (hexDigit (b / 16 % 16))
  let _ := logPut 2 (hexDigit (b % 16))

-- Write one record: the tag, the low byte of `value` in hexadecimal, and a newline.
mp def logRecord (out : &Cap "log.out") (tag : UInt64) (value : UInt64) events [log.out ≤ 4] :
    Unit := do
  let _ := logPut 2 tag
  logHex (&out) value
  let _ := logPut 2 10

end Millipede.Examples.Meter

mp unit

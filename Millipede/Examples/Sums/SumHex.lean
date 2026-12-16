module

public import Millipede.Lib.Io

/-!
# Numbers in hexadecimal

`putHex` writes the low `digits` hexadecimal digits of a word, most significant first and in lower
case, to a buffered `Output` of `Millipede.Lib.Io`. It is one of the modules of the program `sums`
of `Millipede/Examples/Sums/Sums.lean`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sums

open Millipede.Lib.Io

/- The character of the hexadecimal digit `d`, below 16. -/
mp def hexDigit (d : UInt64) requires d < 16 : UInt8 := do
  if d < 10 then
    return ('0' + d).toUInt8
  return ('a' + d - 10).toUInt8

/- Write the low `digits` hexadecimal digits of `v`, at most 16, to `out`. -/
public mp def putHex (out : &mut Output) (buf : &mut Arr UInt8 4096) (v : UInt64) (digits : UInt64) :
    Unit := do
  for k in 0...<16 do
    let place := (15 - k).toUInt64
    if place < digits then
      putByte (&mut out) (&mut buf) (hexDigit ((v >>> (place * 4)) % 16))

end Millipede.Examples.Sums

mp unit

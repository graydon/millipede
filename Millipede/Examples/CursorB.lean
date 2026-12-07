module

public import Millipede.Examples.CursorA

/-!
# A parser over a cursor across modules: the parsers

The functions of this module parse a buffer of sixteen bytes, lent by reference, with a cursor
over it and the helpers of `Millipede.Examples.CursorA`, which they see only through their
declarations. `twoDigits` reads a number of two digits, and its contract, which bounds the
result, follows from the contract of `digit`.

- `sumOfTwo` adds two numbers separated by spaces.
- `twoRecords` adds the sums of two records in a row.
- `twoDigits` reads two digits as a number, each digit that is missing counting as 10.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Cursor

open Millipede

mp def sumOfTwo (buf : &(Arr UInt8 16)) : UInt64 := do
  let mut c := buf.cursor
  skipSpaces (&mut c)
  let x := number (&mut c)
  skipSpaces (&mut c)
  let y := number (&mut c)
  x +% y

mp def twoRecords (buf : &(Arr UInt8 16)) : UInt64 := do
  let mut c := buf.cursor
  let a := record (&mut c)
  let b := record (&mut c)
  a +% b

mp def twoDigits (buf : &(Arr UInt8 16)) ensures result ≤ 110 : UInt64 := do
  let mut c := buf.cursor
  let hi := digit (&mut c)
  let lo := digit (&mut c)
  hi * 10 + lo

end Millipede.Examples.Cursor

mp unit

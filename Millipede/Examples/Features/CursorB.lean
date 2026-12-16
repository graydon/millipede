module

public import Millipede.Examples.Features.CursorA

/-!
# A parser over a cursor across modules: the parsers

The functions of this module parse a buffer of sixteen bytes, lent by reference, with a cursor
over it and the helpers of `Millipede.Examples.Features.CursorA`, which they see only through their
declarations.

- `sumOfTwo` adds two numbers separated by spaces.
- `twoRecords` adds the sums of two records in a row.
- `twoDigits` reads two digits as a number, each digit that is missing counting as 10, and the
  bound its contract states follows from the contract of `digit`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Cursor

open Millipede

public mp def sumOfTwo (buf : &(Arr UInt8 16)) : UInt64 := do
  let mut c := buf.cursor
  skipSpaces (&mut c)
  let x := number (&mut c)
  skipSpaces (&mut c)
  let y := number (&mut c)
  x +% y

public mp def twoRecords (buf : &(Arr UInt8 16)) : UInt64 := do
  let mut c := buf.cursor
  let a := record (&mut c)
  let b := record (&mut c)
  a +% b

public mp def twoDigits (buf : &(Arr UInt8 16)) ensures result ≤ 110 : UInt64 := do
  let mut c := buf.cursor
  let hi := digit (&mut c)
  let lo := digit (&mut c)
  hi * 10 + lo

end Millipede.Examples.Cursor

mp unit

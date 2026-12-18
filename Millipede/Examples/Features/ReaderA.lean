module

public import Millipede.Meta

/-!
# A parser over a reader across modules: the helpers

The functions of this module each consume bytes from the front of a reader, which a caller lends
as `&mut c`. A reader parameter is a slice and the window into it, so each function is called
with a pointer and a length and a pointer to the window, as C would call it, and the type of the
window it gives back says that the window only narrows. `Millipede.Examples.Features.ReaderB`
parses with them through their declarations alone, and `scripts/test-examples.sh` calls them
from C.

- `skipSpaces` consumes up to sixteen spaces.
- `digit` consumes one decimal digit and gives its value, or 10 when the reader does not start
  with one, and its contract bounds the result by 10.
- `number` consumes up to four decimal digits and gives the number they write.
- `record` consumes a record of a length byte and that many bytes, and gives the bytes' sum.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Reader

open Millipede

-- Advance past leading ASCII space and tab characters.
public mp def skipSpaces (c : &mut Reader UInt8) : Unit := do
  for _ in 0...<16 do
    if c.len == 0 then break
    if c.peek != 32 then break
    c.advance 1

-- Consume one decimal digit and return its value, or `10` if none is present.
public mp def digit (c : &mut Reader UInt8) ensures result ≤ 10 : UInt64 := do
  if c.len == 0 then return 10
  let d := c.peek
  if d < 48 || d > 57 then return 10
  c.advance 1
  (d - 48).toUInt64

-- Consume a non-negative base-10 integer after any leading spaces.
public mp def number (c : &mut Reader UInt8) : UInt64 := do
  let mut n : UInt64 := 0
  for _ in 0...<4 do
    let d := digit (&mut c)
    if d == 10 then break
    n := n *% 10 +% d
  n

-- Consume a comma-separated field pair `a,b` and return `a + b`.
public mp def record (c : &mut Reader UInt8) : UInt64 := do
  if c.len == 0 then return 0
  let n := c.peek
  c.advance 1
  if c.len < n.toUsize then return 0
  let body := c.takeSlice n.toUsize
  let mut sum : UInt64 := 0
  for b in body do
    sum := sum +% b.toUInt64
  sum

end Millipede.Examples.Reader

mp unit

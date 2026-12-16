module

public import Millipede.Meta
open Millipede

/-!
# Tests of writers

A writer parameter is written with `put`, and its contract names what it has written, so a
function that calls two writers states its own contract by list concatenation, which `mp def`
proves from the callees' contracts. A local writer over an exclusive slice parameter, over an
array variable and over the array of a `&mut` parameter is lent to a writer parameter. A sticky
writer is lent to a writer parameter after a test of room, and `finish` gives its position or an
error. The sticky writer's own `put` calls `Millipede.Lib.Writer.stickyPut`, which a precompiled
module such as this one cannot import, so `Millipede/Examples/Features/WireB.lean` tests it, and this file
checks the message for a sticky `put` without it.

The suite catches seeded bugs. With a `put` that does not advance the position, the contract of
`putTwo` and of every function after it is unproved, and without the conjunct of `writerFacts`
that a writer's end stays, the contract of `putFour` is unproved. Each refusal below is a breach
of a rule, whose `#guard_msgs` fails when its check is deleted from `Meta/Slice.lean`, and a write
without room leaves the specification unproved.
-/

set_option experimental.vcgen true

namespace MetaWriter

mp def putTwo (w : &mut Writer UInt8) (a b : UInt8) requires w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ [a, b] : Unit := do
  w.put a
  w.put b

#check (putTwo.denote_eq : putTwo.DenoteEq)
#check (putTwo.safe : putTwo.SafeGoal)
#check (putTwo.contract : putTwo.Contract)

mp def putFour (w : &mut Writer UInt8) (a b : UInt8) requires w.pos + 4 ≤ w.end
    ensures w'.written = w.written ++ [a, b, b, a] : Unit := do
  putTwo (&mut w) a b
  putTwo (&mut w) b a

#check (putFour.denote_eq : putFour.DenoteEq)
#check (putFour.contract : putFour.Contract)

mp def intoSlice (out : &mut [UInt8]) requires 4 ≤ out.len
    ensures written (out'.toList.map UInt8.toNat) result = [1, 2, 2, 1] : usize := do
  let mut w := out.writer
  putFour (&mut w) 1 2
  w.pos

#check (intoSlice.denote_eq : intoSlice.DenoteEq)
#check (intoSlice.contract : intoSlice.Contract)

mp def intoArray (x : UInt8) : UInt8 := do
  let mut buf : Arr UInt8 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  let mut w := buf.writer
  putTwo (&mut w) x 3
  w.put 9
  buf[1] +% buf[2]

#check (intoArray.denote_eq : intoArray.DenoteEq)
#check (intoArray.safe : intoArray.SafeGoal)

mp def intoRef (buf : &mut Arr UInt8 4) (x : UInt8) : usize := do
  let mut w := buf.writer
  w.put x
  putTwo (&mut w) x x
  w.len

#check (intoRef.denote_eq : intoRef.DenoteEq)
#check (intoRef.safe : intoRef.SafeGoal)

mp def stickyLend (w : &mut Sticky UInt8) ensures w'.ok = w.ok : Unit := do
  if w.len ≥ 2 then
    putTwo (&mut w) 1 2

#check (stickyLend.contract : stickyLend.Contract)

mp def stickyFinish (out : &mut [UInt8]) ensures result ≤ out.len : usize := do
  let mut w := out.sticky
  stickyLend (&mut w)
  match w.finish with
  | ok n => n
  | err _ => 0

#check (stickyFinish.denote_eq : stickyFinish.DenoteEq)
#check (stickyFinish.contract : stickyFinish.Contract)

/-! ## Refusals -/

-- a write needs room
#guard_msgs (drop warning) in
public mp def overrun (w : &mut Writer UInt8) : Unit := do
  w.put 1

/-- error: Unknown constant `MetaWriter.overrun.spec` -/
#guard_msgs in
#check overrun.spec

/-- error: a writer has `len`, `pos`, `end` and `put` -/
#guard_msgs in
mp def skip (w : &mut Writer UInt8) requires 1 ≤ w.len : Unit := do
  w.advance 1

/-- error: a writer has `len`, `pos`, `end` and `put` -/
#guard_msgs in
mp def peekWriter (w : &mut Writer UInt8) requires 1 ≤ w.len : UInt8 := w.peek

/-- error: a writer only advances, with `put` -/
#guard_msgs in
mp def rewind (w : &mut Writer UInt8) (v : &mut Writer UInt8) : Unit := do
  w := v

/-- error: a writer writes an exclusive slice parameter or an array variable, but this is not one -/
#guard_msgs in
mp def ofShared (s : &[UInt8]) : Unit := do
  let mut w := s.writer
  w.put 1

/-- error: `buf` is not mutable; declare it with `let mut` -/
#guard_msgs in
mp def ofImmutable (x : UInt8) : Unit := do
  let buf : Arr UInt8 2 := #v[x, x]
  let mut w := buf.writer
  w.put 1

/-- error: a writer advances, so it is bound by `let mut` -/
#guard_msgs in
mp def unbound (out : &mut [UInt8]) : Unit := do
  let w := out.writer
  w.put 1

-- a cursor function used only to check the writer-as-cursor refusal without importing `MetaSlice`
mp def takeCursor (c : &mut Cursor UInt8) : Unit := c.advance 0

/-- error: this parameter takes a cursor, and `w` is a writer -/
#guard_msgs in
mp def writerAsCursor (out : &mut [UInt8]) requires 3 ≤ out.len : Unit := do
  let mut w := out.writer
  takeCursor (&mut w)

/-- error: this parameter takes a writer, and `c` is a cursor -/
#guard_msgs in
mp def cursorAsWriter (s : &[UInt8]) requires 2 ≤ s.len : Unit := do
  let mut c := s.cursor
  putTwo (&mut c) 1 2

/-- error: this parameter takes a sticky writer, and `w` is a writer -/
#guard_msgs in
mp def writerAsSticky (out : &mut [UInt8]) : Unit := do
  let mut w := out.writer
  stickyLend (&mut w)

/-- error: the flag of a sticky writer is cleared only by `put` -/
#guard_msgs in
mp def raiseFlag (w : &mut Sticky UInt8) : Unit := do
  w_ok := true

/-- error: a sticky writer's `put` calls `Millipede.Lib.Writer.stickyPut`; import `Millipede.Lib.Writer` -/
#guard_msgs in
mp def stickyWithoutLib (w : &mut Sticky UInt8) : Unit := do
  w.put 1

end MetaWriter

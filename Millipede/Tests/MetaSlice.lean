module

public import Millipede.Meta
public import Millipede.Compile.Borrow
open Millipede

/-!
# Tests of slices and cursors

A slice of a parameter, of an array and of another slice is read, measured and passed to a
function; an exclusive slice is written in place, through an index and through a loop over its
elements, and a caller passes all of one or a part of an array, which the callee's final value
replaces. A cursor parameter is consumed with `take`, `dropBack`, `rest` and an index, and a
contract names the window a call gives back. `mp def` proves each function's `denote_eq`, which the
file checks with `safe` for all but `clearAll` and `word`. The cursor parsers across two modules
are `Millipede/Examples/Features/CursorA.lean` and `CursorB.lean`.

The suite has caught a seeded bug: when the proof of `denote_eq` took the cell that a loop's body
writes through a slice to be the slice's own cell rather than its array's, `clear` was not proved.
Each refusal below is a seeded breach of a rule; deleting its check from `Meta/Slice.lean`,
`Meta/Check.lean` or `Meta/Command.lean` makes its `#guard_msgs` fail, and an index past the end
of a slice or a cursor narrowed past its end leaves the specification unproved. The borrow
checker's refusal of `writeWhileLent` is checked by the `example` after it.
-/

set_option experimental.vcgen true

namespace MetaSlice

mp def first (s : &[UInt64]) requires 0 < s.len : UInt64 := s[0]

#check (first.denote_eq : first.DenoteEq)
#check (first.safe : first.SafeGoal)

mp def total (s : &[UInt64]) : UInt64 := do
  let mut acc : UInt64 := 0
  for x in s do
    acc := acc +% x
  acc

#check (total.denote_eq : total.DenoteEq)
#check (total.safe : total.SafeGoal)

mp def middle (a : Arr UInt64 4) : UInt64 := first (&a[1...<3])

#check (middle.denote_eq : middle.DenoteEq)
#check (middle.safe : middle.SafeGoal)

mp def whole (a : Arr UInt64 4) : UInt64 := first (&a)

#check (whole.denote_eq : whole.DenoteEq)
#check (whole.safe : whole.SafeGoal)

mp def setFirst (s : &mut [UInt64]) (v : UInt64) requires 0 < s.len : Unit := do
  s[0] := v

#check (setFirst.denote_eq : setFirst.DenoteEq)
#check (setFirst.safe : setFirst.SafeGoal)

mp def setMiddle (a : &mut Arr UInt64 4) : Unit := setFirst (&mut a[2...<4]) 7

#check (setMiddle.denote_eq : setMiddle.DenoteEq)
#check (setMiddle.safe : setMiddle.SafeGoal)

-- a call inside a loop writes back the exclusive slice it is lent, so the loop carries the array
mp def setEach (a : &mut Arr UInt64 4) : Unit := do
  for i in 0...<3 do
    setFirst (&mut a[i...<4]) 7

#check (setEach.denote_eq : setEach.DenoteEq)
#check (setEach.safe : setEach.SafeGoal)

mp def localIndex (a : Arr UInt64 4) : UInt64 := do
  let s := &a[1...<3]
  s[1] +% s.len.toUInt64

#check (localIndex.denote_eq : localIndex.DenoteEq)
#check (localIndex.safe : localIndex.SafeGoal)

mp def tail (s : &[UInt64]) requires 1 < s.len : UInt64 := first (&s[1...<s.len])

#check (tail.denote_eq : tail.DenoteEq)
#check (tail.safe : tail.SafeGoal)

mp def clear (s : &mut [UInt64]) : Unit := do
  for x in &mut s do
    x := 0

#check (clear.denote_eq : clear.DenoteEq)
#check (clear.safe : clear.SafeGoal)

mp def clearAll (s : &mut [UInt64]) requires 0 < s.len : Unit := do
  clear s
  setFirst s 1

#check (clearAll.denote_eq : clearAll.DenoteEq)

public mp def word (c : &mut Cursor UInt8) requires 3 ≤ c.hi - c.lo : UInt64 := do
  let w := c.take 2
  c.dropBack 0
  let r := c.rest
  w[0].toUInt64 +% w[1].toUInt64 +% c[0].toUInt64 *% 0 +% r.len.toUInt64

#check (word.denote_eq : word.DenoteEq)

mp def skipOne (c : &mut Cursor UInt8) requires 1 ≤ c.hi - c.lo
    ensures c'.lo = c.lo + 1 ∧ c'.hi = c.hi : Unit := do
  c.advance 1

#check (skipOne.contract : skipOne.Contract)

/-! ## Refusals -/

-- an index past the end of a slice of an array is an obligation that fails
#guard_msgs (drop warning) in
public mp def pastEnd (a : Arr UInt64 4) : UInt64 := do
  let s := &a[1...<3]
  s[2]

/-- error: Unknown constant `MetaSlice.pastEnd.spec` -/
#guard_msgs in
#check pastEnd.spec

-- a cursor narrows only by as much as it holds
#guard_msgs (drop warning) in
public mp def overrun (c : &mut Cursor UInt8) : Unit := do
  c.advance 1

/-- error: Unknown constant `MetaSlice.overrun.spec` -/
#guard_msgs in
#check overrun.spec

/-- error: a cursor only narrows, with `advance`, `dropBack` and `take` -/
#guard_msgs in
mp def widen (c : &mut Cursor UInt8) (d : &mut Cursor UInt8) : Unit := do
  c := d

/-- error: a slice is not returned, because it would outlive the array it views -/
#guard_msgs in
mp def escape (a : Arr UInt64 4) : &[UInt64] := &a[0...<2]

/-- error: an exclusive slice is passed to a call and not bound by `let` -/
#guard_msgs in
mp def bindExclusive (a : Arr UInt64 4) : Unit := do
  let mut b := a
  let s := &mut b[0...<2]
  setFirst s 1

/-- error: `s` is a shared slice, through which nothing is written; take `&mut [T]` to write it -/
#guard_msgs in
mp def writeShared (s : &[UInt64]) : Unit := do
  s[0] := 1

/-- error: an exclusive slice is cut only from an array or an exclusive slice -/
#guard_msgs in
mp def exclusiveOfShared (s : &[UInt64]) requires 0 < s.len : Unit := setFirst (&mut s[0...<1]) 1

-- writing an array while a slice of it is live is refused by Core's borrow checker; the normal
-- form reads the slice through the array, as the Core term does
mp def writeWhileLent (a : Arr UInt64 4) : UInt64 := do
  let mut b := a
  let s := &b[0...<2]
  b[0] := 5
  s[0]

#check (writeWhileLent.denote_eq : writeWhileLent.DenoteEq)

example : (Borrow.fn .w64 writeWhileLent.core).toBool = false := by with_unfolding_all decide

-- a slice loop and a cursor-rest slice loop are both costed linearly in the slice's length
mp def totalRest (s : &[UInt64]) requires 1 ≤ s.len : UInt64 := do
  let mut c := s.cursor
  c.advance 1
  let body := c.rest
  let mut acc : UInt64 := 0
  for x in body do
    acc := acc +% x
  acc

#check (totalRest.denote_eq : totalRest.DenoteEq)
#check (totalRest.safe : totalRest.SafeGoal)

example : total.core.sized.perArg = [4] := by with_unfolding_all decide
example : totalRest.core.sized.perArg = [4] := by with_unfolding_all decide

end MetaSlice

module

public import Millipede.Meta
public import Millipede.Compile.Borrow
open Millipede

set_option experimental.vcgen true

@[expose] public section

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

mp def lenOf (a : Arr UInt64 4) : usize := do
  let s := &a[1...<3]
  s.len

#check (lenOf.denote_eq : lenOf.DenoteEq)

mp def setFirst (s : &mut [UInt64]) (v : UInt64) requires 0 < s.len : Unit := do
  s[0] := v

#check (setFirst.denote_eq : setFirst.DenoteEq)
#check (setFirst.safe : setFirst.SafeGoal)

mp def setMiddle (a : &mut Arr UInt64 4) : Unit := setFirst (&mut a[2...<4]) 7

#check (setMiddle.denote_eq : setMiddle.DenoteEq)
#check (setMiddle.safe : setMiddle.SafeGoal)

mp def skipSpaces (c : &mut Cursor UInt8) : Unit := do
  for _ in 0...<16 do
    if c.len == 0 then break
    if c.peek != 32 then break
    c.advance 1

#check (skipSpaces.denote_eq : skipSpaces.DenoteEq)
#check (skipSpaces.safe : skipSpaces.SafeGoal)

mp def digit (c : &mut Cursor UInt8) : UInt64 := do
  if c.len == 0 then return 0
  let d := c.peek
  c.advance 1
  d.toUInt64

#check (digit.denote_eq : digit.DenoteEq)
#check (digit.safe : digit.SafeGoal)

mp def parse (a : Arr UInt8 4) : UInt64 := do
  let mut c := a.cursor
  skipSpaces (&mut c)
  digit (&mut c)

#check (parse.denote_eq : parse.DenoteEq)
#check (parse.safe : parse.SafeGoal)

mp def localIndex (a : Arr UInt64 4) : UInt64 := do
  let s := &a[1...<3]
  s[1]

#check (localIndex.denote_eq : localIndex.DenoteEq)
#check (localIndex.safe : localIndex.SafeGoal)

mp def tail (s : &[UInt64]) requires 1 < s.len : UInt64 := first (&s[1...<s.len])

#check (tail.denote_eq : tail.DenoteEq)
#check (tail.safe : tail.SafeGoal)

mp def clear (s : &mut [UInt64]) : Unit := do
  for i in 0...<min s.len 4 do
    s[i] := 0

#check (clear.denote_eq : clear.DenoteEq)
#check (clear.safe : clear.SafeGoal)

mp def clearAll (s : &mut [UInt64]) requires 0 < s.len : Unit := do
  clear s
  setFirst s 1

#check (clearAll.denote_eq : clearAll.DenoteEq)

mp def word (c : &mut Cursor UInt8) requires 3 ≤ c.hi - c.lo : UInt64 := do
  let w := c.take 2
  c.dropBack 0
  let r := c.rest
  w[0].toUInt64 +% w[1].toUInt64 +% c[0].toUInt64 *% 0 +% r.len.toUInt64

#check (word.denote_eq : word.DenoteEq)

/-! ## Refusals -/

-- an index past the end of a slice of an array is an obligation that fails
#guard_msgs (drop warning) in
mp def pastEnd (a : Arr UInt64 4) : UInt64 := do
  let s := &a[1...<3]
  s[2]

/-- error: Unknown constant `MetaSlice.pastEnd.spec` -/
#guard_msgs in
#check pastEnd.spec

-- a cursor narrows only by as much as it holds
#guard_msgs (drop warning) in
mp def overrun (c : &mut Cursor UInt8) : Unit := do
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

-- writing an array while a slice of it is live is refused by Core's borrow checker, and the
-- normal form, which reads the slice as a copy, does not agree with the Core term
#guard_msgs (drop error) in
mp def writeWhileLent (a : Arr UInt64 4) : UInt64 := do
  let mut b := a
  let s := &b[0...<2]
  b[0] := 5
  s[0]

example : (Borrow.fn .w64 writeWhileLent.core).toBool = false := by with_unfolding_all decide

end MetaSlice

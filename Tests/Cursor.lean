module

public import Millipede.Lib.SliceView
meta import Millipede.Lib.SliceView

@[expose] public section

/-!
# Tests for cursors

A cursor is a local view of a slice that only narrows. `let mut rest := s` binds a cursor over the
slice `s`, and the cursor is read as a slice, with `rest.len`, `rest[i]` and `&rest`, and narrowed
with `rest.advance k`, `rest.truncate k` and `rest := rest[a...<b]`. This suite elaborates
functions that read, narrow and write through cursors, in straight-line code and in loops, and
checks that their obligations and contracts are proved automatically, that their values are the
expected ones, and that misuses are refused with messages. A function that narrows a cursor past
its end has no automatic `f.safe`, while the copy elaborated with the seeded bug
`cursor-unchecked`, which drops a narrowing's obligation, gets one.
-/

namespace Millipede.Tests.Cursor

open Millipede Std.WP

set_option experimental.vcgen true

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

/-- The first byte of a slice, or 0. -/
mp def first (s : &[UInt8; N]) ensures result = (s.cell 0).getD default ∨ s.len = 0 : UInt8 :=
  if s.len == 0 then 0 else s[0]

/-- The byte after the first `k` bytes of `s`, read through a cursor that has advanced by `k`. -/
mp def afterSkip (s : &[UInt8; N]) (k : usize) requires k < s.len
    ensures result = (s.cell k.toNat).getD default : UInt8 := do
  let mut rest := s
  rest.advance k
  rest[0]

/-- The first byte of the part of `s` from `a` up to `b`, read by a callee through `&rest`. -/
mp def firstOfPart (s : &[UInt8; N]) (a b : usize) requires a ≤ b ∧ b ≤ s.len : UInt8 := do
  let mut part := s[a...<b]
  first (&part)

/-- The second byte of `s`, read by a callee through a part of a second cursor. -/
mp def secondOf (s : &[UInt8; N]) requires 2 ≤ s.len : UInt8 := do
  let mut rest := s
  let mut copy := rest
  first (&copy[1...<2])

/-- 1 when `s` starts with a minus sign and 0 otherwise, as the offset of a cursor that a branch
narrows. -/
mp def skipSign (s : &[UInt8; N]) : usize := do
  let mut rest := s
  if rest.len != 0 then
    if rest[0] == '-' then rest.advance 1
  rest.offset

/-- The offset and length of a cursor after the three narrowings, which are 2 and 2. -/
mp def narrowAll (s : &[UInt8; N]) requires 6 ≤ s.len : usize := do
  let mut rest := s
  rest.advance 1
  rest.truncate 4
  rest := rest[1...<3]
  rest.offset * 10 + rest.len

/-- The number of leading spaces of `s`, as the offset of a cursor that skips them. Its loop's
invariant is the cursor's bounds, which the automatic attempt supplies. -/
mp def leadSpaces (s : &[UInt8; N]) : usize := do
  let mut rest := s
  for _ in 0...<N do
    if rest.len == 0 then break
    if rest[0] != ' ' then break
    rest.advance 1
  rest.offset

/-- The length of the common prefix of `a` and `b`, with a cursor over each. -/
mp def commonPrefix (a b : &[UInt8; N]) : usize := do
  let mut x := a
  let mut y := b
  for _ in 0...<N do
    if x.len == 0 || y.len == 0 then break
    if x[0] != y[0] then break
    x.advance 1
    y.advance 1
  x.offset

/-- Sets the bytes of `s` after the first `k` to 0, through a cursor over the mutable slice. -/
mp def clearAfter (s : &mut [UInt8; N]) (k : usize) requires k ≤ s.len : Unit := do
  let mut rest := s
  rest.advance k
  for i in 0...<N do
    if i >= rest.len then break
    rest[i] := 0

end

/-! ## Values

The normal forms run on a slice of eight bytes, and give the values the cursors' meaning
predicts. -/

/-- The slice of the eight bytes `l`, padded with spaces. -/
def slots8 (l : List UInt8) : Slots UInt8 8 := Vector.ofFn fun i => some ((l ++ List.replicate 8 32)[i.val]!)

#guard (afterSkip 8 (by decide) (slots8 [1, 2, 3, 4]) 8 2).run.1 == 3
#guard (firstOfPart 8 (by decide) (slots8 [1, 2, 3, 4]) 8 3 5).run.1 == 4
#guard (secondOf 8 (by decide) (slots8 [5, 6]) 8).run.1 == 6
#guard (skipSign 8 (by decide) (slots8 [45, 1]) 8).run.1 == 1
#guard (skipSign 8 (by decide) (slots8 [1, 45]) 8).run.1 == 0
#guard (skipSign 8 (by decide) (slots8 [45]) 0).run.1 == 0
#guard (narrowAll 8 (by decide) (slots8 []) 8).run.1 == 22
#guard (leadSpaces 8 (by decide) (slots8 [32, 32, 7]) 8).run.1 == 2
#guard (leadSpaces 8 (by decide) (slots8 [32, 32, 32]) 8).run.1 == 8
#guard (leadSpaces 8 (by decide) (slots8 [32, 32, 32]) 3).run.1 == 3
#guard (commonPrefix 8 (by decide) (slots8 [1, 2, 3]) 8 (slots8 [1, 2, 4]) 8).run.1 == 2
#guard ((clearAfter 8 (by decide) (slots8 [1, 2, 3, 4]) 4 1).run.2.1.toList.map (·.getD 9)) ==
  [1, 0, 0, 0, 32, 32, 32, 32]

/-! ## Obligations

Each function above has `f.safe`. A narrowing beyond the cursor's end is not proved safe, and
neither is a read past its end that stays inside the slice under it. -/

example := @afterSkip.safe
example := @secondOf.safe
example := @skipSign.safe
example := @narrowAll.safe
example := @leadSpaces.safe
example := @commonPrefix.safe
example := @clearAfter.safe

/--
info: the obligations of `overAdvance` were not discharged automatically; prove them with `mp prove overAdvance.safe := …` (the goal is `overAdvance.SafeGoal`); left:
s.len : UInt64
k : UInt64
h : ↑k ≤ ↑s.len ∧ ↑s.len ≤ 8 ∧ ∀ (k : Nat), k < ↑s.len → s.isFull k = true
hwf : ↑k ≤ Word.max ∧ ↑s.len ≤ Word.max ∧ Data.wf s
⊢ 1 ≤ ↑(s.len - k)
-/
#guard_msgs in
mp def overAdvance (s : &[UInt8; 8]) (k : usize) requires k ≤ s.len : usize := do
  let mut rest := s
  rest.advance k
  rest.advance 1
  rest.offset

/--
info: the obligations of `readPast` were not discharged automatically; prove them with `mp prove readPast.safe := …` (the goal is `readPast.SafeGoal`); left:
⊢ False
-/
#guard_msgs in
mp def readPast (s : &[UInt8; 8]) requires 2 ≤ s.len : UInt8 := do
  let mut rest := s
  rest.truncate 1
  rest[1]

/-! With the seeded bug `cursor-unchecked`, the copy `overAdvanceBug` of `overAdvance` is proved
safe, because its narrowings carry no obligation. -/

#guard_msgs in
set_option mp.selftest.doMutant "cursor-unchecked" in
mp def overAdvanceBug (s : &[UInt8; 8]) (k : usize) requires k ≤ s.len : usize := do
  let mut rest := s
  rest.advance k
  rest.advance 1
  rest.offset

example := @overAdvanceBug.safe

/-! ## Refusals -/

/-- error: cannot assign `s` while the cursor `rest` over it is in scope: write through the cursor -/
#guard_msgs in
mp def writeRoot (s : &mut [UInt8; 8]) requires 1 ≤ s.len : Unit := do
  let mut rest := s
  s[0] := 1
  rest[0] := 2

/-- error: a cursor only narrows: assign it a part of itself, `rest := rest[a...<b]`, or use `rest.advance k` or `rest.truncate k` -/
#guard_msgs in
mp def reassign (s t : &[UInt8; 8]) : usize := do
  let mut rest := s
  rest := t
  rest.len

/-- error: a cursor only narrows: assign it a part of itself, `rest := rest[a...<b]` -/
#guard_msgs in
mp def otherPart (s t : &[UInt8; 8]) : usize := do
  let mut rest := s
  let mut other := t
  rest := other[0...<1]
  rest.len

/-- error: the bounds of the cursor `rest` change only by narrowing it -/
#guard_msgs in
mp def setBound (s : &[UInt8; 8]) : usize := do
  let mut rest := s
  rest.lo := 0
  rest.len

/-- error: the cursor `rest` is a view of a slice and has no value of its own: pass it as `&rest`, or read `rest.len` or `rest[i]` -/
#guard_msgs in
mp def asValue (s : &[UInt8; 8]) : usize := do
  let mut rest := s
  let r := rest
  r.len

end Millipede.Tests.Cursor

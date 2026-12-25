module

public import Millipede.Meta
public import Millipede.Compile.Borrow

open Millipede

/-!
# Tests of slices and readers

A slice of a parameter, of an array and of another slice is read, measured and passed to a
function; an exclusive slice is written in place, through an index and through a loop over its
elements, and a caller passes all of one or a part of an array, which the callee's final value
replaces. A reader parameter is consumed with `takeSlice`, `dropBack`, `takeReader`, `restSlice`
and an index, and a contract names the window or remaining elements `r.bytes` a call gives back.
`mp def` proves each function's `denote_eq`, which the file checks with `safe` for all but
`clearAll` and `word`. The reader parsers across two modules are
`Millipede/Examples/Features/ReaderA.lean` and `ReaderB.lean`.

The suite has caught a seeded bug: when the proof of `denote_eq` took the cell that a loop's body
writes through a slice to be the slice's own cell rather than its array's, `clear` was not proved.
Each refusal below is a seeded breach of a rule; deleting its check from `Meta/Slice.lean`,
`Meta/Check.lean` or `Meta/Command.lean` makes its `#guard_msgs` fail, and an index past the end
of a slice or a reader narrowed past its end leaves the specification unproved. The borrow
checker's refusal of `writeWhileLent` is checked by the `example` after it.
-/

set_option experimental.vcgen true

private theorem replicateSuccAppend {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    calc x :: List.replicate (k + 1) x
      _ = x :: (List.replicate k x ++ [x]) := by rw [ih]
      _ = List.replicate (k + 1) x ++ [x] := by simp [List.replicate_succ]

private theorem natRangeLength (n : Nat) :
    ({ lo := 0, hi := n } : Range Nat).toList.length = n := by
  simp [Range.toList]

private theorem sliceRangeLength (n : Nat) :
    ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

private theorem sliceElemToList (s : Slice UInt8) (i : Nat) (h : i < s.len) :
    s.toVector[i] = s.toList[i] := by
  simp [Slice.toVector]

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

public mp def word (c : &mut Reader UInt8) requires 3 ≤ c.hi - c.lo : UInt64 := do
  let w := c.takeSlice 2
  c.dropBack 0
  let r := c.restSlice
  w[0].toUInt64 +% w[1].toUInt64 +% c[0].toUInt64 *% 0 +% r.len.toUInt64

#check (word.denote_eq : word.DenoteEq)

mp def skipOne (c : &mut Reader UInt8) requires 1 ≤ c.hi - c.lo
    ensures c'.lo = c.lo + 1 ∧ c'.hi = c.hi : Unit := do
  c.advance 1

#check (skipOne.contract : skipOne.Contract)

set_option mp.autoProve false in
mp def advanceBytes (r : &mut Reader UInt8) (n : usize) requires n ≤ r.len
    ensures r'.bytes = r.bytes.drop n : Unit :=
  r.advance n

mp prove advanceBytes by
  mp_vcgen
  all_goals simp only [advanceBytes.Pre, advanceBytes.Post] at *
  all_goals mp_norm
  all_goals grind

#check (advanceBytes.denote_eq : advanceBytes.DenoteEq)
#check (advanceBytes.contract : advanceBytes.Contract)

mp def dropBackBytes (r : &mut Reader UInt8) (n : usize) requires n ≤ r.len
    ensures r'.bytes = r.bytes.take (r.len - n) : Unit :=
  r.dropBack n

#check (dropBackBytes.denote_eq : dropBackBytes.DenoteEq)
#check (dropBackBytes.contract : dropBackBytes.Contract)

set_option mp.autoProve false in
mp def advanceLoopBytes (r : &mut Reader UInt8) (n : usize) requires n ≤ r.len ∧ n ≤ 16
    ensures r'.bytes = r.bytes.drop n : Unit := do
  for _ in 0...<min n 16 invariant pref _ =>
      r'.lo = r.lo + min pref.length n ∧ r'.hi = r.hi ∧
      r'.bytes = r.bytes.drop (min pref.length n) do
    r.advance 1

mp prove advanceLoopBytes by
  mp_vcgen
  all_goals try have := Range.split_eq hsplit
  all_goals simp only [natRangeLength, advanceLoopBytes.Pre, advanceLoopBytes.Post] at *
  all_goals mp_norm
  all_goals grind [advanceLoopBytes.Pre, advanceLoopBytes.Post]

#check (advanceLoopBytes.denote_eq : advanceLoopBytes.DenoteEq)
#check (advanceLoopBytes.contract : advanceLoopBytes.Contract)

set_option mp.autoProve false in
mp def takeReaderSkip (r : &mut Reader UInt8) requires 4 ≤ r.len
    ensures r'.bytes = r.bytes.drop 3 : UInt8 := do
  let mut sub := r.takeReader 3
  let head := sub[0]
  skipOne (&mut sub)
  let tail := sub.restSlice
  head +% tail[0]

mp prove takeReaderSkip by
  mp_vcgen
  all_goals simp only [takeReaderSkip.Pre, takeReaderSkip.Post] at *
  all_goals mp_norm
  all_goals grind [takeReaderSkip.Pre, takeReaderSkip.Post, skipOne.Pre, skipOne.Post]

#check (takeReaderSkip.denote_eq : takeReaderSkip.DenoteEq)
#check (takeReaderSkip.safe : takeReaderSkip.SafeGoal)
#check (takeReaderSkip.contract : takeReaderSkip.Contract)

set_option mp.autoProve false in
mp def nestedTakeReader (r : &mut Reader UInt8) requires 6 ≤ r.len
    ensures r'.bytes = r.bytes.drop 5 : UInt8 := do
  let mut outer := r.takeReader 5
  outer.advance 1
  let mut inner := outer.takeReader 3
  skipOne (&mut inner)
  let rem := inner.takeSlice 1
  outer.peek +% inner.peek +% rem[0]

mp prove nestedTakeReader by
  mp_vcgen
  all_goals simp only [nestedTakeReader.Pre, nestedTakeReader.Post] at *
  all_goals mp_norm
  all_goals grind [nestedTakeReader.Pre, nestedTakeReader.Post, skipOne.Pre, skipOne.Post]

#check (nestedTakeReader.denote_eq : nestedTakeReader.DenoteEq)
#check (nestedTakeReader.safe : nestedTakeReader.SafeGoal)
#check (nestedTakeReader.contract : nestedTakeReader.Contract)

/-! ## Refusals -/

-- an index past the end of a slice of an array is an obligation that fails
#guard_msgs (drop warning) in
public mp def pastEnd (a : Arr UInt64 4) : UInt64 := do
  let s := &a[1...<3]
  s[2]

/-- error: Unknown constant `MetaSlice.pastEnd.spec` -/
#guard_msgs in
#check pastEnd.spec

-- a reader narrows only by as much as it holds
#guard_msgs (drop warning) in
public mp def overrun (c : &mut Reader UInt8) : Unit := do
  c.advance 1

/-- error: Unknown constant `MetaSlice.overrun.spec` -/
#guard_msgs in
#check overrun.spec

/-- error: a reader only narrows, with `advance`, `dropBack`, `takeSlice` and `takeReader` -/
#guard_msgs in
mp def widen (c : &mut Reader UInt8) (d : &mut Reader UInt8) : Unit := do
  c := d

/-- error: a reader narrows, so it is bound by `let mut` -/
#guard_msgs in
mp def unboundReader (r : &mut Reader UInt8) requires 2 ≤ r.len : Unit := do
  let sub := r.takeReader 1
  let _ := sub.len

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

-- a slice loop and a reader-rest slice loop are both costed linearly in the slice's length
mp def totalRest (s : &[UInt64]) requires 1 ≤ s.len : UInt64 := do
  let mut c := s.reader
  c.advance 1
  let body := c.restSlice
  let mut acc : UInt64 := 0
  for x in body do
    acc := acc +% x
  acc

#check (totalRest.denote_eq : totalRest.DenoteEq)
#check (totalRest.safe : totalRest.SafeGoal)

example : total.core.sized.perArg = [4] := by with_unfolding_all decide
example : totalRest.core.sized.perArg = [4] := by with_unfolding_all decide

end MetaSlice

/-! ### MetaWriter -/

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

mp def stickyLend (w : &mut StickyWriter UInt8) ensures w'.ok = w.ok : Unit := do
  if w.len ≥ 2 then
    putTwo (&mut w) 1 2

#check (stickyLend.contract : stickyLend.Contract)

mp def stickyFinish (out : &mut [UInt8]) ensures result ≤ out.len : usize := do
  let mut w := out.stickyWriter
  stickyLend (&mut w)
  match w.finish with
  | ok n => n
  | err _ => 0

#check (stickyFinish.denote_eq : stickyFinish.DenoteEq)
#check (stickyFinish.contract : stickyFinish.Contract)

attribute [local grind =] UInt8.ofNat_toNat in
mp def putTwoBytes (w : &mut Writer UInt8) (a b : UInt8) requires w.pos + 2 ≤ w.end
    ensures w'.bytes = w.bytes ++ [UInt8.ofNat a, UInt8.ofNat b] : Unit := do
  w.put a
  w.put b

#check (putTwoBytes.denote_eq : putTwoBytes.DenoteEq)
#check (putTwoBytes.safe : putTwoBytes.SafeGoal)
#check (putTwoBytes.contract : putTwoBytes.Contract)

mp def putFourBytes (w : &mut Writer UInt8) (a b : UInt8) requires w.pos + 4 ≤ w.end
    ensures w'.bytes = w.bytes ++ [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat b, UInt8.ofNat a] :
    Unit := do
  putTwoBytes (&mut w) a b
  putTwoBytes (&mut w) b a

#check (putFourBytes.denote_eq : putFourBytes.DenoteEq)
#check (putFourBytes.contract : putFourBytes.Contract)

set_option mp.autoProve false in
mp def putBytesLoop (w : &mut Writer UInt8) (b : UInt8) requires w.pos + 4 ≤ w.end
    ensures w'.bytes = w.bytes ++ [UInt8.ofNat b, UInt8.ofNat b, UInt8.ofNat b, UInt8.ofNat b] :
    Unit := do
  for _ in 0...<4 invariant pref _ =>
      w'.bytes = w.bytes ++ List.replicate pref.length b ∧ w'.end = w.end do
    w.put b

mp prove putBytesLoop by
  mp_vcgen
  all_goals try have := Range.split_eq hsplit
  all_goals try simp only [natRangeLength, putBytesLoop.Pre, putBytesLoop.Post,
    List.length_append, List.length_singleton, replicateSuccAppend,
    UInt8.ofNat_toNat] at *
  all_goals grind [putBytesLoop.Pre, putBytesLoop.Post]

#check (putBytesLoop.denote_eq : putBytesLoop.DenoteEq)
#check (putBytesLoop.contract : putBytesLoop.Contract)

set_option mp.autoProve false in
mp def putSliceBytes (w : &mut Writer UInt8) (src : &[UInt8]) requires w.pos + src.len ≤ w.end
    ensures w'.bytes = w.bytes ++ src.toList : Unit := do
  for b in src invariant pref _ => w'.lo = w.lo + pref.length ∧ w'.hi = w.hi ∧
      w'.bytes = w.bytes ++ src.toList.take pref.length do
    w.put b

mp prove putSliceBytes by
  mp_vcgen
  all_goals try have := Range.split_usize hsplit
  all_goals try simp only [natRangeLength, sliceElemToList] at *
  all_goals grind [putSliceBytes.Pre, putSliceBytes.Post, List.take_succ_eq_append_getElem]

#check (putSliceBytes.denote_eq : putSliceBytes.DenoteEq)
#check (putSliceBytes.contract : putSliceBytes.Contract)

mp def stickyBytesLend (w : &mut StickyWriter UInt8) (a b : UInt8) requires w.len ≥ 2
    ensures w'.ok = w.ok ∧ w'.bytes = w.bytes ++ [UInt8.ofNat a, UInt8.ofNat b] : Unit := do
  putTwoBytes (&mut w) a b

#check (stickyBytesLend.denote_eq : stickyBytesLend.DenoteEq)
#check (stickyBytesLend.contract : stickyBytesLend.Contract)

mp def localWriterLoopBytes (out : &mut [UInt8]) (b : UInt8) requires 2 ≤ out.len
    ensures result = 2 : usize := do
  let mut w := out.writer
  for _ in 0...<2 invariant pref _ =>
      w'.bytes = w.bytes ++ List.replicate pref.length b ∧ w'.end = out.len do
    w.put b
  w.pos

#check (localWriterLoopBytes.denote_eq : localWriterLoopBytes.DenoteEq)
#check (localWriterLoopBytes.contract : localWriterLoopBytes.Contract)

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

/-- error: a writer has `len`, `pos`, `end` and `put` -/
#guard_msgs in
mp def frameWriter (w : &mut Writer UInt8) requires 1 ≤ w.len : Unit := do
  let mut sub := w.takeReader 1
  let _ := sub.len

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

-- a reader function used only to check the writer-as-reader refusal without importing `MetaSlice`
mp def takeReader (c : &mut Reader UInt8) : Unit := c.advance 0

/-- error: this parameter takes a reader, and `w` is a writer -/
#guard_msgs in
mp def writerAsReader (out : &mut [UInt8]) requires 3 ≤ out.len : Unit := do
  let mut w := out.writer
  takeReader (&mut w)

/-- error: this parameter takes a writer, and `c` is a reader -/
#guard_msgs in
mp def readerAsWriter (s : &[UInt8]) requires 2 ≤ s.len : Unit := do
  let mut c := s.reader
  putTwo (&mut c) 1 2

/-- error: this parameter takes a sticky writer, and `w` is a writer -/
#guard_msgs in
mp def writerAsSticky (out : &mut [UInt8]) : Unit := do
  let mut w := out.writer
  stickyLend (&mut w)

/-- error: the flag of a sticky writer is cleared only by `put` -/
#guard_msgs in
mp def raiseFlag (w : &mut StickyWriter UInt8) : Unit := do
  w_ok := true

/-- error: a sticky writer's `put` calls `Millipede.Lib.Writer.stickyPut`; import `Millipede.Lib.Writer` -/
#guard_msgs in
mp def stickyWithoutLib (w : &mut StickyWriter UInt8) : Unit := do
  w.put 1

end MetaWriter

namespace MetaStructSlice

public structure Buf where
  tag : UInt64
  data : Arr UInt64 4
  other : Arr UInt64 4
  deriving Data

public structure Outer where
  inner : Buf
  extra : UInt64
  deriving Data

mp def twoSlices (a : &mut [UInt64]) (b : &mut [UInt64])
    requires 0 < a.len ∧ 0 < b.len : Unit := do
  a[0] := 1
  b[0] := 2

mp def readFieldSlice (b : Buf) : UInt64 := MetaSlice.first (&b.data[1...<3])
#check (readFieldSlice.denote_eq : readFieldSlice.DenoteEq)
#check (readFieldSlice.safe : readFieldSlice.SafeGoal)

mp def readRefFieldSlice (b : &Buf) : UInt64 := MetaSlice.first (&b.data[1...<3])
#check (readRefFieldSlice.denote_eq : readRefFieldSlice.DenoteEq)
#check (readRefFieldSlice.safe : readRefFieldSlice.SafeGoal)

mp def writeLocalFieldSlice : UInt64 := do
  let mut b : Buf := Buf.mk 0 (.replicate 4 0) (.replicate 4 0)
  MetaSlice.setFirst (&mut b.data[1...<3]) 7
  b.data[1]
#check (writeLocalFieldSlice.denote_eq : writeLocalFieldSlice.DenoteEq)
#check (writeLocalFieldSlice.safe : writeLocalFieldSlice.SafeGoal)

mp def writeRefFieldSlice (b : &mut Buf) : Unit := MetaSlice.setFirst (&mut b.data[1...<3]) 7
#check (writeRefFieldSlice.denote_eq : writeRefFieldSlice.DenoteEq)
#check (writeRefFieldSlice.safe : writeRefFieldSlice.SafeGoal)

mp def writeNestedFieldSlice (o : &mut Outer) : Unit :=
  MetaSlice.setFirst (&mut o.inner.data[1...<3]) 7
#check (writeNestedFieldSlice.denote_eq : writeNestedFieldSlice.DenoteEq)
#check (writeNestedFieldSlice.safe : writeNestedFieldSlice.SafeGoal)

mp def writeDisjointFields (b : &mut Buf) : Unit :=
  twoSlices (&mut b.data[0...<2]) (&mut b.other[0...<2])
#check (writeDisjointFields.denote_eq : writeDisjointFields.DenoteEq)
#check (writeDisjointFields.safe : writeDisjointFields.SafeGoal)

mp def readLocalLetFieldSlice (b : Buf) : UInt64 := do
  let s := &b.data[1...<3]
  s[1]
#check (readLocalLetFieldSlice.denote_eq : readLocalLetFieldSlice.DenoteEq)
#check (readLocalLetFieldSlice.safe : readLocalLetFieldSlice.SafeGoal)

mp def wholeFieldSlice (b : Buf) : UInt64 := MetaSlice.first (&b.data)
#check (wholeFieldSlice.denote_eq : wholeFieldSlice.DenoteEq)
#check (wholeFieldSlice.safe : wholeFieldSlice.SafeGoal)

mp def wholeMutFieldSlice (b : &mut Buf) : Unit := MetaSlice.setFirst (&mut b.data) 9
#check (wholeMutFieldSlice.denote_eq : wholeMutFieldSlice.DenoteEq)
#check (wholeMutFieldSlice.safe : wholeMutFieldSlice.SafeGoal)

mp def loopFieldSlice (b : &mut Buf) : Unit := do
  for x in &mut b.data do
    x := 0
#check (loopFieldSlice.denote_eq : loopFieldSlice.DenoteEq)
#check (loopFieldSlice.safe : loopFieldSlice.SafeGoal)

set_option mp.constantTime true in
mp def ctFieldSlice (b : &mut Buf) (secret idx : UInt64) : UInt64 := do
  b.tag := secret
  MetaSlice.setFirst (&mut b.data[1...<3]) 7
  let s := &b.data[0...<2]
  s[0] +% idx *% 0
#check (ctFieldSlice.denote_eq : ctFieldSlice.DenoteEq)

-- Negative: slice past end of struct field fails VC
set_option mp.autoProve false in
public mp def overrunFieldSlice (b : Buf) : UInt64 := MetaSlice.first (&b.data[2...<5])
/-- error: Unknown constant `MetaStructSlice.overrunFieldSlice.safe` -/
#guard_msgs in
#check (overrunFieldSlice.safe : overrunFieldSlice.SafeGoal)

-- Negative: mutable slice of immutable struct
/-- error: `b` is not mutable; declare it with `let mut` -/
#guard_msgs in
mp def mutSliceImmutableStruct (b : Buf) : Unit :=
  MetaSlice.setFirst (&mut b.data[0...<2]) 1

-- Negative: mutable slice through shared borrow alias
/--
error: `r` names a place through a shared borrow, through which nothing is written; borrow it with `&mut` to write it
-/
#guard_msgs in
mp def mutSliceSharedAlias : Unit := do
  let mut b : Buf := Buf.mk 0 (.replicate 4 0) (.replicate 4 0)
  let r := &b
  MetaSlice.setFirst (&mut r.data[0...<2]) 1

-- Negative: mutating struct field while field slice is live (refused by Core's borrow checker)
mp def mutateWhileFieldSliced : UInt64 := do
  let mut b : Buf := Buf.mk 0 (.replicate 4 1) (.replicate 4 0)
  let s := &b.data[0...<2]
  b.data[0] := 9
  s[0]
example : (Borrow.fn .w64 mutateWhileFieldSliced.core).toBool = false := by with_unfolding_all decide

-- Negative: two mutable slices of the same struct field passed to one call (refused by Core's borrow checker)
mp def twoSameFieldSlices (b : &mut Buf) : Unit :=
  twoSlices (&mut b.data[0...<2]) (&mut b.data[2...<4])
example : (Borrow.fn .w64 twoSameFieldSlices.core).toBool = false := by with_unfolding_all decide

end MetaStructSlice

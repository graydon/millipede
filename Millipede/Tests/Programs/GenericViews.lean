module

public import Millipede.Lib.Writer

/-!
# Tests of views lent to instances of generic functions

A caller lends an instance of a generic function a shared slice, an exclusive slice, a writer, a
sticky writer or a cursor as it lends them to any other function, and the call binds the type
parameter through the slice's elements. Each caller below is checked, and its `denote_eq`,
`safe` and `contract` are proved by `mp def`, which `#guard_msgs` checks: a caller whose body had
no typed term would be refused with "a typed term does not view an instance", and a caller of a
writer's instance whose contract did not follow from the callee's would warn that its
specification is not proved.

- `firstOr` takes a shared slice and `fill` an exclusive one, and `useFirst`, `useWhole`,
  `useExclusive` and `useFill` lend them slices of arrays, a whole array and an exclusive slice.
- `putAll` writes a slice of any element type through a writer, and `usePut` lends it a writer of
  words, whose contract reads each word as its number while `putAll`'s reads it as itself.
- `putArr` lends its own writer and a slice of its array to `putAll`, so one generic function
  lends views to another at its own type parameter, and `usePutArr` calls it at bytes.
- `takeOne` reads one element from a cursor, and `useTake` lends it a cursor over bytes.
- `putSome` writes the elements of an array of any length through a sticky writer of bytes, and
  `usePutSome` lends it a sticky writer at two lengths.

Restoring the refusal "a typed term does not view an instance" in `calleeEntry` of
`Meta/Translate.lean` makes the callers of `fill`, `putAll`, `putArr`, `takeOne` and `putSome`
fail, and removing the case of slices from `matchParams` in `Meta/Generic.lean` makes the callers
that lend a slice, a writer or a cursor fail to bind `T`.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Programs.GenericViews
open Millipede

-- the type of the elements
variable {T : Type}
-- the length of an array
variable {n : Nat}

mp def firstOr (s : &[T]) (d : &T) ensures s.len = 0 → result = d : T := do
  if s.len == 0 then return d
  s[0]

mp def fill (s : &mut [T]) (x : &T) : Unit := do
  for y in &mut s do
    y := x

mp def putAll (w : &mut Writer T) (src : &[T]) requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList : Unit := do
  for x in src do
    w.put x

/-- A loop over the positions of a slice of `n` elements runs `n` times. -/
theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

/-- An element of a slice read in the body is the element of its list. -/
theorem getElem_toVector {α : Type} (s : Slice α) (i : Nat) (h : i < s.len) :
    s.toVector[i] = s.toList[i] := by
  simp [Slice.toVector]

mp prove putAll by
  intro T w_data w src
  vcgen [putAll, putAll.Pre, putAll.Post] invariants
    · fun pref _ (s : Option Empty × Arr T w_data.len × Window w.lo w.hi) =>
        s.2.2.lo = w.lo + pref.length ∧ s.2.2.hi = w.hi ∧
        written s.2.1.toList s.2.2.lo = written w_data.toList w.lo ++ src.toList.take pref.length
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [range_length, getElem_toVector] at *
  all_goals grind [putAll.Pre, putAll.Post, List.take_succ_eq_append_getElem]

mp def putArr (w : &mut Writer T) (a : &(Arr T n)) requires w.pos + n ≤ w.end ∧ n ≤ sizeMax
    ensures w'.written = w.written ++ a.toList : Unit := do
  putAll (&mut w) (&a[0...<n])

mp def takeOne (c : &mut Cursor T) (d : &T) : T := do
  if c.len == 0 then return d
  let x := c.peek
  c.advance 1
  x

mp def putSome (w : &mut Sticky UInt8) (a : &(Arr UInt8 n)) : Unit := do
  for x in a do
    w.put x

#guard_msgs in
mp def useFirst (a : &(Arr UInt64 4)) : UInt64 := do
  firstOr (&a[1...<3]) (&a[0])

#guard_msgs in
mp def useWhole (a : &(Arr UInt8 4)) : UInt8 := do
  let d : UInt8 := 0
  firstOr (&a) (&d)

#guard_msgs in
mp def useExclusive (s : &mut [UInt64]) (d : &UInt64) : UInt64 := do
  firstOr s (&d)

#guard_msgs in
mp def useFill(a : &mut (Arr UInt64 4)) (x : &UInt64) : Unit := do
  fill (&mut a[0...<2]) (&x)

#guard_msgs in
mp def usePut (w : &mut Writer UInt64) (src : &[UInt64]) requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList.map UInt64.toNat : Unit := do
  putAll (&mut w) src

#guard_msgs in
mp def usePutArr (out : &mut (Arr UInt8 8)) (a : &(Arr UInt8 3))
    ensures written (out'.toList.map UInt8.toNat) 6 = (a.toList ++ a.toList).map UInt8.toNat :
    Unit := do
  let mut w := out.writer
  putArr (&mut w) (&a)
  putArr (&mut w) (&a)

#guard_msgs in
mp def useTake (c : &mut Cursor UInt8) : UInt8 := do
  let d : UInt8 := 0
  takeOne (&mut c) (&d)

#guard_msgs in
mp def usePutSome (out : &mut [UInt8]) (a : &(Arr UInt8 2)) (b : &(Arr UInt8 5)) :
    Result Unit usize := do
  let mut w := out.sticky
  putSome (&mut w) (&a)
  putSome (&mut w) (&b)
  w.finish

-- the Core theorems of the callers of instances are proved
#check (useFill.safe : useFill.SafeGoal)
#check (usePutArr.contract : usePutArr.Contract)
#check (useTake.denote_eq : useTake.DenoteEq)
#check (usePutSome.safe : usePutSome.SafeGoal)

-- a slice of elements of another type does not bind the parameter twice
/--
error: this argument has type &[UInt64], which does not fit the parameter type &[T] of `Millipede.Tests.Programs.GenericViews.putAll`
-/
#guard_msgs in
mp def mixed (w : &mut Writer UInt8) (src : &[UInt64]) : Unit := do
  putAll (&mut w) src

end Millipede.Tests.Programs.GenericViews

module

public import Millipede.Tests.MetaPlaceA
open Millipede

/-!
# Place aliases from another module

This module uses the accessors of `Millipede/Tests/MetaPlaceA.lean` through the records that
module publishes, and holds the refusals: a use out of an accessor's precondition, an accessor
whose reference would outlive its call, a write through a shared element, an element named
outside its loop, and an accessor's precondition in a function with no normal form to test it.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.PlaceUse

open Millipede.Tests.Place

mp def touch (p : &mut Pool) : Unit := do
  low (&mut p) 3 := 7
  count (&mut p) := cell (&mut p) 3 +% 1

mp def bumpCount (p : &mut Pool) : Unit := do
  incr (&mut (count (&mut p)))

mp def total (p : &Pool) : UInt64 := do
  let mut s : UInt64 := 0
  for x in &p.cells do
    s := s +% x
  return s

end Millipede.Tests.PlaceUse

open Millipede.Tests.Place Millipede.Tests.PlaceUse

#check (touch.safe : touch.SafeGoal)
#check (touch.denote_eq : touch.DenoteEq)
#check (total.safe : total.SafeGoal)
#check (bumpCount.denote_eq : bumpCount.DenoteEq)

example : runCore touch.core [.agg [counting, .u64 0]] =
    some ⟨.unit, [.agg [.agg ([0, 1, 2, 7, 4, 5, 6, 7].map (.u64 ·)), .u64 8]], []⟩ := by
  with_unfolding_all decide
example : runCore total.core [.agg [counting, .u64 0]] = some ⟨.u64 28, [], []⟩ := by
  with_unfolding_all decide

namespace Millipede.Tests.PlaceUse

-- the index is in range, but the precondition of `low` fails
#guard_msgs (drop warning) in
mp def outside (p : &mut Pool) : Unit := do
  low (&mut p) 5 := 0

/-- error: Unknown constant `Millipede.Tests.PlaceUse.outside.spec` -/
#guard_msgs in
#check outside.spec

/--
error: the place of an accessor is a part of a reference parameter; `p` is passed by value, so a reference to it would outlive the call
-/
#guard_msgs in
mp def inline leak (p : Pool) : &UInt64 := &p.count

/-- error: the body of an accessor is the place it names, `&mut p` or `&p` -/
#guard_msgs in
mp def inline leakLocal (p : &mut Pool) : &mut UInt64 := do
  let mut t := p.count
  &mut t

/--
error: a function whose result is a reference is an accessor, whose place its module's interface publishes; mark it `inline`
-/
#guard_msgs in
mp def leakCall (p : &mut Pool) : &mut UInt64 := &mut p.count

/--
error: `x` is an element of a loop over a shared array, through which nothing is written; loop over `&mut` the array to write it
-/
#guard_msgs in
mp def readOnly (a : &mut (Arr UInt64 8)) : Unit := do
  for x in a do
    x := 0

/--
error: Unknown identifier `x`
---
error: unknown variable `x`
-/
#guard_msgs in
mp def afterLoop (a : &mut (Arr UInt64 8)) : UInt64 := do
  for x in &mut a do
    x := 0
  return x

mp extern syscall 60 quit (status : UInt64) : UInt64

/--
error: `Millipede.Tests.PlaceUse.lowThenQuit` calls an extern and has no `ensures`, so it has no normal form to test the precondition of an accessor it uses; give it an `ensures` clause
-/
#guard_msgs in
mp def lowThenQuit (p : &mut Pool) : Unit := do
  low (&mut p) 1 := 0
  let _ := quit 0

end Millipede.Tests.PlaceUse

end

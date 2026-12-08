module

public import Millipede.Tests.MetaPlaceA
open Millipede

/-!
# Place aliases from another module

This module uses the accessors of `Millipede/Tests/MetaPlaceA.lean` through the records that
module publishes, and holds the refusals: a use out of an accessor's precondition, an accessor
whose reference would outlive its call, a write through a shared element, an element named
outside its loop, and an accessor's precondition in a function with no normal form to test it.
`lowThenQuit`'s trace shows that its precondition reads the place an argument borrows: when typed
terms refused such a precondition, `lowThenQuit` had no normal form and its `#guard_msgs` failed.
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

-- a typed term gives a function that calls an extern a normal form, which tests the precondition
/--
trace: [mp.translate] Millipede.Tests.PlaceUse.lowThenQuit: the normal form fun __mp_ctx __mp_world p =>
      if low.Pre p 1 then do
        let a' ← Op.set p.cells 1 0
        have p : Pool := { cells := a', count := p.count }
        let r ←
          Effect.call __mp_ctx (Core.Callee.syscall 60) quit.sig [Data.toVal 0] __mp_world fun b => (Data.toVal b, [])
        pure ((), p, r.snd)
      else throw ()
-/
#guard_msgs in
set_option trace.mp.translate true in
mp def lowThenQuit (p : &mut Pool) : Unit := do
  low (&mut p) 1 := 0
  let _ := quit 0

-- a slice parameter, which no typed term covers, leaves the function without a normal form
/--
error: `Millipede.Tests.PlaceUse.lowThenQuitSlice` calls an extern and has no `ensures`, so it has no normal form to test the precondition of an accessor it uses; give it an `ensures` clause
-/
#guard_msgs in
mp def lowThenQuitSlice (p : &mut Pool) (s : &[UInt64]) : Unit := do
  low (&mut p) 1 := 0
  let _ := quit 0

end Millipede.Tests.PlaceUse

end

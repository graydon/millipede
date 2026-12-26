module

public import Millipede.Tests.MetaPlaceA
open Millipede

/-!
# Place aliases from another module

This module uses the accessors of `Millipede/Tests/MetaPlaceA.lean` through the records that
module publishes, and holds the refusals: a use out of an accessor's precondition, an accessor
whose reference would outlive its call, a write through a shared element and an element named
outside its loop.
`lowThenQuit`'s trace shows that its precondition reads the place an argument borrows: when typed
terms refused such a precondition, `lowThenQuit` had no normal form and its `#guard_msgs` failed.
-/

set_option experimental.vcgen true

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
public mp def outside (p : &mut Pool) : Unit := do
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
public mp def lowThenQuit (p : &mut Pool) : Unit := do
  low (&mut p) 1 := 0
  let _ := quit 0

-- a slice parameter beside the reference leaves the precondition tested in the normal form
mp def lowThenQuitSlice (p : &mut Pool) (s : &[UInt64]) : Unit := do
  low (&mut p) 1 := 0
  let _ := quit 0

#check (lowThenQuitSlice.denote_eq : lowThenQuitSlice.DenoteEq)

/-! ## Loops without an `invariant` clause in `keeps` proofs -/

public structure Tally where
  val : UInt64
  deriving Data

mp def Tally.raise (m : &mut Tally) (v : UInt64)
    ensures m.val.toNat ≤ m'.val.toNat ∧ v ≤ m'.val.toNat : Unit := do
  if m.val < v then
    m.val := v

mp guard Tally ops [Tally.raise] rel fun a b => a.val.toNat ≤ b.val.toNat

public structure Cursor where
  hits : Tally
  pos : UInt64
  deriving Data

mp guard Cursor

mp def checkPos (p : UInt64) requires p ≤ 8 ensures True : Unit := do
  let _ := quit p

mp def checkTally5 (t : &mut Tally) requires 5 ≤ t.val.toNat ensures True : Unit := do
  let _ := quit t.val

-- positive: `c.pos` is not mutated in the loop, so `requires c.pos ≤ 8` holds across iterations
mp def loopUnmutatedField (c : &mut Cursor) requires c.pos ≤ 8 ensures True : Unit := do
  for _ in 0...<4 do
    Tally.raise (&mut c.hits) (quit 0)
    checkPos c.pos

#check (loopUnmutatedField.keeps)
#check (loopUnmutatedField.spec)

-- positive: `c.pos ≤ 8` established by a branch before the loop is kept for the unmutated field
#guard_msgs (drop warning) in
mp def loopPriorIf (c : &mut Cursor) ensures True : Unit := do
  if c.pos ≤ 8 then
    for _ in 0...<4 do
      Tally.raise (&mut c.hits) (quit 0)
      checkPos c.pos

#check (loopPriorIf.keeps)

-- positive: `5 ≤ t.val.toNat` established before the loop is kept by `Guarded.rel` from loop entry
#guard_msgs (drop warning) in
mp def loopPriorCall (t : &mut Tally) ensures True : Unit := do
  Tally.raise (&mut t) 5
  for _ in 0...<4 do
    Tally.raise (&mut t) (quit 0)
    checkTally5 (&mut t)

#check (loopPriorCall.keeps)

-- negative: `c.pos` IS mutated in the loop, so `c.pos ≤ 8` must not be carried without an invariant
#guard_msgs (drop error, drop warning) in
public mp def loopMutatedField (c : &mut Cursor) requires c.pos ≤ 8 ensures True : Unit := do
  for _ in 0...<4 do
    c.pos := c.pos +% 1
    checkPos c.pos

/-- error: Unknown constant `Millipede.Tests.PlaceUse.loopMutatedField.keeps` -/
#guard_msgs in
#check loopMutatedField.keeps

end Millipede.Tests.PlaceUse


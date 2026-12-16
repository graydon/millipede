module

public import Millipede.Meta
public import Millipede.Tests.Meta
open Millipede

/-!
# Place aliases: accessors and loops over elements

This module declares three accessors and uses them, with loops over the elements of an array, and
`Millipede/Tests/MetaPlace.lean` uses the accessors from another module. `count` names a field of
a record, `cell` an element of the record's array, whose precondition keeps the index in range, and
`low` an element of the array's first half, whose precondition says more than the index needs.
`bump` writes through both, `sum` reads each element of an array through a loop over its elements,
and `bumpAll` writes each one. The Core terms are run on values, and the module ends with
`mp unit`, so the stages after the elaborator take the expanded places as they take any others.

The suite catches two seeded bugs, which were checked by hand. When `useAccessor` leaves out the
`require` statement, `outside` in `MetaPlace.lean` is proved, and the `#guard_msgs` of its
`#check outside.spec` fails. When `elemLoop` binds the element to `a[0]` instead of `a[i]`, the
run of `bumpAll.core` gives a different array and its `example` fails.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Place

/-- A record of eight words and a count. -/
public structure Pool where
  /-- the words -/
  cells : Arr UInt64 8
  /-- how many words were bumped -/
  count : UInt64
  deriving Data

public mp def inline count (p : &mut Pool) : &mut UInt64 := &mut p.count

public mp def inline cell (p : &mut Pool) (k : usize) requires k < 8 : &mut UInt64 := &mut p.cells[k]

public mp def inline low (p : &mut Pool) (k : usize) requires k < 4 : &mut UInt64 := &mut p.cells[k]

public mp def incr (x : &mut UInt64) : Unit := do
  x := x +% 1

mp def bump (p : &mut Pool) (k : usize) requires k < 8
    ensures p'.count = p.count + 1 : Unit := do
  cell (&mut p) k := cell (&mut p) k +% 1
  count (&mut p) := count (&mut p) +% 1

mp def sum (a : &(Arr UInt64 8)) : UInt64 := do
  let mut s : UInt64 := 0
  for x in a do
    s := s +% x
  return s

mp def bumpAll (a : &mut (Arr UInt64 8)) : Unit := do
  for x in &mut a do
    x := x +% 1

end Millipede.Tests.Place

open Millipede.Tests.Place

#check (bump.safe : bump.SafeGoal)
#check (bump.contract : bump.Contract)
#check (bump.denote_eq : bump.DenoteEq)
#check (sum.safe : sum.SafeGoal)
#check (bumpAll.safe : bumpAll.SafeGoal)
#check (bumpAll.denote_eq : bumpAll.DenoteEq)

/-- The words `0, 1, …, 7` as a Core array. -/
@[expose] public def counting : Core.Val := .agg ((List.range 8).map (.u64 ·))

-- the uses are the places they name
example : runCore bump.core [.agg [counting, .u64 5], .usize 2] =
    some ⟨.unit, [.agg [.agg ([0, 1, 3, 3, 4, 5, 6, 7].map (.u64 ·)), .u64 6]], []⟩ := by
  with_unfolding_all decide
example : runCore sum.core [counting] = some ⟨.u64 28, [], []⟩ := by with_unfolding_all decide
example : runCore bumpAll.core [counting] =
    some ⟨.unit, [.agg ((List.range 8).map (.u64 <| · + 1))], []⟩ := by
  with_unfolding_all decide

mp unit


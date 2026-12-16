module

public import Millipede.Meta
public import Millipede.Tests.Meta
open Millipede

/-!
# Ghost data: the types and the functions that build and use them

This module declares three types with ghost data and the functions over them, and
`Millipede/Tests/Ghost.lean` calls them from another module. `Idx8` is an index that is below 8,
`Buf` a buffer whose length is at most its capacity, which is at most the length of its array, and
`NonZero` a refinement type of the words that are not zero. Every function's obligations are
proved by `mp def` alone: the index of `pick` and of `peek` is in range because of the invariant
of `Idx8` and of `Buf`, `push` keeps `Buf`'s invariant because of its precondition, and the
divisor of `divBy` is not zero because of the refinement. The module ends with `mp unit`, which
compiles it, so Core and the stages after it take these functions as they take any others.

The suite catches two seeded bugs, which were checked by hand. When `Idx8.lt` is not tagged for
`grind`, the bound of `pick` is left unproved and the `#check` of `pick.safe` fails. When
`ghostUpdate?` keeps the proofs of a value whose field a ghost field mentions, the normal form of
`push` holds `{ b with len := … }`, which Lean refuses because `lenOk` is a proof about the old
length, and `mp def push` fails.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.Ghost

/-- An index into an array of eight elements. -/
public structure Idx8 where
  /-- the index -/
  val : usize
  /-- the index is in range -/
  lt : val < 8
  deriving DecidableEq, Data

/-- A buffer of at most sixteen words, of which the first `len` are filled. -/
public structure Buf where
  /-- the words -/
  data : Arr UInt64 16
  /-- the number of words filled -/
  len : usize
  /-- the number of words the buffer may hold -/
  cap : usize
  /-- the capacity fits the array -/
  capOk : cap ≤ 16
  /-- the filled words fit the capacity -/
  lenOk : len ≤ cap
  deriving Data

/-- A word that is not zero, such as a divisor. -/
public abbrev NonZero := {d : UInt64 // d ≠ 0}

public mp def pick (a : &(Arr UInt64 8)) (i : Idx8) : UInt64 := a[i.val]

mp def idxOf (n : usize) requires n < 8 : Idx8 := ⟨n⟩

public mp def push (b : &mut Buf) (x : UInt64) requires b.len < b.cap
    ensures b'.len = b.len + 1 ∧ b'.cap = b.cap : Unit := do
  b.data[b.len] := x
  b.len := b.len + 1

public mp def peek (b : &Buf) (i : usize) requires i < b.len : UInt64 := b.data[i]

public mp def divBy (x : UInt64) (d : NonZero) : UInt64 := x / d.val

mp def nonZero (x : UInt64) : Result Unit NonZero := if x == 0 then .err () else .ok ⟨x⟩

mp def incr (d : &mut NonZero) requires d.val.toNat < 100 : Unit := do
  d.val := d.val + 1

end Millipede.Tests.Ghost

open Millipede.Tests.Ghost

-- the structure's Core type has its data fields only
example : Data.ty Idx8 = .struct (.cons (.scalar .usize) .nil) false := (rfl)
example : Data.ty NonZero = .struct (.cons (.scalar .u64) .nil) false := (rfl)
#check (pick.safe : pick.SafeGoal)
#check (pick.denote_eq : pick.DenoteEq)
#check (idxOf.contract : idxOf.Contract)
#check (push.spec : ∀ _ _, _)
#check (push.safe : push.SafeGoal)
#check (push.denote_eq : push.DenoteEq)
#check (peek.safe : peek.SafeGoal)
#check (divBy.safe : divBy.SafeGoal)
#check (nonZero.denote_eq : nonZero.DenoteEq)
#check (incr.safe : incr.SafeGoal)
-- the normal form fails where the invariant does, and the Core term needs no test
example : idxOf 3 = some ⟨3, by decide⟩ := by with_unfolding_all decide
example : idxOf 9 = none := by with_unfolding_all decide
example : nonZero 0 = some (.err ()) := by with_unfolding_all decide
example : runCore pick.core [.agg ((List.range 8).map (.u64 ·)), .agg [.usize 5]] =
    some ⟨.u64 5, [], []⟩ := by with_unfolding_all decide
example : runCore divBy.core [.u64 9, .agg [.u64 2]] = some ⟨.u64 4, [], []⟩ := by
  with_unfolding_all decide

mp unit

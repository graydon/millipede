module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program
public import Millipede.Meta

open Millipede

/-!
# Tests of double mutable borrow (`Exp.borrow2`)

Tests `let (x, y) := &mut (p, q)`, `let (x, y) := (&mut p, &mut q)`, and calls passing two
disjoint `&mut` places such as `swap (&mut a[i]) (&mut a[j])`, including `&mut` slice elements,
disjoint arrays, and structure fields, along with negative `#guard_msgs` checks.
-/

set_option experimental.vcgen true

/-- A structure with two mutable word fields. -/
public structure PairBox where
  /-- first field -/
  fst : UInt64
  /-- second field -/
  snd : UInt64
  deriving @[expose] Repr, @[expose] DecidableEq, Data

-- Swap two exclusive word references.
public mp def swapWords (a : &mut UInt64) (b : &mut UInt64)
    ensures a' = b ∧ b' = a : Unit := do
  let t := a
  a := b
  b := t

-- Direct double mutable borrow of two distinct elements of one array in a call.
public mp def swapArrayElems (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : Unit := do
  swapWords (&mut a[i]) (&mut a[j])

-- Double mutable borrow via `let (x, y) := &mut (a[i], a[j])` with direct assignment.
public mp def swapViaLet (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : Unit := do
  let (x, y) := &mut (a[i], a[j])
  let t := x
  x := y
  y := t

-- Double mutable borrow via `let (x, y) := (&mut a[i], &mut a[j])` passed to a call.
public mp def swapViaLetCall (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : Unit := do
  let (x, y) := (&mut a[i], &mut a[j])
  swapWords (&mut x) (&mut y)

-- Double mutable borrow of two distinct elements of an exclusive slice.
public mp def swapSliceElems (s : &mut [UInt64]) (i j : usize)
    requires i < s.len ∧ j < s.len ∧ i ≠ j
    ensures s'[i]! = s[j]! ∧ s'[j]! = s[i]! : Unit := do
  swapWords (&mut s[i]) (&mut s[j])

mp prove swapSliceElems by
  mp_vcgen
  · simp [swapWords.Pre]
  · simp_all [swapSliceElems.Pre, swapSliceElems.Post, swapWords.Post, getElem!_pos,
      UInt64.toNat_inj]
    rw [Vector.getElem_set_ne _ _ (by grind), Vector.getElem_set_self]
    exact ⟨rfl, rfl⟩
  all_goals
    simp_all [swapSliceElems.Pre]
    try grind

-- Double mutable borrow of elements from two separate arrays (always disjoint).
public mp def swapTwoArrays (a : &mut Arr UInt64 4) (b : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4
    ensures a'[i]! = b[j]! ∧ b'[j]! = a[i]! : Unit := do
  swapWords (&mut a[i]) (&mut b[j])

-- Double mutable borrow of two fields of a structure via `let (x, y) := &mut (p.fst, p.snd)`.
public mp def swapStructFields (p : &mut PairBox)
    ensures p'.fst = p.snd ∧ p'.snd = p.fst : Unit := do
  let (x, y) := &mut (p.fst, p.snd)
  swapWords (&mut x) (&mut y)

/-! ## Negative checks -/

/-- error: a double borrow of one place twice -/
#guard_msgs (error) in
public mp def badSamePlaceLet (a : &mut Arr UInt64 4) (i : usize)
    requires i < 4 : Unit := do
  let (x, y) := &mut (a[i], a[i])
  x := 1
  y := 2

/-- error: a double borrow binds two distinct names -/
#guard_msgs (error) in
public mp def badSameNameLet (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 : Unit := do
  let (x, x) := &mut (a[i], a[j])
  x := 1

/-- error: an index of the place a reference names is a numeral or a variable bound by `let` -/
#guard_msgs (error) in
public mp def badMutableIndex (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 : Unit := do
  let mut k := i
  let (x, y) := &mut (a[k], a[j])
  x := 1
  y := 2

/-- error: `a` is not mutable; declare it with `let mut` -/
#guard_msgs (error) in
public mp def badImmutableBase (a : &(Arr UInt64 4)) (i j : usize)
    requires i < 4 ∧ j < 4 : Unit := do
  let (x, y) := &mut (a[i], a[j])
  x := 1
  y := 2

/-- error: a double borrow of one place twice -/
#guard_msgs (error) in
public mp def badSamePlaceCall (a : &mut Arr UInt64 4) (i : usize)
    requires i < 4 : Unit := do
  swapWords (&mut a[i]) (&mut a[i])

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

-- Shared slice alongside two exclusive element borrows emits `Exp.borrow2` consistently.
public mp def addHeadAndSwap (s : &[UInt64]) (a : &mut UInt64) (b : &mut UInt64)
    requires 0 < s.len
    ensures a' = b ∧ b' = a : UInt64 := do
  let t := a
  a := b
  b := t
  return s[0]

public mp def swapWithSharedSlice (s : &[UInt64]) (a : &mut Arr UInt64 4) (i j : usize)
    requires 0 < s.len ∧ i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : UInt64 := do
  addHeadAndSwap s (&mut a[i]) (&mut a[j])

-- Swap two exclusive `usize` references, used for the negative index-aliasing check below.
public mp def swapUsize (a : &mut usize) (b : &mut usize)
    ensures a' = b ∧ b' = a : Unit := do
  let t := a
  a := b
  b := t

-- Generic swap of two exclusive references.
section
-- the element type
variable {T : Type}
public mp def swapGen (a : &mut T) (b : &mut T)
    ensures a' = b ∧ b' = a : Unit := do
  let t := a
  a := b
  b := t
end

-- Generic call with two disjoint exclusive array elements.
public mp def swapGenArray (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : Unit := do
  swapGen (&mut a[i]) (&mut a[j])

/-! ## Non-vacuous Core `Exp.borrow2` and runtime disjointness checks -/

private def expHasBorrow2 : Core.Exp → Bool
  | .borrow2 .. => true
  | .letIn _ b k => expHasBorrow2 b || expHasBorrow2 k
  | .seq a b | .ite _ a b => expHasBorrow2 a || expHasBorrow2 b
  | .assign _ r => expHasBorrow2 r
  | .loop _ _ _ _ b => expHasBorrow2 b
  | _ => false

example : expHasBorrow2 swapArrayElems.core.body = true := by with_unfolding_all decide
example : expHasBorrow2 swapViaLetCall.core.body = true := by with_unfolding_all decide
example : expHasBorrow2 swapSliceElems.core.body = true := by with_unfolding_all decide
example : expHasBorrow2 swapTwoArrays.core.body = true := by with_unfolding_all decide
example : expHasBorrow2 swapWithSharedSlice.core.body = true := by with_unfolding_all decide
example : expHasBorrow2 swapGenArray.core.body = true := by with_unfolding_all decide

-- Passing equal indices to a `borrow2` call traps (`none`); distinct indices swap.
example : swapArrayElems #v[1, 2, 3, 4] 1 1 = none := by with_unfolding_all decide
example : swapArrayElems #v[1, 2, 3, 4] 1 2 = some ((), #v[1, 3, 2, 4]) := by with_unfolding_all decide
example : swapViaLetCall #v[1, 2, 3, 4] 2 2 = none := by with_unfolding_all decide
example : swapViaLetCall #v[1, 2, 3, 4] 0 3 = some ((), #v[4, 2, 3, 1]) := by with_unfolding_all decide
example : swapGenArray #v[1, 2, 3, 4] 1 1 = none := by with_unfolding_all decide
example : swapGenArray #v[1, 2, 3, 4] 1 3 = some ((), #v[1, 4, 3, 2]) := by with_unfolding_all decide

-- Generated equivalence and contract theorems are present.
example : swapArrayElems.DenoteEq := swapArrayElems.denote_eq
example : swapViaLet.DenoteEq := swapViaLet.denote_eq
example : swapViaLetCall.DenoteEq := swapViaLetCall.denote_eq
example : swapSliceElems.DenoteEq := swapSliceElems.denote_eq
example : swapTwoArrays.DenoteEq := swapTwoArrays.denote_eq
example : swapStructFields.DenoteEq := swapStructFields.denote_eq
example : swapWithSharedSlice.DenoteEq := swapWithSharedSlice.denote_eq
example : swapGenArray.DenoteEq := swapGenArray.denote_eq
example : swapArrayElems.Contract := swapArrayElems.contract
example : swapSliceElems.Contract := swapSliceElems.contract
example : swapWithSharedSlice.Contract := swapWithSharedSlice.contract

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

/-- error: a mutable borrow cannot also index another mutable borrow in the same call -/
#guard_msgs (error) in
public mp def badMutIndexInCall (a : &mut Arr usize 4) (k : usize)
    requires k < 4 : Unit := do
  let mut i := k
  swapUsize (&mut i) (&mut a[i])

/-- error: a double borrow of one place twice -/
#guard_msgs (error) in
public mp def badGenericSamePlace (a : &mut Arr UInt64 4) (i : usize)
    requires i < 4 : Unit := do
  swapGen (&mut a[i]) (&mut a[i])

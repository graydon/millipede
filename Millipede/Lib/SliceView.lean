module

public import Millipede.Format.Code
public import Millipede.Meta.Basic

@[expose] public section

/-!
# Views of slices

A slice parameter `s : &[T; n]` with length `len` is, in the meaning of a function, a `Slots`
value whose cells below `len` are full. Passing the sub-slice `&s[lo...<hi]` to a callee passes the
view `sview s lo (hi - lo)`, whose cell `k` is cell `lo + k` of `s` when `k < hi - lo`, so the
callee indexes the sub-slice from 0. This module relates what a callee says about its view to the
caller's slice, so that a caller's proof does not have to move indices between the two by hand.

The cells of a view of a full range are full, so a callee's precondition about its slice holds at
the call. The bytes of a view `sview s lo len` are the parent's bytes from `lo` up to `lo + len`,
`(Slots.bytes s (lo + len)).drop lo`, and the parent's bytes cut short are again its bytes,
`Slots.bytes s (min k m)`, so a callee's contract about its bytes becomes a contract about the
parent's without naming the parent's length. A view of a view is a single view of the parent, so
these facts compose when a callee passes on a sub-slice of its own slice. The lemmas in the form
the automatic attempts meet are tagged `@[mp_auto]`, so a caller that only passes a sub-slice and
states its contract with `List.drop` usually needs no proof.

## Theorem map

`sview_cell_eq` and `sview_full_of` give a view's cells, and `sview_pre_word` and `sview_pre_zero`
a callee's precondition at the call. `Slots.bytes_sview` and `Slots.bytes_take` give a view's
bytes, and `sview_sview` composes two views. `Slots.bytes_drop_cons` and
`Slots.bytes_drop_takeWhile` take a cursor's bytes apart for a scanning loop.
-/

namespace Millipede.Format

open Millipede

/-- A cell past the end of the storage is empty. -/
theorem Slots.cell_of_ge {α : Type} {n : Nat} (s : Slots α n) {k : Nat} (h : n ≤ k) :
    s.cell k = none := by
  simp [Slots.cell, vget, show ¬ k < n by omega]

/-- Cell `k` of a view is the parent's cell `lo + k` below the view's length. -/
theorem sview_cell_eq {α : Type} {n : Nat} (s : Slots α n) (lo len k : Nat) :
    (sview s lo len).cell k = if k < len then s.cell (lo + k) else none := by
  rw [sview_cell]
  by_cases hk : k < n
  · simp [hk]
  · rw [Slots.cell_of_ge s (k := lo + k) (by omega)]; simp

/-- The cells of a view of a full range are full: the precondition a callee states about the
slice it receives holds for `&s[lo...<lo+len]` when the cells of `s` below `m` are full. -/
theorem sview_full_of {α : Type} {n : Nat} {s : Slots α n} {lo len m : Nat}
    (hf : ∀ k, k < m → s.isFull k = true) (h : lo + len ≤ m) (hn : m ≤ n) :
    ∀ k, k < len → (sview s lo len).isFull k = true := by
  intro k hk
  simp only [sview_isFull, hf (lo + k) (by omega)]
  simp [hk]; omega

/-- The precondition a callee states about the slice it receives, at the call `f (&s[lo...<hi])`
whose bounds are words. -/
theorem sview_pre_word {α : Type} {n : Nat} {s : Slots α n} {lo hi : UInt64} {m : Nat}
    (hf : ∀ k, k < m → s.isFull k = true) (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ m)
    (hn : m ≤ n) :
    (hi - lo).toNat ≤ n ∧ ∀ k, k < (hi - lo).toNat → (sview s lo.toNat (hi - lo).toNat).isFull k = true := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
  exact ⟨by omega, sview_full_of hf (by omega) hn⟩

/-- The precondition a callee states about the slice it receives, at the call `f (&s[0...<hi])`. -/
theorem sview_pre_zero {α : Type} {n : Nat} {s : Slots α n} {len m : Nat}
    (hf : ∀ k, k < m → s.isFull k = true) (h : len ≤ m) (hn : m ≤ n) :
    len ≤ n ∧ ∀ k, k < len → (sview s 0 len).isFull k = true :=
  ⟨by omega, sview_full_of hf (by omega) hn⟩

/-- The first `k` of a slice's first `m` bytes are its first `min k m` bytes. -/
@[simp] theorem Slots.bytes_take {N : Nat} (s : Slots UInt8 N) (m k : Nat) :
    (Slots.bytes s m).take k = Slots.bytes s (min k m) := by
  simp [Slots.bytes, ← List.map_take]

/-- The bytes of a view are the parent's bytes from `lo` up to `lo + len`. -/
@[simp] theorem Slots.bytes_sview {N : Nat} (s : Slots UInt8 N) (lo len : Nat) :
    Slots.bytes (sview s lo len) len = (Slots.bytes s (lo + len)).drop lo := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [Slots.bytes_length] at h1
  simp only [Slots.bytes, List.getElem_map, List.getElem_range, List.getElem_drop,
    sview_cell_eq, h1, ite_true]

/-- The bytes of the view `s[lo...<hi]` with word bounds are the parent's bytes from `lo` up to
`hi`. -/
theorem Slots.bytes_sview_word {N : Nat} (s : Slots UInt8 N) {lo hi : UInt64}
    (h : lo.toNat ≤ hi.toNat) :
    Slots.bytes (sview s lo.toNat (hi - lo).toNat) (hi - lo).toNat =
      (Slots.bytes s hi.toNat).drop lo.toNat := by
  rw [Slots.bytes_sview, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h),
    Nat.add_sub_cancel' h]

/-- The bytes of the view `s[0...<hi]` are the parent's first `hi` bytes. -/
theorem Slots.bytes_sview_zero {N : Nat} (s : Slots UInt8 N) (n : Nat) :
    Slots.bytes (sview s 0 n) n = Slots.bytes s n := by
  simp

/-- The first byte of a slice, which is cell 0 when the slice is not empty. -/
theorem Slots.bytes_head? {N : Nat} (s : Slots UInt8 N) (n : Nat) :
    (Slots.bytes s n).head? = if 0 < n then some ((s.cell 0).getD 0) else none := by
  cases n <;> simp [Slots.bytes, List.range_succ_eq_map]

/-- A slice's bytes are empty exactly when its length is 0. -/
theorem Slots.bytes_eq_nil {N : Nat} (s : Slots UInt8 N) (n : Nat) :
    Slots.bytes s n = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, Slots.bytes_length]

/-- Two `Slots` values with the same cells are equal. -/
theorem Slots.ext_cell {α : Type} {n : Nat} {s t : Slots α n} (h : ∀ k, s.cell k = t.cell k) :
    s = t := by
  apply Vector.ext
  intro k hk
  simpa [Slots.cell, vget, hk] using h k

/-- A view of a view is one view of the parent. -/
theorem sview_sview {α : Type} {n : Nat} (s : Slots α n) (a l1 b l2 : Nat) (h : b + l2 ≤ l1) :
    sview (sview s a l1) b l2 = sview s (a + b) l2 := by
  refine Slots.ext_cell fun k => ?_
  simp only [sview_cell_eq]
  by_cases hk : k < l2
  · simp [hk, show b + k < l1 by omega, Nat.add_assoc]
  · simp [hk]

/-- A view of an array's view is one view of the array. -/
theorem sview_vview {α : Type} {n : Nat} (v : Vector α n) (a l1 b l2 : Nat) (h : b + l2 ≤ l1) :
    sview (vview v a l1) b l2 = vview v (a + b) l2 := by
  refine Slots.ext_cell fun k => ?_
  simp only [sview_cell_eq, vview_cell]
  by_cases hk : k < l2
  · simp only [hk, show b + k < l1 by omega, true_and, ite_true, Nat.add_assoc]
    by_cases hn : b + k < n
    · simp [hn, show k < n by omega]
    · simp [hn]; omega
  · simp [hk]

/-! ## Cursors

A contract states the contents of a cursor over the byte slice `s` with bounds `lo` and `hi` as
the list `(Slots.bytes s hi).drop lo`. The lemmas below take such a list apart at its first byte
and say what a scan for the first byte that fails a test returns. -/

/-- The bytes of a cursor that is not empty start with the byte at its lower bound. -/
theorem Slots.bytes_drop_cons {N : Nat} (s : Slots UInt8 N) {lo m : Nat} (h : lo < m) :
    (Slots.bytes s m).drop lo = (s.cell lo).getD 0 :: (Slots.bytes s m).drop (lo + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [Slots.bytes]

/-- A cursor whose lower bound is not below its upper bound has no bytes. -/
theorem Slots.bytes_drop_of_le {N : Nat} (s : Slots UInt8 N) {lo m : Nat} (h : m ≤ lo) :
    (Slots.bytes s m).drop lo = [] := by
  simp [List.drop_eq_nil_iff, h]

/-- The first byte of a cursor, which is the byte at its lower bound when it is not empty. -/
theorem Slots.bytes_drop_head? {N : Nat} (s : Slots UInt8 N) (lo m : Nat) :
    ((Slots.bytes s m).drop lo).head? = if lo < m then some ((s.cell lo).getD 0) else none := by
  by_cases h : lo < m
  · simp [Slots.bytes_drop_cons s h, h]
  · simp [Slots.bytes_drop_of_le s (Nat.le_of_not_lt h), h]

/-- A scan from `lo` that passes `k` bytes and stops at the end or at a byte that fails `p`
returns the bytes of `p`'s longest prefix. -/
theorem Slots.bytes_drop_takeWhile {N : Nat} (s : Slots UInt8 N) (p : UInt8 → Bool) (k : Nat) :
    ∀ {lo hi : Nat}, lo + k ≤ hi → (∀ i, i < k → p ((s.cell (lo + i)).getD 0) = true) →
      (lo + k < hi → p ((s.cell (lo + k)).getD 0) = false) →
      ((Slots.bytes s hi).drop lo).takeWhile p = (Slots.bytes s (lo + k)).drop lo := by
  induction k with
  | zero =>
    intro lo hi _ _ hstop
    by_cases h : lo < hi
    · rw [Slots.bytes_drop_cons s h, List.takeWhile_cons_of_neg (by simpa using hstop (by omega))]
      simp [Slots.bytes_drop_of_le]
    · simp [Slots.bytes_drop_of_le s (Nat.le_of_not_lt h)]
  | succ k ih =>
    intro lo hi hk hp hstop
    rw [Slots.bytes_drop_cons s (by omega : lo < hi),
      Slots.bytes_drop_cons s (by omega : lo < lo + (k + 1)),
      List.takeWhile_cons_of_pos (by simpa using hp 0 (by omega))]
    have := ih (lo := lo + 1) (hi := hi) (by omega)
      (fun i h => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp (i + 1) (by omega))
      (fun h => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstop (by omega))
    rw [this, show lo + 1 + k = lo + (k + 1) by omega]

-- `Slots.bytes_sview` and `Slots.bytes_take` are simp lemmas but are not tagged, because the
-- automatic attempts also unfold with the tagged facts and with these two take about 13 percent
-- longer on `Tests/SliceView.lean`.
attribute [mp_auto] sview_isFull Slots.bytes_sview_word Slots.bytes_sview_zero

end Millipede.Format

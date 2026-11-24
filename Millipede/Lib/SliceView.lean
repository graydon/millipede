import Millipede.Format.Code
import Millipede.Meta.Basic

/-!
# Views of slices

A slice parameter `s : &[T; n]` with length `len` is, in the meaning of a function, a `Slots`
value whose cells below `len` are full. Passing the sub-slice `&s[lo...<hi]` to a callee passes the
view `sview s lo (hi - lo)`, whose cell `k` is cell `lo + k` of `s` when `k < hi - lo`, so the
callee indexes the sub-slice from 0. This module relates what a callee says about its view to the
caller's slice, so that a caller's proof does not have to move indices between the two by hand.

The cells of a view of a full range are full, so a callee's precondition about its slice holds at
the call. The bytes of a view are a window of the parent's bytes, `List.drop` of `List.take`, so a
callee's contract about its bytes becomes a contract about the parent's. A view of a view is a
single view of the parent, so these facts compose when a callee passes on a sub-slice of its own
slice. The lemmas in the form the automatic attempts meet are tagged `@[mp_auto]`, so a caller
that only passes a sub-slice and states its contract with `List.drop` usually needs no proof.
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

/-- The bytes of a view are the window `[lo, lo + len)` of the parent's bytes. -/
theorem Slots.bytes_sview {N : Nat} (s : Slots UInt8 N) (lo len m : Nat) (h : lo + len ≤ m) :
    Slots.bytes (sview s lo len) len = ((Slots.bytes s m).take (lo + len)).drop lo := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 _
  simp only [Slots.bytes_length] at h1
  simp only [Slots.bytes, List.getElem_map, List.getElem_range, List.getElem_drop,
    List.getElem_take, sview_cell_eq, h1, ite_true]

/-- The bytes of a view `[lo, hi)`, in the form `&s[lo...<hi]` produces. -/
theorem Slots.bytes_sview_sub {N : Nat} (s : Slots UInt8 N) {lo hi m : Nat} (h1 : lo ≤ hi)
    (h2 : hi ≤ m) :
    Slots.bytes (sview s lo (hi - lo)) (hi - lo) = ((Slots.bytes s m).take hi).drop lo := by
  rw [Slots.bytes_sview s lo (hi - lo) m (by omega), Nat.add_sub_cancel' h1]

/-- The bytes of a view from the start are a prefix of the parent's bytes. -/
theorem Slots.bytes_sview_zero {N : Nat} (s : Slots UInt8 N) {n m : Nat} (h : n ≤ m) :
    Slots.bytes (sview s 0 n) n = (Slots.bytes s m).take n := by
  rw [Slots.bytes_sview s 0 n m (by omega)]; simp

/-- The bytes of the view `&s[lo...<hi]` with word bounds, as a callee's contract names them. -/
theorem Slots.bytes_sview_word {N : Nat} (s : Slots UInt8 N) {lo hi : UInt64} {m : Nat}
    (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ m) :
    Slots.bytes (sview s lo.toNat (hi - lo).toNat) (hi - lo).toNat =
      ((Slots.bytes s m).take hi.toNat).drop lo.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
  exact Slots.bytes_sview_sub s h1 h2

/-- The bytes of the view `&s[lo...<s.len]` with word bounds are a suffix of the parent's. -/
theorem Slots.bytes_sview_word_drop {N : Nat} (s : Slots UInt8 N) {lo hi : UInt64}
    (h1 : lo.toNat ≤ hi.toNat) :
    Slots.bytes (sview s lo.toNat (hi - lo).toNat) (hi - lo).toNat =
      (Slots.bytes s hi.toNat).drop lo.toNat := by
  rw [Slots.bytes_sview_word s h1 (Nat.le_refl _), List.take_of_length_le (by simp)]

/-- The first byte of a slice, which is cell 0 when the slice is not empty. -/
theorem Slots.bytes_head? {N : Nat} (s : Slots UInt8 N) (n : Nat) :
    (Slots.bytes s n).head? = if 0 < n then some ((s.cell 0).getD 0) else none := by
  cases n <;> simp [Slots.bytes, List.range_succ_eq_map]

/-- The prefix of a slice's bytes as long as the slice is all of them. -/
theorem Slots.bytes_take_self {N : Nat} (s : Slots UInt8 N) (n : Nat) :
    (Slots.bytes s n).take n = Slots.bytes s n :=
  List.take_of_length_le (by simp)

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

attribute [mp_auto] sview_isFull Slots.bytes_sview_word Slots.bytes_sview_word_drop

end Millipede.Format

module

public import Millipede.Lib.Parser
public import Millipede.Lib.Writer

/-!
# Unified reader, writer, and constant-time codec combinators

This module implements executable byte parsers over `Reader UInt8`, secrecy-polymorphic encoders
over `Writer (Labeled ℓ UInt8)`, sticky encoders over `StickyWriter UInt8`, and constant-time
byte-slice comparison. Every reader and writer contract is stated over `r.bytes` and `w.bytes`
against the pure specifications in `Millipede.Lib.Parser`.

Fallible readers (`readU8` through `readLE8`, `expectTag`, `stripLineEnd`, `readLengthPrefixed`,
and `copyToSlice`) are `atomic`, so failing returns leave the reader and output slice unchanged.
Writers (`writeU8` through `writeLengthPrefixed`) and equality (`ctEqMask`, `ctEq`) are verified
in constant-time mode (`mp.constantTime true`).
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib.Codec

open Millipede
open Millipede.Lib

/-! ## Pure list and view helpers -/

private theorem slice_elem_eq (s : Slice UInt8) (i : Nat) (h : i < s.len) :
    s.toVector[i] = s.toList[i] := by simp [Slice.toVector]

private theorem reader_elem_eq (d : Slice UInt8) (w : Window 0 d.len) (i : Nat) (hi : i < w.len) :
    d.toVector[w.lo + i]'(by
          have := w.inside
          simp [Window.len, Slice.len] at *
          omega) =
      (Window.rest d w)[i]'(by
          rw [Window.rest_length_of_slice]
          exact hi) := by
  have := w.inside
  simp [Window.rest, Slice.toVector, List.getElem_take, List.getElem_drop]

private theorem take_two_eq (l : List UInt8) (h : 2 ≤ l.length) : l.take 2 = [l[0], l[1]] := by
  rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
  · simp at h
  · simp at h
  · rfl

private theorem take_four_eq (l : List UInt8) (h : 4 ≤ l.length) :
    l.take 4 = [l[0], l[1], l[2], l[3]] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem take_eight_eq (l : List UInt8) (h : 8 ≤ l.length) :
    l.take 8 = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  rcases l with
    _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,
      _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h', _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

-- `List.map UInt8.toNat` is injective.
public theorem list_map_u8_inj : Function.Injective (List.map UInt8.toNat) := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [UInt8.toNat_inj.mp h.1, ih h.2]

-- Rewrite a `Writer.stickyPut` postcondition from `UInt8.toNat` lists back to `UInt8` lists.
public theorem stickyPut_bytes {d d' : List UInt8} {lo lo' hi hi' : Nat} {ok ok' : Bool} {b : UInt8}
    (h :
      (ok' = true →
          ok = true ∧
            written (d'.map UInt8.toNat) lo' = written (d.map UInt8.toNat) lo ++ [b.toNat]) ∧
        (ok = true → lo < hi → ok' = true ∧ lo' = lo + 1) ∧ hi' = hi) :
    (ok' = true → ok = true ∧ written d' lo' = written d lo ++ [b]) ∧
      (ok = true → lo < hi → ok' = true ∧ lo' = lo + 1) ∧ hi' = hi := by
  refine ⟨fun hok => ?_, h.2⟩
  obtain ⟨hok0, hw⟩ := h.1 hok
  simp only [written_map] at hw
  have hw' : (written d' lo').map UInt8.toNat = (written d lo ++ [b]).map UInt8.toNat := by
    simpa [List.map_append] using hw
  exact ⟨hok0, list_map_u8_inj hw'⟩

-- Length of a zero-based `usize` range.
public theorem range_usize_length (n : Nat) :
    ({ lo := 0, hi := n } : Range usize).toList.length = n := by simp [Range.toList]

-- Identify a window slice expression with `Window.rest`.
public theorem window_rest_eq {lo₀ hi₀ : Nat} (d : Slice UInt8) (w : Window lo₀ hi₀) :
    (d.toList.drop w.lo).take (w.hi - w.lo) = Window.rest d w :=
  rfl

private theorem list_take_one_drop (d : Slice UInt8) (w : Window 0 d.len) (h : 0 < w.len) :
    Window.rest d w =
      d.toVector[w.lo]'(by
            have := w.inside
            simp only [Window.len, Slice.len] at *
            omega) ::
        (Window.rest d w).drop 1 := by
  have hw : w.lo < d.len := by
    have := w.inside
    simp only [Window.len, Slice.len] at *
    omega
  have hlen : 0 < (Window.rest d w).length := by
    rw [Window.rest_length_of_slice]
    exact h
  cases hr : Window.rest d w with
  | nil => simp [hr] at hlen
  | cons x xs =>
    have h0 := reader_elem_eq d w 0 h
    simp only [hr, Nat.add_zero, List.getElem_cons_zero] at h0
    simp [h0]

/-! ## Shared private slice helpers -/

private theorem span_start_mk (a b : Nat) : ({ start := a, len := b } : Span).start = a :=
  rfl

private theorem span_len_mk (a b : Nat) : ({ start := a, len := b } : Span).len = b :=
  rfl

-- Rewrite a `0 + w.lo` sub-slice postcondition to `Window.rest`.
public theorem slice_sub_eq_rest (d x : Slice UInt8) (w : Window 0 d.toList.length)
    (h :
      if 0 + w.lo = 0 ∧ w.hi - w.lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop (0 + w.lo)).take (w.hi - w.lo)) :
    x.toList = Window.rest d w := by
  by_cases hc : 0 + w.lo = 0 ∧ w.hi - w.lo = d.toList.length
  · simp only [hc, and_self, ↓reduceIte] at h
    have hw : Window.rest d w = d.toList := by
      have hi := w.inside
      simp only [Window.rest, show w.lo = 0 by omega, List.drop_zero]
      exact List.take_of_length_le (by omega)
    rw [h, hw]
  · simp only [hc, ↓reduceIte] at h
    simpa [Window.rest, Nat.zero_add] using h

-- Rewrite a simplified sub-slice postcondition to `Window.rest`.
public theorem slice_sub_eq_rest_simp (d x : Slice UInt8) (w : Window 0 d.toList.length)
    (h :
      if w.lo = 0 ∧ w.hi - w.lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop w.lo).take (w.hi - w.lo)) :
    x.toList = Window.rest d w := by
  split at h
  · rename_i hc
    have hw : Window.rest d w = d.toList := by
      have hi := w.inside
      simp only [Window.rest, hc.1, List.drop_zero]
      exact List.take_of_length_le (by omega)
    rw [h, hw]
  · simpa [Window.rest] using h

-- Rewrite a `0 + lo` sub-slice postcondition to `drop` then `take`.
public theorem slice_sub_eq_take (d x : Slice UInt8) (lo len : Nat)
    (_hlen : lo + len ≤ d.toList.length)
    (h :
      if 0 + lo = 0 ∧ lo + len - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop (0 + lo)).take (lo + len - lo)) :
    x.toList = (d.toList.drop lo).take len := by
  by_cases hc : 0 + lo = 0 ∧ lo + len - lo = d.toList.length
  · simp only [hc, and_self, ↓reduceIte] at h
    rw [h, show lo = 0 by omega, List.drop_zero]
    exact (List.take_of_length_le (by omega)).symm
  · simp only [hc, ↓reduceIte] at h
    simpa [Nat.zero_add, Nat.add_sub_cancel_left] using h

-- Rewrite a simplified sub-slice postcondition to `drop` then `take`.
public theorem slice_sub_eq_take_simp (d x : Slice UInt8) (lo len : Nat)
    (_hlen : lo + len ≤ d.toList.length)
    (h :
      if lo = 0 ∧ lo + len - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + len - lo)) :
    x.toList = (d.toList.drop lo).take len := by
  split at h
  · rename_i hc
    rw [h, hc.1, List.drop_zero]
    exact (List.take_of_length_le (by omega)).symm
  · simpa [Nat.add_sub_cancel_left] using h

private theorem mut_slice_full (d x : Slice UInt8) (v : Vector UInt8 d.toList.length)
    (h :
      if 0 + 0 = 0 ∧ d.toList.length - 0 = d.toList.length then v.toList = x.toList
      else
        v.toList =
          List.take (0 + 0) d.toList ++ x.toList ++
            List.drop (0 + 0 + (d.toList.length - 0)) d.toList) :
    v.toList = x.toList := by simpa using h

-- Witness a `0 + lo` sub-slice postcondition.
public theorem slice_sub_witness (d : Slice UInt8) (lo len : Nat) (h0 : lo ≤ d.toList.length) :
    let s : Slice UInt8 :=
      ⟨(d.toList.drop lo).take len,
        Nat.le_trans
          (by
            simp only [List.length_take, List.length_drop]
            omega)
          d.bounded⟩
    if 0 + lo = 0 ∧ len = d.toList.length then s.toList = d.toList
    else s.toList = (d.toList.drop (0 + lo)).take len := by
  intro s
  split
  · rename_i hc
    simp only [s, show lo = 0 by omega, List.drop_zero]
    exact List.take_of_length_le (by omega)
  · simp only [Nat.zero_add, s]

-- Witness a simplified sub-slice postcondition.
public theorem slice_sub_witness_simp (d : Slice UInt8) (lo len : Nat)
    (h0 : lo ≤ d.toList.length) :
    let s : Slice UInt8 :=
      ⟨(d.toList.drop lo).take len,
        Nat.le_trans
          (by
            simp only [List.length_take, List.length_drop]
            omega)
          d.bounded⟩
    if lo = 0 ∧ len = d.toList.length then s.toList = d.toList
    else s.toList = (d.toList.drop lo).take len := by
  intro s
  split
  · rename_i hc
    simp only [s, hc.1, List.drop_zero]
    exact List.take_of_length_le (by omega)
  · rfl

-- Bound the length of a simplified sub-slice result by `len`.
public theorem slice_sub_len_le {d x : Slice UInt8} {lo len : Nat}
    (h :
      if lo = 0 ∧ lo + len - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + len - lo)) :
    x.toList.length ≤ len := by
  split at h
  · rw [h]
    omega
  · rw [h, List.length_take, Nat.add_sub_cancel_left]
    exact Nat.min_le_left _ _

/-! ## Public slice, window, and takeReader bridge lemmas -/

-- A slice's length is self-bounded and at most `2 ^ 32 - 1`.
public theorem slice_le_max {α : Type} (s : Slice α) :
    s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨Nat.le_refl _, hb⟩

-- Self-bound witness for a slice span starting at zero.
public theorem slice_bounds_self {α : Type} (s : Slice α) :
    0 + s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

-- Self-bound witness for a full `0 + 0 + (len - 0)` slice span.
public theorem slice_bounds_zero_self {α : Type} (s : Slice α) :
    0 + 0 + (s.toList.length - 0) ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

-- Length equality paired with reflexivity from equal backing lists.
public theorem slice_len_eq_pair {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

-- Length equality paired with reflexivity when `x` equals a `Vector` of `s.len`.
public theorem slice_len_eq_vec {α : Type} {s x : Slice α} (a : Vector α s.toList.length)
    (h : x.toList = a.toList) :
    s.toList.length ≤ s.toList.length ∧ x.toList.length = s.toList.length :=
  ⟨Nat.le_refl _, by rw [h, Vector.length_toList]⟩

-- Full-range bounds for `Slice.ofVector v` when backing lists match.
public theorem slice_ofVector_bounds {α : Type} {a b : Slice α} (v : Vector α a.toList.length)
    (h : a.toList = b.toList) :
    0 + 0 + (b.toList.length - 0) ≤ b.toList.length ∧
      (Slice.ofVector v).toList.length = b.toList.length - 0 := by
  have := congrArg List.length h
  simp only [Slice.toList_ofVector, Vector.length_toList]
  exact ⟨by omega, by omega⟩

-- Transfer `Window 0 a.len` bounds to an equal-content slice `b`.
public theorem window_bounds_of_slice_eq {α : Type} {a b : Slice α} (w : Window 0 a.toList.length)
    (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have := congrArg List.length h
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

-- Transfer nested `Window r.lo r.hi` bounds to an equal-content slice `b`.
public theorem window_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have := congrArg List.length h
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

-- Lift a sub-window inside `r` to explicit `r.lo`/`r.hi` and `2 ^ 32 - 1` bounds.
public theorem window_sub_bounds {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) :
    r.lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  exact ⟨hw.1, hw.2.1, hw.2.2.1, by omega⟩

-- Transfer `Window 0 s.len` bounds across a `Vector` equality `x.toList = a.toList`.
public theorem window_bounds_of_vec_eq {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (a : Vector α s.toList.length) (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

-- Transfer nested `Window r.lo r.hi` bounds across a `Vector` equality `x.toList = a.toList`.
public theorem window_sub_bounds_of_vec_eq {α : Type} {s x : Slice α}
    (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (a : Vector α s.toList.length) (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

-- Lift a sub-window of a matching-endpoint window `w` back into `r`'s bounds.
public theorem window_sub_eq_bounds {lo hi lo' hi' : Nat} (r : Window lo hi) (w : Window lo' hi')
    (heq : w.lo = r.lo ∧ w.hi = r.hi) (sub : Window w.lo w.hi) :
    r.lo ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧ sub.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hs.2.1, by omega, by omega⟩

-- Lift a doubly nested sub-window matching `w'` back into `r`'s bounds.
public theorem window_nested_sub_eq_bounds {lo hi lo' hi' : Nat} (r : Window lo hi)
    (w' : Window r.lo r.hi) (w : Window lo' hi') (heq : w.lo = w'.lo ∧ w.hi = w'.hi)
    (sub : Window w.lo w.hi) :
    r.lo ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧ sub.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have := w'.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hs.2.1, by omega, by omega⟩

-- Transfer `w.start` bounds to an equal-content slice `b`.
public theorem window_start_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (w : Window 0 a.toList.length) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧
      w.start.lo ≤ w.start.hi ∧
      w.start.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_bounds_of_slice_eq w h

-- Transfer nested `w.start` bounds to an equal-content slice `b`.
public theorem window_start_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧
      w.start.lo ≤ w.start.hi ∧
      w.start.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_sub_bounds_of_slice_eq r w h

-- Length of `Window.rest s w` when `hi ≤ s.toList.length`.
public theorem window_rest_len {α : Type} {s : Slice α} {lo hi : Nat} (w : Window lo hi)
    (hhi : hi ≤ s.toList.length) : (Window.rest s w).length = w.hi - w.lo := by
  have := w.inside
  change ((s.toList.drop w.lo).take (w.hi - w.lo)).length = w.hi - w.lo
  simp only [List.length_take, List.length_drop]
  omega

-- Congruence for `Window.rest` from backing-list equality and matching window endpoints.
public theorem window_rest_eq_of_eq {α : Type} {s1 s2 : Slice α} {lo1 hi1 lo2 hi2 : Nat}
    (w1 : Window lo1 hi1) (w2 : Window lo2 hi2) (hs : s1.toList = s2.toList)
    (hw : w1.lo = w2.lo ∧ w1.hi = w2.hi) : Window.rest s1 w1 = Window.rest s2 w2 :=
  Window.rest_congr hs hw.1 hw.2

-- Rewrite an upper bound on `lo + b.toList.length` to `lo + a.toList.length`.
public theorem add_le_of_slice_eq {α : Type} {a b : Slice α} {lo hi : Nat}
    (h : a.toList = b.toList)
    (hle : lo + b.toList.length ≤ hi) : lo + a.toList.length ≤ hi := by
  rw [h]
  exact hle

-- Exact length of a simplified sub-slice when `lo + len ≤ d.toList.length`.
public theorem sub_slice_len_eq {d x : Slice UInt8} {lo len : Nat}
    (hsub :
      if lo = 0 ∧ lo + len - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + len - lo))
    (hle : lo + len ≤ d.toList.length) : x.toList.length = len := by
  rw [slice_sub_eq_take_simp d x lo len hle hsub, List.length_take, List.length_drop]
  omega

-- Bounds witness for the child window returned by `Reader.takeReader`.
public theorem take_reader_bounds {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : lo = 0) (hhi : hi = w.lo + n - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have := w.inside
  simp only [sizeMax_eq] at hr
  split at ht
  · rw [ht]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega⟩

-- Bounds witness for a sub-window inside a `Reader.takeReader` child window.
public theorem take_reader_sub_bounds {α : Type} {s x : Slice α} {n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (sub : Window 0 s.toList.length)
    (hn : n ≤ w.hi - w.lo) (hsub : sub.hi ≤ w.lo + n - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo)) :
    0 ≤ sub.lo ∧ sub.lo ≤ sub.hi ∧
      sub.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have := w.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  split at ht
  · rw [ht]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩
  · rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩

-- Child view equality for `Reader.takeReader`: `sub.bytes = w.bytes.take n`.
public theorem take_reader_sub {α : Type} {s x : Slice α} {n : Nat} (w : Window 0 s.toList.length)
    (sub : Window 0 s.toList.length)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo) (hn : n ≤ w.hi - w.lo) :
    Window.rest x sub = (Window.rest s w).take n := by
  have := w.inside
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    split at ht
    · rename_i hc
      simp [ht, hc.1, show n = s.toList.length by omega]
    · simpa using ht
  change
    (x.toList.drop sub.lo).take (sub.hi - sub.lo) = ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
  rw [htake, hsub.1, hsub.2, List.drop_zero, List.take_take, Nat.min_eq_left (by omega),
    List.take_take, Nat.min_eq_left hn]
  simp

-- Remainder view equality for `Reader.takeReader`: `rem.bytes = w.bytes.drop n`.
public theorem take_reader_rem {α : Type} {s : Slice α} {n : Nat} (w : Window 0 s.toList.length)
    (rem : Window 0 s.toList.length) (hrem : rem.lo = w.lo + n ∧ rem.hi = w.hi) :
    Window.rest s rem = (Window.rest s w).drop n := by
  change
    (s.toList.drop rem.lo).take (rem.hi - rem.lo) = ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n
  rw [hrem.1, hrem.2, List.drop_take, List.drop_drop, Nat.sub_sub]

-- Combined child and remainder view equalities for `Reader.takeReader`.
public theorem take_reader_rest {α : Type} {s x : Slice α} {n : Nat}
    (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (sub : Window 0 s.toList.length) (rem : Window r.lo r.hi)
    (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo) (hrem : rem.lo = w.lo + n ∧ rem.hi = w.hi) :
    Window.rest x sub = (Window.rest s w).take n ∧
      Window.rest s rem = (Window.rest s w).drop n := by
  have := w.inside
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    split at ht
    · rename_i hc
      simp [ht, hc.1, show n = s.toList.length by omega]
    · simpa using ht
  constructor
  · change
      (x.toList.drop sub.lo).take (sub.hi - sub.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
    rw [htake, hsub.1, hsub.2, List.drop_zero, List.take_take, Nat.min_eq_left (by omega),
      List.take_take, Nat.min_eq_left hn]
    simp
  · change
      (s.toList.drop rem.lo).take (rem.hi - rem.lo) =
        ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n
    rw [hrem.1, hrem.2, List.drop_take, List.drop_drop, Nat.sub_sub]

private theorem isPrefixOf_congr {a a' b b' : List UInt8} (ha : a = a') (hb : b = b') :
    a.isPrefixOf b = a'.isPrefixOf b' := by rw [ha, hb]

section
set_option mp.constantTime true
variable {ℓ : Secrecy}

private mp def copySlice (dst : &mut [Labeled ℓ UInt8]) (src : &[Labeled ℓ UInt8])
    requires src.len ≤ dst.len ensures
  dst'.toList.take src.len = src.toList : Unit := do
  let mut i : usize := 0
  for b in src
      invariant pref _ =>
      i' = pref.length ∧ i' ≤ src.len ∧ dst'.toList.take i' = src.toList.take i' do
    dst[i] := b
    i := i + 1

mp prove copySlice by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold copySlice.Post
        fail_if_success show _ = _ ∧ _
        mp_split_hyps
        try have := dst.bounded
        try have := src.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [copySlice.Pre, Slice.len, Nat.zero_add, Nat.sub_zero, Scalar.toNat, id_eq,
            Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case loop_entry.b => simp
  case loop_step.b =>
    obtain ⟨hi_eq, _, htake⟩ := hinv
    mp_split_hyps
    try dsimp only at *
    try
      simp only [copySlice.Pre, Slice.len, Nat.zero_add, List.length_append, List.length_singleton,
        Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    have h1 : i' < dst'.toList.length := by
      simp only [Vector.length_toList]
      omega
    have h2 : i' < src.toList.length := by omega
    have hbi : src.toVector[b]'(by omega) = src.toList[i'] := by
      simp [Slice.toVector, show b = i' by omega]
    refine ⟨by omega, by omega, ?_⟩
    rw [Vector.toList_set, List.take_add_one, List.getElem?_set_self h1, Option.toList_some]
    rw [List.take_set,
      List.set_eq_of_length_le
        (by
          simp
          omega)]
    rw [htake, hbi, List.take_add_one, List.getElem?_eq_getElem h2, Option.toList_some]
  case loop_exit.b =>
    try unfold copySlice.Post
    try simp only [copySlice.Pre, Slice.len, range_usize_length] at *
    obtain ⟨hi_eq, _, htake⟩ := hinv
    rw [hi_eq] at htake
    simpa [List.take_length] using htake

end

private mp def sliceIsPrefix (s pref : &[UInt8]) requires pref.len ≤ s.len ensures
  result = pref.toList.isPrefixOf s.toList : Bool := do
  let mut eqOk := true
  let mut i : usize := 0
  for b in pref
      invariant prefLoop _ =>
      i' = prefLoop.length ∧
        i' ≤ pref.len ∧ (eqOk' = true ↔ ∀ j, j < i' → s.toList[j]? = pref.toList[j]?) do
    if s[i] != b then
      eqOk := false
    i := i + 1
  return eqOk

mp prove sliceIsPrefix by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold sliceIsPrefix.Post
        fail_if_success show _ = _ ∧ _
        mp_split_hyps
        try have := s.bounded
        try have := pref.bounded
        try simp only [bne_iff_ne] at *
        try
          simp only [sliceIsPrefix.Pre, Slice.len, Nat.zero_add, Nat.sub_zero, Scalar.toNat, id_eq,
            Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case loop_entry.b => simp
  case loop_step.b.then =>
    obtain ⟨hi_eq, _, _⟩ := hinv
    mp_split_hyps
    try dsimp only at *
    try
      simp only [sliceIsPrefix.Pre, Slice.len, slice_elem_eq, Nat.zero_add, List.length_append,
        List.length_singleton, bne_iff_ne] at *
    refine ⟨by omega, by omega, ?_⟩
    constructor
    · intro h
      cases h
    · intro hall
      have hget := hall prefLoop.length (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
      simp only [Option.some.injEq] at hget
      have hne : s.toList[prefLoop.length] ≠ pref.toList[prefLoop.length] := by
        simpa [hi_eq, ‹b = prefLoop.length›] using h_then
      exact False.elim (hne hget)
  case loop_step.b.else =>
    obtain ⟨hi_eq, hi_le, heq_inv⟩ := hinv
    mp_split_hyps
    try dsimp only at *
    try
      simp only [sliceIsPrefix.Pre, Slice.len, slice_elem_eq, Nat.zero_add, List.length_append,
        List.length_singleton, bne_iff_ne] at *
    refine ⟨by omega, by omega, ?_⟩
    constructor
    · intro heq j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact heq_inv.mp heq j (by omega)
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.some.injEq]
        exact Classical.not_not.mp (by simpa [hi_eq, ‹b = prefLoop.length›] using h_else)
    · intro hall
      exact heq_inv.mpr fun j hj => hall j (by omega)
  case loop_exit.b =>
    try unfold sliceIsPrefix.Post
    try simp only [sliceIsPrefix.Pre, Slice.len, range_usize_length] at *
    obtain ⟨hi_eq, _, heq_inv⟩ := hinv
    by_cases heq : eqOk' = true
    · have hpref : pref.toList.isPrefixOf s.toList = true := by
        rw [Parser.isPrefixOf_iff_take]
        refine ⟨by omega, ?_⟩
        apply
          List.ext_getElem
            (by
              simp
              omega)
        intro j hj _
        simp only [List.length_take] at hj
        have hj' : j < pref.toList.length := by omega
        have hget := heq_inv.mp heq j (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj'] at hget
        simp only [Option.some.injEq] at hget
        simp [List.getElem_take, hget]
      simp [heq, hpref]
    · have hfalse : eqOk' = false := Bool.eq_false_iff.mpr heq
      have hnpref : pref.toList.isPrefixOf s.toList = false := by
        rw [Bool.eq_false_iff]
        intro hpref
        have ht := ((Parser.isPrefixOf_iff_take pref.toList s.toList).mp hpref).2
        apply heq
        apply heq_inv.mpr
        intro j hj
        have hget := congrArg (fun l : List UInt8 => l[j]?) ht
        rw [List.getElem?_take_of_lt (by omega)] at hget
        exact hget
      simp [hfalse, hnpref]

/-! ## Reader combinators -/

private theorem decodeBE_two (a b : UInt8) :
    decodeBE [a, b] = (a.toUInt64 <<< 8 ||| b.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b] (by simp)]; rfl

private theorem decodeBE_two_lt (a b : UInt8) : (a.toUInt64 <<< 8 ||| b.toUInt64) < 2 ^ 16 := by
  rw [UInt64.lt_iff_toNat_lt, ← decodeBE_two, show (2 ^ 16 : UInt64) = 65536 from rfl]
  exact Nat.lt_of_lt_of_le (decodeBE_lt [a, b]) (by simp)

private theorem decodeLE_two (a b : UInt8) :
    decodeLE [a, b] = (b.toUInt64 <<< 8 ||| a.toUInt64).toNat := by
  unfold decodeLE
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [← toNat_wordBE [b, a] (by simp)]; rfl

private theorem decodeLE_two_lt (a b : UInt8) : (b.toUInt64 <<< 8 ||| a.toUInt64) < 2 ^ 16 := by
  rw [UInt64.lt_iff_toNat_lt, ← decodeLE_two, show (2 ^ 16 : UInt64) = 65536 from rfl]
  exact Nat.lt_of_lt_of_le (decodeBE_lt [a, b].reverse) (by simp)

private theorem decodeBE_four (a b c d : UInt8) :
    decodeBE [a, b, c, d] =
      (((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b, c, d] (by simp)]; rfl

private theorem decodeBE_four_lt (a b c d : UInt8) :
    (((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64) < 2 ^ 32 := by
  rw [UInt64.lt_iff_toNat_lt, ← decodeBE_four, show (2 ^ 32 : UInt64) = 4294967296 from rfl]
  exact Nat.lt_of_lt_of_le (decodeBE_lt [a, b, c, d]) (by simp)

private theorem decodeLE_four (a b c d : UInt8) :
    decodeLE [a, b, c, d] =
      (((d.toUInt64 <<< 8 ||| c.toUInt64) <<< 8 ||| b.toUInt64) <<< 8 ||| a.toUInt64).toNat := by
  unfold decodeLE
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [← toNat_wordBE [d, c, b, a] (by simp)]; rfl

private theorem decodeLE_four_lt (a b c d : UInt8) :
    (((d.toUInt64 <<< 8 ||| c.toUInt64) <<< 8 ||| b.toUInt64) <<< 8 ||| a.toUInt64) < 2 ^ 32 := by
  rw [UInt64.lt_iff_toNat_lt, ← decodeLE_four, show (2 ^ 32 : UInt64) = 4294967296 from rfl]
  exact Nat.lt_of_lt_of_le (decodeBE_lt [a, b, c, d].reverse) (by simp)

private theorem decodeBE_eight (a b c d e f g h : UInt8) :
    decodeBE [a, b, c, d, e, f, g, h] =
      (((((((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64) <<< 8 |||
        e.toUInt64) <<< 8 ||| f.toUInt64) <<< 8 ||| g.toUInt64) <<< 8 ||| h.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b, c, d, e, f, g, h] (by simp)]; rfl

private theorem decodeLE_eight (a b c d e f g h : UInt8) :
    decodeLE [a, b, c, d, e, f, g, h] =
      (((((((h.toUInt64 <<< 8 ||| g.toUInt64) <<< 8 ||| f.toUInt64) <<< 8 ||| e.toUInt64) <<< 8 |||
        d.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| b.toUInt64) <<< 8 ||| a.toUInt64).toNat := by
  unfold decodeLE
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [← toNat_wordBE [h, g, f, e, d, c, b, a] (by simp)]; rfl

section
set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Read one byte from `r`, returning `err ()` without modifying `r` when empty.
public mp def atomic readU8 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.u8 r.bytes = some (v, r'.bytes)) ∧
    (result = err () → Parser.u8 r.bytes = none) :
  Result Unit (Labeled ℓ UInt8) := do
  if r.len == 0 then
    return err ()
  let b := r.peek
  r.advance 1
  return ok b

mp prove readU8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readU8.Post
        mp_split_hyps
        try have := r.inside
        try have := r_data.bounded
        try simp only [beq_iff_eq] at *
        try
          simp only [readU8.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.u8_eq_none, ← List.length_eq_zero_iff,
        Window.rest_length_of_slice]
      simp only [beq_iff_eq] at *
      simp only [Window.start_lo, Window.start_hi] at *
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx := ‹_ ∧ _›
      have := r.inside
      simp only [Window.start_lo, Window.start_hi, beq_iff_eq] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data r _ 1 hx.1 hx.2]
      rw [list_take_one_drop r_data r
          (by
            simp only [Window.len]
            omega),
        Parser.u8_eq_some]
      simp only [Nat.zero_add, Nat.add_zero]
      rfl
    · intro h
      cases h

-- Read a big-endian 2-byte unsigned integer from `r`.
public mp def atomic readBE2 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.be2 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 16) ∧
    (result = err () → Parser.be2 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 2 then
    return err ()
  let v := r[0].toUInt64 <<< 8 ||| r[1].toUInt64
  r.advance 2
  return ok v

mp prove readBE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readBE2.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readBE2.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.be2_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 2 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 2 hx.1 hx.2,
        Parser.be2_eq_some]
      have hlt2 : 2 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_two_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt2
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨⟨hlt2, decodeBE_two _ _, trivial⟩, decodeBE_two_lt _ _⟩
    · intro h
      cases h

-- Read a little-endian 2-byte unsigned integer from `r`.
public mp def atomic readLE2 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.le2 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 16) ∧
    (result = err () → Parser.le2 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 2 then
    return err ()
  let v := r[1].toUInt64 <<< 8 ||| r[0].toUInt64
  r.advance 2
  return ok v

mp prove readLE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readLE2.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readLE2.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.le2_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 2 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 2 hx.1 hx.2,
        Parser.le2_eq_some]
      have hlt2 : 2 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_two_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt2
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨⟨hlt2, decodeLE_two _ _, trivial⟩, decodeLE_two_lt _ _⟩
    · intro h
      cases h

-- Read a big-endian 4-byte unsigned integer from `r`.
public mp def atomic readBE4 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.be4 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 32) ∧
    (result = err () → Parser.be4 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 4 then
    return err ()
  let v :=
    ((r[0].toUInt64 <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[2].toUInt64) <<< 8 ||| r[3].toUInt64
  r.advance 4
  return ok v

mp prove readBE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readBE4.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readBE4.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.be4_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 4 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 4 hx.1 hx.2,
        Parser.be4_eq_some]
      have hlt4 : 4 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_four_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt4
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      have he2 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 2 (by omega)
      have he3 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 3 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1, ← he2, ← he3]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨⟨hlt4, decodeBE_four _ _ _ _, trivial⟩, decodeBE_four_lt _ _ _ _⟩
    · intro h
      cases h

-- Read a little-endian 4-byte unsigned integer from `r`.
public mp def atomic readLE4 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.le4 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 32) ∧
    (result = err () → Parser.le4 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 4 then
    return err ()
  let v :=
    ((r[3].toUInt64 <<< 8 ||| r[2].toUInt64) <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[0].toUInt64
  r.advance 4
  return ok v

mp prove readLE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readLE4.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readLE4.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.le4_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 4 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 4 hx.1 hx.2,
        Parser.le4_eq_some]
      have hlt4 : 4 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_four_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt4
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      have he2 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 2 (by omega)
      have he3 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 3 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1, ← he2, ← he3]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨⟨hlt4, decodeLE_four _ _ _ _, trivial⟩, decodeLE_four_lt _ _ _ _⟩
    · intro h
      cases h

-- Read a big-endian 8-byte unsigned integer from `r`.
public mp def atomic readBE8 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.be8 r.bytes = some (v.toNat, r'.bytes)) ∧
    (result = err () → Parser.be8 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 8 then
    return err ()
  let v :=
    ((((((r[0].toUInt64 <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[2].toUInt64) <<< 8 |||
      r[3].toUInt64) <<< 8 ||| r[4].toUInt64) <<< 8 ||| r[5].toUInt64) <<< 8 |||
      r[6].toUInt64) <<< 8 ||| r[7].toUInt64
  r.advance 8
  return ok v

mp prove readBE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readBE8.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readBE8.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.be8_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 8 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 8 hx.1 hx.2,
        Parser.be8_eq_some]
      have hlt8 : 8 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_eight_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt8
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      have he2 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 2 (by omega)
      have he3 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 3 (by omega)
      have he4 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 4 (by omega)
      have he5 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 5 (by omega)
      have he6 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 6 (by omega)
      have he7 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 7 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1, ← he2, ← he3, ← he4, ← he5, ← he6, ← he7]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨hlt8, decodeBE_eight _ _ _ _ _ _ _ _, trivial⟩
    · intro h
      cases h

-- Read a little-endian 8-byte unsigned integer from `r`.
public mp def atomic readLE8 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.le8 r.bytes = some (v.toNat, r'.bytes)) ∧
    (result = err () → Parser.le8 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 8 then
    return err ()
  let v :=
    ((((((r[7].toUInt64 <<< 8 ||| r[6].toUInt64) <<< 8 ||| r[5].toUInt64) <<< 8 |||
      r[4].toUInt64) <<< 8 ||| r[3].toUInt64) <<< 8 ||| r[2].toUInt64) <<< 8 |||
      r[1].toUInt64) <<< 8 ||| r[0].toUInt64
  r.advance 8
  return ok v

mp prove readLE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readLE8.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [readLE8.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post.then =>
    constructor
    · intro v hv
      cases hv
    · intro _
      rw [window_rest_eq, Parser.le8_eq_none, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try simp only [Window.start_lo, Window.start_hi] at hlt
      omega
  case post.else =>
    constructor
    · intro v hv
      injection hv with hv'
      subst hv'
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + 8 ∧
          _ = ‹Window 0 r_data.toList.length›.hi := ‹_›
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [Window.start_lo, Window.start_hi] at *
      rw [window_rest_eq, window_rest_eq, Window.rest_advance r_data _ _ 8 hx.1 hx.2,
        Parser.le8_eq_some]
      have hlt8 : 8 ≤ (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
        rw [Window.rest_length_of_slice]
        try simp only [Window.start_lo] at *
        omega
      have htake := take_eight_eq (Window.rest r_data ‹Window 0 r_data.toList.length›) hlt8
      have he0 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 0 (by omega)
      have he1 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 1 (by omega)
      have he2 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 2 (by omega)
      have he3 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 3 (by omega)
      have he4 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 4 (by omega)
      have he5 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 5 (by omega)
      have he6 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 6 (by omega)
      have he7 := reader_elem_eq r_data ‹Window 0 r_data.toList.length› 7 (by omega)
      try simp only [Nat.add_zero] at he0
      rw [htake, ← he0, ← he1, ← he2, ← he3, ← he4, ← he5, ← he6, ← he7]
      simp only [Nat.zero_add, Nat.add_zero]
      exact ⟨hlt8, decodeLE_eight _ _ _ _ _ _ _ _, trivial⟩
    · intro h
      cases h

end

-- Consume `lit` from the front of `r`, or fail atomically when `r` does not start with `lit`.
public mp def atomic expectTag (r : &mut Reader UInt8) (lit : &[UInt8]) ensures
  (result = ok () → Parser.tag lit.toList r.bytes = some ((), r'.bytes)) ∧
    (result = err () → Parser.tag lit.toList r.bytes = none) :
  Result Unit Unit := do
  if r.len < lit.len then
    return err ()
  let s := r.restSlice
  if !sliceIsPrefix s lit then
    return err ()
  r.advance lit.len
  return ok ()

mp prove expectTag by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold expectTag.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try have := lit.bounded
        try simp only [decide_eq_true_eq] at *
        try
          simp only [expectTag.Pre, sliceIsPrefix.Pre, Window.start_lo, Window.start_hi, Slice.len,
            Slice.toList_toVector, Nat.zero_add, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded]
        | ( try simp only [Nat.zero_add, Nat.add_zero] at *
            assumption)
        | ( split
            · first
              | assumption
              | contradiction
            · first
              | assumption
              | contradiction)
        | exact slice_sub_witness _ _ _ (by omega)
        | exact slice_sub_witness_simp _ _ _ (by omega))
  case post.then =>
    constructor
    · intro h
      cases h
    · intro _
      rw [window_rest_eq, Parser.tag_eq_none, Bool.eq_false_iff]
      intro hp
      rw [Parser.isPrefixOf_iff_take, Window.rest_length_of_slice] at hp
      have := Window.inside ‹Window 0 r_data.toList.length›
      try simp only [decide_eq_true_eq] at *
      try simp only [Window.start_lo, Window.start_hi, Slice.len] at *
      omega
  case post.else.then =>
    constructor
    · intro h
      cases h
    · intro _
      have := Window.inside ‹Window 0 r_data.toList.length›
      simp only [sliceIsPrefix.Post, Window.start_lo, Window.start_hi, Slice.toList_toVector,
        Nat.zero_add, and_self, ↓reduceIte] at *
      have hsub := slice_sub_eq_rest_simp r_data _ ‹Window 0 r_data.toList.length› ‹_›
      have hpc := isPrefixOf_congr (‹Slice.toList _ = lit.toList›) hsub
      have hfalse : ‹Bool› = false := by
        cases ‹Bool›
        · rfl
        · simp at h_then
      rw [hpc] at h_sliceIsPrefix
      rw [window_rest_eq, Parser.tag_eq_none, ← h_sliceIsPrefix, hfalse]
  case post.else.else =>
    constructor
    · intro _
      have := Window.inside ‹Window 0 r_data.toList.length›
      simp only [sliceIsPrefix.Post, Window.start_lo, Window.start_hi, Slice.toList_toVector,
        Nat.zero_add, and_self, ↓reduceIte] at *
      have hx :
        _ = ‹Window 0 r_data.toList.length›.lo + lit.toList.length ∧
          _ = ‹Window 0 r_data.toList.length›.hi :=
        ‹_›
      have hlit := lit.bounded
      have hsub := slice_sub_eq_rest_simp r_data _ ‹Window 0 r_data.toList.length› ‹_›
      have hpc := isPrefixOf_congr (‹Slice.toList _ = lit.toList›) hsub
      try simp only [Window.pos, Window.end, Slice.len, decide_eq_true_eq] at *
      rw [window_rest_eq, window_rest_eq,
        Window.rest_advance r_data _ _ lit.toList.length hx.1 hx.2, Parser.tag_eq_some]
      have hfalse : ¬(!‹Bool› = true) := ‹_›
      have htrue : ‹Bool› = true := by
        cases ‹Bool›
        · simp at hfalse
        · rfl
      have hpref :
        lit.toList.isPrefixOf (Window.rest r_data ‹Window 0 r_data.toList.length›) = true := by
        rw [hpc] at h_sliceIsPrefix
        rw [← h_sliceIsPrefix, htrue]
      exact ⟨hpref, rfl⟩
    · intro h
      cases h

-- Strip a trailing `\r\n` or `\n` from `r` via `dropBack` when `r.len ≤ maxLen`.
public mp def atomic stripLineEnd (r : &mut Reader UInt8) (maxLen : usize) ensures
  (result = ok () → Parser.takeLine maxLen r.bytes = some (r'.bytes, [])) ∧
    (result = err () → Parser.takeLine maxLen r.bytes = none) :
  Result Unit Unit := do
  if r.len == 0 then
    return err ()
  if r.len > maxLen then
    return err ()
  if r[r.len - 1] != '\n' then
    return err ()
  if r.len ≥ 2 then
    if r[r.len - 2] == '\r' then
      r.dropBack 2
    else
      r.dropBack 1
  else
    r.dropBack 1
  return ok ()

mp prove stripLineEnd by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stripLineEnd.Post
        mp_split_hyps
        try have := r.inside
        try have := r_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [stripLineEnd.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Scalar.toNat,
            id_eq, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat'
                (first
                  | omega
                  | apply And.intro)
              done)
        | grind [Window.inside, Slice.bounded])
  try
    (case post.then =>
        constructor
        · intro h
          cases h
        · intro _
          apply Parser.takeLine_eq_none
          left
          rw [window_rest_eq, Window.rest_length_of_slice]
          try simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, beq_iff_eq] at *
          omega)
  case post.else.then =>
    constructor
    · intro h
      cases h
    · intro _
      apply Parser.takeLine_eq_none
      right
      left
      rw [window_rest_eq, Window.rest_length_of_slice]
      have h := @of_decide_eq_true _ _ h_then
      simp only [Window.start_lo, Window.start_hi] at h
      exact h
  case post.else.else.then =>
    constructor
    · intro h
      cases h
    · intro _
      apply Parser.takeLine_eq_none
      right
      right
      have := r.inside
      try
        simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, beq_iff_eq, bne_iff_ne,
          Nat.zero_add] at *
      have he := reader_elem_eq r_data r (r.hi - r.lo - 1) (by omega)
      rw [List.getElem?_eq_getElem
          (by
            rw [Window.rest_length_of_slice]
            omega)]
      simp only [ne_eq, Option.some.injEq]
      intro hlf
      have hne : _ ≠ ('\n' : UInt8) := ‹_›
      have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
        Window.rest_length_of_slice r_data r
      have hq1 : (Window.rest r_data r)[r.hi - r.lo - 1]? = some 10 := by
        rw [← hrestlen,
          List.getElem?_eq_getElem
            (by
              rw [hrestlen]
              omega)]
        exact congrArg some hlf
      rw [List.getElem?_eq_getElem
          (by
            rw [hrestlen]
            omega),
        Option.some.injEq, ← he] at hq1
      exact hne (by simpa [show (10 : UInt8) = 0x0a from rfl] using hq1)
  case post.else.else.else.then.then =>
    have := r.inside
    try
      simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, beq_iff_eq, bne_iff_ne] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    constructor
    · intro _
      have hr' : Window.rest r_data x = (Window.rest r_data r).take (r.len - 2) :=
        Window.rest_dropBack r_data r x 2 (by omega) (by omega)
      change Parser.takeLine maxLen (Window.rest r_data r) = some (Window.rest r_data x, [])
      have hlen_le : (Window.rest r_data r).length ≤ maxLen := by
        rw [hrestlen]
        have hnot : ¬(maxLen < r.hi - r.lo) := fun hlt => h_else_2 (decide_eq_true hlt)
        omega
      have hpos : 1 ≤ (Window.rest r_data r).length := by
        rw [hrestlen]
        omega
      have hlf : (Window.rest r_data r)[(Window.rest r_data r).length - 1]? = some 0x0a := by
        have he := reader_elem_eq r_data r (r.hi - r.lo - 1) (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [hrestlen]
        rw [← he]
        simp_all [Slice.toVector]
      have h2 : 2 ≤ (Window.rest r_data r).length := by
        rw [hrestlen]
        omega
      have hcr : (Window.rest r_data r)[(Window.rest r_data r).length - 2]? = some 0x0d := by
        have he2 := reader_elem_eq r_data r (r.hi - r.lo - 2) (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [hrestlen]
        rw [← he2]
        simp_all [Slice.toVector]
      unfold Parser.takeLine
      rw [ite_eq_left hlen_le, ite_eq_left ⟨hpos, hlf⟩, ite_eq_left ⟨h2, hcr⟩, hr',
        hrestlen]
      try simp [Window.len]
    · intro h
      cases h
  case post.else.else.else.then.else =>
    have := r.inside
    try
      simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, beq_iff_eq, bne_iff_ne] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    constructor
    · intro _
      have hr' : Window.rest r_data x = (Window.rest r_data r).take (r.len - 1) :=
        Window.rest_dropBack r_data r x 1 (by omega) (by omega)
      change Parser.takeLine maxLen (Window.rest r_data r) = some (Window.rest r_data x, [])
      have hlen_le : (Window.rest r_data r).length ≤ maxLen := by
        rw [hrestlen]
        have hnot : ¬(maxLen < r.hi - r.lo) := fun hlt => h_else_2 (decide_eq_true hlt)
        omega
      have hpos : 1 ≤ (Window.rest r_data r).length := by
        rw [hrestlen]
        omega
      have hlf : (Window.rest r_data r)[(Window.rest r_data r).length - 1]? = some 0x0a := by
        have he := reader_elem_eq r_data r (r.hi - r.lo - 1) (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [hrestlen]
        rw [← he]
        simp_all [Slice.toVector]
      have hncr : (Window.rest r_data r)[(Window.rest r_data r).length - 2]? ≠ some 0x0d := by
        have he2 := reader_elem_eq r_data r (r.hi - r.lo - 2) (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [hrestlen, ne_eq, Option.some.injEq]
        rw [← he2]
        intro h13
        have hne : ¬(_ = ('\r' : UInt8)) := ‹_›
        apply hne
        have h13' : (13 : UInt8) = 0x0d := rfl
        simpa [Slice.toVector, h13'] using h13
      unfold Parser.takeLine
      rw [ite_eq_left hlen_le, ite_eq_left ⟨hpos, hlf⟩,
        ite_eq_right (fun ⟨_, h⟩ => hncr h), hr',
        hrestlen]
      try simp [Window.len]
    · intro h
      cases h
  case post.else.else.else.else =>
    have := r.inside
    try
      simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, beq_iff_eq, bne_iff_ne] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    constructor
    · intro _
      have hr' : Window.rest r_data x = (Window.rest r_data r).take (r.len - 1) :=
        Window.rest_dropBack r_data r x 1 (by omega) (by omega)
      change Parser.takeLine maxLen (Window.rest r_data r) = some (Window.rest r_data x, [])
      have hlen_le : (Window.rest r_data r).length ≤ maxLen := by
        rw [hrestlen]
        have hnot : ¬(maxLen < r.hi - r.lo) := fun hlt => h_else_2 (decide_eq_true hlt)
        omega
      have hpos : 1 ≤ (Window.rest r_data r).length := by
        rw [hrestlen]
        omega
      have hlf : (Window.rest r_data r)[(Window.rest r_data r).length - 1]? = some 0x0a := by
        have he := reader_elem_eq r_data r (r.hi - r.lo - 1) (by omega)
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [hrestlen]
        rw [← he]
        simp_all [Slice.toVector]
      have hnot2 : ¬(2 ≤ (Window.rest r_data r).length) := by
        rw [hrestlen]
        exact fun h2 => h_else_4 (decide_eq_true h2)
      unfold Parser.takeLine
      rw [ite_eq_left hlen_le, ite_eq_left ⟨hpos, hlf⟩,
        ite_eq_right (fun ⟨h2, _⟩ => hnot2 h2), hr',
        hrestlen]
      try simp [Window.len]
    · intro h
      cases h

-- Read a 4-byte big-endian length prefix bounded by `maxLen` and copy its payload into `out`.
public mp def atomic readLengthPrefixed (r : &mut Reader UInt8) (maxLen : usize)
  (out : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        Parser.lengthPrefixed maxLen r.bytes = some (out'.toList.take n, r'.bytes) ∧
          n ≤ maxLen ∧ n ≤ out.len) ∧
    (result = err () →
      Parser.lengthPrefixed maxLen r.bytes = none ∨
        (∃ payload tail,
          Parser.lengthPrefixed maxLen r.bytes = some (payload, tail) ∧
            out.len < payload.length)) :
  Result Unit usize := do
  if r.len < 4 then
    return err ()
  let n := (BE4.get ⟨#v[r[0], r[1], r[2], r[3]]⟩).toUsize
  if n > maxLen then
    return err ()
  if n > out.len then
    return err ()
  if r.len - 4 < n then
    return err ()
  r.advance 4
  let s := r.takeSlice n
  copySlice (&mut out) s
  return ok n

mp prove readLengthPrefixed by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success show ∀ n, _
        fail_if_success show copySlice.Pre _ _
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try have := out.bounded
        simp only [readLengthPrefixed.Pre, BE4.get.Post, Window.start_lo, Window.start_hi,
          Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Nat.zero_add, Nat.add_zero,
          Nat.sub_zero, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, decide_eq_true_eq] at *
        try
          (have :
              ¬(‹Window 0 r_data.toList.length›.hi -
                ‹Window 0 r_data.toList.length›.lo - 4 <
                  ‹UInt64›.toNat) :=
              fun h => h_else_4 (decide_eq_true h))
        first
        | repeat' (
            apply And.intro
            all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case pre.Millipede.Lib.Codec.copySlice.else.else.else.else =>
    unfold copySlice.Pre
    have := Window.inside ‹Window 0 r_data.toList.length›
    simp only [Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, decide_eq_true_eq,
      and_self, ↓reduceIte] at *
    have hdst : _ = out.toList := ‹_ = out.toList›
    rw [hdst]
    have hsrc_le := slice_sub_len_le ‹if _ = 0 ∧ _ then _ else _›
    exact Nat.le_trans hsrc_le (by omega)
  all_goals
    try (
        show _ ≤ out.toList.length ∧ _
        try simp only [Vector.length_toList]
        exact ⟨Nat.le_refl _, by rw [‹Slice.toList _ = out.toList›]⟩)
  · constructor
    · intro _ h
      cases h
    · intro _
      left
      rw [window_rest_eq, Parser.lengthPrefixed_eq_none]
      left
      rw [Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try
        simp only [Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi,
          Scalar.toNat, id_eq] at hlt
      omega
  · have := Window.inside ‹Window 0 r_data.toList.length›
    try
      simp only [Window.pos, Window.end, Window.start_lo, Window.start_hi, Scalar.toNat, id_eq,
        decide_eq_true_eq, Slice.toList_ofVector, List.map_cons, List.map_nil] at *
    constructor
    · intro _ h
      cases h
    · intro _
      left
      rw [window_rest_eq, Parser.lengthPrefixed_eq_none]
      right
      let w0 : Window 0 r_data.toList.length := ‹Window 0 r_data.toList.length›
      let lenVal : Nat := ‹UInt64›.toNat
      have hw4 : 4 ≤ w0.hi - w0.lo := by
        dsimp only [w0] at *
        omega
      refine ⟨lenVal, (Window.rest r_data w0).drop 4, ?_, ?_⟩
      · have htake :=
          take_four_eq (Window.rest r_data w0)
            (by
              rw [Window.rest_length_of_slice]
              exact hw4)
        have he0 := reader_elem_eq r_data w0 0 (by omega)
        have he1 := reader_elem_eq r_data w0 1 (by omega)
        have he2 := reader_elem_eq r_data w0 2 (by omega)
        have he3 := reader_elem_eq r_data w0 3 (by omega)
        try simp only [Nat.add_zero] at he0
        rw [Parser.be4_eq_some, htake, ← he0, ← he1, ← he2, ← he3]
        have hlen4 : 4 ≤ (Window.rest r_data w0).length := by
          rw [Window.rest_length_of_slice]
          exact hw4
        refine ⟨hlen4, ?_, rfl⟩
        simpa [lenVal, Slice.toVector] using h_get.1.symm
      · left
        dsimp only [w0, lenVal] at *
        omega
  · have := Window.inside ‹Window 0 r_data.toList.length›
    let w0 : Window 0 r_data.toList.length := ‹Window 0 r_data.toList.length›
    let lenVal : Nat := ‹UInt64›.toNat
    try
      simp only [Window.pos, Window.end, Window.start_lo, Window.start_hi, Scalar.toNat, id_eq,
        Slice.len, decide_eq_true_eq, Slice.toList_ofVector, List.map_cons, List.map_nil] at *
    have hw4 : 4 ≤ w0.hi - w0.lo := by
      dsimp only [w0] at *
      omega
    constructor
    · intro _ h
      cases h
    · intro _
      have htake :=
        take_four_eq (Window.rest r_data w0)
          (by
            rw [Window.rest_length_of_slice]
            exact hw4)
      have he0 := reader_elem_eq r_data w0 0 (by omega)
      have he1 := reader_elem_eq r_data w0 1 (by omega)
      have he2 := reader_elem_eq r_data w0 2 (by omega)
      have he3 := reader_elem_eq r_data w0 3 (by omega)
      try simp only [Nat.add_zero] at he0
      have hbe4 :
        Parser.be4 (Window.rest r_data w0) = some (lenVal, (Window.rest r_data w0).drop 4) := by
        rw [Parser.be4_eq_some, htake, ← he0, ← he1, ← he2, ← he3]
        refine
          ⟨(by
              rw [Window.rest_length_of_slice]
              exact hw4), ?_, rfl⟩
        simpa [lenVal, Slice.toVector] using h_get.1.symm
      rw [window_rest_eq]
      by_cases hfit : lenVal ≤ (Window.rest r_data w0).length - 4
      · right
        refine
          ⟨((Window.rest r_data w0).drop 4).take lenVal,
            ((Window.rest r_data w0).drop 4).drop lenVal, ?_, ?_⟩
        · rw [Parser.lengthPrefixed_eq_some]
          refine
            ⟨lenVal, (Window.rest r_data w0).drop 4, hbe4, ?_,
              (by
                rw [List.length_drop]
                exact hfit), rfl, rfl⟩
          dsimp only [w0, lenVal] at *
          omega
        · rw [List.length_take_of_le
              (by
                rw [List.length_drop]
                exact hfit)]
          dsimp only [lenVal] at *
          omega
      · left
        rw [Parser.lengthPrefixed_eq_none]
        right
        refine ⟨lenVal, (Window.rest r_data w0).drop 4, hbe4, Or.inr ?_⟩
        dsimp only [w0, lenVal] at *
        simp only [List.length_drop, Window.rest_length_of_slice] at *
        omega
  · have := Window.inside ‹Window 0 r_data.toList.length›
    let w0 : Window 0 r_data.toList.length := ‹Window 0 r_data.toList.length›
    let lenVal : Nat := ‹UInt64›.toNat
    try
      simp only [Window.pos, Window.end, Window.start_lo, Window.start_hi, Scalar.toNat, id_eq,
        Slice.len, decide_eq_true_eq, Slice.toList_ofVector, List.map_cons, List.map_nil] at *
    have hw4 : 4 ≤ w0.hi - w0.lo := by
      dsimp only [w0] at *
      omega
    constructor
    · intro _ h
      cases h
    · intro _
      left
      rw [window_rest_eq, Parser.lengthPrefixed_eq_none]
      right
      have htake :=
        take_four_eq (Window.rest r_data w0)
          (by
            rw [Window.rest_length_of_slice]
            exact hw4)
      have he0 := reader_elem_eq r_data w0 0 (by omega)
      have he1 := reader_elem_eq r_data w0 1 (by omega)
      have he2 := reader_elem_eq r_data w0 2 (by omega)
      have he3 := reader_elem_eq r_data w0 3 (by omega)
      try simp only [Nat.add_zero] at he0
      have hbe4 :
        Parser.be4 (Window.rest r_data w0) = some (lenVal, (Window.rest r_data w0).drop 4) := by
        rw [Parser.be4_eq_some, htake, ← he0, ← he1, ← he2, ← he3]
        refine
          ⟨(by
              rw [Window.rest_length_of_slice]
              exact hw4), ?_, rfl⟩
        simpa [lenVal, Slice.toVector] using h_get.1.symm
      refine ⟨lenVal, (Window.rest r_data w0).drop 4, hbe4, ?_⟩
      right
      dsimp only [w0, lenVal] at *
      simp only [List.length_drop, Window.rest_length_of_slice] at *
      exact of_decide_eq_true ‹decide (_ < _) = true›
  · have h0 := Window.inside ‹Window 0 r_data.toList.length›
    let w0 : Window 0 r_data.toList.length := ‹Window 0 r_data.toList.length›
    let lenVal : Nat := ‹UInt64›.toNat
    try simp only [and_self, ↓reduceIte] at *
    have hw4 : 4 ≤ w0.hi - w0.lo := by
      dsimp only [w0] at *
      omega
    have hw_bounds : w0.lo ≤ w0.hi ∧ w0.hi ≤ r_data.toList.length := ⟨h0.2.1, h0.2.2.1⟩
    have hlen_max : lenVal ≤ maxLen := by
      dsimp only [lenVal] at *
      omega
    have hlen_out : lenVal ≤ out.toList.length := by
      dsimp only [lenVal] at *
      omega
    have hlen_fit : lenVal ≤ w0.hi - w0.lo - 4 := by
      dsimp only [w0, lenVal] at *
      have :
        ¬(‹Window 0 r_data.toList.length›.hi - ‹Window 0 r_data.toList.length›.lo - 4 <
            ‹UInt64›.toNat) :=
        fun hlt => h_else_4 (decide_eq_true hlt)
      omega
    constructor
    · try
        intro nVal hn
        injection hn with hn
        subst hn
      have htake :=
        take_four_eq (Window.rest r_data w0)
          (by
            rw [Window.rest_length_of_slice]
            exact hw4)
      have he0 := reader_elem_eq r_data w0 0 (by omega)
      have he1 := reader_elem_eq r_data w0 1 (by omega)
      have he2 := reader_elem_eq r_data w0 2 (by omega)
      have he3 := reader_elem_eq r_data w0 3 (by omega)
      try simp only [Nat.add_zero] at he0
      have hbe4 :
        Parser.be4 (Window.rest r_data w0) = some (lenVal, (Window.rest r_data w0).drop 4) := by
        rw [Parser.be4_eq_some, htake, ← he0, ← he1, ← he2, ← he3]
        refine
          ⟨(by
              rw [Window.rest_length_of_slice]
              exact hw4), ?_, rfl⟩
        simpa [lenVal, Slice.toVector] using h_get.1.symm
      have hstep :
        ∀ (w2 w1 : Window w0.lo w0.hi) (xs : Slice UInt8),
          w1.lo = w2.lo + lenVal ∧ w1.hi = w2.hi →
            w2.lo = w0.lo + 4 ∧ w2.hi = w0.hi →
            (if w2.lo = 0 ∧ w2.lo + lenVal - w2.lo = r_data.toList.length then
              xs.toList = r_data.toList
            else xs.toList = (r_data.toList.drop w2.lo).take (w2.lo + lenVal - w2.lo)) →
            a.toList.take xs.toList.length = xs.toList →
            (Parser.lengthPrefixed maxLen (Window.rest r_data w0) =
                some (a.toList.take lenVal, Window.rest r_data w1) ∧
              lenVal ≤ maxLen ∧ lenVal ≤ out.toList.length) := by
        intro w2 w1 xs ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩ hsub hc
        rw [hlo2] at hsub
        have hs : xs.toList = (r_data.toList.drop (w0.lo + 4)).take lenVal :=
          slice_sub_eq_take_simp r_data xs (w0.lo + 4) lenVal (Nat.le_trans (by omega) hw_bounds.2)
            hsub
        have hw4_in :
          0 ≤ w0.lo + 4 ∧
            w0.lo + 4 ≤ w0.hi ∧
              w0.hi ≤ r_data.toList.length ∧ r_data.toList.length ≤ sizeMax :=
          ⟨by omega, by omega, hw_bounds.2, h0.2.2.2⟩
        have hslice :
          (r_data.toList.drop (w0.lo + 4)).take lenVal =
            ((Window.rest r_data w0).drop 4).take lenVal := by
          rw [← Window.rest_advance r_data w0 ⟨w0.lo + 4, w0.hi, hw4_in⟩ 4 rfl rfl]
          exact
            Window.rest_take_eq r_data ⟨w0.lo + 4, w0.hi, hw4_in⟩ lenVal
              (by
                simp only [Window.len]
                omega)
        have hrest : Window.rest r_data w1 = ((Window.rest r_data w0).drop 4).drop lenVal := by
          rw [Window.rest_advance r_data ⟨w0.lo + 4, w0.hi, hw4_in⟩ w1 lenVal
            (by rw [hlo1, hlo2])
              (by rw [hhi1, hhi2])]
          rw [Window.rest_advance r_data w0 ⟨w0.lo + 4, w0.hi, hw4_in⟩ 4 rfl rfl]
        refine ⟨?_, hlen_max, hlen_out⟩
        rw [Parser.lengthPrefixed_eq_some]
        refine ⟨lenVal, (Window.rest r_data w0).drop 4, hbe4, hlen_max, ?_, ?_, hrest⟩
        · rw [List.length_drop, Window.rest_length_of_slice]
          exact hlen_fit
        · have hlenx : xs.toList.length = lenVal := by
            rw [hs,
              List.length_take_of_le
                (by
                  rw [List.length_drop]
                  have : w0.lo + 4 + lenVal ≤ r_data.toList.length := by omega
                  omega)]
          rw [hlenx, hs, hslice] at hc
          exact hc
      rw [window_rest_eq, window_rest_eq]
      apply hstep
      · first
        | assumption
        | exact ⟨by assumption, by assumption⟩
      · first
        | assumption
        | exact ⟨by assumption, by assumption⟩
      · assumption
      · rw [‹a.toList = _›]
        exact h_copySlice
    · intro h
      cases h
  all_goals
    ( try have := Window.inside ‹Window 0 r_data.toList.length›
      try have := r_data.bounded
      try have := out.bounded
      try
        (have : ¬(‹Window 0 r_data.toList.length›.hi -
            ‹Window 0 r_data.toList.length›.lo < 4) :=
            fun h => h_else (decide_eq_true h))
      simp only [sizeMax_eq] at *
      exfalso
      first
      | omega
      | grind [Window.inside, Slice.bounded])

section
set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Copy all remaining bytes of `r` into `out`, consuming `r` on success.
public mp def atomic copyToSlice (r : &mut Reader (Labeled ℓ UInt8))
    (out : &mut [Labeled ℓ UInt8]) ensures
  (∀ n,
      result = ok n →
        n = r.bytes.length ∧ n ≤ out.len ∧ out'.toList.take n = r.bytes ∧ r'.bytes = []) ∧
    (result = err () → out.len < r.bytes.length) :
  Result Unit usize := do
  if r.len > out.len then
    return err ()
  let n := r.len
  let s := r.takeSlice n
  copySlice (&mut out) s
  return ok n

mp prove copyToSlice by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success show ∀ n, _
        fail_if_success show copySlice.Pre _ _
        mp_split_hyps
        try have := r.inside
        try have := r_data.bounded
        try have := out.bounded
        simp only [copyToSlice.Pre, Window.start_lo, Window.start_hi, Slice.len,
          Slice.toList_toVector, Slice.toList_ofVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
          Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        first
        | repeat' (
            apply And.intro
            all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case pre.Millipede.Lib.Codec.copySlice.else =>
    unfold copySlice.Pre
    have := r.inside
    simp only [Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, and_self,
      ↓reduceIte] at *
    have hdst : _ = out.toList := ‹Slice.toList _ = out.toList›
    rw [hdst]
    exact
      Nat.le_trans (slice_sub_len_le ‹if r.lo = 0 ∧ _ then _ else _›)
        (Nat.le_of_not_lt fun hlt => h_else (decide_eq_true hlt))
  case post.then =>
    constructor
    · intro _ h
      cases h
    · intro _
      rw [window_rest_eq, Window.rest_length_of_slice]
      have hlt := of_decide_eq_true h_then
      try
        simp only [Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi,
          Scalar.toNat_usize, Scalar.toNat, id_eq, Slice.len] at hlt
      omega
  all_goals
    try (
        show _ ≤ out.toList.length ∧ _
        have := out.bounded
        try simp only [Vector.length_toList, sizeMax_eq] at *
        refine ⟨by omega, ?_⟩
        first
        | omega
        | rw [‹Slice.toList _ = out.toList›])
  case post.else =>
    simp only [copySlice.Post] at *
    have := r.inside
    simp only [Slice.len, and_self, ↓reduceIte] at *
    refine
      ⟨?_, by
        intro h
        cases h⟩
    intro nVal hn
    injection hn with hn
    subst hn
    have hsub :=
      ‹if r.lo = 0 ∧ r.lo + (r.hi - r.lo) - r.lo = r_data.toList.length then _ = r_data.toList
        else _ = List.take (r.lo + (r.hi - r.lo) - r.lo) (List.drop r.lo r_data.toList)›
    have hs := slice_sub_eq_take_simp r_data _ r.lo (r.hi - r.lo) (by omega) hsub
    have hslen := congrArg List.length hs
    simp only [List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : r.hi - r.lo ≤ r_data.toList.length - r.lo)] at hslen
    rw [window_rest_eq, window_rest_eq, Window.rest_length_of_slice]
    refine ⟨rfl, Nat.le_of_not_lt (fun hlt => h_else (decide_eq_true hlt)), ?_, ?_⟩
    · rw [‹a.toList = _›, ← hslen, h_copySlice, hs]
    · exact Window.rest_empty r_data _ (by omega)
  all_goals
    ( try have := r.inside
      try have := r_data.bounded
      try have := out.bounded
      simp only [sizeMax_eq] at *
      exfalso
      first
      | omega
      | grind [Window.inside, Slice.bounded])

end

-- Return the index of the first occurrence of `b` in `r`, or `r.len` if `b` is absent.
public mp def findByte (r : &mut Reader UInt8) (b : UInt8) ensures
  result ≤ r.len ∧ result = (r.bytes.takeWhile (· != UInt8.ofNat b)).length ∧ r' = r.start :
  usize := do
  let s := r.restSlice
  let mut idx := r.len
  let mut i : usize := 0
  for x in s
      invariant pref _ =>
      i' = pref.length ∧
        i' ≤ r.len ∧
        idx' ≤ r.len ∧
        (idx' < r.len → idx' < i' ∧ r.bytes[idx']? = some b) ∧
        (∀ j, j < min idx' i' → r.bytes[j]? ≠ some b) do
    if idx == r.len then
      if x == b then
        idx := i
    i := i + 1
  return idx

mp prove findByte by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_limit.x =>
    have := r.inside
    have := r_data.bounded
    simp only [Window.start_lo, Window.start_hi, Scalar.toNat_usize, sizeMax_eq] at *
    omega
  case loop_entry.x => simp [Window.start_lo, Window.start_hi]
  case loop_step.x.then.then =>
    obtain ⟨hi_eq, hi_le, _, _, hprev⟩ := hinv
    have := hsp
    have := r.inside
    simp only [Window.start_lo, Window.start_hi, List.length_append, List.length_singleton,
      beq_iff_eq, Nat.zero_add, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    refine ⟨by omega, by omega, by omega, fun _ => ⟨by omega, ?_⟩, fun j hj => ?_⟩
    · have he :=
        reader_elem_eq r_data r pref.length
          (by
            simp only [Window.len]
            omega)
      rw [List.getElem?_eq_getElem
          (by
            rw [Window.rest_length_of_slice]
            omega)]
      simp only [Option.some.injEq, hi_eq]
      change
        (Window.rest r_data r)[pref.length]'(by
              rw [Window.rest_length_of_slice]
              omega) =
          b
      rw [← he]
      simpa [Slice.toVector, hsp.1] using h_then_2
    · exact hprev j (by omega)
  case loop_step.x.then.else =>
    obtain ⟨hi_eq, _, hidx_le, hhit, hprev⟩ := hinv
    have := hsp
    have := r.inside
    simp only [Window.start_lo, Window.start_hi, List.length_append, List.length_singleton,
      beq_iff_eq, Nat.zero_add, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    refine ⟨by omega, by omega, by omega, fun h => ?_, fun j hj => ?_⟩
    · obtain ⟨_, hget⟩ := hhit h
      exact ⟨by omega, hget⟩
    · rw [hi_eq] at hj
      have hmin : min idx' (pref.length + 1) = pref.length + 1 := Nat.min_eq_right (by omega)
      rw [hmin] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hprev j (by omega)
      · have he :=
          reader_elem_eq r_data r pref.length
            (by
              simp only [Window.len]
              omega)
        rw [List.getElem?_eq_getElem
            (by
              rw [Window.rest_length_of_slice]
              omega)]
        simp only [ne_eq, Option.some.injEq]
        intro hx
        rw [← he] at hx
        exact ‹¬(_ = b)› (by simpa [Slice.toVector, hsp.1] using hx)
  case loop_step.x.else =>
    obtain ⟨hi_eq, hi_le, hidx_le, hhit, hprev⟩ := hinv
    have := hsp
    have := r.inside
    simp only [Window.start_lo, Window.start_hi, List.length_append, List.length_singleton,
      beq_iff_eq, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    refine ⟨by omega, by omega, by omega, fun h => ?_, fun j hj => ?_⟩
    · obtain ⟨_, hget⟩ := hhit h
      exact ⟨by omega, hget⟩
    · obtain ⟨hlt, _⟩ := hhit (by omega)
      exact hprev j (by omega)
  case
    loop_exit.x =>
    simp only [findByte.Post, Window.len, Window.start_lo, Window.start_hi, Slice.len,
      range_usize_length] at *
    obtain ⟨hi_eq, _, hidx_le, hhit, hprev⟩ := hinv
    refine ⟨hidx_le, ?_, trivial⟩
    have hfull : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
    have htake :
      ∀ (l : List UInt8) (k : Nat),
        k ≤ l.length →
          (∀ j, j < k → l[j]? ≠ some b) →
          (k < l.length → l[k]? = some b) → (l.takeWhile (· != b)).length = k := by
      intro l k hk hpr hht
      induction l generalizing k with
      | nil =>
        simp at hk
        subst hk
        rfl
      | cons a l ih =>
        cases k with
        | zero =>
          have ha : a = b := by simpa using hht (by simp)
          subst ha
          simp
        | succ k =>
          have hne : a ≠ b := by simpa using hpr 0 (Nat.zero_lt_succ k)
          have hne' : (a != b) = true := bne_iff_ne.mpr hne
          simp only [List.takeWhile_cons, hne', ↓reduceIte, List.length_cons]
          congr 1
          apply ih k (by simpa using hk)
          · intro j hj
            simpa using hpr (j + 1) (Nat.succ_lt_succ hj)
          · intro hlt
            simpa using hht (Nat.succ_lt_succ hlt)
    have hr :=
      htake (Window.rest r_data r) idx' (by omega) (fun j hj => hprev j (by omega))
        (fun hlt => (hhit (by omega)).2)
    simpa only [UInt8.ofNat_toNat] using hr.symm
  all_goals
    ( try have := hsp
      try obtain ⟨hi_eq, hi_le, hidx_le, hhit, _⟩ := hinv
      have := r.inside
      have := r_data.bounded
      simp only [Window.start_lo, Window.start_hi, Scalar.toNat, id_eq, Scalar.bound,
        sizeMax_eq] at *
      exfalso
      omega)

-- Return `true` iff every byte `x` in `r` satisfies `lo ≤ x ∧ x ≤ hi`, leaving `r` unchanged.
public mp def allInRange (r : &mut Reader UInt8) (lo hi : UInt8) ensures
  result = r.bytes.all (fun b => decide (UInt8.ofNat lo ≤ b ∧ b ≤ UInt8.ofNat hi)) ∧
    r' = r.start :
  Bool := do
  let s := r.restSlice
  let mut sat := true
  for b in s
      invariant pref _ =>
      sat' = (r.bytes.take pref.length).all (fun x => decide (lo ≤ x ∧ x ≤ hi)) do
    if b < lo then
      sat := false
    else if b > hi then
      sat := false
  return sat

mp prove allInRange by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold allInRange.Post
        fail_if_success show _ = (List.all _ _)
        mp_split_hyps
        try have := r.inside
        try have := r_data.bounded
        try dsimp only at *
        try simp only [decide_eq_true_eq] at *
        try
          simp only [allInRange.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero,
            Scalar.toNat, id_eq, sizeMax_eq] at *
        try rw [window_rest_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded]
        | exact slice_sub_witness _ _ _ (by omega)
        | exact slice_sub_witness_simp _ _ _ (by omega))
  case loop_entry.b => simp
  case loop_step.b.then =>
    mp_split_hyps
    have := r.inside
    try dsimp only at *
    try
      simp only [Window.start_lo, Window.start_hi, Slice.len, List.length_append,
        List.length_singleton, Nat.zero_add, decide_eq_true_eq, UInt8.lt_iff_toNat_lt,
        UInt8.le_iff_toNat_le, Slice.toVector, Vector.getElem_mk, List.getElem_toArray,
        ‹_ = pref.length›] at *
    rw [window_rest_eq] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have he := reader_elem_eq r_data r pref.length (by omega)
    have hbad :
      decide
          (lo.toNat ≤ ((Window.rest r_data r)[pref.length]'(by omega)).toNat ∧
            ((Window.rest r_data r)[pref.length]'(by omega)).toNat ≤ hi.toNat) =
        false := by
      simp only [decide_eq_false_iff_not, not_and]
      intro hlo
      exfalso
      rw [← he] at hlo
      simp only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray] at hlo
      omega
    rw [hbad, Bool.and_false]
  · mp_split_hyps
    have := r.inside
    try dsimp only at *
    try
      simp only [Window.start_lo, Window.start_hi, Slice.len, List.length_append,
        List.length_singleton, Nat.zero_add, decide_eq_true_eq, UInt8.lt_iff_toNat_lt,
        UInt8.le_iff_toNat_le, Slice.toVector, Vector.getElem_mk, List.getElem_toArray,
        ‹_ = pref.length›] at *
    rw [window_rest_eq] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have he := reader_elem_eq r_data r pref.length (by omega)
    have hbad :
      decide
          (lo.toNat ≤ ((Window.rest r_data r)[pref.length]'(by omega)).toNat ∧
            ((Window.rest r_data r)[pref.length]'(by omega)).toNat ≤ hi.toNat) =
        false := by
      simp only [decide_eq_false_iff_not, not_and]
      intro _ hhi
      rw [← he] at hhi
      simp only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray] at hhi
      omega
    rw [hbad, Bool.and_false]
  · mp_split_hyps
    have := r.inside
    try dsimp only at *
    try
      simp only [Window.start_lo, Window.start_hi, Slice.len, List.length_append,
        List.length_singleton, Nat.zero_add, decide_eq_true_eq, UInt8.lt_iff_toNat_lt,
        UInt8.le_iff_toNat_le, Slice.toVector, Vector.getElem_mk, List.getElem_toArray,
        ‹_ = pref.length›] at *
    rw [window_rest_eq] at *
    have hrestlen : (Window.rest r_data r).length = r.hi - r.lo :=
      Window.rest_length_of_slice r_data r
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have he := reader_elem_eq r_data r pref.length (by omega)
    have hok :
      decide
          (lo.toNat ≤ ((Window.rest r_data r)[pref.length]'(by omega)).toNat ∧
            ((Window.rest r_data r)[pref.length]'(by omega)).toNat ≤ hi.toNat) =
        true := by
      simp only [decide_eq_true_eq]
      rw [← he]
      simp only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray]
      omega
    rw [hok, Bool.and_true]
    exact hinv
  · simp only [allInRange.Post, Window.start_lo, Window.start_hi, Slice.len,
      range_usize_length] at *
    rw [window_rest_eq] at *
    have hlen : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
    refine
      ⟨?_, by
        first
        | exact trivial
        | rfl⟩
    rw [hinv, ← hlen, List.take_length]
    simp [UInt8.ofNat_toNat]

-- Return `true` iff the remaining bytes of `r` equal `lit`, leaving `r` unchanged.
public mp def readerEq (r : &mut Reader UInt8) (lit : &[UInt8]) ensures
  result = decide (r.bytes = lit.toList) ∧ r' = r.start : Bool := do
  if r.len != lit.len then
    return false
  let s := r.restSlice
  return sliceIsPrefix s lit

mp prove readerEq by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold readerEq.Post
        mp_split_hyps
        try have := Window.inside ‹Window 0 r_data.toList.length›
        try have := r_data.bounded
        try have := lit.bounded
        try simp only [bne_iff_ne] at *
        try
          simp only [readerEq.Pre, sliceIsPrefix.Pre, Window.start_lo, Window.start_hi, Slice.len,
            Slice.toList_toVector, Nat.zero_add, Scalar.toNat, id_eq, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded]
        | ( try simp only [Nat.zero_add, Nat.add_zero] at *
            assumption)
        | ( split
            · first
              | assumption
              | contradiction
            · first
              | assumption
              | contradiction)
        | exact slice_sub_witness _ _ _ (by omega)
        | exact slice_sub_witness_simp _ _ _ (by omega))
  · simp only [readerEq.Post, Slice.len, bne_iff_ne] at *
    have hne : Window.rest r_data ‹Window 0 r_data.toList.length› ≠ lit.toList := fun h => by
      have := congrArg List.length h
      rw [Window.rest_length_of_slice] at this
      exact h_then this
    simp [hne]
  · simp only [readerEq.Post, sliceIsPrefix.Post, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Nat.zero_add, and_self, ↓reduceIte, bne_iff_ne] at *
    have := Window.inside ‹Window 0 r_data.toList.length›
    have hlen :
      lit.toList.length = (Window.rest r_data ‹Window 0 r_data.toList.length›).length := by
      rw [Window.rest_length_of_slice]
      exact (Classical.not_not.mp h_else).symm
    have hsub := slice_sub_eq_rest_simp r_data _ ‹Window 0 r_data.toList.length› ‹_›
    have hpc := isPrefixOf_congr (‹Slice.toList _ = lit.toList›) hsub
    rw [hpc] at h_sliceIsPrefix
    rw [h_sliceIsPrefix]
    refine ⟨?_, trivial⟩
    rw [Bool.eq_iff_iff, Parser.isPrefixOf_iff_take, decide_eq_true_iff]
    constructor
    · rintro ⟨_, htake⟩
      rw [hlen, List.take_length] at htake
      exact htake
    · intro heq
      rw [heq, List.take_length]
      exact ⟨Nat.le_refl _, rfl⟩

/-! ## Secrecy-polymorphic Writer combinators -/

section ConstantTime

set_option mp.constantTime true
-- Secrecy label shared by writer combinators and constant-time equality checks.
variable {ℓ : Secrecy}

-- Write one labeled byte to `w`.
public mp def writeU8 (w : &mut Writer (Labeled ℓ UInt8)) (b : Labeled ℓ UInt8) requires
  w.pos + 1 ≤ w.end ensures
  w'.bytes = w.bytes ++ [UInt8.ofNat b] ∧ w'.pos = w.pos + 1 ∧ w'.end = w.end : Unit := w.put b

mp prove writeU8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeU8.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeU8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeU8.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeU8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    have hset := written_set (Slice.toVector w_data) w.lo b (by omega)
    rw [‹x.lo = w.lo + 1›]
    simpa [Slice.toList_toVector, UInt8.ofNat_toNat] using hset

-- Write a labeled 2-byte big-endian unsigned integer to `w`.
public mp def writeBE2 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 16 ∧ w.pos + 2 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtBE 2 v ∧ w'.pos = w.pos + 2 ∧ w'.end = w.end : Unit := do
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove writeBE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeBE2.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeBE2.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeBE2.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeBE2.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtBE, encodeBE_two]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write a labeled 2-byte little-endian unsigned integer to `w`.
public mp def writeLE2 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 16 ∧ w.pos + 2 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtLE 2 v ∧ w'.pos = w.pos + 2 ∧ w'.end = w.end : Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8

mp prove writeLE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeLE2.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeLE2.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeLE2.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeLE2.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtLE, encodeLE, encodeBE_two]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write a labeled 4-byte big-endian unsigned integer to `w`.
public mp def writeBE4 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 32 ∧ w.pos + 4 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtBE 4 v ∧ w'.pos = w.pos + 4 ∧ w'.end = w.end : Unit := do
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove writeBE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeBE4.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeBE4.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeBE4.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeBE4.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtBE, encodeBE_four]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write a labeled 4-byte little-endian unsigned integer to `w`.
public mp def writeLE4 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 32 ∧ w.pos + 4 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtLE 4 v ∧ w'.pos = w.pos + 4 ∧ w'.end = w.end : Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8

mp prove writeLE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeLE4.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeLE4.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeLE4.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeLE4.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtLE, encodeLE, encodeBE_four]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write a labeled 8-byte big-endian unsigned integer to `w`.
public mp def writeBE8 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  w.pos + 8 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtBE 8 v ∧ w'.pos = w.pos + 8 ∧ w'.end = w.end : Unit := do
  w.put (v >>> 56 &&& 255).toUInt8
  w.put (v >>> 48 &&& 255).toUInt8
  w.put (v >>> 40 &&& 255).toUInt8
  w.put (v >>> 32 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove writeBE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeBE8.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeBE8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeBE8.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeBE8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtBE, encodeBE_eight]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write a labeled 8-byte little-endian unsigned integer to `w`.
public mp def writeLE8 (w : &mut Writer (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  w.pos + 8 ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtLE 8 v ∧ w'.pos = w.pos + 8 ∧ w'.end = w.end : Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 32 &&& 255).toUInt8
  w.put (v >>> 40 &&& 255).toUInt8
  w.put (v >>> 48 &&& 255).toUInt8
  w.put (v >>> 56 &&& 255).toUInt8

mp prove writeLE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold writeLE8.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeLE8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi,
            Scalar.toNat, id_eq, Scalar.bound, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.reduceToNat, and_255_lt, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold writeLE8.Post
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    simp only [writeLE8.Pre, Window.pos, Window.end, Window.start_lo, Window.start_hi] at *
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [Parser.fmtLE, encodeLE, encodeBE_eight]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    grind only [written_set, Slice.toList_toVector, and_255_lt, List.append_assoc, List.cons_append,
      List.nil_append]

-- Write all bytes of `src` to `w`.
public mp def writeBytes (w : &mut Writer (Labeled ℓ UInt8)) (src : &[Labeled ℓ UInt8]) requires
  w.pos + src.len ≤ w.end ensures
  w'.bytes = w.bytes ++ src.toList ∧ w'.pos = w.pos + src.len ∧ w'.end = w.end : Unit := do
  for b in src
      invariant pref _ =>
      w'.lo = w.lo + pref.length ∧
        w'.hi = w.hi ∧ w'.bytes = w.bytes ++ src.toList.take pref.length do
    w.put b

mp prove writeBytes by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold writeBytes.Post
        fail_if_success show _ ∧ _ = _ ∧ written _ _ = _
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try have := src.bounded
        try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
        try
          simp only [writeBytes.Pre, Window.pos, Window.end, Slice.len, Nat.zero_add, Nat.sub_zero,
            Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded]
        | exact slice_sub_witness _ _ _ (by omega)
        | exact slice_sub_witness_simp _ _ _ (by omega))
  case loop_entry.b => simp [Window.start_lo, Window.start_hi]
  case loop_step.b =>
    obtain ⟨hlo, hhi, hbytes⟩ := hinv
    mp_split_hyps
    have := w.inside
    have := w_data.bounded
    have := src.bounded
    simp only [writeBytes.Pre, Window.pos, Window.end, Slice.len, Nat.zero_add, List.length_append,
      List.length_singleton] at *
    refine ⟨by omega, by omega, ?_⟩
    have hlt : pref.length < src.toList.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      ← List.append_assoc, ←
      hbytes]
    have hset := written_set w_data' w'.lo src.toVector[b] (by omega)
    rw [‹x.lo = w'.lo + 1›, hset]
    congr 1
    simp [Slice.toVector, ‹b = pref.length›]
  case loop_exit.b =>
    try unfold writeBytes.Post
    try simp only [writeBytes.Pre, Window.pos, Window.end, Slice.len, range_usize_length] at *
    obtain ⟨hlo, hhi, hbytes⟩ := hinv
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [hbytes, List.take_length]

-- Write a 4-byte big-endian length prefix followed by `src` to `w`.
public mp def writeLengthPrefixed (w : &mut Writer (Labeled ℓ UInt8))
  (src : &[Labeled ℓ UInt8]) requires w.pos + 4 + src.len ≤ w.end ensures
  w'.bytes = w.bytes ++ Parser.fmtLengthPrefixed src.toList ∧
    w'.pos = w.pos + 4 + src.len ∧ w'.end = w.end :
  Unit := do
  writeBE4 (&mut w) src.len.toUInt64
  writeBytes (&mut w) src

mp prove writeLengthPrefixed by
  mp_vcgen
  all_goals try exact trivial
  all_goals mp_norm
  all_goals
    simp_all [writeLengthPrefixed.Pre, writeLengthPrefixed.Post, writeBE4.Pre, writeBE4.Post,
      writeBytes.Pre, writeBytes.Post, Parser.fmtLengthPrefixed, UInt64.toNat_ofNat']
  all_goals try grind

/-! ## Constant-time byte-slice comparison -/

private theorem xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    simpa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using congrArg (· ^^^ b) h
  · rintro rfl
    simp

private theorem or_xor_eq_zero (acc a b : UInt8) :
    (acc ||| (a ^^^ b)) = 0 ↔ acc = 0 ∧ a = b := by
  simp only [← UInt8.toNat_inj, UInt8.toNat_or, UInt8.toNat_zero, Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, congrArg UInt8.toNat ((xor_eq_zero_iff a b).mp (UInt8.toNat_inj.mp h2))⟩
  · rintro ⟨h1, h2⟩
    obtain rfl := UInt8.toNat_inj.mp h2
    simp [h1]

private theorem toNat_ctZeroBit (acc : UInt8) :
    ((1 : UInt64) -% ((acc.toUInt64 +% 255) >>> 8)).toNat = if acc = 0 then 1 else 0 := by
  by_cases hz : acc = 0
  · subst hz
    decide
  · have hpos : 0 < acc.toNat := Nat.pos_of_ne_zero fun h => hz (UInt8.toNat_inj.mp h)
    have hlt : acc.toNat < 256 := acc.toNat_lt
    have hsum : (acc.toUInt64 +% 255).toNat = acc.toNat + 255 := by
      rw [UInt64.toNat_add]
      simp [Nat.mod_eq_of_lt (by omega : acc.toNat + 255 < 2 ^ 64)]
    have hshift : ((acc.toUInt64 +% 255) >>> 8).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, hsum, Nat.shiftRight_eq_div_pow]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hsub : ((1 : UInt64) -% ((acc.toUInt64 +% 255) >>> 8)).toNat = 0 := by
      rw [UInt64.toNat_sub]
      simp [hshift]
    simp [hz, hsub]

-- Compare two labeled byte slices in constant time, returning `1` iff equal and `0` otherwise.
public mp def ctEqMask (a b : &[Labeled ℓ UInt8]) (maxLen : usize) requires
  a.len ≤ maxLen ∧ b.len ≤ maxLen ensures result = if a.toList = b.toList then 1 else 0 :
  Labeled ℓ UInt64 := do
  if a.len != b.len then
    return 0
  if a.len > maxLen then
    return 0
  let mut acc : Labeled ℓ UInt8 := 0
  for i in 0...<min a.len sizeMax
      invariant pref _ =>
      acc' = 0 ↔ a.toList.take (min pref.length a.len) = b.toList.take (min pref.length a.len) do
    acc := acc ||| (a[i] ^^^ b[i])
  return (1 : UInt64) -% ((acc.toUInt64 +% 255) >>> 8)

mp prove ctEqMask by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold ctEqMask.Post
        fail_if_success show _ = 0 ↔ _
        mp_split_hyps
        try have := a.bounded
        try have := b.bounded
        try simp only [decide_eq_true_eq, bne_iff_ne] at *
        try
          simp only [ctEqMask.Pre, Slice.len, Nat.zero_add, range_usize_length, Scalar.toNat,
            UInt64.reduceToNat, sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  · simp only [ctEqMask.Post, bne_iff_ne] at *
    have hne : a.toList ≠ b.toList := fun h => h_then (congrArg List.length h)
    simp [hne]
  · simp only [ctEqMask.Post, ctEqMask.Pre, Slice.len, decide_eq_true_eq] at *
    omega
  · simp
  · have := a.bounded
    simp only [range_usize_length, sizeMax_eq, decide_eq_true_eq] at *
    rw [Nat.min_eq_right (by omega)] at *
    exact hinv
  · mp_split_hyps
    have := a.bounded
    have := b.bounded
    simp only [slice_elem_eq, List.length_append, List.length_singleton, bne_iff_ne,
      decide_eq_true_eq, sizeMax_eq] at *
    have hmin1 : min pref.length a.toList.length = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref.length + 1) a.toList.length = pref.length + 1 :=
      Nat.min_eq_left (by omega)
    rw [hmin1] at hinv
    rw [hmin2, or_xor_eq_zero]
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, Nat.zero_add, ‹i = pref.length›] at *
    rw [hinv]
    have hl : (a.toList.take pref.length).length = (b.toList.take pref.length).length := by
      simp [Nat.min_eq_left (by omega : pref.length ≤ a.toList.length),
        Nat.min_eq_left (by omega : pref.length ≤ b.toList.length)]
    constructor
    · rintro ⟨htake, hbyte⟩
      rw [htake, hbyte]
    · intro heq
      exact ⟨(List.append_inj heq hl).1, List.singleton_inj.mp (List.append_inj heq hl).2⟩
  · have := a.bounded
    have := b.bounded
    simp only [ctEqMask.Post, bne_iff_ne, decide_eq_true_eq, range_usize_length, sizeMax_eq] at *
    have : a.toList.length = b.toList.length := Classical.not_not.mp h_else
    have hacc : acc' = 0 ↔ a.toList = b.toList := by
      rw [hinv, Nat.min_eq_right (by omega)]
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [toNat_ctZeroBit]
    by_cases he : a.toList = b.toList
    · have hz : acc' = 0 := hacc.mpr he
      simp [he, hz]
    · have hnz : acc' ≠ 0 := fun hz => he (hacc.mp hz)
      simp [he, hnz]

-- Constant-time equality check over public byte slices.
public mp def ctEq (a b : &[UInt8]) (maxLen : usize) requires
  a.len ≤ maxLen ∧ b.len ≤ maxLen ensures result = decide (a.toList = b.toList) : Bool := do
  let m := ctEqMask a b maxLen
  return m != 0

mp prove ctEq by
  mp_vcgen
  all_goals try exact trivial
  case pre.Millipede.Lib.Codec.ctEqMask =>
    mp_norm
    simp_all only [ctEq.Pre, ctEqMask.Pre, Slice.len, Vector.toList_mk, and_self, ↓reduceIte]
  all_goals
    try (
        show _ ≤ _ ∧ _ ≤ sizeMax
        mp_norm
        have := a.bounded
        have := b.bounded
        simp only [sizeMax_eq] at *
        omega)
  case post =>
    mp_norm
    simp only [ctEq.Post, ctEqMask.Post, Vector.toList_mk, and_self, ↓reduceIte] at *
    by_cases h : a.toList = b.toList
    · have ht : r.toNat = 1 := by simp_all only [↓reduceIte]
      have hne : r ≠ 0 := fun hz => by simp [hz] at ht
      simp [h, hne]
    · have hf : r.toNat = 0 := by
        have : b.toList ≠ a.toList := Ne.symm h
        simp_all only [↓reduceIte]
      have hz : r = 0 := UInt64.toNat_inj.mp hf
      simp [h, hz]

end ConstantTime

/-! ## StickyWriter combinators -/

section
set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Write a 2-byte big-endian unsigned integer to sticky writer `w`.
public mp def stickyBE2 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64)
    requires v < 2 ^ 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtBE 2 v) ∧
    (w.ok → w.pos + 2 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 2) ∧ w'.end = w.end :
  Unit := do
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove stickyBE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyBE2.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyBE2.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyBE2.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb2 := h2.1 hok
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtBE, encodeBE_two]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      exact ⟨hok2, by omega⟩

-- Write a 2-byte little-endian unsigned integer to sticky writer `w`.
public mp def stickyLE2 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64)
    requires v < 2 ^ 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLE 2 v) ∧
    (w.ok → w.pos + 2 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 2) ∧ w'.end = w.end :
  Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8

mp prove stickyLE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyLE2.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyLE2.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyLE2.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb2 := h2.1 hok
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtLE, encodeLE, encodeBE_two]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      exact ⟨hok2, by omega⟩

-- Write a 4-byte big-endian unsigned integer to sticky writer `w`.
public mp def stickyBE4 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64)
    requires v < 2 ^ 32 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtBE 4 v) ∧
    (w.ok → w.pos + 4 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4) ∧ w'.end = w.end :
  Unit := do
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove stickyBE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyBE4.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyBE4.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyBE4.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    have h3 := stickyPut_bytes h_stickyPut_3.1
    have h4 := stickyPut_bytes h_stickyPut_4.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb4 := h4.1 hok
      have hb3 := h3.1 hb4.1
      have hb2 := h2.1 hb3.1
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb4.2
      have := hb3.2
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtBE, encodeBE_four]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := h3.2.1 hok2 (by omega)
      obtain ⟨hok4, hp4⟩ := h4.2.1 hok3 (by omega)
      exact ⟨hok4, by omega⟩

-- Write a 4-byte little-endian unsigned integer to sticky writer `w`.
public mp def stickyLE4 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64)
    requires v < 2 ^ 32 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLE 4 v) ∧
    (w.ok → w.pos + 4 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4) ∧ w'.end = w.end :
  Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8

mp prove stickyLE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyLE4.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyLE4.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyLE4.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    have h3 := stickyPut_bytes h_stickyPut_3.1
    have h4 := stickyPut_bytes h_stickyPut_4.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb4 := h4.1 hok
      have hb3 := h3.1 hb4.1
      have hb2 := h2.1 hb3.1
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb4.2
      have := hb3.2
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtLE, encodeLE, encodeBE_four]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := h3.2.1 hok2 (by omega)
      obtain ⟨hok4, hp4⟩ := h4.2.1 hok3 (by omega)
      exact ⟨hok4, by omega⟩

-- Write an 8-byte big-endian unsigned integer to sticky writer `w`.
public mp def stickyBE8 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtBE 8 v) ∧
    (w.ok → w.pos + 8 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 8) ∧ w'.end = w.end :
  Unit := do
  w.put (v >>> 56 &&& 255).toUInt8
  w.put (v >>> 48 &&& 255).toUInt8
  w.put (v >>> 40 &&& 255).toUInt8
  w.put (v >>> 32 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove stickyBE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyBE8.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyBE8.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyBE8.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    have h3 := stickyPut_bytes h_stickyPut_3.1
    have h4 := stickyPut_bytes h_stickyPut_4.1
    have h5 := stickyPut_bytes h_stickyPut_5.1
    have h6 := stickyPut_bytes h_stickyPut_6.1
    have h7 := stickyPut_bytes h_stickyPut_7.1
    have h8 := stickyPut_bytes h_stickyPut_8.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb8 := h8.1 hok
      have hb7 := h7.1 hb8.1
      have hb6 := h6.1 hb7.1
      have hb5 := h5.1 hb6.1
      have hb4 := h4.1 hb5.1
      have hb3 := h3.1 hb4.1
      have hb2 := h2.1 hb3.1
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb8.2
      have := hb7.2
      have := hb6.2
      have := hb5.2
      have := hb4.2
      have := hb3.2
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtBE, encodeBE_eight]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := h3.2.1 hok2 (by omega)
      obtain ⟨hok4, hp4⟩ := h4.2.1 hok3 (by omega)
      obtain ⟨hok5, hp5⟩ := h5.2.1 hok4 (by omega)
      obtain ⟨hok6, hp6⟩ := h6.2.1 hok5 (by omega)
      obtain ⟨hok7, hp7⟩ := h7.2.1 hok6 (by omega)
      obtain ⟨hok8, hp8⟩ := h8.2.1 hok7 (by omega)
      exact ⟨hok8, by omega⟩

-- Write an 8-byte little-endian unsigned integer to sticky writer `w`.
public mp def stickyLE8 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLE 8 v) ∧
    (w.ok → w.pos + 8 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 8) ∧ w'.end = w.end :
  Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 32 &&& 255).toUInt8
  w.put (v >>> 40 &&& 255).toUInt8
  w.put (v >>> 48 &&& 255).toUInt8
  w.put (v >>> 56 &&& 255).toUInt8

mp prove stickyLE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        fail_if_success unfold stickyLE8.Post
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try
          simp only [stickyLE8.Pre, Writer.stickyPut.Post, Window.pos, Window.end,
            Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
            Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte,
            UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, and_255_lt,
            sizeMax_eq, Vector.length_toList] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case post =>
    try unfold stickyLE8.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := stickyPut_bytes h_stickyPut.1
    have h2 := stickyPut_bytes h_stickyPut_2.1
    have h3 := stickyPut_bytes h_stickyPut_3.1
    have h4 := stickyPut_bytes h_stickyPut_4.1
    have h5 := stickyPut_bytes h_stickyPut_5.1
    have h6 := stickyPut_bytes h_stickyPut_6.1
    have h7 := stickyPut_bytes h_stickyPut_7.1
    have h8 := stickyPut_bytes h_stickyPut_8.1
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · have hb8 := h8.1 hok
      have hb7 := h7.1 hb8.1
      have hb6 := h6.1 hb7.1
      have hb5 := h5.1 hb6.1
      have hb4 := h4.1 hb5.1
      have hb3 := h3.1 hb4.1
      have hb2 := h2.1 hb3.1
      have hb1 := h1.1 hb2.1
      refine ⟨hb1.1, ?_⟩
      have := hb8.2
      have := hb7.2
      have := hb6.2
      have := hb5.2
      have := hb4.2
      have := hb3.2
      have := hb2.2
      have := hb1.2
      rw [Parser.fmtLE, encodeLE, encodeBE_eight]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
      grind only [List.append_assoc, List.cons_append, List.nil_append]
    · obtain ⟨hok1, hp1⟩ := h1.2.1 hok (by omega)
      obtain ⟨hok2, hp2⟩ := h2.2.1 hok1 (by omega)
      obtain ⟨hok3, hp3⟩ := h3.2.1 hok2 (by omega)
      obtain ⟨hok4, hp4⟩ := h4.2.1 hok3 (by omega)
      obtain ⟨hok5, hp5⟩ := h5.2.1 hok4 (by omega)
      obtain ⟨hok6, hp6⟩ := h6.2.1 hok5 (by omega)
      obtain ⟨hok7, hp7⟩ := h7.2.1 hok6 (by omega)
      obtain ⟨hok8, hp8⟩ := h8.2.1 hok7 (by omega)
      exact ⟨hok8, by omega⟩

-- Write all bytes of `src` to sticky writer `w`.
public mp def stickyBytes (w : &mut StickyWriter (Labeled ℓ UInt8))
    (src : &[Labeled ℓ UInt8]) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ src.toList) ∧
    (w.ok → w.pos + src.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + src.len) ∧ w'.end = w.end :
  Unit := do
  for b in src
      invariant pref _ =>
      w'.hi = w.hi ∧
        (w_ok' = true → w_ok = true ∧ w'.bytes = w.bytes ++ src.toList.take pref.length) ∧
        (w_ok = true → w.lo + src.len ≤ w.hi → w_ok' = true ∧ w'.lo = w.lo + pref.length) do
    w.put b

mp prove stickyBytes by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try (
        fail_if_success unfold stickyBytes.Post
        fail_if_success show _ ∧ (_ = true → _) ∧ _
        mp_split_hyps
        try have := w.inside
        try have := w_data.bounded
        try have := src.bounded
        try
          simp only [stickyBytes.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
            Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, Scalar.toNat, id_eq,
            sizeMax_eq] at *
        subst_vars
        first
        |
          (focus
              repeat' apply And.intro
              all_goals omega)
        | grind [Window.inside, Slice.bounded])
  case loop_entry.b =>
    exact ⟨Window.start_hi w, fun h => ⟨h, by simp⟩,
      fun h _ => ⟨h, by simp [Window.start_lo]⟩⟩
  case loop_step.b =>
    obtain ⟨hhi, hok_inv, hroom_inv⟩ := hinv
    mp_split_hyps
    have := w.inside
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Slice.len, Slice.toList_ofVector,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, List.length_append,
      List.length_singleton] at *
    have hs := stickyPut_bytes h_stickyPut.1
    refine ⟨by omega, fun hok => ?_, fun hok hroom => ?_⟩
    · have hb := hs.1 hok
      have h0 := hok_inv hb.1
      refine ⟨h0.1, ?_⟩
      have := hb.2
      have := h0.2
      have hlt : pref.length < src.toList.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      have hbi : src.toVector[b]'(by omega) = src.toList[pref.length] := by
        simp [Slice.toVector, ‹b = pref.length›]
      grind only [List.append_assoc]
    · obtain ⟨hok', hp'⟩ := hroom_inv hok hroom
      obtain ⟨hok'', hp''⟩ := hs.2.1 hok' (by omega)
      exact ⟨hok'', by omega⟩
  case loop_exit.b =>
    try unfold stickyBytes.Post
    simp only [Window.pos, Window.end, Slice.len, range_usize_length] at *
    obtain ⟨hhi, hok_inv, hroom_inv⟩ := hinv
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · obtain ⟨hok0, hw⟩ := hok_inv hok
      exact ⟨hok0, by rw [hw, List.take_length]⟩
    · obtain ⟨hok', hp'⟩ := hroom_inv hok hroom
      exact ⟨hok', by omega⟩

-- Write a 4-byte big-endian length prefix followed by `src` to sticky writer `w`.
public mp def stickyLengthPrefixed (w : &mut StickyWriter (Labeled ℓ UInt8))
    (src : &[Labeled ℓ UInt8]) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLengthPrefixed src.toList) ∧
    (w.ok → w.pos + 4 + src.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4 + src.len) ∧
      w'.end = w.end :
  Unit := do
  stickyBE4 (&mut w) src.len.toUInt64
  stickyBytes (&mut w) src

mp prove stickyLengthPrefixed by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        show Lean.Order.bot PUnit.unit
        mp_norm
        exfalso
        omega)
  all_goals
    try (
        fail_if_success show stickyLengthPrefixed.Post _ _ _ _ _ _ _ _
        mp_norm
        simp only [stickyLengthPrefixed.Pre, stickyBE4.Pre, stickyBE4.Post, Window.pos, Window.end,
          Slice.len, UInt64.toNat_ofNat', Vector.toList_mk, Nat.sub_zero,
          and_self, ↓reduceIte] at *
        first
        | ( have := src.bounded
            simp only [sizeMax_eq] at this
            omega)
        | ( try rw [‹Slice.toList _ = w_data.toList›]
            try simp only [Vector.length_toList]
            repeat'
              (first
                | omega
                | apply And.intro)))
  all_goals
    try (
        fail_if_success show stickyLengthPrefixed.Post _ _ _ _ _ _ _ _
        mp_norm
        try
          simp only [Vector.length_toList, Slice.toList_ofVector, Slice.toList_toVector,
            Nat.sub_zero, Nat.zero_add, Nat.add_zero] at *
        grind [Window.inside, Slice.bounded])
  case post =>
    mp_norm
    simp only [stickyLengthPrefixed.Post, stickyBE4.Post, stickyBytes.Post,
      Parser.fmtLengthPrefixed, UInt64.toNat_ofNat', Window.pos, Window.end, Slice.len,
      Vector.toList_mk, Nat.sub_zero, and_self, ↓reduceIte] at *
    have hlt : src.toList.length < 18446744073709551616 := by
      have := src.bounded
      simp only [sizeMax_eq] at *
      omega
    simp only [Nat.mod_eq_of_lt hlt] at *
    obtain ⟨hbeOk, hbeRoom, hbeEnd⟩ := h_stickyBE4
    obtain ⟨hbOk, hbRoom, hbEnd⟩ := h_stickyBytes
    have hsrclen : _ = src.toList.length := congrArg List.length ‹_ = src.toList›
    refine ⟨fun hok => ?_, fun hok hroom => ?_, by omega⟩
    · obtain ⟨hok1, hw2⟩ := hbOk hok
      obtain ⟨hok0, hw1⟩ := hbeOk hok1
      refine ⟨hok0, ?_⟩
      simp_all only [List.append_assoc]
    · obtain ⟨hok1, hp1⟩ := hbeRoom hok (by omega)
      obtain ⟨hok2, hp2⟩ := hbRoom hok1 (by omega)
      exact ⟨hok2, by omega⟩

-- Drain all bytes from `r` into sticky writer `w` when `r.len ≤ maxLen`.
public mp def stickyReader (w : &mut StickyWriter (Labeled ℓ UInt8))
    (r : &mut Reader (Labeled ℓ UInt8)) (maxLen : usize) requires r.len ≤ maxLen ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ r.bytes) ∧
    (w.ok → w.pos + r.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + r.len) ∧
    w'.end = w.end ∧ r'.bytes = [] :
  Unit := do
  let s := r.takeSlice r.len
  stickyBytes (&mut w) s

mp prove stickyReader by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try (
        mp_norm
        have := Window.inside ‹Window 0 w_data.toList.length›
        have := w_data.bounded
        have := r.inside
        have := r_data.bounded
        simp only [stickyReader.Pre, Window.len, Slice.len, Vector.toList_mk, Nat.sub_zero,
          Nat.add_sub_cancel_left, and_self, ↓reduceIte, sizeMax_eq] at *
        simp_all only
        repeat'
          (first
            | exact trivial
            | omega
            | apply And.intro))
  case post.left =>
    mp_norm
    simp only [stickyBytes.Post, Window.pos, Window.end, Slice.len] at *
    obtain ⟨hbOk, _, _⟩ := h_stickyBytes
    have hsub : _ = Window.rest r_data r := slice_sub_eq_rest_simp r_data _ r ‹_›
    rw [hsub] at hbOk
    intro hok
    obtain ⟨hok0, hw⟩ := hbOk hok
    refine ⟨hok0, ?_⟩
    rw [‹a.toList = _›, ‹w.lo = _›, hw]
    congr 1
    exact (congrArg (fun d => written d _) ‹_ = w_data.toList›).trans
      (congrArg (written _) ‹_ = _›)
  case post.right.left =>
    mp_norm
    simp only [stickyBytes.Post, Window.pos, Window.end, Window.len, Slice.len] at *
    obtain ⟨_, hbRoom, _⟩ := h_stickyBytes
    have hlen : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
    have hsub : _ = Window.rest r_data r := slice_sub_eq_rest_simp r_data _ r ‹_›
    rw [hsub] at hbRoom
    intro hok hroom
    obtain ⟨hok', hp'⟩ :=
      hbRoom hok
        (by
          rw [hlen]
          omega)
    exact
      ⟨hok', by
        rw [hlen] at hp'
        omega⟩
  case post.right.right.left =>
    mp_norm
    simp only [stickyBytes.Post, Window.pos, Window.end, Slice.len] at *
    obtain ⟨_, _, hbEnd⟩ := h_stickyBytes
    omega
  case post.right.right.right =>
    mp_norm
    exact Window.rest_empty r_data _ (by omega)

end

/-! ## Canonical reader bridges -/

/-- Any canonical parser reconstructs the input bytes from the parsed value and unread tail. -/
public theorem reader_canonical {α : Type} {p : Parser.Parser α} {fmt : Parser.Format α}
    (hc : Parser.Canonical p fmt) {bytes tail : List UInt8} {v : α}
    (h : p bytes = some (v, tail)) : bytes = fmt v ++ tail :=
  hc bytes v tail h

/-- Two inputs that parse to the same value with no unread tail under a canonical parser are
equal. -/
public theorem reader_canonical_unique {α : Type} {p : Parser.Parser α} {fmt : Parser.Format α}
    (hc : Parser.Canonical p fmt) {b₁ b₂ : List UInt8} {v : α}
    (h₁ : p b₁ = some (v, [])) (h₂ : p b₂ = some (v, [])) : b₁ = b₂ :=
  Parser.canonical_unique hc h₁ h₂

/-- `readU8`'s specification parser is canonical. -/
public theorem readU8_canonical {bytes tail : List UInt8} {v : UInt8}
    (h : Parser.u8 bytes = some (v, tail)) : bytes = Parser.fmtU8 v ++ tail :=
  Parser.canonical_u8 bytes v tail h

/-- `readBE2`'s specification parser is canonical. -/
public theorem readBE2_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.be2 bytes = some (v, tail)) : bytes = Parser.fmtBE 2 v ++ tail :=
  Parser.canonical_be2 bytes v tail h

/-- `readLE2`'s specification parser is canonical. -/
public theorem readLE2_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.le2 bytes = some (v, tail)) : bytes = Parser.fmtLE 2 v ++ tail :=
  Parser.canonical_le2 bytes v tail h

/-- `readBE4`'s specification parser is canonical. -/
public theorem readBE4_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.be4 bytes = some (v, tail)) : bytes = Parser.fmtBE 4 v ++ tail :=
  Parser.canonical_be4 bytes v tail h

/-- `readLE4`'s specification parser is canonical. -/
public theorem readLE4_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.le4 bytes = some (v, tail)) : bytes = Parser.fmtLE 4 v ++ tail :=
  Parser.canonical_le4 bytes v tail h

/-- `readBE8`'s specification parser is canonical. -/
public theorem readBE8_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.be8 bytes = some (v, tail)) : bytes = Parser.fmtBE 8 v ++ tail :=
  Parser.canonical_be8 bytes v tail h

/-- `readLE8`'s specification parser is canonical. -/
public theorem readLE8_canonical {bytes tail : List UInt8} {v : Nat}
    (h : Parser.le8 bytes = some (v, tail)) : bytes = Parser.fmtLE 8 v ++ tail :=
  Parser.canonical_le8 bytes v tail h

/-- `expectTag`'s specification parser is canonical. -/
public theorem expectTag_canonical {lit bytes tail : List UInt8}
    (h : Parser.tag lit bytes = some ((), tail)) : bytes = lit ++ tail :=
  Parser.canonical_tag lit bytes () tail h

/-- `readLengthPrefixed`'s specification parser is canonical. -/
public theorem readLengthPrefixed_canonical {maxLen : Nat} {bytes payload tail : List UInt8}
    (h : Parser.lengthPrefixed maxLen bytes = some (payload, tail)) :
    bytes = Parser.fmtLengthPrefixed payload ++ tail :=
  Parser.canonical_lengthPrefixed maxLen bytes payload tail h

/-! ## Bundled wire-format codecs -/

/-- A bundled wire-format codec for a domain type `T`, pairing a well-formedness predicate,
a pure formatter, a pure parser, canonical parsing, and round-trip correctness. -/
public structure WireCodec (T : Type) where
  /-- Domain-level well-formedness predicate for values that can be encoded. -/
  WellFormed : T → Prop
  /-- Pure byte-list encoder for values of `T`. -/
  encode : Parser.Format T
  /-- Pure byte-list parser for values of `T`. -/
  parse : Parser.Parser T
  /-- Every successful parse consumes exactly `encode v` from the front of the input. -/
  canonical : Parser.Canonical parse encode
  /-- Encoding any well-formed value followed by `tail` parses back to `(v, tail)`. -/
  roundTrip : ∀ v tail, WellFormed v → parse (encode v ++ tail) = some (v, tail)

/-- Two inputs that parse to the same value with no unread tail under `c` are equal. -/
public theorem WireCodec.unique {T : Type} (c : WireCodec T) {b₁ b₂ : List UInt8} {v : T}
    (h₁ : c.parse b₁ = some (v, [])) (h₂ : c.parse b₂ = some (v, [])) : b₁ = b₂ :=
  Parser.canonical_unique c.canonical h₁ h₂

/-- A `WireCodec` rejects trailing bytes whenever it succeeds with an empty tail. -/
public theorem WireCodec.no_trailing {T : Type} (c : WireCodec T) {b extra : List UInt8} {v : T}
    (h₁ : c.parse b = some (v, [])) (h₂ : c.parse (b ++ extra) = some (v, [])) : extra = [] :=
  Parser.canonical_no_trailing c.canonical h₁ h₂

/-- Encoding any well-formed value parses back with an empty tail. -/
public theorem WireCodec.roundTrip_nil {T : Type} (c : WireCodec T) {v : T}
    (hv : c.WellFormed v) : c.parse (c.encode v) = some (v, []) := by
  simpa using c.roundTrip v [] hv

/-- `Parser.within frame c.parse = some v` uniquely determines `frame = c.encode v`. -/
public theorem WireCodec.within_eq {T : Type} (c : WireCodec T) {frame : List UInt8} {v : T}
    (h : Parser.within frame c.parse = some v) : frame = c.encode v :=
  Parser.canonical_within c.canonical h

/-- Parsing an encoded well-formed value with `Parser.within` yields that value. -/
public theorem WireCodec.within_roundTrip {T : Type} (c : WireCodec T) {v : T}
    (hv : c.WellFormed v) : Parser.within (c.encode v) c.parse = some v :=
  (Parser.within_some (c.encode v) c.parse v).mpr (c.roundTrip_nil hv)

end Millipede.Lib.Codec

mp unit

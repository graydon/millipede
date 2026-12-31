module

public import Millipede.Lib.Parser
public import Millipede.Lib.Writer
import Millipede.Meta.ProofTactics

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

/-- Indexing the backing vector of a reader at `w.lo + i` equals indexing `Window.rest d w` at `i`.
Unfolds `Window.rest` and simplifies list `take`/`drop` indexing. -/
public theorem reader_elem_eq (d : Slice UInt8) (w : Window 0 d.len) (i : Nat) (hi : i < w.len) :
    d.toVector[w.lo + i]'(by
          have := w.inside
          simp [Window.len, Slice.len] at *
          omega) =
      (Window.rest d w)[i]'(by
          rw [Window.rest_length_of_slice]
          exact hi) := by
  have := w.inside
  simp [Window.rest, Slice.toVector, List.getElem_take, List.getElem_drop]

/-- Writing one element to a `List` at `pos < l.length` appends it to `l.take pos`.
Expands `take (pos + 1)` with `getElem?_set_self` and drops the out-of-range `set` on `take pos`. -/
public theorem list_take_set_succ {α : Type} {l : List α} {pos : Nat} (x : α) (h : pos < l.length) :
    (l.set pos x).take (pos + 1) = l.take pos ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self h, List.take_set,
    List.set_eq_of_length_le
      (by
        simp only [List.length_take]
        omega)]
  rfl

/-- Writing one element to a `Vector` at `pos < n` appends it to the `pos`-byte prefix.
Reduces to `list_take_set_succ` via `Vector.toList_set`. -/
public theorem vector_take_set_succ {α : Type} {n pos : Nat} (v : Vector α n) (x : α)
    (h : pos < n) : (v.set pos x h).toList.take (pos + 1) = v.toList.take pos ++ [x] := by
  rw [Vector.toList_set]
  exact list_take_set_succ x (by simpa using h)

/-- Unpack a full-slice reborrow equality into `x.toList = s.toList`.
Reduces the trivially true `if` condition and rewrites `s.toVector.toList`. -/
public theorem slice_reborrow_eq {α : Type} {s x : Slice α}
    (hx :
      if 0 = 0 ∧ s.toList.length = s.toList.length then x.toList = s.toVector.toList
      else x.toList = (s.toVector.toList.drop 0).take s.toList.length) :
    x.toList = s.toList := by simpa [Slice.toList_toVector] using hx

/-- Unpack a tail reborrow `&s[1...<s.len]` into `x.toList = s.toList.drop 1`.
Eliminates the false `0 + 1 = 0` branch and drops the redundant `take (s.length - 1)`. -/
public theorem slice_tail_reborrow_eq {α : Type} {s x : Slice α}
    (hx :
      if 0 + 1 = 0 ∧ s.toList.length - 1 = s.toList.length then x.toList = s.toVector.toList
      else x.toList = (s.toVector.toList.drop (0 + 1)).take (s.toList.length - 1)) :
    x.toList = s.toList.drop 1 := by
  simp only [Nat.zero_add, show ¬(1 = 0) by omega, false_and, ↓reduceIte,
    Slice.toList_toVector] at hx
  rw [hx, List.take_of_length_le (by simp)]

/-- Extract `b = false` from `(!b) = true` by case analysis on `b`. -/
public theorem eq_false_of_bang {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all

/-- Extract `b = true` from `¬(!b) = true` by case analysis on `b`. -/
public theorem eq_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

/-- Close the error arm of a fallible reader or parser postcondition.
Discharges the vacuous `err () = ok v` case by constructor disjointness. -/
public theorem reader_err_branch {α : Type} {Q : α → Prop} {P : Prop} (hnone : P) :
    (∀ v, (err () : Result Unit α) = ok v → Q v) ∧ ((err () : Result Unit α) = err () → P) :=
  ⟨(fun _ h => by cases h), fun _ => hnone⟩

/-- Close the success arm of a fallible reader or parser postcondition.
Extracts `v = val` by `ok` injectivity and discharges the vacuous `ok val = err ()` case. -/
public theorem reader_ok_branch {α : Type} {Q : α → Prop} {P : Prop} {val : α} (hq : Q val) :
    (∀ v, (ok val : Result Unit α) = ok v → Q v) ∧ ((ok val : Result Unit α) = err () → P) := by
  refine ⟨fun v hv => ?_, fun h => by cases h⟩
  injection hv with hv
  subst hv
  exact hq

private theorem take_two_eq (l : List UInt8) (h : 2 ≤ l.length) : l.take 2 = [l[0], l[1]] :=
  match l, h with
  | _ :: _ :: _, _ => rfl

private theorem take_four_eq (l : List UInt8) (h : 4 ≤ l.length) :
    l.take 4 = [l[0], l[1], l[2], l[3]] :=
  match l, h with
  | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem take_eight_eq (l : List UInt8) (h : 8 ≤ l.length) :
    l.take 8 = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] :=
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

private theorem reader_idx_lt {d : Slice UInt8} (r : Window 0 d.toList.length) (i : Nat)
    (hi : i < r.hi - r.lo) : r.lo + i < d.toList.length := by
  have := r.inside
  omega

private theorem reader_list_elem {d : Slice UInt8} (r : Window 0 d.toList.length) (i : Nat)
    (hi : i < r.hi - r.lo) :
    d.toList[r.lo + i]'(reader_idx_lt r i hi) =
      (Window.rest d r)[i]'(by
          rw [Window.rest_length_of_slice]
          exact hi) := by
  have := r.inside
  simp [Window.rest, List.getElem_take, List.getElem_drop]

/-- Extract the front 2 bytes of `Window.rest d r` as list elements of `d`. -/
private theorem reader_take2 {d : Slice UInt8} (r : Window 0 d.toList.length)
    (h2 : 2 ≤ r.hi - r.lo) :
    (Window.rest d r).take 2 =
      [d.toList[r.lo]'(reader_idx_lt r 0 (by omega)),
        d.toList[r.lo + 1]'(reader_idx_lt r 1 (by omega))] := by
  have hlen : 2 ≤ (Window.rest d r).length := by
    rw [Window.rest_length_of_slice]
    exact h2
  have he0 := reader_list_elem r 0 (by omega)
  simp only [Nat.add_zero] at he0
  rw [take_two_eq _ hlen, ← he0, ← reader_list_elem r 1 (by omega)]

/-- Extract the front 4 bytes of `Window.rest d r` as list elements of `d`. -/
private theorem reader_take4 {d : Slice UInt8} (r : Window 0 d.toList.length)
    (h4 : 4 ≤ r.hi - r.lo) :
    (Window.rest d r).take 4 =
      [d.toList[r.lo]'(reader_idx_lt r 0 (by omega)),
        d.toList[r.lo + 1]'(reader_idx_lt r 1 (by omega)),
        d.toList[r.lo + 2]'(reader_idx_lt r 2 (by omega)),
        d.toList[r.lo + 3]'(reader_idx_lt r 3 (by omega))] := by
  have hlen : 4 ≤ (Window.rest d r).length := by
    rw [Window.rest_length_of_slice]
    exact h4
  have he0 := reader_list_elem r 0 (by omega)
  simp only [Nat.add_zero] at he0
  rw [take_four_eq _ hlen, ← he0, ← reader_list_elem r 1 (by omega), ←
    reader_list_elem r 2 (by omega), ← reader_list_elem r 3 (by omega)]

/-- Extract the front 8 bytes of `Window.rest d r` as list elements of `d`. -/
private theorem reader_take8 {d : Slice UInt8} (r : Window 0 d.toList.length)
    (h8 : 8 ≤ r.hi - r.lo) :
    (Window.rest d r).take 8 =
      [d.toList[r.lo]'(reader_idx_lt r 0 (by omega)),
        d.toList[r.lo + 1]'(reader_idx_lt r 1 (by omega)),
        d.toList[r.lo + 2]'(reader_idx_lt r 2 (by omega)),
        d.toList[r.lo + 3]'(reader_idx_lt r 3 (by omega)),
        d.toList[r.lo + 4]'(reader_idx_lt r 4 (by omega)),
        d.toList[r.lo + 5]'(reader_idx_lt r 5 (by omega)),
        d.toList[r.lo + 6]'(reader_idx_lt r 6 (by omega)),
        d.toList[r.lo + 7]'(reader_idx_lt r 7 (by omega))] := by
  have hlen : 8 ≤ (Window.rest d r).length := by
    rw [Window.rest_length_of_slice]
    exact h8
  have he0 := reader_list_elem r 0 (by omega)
  simp only [Nat.add_zero] at he0
  rw [take_eight_eq _ hlen, ← he0, ← reader_list_elem r 1 (by omega), ←
    reader_list_elem r 2 (by omega), ← reader_list_elem r 3 (by omega), ←
    reader_list_elem r 4 (by omega), ← reader_list_elem r 5 (by omega), ←
    reader_list_elem r 6 (by omega), ← reader_list_elem r 7 (by omega)]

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

/-! ## Writer and sticky-writer transition combinators -/

private def listSetAt (l : List UInt8) (p : Nat) : List UInt8 → List UInt8
  | [] => l
  | b :: bs => listSetAt (l.set p b) (p + 1) bs

private theorem written_listSetAt (l : List UInt8) (p : Nat) (bs : List UInt8)
    (h : p + bs.length ≤ l.length) :
    written (listSetAt l p bs) (p + bs.length) = written l p ++ bs := by
  induction bs generalizing l p with
  | nil => simp [listSetAt]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    have h1 := list_take_set_succ (l := l) (pos := p) b (by omega)
    have hlen : p + 1 + bs.length ≤ (l.set p b).length := by
      rw [List.length_set]
      omega
    have h2 := ih (l.set p b) (p + 1) hlen
    have hp : p + (b :: bs).length = p + 1 + bs.length := by
      simp only [List.length_cons]
      omega
    rw [listSetAt, hp, h2]
    unfold written at h1 ⊢
    rw [h1, List.append_assoc, List.singleton_append]

/-- Snapshot of a sticky writer's backing list, write cursor, capacity limit, and sticky ok flag.
This is data. -/
public structure StickyState (α : Type) where
  /-- The backing buffer contents. -/
  data : List α
  /-- The current write cursor position. -/
  pos : Nat
  /-- The upper capacity bound of the sticky writer window. -/
  limit : Nat
  /-- The sticky success flag, set to `false` once any write overflows. -/
  ok : Bool

/-- Evidence that a sticky writer transitioned from `before` to `after` by appending `bytes`. This
is proof-only evidence. -/
public structure StickyAppend {α : Type} (before after : StickyState α) (bytes : List α) :
    Prop where
  /-- On success, the prior state succeeded and `bytes` were appended to the written prefix. -/
  onOk :
    after.ok = true →
      before.ok = true ∧ written after.data after.pos = written before.data before.pos ++ bytes
  /-- When initially ok with enough room, the write succeeds and advances `pos` by `bytes.length`. -/
  onRoom :
    before.ok = true →
      before.pos + bytes.length ≤ before.limit →
      after.ok = true ∧ after.pos = before.pos + bytes.length
  /-- The capacity limit is preserved. -/
  limitEq : after.limit = before.limit

/-- Zero-byte identity sticky-writer transition.
Follows directly from `List.append_nil`, `Nat.add_zero`, and reflexivity. -/
public theorem StickyAppend.nil {α : Type} (s : StickyState α) : StickyAppend s s [] :=
  ⟨fun h => ⟨h, by simp⟩, fun h _ => ⟨h, by simp⟩, rfl⟩

/-- Lift a raw `Writer.stickyPut` postcondition over `UInt8.toNat` into `StickyAppend`.
Recovers the `UInt8` byte append via `stickyPut_bytes` and converts `lo + 1 ≤ hi` to `lo < hi`. -/
public theorem StickyAppend.ofPut {d d' : List UInt8} {lo lo' hi hi' : Nat} {ok ok' : Bool}
    {b : UInt8}
    (h :
      (ok' = true →
          ok = true ∧
            written (d'.map UInt8.toNat) lo' = written (d.map UInt8.toNat) lo ++ [b.toNat]) ∧
        (ok = true → lo < hi → ok' = true ∧ lo' = lo + 1) ∧ hi' = hi) :
    StickyAppend ⟨d, lo, hi, ok⟩ ⟨d', lo', hi', ok'⟩ [b] := by
  have hb := stickyPut_bytes h
  refine ⟨hb.1, fun hok hroom => ?_, hb.2.2⟩
  simp only [List.length_singleton] at hroom ⊢
  exact hb.2.1 hok (by omega)

/-- Compose two consecutive sticky-writer transitions.
Chains `onOk` via `List.append_assoc`, `onRoom` via `limitEq`, and `limitEq` by transitivity. -/
public theorem StickyAppend.trans {α : Type} {s₀ s₁ s₂ : StickyState α} {b₁ b₂ : List α}
    (h₁ : StickyAppend s₀ s₁ b₁) (h₂ : StickyAppend s₁ s₂ b₂) : StickyAppend s₀ s₂ (b₁ ++ b₂) := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.limitEq.trans h₁.limitEq⟩
  · obtain ⟨hok1, hw2⟩ := h₂.onOk h
    obtain ⟨hok0, hw1⟩ := h₁.onOk hok1
    exact ⟨hok0, by rw [hw2, hw1, List.append_assoc]⟩
  · simp only [List.length_append] at hroom ⊢
    obtain ⟨hok1, hp1⟩ := h₁.onRoom h (by omega)
    have hlim := h₁.limitEq
    obtain ⟨hok2, hp2⟩ := h₂.onRoom hok1 (by omega)
    exact ⟨hok2, by omega⟩

/-- Rewrite the appended byte list of a `StickyAppend` proof by substituting `heq`. -/
public theorem StickyAppend.rewriteBytes {α : Type} {s₀ s₁ : StickyState α} {b₁ b₂ : List α}
    (h : StickyAppend s₀ s₁ b₁) (heq : b₁ = b₂) : StickyAppend s₀ s₁ b₂ := by
  subst heq
  exact h

/-- Build a `StickyAppend` from a flat 3-conjunct sticky-writer postcondition by projecting its
three components. -/
public theorem StickyAppend.ofFlat {α : Type} {d d' : List α} {lo lo' hi hi' : Nat} {ok ok' : Bool}
    {bs : List α}
    (h :
      (ok' = true → ok = true ∧ written d' lo' = written d lo ++ bs) ∧
        (ok = true → lo + bs.length ≤ hi → ok' = true ∧ lo' = lo + bs.length) ∧ hi' = hi) :
    StickyAppend ⟨d, lo, hi, ok⟩ ⟨d', lo', hi', ok'⟩ bs :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- Project a `StickyAppend` proof into the standard 3-conjunct sticky-writer postcondition by
packaging `onOk`, `onRoom`, and `limitEq`. -/
public theorem StickyAppend.toPost {α : Type} {s₀ s₁ : StickyState α} {bs : List α}
    (h : StickyAppend s₀ s₁ bs) :
    (s₁.ok = true → s₀.ok = true ∧ written s₁.data s₁.pos = written s₀.data s₀.pos ++ bs) ∧
      (s₀.ok = true → s₀.pos + bs.length ≤ s₀.limit → s₁.ok = true ∧ s₁.pos = s₀.pos + bs.length) ∧
      s₁.limit = s₀.limit :=
  ⟨h.onOk, h.onRoom, h.limitEq⟩

/-- Evidence for a sticky-writer loop invariant with bounded total byte requirement `need`. This
is proof-only evidence. -/
public structure StickyLoopInv {α : Type} (before after : StickyState α) (bytes : List α)
    (need : Nat) : Prop where
  /-- On success, the prior state succeeded and `bytes` were appended to the written prefix. -/
  onOk :
    after.ok = true →
      before.ok = true ∧ written after.data after.pos = written before.data before.pos ++ bytes
  /-- When initially ok with `need` bytes of room, the writer stays ok at `pos + bytes.length`. -/
  onNeed :
    before.ok = true →
      before.pos + need ≤ before.limit → after.ok = true ∧ after.pos = before.pos + bytes.length
  /-- The capacity limit is preserved. -/
  limitEq : after.limit = before.limit

/-- Evidence that one `StickyAppend` step stays within a loop's byte budget `need`. This is
proof-only evidence. -/
public structure StickyLoopStep {α : Type} (s₁ s₂ : StickyState α) (prev step : List α)
    (need : Nat) : Prop where
  /-- The single-step sticky-writer transition. -/
  append : StickyAppend s₁ s₂ step
  /-- The cumulative byte length stays within `need`. -/
  withinNeed : prev.length + step.length ≤ need

/-- Zero-byte initial sticky-writer loop invariant.
Discharged directly by `List.append_nil`, `Nat.add_zero`, and reflexivity. -/
public theorem StickyLoopInv.nil {α : Type} (s : StickyState α) (need : Nat) :
    StickyLoopInv s s [] need :=
  ⟨fun h => ⟨h, by simp⟩, fun h _ => ⟨h, by simp⟩, rfl⟩

/-- Advance a sticky-writer loop invariant by one `StickyLoopStep` within `need`.
Chains `onOk` via `List.append_assoc` and derives the step room bound from `withinNeed`. -/
public theorem StickyLoopInv.step {α : Type} {s₀ s₁ s₂ : StickyState α} {b₁ b₂ : List α}
    {need : Nat} (hinv : StickyLoopInv s₀ s₁ b₁ need) (hstep : StickyLoopStep s₁ s₂ b₁ b₂ need) :
    StickyLoopInv s₀ s₂ (b₁ ++ b₂) need := by
  refine ⟨fun h => ?_, fun h hroom => ?_, hstep.append.limitEq.trans hinv.limitEq⟩
  · obtain ⟨hok1, hw2⟩ := hstep.append.onOk h
    obtain ⟨hok0, hw1⟩ := hinv.onOk hok1
    exact ⟨hok0, by rw [hw2, hw1, List.append_assoc]⟩
  · obtain ⟨hok1, hp1⟩ := hinv.onNeed h hroom
    have hlim := hinv.limitEq
    have hle := hstep.withinNeed
    obtain ⟨hok2, hp2⟩ := hstep.append.onRoom hok1 (by omega)
    refine ⟨hok2, ?_⟩
    simp only [List.length_append]
    omega

/-- Convert a completed `StickyLoopInv` into `StickyAppend` once `bytes.length = need` by
repackaging `onOk`, `onNeed`, and `limitEq`. -/
public theorem StickyLoopInv.finish {α : Type} {s₀ s₁ : StickyState α} {bs : List α}
    (hinv : StickyLoopInv s₀ s₁ bs bs.length) : StickyAppend s₀ s₁ bs :=
  ⟨hinv.onOk, hinv.onNeed, hinv.limitEq⟩

/-! ## Shared private slice helpers -/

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
public theorem slice_sub_witness_simp (d : Slice UInt8) (lo len : Nat) (h0 : lo ≤ d.toList.length) :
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
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have := congrArg List.length h
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

-- Transfer nested `Window r.lo r.hi` bounds to an equal-content slice `b`.
public theorem window_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have := congrArg List.length h
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

-- Lift a sub-window inside `r` to explicit `r.lo`/`r.hi` and `2 ^ 32 - 1` bounds.
public theorem window_sub_bounds {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) : r.lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  exact ⟨hw.1, hw.2.1, hw.2.2.1, by omega⟩

-- Transfer `Window 0 s.len` bounds across a `Vector` equality `x.toList = a.toList`.
public theorem window_bounds_of_vec_eq {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (a : Vector α s.toList.length) (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

-- Transfer nested `Window r.lo r.hi` bounds across a `Vector` equality `x.toList = a.toList`.
public theorem window_sub_bounds_of_vec_eq {α : Type} {s x : Slice α} (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (a : Vector α s.toList.length) (h : x.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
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

/-- Bounds invariant for a sub-window `[lo, hi]` lying inside `[base, lim]` below `2^32`. -/
public abbrev WindowBounds (base lo hi lim : Nat) : Prop :=
  base ≤ lo ∧ lo ≤ hi ∧ hi ≤ lim ∧ lim ≤ 4294967295

-- Lift a doubly nested sub-window matching `w'` back into `r`'s bounds.
public theorem window_nested_sub_eq_bounds {lo hi lo' hi' : Nat} (r : Window lo hi)
    (w' : Window r.lo r.hi) {w : Window lo' hi'} (heq : w.lo = w'.lo ∧ w.hi = w'.hi)
    (sub : Window w.lo w.hi) : WindowBounds r.lo sub.lo sub.hi r.hi := by
  have hr := r.inside
  have := w'.inside
  have hs := sub.inside
  simp only [sizeMax_eq] at hr
  exact ⟨by omega, hs.2.1, by omega, by omega⟩

-- Transfer `w.start` bounds to an equal-content slice `b`.
public theorem window_start_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (w : Window 0 a.toList.length) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧
      w.start.lo ≤ w.start.hi ∧ w.start.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_bounds_of_slice_eq w h

-- Transfer nested `w.start` bounds to an equal-content slice `b`.
public theorem window_start_sub_bounds_of_slice_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.start.lo ∧
      w.start.lo ≤ w.start.hi ∧ w.start.hi ≤ b.toList.length ∧ b.toList.length ≤ 4294967295 :=
  window_sub_bounds_of_slice_eq r w h

-- Length of `Window.rest s w` when `hi ≤ s.toList.length`.
public theorem window_rest_len {α : Type} {s : Slice α} {lo hi : Nat} (w : Window lo hi)
    (hhi : hi ≤ s.toList.length) : (Window.rest s w).length = w.hi - w.lo := by
  have := w.inside
  change ((s.toList.drop w.lo).take (w.hi - w.lo)).length = w.hi - w.lo
  simp only [List.length_take, List.length_drop]
  omega

/-- Proof that two slice-window pairs share identical backing elements and window endpoints. This
is proof-only evidence. -/
public structure WindowMatch {α : Type} {lo1 hi1 lo2 hi2 : Nat} (s1 s2 : Slice α)
    (w1 : Window lo1 hi1) (w2 : Window lo2 hi2) : Prop where
  /-- backing slices hold the same elements -/
  sliceEq : s1.toList = s2.toList
  /-- window lower and upper endpoints agree -/
  endpointsEq : w1.lo = w2.lo ∧ w1.hi = w2.hi

-- Congruence for `Window.rest` from backing-list equality and matching window endpoints.
public theorem window_rest_eq_of_eq {α : Type} {s1 s2 : Slice α} {lo1 hi1 lo2 hi2 : Nat}
    (w1 : Window lo1 hi1) (w2 : Window lo2 hi2) (hm : WindowMatch s1 s2 w1 w2) :
    Window.rest s1 w1 = Window.rest s2 w2 :=
  Window.rest_congr hm.sliceEq hm.endpointsEq.1 hm.endpointsEq.2

-- Rewrite an upper bound on `lo + b.toList.length` to `lo + a.toList.length`.
public theorem add_le_of_slice_eq {α : Type} {a b : Slice α} {lo hi : Nat} (h : a.toList = b.toList)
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

/-- Proof witness that slice `x` is the `n`-element subslice carved from window `w` of backing
slice `s` by `Reader.takeReader`. This is proof-only evidence. -/
public structure TakeSlice {α : Type} {lo hi : Nat} (s x : Slice α) (w : Window lo hi) (n : Nat) :
    Prop where
  /-- requested length fits inside the unread window -/
  lenLe : n ≤ w.hi - w.lo
  /-- subslice equality produced by `mp_vcgen` for `&s[w.lo...<w.lo + n]` -/
  sliceEq :
    if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
    else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo)

/-- Endpoint alignment and slice witness for `take_reader_bounds`. This is proof-only evidence. -/
public structure TakeBoundsHyp {α : Type} (s x : Slice α) (lo hi n : Nat)
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) : Prop where
  /-- subslice witness for the `n`-element prefix -/
  slice : TakeSlice s x w n
  /-- child lower endpoint is `0` -/
  loEq : lo = 0
  /-- child upper endpoint matches the sliced length -/
  hiEq : hi = w.lo + n - w.lo

-- Bounds witness for the child window returned by `Reader.takeReader`.
public theorem take_reader_bounds {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (h : TakeBoundsHyp s x lo hi n r w) :
    WindowBounds 0 lo hi x.toList.length := by
  have hr := r.inside
  have := w.inside
  have hn := h.slice.lenLe
  have ht := h.slice.sliceEq
  have hlo := h.loEq
  have hhi := h.hiEq
  simp only [sizeMax_eq] at hr
  split at ht
  · rw [ht]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Proof witness for a sub-window inside a `Reader.takeReader` child window. This is proof-only
evidence. -/
public structure TakeSubBoundsHyp {α : Type} (s x : Slice α) (n : Nat)
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (sub : Window 0 s.toList.length) :
    Prop where
  /-- subslice witness for the `n`-element prefix -/
  slice : TakeSlice s x w n
  /-- sub-window upper bound fits within the child length -/
  subHiLe : sub.hi ≤ w.lo + n - w.lo

-- Bounds witness for a sub-window inside a `Reader.takeReader` child window.
public theorem take_reader_sub_bounds {α : Type} {s x : Slice α} {n : Nat}
    (r sub : Window 0 s.toList.length) (w : Window r.lo r.hi) (h : TakeSubBoundsHyp s x n r w sub) :
    WindowBounds 0 sub.lo sub.hi x.toList.length := by
  have hr := r.inside
  have := w.inside
  have hs := sub.inside
  have hn := h.slice.lenLe
  have hsub := h.subHiLe
  have ht := h.slice.sliceEq
  simp only [sizeMax_eq] at hr
  split at ht
  · rw [ht]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩
  · rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, hs.2.1, by omega, by omega⟩

-- Child view equality for `Reader.takeReader`: `sub.bytes = w.bytes.take n`.
public theorem take_reader_sub {α : Type} {s x : Slice α} {n : Nat}
    (w sub : Window 0 s.toList.length) (ht : TakeSlice s x w n)
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo) :
    Window.rest x sub = (Window.rest s w).take n := by
  have := w.inside
  have hn := ht.lenLe
  have hse := ht.sliceEq
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    split at hse
    · rename_i hc
      simp [hse, hc.1, show n = s.toList.length by omega]
    · simpa using hse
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

/-- Endpoint alignment and slice witness for `take_reader_rest`. This is proof-only evidence. -/
public structure TakeRestHyp {α : Type} (s x : Slice α) (n : Nat) (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (sub : Window 0 s.toList.length) (rem : Window r.lo r.hi) : Prop where
  /-- subslice witness for the `n`-element prefix -/
  slice : TakeSlice s x w n
  /-- child window spans `[0, n)` -/
  subEq : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo
  /-- remainder window advances `w` by `n` -/
  remEq : rem.lo = w.lo + n ∧ rem.hi = w.hi

-- Combined child and remainder view equalities for `Reader.takeReader`.
public theorem take_reader_rest {α : Type} {s x : Slice α} {n : Nat}
    (r sub : Window 0 s.toList.length) (w rem : Window r.lo r.hi)
    (h : TakeRestHyp s x n r w sub rem) :
    Window.rest x sub = (Window.rest s w).take n ∧
      Window.rest s rem = (Window.rest s w).drop n := by
  have := w.inside
  have hn := h.slice.lenLe
  have ht := h.slice.sliceEq
  have hsub := h.subEq
  have hrem := h.remEq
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

private theorem isPrefixOf_iff_getElem? {pref s : List UInt8} (hle : pref.length ≤ s.length) :
    pref.isPrefixOf s = true ↔ ∀ j, j < pref.length → s[j]? = pref[j]? := by
  rw [Parser.isPrefixOf_iff_take]
  constructor
  · intro ⟨_, htake⟩ j hj
    have hget := congrArg (fun l : List UInt8 => l[j]?) htake
    rwa [List.getElem?_take_of_lt hj] at hget
  · intro hall
    refine
      ⟨hle,
        List.ext_getElem
          (by
            simp only [List.length_take]
            omega)
          fun j hj _ => ?_⟩
    simp only [List.length_take] at hj
    have hj' : j < pref.length := by omega
    have hget := hall j hj'
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj'] at hget
    simp only [Option.some.injEq] at hget
    simp [List.getElem_take, hget]

section

set_option mp.constantTime true
variable {ℓ : Secrecy}

private mp def copySlice (dst : &mut [Labeled ℓ UInt8]) (src : &[Labeled ℓ UInt8]) requires
  src.len ≤ dst.len ensures dst'.toList.take src.len = src.toList : Unit := do
  let mut i : usize := 0
  for b in src
      invariant pref _ =>
      i' = pref.length ∧ i' ≤ src.len ∧ dst'.toList.take i' = src.toList.take i' do
    dst[i] := b
    i := i + 1

mp prove copySlice by
  mp_vc [copySlice.Pre, copySlice.Post, range_usize_length]
  case loop_entry.b => simp
  case loop_step.b =>
    refine ⟨by omega, by omega, ?_⟩
    have hgb : src.toList[b]'(by omega) = src.toList[pref.length]'(by omega) := by
      simp [‹b = pref.length›]
    rw [list_take_set_succ _
        (by
          simp only [Vector.length_toList]
          omega),
      ‹List.take i' dst'.toList = List.take i' src.toList›, ‹i' = pref.length›, hgb,
      List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  case loop_exit.b =>
    have h := ‹List.take i' dst'.toList = List.take i' src.toList›
    rw [‹i' = src.toList.length›, List.take_length] at h
    exact h
  all_goals mp_arith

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
  all_goals
    try
      fail_if_success unfold sliceIsPrefix.Post
      fail_if_success show _ ∧ _ ≤ _ ∧ (_ ↔ _)
      mp_arith [sliceIsPrefix.Pre]
  case loop_entry.b => simp
  case loop_step.b.then =>
    obtain ⟨hi, hle, heq⟩ := hinv
    mp_step [sliceIsPrefix.Pre, slice_elem_eq]
    refine ⟨by omega, by omega, (fun h => by cases h), fun hall => ?_⟩
    have hget := hall prefLoop.length (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    simp only [Option.some.injEq] at hget
    exact
      False.elim (‹s.toList[i'] ≠ pref.toList[b]› (by simpa [hi, ‹b = prefLoop.length›] using hget))
  case loop_step.b.else =>
    obtain ⟨hi, hle, heq⟩ := hinv
    mp_step [sliceIsPrefix.Pre, slice_elem_eq]
    refine
      ⟨by omega, by omega, fun hok j hj => ?_, fun hall => heq.mpr fun j hj => hall j (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hjeq
    · exact heq.mp hok j (by omega)
    · subst hjeq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.some.injEq]
      exact Classical.not_not.mp (by simpa [hi, ‹b = prefLoop.length›] using h_else)
  case loop_exit.b =>
    obtain ⟨hi, hle, heq⟩ := hinv
    mp_step [sliceIsPrefix.Pre, sliceIsPrefix.Post, range_usize_length]
    rw [hi] at heq
    cases eqOk'
    · symm
      rw [Bool.eq_false_iff]
      intro hp
      rw [isPrefixOf_iff_getElem? (by omega)] at hp
      exact Bool.false_ne_true (heq.mpr hp)
    · symm
      exact (isPrefixOf_iff_getElem? (by omega)).mpr (heq.mp rfl)

/-! ## Reader combinators -/

private theorem decodeBE_lt_of_eq {bs : List UInt8} {v : UInt64} {k : Nat}
    (heq : decodeBE bs = v.toNat) (hk : 256 ^ bs.length ≤ k) : v.toNat < k := by
  have hlt := decodeBE_lt bs
  rw [heq] at hlt
  exact Nat.lt_of_lt_of_le hlt hk

private theorem decodeBE_two (a b : UInt8) :
    decodeBE [a, b] = (a.toUInt64 <<< 8 ||| b.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b] (by simp)]
  rfl

private theorem decodeBE_two_lt (a b : UInt8) : (a.toUInt64 <<< 8 ||| b.toUInt64) < 2 ^ 16 := by
  rw [UInt64.lt_iff_toNat_lt, show (2 ^ 16 : UInt64) = 65536 from rfl]
  exact decodeBE_lt_of_eq (decodeBE_two a b) (by simp)

private theorem decodeLE_two (a b : UInt8) :
    decodeLE [a, b] = (b.toUInt64 <<< 8 ||| a.toUInt64).toNat :=
  decodeBE_two b a

private theorem decodeLE_two_lt (a b : UInt8) : (b.toUInt64 <<< 8 ||| a.toUInt64) < 2 ^ 16 :=
  decodeBE_two_lt b a

private theorem decodeBE_four {a b c d : UInt8} :
    decodeBE [a, b, c, d] =
      (((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b, c, d] (by simp)]
  rfl

private theorem decodeBE_four_lt {a b c d : UInt8} :
    (((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64) < 2 ^ 32 := by
  rw [UInt64.lt_iff_toNat_lt, show (2 ^ 32 : UInt64) = 4294967296 from rfl]
  exact decodeBE_lt_of_eq (@decodeBE_four a b c d) (by simp)

private theorem decodeLE_four {a b c d : UInt8} :
    decodeLE [a, b, c, d] =
      (((d.toUInt64 <<< 8 ||| c.toUInt64) <<< 8 ||| b.toUInt64) <<< 8 ||| a.toUInt64).toNat :=
  decodeBE_four

private theorem decodeLE_four_lt {a b c d : UInt8} :
    (((d.toUInt64 <<< 8 ||| c.toUInt64) <<< 8 ||| b.toUInt64) <<< 8 ||| a.toUInt64) < 2 ^ 32 :=
  decodeBE_four_lt

private theorem decodeBE_eight {a b c d e f g h : UInt8} :
    decodeBE [a, b, c, d, e, f, g, h] =
      (((((((a.toUInt64 <<< 8 ||| b.toUInt64) <<< 8 ||| c.toUInt64) <<< 8 ||| d.toUInt64) <<< 8 |||
                      e.toUInt64) <<<
                    8 |||
                  f.toUInt64) <<<
                8 |||
              g.toUInt64) <<<
            8 |||
          h.toUInt64).toNat := by
  rw [← toNat_wordBE [a, b, c, d, e, f, g, h] (by simp)]
  rfl

private theorem decodeLE_eight {a b c d e f g h : UInt8} :
    decodeLE [a, b, c, d, e, f, g, h] =
      (((((((h.toUInt64 <<< 8 ||| g.toUInt64) <<< 8 ||| f.toUInt64) <<< 8 ||| e.toUInt64) <<< 8 |||
                      d.toUInt64) <<<
                    8 |||
                  c.toUInt64) <<<
                8 |||
              b.toUInt64) <<<
            8 |||
          a.toUInt64).toNat :=
  decodeBE_eight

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
    try
      fail_if_success unfold readU8.Post
      mp_step [readU8.Pre]
      mp_frame
      done
  case post.then =>
    apply reader_err_branch
    mp_step
    rw [window_rest_eq, Parser.u8_eq_none, ← List.length_eq_zero_iff, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 1 ‹x.lo = r.lo + 1› ‹x.hi = r.hi›,
      list_take_one_drop r_data r
        (by
          simp only [Window.len]
          omega),
      Parser.u8_eq_some]
    simp only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray, List.drop_succ_cons,
      List.drop_zero]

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
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readBE2.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.be2_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 2 ‹x.lo = r.lo + 2› ‹x.hi = r.hi›, Parser.be2_eq_some,
      reader_take2 r (by omega), Window.rest_length_of_slice]
    exact ⟨⟨by omega, decodeBE_two _ _, rfl⟩, decodeBE_two_lt _ _⟩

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
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readLE2.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.le2_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 2 ‹x.lo = r.lo + 2› ‹x.hi = r.hi›, Parser.le2_eq_some,
      reader_take2 r (by omega), Window.rest_length_of_slice]
    exact ⟨⟨by omega, decodeLE_two _ _, rfl⟩, decodeLE_two_lt _ _⟩

-- Read a big-endian 4-byte unsigned integer from `r`.
public mp def atomic readBE4 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.be4 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 32) ∧
    (result = err () → Parser.be4 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 4 then
    return err ()
  let v := ((r[0].toUInt64 <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[2].toUInt64) <<< 8 ||| r[3].toUInt64
  r.advance 4
  return ok v

mp prove readBE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readBE4.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.be4_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 4 ‹x.lo = r.lo + 4› ‹x.hi = r.hi›, Parser.be4_eq_some,
      reader_take4 r (by omega), Window.rest_length_of_slice]
    exact ⟨⟨by omega, decodeBE_four, rfl⟩, decodeBE_four_lt⟩

-- Read a little-endian 4-byte unsigned integer from `r`.
public mp def atomic readLE4 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.le4 r.bytes = some (v.toNat, r'.bytes) ∧ v < 2 ^ 32) ∧
    (result = err () → Parser.le4 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 4 then
    return err ()
  let v := ((r[3].toUInt64 <<< 8 ||| r[2].toUInt64) <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[0].toUInt64
  r.advance 4
  return ok v

mp prove readLE4 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readLE4.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.le4_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 4 ‹x.lo = r.lo + 4› ‹x.hi = r.hi›, Parser.le4_eq_some,
      reader_take4 r (by omega), Window.rest_length_of_slice]
    exact ⟨⟨by omega, decodeLE_four, rfl⟩, decodeLE_four_lt⟩

-- Read a big-endian 8-byte unsigned integer from `r`.
public mp def atomic readBE8 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.be8 r.bytes = some (v.toNat, r'.bytes)) ∧
    (result = err () → Parser.be8 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 8 then
    return err ()
  let v :=
    ((((((r[0].toUInt64 <<< 8 ||| r[1].toUInt64) <<< 8 ||| r[2].toUInt64) <<< 8 |||
                      r[3].toUInt64) <<<
                    8 |||
                  r[4].toUInt64) <<<
                8 |||
              r[5].toUInt64) <<<
            8 |||
          r[6].toUInt64) <<<
        8 |||
      r[7].toUInt64
  r.advance 8
  return ok v

mp prove readBE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readBE8.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.be8_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 8 ‹x.lo = r.lo + 8› ‹x.hi = r.hi›, Parser.be8_eq_some,
      reader_take8 r (by omega), Window.rest_length_of_slice]
    exact ⟨by omega, decodeBE_eight, rfl⟩

-- Read a little-endian 8-byte unsigned integer from `r`.
public mp def atomic readLE8 (r : &mut Reader (Labeled ℓ UInt8)) ensures
  (∀ v, result = ok v → Parser.le8 r.bytes = some (v.toNat, r'.bytes)) ∧
    (result = err () → Parser.le8 r.bytes = none) :
  Result Unit (Labeled ℓ UInt64) := do
  if r.len < 8 then
    return err ()
  let v :=
    ((((((r[7].toUInt64 <<< 8 ||| r[6].toUInt64) <<< 8 ||| r[5].toUInt64) <<< 8 |||
                      r[4].toUInt64) <<<
                    8 |||
                  r[3].toUInt64) <<<
                8 |||
              r[2].toUInt64) <<<
            8 |||
          r[1].toUInt64) <<<
        8 |||
      r[0].toUInt64
  r.advance 8
  return ok v

mp prove readLE8 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [readLE8.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    apply reader_err_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, Parser.le8_eq_none, Window.rest_length_of_slice]
    omega
  case post.else =>
    apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r _ 8 ‹x.lo = r.lo + 8› ‹x.hi = r.hi›, Parser.le8_eq_some,
      reader_take8 r (by omega), Window.rest_length_of_slice]
    exact ⟨by omega, decodeLE_eight, rfl⟩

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
    try
      fail_if_success show (_ = ok () → _) ∧ _
      mp_step [expectTag.Pre, sliceIsPrefix.Pre, ↓reduceIte]
      try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
      first
      | exact slice_sub_witness_simp _ _ _ (by omega)
      | ( mp_frame
          done)
      | grind [Window.inside, Slice.bounded]
  case post.then =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    mp_step
    have := of_decide_eq_true h_then
    rw [window_rest_eq, Parser.tag_eq_none, Bool.eq_false_iff]
    intro hp
    rw [Parser.isPrefixOf_iff_take, Window.rest_length_of_slice] at hp
    omega
  case post.else.then =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    mp_step [sliceIsPrefix.Post, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    have hsub := slice_sub_eq_rest_simp r_data _ _ ‹_›
    rw [isPrefixOf_congr ‹Slice.toList _ = lit.toList› hsub] at h_sliceIsPrefix
    rw [window_rest_eq, Parser.tag_eq_none, ← h_sliceIsPrefix, h_then]
  case post.else.else =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    mp_step [sliceIsPrefix.Post, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    have hsub := slice_sub_eq_rest_simp r_data _ _ ‹_›
    rw [isPrefixOf_congr ‹Slice.toList _ = lit.toList› hsub] at h_sliceIsPrefix
    let r0 : Window 0 r_data.toList.length := ‹_›
    rw [window_rest_eq, window_rest_eq,
      Window.rest_advance r_data r0 x lit.toList.length ‹x.lo = r0.lo + lit.toList.length›
        ‹x.hi = r0.hi›,
      Parser.tag_eq_some]
    exact ⟨by rw [← h_sliceIsPrefix, h_else_2], rfl⟩

private theorem reader_rest_getElem? {d : Slice UInt8} (r : Window 0 d.toList.length) (i : Nat)
    (hi : i < r.hi - r.lo) :
    (Window.rest d r)[i]? =
      some
        (d.toVector[r.lo + i]'(by
            have := r.inside
            simp only [Slice.len]
            omega)) := by
  rw [List.getElem?_eq_getElem
      (by
        rw [Window.rest_length_of_slice]
        exact hi)]
  exact
    congrArg some
      (reader_elem_eq d r i
          (by
            simp only [Window.len]
            exact hi)).symm

private theorem takeLine_crlf_of_get {bs : List UInt8} {maxLen : Nat}
    (hbd : 2 ≤ bs.length ∧ bs.length ≤ maxLen)
    (hend : bs[bs.length - 1]? = some 0x0a ∧ bs[bs.length - 2]? = some 0x0d) :
    Parser.takeLine maxLen bs = some (bs.take (bs.length - 2), []) := by
  unfold Parser.takeLine
  rw [ite_eq_left hbd.2, ite_eq_left ⟨by omega, hend.1⟩, ite_eq_left ⟨hbd.1, hend.2⟩]

private theorem takeLine_lf_of_get {bs : List UInt8} {maxLen : Nat}
    (hbd : 1 ≤ bs.length ∧ bs.length ≤ maxLen) (hlf : bs[bs.length - 1]? = some 0x0a)
    (hncr : ¬(2 ≤ bs.length ∧ bs[bs.length - 2]? = some 0x0d)) :
    Parser.takeLine maxLen bs = some (bs.take (bs.length - 1), []) := by
  unfold Parser.takeLine
  rw [ite_eq_left hbd.2, ite_eq_left ⟨hbd.1, hlf⟩, ite_eq_right hncr]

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

private theorem takeLine_none_empty {d : Slice UInt8} (r : Window 0 d.toList.length) (maxLen : Nat)
    (h0 : r.hi - r.lo = 0) : Parser.takeLine maxLen (Window.rest d r) = none := by
  rw [Parser.takeLine_eq_none maxLen]
  refine Or.inl ?_
  rw [Window.rest_length_of_slice]
  exact h0

private theorem takeLine_none_long {d : Slice UInt8} (r : Window 0 d.toList.length) (maxLen : Nat)
    (hgt : maxLen < r.hi - r.lo) : Parser.takeLine maxLen (Window.rest d r) = none := by
  rw [Parser.takeLine_eq_none maxLen]
  refine Or.inr (Or.inl ?_)
  rw [Window.rest_length_of_slice]
  exact hgt

private theorem takeLine_none_no_lf {d : Slice UInt8} (r : Window 0 d.toList.length) (maxLen : Nat)
    (hpos : 0 < r.hi - r.lo)
    (hne :
      d.toList[r.lo + (r.hi - r.lo - 1)]'(reader_idx_lt r (r.hi - r.lo - 1) (by omega)) ≠ 0x0a) :
    Parser.takeLine maxLen (Window.rest d r) = none := by
  rw [Parser.takeLine_eq_none maxLen]
  right
  right
  rw [Window.rest_length_of_slice, reader_rest_getElem? r _ (by omega)]
  intro hlf
  exact hne (by simpa [Slice.toVector] using Option.some.inj hlf)

/-- Evidence for a `stripLineEnd` drop-back step over `r` to `x`. This is proof-only evidence. -/
private structure StripLineStep (d : Slice UInt8) (r : Window 0 d.toList.length)
    (x : Window r.lo r.hi) (maxLen n : Nat) : Prop where
  /-- The remaining reader window is non-empty. -/
  posLen : 0 < r.hi - r.lo
  /-- The remaining reader window has at least `n` bytes. -/
  minLen : n ≤ r.hi - r.lo
  /-- The remaining reader window fits within `maxLen`. -/
  maxBound : r.hi - r.lo ≤ maxLen
  /-- The updated window keeps the start offset `r.lo`. -/
  loEq : x.lo = r.lo
  /-- The updated window drops `n` bytes from the end. -/
  hiEq : x.hi = r.hi - n
  /-- The final byte of the remaining reader window is LF (`0x0a`). -/
  lastLf : d.toList[r.lo + (r.hi - r.lo - 1)]'(reader_idx_lt r (r.hi - r.lo - 1) (by omega)) = 0x0a

private theorem takeLine_crlf_step {d : Slice UInt8} {r : Window 0 d.toList.length}
    {x : Window r.lo r.hi} {maxLen : Nat} (h : StripLineStep d r x maxLen 2)
    (hcr :
      d.toList[r.lo + (r.hi - r.lo - 2)]'(reader_idx_lt r (r.hi - r.lo - 2)
            (by
              have := h.minLen
              omega)) =
        0x0d) :
    Parser.takeLine maxLen (Window.rest d r) = some (Window.rest d x, []) := by
  have hlen := Window.rest_length_of_slice d r
  have hmin := h.minLen
  have hmax := h.maxBound
  have hlf' : (Window.rest d r)[(Window.rest d r).length - 1]? = some 0x0a := by
    rw [hlen, reader_rest_getElem? r _ (by omega)]
    simpa [Slice.toVector] using congrArg some h.lastLf
  have hcr' : (Window.rest d r)[(Window.rest d r).length - 2]? = some 0x0d := by
    rw [hlen, reader_rest_getElem? r _ (by omega)]
    simpa [Slice.toVector] using congrArg some hcr
  rw [Window.rest_dropBack d r x 2 h.loEq h.hiEq,
    takeLine_crlf_of_get ⟨by omega, by omega⟩ ⟨hlf', hcr'⟩, hlen]

private theorem takeLine_lf_step {d : Slice UInt8} {r : Window 0 d.toList.length}
    {x : Window r.lo r.hi} {maxLen : Nat} (h : StripLineStep d r x maxLen 1)
    (hncr :
      ¬(2 ≤ (Window.rest d r).length ∧
          (Window.rest d r)[(Window.rest d r).length - 2]? = some 0x0d)) :
    Parser.takeLine maxLen (Window.rest d r) = some (Window.rest d x, []) := by
  have hlen := Window.rest_length_of_slice d r
  have hmin := h.minLen
  have hmax := h.maxBound
  have hlf' : (Window.rest d r)[(Window.rest d r).length - 1]? = some 0x0a := by
    rw [hlen, reader_rest_getElem? r _ (by omega)]
    simpa [Slice.toVector] using congrArg some h.lastLf
  rw [Window.rest_dropBack d r x 1 h.loEq h.hiEq, takeLine_lf_of_get ⟨by omega, by omega⟩ hlf' hncr,
    hlen]

mp prove stripLineEnd by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (_ = ok () → _) ∧ _
      try simp only [decide_eq_true_eq] at *
      mp_step [stripLineEnd.Pre, Span.start]
      mp_frame
      all_goals try mp_arith [Span.start]
  case post.then =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    exact takeLine_none_empty r maxLen (by omega)
  case post.else.then =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    exact takeLine_none_long r maxLen (by omega)
  case post.else.else.then =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    exact takeLine_none_no_lf r maxLen (by omega) (by simpa using ‹_ ≠ (10 : UInt8)›)
  case post.else.else.else.then.then =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    exact
      takeLine_crlf_step
        ⟨by omega, by omega, by omega, by omega, by omega, by simp_all [Slice.toVector]⟩
        (by simp_all [Slice.toVector])
  case post.else.else.else.then.else =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    have hncr :
      ¬(2 ≤ (Window.rest r_data r).length ∧
          (Window.rest r_data r)[(Window.rest r_data r).length - 2]? = some 0x0d) := by
      rw [Window.rest_length_of_slice, reader_rest_getElem? r _ (by omega)]
      rintro ⟨_, hcr⟩
      exact ‹¬(_ = (13 : UInt8))› (by simpa [Slice.toVector] using Option.some.inj hcr)
    exact
      takeLine_lf_step
        ⟨by omega, by omega, by omega, by omega, by omega, by simp_all [Slice.toVector]⟩ hncr
  case post.else.else.else.else =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    try simp only [decide_eq_true_eq] at *
    mp_step
    have hlen := Window.rest_length_of_slice r_data r
    exact
      takeLine_lf_step
        ⟨by omega, by omega, by omega, by omega, by omega, by simp_all [Slice.toVector]⟩
        (fun h => by omega)

private theorem reader_be4_of_get {d : Slice UInt8} (r : Window 0 d.toList.length) {v : UInt64}
    (h4 : 4 ≤ r.hi - r.lo)
    (hget :
      decodeBE
          [d.toList[r.lo]'(reader_idx_lt r 0 (by omega)),
            d.toList[r.lo + 1]'(reader_idx_lt r 1 (by omega)),
            d.toList[r.lo + 2]'(reader_idx_lt r 2 (by omega)),
            d.toList[r.lo + 3]'(reader_idx_lt r 3 (by omega))] =
        v.toNat) :
    Parser.be4 (Window.rest d r) = some (v.toNat, (Window.rest d r).drop 4) := by
  rw [Parser.be4_eq_some, reader_take4 r h4]
  refine ⟨?_, hget, rfl⟩
  rw [Window.rest_length_of_slice]
  exact h4

/-- Hypotheses for the success branch of `readLengthPrefixed`. This is proof-only evidence. -/
private structure ReadLenPrefStep (d xs : Slice UInt8) (r : Window 0 d.toList.length)
    (w2 w1 : Window r.lo r.hi) (a : List UInt8) (lenVal maxLen : Nat) : Prop where
  /-- The 4-byte length prefix parsed as `lenVal`. -/
  be4Ok : Parser.be4 (Window.rest d r) = some (lenVal, (Window.rest d r).drop 4)
  /-- The length prefix respects `maxLen`. -/
  lenMax : lenVal ≤ maxLen
  /-- The remaining reader window fits the 4-byte prefix and `lenVal` payload bytes. -/
  lenFit : r.lo + 4 + lenVal ≤ r.hi
  /-- Window `w2` advances `r` past the 4-byte prefix. -/
  w2Lo : w2.lo = r.lo + 4
  /-- Window `w2` preserves the upper bound of `r`. -/
  w2Hi : w2.hi = r.hi
  /-- Window `w1` advances `w2` past the `lenVal`-byte payload. -/
  w1Lo : w1.lo = w2.lo + lenVal
  /-- Window `w1` preserves the upper bound of `w2`. -/
  w1Hi : w1.hi = w2.hi
  /-- Subslice `xs` views the `lenVal`-byte payload starting at `w2.lo`. -/
  subEq :
    if w2.lo = 0 ∧ w2.lo + lenVal - w2.lo = d.toList.length then xs.toList = d.toList
    else xs.toList = (d.toList.drop w2.lo).take (w2.lo + lenVal - w2.lo)
  /-- Output buffer `a` received a copy of `xs`. -/
  copied : a.take xs.toList.length = xs.toList

private theorem readLengthPrefixed_ok_step {d xs : Slice UInt8} {r : Window 0 d.toList.length}
    {w2 w1 : Window r.lo r.hi} {a : List UInt8} {lenVal maxLen : Nat}
    (h : ReadLenPrefStep d xs r w2 w1 a lenVal maxLen) :
    Parser.lengthPrefixed maxLen (Window.rest d r) = some (a.take lenVal, Window.rest d w1) := by
  have hr := r.inside
  have hs : xs.toList = (d.toList.drop (r.lo + 4)).take lenVal :=
    slice_sub_eq_take_simp d xs (r.lo + 4) lenVal
      (by
        have := h.lenFit
        omega)
      (by
        have hsub := h.subEq
        rwa [h.w2Lo] at hsub)
  have hrest4 : Window.rest d w2 = (Window.rest d r).drop 4 :=
    Window.rest_advance d r w2 4 h.w2Lo h.w2Hi
  have hslice : xs.toList = ((Window.rest d r).drop 4).take lenVal := by
    rw [hs, ← hrest4, ← h.w2Lo]
    exact
      Window.rest_take_eq d w2 lenVal
        (by
          simp only [Window.len]
          have := h.w2Lo
          have := h.w2Hi
          have := h.lenFit
          omega)
  have hrest : Window.rest d w1 = ((Window.rest d r).drop 4).drop lenVal := by
    rw [Window.rest_advance d w2 w1 lenVal h.w1Lo h.w1Hi, hrest4]
  have hlenx : xs.toList.length = lenVal := by
    rw [hs,
      List.length_take_of_le
        (by
          rw [List.length_drop]
          have := h.lenFit
          omega)]
  have hc := h.copied
  rw [hlenx, hslice] at hc
  rw [Parser.lengthPrefixed_eq_some]
  refine ⟨lenVal, (Window.rest d r).drop 4, h.be4Ok, h.lenMax, ?_, hc, hrest⟩
  rw [List.length_drop, Window.rest_length_of_slice]
  have := h.lenFit
  omega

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
          Parser.lengthPrefixed maxLen r.bytes = some (payload, tail) ∧ out.len < payload.length)) :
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

private theorem readLengthPrefixed_err_out {bs : List UInt8} {maxLen outLen n : Nat}
    (hbe4 : Parser.be4 bs = some (n, bs.drop 4)) (hmax : n ≤ maxLen) (hout : outLen < n) :
    Parser.lengthPrefixed maxLen bs = none ∨
      ∃ payload tail,
        Parser.lengthPrefixed maxLen bs = some (payload, tail) ∧ outLen < payload.length := by
  by_cases hfit : n ≤ bs.length - 4
  · have hdrop : n ≤ (bs.drop 4).length := by
      rw [List.length_drop]
      exact hfit
    right
    refine ⟨(bs.drop 4).take n, (bs.drop 4).drop n, ?_, ?_⟩
    · rw [Parser.lengthPrefixed_eq_some]
      exact ⟨n, bs.drop 4, hbe4, hmax, hdrop, rfl, rfl⟩
    · rw [List.length_take_of_le hdrop]
      exact hout
  · left
    rw [Parser.lengthPrefixed_eq_none]
    refine Or.inr ⟨n, bs.drop 4, hbe4, Or.inr ?_⟩
    rw [List.length_drop]
    omega

private theorem readLengthPrefixed_err_payload {bs : List UInt8} {maxLen n : Nat}
    (hbe4 : Parser.be4 bs = some (n, bs.drop 4)) (hshort : bs.length - 4 < n) :
    Parser.lengthPrefixed maxLen bs = none := by
  rw [Parser.lengthPrefixed_eq_none]
  refine Or.inr ⟨n, bs.drop 4, hbe4, Or.inr ?_⟩
  rw [List.length_drop]
  omega

private theorem readLengthPrefixed_err_max {bs : List UInt8} {maxLen n : Nat}
    (hbe4 : Parser.be4 bs = some (n, bs.drop 4)) (hgt : maxLen < n) :
    Parser.lengthPrefixed maxLen bs = none := by
  rw [Parser.lengthPrefixed_eq_none]
  exact Or.inr ⟨n, bs.drop 4, hbe4, Or.inl hgt⟩

mp prove readLengthPrefixed by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      fail_if_success unfold copySlice.Pre
      mp_step [readLengthPrefixed.Pre, BE4.get.Post, ↓reduceIte]
      try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
      first
      | ( mp_frame
          done)
      | grind [Window.inside, Slice.bounded]
  case pre.Millipede.Lib.Codec.copySlice.else.else.else.else =>
    mp_step [copySlice.Pre, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
    have hle := slice_sub_len_le ‹if _ = 0 ∧ _ then _ else _›
    simp_all only []
    omega
  case post.then =>
    apply reader_err_branch
    mp_step
    have := of_decide_eq_true h_then
    left
    rw [window_rest_eq, Parser.lengthPrefixed_eq_none, Window.rest_length_of_slice]
    exact Or.inl (by omega)
  all_goals
    try apply reader_err_branch
    try apply reader_ok_branch
    try simp only [decide_eq_true_eq] at *
    mp_step [BE4.get.Post, copySlice.Post, List.map_cons, List.map_nil, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
    have h4 : ¬(‹Window 0 r_data.toList.length›.hi - ‹Window 0 r_data.toList.length›.lo < 4) := by
      omega
    have hbe4 := reader_be4_of_get ‹Window 0 r_data.toList.length› (by omega) ‹_ = decodeBE _›.symm
  case post.else.then =>
    rw [window_rest_eq]
    exact Or.inl (readLengthPrefixed_err_max hbe4 (by omega))
  case post.else.else.then =>
    rw [window_rest_eq]
    exact readLengthPrefixed_err_out hbe4 (by omega) (by omega)
  case
    post.else.else.else.then =>
    have hlen := Window.rest_length_of_slice r_data ‹Window 0 r_data.toList.length›
    rw [window_rest_eq]
    exact Or.inl (readLengthPrefixed_err_payload hbe4 (by omega))
  case post.else.else.else.else =>
    rw [window_rest_eq, window_rest_eq]
    refine
      ⟨readLengthPrefixed_ok_step
          ⟨hbe4, by omega, by omega, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, by
            rw [‹a.toList = _›]
            exact h_copySlice⟩,
        by omega, by omega⟩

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
    try
      fail_if_success show (∀ _, _ = ok _ → _) ∧ _
      fail_if_success unfold copySlice.Pre
      mp_step [copyToSlice.Pre, ↓reduceIte]
      try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
      first
      | ( mp_frame
          done)
      | grind [Window.inside, Slice.bounded]
  case pre.Millipede.Lib.Codec.copySlice.else =>
    mp_step [copySlice.Pre, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray, decide_eq_true_eq] at *
    have : ¬(out.toList.length < r.hi - r.lo) := fun h => h_else (decide_eq_true h)
    have hle := slice_sub_len_le ‹if _ = 0 ∧ _ then _ else _›
    simp_all only []
    omega
  case post.then =>
    apply reader_err_branch
    mp_step
    have := of_decide_eq_true h_then
    omega
  case post.else =>
    apply reader_ok_branch
    mp_step [copySlice.Post, ↓reduceIte]
    have : ¬(out.toList.length < r.hi - r.lo) := fun h => h_else (decide_eq_true h)
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    have hs := slice_sub_eq_take_simp r_data _ r.lo (r.hi - r.lo) (by omega) ‹_›
    have hslen : x.toList.length = r.hi - r.lo := by
      rw [congrArg List.length hs, List.length_take, List.length_drop]
      omega
    rw [window_rest_eq, window_rest_eq]
    exact
      ⟨by omega, by rw [‹a.toList = _›, ← hslen, h_copySlice, hs],
        Window.rest_empty r_data _ (by omega)⟩

end

/-- Evidence that `k` is the first index of `b` in `l`, or `l.length` when `b` is absent. This is
proof-only evidence. -/
private structure FirstMatchAt (b : UInt8) (l : List UInt8) (k : Nat) : Prop where
  /-- The match index lies within `l`. -/
  leLen : k ≤ l.length
  /-- Every byte strictly before `k` differs from `b`. -/
  beforeNe : ∀ j, j < k → l[j]? ≠ some b
  /-- When `k < l.length`, the byte at `k` equals `b`. -/
  atMatch : k < l.length → l[k]? = some b

private theorem length_takeWhile_ne {b : UInt8} (l : List UInt8) (k : Nat)
    (hk : FirstMatchAt b l k) : (l.takeWhile (· != b)).length = k := by
  induction l generalizing k with
  | nil =>
    have : k = 0 := by
      have := hk.leLen
      simp at this
      exact this
    subst this
    rfl
  | cons a l ih =>
    cases k with
    | zero =>
      have ha : a = b := by simpa using hk.atMatch (by simp)
      subst ha
      simp
    | succ
      k =>
      have hne : (a != b) = true :=
        bne_iff_ne.mpr (by simpa using hk.beforeNe 0 (Nat.zero_lt_succ k))
      simp only [List.takeWhile_cons, hne, ↓reduceIte, List.length_cons]
      congr 1
      exact
        ih k
          ⟨by simpa using hk.leLen, fun j hj => by
            simpa using hk.beforeNe (j + 1) (Nat.succ_lt_succ hj), fun hlt => by
            simpa using hk.atMatch (Nat.succ_lt_succ hlt)⟩

/-- Loop invariant for `findByte`, tracking cursor position, candidate match index, and prior
mismatches. This is proof-only evidence. -/
private structure FindByteInv (bs : List UInt8) (b : UInt8) (prefLen i idx len : Nat) : Prop where
  /-- The counter `i` matches the scanned prefix length. -/
  posEq : i = prefLen
  /-- The counter stays within `len`. -/
  posLe : i ≤ len
  /-- The candidate match index stays within `len`. -/
  idxLe : idx ≤ len
  /-- A recorded match lies strictly before `i` and equals `b`. -/
  foundSpec : idx < len → idx < i ∧ bs[idx]? = some b
  /-- Every position before `min idx i` differs from `b`. -/
  beforeNe : ∀ j, j < min idx i → bs[j]? ≠ some b

-- Return the index of the first occurrence of `b` in `r`, or `r.len` if `b` is absent.
public mp def findByte (r : &mut Reader UInt8) (b : UInt8) ensures
  result ≤ r.len ∧ result = (r.bytes.takeWhile (· != UInt8.ofNat b)).length ∧ r' = r.start :
  usize := do
  let s := r.restSlice
  let mut idx := r.len
  let mut i : usize := 0
  for x in s
      invariant pref _ => FindByteInv r.bytes b pref.length i' idx' r.len do
    if idx == r.len then
      if x == b then
        idx := i
    i := i + 1
  return idx

/-- Evidence for a non-matching byte step in `findByte`. This is proof-only evidence. -/
private structure FindByteMiss (d : Slice UInt8) (r : Window 0 d.toList.length) (b : UInt8)
    (k i idx : Nat) : Prop where
  /-- The loop invariant before this step. -/
  inv : FindByteInv (Window.rest d r) b k i idx (r.hi - r.lo)
  /-- The current step index is within the remaining window. -/
  inRange : k < r.hi - r.lo
  /-- No match has been recorded yet. -/
  unfound : idx = r.hi - r.lo
  /-- The byte at position `k` differs from `b`. -/
  byteNe : d.toList[r.lo + k]'(reader_idx_lt r k inRange) ≠ b

private theorem findByte_step_miss {d : Slice UInt8} {r : Window 0 d.toList.length} {b : UInt8}
    {k i idx : Nat} (h : FindByteMiss d r b k i idx) :
    FindByteInv (Window.rest d r) b (k + 1) (i + 1) idx (r.hi - r.lo) := by
  have hi := h.inv.posEq
  have hile := h.inv.posLe
  have hidxle := h.inv.idxLe
  have hk := h.inRange
  have heq := h.unfound
  refine
    ⟨by omega, by omega, by omega, fun hlt =>
      ⟨by
        have := (h.inv.foundSpec hlt).1
        omega, (h.inv.foundSpec hlt).2⟩,
      fun j hj => ?_⟩
  rw [hi, Nat.min_eq_right (by omega)] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hjeq
  · exact h.inv.beforeNe j (by omega)
  · subst hjeq
    rw [reader_rest_getElem? r j hk]
    simp only [ne_eq, Option.some.injEq]
    simpa [Slice.toVector] using h.byteNe

mp prove findByte by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold findByte.Post
      fail_if_success apply FindByteInv.mk
      try have _hi := hinv.posEq
      mp_step [findByte.Pre]
      first
      | exact slice_sub_witness_simp _ _ _ (by omega)
      | ( mp_frame
          done)
  case loop_entry.x =>
    mp_step [findByte.Pre]
    exact ⟨rfl, Nat.zero_le _, Nat.le_refl _, fun h => by omega, fun _ h => by simp at h⟩
  case loop_step.x.then.then =>
    have hi := hinv.posEq
    have hile := hinv.posLe
    mp_step [findByte.Pre]
    refine
      ⟨by omega, by omega, by omega, fun _ => ⟨by omega, ?_⟩, fun j hj =>
        hinv.beforeNe j (by omega)⟩
    rw [hi, reader_rest_getElem? r pref.length (by omega)]
    simpa [Slice.toVector, ‹x = pref.length›] using congrArg some h_then_2
  case loop_step.x.then.else =>
    mp_step [findByte.Pre]
    exact findByte_step_miss ⟨hinv, by omega, h_then, by simpa [‹x = pref.length›] using h_else⟩
  case loop_step.x.else =>
    have hi := hinv.posEq
    have hile := hinv.posLe
    have hidxle := hinv.idxLe
    mp_step [findByte.Pre]
    have hlt := (hinv.foundSpec (by omega)).1
    exact
      ⟨by omega, by omega, by omega, fun h => ⟨by omega, (hinv.foundSpec h).2⟩, fun j hj =>
        hinv.beforeNe j (by omega)⟩
  case loop_exit.x =>
    have hi := hinv.posEq
    have hidxle := hinv.idxLe
    mp_step [findByte.Pre, findByte.Post, range_usize_length]
    have hlen : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
    have hr :=
      length_takeWhile_ne (Window.rest r_data r) idx'
        ⟨by omega, fun j hj => hinv.beforeNe j (by omega), fun hlt => (hinv.foundSpec (by omega)).2⟩
    exact ⟨by omega, by simpa only [UInt8.ofNat_toNat] using hr.symm⟩

private theorem list_all_take_succ {α : Type} (l : List α) (p : α → Bool) (k : Nat)
    (hk : k < l.length) : (l.take (k + 1)).all p = ((l.take k).all p && p (l[k]'hk)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]

-- Return `true` iff every byte `x` in `r` satisfies `lo ≤ x ∧ x ≤ hi`, leaving `r` unchanged.
public mp def allInRange (r : &mut Reader UInt8) (lo hi : UInt8) ensures
  result = r.bytes.all (fun b => decide (UInt8.ofNat lo ≤ b ∧ b ≤ UInt8.ofNat hi)) ∧ r' = r.start :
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
  all_goals
    try
      fail_if_success unfold allInRange.Post
      fail_if_success show _ = (List.all _ _)
      mp_step [allInRange.Pre]
      first
      | exact slice_sub_witness_simp _ _ _ (by omega)
      | ( mp_frame
          done)
  case loop_entry.b => simp
  case loop_step.b.then | loop_step.b.else.then =>
    mp_step
    rw [window_rest_eq] at *
    have hlen := Window.rest_length_of_slice r_data r
    rw [list_all_take_succ (Window.rest r_data r) _ pref.length (by omega), ←
      reader_list_elem r pref.length (by omega)]
    simp only [UInt8.le_iff_toNat_le, ‹b = pref.length›] at *
    generalize r_data.toList[r.lo + pref.length]'(reader_idx_lt r pref.length (by omega)) = bv at *
    have hf : decide (lo.toNat ≤ bv.toNat ∧ bv.toNat ≤ hi.toNat) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    rw [hf, Bool.and_false]
  case loop_step.b.else.else =>
    mp_step
    rw [window_rest_eq] at *
    have hlen := Window.rest_length_of_slice r_data r
    rw [list_all_take_succ (Window.rest r_data r) _ pref.length (by omega), ←
      reader_list_elem r pref.length (by omega)]
    simp only [UInt8.le_iff_toNat_le, ‹b = pref.length›] at *
    generalize r_data.toList[r.lo + pref.length]'(reader_idx_lt r pref.length (by omega)) = bv at *
    have ht : decide (lo.toNat ≤ bv.toNat ∧ bv.toNat ≤ hi.toNat) = true := by
      simp only [decide_eq_true_eq]
      omega
    rw [ht, Bool.and_true]
    exact hinv
  case loop_exit.b =>
    mp_step [allInRange.Post, range_usize_length]
    rw [window_rest_eq] at *
    have hlen : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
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
    try
      fail_if_success unfold readerEq.Post
      mp_step [readerEq.Pre, sliceIsPrefix.Pre, ↓reduceIte]
      try simp only [Vector.toList_mk, List.toList_toArray] at *
      first
      | exact slice_sub_witness_simp _ _ _ (by omega)
      | ( mp_frame
          done)
      | grind [Window.inside, Slice.bounded]
  case post.then =>
    mp_step [readerEq.Post]
    have hne : Window.rest r_data r ≠ lit.toList := fun h =>
      ‹r.hi - r.lo ≠ lit.toList.length› (by rw [← Window.rest_length_of_slice r_data r, h])
    simp [hne]
  case post.else =>
    mp_step [readerEq.Post, sliceIsPrefix.Post, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    let r0 : Window 0 r_data.toList.length := ‹_›
    have hlen : lit.toList.length = (Window.rest r_data r0).length := by
      rw [Window.rest_length_of_slice]
      dsimp only [r0]
      omega
    have hsub := slice_sub_eq_rest_simp r_data _ r0 ‹_›
    rw [isPrefixOf_congr ‹Slice.toList _ = lit.toList› hsub] at h_sliceIsPrefix
    rw [h_sliceIsPrefix, Bool.eq_iff_iff, Parser.isPrefixOf_iff_take, decide_eq_true_iff]
    exact
      ⟨fun ⟨_, ht⟩ => by rwa [hlen, List.take_length] at ht, fun heq =>
        ⟨by
          rw [heq, hlen]
          exact Nat.le_refl _, by rw [heq, List.take_length]⟩⟩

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
    try
      fail_if_success unfold writeU8.Post
      mp_step [writeU8.Pre]
      mp_frame
      done
  case post =>
    mp_step [writeU8.Pre, writeU8.Post]
    simp only [UInt8.ofNat_toNat, Vector.toList_set, Vector.toList_mk, List.toList_toArray]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    rw [‹x.lo = w.lo + 1›]
    exact list_take_set_succ b (by omega)

private theorem not_256_le_and_255 (n : Nat) : ¬(256 ≤ n &&& 255) :=
  Nat.not_le.mpr (and_255_lt n)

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
    try
      fail_if_success unfold writeBE2.Post
      mp_step [writeBE2.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeBE2.Pre, writeBE2.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtBE, encodeBE_two, Vector.toList_mk, List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
    try
      fail_if_success unfold writeLE2.Post
      mp_step [writeLE2.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeLE2.Pre, writeLE2.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtLE, encodeLE, encodeBE_two, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Vector.toList_mk, List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
    try
      fail_if_success unfold writeBE4.Post
      mp_step [writeBE4.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeBE4.Pre, writeBE4.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtBE, encodeBE_four, Nat.add_assoc, Vector.toList_mk,
      List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _, _, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
    try
      fail_if_success unfold writeLE4.Post
      mp_step [writeLE4.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeLE4.Pre, writeLE4.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtLE, encodeLE, encodeBE_four, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.add_assoc, Vector.toList_mk, List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _, _, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
    try
      fail_if_success unfold writeBE8.Post
      mp_step [writeBE8.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeBE8.Pre, writeBE8.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtBE, encodeBE_eight, Nat.add_assoc, Vector.toList_mk,
      List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _, _, _, _, _, _, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
    try
      fail_if_success unfold writeLE8.Post
      mp_step [writeLE8.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    mp_step [writeLE8.Pre, writeLE8.Post]
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    simp_all only [Parser.fmtLE, encodeLE, encodeBE_eight, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.add_assoc, Vector.toList_mk, List.toList_toArray]
    exact
      written_listSetAt _ _ [_, _, _, _, _, _, _, _]
        (by
          simp only [List.length_cons, List.length_nil]
          omega)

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
  all_goals
    try
      fail_if_success unfold writeBytes.Post
      fail_if_success show _ ∧ _ = _ ∧ written _ _ = _
      mp_step [writeBytes.Pre]
      mp_frame
      done
  case loop_entry.b => simp
  case loop_step.b =>
    obtain ⟨hlo, hhi, hbytes⟩ := hinv
    mp_step [writeBytes.Pre]
    refine ⟨by omega, by omega, ?_⟩
    have hgb : src.toList[b]'(by omega) = src.toList[pref.length]'(by omega) := by
      simp [‹b = pref.length›]
    rw [‹x.lo = w'.lo + 1›, hgb, List.take_add_one, List.getElem?_eq_getElem (by omega),
      Option.toList_some, ← List.append_assoc, ← hbytes]
    exact
      list_take_set_succ _
        (by
          simp only [Vector.length_toList]
          omega)
  case loop_exit.b =>
    obtain ⟨hlo, hhi, hbytes⟩ := hinv
    mp_step [writeBytes.Pre, writeBytes.Post, range_usize_length]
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

mp prove
  writeLengthPrefixed by
  mp_vc [writeLengthPrefixed.Pre, writeLengthPrefixed.Post, writeBE4.Pre, writeBE4.Post,
    writeBytes.Pre, writeBytes.Post, Parser.fmtLengthPrefixed, ↓reduceIte]
  all_goals
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    grind [Window.inside, Slice.bounded]

/-! ## Constant-time byte-slice comparison -/

private theorem xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    simpa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using congrArg (· ^^^ b) h
  · rintro rfl
    simp

private theorem or_xor_eq_zero (acc a b : UInt8) : (acc ||| (a ^^^ b)) = 0 ↔ acc = 0 ∧ a = b := by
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

private theorem take_succ_eq_iff {α : Type} {a b : List α} {k : Nat}
    (hk : k < a.length ∧ k < b.length) :
    a.take (k + 1) = b.take (k + 1) ↔ a.take k = b.take k ∧ a[k]'hk.1 = b[k]'hk.2 := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hk.1,
    List.getElem?_eq_getElem hk.2, Option.toList_some, Option.toList_some]
  have hlen : (a.take k).length = (b.take k).length := by
    simp [Nat.min_eq_left (Nat.le_of_lt hk.1), Nat.min_eq_left (Nat.le_of_lt hk.2)]
  exact
    ⟨fun heq => ⟨(List.append_inj heq hlen).1, List.singleton_inj.mp (List.append_inj heq hlen).2⟩,
      fun ⟨ht, he⟩ => by rw [ht, he]⟩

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
  mp_vc [ctEqMask.Pre, ctEqMask.Post, slice_elem_eq, range_usize_length]
  case
    post.then =>
    have hne : a.toList ≠ b.toList := fun h =>
      ‹a.toList.length ≠ b.toList.length› (congrArg List.length h)
    simp [hne]
  case post.else.then => omega
  case loop_entry.i.else.else => simp
  case loop_step.i.else.else.then =>
    rw [Nat.min_eq_right (by omega)] at *
    exact hinv
  case
    loop_step.i.else.else.else =>
    have hga : a.toList[i]'(by omega) = a.toList[pref.length]'(by omega) := by
      simp [‹i = pref.length›]
    have hgb : b.toList[i]'(by omega) = b.toList[pref.length]'(by omega) := by
      simp [‹i = pref.length›]
    rw [Nat.min_eq_left (by omega)] at hinv
    rw [Nat.min_eq_left (by omega), or_xor_eq_zero, hinv, hga, hgb,
      take_succ_eq_iff ⟨by omega, by omega⟩]
  case
    loop_exit.i.else.else =>
    rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)] at hinv
    rw [toNat_ctZeroBit]
    by_cases he : a.toList = b.toList
    · simp [he, hinv.mpr he]
    · have hne : acc' ≠ 0 := fun hz => he (hinv.mp hz)
      simp [he, hne]
  all_goals mp_arith

-- Constant-time equality check over public byte slices.
public mp def ctEq (a b : &[UInt8]) (maxLen : usize) requires
  a.len ≤ maxLen ∧ b.len ≤ maxLen ensures result = decide (a.toList = b.toList) : Bool := do
  let m := ctEqMask a b maxLen
  return m != 0

mp prove ctEq by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold ctEq.Post
      fail_if_success unfold ctEqMask.Pre
      mp_step [ctEq.Pre, ↓reduceIte]
      mp_frame
      done
  case pre.Millipede.Lib.Codec.ctEqMask =>
    have ha := slice_reborrow_eq (s := a) (by assumption)
    have hb := slice_reborrow_eq (s := b) (by assumption)
    unfold ctEqMask.Pre
    simp only [Slice.len, ha, hb]
    exact h_pre
  case post =>
    mp_step [ctEq.Pre, ctEq.Post, ctEqMask.Post, ↓reduceIte]
    try simp only [Vector.toList_mk, List.toList_toArray] at *
    by_cases h : a.toList = b.toList
    · have ht : r.toNat = 1 := by simp_all only [↓reduceIte]
      simp [h, show r ≠ 0 from fun hz => by simp [hz] at ht]
    · have hf : r.toNat = 0 := by
        have : b.toList ≠ a.toList := Ne.symm h
        simp_all only [↓reduceIte]
      simp [h, UInt64.toNat_inj.mp (by simpa using hf : r.toNat = (0 : UInt64).toNat)]

end ConstantTime

/-! ## StickyWriter combinators -/

section

set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Write a 2-byte big-endian unsigned integer to sticky writer `w`.
public mp def stickyBE2 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtBE 2 v) ∧
    (w.ok → w.pos + 2 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 2) ∧ w'.end = w.end :
  Unit := do
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8

mp prove stickyBE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold stickyBE2.Post
      try clear h_stickyPut
      mp_step [stickyBE2.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyBE2.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    clear h_stickyPut h_stickyPut_2
    mp_split_hyps
    simp_all only []
    have h :=
      (h1.trans h2).rewriteBytes (b₂ := Parser.fmtBE 2 v.toNat)
        (by
          rw [Parser.fmtBE, encodeBE_two]
          rfl)
    simpa only [Parser.length_fmtBE] using h.toPost

-- Write a 2-byte little-endian unsigned integer to sticky writer `w`.
public mp def stickyLE2 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLE 2 v) ∧
    (w.ok → w.pos + 2 ≤ w.end → w'.ok ∧ w'.pos = w.pos + 2) ∧ w'.end = w.end :
  Unit := do
  w.put (v &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8

mp prove stickyLE2 by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold stickyLE2.Post
      try clear h_stickyPut
      mp_step [stickyLE2.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyLE2.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    clear h_stickyPut h_stickyPut_2
    mp_split_hyps
    simp_all only []
    have h :=
      (h1.trans h2).rewriteBytes (b₂ := Parser.fmtLE 2 v.toNat)
        (by
          rw [Parser.fmtLE, encodeLE, encodeBE_two]
          rfl)
    simpa only [Parser.length_fmtLE] using h.toPost

-- Write a 4-byte big-endian unsigned integer to sticky writer `w`.
public mp def stickyBE4 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 32 ensures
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
    try
      fail_if_success unfold stickyBE4.Post
      try clear h_stickyPut
      try clear h_stickyPut_2
      try clear h_stickyPut_3
      mp_step [stickyBE4.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyBE4.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    have h3 := StickyAppend.ofPut h_stickyPut_3.1
    have h4 := StickyAppend.ofPut h_stickyPut_4.1
    clear h_stickyPut h_stickyPut_2 h_stickyPut_3 h_stickyPut_4
    mp_split_hyps
    simp_all only []
    have h :=
      (h1.trans (h2.trans (h3.trans h4))).rewriteBytes (b₂ := Parser.fmtBE 4 v.toNat)
        (by
          rw [Parser.fmtBE, encodeBE_four]
          rfl)
    simpa only [Parser.length_fmtBE] using h.toPost

-- Write a 4-byte little-endian unsigned integer to sticky writer `w`.
public mp def stickyLE4 (w : &mut StickyWriter (Labeled ℓ UInt8)) (v : Labeled ℓ UInt64) requires
  v < 2 ^ 32 ensures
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
    try
      fail_if_success unfold stickyLE4.Post
      try clear h_stickyPut
      try clear h_stickyPut_2
      try clear h_stickyPut_3
      mp_step [stickyLE4.Pre, UInt64.toNat_and, and_255_lt, not_256_le_and_255, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyLE4.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    have h3 := StickyAppend.ofPut h_stickyPut_3.1
    have h4 := StickyAppend.ofPut h_stickyPut_4.1
    clear h_stickyPut h_stickyPut_2 h_stickyPut_3 h_stickyPut_4
    mp_split_hyps
    simp_all only []
    have h :=
      (h1.trans (h2.trans (h3.trans h4))).rewriteBytes (b₂ := Parser.fmtLE 4 v.toNat)
        (by
          rw [Parser.fmtLE, encodeLE, encodeBE_four]
          rfl)
    simpa only [Parser.length_fmtLE] using h.toPost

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
    try
      fail_if_success unfold stickyBE8.Post
      try clear h_stickyPut
      try clear h_stickyPut_2
      try clear h_stickyPut_3
      try clear h_stickyPut_4
      try clear h_stickyPut_5
      try clear h_stickyPut_6
      try clear h_stickyPut_7
      mp_split_hyps
      simp only [stickyBE8.Pre, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
        Slice.toList_toVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
        Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, UInt64.toNat_and, UInt64.reduceToNat,
        Nat.reduceAdd, and_255_lt, and_self, ↓reduceIte] at *
      first
      | done
      | contradiction
      | omega
      | grind [Window.inside, Slice.bounded]
  case post =>
    unfold stickyBE8.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    have h3 := StickyAppend.ofPut h_stickyPut_3.1
    have h4 := StickyAppend.ofPut h_stickyPut_4.1
    have h5 := StickyAppend.ofPut h_stickyPut_5.1
    have h6 := StickyAppend.ofPut h_stickyPut_6.1
    have h7 := StickyAppend.ofPut h_stickyPut_7.1
    have h8 := StickyAppend.ofPut h_stickyPut_8.1
    clear h_stickyPut h_stickyPut_2 h_stickyPut_3 h_stickyPut_4 h_stickyPut_5 h_stickyPut_6
      h_stickyPut_7 h_stickyPut_8
    mp_split_hyps
    simp_all only []
    have h :=
      ((h1.trans h2).trans ((h3.trans h4).trans ((h5.trans h6).trans (h7.trans h8)))).rewriteBytes
        (b₂ := Parser.fmtBE 8 v.toNat)
        (by
          rw [Parser.fmtBE, encodeBE_eight]
          rfl)
    simpa only [Parser.length_fmtBE] using h.toPost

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
    try
      fail_if_success unfold stickyLE8.Post
      try clear h_stickyPut
      try clear h_stickyPut_2
      try clear h_stickyPut_3
      try clear h_stickyPut_4
      try clear h_stickyPut_5
      try clear h_stickyPut_6
      try clear h_stickyPut_7
      mp_split_hyps
      simp only [stickyLE8.Pre, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector,
        Slice.toList_toVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
        Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq, UInt64.toNat_and, UInt64.reduceToNat,
        Nat.reduceAdd, and_255_lt, and_self, ↓reduceIte] at *
      first
      | done
      | contradiction
      | omega
      | grind [Window.inside, Slice.bounded]
  case post =>
    unfold stickyLE8.Post
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.toList_ofVector, Slice.toList_toVector, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte] at *
    have h1 := StickyAppend.ofPut h_stickyPut.1
    have h2 := StickyAppend.ofPut h_stickyPut_2.1
    have h3 := StickyAppend.ofPut h_stickyPut_3.1
    have h4 := StickyAppend.ofPut h_stickyPut_4.1
    have h5 := StickyAppend.ofPut h_stickyPut_5.1
    have h6 := StickyAppend.ofPut h_stickyPut_6.1
    have h7 := StickyAppend.ofPut h_stickyPut_7.1
    have h8 := StickyAppend.ofPut h_stickyPut_8.1
    clear h_stickyPut h_stickyPut_2 h_stickyPut_3 h_stickyPut_4 h_stickyPut_5 h_stickyPut_6
      h_stickyPut_7 h_stickyPut_8
    mp_split_hyps
    simp_all only []
    have h :=
      ((h1.trans h2).trans ((h3.trans h4).trans ((h5.trans h6).trans (h7.trans h8)))).rewriteBytes
        (b₂ := Parser.fmtLE 8 v.toNat)
        (by
          rw [Parser.fmtLE, encodeLE, encodeBE_eight]
          rfl)
    simpa only [Parser.length_fmtLE] using h.toPost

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

private theorem stickyBytes_step {s₀ s₁ s₂ : StickyState UInt8} {src : List UInt8} {k : Nat}
    (hk : k < src.length) (hinv : StickyLoopInv s₀ s₁ (src.take k) src.length)
    (hput : StickyAppend s₁ s₂ [src[k]'hk]) :
    StickyLoopInv s₀ s₂ (src.take (k + 1)) src.length := by
  have hlen : (src.take k).length + [src[k]'hk].length ≤ src.length := by
    simp only [List.length_take, List.length_singleton]
    omega
  have hstep := hinv.step ⟨hput, hlen⟩
  have htake : src.take (k + 1) = src.take k ++ [src[k]'hk] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  rw [htake]
  exact hstep

private theorem stickyBytes_to_flat {s₀ s₁ : StickyState UInt8} {src : List UInt8} {k : Nat}
    (hk : k ≤ src.length) (hinv : StickyLoopInv s₀ s₁ (src.take k) src.length) :
    s₁.limit = s₀.limit ∧
      (s₁.ok = true →
        s₀.ok = true ∧ written s₁.data s₁.pos = written s₀.data s₀.pos ++ src.take k) ∧
      (s₀.ok = true → s₀.pos + src.length ≤ s₀.limit → s₁.ok = true ∧ s₁.pos = s₀.pos + k) := by
  refine ⟨hinv.limitEq, hinv.onOk, fun hok hroom => ?_⟩
  obtain ⟨hok', hp'⟩ := hinv.onNeed hok hroom
  simp only [List.length_take, Nat.min_eq_left hk] at hp'
  exact ⟨hok', hp'⟩

mp prove stickyBytes by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold stickyBytes.Post
      fail_if_success show _ ∧ (_ = true → _) ∧ _
      mp_step [stickyBytes.Pre, and_self, ↓reduceIte]
      first
      | ( mp_frame
          done)
      | grind [Window.inside, Slice.bounded]
  case
    loop_entry.b =>
    have h0 := StickyLoopInv.nil ⟨w_data.toList, w.lo, w.hi, w_ok⟩ src.toList.length
    simpa only [Window.start_lo, Window.start_hi, Slice.toList_toVector, List.length_nil,
      List.take_zero] using stickyBytes_to_flat (src := src.toList) (Nat.zero_le _) h0
  case loop_step.b =>
    have hsp := Range.split_usize hsplit
    obtain ⟨hhi, hok_inv, hroom_inv⟩ := hinv
    simp only [Writer.stickyPut.Post, Window.pos, Window.end, Slice.len, Slice.toList_ofVector,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, List.length_append,
      List.length_singleton] at *
    have hput := StickyAppend.ofPut h_stickyPut.1
    clear h_stickyPut
    mp_split_hyps
    simp_all only [Slice.toVector, Vector.getElem_mk, List.getElem_toArray]
    let w0 : Window 0 w_data.toList.length := ‹_›
    have hinvL :
      StickyLoopInv ⟨w_data.toList, w0.lo, w0.hi, w_ok⟩ ⟨w_data'.toList, w'.lo, w0.hi, w_ok'⟩
        (src.toList.take pref.length) src.toList.length :=
      ⟨hok_inv, fun hok hroom => by
        obtain ⟨hok', hp'⟩ := hroom_inv hok hroom
        exact ⟨hok', by rw [hp', List.length_take, Nat.min_eq_left (by omega)]⟩, rfl⟩
    exact stickyBytes_to_flat (by omega) (stickyBytes_step (by omega) hinvL hput)
  case loop_exit.b =>
    unfold stickyBytes.Post
    obtain ⟨hhi, hok_inv, hroom_inv⟩ := hinv
    simp only [Window.pos, Window.end, Slice.len, range_usize_length, List.take_length] at *
    have hfin :
      StickyLoopInv ⟨w_data.toList, w.lo, w.hi, w_ok⟩ ⟨w_data'.toList, w'.lo, w'.hi, w_ok'⟩
        src.toList src.toList.length :=
      ⟨hok_inv, hroom_inv, hhi⟩
    exact hfin.finish.toPost

-- Write a 4-byte big-endian length prefix followed by `src` to sticky writer `w`.
public mp def stickyLengthPrefixed (w : &mut StickyWriter (Labeled ℓ UInt8))
  (src : &[Labeled ℓ UInt8]) ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Parser.fmtLengthPrefixed src.toList) ∧
    (w.ok → w.pos + 4 + src.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + 4 + src.len) ∧ w'.end = w.end :
  Unit := do
  stickyBE4 (&mut w) src.len.toUInt64
  stickyBytes (&mut w) src

mp prove stickyLengthPrefixed by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      fail_if_success unfold stickyLengthPrefixed.Post
      try clear h_stickyBE4
      mp_step [stickyLengthPrefixed.Pre, stickyBE4.Pre, stickyBytes.Pre, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyLengthPrefixed.Post
    simp only [stickyBE4.Post, stickyBytes.Post, Parser.fmtLengthPrefixed, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_ofVector, Slice.toList_toVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte] at *
    have hlt : src.toList.length < 18446744073709551616 := by
      have := src.bounded
      simp only [sizeMax_eq] at this
      omega
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at *
    obtain ⟨hb_ok, hb_room, hb_lim⟩ := h_stickyBE4
    have h1 :=
      StickyAppend.ofFlat (bs := Parser.fmtBE 4 src.toList.length)
        ⟨hb_ok, by simpa only [Parser.length_fmtBE] using hb_room, hb_lim⟩
    have h2 := StickyAppend.ofFlat h_stickyBytes
    clear h_stickyBytes
    mp_split_hyps
    simp_all only []
    have h12 := h1.trans h2
    refine ⟨h12.onOk, fun hok hroom => ?_, h12.limitEq⟩
    have hr :=
      h12.onRoom hok
        (by
          rw [List.length_append, Parser.length_fmtBE, ← Nat.add_assoc]
          exact hroom)
    simpa only [List.length_append, Parser.length_fmtBE, Nat.add_assoc] using hr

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
    try
      fail_if_success unfold stickyReader.Post
      try clear h_stickyBytes
      mp_step [stickyReader.Pre, stickyBytes.Pre, ↓reduceIte]
      try simp_all only [Vector.length_toList]
      mp_frame
      all_goals
        try
          first
          | contradiction
          | mp_arith
  case post =>
    unfold stickyReader.Post
    simp only [stickyBytes.Post, mp_state, mp_slice, mp_scalar, Nat.add_sub_cancel_left,
      ↓reduceIte] at *
    have hsb := StickyAppend.ofFlat h_stickyBytes
    clear h_stickyBytes
    have := r.inside
    mp_split_hyps
    have hsub := slice_sub_eq_rest_simp r_data _ r ‹_›
    have hlen := Window.rest_length_of_slice r_data r
    simp_all only [window_rest_eq]
    exact
      ⟨hsb.onOk, by simpa only [hlen] using hsb.onRoom, hsb.limitEq,
        Window.rest_empty r_data _ (by omega)⟩

end

/-! ## Canonical reader bridges -/

/-- Any canonical parser reconstructs the input bytes from the parsed value and unread tail. -/
public theorem reader_canonical {α : Type} (c : Parser.CanonicalParser α) {bytes tail : List UInt8}
    {v : α} (h : c.parse bytes = some (v, tail)) : bytes = c.fmt v ++ tail :=
  c.canonical bytes v tail h

/-- Two inputs that parse to the same value with no unread tail under a canonical parser are
equal. -/
public theorem reader_canonical_unique {α : Type} (c : Parser.CanonicalParser α)
    {b₁ b₂ : List UInt8} {v : α} (h₁ : c.parse b₁ = some (v, [])) (h₂ : c.parse b₂ = some (v, [])) :
    b₁ = b₂ :=
  Parser.canonical_unique c h₁ h₂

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

/-- View a `WireCodec` as a `Parser.CanonicalParser`. -/
@[expose]
public def WireCodec.canonicalParser {T : Type} (c : WireCodec T) : Parser.CanonicalParser T :=
  ⟨c.parse, c.encode, c.canonical⟩

/-- Two inputs that parse to the same value with no unread tail under `c` are equal. -/
public theorem WireCodec.unique {T : Type} (c : WireCodec T) {b₁ b₂ : List UInt8} {v : T}
    (h₁ : c.parse b₁ = some (v, [])) (h₂ : c.parse b₂ = some (v, [])) : b₁ = b₂ :=
  Parser.canonical_unique c.canonicalParser h₁ h₂

/-- A `WireCodec` rejects trailing bytes whenever it succeeds with an empty tail. -/
public theorem WireCodec.no_trailing {T : Type} (c : WireCodec T) {b extra : List UInt8} {v : T}
    (h₁ : c.parse b = some (v, [])) (h₂ : c.parse (b ++ extra) = some (v, [])) : extra = [] :=
  Parser.canonical_no_trailing c.canonicalParser h₁ h₂

/-- Encoding any well-formed value parses back with an empty tail. -/
public theorem WireCodec.roundTrip_nil {T : Type} (c : WireCodec T) {v : T} (hv : c.WellFormed v) :
    c.parse (c.encode v) = some (v, []) := by simpa using c.roundTrip v [] hv

/-- `Parser.within frame c.parse = some v` uniquely determines `frame = c.encode v`. -/
public theorem WireCodec.within_eq {T : Type} (c : WireCodec T) {frame : List UInt8} {v : T}
    (h : Parser.within frame c.parse = some v) : frame = c.encode v :=
  Parser.canonical_within c.canonicalParser h

/-- Parsing an encoded well-formed value with `Parser.within` yields that value. -/
public theorem WireCodec.within_roundTrip {T : Type} (c : WireCodec T) {v : T}
    (hv : c.WellFormed v) : Parser.within (c.encode v) c.parse = some v :=
  (Parser.within_some (c.encode v) c.parse v).mpr (c.roundTrip_nil hv)

end Millipede.Lib.Codec

mp unit

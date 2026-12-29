module

public import Millipede.Meta.Refine

/-!
# Slices and readers in normal forms

A slice views a run of consecutive elements of an array, and the normal form reads it as a
`Slice α`, the list of the elements it views, which has at most `sizeMax` of them because every
slice is cut from an array of a size the program knows. The slice of a parameter is passed as
its elements, which is how Core passes it, so a function's normal form is about the list and
never about where the elements sit. An exclusive slice parameter becomes an `Arr α s.len` in
the body, so its final value keeps the length the caller lent, and the caller writes it back into
the array it was cut from with `Op.splice`.

A reader is a slice and a window into it that only narrows. The window is a `Window lo₀ hi₀`, two
sizes `lo ≤ hi` that stay between the bounds `lo₀` and `hi₀`, which are ghost data, so a window
of a reader over a slice `d` has the type `Window 0 d.len`. A function that takes a reader
gives its window back as a `Window r.lo r.hi`, so its type says that the window after the call
lies inside the window before it.

A typed term holds a slice as a `Span`, the positions of its elements in the array it is cut
from, and reads and writes the elements in that array with `Op.spanIdx` and `Op.spanSet`.

Each partial operation of `Op` here is tagged `@[spec]`, as those of `Millipede.Op` are, and has an
`_eq_some` lemma that the proof of `f.denote_eq` reads it with. `Window.mk?` is `Op.ghost`, as the
checked constructor of a structure with ghost data is, and `vcgen` reads it by a triple.
-/

namespace Millipede

/-- `sizeMax` as its numeral, which `grind` reads the bounds of slices and windows with. -/
@[grind =]
public theorem sizeMax_eq : sizeMax = 4294967295 :=
  rfl

/-- The elements a slice views, at most `sizeMax` of them. This is data, with the bound as a
proof. -/
public structure Slice (α : Type) where
  /-- the elements, in order -/
  toList : List α
  /-- a slice has no more elements than a size counts -/
  bounded : toList.length ≤ sizeMax

attribute [grind! .] Slice.bounded

namespace Slice

/-- The number of elements, `s.len` in a body. -/
public abbrev len {α : Type} (s : Slice α) : Nat :=
  s.toList.length

public instance {α : Type} : GetElem (Slice α) Nat α fun s i => i < s.len where
  getElem s i h := s.toList[i]

@[simp]
public theorem getElem_eq {α : Type} (s : Slice α) (i : Nat) (h : i < s.len) : s[i] = s.toList[i] :=
  rfl

/-- The elements of an exclusive slice parameter as the array the body writes. -/
@[expose]
public def toVector {α : Type} (s : Slice α) : Arr α s.len :=
  ⟨s.toList.toArray, by simp⟩

@[simp]
public theorem toList_toVector {α : Type} (s : Slice α) : s.toVector.toList = s.toList := by
  simp [toVector, Vector.toList]

end Slice

/-- The elements of an array of a slice's length as a slice, the final value of an exclusive slice
parameter seen by a caller. -/
@[expose]
public def Slice.ofVector {α : Type} {s : Slice α} (a : Arr α s.len) : Slice α :=
  ⟨a.toList, by simpa using s.bounded⟩

@[simp, grind =]
public theorem Slice.toList_ofVector {α : Type} {s : Slice α} (a : Arr α s.len) :
    (Slice.ofVector a).toList = a.toList :=
  rfl

@[simp, grind =]
public theorem Slice.len_ofVector {α : Type} {s : Slice α} (a : Arr α s.len) :
    (Slice.ofVector a).len = s.len := by simp [Slice.len]

/-- A run of `len` consecutive elements of an array, from element `start`: the value of a slice in
a typed term, which names its array by the cell that holds the array. This is data. -/
public structure Span where
  /-- the first element -/
  start : usize
  /-- the number of elements -/
  len : usize

/-- A slice stands for Core's slice type and passes its elements, as Core passes a slice. -/
public instance {α : Type} [Data α] : Data (Slice α) :=
  ⟨.slice false (Data.ty α), fun s => .agg (s.toList.map Data.toVal)⟩

@[simp]
public theorem Data.toVal_slice {α : Type} [Data α] (s : Slice α) :
    Data.toVal s = .agg (s.toList.map Data.toVal) :=
  (rfl)

/-- The window of a reader: the sizes `lo ≤ hi`, which stay between `lo₀` and `hi₀`. This is
data, the two sizes, with their bounds as a proof. -/
public structure Window (lo₀ hi₀ : Nat) where
  /-- the first element of the window -/
  lo : usize
  /-- the end of the window, one past its last element -/
  hi : usize
  /-- the window lies between its bounds, which are sizes -/
  inside : lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧ hi₀ ≤ sizeMax

attribute [grind! .] Window.inside

/-- A window is laid out as a structure of its two sizes. -/
public instance {lo₀ hi₀ : Nat} : Data (Window lo₀ hi₀) :=
  ⟨.struct (Core.TyList.ofList [Data.ty usize, Data.ty usize]) false, fun w =>
    .agg [Data.toVal w.lo, Data.toVal w.hi]⟩

@[simp]
public theorem Data.toVal_window {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) :
    Data.toVal w = .agg [.usize w.lo, .usize w.hi] :=
  (rfl)

/-- The window `lo...<hi` between `lo₀` and `hi₀`, defined when it lies between them. `vcgen`
reads it by `Window.mk?_spec` rather than by its definition. -/
@[expose]
public def Window.mk? {lo₀ hi₀ : Nat} (lo hi : usize) : Option (Window lo₀ hi₀) :=
  Op.ghost _ fun h => pure ⟨lo, hi, h⟩

set_option experimental.vcgen true in
open Std.WP in
/-- A window built from its bounds has those bounds. `vcgen` reads a window built by this triple,
so the window is a variable with these equations: unfolded, the window would be a structure that
holds the window it narrows twice, once for each bound, and a run of narrowings, such as a
writer's run of `put`, would double the terms of the proof with each. -/
@[spec]
public theorem Window.mk?_spec {lo₀ hi₀ : Nat} (lo hi : usize) :
    Std.WP.Triple (Window.mk? (lo₀ := lo₀) (hi₀ := hi₀) lo hi)
      (lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧ hi₀ ≤ sizeMax) (fun w => w.lo = lo ∧ w.hi = hi)
      Lean.Order.bot := by
  vcgen [Window.mk?]
  all_goals grind

/-- A reader over a slice of `α`: the slice it reads and its window into it. `mp def` recognises
this type in a parameter `(r : &mut Reader α)`, which stands for the slice and the window as two
parameters. -/
@[expose]
public def Reader (α : Type) : Type :=
  (data : Slice α) × Window 0 data.len

/-- A window as the bounds of the windows it narrows to, which a function that takes a reader
starts from. -/
@[expose]
public def Window.start {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : Window w.lo w.hi :=
  ⟨w.lo, w.hi, by grind⟩

/-- Pass the window `w` to `k` as a window between `lo₀` and `hi₀`, where it lies between them,
as a call passes a reader's window at the callee's bounds and gives it back at the caller's. -/
@[expose]
public def Window.recastK {lo hi lo₀ hi₀ : Nat} {A : Type} (w : Window lo hi)
    (k : Window lo₀ hi₀ → Option A) : Option A :=
  bind (Window.mk? w.lo w.hi) k

public theorem Window.recastK_eq_some {lo hi lo₀ hi₀ : Nat} {A : Type} {w : Window lo hi}
    {k : Window lo₀ hi₀ → Option A} {a : A} (h : w.recastK k = some a) :
    ∃ inside, k ⟨w.lo, w.hi, inside⟩ = some a := by
  obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h1⟩ := Op.ghost_eq_some.mp h1
  cases h1
  exact ⟨_, h⟩

@[simp, grind =]
public theorem Window.start_lo {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : w.start.lo = w.lo :=
  rfl

@[simp, grind =]
public theorem Window.start_hi {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : w.start.hi = w.hi :=
  rfl

@[ext, grind ext]
public theorem Window.ext {lo₀ hi₀ : Nat} {a b : Window lo₀ hi₀} (hlo : a.lo = b.lo)
    (hhi : a.hi = b.hi) : a = b := by
  cases a
  cases b
  cases hlo
  cases hhi
  rfl

/-- The elements of `d` that a window over it views. -/
public abbrev Window.rest {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀) : List α :=
  (d.toList.drop w.lo).take (w.hi - w.lo)

/-- A writer over an exclusive slice of `α`: the slice it writes and its window, whose `lo` is the
position of the next write and whose `hi` is its end. `mp def` recognises this type in a parameter
`(w : &mut Writer α)`, which stands for the exclusive slice `w_data` and the window `w` as two
parameters, so a writer is a reader whose slice is exclusive. -/
@[expose]
public def Writer (α : Type) : Type :=
  Reader α

/-- A writer with sticky failure: a writer and a flag `ok`, which a write past the end clears. A
parameter `(w : &mut StickyWriter α)` stands for the writer's two parameters and the flag `w_ok`.
-/
@[expose]
public def StickyWriter (α : Type) : Type :=
  Writer α × Bool

/-- The position of a writer, where it writes next, which is the low bound of its window. -/
public abbrev Window.pos {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize :=
  w.lo

/-- The end of a writer's window, past which it writes nothing. -/
public abbrev Window.end {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize :=
  w.hi

/-- The number of elements remaining in a reader's or writer's window. -/
public abbrev Window.len {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize :=
  w.hi - w.lo

/-- `Window.rest` over `w.start` is `Window.rest` over `w`. -/
public theorem Window.rest_start {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀) :
    Window.rest d w.start = Window.rest d w :=
  rfl

grind_pattern Window.rest_start => Window.rest d w.start

/-- Two slices with the same elements and two windows with the same bounds have the same
`Window.rest`. -/
-- readability-allow: binders (public congruence lemma consumed by external proofs)
public theorem Window.rest_congr {α : Type} {lo₀ hi₀ lo₁ hi₁ : Nat} {d d' : Slice α}
    {w : Window lo₀ hi₀} {w' : Window lo₁ hi₁} (hd : d'.toList = d.toList) (hlo : w'.lo = w.lo)
    (hhi : w'.hi = w.hi) : Window.rest d' w' = Window.rest d w := by
  simp only [Window.rest, hd, hlo, hhi]

/-- A window whose low and high bounds meet views no elements. -/
public theorem Window.rest_empty {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀)
    (h : w.lo = w.hi) : Window.rest d w = [] := by simp [Window.rest, h]

/-- A window spanning all of `d` views all elements of `d`. -/
public theorem Window.rest_whole {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀)
    (hlo : w.lo = 0) (hhi : w.hi = d.len) : Window.rest d w = d.toList := by
  simp [Window.rest, Slice.len, hlo, hhi]

/-- The number of elements in `Window.rest d w` when `w.hi ≤ d.len` is `w.hi - w.lo`. -/
public theorem Window.rest_length {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀)
    (h : w.hi ≤ d.len) : (Window.rest d w).length = w.hi - w.lo := by
  simp only [Window.rest, List.length_take, List.length_drop]
  exact Nat.min_eq_left (Nat.sub_le_sub_right h w.lo)

/-- The number of elements in `Window.rest d w` for a window bounded by `d.len` is `w.hi - w.lo`. -/
public theorem Window.rest_length_of_slice {α : Type} (d : Slice α) (w : Window 0 d.len) :
    (Window.rest d w).length = w.hi - w.lo :=
  Window.rest_length d w w.inside.2.2.1

grind_pattern Window.rest_length_of_slice => Window.rest d w

/-- The number of elements in `Window.rest d w` in general. -/
public theorem Window.rest_length_min {α : Type} {lo₀ hi₀ : Nat} (d : Slice α)
    (w : Window lo₀ hi₀) :
    (Window.rest d w).length = min (w.hi - w.lo) (d.toList.length - w.lo) := by
  simp [Window.rest, List.length_take, List.length_drop]

/-- Dropping `n` elements from a slice window shifts its start forward by `n`. -/
public theorem list_drop_take_drop {α : Type} (l : List α) (lo hi n : Nat) :
    ((l.drop lo).take (hi - lo)).drop n = (l.drop (lo + n)).take (hi - (lo + n)) := by
  simp only [List.drop_take, List.drop_drop, Nat.sub_sub]

/-- Taking `w.len - n` elements from a slice window drops `n` from its end. -/
public theorem list_take_take_sub {α : Type} (l : List α) (lo hi n : Nat) :
    ((l.drop lo).take (hi - lo)).take ((hi - lo) - n) = (l.drop lo).take ((hi - n) - lo) := by
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_right_comm]

/-- Splitting a slice window at `lo + n ≤ hi` joins its `n`-prefix and remaining suffix. -/
theorem list_take_append_drop_sub {α : Type} (l : List α) (lo hi n : Nat) (hn : lo + n ≤ hi) :
    (l.drop lo).take n ++ (l.drop (lo + n)).take (hi - (lo + n)) = (l.drop lo).take (hi - lo) := by
  rw [← list_drop_take_drop,
    show (l.drop lo).take n = ((l.drop lo).take (hi - lo)).take n by
      rw [List.take_take, Nat.min_eq_left (by omega)],
    List.take_append_drop]

/-- Advancing a reader's window by `n` drops `n` elements from `Window.rest`. -/
-- readability-allow: binders (public API consumed by external codec and SSH proofs)
public theorem Window.rest_advance {α : Type} {lo₀ hi₀ lo₁ hi₁ : Nat} (d : Slice α)
    (w : Window lo₀ hi₀) (w' : Window lo₁ hi₁) (n : Nat) (hlo : w'.lo = w.lo + n)
    (hhi : w'.hi = w.hi) : Window.rest d w' = (Window.rest d w).drop n := by
  simp only [Window.rest, hlo, hhi, list_drop_take_drop]

/-- Dropping `n` elements from the back of a reader's window takes the first `w.len - n`
elements of `Window.rest`. -/
-- readability-allow: binders (public API consumed by Millipede/Lib/Codec.lean)
public theorem Window.rest_dropBack {α : Type} {lo₀ hi₀ lo₁ hi₁ : Nat} (d : Slice α)
    (w : Window lo₀ hi₀) (w' : Window lo₁ hi₁) (n : Nat) (hlo : w'.lo = w.lo)
    (hhi : w'.hi = w.hi - n) : Window.rest d w' = (Window.rest d w).take (w.len - n) := by
  simp only [Window.rest, Window.len, hlo, hhi]
  exact (list_take_take_sub d.toList w.lo w.hi n).symm

/-- The `n` elements taken from `d` starting at `w.lo` equal `(Window.rest d w).take n` when
`n ≤ w.len`. -/
public theorem Window.rest_take_eq {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀)
    (n : Nat) (hn : n ≤ w.len) : (d.toList.drop w.lo).take n = (Window.rest d w).take n := by
  simp only [Window.rest, Window.len] at *
  rw [List.take_take, Nat.min_eq_left hn]

/-- Evidence that window `w'` advances window `w` forward by `step` elements within `w.len`.
This is proof-only evidence. -/
public structure Window.Advance {lo₀ hi₀ lo₁ hi₁ : Nat} (w : Window lo₀ hi₀) (w' : Window lo₁ hi₁)
    (step : Nat) : Prop where
  /-- the step does not exceed the remaining elements of `w` -/
  inBounds : step ≤ w.len
  /-- `w'` starts `step` elements after `w` -/
  loEq : w'.lo = w.lo + step
  /-- `w'` shares the same upper bound as `w` -/
  hiEq : w'.hi = w.hi

/-- Splitting a reader's window at `n` from the front joins the `n` taken elements and the
remaining window's `Window.rest` into `Window.rest d w`. -/
public theorem Window.rest_take_split {α : Type} {lo₀ hi₀ lo₁ hi₁ n : Nat} (d : Slice α)
    {w : Window lo₀ hi₀} {w' : Window lo₁ hi₁} (adv : Window.Advance w w' n) :
    (d.toList.drop w.lo).take n ++ Window.rest d w' = Window.rest d w := by
  have hinside := w.inside
  have hn : n ≤ w.len := adv.inBounds
  have hlo : w'.lo = w.lo + n := adv.loEq
  have hhi : w'.hi = w.hi := adv.hiEq
  simp only [Window.rest, Window.len, hlo, hhi] at *
  exact list_take_append_drop_sub d.toList w.lo w.hi n (by omega)

/-- The elements a writer over `d` has written when its position is `pos`, which are those of `d`
before `pos`. A contract names them `w.bytes` at element type or `w.written` as natural numbers. -/
@[expose]
public def written {α : Type} (d : List α) (pos : Nat) : List α :=
  d.take pos

/-- At position zero, a writer has written no elements. -/
public theorem written_zero {α : Type} (d : List α) : written d 0 = [] :=
  rfl

grind_pattern written_zero => written d 0

/-- Writing a slice `bs` at a writer's position appends `bs` to what it has written. -/
public theorem written_put_bytes {α : Type} (d bs rest : List α) (pos : Nat) (h : pos ≤ d.length) :
    written (d.take pos ++ bs ++ rest) (pos + bs.length) = written d pos ++ bs := by
  simp only [written, List.append_assoc]
  have hlen : (d.take pos).length = pos := List.length_take_of_le h
  rw [List.take_append, List.take_of_length_le (by omega), hlen,
    show pos + bs.length - pos = bs.length by omega, List.take_left' rfl]

grind_pattern written_put_bytes => written (d.take pos ++ bs ++ rest) (pos + bs.length)

/-- Writing a slice `bs` at the end of the written prefix appends `bs` without a trailing suffix. -/
public theorem written_append_bytes {α : Type} (d bs : List α) (pos : Nat) (h : pos ≤ d.length) :
    written (d.take pos ++ bs) (pos + bs.length) = written d pos ++ bs := by
  simpa using written_put_bytes d bs [] pos h

grind_pattern written_append_bytes => written (d.take pos ++ bs) (pos + bs.length)

/-- A write at a writer's position appends to what it has written, as a contract reads each
element by `f`. -/
@[grind =]
-- readability-allow: binders (public @[grind =] lemma consumed by Millipede/Lib/Crypto/Aead.lean)
public theorem written_put {α β : Type} {n : Nat} (d : Arr α n) (f : α → β) (pos : Nat) (b : α)
    (h : pos < n) :
    written ((d.set pos b h).toList.map f) (pos + 1) = written (d.toList.map f) pos ++ [f b] := by
  simp only [written, Vector.toList_set, List.map_set]
  have hlen : ((d.toList.map f).take pos).length ≤ pos := by
    simp
    omega
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), List.take_set,
    List.set_eq_of_length_le hlen]
  rfl

/-- A write at or after a writer's position leaves what it has written as it was. -/
@[grind =]
-- readability-allow: binders (public @[grind =] rewrite rule for writer prefix preservation)
public theorem written_put_after {α β : Type} {n : Nat} (d : Arr α n) (f : α → β) (pos i : Nat)
    (b : α) (h : i < n) (le : pos ≤ i) :
    written ((d.set i b h).toList.map f) pos = written (d.toList.map f) pos := by
  simp only [written, Vector.toList_set, List.map_set, List.take_set]
  have hlen : ((d.toList.map f).take pos).length ≤ i := by
    simp
    omega
  exact List.set_eq_of_length_le hlen

/-- A writer has written as many elements as its position, when the position is in its slice, so
a contract that states what a call writes states where the position ends. -/
public theorem length_written {α : Type} (d : List α) (pos : Nat) :
    (written d pos).length = min pos d.length := by simp [written]

grind_pattern length_written => written d pos

/-- A write at a writer's position appends to what it has written, as a contract reads elements
of a type other than a byte or a word. -/
@[grind =]
public theorem written_set {α : Type} {n : Nat} (d : Arr α n) (pos : Nat) (b : α) (h : pos < n) :
    written (d.set pos b h).toList (pos + 1) = written d.toList pos ++ [b] := by
  simpa using written_put d id pos b h

/-- A write at or after a writer's position leaves what it has written as it was, as a contract
reads elements of a type other than a byte or a word. -/
@[grind =]
-- readability-allow: binders (public @[grind =] rewrite rule for writer prefix preservation)
public theorem written_set_after {α : Type} {n : Nat} (d : Arr α n) (pos i : Nat) (b : α)
    (h : i < n) (le : pos ≤ i) : written (d.set i b h).toList pos = written d.toList pos := by
  simpa using written_put_after d id pos i b h le

/-- What a writer has written, each element read by `f`, is what it has written read by `f`, so a
caller that reads bytes or words as numbers reads the contract of a callee generic in the
element type, which reads elements as themselves. -/
@[grind =]
public theorem written_map {α β : Type} (f : α → β) (l : List α) (pos : Nat) :
    written (l.map f) pos = (written l pos).map f := by simp [written, List.map_take]

attribute [grind =] Slice.toList_toVector

/-- Core passes all of a slice as the first `l.length` of its encoded elements, which are all of
them. -/
@[simp]
public theorem take_length_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).take l.length = l.map f :=
  List.take_of_length_le (by simp)

/-- Core writes the final value of all of a slice back before the elements from `l.length`, of
which there are none. -/
@[simp]
public theorem drop_length_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).drop l.length = [] :=
  List.drop_of_length_le (by simp)

namespace Op

/-- The elements `lo...<hi` of a list of at most `sizeMax`, which are at most `sizeMax`. -/
public theorem slice_bounded {α : Type} {l : List α} {lo hi : usize} (h : l.length ≤ sizeMax) :
    ((l.drop lo).take (hi - lo)).length ≤ sizeMax := by
  simp
  grind

/-- `&s[lo...<hi]` of a slice, defined when `lo ≤ hi ≤ s.len`. -/
@[spec, expose]
public def slice {α : Type} (s : Slice α) (lo hi : usize) : Option (Slice α) :=
  if lo ≤ hi ∧ hi ≤ s.len then pure ⟨(s.toList.drop lo).take (hi - lo), slice_bounded s.bounded⟩
  else throw ()

/-- `&a[lo...<hi]` of an array, defined when `lo ≤ hi ≤ n` and `n` is a size. -/
@[spec, expose]
public def sliceArr {α : Type} {n : Nat} (a : Arr α n) (lo hi : usize) : Option (Slice α) :=
  if h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax then
    pure
      ⟨(a.toList.drop lo).take (hi - lo),
        slice_bounded
          (by
            simp; omega)⟩
  else throw ()

/-- The array `a` holds `lo` elements, then `m`, then the elements from `hi`, when `m = hi - lo`. -/
public theorem splice_size {α : Type} {n m : Nat} {a : Arr α n} {lo hi : usize} {new : Arr α m}
    (h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo) :
    (a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray.size = n := by
  simp
  grind

/-- The array `a` with the elements `lo...<hi` replaced by `new`, the final value of an exclusive
slice `&mut a[lo...<hi]` that a call gives back, defined when `new` has `hi - lo` elements. -/
@[spec, expose]
public def splice {α : Type} {n m : Nat} (a : Arr α n) (lo hi : usize) (new : Arr α m) :
    Option (Arr α n) :=
  if h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo then
    pure ⟨(a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray, splice_size h⟩
  else throw ()

/-- The span `lo...<hi` of an array of `n` elements, defined when `lo ≤ hi ≤ n`. -/
@[spec, expose]
public def span (lo hi n : usize) : Option Span :=
  if lo ≤ hi ∧ hi ≤ n then pure ⟨lo, hi - lo⟩ else throw ()

/-- The span `lo...<hi` of the elements of the span `sp`, defined when `lo ≤ hi ≤ sp.len`. -/
@[spec, expose]
public def subspan (sp : Span) (lo hi : usize) : Option Span :=
  if lo ≤ hi ∧ hi ≤ sp.len then pure ⟨sp.start + lo, hi - lo⟩ else throw ()

/-- Element `i` of the span `sp` of the array `a`, defined when `i < sp.len` and the element is
in `a`. -/
@[spec, expose]
public def spanIdx {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (i : usize) : Option α :=
  if i < sp.len then idx a (sp.start + i) else throw ()

/-- The array `a` with element `i` of its span `sp` replaced by `v`, defined when `i < sp.len` and
the element is in `a`. -/
@[spec, expose]
public def spanSet {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (i : usize) (v : α) :
    Option (Arr α n) :=
  if i < sp.len then set a (sp.start + i) v else throw ()

/-- The elements of the span `sp` of the array `a`, which a call passes for a slice. `vcgen` reads
it by `spanElems_spec` rather than by its definition. -/
@[expose]
public def spanElems {α : Type} {n : Nat} (a : Arr α n) (sp : Span) : Option (Slice α) :=
  sliceArr a sp.start (sp.start + sp.len)

/-- The array `a` with the elements of its span `sp` replaced by those of `new`, which a call gives
back for an exclusive slice, defined when `new` has as many. `vcgen` reads it by `spanWrite_spec`
rather than by its definition. -/
@[expose]
public def spanWrite {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (new : Slice α) :
    Option (Arr α n) :=
  splice a sp.start (sp.start + sp.len) new.toVector

set_option experimental.vcgen true in
open Std.WP in
/-- The array a call gives back for an exclusive slice is the array it lent with the slice's
elements replaced, and the slice's elements alone when the span is the whole array, as it is for a
writer lent whole. `vcgen` reads the write-back by this triple, so its result is a variable with
this equation: unfolded, the result would hold the array lent twice, and a run of calls that lend
one slice would double the terms of the proof with each call. -/
@[spec]
public theorem spanWrite_spec {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (new : Slice α) :
    Std.WP.Triple (spanWrite a sp new) (sp.start + sp.len ≤ n ∧ new.len = sp.len)
      (fun r =>
        if sp.start = 0 ∧ sp.len = n then r.toList = new.toList
        else r.toList = a.toList.take sp.start ++ new.toList ++ a.toList.drop (sp.start + sp.len))
      Lean.Order.bot := by
  vcgen [spanWrite, splice]
  all_goals grind [Slice.toList_toVector]

set_option experimental.vcgen true in
open Std.WP in
/-- The elements a call passes for a slice are those of its span, and all the array's when the span
is the whole array. The case of the whole array keeps `take` and `drop` out of the proofs of
functions that lend a writer whole to several calls, which `grind` would otherwise rewrite at
length. -/
@[spec]
public theorem spanElems_spec {α : Type} {n : Nat} (a : Arr α n) (sp : Span) :
    Std.WP.Triple (spanElems a sp) (sp.start + sp.len ≤ n ∧ n ≤ sizeMax)
      (fun s =>
        if sp.start = 0 ∧ sp.len = n then s.toList = a.toList
        else s.toList = (a.toList.drop sp.start).take sp.len)
      Lean.Order.bot := by
  vcgen [spanElems, sliceArr]
  all_goals
    have : sp.start + sp.len - sp.start = sp.len := Nat.add_sub_cancel_left _ _
    grind [List.take_of_length_le]

public theorem sliceArr_eq_some {α : Type} {n : Nat} {a : Arr α n} {c : Slice α} {lo hi : usize} :
    sliceArr a lo hi = some c ↔
      ∃ h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax,
        (⟨(a.toList.drop lo).take (hi - lo),
              slice_bounded
                (by
                  simp; omega)⟩ :
            Slice α) =
          c := by
  unfold sliceArr
  by_cases h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax <;> simp [h, throw, throwThe, MonadExceptOf.throw]

public theorem splice_eq_some {α : Type} {n m : Nat} {a c : Arr α n} {lo hi : usize}
    {new : Arr α m} :
    splice a lo hi new = some c ↔
      ∃ h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo,
        (⟨(a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray, splice_size h⟩ : Arr α n) =
          c := by
  unfold splice
  by_cases h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo <;> simp [h, throw, throwThe, MonadExceptOf.throw]

end Op

end Millipede

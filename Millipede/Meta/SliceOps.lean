module

public import Millipede.Meta.Refine

/-!
# Slices and cursors in normal forms

A slice views a run of consecutive elements of an array, and the normal form reads it as a
`Slice α`, the list of the elements it views, which has at most `sizeMax` of them because every
slice is cut from an array of a size the program knows. The slice of a parameter is passed as
its elements, which is how Core passes it, so a function's normal form is about the list and
never about where the elements sit. An exclusive slice parameter becomes an `Arr α s.len` in
the body, so its final value keeps the length the caller lent, and the caller writes it back into
the array it was cut from with `Op.splice`.

A cursor is a slice and a window into it that only narrows. The window is a `Window lo₀ hi₀`, two
sizes `lo ≤ hi` that stay between the bounds `lo₀` and `hi₀`, which are ghost data, so a window
of a cursor over a slice `d` has the type `Window 0 d.len`. A function that takes a cursor
gives its window back as a `Window c.lo c.hi`, so its type says that the window after the call
lies inside the window before it.

A typed term holds a slice as a `Span`, the positions of its elements in the array it is cut
from, and reads and writes the elements in that array with `Op.spanIdx` and `Op.spanSet`.

Each partial operation of `Op` here is tagged `@[spec]`, as those of `Millipede.Op` are, and has an
`_eq_some` lemma that the proof of `f.denote_eq` reads it with. `Window.mk?` is `Op.ghost`, as the
checked constructor of a structure with ghost data is, and `vcgen` reads it by a triple.
-/

@[expose] public section

namespace Millipede

/-- `sizeMax` as its numeral, which `grind` reads the bounds of slices and windows with. -/
@[grind =] theorem sizeMax_eq : sizeMax = 4294967295 := rfl

/-- The elements a slice views, at most `sizeMax` of them. This is data, with the bound as a
proof. -/
structure Slice (α : Type) where
  /-- the elements, in order -/
  toList : List α
  /-- a slice has no more elements than a size counts -/
  bounded : toList.length ≤ sizeMax

attribute [grind! .] Slice.bounded

namespace Slice

/-- The number of elements, `s.len` in a body. -/
abbrev len {α : Type} (s : Slice α) : Nat := s.toList.length

instance {α : Type} : GetElem (Slice α) Nat α fun s i => i < s.len where
  getElem s i h := s.toList[i]

@[simp] theorem getElem_eq {α : Type} (s : Slice α) (i : Nat) (h : i < s.len) :
    s[i] = s.toList[i] := rfl

/-- The elements of an exclusive slice parameter as the array the body writes. -/
def toVector {α : Type} (s : Slice α) : Arr α s.len := ⟨s.toList.toArray, by simp⟩

@[simp] theorem toList_toVector {α : Type} (s : Slice α) : s.toVector.toList = s.toList := by
  simp [toVector, Vector.toList]

end Slice

/-- The elements of an array of a slice's length as a slice, the final value of an exclusive slice
parameter seen by a caller. -/
def Slice.ofVector {α : Type} {s : Slice α} (a : Arr α s.len) : Slice α :=
  ⟨a.toList, by simpa using s.bounded⟩

@[simp, grind =] theorem Slice.toList_ofVector {α : Type} {s : Slice α} (a : Arr α s.len) :
    (Slice.ofVector a).toList = a.toList := rfl

@[simp, grind =] theorem Slice.len_ofVector {α : Type} {s : Slice α} (a : Arr α s.len) :
    (Slice.ofVector a).len = s.len := by simp [Slice.len]

/-- A run of `len` consecutive elements of an array, from element `start`: the value of a slice in
a typed term, which names its array by the cell that holds the array. This is data. -/
structure Span where
  /-- the first element -/
  start : usize
  /-- the number of elements -/
  len : usize

/-- A slice stands for Core's slice type and passes its elements, as Core passes a slice. -/
instance {α : Type} [Data α] : Data (Slice α) :=
  ⟨.slice false (Data.ty α), fun s => .agg (s.toList.map Data.toVal)⟩

@[simp] theorem Data.toVal_slice {α : Type} [Data α] (s : Slice α) :
    Data.toVal s = .agg (s.toList.map Data.toVal) := (rfl)

/-- The window of a cursor: the sizes `lo ≤ hi`, which stay between `lo₀` and `hi₀`. This is
data, the two sizes, with their bounds as a proof. -/
structure Window (lo₀ hi₀ : Nat) where
  /-- the first element of the window -/
  lo : usize
  /-- the end of the window, one past its last element -/
  hi : usize
  /-- the window lies between its bounds, which are sizes -/
  inside : lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧ hi₀ ≤ sizeMax

attribute [grind! .] Window.inside

/-- A window is laid out as a structure of its two sizes. -/
instance {lo₀ hi₀ : Nat} : Data (Window lo₀ hi₀) :=
  ⟨.struct (Core.TyList.ofList [Data.ty usize, Data.ty usize]) false,
    fun w => .agg [Data.toVal w.lo, Data.toVal w.hi]⟩

@[simp] theorem Data.toVal_window {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) :
    Data.toVal w = .agg [.usize w.lo, .usize w.hi] := (rfl)

/-- The window `lo...<hi` between `lo₀` and `hi₀`, defined when it lies between them. `vcgen`
reads it by `Window.mk?_spec` rather than by its definition. -/
def Window.mk? {lo₀ hi₀ : Nat} (lo hi : usize) : Option (Window lo₀ hi₀) :=
  Op.ghost _ fun h => pure ⟨lo, hi, h⟩

set_option experimental.vcgen true in
open Std.WP in
/-- A window built from its bounds has those bounds. `vcgen` reads a window built by this triple,
so the window is a variable with these equations: unfolded, the window would be a structure that
holds the window it narrows twice, once for each bound, and a run of narrowings, such as a
writer's run of `put`, would double the terms of the proof with each. -/
@[spec] theorem Window.mk?_spec {lo₀ hi₀ : Nat} (lo hi : usize) :
    Std.WP.Triple (Window.mk? (lo₀ := lo₀) (hi₀ := hi₀) lo hi)
      (lo₀ ≤ lo ∧ lo ≤ hi ∧ hi ≤ hi₀ ∧ hi₀ ≤ sizeMax) (fun w => w.lo = lo ∧ w.hi = hi)
      Lean.Order.bot := by
  vcgen [Window.mk?]
  all_goals grind

/-- A cursor over a slice of `α`: the slice it reads and its window into it. `mp def` recognises
this type in a parameter `(c : &mut Cursor α)`, which stands for the slice and the window as two
parameters. -/
def Cursor (α : Type) : Type := (data : Slice α) × Window 0 data.len

/-- A window as the bounds of the windows it narrows to, which a function that takes a cursor
starts from. -/
def Window.start {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : Window w.lo w.hi :=
  ⟨w.lo, w.hi, by grind⟩

/-- Pass the window `w` to `k` as a window between `lo₀` and `hi₀`, where it lies between them,
as a call passes a cursor's window at the callee's bounds and gives it back at the caller's. -/
def Window.recastK {lo hi lo₀ hi₀ : Nat} {A : Type} (w : Window lo hi)
    (k : Window lo₀ hi₀ → Option A) : Option A :=
  bind (Window.mk? w.lo w.hi) k

theorem Window.recastK_eq_some {lo hi lo₀ hi₀ : Nat} {A : Type} {w : Window lo hi}
    {k : Window lo₀ hi₀ → Option A} {a : A} (h : w.recastK k = some a) :
    ∃ inside, k ⟨w.lo, w.hi, inside⟩ = some a := by
  obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h1⟩ := Op.ghost_eq_some.mp h1
  cases h1
  exact ⟨_, h⟩

@[simp, grind =] theorem Window.start_lo {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : w.start.lo = w.lo := rfl
@[simp, grind =] theorem Window.start_hi {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : w.start.hi = w.hi := rfl

@[ext, grind ext] theorem Window.ext {lo₀ hi₀ : Nat} {a b : Window lo₀ hi₀}
    (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b := by
  cases a; cases b; cases hlo; cases hhi; rfl

/-- The elements of `d` that a window over it views. -/
abbrev Window.rest {α : Type} {lo₀ hi₀ : Nat} (d : Slice α) (w : Window lo₀ hi₀) : List α :=
  (d.toList.drop w.lo).take (w.hi - w.lo)

/-- A writer over an exclusive slice of `α`: the slice it writes and its window, whose `lo` is the
position of the next write and whose `hi` is its end. `mp def` recognises this type in a parameter
`(w : &mut Writer α)`, which stands for the exclusive slice `w_data` and the window `w` as two
parameters, so a writer is a cursor whose slice is exclusive. -/
def Writer (α : Type) : Type := Cursor α

/-- A writer with sticky failure: a writer and a flag `ok`, which a write past the end clears. A
parameter `(w : &mut Sticky α)` stands for the writer's two parameters and the flag `w_ok`. -/
def Sticky (α : Type) : Type := Writer α × Bool

/-- The position of a writer, where it writes next, which is the low bound of its window. -/
abbrev Window.pos {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize := w.lo

/-- The end of a writer's window, past which it writes nothing. -/
abbrev Window.end {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize := w.hi

/-- The number of elements remaining in a cursor's or writer's window. -/
abbrev Window.len {lo₀ hi₀ : Nat} (w : Window lo₀ hi₀) : usize := w.hi - w.lo

/-- The elements a writer over `d` has written when its position is `pos`, which are those of `d`
before `pos`. A contract names them `w.written`, each byte or word read as its natural number. -/
def written {α : Type} (d : List α) (pos : Nat) : List α := d.take pos

/-- A write at a writer's position appends to what it has written, as a contract reads each
element by `f`. -/
@[grind =] theorem written_put {α β : Type} {n : Nat} (d : Arr α n) (f : α → β) (pos : Nat) (b : α)
    (h : pos < n) : written ((d.set pos b h).toList.map f) (pos + 1) = written (d.toList.map f) pos ++ [f b] := by
  simp only [written, Vector.toList_set, List.map_set]
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), List.take_set,
    List.set_eq_of_length_le (by simp; omega)]
  rfl

/-- A write at or after a writer's position leaves what it has written as it was. -/
@[grind =] theorem written_put_after {α β : Type} {n : Nat} (d : Arr α n) (f : α → β) (pos i : Nat)
    (b : α) (h : i < n) (le : pos ≤ i) :
    written ((d.set i b h).toList.map f) pos = written (d.toList.map f) pos := by
  simp only [written, Vector.toList_set, List.map_set, List.take_set]
  exact List.set_eq_of_length_le (by simp; omega)

/-- A writer has written as many elements as its position, when the position is in its slice, so
a contract that states what a call writes states where the position ends. -/
theorem length_written {α : Type} (d : List α) (pos : Nat) :
    (written d pos).length = min pos d.length := by
  simp [written]

grind_pattern length_written => written d pos

/-- A write at a writer's position appends to what it has written, as a contract reads elements
of a type other than a byte or a word. -/
@[grind =] theorem written_set {α : Type} {n : Nat} (d : Arr α n) (pos : Nat) (b : α)
    (h : pos < n) : written (d.set pos b h).toList (pos + 1) = written d.toList pos ++ [b] := by
  simpa using written_put d id pos b h

/-- A write at or after a writer's position leaves what it has written as it was, as a contract
reads elements of a type other than a byte or a word. -/
@[grind =] theorem written_set_after {α : Type} {n : Nat} (d : Arr α n) (pos i : Nat) (b : α)
    (h : i < n) (le : pos ≤ i) : written (d.set i b h).toList pos = written d.toList pos := by
  simpa using written_put_after d id pos i b h le

/-- What a writer has written, each element read by `f`, is what it has written read by `f`, so a
caller that reads bytes or words as numbers reads the contract of a callee generic in the
element type, which reads elements as themselves. -/
@[grind =] theorem written_map {α β : Type} (f : α → β) (l : List α) (pos : Nat) :
    written (l.map f) pos = (written l pos).map f := by
  simp [written, List.map_take]

attribute [grind =] Slice.toList_toVector

/-- Core passes all of a slice as the first `l.length` of its encoded elements, which are all of
them. -/
@[simp] theorem take_length_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).take l.length = l.map f := List.take_of_length_le (by simp)

/-- Core writes the final value of all of a slice back before the elements from `l.length`, of
which there are none. -/
@[simp] theorem drop_length_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).drop l.length = [] := List.drop_of_length_le (by simp)

namespace Op

/-- The elements `lo...<hi` of a list of at most `sizeMax`, which are at most `sizeMax`. -/
theorem slice_bounded {α : Type} {l : List α} {lo hi : usize} (h : l.length ≤ sizeMax) :
    ((l.drop lo).take (hi - lo)).length ≤ sizeMax := by
  simp; grind

/-- `&s[lo...<hi]` of a slice, defined when `lo ≤ hi ≤ s.len`. -/
@[spec] def slice {α : Type} (s : Slice α) (lo hi : usize) : Option (Slice α) :=
  if lo ≤ hi ∧ hi ≤ s.len then pure ⟨(s.toList.drop lo).take (hi - lo), slice_bounded s.bounded⟩
  else throw ()

/-- `&a[lo...<hi]` of an array, defined when `lo ≤ hi ≤ n` and `n` is a size. -/
@[spec] def sliceArr {α : Type} {n : Nat} (a : Arr α n) (lo hi : usize) : Option (Slice α) :=
  if h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax then
    pure ⟨(a.toList.drop lo).take (hi - lo), slice_bounded (by simp; omega)⟩
  else throw ()

/-- The array `a` holds `lo` elements, then `m`, then the elements from `hi`, when `m = hi - lo`. -/
theorem splice_size {α : Type} {n m : Nat} {a : Arr α n} {lo hi : usize} {new : Arr α m}
    (h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo) :
    (a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray.size = n := by
  simp; grind

/-- The array `a` with the elements `lo...<hi` replaced by `new`, the final value of an exclusive
slice `&mut a[lo...<hi]` that a call gives back, defined when `new` has `hi - lo` elements. -/
@[spec] def splice {α : Type} {n m : Nat} (a : Arr α n) (lo hi : usize) (new : Arr α m) :
    Option (Arr α n) :=
  if h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo then
    pure ⟨(a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray, splice_size h⟩
  else throw ()

/-- The span `lo...<hi` of an array of `n` elements, defined when `lo ≤ hi ≤ n`. -/
@[spec] def span (lo hi n : usize) : Option Span :=
  if lo ≤ hi ∧ hi ≤ n then pure ⟨lo, hi - lo⟩ else throw ()

/-- The span `lo...<hi` of the elements of the span `sp`, defined when `lo ≤ hi ≤ sp.len`. -/
@[spec] def subspan (sp : Span) (lo hi : usize) : Option Span :=
  if lo ≤ hi ∧ hi ≤ sp.len then pure ⟨sp.start + lo, hi - lo⟩ else throw ()

/-- Element `i` of the span `sp` of the array `a`, defined when `i < sp.len` and the element is
in `a`. -/
@[spec] def spanIdx {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (i : usize) : Option α :=
  if i < sp.len then idx a (sp.start + i) else throw ()

/-- The array `a` with element `i` of its span `sp` replaced by `v`, defined when `i < sp.len` and
the element is in `a`. -/
@[spec] def spanSet {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (i : usize) (v : α) :
    Option (Arr α n) :=
  if i < sp.len then set a (sp.start + i) v else throw ()

/-- The elements of the span `sp` of the array `a`, which a call passes for a slice. `vcgen` reads
it by `spanElems_spec` rather than by its definition. -/
def spanElems {α : Type} {n : Nat} (a : Arr α n) (sp : Span) : Option (Slice α) :=
  sliceArr a sp.start (sp.start + sp.len)

/-- The array `a` with the elements of its span `sp` replaced by those of `new`, which a call gives
back for an exclusive slice, defined when `new` has as many. `vcgen` reads it by `spanWrite_spec`
rather than by its definition. -/
def spanWrite {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (new : Slice α) :
    Option (Arr α n) :=
  splice a sp.start (sp.start + sp.len) new.toVector

set_option experimental.vcgen true in
open Std.WP in
/-- The array a call gives back for an exclusive slice is the array it lent with the slice's
elements replaced, and the slice's elements alone when the span is the whole array, as it is for a
writer lent whole. `vcgen` reads the write-back by this triple, so its result is a variable with
this equation: unfolded, the result would hold the array lent twice, and a run of calls that lend
one slice would double the terms of the proof with each call. -/
@[spec] theorem spanWrite_spec {α : Type} {n : Nat} (a : Arr α n) (sp : Span) (new : Slice α) :
    Std.WP.Triple (spanWrite a sp new) (sp.start + sp.len ≤ n ∧ new.len = sp.len)
      (fun r => if sp.start = 0 ∧ sp.len = n then r.toList = new.toList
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
@[spec] theorem spanElems_spec {α : Type} {n : Nat} (a : Arr α n) (sp : Span) :
    Std.WP.Triple (spanElems a sp) (sp.start + sp.len ≤ n ∧ n ≤ sizeMax)
      (fun s => if sp.start = 0 ∧ sp.len = n then s.toList = a.toList
        else s.toList = (a.toList.drop sp.start).take sp.len)
      Lean.Order.bot := by
  vcgen [spanElems, sliceArr]
  all_goals
    have : sp.start + sp.len - sp.start = sp.len := Nat.add_sub_cancel_left _ _
    grind [List.take_of_length_le]

theorem sliceArr_eq_some {α : Type} {n : Nat} {a : Arr α n} {c : Slice α} {lo hi : usize} :
    sliceArr a lo hi = some c ↔ ∃ h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax,
      (⟨(a.toList.drop lo).take (hi - lo), slice_bounded (by simp; omega)⟩ : Slice α) = c := by
  unfold sliceArr
  by_cases h : lo ≤ hi ∧ hi ≤ n ∧ n ≤ sizeMax <;> simp [h, throw, throwThe, MonadExceptOf.throw]

theorem splice_eq_some {α : Type} {n m : Nat} {a c : Arr α n} {lo hi : usize} {new : Arr α m} :
    splice a lo hi new = some c ↔ ∃ h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo,
      (⟨(a.toList.take lo ++ new.toList ++ a.toList.drop hi).toArray, splice_size h⟩ :
        Arr α n) = c := by
  unfold splice
  by_cases h : lo ≤ hi ∧ hi ≤ n ∧ m = hi - lo <;> simp [h, throw, throwThe, MonadExceptOf.throw]

end Op

end Millipede

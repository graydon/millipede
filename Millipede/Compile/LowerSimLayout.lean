module

public import Millipede.Compile.LowerSimInv
import Millipede.Core.LayoutProofs

/-!
# Where the parts of a value lie

A path into a cell selects a field or an element at each step, and `selAddr` finds where the
selected part's bytes lie. Each step selects a part, `partAt`, that lies inside the value, and
two different parts of one value share no byte, so two paths that part ways select places that
share no byte, `selAddr_apart`. The fields of a structure lie one after another, by
`fieldOffsets_le` and `fieldOffsets_apart`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The fields of a structure -/

/-- The offset after a structure's fields is at least the offset they start from. -/
public theorem fieldsEnd_ge (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ o, o ≤ Layout.fieldsEnd ss o := fun o =>
  match ss with
  | [] => by simp [Layout.fieldsEnd]
  | t :: ss =>
    Nat.le_trans (Layout.roundUp_ge o t.align (pos t (by simp)))
      (Nat.le_trans (Nat.le_add_right _ _) (fieldsEnd_ge ss (fun s h => pos s (by simp [h])) _))

/-- A field starts at or after the offset the fields start from. -/
private theorem fieldOffsets_ge (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k off : Nat), (Layout.fieldOffsets ss o)[k]? = some off → o ≤ off := fun o k off h =>
  match ss, k with
  | [], _ => by simp [Layout.fieldOffsets] at h
  | t :: _, 0 => by
    simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at h
    rw [← h]
    exact Layout.roundUp_ge o t.align (pos t (by simp))
  | t :: ss, k + 1 =>
    Nat.le_trans
      (Nat.le_trans (Layout.roundUp_ge o t.align (pos t (by simp))) (Nat.le_add_right _ _))
      (fieldOffsets_ge ss (fun s h => pos s (by simp [h])) _ k off h)

/-- A field ends before the fields' end. -/
private theorem fieldOffsets_le (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k off : Nat) (s : Shape),
      (Layout.fieldOffsets ss o)[k]? = some off →
        ss[k]? = some s → off + s.size ≤ Layout.fieldsEnd ss o :=
  fun o k off s hoff hs =>
  match ss, k with
  | [], _ => by simp [Layout.fieldOffsets] at hoff
  | _ :: ss, 0 => by
    simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at hoff hs
    subst hoff hs
    exact fieldsEnd_ge ss (fun s h => pos s (by simp [h])) _
  | _ :: ss, k + 1 => fieldOffsets_le ss (fun s h => pos s (by simp [h])) _ k off s hoff hs

/-- An earlier field ends before a later one starts. -/
private theorem fieldOffsets_apart (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k₁ k₂ off₁ off₂ : Nat) (s₁ : Shape),
      k₁ < k₂ →
        (Layout.fieldOffsets ss o)[k₁]? = some off₁ →
        ss[k₁]? = some s₁ → (Layout.fieldOffsets ss o)[k₂]? = some off₂ → off₁ + s₁.size ≤ off₂ :=
  fun o k₁ k₂ off₁ off₂ s₁ lt h₁ hs h₂ =>
  match ss, k₁, k₂ with
  | [], _, _ => by simp [Layout.fieldOffsets] at h₁
  | _ :: ss, 0, k₂ + 1 => by
    simp only [Layout.fieldOffsets, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at h₁ hs h₂
    subst h₁ hs
    exact fieldOffsets_ge ss (fun s h => pos s (by simp [h])) _ k₂ off₂ h₂
  | _ :: ss, k₁ + 1, k₂ + 1 =>
    fieldOffsets_apart ss (fun s h => pos s (by simp [h])) _ k₁ k₂ off₁ off₂ s₁ (by omega) h₁ hs h₂
  | _ :: _, _, 0 => by omega

/-- The field of a structure type at a number has its shape among the fields' shapes. -/
private theorem TyList.shapes_get (width : Width) :
    ∀ (fields : TyList) (k : Nat) (fty : Ty),
      fields.get? k = some fty → (fields.shapes width)[k]? = some (fty.shape width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons t _, 0, _, h => by
    simp only [TyList.get?, Option.some.injEq] at h
    subst h
    rfl
  | .cons _ ts, k + 1, fty, h => by
    simpa [TyList.shapes] using TyList.shapes_get width ts k fty (by simpa [TyList.get?] using h)

/-- Every field's alignment is at least 1. -/
public theorem TyList.shapes_pos (width : Width) :
    ∀ (fields : TyList), ∀ s ∈ fields.shapes width, 0 < s.align
  | .nil => by simp [TyList.shapes]
  | .cons t ts => by
    simp only [TyList.shapes, List.mem_cons, forall_eq_or_imp]
    exact ⟨Ty.align_pos width t, TyList.shapes_pos width ts⟩

/-- A word has four or eight bytes and a scalar from one to eight. -/
public theorem Scalar.bytes_le (width : Width) (s : Scalar) :
    (width.bytes = 4 ∨ width.bytes = 8) ∧ 0 < s.bytes width ∧ s.bytes width ≤ 8 := by
  rcases width.valid with h | h <;> cases s <;> simp [Scalar.bytes, Width.bytes, h]

/-! ## The parts of a value -/

/-- The offset and the type of the part of a value of type `ty` that a field or element number
selects. -/
@[expose]
public def partAt (width : Width) : Ty → Nat → Option (Nat × Ty)
  | .struct fields _, k =>
    match fields.get? k, (fields.fieldOffsets width)[k]? with
    | some fty, some off => some (off, fty)
    | _, _ => none
  | .arr elem len, i => if i < len then some (i * elem.size width, elem) else none
  | _, _ => none

/-- A selection's first number picks a part, from which the rest goes on. -/
public theorem selAddr_cons (width : Width) (ty : Ty) (addr k : Nat) (rest : List Nat) :
    selAddr width ty addr (k :: rest) =
      (partAt width ty k).bind fun p => selAddr width p.2 (addr + p.1) rest := by
  cases ty with
  | arr _ _ =>
    simp only [selAddr, partAt]
    split <;> rfl
  | struct fields _ =>
    simp only [selAddr, partAt]
    cases fields.get? k <;> cases (fields.fieldOffsets width)[k]? <;> rfl
  | _ => rfl

/-- A selection of selections is the second applied to the part the first selects. -/
public theorem selAddr_append (width : Width) :
    ∀ (s r : List Nat) (ty : Ty) (addr : Nat),
      selAddr width ty addr (s ++ r) =
        (selAddr width ty addr s).bind fun p => selAddr width p.2 p.1 r
  | [], r, ty, addr => by simp [selAddr]
  | k :: s, r, ty, addr => by
    simp only [List.cons_append, selAddr_cons, selAddr_append width s r, Option.bind_assoc]

/-- A part lies inside the value. -/
private theorem partAt_within {width : Width} {ty : Ty} {k off : Nat} {t : Ty}
    (h : partAt width ty k = some (off, t)) : off + t.size width ≤ ty.size width := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h <;> split at h <;> cases h
  · simp only [Ty.size, Ty.shape]
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rename_i fields _ _ _ hoff hk
    have le :=
      fieldOffsets_le _ (TyList.shapes_pos width fields) 0 k off _ hoff
        (TyList.shapes_get width fields k t hk)
    have hround :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape]
    omega

/-- Two different parts of a value share no byte. -/
private theorem partAt_apart {width : Width} {ty t₁ t₂ : Ty} {k₁ k₂ off₁ off₂ : Nat} (ne : k₁ ≠ k₂)
    (h₁ : partAt width ty k₁ = some (off₁, t₁)) (h₂ : partAt width ty k₂ = some (off₂, t₂)) :
    off₁ + t₁.size width ≤ off₂ ∨ off₂ + t₂.size width ≤ off₁ := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h₁ h₂ <;> split at h₁ <;> split at h₂ <;>
    cases h₁ <;>
    cases h₂
  · rcases Nat.lt_or_gt_of_ne ne with lt | lt <;>
      have := Nat.mul_le_mul_right (Ty.size width t₁) lt <;>
      rw [Nat.succ_mul] at this <;>
      omega
  · rename_i fields _name _a _b _c _d o₁ g₁ o₂ g₂
    have pos := TyList.shapes_pos width fields
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact
        .inl
          (fieldOffsets_apart (fields.shapes width) pos 0 k₁ k₂ off₁ off₂ (t₁.shape width) lt o₁
            (TyList.shapes_get width fields k₁ t₁ g₁) o₂)
    · exact
        .inr
          (fieldOffsets_apart (fields.shapes width) pos 0 k₂ k₁ off₂ off₁ (t₂.shape width) lt o₂
            (TyList.shapes_get width fields k₂ t₂ g₂) o₁)

/-- The place a selection finds lies inside the value. -/
public theorem selAddr_within (width : Width) :
    ∀ (sel : List Nat) (ty : Ty) (addr a : Nat) (t : Ty),
      selAddr width ty addr sel = some (a, t) → addr ≤ a ∧ a + t.size width ≤ addr + ty.size width
  | [], ty, addr, a, t, h => by
    simp [selAddr] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  | k :: rest, ty, addr, a, t, h => by
    rw [selAddr_cons] at h
    obtain ⟨part, hp, hr⟩ := Option.bind_eq_some_iff.1 h
    have hpart := partAt_within (off := part.1) (t := part.2) hp
    have hrest := selAddr_within width rest part.2 (addr + part.1) a t hr
    omega

/-! ## The bytes a reference or a slice passes -/

/-- The first byte and the number of bytes that a reference, `none`, or a slice of `len` elements
from `start` passes of a place of type `ty` at `addr`, or `none` when the run is not inside an
array. -/
@[expose]
public def runIn (width : Width) (ty : Ty) (addr : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => some (addr, ty.size width)
  | some (start, len) =>
    match ty with
    | .arr elem count =>
      if start + len ≤ count then some (addr + start * elem.size width, len * elem.size width)
      else none
    | _ => none

/-- What a run passes lies inside its place. -/
public theorem runIn_within {width : Width} {ty : Ty} {addr lo len : Nat} {run : Option (Nat × Nat)}
    (h : runIn width ty addr run = some (lo, len)) :
    addr ≤ lo ∧ lo + len ≤ addr + ty.size width := by
  unfold runIn at h
  repeat' split at h
  all_goals cases h
  · omega
  · have hmul := Nat.mul_le_mul_right (Ty.size width ‹_›) ‹_ + _ ≤ _›
    simp only [Ty.size, Ty.shape] at *
    rw [Nat.add_mul] at hmul
    omega

/-- The array type and byte bounds of a slice run `runIn width ty addr (some (start, len))`. This
is proof-only evidence. -/
private structure RunSlice (width : Width) (ty : Ty) (addr start len lo byteLen : Nat) (elem : Ty)
    (count : Nat) : Prop where
  /-- the place has an array type -/
  tyEq : ty = .arr elem count
  /-- the slice lies within the array -/
  within : start + len ≤ count
  /-- the slice starts at `start` elements past `addr` -/
  loEq : lo = addr + start * elem.size width
  /-- the slice spans `len` elements -/
  lenEq : byteLen = len * elem.size width

/-- What a slice passes is a run of elements of an array. -/
private theorem runIn_some {width : Width} {ty : Ty} {addr start len lo byteLen : Nat}
    (h : runIn width ty addr (some (start, len)) = some (lo, byteLen)) :
    ∃ elem count, RunSlice width ty addr start len lo byteLen elem count := by
  simp only [runIn] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, _, ⟨rfl, ‹_›, rfl, rfl⟩⟩

/-- Where two lists diverge after a shared prefix. This is data. -/
private structure ListParting (α : Type) where
  /-- the common prefix before divergence -/
  shared : List α
  /-- the first differing element of the left list -/
  leftHead : α
  /-- the remainder of the left list -/
  leftTail : List α
  /-- the first differing element of the right list -/
  rightHead : α
  /-- the remainder of the right list -/
  rightTail : List α

/-- Witness that `split` splits `left` and `right` at their first differing element. This is
proof-only evidence. -/
private structure ListParting.Matches {α : Type} (left right : List α) (split : ListParting α) :
    Prop where
  /-- the heads after the common prefix differ -/
  distinct : split.leftHead ≠ split.rightHead
  /-- `left` is the shared prefix followed by its head and tail -/
  leftEq : left = split.shared ++ split.leftHead :: split.leftTail
  /-- `right` is the shared prefix followed by its head and tail -/
  rightEq : right = split.shared ++ split.rightHead :: split.rightTail

/-- Two lists neither of which is a prefix of the other part ways after a common prefix. -/
private theorem parting {α : Type} :
    ∀ (left right : List α),
      ¬left <+: right → ¬right <+: left → ∃ split : ListParting α, split.Matches left right
  | [], _, h, _ | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | x :: xs, y :: ys, h₁, h₂ => by
    classical
    by_cases xy : x = y
    · subst xy
      obtain ⟨split, hSplit⟩ := parting xs ys (by simpa using h₁) (by simpa using h₂)
      refine ⟨{ split with shared := x :: split.shared }, ?_⟩
      exact ⟨hSplit.distinct, by simp [hSplit.leftEq], by simp [hSplit.rightEq]⟩
    · exact ⟨⟨[], x, xs, y, ys⟩, ⟨xy, rfl, rfl⟩⟩

/-- Where a span is found, from the cell of type `ty₀` at `base` its path starts in. This is
proof-only evidence. -/
public structure SpanAt (width : Width) (ty₀ : Ty) (base : Nat) (s : Borrow.NoAlias.Span)
    (lo len : Nat) : Prop where
  /-- the place at the span's path -/
  place :
    ∃ addr ty,
      selAddr width ty₀ base s.path.sel = some (addr, ty) ∧
        runIn width ty addr s.run = some (lo, len)

/-- A borrow span paired with its resolved byte range. This is data. -/
public structure LocatedSpan where
  /-- the borrow span -/
  span : Borrow.NoAlias.Span
  /-- the first byte of the span -/
  lo : Nat
  /-- the byte length of the span -/
  len : Nat

/-- Unpacked place witness for `SpanAt`. This is proof-only evidence. -/
private structure PlaceWitness (width : Width) (ty₀ : Ty) (base : Nat) (loc : LocatedSpan)
    (addr : Nat) (ty : Ty) : Prop where
  /-- `selAddr` locates the span's path at `(addr, ty)` -/
  sel : selAddr width ty₀ base loc.span.path.sel = some (addr, ty)
  /-- `runIn` resolves the span's run to `(loc.lo, loc.len)` -/
  run : runIn width ty addr loc.span.run = some (loc.lo, loc.len)

/-- Packages `SpanAt.place` into `PlaceWitness`. -/
private theorem SpanAt.witness {width : Width} {ty₀ : Ty} {base : Nat} {loc : LocatedSpan}
    (h : SpanAt width ty₀ base loc.span loc.lo loc.len) :
    ∃ addr ty, PlaceWitness width ty₀ base loc addr ty := by
  obtain ⟨addr, ty, hPair⟩ := h.place
  exact ⟨addr, ty, ⟨hPair.1, hPair.2⟩⟩

/-- Inputs for proving two spans disjoint when the first path is a prefix of the second. This is
proof-only evidence. -/
private structure BelowApartReq (width : Width) (ty₀ : Ty) (base : Nat)
    (first second : LocatedSpan) : Prop where
  /-- the first span's location inside the root cell -/
  firstAt : SpanAt width ty₀ base first.span first.lo first.len
  /-- the second span's location inside the root cell -/
  secondAt : SpanAt width ty₀ base second.span second.lo second.len
  /-- the first span's selector list is a prefix of the second's -/
  isPrefix : first.span.path.sel <+: second.span.path.sel
  /-- the two spans do not meet below the first path -/
  noMeet : first.span.meetBelow second.span = false

/-- A span whose path extends another's, and which does not meet it below, shares no byte with
it. -/
private theorem SpanAt.apart_below {width : Width} {ty₀ : Ty} {base : Nat}
    {first second : LocatedSpan} (req : BelowApartReq width ty₀ base first second) :
    first.len = 0 ∨
      second.len = 0 ∨ first.lo + first.len ≤ second.lo ∨ second.lo + second.len ≤ first.lo := by
  obtain ⟨suffix, hSuffix⟩ := req.isPrefix
  obtain ⟨addrA, tyA, placeA⟩ := req.firstAt.witness
  obtain ⟨addrB, tyB, placeB⟩ := req.secondAt.witness
  have sb := placeB.sel
  have meet := req.noMeet
  rw [← hSuffix, selAddr_append, placeA.sel, Option.bind_some] at sb
  rw [Borrow.NoAlias.Span.meetBelow, ← hSuffix, List.drop_left] at meet
  cases suffix with
  | nil =>
    cases sb
    simp only [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty] at meet
    have ra := placeA.run
    have rb := placeB.run
    cases hx : first.span.run <;> cases hy : second.span.run <;> simp only [hx, hy] at ra rb meet
    · simp at meet
    · obtain ⟨_, _, sliceB⟩ := runIn_some rb
      simp at meet
      simp [sliceB.lenEq, meet]
    · obtain ⟨_, _, sliceA⟩ := runIn_some ra
      simp at meet
      simp [sliceA.lenEq, meet]
    · obtain ⟨elem, _, sliceA⟩ := runIn_some ra
      obtain ⟨_, _, sliceB⟩ := runIn_some rb
      have hTyEq := sliceA.tyEq.symm.trans sliceB.tyEq
      cases hTyEq
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at meet
      have hloA := sliceA.loEq
      have hlenA := sliceA.lenEq
      have hloB := sliceB.loEq
      have hlenB := sliceB.lenEq
      rcases meet with le | le <;> have hmul := Nat.mul_le_mul_right (Ty.size width elem) le <;>
        rw [Nat.add_mul] at hmul <;>
        omega
  | cons idx rest =>
    have ra := placeA.run
    have rb := placeB.run
    rcases Bool.and_eq_false_iff.1 meet with out | empty
    · unfold Borrow.NoAlias.Span.hasElem at out
      cases hx : first.span.run <;> simp only [hx] at ra out
      · cases out
      obtain ⟨elem, _, sliceA⟩ := runIn_some ra
      rw [sliceA.tyEq] at sb
      obtain ⟨part, hp, hr⟩ := Option.bind_eq_some_iff.1 (by rwa [selAddr_cons] at sb)
      simp only [partAt] at hp
      split at hp <;> cases hp
      have hSel := selAddr_within width rest elem (addrA + idx * elem.size width) addrB tyB hr
      have hRun := runIn_within rb
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at out
      have hloA := sliceA.loEq
      have hlenA := sliceA.lenEq
      rcases out with lt | le <;> have hmul := Nat.mul_le_mul_right (elem.size width) ‹_› <;>
        simp only [Nat.succ_mul, Nat.add_mul] at hmul <;>
        omega
    · simp only [Borrow.NoAlias.Span.nonempty] at empty
      cases hy : second.span.run <;> simp only [hy] at rb empty
      · cases empty
      obtain ⟨_, _, sliceB⟩ := runIn_some rb
      simp at empty
      simp [sliceB.lenEq, empty]

/-- A selector path split at `shared ++ head :: tail`, recording the common prefix place, the
single-step part, and the remaining selection. This is proof-only evidence. -/
private structure SplitSel (width : Width) (ty₀ : Ty) (base : Nat) (shared : List Nat) (head : Nat)
    (tail : List Nat) (addr : Nat) (ty : Ty) (common : Nat × Ty) (step : Nat × Ty) : Prop where
  /-- the shared prefix selects `common` -/
  prefixSel : selAddr width ty₀ base shared = some common
  /-- `head` selects `step` inside `common.2` -/
  stepPart : partAt width common.2 head = some step
  /-- `tail` selects `(addr, ty)` from `step` -/
  tailSel : selAddr width step.2 (common.1 + step.1) tail = some (addr, ty)

/-- Factors `selAddr` along `shared ++ head :: tail` into a `SplitSel`. -/
private theorem selAddr_split {width : Width} {ty₀ : Ty} {base head addr : Nat} {ty : Ty}
    {shared tail : List Nat}
    (h : selAddr width ty₀ base (shared ++ head :: tail) = some (addr, ty)) :
    ∃ common step, SplitSel width ty₀ base shared head tail addr ty common step := by
  rw [selAddr_append] at h
  obtain ⟨common, hCommon, hCons⟩ := Option.bind_eq_some_iff.1 h
  rw [selAddr_cons] at hCons
  obtain ⟨step, hStep, hTail⟩ := Option.bind_eq_some_iff.1 hCons
  exact ⟨common, step, ⟨hCommon, hStep, hTail⟩⟩

/-- Proof obligations for showing two located spans in one cell are disjoint. This is proof-only
evidence. -/
public structure SpanApartReq (width : Width) (ty₀ : Ty) (base : Nat) (first second : LocatedSpan) :
    Prop where
  /-- first span lies at `first.lo` with length `first.len` -/
  firstAt : SpanAt width ty₀ base first.span first.lo first.len
  /-- second span lies at `second.lo` with length `second.len` -/
  secondAt : SpanAt width ty₀ base second.span second.lo second.len
  /-- neither span meets the other below a prefix path -/
  noOverlap :
    (first.span.path.sel.isPrefixOf second.span.path.sel && first.span.meetBelow second.span ||
        second.span.path.sel.isPrefixOf first.span.path.sel && second.span.meetBelow first.span) =
      false

/-- Two spans in one cell that do not overlap share no byte. -/
public theorem SpanAt.apart {width : Width} {ty₀ : Ty} {base : Nat} {locA locB : LocatedSpan}
    (req : SpanApartReq width ty₀ base locA locB) :
    locA.len = 0 ∨ locB.len = 0 ∨ locA.lo + locA.len ≤ locB.lo ∨ locB.lo + locB.len ≤ locA.lo := by
  have no := req.noOverlap
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at no
  obtain ⟨no₁, no₂⟩ := no
  by_cases p₁ : locA.span.path.sel <+: locB.span.path.sel
  · exact
      SpanAt.apart_below (first := locA) (second := locB)
        ⟨req.firstAt, req.secondAt, p₁, no₁.resolve_left (by simpa using p₁)⟩
  by_cases p₂ : locB.span.path.sel <+: locA.span.path.sel
  · have hApart :
      locB.len = 0 ∨ locA.len = 0 ∨ locB.lo + locB.len ≤ locA.lo ∨ locA.lo + locA.len ≤ locB.lo :=
      SpanAt.apart_below (first := locB) (second := locA)
        ⟨req.secondAt, req.firstAt, p₂, no₂.resolve_left (by simpa using p₂)⟩
    omega
  -- the paths part ways, at two different parts of one value
  obtain ⟨split, hSplit⟩ := parting locA.span.path.sel locB.span.path.sel p₁ p₂
  obtain ⟨addrA, tyA, placeA⟩ := SpanAt.witness (loc := locA) req.firstAt
  obtain ⟨addrB, tyB, placeB⟩ := SpanAt.witness (loc := locB) req.secondAt
  have sa := placeA.sel
  have sb := placeB.sel
  rw [hSplit.leftEq] at sa
  rw [hSplit.rightEq] at sb
  obtain ⟨commonA, stepA, splitA⟩ := selAddr_split sa
  obtain ⟨commonB, stepB, splitB⟩ := selAddr_split sb
  have hCommon : commonA = commonB := Option.some.inj (splitA.prefixSel.symm.trans splitB.prefixSel)
  rw [← hCommon] at splitB
  have hParts := partAt_apart hSplit.distinct splitA.stepPart splitB.stepPart
  have hWithinA :=
    selAddr_within width split.leftTail stepA.2 (commonA.1 + stepA.1) addrA tyA splitA.tailSel
  have hWithinB :=
    selAddr_within width split.rightTail stepB.2 (commonA.1 + stepB.1) addrB tyB splitB.tailSel
  have hRunA := runIn_within placeA.run
  have hRunB := runIn_within placeB.run
  omega

end Millipede.Lower.Sim

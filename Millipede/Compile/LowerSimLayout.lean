module

public import Millipede.Compile.LowerSimInv
import Millipede.Core.LayoutProofs

/-!
# Where the parts of a value lie

A path into a cell selects a field or an element at each step, and `selAddr` finds where the
selected part's bytes lie. Each step selects a part, `partAt`, that lies inside the value, and
two different parts of one value share no byte, so two paths that part ways select places that
share no byte, `SpanAt.apart`. The fields of a structure lie one after another, by
`fieldsEnd_ge`, `fieldOffsets_le`, and `fieldOffsets_apart`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
-- Shared target word width across layout and path-separation lemmas.
variable {width : Width}

/-! ## The fields of a structure -/

/-- The offset after a structure's fields is at least the offset they start from, by induction on
`ss`. -/
public theorem fieldsEnd_ge (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) (o : Nat) :
    o ≤ Layout.fieldsEnd ss o :=
  match ss with
  | [] => Nat.le_refl _
  | t :: ss =>
    Nat.le_trans (Layout.roundUp_ge o t.align (pos t (by simp)))
      (Nat.le_trans (Nat.le_add_right _ _) (fieldsEnd_ge ss (fun s h => pos s (by simp [h])) _))

/-- A field starts at or after the offset the fields start from. -/
private theorem fieldOffsets_ge {ss : List Shape} {o k off : Nat} (pos : ∀ s ∈ ss, 0 < s.align)
    (h : (Layout.fieldOffsets ss o)[k]? = some off) : o ≤ off :=
  match ss, k with
  | [], _ => by simp [Layout.fieldOffsets] at h
  | t :: _, 0 => by
    simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at h
    rw [← h]
    exact Layout.roundUp_ge o t.align (pos t (by simp))
  | t :: ss, k + 1 =>
    Nat.le_trans
      (Nat.le_trans (Layout.roundUp_ge o t.align (pos t (by simp))) (Nat.le_add_right _ _))
      (fieldOffsets_ge (fun s h => pos s (by simp [h])) h)

/-- A field ends before the fields' end. -/
private theorem fieldOffsets_le {ss : List Shape} {o k off : Nat} {s : Shape}
    (pos : ∀ s ∈ ss, 0 < s.align) (hoff : (Layout.fieldOffsets ss o)[k]? = some off)
    (hs : ss[k]? = some s) : off + s.size ≤ Layout.fieldsEnd ss o := by
  induction ss generalizing o k with
  | nil => simp [Layout.fieldOffsets] at hoff
  | cons _ ss ih =>
    cases k with
    | zero =>
      simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at hoff hs
      subst hoff hs
      exact fieldsEnd_ge ss (fun s h => pos s (by simp [h])) _
    | succ k => exact ih (fun s h => pos s (by simp [h])) hoff hs

/-- An earlier field ends before a later one starts. -/
private theorem fieldOffsets_apart {ss : List Shape} {o k₁ k₂ off₁ off₂ : Nat}
    (pos : ∀ s ∈ ss, 0 < s.align) (hOrder : k₁ < k₂)
    (h₁ : (Layout.fieldOffsets ss o)[k₁]? = some off₁)
    (h₂ : (Layout.fieldOffsets ss o)[k₂]? = some off₂) :
    ∀ s₁, ss[k₁]? = some s₁ → off₁ + s₁.size ≤ off₂ := by
  intro s₁ hs₁
  induction ss generalizing o k₁ k₂ with
  | nil => simp [Layout.fieldOffsets] at h₂
  | cons _ _ ih =>
    cases k₁ <;> cases k₂
    · omega
    · simp only [Layout.fieldOffsets, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h₁ hs₁ h₂
      subst h₁ hs₁
      exact fieldOffsets_ge (fun s h => pos s (by simp [h])) h₂
    · omega
    · exact ih (fun s h => pos s (by simp [h])) (by omega) h₁ h₂ hs₁

/-- The field of a structure type at a number has its shape among the fields' shapes. -/
private theorem TyList.shapes_get (width : Width) :
    ∀ (fields : TyList) (k : Nat) (fty : Ty),
      fields.get? k = some fty → (fields.shapes width)[k]? = some (fty.shape width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons _ _, 0, _, h => by
    simp only [TyList.get?, Option.some.injEq] at h
    subst h
    rfl
  | .cons _ ts, k + 1, fty, h => TyList.shapes_get width ts k fty (by simpa [TyList.get?] using h)

/-- Every field's alignment is at least 1, by structural induction on `fields`. -/
public theorem TyList.shapes_pos (width : Width) :
    ∀ (fields : TyList), ∀ s ∈ fields.shapes width, 0 < s.align
  | .nil => by simp [TyList.shapes]
  | .cons t ts => by
    simp only [TyList.shapes, List.mem_cons, forall_eq_or_imp]
    exact ⟨Ty.align_pos width t, TyList.shapes_pos width ts⟩

/-- A word has four or eight bytes and a scalar from one to eight, by case analysis on `width`
and `s`. -/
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

/-- A selection's first number picks a part, from which the rest goes on, by cases on `ty`. -/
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

/-- A selection of selections is the second applied to the part the first selects, by induction on
`s`. -/
public theorem selAddr_append (width : Width) :
    ∀ (s r : List Nat) (ty : Ty) (addr : Nat),
      selAddr width ty addr (s ++ r) =
        (selAddr width ty addr s).bind fun p => selAddr width p.2 p.1 r
  | [], _, _, _ => by simp [selAddr]
  | k :: s, r, ty, addr => by
    simp only [List.cons_append, selAddr_cons, selAddr_append width s r, Option.bind_assoc]

/-- A part lies inside the value. -/
private theorem partAt_within {ty t : Ty} {k off : Nat} (h : partAt width ty k = some (off, t)) :
    off + t.size width ≤ ty.size width := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h <;> split at h <;> cases h
  · simp only [Ty.size, Ty.shape]
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rename_i fields _ _ _ hoff hk
    have le :=
      fieldOffsets_le (TyList.shapes_pos width fields) hoff (TyList.shapes_get width fields k t hk)
    have hround :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape]
    omega

/-- Two different parts of a value share no byte. -/
private theorem partAt_apart {ty t₁ t₂ : Ty} {k₁ k₂ off₁ off₂ : Nat} (ne : k₁ ≠ k₂)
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
    · exact .inl (fieldOffsets_apart pos lt o₁ o₂ _ (TyList.shapes_get width fields k₁ t₁ g₁))
    · exact .inr (fieldOffsets_apart pos lt o₂ o₁ _ (TyList.shapes_get width fields k₂ t₂ g₂))

/-- The place a selection finds lies inside the value, by induction on `sel` using
`partAt_within`. -/
public theorem selAddr_within (width : Width) :
    ∀ (sel : List Nat) (ty : Ty) (addr a : Nat) (t : Ty),
      selAddr width ty addr sel = some (a, t) → addr ≤ a ∧ a + t.size width ≤ addr + ty.size width
  | [], _, _, _, _, h => by
    simp [selAddr] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  | k :: rest, ty, addr, a, t, h => by
    rw [selAddr_cons] at h
    obtain ⟨part, hp, hr⟩ := Option.bind_eq_some_iff.1 h
    have hpart := partAt_within (off := part.1) (t := part.2) hp
    have hrest := selAddr_within width rest part.2 (addr + part.1) a t hr
    omega

/-- Two selector lists, neither a prefix of the other, select disjoint byte ranges inside one
value. -/
private theorem selAddr_diverge {root pA pB : Nat × Ty} {selA selB : List Nat}
    (hDiv : ¬selA <+: selB ∧ ¬selB <+: selA) (hA : selAddr width root.2 root.1 selA = some pA)
    (hB : selAddr width root.2 root.1 selB = some pB) :
    pA.1 + pA.2.size width ≤ pB.1 ∨ pB.1 + pB.2.size width ≤ pA.1 := by
  match selA, selB with
  | [], _ => exact absurd List.nil_prefix hDiv.1
  | _ :: _, [] => exact absurd List.nil_prefix hDiv.2
  | k₁ :: rest₁, k₂ :: rest₂ =>
    rw [selAddr_cons] at hA hB
    obtain ⟨stepA, hpA, hrA⟩ := Option.bind_eq_some_iff.1 hA
    obtain ⟨stepB, hpB, hrB⟩ := Option.bind_eq_some_iff.1 hB
    by_cases hEq : k₁ = k₂
    · subst hEq
      have hStep : stepA = stepB := Option.some.inj (hpA.symm.trans hpB)
      rw [← hStep] at hrB
      exact
        selAddr_diverge (root := (root.1 + stepA.1, stepA.2))
          ⟨by simpa using hDiv.1, by simpa using hDiv.2⟩ hrA hrB
    · have hApart := partAt_apart hEq hpA hpB
      have hWA := selAddr_within width rest₁ stepA.2 (root.1 + stepA.1) pA.1 pA.2 hrA
      have hWB := selAddr_within width rest₂ stepB.2 (root.1 + stepB.1) pB.1 pB.2 hrB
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

/-- What a run passes lies inside its place, by cases on `run` and `ty`. -/
public theorem runIn_within {ty : Ty} {addr lo len : Nat} {run : Option (Nat × Nat)}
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

/-- A span whose `nonempty` flag is false has zero resolved byte length. -/
private theorem runIn_len_zero {ty : Ty} {addr : Nat} {loc : LocatedSpan}
    (r : runIn width ty addr loc.span.run = some (loc.lo, loc.len))
    (empty : loc.span.nonempty = false) : loc.len = 0 := by
  simp only [Borrow.NoAlias.Span.nonempty] at empty
  cases hRun : loc.span.run <;> simp only [hRun] at r empty
  · cases empty
  · cases ty <;> simp only [runIn, reduceCtorEq] at r
    split at r <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at r
    simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at empty
    rw [← r.2, empty]
    simp

/-- Two runs at the same place that do not meet at that path are empty or occupy disjoint byte
ranges. -/
private theorem runIn_apart_same {ty : Ty} {addr : Nat} {first second : LocatedSpan}
    (ra : runIn width ty addr first.span.run = some (first.lo, first.len))
    (rb : runIn width ty addr second.span.run = some (second.lo, second.len))
    (noMeet : first.span.meetAtPath second.span = false) :
    first.len = 0 ∨
      second.len = 0 ∨ first.lo + first.len ≤ second.lo ∨ second.lo + second.len ≤ first.lo := by
  cases hx : first.span.run <;> cases hy : second.span.run
  · simp [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty, hx, hy] at noMeet
  · exact
      .inr
        (.inl
          (runIn_len_zero rb
            (by
              simpa [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty, hx, hy] using
                noMeet)))
  · exact
      .inl
        (runIn_len_zero ra
          (by
            simpa [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty, hx, hy] using
              noMeet))
  · simp only [hx, hy] at ra rb
    cases ty with
    | arr elem _ =>
      simp only [runIn] at ra rb
      split at ra <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ra
      split at rb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at rb
      simp only [Borrow.NoAlias.Span.meetAtPath, hx, hy, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt] at noMeet
      rcases noMeet with le | le <;> have hmul := Nat.mul_le_mul_right (elem.size width) le <;>
        rw [Nat.add_mul] at hmul <;>
        omega
    | _ => simp only [runIn, reduceCtorEq] at ra

/-- A span whose path strictly extends another's, and which does not meet it below, shares no byte
with it. -/
private theorem apart_strict_prefix {pA pB : Nat × Ty} {first second : LocatedSpan}
    (ra : runIn width pA.2 pA.1 first.span.run = some (first.lo, first.len))
    (rb : runIn width pB.2 pB.1 second.span.run = some (second.lo, second.len))
    (hStep :
      ∃ idx rest,
        selAddr width pA.2 pA.1 (idx :: rest) = some pB ∧
          (first.span.hasElem idx && second.span.nonempty) = false) :
    first.len = 0 ∨
      second.len = 0 ∨ first.lo + first.len ≤ second.lo ∨ second.lo + second.len ≤ first.lo := by
  obtain ⟨idx, rest, hPair⟩ := hStep
  have sb := hPair.1
  rcases Bool.and_eq_false_iff.1 hPair.2 with out | empty
  · unfold Borrow.NoAlias.Span.hasElem at out
    cases hx : first.span.run <;> simp only [hx] at ra out
    · cases out
    cases hTyA : pA.2 with
    | arr elem _ =>
      simp only [hTyA, runIn] at ra
      split at ra <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ra
      rw [hTyA] at sb
      obtain ⟨part, hp, hr⟩ := Option.bind_eq_some_iff.1 (by rwa [selAddr_cons] at sb)
      simp only [partAt] at hp
      split at hp <;> cases hp
      have hSel := selAddr_within width rest elem (pA.1 + idx * elem.size width) pB.1 pB.2 hr
      have hRun := runIn_within rb
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at out
      rcases out with lt | le <;> have hmul := Nat.mul_le_mul_right (elem.size width) ‹_› <;>
        simp only [Nat.succ_mul, Nat.add_mul] at hmul <;>
        omega
    | _ => simp only [hTyA, runIn, reduceCtorEq] at ra
  · exact .inr (.inl (runIn_len_zero rb empty))

/-- A span whose path extends another's, and which does not meet it below, shares no byte with
it. -/
private theorem SpanAt.apart_below {ty₀ : Ty} {base : Nat} {first second : LocatedSpan}
    (firstAt : SpanAt width ty₀ base first.span first.lo first.len)
    (secondAt : SpanAt width ty₀ base second.span second.lo second.len)
    (hBelow :
      first.span.path.sel <+: second.span.path.sel ∧ first.span.meetBelow second.span = false) :
    first.len = 0 ∨
      second.len = 0 ∨ first.lo + first.len ≤ second.lo ∨ second.lo + second.len ≤ first.lo := by
  obtain ⟨suffix, hSuffix⟩ := hBelow.1
  obtain ⟨addrA, tyA, hPairA⟩ := firstAt.place
  obtain ⟨addrB, tyB, hPairB⟩ := secondAt.place
  have sb := hPairB.1
  have meet := hBelow.2
  rw [← hSuffix, selAddr_append, hPairA.1, Option.bind_some] at sb
  rw [Borrow.NoAlias.Span.meetBelow, ← hSuffix, List.drop_left] at meet
  cases suffix with
  | nil =>
    cases sb
    exact runIn_apart_same hPairA.2 hPairB.2 meet
  | cons idx rest =>
    exact
      apart_strict_prefix (pA := (addrA, tyA)) (pB := (addrB, tyB)) hPairA.2 hPairB.2
        ⟨idx, rest, sb, meet⟩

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

/-- Two spans in one cell that do not overlap share no byte, by `SpanAt.apart_below` when one
path extends the other and by `selAddr_diverge` when the paths part ways. -/
public theorem SpanAt.apart {width : Width} {ty₀ : Ty} {base : Nat} {locA locB : LocatedSpan}
    (req : SpanApartReq width ty₀ base locA locB) :
    locA.len = 0 ∨ locB.len = 0 ∨ locA.lo + locA.len ≤ locB.lo ∨ locB.lo + locB.len ≤ locA.lo := by
  have no := req.noOverlap
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at no
  obtain ⟨no₁, no₂⟩ := no
  by_cases p₁ : locA.span.path.sel <+: locB.span.path.sel
  · exact SpanAt.apart_below req.firstAt req.secondAt ⟨p₁, no₁.resolve_left (by simpa using p₁)⟩
  by_cases p₂ : locB.span.path.sel <+: locA.span.path.sel
  · have hApart :=
      SpanAt.apart_below req.secondAt req.firstAt ⟨p₂, no₂.resolve_left (by simpa using p₂)⟩
    omega
  obtain ⟨addrA, tyA, hPairA⟩ := req.firstAt.place
  obtain ⟨addrB, tyB, hPairB⟩ := req.secondAt.place
  have hDiv :=
    selAddr_diverge (root := (base, ty₀)) (pA := (addrA, tyA)) (pB := (addrB, tyB)) ⟨p₁, p₂⟩
      hPairA.1 hPairB.1
  dsimp only at hDiv
  have hRunA := runIn_within hPairA.2
  have hRunB := runIn_within hPairB.2
  omega

end Millipede.Lower.Sim

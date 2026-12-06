module

public import Millipede.Compile.LowerSimInv
public import Millipede.Core.LayoutProofs

/-!
# Where the parts of a value lie

A path into a cell selects a field or an element at each step, and `selAddr` finds where the
selected part's bytes lie. Each step selects a part, `partAt`, that lies inside the value, and
two different parts of one value share no byte, so two paths that part ways select places that
share no byte, `selAddr_apart`. The fields of a structure lie one after another, by
`fieldOffsets_le` and `fieldOffsets_apart`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The fields of a structure -/

/-- The offset after a structure's fields is at least the offset they start from. -/
theorem fieldsEnd_ge (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ o, o ≤ Layout.fieldsEnd ss o := by
  induction ss with
  | nil => simp [Layout.fieldsEnd]
  | cons s ss ih =>
    intro o
    have := Layout.roundUp_ge o s.align (pos s (by simp))
    have := ih (fun t ht => pos t (by simp [ht])) (Layout.roundUp o s.align + s.size)
    simp only [Layout.fieldsEnd]; omega

/-- A field starts at or after the offset the fields start from. -/
theorem fieldOffsets_ge (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k off : Nat), (Layout.fieldOffsets ss o)[k]? = some off → o ≤ off := by
  induction ss with
  | nil => simp [Layout.fieldOffsets]
  | cons t ss ih =>
    intro o k off hoff
    have := Layout.roundUp_ge o t.align (pos t (by simp))
    cases k with
    | zero => simp [Layout.fieldOffsets] at hoff; omega
    | succ k =>
      have := ih (fun s h => pos s (by simp [h])) _ k off (by simpa [Layout.fieldOffsets] using hoff)
      omega

/-- A field ends before the fields' end. -/
theorem fieldOffsets_le (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k off : Nat) (s : Shape), (Layout.fieldOffsets ss o)[k]? = some off → ss[k]? = some s →
      off + s.size ≤ Layout.fieldsEnd ss o := by
  induction ss with
  | nil => simp
  | cons t ss ih =>
    intro o k off s hoff hs
    have pos' : ∀ s ∈ ss, 0 < s.align := fun s h => pos s (by simp [h])
    cases k with
    | zero =>
      simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at hoff hs
      subst hoff hs
      exact fieldsEnd_ge ss pos' _
    | succ k =>
      exact ih pos' _ k off s (by simpa [Layout.fieldOffsets] using hoff) (by simpa using hs)

/-- An earlier field ends before a later one starts. -/
theorem fieldOffsets_apart (ss : List Shape) (pos : ∀ s ∈ ss, 0 < s.align) :
    ∀ (o k₁ k₂ off₁ off₂ : Nat) (s₁ : Shape), k₁ < k₂ → (Layout.fieldOffsets ss o)[k₁]? = some off₁ →
      ss[k₁]? = some s₁ → (Layout.fieldOffsets ss o)[k₂]? = some off₂ → off₁ + s₁.size ≤ off₂ := by
  induction ss with
  | nil => simp
  | cons t ss ih =>
    intro o k₁ k₂ off₁ off₂ s₁ lt h₁ hs h₂
    have pos' : ∀ s ∈ ss, 0 < s.align := fun s h => pos s (by simp [h])
    obtain ⟨k₂, rfl⟩ : ∃ k, k₂ = k + 1 := ⟨k₂ - 1, by omega⟩
    simp only [Layout.fieldOffsets, List.getElem?_cons_succ] at h₂
    cases k₁ with
    | zero =>
      simp only [Layout.fieldOffsets, List.getElem?_cons_zero, Option.some.injEq] at h₁ hs
      subst h₁ hs
      exact fieldOffsets_ge ss pos' _ k₂ off₂ h₂
    | succ k₁ =>
      simp only [Layout.fieldOffsets, List.getElem?_cons_succ] at h₁ hs
      exact ih pos' _ k₁ k₂ off₁ off₂ s₁ (by omega) h₁ hs h₂

/-- The field of a structure type at a number has its shape among the fields' shapes. -/
theorem TyList.shapes_get (width : Width) :
    ∀ (fields : TyList) (k : Nat) (fty : Ty), fields.get? k = some fty →
      (fields.shapes width)[k]? = some (fty.shape width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons t _, 0, _, h => by simp_all [TyList.get?, TyList.shapes]
  | .cons _ ts, k + 1, fty, h => by
    simpa [TyList.shapes] using TyList.shapes_get width ts k fty (by simpa [TyList.get?] using h)

/-- Every field's alignment is at least 1. -/
theorem TyList.shapes_pos (width : Width) : ∀ (fields : TyList), ∀ s ∈ fields.shapes width,
    0 < s.align
  | .nil => by simp [TyList.shapes]
  | .cons t ts => by
    simp only [TyList.shapes, List.mem_cons, forall_eq_or_imp]
    exact ⟨Ty.align_pos width t, TyList.shapes_pos width ts⟩

/-! ## The parts of a value -/

/-- The offset and the type of the part of a value of type `ty` that a field or element number
selects. -/
def partAt (width : Width) : Ty → Nat → Option (Nat × Ty)
  | .struct fields _, k =>
    match fields.get? k, (fields.fieldOffsets width)[k]? with
    | some fty, some off => some (off, fty)
    | _, _ => none
  | .arr elem len, i => if i < len then some (i * elem.size width, elem) else none
  | _, _ => none

/-- A selection's first number picks a part, from which the rest goes on. -/
theorem selAddr_cons (width : Width) (ty : Ty) (addr k : Nat) (rest : List Nat) :
    selAddr width ty addr (k :: rest) =
      (partAt width ty k).bind fun p => selAddr width p.2 (addr + p.1) rest := by
  cases ty <;> simp only [selAddr, partAt, Option.bind_none] <;> (try split) <;> simp_all

/-- A selection of selections is the second applied to the part the first selects. -/
theorem selAddr_append (width : Width) : ∀ (s r : List Nat) (ty : Ty) (addr : Nat),
    selAddr width ty addr (s ++ r) =
      (selAddr width ty addr s).bind fun p => selAddr width p.2 p.1 r
  | [], r, ty, addr => by simp [selAddr]
  | k :: s, r, ty, addr => by
    simp only [List.cons_append, selAddr_cons, selAddr_append width s r, Option.bind_assoc]

/-- A part lies inside the value. -/
theorem partAt_within {width : Width} {ty : Ty} {k off : Nat} {t : Ty}
    (h : partAt width ty k = some (off, t)) : off + t.size width ≤ ty.size width := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h
  · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Ty.size, Ty.shape]
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rename_i fields _ _ _ t off hk hoff
    have le := fieldOffsets_le _ (TyList.shapes_pos width fields) 0 k off _ hoff
      (TyList.shapes_get width fields k t hk)
    have := Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
      (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape]; omega

/-- Two different parts of a value share no byte. -/
theorem partAt_apart {width : Width} {ty : Ty} {k₁ k₂ off₁ off₂ : Nat} {t₁ t₂ : Ty} (ne : k₁ ≠ k₂)
    (h₁ : partAt width ty k₁ = some (off₁, t₁)) (h₂ : partAt width ty k₂ = some (off₂, t₂)) :
    off₁ + t₁.size width ≤ off₂ ∨ off₂ + t₂.size width ≤ off₁ := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h₁ h₂
  · split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact .inl (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt)
    · exact .inr (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt)
  · split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
    rename_i fields _ _ _ _ _ hk₁ hoff₁ _ _ _ _ hk₂ hoff₂
    have pos := TyList.shapes_pos width fields
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact .inl (fieldOffsets_apart _ pos 0 _ _ _ _ _ lt hoff₁ (TyList.shapes_get width _ _ _ hk₁)
        hoff₂)
    · exact .inr (fieldOffsets_apart _ pos 0 _ _ _ _ _ lt hoff₂ (TyList.shapes_get width _ _ _ hk₂)
        hoff₁)

/-- The place a selection finds lies inside the value. -/
theorem selAddr_within (width : Width) : ∀ (sel : List Nat) (ty : Ty) (addr a : Nat) (t : Ty),
    selAddr width ty addr sel = some (a, t) → addr ≤ a ∧ a + t.size width ≤ addr + ty.size width
  | [], ty, addr, a, t, h => by simp [selAddr] at h; obtain ⟨rfl, rfl⟩ := h; omega
  | k :: rest, ty, addr, a, t, h => by
    rw [selAddr_cons] at h
    obtain ⟨⟨off, pt⟩, hp, hr⟩ := Option.bind_eq_some_iff.1 h
    have := partAt_within hp
    have := selAddr_within width rest pt _ a t hr
    omega

/-! ## The bytes a reference or a slice passes -/

/-- The first byte and the number of bytes that a reference, `none`, or a slice of `len` elements
from `start` passes of a place of type `ty` at `addr`, or `none` when the run is not inside an
array. -/
def runIn (width : Width) (ty : Ty) (addr : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => some (addr, ty.size width)
  | some (start, len) =>
    match ty with
    | .arr elem count =>
      if start + len ≤ count then some (addr + start * elem.size width, len * elem.size width)
      else none
    | _ => none

/-- What a run passes lies inside its place. -/
theorem runIn_within {width : Width} {ty : Ty} {addr lo len : Nat} {run : Option (Nat × Nat)}
    (h : runIn width ty addr run = some (lo, len)) : addr ≤ lo ∧ lo + len ≤ addr + ty.size width := by
  unfold runIn at h
  split at h
  · cases h; omega
  · split at h <;> try cases h
    split at h <;> cases h
    simp only [Ty.size, Ty.shape]
    rw [Nat.add_assoc, ← Nat.add_mul]
    exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right _ ‹_›) _⟩

/-- What a slice passes is a run of elements of an array. -/
theorem runIn_some {width : Width} {ty : Ty} {addr start len lo n : Nat}
    (h : runIn width ty addr (some (start, len)) = some (lo, n)) :
    ∃ elem count, ty = .arr elem count ∧ start + len ≤ count ∧
      lo = addr + start * elem.size width ∧ n = len * elem.size width := by
  simp only [runIn] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, _, rfl, ‹_›, rfl, rfl⟩

/-- Two lists neither of which is a prefix of the other part ways after a common prefix. -/
theorem parting {α : Type} [DecidableEq α] : ∀ (l₁ l₂ : List α), ¬ l₁ <+: l₂ → ¬ l₂ <+: l₁ →
    ∃ c k₁ r₁ k₂ r₂, k₁ ≠ k₂ ∧ l₁ = c ++ k₁ :: r₁ ∧ l₂ = c ++ k₂ :: r₂
  | [], _, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | x :: xs, y :: ys, h₁, h₂ => by
    by_cases xy : x = y
    · subst xy
      obtain ⟨c, k₁, r₁, k₂, r₂, ne, rfl, rfl⟩ :=
        parting xs ys (fun h => h₁ (List.cons_prefix_cons.2 ⟨rfl, h⟩))
          (fun h => h₂ (List.cons_prefix_cons.2 ⟨rfl, h⟩))
      exact ⟨x :: c, k₁, r₁, k₂, r₂, ne, rfl, rfl⟩
    · exact ⟨[], x, xs, y, ys, xy, rfl, rfl⟩

/-- Where a span is found, from the cell of type `ty₀` at `base` its path starts in. This is
proof-only evidence. -/
structure SpanAt (width : Width) (ty₀ : Ty) (base : Nat) (s : Borrow.NoAlias.Span)
    (lo len : Nat) : Prop where
  /-- the place at the span's path -/
  place : ∃ addr ty, selAddr width ty₀ base s.path.sel = some (addr, ty) ∧
    runIn width ty addr s.run = some (lo, len)

/-- A span whose path extends another's, and which does not meet it below, shares no byte with
it. -/
theorem SpanAt.apart_below {width : Width} {ty₀ : Ty} {base : Nat} {a b : Borrow.NoAlias.Span}
    {la na lb nb : Nat} (ha : SpanAt width ty₀ base a la na) (hb : SpanAt width ty₀ base b lb nb)
    (pre : a.path.sel <+: b.path.sel) (meet : a.meetBelow b = false) :
    na = 0 ∨ nb = 0 ∨ la + na ≤ lb ∨ lb + nb ≤ la := by
  obtain ⟨d, hd⟩ := pre
  obtain ⟨A, ta, sa, ra⟩ := ha.place
  obtain ⟨B, tb, sb, rb⟩ := hb.place
  rw [← hd, selAddr_append, sa, Option.bind_some] at sb
  unfold Borrow.NoAlias.Span.meetBelow at meet
  rw [← hd, List.drop_left] at meet
  cases d with
  | nil =>
    cases sb
    simp only [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty] at meet
    generalize a.run = x at ra meet
    generalize b.run = y at rb meet
    rcases x with _ | ⟨s, n⟩ <;> rcases y with _ | ⟨t, m⟩
    · simp at meet
    · obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some rb; simp at meet; simp [meet]
    · obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some ra; simp at meet; simp [meet]
    · obtain ⟨elem, count, rfl, -, rfl, rfl⟩ := runIn_some ra
      obtain ⟨elem', count', ty, -, rfl, rfl⟩ := runIn_some rb
      cases ty
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at meet
      dsimp only
      rcases meet with le | le <;>
        have := Nat.mul_le_mul_right (Ty.size width elem) le <;> rw [Nat.add_mul] at this <;> omega
  | cons idx r =>
    simp only [Bool.and_eq_false_iff] at meet
    rcases meet with out | empty
    · -- the place of `b` lies in an element of `a`'s array outside `a`'s run
      unfold Borrow.NoAlias.Span.hasElem at out
      generalize a.run = x at ra out
      rcases x with _ | ⟨start, len⟩
      · cases out
      obtain ⟨elem, count, rfl, -, rfl, rfl⟩ := runIn_some ra
      rw [selAddr_cons] at sb
      obtain ⟨⟨off, pt⟩, hp, hr⟩ := Option.bind_eq_some_iff.1 sb
      simp only [partAt] at hp
      split at hp <;> cases hp
      have := selAddr_within width r elem _ B tb hr
      have := runIn_within rb
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at out
      rcases out with lt | le
      · refine .inr (.inr (.inr ?_))
        have : (idx + 1) * elem.size width ≤ start * elem.size width := Nat.mul_le_mul_right _ lt
        rw [Nat.succ_mul] at this; omega
      · refine .inr (.inr (.inl ?_))
        have : (start + len) * elem.size width ≤ idx * elem.size width := Nat.mul_le_mul_right _ le
        rw [Nat.add_mul] at this; omega
    · -- `b` passes nothing
      simp only [Borrow.NoAlias.Span.nonempty] at empty
      generalize b.run = y at rb empty
      rcases y with _ | ⟨start, len⟩
      · cases empty
      obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some rb
      simp at empty; simp [empty]

/-- Two spans in one cell that do not overlap share no byte. -/
theorem SpanAt.apart {width : Width} {ty₀ : Ty} {base : Nat} {a b : Borrow.NoAlias.Span}
    {la na lb nb : Nat} (ha : SpanAt width ty₀ base a la na) (hb : SpanAt width ty₀ base b lb nb)
    (no : (a.path.sel.isPrefixOf b.path.sel && a.meetBelow b ||
      b.path.sel.isPrefixOf a.path.sel && b.meetBelow a) = false) :
    na = 0 ∨ nb = 0 ∨ la + na ≤ lb ∨ lb + nb ≤ la := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at no
  obtain ⟨no₁, no₂⟩ := no
  by_cases p₁ : a.path.sel <+: b.path.sel
  · exact ha.apart_below hb p₁ (no₁.resolve_left (by simpa using p₁))
  by_cases p₂ : b.path.sel <+: a.path.sel
  · have := hb.apart_below ha p₂ (no₂.resolve_left (by simpa using p₂)); omega
  -- the paths part ways, at two different parts of one value
  obtain ⟨c, k₁, r₁, k₂, r₂, ne, e₁, e₂⟩ := parting _ _ p₁ p₂
  obtain ⟨A, ta, sa, ra⟩ := ha.place
  obtain ⟨B, tb, sb, rb⟩ := hb.place
  rw [e₁, selAddr_append] at sa
  rw [e₂, selAddr_append] at sb
  obtain ⟨⟨C, tc⟩, hc, sa⟩ := Option.bind_eq_some_iff.1 sa
  obtain ⟨⟨C', tc'⟩, hc', sb⟩ := Option.bind_eq_some_iff.1 sb
  rw [hc] at hc'; cases hc'
  rw [selAddr_cons] at sa sb
  obtain ⟨⟨o₁, t₁⟩, p₁, sa⟩ := Option.bind_eq_some_iff.1 sa
  obtain ⟨⟨o₂, t₂⟩, p₂, sb⟩ := Option.bind_eq_some_iff.1 sb
  dsimp only at sa sb
  have := partAt_apart ne p₁ p₂
  have := selAddr_within width _ _ _ _ _ sa
  have := selAddr_within width _ _ _ _ _ sb
  have := runIn_within ra
  have := runIn_within rb
  omega

end Millipede.Lower.Sim

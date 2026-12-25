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
    exact h ▸ Layout.roundUp_ge o t.align (pos t (by simp))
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
    subst hoff hs; exact fieldsEnd_ge ss (fun s h => pos s (by simp [h])) _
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
    subst h₁ hs; exact fieldOffsets_ge ss (fun s h => pos s (by simp [h])) _ k₂ off₂ h₂
  | _ :: ss, k₁ + 1, k₂ + 1 =>
    fieldOffsets_apart ss (fun s h => pos s (by simp [h])) _ k₁ k₂ off₁ off₂ s₁ (by omega) h₁ hs h₂
  | _ :: _, _, 0 => by omega

/-- The field of a structure type at a number has its shape among the fields' shapes. -/
private theorem TyList.shapes_get (width : Width) :
    ∀ (fields : TyList) (k : Nat) (fty : Ty),
      fields.get? k = some fty → (fields.shapes width)[k]? = some (fty.shape width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons t _, 0, _, h => by
    simp only [TyList.get?, Option.some.injEq] at h; subst h; rfl
  | .cons _ ts, k + 1, fty, h => by
    simpa [TyList.shapes] using TyList.shapes_get width ts k fty (by simpa [TyList.get?] using h)

/-- Every field's alignment is at least 1. -/
public theorem TyList.shapes_pos (width : Width) :
    ∀ (fields : TyList), ∀ s ∈ fields.shapes width, 0 < s.align
  | .nil => by simp [TyList.shapes]
  | .cons t ts => by
    simp only [TyList.shapes, List.mem_cons, forall_eq_or_imp]
    exact ⟨Ty.align_pos width t, TyList.shapes_pos width ts⟩

/-- On a target with 64-bit words, a word has eight bytes and a scalar from one to eight. -/
public theorem Scalar.bytes_le {width : Width} (bits : width.bits = 64) (s : Scalar) :
    width.bytes = 8 ∧ 0 < s.bytes width ∧ s.bytes width ≤ 8 := by
  have : width.bytes = 8 := by simp [Width.bytes, bits]
  cases s <;> simp [Scalar.bytes, this]

/-! ## The parts of a value -/

/-- The offset and the type of the part of a value of type `ty` that a field or element number
selects. -/
@[expose] public def partAt (width : Width) : Ty → Nat → Option (Nat × Ty)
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
    simp only [selAddr, partAt]; split <;> rfl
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
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · rename_i fields _ _ _ hoff hk
    have le :=
      fieldOffsets_le _ (TyList.shapes_pos width fields) 0 k off _ hoff
        (TyList.shapes_get width fields k t hk)
    have :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape]; omega

/-- Two different parts of a value share no byte. -/
private theorem partAt_apart {width : Width} {ty : Ty} {k₁ k₂ off₁ off₂ : Nat} {t₁ t₂ : Ty} (ne : k₁ ≠ k₂)
    (h₁ : partAt width ty k₁ = some (off₁, t₁)) (h₂ : partAt width ty k₂ = some (off₂, t₂)) :
    off₁ + t₁.size width ≤ off₂ ∨ off₂ + t₂.size width ≤ off₁ := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h₁ h₂ <;> split at h₁ <;> split at h₂ <;>
    cases h₁ <;>
    cases h₂
  · rcases Nat.lt_or_gt_of_ne ne with lt | lt <;>
      have := Nat.mul_le_mul_right (Ty.size width t₁) lt <;>
      rw [Nat.succ_mul] at this <;>
      omega
  · rename_i fields _ _ _ _ _ o₁ g₁ o₂ g₂
    have pos := TyList.shapes_pos width fields
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact .inl (fieldOffsets_apart _ pos 0 _ _ _ _ _ lt o₁ (TyList.shapes_get width _ _ _ g₁) o₂)
    · exact .inr (fieldOffsets_apart _ pos 0 _ _ _ _ _ lt o₂ (TyList.shapes_get width _ _ _ g₂) o₁)

/-- The place a selection finds lies inside the value. -/
public theorem selAddr_within (width : Width) :
    ∀ (sel : List Nat) (ty : Ty) (addr a : Nat) (t : Ty),
      selAddr width ty addr sel = some (a, t) → addr ≤ a ∧ a + t.size width ≤ addr + ty.size width
  | [], ty, addr, a, t, h => by
    simp [selAddr] at h; obtain ⟨rfl, rfl⟩ := h; omega
  | k :: rest, ty, addr, a, t, h => by
    rw [selAddr_cons] at h
    obtain ⟨⟨off, pt⟩, hp, hr⟩ := Option.bind_eq_some_iff.1 h
    have := partAt_within hp; have := selAddr_within width rest pt _ a t hr; omega

/-! ## The bytes a reference or a slice passes -/

/-- The first byte and the number of bytes that a reference, `none`, or a slice of `len` elements
from `start` passes of a place of type `ty` at `addr`, or `none` when the run is not inside an
array. -/
@[expose] public def runIn (width : Width) (ty : Ty) (addr : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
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
  · have := Nat.mul_le_mul_right (Ty.size width ‹_›) ‹_ + _ ≤ _›
    simp only [Ty.size, Ty.shape] at *; rw [Nat.add_mul] at this; omega

/-- What a slice passes is a run of elements of an array. -/
private theorem runIn_some {width : Width} {ty : Ty} {addr start len lo n : Nat}
    (h : runIn width ty addr (some (start, len)) = some (lo, n)) :
    ∃ elem count,
      ty = .arr elem count ∧
        start + len ≤ count ∧ lo = addr + start * elem.size width ∧ n = len * elem.size width := by
  simp only [runIn] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, _, rfl, ‹_›, rfl, rfl⟩

/-- Two lists neither of which is a prefix of the other part ways after a common prefix. -/
private theorem parting {α : Type} :
    ∀ (l₁ l₂ : List α),
      ¬l₁ <+: l₂ → ¬l₂ <+: l₁ → ∃ c k₁ r₁ k₂ r₂, k₁ ≠ k₂ ∧ l₁ = c ++ k₁ :: r₁ ∧ l₂ = c ++ k₂ :: r₂
  | [], _, h, _ | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | x :: xs, y :: ys, h₁, h₂ => by
    classical
    by_cases xy : x = y
    · subst xy
      obtain ⟨c, k₁, r₁, k₂, r₂, ne, rfl, rfl⟩ :=
        parting xs ys (by simpa using h₁) (by simpa using h₂)
      exact ⟨x :: c, k₁, r₁, k₂, r₂, ne, rfl, rfl⟩
    · exact ⟨[], x, xs, y, ys, xy, rfl, rfl⟩

/-- Where a span is found, from the cell of type `ty₀` at `base` its path starts in. This is
proof-only evidence. -/
public structure SpanAt (width : Width) (ty₀ : Ty) (base : Nat) (s : Borrow.NoAlias.Span) (lo len : Nat) :
    Prop where
  /-- the place at the span's path -/
  place :
    ∃ addr ty,
      selAddr width ty₀ base s.path.sel = some (addr, ty) ∧
        runIn width ty addr s.run = some (lo, len)

/-- A span whose path extends another's, and which does not meet it below, shares no byte with
it. -/
private theorem SpanAt.apart_below {width : Width} {ty₀ : Ty} {base : Nat} {a b : Borrow.NoAlias.Span}
    {la na lb nb : Nat} (ha : SpanAt width ty₀ base a la na) (hb : SpanAt width ty₀ base b lb nb)
    (pre : a.path.sel <+: b.path.sel) (meet : a.meetBelow b = false) :
    na = 0 ∨ nb = 0 ∨ la + na ≤ lb ∨ lb + nb ≤ la := by
  obtain ⟨d, hd⟩ := pre; obtain ⟨A, ta, sa, ra⟩ := ha.place; obtain ⟨B, tb, sb, rb⟩ := hb.place
  rw [← hd, selAddr_append, sa, Option.bind_some] at sb
  rw [Borrow.NoAlias.Span.meetBelow, ← hd, List.drop_left] at meet
  cases d with
  | nil =>
    cases sb
    simp only [Borrow.NoAlias.Span.meetAtPath, Borrow.NoAlias.Span.nonempty] at meet
    cases hx : a.run <;> cases hy : b.run <;> simp only [hx, hy] at ra rb meet
    · simp at meet
    · obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some rb; simp at meet; simp [meet]
    · obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some ra; simp at meet; simp [meet]
    · obtain ⟨elem, _, rfl, -, rfl, rfl⟩ := runIn_some ra
      obtain ⟨_, _, h, -, rfl, rfl⟩ := runIn_some rb; cases h
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at meet
      rcases meet with le | le <;> have := Nat.mul_le_mul_right (Ty.size width elem) le <;>
        rw [Nat.add_mul] at this <;>
        omega
  | cons idx r =>
    rcases Bool.and_eq_false_iff.1 meet with out | empty
    · unfold Borrow.NoAlias.Span.hasElem at out
      cases hx : a.run <;> simp only [hx] at ra out; · cases out
      obtain ⟨elem, _, rfl, -, rfl, rfl⟩ := runIn_some ra
      obtain ⟨⟨off, pt⟩, hp, hr⟩ := Option.bind_eq_some_iff.1 (by rwa [selAddr_cons] at sb)
      simp only [partAt] at hp; split at hp <;> cases hp
      have := selAddr_within width r elem _ B tb hr; have := runIn_within rb
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at out
      rcases out with lt | le <;> have := Nat.mul_le_mul_right (elem.size width) ‹_› <;>
        simp only [Nat.succ_mul, Nat.add_mul] at this <;>
        omega
    · simp only [Borrow.NoAlias.Span.nonempty] at empty
      cases hy : b.run <;> simp only [hy] at rb empty; · cases empty
      obtain ⟨_, _, -, -, -, rfl⟩ := runIn_some rb; simp at empty; simp [empty]

/-- Two spans in one cell that do not overlap share no byte. -/
public theorem SpanAt.apart {width : Width} {ty₀ : Ty} {base : Nat} {a b : Borrow.NoAlias.Span}
    {la na lb nb : Nat} (ha : SpanAt width ty₀ base a la na) (hb : SpanAt width ty₀ base b lb nb)
    (no :
      (a.path.sel.isPrefixOf b.path.sel && a.meetBelow b ||
          b.path.sel.isPrefixOf a.path.sel && b.meetBelow a) =
        false) :
    na = 0 ∨ nb = 0 ∨ la + na ≤ lb ∨ lb + nb ≤ la := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at no; obtain ⟨no₁, no₂⟩ := no
  by_cases p₁ : a.path.sel <+: b.path.sel
  · exact ha.apart_below hb p₁ (no₁.resolve_left (by simpa using p₁))
  by_cases p₂ : b.path.sel <+: a.path.sel
  · have := hb.apart_below ha p₂ (no₂.resolve_left (by simpa using p₂)); omega
  -- the paths part ways, at two different parts of one value
  obtain ⟨c, k₁, r₁, k₂, r₂, ne, e₁, e₂⟩ := parting _ _ p₁ p₂
  obtain ⟨A, ta, sa, ra⟩ := ha.place; obtain ⟨B, tb, sb, rb⟩ := hb.place
  simp only [e₁, e₂, selAddr_append, selAddr_cons, Option.bind_eq_some_iff] at sa sb
  obtain ⟨⟨C, tc⟩, hc, ⟨o₁, t₁⟩, p₁, sa⟩ := sa
  obtain ⟨⟨C', tc'⟩, hc', ⟨o₂, t₂⟩, p₂, sb⟩ := sb
  rw [hc] at hc'; cases hc'; dsimp only at sa sb
  have := partAt_apart ne p₁ p₂
  have := selAddr_within width _ _ _ _ _ sa; have := selAddr_within width _ _ _ _ _ sb
  have := runIn_within ra; have := runIn_within rb; omega

end Millipede.Lower.Sim

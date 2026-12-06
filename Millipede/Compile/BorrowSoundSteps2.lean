module

public import Millipede.Compile.BorrowSoundRead

/-!
# Steps that reach overlapping places

The borrow checker compares places by their steps from a variable, `Borrow.overlap`, and a run
compares them by their paths in the store, `Span.touches`. This file ties the two together.
`overlap_exact` proves that the steps of two places whose paths are comparable overlap, when the
steps of one match its path and the steps of the other give its path exactly, and `overlap_via`
does the same for two places reached through one reference that a variable holds, one of them by
a loan's steps, `reachesVia`, and the other by a place's steps, `ExactVia`. `touches_within`
proves that a span that touches a place inside another span, `Within`, touches that span.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## One step -/

/-- Whether one of the checker's steps may select element or field `j`. -/
def stepMay : Step → Nat → Bool
  | .field k, j => k == j
  | .index (.lit _ i), j => i == j
  | .index (.var _), _ | .index .unit, _ => true
  | .deref, _ => false

/-- Whether two of the checker's steps may select one element or field. -/
def stepMeet : Step → Step → Bool
  | .field k, .field l => k == l
  | .index (.lit _ i), .index (.lit _ j) => i == j
  | _, _ => true

theorem stepsMatch_cons (s : Step) (steps : List Step) (j : Nat) (sel : List Nat) :
    stepsMatch (s :: steps) (j :: sel) = (stepMay s j && stepsMatch steps sel) := by
  rcases s with _ | ⟨_ | _ | _⟩ | _ <;> simp [stepsMatch, stepMay]

theorem stepsMatch_nil_right (s : Step) (steps : List Step) :
    stepsMatch (s :: steps) [] = false := by
  rcases s with _ | ⟨_ | _ | _⟩ | _ <;> simp [stepsMatch]

theorem overlap_cons (a b : Step) (as bs : List Step) :
    overlap (a :: as) (b :: bs) = (stepMeet a b && overlap as bs) := by
  rcases a with _ | ⟨_ | _ | _⟩ | _ <;> rcases b with _ | ⟨_ | _ | _⟩ | _ <;> simp [overlap, stepMeet]

theorem stepMeet_of_may {a b : Step} {j : Nat} (ha : stepMay a j = true)
    (hb : stepMay b j = true) : stepMeet a b = true := by
  rcases a with _ | ⟨_ | _ | _⟩ | _ <;> rcases b with _ | ⟨_ | _ | _⟩ | _ <;>
    simp_all [stepMay, stepMeet]

/-! ## Steps and paths -/

/-- Steps that match a list of selectors match every longer one. -/
theorem stepsMatch_append : ∀ {steps : List Step} {sel : List Nat} (t : List Nat),
    stepsMatch steps sel = true → stepsMatch steps (sel ++ t) = true
  | [], _, _, _ => by simp [stepsMatch]
  | s :: steps, [], _, h => by simp [stepsMatch_nil_right] at h
  | s :: steps, j :: sel, t, h => by
    simp only [stepsMatch_cons, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, stepsMatch_append t h.2⟩

/-- Steps that give a list of selectors exactly: each step matches its selector, one for one. -/
def Exact (steps : List Step) (sel : List Nat) : Prop :=
  stepsMatch steps sel = true ∧ steps.length = sel.length

theorem Exact.snoc : ∀ {steps : List Step} {sel : List Nat}, Exact steps sel →
    ∀ {s : Step} {j : Nat}, stepMay s j = true → Exact (steps ++ [s]) (sel ++ [j])
  | [], [], _, _, _, hs => by simp [Exact, stepsMatch_cons, hs, stepsMatch]
  | _ :: _, _ :: _, ⟨hm, hl⟩, _, _, hs => by
    simp only [Exact, stepsMatch_cons, Bool.and_eq_true, List.cons_append] at hm ⊢
    have := Exact.snoc ⟨hm.2, by simpa using hl⟩ hs
    exact ⟨⟨hm.1, this.1⟩, by simpa using this.2⟩
  | [], _ :: _, ⟨_, hl⟩, _, _, _ | _ :: _, [], ⟨_, hl⟩, _, _, _ => by simp at hl

/-- Whether one list of selectors is a prefix of the other. -/
def Comparable (a b : List Nat) : Prop := a <+: b ∨ b <+: a

theorem Comparable.cons {j j' : Nat} {a b : List Nat} (h : Comparable (j :: a) (j' :: b)) :
    j = j' ∧ Comparable a b := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp only [List.cons_append, List.cons.injEq] at ht
  · exact ⟨ht.1, .inl ⟨t, ht.2⟩⟩
  · exact ⟨ht.1.symm, .inr ⟨t, ht.2⟩⟩

/-- The steps of two places whose paths are comparable overlap, when the steps of one match its
path and the steps of the other give its path exactly. -/
theorem overlap_exact : ∀ {A B : List Step} {s1 s2 : List Nat}, stepsMatch A s1 = true →
    Exact B s2 → Comparable s1 s2 → overlap A B = true
  | [], _, _, _, _, _, _ => by simp [overlap]
  | _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | _ :: _, _ :: _, [], _, hA, _, _ => by simp [stepsMatch_nil_right] at hA
  | _ :: _, _ :: _, _ :: _, [], _, hB, _ => by simp [Exact] at hB
  | a :: A, b :: B, j1 :: s1, j2 :: s2, hA, ⟨hBm, hBl⟩, hc => by
    obtain ⟨rfl, hc'⟩ := hc.cons
    simp only [stepsMatch_cons, Bool.and_eq_true] at hA hBm
    rw [overlap_cons, stepMeet_of_may hA.1 hBm.1,
      overlap_exact hA.2 ⟨hBm.2, by simpa using hBl⟩ hc']
    rfl

/-! ## Spans -/

/-- The conditions of `Span.touches` for a span `b` whose path extends `a`'s by `t`. -/
def Span.touchTail (a b : Span) : List Nat → Bool
  | [] => a.touchAtPath b
  | j :: _ => a.hasElem j

/-- Two spans touch when they have one root and one's path extends the other's by selectors
whose first is an element of the other, or their paths are equal and they touch there. -/
theorem Span.touches_iff {a b : Span} : a.touches b = true ↔ a.path.root = b.path.root ∧
    ((∃ t, b.path.sel = a.path.sel ++ t ∧ a.touchTail b t = true) ∨
      (∃ t, a.path.sel = b.path.sel ++ t ∧ b.touchTail a t = true)) := by
  have below : ∀ x y : Span, (x.path.sel.isPrefixOf y.path.sel && x.touchBelow y) = true ↔
      ∃ t, y.path.sel = x.path.sel ++ t ∧ x.touchTail y t = true := by
    intro x y
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, Span.touchBelow]
    constructor
    · rintro ⟨⟨t, ht⟩, h⟩
      rw [← ht, List.drop_left] at h
      exact ⟨t, ht.symm, by cases t <;> exact h⟩
    · rintro ⟨t, ht, h⟩
      rw [ht, List.drop_left]
      exact ⟨⟨t, rfl⟩, by cases t <;> exact h⟩
  simp only [Span.touches, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, below]

theorem Span.touchAtPath_comm (a b : Span) : a.touchAtPath b = b.touchAtPath a := by
  unfold Span.touchAtPath
  rcases a.run with _ | ⟨s, n⟩ <;> rcases b.run with _ | ⟨t, m⟩ <;> simp [Bool.and_comm]

/-- How a new reference lies inside a reference or slice it is made through: below the place,
at an element of it, or at the place itself with a run inside the slice's. This is proof-only
evidence. -/
inductive Within (X Y : Span) : Prop
  /-- below the place, at one of its elements -/
  | below (j : Nat) (u : List Nat) (hroot : X.path.root = Y.path.root)
      (hsel : X.path.sel = Y.path.sel ++ j :: u) (helem : Y.hasElem j = true)
  /-- at the place itself, with a run inside the slice's when it is a slice -/
  | whole (hroot : X.path.root = Y.path.root) (hsel : X.path.sel = Y.path.sel)
      (hrun : Y.run = none ∨ ∃ s n s' n', Y.run = some (s, n) ∧ X.run = some (s', n') ∧
        s ≤ s' ∧ s' + n' ≤ s + n)

theorem Within.root {X Y : Span} (h : Within X Y) : X.path.root = Y.path.root := by
  cases h <;> assumption

theorem Within.prefix {X Y : Span} (h : Within X Y) : Y.path.sel <+: X.path.sel := by
  cases h with
  | below j u _ hsel _ => exact ⟨j :: u, hsel.symm⟩
  | whole _ hsel _ => rw [hsel]; exact List.prefix_refl _

/-- A span that touches an element of a span touches the span at its path. -/
theorem touchAtPath_of_elem {a Y : Span} {j : Nat} (ha : a.hasElem j = true)
    (hy : Y.hasElem j = true) : a.touchAtPath Y = true := by
  unfold Span.hasElem at ha hy
  unfold Span.touchAtPath
  rcases hr : a.run with _ | ⟨t, k⟩ <;> rcases hs : Y.run with _ | ⟨s, n⟩ <;> simp_all <;> omega

/-- A span that touches a slice, at its path or below it, touches every slice around it. -/
theorem touchTail_within {a X Y : Span} {t : List Nat} (hrun : Y.run = none ∨ ∃ s n s' n',
    Y.run = some (s, n) ∧ X.run = some (s', n') ∧ s ≤ s' ∧ s' + n' ≤ s + n) :
    (X.touchTail a t = true → Y.touchTail a t = true) ∧
      (a.touchTail X t = true → a.touchTail Y t = true) := by
  rcases t with _ | ⟨j, t⟩ <;> rcases hrun with hy | ⟨s, n, s', n', hy, hx, h1, h2⟩ <;>
    rcases hr : a.run with _ | ⟨u, k⟩ <;>
    simp_all [Span.touchTail, Span.touchAtPath, Span.hasElem] <;> omega

/-- A span that touches a new reference inside a reference or slice touches the reference or
slice. -/
theorem touches_within {a X Y : Span} (hw : Within X Y) (h : a.touches X = true) :
    a.touches Y = true := by
  obtain ⟨hr, h⟩ := Span.touches_iff.mp h
  refine Span.touches_iff.mpr ⟨hr.trans hw.root, ?_⟩
  cases hw with
  | below j u hroot hsel helem =>
    rw [hsel] at h
    rcases h with ⟨t, ht, hb⟩ | ⟨t, ht, hb⟩
    · rcases List.append_eq_append_iff.mp ht with ⟨c, hc, hct⟩ | ⟨m, hm, htm⟩
      · -- `a` is at the place or below it
        refine .inr ⟨c, hc, ?_⟩
        rcases c with _ | ⟨j', c⟩ <;> simp at hct
        · subst hct; rw [Span.touchTail, Span.touchAtPath_comm]; exact touchAtPath_of_elem hb helem
        · rw [Span.touchTail, ← hct.1]; exact helem
      · -- `a` is above the place
        refine .inl ⟨m, hm, ?_⟩
        rcases m with _ | ⟨j', m⟩
        · simp at htm; subst htm; exact touchAtPath_of_elem hb helem
        · subst htm; exact hb
    · exact .inr ⟨j :: u ++ t, by simp [ht], helem⟩
  | whole hroot hsel hrun =>
    rw [hsel] at h
    exact h.imp (fun ⟨t, ht, hb⟩ => ⟨t, ht, (touchTail_within hrun).2 hb⟩)
      (fun ⟨t, ht, hb⟩ => ⟨t, ht, (touchTail_within hrun).1 hb⟩)

/-- Two spans that touch have one root and comparable selectors. -/
theorem touches_comparable {a b : Span} (h : a.touches b = true) :
    a.path.root = b.path.root ∧ Comparable a.path.sel b.path.sel := by
  simp only [Span.touches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix] at h
  exact ⟨h.1, h.2.imp (·.1) (·.1)⟩

/-! ## Places reached through a reference -/

/-- How the checker's steps after a variable's slot give a path through the reference or slice
`x` that the slot holds: they stop at the slot, whose reference is the path's, or dereference `x`
or index the slice, and then give the rest of the path exactly. This is proof-only evidence. -/
inductive TailExact (x : Held) (path : Path) : List Step → Prop
  /-- the steps stop at the slot -/
  | copy (hsel : path.sel = x.span.path.sel) : TailExact x path []
  /-- the steps dereference the reference -/
  | deref {rest : List Step} (hrun : x.span.run = none)
      (hexact : Exact rest (path.sel.drop x.span.path.sel.length)) :
      TailExact x path (.deref :: rest)
  /-- the steps index the slice -/
  | index {a : Atom} {rest : List Step} {start len i : Nat} {sel : List Nat}
      (hrun : x.span.run = some (start, len)) (hlt : i < len)
      (hdrop : path.sel.drop x.span.path.sel.length = (start + i) :: sel)
      (hmay : indexMay a start (start + i) = true) (hexact : Exact rest sel) :
      TailExact x path (.index a :: rest)

/-- How a place's steps from a variable give its path through the reference or slice `x` that
one of the variable's slots holds. This is proof-only evidence. -/
structure ExactVia (x : Held) (steps : List Step) (path : Path) : Prop where
  /-- the path is in the cell `x` points into -/
  root : path.root = x.span.path.root
  /-- the path is below `x`'s -/
  below : x.span.path.sel <+: path.sel
  /-- the steps select `x`'s slot and then give the rest of the path -/
  tail : ∃ t, afterSlot x.sel steps = some t ∧ TailExact x path t

/-- A place's steps that give its path through a reference reach it through that reference. -/
theorem reachesVia_of_exactVia {x : Held} {steps : List Step} {path : Path}
    (h : ExactVia x steps path) : reachesVia x steps path = true := by
  obtain ⟨t, ht, hte⟩ := h.tail
  simp only [reachesVia, h.root, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    List.isPrefixOf_iff_prefix, ht]
  refine ⟨h.below, ?_⟩
  cases hte with
  | copy => simp
  | deref hrun hexact => simp [hrun, hexact.1]
  | index hrun _ hdrop hmay hexact => simp [hrun, hdrop, hmay, hexact.1]

/-- A loan that reaches a path through a reference reaches every path below it. -/
theorem reachesVia_extend {y : Held} {L : List Step} {p p' : Path} (h : reachesVia y L p = true)
    (hroot : p'.root = p.root) (hp : p.sel <+: p'.sel) : reachesVia y L p' = true := by
  obtain ⟨t, ht⟩ := hp
  simp only [reachesVia, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h ⊢
  obtain ⟨⟨hr, hpre⟩, hm⟩ := h
  refine ⟨⟨hroot.trans hr, ht ▸ hpre.trans (List.prefix_append _ _)⟩, ?_⟩
  rw [← ht, List.drop_append_of_le_length hpre.length_le]
  split at hm
  · simp_all
  · simp_all [stepsMatch_append]
  · simp_all [stepsMatch_append]
  · cases hm

/-- Two lists of steps that both select one slot overlap when their steps after the slot do. -/
theorem overlap_afterSlot :
    ∀ {sel : List Nat} {A B tA tB : List Step}, afterSlot sel A = some tA →
      afterSlot sel B = some tB → overlap tA tB = true → overlap A B = true
  | [], _, _, _, _, hA, hB, h => by simp_all [afterSlot]
  | _ :: _, [], _, _, _, _, _, _ => by simp [overlap]
  | _ :: _, _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | k :: sel, .field j :: A, .field j' :: B, tA, tB, hA, hB, h => by
    simp only [afterSlot, beq_iff_eq] at hA hB
    split at hA <;> split at hB <;> try contradiction
    subst_vars
    simp [overlap_cons, stepMeet, overlap_afterSlot hA hB h]
  | _ :: _, .field _ :: _, .index _ :: _, _, _, _, hB, _
  | _ :: _, .field _ :: _, .deref :: _, _, _, _, hB, _ => by simp [afterSlot] at hB
  | _ :: _, .index _ :: _, _ :: _, _, _, hA, _, _
  | _ :: _, .deref :: _, _ :: _, _, _, hA, _, _ => by simp [afterSlot] at hA

theorem Comparable.drop {base a b : List Nat} (h : Comparable a b) (ha : base <+: a)
    (hb : base <+: b) : Comparable (a.drop base.length) (b.drop base.length) := by
  obtain ⟨ta, rfl⟩ := ha
  obtain ⟨tb, rfl⟩ := hb
  simp only [List.drop_left]
  exact h.imp (List.prefix_append_right_inj base).mp (List.prefix_append_right_inj base).mp

/-- A loan's steps that reach a path through a reference, and a place's steps that give a path
comparable to it through the same reference, overlap. -/
theorem overlap_via {x : Held} {L S : List Step} {y p : Path} (hy : reachesVia x L y = true)
    (hp : ExactVia x S p) (hc : Comparable y.sel p.sel) : overlap L S = true := by
  obtain ⟨tS, hS, hte⟩ := hp.tail
  simp only [reachesVia, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hy
  obtain ⟨⟨_, hpre⟩, hm⟩ := hy
  have hcd := hc.drop hpre hp.below
  split at hm
  · rename_i heq
    exact overlap_afterSlot heq hS (by simp [overlap])
  · rename_i rest heq hrun
    refine overlap_afterSlot heq hS ?_
    cases hte with
    | copy => exact overlap_nil_right _
    | deref _ hexact => simpa [overlap_cons, stepMeet] using overlap_exact hm hexact hcd
    | index hrun' => simp [hrun] at hrun'
  · rename_i a rest start len j sel heq hrun hsel
    refine overlap_afterSlot heq hS ?_
    simp only [Bool.and_eq_true] at hm
    cases hte with
    | copy => exact overlap_nil_right _
    | deref hrun' => simp [hrun] at hrun'
    | @index b _ _ _ _ _ hrun' _ hdrop hmay hexact =>
      simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      rw [hsel, hdrop] at hcd
      obtain ⟨rfl, hcd'⟩ := hcd.cons
      rw [overlap_cons, overlap_exact hm.2 hexact hcd', Bool.and_true]
      rcases a with _ | ⟨_, ia⟩ | _ <;> rcases b with _ | ⟨_, ib⟩ | _ <;>
        simp_all [indexMay, stepMeet]
  · cases hm

end Millipede.Borrow.NoAlias

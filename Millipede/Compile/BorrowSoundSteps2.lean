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
  cases s with
  | field k => simp [stepsMatch, stepMay]
  | index a => cases a <;> simp [stepsMatch, stepMay]
  | deref => simp [stepsMatch, stepMay]

theorem stepsMatch_nil_right (s : Step) (steps : List Step) : stepsMatch (s :: steps) [] = false := by
  cases s with
  | field k => simp [stepsMatch]
  | index a => cases a <;> simp [stepsMatch]
  | deref => simp [stepsMatch]

theorem overlap_cons (a b : Step) (as bs : List Step) :
    overlap (a :: as) (b :: bs) = (stepMeet a b && overlap as bs) := by
  cases a with
  | field k => cases b with
    | field l => simp [overlap, stepMeet]
    | index c => cases c <;> simp [overlap, stepMeet]
    | deref => simp [overlap, stepMeet]
  | index c => cases c <;> cases b <;> (try rename_i d; cases d) <;> simp [overlap, stepMeet]
  | deref => cases b <;> (try rename_i d; cases d) <;> simp [overlap, stepMeet]

theorem stepMeet_of_may {a b : Step} {j : Nat} (ha : stepMay a j = true) (hb : stepMay b j = true) :
    stepMeet a b = true := by
  cases a with
  | field k => cases b with
    | field l => simp_all [stepMay, stepMeet]
    | index c => cases c <;> simp_all [stepMay, stepMeet]
    | deref => simp [stepMay] at hb
  | index c => cases c <;> cases b <;> (try rename_i d; cases d) <;> simp_all [stepMay, stepMeet]
  | deref => simp [stepMay] at ha

/-! ## Steps and paths -/

/-- Steps that match a list of selectors match every longer one. -/
theorem stepsMatch_append : ∀ {steps : List Step} {sel : List Nat} (t : List Nat),
    stepsMatch steps sel = true → stepsMatch steps (sel ++ t) = true
  | [], _, _, _ => by simp [stepsMatch]
  | s :: steps, [], _, h => by simp [stepsMatch_nil_right] at h
  | s :: steps, j :: sel, t, h => by
    rw [stepsMatch_cons] at h
    rw [List.cons_append, stepsMatch_cons]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, stepsMatch_append t h.2⟩

/-- Steps that give a list of selectors exactly: each step matches its selector, one for one. -/
def Exact (steps : List Step) (sel : List Nat) : Prop :=
  stepsMatch steps sel = true ∧ steps.length = sel.length

theorem Exact.snoc {steps : List Step} {sel : List Nat} (h : Exact steps sel) {s : Step} {j : Nat}
    (hs : stepMay s j = true) : Exact (steps ++ [s]) (sel ++ [j]) := by
  obtain ⟨hm, hl⟩ := h
  refine ⟨?_, by simp [hl]⟩
  induction steps generalizing sel with
  | nil =>
    cases sel with
    | nil => simp [stepsMatch_cons, hs, stepsMatch]
    | cons _ _ => simp at hl
  | cons a steps ih =>
    cases sel with
    | nil => simp at hl
    | cons j' sel =>
      rw [stepsMatch_cons] at hm
      simp only [Bool.and_eq_true] at hm
      simp only [List.cons_append, stepsMatch_cons, Bool.and_eq_true]
      exact ⟨hm.1, ih hm.2 (by simpa using hl)⟩

/-- Whether one list of selectors is a prefix of the other. -/
def Comparable (a b : List Nat) : Prop := a <+: b ∨ b <+: a

theorem Comparable.cons {j j' : Nat} {a b : List Nat} (h : Comparable (j :: a) (j' :: b)) :
    j = j' ∧ Comparable a b := by
  rcases h with h | h
  · obtain ⟨t, ht⟩ := h
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨ht.1, .inl ⟨t, ht.2⟩⟩
  · obtain ⟨t, ht⟩ := h
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨ht.1.symm, .inr ⟨t, ht.2⟩⟩

/-- The steps of two places whose paths are comparable overlap, when the steps of one match its
path and the steps of the other give its path exactly. -/
theorem overlap_exact : ∀ {A B : List Step} {s1 s2 : List Nat}, stepsMatch A s1 = true →
    Exact B s2 → Comparable s1 s2 → overlap A B = true
  | [], _, _, _, _, _, _ => by simp [overlap]
  | _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | _ :: _, _ :: _, [], _, hA, _, _ => by simp [stepsMatch_nil_right] at hA
  | _ :: _, _ :: _, _ :: _, [], _, hB, _ => by simp [Exact] at hB
  | a :: A, b :: B, j1 :: s1, j2 :: s2, hA, hB, hc => by
    obtain ⟨hj, hc'⟩ := hc.cons
    subst hj
    rw [stepsMatch_cons, Bool.and_eq_true] at hA
    obtain ⟨hBm, hBl⟩ := hB
    rw [stepsMatch_cons, Bool.and_eq_true] at hBm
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
  have below : ∀ x y : Span, x.path.sel.isPrefixOf y.path.sel = true →
      (x.touchBelow y = true ↔ ∃ t, y.path.sel = x.path.sel ++ t ∧ x.touchTail y t = true) := by
    intro x y hp
    rw [List.isPrefixOf_iff_prefix] at hp
    obtain ⟨t, ht⟩ := hp
    have hd : y.path.sel.drop x.path.sel.length = t := by rw [← ht]; simp
    constructor
    · intro h
      refine ⟨t, ht.symm, ?_⟩
      unfold Span.touchBelow at h
      rw [hd] at h
      cases t <;> simpa [Span.touchTail] using h
    · rintro ⟨t', ht', h⟩
      have : t' = t := by rw [ht'] at ht; exact (List.append_cancel_left ht).symm
      subst this
      unfold Span.touchBelow
      rw [hd]
      cases t' <;> simpa [Span.touchTail] using h
  constructor
  · intro h
    simp only [Span.touches, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    rcases h with ⟨hr, (⟨hp, hb⟩ | ⟨hp, hb⟩)⟩
    · exact ⟨hr, .inl ((below _ _ hp).mp hb)⟩
    · exact ⟨hr, .inr ((below _ _ hp).mp hb)⟩
  · rintro ⟨hr, (⟨t, ht, hb⟩ | ⟨t, ht, hb⟩)⟩
    · have hp : a.path.sel.isPrefixOf b.path.sel = true := by
        rw [List.isPrefixOf_iff_prefix]; exact ⟨t, ht.symm⟩
      simp [Span.touches, hr, hp, (below _ _ hp).mpr ⟨t, ht, hb⟩]
    · have hp : b.path.sel.isPrefixOf a.path.sel = true := by
        rw [List.isPrefixOf_iff_prefix]; exact ⟨t, ht.symm⟩
      simp [Span.touches, hr, hp, (below _ _ hp).mpr ⟨t, ht, hb⟩]

theorem Span.touchAtPath_comm (a b : Span) : a.touchAtPath b = b.touchAtPath a := by
  unfold Span.touchAtPath
  cases ha : a.run <;> cases hb : b.run
  · rfl
  · rfl
  · rfl
  · rename_i x y
    obtain ⟨s, n⟩ := x
    obtain ⟨t, m⟩ := y
    simp [Bool.and_comm]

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

/-- A span that touches the place at the path of a slice inside another span touches that
span. -/
theorem touchAtPath_within {a X Y : Span} (hrun : Y.run = none ∨ ∃ s n s' n', Y.run = some (s, n) ∧
    X.run = some (s', n') ∧ s ≤ s' ∧ s' + n' ≤ s + n) (h : a.touchAtPath X = true) :
    a.touchAtPath Y = true := by
  rcases hrun with hy | ⟨s, n, s', n', hy, hx, h1, h2⟩
  · simp [Span.touchAtPath, hy]
  · unfold Span.touchAtPath at h ⊢
    rw [hy]
    rw [hx] at h
    cases ha : a.run with
    | none => rfl
    | some r =>
      obtain ⟨t, k⟩ := r
      rw [ha] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      omega

/-- A span that touches an element of a span touches the span at its path. -/
theorem touchAtPath_of_elem {a Y : Span} {j : Nat} (ha : a.hasElem j = true)
    (hy : Y.hasElem j = true) : a.touchAtPath Y = true := by
  unfold Span.hasElem at ha hy
  unfold Span.touchAtPath
  cases hr : a.run with
  | none => rfl
  | some r =>
    cases hs : Y.run with
    | none => rfl
    | some q =>
      obtain ⟨t, k⟩ := r
      obtain ⟨s, n⟩ := q
      rw [hr] at ha
      rw [hs] at hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hy ⊢
      omega

/-- A span that touches a new reference inside a reference or slice touches the reference or
slice. -/
theorem touches_within {a X Y : Span} (hw : Within X Y) (h : a.touches X = true) :
    a.touches Y = true := by
  obtain ⟨hr, h⟩ := Span.touches_iff.mp h
  apply Span.touches_iff.mpr
  refine ⟨hr.trans hw.root, ?_⟩
  cases hw with
  | below j u hroot hsel helem =>
    rcases h with ⟨t, ht, hb⟩ | ⟨t, ht, hb⟩
    · -- the new reference extends `a`
      rw [hsel] at ht
      rcases List.append_eq_append_iff.mp ht with ⟨c, hc, hct⟩ | ⟨m, hm, htm⟩
      · -- `a` is below the place or at it
        refine .inr ⟨c, hc, ?_⟩
        cases c with
        | nil =>
          simp only [List.nil_append] at hct
          subst hct
          rw [Span.touchTail, Span.touchAtPath_comm]
          exact touchAtPath_of_elem (by simpa [Span.touchTail] using hb) helem
        | cons j' c =>
          simp only [List.cons_append, List.cons.injEq] at hct
          rw [Span.touchTail, ← hct.1]
          exact helem
      · -- `a` is above the place
        refine .inl ⟨m, hm, ?_⟩
        cases m with
        | nil =>
          simp only [List.nil_append] at htm
          subst htm
          exact touchAtPath_of_elem (by simpa [Span.touchTail] using hb) helem
        | cons j' m =>
          subst htm
          simpa [Span.touchTail] using hb
    · -- `a` extends the new reference
      refine .inr ⟨j :: u ++ t, by rw [ht, hsel]; simp, ?_⟩
      simpa [Span.touchTail] using helem
  | whole hroot hsel hrun =>
    rcases h with ⟨t, ht, hb⟩ | ⟨t, ht, hb⟩
    · refine .inl ⟨t, by rw [← hsel, ht], ?_⟩
      cases t with
      | nil => exact touchAtPath_within hrun hb
      | cons j t =>
        simp only [Span.touchTail] at hb ⊢
        rcases hrun with hy | ⟨s, n, s', n', hy, hx, h1, h2⟩
        · simp [hy] at *
          exact hb
        · exact hb
    · refine .inr ⟨t, by rw [ht, hsel], ?_⟩
      cases t with
      | nil =>
        simp only [Span.touchTail] at hb ⊢
        rw [Span.touchAtPath_comm] at hb ⊢
        exact touchAtPath_within hrun hb
      | cons j t =>
        simp only [Span.touchTail] at hb ⊢
        rcases hrun with hy | ⟨s, n, s', n', hy, hx, h1, h2⟩
        · simp [Span.hasElem, hy]
        · unfold Span.hasElem at hb ⊢
          rw [hx] at hb
          rw [hy]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
          omega

/-- Two spans that touch have one root and comparable selectors. -/
theorem touches_comparable {a b : Span} (h : a.touches b = true) :
    a.path.root = b.path.root ∧ Comparable a.path.sel b.path.sel := by
  obtain ⟨hr, h⟩ := Span.touches_iff.mp h
  rcases h with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
  · exact ⟨hr, .inl ⟨t, ht.symm⟩⟩
  · exact ⟨hr, .inr ⟨t, ht.symm⟩⟩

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

theorem drop_prefix {base s : List Nat} (h : base <+: s) : base ++ s.drop base.length = s := by
  obtain ⟨t, rfl⟩ := h
  simp

/-- A place's steps that give its path through a reference reach it through that reference. -/
theorem reachesVia_of_exactVia {x : Held} {steps : List Step} {path : Path}
    (h : ExactVia x steps path) : reachesVia x steps path = true := by
  obtain ⟨t, ht, hte⟩ := h.tail
  unfold reachesVia
  simp only [h.root, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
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
  unfold reachesVia at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h ⊢
  obtain ⟨⟨hr, hpre⟩, hm⟩ := h
  have hpre' : y.span.path.sel <+: p'.sel := by rw [← ht]; exact hpre.trans (List.prefix_append _ _)
  have hdrop : p'.sel.drop y.span.path.sel.length =
      p.sel.drop y.span.path.sel.length ++ t := by
    rw [← ht, List.drop_append_of_le_length (List.IsPrefix.length_le hpre)]
  refine ⟨⟨hroot.trans hr, hpre'⟩, ?_⟩
  rw [hdrop]
  split at hm
  · rename_i _ _ _ heq
    simp [heq]
  · rename_i _ _ _ rest heq hrun
    simp only [heq, hrun]
    exact stepsMatch_append t hm
  · rename_i _ _ _ a rest start len j sel heq hrun hsel
    simp only [heq, hrun, hsel, List.cons_append, Bool.and_eq_true] at hm ⊢
    exact ⟨hm.1, stepsMatch_append t hm.2⟩
  · cases hm

/-- Two lists of steps that both select one slot overlap when their steps after the slot do. -/
theorem overlap_afterSlot :
    ∀ {sel : List Nat} {A B tA tB : List Step}, afterSlot sel A = some tA →
      afterSlot sel B = some tB → overlap tA tB = true → overlap A B = true
  | [], _, _, _, _, hA, hB, h => by
    simp only [afterSlot, Option.some.injEq] at hA hB
    subst hA hB
    exact h
  | _ :: _, [], _, _, _, _, _, _ => by simp [overlap]
  | _ :: _, _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | k :: sel, a :: A, b :: B, tA, tB, hA, hB, h => by
    cases a with
    | field j =>
      cases b with
      | field j' =>
        simp only [afterSlot] at hA hB
        split at hA <;> split at hB
        · rename_i h1 h2
          simp only [beq_iff_eq] at h1 h2
          subst h1 h2
          rw [overlap_cons]
          simp [stepMeet, overlap_afterSlot hA hB h]
        all_goals first | exact absurd hA (by simp) | exact absurd hB (by simp)
      | index _ | deref => simp [afterSlot] at hB
    | index _ | deref => simp [afterSlot] at hA

theorem Comparable.drop {base a b : List Nat} (h : Comparable a b) (ha : base <+: a)
    (hb : base <+: b) : Comparable (a.drop base.length) (b.drop base.length) := by
  obtain ⟨ta, rfl⟩ := ha
  obtain ⟨tb, rfl⟩ := hb
  simp only [List.drop_left]
  rcases h with h | h
  · exact .inl ((List.prefix_append_right_inj base).mp h)
  · exact .inr ((List.prefix_append_right_inj base).mp h)

/-- A loan's steps that reach a path through a reference, and a place's steps that give a path
comparable to it through the same reference, overlap. -/
theorem overlap_via {x : Held} {L S : List Step} {y p : Path} (hy : reachesVia x L y = true)
    (hp : ExactVia x S p) (hc : Comparable y.sel p.sel) : overlap L S = true := by
  obtain ⟨tS, hS, hte⟩ := hp.tail
  unfold reachesVia at hy
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hy
  obtain ⟨⟨_, hpre⟩, hm⟩ := hy
  have hcd := hc.drop hpre hp.below
  split at hm
  · rename_i _ _ _ heq
    exact overlap_afterSlot heq hS (by simp [overlap])
  · rename_i _ _ _ rest heq hrun
    refine overlap_afterSlot heq hS ?_
    cases hte with
    | copy => exact overlap_nil_right _
    | deref _ hexact =>
      rw [overlap_cons]
      simp only [stepMeet, Bool.true_and]
      exact overlap_exact hm hexact hcd
    | index hrun' => rw [hrun] at hrun'; cases hrun'
  · rename_i _ _ _ a rest start len j sel heq hrun hsel
    refine overlap_afterSlot heq hS ?_
    simp only [Bool.and_eq_true] at hm
    cases hte with
    | copy => exact overlap_nil_right _
    | deref hrun' => rw [hrun] at hrun'; cases hrun'
    | @index b _ _ _ _ _ hrun' _ hdrop hmay hexact =>
      rw [hrun] at hrun'
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      rw [hsel, hdrop] at hcd
      obtain ⟨hj, hcd'⟩ := hcd.cons
      subst hj
      rw [overlap_cons, overlap_exact hm.2 hexact hcd', Bool.and_true]
      cases a with
      | lit _ ia =>
        cases b with
        | lit _ ib => simp_all [indexMay, stepMeet]
        | _ => simp [stepMeet]
      | _ => cases b <;> simp [stepMeet]
  · cases hm

end Millipede.Borrow.NoAlias

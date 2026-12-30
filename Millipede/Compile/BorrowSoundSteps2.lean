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

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## One step -/

/-- Whether one of the checker's steps may select element or field `j`. -/
@[expose]
public def stepMay : Step → Nat → Bool
  | .field k, j => k == j
  | .index (.lit _ i), j => i == j
  | .index (.var _), _ | .index .unit, _ => true
  | .deref, _ => false

/-- Whether two of the checker's steps may select one element or field. -/
private def stepMeet : Step → Step → Bool
  | .field k, .field l => k == l
  | .index (.lit _ i), .index (.lit _ j) => i == j
  | _, _ => true

/-- `stepsMatch` on non-empty step and selector lists splits into `stepMay` and the tails. -/
private theorem stepsMatch_cons (s : Step) (steps : List Step) (j : Nat) (sel : List Nat) :
    stepsMatch (s :: steps) (j :: sel) = (stepMay s j && stepsMatch steps sel) := by
  rcases s with _ | ⟨_ | _ | _⟩ | _ <;> simp [stepsMatch, stepMay]

/-- Non-empty steps never match the empty selector list. -/
private theorem stepsMatch_nil_right (s : Step) (steps : List Step) :
    stepsMatch (s :: steps) [] = false := by rcases s with _ | ⟨_ | _ | _⟩ | _ <;> simp [stepsMatch]

/-- `overlap` on non-empty step lists splits into `stepMeet` and the tails. -/
private theorem overlap_cons (a b : Step) (as bs : List Step) :
    overlap (a :: as) (b :: bs) = (stepMeet a b && overlap as bs) := by
  rcases a with _ | ⟨_ | _ | _⟩ | _ <;> rcases b with _ | ⟨_ | _ | _⟩ | _ <;>
    simp [overlap, stepMeet]

/-- Two steps that can both select selector `j` satisfy `stepMeet`. -/
private theorem stepMeet_of_may {a b : Step} {j : Nat} (ha : stepMay a j = true)
    (hb : stepMay b j = true) : stepMeet a b = true := by
  rcases a with _ | ⟨_ | _ | _⟩ | _ <;> rcases b with _ | ⟨_ | _ | _⟩ | _ <;>
    simp_all [stepMay, stepMeet]

/-! ## Steps and paths -/

/-- Steps that match a list of selectors match every longer one. -/
public theorem stepsMatch_append :
    ∀ {steps : List Step} {sel : List Nat} (t : List Nat),
      stepsMatch steps sel = true → stepsMatch steps (sel ++ t) = true
  | [], _, _, _ => rfl
  | s :: steps, [], _, h => by simp [stepsMatch_nil_right] at h
  | s :: steps, j :: sel, t, h => by
    simp only [stepsMatch_cons, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, stepsMatch_append t h.2⟩

/-- Steps that give a list of selectors exactly: each step matches its selector, one for one. -/
@[expose]
public def Exact (steps : List Step) (sel : List Nat) : Prop :=
  stepsMatch steps sel = true ∧ steps.length = sel.length

/-- Appending one matching step and selector preserves `Exact`. -/
public theorem Exact.snoc :
    ∀ {steps : List Step} {sel : List Nat},
      Exact steps sel →
        ∀ {s : Step} {j : Nat}, stepMay s j = true → Exact (steps ++ [s]) (sel ++ [j])
  | [], [], _, _, _, hs => by simp [Exact, stepsMatch_cons, hs, stepsMatch]
  | _ :: _, _ :: _, ⟨hm, hl⟩, _, _, hs => by
    simp only [stepsMatch_cons, Bool.and_eq_true] at hm
    have hrest := Exact.snoc ⟨hm.2, by simpa using hl⟩ hs
    exact ⟨by simp [stepsMatch_cons, hm.1, hrest.1], by simpa using hrest.2⟩
  | [], _ :: _, ⟨_, hl⟩, _, _, _ | _ :: _, [], ⟨_, hl⟩, _, _, _ => by cases hl

/-- Whether one list of selectors is a prefix of the other. -/
@[expose]
public def Comparable (a b : List Nat) : Prop :=
  a <+: b ∨ b <+: a

/-- Two non-empty comparable selector lists have equal heads and comparable tails. -/
private theorem Comparable.cons {j j' : Nat} {a b : List Nat} (h : Comparable (j :: a) (j' :: b)) :
    j = j' ∧ Comparable a b := by rcases h with ⟨t, ⟨⟩⟩ | ⟨t, ⟨⟩⟩ <;> simp [Comparable]

/-- The steps of two places whose paths are comparable overlap, when the steps of one match its
path and the steps of the other give its path exactly. -/
public theorem overlap_exact :
    ∀ {A B : List Step} {s1 s2 : List Nat},
      stepsMatch A s1 = true → Exact B s2 → Comparable s1 s2 → overlap A B = true
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | _ :: _, _ :: _, [], _, hA, _, _ => by simp [stepsMatch_nil_right] at hA
  | _ :: _, _ :: _, _ :: _, [], _, hB, _ => by cases hB.2
  | a :: A, b :: B, _ :: _, _ :: _, hA, ⟨hBm, hBl⟩, hc => by
    obtain ⟨rfl, hc'⟩ := hc.cons
    simp only [stepsMatch_cons, Bool.and_eq_true] at hA hBm
    simp [overlap_cons, stepMeet_of_may hA.1 hBm.1,
      overlap_exact hA.2 ⟨hBm.2, by simpa using hBl⟩ hc']

/-! ## Spans -/

/-- The conditions of `Span.touches` for a span `b` whose path extends `a`'s by `t`. -/
private def Span.touchTail (a b : Span) : List Nat → Bool
  | [] => a.touchAtPath b
  | j :: _ => a.hasElem j

/-- Two spans touch when they have one root and one's path extends the other's by selectors
whose first is an element of the other, or their paths are equal and they touch there. -/
private theorem Span.touches_iff {a b : Span} :
    a.touches b = true ↔
      a.path.root = b.path.root ∧
        ((∃ t, b.path.sel = a.path.sel ++ t ∧ a.touchTail b t = true) ∨
          (∃ t, a.path.sel = b.path.sel ++ t ∧ b.touchTail a t = true)) := by
  have below :
    ∀ x y : Span,
      (x.path.sel.isPrefixOf y.path.sel && x.touchBelow y) = true ↔
        ∃ t, y.path.sel = x.path.sel ++ t ∧ x.touchTail y t = true :=
    fun x y => by
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, Span.touchBelow]
    refine
      ⟨fun ⟨⟨t, ht⟩, h⟩ => ⟨t, ht.symm, by cases t <;> simpa [← ht, Span.touchTail] using h⟩,
        fun ⟨t, ht, h⟩ => ⟨⟨t, ht.symm⟩, by cases t <;> simpa [ht, Span.touchTail] using h⟩⟩
  simp only [Span.touches, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, below]

/-- How a new reference lies inside a reference or slice it is made through: below the place,
at an element of it, or at the place itself with a run inside the slice's. This is proof-only
evidence. -/
public inductive Within (X Y : Span) : Prop
  /-- below the place, at one of its elements -/
  |
  below (j : Nat) (u : List Nat) (hroot : X.path.root = Y.path.root)
    (hsel : X.path.sel = Y.path.sel ++ j :: u) (helem : Y.hasElem j = true)
  /-- at the place itself, with a run inside the slice's when it is a slice -/
  |
  whole (hroot : X.path.root = Y.path.root) (hsel : X.path.sel = Y.path.sel)
    (hrun :
      Y.run = none ∨
        ∃ s n s' n', Y.run = some (s, n) ∧ X.run = some (s', n') ∧ s ≤ s' ∧ s' + n' ≤ s + n)

/-- A span that touches an element of a span touches the span at its path. -/
private theorem touchAtPath_of_elem {a Y : Span} {j : Nat} (ha : a.hasElem j = true)
    (hy : Y.hasElem j = true) : a.touchAtPath Y = true := by
  rcases hr : a.run with _ | ⟨t, k⟩ <;> rcases hs : Y.run with _ | ⟨s, n⟩ <;>
    simp_all [Span.hasElem, Span.touchAtPath] <;>
    omega

/-- A span that touches a slice, at its path or below it, touches every slice around it. -/
private theorem touchTail_within {a X Y : Span} {t : List Nat}
    (hrun :
      Y.run = none ∨
        ∃ s n s' n', Y.run = some (s, n) ∧ X.run = some (s', n') ∧ s ≤ s' ∧ s' + n' ≤ s + n) :
    (X.touchTail a t = true → Y.touchTail a t = true) ∧
      (a.touchTail X t = true → a.touchTail Y t = true) := by
  rcases t with _ | ⟨j, t⟩ <;> rcases hrun with hy | ⟨s, n, s', n', hy, hx, h1, h2⟩ <;>
    rcases hr : a.run with _ | ⟨u, k⟩ <;>
    simp_all [Span.touchTail, Span.touchAtPath, Span.hasElem] <;>
    omega

/-- A span that touches a new reference inside a reference or slice touches the reference or
slice. -/
public theorem touches_within {a X Y : Span} (hw : Within X Y) (h : a.touches X = true) :
    a.touches Y = true := by
  obtain ⟨hr, h⟩ := Span.touches_iff.mp h
  refine Span.touches_iff.mpr ⟨hr.trans (by cases hw <;> assumption), ?_⟩
  cases hw with
  | below j u _ hsel helem =>
    rw [hsel] at h
    rcases h with ⟨t, ht, hb⟩ | ⟨t, ht, hb⟩
    · rcases List.append_eq_append_iff.mp ht with ⟨c, hc, hct⟩ | ⟨m, hm, htm⟩
      · refine .inr ⟨c, hc, ?_⟩
        rcases c with _ | ⟨_, c⟩ <;> simp at hct
        · subst hct
          exact touchAtPath_of_elem helem hb
        · simpa [Span.touchTail, ← hct.1] using helem
      · refine .inl ⟨m, hm, ?_⟩
        rcases m with _ | ⟨_, m⟩
        · simp at htm
          subst htm
          exact touchAtPath_of_elem hb helem
        · subst htm
          exact hb
    · exact .inr ⟨j :: u ++ t, by simp [ht], helem⟩
  | whole _ hsel hrun =>
    rw [hsel] at h
    exact
      h.imp (fun ⟨t, ht, hb⟩ => ⟨t, ht, (touchTail_within hrun).2 hb⟩) fun ⟨t, ht, hb⟩ =>
        ⟨t, ht, (touchTail_within hrun).1 hb⟩

/-- Two spans that touch have one root and comparable selectors. -/
public theorem touches_comparable {a b : Span} (h : a.touches b = true) :
    a.path.root = b.path.root ∧ Comparable a.path.sel b.path.sel := by
  simp only [Span.touches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix] at h
  exact ⟨h.1, h.2.imp (·.1) (·.1)⟩

/-! ## Places reached through a reference -/

/-- How the checker's steps after a variable's slot give a path through the reference or slice
`x` that the slot holds: they stop at the slot, whose reference is the path's, or dereference `x`
or index the slice, and then give the rest of the path exactly. This is proof-only evidence. -/
public inductive TailExact (x : Held) (path : Path) : List Step → Prop
  /-- the steps stop at the slot -/
  | copy : TailExact x path []
  /-- the steps dereference the reference -/
  |
  deref {rest : List Step} (hrun : x.span.run = none)
    (hexact : Exact rest (path.sel.drop x.span.path.sel.length)) : TailExact x path (.deref :: rest)
  /-- the steps index the slice -/
  |
  index {a : Atom} {rest : List Step} {start len i : Nat} {sel : List Nat}
    (hrun : x.span.run = some (start, len)) (hlt : i < len)
    (hdrop : path.sel.drop x.span.path.sel.length = (start + i) :: sel)
    (hmay : indexMay a start (start + i) = true) (hexact : Exact rest sel) :
    TailExact x path (.index a :: rest)

/-- How a place's steps from a variable give its path through the reference or slice `x` that
one of the variable's slots holds. This is proof-only evidence. -/
public structure ExactVia (x : Held) (steps : List Step) (path : Path) : Prop where
  /-- the path is in the cell `x` points into -/
  root : path.root = x.span.path.root
  /-- the path is below `x`'s -/
  below : x.span.path.sel <+: path.sel
  /-- the steps select `x`'s slot and then give the rest of the path -/
  tail : ∃ t, afterSlot x.sel steps = some t ∧ TailExact x path t

/-- A place's steps that give its path through a reference reach it through that reference. -/
public theorem reachesVia_of_exactVia {x : Held} {steps : List Step} {path : Path}
    (h : ExactVia x steps path) : reachesVia x steps path = true := by
  obtain ⟨t, ht, hte⟩ := h.tail
  simp only [reachesVia, h.root, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    List.isPrefixOf_iff_prefix, ht]
  refine ⟨h.below, ?_⟩
  cases hte <;> simp_all [Exact]

/-- Steps longer than a slot's selectors that select the slot go on after it, and go on by more
when more steps follow. -/
private theorem afterSlot_long :
    ∀ {sel : List Nat} {steps t : List Step},
      afterSlot sel steps = some t →
        sel.length < steps.length →
        t ≠ [] ∧ ∀ more, afterSlot sel (steps ++ more) = some (t ++ more)
  | [], _, _, h, hl => by
    cases h
    exact ⟨List.ne_nil_of_length_pos hl, fun _ => rfl⟩
  | _ :: _, [], _, _, hl => by simp at hl
  | _ :: _, s :: _, _, h, hl => by
    cases s <;> simp only [afterSlot, List.cons_append] at h ⊢ <;> try contradiction
    split at h <;> simp_all
    exact afterSlot_long h (by simpa using hl)

/-- The steps that select a slot field by field, and then go on, go on after the slot. -/
public theorem afterSlot_map (t : List Step) :
    ∀ sel : List Nat, afterSlot sel (sel.map .field ++ t) = some t
  | [] => rfl
  | k :: sel => by simp [afterSlot, afterSlot_map t sel]

/-- A checker step paired with a runtime selector it may match. This is a mix of data and proof
evidence. -/
public structure StepEdge where
  /-- the checker step -/
  step : Step
  /-- the runtime selector -/
  sel : Nat
  /-- `step` may select `sel` -/
  may : stepMay step sel = true

/-- A path reached through a reference by a dereference or an index lies inside the reference. -/
public theorem within_of_exactVia {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : x.sel.length < steps.length) (run : Option (Nat × Nat)) : Within ⟨p, run⟩ x.span := by
  obtain ⟨t, ht, hte⟩ := h.tail
  obtain ⟨u, hu⟩ := h.below
  cases hte with
  | copy => exact absurd rfl (afterSlot_long ht hnc).1
  | deref hrun _ =>
    cases u with
    | nil => exact .whole h.root (by simpa using hu.symm) (.inl hrun)
    | cons j u => exact .below j u h.root hu.symm (by simp [Span.hasElem, hrun])
  | index hrun _ hd _ _ =>
    rw [← hu, List.drop_left] at hd
    subst hd
    exact .below _ _ h.root hu.symm (by grind [Span.hasElem])

/-- Appending one matching step and selector past a slot preserves `ExactVia`. -/
public theorem ExactVia.snoc {x : Held} {steps : List Step} {p : Path} {e : StepEdge}
    (h : ExactVia x steps p) (hnc : x.sel.length < steps.length) :
    ExactVia x (steps ++ [e.step]) ⟨p.root, p.sel ++ [e.sel]⟩ := by
  obtain ⟨t, ht, hte⟩ := h.tail
  have hdrop := List.drop_append_of_le_length (l₂ := [e.sel]) h.below.length_le
  refine ⟨h.root, h.below.trans (List.prefix_append _ _), _, (afterSlot_long ht hnc).2 _, ?_⟩
  cases hte with
  | copy => exact absurd rfl (afterSlot_long ht hnc).1
  | deref hrun hex => exact .deref hrun (by simpa [hdrop] using hex.snoc e.may)
  | index hrun hlt hd hmay hex => exact .index hrun hlt (by simp [hdrop, hd]) hmay (hex.snoc e.may)

/-- A loan that reaches a path through a reference reaches every path below it. -/
public theorem reachesVia_extend {y : Held} {L : List Step} {p p' : Path}
    (h : reachesVia y L p = true) (hroot : p'.root = p.root) (hp : p.sel <+: p'.sel) :
    reachesVia y L p' = true := by
  obtain ⟨t, ht⟩ := hp
  simp only [reachesVia, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h ⊢
  obtain ⟨⟨hr, hpre⟩, hm⟩ := h
  refine ⟨⟨hroot.trans hr, by simpa [← ht] using hpre.trans (List.prefix_append _ _)⟩, ?_⟩
  rw [← ht, List.drop_append_of_le_length hpre.length_le]
  split at hm <;> simp_all [stepsMatch_append]

/-- Two lists of steps that both select one slot overlap when their steps after the slot do. -/
private theorem overlap_afterSlot :
    ∀ {sel : List Nat} {A B tA tB : List Step},
      afterSlot sel A = some tA →
        afterSlot sel B = some tB → overlap tA tB = true → overlap A B = true
  | [], _, _, _, _, hA, hB, h => by grind [afterSlot]
  | _ :: _, [], B, _, _, _, _, _ => by cases B <;> rfl
  | _ :: _, _ :: _, [], _, _, _, _, _ => overlap_nil_right _
  | k :: sel, .field j :: A, .field j' :: B, _, _, hA, hB, h => by
    simp only [afterSlot, beq_iff_eq] at hA hB
    split at hA <;> split at hB <;> try contradiction
    subst_vars
    simp [overlap_cons, stepMeet, overlap_afterSlot hA hB h]
  | _ :: _, .field _ :: _, .index _ :: _, _, _, _, hB, _ | _ :: _, .field _ :: _, .deref :: _, _, _,
    _, hB, _ => by cases hB
  | _ :: _, .index _ :: _, _, _, _, hA, _, _ | _ :: _, .deref :: _, _, _, _, hA, _, _ => by cases hA

/-- Dropping a common prefix from two comparable selector lists leaves comparable tails. -/
private theorem Comparable.drop {base a b : List Nat} (h : Comparable a b) (ha : base <+: a)
    (hb : base <+: b) : Comparable (a.drop base.length) (b.drop base.length) := by
  obtain ⟨ta, rfl⟩ := ha
  obtain ⟨tb, rfl⟩ := hb
  simp only [List.drop_left]
  exact h.imp (List.prefix_append_right_inj base).mp (List.prefix_append_right_inj base).mp

/-- A loan's steps that reach a path through a reference, and a place's steps that give a path
comparable to it through the same reference, overlap. -/
public theorem overlap_via {x : Held} {L S : List Step} {y p : Path} (hy : reachesVia x L y = true)
    (hp : ExactVia x S p) (hc : Comparable y.sel p.sel) : overlap L S = true := by
  obtain ⟨tS, hS, hte⟩ := hp.tail
  simp only [reachesVia, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hy
  obtain ⟨⟨_, hpre⟩, hm⟩ := hy
  have hcd := hc.drop hpre hp.below
  split at hm <;> try contradiction
  · exact overlap_afterSlot ‹_› hS (by simp [overlap])
  · refine overlap_afterSlot ‹_› hS ?_
    cases hte with
    | copy => exact overlap_nil_right _
    | deref _ hexact => simpa [overlap_cons, stepMeet] using overlap_exact hm hexact hcd
    | index hrun' => simp_all
  · rename_i a _rest _start _len _j _sel heq hrun hsel
    refine overlap_afterSlot heq hS ?_
    simp only [Bool.and_eq_true] at hm
    cases hte with
    | copy => exact overlap_nil_right _
    | deref hrun' => simp_all
    | @index b restB startB lenB iB selB hrun' _ hdrop hmay
      hexact =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrun.symm.trans hrun'))
      rw [hsel, hdrop] at hcd
      obtain ⟨rfl, hcd'⟩ := hcd.cons
      rw [overlap_cons, overlap_exact hm.2 hexact hcd', Bool.and_true]
      rcases a with _ | ⟨_, _⟩ | _ <;> rcases b with _ | ⟨_, _⟩ | _ <;>
        simp_all [indexMay, stepMeet]

end Millipede.Borrow.NoAlias

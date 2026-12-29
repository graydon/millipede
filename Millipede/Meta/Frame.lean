module

public import Millipede.Meta.Guard

/-!
# Lenses, independence, and $O(1)$ frame rules

A `Lens S A` pairs a getter and setter on a state `S` with the three lens laws. A predicate
`Independent I L` holds when `L.set` leaves `I` unchanged, and `DisjointLens L M` holds when two
lenses commute and neither's setter changes the other's getter. When a function `f` satisfies
`Modifies f L`, every invariant `I` that is `Independent` of `L` is preserved across `f` by
`frame_keeps` and `frame_triple` in $O(1)$ without inspecting untouched fields of `S`.
-/

namespace Millipede

/-- A lawful lens focusing on a part `A` of a state `S`. -/
public structure Lens (S A : Type) where
  /-- Read the focused part from `S`. -/
  get : S → A
  /-- Replace the focused part in `S`. -/
  set : S → A → S
  /-- Reading after writing returns the written value. -/
  get_set : ∀ s v, get (set s v) = v
  /-- Writing back the current value leaves the state unchanged. -/
  set_get : ∀ s, set s (get s) = s
  /-- Writing twice keeps only the second value. -/
  set_set : ∀ s u v, set (set s u) v = set s v

attribute [simp, grind =] Lens.get_set Lens.set_get Lens.set_set

namespace Lens

/-- Apply a pure function to the focused part of `s`. -/
@[expose]
public def modify {S A : Type} (L : Lens S A) (f : A → A) (s : S) : S :=
  L.set s (f (L.get s))

/-- The identity lens on `S`. -/
@[expose]
public def id (S : Type) : Lens S S where
  get s := s
  set _ v := v
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Compose an outer lens `S → A` with an inner lens `A → B`. -/
@[expose]
public def comp {S A B : Type} (outer : Lens S A) (inner : Lens A B) : Lens S B where
  get s := inner.get (outer.get s)
  set s b := outer.set s (inner.set (outer.get s) b)
  get_set s b := by simp
  set_get s := by simp
  set_set s u v := by simp

/-- Focus on the first component of a pair. -/
@[expose]
public def prodFst (A B : Type) : Lens (A × B) A where
  get p := p.1
  set p a := (a, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Focus on the second component of a pair. -/
@[expose]
public def prodSnd (A B : Type) : Lens (A × B) B where
  get p := p.2
  set p b := (p.1, b)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

end Lens

/-- Two lenses `L` and `M` on `S` are disjoint when each setter preserves the other's getter and
their setters commute. -/
public structure DisjointLens {S A B : Type} (L : Lens S A) (M : Lens S B) : Prop where
  /-- Writing through `L` leaves `M.get` unchanged. -/
  get_set_left : ∀ s v, M.get (L.set s v) = M.get s
  /-- Writing through `M` leaves `L.get` unchanged. -/
  get_set_right : ∀ s w, L.get (M.set s w) = L.get s
  /-- Writes through `L` and `M` commute. -/
  set_comm : ∀ s v w, L.set (M.set s w) v = M.set (L.set s v) w

namespace DisjointLens

/-- Disjointness is symmetric. -/
public theorem symm {S A B : Type} {L : Lens S A} {M : Lens S B} (h : DisjointLens L M) :
    DisjointLens M L
    where
  get_set_left := h.get_set_right
  get_set_right := h.get_set_left
  set_comm s v w := (h.set_comm s w v).symm

/-- Refining a disjoint lens on the left preserves disjointness. -/
public theorem comp_left {S A B C : Type} {L : Lens S A} {M : Lens S B} (h : DisjointLens L M)
    (inner : Lens A C) : DisjointLens (L.comp inner) M
    where
  get_set_left s v := h.get_set_left s _
  get_set_right s w := by simp [Lens.comp, h.get_set_right]
  set_comm s v w := by
    simp only [Lens.comp]
    rw [h.get_set_right, h.set_comm]

/-- Refining a disjoint lens on the right preserves disjointness. -/
public theorem comp_right {S A B C : Type} {L : Lens S A} {M : Lens S B} (h : DisjointLens L M)
    (inner : Lens B C) : DisjointLens L (M.comp inner) :=
  (h.symm.comp_left inner).symm

/-- The two projections of a product are disjoint. -/
public theorem prod (A B : Type) : DisjointLens (Lens.prodFst A B) (Lens.prodSnd A B) where
  get_set_left _ _ := rfl
  get_set_right _ _ := rfl
  set_comm _ _ _ := rfl

end DisjointLens

/-- A predicate `I : S → Prop` is independent of lens `L` when `L.set` never changes its truth
value. -/
@[expose]
public def Independent {S A : Type} (I : S → Prop) (L : Lens S A) : Prop :=
  ∀ s v, I (L.set s v) ↔ I s

namespace Independent

/-- Constant predicates are independent of every lens. -/
public theorem const {S A : Type} (P : Prop) (L : Lens S A) : Independent (fun _ => P) L :=
  fun _ _ => Iff.rfl

/-- Conjunction preserves independence. -/
public theorem and {S A : Type} {I J : S → Prop} {L : Lens S A} (hI : Independent I L)
    (hJ : Independent J L) : Independent (fun s => I s ∧ J s) L := fun s v =>
  and_congr (hI s v) (hJ s v)

/-- Disjunction preserves independence. -/
public theorem or {S A : Type} {I J : S → Prop} {L : Lens S A} (hI : Independent I L)
    (hJ : Independent J L) : Independent (fun s => I s ∨ J s) L := fun s v =>
  or_congr (hI s v) (hJ s v)

/-- Negation preserves independence. -/
public theorem not {S A : Type} {I : S → Prop} {L : Lens S A} (hI : Independent I L) :
    Independent (fun s => ¬I s) L := fun s v => not_congr (hI s v)

/-- Implication preserves independence. -/
public theorem imp {S A : Type} {I J : S → Prop} {L : Lens S A} (hI : Independent I L)
    (hJ : Independent J L) : Independent (fun s => I s → J s) L := fun s v =>
  imp_congr (hI s v) (hJ s v)

/-- Universal quantification preserves independence. -/
public theorem «forall» {S A ι : Type} {I : ι → S → Prop} {L : Lens S A}
    (hI : ∀ i, Independent (I i) L) : Independent (fun s => ∀ i, I i s) L := fun s v =>
  forall_congr' fun i => hI i s v

/-- Any predicate depending only on a lens `M` disjoint from `L` is independent of `L`. -/
public theorem of_disjoint {S A B : Type} {L : Lens S A} {M : Lens S B} (h : DisjointLens L M)
    (P : B → Prop) : Independent (fun s => P (M.get s)) L := fun s v => by
  dsimp only
  rw [h.get_set_left]

/-- Independence is preserved when narrowing a lens by composition. -/
public theorem of_comp {S A B : Type} {I : S → Prop} {outer : Lens S A} (inner : Lens A B)
    (hI : Independent I outer) : Independent I (outer.comp inner) := fun s _ => hI s _

end Independent

/-- A pure stateful computation `f` mutates at most the part focused by `L`. -/
@[expose]
public def Modifies {S A R : Type} (f : S → Option (R × S)) (L : Lens S A) : Prop :=
  ∀ s r s', f s = some (r, s') → ∃ v, s' = L.set s v

/-- An effectful stateful computation `f` mutates at most the part focused by `L`. -/
@[expose]
public def ModifiesFx {S A R : Type} (f : World → S → Option (R × S × World)) (L : Lens S A) :
    Prop :=
  ∀ w s r s' w', f w s = some (r, s', w') → ∃ v, s' = L.set s v

namespace Modifies

/-- A `Modifies` witness implies that the output state equals `L.set s (L.get s')`. -/
-- readability-allow: binders (public dot-notation method on Modifies)
public theorem eq_set {S A R : Type} {f : S → Option (R × S)} {L : Lens S A} (h : Modifies f L)
    {s s' : S} {r : R} (hf : f s = some (r, s')) : s' = L.set s (L.get s') := by
  obtain ⟨v, rfl⟩ := h s r s' hf
  rw [L.get_set]

/-- Narrowing the lens weakens `Modifies` to the outer lens. -/
public theorem of_comp {S A B R : Type} {f : S → Option (R × S)} {outer : Lens S A}
    {inner : Lens A B} (h : Modifies f (outer.comp inner)) : Modifies f outer := by
  intro s r s' hf
  obtain ⟨v, rfl⟩ := h s r s' hf
  exact ⟨_, rfl⟩

/-- Any lens disjoint from `L` has its getter preserved by `f`. -/
-- readability-allow: binders (public dot-notation method on Modifies with DisjointLens)
public theorem preserves {S A B R : Type} {f : S → Option (R × S)} {L : Lens S A} {M : Lens S B}
    (hmod : Modifies f L) (hdisj : DisjointLens L M) {s s' : S} {r : R} (hf : f s = some (r, s')) :
    M.get s' = M.get s := by
  obtain ⟨v, rfl⟩ := hmod s r s' hf
  exact hdisj.get_set_left s v

end Modifies

/-- $O(1)$ frame preservation: any invariant `I` independent of `L` is preserved by any pure
computation `f` whose footprint is `L`. -/
public theorem frame_keeps {S A R : Type} {f : S → Option (R × S)} {L : Lens S A} {I : S → Prop}
    (hmod : Modifies f L) (hI : Independent I L) : ∀ s r s', f s = some (r, s') → I s → I s' := by
  intro s r s' hf hs
  obtain ⟨v, rfl⟩ := hmod s r s' hf
  exact (hI s v).mpr hs

open Std.WP in
/-- $O(1)$ total-correctness frame rule: conjoin any `L`-independent invariant `I` to both the
precondition and postcondition of a `Std.WP.Triple` whose computation modifies only `L`. -/
-- readability-allow: binders (public frame rule consumed by MetaFrame.lean with named P/Q args)
public theorem frame_triple {S A R : Type} {f : S → Option (R × S)} {L : Lens S A} {P : S → Prop}
    {Q : S → R → S → Prop} {I : S → Prop} (hmod : Modifies f L) (hI : Independent I L)
    (ht : ∀ s, Triple (f s) (P s) (fun r => Q s r.1 r.2) Lean.Order.bot) :
    ∀ s, Triple (f s) (P s ∧ I s) (fun r => Q s r.1 r.2 ∧ I r.2) Lean.Order.bot := by
  intro s
  constructor
  intro ⟨hp, hi⟩
  obtain ⟨rs, hfs, hq⟩ := Triple.option_some (ht s) hp
  rw [hfs]
  exact ⟨hq, frame_keeps hmod hI s rs.1 rs.2 hfs hi⟩

open Std.WP in
/-- $O(1)$ partial-correctness frame rule for `Std.WP.Triple` with trivial exception postcondition. -/
-- readability-allow: binders (public partial-correctness frame rule symmetric with frame_triple)
public theorem frame_triple_partial {S A R : Type} {f : S → Option (R × S)} {L : Lens S A}
    {P : S → Prop} {Q : S → R → S → Prop} {I : S → Prop} (hmod : Modifies f L)
    (hI : Independent I L) (ht : ∀ s, Triple (f s) (P s) (fun r => Q s r.1 r.2) (fun _ => True)) :
    ∀ s, Triple (f s) (P s ∧ I s) (fun r => Q s r.1 r.2 ∧ I r.2) (fun _ => True) := by
  intro s
  constructor
  intro ⟨hp, hi⟩
  have hwp := (ht s).le_wp hp
  cases hfs : f s with
  | none => trivial
  | some rs =>
    rw [hfs] at hwp
    exact ⟨hwp, frame_keeps hmod hI s rs.1 rs.2 hfs hi⟩

/-- $O(1)$ frame preservation for an effectful computation `f` whose footprint is `L`. -/
public theorem frame_keeps_fx {S A R : Type} {f : World → S → Option (R × S × World)} {L : Lens S A}
    {I : S → Prop} (hmod : ModifiesFx f L) (hI : Independent I L) :
    ∀ w s r s' w', f w s = some (r, s', w') → I s → I s' := by
  intro w s r s' w' hf hs
  obtain ⟨v, rfl⟩ := hmod w s r s' w' hf
  exact (hI s v).mpr hs

open Std.WP in
/-- $O(1)$ total-correctness frame rule for an effectful `Std.WP.Triple` whose computation
modifies only `L`. -/
-- readability-allow: binders (public effectful frame rule symmetric with frame_triple)
public theorem frame_triple_fx {S A R : Type} {f : World → S → Option (R × S × World)}
    {L : Lens S A} {P : World → S → Prop} {Q : World → S → R → S → World → Prop} {I : S → Prop}
    (hmod : ModifiesFx f L) (hI : Independent I L)
    (ht : ∀ w s, Triple (f w s) (P w s) (fun r => Q w s r.1 r.2.1 r.2.2) Lean.Order.bot) :
    ∀ w s,
      Triple (f w s) (P w s ∧ I s) (fun r => Q w s r.1 r.2.1 r.2.2 ∧ I r.2.1) Lean.Order.bot := by
  intro w s
  constructor
  intro ⟨hp, hi⟩
  obtain ⟨res, hfs, hq⟩ := Triple.option_some (ht w s) hp
  rw [hfs]
  exact ⟨hq, frame_keeps_fx hmod hI w s res.1 res.2.1 res.2.2 hfs hi⟩

/-- Carry an `L`-independent invariant across any number of pure reactor `Steps`. -/
-- readability-allow: binders (public dot-notation method on Steps consumed by MetaFrame.lean)
public theorem Steps.frame {S A : Type} {step : S → Option (Unit × S)} {L : Lens S A} {I : S → Prop}
    (hmod : Modifies step L) (hI : Independent I L) {a b : S} (h : Steps step a b) (ha : I a) :
    I b := by
  induction h with
  | refl => exact ha
  | tail _ s ih => exact frame_keeps hmod hI _ _ _ s ih

/-- Carry an `L`-independent invariant across any number of effectful reactor `Runs`. -/
-- readability-allow: binders (public dot-notation method on Runs symmetric with Steps.frame)
public theorem Runs.frame {S A : Type} {step : World → S → Option (Unit × S × World)}
    {ready : S → Prop} {L : Lens S A} {I : S → Prop} (hmod : ModifiesFx step L)
    (hI : Independent I L) {a b : S × World} (h : Runs step ready a b) (ha : I a.1) : I b.1 := by
  induction h with
  | refl => exact ha
  | @tail b w r _ _ s ih => exact frame_keeps_fx hmod hI w b r.1 r.2.1 r.2.2 s ih

end Millipede

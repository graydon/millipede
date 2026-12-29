module

public import Millipede.Meta.Guard
public import Millipede.Meta.LoopInvariant

/-!
# Facts carried across joins and loops of effectful functions

The automation of `mp def` proves an effectful function's specification and its `f.keeps` with
`vcgen`, which reads each `if` that rejoins and each loop through a fact that the code after it
relies on. A structure that holds a `usize` must fit the callee's signature when it is passed to
an effectful call, and the automation knows that of a value only when an earlier effectful call
gave it back, as `Data.Admitted`. A join or a loop whose results are such values therefore carries
their admission, `Guard.Admits`, as part of its fact, so a call after the join or in the next
iteration may be passed them.

`Tracks` of the run's width says this of a state whose first part is the world, which is the state
of a loop that calls the world, so `Tracks.holds width` is the admission of the values such a loop
carries and says nothing of the state of any other loop. `bindJoin_world_tracks` reads a join that
calls the world in the proof of a specification, and `runWith_tracks` reads a loop with an
`invariant` clause in both proofs, each conjoining the tracked fact to what it already carried.
The proof of a pure function's `f.keeps` reads such a loop with `runWith_only`, which tracks the
places lent in place of the clause.
-/

namespace Millipede.Guard

/-- What an effectful function's proof knows of a value that a join or a loop calling the world
gives back: a value whose type does not fit at every width, other than a size, is admitted at
the run's width, as `Data.Admitted`, and any other value meets nothing. A size is left out, since
an effectful callee's precondition bounds each size it is passed. This is a proposition per type,
found by instances. -/
public class Admits (β : Type) where
  /-- what the value `x` meets at the width `width` -/
  holds : Core.Width → β → Prop

public instance (priority := 10) Admits.other {β : Type} : Admits β :=
  ⟨fun _ _ => True⟩

public instance (priority := 20) Admits.data {β : Type} [Data β] : Admits β :=
  ⟨fun width x => Data.Admitted width x⟩

public instance (priority := 30) Admits.fits {β : Type} [Data β] [Data.Fits β] : Admits β :=
  ⟨fun _ _ => True⟩

public instance Admits.size : Admits usize :=
  ⟨fun _ _ => True⟩

public instance Admits.prod {α β : Type} [Admits α] [Admits β] : Admits (α × β) :=
  ⟨fun width x => Admits.holds width x.1 ∧ Admits.holds width x.2⟩

/-- The width of a run tracks the values that a state carries after the world: they are
admitted, as `Admits` says. A state that does not start with the world is tracked by nothing. -/
public instance (priority := high) Tracks.world {β : Type} [Admits β] :
    Tracks Core.Width (World × β) :=
  ⟨fun width x => Admits.holds width x.2⟩

open Std.WP in
/-- What follows a join of an effectful normal form meets the postcondition when the join gives
back the world before it followed by events, with values that `p` tracks, and what follows meets
it from every such result the join gives. `mp def` hands this rule to `vcgen` with the run's width
for `p`, so a value that a branch's call gave back may be passed to a call after the join, and the
goals after it hold the world as the world before the join followed by events. -/
-- readability-allow: binders (vcgen join rule; flat binders required for vcgen unification)
public theorem bindJoin_world_tracks {σ : Type} (p : σ) {α β : Type} [Tracks σ (World × α)]
    {w : World} {x : Option (World × α)} {k : World → α → Option β} {post : β → Prop}
    {epost : Unit → Prop} :
    Triple (Effect.bindJoin w x k)
      (Lean.Order.meet (wp x (fun r => (∃ events, r.1 = w ++ events) ∧ Tracks.holds p r) epost)
        (∀ events a,
          Tracks.holds p (w ++ events, a) →
            x = some (w ++ events, a) → wp (k (w ++ events) a) post epost))
      post epost := by
  constructor
  cases x <;> simp [Effect.bindJoin]
  · exact id
  rename_i r
  intro found h
  obtain ⟨⟨events, hr⟩, holds⟩ := found
  obtain ⟨w', a⟩ := r
  obtain rfl : w' = w ++ events := hr
  exact h events a holds rfl

open Std.WP Lean.Order in
/-- A loop with an `invariant` clause meets any postcondition that its invariant gives at its
exit, when the state it carries stays tracked by `p` as well. It is `Loop.runWith_spec` with the
invariant `Tracks.holds p s.2 ∧ inv`, which `vcgen` uses when the proof hands it this rule: the
proof of `f.keeps` tracks the places lent, and an effectful function the run's width. -/
-- readability-allow: binders (vcgen loop rule; flat binders required for vcgen unification and subgoals)
public theorem runWith_tracks {σ : Type} (p : σ) {α ρ β : Type} [Counter α] [Tracks σ β]
    {range : Range α} {limit : Nat} {init : β} {body : α → β → Option (Loop.Step ρ β)}
    {names : Loop.Names} {inv : List α → List α → Option ρ × β → Prop} {pre : Prop}
    {post : Option ρ × β → Prop} {epost : Unit → Prop}
    (limitOk :
      Loop.Origin names "loop_limit" → pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry :
      Loop.Origin names "loop_entry" → pre → Tracks.holds p init ∧ inv [] range.toList (none, init))
    (step :
      Loop.Origin names "loop_step" →
        ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
          (s : Option ρ × β),
          Tracks.holds p s.2 ∧ inv pref (cur :: suff) s →
            wp (Loop.forStep body cur s)
              (fun r =>
                match r with
                | .yield s' => Tracks.holds p s'.2 ∧ inv (pref ++ [cur]) suff s'
                | .done s' => Tracks.holds p s'.2 ∧ inv range.toList [] s')
              epost)
    (exit :
      Loop.Origin names "loop_exit" → ∀ s, Tracks.holds p s.2 ∧ inv range.toList [] s → post s) :
    pre ⊑ wp (Loop.runWith range limit init body names inv) post epost :=
  Loop.runWith_spec (inv := fun pref suff s => Tracks.holds p s.2 ∧ inv pref suff s) limitOk entry
    step exit

open Std.WP Lean.Order in
/-- A loop with an `invariant` clause meets any postcondition that every state tracked by `p`
gives, when each iteration keeps the state tracked. It is `Loop.runWith_spec` with the invariant
`Tracks.holds p s.2` in place of the clause, which the proof of a pure function's `f.keeps` uses,
since that proof has no precondition to establish the clause from. -/
-- readability-allow: binders (vcgen loop rule; flat binders required for vcgen unification and subgoals)
public theorem runWith_only {σ : Type} (p : σ) {α ρ β : Type} [Counter α] [Tracks σ β]
    {range : Range α} {limit : Nat} {init : β} {body : α → β → Option (Loop.Step ρ β)}
    {names : Loop.Names} {inv : List α → List α → Option ρ × β → Prop} {pre : Prop}
    {post : Option ρ × β → Prop} {epost : Unit → Prop}
    (limitOk :
      Loop.Origin names "loop_limit" → pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry : Loop.Origin names "loop_entry" → pre → Tracks.holds p init)
    (step :
      Loop.Origin names "loop_step" →
        ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
          (s : Option ρ × β),
          Tracks.holds p s.2 →
            wp (Loop.forStep body cur s)
              (fun r =>
                match r with
                | .yield s' => Tracks.holds p s'.2
                | .done s' => Tracks.holds p s'.2)
              epost)
    (exit : Loop.Origin names "loop_exit" → ∀ s, Tracks.holds p s.2 → post s) :
    pre ⊑ wp (Loop.runWith range limit init body names inv) post epost :=
  Loop.runWith_spec (inv := fun _ _ s => Tracks.holds p s.2) limitOk entry step exit

open Std.WP Lean.Order in
/-- A loop whose clause ends with conjuncts that name the events, as `LoopClause` writes the
clause of a loop that calls the world, meets any postcondition that the other conjuncts and the
tracked fact give at its exit, when each iteration keeps them. The loop's normal form does not
read its invariant, so this is `runWith_tracks` with the conjuncts that name the events dropped.
The proof of an effectful function's `f.keeps` uses it, since no precondition names the world,
and the monitors such conjuncts run are costly for `grind`. -/
-- readability-allow: binders (vcgen loop rule; flat binders required for vcgen unification and subgoals)
public theorem runWith_forget {σ : Type} (p : σ) {α ρ β : Type} [Counter α] [Tracks σ β]
    {range : Range α} {limit : Nat} {init : β} {body : α → β → Option (Loop.Step ρ β)}
    {names : Loop.Names} {kept : List α → List α → Option ρ × β → Prop}
    {named : List α → List α → Option ρ × β → List Event → Prop} {pre : Prop}
    {post : Option ρ × β → Prop} {epost : Unit → Prop}
    (limitOk :
      Loop.Origin names "loop_limit" → pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry :
      Loop.Origin names "loop_entry" →
        pre → Tracks.holds p init ∧ kept [] range.toList (none, init))
    (step :
      Loop.Origin names "loop_step" →
        ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
          (s : Option ρ × β),
          Tracks.holds p s.2 ∧ kept pref (cur :: suff) s →
            wp (Loop.forStep body cur s)
              (fun r =>
                match r with
                | .yield s' => Tracks.holds p s'.2 ∧ kept (pref ++ [cur]) suff s'
                | .done s' => Tracks.holds p s'.2 ∧ kept range.toList [] s')
              epost)
    (exit :
      Loop.Origin names "loop_exit" → ∀ s, Tracks.holds p s.2 ∧ kept range.toList [] s → post s) :
    pre ⊑
      wp
        (Loop.runWith range limit init body names
          (fun pref suff s => kept pref suff s ∧ ∃ events, named pref suff s events))
        post epost :=
  runWith_tracks (inv := kept) p limitOk entry step exit

open Std.WP Lean.Order in
/-- A loop without an `invariant` clause meets any postcondition that its synthesized invariant
`inv` gives at its exit, when the state it carries stays tracked by `p` as well. -/
-- readability-allow: binders (vcgen loop rule; flat binders required for vcgen unification and subgoals)
public theorem runAuto_tracks {σ : Type} (p : σ) {α ρ β : Type} [Counter α] [Tracks σ β]
    {range : Range α} {limit : Nat} {init : β} {body : α → β → Option (Loop.Step ρ β)}
    {inv : List α → List α → Option ρ × β → Prop} {pre : Prop} {post : Option ρ × β → Prop}
    {epost : Unit → Prop} (limitOk : pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry : pre → Tracks.holds p init ∧ inv [] range.toList (none, init))
    (step :
      ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
        (s : Option ρ × β),
        Tracks.holds p s.2 ∧ inv pref (cur :: suff) s →
          wp (Loop.forStep body cur s)
            (fun r =>
              match r with
              | .yield s' => Tracks.holds p s'.2 ∧ inv (pref ++ [cur]) suff s'
              | .done s' => Tracks.holds p s'.2 ∧ inv range.toList [] s')
            epost)
    (exit : ∀ s, Tracks.holds p s.2 ∧ inv range.toList [] s → post s) :
    pre ⊑ wp (Loop.runAuto range limit init body inv) post epost :=
  Loop.runAuto_spec (inv := fun pref suff s => Tracks.holds p s.2 ∧ inv pref suff s) limitOk entry
    step exit

end Millipede.Guard

module

public import Millipede.Meta.Effect

/-!
# Places that change only along a relation

A guarded type is a type whose places change only along a relation `rel` that is reflexive and
transitive, which `Guarded` holds. `mp guard` declares one of three kinds. A type with operations,
such as `Mono` or `Budget`, is changed only by the functions its declaration lists, each proved
once to keep `rel`. An enum with a transition relation `Step` is changed by assignment, which
carries the obligation `Step old new`, and its `rel` is the reflexive and transitive closure
`Reach Step`. A structure that holds guarded fields relates two values when each such field is
related and each of its frozen fields is equal, and an array of a guarded type relates its
elements one by one.

`mp def` gives every function that is lent a place of a guarded type by `&mut` the theorem
`f.keeps`, which says that the place's final value is related to its first. Its proof is one run
of `vcgen` over a partial-correctness triple, whose loop invariant `Tracks.holds` relates every
carried value of the place's type to the place's first value, and which `bind_ite_tracks` carries
across each `if` followed by more statements, and `bindJoin_tracks` across a join that calls the
world, each with the hypothesis that names the join's result. An effectful function's `f.keeps` holds of every run whose callees meet their contracts,
and its caller reads it from the function's postcondition, which holds the relation too.
`mp program` publishes the same relation between the root before and after a step, and
`Steps.recall` carries a predicate that the relation keeps from one step to every later one. For
a step that calls the world, a run is `Runs`, whose steps each start from a root that
`Guard.Ready` covers, and `Runs.recall` carries the predicate along it whatever the world
answers.
-/

namespace Millipede

/-- A type whose places change only along `rel`, a reflexive and transitive relation. This is a
proposition-valued relation with its two laws. -/
public class Guarded (α : Type) where
  /-- the relation between a place's value and a later one -/
  rel : α → α → Prop
  /-- a place that keeps its value is related to itself -/
  refl : ∀ a, rel a a
  /-- two changes in a row are one change -/
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

namespace Guard

/-- The mark of a guarded type that changes only through the functions its declaration lists, so
the elaborator refuses every write inside one of its places. -/
public class Leaf (α : Type) : Prop where

/-- The transition relation of an enum, whose places change by assignment along `step`. -/
public class Transitions (α : Type) where
  /-- the states a place may move to from a state -/
  step : α → α → Prop

/-- The mark of the field `field` of the structure `σ` as frozen: only a function that publishes
that it writes a frozen field writes it, and such a function is never called from `step`. -/
public class Frozen (σ : Type) (field : String) : Prop where

/-- The states reached from `a` by zero or more steps of `step`, its reflexive and transitive
closure. -/
public inductive Reach {α : Type} (step : α → α → Prop) : α → α → Prop where
  /-- a state reaches itself -/
  | refl (a : α) : Reach step a a
  /-- a state reaches what a step from a state it reaches gives -/
  | tail {a b c : α} : Reach step a b → step b c → Reach step a c

attribute [grind .] Reach.refl

@[grind →]
public theorem Reach.trans {α : Type} {step : α → α → Prop} {a b c : α} (h₁ : Reach step a b)
    (h₂ : Reach step b c) : Reach step a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ s ih => exact .tail ih s

/-- A state from which no step leads is reached only from itself: a terminal state stays. -/
public theorem Reach.terminal {α : Type} {step : α → α → Prop} {a c : α} (stuck : ∀ b, ¬step a b)
    (h : Reach step a c) : c = a := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    subst ih
    exact (stuck _ s).elim

/-- The guard of an enum with the transition relation `step`. -/
@[reducible, expose]
public def reachGuarded {α : Type} (step : α → α → Prop) : Guarded α where
  rel := Reach step
  refl := .refl
  trans := Reach.trans

/-- What a loop invariant says of a carried value of type `β` when the place `p₀ : σ` was lent
to the function: a value of type `σ` is related to `p₀`, a pair says it of both components, and a
value of any other type says nothing. This is a proposition per type, found by instances. -/
public class Tracks (σ : Type) (β : Type) where
  /-- what the value `x` meets -/
  holds : σ → β → Prop

public instance (priority := low) Tracks.other {σ β : Type} : Tracks σ β :=
  ⟨fun _ _ => True⟩

public instance Tracks.prod {σ α β : Type} [Tracks σ α] [Tracks σ β] : Tracks σ (α × β) :=
  ⟨fun p x => Tracks.holds p x.1 ∧ Tracks.holds p x.2⟩

public instance Tracks.self {σ : Type} [Guarded σ] : Tracks σ σ :=
  ⟨fun p x => Guarded.rel p x⟩

public instance Tracks.sum {σ α β : Type} [Tracks σ α] [Tracks σ β] : Tracks σ (α ⊕ β) :=
  ⟨fun p x =>
    match x with
    | .inl a => Tracks.holds p a
    | .inr b => Tracks.holds p b⟩

public instance Tracks.loopStep {σ ρ β : Type} [Tracks σ β] : Tracks σ (Loop.Step ρ β) :=
  ⟨fun p x =>
    match x with
    | .next s | .brk s | .ret _ s => Tracks.holds p s⟩

/-- Two places lent to one function, which a value is tracked against at once. -/
public structure Both (σ τ : Type) where
  /-- the first place's value when the function was called -/
  fst : σ
  /-- the second place's value, or the rest of the places -/
  snd : τ

public instance Tracks.both {σ τ β : Type} [Tracks σ β] [Tracks τ β] : Tracks (Both σ τ) β :=
  ⟨fun p x => Tracks.holds p.fst x ∧ Tracks.holds p.snd x⟩

open Std.WP in
/-- A statement after an `if` keeps the relation when the `if`'s result tracks the places lent
`p` and the statement keeps the relation from every result that does and that the `if` gives.
The proof of `f.keeps` hands this rule to `vcgen`, so each join of a body is verified once, as a
loop is from its invariant, and the conditions stay linear in the number of `if`s in sequence.
The hypothesis that names the `if`'s result lets the proof read what its branches' calls
ensure, as the proof of `f.spec` reads it from `Spec.bind_ite`. -/
-- readability-allow: binders (vcgen join rule; flat binders required for vcgen unification)
public theorem bind_ite_tracks {σ : Type} (p : σ) {α β : Type} [Tracks σ α] {c : Prop} [Decidable c]
    {t e : Option α} {k : α → Option β} {post : β → Prop} {epost : Unit → Prop} :
    Triple ((if c then t else e) >>= k)
      (Lean.Order.meet (wp (if c then t else e) (fun r => Tracks.holds p r) epost)
        (∀ r, Tracks.holds p r → (if c then t else e) = some r → wp (k r) post epost))
      post epost := by
  constructor
  cases (if c then t else e) <;> simp
  · exact id
  · intro h hk
    exact hk _ h rfl

open Std.WP in
/-- A partial-correctness triple, whose exception postcondition holds of everything, says that
every result the program gives meets the postcondition. `f.keeps` is proved this way. -/
public theorem post_of_triple {α : Type} {x : Option α} {post : α → Prop}
    (t : Std.WP.Triple x True post (fun _ => True)) : ∀ r, x = some r → post r := by
  intro r h
  have hwp := t.le_wp trivial
  subst h
  exact hwp

open Std.WP in
/-- What every result of a program meets is the postcondition of its partial-correctness triple.
The proof of `f.keeps` reads a callee's `keeps` this way at a call. -/
public theorem triple_of_post {α : Type} {x : Option α} {post : α → Prop}
    (h : ∀ r, x = some r → post r) : Std.WP.Triple x True post (fun _ => True) := by
  constructor
  intro _
  cases x with
  | none => trivial
  | some a => exact h a rfl

open Std.WP in
/-- A callee's total-correctness triple together with the precondition implication from
`x.isSome = true`, as `f.spec` and `f.pre_of_isSome` provide. This is proof-only evidence. -/
public structure CalleeSpec {α : Type} (x : Option α) (pre : Prop) (post : α → Prop) : Prop where
  /-- the callee's total-correctness triple -/
  triple : Std.WP.Triple x pre post Lean.Order.bot
  /-- returning `some` implies the precondition held -/
  preOfSome : x.isSome = true → pre

open Std.WP in
/-- A callee's specification, the fact that it gives a result only where its precondition holds,
and a relation that every result meets give the partial-correctness triple of both. The proof of
an effectful function's `keeps` reads a pure callee this way, so a later call's precondition can
follow from the callee's postcondition. -/
public theorem triple_of_spec {α : Type} {x : Option α} {pre : Prop} {post rel : α → Prop}
    (spec : CalleeSpec x pre post) (holds : ∀ r, x = some r → rel r) :
    Std.WP.Triple x True (fun r => post r ∧ rel r) (fun _ => True) :=
  triple_of_post fun r h => ⟨Triple.post_of_eq_some r spec.triple spec.preOfSome h, holds r h⟩

open Std.WP in
/-- Every program meets the partial-correctness triple that promises nothing, which the proof of
`f.keeps` uses at a call of a function that is lent no guarded place. -/
public theorem triple_true {α : Type} {x : Option α} :
    Std.WP.Triple x True (fun _ => True) (fun _ => True) :=
  triple_of_post fun _ _ => trivial

/-! ## Effectful functions -/

open Std.WP in
/-- A total-correctness triple gives the partial-correctness triple of the same conditions. The
proof of an effectful function's `keeps` reads a call of an effectful callee that publishes
`keeps` this way, from the triple of the callee's specification. -/
public theorem triple_partial {α : Type} {x : Option α} {pre : Prop} {post : α → Prop}
    (h : Std.WP.Triple x pre post Lean.Order.bot) : Std.WP.Triple x pre post (fun _ => True) := by
  constructor
  intro hpre
  obtain ⟨r, rfl, hpost⟩ := Triple.option_some h hpre
  exact hpost

open Std.WP in
/-- What follows a join of an effectful normal form, whose branches give back the world first,
keeps the relation when the join's result tracks the places lent `p` and what follows keeps it
from every result that does and that the join gives. It is `bind_ite_tracks` for a join that
calls the world. -/
-- readability-allow: binders (vcgen join rule; flat binders required for vcgen unification)
public theorem bindJoin_tracks {σ : Type} (p : σ) {α β : Type} [Tracks σ (World × α)] {w : World}
    {x : Option (World × α)} {k : World → α → Option β} {post : β → Prop} {epost : Unit → Prop} :
    Triple (Effect.bindJoin w x k)
      (Lean.Order.meet (wp x (fun r => Tracks.holds p r) epost)
        (∀ w' a, Tracks.holds p (w', a) → x = some (w', a) → wp (k w' a) post epost))
      post epost := by
  constructor
  cases x <;> simp [Effect.bindJoin]
  · exact id
  · intro h hk
    exact hk _ _ h rfl

end Guard

/-- An array of a guarded type relates its elements one by one. -/
public instance {α : Type} {n : Nat} [Guarded α] : Guarded (Arr α n) where
  rel a b := ∀ i (h : i < n), Guarded.rel a[i] b[i]
  refl _ _ _ := Guarded.refl _
  trans h₁ h₂ i h := Guarded.trans (h₁ i h) (h₂ i h)

@[grind =]
public theorem Guarded.rel_arr {α : Type} {n : Nat} [Guarded α] (a b : Arr α n) :
    Guarded.rel a b = ∀ i (h : i < n), Guarded.rel a[i] b[i] :=
  rfl

/-! ## Across reactor steps -/

/-- The roots that `b` follows from `a` by zero or more calls of `step`, a normal form of a
reactor's step. -/
public inductive Steps {σ : Type} (step : σ → Option (Unit × σ)) : σ → σ → Prop where
  /-- a root follows from itself -/
  | refl (a : σ) : Steps step a a
  /-- a root follows from one it follows from by one more step -/
  | tail {a b : σ} {r : Unit × σ} : Steps step a b → step b = some r → Steps step a r.2

/-- When each step relates the root before it to the root after it, so do any number of steps. -/
public theorem Steps.rel {σ : Type} [Guarded σ] {step : σ → Option (Unit × σ)} {a b : σ}
    (keeps : ∀ r r', step r = some r' → Guarded.rel r r'.2) (h : Steps step a b) :
    Guarded.rel a b := by
  induction h with
  | refl => exact Guarded.refl _
  | tail _ s ih => exact Guarded.trans ih (keeps _ _ s)

/-- A predicate that the relation keeps, once it holds of a root, holds of every root that
follows, which F* calls witness and recall. -/
-- readability-allow: binders (public dot-notation method on Steps)
public theorem Steps.recall {σ : Type} [Guarded σ] {step : σ → Option (Unit × σ)} {a b : σ}
    {P : σ → Prop} (keeps : ∀ r r', step r = some r' → Guarded.rel r r'.2)
    (stable : ∀ x y, Guarded.rel x y → P x → P y) (h : Steps step a b) (ha : P a) : P b :=
  stable _ _ (h.rel keeps) ha

/-- What the relation of an effectful step assumes of the root before the step: it fits the
signature `sig` at the width `width` and meets the precondition `pre`, as the program's invariant
gives at every step. This is proof-only. -/
@[expose]
public def Guard.Ready {σ : Type} [Data σ] (sig : Core.Sig) (pre : σ → Prop) (width : Core.Width)
    (r : σ) : Prop :=
  sig.admitsArgs width [Data.toVal r] = true ∧ pre r

/-- The roots and worlds that `b` follows from `a` by zero or more calls of an effectful step,
`step`, each from a root that `ready` admits. For a program `p`, `step` is the normal form of its
step function at one context of a run, and `ready` is `Guard.Ready` of its signature and precondition,
which is what `p.step_keeps` assumes. -/
public inductive Runs {σ : Type} (step : World → σ → Option (Unit × σ × World)) (ready : σ → Prop) :
    σ × World → σ × World → Prop where
  /-- a root and world follow from themselves -/
  | refl (a : σ × World) : Runs step ready a a
  /-- a root and world follow from ones they follow from by one more step from a ready root -/
  |
  tail {a : σ × World} {b : σ} {w : World} {r : Unit × σ × World} :
    Runs step ready a (b, w) → ready b → step w b = some r → Runs step ready a (r.2.1, r.2.2)

/-- When each step from a ready root relates the root before it to the root after it, so do any
number of steps. -/
-- readability-allow: binders (public dot-notation method on Runs consumed by MetaRelation.lean)
public theorem Runs.rel {σ : Type} [Guarded σ] {step : World → σ → Option (Unit × σ × World)}
    {ready : σ → Prop} {a b : σ × World}
    (keeps : ∀ w r, ready r → ∀ out, step w r = some out → Guarded.rel r out.2.1)
    (h : Runs step ready a b) : Guarded.rel a.1 b.1 := by
  induction h with
  | refl => exact Guarded.refl _
  | tail _ ready s ih => exact Guarded.trans ih (keeps _ _ ready _ s)

/-- A predicate that the relation keeps, once it holds of a root, holds of the root after any
number of effectful steps, whatever the world answered. -/
-- readability-allow: binders (public dot-notation method on Runs)
public theorem Runs.recall {σ : Type} [Guarded σ] {step : World → σ → Option (Unit × σ × World)}
    {ready : σ → Prop} {a b : σ × World} {P : σ → Prop}
    (keeps : ∀ w r, ready r → ∀ out, step w r = some out → Guarded.rel r out.2.1)
    (stable : ∀ x y, Guarded.rel x y → P x → P y) (h : Runs step ready a b) (ha : P a.1) : P b.1 :=
  stable _ _ (h.rel keeps) ha

end Millipede

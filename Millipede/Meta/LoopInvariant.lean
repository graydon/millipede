module

public import Millipede.Meta.Loop

/-!
# Loops with an invariant written at the loop

A loop written `for i in lo...<hi invariant pref suff => P do body` has the normal form
`Loop.runWith range limit init body names inv`, which is `Loop.run range limit init body` with the
loop's names and its invariant attached, so that `vcgen` reads the invariant from the program,
as it reads Lean's own `forInPureWithInvariant`. The invariant is elaborated where the loop
stands, so the variables it names are those in scope at the loop and no later binding shadows
them.

`Loop.runWith_spec` is the rule `vcgen` applies to such a loop. It leaves four kinds of goals:
the loop's static bound holds, the invariant holds on entry, each iteration preserves it, and it
gives what follows the loop. Each premise opens with a hypothesis `Loop.Origin names kind`, which
proves nothing but says where a goal comes from, and the tactic `mp_vcgen` names each goal after
it, so that a proof addresses a goal as `case loop_step` rather than by its position.

An arm of a `match` or a branch of an `if` in the normal form is `Branch.arm name x`, which is `x`
with the name of the branch attached. `vcgen` unfolds it, and `mp_vcgen` instead applies
`Branch.arm_spec`, which leaves the hypothesis `Branch.Taken name` in every goal that the branch
reaches, so each goal can be named by the branches taken to reach it.
-/

namespace Millipede.Loop

/-- The names a loop gives the goals and hypotheses of its proof: those of the invariant's two
binders, the counter's, and the primed names of the carried variables, with `result` first when
the body may `return`. Each name is a string, which the program's term may hold, and `mp_vcgen`
reads it as a name. This is data. -/
public structure Names where
  /-- the name of the invariant's binder for the counter values done -/
  pref : String
  /-- the name of the invariant's binder for the counter values left -/
  suff : String
  /-- the counter's name, which is empty for a counter written `_` -/
  counter : String
  /-- the names of the parts of the carried state, in order -/
  state : List String

/-- A goal comes from the proof of the loop `names`, as the step `kind` of that proof:
`loop_limit`, `loop_entry`, `loop_step` or `loop_exit`. It holds trivially and only labels the
goal. -/
public structure Origin (names : Names) (kind : String) : Prop where intro ::

/-- `Loop.run range limit init body`, with the loop's names and its invariant `inv` over the counter
values done, those left, and the value of a `return` paired with the carried state. -/
@[expose]
public def runWith {α ρ β : Type} [Counter α] (range : Range α) (limit : Nat) (init : β)
    (body : α → β → Option (Step ρ β)) (_names : Names)
    (_inv : List α → List α → Option ρ × β → Prop) : Option (Option ρ × β) :=
  run range limit init body

open Std.WP Lean.Order in
/-- **A loop with an invariant meets any postcondition that the invariant gives at its exit.**
The loop's bound must be within its static limit, the invariant must hold before the first
iteration, and an iteration must lead from the invariant to the invariant after it, or to the
invariant at the end of the range when it leaves the loop. The proof restates the loop as
`forIn` and applies `Spec.forIn_list`. -/
@[spec]
-- readability-allow: binders (vcgen @[spec] loop rule; flat binders required for vcgen unification and subgoals)
public theorem runWith_spec {α ρ β : Type} [Counter α] {range : Range α} {limit : Nat} {init : β}
    {body : α → β → Option (Step ρ β)} {names : Names} {inv : List α → List α → Option ρ × β → Prop}
    {pre : Prop} {post : Option ρ × β → Prop} {epost : Unit → Prop}
    (limitOk :
      Origin names "loop_limit" → pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry : Origin names "loop_entry" → pre → inv [] range.toList (none, init))
    (step :
      Origin names "loop_step" →
        ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
          (s : Option ρ × β),
          inv pref (cur :: suff) s →
            wp (forStep body cur s)
              (fun r =>
                match r with
                | .yield s' => inv (pref ++ [cur]) suff s'
                | .done s' => inv range.toList [] s')
              epost)
    (exit : Origin names "loop_exit" → ∀ s, inv range.toList [] s → post s) :
    pre ⊑ wp (runWith range limit init body names inv) post epost := by
  intro hpre
  simp only [runWith, run_eq]
  split
  · -- the loop is a `forIn` over the range's counter values
    have h :=
      Spec.forIn_list (m := Option) (xs := range.toList) (init := (none, init)) (f := forStep body)
        inv (epost := epost)
        (fun pref cur suff split s =>
          ⟨fun h => by
            -- the two `match`es on how the iteration ended agree on each case
            refine
              (show _ → _ from WP.wp_consequence (forStep body cur s) _ _ epost ?_)
                (step ⟨⟩ pref cur suff split s h)
            intro r
            cases r <;> exact id⟩)
    exact Triple.entails_wp_of_pre_post h (fun _ => entry ⟨⟩ hpre) (exit ⟨⟩) hpre
  · exact absurd (limitOk ⟨⟩ hpre) ‹_›

/-- `Loop.run range limit init body` with an automatically synthesized invariant `inv` attached
for `vcgen` on a loop without an `invariant` clause. -/
@[expose]
public def runAuto {α ρ β : Type} [Counter α] (range : Range α) (limit : Nat) (init : β)
    (body : α → β → Option (Step ρ β)) (_inv : List α → List α → Option ρ × β → Prop) :
    Option (Option ρ × β) :=
  run range limit init body

open Std.WP Lean.Order in
/-- **A loop without an `invariant` clause meets any postcondition that its synthesized invariant
`inv` gives at its exit.** -/
@[spec]
-- readability-allow: binders (vcgen @[spec] loop rule; flat binders required for vcgen unification and subgoals)
public theorem runAuto_spec {α ρ β : Type} [Counter α] {range : Range α} {limit : Nat} {init : β}
    {body : α → β → Option (Step ρ β)} {inv : List α → List α → Option ρ × β → Prop} {pre : Prop}
    {post : Option ρ × β → Prop} {epost : Unit → Prop}
    (limitOk : pre → Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit)
    (entry : pre → inv [] range.toList (none, init))
    (step :
      ∀ (pref : List α) (cur : α) (suff : List α) (_split : range.toList = pref ++ cur :: suff)
        (s : Option ρ × β),
        inv pref (cur :: suff) s →
          wp (forStep body cur s)
            (fun r =>
              match r with
              | .yield s' => inv (pref ++ [cur]) suff s'
              | .done s' => inv range.toList [] s')
            epost)
    (exit : ∀ s, inv range.toList [] s → post s) :
    pre ⊑ wp (runAuto range limit init body inv) post epost := by
  intro hpre
  simp only [runAuto, run_eq]
  split
  · have h :=
      Spec.forIn_list (m := Option) (xs := range.toList) (init := (none, init)) (f := forStep body)
        inv (epost := epost)
        (fun pref cur suff split s =>
          ⟨fun h => by
            refine
              (show _ → _ from WP.wp_consequence (forStep body cur s) _ _ epost ?_)
                (step pref cur suff split s h)
            intro r
            cases r <;> exact id⟩)
    exact Triple.entails_wp_of_pre_post h (fun _ => entry hpre) exit hpre
  · exact absurd (limitOk hpre) ‹_›

end Millipede.Loop

namespace Millipede.Branch

/-- A goal is reached through the branch `name`, an arm of a `match` or a branch of an `if`. It
holds trivially and only labels the goal. -/
public structure Taken (name : String) : Prop where intro ::

/-- The branch `x` of a `match` or an `if`, named `name`. `vcgen` unfolds it, and only
`Branch.arm_spec` reads the name. -/
@[spec, expose]
public def arm {α : Type} (_name : String) (x : Option α) : Option α :=
  x

/-- A branch is `x` itself. -/
@[simp, grind =]
public theorem arm_eq {α : Type} (name : String) (x : Option α) : arm name x = x :=
  rfl

open Std.WP Lean.Order in
/-- **A named branch meets a postcondition that its code meets once the branch is taken.** The
premise opens with the label `Taken name`, which `mp_vcgen` reads to name the goals of the
branch. -/
-- readability-allow: binders (vcgen branch rule; flat binders required for vcgen unification)
public theorem arm_spec {α : Type} {name : String} {x : Option α} {pre : Prop} {post : α → Prop}
    {epost : Unit → Prop} (h : Taken name → pre → wp x post epost) :
    pre ⊑ wp (arm name x) post epost := fun hpre => h ⟨⟩ hpre

end Millipede.Branch

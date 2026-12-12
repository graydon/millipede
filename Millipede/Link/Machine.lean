module

public import Millipede.Link.Target

/-!
# Runs of the machine

This file holds what the reactor's proof needs of the machine's runs in general, from the
target's `LinkTarget.Facts.stepEvents`: a step adds at most one event, the event of a system call,
and that system call ends the process exactly when Linux's `exit` or `exit_group` does.
`stepN_events` follows from it: from a running state, the events a run adds are cut at their first
event that ends the process, and the run has ended exactly when one does. So the process ends at
the first event that ends it, which is how the source reactor cuts a call's events.

`starN_of_stepN` turns a run of `stepN` into a run of the machine's semantics, whose steps carry
the events they add.
-/

@[expose] public section

namespace Millipede.Link

/-- The subtraction of numbers whose difference does not wrap. -/
theorem ofNat_sub_ofNat {a b : Nat} (le : b ≤ a) (lt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Events whose cut keeps them all and finds no end are followed by the cut of what comes after
them. -/
theorem cutAtExit_append {exits : ExternCall → Bool} :
    ∀ {first : List Event} (rest : List Event), Reactor.cutAtExit exits first = (first, false) →
      Reactor.cutAtExit exits (first ++ rest) =
        (first ++ (Reactor.cutAtExit exits rest).1, (Reactor.cutAtExit exits rest).2)
  | [], _, _ => rfl
  | event :: first, rest, cut => by
    simp only [Reactor.cutAtExit] at cut ⊢
    split at cut
    · simp at cut
    · rename_i goesOn
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at cut
      simp only [List.cons_append, Reactor.cutAtExit, goesOn, Bool.false_eq_true, ite_false,
        cutAtExit_append rest (Prod.ext cut.1 cut.2)]

/-- **The process ends at the first event that ends it.** From a running state, a run on the
machine a program is loaded into adds events whose cut at the first event that ends the process
keeps them all, and finds such an event exactly when the run has ended. -/
theorem stepN_events {L : LinkTarget} (proved : L.Facts) {oracle : Oracle} {loaded : Loader.Loaded} :
    ∀ {steps : Nat} {state last : L.State}, L.exitStatus state = none →
      L.stepN (L.loadEnv oracle loaded) steps state = some last →
      ∃ events, L.world last = L.world state ++ events ∧
        Reactor.cutAtExit Backend.linuxExits events = (events, (L.exitStatus last).isSome)
  | 0, state, last, running, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, by simp [Reactor.cutAtExit, running]⟩
  | steps + 1, state, last, _, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    obtain ⟨-, first, grown, cut⟩ := proved.stepEvents oracle loaded _ _ stepped
    cases ended : L.exitStatus middle with
    | some status =>
      -- an ended process takes no step, so the run stops at `middle`
      cases steps with
      | zero =>
        simp only [Backend.SelTarget.stepN, Option.some.injEq] at rest
        subst rest
        exact ⟨first, grown, by simpa [StepEvents, ended] using cut⟩
      | succ steps =>
        have halted : (L.exitStatus middle).isSome = true := by simp [ended]
        simp [Backend.SelTarget.stepN, proved.ended _ _ halted] at rest
    | none =>
      obtain ⟨later, grown', cut'⟩ := stepN_events proved ended rest
      have firstCut : Reactor.cutAtExit Backend.linuxExits first = (first, false) := by
        simpa [StepEvents, ended] using cut
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩
      rw [cutAtExit_append later firstCut, cut']

/-- A run of `stepN` on the machine a program is loaded into is a run of the machine's semantics,
whose trace is the events the run adds. -/
theorem starN_of_stepN {L : LinkTarget} (proved : L.Facts) {oracle : Oracle}
    {loaded : Loader.Loaded} :
    ∀ {steps : Nat} {state last : L.State},
      L.stepN (L.loadEnv oracle loaded) steps state = some last →
      ∃ events, L.world last = L.world state ++ events ∧
        (L.semantics oracle loaded).StarN steps state events last
  | 0, state, last, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, .refl _⟩
  | steps + 1, state, last, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    obtain ⟨-, first, grown, -⟩ := proved.stepEvents oracle loaded _ _ stepped
    obtain ⟨later, grown', run⟩ := starN_of_stepN proved rest
    exact ⟨first ++ later, by rw [grown', grown, List.append_assoc],
      .step ⟨stepped, grown⟩ run⟩

/-- A run of the machine's semantics is a run of `stepN` on the machine a program is loaded into. -/
theorem stepN_of_starN {L : LinkTarget} {oracle : Oracle} {loaded : Loader.Loaded} :
    ∀ {steps : Nat} {state last : L.State} {trace : List Event},
      (L.semantics oracle loaded).StarN steps state trace last →
      L.stepN (L.loadEnv oracle loaded) steps state = some last
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .step head rest => by
    obtain ⟨stepped, -⟩ := head
    simp only [Backend.SelTarget.stepN, stepped, Option.bind_some]
    exact stepN_of_starN rest

end Millipede.Link

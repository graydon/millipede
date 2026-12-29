module

public import Millipede.Link.Target

/-!
# Runs of the machine

This file holds what the reactor's proof needs of the machine's runs in general, on a machine whose
steps add events as `LinkTarget.StepsAddEvent` says: a step adds at most one event, the event of an
extern call, which ends the process exactly when Linux's `exit` or `exit_group` does.
`stepN_events` follows from it: from a running state, the events a run adds are cut at their first
event that ends the process, and the run has ended exactly when one does. So the process ends at
the first event that ends it, which is how the source reactor cuts a call's events.

`starN_of_stepN` turns a run of `stepN` into a run of the machine's semantics, whose steps carry
the events they add.
-/

namespace Millipede.Link

/-- The subtraction of numbers whose difference does not wrap. -/
public theorem ofNat_sub_ofNat {wordBits : Nat} {a b : Nat} (le : b ≤ a) (lt : a < 2 ^ wordBits) :
    BitVec.ofNat wordBits a - BitVec.ofNat wordBits b = BitVec.ofNat wordBits (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ wordBits := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hb]
  rw [show 2 ^ wordBits - b + a = (a - b) + 2 ^ wordBits by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Events whose cut keeps them all and finds no end are followed by the cut of what comes after
them. -/
public theorem cutAtExit_append {exits : ExternCall → Bool} :
    ∀ {first : List Event} (rest : List Event),
      Reactor.cutAtExit exits first = (first, false) →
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

/-- **The process ends at the first event that ends it.** From a running state, a run on a machine
whose steps add events as `StepsAddEvent` says adds events whose cut at the first event that ends
the process keeps them all, and finds such an event exactly when the run has ended. -/
public theorem stepN_events {L : LinkTarget} (proved : L.Facts) {env : L.Env}
    (adds : L.StepsAddEvent env) :
    ∀ {steps : Nat} {state last : L.State},
      L.exitStatus state = none →
        L.stepN env steps state = some last →
        ∃ events,
          L.world last = L.world state ++ events ∧
            Reactor.cutAtExit Backend.linuxExits events = (events, (L.exitStatus last).isSome)
  | 0, state, last, running, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, by simp [Reactor.cutAtExit, running]⟩
  | steps + 1, state, last, _, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    have stepEv := adds state middle stepped
    obtain ⟨first, grown, cut⟩ := stepEv.2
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
      obtain ⟨later, grown', cut'⟩ := stepN_events proved adds ended rest
      have firstCut : Reactor.cutAtExit Backend.linuxExits first = (first, false) := by
        simpa [StepEvents, ended] using cut
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩
      rw [cutAtExit_append later firstCut, cut']

/-- A run of `stepN` on a machine whose steps add events as `StepsAddEvent` says is a run of its
semantics, whose trace is the events the run adds. -/
public theorem starN_of_stepN {L : LinkTarget} {env : L.Env} (adds : L.StepsAddEvent env) :
    ∀ {steps : Nat} {state last : L.State},
      L.stepN env steps state = some last →
        ∃ events,
          L.world last = L.world state ++ events ∧ (L.semanticsOn env).StarN steps state events last
  | 0, state, last, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, .refl _⟩
  | steps + 1, state, last, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    have stepEv := adds state middle stepped
    obtain ⟨first, grown, -⟩ := stepEv.2
    obtain ⟨later, grown', run⟩ := starN_of_stepN adds rest
    exact ⟨first ++ later, by rw [grown', grown, List.append_assoc], .step ⟨stepped, grown⟩ run⟩

/-- A run of a machine's semantics is a run of `stepN` on it. -/
public theorem stepN_of_starN {L : LinkTarget} {env : L.Env} :
    ∀ {steps : Nat} {state last : L.State} {trace : List Event},
      (L.semanticsOn env).StarN steps state trace last → L.stepN env steps state = some last
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .step head rest => by
    obtain ⟨stepped, -⟩ := head
    simp only [Backend.SelTarget.stepN, stepped, Option.bind_some]
    exact stepN_of_starN rest

end Millipede.Link

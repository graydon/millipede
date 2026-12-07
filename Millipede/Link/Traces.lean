module

public import Millipede.Link.Headline

/-!
# Trace properties on the machine

`Headline.Holds.traces` says that the machine's finite trace prefixes are exactly the source
reactor's. So a property that every prefix of the source's traces has, every prefix of the
machine's traces has too, with no proof about any pass: `Headline.Holds.prefixTraces_of`.

The source's traces get such a property from the contracts of `init` and `step`, which state
what the events of each call are. `Semantics.Invariant.prefixTraces_always` says that every event
of every trace prefix meets `p` when an invariant of the states lets each step emit only events
that meet `p`.
-/

@[expose] public section

namespace Millipede.Link

open Sim

/-- **Every event meets `p`.** When an invariant of the states of a run lets each step emit only
events that meet `p`, every event of every prefix of a trace from the start meets `p`. The proof
is an induction on the run, from any state where the invariant holds. -/
theorem Semantics.Invariant.prefixTraces_always {sem : Semantics} {start : sem.State}
    {holds : sem.State → Prop} (invariant : Semantics.Invariant sem start holds)
    {p : Event → Prop}
    (emits : ∀ {state next : sem.State} {events : List Event}, holds state →
      sem.Step state events next → ∀ e ∈ events, p e) :
    ∀ trace, sem.PrefixTraces start trace → ∀ e ∈ trace, p e := by
  have run : ∀ {steps : Nat} {first last : sem.State} {trace : List Event}, holds first →
      sem.StarN steps first trace last → ∀ e ∈ trace, p e := by
    intro steps first last trace atFirst run
    induction run with
    | refl => simp
    | step head _ ih =>
      intro e mem
      rcases List.mem_append.mp mem with here | later
      · exact emits atFirst head e here
      · exact ih (invariant.keeps atFirst head) e later
  rintro trace ⟨longer, ⟨rest, rfl⟩, last, steps, reaches⟩ e mem
  exact run invariant.atStart reaches e (List.mem_append_left rest mem)

/-- **Trace properties reach the machine.** Under the headline theorem's conclusion, a property
of every prefix of the source reactor's traces is a property of every prefix of the machine's. -/
theorem Headline.Holds.prefixTraces_of {source machine : Semantics} {sourceStart : source.State}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds source machine sourceStart start stackPointer stackTop stackBound
      stepBound)
    {P : List Event → Prop} (fromSource : ∀ trace, source.PrefixTraces sourceStart trace → P trace) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  fun trace onMachine => fromSource trace ((holds.traces trace).mpr onMachine)

end Millipede.Link

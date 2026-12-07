module

public import Millipede.Core.World

/-!
# Temporal properties of traces

The postcondition of an effectful function names `trace`, the events before the call, and
`events`, the events the call appends. These are finite lists of events, and the operators here
are predicates on them that a contract or a program's invariant uses.

`Always p` says that every event meets `p`, `Eventually p` that some event does, and `Until p q`
that some event meets `q` and every event before the first one that does meets `p`. `Always` is
closed under prefixes, so a property of every prefix of the source's traces that it states holds
of the machine's traces as well, by `Link.Headline.Holds.prefixTraces_of`. `Eventually` and
`Until` are closed under extensions instead, so they hold of the trace of a call once a part of
it has made them true. Every reactor step is bounded, so a response within one step is a property
of that step's events, which its contract states.
-/

@[expose] public section

namespace Millipede.Trace

/-- Every event of the trace meets `p`. -/
def Always (p : Event → Prop) (trace : List Event) : Prop := ∀ e ∈ trace, p e

/-- Some event of the trace meets `p`. -/
def Eventually (p : Event → Prop) (trace : List Event) : Prop := ∃ e ∈ trace, p e

/-- Some event of the trace meets `q`, and every event before the first such meets `p`. -/
def Until (p q : Event → Prop) (trace : List Event) : Prop :=
  ∃ before e after, trace = before ++ e :: after ∧ q e ∧ Always p before

/-- A property of traces that holds of every prefix of a trace it holds of. -/
def PrefixClosed (P : List Event → Prop) : Prop := ∀ t t', t' <+: t → P t → P t'

/-- The event is a call of the extern `name`. -/
def Calls (name : ExternName) (e : Event) : Prop := e.call.name = name

@[simp] theorem always_nil (p : Event → Prop) : Always p [] := by simp [Always]

@[simp] theorem always_cons {p : Event → Prop} {e : Event} {t : List Event} :
    Always p (e :: t) ↔ p e ∧ Always p t := by simp [Always]

@[simp] theorem always_append {p : Event → Prop} {s t : List Event} :
    Always p (s ++ t) ↔ Always p s ∧ Always p t := by
  simp only [Always, List.mem_append]
  grind

/-- `Always` holds of every prefix. -/
theorem always_prefixClosed (p : Event → Prop) : PrefixClosed (Always p) := by
  rintro t t' ⟨rest, rfl⟩ h
  exact (always_append.mp h).1

/-- `Always` of a weaker property follows. -/
theorem Always.mono {p q : Event → Prop} {t : List Event} (h : Always p t)
    (weaker : ∀ e, p e → q e) : Always q t := fun e mem => weaker e (h e mem)

@[simp] theorem eventually_nil (p : Event → Prop) : ¬Eventually p [] := by simp [Eventually]

@[simp] theorem eventually_cons {p : Event → Prop} {e : Event} {t : List Event} :
    Eventually p (e :: t) ↔ p e ∨ Eventually p t := by simp [Eventually]

@[simp] theorem eventually_append {p : Event → Prop} {s t : List Event} :
    Eventually p (s ++ t) ↔ Eventually p s ∨ Eventually p t := by
  simp only [Eventually, List.mem_append]
  grind

/-- `Until` holds of an extension of a trace it holds of. -/
theorem Until.append {p q : Event → Prop} {s : List Event} (h : Until p q s) (t : List Event) :
    Until p q (s ++ t) := by
  obtain ⟨before, e, after, rfl, hq, hp⟩ := h
  exact ⟨before, e, after ++ t, by simp, hq, hp⟩

/-- `Until` holds of a trace with an earlier part that meets `p`. -/
theorem Until.prepend {p q : Event → Prop} {s t : List Event} (hs : Always p s)
    (h : Until p q t) : Until p q (s ++ t) := by
  obtain ⟨before, e, after, rfl, hq, hp⟩ := h
  exact ⟨s ++ before, e, after, by simp, hq, always_append.mpr ⟨hs, hp⟩⟩

/-- A trace on which `p` holds until `q` holds has an event that meets `q`. -/
theorem Until.eventually {p q : Event → Prop} {t : List Event} (h : Until p q t) :
    Eventually q t := by
  obtain ⟨before, e, after, rfl, hq, -⟩ := h
  exact ⟨e, by simp, hq⟩

end Millipede.Trace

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

The past-time operators read a trace from its end: `Previously p` says that the last event meets
`p`, `Since p q` that some event meets `q` and every later one meets `p`, and `Historically P`
that `P` holds of every prefix. Each has a rule for a trace extended by one event, so a program's
invariant can keep it step by step.

A protocol is a `Monitor`: a deterministic automaton over events whose `step` is `none` where the
protocol forbids the event. `Monitor.Accepts` is closed under prefixes, so it is a property that
`prefixTraces_of` carries. A program conforms to a monitor when its root determines the monitor's
state after the trace so far, `Monitor.Conforms`, so the state costs nothing at run time; the
program states that as its trace invariant, and `Monitor.gives` reads it as acceptance.
-/

namespace Millipede.Trace

/-- Every event of the trace meets `p`. -/
@[expose]
public def Always (p : Event → Prop) (trace : List Event) : Prop :=
  ∀ e ∈ trace, p e

/-- Some event of the trace meets `p`. -/
@[expose]
public def Eventually (p : Event → Prop) (trace : List Event) : Prop :=
  ∃ e ∈ trace, p e

/-- Split of a trace around one witness event. This is data. -/
public structure TraceSplit where
  /-- events before the witness event -/
  before : List Event
  /-- witness event -/
  event : Event
  /-- events after the witness event -/
  after : List Event

/-- Proof that `split` breaks `trace` around an event meeting `q` preceded only by events meeting
`p`. This is proof-only evidence. -/
public structure UntilWitness (p q : Event → Prop) (trace : List Event) (split : TraceSplit) :
    Prop where
  /-- the trace equals `split.before ++ split.event :: split.after` -/
  eq : trace = split.before ++ split.event :: split.after
  /-- the witness event meets `q` -/
  meetsQ : q split.event
  /-- every event before the witness meets `p` -/
  beforeP : Always p split.before

/-- Some event of the trace meets `q`, and every event before it meets `p`. -/
@[expose]
public def Until (p q : Event → Prop) (trace : List Event) : Prop :=
  ∃ split, UntilWitness p q trace split

/-- A property of traces that holds of every prefix of a trace it holds of. -/
@[expose]
public def PrefixClosed {α : Type} (P : List α → Prop) : Prop :=
  ∀ t t', t' <+: t → P t → P t'

/-- The event is a call of the extern `name`. -/
@[expose]
public def Calls (name : ExternName) (e : Event) : Prop :=
  e.call.name = name

@[simp]
public theorem always_nil (p : Event → Prop) : Always p [] := by simp [Always]

@[simp]
public theorem always_cons {p : Event → Prop} {e : Event} {t : List Event} :
    Always p (e :: t) ↔ p e ∧ Always p t := by simp [Always]

@[simp]
public theorem always_append {p : Event → Prop} {s t : List Event} :
    Always p (s ++ t) ↔ Always p s ∧ Always p t := by
  simp only [Always, List.mem_append]
  grind

/-- `Always` holds of every prefix. -/
public theorem always_prefixClosed (p : Event → Prop) : PrefixClosed (Always p) := by
  rintro t t' ⟨rest, rfl⟩ h
  exact (always_append.mp h).1

/-- `Always` of a weaker property follows. -/
public theorem Always.mono {p q : Event → Prop} {t : List Event} (h : Always p t)
    (weaker : ∀ e, p e → q e) : Always q t := fun e mem => weaker e (h e mem)

@[simp]
public theorem eventually_nil (p : Event → Prop) : ¬Eventually p [] := by simp [Eventually]

@[simp]
public theorem eventually_cons {p : Event → Prop} {e : Event} {t : List Event} :
    Eventually p (e :: t) ↔ p e ∨ Eventually p t := by simp [Eventually]

@[simp]
public theorem eventually_append {p : Event → Prop} {s t : List Event} :
    Eventually p (s ++ t) ↔ Eventually p s ∨ Eventually p t := by
  simp only [Eventually, List.mem_append]
  grind

/-- `Until` holds of an extension of a trace it holds of. -/
public theorem Until.append {p q : Event → Prop} {s : List Event} (h : Until p q s)
    (t : List Event) : Until p q (s ++ t) := by
  obtain ⟨split, w⟩ := h
  refine ⟨{ split with after := split.after ++ t }, ?_⟩
  exact { eq := by simp [w.eq], meetsQ := w.meetsQ, beforeP := w.beforeP }

/-- `Until` holds of a trace with an earlier part that meets `p`. -/
public theorem Until.prepend {p q : Event → Prop} {s t : List Event} (hs : Always p s)
    (h : Until p q t) : Until p q (s ++ t) := by
  obtain ⟨split, w⟩ := h
  refine ⟨{ split with before := s ++ split.before }, ?_⟩
  exact { eq := by simp [w.eq], meetsQ := w.meetsQ, beforeP := always_append.mpr ⟨hs, w.beforeP⟩ }

/-- A trace on which `p` holds until `q` holds has an event that meets `q`. -/
public theorem Until.eventually {p q : Event → Prop} {t : List Event} (h : Until p q t) :
    Eventually q t := by
  obtain ⟨split, w⟩ := h
  exact ⟨split.event, by simp [w.eq], w.meetsQ⟩

/-- What a trace invariant `inv` over a root and the trace gives: the property `P`, which is closed
under prefixes, holds of the empty trace and holds of every trace in which the invariant holds of
some root. `Link.TraceObligations` carries such a `P` to the machine's traces. This is
proof-only. -/
public structure Gives {R : Type} (inv : R → List Event → Prop) (P : List Event → Prop) : Prop where
  /-- `P` is closed under prefixes -/
  closed : PrefixClosed P
  /-- `P` holds of the empty trace -/
  empty : P []
  /-- the invariant gives `P` -/
  implies : ∀ root trace, inv root trace → P trace

/-! ## Past-time operators -/

/-- The last event of the trace meets `p`. -/
@[expose]
public def Previously (p : Event → Prop) (trace : List Event) : Prop :=
  ∃ e, trace.getLast? = some e ∧ p e

/-- Some event of the trace meets `q`, and every event after the last such meets `p`. -/
@[expose]
public def Since (p q : Event → Prop) (trace : List Event) : Prop :=
  ∃ before e after, trace = before ++ e :: after ∧ q e ∧ Always p after

/-- The property `P` holds of every prefix of the trace. -/
@[expose]
public def Historically (P : List Event → Prop) (trace : List Event) : Prop :=
  ∀ t, t <+: trace → P t

@[simp]
public theorem previously_nil (p : Event → Prop) : ¬Previously p [] := by simp [Previously]

@[simp]
public theorem previously_append_single {p : Event → Prop} {t : List Event} {e : Event} :
    Previously p (t ++ [e]) ↔ p e := by simp [Previously]

@[simp]
public theorem since_nil (p q : Event → Prop) : ¬Since p q [] := by simp [Since]

/-- `Since` after one more event: the event meets `q`, or `Since` held before and the event meets
`p`. -/
@[simp]
public theorem since_append_single {p q : Event → Prop} {t : List Event} {e : Event} :
    Since p q (t ++ [e]) ↔ q e ∨ (Since p q t ∧ p e) := by
  constructor
  · rintro ⟨before, e', after, split, hq, hp⟩
    rcases List.eq_nil_or_concat after with rfl | ⟨after', last, rfl⟩
    · obtain ⟨-, same⟩ := List.append_inj' split rfl
      simp_all
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
      obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      obtain rfl : e = last := by simpa using same
      simp only [List.concat_eq_append, always_append, always_cons, always_nil, and_true] at hp
      exact Or.inr ⟨⟨before, e', after', rfl, hq, hp.1⟩, hp.2⟩
  · rintro (hq | ⟨⟨before, e', after, rfl, hq, hp⟩, he⟩)
    · exact ⟨t, e, [], rfl, hq, by simp⟩
    · exact ⟨before, e', after ++ [e], by simp, hq, by simp [hp, he]⟩

/-- `Historically` holds of every prefix. -/
public theorem historically_prefixClosed (P : List Event → Prop) : PrefixClosed (Historically P) :=
  fun _ _ shorter h t isPrefix => h t (isPrefix.trans shorter)

/-- A property that holds historically holds now. -/
public theorem Historically.now {P : List Event → Prop} {t : List Event} (h : Historically P t) :
    P t :=
  h t (List.prefix_refl t)

/-! ## Monitors

A monitor is a deterministic automaton over events, which reads a trace one event at a time and
refuses it at the first event its state has no transition for. The traces a monitor accepts are
closed under prefixes, so a protocol stated as a monitor is a property that the headline theorem
carries to the machine. A program conforms to a protocol when its trace invariant says that the
monitor, run on the trace, reaches a state that is a function of the root. That function reads the
root's data, so the monitor costs nothing at run time.
-/

/-- A deterministic automaton over letters, which are events unless `α` says otherwise: its start
state and its transition, `none` where it refuses the letter. This is proof-only data. -/
public structure Monitor (σ : Type) (α : Type := Event) where
  /-- the state before any letter -/
  start : σ
  /-- the state after one more letter, or `none` when the monitor refuses it -/
  step : σ → α → Option σ

namespace Monitor

-- the states of a monitor
variable {σ : Type}
-- the letters a monitor reads
variable {α : Type}

/-- The state after the events of a trace, from `state`, or `none` when the monitor refuses one
of them. -/
@[expose]
public def run (m : Monitor σ α) (state : σ) : List α → Option σ
  | [] => some state
  | e :: rest =>
    match m.step state e with
    | some next => m.run next rest
    | none => none

/-- The monitor accepts the trace: it refuses none of its events. -/
@[expose]
public def Accepts (m : Monitor σ α) (trace : List α) : Prop :=
  ∃ state, m.run m.start trace = some state

/-- The root `root` conforms to the monitor after the trace: the monitor, run on the trace from
its start, reaches the state `view` gives the root. -/
@[expose]
public def Conforms {R : Type} (m : Monitor σ α) (view : R → σ) (root : R) (trace : List α) :
    Prop :=
  m.run m.start trace = some (view root)

@[simp, grind =]
public theorem run_nil (m : Monitor σ α) (state : σ) : m.run state [] = some state :=
  rfl

@[simp, grind =]
public theorem run_cons (m : Monitor σ α) (state : σ) (e : α) (rest : List α) :
    m.run state (e :: rest) = (m.step state e).bind (m.run · rest) := by
  simp only [run]
  cases m.step state e <;> rfl

@[grind =]
public theorem run_append (m : Monitor σ α) (state : σ) (t u : List α) :
    m.run state (t ++ u) = (m.run state t).bind (m.run · u) := by
  induction t generalizing state with
  | nil => rfl
  | cons e t ih => cases h : m.step state e <;> simp [h, ih]

/-- The traces a monitor accepts are closed under prefixes. -/
public theorem accepts_prefixClosed (m : Monitor σ α) : PrefixClosed m.Accepts := by
  rintro t t' ⟨rest, rfl⟩ ⟨state, h⟩
  rw [run_append] at h
  cases found : m.run m.start t' with
  | none => simp [found] at h
  | some s => exact ⟨s, found⟩

/-- A root that conforms after a trace accepted by the monitor. -/
public theorem Conforms.accepts {R : Type} {m : Monitor σ α} {view : R → σ} {root : R} {t : List α}
    (h : m.Conforms view root t) : m.Accepts t :=
  ⟨view root, h⟩

/-- A root conforms after the events of a first call, when the monitor runs on them from its
start to the state of the root after the call. -/
public theorem Conforms.init {R : Type} {m : Monitor σ α} {view : R → σ} {root : R}
    {events : List α} (h : m.run m.start events = some (view root)) : m.Conforms view root events :=
  h

/-- A step keeps conformance: when the root conforms after a trace and the monitor runs on the
step's events from the root's state to the state of the root after the step, the new root
conforms after the longer trace. -/
-- readability-allow: binders (public dot-notation method on 4-parameter Monitor.Conforms)
public theorem Conforms.step {R : Type} {m : Monitor σ α} {view : R → σ} {root root' : R}
    {t events : List α} (h : m.Conforms view root t)
    (runs : m.run (view root) events = some (view root')) :
    m.Conforms view root' (t ++ events) := by
  unfold Conforms at h ⊢
  rw [run_append, h, Option.bind_some, runs]

/-- Conformance to a monitor gives the traces the monitor accepts. -/
public theorem gives {R : Type} (m : Monitor σ) (view : R → σ) :
    Gives (m.Conforms view) m.Accepts where
  closed := m.accepts_prefixClosed
  empty := ⟨m.start, rfl⟩
  implies _ _ h := h.accepts

/-- The monitor `m` read through `letters`, which gives the letters of `m` that each letter of
another alphabet stands for, or `none` for a letter the pulled-back monitor refuses. The
pulled-back monitor moves on a letter as `m` moves on the letters it stands for. -/
@[expose]
public def comap {β : Type} (m : Monitor σ α) (letters : β → Option (List α)) : Monitor σ β where
  start := m.start
  step state b := (letters b).bind (m.run state)

/-- A run of a pulled-back monitor is a run of the monitor over the letters the trace stands
for. -/
public theorem run_of_comap {β : Type} {m : Monitor σ α} {letters : β → Option (List α)} :
    ∀ {state final : σ} {t : List β},
      (m.comap letters).run state t = some final →
        m.run state (t.filterMap letters).flatten = some final
  | _, _, [], h => h
  | state, final, b :: rest, h => by
    -- the first letter stands for `word`, after which the rest runs from the state `word` reaches
    rw [run_cons] at h
    cases found : letters b with
    | none => simp [comap, found] at h
    | some word =>
      cases reached : m.run state word with
      | none => simp [comap, found, reached] at h
      | some next =>
        simp only [comap, found, reached, Option.bind_some] at h
        simp [found, run_append, reached, run_of_comap h]

end Monitor

end Millipede.Trace

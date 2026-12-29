module

public import Millipede.Link.Headline
public import Millipede.Meta.Effect
public import Millipede.Core.SemProofs

/-!
# Trace properties on the machine

`Headline.Holds.traces` says that the machine's finite trace prefixes are exactly the source
reactor's. So a property that every prefix of the source's traces has, every prefix of the
machine's traces has too, with no proof about any pass: `Headline.Holds.prefixTraces_of`.

The source's traces get such a property from the contracts of `init` and `step`, which state
what the events of each call are.

A program's trace invariant relates its root to the trace so far. `TraceObligations` states that
`init` establishes it and `step` preserves it, where each event meets the assumptions the externs'
contracts make, and that it gives a property `P` closed under prefixes.
`SourceObligations.prefixTraces_of` then gives `P` of every trace prefix of the source reactor
whose oracle meets the assumptions (`OracleMeets`), and `Headline.Holds.prefixTraces_of_invariant`
of the machine's. `TraceObligations.ofReactor` reads the obligations that `mp program` states over
Lean values (`Effect.ReactorTraces`) as these over Core values.
-/

namespace Millipede.Link

open Sim

/-- **Trace properties reach the machine.** Under the headline theorem's conclusion, a property
of every prefix of the source reactor's traces is a property of every prefix of the machine's. -/
-- readability-allow: binders (dot-notation method on 8-parameter public Headline.Holds)
public theorem Headline.Holds.prefixTraces_of {source machine : Semantics}
    {sourceStart : source.State} {start : machine.State} {stackPointer : machine.State → Nat}
    {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds :
      Headline.Holds source machine sourceStart start stackPointer stackTop stackBound stepBound)
    {P : List Event → Prop}
    (fromSource : ∀ trace, source.PrefixTraces sourceStart trace → P trace) :
    ∀ trace, machine.PrefixTraces start trace → P trace := fun trace onMachine =>
  fromSource trace ((holds.traces trace).mpr onMachine)

/-! ## Trace invariants of programs -/

/-- The world `after` is the world `before` followed by events that each meet `assumed`. -/
def AppendsMeeting (assumed : Event → Prop) (before after : World) : Prop :=
  ∃ events : List Event, after = before ++ events ∧ Trace.Always assumed events

/-- Appending events that meet `assumed` is reflexive and transitive. -/
theorem appendsMeeting_order (assumed : Event → Prop) : Core.WorldOrder (AppendsMeeting assumed)
    where
  refl _ := ⟨[], by simp, by simp⟩
  trans := by
    rintro _ _ _ ⟨first, rfl, ok⟩ ⟨second, rfl, ok'⟩
    exact ⟨first ++ second, by simp, Trace.always_append.mpr ⟨ok, ok'⟩⟩

/-- The oracle answers every call so that its event meets `assumed`: the assumptions about the
world that the ledger lists hold of it. -/
@[expose]
public def OracleMeets (oracle : Oracle) (assumed : Event → Prop) : Prop :=
  ∀ world call, assumed ⟨call, oracle world call⟩

/-- Every call that `env` answers appends only events that meet `assumed`. -/
def EnvAppendsMeeting (assumed : Event → Prop) (env : Core.Env) : Prop :=
  ∀ sym args world r, env sym args world = some r → AppendsMeeting assumed world r.world

/-- Extending meanings whose calls append only events that meet `assumed` by functions against an
oracle that meets `assumed` keeps that: each function's meaning keeps the relation, because its
callees' meanings and its extern calls do (`Core.Fn.meaning_keeps`). -/
theorem extendEnv_appendsMeeting {assumed : Event → Prop} {width : Core.Width} {oracle : Oracle}
    (meets : OracleMeets oracle assumed) :
    ∀ (fns : List Core.Fn) (before : Core.Env),
      EnvAppendsMeeting assumed before →
        EnvAppendsMeeting assumed (extendEnv width oracle before fns)
  | [], _, h => h
  | f :: fns, before, h => by
    apply extendEnv_appendsMeeting meets fns
    intro sym args world r called
    simp only at called
    split at called
    · refine Core.Fn.meaning_keeps (appendsMeeting_order assumed) (fun s _ => h s) ?_ called
      intro name sig args world res mem extern
      obtain ⟨_, _, rest⟩ := Effect.callExtern_answered extern
      obtain ⟨_, _, rest⟩ := rest
      obtain ⟨hworld, -⟩ := rest
      exact ⟨_, hworld, by simp [meets _ _]⟩
    · exact h sym args world r called

/-- The meanings of a program's source, against an oracle that meets `assumed`, append only events
that meet it. -/
theorem Sources.appendsMeeting {width : Core.Width} {contracts : String → Core.Contract}
    {meaning : Oracle → Core.Env} {specs : Core.Specs}
    (sources : Sources width contracts meaning specs) :
    ∀ {assumed : Event → Prop} {oracle : Oracle},
      OracleMeets oracle assumed → EnvAppendsMeeting assumed (meaning oracle) := by
  intro assumed oracle meets
  induction sources with
  | empty =>
    intro sym args world res called
    cases called
  | add module _ _ _ ih => exact extendEnv_appendsMeeting meets module.fns _ ih

/-- Events of which none ends the process are cut nowhere. -/
theorem Reactor.cutAtExit_of_continues {exits : ExternCall → Bool} :
    ∀ {events},
      (Reactor.cutAtExit exits events).2 = false → (Reactor.cutAtExit exits events).1 = events
  | [], _ => rfl
  | e :: rest, h => by
    by_cases ends : exits e.call = true
    · simp [Reactor.cutAtExit, ends] at h
    · simp only [Reactor.cutAtExit, ends, Bool.false_eq_true, ite_false] at h ⊢
      rw [Reactor.cutAtExit_of_continues h]

/-- A run of steps that each keep `holds` and append their events to `world` keeps `holds` and
appends its trace to `world`. -/
theorem Semantics.StarN.keeps_world {sem : Semantics} {holds : sem.State → Prop}
    {world : sem.State → World}
    (step :
      ∀ {state next : sem.State} {events : List Event},
        holds state →
          sem.Step state events next → holds next ∧ world next = world state ++ events) :
    ∀ {steps : Nat} {first last : sem.State} {trace : List Event},
      holds first →
        sem.StarN steps first trace last → holds last ∧ world last = world first ++ trace := by
  intro steps first last trace known reaches
  induction reaches with
  | refl => exact ⟨known, by simp⟩
  | step head _ ih =>
    obtain ⟨known', world'⟩ := step known head
    obtain ⟨known'', world''⟩ := ih known'
    exact ⟨known'', by rw [world'', world', List.append_assoc]⟩

/-- The world of a reactor state. -/
@[expose]
public def Reactor.State.world : Reactor.State → World
  | .beforeInit _ world | .running _ world | .ended world => world

/-- A call of a reactor function, `init` or `step`, with Core contract `contract` keeps the trace
invariant `inv` from the root `root` and the world `world`: every outcome that the contract
allows, whose events meet `assumed`, leaves a final root and a world in which `inv` holds. -/
@[expose]
public def KeepsTrace (width : Core.Width) (contract : Core.Contract) (assumed : Event → Prop)
    (inv : Core.Val → World → Prop) (root : Core.Val) (world : World) : Prop :=
  ∀ root' r events,
    contract.requires width [root] →
      contract.ensures width [root] world r →
      r.finals = [root'] →
      r.world = world ++ events → Trace.Always assumed events → inv root' r.world

/-- The obligations of a trace invariant `inv` of a program, over the Core values of its root:
`init` establishes it from the empty world, `step` preserves it, and it gives the property `P`,
each under the assumptions `assumed` about the world. This is proof-only evidence. -/
public structure TraceObligations (toolchain : Toolchain) (entry : ProgramEntry)
    (program : ProgramSpecs) (assumed : Event → Prop) (inv : Core.Val → World → Prop)
    (P : List Event → Prop) : Prop where
  /-- `init` establishes the invariant from the root's starting value -/
  establishes :
    ∀ root,
      entry.rootStart toolchain.width = some root →
        KeepsTrace toolchain.width (program.contracts entry.init) assumed inv root []
  /-- `step` preserves the invariant -/
  preserves :
    ∀ root world,
      inv root world →
        KeepsTrace toolchain.width (program.contracts entry.step) assumed inv root world
  /-- the invariant gives `P` -/
  gives : Trace.Gives inv P

/-- What the source reactor knows of the trace at a state, under a trace invariant `inv` that gives
`P`: before `init` the world is empty, between calls of `step` the invariant holds of the root and
the world, and an ended run's world meets `P`. -/
@[expose]
public def TraceObligations.AtState (inv : Core.Val → World → Prop) (P : List Event → Prop) :
    Reactor.State → Prop
  | .beforeInit _ world => world = []
  | .running root world => inv root world
  | .ended world => P world

/-- One call of `init` or `step` preserves the trace invariant and appends its events to the
reactor's world. -/
private theorem reactorCall_keeps_trace {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) :
    ∀ {assumed : Event → Prop} {inv : Core.Val → World → Prop} {P : List Event → Prop},
      TraceObligations toolchain entry program assumed inv P →
        ∀ {oracle : Oracle},
          OracleMeets oracle assumed →
            ∀ sym root world events next,
              program.specs sym =
                  some { sig := entry.reactorSig, contract := program.contracts sym } →
                entry.root.admits toolchain.width root = true →
                (program.contracts sym).requires toolchain.width [root] →
                KeepsTrace toolchain.width (program.contracts sym) assumed inv root world →
                Reactor.call toolchain.exits (meaning oracle) sym root world =
                  some { events, next } →
                TraceObligations.AtState inv P next ∧ next.world = world ++ events := by
  intro assumed inv P traces oracle meets sym root world events next spec admits requires keeps
    called
  obtain ⟨root', world', callOut⟩ :=
    reactorCall_of_holds (obligations.functions.meets oracle sym _ spec) (world := world) admits
      requires
  obtain ⟨added, rfl, good⟩ :=
    obligations.functions.appendsMeeting meets sym [root] world _ callOut.called
  have kept := keeps root' _ added requires callOut.ensures rfl rfl good
  simp only [Reactor.call, callOut.called, List.drop_left, Option.some.injEq,
    Reactor.Transition.mk.injEq] at called
  obtain ⟨rfl, rfl⟩ := called
  by_cases ends : (Reactor.cutAtExit toolchain.exits added).2 = true
  · simp only [ends, ite_true, TraceObligations.AtState, Reactor.State.world, and_true]
    exact
      traces.gives.closed _ _
        ((List.prefix_append_right_inj world).mpr (Reactor.cutAtExit_prefix _ added))
        (traces.gives.implies _ _ kept)
  · simp only [ends, Bool.false_eq_true, ite_false, TraceObligations.AtState, Reactor.State.world,
      Reactor.cutAtExit_of_continues (Bool.of_not_eq_true ends), and_true]
    exact kept

/-- One step of the source reactor preserves both `SourceObligations.AtState` and
`TraceObligations.AtState`, and appends its events to the reactor's world. -/
private theorem reactorStep_keeps_trace {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) :
    ∀ {assumed : Event → Prop} {inv : Core.Val → World → Prop} {P : List Event → Prop},
      TraceObligations toolchain entry program assumed inv P →
        ∀ {oracle : Oracle},
          OracleMeets oracle assumed →
            ∀ {state next : Reactor.State} {events : List Event},
              (SourceObligations.AtState toolchain entry program state ∧
                  TraceObligations.AtState inv P state) →
                (Reactor.semantics toolchain.exits (meaning oracle) entry).Step state events next →
                (SourceObligations.AtState toolchain entry program next ∧
                    TraceObligations.AtState inv P next) ∧
                  next.world = state.world ++ events := by
  intro assumed inv P traces oracle meets state next events known taken
  rcases obligations.progress oracle known.1 with ⟨world, rfl⟩ | ⟨events', next', taken', known'⟩
  · simp [Reactor.transition] at taken
  change
    Reactor.transition toolchain.exits (meaning oracle) entry state = some { events, next } at taken
  rw [taken', Option.some.injEq, Reactor.Transition.mk.injEq] at taken
  obtain ⟨rfl, rfl⟩ := taken
  have called : TraceObligations.AtState inv P next' ∧ next'.world = state.world ++ events' := by
    cases state with
    | beforeInit root
      world =>
      obtain ⟨admits, requires⟩ := obligations.initRequires root known.1
      obtain rfl : world = [] := known.2
      exact
        reactorCall_keeps_trace obligations traces meets _ root [] _ _ obligations.initSpec admits
          requires (traces.establishes root known.1) taken'
    | running root world =>
      exact
        reactorCall_keeps_trace obligations traces meets _ root world _ _ obligations.stepSpec
          known.1.1 (obligations.stepRequires root known.1.2) (traces.preserves root world known.2)
          taken'
    | ended world => simp [Reactor.transition] at taken'
  exact ⟨⟨known', called.1⟩, called.2⟩

/-- **Every source trace meets `P`.** When a program's source meets its obligations and a trace
invariant that gives `P`, every prefix of every trace of its reactor meets `P`, under an oracle
that meets the assumptions about the world. Each call of `init` or `step` appends events that meet
the assumptions, by `Sources.appendsMeeting`, so the call keeps the invariant, and the events up
to an exit are a prefix of a world in which the invariant holds. A run from the start therefore
ends in a state whose world is its trace and meets `P`, and `P` is closed under prefixes. -/
public theorem SourceObligations.prefixTraces_of {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) :
    ∀ {assumed : Event → Prop} {inv : Core.Val → World → Prop} {P : List Event → Prop},
      TraceObligations toolchain entry program assumed inv P →
        ∀ {oracle : Oracle},
          OracleMeets oracle assumed →
            ∀ {start : Reactor.State},
              Reactor.start toolchain.width entry = some start →
                ∀ trace,
                  (Reactor.semantics toolchain.exits (meaning oracle) entry).PrefixTraces start
                      trace →
                    P trace := by
  intro assumed inv P traces oracle meets start starts trace pref
  let Known (state : Reactor.State) : Prop :=
    SourceObligations.AtState toolchain entry program state ∧ TraceObligations.AtState inv P state
  have atStart : Known start ∧ start.world = [] := by
    simp only [Reactor.start, Option.map_eq_some_iff] at starts
    obtain ⟨root, found, rfl⟩ := starts
    exact ⟨⟨found, rfl⟩, rfl⟩
  rcases pref with ⟨longer, shorter, last, steps, reaches⟩
  -- a run keeps what is known, and its trace is what it appends to the world
  obtain ⟨⟨-, known⟩, world⟩ :=
    Semantics.StarN.keeps_world (sem := Reactor.semantics toolchain.exits (meaning oracle) entry)
      (holds := Known) (world := Reactor.State.world)
      (reactorStep_keeps_trace obligations traces meets) atStart.1 reaches
  rw [atStart.2, List.nil_append] at world
  apply traces.gives.closed longer trace shorter
  cases last with
  | beforeInit _ w =>
    obtain rfl : w = longer := world
    have hEmpty : w = [] := known
    rw [hEmpty]
    exact traces.gives.empty
  | running root w =>
    rw [← world]
    exact traces.gives.implies _ _ known
  | ended w =>
    rw [← world]
    exact known

/-- The trace invariant over Core values of a trace invariant `inv` over the Lean values of the
root: it holds of a Core root that encodes a Lean root of which `inv` holds. -/
@[expose]
public def coreInvariant {R : Type} [Data R] (inv : R → World → Prop) (root : Core.Val)
    (world : World) : Prop :=
  ∃ r : R, root = Data.toVal r ∧ inv r world

/-- **The obligations over Lean values give those over Core values.** When `init` and `step` have
the Core contracts that `mp def` makes of their contracts over Lean values, the obligations that
`mp program` states of a trace invariant over Lean values, `Effect.ReactorTraces`, give the
obligations of its invariant over Core values. A Core root that the invariant holds of encodes a
Lean root, so the postcondition of the call reads its final value as a Lean root. -/
public theorem TraceObligations.ofReactor {toolchain : Toolchain} {entry : ProgramEntry}
    {program : ProgramSpecs} {R : Type} [Data R] :
    ∀ {init step : Effect.ReactorContract R} {assumed : Event → Prop} {inv : R → World → Prop}
      {P : List Event → Prop},
      Effect.ReactorTraces init step assumed inv →
        Trace.Gives inv P →
        (program.contracts entry.init = (init.spec entry.reactorSig).contract ∧
          program.contracts entry.step = (step.spec entry.reactorSig).contract) →
        TraceObligations toolchain entry program assumed (coreInvariant inv) P := by
  intro init step assumed inv P traces gives contracts
  refine ⟨?_, ?_, ?_⟩
  · intro root _ root' r events requires ensures finals hworld good
    rw [contracts.1] at requires ensures
    obtain ⟨x, hx, pre⟩ := requires
    obtain ⟨resPair, added, rest⟩ := ensures x hx pre
    rcases resPair with ⟨u, out⟩
    obtain ⟨henc, hworld', post⟩ := rest
    simp only [Prod.mk.injEq] at henc
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [finals, List.cons.injEq] at henc
    refine ⟨out, henc.2.1.symm, ?_⟩
    rw [hworld, List.nil_append]
    exact traces.establishes _ x out events pre good post
  · intro root world known root' r events _ ensures finals hworld good
    obtain ⟨x, rfl, holds⟩ := known
    rw [contracts.2] at ensures
    have pre := traces.enables x world holds
    obtain ⟨resPair, added, rest⟩ := ensures x rfl pre
    rcases resPair with ⟨u, out⟩
    obtain ⟨henc, hworld', post⟩ := rest
    simp only [Prod.mk.injEq] at henc
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [finals, List.cons.injEq] at henc
    refine ⟨out, henc.2.1.symm, ?_⟩
    rw [hworld]
    exact traces.preserves _ x out world events holds pre good post
  · exact
      { closed := gives.closed, empty := gives.empty,
        implies := fun _ trace ⟨r, _, holds⟩ => gives.implies r trace holds }

/-- **Trace invariants reach the machine.** Under the headline theorem's conclusion, when a
program's source meets its obligations and a trace invariant that gives `P`, every prefix of the
machine's trace meets `P`, under an oracle that meets the assumptions about the world. -/
-- readability-allow: binders (dot-notation method on 8-parameter public Headline.Holds)
public theorem Headline.Holds.prefixTraces_of_invariant {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {entry : ProgramEntry} {program : ProgramSpecs} {oracle : Oracle}
    {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds :
      Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine sourceStart
        start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning entry program) {assumed : Event → Prop}
    {inv : Core.Val → World → Prop} {P : List Event → Prop}
    (traces : TraceObligations toolchain entry program assumed inv P)
    (meets : OracleMeets oracle assumed)
    (starts : Reactor.start toolchain.width entry = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  holds.prefixTraces_of (obligations.prefixTraces_of traces meets starts)

end Millipede.Link

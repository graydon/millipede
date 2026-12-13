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
what the events of each call are. `Semantics.Invariant.prefixTraces_always` says that every event
of every trace prefix meets `p` when an invariant of the states lets each step emit only events
that meet `p`.

A program's trace invariant relates its root to the trace so far. `TraceObligations` states that
`init` establishes it and `step` preserves it, where each event meets the assumptions the externs'
contracts make, and that it gives a property `P` closed under prefixes.
`SourceObligations.prefixTraces_of` then gives `P` of every trace prefix of the source reactor
whose oracle meets the assumptions (`OracleMeets`), and `Headline.Holds.prefixTraces_of_invariant`
of the machine's. `TraceObligations.ofReactor` reads the obligations that `mp program` states over
Lean values (`Effect.ReactorTraces`) as these over Core values.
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

/-! ## Trace invariants of programs -/

/-- The world `after` is the world `before` followed by events that each meet `assumed`. -/
def AppendsMeeting (assumed : Event → Prop) (before after : World) : Prop :=
  ∃ events : List Event, after = before ++ events ∧ Trace.Always assumed events

/-- Appending events that meet `assumed` is reflexive and transitive. -/
theorem appendsMeeting_order (assumed : Event → Prop) :
    Core.WorldOrder (AppendsMeeting assumed) where
  refl _ := ⟨[], by simp, by simp⟩
  trans := by
    rintro _ _ _ ⟨first, rfl, ok⟩ ⟨second, rfl, ok'⟩
    exact ⟨first ++ second, by simp, Trace.always_append.mpr ⟨ok, ok'⟩⟩

/-- The oracle answers every call so that its event meets `assumed`: the assumptions about the
world that the ledger lists hold of it. -/
def OracleMeets (oracle : Oracle) (assumed : Event → Prop) : Prop :=
  ∀ world call, assumed ⟨call, oracle world call⟩

/-- Every call that `env` answers appends only events that meet `assumed`. -/
def EnvAppendsMeeting (assumed : Event → Prop) (env : Core.Env) : Prop :=
  ∀ sym args world r, env sym args world = some r → AppendsMeeting assumed world r.world

/-- Extending meanings whose calls append only events that meet `assumed` by functions against an
oracle that meets `assumed` keeps that: each function's meaning keeps the relation, because its
callees' meanings and its extern calls do (`Core.Fn.meaning_keeps`). -/
theorem extendEnv_appendsMeeting {assumed : Event → Prop} {width : Core.Width} {oracle : Oracle}
    (meets : OracleMeets oracle assumed) :
    ∀ (fns : List Core.Fn) (before : Core.Env), EnvAppendsMeeting assumed before →
      EnvAppendsMeeting assumed (extendEnv width oracle before fns)
  | [], _, h => h
  | f :: fns, before, h => by
    apply extendEnv_appendsMeeting meets fns
    intro sym args world r called
    simp only at called
    split at called
    · refine Core.Fn.meaning_keeps (appendsMeeting_order assumed) (fun s _ => h s) ?_ called
      intro _ _ _ _ _ _ extern
      obtain ⟨_, _, _, _, hworld, _⟩ := Effect.callExtern_answered extern
      exact ⟨_, hworld, by simp [meets _ _]⟩
    · exact h sym args world r called

/-- The meanings of a program's source, against an oracle that meets `assumed`, append only events
that meet it. -/
theorem Sources.appendsMeeting {width : Core.Width} {contracts : String → Core.Contract}
    {meaning : Oracle → Core.Env} {specs : Core.Specs}
    (sources : Sources width contracts meaning specs) {assumed : Event → Prop} {oracle : Oracle}
    (meets : OracleMeets oracle assumed) : EnvAppendsMeeting assumed (meaning oracle) := by
  induction sources with
  | empty => intro _ _ _ _ called; cases called
  | add module _ _ _ ih => exact extendEnv_appendsMeeting meets module.fns _ ih

/-- The events up to the first that ends the process are a prefix of the events. -/
theorem Reactor.cutAtExit_prefix (exits : ExternCall → Bool) :
    ∀ events, (Reactor.cutAtExit exits events).1 <+: events
  | [] => List.prefix_refl _
  | e :: rest => by
    simp only [Reactor.cutAtExit]
    split
    · exact ⟨rest, rfl⟩
    · exact (List.prefix_cons_inj e).mpr (Reactor.cutAtExit_prefix exits rest)

/-- Events of which none ends the process are cut nowhere. -/
theorem Reactor.cutAtExit_of_continues {exits : ExternCall → Bool} :
    ∀ {events}, (Reactor.cutAtExit exits events).2 = false →
      (Reactor.cutAtExit exits events).1 = events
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
    (step : ∀ {state next : sem.State} {events : List Event}, holds state →
      sem.Step state events next → holds next ∧ world next = world state ++ events) :
    ∀ {steps : Nat} {first last : sem.State} {trace : List Event}, holds first →
      sem.StarN steps first trace last → holds last ∧ world last = world first ++ trace := by
  intro steps first last trace known reaches
  induction reaches with
  | refl => exact ⟨known, by simp⟩
  | step head _ ih =>
    obtain ⟨known', world'⟩ := step known head
    obtain ⟨known'', world''⟩ := ih known'
    exact ⟨known'', by rw [world'', world', List.append_assoc]⟩

/-- The world of a reactor state. -/
def Reactor.State.world : Reactor.State → World
  | .beforeInit _ world | .running _ world | .ended world => world

/-- A call of a reactor function, `init` or `step`, with Core contract `contract` keeps the trace
invariant `inv` from the root `root` and the world `world`: every outcome that the contract
allows, whose events meet `assumed`, leaves a final root and a world in which `inv` holds. -/
def KeepsTrace (width : Core.Width) (contract : Core.Contract) (assumed : Event → Prop)
    (inv : Core.Val → World → Prop) (root : Core.Val) (world : World) : Prop :=
  ∀ root' r events, contract.requires width [root] → contract.ensures width [root] world r →
    r.finals = [root'] → r.world = world ++ events → Trace.Always assumed events →
    inv root' r.world

/-- The obligations of a trace invariant `inv` of a program, over the Core values of its root:
`init` establishes it from the empty world, `step` preserves it, and it gives the property `P`,
each under the assumptions `assumed` about the world. This is proof-only evidence. -/
structure TraceObligations (toolchain : Toolchain) (entry : ProgramEntry) (program : ProgramSpecs)
    (assumed : Event → Prop) (inv : Core.Val → World → Prop) (P : List Event → Prop) : Prop where
  /-- `init` establishes the invariant from the root's starting value -/
  establishes : ∀ root, entry.rootStart toolchain.width = some root →
    KeepsTrace toolchain.width (program.contracts entry.init) assumed inv root []
  /-- `step` preserves the invariant -/
  preserves : ∀ root world, inv root world →
    KeepsTrace toolchain.width (program.contracts entry.step) assumed inv root world
  /-- the invariant gives `P` -/
  gives : Trace.Gives inv P

/-- What the source reactor knows of the trace at a state, under a trace invariant `inv` that gives
`P`: before `init` the world is empty, between calls of `step` the invariant holds of the root and
the world, and an ended run's world meets `P`. -/
def TraceObligations.AtState (inv : Core.Val → World → Prop) (P : List Event → Prop) :
    Reactor.State → Prop
  | .beforeInit _ world => world = []
  | .running root world => inv root world
  | .ended world => P world

/-- **Every source trace meets `P`.** When a program's source meets its obligations and a trace
invariant that gives `P`, every prefix of every trace of its reactor meets `P`, under an oracle
that meets the assumptions about the world. Each call of `init` or `step` appends events that meet
the assumptions, by `Sources.appendsMeeting`, so the call keeps the invariant, and the events up
to an exit are a prefix of a world in which the invariant holds. A run from the start therefore
ends in a state whose world is its trace and meets `P`, and `P` is closed under prefixes. -/
theorem SourceObligations.prefixTraces_of {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) {assumed : Event → Prop}
    {inv : Core.Val → World → Prop} {P : List Event → Prop}
    (traces : TraceObligations toolchain entry program assumed inv P) {oracle : Oracle}
    (meets : OracleMeets oracle assumed) {start : Reactor.State}
    (starts : Reactor.start toolchain.width entry = some start) :
    ∀ trace, (Reactor.semantics toolchain.exits (meaning oracle) entry).PrefixTraces start trace →
      P trace := by
  let Known (state : Reactor.State) : Prop :=
    SourceObligations.AtState toolchain entry program state ∧
      TraceObligations.AtState inv P state
  -- one call of `init` or `step` keeps what is known of the trace, and appends its events
  have call : ∀ sym root world events next,
      program.specs sym = some { sig := entry.reactorSig, contract := program.contracts sym } →
      entry.root.admits toolchain.width root = true →
      (program.contracts sym).requires toolchain.width [root] →
      KeepsTrace toolchain.width (program.contracts sym) assumed inv root world →
      Reactor.call toolchain.exits (meaning oracle) sym root world = some { events, next } →
      TraceObligations.AtState inv P next ∧ next.world = world ++ events := by
    intro sym root world events next spec admits requires keeps called
    obtain ⟨root', world', hcall, -, ensures⟩ := reactorCall_of_holds (world := world)
      (obligations.functions.meets oracle sym _ spec) admits requires
    obtain ⟨added, rfl, good⟩ :=
      obligations.functions.appendsMeeting meets sym [root] world _ hcall
    have kept := keeps root' _ added requires ensures rfl rfl good
    simp only [Reactor.call, hcall, List.drop_left, Option.some.injEq,
      Reactor.Transition.mk.injEq] at called
    obtain ⟨rfl, rfl⟩ := called
    by_cases ends : (Reactor.cutAtExit toolchain.exits added).2 = true
    · simp only [ends, ite_true, TraceObligations.AtState, Reactor.State.world, and_true]
      exact traces.gives.closed _ _ ((List.prefix_append_right_inj world).mpr
        (Reactor.cutAtExit_prefix _ added)) (traces.gives.implies _ _ kept)
    · simp only [ends, Bool.false_eq_true, ite_false, TraceObligations.AtState,
        Reactor.State.world, Reactor.cutAtExit_of_continues (Bool.of_not_eq_true ends), and_true]
      exact kept
  -- one step of the reactor keeps what is known, and appends its events to the world
  have step : ∀ {state next : Reactor.State} {events : List Event}, Known state →
      (Reactor.semantics toolchain.exits (meaning oracle) entry).Step state events next →
        Known next ∧ next.world = state.world ++ events := by
    intro state next events known taken
    rcases obligations.progress oracle known.1 with
      ⟨world, rfl⟩ | ⟨events', next', taken', known'⟩
    · simp [Reactor.transition] at taken
    change Reactor.transition _ _ _ _ = _ at taken
    rw [taken', Option.some.injEq, Reactor.Transition.mk.injEq] at taken
    obtain ⟨rfl, rfl⟩ := taken
    have called : TraceObligations.AtState inv P next' ∧ next'.world = state.world ++ events' := by
      cases state with
      | beforeInit root world =>
        obtain ⟨admits, requires⟩ := obligations.initRequires root known.1
        obtain rfl : world = [] := known.2
        exact call _ root [] _ _ obligations.initSpec admits requires
          (traces.establishes root known.1) taken'
      | running root world =>
        exact call _ root world _ _ obligations.stepSpec known.1.1
          (obligations.stepRequires root known.1.2) (traces.preserves root world known.2) taken'
      | ended world => simp [Reactor.transition] at taken'
    exact ⟨⟨known', called.1⟩, called.2⟩
  have atStart : Known start ∧ start.world = [] := by
    simp only [Reactor.start, Option.map_eq_some_iff] at starts
    obtain ⟨root, found, rfl⟩ := starts
    exact ⟨⟨found, rfl⟩, rfl⟩
  rintro trace ⟨longer, shorter, last, steps, reaches⟩
  -- a run keeps what is known, and its trace is what it appends to the world
  obtain ⟨⟨-, known⟩, world⟩ := Semantics.StarN.keeps_world
    (sem := Reactor.semantics toolchain.exits (meaning oracle) entry) (holds := Known)
    (world := Reactor.State.world) step atStart.1 reaches
  rw [atStart.2, List.nil_append] at world
  apply traces.gives.closed longer trace shorter
  cases last with
  | beforeInit _ w =>
    obtain rfl : w = longer := world
    exact (known : w = []) ▸ traces.gives.empty
  | running root w => exact world ▸ traces.gives.implies _ _ known
  | ended w => exact world ▸ known

/-- The trace invariant over Core values of a trace invariant `inv` over the Lean values of the
root: it holds of a Core root that encodes a Lean root of which `inv` holds. -/
def coreInvariant {R : Type} [Data R] (inv : R → World → Prop) (root : Core.Val) (world : World) :
    Prop :=
  ∃ r : R, root = Data.toVal r ∧ inv r world

/-- **The obligations over Lean values give those over Core values.** When `init` and `step` have
the Core contracts that `mp def` makes of their contracts over Lean values, the obligations that
`mp program` states of a trace invariant over Lean values, `Effect.ReactorTraces`, give the
obligations of its invariant over Core values. A Core root that the invariant holds of encodes a
Lean root, so the postcondition of the call reads its final value as a Lean root. -/
theorem TraceObligations.ofReactor {toolchain : Toolchain} {entry : ProgramEntry}
    {program : ProgramSpecs} {R : Type} [Data R] {init step : Effect.ReactorContract R}
    {assumed : Event → Prop} {inv : R → World → Prop} {P : List Event → Prop}
    (traces : Effect.ReactorTraces init step assumed inv) (gives : Trace.Gives inv P)
    (contracts : program.contracts entry.init = (init.spec entry.reactorSig).contract ∧
      program.contracts entry.step = (step.spec entry.reactorSig).contract) :
    TraceObligations toolchain entry program assumed (coreInvariant inv) P where
  establishes root _ := by
    intro root' r events requires ensures finals hworld good
    rw [contracts.1] at requires ensures
    obtain ⟨x, hx, pre⟩ := requires
    obtain ⟨⟨u, out⟩, added, henc, hworld', post⟩ := ensures x hx pre
    simp only [Prod.mk.injEq] at henc
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [finals, List.cons.injEq] at henc
    refine ⟨out, henc.2.1.symm, ?_⟩
    rw [hworld, List.nil_append]
    exact traces.establishes _ x out events pre good post
  preserves root world known := by
    obtain ⟨x, rfl, holds⟩ := known
    intro root' r events _ ensures finals hworld good
    rw [contracts.2] at ensures
    have pre := traces.enables x world holds
    obtain ⟨⟨u, out⟩, added, henc, hworld', post⟩ := ensures x rfl pre
    simp only [Prod.mk.injEq] at henc
    obtain rfl : events = added := by simpa [hworld] using hworld'
    rw [finals, List.cons.injEq] at henc
    exact ⟨out, henc.2.1.symm, hworld ▸ traces.preserves _ x out world events holds pre good post⟩
  gives :=
    { closed := gives.closed, empty := gives.empty,
      implies := fun _ trace ⟨r, _, holds⟩ => gives.implies r trace holds }

/-- **Trace invariants reach the machine.** Under the headline theorem's conclusion, when a
program's source meets its obligations and a trace invariant that gives `P`, every prefix of the
machine's trace meets `P`, under an oracle that meets the assumptions about the world. -/
theorem Headline.Holds.prefixTraces_of_invariant {toolchain : Toolchain}
    {meaning : Oracle → Core.Env} {entry : ProgramEntry} {program : ProgramSpecs}
    {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) entry) machine
      sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning entry program) {assumed : Event → Prop}
    {inv : Core.Val → World → Prop} {P : List Event → Prop}
    (traces : TraceObligations toolchain entry program assumed inv P)
    (meets : OracleMeets oracle assumed)
    (starts : Reactor.start toolchain.width entry = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → P trace :=
  holds.prefixTraces_of (obligations.prefixTraces_of traces meets starts)

end Millipede.Link

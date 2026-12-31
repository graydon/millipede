module

public import Millipede.Link.Traces

/-!
# Whole-Trace Headline Contexts and Phase-Split Confinement Algebra

This module provides reusable whole-trace verification infrastructure for compiled reactor programs
proved under `Millipede.Link.Headline.Holds`.

`HeadlineSpec` bundles the fixed entry point, `init` and `step` Core specifications, and oracle
event assumption of a reactor, and `HeadlineCtx` packages the toolchain, compiled machine, headline
theorem, source obligations, contract bindings, oracle assumption proof, and initial reactor state.
`PhaseSplit2` and `GatedPhaseSplit3` express whole-trace two-phase and gated three-phase event
confinement over `TraceSplit2` and `TraceSplit3`, with shared emptiness, prefix-closure, and
gate-elimination theorems.

## Main definitions and theorems

- Headline contexts: `HeadlineSpec`, `HeadlineCtx`, `HeadlineCtx.sourceSem`,
  `HeadlineCtx.sourceAtStart`, `HeadlineCtx.sourceAtState_step`
- Trace-step helpers: `WorldStepInv`, `WorldStepInv.starN`, `trace_always_take`,
  `trace_always_prefix`, `cutAtExit_of_continues`
- Phase-split confinement: `TraceSplit2`, `TraceSplit3`, `PhaseSplit2Ok`, `PhaseSplit2`,
  `PhaseSplit2.empty`, `PhaseSplit2.prefixClosed`, `GatedPhaseSplit3Ok`, `GatedPhaseSplit3`,
  `GatedPhaseSplit3.empty`, `GatedPhaseSplit3.prefixClosed`,
  `GatedPhaseSplit3.toPhaseSplit2_of_noGate`
-/

namespace Millipede.Lib.Reactor

open Millipede Millipede.Link Millipede.Sim

/-! ## Headline context bundles -/

/-- Program-level specification parameters shared by every `HeadlineCtx` for a reactor: its
compiled `ProgramEntry`, its `init` and `step` Core specifications, and its extern-oracle
assumption predicate. This is a mix of data and proof-only predicates. -/
public structure HeadlineSpec where
  /-- Reactor entry point containing `init`, `step`, and their signatures. -/
  entry : ProgramEntry
  /-- Core specification for the reactor's `init` function. -/
  initSpec : Core.Spec
  /-- Core specification for the reactor's `step` function. -/
  stepSpec : Core.Spec
  /-- Assumed predicate satisfied by every extern event produced by the oracle. -/
  assumed : Event → Prop

/-- Bundled `Headline.Holds` instantiation context for a compiled reactor, capturing the target
toolchain, Core environment, specifications, oracle, compiled machine semantics, headline theorem,
source obligations, contract bindings, oracle assumption proof, and initial source reactor state.
This is a mix of data and proof-only evidence. -/
public structure HeadlineCtx (spec : HeadlineSpec) where
  /-- Compiler toolchain configuration. -/
  toolchain : Toolchain
  /-- Oracle-indexed Core function environment. -/
  meaning : Oracle → Core.Env
  /-- Verified program specifications for `spec.entry`. -/
  specs : ProgramSpecs
  /-- External environment oracle. -/
  oracle : Oracle
  /-- Initial source reactor state. -/
  sourceStart : Link.Reactor.State
  /-- Compiled target machine semantics. -/
  machine : Semantics
  /-- Initial compiled machine state. -/
  start : machine.State
  /-- Machine stack-pointer projection. -/
  stackPointer : machine.State → Nat
  /-- Initial stack top address. -/
  stackTop : Nat
  /-- Optional static upper bound on stack consumption. -/
  stackBound : Option Nat
  /-- Optional static upper bound on step count. -/
  stepBound : Option Nat
  /-- End-to-end compiler headline theorem linking source `spec.entry` to `machine`. -/
  holds :
    Headline.Holds (Link.Reactor.semantics toolchain.exits (meaning oracle) spec.entry) machine
      sourceStart start stackPointer stackTop stackBound stepBound
  /-- Source verification obligations for all units of `spec.entry`. -/
  obligations : SourceObligations toolchain meaning spec.entry specs
  /-- Contract alignment for `spec.entry.init`. -/
  initContract : specs.contracts spec.entry.init = spec.initSpec.contract
  /-- Contract alignment for `spec.entry.step`. -/
  stepContract : specs.contracts spec.entry.step = spec.stepSpec.contract
  /-- Oracle satisfies all assumed extern event properties. -/
  meets : OracleMeets oracle spec.assumed
  /-- Source reactor starts cleanly at `sourceStart`. -/
  starts : Link.Reactor.start toolchain.width spec.entry = some sourceStart

/-- Source reactor semantics of `spec.entry` under `ctx.oracle`. -/
public abbrev HeadlineCtx.sourceSem {spec : HeadlineSpec} (ctx : HeadlineCtx spec) : Semantics :=
  Link.Reactor.semantics ctx.toolchain.exits (ctx.meaning ctx.oracle) spec.entry

/-- The initial state `ctx.sourceStart` satisfies `SourceObligations.AtState` and has an empty
world trace. Proved by unfolding `Link.Reactor.start` in `ctx.starts`. -/
public theorem HeadlineCtx.sourceAtStart {spec : HeadlineSpec} (ctx : HeadlineCtx spec) :
    SourceObligations.AtState ctx.toolchain spec.entry ctx.specs ctx.sourceStart ∧
      ctx.sourceStart.world = [] := by
  have hSt := ctx.starts
  simp only [Link.Reactor.start, Option.map_eq_some_iff] at hSt
  obtain ⟨root, hFound, hEq⟩ := hSt
  rw [← hEq]
  exact ⟨hFound, rfl⟩

/-- Preserve `SourceObligations.AtState` across one `ctx.sourceSem.Step`. Proved by matching
`ctx.obligations.progress` against the deterministic `Link.Reactor.transition` equality. -/
public theorem HeadlineCtx.sourceAtState_step {spec : HeadlineSpec} (ctx : HeadlineCtx spec)
    {state next : Link.Reactor.State} {events : List Event}
    (hAt : SourceObligations.AtState ctx.toolchain spec.entry ctx.specs state)
    (hStep : ctx.sourceSem.Step state events next) :
    SourceObligations.AtState ctx.toolchain spec.entry ctx.specs next := by
  rcases ctx.obligations.progress ctx.oracle hAt with ⟨w, rfl⟩ | hprog
  · simp [Link.Reactor.transition] at hStep
  · obtain ⟨ev', nx', hpair⟩ := hprog
    obtain ⟨hT, hK⟩ := hpair
    change
      Link.Reactor.transition ctx.toolchain.exits (ctx.meaning ctx.oracle) spec.entry state =
        some { events, next } at hStep
    rw [hT, Option.some.injEq, Link.Reactor.Transition.mk.injEq] at hStep
    rw [← hStep.2]
    exact hK

/-! ## Trace and transition stepping helpers -/

/-- Taking `n` elements from a `Trace.Always P` list preserves `Trace.Always P`. Proved by
splitting the list at `n` with `List.take_append_drop`. -/
public theorem trace_always_take {P : Event → Prop} {xs : List Event} (n : Nat)
    (h : Trace.Always P xs) : Trace.Always P (xs.take n) :=
  (Trace.always_append.mp (by rwa [List.take_append_drop])).1

/-- Any prefix of a `Trace.Always P` list satisfies `Trace.Always P`. Proved by decomposing the
prefix witness with `Trace.always_append`. -/
public theorem trace_always_prefix {P : Event → Prop} {xs ys : List Event} (hpre : xs <+: ys)
    (h : Trace.Always P ys) : Trace.Always P xs := by
  rcases hpre with ⟨rest, rfl⟩
  exact (Trace.always_append.mp h).1

/-- Events of which none ends the process are cut nowhere by `Link.Reactor.cutAtExit`. Proved by
structural induction on `events`. -/
public theorem cutAtExit_of_continues {exits : ExternCall → Bool} :
    ∀ {events : List Event},
      (Link.Reactor.cutAtExit exits events).2 = false →
        (Link.Reactor.cutAtExit exits events).1 = events
  | [], _ => rfl
  | e :: rest, h => by
    by_cases ends : exits e.call = true
    · simp [Link.Reactor.cutAtExit, ends] at h
    · simp only [Link.Reactor.cutAtExit, ends, Bool.false_eq_true, ite_false] at h ⊢
      rw [cutAtExit_of_continues h]

/-- Bundled transition invariant for a `Semantics` tracking a `World` projection. This is a mix of
data and proof-only evidence. -/
public structure WorldStepInv where
  /-- Underlying labelled transition semantics. -/
  sem : Semantics
  /-- State invariant preserved across every transition. -/
  holds : sem.State → Prop
  /-- World-trace projection on states. -/
  world : sem.State → World
  /-- Each step preserves `holds` and appends its emitted events to `world`. -/
  step :
    ∀ {state next : sem.State} {events : List Event},
      holds state → sem.Step state events next → holds next ∧ world next = world state ++ events

/-- A `StarN` run whose transitions satisfy `inv : WorldStepInv` preserves `inv.holds` and appends
the entire run trace to `inv.world`. Proved by induction on `reaches`. -/
public theorem WorldStepInv.starN (inv : WorldStepInv) {steps : Nat} {first last : inv.sem.State}
    {trace : List Event} (known : inv.holds first)
    (reaches : inv.sem.StarN steps first trace last) :
    inv.holds last ∧ inv.world last = inv.world first ++ trace := by
  induction reaches with
  | refl => exact ⟨known, by simp⟩
  | step head _ ih =>
    obtain ⟨known', world'⟩ := inv.step known head
    obtain ⟨known'', world''⟩ := ih known'
    exact ⟨known'', by rw [world'', world', List.append_assoc]⟩

/-! ## Whole-trace two-phase and gated three-phase confinement -/

/-- Two-segment trace split `(wInit, wRest)`. This is proof-only data. -/
public structure TraceSplit2 where
  /-- Initial startup prefix emitted during initialization. -/
  wInit : List Event
  /-- Post-init suffix emitted during steady-state execution. -/
  wRest : List Event

/-- Three-segment trace split `(wInit, wPre, wPost)`. This is proof-only data. -/
public structure TraceSplit3 where
  /-- Initial startup prefix emitted during initialization. -/
  wInit : List Event
  /-- Pre-gate protocol events emitted before the gating milestone is reached. -/
  wPre : List Event
  /-- Optional post-gate suffix emitted after the gating milestone. -/
  wPost : List Event

/-- Proof witness that `s : TraceSplit2` decomposes `w` into an initial `PInit` prefix followed
exclusively by `PRest` events. This is proof-only evidence. -/
public structure PhaseSplit2Ok (PInit PRest : Event → Prop) (w : List Event) (s : TraceSplit2) :
    Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wRest`. -/
  split : w = s.wInit ++ s.wRest
  /-- Every initialization event satisfies `PInit`. -/
  initOk : Trace.Always PInit s.wInit
  /-- Every post-initialization event satisfies `PRest`. -/
  restOk : Trace.Always PRest s.wRest

/-- Whole-trace two-phase confinement predicate: `w` splits into `PInit` events followed
exclusively by `PRest` events, with no unconstrained suffix. -/
@[expose]
public def PhaseSplit2 (PInit PRest : Event → Prop) (w : List Event) : Prop :=
  ∃ s : TraceSplit2, PhaseSplit2Ok PInit PRest w s

/-- `PhaseSplit2 PInit PRest` holds of the empty trace via `⟨[], []⟩`. -/
public theorem PhaseSplit2.empty {PInit PRest : Event → Prop} : PhaseSplit2 PInit PRest [] :=
  ⟨⟨[], []⟩, ⟨rfl, Trace.always_nil _, Trace.always_nil _⟩⟩

/-- `PhaseSplit2 PInit PRest` is closed under list prefixes. Proved by splitting the prefix length
against `s.wInit.length` and applying `trace_always_take`. -/
public theorem PhaseSplit2.prefixClosed {PInit PRest : Event → Prop} :
    Trace.PrefixClosed (PhaseSplit2 PInit PRest) := by
  rintro _ t ⟨rest, rfl⟩ ⟨s, hs⟩
  have htake : t = (s.wInit ++ s.wRest).take t.length := by
    rw [← hs.split]
    simp
  generalize hn : t.length = n at htake
  by_cases h1 : n ≤ s.wInit.length
  · have hEq : t = s.wInit.take n := by rw [htake, List.take_append_of_le_length h1]
    refine ⟨⟨t, []⟩, ⟨by simp, ?_, Trace.always_nil _⟩⟩
    rw [hEq]
    exact trace_always_take n hs.initOk
  · have hEq : t = s.wInit ++ s.wRest.take (n - s.wInit.length) := by
      rw [htake, List.take_append, List.take_of_length_le (by omega)]
    exact
      ⟨⟨s.wInit, s.wRest.take (n - s.wInit.length)⟩,
        ⟨hEq, hs.initOk, trace_always_take _ hs.restOk⟩⟩

/-- Proof witness that `s : TraceSplit3` decomposes `w` into `PInit` events, `PPre` events, and an
optional `wPost` suffix gated by `Gate s.wInit s.wPre`. This is proof-only evidence. -/
public structure GatedPhaseSplit3Ok (PInit PPre : Event → Prop)
    (Gate : List Event → List Event → Prop) (w : List Event) (s : TraceSplit3) : Prop where
  /-- Exact concatenation decomposition `w = s.wInit ++ s.wPre ++ s.wPost`. -/
  split : w = s.wInit ++ s.wPre ++ s.wPost
  /-- Every initialization event satisfies `PInit`. -/
  initOk : Trace.Always PInit s.wInit
  /-- Every pre-gate event satisfies `PPre`. -/
  preOk : Trace.Always PPre s.wPre
  /-- Any non-empty post-gate suffix witnesses `Gate s.wInit s.wPre`. -/
  postReached : s.wPost ≠ [] → Gate s.wInit s.wPre

/-- Whole-trace gated three-phase confinement predicate: `w` splits into `PInit` events, `PPre`
events, and an optional suffix gated by `Gate`. -/
@[expose]
public def GatedPhaseSplit3 (PInit PPre : Event → Prop) (Gate : List Event → List Event → Prop)
    (w : List Event) : Prop :=
  ∃ s : TraceSplit3, GatedPhaseSplit3Ok PInit PPre Gate w s

/-- `GatedPhaseSplit3 PInit PPre Gate` holds of the empty trace via `⟨[], [], []⟩`. -/
public theorem GatedPhaseSplit3.empty {PInit PPre : Event → Prop}
    {Gate : List Event → List Event → Prop} : GatedPhaseSplit3 PInit PPre Gate [] :=
  ⟨⟨[], [], []⟩, ⟨rfl, Trace.always_nil _, Trace.always_nil _, fun h => absurd rfl h⟩⟩

/-- `GatedPhaseSplit3 PInit PPre Gate` is closed under list prefixes. Proved by case analysis on
where the prefix length falls within `s.wInit ++ s.wPre ++ s.wPost`. -/
public theorem GatedPhaseSplit3.prefixClosed {PInit PPre : Event → Prop}
    {Gate : List Event → List Event → Prop} :
    Trace.PrefixClosed (GatedPhaseSplit3 PInit PPre Gate) := by
  rintro _ t ⟨rest, rfl⟩ ⟨s, hs⟩
  have htake : t = (s.wInit ++ s.wPre ++ s.wPost).take t.length := by
    rw [← hs.split]
    simp
  generalize hn : t.length = n at htake
  by_cases h1 : n ≤ s.wInit.length
  · have hEq : t = s.wInit.take n := by
      rw [htake, List.append_assoc, List.take_append_of_le_length h1]
    refine ⟨⟨t, [], []⟩, ⟨by simp, ?_, Trace.always_nil _, fun hne => absurd rfl hne⟩⟩
    rw [hEq]
    exact trace_always_take n hs.initOk
  · by_cases h2 : n ≤ s.wInit.length + s.wPre.length
    · have hle : n ≤ (s.wInit ++ s.wPre).length := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre.take (n - s.wInit.length) := by
        rw [htake, List.take_append_of_le_length hle, List.take_append]
        rw [List.take_of_length_le (by omega)]
      exact
        ⟨⟨s.wInit, s.wPre.take (n - s.wInit.length), []⟩,
          ⟨by simp [hEq], hs.initOk, trace_always_take _ hs.preOk, fun hne => absurd rfl hne⟩⟩
    · have hge : (s.wInit ++ s.wPre).length ≤ n := by
        simp
        omega
      have hEq : t = s.wInit ++ s.wPre ++ s.wPost.take (n - s.wInit.length - s.wPre.length) := by
        rw [htake, List.take_append, List.take_of_length_le hge]
        simp [List.length_append, Nat.sub_add_eq]
      refine
        ⟨⟨s.wInit, s.wPre, s.wPost.take (n - s.wInit.length - s.wPre.length)⟩,
          ⟨hEq, hs.initOk, hs.preOk, fun hne => hs.postReached ?_⟩⟩
      intro hnil
      simp [hnil] at hne

/-- Eliminate the post-gate suffix of `GatedPhaseSplit3` whenever `Gate` is never reached,
yielding a strict two-phase `PhaseSplit2 PInit PPre` confinement witness. -/
public theorem GatedPhaseSplit3.toPhaseSplit2_of_noGate {PInit PPre : Event → Prop}
    {Gate : List Event → List Event → Prop} {w : List Event}
    (h : GatedPhaseSplit3 PInit PPre Gate w) (hNoGate : ∀ wInit wPre, ¬Gate wInit wPre) :
    PhaseSplit2 PInit PPre w := by
  obtain ⟨s, hs⟩ := h
  cases hp : s.wPost with
  | nil => exact ⟨⟨s.wInit, s.wPre⟩, ⟨by simpa [hp] using hs.split, hs.initOk, hs.preOk⟩⟩
  | cons x xs => exact absurd (hs.postReached (by simp [hp])) (hNoGate s.wInit s.wPre)

end Millipede.Lib.Reactor

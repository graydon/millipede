module

public import Millipede.Core.World

/-!
# Semantics and simulations

Every stage of Millipede, from Core down to the machine, has a semantics, and the correctness of
a pass is a simulation between the semantics of its source and its target. This file gives the
notions every pass shares, independent of any one semantics: a semantics as a step relation that
emits extern events, its runs and traces, and forward simulation with stuttering.

The theorems are the ones that make the passes compose into the headline theorem.

- `ForwardSim.comp` composes two simulations, so the simulations of the passes compose into one
  from Core to the machine, and `ForwardSim.BoundedBy.comp` composes their step bounds.
- `ForwardSim.traces_forward` carries every source trace to the target, and
  `ForwardSim.prefixTraces_iff` shows that the finite prefixes of the source's and the target's
  traces are the same, when the source cannot get stuck and the target is deterministic.
- `ForwardSim.safe` shows that the target then cannot get stuck either.
- `ForwardSim.BoundedBy.costRun` bounds the number of target steps by the cost of the source run.
- `ForwardSim.KeepsAlong.holds` shows that a property kept along every answer holds at every state
  the target reaches, which bounds the machine's stack pointer.

`ForwardSim.catchUp` feeds the last three. It says that whatever the deterministic target has
done, the source can run far enough that the target reaches a matching state by going on.
-/

namespace Millipede.Sim

/-- A semantics: a type of states, a step relation that emits the events of the extern calls it
makes, and the states where the program has finished. A state that is not halted and has no step
is stuck. Each semantics of Millipede is built for one oracle, which answers the extern calls, so
a theorem about every oracle quantifies over the semantics built for each. This is data. -/
public structure Semantics where
  /-- the states of a run -/
  State : Type
  /-- one step from a state to the next, with the events of the extern calls it makes -/
  Step : State → List Event → State → Prop
  /-- the states where the program has finished -/
  Halted : State → Prop

namespace Semantics

/-- `StarN sem n s trace s'` says that `sem` runs from `s` to `s'` in `n` steps, emitting the
events `trace`. -/
public inductive StarN (sem : Semantics) : Nat → sem.State → List Event → sem.State → Prop where
  /-- no step -/
  | refl (state : sem.State) : StarN sem 0 state [] state
  /-- one step, then a run -/
  |
  step {steps : Nat} {state next last : sem.State} {events trace : List Event} :
    sem.Step state events next →
      StarN sem steps next trace last → StarN sem (steps + 1) state (events ++ trace) last

/-- `sem` runs from `s` to `s'` in some number of steps, emitting `trace`. -/
@[expose]
public def Reaches (sem : Semantics) (start : sem.State) (trace : List Event) (last : sem.State) :
    Prop :=
  ∃ steps : Nat, sem.StarN steps start trace last

/-- A state makes progress when it has halted or it has a step. -/
@[expose]
public def Progress (sem : Semantics) (state : sem.State) : Prop :=
  sem.Halted state ∨ ∃ (events : List Event) (next : sem.State), sem.Step state events next

/-- A run from `start` never gets stuck: every state it reaches makes progress. -/
@[expose]
public def Safe (sem : Semantics) (start : sem.State) : Prop :=
  ∀ (steps : Nat) (trace : List Event) (last : sem.State),
    sem.StarN steps start trace last → sem.Progress last

/-- The finite traces of runs from `start`. -/
@[expose]
public def Traces (sem : Semantics) (start : sem.State) (trace : List Event) : Prop :=
  ∃ last : sem.State, sem.Reaches start trace last

/-- The prefixes of the finite traces of runs from `start`. For a deterministic semantics these
are the finite prefixes of the one trace of the run from `start`, finite or infinite. -/
@[expose]
public def PrefixTraces (sem : Semantics) (start : sem.State) (trace : List Event) : Prop :=
  ∃ longer : List Event, trace <+: longer ∧ sem.Traces start longer

/-- A semantics is deterministic when each state has at most one step and a halted state has
none. This is proof-only evidence. Every semantics of Millipede is deterministic once its oracle
is fixed. -/
public structure Deterministic (sem : Semantics) : Prop where
  /-- two steps from one state emit the same events and reach the same state -/
  step :
    ∀ {state next₁ next₂ : sem.State} {events₁ events₂ : List Event},
      sem.Step state events₁ next₁ →
        sem.Step state events₂ next₂ → events₁ = events₂ ∧ next₁ = next₂
  /-- a halted state has no step -/
  haltedNoStep :
    ∀ {state next : sem.State} {events : List Event}, sem.Halted state → ¬sem.Step state events next

/-- Two runs join into one. -/
public theorem StarN.trans {sem : Semantics} {steps₁ steps₂ : Nat} {first middle last : sem.State}
    {trace₁ trace₂ : List Event} (run₁ : sem.StarN steps₁ first trace₁ middle)
    (run₂ : sem.StarN steps₂ middle trace₂ last) :
    sem.StarN (steps₁ + steps₂) first (trace₁ ++ trace₂) last := by
  induction run₁ with
  | refl => simpa using run₂
  | step head _ ih =>
    have joined := StarN.step head (ih run₂)
    rwa [← List.append_assoc, Nat.add_right_comm] at joined

/-- A run of no steps stays where it is and emits nothing. -/
theorem StarN.zero_inv {sem : Semantics} {first last : sem.State} {trace : List Event}
    (run : sem.StarN 0 first trace last) : first = last ∧ trace = [] := by
  cases run
  exact ⟨rfl, rfl⟩

/-- A run of one step is a step. -/
public theorem StarN.single {sem : Semantics} {first last : sem.State} {events : List Event}
    (step : sem.Step first events last) : sem.StarN 1 first events last := by
  simpa using StarN.step step (StarN.refl last)

/-- A run of at least one step starts with a step, so its first state makes progress. -/
public theorem StarN.progress {sem : Semantics} {steps : Nat} {first last : sem.State}
    {trace : List Event} (run : sem.StarN steps first trace last) (positive : 0 < steps) :
    sem.Progress first := by
  cases run with
  | refl => omega
  | step head _ => exact Or.inr ⟨_, _, head⟩

/-- A finished run of `sem` starting from `first`. This is a mix of data and proof-only
evidence. -/
public structure RunFrom (sem : Semantics) (first : sem.State) where
  /-- number of steps taken -/
  steps : Nat
  /-- emitted event trace -/
  trace : List Event
  /-- final state reached -/
  last : sem.State
  /-- derivation of the run -/
  run : sem.StarN steps first trace last

/-- Two runs of a deterministic semantics from one state agree, so the shorter one is a prefix of
the longer. The longer goes on from where the shorter stops, and its trace extends the shorter's. -/
public theorem StarN.prefix {sem : Semantics} (det : sem.Deterministic) {first : sem.State}
    (shortRun longRun : RunFrom sem first) (le : shortRun.steps ≤ longRun.steps) :
    ∃ rest : List Event,
      sem.StarN (longRun.steps - shortRun.steps) shortRun.last rest longRun.last ∧
        longRun.trace = shortRun.trace ++ rest := by
  have go :
    ∀ {short long : Nat} {first lastShort lastLong : sem.State} {traceShort traceLong : List Event},
      sem.StarN short first traceShort lastShort →
        sem.StarN long first traceLong lastLong →
        short ≤ long →
        ∃ rest : List Event,
          sem.StarN (long - short) lastShort rest lastLong ∧ traceLong = traceShort ++ rest := by
    intro short long first lastShort lastLong traceShort traceLong runShort runLong hle
    induction runShort generalizing long traceLong with
    | refl => exact ⟨traceLong, by simpa using runLong, rfl⟩
    | step headShort _ ih =>
      cases runLong with
      | refl => omega
      | step headLong tailLong =>
        -- the first steps agree, so the rest follows from the runs after them
        obtain ⟨sameEvents, sameNext⟩ := det.step headShort headLong
        subst sameEvents sameNext
        obtain ⟨rest, restRun, restTrace⟩ := ih tailLong (by omega)
        refine ⟨rest, by simpa [Nat.add_sub_add_right] using restRun, ?_⟩
        simp [restTrace]
  exact go shortRun.run longRun.run le

/-- A halted state of a deterministic semantics has only the empty run. -/
theorem StarN.of_halted {sem : Semantics} {steps : Nat} {first last : sem.State}
    {trace : List Event} (run : sem.StarN steps first trace last)
    (detHalted : sem.Deterministic ∧ sem.Halted first) : steps = 0 ∧ first = last ∧ trace = [] := by
  cases run with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step head _ => exact absurd head (detHalted.1.haltedNoStep detHalted.2)

/-- A run that never gets stuck still never gets stuck after one step. -/
public theorem Safe.step {sem : Semantics} {first next : sem.State} {events : List Event}
    (safe : sem.Safe first) (step : sem.Step first events next) : sem.Safe next := fun _ _ _ run =>
  safe _ _ _ (StarN.step step run)

/-- A run that never gets stuck still never gets stuck from any state it reaches. -/
public theorem Safe.reaches {sem : Semantics} {first last : sem.State} {trace : List Event}
    (safe : sem.Safe first) (reaches : sem.Reaches first trace last) : sem.Safe last := by
  obtain ⟨_, run⟩ := reaches
  exact fun _ _ _ later => safe _ _ _ (StarN.trans run later)

end Semantics

open Semantics

/-- A forward simulation of `src` by `tgt`. A relation `Match` pairs source states with target
states, and each step of the source from a matched pair is answered by a run of the target that
emits the same events and reaches a matched pair again. The target may answer with no step only
when the index decreases in a well-founded order, so the target cannot stay put while the source
runs forever. Because every semantics of Millipede is deterministic once its oracle is fixed, a
forward simulation gives the equality of trace prefixes in both directions, by
`ForwardSim.prefixTraces_iff`. This is a mix: `Index`, `order` and `Match` are the relation, and
the other fields are proofs. -/
public structure ForwardSim (src tgt : Semantics) where
  /-- the index, which measures how long the target may stutter -/
  Index : Type
  /-- the order in which the index decreases, `order smaller larger` -/
  order : Index → Index → Prop
  /-- the order is well-founded -/
  wf : WellFounded order
  /-- the matching of source states with target states -/
  Match : Index → src.State → tgt.State → Prop
  /-- a target state matched with a halted source state has halted -/
  halted :
    ∀ {index : Index} {source : src.State} {target : tgt.State},
      Match index source target → src.Halted source → tgt.Halted target
  /-- each source step is answered by a target run with the same events that reaches a matched
  pair, and the run takes a step or the index decreases -/
  step :
    ∀ {index : Index} {source next : src.State} {target : tgt.State} {events : List Event},
      Match index source target →
        src.Step source events next →
        ∃ (index' : Index) (steps : Nat) (target' : tgt.State),
          tgt.StarN steps target events target' ∧
            Match index' next target' ∧ (0 < steps ∨ order index' index)

namespace ForwardSim

/-- The endpoint of a target run answering a source step or run. It holds the new simulation index,
the number of target steps taken, and the reached target state. This is data. -/
public structure TargetEnd {src tgt : Semantics} (sim : ForwardSim src tgt) where
  /-- the new simulation index -/
  index : sim.Index
  /-- the number of target steps taken -/
  steps : Nat
  /-- the target state reached -/
  state : tgt.State

/-- A matched source-target pair together with a single source step from it. This is a mix of data
and proofs. -/
private structure MatchedStep {src tgt : Semantics} (sim : ForwardSim src tgt) where
  /-- simulation index before the step -/
  index : sim.Index
  /-- source state before the step -/
  source : src.State
  /-- source state after the step -/
  next : src.State
  /-- matched target state -/
  target : tgt.State
  /-- events emitted by the source step -/
  events : List Event
  /-- the states match at `index` -/
  matched : sim.Match index source target
  /-- the source steps from `source` to `next` -/
  step : src.Step source events next

/-- A target run answering one source step from a matched pair. This is proof-only evidence. -/
private structure StepAnswer {src tgt : Semantics} (sim : ForwardSim src tgt) (index : sim.Index)
    (next : src.State) (target : tgt.State) (events : List Event) (result : TargetEnd sim) :
    Prop where
  /-- the target run emitting `events` -/
  run : tgt.StarN result.steps target events result.state
  /-- the resulting states match at the new index -/
  matched : sim.Match result.index next result.state
  /-- either the target stepped or the index decreased -/
  decreases : 0 < result.steps ∨ sim.order result.index index

/-- A simulation's `step` witness packaged as a `TargetEnd` and `StepAnswer`. -/
private theorem stepAnswer {src tgt : Semantics} {sim : ForwardSim src tgt} (s : MatchedStep sim) :
    ∃ result : TargetEnd sim, StepAnswer sim s.index s.next s.target s.events result := by
  obtain ⟨index', steps, hTarget⟩ := sim.step s.matched s.step
  obtain ⟨target', run, hTail⟩ := hTarget
  exact ⟨⟨index', steps, target'⟩, ⟨run, hTail.1, hTail.2⟩⟩

/-- A matched pair together with a source reachability witness for `traces_forward`. This is a mix
of data and proof-only evidence. -/
private structure MatchedReaches {src tgt : Semantics} (sim : ForwardSim src tgt) where
  /-- starting simulation index -/
  index : sim.Index
  /-- starting source state -/
  source : src.State
  /-- ending source state -/
  last : src.State
  /-- starting target state -/
  target : tgt.State
  /-- trace emitted by the source run -/
  trace : List Event
  /-- starting states match at `index` -/
  matched : sim.Match index source target
  /-- source reaches `last` from `source` emitting `trace` -/
  reaches : src.Reaches source trace last

/-- Every source run from a matched pair is answered by a target run with the same trace that
ends in a matched pair. -/
theorem traces_forward {src tgt : Semantics} (sim : ForwardSim src tgt) (r : MatchedReaches sim) :
    ∃ (index' : sim.Index) (target' : tgt.State),
      tgt.Reaches r.target r.trace target' ∧ sim.Match index' r.last target' := by
  obtain ⟨steps, run⟩ := r.reaches
  have go :
    ∀ {steps : Nat} {index : sim.Index} {source last : src.State} {target : tgt.State}
      {trace : List Event},
      sim.Match index source target →
        src.StarN steps source trace last →
        ∃ (index' : sim.Index) (target' : tgt.State),
          tgt.Reaches target trace target' ∧ sim.Match index' last target' := by
    intro steps index source last target trace matched run
    induction run generalizing index target with
    | refl => exact ⟨index, target, ⟨0, StarN.refl _⟩, matched⟩
    | step head _ ih =>
      -- answer the first step, then the rest of the run from the new matched pair
      obtain ⟨first, firstAns⟩ := stepAnswer ⟨index, _, _, target, _, matched, head⟩
      obtain ⟨index₂, target₂, hTail⟩ := ih firstAns.matched
      obtain ⟨⟨_, run₂⟩, matched₂⟩ := hTail
      exact ⟨index₂, target₂, ⟨_, StarN.trans firstAns.run run₂⟩, matched₂⟩
  exact go r.matched run

/-- A target state matched with a source state that never gets stuck makes progress. The source
either halts, and so does the target, or it steps, and the target answers with a step or the
index decreases, which can happen only finitely often. -/
-- readability-allow: binders (public dot-notation method on ForwardSim)
public theorem progress {src tgt : Semantics} (sim : ForwardSim src tgt) {index : sim.Index}
    {source : src.State} {target : tgt.State} (matched : sim.Match index source target)
    (safe : src.Safe source) : tgt.Progress target := by
  induction index using sim.wf.induction generalizing source with
  | _ index ih =>
    rcases safe 0 [] source (StarN.refl _) with halted | ⟨events, next, step⟩
    · exact Or.inl (sim.halted matched halted)
    · obtain ⟨ans, hAns⟩ := stepAnswer ⟨index, source, next, target, events, matched, step⟩
      rcases hAns.decreases with positive | smaller
      · exact hAns.run.progress positive
      · -- a step of no target steps leaves the target where it was
        cases hSteps : ans.steps with
        | succ _ => exact hAns.run.progress (by omega)
        | zero =>
          have runZero : tgt.StarN 0 target events ans.state := by
            rw [← hSteps]
            exact hAns.run
          obtain ⟨rfl, -⟩ := runZero.zero_inv
          exact ih ans.index smaller hAns.matched (safe.step step)

/-- The meeting point where a source run and a target run catch up. It records the new simulation
index, the source and target states where they meet, and the remaining events emitted along the
way. This is data. -/
private structure MeetPoint {src tgt : Semantics} (sim : ForwardSim src tgt) where
  /-- the simulation index at the meeting point -/
  index : sim.Index
  /-- the source state reached -/
  source : src.State
  /-- the target state reached -/
  target : tgt.State
  /-- the events emitted from where the given target run stopped to the meeting point -/
  rest : List Event

/-- Where a source run and a target run meet again. This is proof-only evidence for
`ForwardSim.catchUp`: the source has run from `source` to `meet.source` emitting
`trace ++ meet.rest`, the target has gone on from `target` to `meet.target` emitting `meet.rest`,
and the two ends match. -/
structure CaughtUp {src tgt : Semantics} (sim : ForwardSim src tgt) (source : src.State)
    (target : tgt.State) (trace : List Event) (meet : MeetPoint sim) : Prop where
  /-- the source runs on to `meet.source` -/
  sourceRun : src.Reaches source (trace ++ meet.rest) meet.source
  /-- the target goes on from where it stopped to `meet.target` -/
  targetRun : ∃ steps : Nat, tgt.StarN steps target meet.rest meet.target
  /-- the ends match -/
  matched : sim.Match meet.index meet.source meet.target

/-- Whatever a deterministic target has done from a matched pair, the source, which never gets
stuck, runs far enough that the target reaches a matched pair by going on. The proof is by
induction on the target's steps and the index together: each source step is answered by a target
run, which by determinism is either a prefix of the given run, leaving less to catch up, or
extends past its end, which is where they meet. -/
theorem catchUp {src tgt : Semantics} (sim : ForwardSim src tgt) (det : tgt.Deterministic) :
    ∀ (steps : Nat) (index : sim.Index) {source : src.State} {target last : tgt.State}
      {trace : List Event},
      sim.Match index source target →
        src.Safe source →
        tgt.StarN steps target trace last →
        ∃ meet : MeetPoint sim, sim.CaughtUp source last trace meet := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ihSteps =>
    intro index
    induction index using sim.wf.induction with
    | _ index ihIndex =>
      intro source target last trace matched safe run
      rcases safe 0 [] source (StarN.refl _) with halted | ⟨events, next, step⟩
      · -- a halted source matches a halted target, which has not moved
        obtain ⟨-, rfl, rfl⟩ := run.of_halted ⟨det, sim.halted matched halted⟩
        exact ⟨⟨index, source, target, []⟩, ⟨⟨0, StarN.refl _⟩, ⟨0, StarN.refl _⟩, matched⟩⟩
      · obtain ⟨ans, hAns⟩ := stepAnswer ⟨index, source, next, target, events, matched, step⟩
        by_cases within : ans.steps ≤ steps
        · -- the answer is a prefix of the given run: catch up from the new matched pair
          obtain ⟨remaining, remainingRun, traceEq⟩ :=
            StarN.prefix det ⟨ans.steps, events, ans.state, hAns.run⟩ ⟨steps, trace, last, run⟩
              within
          dsimp only at remainingRun traceEq
          have recurse : ∃ meet : MeetPoint sim, sim.CaughtUp next last remaining meet := by
            by_cases zero : ans.steps = 0
            · rw [zero, Nat.sub_zero] at remainingRun
              exact
                ihIndex ans.index (hAns.decreases.resolve_left (by omega)) hAns.matched
                  (safe.step step) remainingRun
            · exact
                ihSteps (steps - ans.steps) (by omega) ans.index hAns.matched (safe.step step)
                  remainingRun
          obtain ⟨meet, caught⟩ := recurse
          obtain ⟨sourceSteps, sourceRun⟩ := caught.sourceRun
          refine ⟨meet, ⟨⟨sourceSteps + 1, ?_⟩, caught.targetRun, caught.matched⟩⟩
          simpa [traceEq] using StarN.step step sourceRun
        · -- the answer runs past the end of the given run, and there they meet
          obtain ⟨rest, restRun, eventsEq⟩ :=
            StarN.prefix det ⟨steps, trace, last, run⟩ ⟨ans.steps, events, ans.state, hAns.run⟩
              (show steps ≤ ans.steps by omega)
          dsimp only at restRun eventsEq
          exact
            ⟨⟨ans.index, next, ans.state, rest⟩,
              ⟨⟨1, by
                  rw [← eventsEq]
                  exact StarN.single step⟩,
                ⟨_, restRun⟩, hAns.matched⟩⟩

/-- A deterministic target matched with a source that never gets stuck never gets stuck
either. Each state the target reaches is followed by a matched state, and a target state that
is itself matched makes progress by `ForwardSim.progress`. -/
-- readability-allow: binders (public dot-notation method on ForwardSim consumed by Link/Compose.lean)
public theorem safe {src tgt : Semantics} (sim : ForwardSim src tgt) (det : tgt.Deterministic)
    {index : sim.Index} {source : src.State} {target : tgt.State}
    (matched : sim.Match index source target) (safe : src.Safe source) : tgt.Safe target := by
  intro steps trace last run
  obtain ⟨_, caught⟩ := sim.catchUp det steps index matched safe run
  obtain ⟨more, moreRun⟩ := caught.targetRun
  cases more with
  | succ _ => exact moreRun.progress (by omega)
  | zero =>
    obtain ⟨rfl, -⟩ := moreRun.zero_inv
    exact sim.progress caught.matched (safe.reaches caught.sourceRun)

/-- A deterministic target matched with a source that never gets stuck has exactly the source's
prefixes of traces. Every source trace is a target trace by `ForwardSim.traces_forward`, and
every target trace is a prefix of a source trace by `ForwardSim.catchUp`. -/
-- readability-allow: binders (public dot-notation method on ForwardSim consumed by Link/Compose.lean)
public theorem prefixTraces_iff {src tgt : Semantics} (sim : ForwardSim src tgt)
    (det : tgt.Deterministic) {index : sim.Index} {source : src.State} {target : tgt.State}
    (matched : sim.Match index source target) (safe : src.Safe source) (trace : List Event) :
    src.PrefixTraces source trace ↔ tgt.PrefixTraces target trace := by
  constructor
  · rintro ⟨longer, isPrefix, last, reaches⟩
    obtain ⟨_, target', hFwd⟩ :=
      sim.traces_forward ⟨index, source, last, target, longer, matched, reaches⟩
    exact ⟨longer, isPrefix, target', hFwd.1⟩
  · rintro ⟨longer, isPrefix, last, steps, run⟩
    obtain ⟨meet, caught⟩ := sim.catchUp det steps index matched safe run
    exact
      ⟨longer ++ meet.rest, List.IsPrefix.trans isPrefix (List.prefix_append _ _), meet.source,
        caught.sourceRun⟩

/-- A run of the target from `target` answers a run of the source to `next` from a state matched
with `target`, which is what `ForwardSim.starMatch` gives for each run of the middle semantics in
a composition. It emits the same events and ends matched, and either the source run was empty
and the index is unchanged, or the target ran, or the index decreased. This is proof-only
evidence. -/
structure RunAnswer {src tgt : Semantics} (sim : ForwardSim src tgt) (index : sim.Index)
    (sourceSteps : Nat) (next : src.State) (target : tgt.State) (trace : List Event)
    (result : TargetEnd sim) : Prop where
  /-- the target's run -/
  run : tgt.StarN result.steps target trace result.state
  /-- the ends match -/
  matched : sim.Match result.index next result.state
  /-- the source run was empty, the target ran, or the index decreased -/
  decreases :
    (sourceSteps = 0 ∧ result.index = index) ∨
      0 < result.steps ∨ Relation.TransGen sim.order result.index index

/-- A step answered by `first` target steps or a decrease of the index to `middle`, followed by a
run answered as `RunAnswer` says, is answered by `first + rest` steps or a decrease of the index
in the transitive closure of the order. -/
theorem decreases_cons {Index : Type} {order : Index → Index → Prop} {first rest sourceSteps : Nat}
    {start middle last : Index} (head : 0 < first ∨ order middle start)
    (tail : (sourceSteps = 0 ∧ last = middle) ∨ 0 < rest ∨ Relation.TransGen order last middle) :
    0 < first + rest ∨ Relation.TransGen order last start := by
  rcases tail with ⟨-, rfl⟩ | positive | smaller₂ <;> rcases head with positive₁ | smaller₁
  all_goals
    first
    | exact Or.inl (by omega)
    | exact Or.inr (.single smaller₁)
    | exact Or.inr (.tail smaller₂ smaller₁)

/-- Step counts and index-decrease premises for composing two forward simulations in
`decreases_comp`. This is a mix of data and proof-only evidence. -/
private structure CompDecrease {Index₁ Index₂ : Type} (order₁ : Index₁ → Index₁ → Prop)
    (order₂ : Index₂ → Index₂ → Prop) where
  /-- steps taken by the middle semantics -/
  middleSteps : Nat
  /-- steps taken by the last semantics -/
  steps : Nat
  /-- next index of the first simulation -/
  next₁ : Index₁
  /-- starting index of the first simulation -/
  start₁ : Index₁
  /-- next index of the second simulation -/
  next₂ : Index₂
  /-- starting index of the second simulation -/
  start₂ : Index₂
  /-- the first simulation stepped or decreased its index -/
  first : 0 < middleSteps ∨ order₁ next₁ start₁
  /-- the second simulation was empty, stepped, or decreased its index -/
  second : (middleSteps = 0 ∧ next₂ = start₂) ∨ 0 < steps ∨ Relation.TransGen order₂ next₂ start₂

/-- In a composition, a source step answered by `middleSteps` middle steps or a decrease of the
first index, whose middle run the last semantics answers as `RunAnswer` says, is answered by a
target run that takes a step or decreases the composed index. -/
private theorem decreases_comp {Index₁ Index₂ : Type} {order₁ : Index₁ → Index₁ → Prop}
    {order₂ : Index₂ → Index₂ → Prop} (d : CompDecrease order₁ order₂) :
    0 < d.steps ∨
      Prod.Lex (Relation.TransGen order₂) order₁ (d.next₂, d.next₁) (d.start₂, d.start₁) := by
  rcases d.second with ⟨noMiddle, eq₂⟩ | positive | smaller₂
  · rw [eq₂]
    rcases d.first with positive₁ | smaller₁
    · omega
    · exact Or.inr (Prod.Lex.right _ smaller₁)
  · exact Or.inl positive
  · exact Or.inr (Prod.Lex.left _ _ smaller₂)

/-- A matched multi-step source run for `ForwardSim.starMatch` and `BoundedBy.starMatch`. This is a
mix of data and proof-only evidence. -/
private structure MatchedRun {src tgt : Semantics} (sim : ForwardSim src tgt) where
  /-- number of source steps -/
  sourceSteps : Nat
  /-- starting simulation index -/
  index : sim.Index
  /-- starting source state -/
  source : src.State
  /-- ending source state -/
  next : src.State
  /-- starting target state -/
  target : tgt.State
  /-- trace emitted by the source run -/
  trace : List Event
  /-- starting states match at `index` -/
  matched : sim.Match index source target
  /-- multi-step source run from `source` to `next` -/
  run : src.StarN sourceSteps source trace next

/-- Each source run from a matched pair is answered by a target run, as `RunAnswer` says. -/
theorem starMatch {src tgt : Semantics} (sim : ForwardSim src tgt) (r : MatchedRun sim) :
    ∃ result : TargetEnd sim,
      sim.RunAnswer r.index r.sourceSteps r.next r.target r.trace result := by
  have go :
    ∀ {sourceSteps : Nat} {index : sim.Index} {source next : src.State} {target : tgt.State}
      {trace : List Event},
      sim.Match index source target →
        src.StarN sourceSteps source trace next →
        ∃ result : TargetEnd sim, sim.RunAnswer index sourceSteps next target trace result := by
    intro sourceSteps index source next target trace matched run
    induction run generalizing index target with
    | refl => exact ⟨⟨index, 0, target⟩, ⟨StarN.refl _, matched, Or.inl ⟨rfl, rfl⟩⟩⟩
    | step head _
      ih =>
      obtain ⟨first, firstAns⟩ := stepAnswer ⟨index, _, _, target, _, matched, head⟩
      obtain ⟨rest, restAns⟩ := ih firstAns.matched
      refine
        ⟨⟨rest.index, first.steps + rest.steps, rest.state⟩,
          ⟨StarN.trans firstAns.run restAns.run, restAns.matched, ?_⟩⟩
      -- the first step either ran the target or decreased the index, and the rest adds to that
      exact Or.inr (decreases_cons firstAns.decreases restAns.decreases)
  exact go r.matched r.run

/-- The composition of a simulation of `first` by `middle` and one of `middle` by `last` is a
simulation of `first` by `last`. A pair is matched when some middle state matches both. The
index is the pair of indices, ordered first by the second simulation's index, because a step of
the middle may let the last semantics stutter, and then by the first's. -/
@[expose]
public def comp {first middle last : Semantics} (sim₁ : ForwardSim first middle)
    (sim₂ : ForwardSim middle last) : ForwardSim first last
    where
  Index := sim₂.Index × sim₁.Index
  order := Prod.Lex (Relation.TransGen sim₂.order) sim₁.order
  wf := (Prod.lex ⟨_, sim₂.wf.transGen⟩ ⟨_, sim₁.wf⟩).wf
  Match index source target :=
    ∃ between : middle.State, sim₁.Match index.2 source between ∧ sim₂.Match index.1 between target
  halted := fun ⟨_, matched₁, matched₂⟩ halted => sim₂.halted matched₂ (sim₁.halted matched₁ halted)
  step := by
    rintro ⟨index₂, index₁⟩ source next target events ⟨between, matched₁, matched₂⟩ step
    -- the middle answers the step, and the last semantics answers the middle's run
    obtain ⟨mid, midAns⟩ := stepAnswer ⟨index₁, source, next, between, events, matched₁, step⟩
    obtain ⟨lastEnd, answer⟩ :=
      sim₂.starMatch ⟨mid.steps, index₂, between, mid.state, target, events, matched₂, midAns.run⟩
    refine
      ⟨(lastEnd.index, mid.index), lastEnd.steps, lastEnd.state, answer.run,
        ⟨mid.state, midAns.matched, answer.matched⟩, ?_⟩
    exact
      decreases_comp
        ⟨mid.steps, lastEnd.steps, mid.index, index₁, lastEnd.index, index₂, midAns.decreases,
          answer.decreases⟩

/-- A simulation is bounded by a cost on source states when it answers each source step from a
state `source` with at most `cost source` target steps. This is proof-only evidence: a stronger
form of the simulation's `step`. -/
@[expose]
public def BoundedBy {src tgt : Semantics} (sim : ForwardSim src tgt) (cost : src.State → Nat) :
    Prop :=
  ∀ {index : sim.Index} {source next : src.State} {target : tgt.State} {events : List Event},
    sim.Match index source target →
      src.Step source events next →
      ∃ (index' : sim.Index) (steps : Nat) (target' : tgt.State),
        tgt.StarN steps target events target' ∧
          sim.Match index' next target' ∧ (0 < steps ∨ sim.order index' index) ∧ steps ≤ cost source

/-- A target run answering a single source step within a step budget. This is proof-only
evidence. -/
private structure BoundedStepAnswer {src tgt : Semantics} (sim : ForwardSim src tgt)
    (index : sim.Index) (next : src.State) (target : tgt.State) (events : List Event) (budget : Nat)
    (result : TargetEnd sim) : Prop where
  /-- the target run emitting `events` -/
  run : tgt.StarN result.steps target events result.state
  /-- the resulting states match at the new index -/
  matched : sim.Match result.index next result.state
  /-- either the target stepped or the index decreased -/
  decreases : 0 < result.steps ∨ sim.order result.index index
  /-- the target step count stays within the budget -/
  within : result.steps ≤ budget

/-- A `BoundedBy` step witness packaged as a `TargetEnd` and `BoundedStepAnswer`. -/
private theorem boundedStepAnswer {src tgt : Semantics} {sim : ForwardSim src tgt}
    {cost : src.State → Nat} (bounded : sim.BoundedBy cost) (s : MatchedStep sim) :
    ∃ result : TargetEnd sim,
      BoundedStepAnswer sim s.index s.next s.target s.events (cost s.source) result := by
  obtain ⟨index', steps, hTarget⟩ := bounded s.matched s.step
  obtain ⟨target', run, hTail⟩ := hTarget
  exact ⟨⟨index', steps, target'⟩, ⟨run, hTail.1, hTail.2.1, hTail.2.2⟩⟩

/-- `CostRun sem cost s trace s' total` says that `sem` runs from `s` to `s'` emitting `trace`,
and the costs of the states it steps from add up to `total`. -/
public inductive CostRun (sem : Semantics) (cost : sem.State → Nat) :
    sem.State → List Event → sem.State → Nat → Prop where
  /-- no step, which costs nothing -/
  | refl (state : sem.State) : CostRun sem cost state [] state 0
  /-- one step, which costs the cost of the state it leaves, then a run -/
  |
  step {state next last : sem.State} {events trace : List Event} {total : Nat} :
    sem.Step state events next →
      CostRun sem cost next trace last total →
      CostRun sem cost state (events ++ trace) last (cost state + total)

/-- A target run that answers a costed source run to `last` emitting `trace` in at most `total`
steps. This is proof-only evidence. -/
public structure CostRunAnswer {src tgt : Semantics} (sim : ForwardSim src tgt) (last : src.State)
    (target : tgt.State) (trace : List Event) (total : Nat) (result : TargetEnd sim) : Prop where
  /-- the target run emitting `trace` -/
  run : tgt.StarN result.steps target trace result.state
  /-- the resulting states match -/
  matched : sim.Match result.index last result.state
  /-- the target step count stays within the total source cost -/
  within : result.steps ≤ total

/-- A costed source run starting from a state matched with a target state. This is a mix of data
and proof-only evidence. -/
public structure MatchedCostRun {src tgt : Semantics} (sim : ForwardSim src tgt)
    (cost : src.State → Nat) where
  /-- simulation index at the start of the run -/
  index : sim.Index
  /-- starting source state -/
  source : src.State
  /-- ending source state -/
  last : src.State
  /-- starting target state -/
  target : tgt.State
  /-- trace emitted by the source run -/
  trace : List Event
  /-- total source cost of the run -/
  total : Nat
  /-- starting states match -/
  matched : sim.Match index source target
  /-- derivation of the costed source run -/
  run : CostRun src cost source trace last total

/-- A source run of total cost `total` is answered by a target run of at most `total` steps
that ends matched, when the simulation is bounded by the cost. This carries a per-step bound
computed from the source to the target. -/
public theorem BoundedBy.costRun {src tgt : Semantics} {sim : ForwardSim src tgt}
    {cost : src.State → Nat} (bounded : sim.BoundedBy cost) (matchedRun : MatchedCostRun sim cost) :
    ∃ result : TargetEnd sim,
      sim.CostRunAnswer matchedRun.last matchedRun.target matchedRun.trace matchedRun.total
        result := by
  have go :
    ∀ {index : sim.Index} {source last : src.State} {target : tgt.State} {trace : List Event}
      {total : Nat},
      sim.Match index source target →
        CostRun src cost source trace last total →
        ∃ result : TargetEnd sim, sim.CostRunAnswer last target trace total result := by
    intro index source last target trace total matched run
    induction run generalizing index target with
    | refl => exact ⟨⟨index, 0, target⟩, ⟨StarN.refl _, matched, Nat.zero_le _⟩⟩
    | step head _
      ih =>
      obtain ⟨first, firstAns⟩ := boundedStepAnswer bounded ⟨index, _, _, target, _, matched, head⟩
      obtain ⟨rest, restAns⟩ := ih firstAns.matched
      exact
        ⟨⟨rest.index, first.steps + rest.steps, rest.state⟩,
          ⟨StarN.trans firstAns.run restAns.run, restAns.matched, by
            have h1 := firstAns.within
            have h2 := restAns.within
            dsimp only at h1 ⊢
            omega⟩⟩
  exact go matchedRun.matched matchedRun.run

/-- Each source run from a matched pair of `n` steps is answered by a target run of at most
`n * bound` steps, when each source step is answered by at most `bound` steps. This is the step
bound of `ForwardSim.starMatch`. -/
private theorem BoundedBy.starMatch {src tgt : Semantics} {sim : ForwardSim src tgt} {bound : Nat}
    (bounded : sim.BoundedBy fun _ => bound) (r : MatchedRun sim) :
    ∃ result : TargetEnd sim,
      sim.RunAnswer r.index r.sourceSteps r.next r.target r.trace result ∧
        result.steps ≤ r.sourceSteps * bound := by
  have go :
    ∀ {sourceSteps : Nat} {index : sim.Index} {source next : src.State} {target : tgt.State}
      {trace : List Event},
      sim.Match index source target →
        src.StarN sourceSteps source trace next →
        ∃ result : TargetEnd sim,
          sim.RunAnswer index sourceSteps next target trace result ∧
            result.steps ≤ sourceSteps * bound := by
    intro sourceSteps index source next target trace matched run
    induction run generalizing index target with
    | refl => exact ⟨⟨index, 0, target⟩, ⟨StarN.refl _, matched, Or.inl ⟨rfl, rfl⟩⟩, Nat.zero_le _⟩
    | step head _
      ih =>
      obtain ⟨first, firstAns⟩ := boundedStepAnswer bounded ⟨index, _, _, target, _, matched, head⟩
      obtain ⟨rest, restAns, bound₂⟩ := ih firstAns.matched
      have bound₁ : first.steps ≤ bound := firstAns.within
      refine
        ⟨⟨rest.index, first.steps + rest.steps, rest.state⟩,
          ⟨StarN.trans firstAns.run restAns.run, restAns.matched, ?_⟩, ?_⟩
      · exact Or.inr (decreases_cons firstAns.decreases restAns.decreases)
      · dsimp only
        rw [Nat.succ_mul]
        omega
  exact go r.matched r.run

/-- Two composable forward simulations from `first` through `middle` to `last`. This is a mix of
data and proof-only evidence. -/
public structure SimChain where
  /-- source semantics of the first simulation -/
  first : Semantics
  /-- intermediate semantics shared by both simulations -/
  middle : Semantics
  /-- target semantics of the second simulation -/
  last : Semantics
  /-- forward simulation from `first` to `middle` -/
  sim₁ : ForwardSim first middle
  /-- forward simulation from `middle` to `last` -/
  sim₂ : ForwardSim middle last

/-- Step bounds compose under `ForwardSim.comp`. When the first simulation answers a step from
`source` with at most `cost source` middle steps and the second answers each middle step with at
most `bound` steps, their composition answers it with at most `cost source * bound` steps. -/
public theorem BoundedBy.comp (chain : SimChain) {cost : chain.first.State → Nat} {bound : Nat}
    (bounded₁ : chain.sim₁.BoundedBy cost) (bounded₂ : chain.sim₂.BoundedBy fun _ => bound) :
    (chain.sim₁.comp chain.sim₂).BoundedBy fun source => cost source * bound := by
  rintro ⟨index₂, index₁⟩ source next target events ⟨between, matched₁, matched₂⟩ step
  obtain ⟨mid, midAns⟩ :=
    boundedStepAnswer bounded₁ ⟨index₁, source, next, between, events, matched₁, step⟩
  obtain ⟨lastEnd, answer, bound₂⟩ :=
    bounded₂.starMatch ⟨mid.steps, index₂, between, mid.state, target, events, matched₂, midAns.run⟩
  refine
    ⟨(lastEnd.index, mid.index), lastEnd.steps, lastEnd.state, answer.run,
      ⟨mid.state, midAns.matched, answer.matched⟩, ?_,
      Nat.le_trans bound₂ (Nat.mul_le_mul_right _ midAns.within)⟩
  exact
    decreases_comp
      ⟨mid.steps, lastEnd.steps, mid.index, index₁, lastEnd.index, index₂, midAns.decreases,
        answer.decreases⟩

/-- Every state a run of at most `steps` steps from `first` passes through, both ends included,
satisfies `holds`. For a deterministic semantics these are the states of its one run. -/
@[expose]
public def _root_.Millipede.Sim.Semantics.AllAlong (sem : Semantics) (holds : sem.State → Prop)
    (first : sem.State) (steps : Nat) : Prop :=
  ∀ (k : Nat) (trace : List Event) (state : sem.State),
    k ≤ steps → sem.StarN k first trace state → holds state

/-- A simulation keeps a property of target states along its answers when it answers each source
step from a matched pair with a run all of whose states satisfy it. This is proof-only evidence:
a stronger form of the simulation's `step`. -/
@[expose]
public def KeepsAlong {src tgt : Semantics} (sim : ForwardSim src tgt) (holds : tgt.State → Prop) :
    Prop :=
  ∀ {index : sim.Index} {source next : src.State} {target : tgt.State} {events : List Event},
    sim.Match index source target →
      src.Step source events next →
      ∃ (index' : sim.Index) (steps : Nat) (target' : tgt.State),
        tgt.StarN steps target events target' ∧
          sim.Match index' next target' ∧
          (0 < steps ∨ sim.order index' index) ∧ tgt.AllAlong holds target steps

/-- A target run answering one source step while maintaining `holds` along every visited state.
This is proof-only evidence. -/
private structure KeepsStepAnswer {src tgt : Semantics} (sim : ForwardSim src tgt)
    (holds : tgt.State → Prop) (index : sim.Index) (next : src.State) (target : tgt.State)
    (events : List Event) (result : TargetEnd sim) : Prop where
  /-- the target run emitting `events` -/
  run : tgt.StarN result.steps target events result.state
  /-- the resulting states match at the new index -/
  matched : sim.Match result.index next result.state
  /-- either the target stepped or the index decreased -/
  decreases : 0 < result.steps ∨ sim.order result.index index
  /-- `holds` holds at every state visited along the run -/
  along : tgt.AllAlong holds target result.steps

/-- A `KeepsAlong` step witness packaged as a `TargetEnd` and `KeepsStepAnswer`. -/
private theorem keepsStepAnswer {src tgt : Semantics} {sim : ForwardSim src tgt}
    {holds : tgt.State → Prop} (keeps : sim.KeepsAlong holds) (s : MatchedStep sim) :
    ∃ result : TargetEnd sim,
      KeepsStepAnswer sim holds s.index s.next s.target s.events result := by
  obtain ⟨index', steps, hTarget⟩ := keeps s.matched s.step
  obtain ⟨target', run, hTail⟩ := hTarget
  exact ⟨⟨index', steps, target'⟩, ⟨run, hTail.1, hTail.2.1, hTail.2.2⟩⟩

/-- A property that holds at every matched target state and along every answer holds at every
state a deterministic target reaches from a matched pair whose source never gets stuck. The
proof follows `ForwardSim.catchUp`: a state within the first answer is on that answer, and a state
beyond it is reached from the next matched pair. -/
public theorem KeepsAlong.holds {src tgt : Semantics} {sim : ForwardSim src tgt}
    {holds : tgt.State → Prop} (keeps : sim.KeepsAlong holds) (det : tgt.Deterministic)
    (atMatched :
      ∀ {index : sim.Index} {source : src.State} {target : tgt.State},
        sim.Match index source target → holds target) :
    ∀ (steps : Nat) (index : sim.Index) {source : src.State} {target last : tgt.State}
      {trace : List Event},
      sim.Match index source target →
        src.Safe source → tgt.StarN steps target trace last → holds last := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ihSteps =>
    intro index
    induction index using sim.wf.induction with
    | _ index ihIndex =>
      intro source target last trace matched safe run
      rcases safe 0 [] source (StarN.refl _) with halted | ⟨events, next, step⟩
      · -- a halted source matches a halted target, which has not moved
        obtain ⟨-, rfl, -⟩ := run.of_halted ⟨det, sim.halted matched halted⟩
        exact atMatched matched
      · obtain ⟨ans, hAns⟩ :=
          keepsStepAnswer keeps ⟨index, source, next, target, events, matched, step⟩
        by_cases within : steps ≤ ans.steps
        · -- the state lies on the answer
          exact hAns.along steps trace last within run
        · -- the answer is a prefix of the given run: go on from the next matched pair
          obtain ⟨remaining, remainingRun, -⟩ :=
            StarN.prefix det ⟨ans.steps, events, ans.state, hAns.run⟩ ⟨steps, trace, last, run⟩
              (show ans.steps ≤ steps by omega)
          dsimp only at remainingRun
          by_cases zero : ans.steps = 0
          · rw [zero, Nat.sub_zero] at remainingRun
            exact
              ihIndex ans.index (hAns.decreases.resolve_left (by omega)) hAns.matched
                (safe.step step) remainingRun
          · exact
              ihSteps (steps - ans.steps) (by omega) ans.index hAns.matched (safe.step step)
                remainingRun

end ForwardSim

end Millipede.Sim

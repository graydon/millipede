module

public import Millipede.Link.Headline
public import Millipede.Compile.Events

/-!
# Event budgets of a program

A program's event budget bounds the events of each class that one reactor step, a call of `init`
or `step`, emits. It is the larger of the budgets of `init` and `step` for that class, as their
declarations publish them, so the link reads it from two declarations and no body.

`Checked.keeps` proves that every function of a program keeps its budgets, from the check of each
function against its callees' budgets, by the same fold over modules and functions that builds the
program's meanings in `Sources`. `reactor_step_count_le` then bounds each step of the source
reactor, and `Headline.events_within` carries the bound to the machine through the headline
theorem's equality of traces: every trace of the machine is a prefix of the trace of some `n`
reactor steps of the source and holds at most `n` times the step's budget of events of the class.
The proof reads no pass of the compiler.
-/

namespace Millipede.Link

open Millipede.Core Millipede.Events Sim

/-- Every symbol of the environment `env` keeps, for every class, the budget that `budgets` gives
it, under the classification `classes` of externs. -/
def EnvKeeps (classes : ExternName → List String) (budgets : String → Budgets) (env : Env) : Prop :=
  ∀ sym cls, Env.Budget (counts classes cls) ((budgets sym).get cls) env sym

/-- The check of the function `f` passes with its budget among `budgets`, against a scope that
agrees with the classification `classes` on the externs `f` calls and with `budgets` on the
functions `f` calls. This is proof-only evidence, which the build's check of each function
gives. -/
public def FnChecked (classes : ExternName → List String) (budgets : String → Budgets) (f : Fn) :
    Prop :=
  ∃ scope : Scope,
    scope.check f.body (budgets f.name) = true ∧
      (∀ name ∈ f.body.externs, ∀ cls ∈ classes name, cls ∈ scope.classesOf name) ∧
      (∀ sym ∈ f.body.callees, scope.budgetsOf sym = budgets sym)

/-- Extending an environment that keeps the budgets by functions whose checks pass keeps them:
each function keeps its own by `fn_within`, because the functions before it keep theirs. -/
theorem extendEnv_keeps {classes : ExternName → List String} {budgets : String → Budgets}
    {width : Width} {oracle : Oracle} :
    ∀ (fns : List Fn) {env : Env},
      EnvKeeps classes budgets env →
        (∀ f ∈ fns, FnChecked classes budgets f) →
        EnvKeeps classes budgets (extendEnv width oracle env fns)
  | [], _, keeps, _ => keeps
  | f :: fns, env, keeps, checked =>
    extendEnv_keeps fns
      (fun sym cls args world r called => by
        dsimp only at called
        split at called
        · next h =>
            subst h
            obtain ⟨scope, chk, hScope⟩ := checked f (.head _)
            let spec : BudgetSpec := ⟨classes, scope, budgets f.name⟩
            have ok : FnBudgetOk spec ⟨width, env, oracle⟩ f :=
              ⟨chk, hScope.1, fun s m c => by
                rw [hScope.2 s m]
                exact keeps s c⟩
            exact fn_within ⟨⟨width, env, oracle⟩, f, args, world⟩ ok cls called
        · exact keeps sym cls args world r called)
      fun g m => checked g (.tail _ m)

/-- The meanings of a program whose every function passes its check, built by the same fold over
modules as `Sources`. This is proof-only evidence. -/
public inductive Checked (width : Width) (classes : ExternName → List String)
    (budgets : String → Budgets) : (Oracle → Env) → Prop where
  /-- the program with no modules -/
  | empty : Checked width classes budgets (fun _ _ _ _ => none)
  /-- one more module, whose functions pass their checks -/
  |
  add {meaning : Oracle → Env} (module : Module) :
    Checked width classes budgets meaning →
      (∀ f ∈ module.fns, FnChecked classes budgets f) →
      Checked width classes budgets (fun oracle => moduleEnv width oracle (meaning oracle) module)

/-- **Every function of a checked program keeps its budgets**, under every oracle. -/
theorem Checked.keeps {width : Width} {classes : ExternName → List String}
    {budgets : String → Budgets} {meaning : Oracle → Env}
    (checked : Checked width classes budgets meaning) (oracle : Oracle) :
    EnvKeeps classes budgets (meaning oracle) :=
  match checked with
  | .empty => fun _sym _cls _args _world _res called => nomatch called
  | .add module c fns => extendEnv_keeps module.fns (c.keeps oracle) fns

/-- The budget of one reactor step for the class `cls`: the larger of the budgets of `init` and
`step`. -/
public def stepBudget (budgets : String → Budgets) (entry : ProgramEntry) (cls : String) : Nat :=
  max ((budgets entry.init).get cls) ((budgets entry.step).get cls)

/-- Context for bounding the events emitted by one source reactor step. This is a mix of data
and proofs. -/
private structure EventStepCtx where
  /-- classification of extern calls into event classes -/
  classes : ExternName → List String
  /-- per-function event budgets -/
  budgets : String → Budgets
  /-- Core function environment -/
  env : Env
  /-- every symbol in `env` keeps its declared budgets -/
  keeps : EnvKeeps classes budgets env
  /-- predicate identifying process-ending extern calls -/
  exits : ExternCall → Bool
  /-- reactor entry specification -/
  entry : ProgramEntry
  /-- event class being counted -/
  cls : String

/-- **Each step of the source reactor keeps the step's budget**, when the program's functions
keep theirs: a step's events are a prefix of the events its call of `init` or `step` appends. -/
theorem reactor_step_count_le (ctx : EventStepCtx) {state next : Reactor.State}
    {events : List Event}
    (step : Reactor.transition ctx.exits ctx.env ctx.entry state = some { events, next }) :
    World.count (counts ctx.classes ctx.cls) events ≤ stepBudget ctx.budgets ctx.entry ctx.cls := by
  have callLe {sym root world}
    (called : Reactor.call ctx.exits ctx.env sym root world = some { events, next }) :
    World.count (counts ctx.classes ctx.cls) events ≤ (ctx.budgets sym).get ctx.cls := by
    unfold Reactor.call at called
    split at called <;> cases called
    obtain ⟨appended, eq, le⟩ := ctx.keeps sym ctx.cls _ _ _ ‹_›
    dsimp only at eq
    rw [eq, List.drop_left]
    exact Nat.le_trans (World.count_le_of_prefix (Reactor.cutAtExit_prefix ctx.exits appended)) le
  match state with
  | .beforeInit _ _ => exact Nat.le_trans (callLe step) (Nat.le_max_left _ _)
  | .running _ _ => exact Nat.le_trans (callLe step) (Nat.le_max_right _ _)
  | .ended _ => cases step

/-- Per-step bound on counted events for a semantics. This is a mix of data and proofs. -/
private structure StepCountBound where
  /-- the semantics being bounded -/
  sem : Semantics
  /-- predicate selecting events to count -/
  counted : ExternName → Bool
  /-- maximum counted events per step -/
  perStep : Nat
  /-- each single step emits at most `perStep` counted events -/
  stepLe : ∀ state events next, sem.Step state events next → World.count counted events ≤ perStep

/-- A run of `n` steps, each of which emits at most `perStep` counted events, emits at most
`n * perStep`. -/
theorem StarN.count_le (b : StepCountBound) {steps : Nat} {start last : b.sem.State}
    {trace : List Event} (run : b.sem.StarN steps start trace last) :
    World.count b.counted trace ≤ steps * b.perStep := by
  induction run with
  | refl => exact Nat.zero_le _
  | step head _ ih =>
    rw [World.count_append, Nat.succ_mul, Nat.add_comm _ b.perStep]
    exact Nat.add_le_add (b.stepLe _ _ _ head) ih

/-- A machine trace bounded by the event budget of `n` source reactor steps. This is proof-only
evidence. -/
public structure EventBudgetBound (target : Target) (meaning : Oracle → Env) (entry : ProgramEntry)
    (oracle : Oracle) (classes : ExternName → List String) (budgets : String → Budgets)
    (sourceStart : Reactor.State) (cls : String) (trace : List Event) (n : Nat)
    (longer : List Event) (last : Reactor.State) : Prop where
  /-- the machine trace is a prefix of the source trace -/
  isPrefix : trace <+: longer
  /-- the source reactor reaches `last` in `n` steps emitting `longer` -/
  sourceRun : (sourceReactor target meaning entry oracle).StarN n sourceStart longer last
  /-- the count of `cls` events in `trace` is within `n` step budgets -/
  within : World.count (counts classes cls) trace ≤ n * stepBudget budgets entry cls

/-- **The machine keeps the program's event budget per reactor step.** Under the headline
theorem's four properties for a run of a program whose functions pass their checks, every trace
the machine emits is a prefix of the trace of `n` reactor steps of the source, for some `n`, and
holds at most `n` times the step's budget of events of the class `cls`. The machine's trace is a
prefix of a trace of the source by the headline theorem, and the source's steps each keep the
step's budget. -/
-- readability-allow: binders (public theorem on 8-parameter Headline.Holds consumed by Meta/Events.lean)
public theorem Headline.events_within {target : Target} {meaning : Oracle → Env}
    {classes : ExternName → List String} {budgets : String → Budgets}
    (checked : Checked target.toolchain.width classes budgets meaning) {entry : ProgramEntry}
    {oracle : Oracle} {machine : Semantics} {sourceStart : Reactor.State} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds :
      Headline.Holds (sourceReactor target meaning entry oracle) machine sourceStart start
        stackPointer stackTop stackBound stepBound)
    (cls : String) {steps : Nat} {trace : List Event} {state : machine.State}
    (run : machine.StarN steps start trace state) :
    ∃ (n : Nat) (longer : List Event) (last : Reactor.State),
      EventBudgetBound target meaning entry oracle classes budgets sourceStart cls trace n longer
        last := by
  obtain ⟨longer, isPrefix, hSrc⟩ :=
    (holds.traces trace).mpr ⟨trace, List.prefix_refl _, state, steps, run⟩
  obtain ⟨last, n, sourceRun⟩ := hSrc
  let stepCtx : EventStepCtx :=
    ⟨classes, budgets, meaning oracle, checked.keeps oracle, target.toolchain.exits, entry, cls⟩
  let bound : StepCountBound :=
    ⟨sourceReactor target meaning entry oracle, counts classes cls, stepBudget budgets entry cls,
      fun _ _ _ => reactor_step_count_le stepCtx⟩
  exact
    ⟨n, longer, last,
      ⟨isPrefix, sourceRun,
        Nat.le_trans (World.count_le_of_prefix isPrefix) (StarN.count_le bound sourceRun)⟩⟩

end Millipede.Link

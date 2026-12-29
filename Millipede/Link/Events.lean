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
            obtain ⟨scope, chk, rest⟩ := checked f (.head _)
            obtain ⟨ext, cal⟩ := rest
            exact
              fn_within chk
                ⟨ext, fun s m c => by
                  rw [cal s m]
                  exact keeps s c⟩
                cls called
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

/-- **Each step of the source reactor keeps the step's budget**, when the program's functions
keep theirs: a step's events are a prefix of the events its call of `init` or `step` appends. -/
theorem reactor_step_count_le {classes : ExternName → List String} {budgets : String → Budgets}
    {env : Env} (keeps : EnvKeeps classes budgets env) :
    ∀ {exits : ExternCall → Bool} {entry : ProgramEntry} (cls : String) {state next : Reactor.State}
      {events : List Event},
      Reactor.transition exits env entry state = some { events, next } →
        World.count (counts classes cls) events ≤ stepBudget budgets entry cls := by
  intro exits entry cls state next events step
  have callLe {sym root world}
    (called : Reactor.call exits env sym root world = some { events, next }) :
    World.count (counts classes cls) events ≤ (budgets sym).get cls := by
    unfold Reactor.call at called
    split at called <;> cases called
    obtain ⟨appended, eq, le⟩ := keeps sym cls _ _ _ ‹_›
    dsimp only at eq
    rw [eq, List.drop_left]
    exact Nat.le_trans (World.count_le_of_prefix (Reactor.cutAtExit_prefix exits appended)) le
  match state with
  | .beforeInit _ _ => exact Nat.le_trans (callLe step) (Nat.le_max_left _ _)
  | .running _ _ => exact Nat.le_trans (callLe step) (Nat.le_max_right _ _)
  | .ended _ => cases step

/-- A run of `n` steps, each of which emits at most `perStep` counted events, emits at most
`n * perStep`. -/
theorem StarN.count_le {sem : Semantics} {counted : ExternName → Bool} {perStep : Nat}
    (stepLe :
      ∀ state events next, sem.Step state events next → World.count counted events ≤ perStep) :
    ∀ {steps : Nat} {start last : sem.State} {trace : List Event},
      sem.StarN steps start trace last → World.count counted trace ≤ steps * perStep := by
  intro steps start last trace run
  induction run with
  | refl => exact Nat.zero_le _
  | step head _ ih =>
    rw [World.count_append, Nat.succ_mul, Nat.add_comm _ perStep]
    exact Nat.add_le_add (stepLe _ _ _ head) ih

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
public theorem Headline.events_within {target : Target} {meaning : Oracle → Env}
    {classes : ExternName → List String} {budgets : String → Budgets}
    (checked : Checked target.toolchain.width classes budgets meaning) :
    ∀ {entry : ProgramEntry} {oracle : Oracle} {machine : Semantics} {sourceStart : Reactor.State}
      {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
      {stackBound stepBound : Option Nat},
      Headline.Holds (sourceReactor target meaning entry oracle) machine sourceStart start
          stackPointer stackTop stackBound stepBound →
        ∀ (cls : String) {steps : Nat} {trace : List Event} {state : machine.State},
          machine.StarN steps start trace state →
            ∃ (n : Nat) (longer : List Event) (last : Reactor.State),
              EventBudgetBound target meaning entry oracle classes budgets sourceStart cls trace n
                longer last := by
  intro entry oracle machine sourceStart start stackPointer stackTop stackBound stepBound holds cls
    steps trace state run
  obtain ⟨longer, isPrefix, rest⟩ :=
    (holds.traces trace).mpr ⟨trace, List.prefix_refl _, state, steps, run⟩
  obtain ⟨last, n, sourceRun⟩ := rest
  exact
    ⟨n, longer, last,
      ⟨isPrefix, sourceRun,
        Nat.le_trans (World.count_le_of_prefix isPrefix)
          (StarN.count_le (fun _ _ _ => reactor_step_count_le (checked.keeps oracle) cls)
            sourceRun)⟩⟩

end Millipede.Link

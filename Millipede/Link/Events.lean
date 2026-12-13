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

@[expose] public section

namespace Millipede.Link

open Millipede.Core Millipede.Events Sim

/-- Every symbol of the environment `env` keeps, for every class, the budget that `budgets` gives
it, under the classification `classes` of externs. -/
def EnvKeeps (classes : ExternName → List String) (budgets : String → Budgets) (env : Env) :
    Prop :=
  ∀ sym cls, Env.Budget (counts classes cls) ((budgets sym).get cls) env sym

/-- The check of the function `f` passes with its budget among `budgets`, against a scope that
agrees with the classification `classes` on the externs `f` calls and with `budgets` on the
functions `f` calls. This is proof-only evidence, which the build's check of each function
gives. -/
def FnChecked (classes : ExternName → List String) (budgets : String → Budgets) (f : Fn) : Prop :=
  ∃ scope : Scope, scope.check f.body (budgets f.name) = true ∧
    (∀ name ∈ f.body.externs, ∀ cls ∈ classes name, cls ∈ scope.classesOf name) ∧
    (∀ sym ∈ f.body.callees, scope.budgetsOf sym = budgets sym)

/-- Extending an environment that keeps the budgets by functions whose checks pass keeps them:
each function keeps its own by `fn_within`, because the functions before it keep theirs. -/
theorem extendEnv_keeps {classes : ExternName → List String} {budgets : String → Budgets}
    {width : Width} {oracle : Oracle} :
    ∀ (fns : List Fn) {env : Env}, EnvKeeps classes budgets env →
      (∀ f ∈ fns, FnChecked classes budgets f) →
      EnvKeeps classes budgets (extendEnv width oracle env fns)
  | [], _, keeps, _ => keeps
  | f :: fns, env, keeps, checked => by
    show EnvKeeps classes budgets (extendEnv width oracle
      (fun sym => if sym = f.name then f.meaning { width, env, oracle } else env sym) fns)
    refine extendEnv_keeps fns ?_ fun g member => checked g (by simp [member])
    intro sym cls args world r called
    by_cases same : sym = f.name
    · -- the new function keeps its budget, its callees being among the functions before it
      subst same
      obtain ⟨scope, check, externs, callees⟩ := checked f (by simp)
      simp only [ite_true] at called
      exact fn_within check
        ⟨externs, fun sym member cls => (callees sym member) ▸ keeps sym cls⟩ cls called
    · simp only [same, ite_false] at called
      exact keeps sym cls args world r called

/-- The meanings of a program whose every function passes its check, built by the same fold over
modules as `Sources`. This is proof-only evidence. -/
inductive Checked (width : Width) (classes : ExternName → List String)
    (budgets : String → Budgets) : (Oracle → Env) → Prop where
  /-- the program with no modules -/
  | empty : Checked width classes budgets (fun _ _ _ _ => none)
  /-- one more module, whose functions pass their checks -/
  | add {meaning : Oracle → Env} (module : Module) : Checked width classes budgets meaning →
      (∀ f ∈ module.fns, FnChecked classes budgets f) →
      Checked width classes budgets (fun oracle => moduleEnv width oracle (meaning oracle) module)

/-- **Every function of a checked program keeps its budgets**, under every oracle. -/
theorem Checked.keeps {width : Width} {classes : ExternName → List String}
    {budgets : String → Budgets} {meaning : Oracle → Env}
    (checked : Checked width classes budgets meaning) (oracle : Oracle) :
    EnvKeeps classes budgets (meaning oracle) := by
  induction checked with
  | empty => intro _ _ _ _ _ called; cases called
  | add module _ fns ih => exact extendEnv_keeps module.fns ih fns

/-- The events a reactor step keeps are a prefix of those its call appends. -/
theorem cutAtExit_prefix (exits : ExternCall → Bool) :
    ∀ events : List Event, (Reactor.cutAtExit exits events).1 <+: events
  | [] => List.prefix_refl _
  | event :: rest => by
    simp only [Reactor.cutAtExit]
    split
    · exact List.prefix_cons_inj _ |>.mpr (List.nil_prefix)
    · exact List.prefix_cons_inj _ |>.mpr (cutAtExit_prefix exits rest)

/-- The budget of one reactor step for the class `cls`: the larger of the budgets of `init` and
`step`. -/
def stepBudget (budgets : String → Budgets) (entry : ProgramEntry) (cls : String) : Nat :=
  max ((budgets entry.init).get cls) ((budgets entry.step).get cls)

/-- **Each step of the source reactor keeps the step's budget**, when the program's functions
keep theirs: a step's events are a prefix of the events its call of `init` or `step` appends. -/
theorem reactor_step_count_le {classes : ExternName → List String} {budgets : String → Budgets}
    {exits : ExternCall → Bool} {env : Env} {entry : ProgramEntry} (cls : String)
    (keeps : EnvKeeps classes budgets env) {state next : Reactor.State} {events : List Event}
    (step : Reactor.transition exits env entry state = some { events, next }) :
    World.count (counts classes cls) events ≤ stepBudget budgets entry cls := by
  -- a call of `sym` emits at most its budget
  have callLe : ∀ sym root world, Reactor.call exits env sym root world = some { events, next } →
      World.count (counts classes cls) events ≤ (budgets sym).get cls := by
    intro sym root world called
    unfold Reactor.call at called
    split at called <;> try contradiction
    rename_i world' found
    cases called
    obtain ⟨appended, eq, le⟩ := keeps sym cls _ _ _ found
    simp only at eq
    rw [eq, List.drop_left]
    exact Nat.le_trans (World.count_le_of_prefix (cutAtExit_prefix exits appended)) le
  cases state with
  | beforeInit root world =>
    exact Nat.le_trans (callLe _ _ _ step) (Nat.le_max_left _ _)
  | running root world =>
    exact Nat.le_trans (callLe _ _ _ step) (Nat.le_max_right _ _)
  | ended world => cases step

/-- A run of `n` steps, each of which emits at most `perStep` counted events, emits at most
`n * perStep`. -/
theorem StarN.count_le {sem : Semantics} {counted : ExternName → Bool} {perStep : Nat}
    (stepLe : ∀ state events next, sem.Step state events next →
      World.count counted events ≤ perStep)
    {steps : Nat} {start last : sem.State} {trace : List Event}
    (run : sem.StarN steps start trace last) : World.count counted trace ≤ steps * perStep := by
  induction run with
  | refl => simp
  | step head _ ih =>
    have := stepLe _ _ _ head
    rw [World.count_append, Nat.succ_mul]
    omega

/-- **The machine keeps the program's event budget per reactor step.** Under the headline
theorem's four properties for a run of a program whose functions pass their checks, every trace
the machine emits is a prefix of the trace of `n` reactor steps of the source, for some `n`, and
holds at most `n` times the step's budget of events of the class `cls`. The machine's trace is a
prefix of a trace of the source by the headline theorem, and the source's steps each keep the
step's budget. -/
theorem Headline.events_within {target : Target} {meaning : Oracle → Env}
    {entry : ProgramEntry} {oracle : Oracle} {classes : ExternName → List String}
    {budgets : String → Budgets} (checked : Checked target.toolchain.width classes budgets meaning)
    {machine : Semantics} {sourceStart : Reactor.State} {start : machine.State}
    {stackPointer : machine.State → Nat} {stackTop : Nat} {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (sourceReactor target meaning entry oracle) machine sourceStart start
      stackPointer stackTop stackBound stepBound)
    (cls : String) {steps : Nat} {trace : List Event} {state : machine.State}
    (run : machine.StarN steps start trace state) :
    ∃ (n : Nat) (longer : List Event) (last : Reactor.State), trace <+: longer ∧
      (sourceReactor target meaning entry oracle).StarN n sourceStart longer last ∧
      World.count (counts classes cls) trace ≤ n * stepBudget budgets entry cls := by
  -- the machine's trace is a prefix of a trace of the source
  obtain ⟨longer, isPrefix, last, n, sourceRun⟩ :=
    (holds.traces trace).mpr ⟨trace, List.prefix_refl _, state, steps, run⟩
  refine ⟨n, longer, last, isPrefix, sourceRun, ?_⟩
  -- whose steps each keep the step's budget
  exact Nat.le_trans (World.count_le_of_prefix isPrefix) (StarN.count_le
    (fun _ _ _ step => reactor_step_count_le cls (checked.keeps oracle) step) sourceRun)

end Millipede.Link

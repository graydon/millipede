module

public import Millipede.Core.SemProofs

/-!
# Event budgets

An event budget bounds the events of one class that a call of a function appends to the world, so
a step that turns one input byte into many system calls is caught before the program runs. Which
events are counted is given by a predicate on extern names, and `World.count` counts the events of
a world that it admits.

A budget is inferred as a cost bound is. `Exp.eventBound` sums the weights of the calls on the worst
path through a term, taking the larger branch of each choice and multiplying a loop's body by its
static bound, where the weight of a call of a Millipede function is the callee's budget and that of
an extern call is one when the extern is counted.

`Exp.eval_count_le` proves the bound sound over Core's semantics, as `Exp.eval_steps_le` proves the
step bound: a run of a term whose callees keep their budgets raises the count of the world by at
most the term's event bound. `Fn.meaning_budget` lifts it to a function's meaning in the form of a
trace contract, the events a call appends and that `counted` admits being at most the bound.
-/

namespace Millipede.Core

/-- The number of events of a world whose extern `counted` admits. -/
@[expose] public def World.count (counted : ExternName → Bool) (world : World) : Nat :=
  (world.filter fun event => counted event.call.name).length

@[simp]
public theorem World.count_append (counted : ExternName → Bool) (first second : World) :
    World.count counted (first ++ second) =
      World.count counted first + World.count counted second := by
  simp [World.count, List.filter_append]

@[simp]
public theorem World.count_nil (counted : ExternName → Bool) : World.count counted [] = 0 :=
  rfl

/-- A prefix of a world has at most its counted events. -/
public theorem World.count_le_of_prefix {counted : ExternName → Bool} {first second : World}
    (isPrefix : first <+: second) : World.count counted first ≤ World.count counted second :=
  (isPrefix.sublist.filter _).length_le

/-- A call of the symbol `sym` in the environment `env` appends events to the world, at most
`budget` of which `counted` admits. This is a `Prop`, the trace contract of an event budget. -/
@[expose] public def Env.Budget (counted : ExternName → Bool) (budget : Nat) (env : Env) (sym : String) : Prop :=
  ∀ args world r,
    env sym args world = some r →
      ∃ events : World, r.world = world ++ events ∧ World.count counted events ≤ budget

/-- The extern a callee calls, if it is one. -/
@[expose] public def Callee.extern? : Callee → Option ExternName
  | .fn _ => none
  | .externC sym => some (.cfn sym)
  | .syscall number => some (.syscall number)

mutual
/-- The events on the worst path through a term, where a call of `callee` weighs `weight callee`:
a branch takes the larger of its arms and a loop multiplies its body by its static bound. -/
@[expose] public def Exp.eventBound (weight : Callee → Nat) : Exp → Nat
  | .call callee _ _ => weight callee
  | .letIn _ bound body => bound.eventBound weight + body.eventBound weight
  | .assign _ rhs => rhs.eventBound weight
  | .seq first second => first.eventBound weight + second.eventBound weight
  | .ite _ thenBranch elseBranch =>
    max (thenBranch.eventBound weight) (elseBranch.eventBound weight)
  | .matchEnum _ arms => arms.eventBound weight
  | .switch _ _ arms dflt => max (arms.eventBound weight) (dflt.eventBound weight)
  | .loop _ _ _ limit body => limit * body.eventBound weight
  | _ => 0
/-- The largest event bound of an arm of a list. -/
@[expose] public def ExpList.eventBound (weight : Callee → Nat) : ExpList → Nat
  | .nil => 0
  | .cons arm rest => max (arm.eventBound weight) (rest.eventBound weight)
end

mutual
/-- A term in which no call weighs anything has no events. -/
public theorem Exp.eventBound_zero : ∀ e : Exp, e.eventBound (fun _ => 0) = 0
  | .call .. | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. |
    .slice .. | .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => by simp [Exp.eventBound]
  | .letIn _ bound body => by simp [Exp.eventBound, bound.eventBound_zero, body.eventBound_zero]
  | .assign _ rhs => by simp [Exp.eventBound, rhs.eventBound_zero]
  | .seq a b => by simp [Exp.eventBound, a.eventBound_zero, b.eventBound_zero]
  | .ite _ a b => by simp [Exp.eventBound, a.eventBound_zero, b.eventBound_zero]
  | .matchEnum _ arms => by simp [Exp.eventBound, arms.eventBound_zero]
  | .switch _ _ arms dflt => by simp [Exp.eventBound, arms.eventBound_zero, dflt.eventBound_zero]
  | .loop _ _ _ _ body => by simp [Exp.eventBound, body.eventBound_zero]
/-- A list of arms in which no call weighs anything has no events. -/
private theorem ExpList.eventBound_zero : ∀ arms : ExpList, arms.eventBound (fun _ => 0) = 0
  | .nil => rfl
  | .cons arm rest => by simp [ExpList.eventBound, arm.eventBound_zero, rest.eventBound_zero]
end

/-- What a run of a term needs for its event bound to be sound, which is proof-only evidence: each
Millipede function it calls keeps its weight as a budget, and each extern it calls that `counted`
admits weighs at least one. -/
public structure Weighs (counted : ExternName → Bool) (weight : Callee → Nat) (env : Env)
    (callees : List String) (externs : List ExternName) : Prop where
  /-- each callee appends at most its weight of counted events -/
  fns : ∀ sym ∈ callees, Env.Budget counted (weight (.fn sym)) env sym
  /-- each counted extern weighs at least one -/
  externs :
    ∀ callee name,
      callee.extern? = some name → name ∈ externs → counted name = true → 1 ≤ weight callee

/-- The weighing of a term's callees and externs gives that of the first of two parts. -/
private theorem Weighs.left {counted : ExternName → Bool} {weight : Callee → Nat} {env : Env}
    {callees callees' : List String} {externs externs' : List ExternName}
    (weighs : Weighs counted weight env (callees ++ callees') (externs ++ externs')) :
    Weighs counted weight env callees externs :=
  ⟨fun sym member => weighs.fns sym (by simp [member]), fun callee name named member =>
    weighs.externs callee name named (by simp [member])⟩

/-- The weighing of a term's callees and externs gives that of the second of two parts. -/
private theorem Weighs.right {counted : ExternName → Bool} {weight : Callee → Nat} {env : Env}
    {callees callees' : List String} {externs externs' : List ExternName}
    (weighs : Weighs counted weight env (callees ++ callees') (externs ++ externs')) :
    Weighs counted weight env callees' externs' :=
  ⟨fun sym member => weighs.fns sym (by simp [member]), fun callee name named member =>
    weighs.externs callee name named (by simp [member])⟩

/-- A call appends at most the callee's weight of counted events. -/
private theorem Ctx.call_count_le {counted : ExternName → Bool} {weight : Callee → Nat} {ctx : Ctx}
    {callee : Callee} {sig : Sig} {args : List Atom} {passed : List Val} {world : World}
    {r : CallResult}
    (weighs :
      Weighs counted weight ctx.env (Exp.call callee sig args).callees
        (Exp.call callee sig args).externs)
    (called : ctx.call callee sig passed world = some r) :
    World.count counted r.world ≤ World.count counted world + weight callee := by
  -- an extern appends one event, counted when its extern is
  have extern :
    ∀ name,
      callee.extern? = some name →
        ctx.callExtern name sig passed world = some r →
        World.count counted r.world ≤ World.count counted world + weight callee := by
    intro name named h
    obtain ⟨event, eventName, eq⟩ := Ctx.callExtern_event h
    have hge :=
      weighs.externs callee name named (by cases callee <;> cases named <;> simp [Exp.externs])
    rw [eq]
    by_cases hc : counted name = true
    · have := hge hc; simp [World.count, eventName, hc]; omega
    · simp [World.count, eventName, hc]
  cases callee with
  | fn sym =>
    obtain ⟨events, eq, le⟩ := weighs.fns sym (by simp [Exp.callees]) _ _ _ called
    rw [eq]; simpa using le
  | externC sym => exact extern _ rfl called
  | syscall number => exact extern _ rfl called

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- **A run raises the count of the world by at most the term's event bound.** A term that
evaluates, in a context whose callees keep their weights as budgets and whose counted externs
weigh at least one, ends in a world with at most `e.eventBound weight` more counted events than
it started with. The proof follows `Exp.eval` arm by arm as `Exp.eval_steps_le` does: only a call
changes the world, a choice adds the events of the branch taken, and a loop those of at most
`limit` iterations. -/
public theorem Exp.eval_count_le (counted : ExternName → Bool) (weight : Callee → Nat) (ctx : Ctx)
    (e : Exp) (st : State) (weighs : Weighs counted weight ctx.env e.callees e.externs) :
    ∀ out ∈ e.eval ctx st,
      World.count counted out.state.world ≤ World.count counted st.world + e.eventBound weight := by
  intro out (h : e.eval ctx st = some out)
  -- each arm bounds the parts that ran, weighed as the term is, and arithmetic closes the goal
  cases e with
  | call callee sig args =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i r called
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Exp.eventBound] using Ctx.call_count_le weighs called
  | letIn ty bound body =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals have h1 := Exp.eval_count_le counted weight ctx bound _ weighs.left _ (by assumption)
    all_goals
      first
      | ( obtain ⟨o, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
          have h2 := Exp.eval_count_le counted weight ctx body _ weighs.right _ hbody)
      | cases h
    all_goals ((try simp at h2); simp [Exp.eventBound] at h1 ⊢; omega)
  | assign p rhs =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals have h1 := Exp.eval_count_le counted weight ctx rhs _ weighs _ (by assumption)
    all_goals
      first
      | cases h
      | ( split at h <;> try contradiction
          obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp h
          -- writing a place keeps the world
          unfold State.set at hset; (repeat' split at hset) <;> cases hset)
    all_goals (simp [Exp.eventBound] at h1 ⊢; omega)
  | seq first second =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals have h1 := Exp.eval_count_le counted weight ctx first _ weighs.left _ (by assumption)
    all_goals
      first
      | cases h
      | have h2 := Exp.eval_count_le counted weight ctx second _ weighs.right _ h
    all_goals ((try simp at h2); simp [Exp.eventBound] at h1 ⊢; omega)
  | ite cond thenBranch elseBranch =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals
      first
      | have h1 := Exp.eval_count_le counted weight ctx thenBranch _ weighs.left _ h
      | have h1 := Exp.eval_count_le counted weight ctx elseBranch _ weighs.right _ h
    all_goals (simp [Exp.eventBound] at h1 ⊢; omega)
  | matchEnum scrut arms =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o, harm, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := ExpList.evalArm_count_le counted weight ctx arms _ _ weighs _ harm
    all_goals (simp [Exp.eventBound] at h1 ⊢; omega)
  | switch scrut cases arms dflt =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    all_goals
      first
      | have h1 := ExpList.evalArm_count_le counted weight ctx arms _ _ weighs.left _ h
      | have h1 := Exp.eval_count_le counted weight ctx dflt _ weighs.right _ h
    all_goals (simp [Exp.eventBound] at h1 ⊢; omega)
  | loop ty lo hi limit body =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i hle
    have h1 :=
      Exp.iterate_le (fun s => World.count counted s.world) (perIteration := body.eventBound weight)
        (fun i s o ho => by
          obtain ⟨o', hbody, rfl⟩ := Option.map_eq_some_iff.mp ho
          simpa using Exp.eval_count_le counted weight ctx body _ weighs _ hbody)
        _ _ _ _ h
    have h2 := Nat.mul_le_mul_right (body.eventBound weight) hle
    all_goals (simp [Exp.eventBound] at h1 h2 ⊢; omega)
  | _ =>
    simp only [Exp.eval] at h
    repeat' split at h
    all_goals
      first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Nat.le_add_right])
      | (cases h; simp [Nat.le_add_right])
      | cases h
/-- A run of arm `k` raises the count of the world by at most the largest bound of the arms. -/
private theorem ExpList.evalArm_count_le (counted : ExternName → Bool) (weight : Callee → Nat) (ctx : Ctx)
    (arms : ExpList) (k : Nat) (st : State)
    (weighs : Weighs counted weight ctx.env arms.callees arms.externs) :
    ∀ out ∈ arms.evalArm ctx k st,
      World.count counted out.state.world ≤
        World.count counted st.world + arms.eventBound weight := by
  intro out (h : arms.evalArm ctx k st = some out)
  cases arms with
  | nil => cases h
  | cons arm rest =>
    simp only [ExpList.evalArm] at h
    split at h
    all_goals
      first
      | have h1 := Exp.eval_count_le counted weight ctx arm _ weighs.left _ h
      | have h1 := ExpList.evalArm_count_le counted weight ctx rest _ _ weighs.right _ h
    all_goals (simp [ExpList.eventBound] at *; omega)
end

/-- **A function keeps the budget of its event bound.** A call of a function whose callees keep
their weights as budgets, and whose counted externs weigh at least one, appends events to the
world, at most `f.body.eventBound weight` of which `counted` admits. The count follows from
`Exp.eval_count_le`, and that the call only appends from `Fn.meaning_world`, since a callee that
keeps a budget only appends. -/
public theorem Fn.meaning_budget {counted : ExternName → Bool} {weight : Callee → Nat} {ctx : Ctx} {f : Fn}
    (weighs : Weighs counted weight ctx.env f.body.callees f.body.externs) {args : List Val}
    {world : World} {r : CallResult} (called : f.meaning ctx args world = some r) :
    ∃ events : World,
      r.world = world ++ events ∧ World.count counted events ≤ f.body.eventBound weight := by
  -- the call only appends, because every callee does
  obtain ⟨events, appended⟩ :=
    Fn.meaning_world
      (fun sym member args world r found => by
        obtain ⟨events, eq, _⟩ := weighs.fns sym member args world r found
        exact eq ▸ List.prefix_append _ _)
      called
  refine ⟨events, appended.symm, ?_⟩
  -- the run of the body raises the count by at most its event bound
  unfold Fn.meaning at called
  split at called <;> try contradiction
  simp only at called
  split at called <;> try contradiction
  rename_i ran
  split at called <;> cases called
  have le := Exp.eval_count_le counted weight ctx f.body _ weighs _ ran
  simp only at le appended
  rw [← appended] at le
  simpa using le

end Millipede.Core

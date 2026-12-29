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
@[expose]
public def World.count (counted : ExternName → Bool) (world : World) : Nat :=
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
@[expose]
public def Env.Budget (counted : ExternName → Bool) (budget : Nat) (env : Env) (sym : String) :
    Prop :=
  ∀ args world r,
    env sym args world = some r →
      ∃ events : World, r.world = world ++ events ∧ World.count counted events ≤ budget

/-- The extern a callee calls, if it is one. -/
@[expose]
public def Callee.extern? : Callee → Option ExternName
  | .fn _ => none
  | .externC sym => some (.cfn sym)
  | .syscall number => some (.syscall number)

mutual
/-- The events on the worst path through a term, where a call of `callee` weighs `weight callee`:
a branch takes the larger of its arms and a loop multiplies its body by its static bound. -/
@[expose]
public def Exp.eventBound (weight : Callee → Nat) : Exp → Nat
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
@[expose]
public def ExpList.eventBound (weight : Callee → Nat) : ExpList → Nat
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
  | .loop _ _ _ limit body => by simp [Exp.eventBound, body.eventBound_zero]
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

/-- The counting parameters and evaluation context for an event-budget proof. This is data. -/
private structure EventBudgetCtx where
  /-- predicate selecting which externs are counted -/
  counted : ExternName → Bool
  /-- event weight assigned to each callee -/
  weight : Callee → Nat
  /-- evaluation context of the run -/
  ctx : Ctx

/-- Inputs to one `Ctx.call` invocation in an event-budget proof. This is data. -/
private structure CallStep where
  /-- the callee invoked by the call -/
  callee : Callee
  /-- the callee signature -/
  sig : Sig
  /-- the argument expressions at the call site -/
  args : List Atom
  /-- the argument values passed to the callee -/
  passed : List Val
  /-- the world before the call -/
  world : World

/-- A call appends at most the callee's weight of counted events. -/
private theorem Ctx.call_count_le (budget : EventBudgetCtx) {step : CallStep} {r : CallResult}
    (weighs :
      Weighs budget.counted budget.weight budget.ctx.env
        (Exp.call step.callee step.sig step.args).callees
        (Exp.call step.callee step.sig step.args).externs)
    (called : budget.ctx.call step.callee step.sig step.passed step.world = some r) :
    World.count budget.counted r.world ≤
      World.count budget.counted step.world + budget.weight step.callee := by
  -- an extern appends one event, counted when its extern is
  have extern :
    ∀ name,
      step.callee.extern? = some name →
        budget.ctx.callExtern name step.sig step.passed step.world = some r →
        World.count budget.counted r.world ≤
          World.count budget.counted step.world + budget.weight step.callee := by
    intro name named h
    obtain ⟨event, eventName, eq⟩ := Ctx.callExtern_event h
    have hge :=
      weighs.externs step.callee name named
        (by cases hcal : step.callee <;> rw [hcal] at named <;> cases named <;> simp [Exp.externs])
    rw [eq]
    by_cases hc : budget.counted name = true
    · have := hge hc
      simp [World.count, eventName, hc]
      omega
    · simp [World.count, eventName, hc]
  cases hcal : step.callee with
  | fn sym =>
    rw [hcal] at called
    obtain ⟨events, eq, le⟩ := weighs.fns sym (by simp [hcal, Exp.callees]) _ _ _ called
    rw [eq]
    simpa using le
  | externC sym =>
    rw [hcal] at called
    have hres := extern (.cfn sym) (by simp [hcal, Callee.extern?]) called
    simpa [hcal] using hres
  | syscall number =>
    rw [hcal] at called
    have hres := extern (.syscall number) (by simp [hcal, Callee.extern?]) called
    simpa [hcal] using hres

/-- Writing a place leaves the world unchanged. -/
private theorem State.set_world_eq {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.world = st.world := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  rfl

/-- The fields of an `Exp.loop` node grouped for event-budget helper lemmas. This is data. -/
private structure EventLoopNode where
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- the lower-bound atom -/
  lo : Atom
  /-- the upper-bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp

/-- A loop raises the counted events by at most `limit` times its body bound when every iteration
raises them by at most its body bound. -/
private theorem Exp.eval_count_le_loop (budget : EventBudgetCtx) {lp : EventLoopNode} {st : State}
    {out : Outcome}
    (ih :
      ∀ s o,
        lp.body.eval budget.ctx s = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted s.world + lp.body.eventBound budget.weight)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval budget.ctx st = some out) :
    World.count budget.counted out.state.world ≤
      World.count budget.counted st.world +
        (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eventBound budget.weight := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  rename_i loVal hiVal _ _ hle
  have h1 :=
    Exp.iterate_le (fun s => World.count budget.counted s.world) (perIteration :=
      lp.body.eventBound budget.weight)
      (fun i s o ho => by
        obtain ⟨o', hbody, rfl⟩ := Option.map_eq_some_iff.mp ho
        simpa [Outcome.pop, State.pop, State.push] using ih _ _ hbody)
      (hiVal - loVal) loVal st.tick out h
  have h2 := Nat.mul_le_mul_right (lp.body.eventBound budget.weight) hle
  simp [Exp.eventBound, State.tick] at h1 h2 ⊢
  omega

/-- A start state paired with a resulting outcome. This is data. -/
private structure EventEvalPair where
  /-- the state before evaluation -/
  st : State
  /-- the outcome produced by evaluation -/
  out : Outcome

/-- The fields of an `Exp.assign` node grouped for event-budget helper lemmas. This is data. -/
private structure EventAssignNode where
  /-- the target place being written -/
  place : Place
  /-- the right-hand side expression -/
  rhs : Exp

/-- An assignment raises the counted events by at most its right-hand side's bound. -/
private theorem Exp.eval_count_le_assign (budget : EventBudgetCtx) {node : EventAssignNode}
    {ev : EventEvalPair}
    (ih :
      ∀ o,
        node.rhs.eval budget.ctx ev.st.tick = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted ev.st.tick.world + node.rhs.eventBound budget.weight)
    (h : (Exp.assign node.place node.rhs).eval budget.ctx ev.st = some ev.out) :
    World.count budget.counted ev.out.state.world ≤
      World.count budget.counted ev.st.world +
        (Exp.assign node.place node.rhs).eventBound budget.weight := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have h1 := ih _ (by assumption)
    split at h <;> try contradiction
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp h
    have hw := State.set_world_eq hset
    simp [Exp.eventBound, State.tick, Outcome.value, hw] at h1 ⊢
    omega
  · have h1 := ih _ (by assumption)
    cases h
    simp [Exp.eventBound, State.tick] at h1 ⊢
    omega

/-- The fields of an `Exp.letIn` node grouped for event-budget helper lemmas. This is data. -/
private structure EventLetNode where
  /-- the bound variable's type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp

/-- A `letIn` expression raises the counted events by at most the sum of its bound and body
bounds. -/
private theorem Exp.eval_count_le_letIn (budget : EventBudgetCtx) {node : EventLetNode}
    {ev : EventEvalPair}
    (ihBound :
      ∀ o,
        node.bound.eval budget.ctx ev.st.tick = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted ev.st.tick.world + node.bound.eventBound budget.weight)
    (ihBody :
      ∀ s o,
        node.body.eval budget.ctx s = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted s.world + node.body.eventBound budget.weight)
    (h : (Exp.letIn node.ty node.bound node.body).eval budget.ctx ev.st = some ev.out) :
    World.count budget.counted ev.out.state.world ≤
      World.count budget.counted ev.st.world +
        (Exp.letIn node.ty node.bound node.body).eventBound budget.weight := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have h1 := ihBound _ (by assumption)
    obtain ⟨o, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
    have h2 := ihBody _ _ hbody
    simp [Exp.eventBound, Outcome.pop, State.pop, State.push, State.tick] at h1 h2 ⊢
    omega
  · have h1 := ihBound _ (by assumption)
    cases h
    simp [Exp.eventBound, State.tick] at h1 ⊢
    omega

/-- A sequence expression raises the counted events by at most the sum of its sub-term bounds. -/
private theorem Exp.eval_count_le_seq (budget : EventBudgetCtx) {first second : Exp}
    {ev : EventEvalPair}
    (ihFirst :
      ∀ o,
        first.eval budget.ctx ev.st.tick = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted ev.st.tick.world + first.eventBound budget.weight)
    (ihSecond :
      ∀ s o,
        second.eval budget.ctx s = some o →
          World.count budget.counted o.state.world ≤
            World.count budget.counted s.world + second.eventBound budget.weight)
    (h : (Exp.seq first second).eval budget.ctx ev.st = some ev.out) :
    World.count budget.counted ev.out.state.world ≤
      World.count budget.counted ev.st.world + (Exp.seq first second).eventBound budget.weight := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have h1 := ihFirst _ (by assumption)
    have h2 := ihSecond _ _ h
    simp [Exp.eventBound, State.tick] at h1 h2 ⊢
    omega
  · have h1 := ihFirst _ (by assumption)
    cases h
    simp [Exp.eventBound, State.tick] at h1 ⊢
    omega

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- A run of a term raises the counted events by at most its event bound. -/
private theorem Exp.eval_count_le_aux (budget : EventBudgetCtx) (e : Exp) {st : State}
    (weighs : Weighs budget.counted budget.weight budget.ctx.env e.callees e.externs) :
    ∀ out ∈ e.eval budget.ctx st,
      World.count budget.counted out.state.world ≤
        World.count budget.counted st.world + e.eventBound budget.weight := by
  intro out (h : e.eval budget.ctx st = some out)
  cases e with
  | call callee sig args =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i r called
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Exp.eventBound] using
      Ctx.call_count_le budget (step := ⟨callee, sig, args, _, st.world⟩) weighs called
  | letIn ty bound body =>
    exact
      Exp.eval_count_le_letIn budget (node := ⟨ty, bound, body⟩) (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_count_le_aux budget bound weighs.left o ho)
        (fun s o ho => Exp.eval_count_le_aux budget body weighs.right o ho) h
  | assign p rhs =>
    exact
      Exp.eval_count_le_assign budget (node := ⟨p, rhs⟩) (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_count_le_aux budget rhs weighs o ho) h
  | seq first second =>
    exact
      Exp.eval_count_le_seq budget (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_count_le_aux budget first weighs.left o ho)
        (fun s o ho => Exp.eval_count_le_aux budget second weighs.right o ho) h
  | ite cond thenBranch elseBranch =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · have h1 := Exp.eval_count_le_aux budget thenBranch weighs.left _ h
      simp [Exp.eventBound] at h1 ⊢
      omega
    · have h1 := Exp.eval_count_le_aux budget elseBranch weighs.right _ h
      simp [Exp.eventBound] at h1 ⊢
      omega
  | matchEnum scrut arms =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o, harm, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := ExpList.evalArm_count_le budget arms weighs _ harm
    simp [Exp.eventBound] at h1 ⊢
    omega
  | switch scrut cases arms dflt =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · have h1 := ExpList.evalArm_count_le budget arms weighs.left _ h
      simp [Exp.eventBound] at h1 ⊢
      omega
    · have h1 := Exp.eval_count_le_aux budget dflt weighs.right _ h
      simp [Exp.eventBound] at h1 ⊢
      omega
  | loop ty lo hi limit body =>
    exact
      Exp.eval_count_le_loop budget (lp := ⟨ty, lo, hi, limit, body⟩)
        (fun s o ran => Exp.eval_count_le_aux budget body weighs o ran) h
  | _ =>
    rw [(Exp.eval_leaf (by trivial) h).2.1]
    exact Nat.le_add_right _ _
/-- A run of arm `k` raises the count of the world by at most the largest bound of the arms. -/
private theorem ExpList.evalArm_count_le (budget : EventBudgetCtx) (arms : ExpList) {k : Nat}
    {st : State}
    (weighs : Weighs budget.counted budget.weight budget.ctx.env arms.callees arms.externs) :
    ∀ out ∈ arms.evalArm budget.ctx k st,
      World.count budget.counted out.state.world ≤
        World.count budget.counted st.world + arms.eventBound budget.weight := by
  intro out (h : arms.evalArm budget.ctx k st = some out)
  cases arms with
  | nil => cases h
  | cons arm rest =>
    simp only [ExpList.evalArm] at h
    split at h
    · have h1 := Exp.eval_count_le_aux budget arm weighs.left _ h
      simp [ExpList.eventBound] at *
      omega
    · have h1 := ExpList.evalArm_count_le budget rest weighs.right _ h
      simp [ExpList.eventBound] at *
      omega
end

/-- A run raises the count of the world by at most the term's event bound. A term that evaluates
in a context whose callees keep their weights as budgets and whose counted externs weigh at least
one ends in a world with at most `e.eventBound weight` more counted events than it started with.
The proof follows `Exp.eval` arm by arm, bounding each call, branch, and loop iteration. -/
public theorem Exp.eval_count_le (counted : ExternName → Bool) (weight : Callee → Nat) {ctx : Ctx}
    (e : Exp) {st : State} (weighs : Weighs counted weight ctx.env e.callees e.externs) :
    ∀ out ∈ e.eval ctx st,
      World.count counted out.state.world ≤ World.count counted st.world + e.eventBound weight :=
  Exp.eval_count_le_aux ⟨counted, weight, ctx⟩ e weighs

/-- A function keeps the budget of its event bound. A call of a function whose callees keep their
weights as budgets, and whose counted externs weigh at least one, appends events to the world, at
most `f.body.eventBound weight` of which `counted` admits. The count follows from
`Exp.eval_count_le`, and that the call only appends follows from `Fn.meaning_world`. -/
-- readability-allow: binders (public API called from Millipede/Compile/Events.lean)
public theorem Fn.meaning_budget {counted : ExternName → Bool} {weight : Callee → Nat} {ctx : Ctx}
    {f : Fn} (weighs : Weighs counted weight ctx.env f.body.callees f.body.externs)
    {args : List Val} {world : World} {r : CallResult}
    (called : f.meaning ctx args world = some r) :
    ∃ events : World,
      r.world = world ++ events ∧ World.count counted events ≤ f.body.eventBound weight := by
  -- the call only appends, because every callee does
  obtain ⟨events, appended⟩ :=
    Fn.meaning_world
      (fun sym member args world r found => by
        obtain ⟨events, eq, _⟩ := weighs.fns sym member args world r found
        rw [eq]
        exact List.prefix_append _ _)
      called
  refine ⟨events, appended.symm, ?_⟩
  -- the run of the body raises the count by at most its event bound
  unfold Fn.meaning at called
  split at called <;> try contradiction
  simp only at called
  split at called <;> try contradiction
  rename_i ran
  split at called <;> cases called
  have le := Exp.eval_count_le counted weight f.body weighs _ ran
  simp only at le appended
  rw [← appended] at le
  simpa using le

end Millipede.Core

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
    obtain ⟨event, eventName, eq⟩ :=
      Ctx.callExtern_event ⟨budget.ctx, name, step.sig, step.passed, step.world⟩ h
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

/-- Any indexed arm's event bound is at most the arm list's event bound. -/
private theorem ExpList.eventBound_le_of_armAt (weight : Callee → Nat) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm → arm.eventBound weight ≤ arms.eventBound weight
  | .nil, _, _, hat => by cases hat
  | .cons arm rest, 0, _, hat => by
    cases hat
    exact Nat.le_max_left _ _
  | .cons arm rest, k + 1, _, hat =>
    Nat.le_trans (ExpList.eventBound_le_of_armAt weight (arms := rest) hat) (Nat.le_max_right _ _)

/-- `Weighs` over an `ExpList` restricts to any indexed arm. -/
private theorem Weighs.atArm {counted : ExternName → Bool} {weight : Callee → Nat} {env : Env} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      Weighs counted weight env arms.callees arms.externs →
        arms.armAt k = some arm → Weighs counted weight env arm.callees arm.externs :=
  fun w hat =>
  ⟨fun s hs => w.fns s (ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) hat hs),
    fun callee name named hn =>
    w.externs callee name named
      (ExpList.mem_of_armAt (fs := ExpList.externs) (fun _ _ => rfl) hat hn)⟩

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
/-- A run of a term raises the counted events by at most its event bound. -/
private theorem Exp.eval_count_le_aux (budget : EventBudgetCtx) (e : Exp) {st : State}
    (weighs : Weighs budget.counted budget.weight budget.ctx.env e.callees e.externs) :
    ∀ out ∈ e.eval budget.ctx st,
      World.count budget.counted out.state.world ≤
        World.count budget.counted st.world + e.eventBound budget.weight := by
  intro out (ran : e.eval budget.ctx st = some out)
  refine
    Exp.eval_hoare (ctx := budget.ctx) (P := fun e st out =>
      Weighs budget.counted budget.weight budget.ctx.env e.callees e.externs →
        World.count budget.counted out.state.world ≤
          World.count budget.counted st.world + e.eventBound budget.weight)
      { leaf := fun hLeaf h _ => by
          rw [(Exp.eval_leaf hLeaf h).2.1]
          exact Nat.le_add_right _ _
        call := by
          intro callee sig args st vals passed r st' hv hp hc hw w
          simpa [Exp.eventBound] using
            Ctx.call_count_le budget (step := ⟨callee, sig, args, passed, st.world⟩) w hc
        letIn := fun ihB ihBody hB hBody w =>
          Nat.le_trans (ihBody hBody w.right :)
            (Nat.le_trans (Nat.add_le_add_right (ihB hB w.left :) _)
              (Nat.le_of_eq (Nat.add_assoc ..)))
        letInEarly := fun ihB hB _ w =>
          Nat.le_trans (ihB hB w.left) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        assign := fun ihR hR _ hSet w => by
          simpa [Exp.eventBound, Outcome.value, State.set_world hSet] using ihR hR w
        assignEarly := fun ihR hR _ w => (ihR hR w :)
        seq := fun ih1 ih2 h1 h2 w =>
          Nat.le_trans (ih2 h2 w.right)
            (Nat.le_trans (Nat.add_le_add_right (ih1 h1 w.left) _)
              (Nat.le_of_eq (Nat.add_assoc ..)))
        seqEarly := fun ih1 h1 _ w =>
          Nat.le_trans (ih1 h1 w.left) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        iteTrue := fun ih _ hA w =>
          Nat.le_trans (ih hA w.left) (Nat.add_le_add_left (Nat.le_max_left _ _) _)
        iteFalse := fun ih _ hB w =>
          Nat.le_trans (ih hB w.right) (Nat.add_le_add_left (Nat.le_max_right _ _) _)
        matchEnum := fun ih _ _ hat hArm w =>
          Nat.le_trans (ih hArm (w.atArm hat) :)
            (Nat.add_le_add_left (ExpList.eventBound_le_of_armAt budget.weight hat) _)
        switchCase := fun ih _ _ hat hArm w =>
          Nat.le_trans (ih hArm (w.left.atArm hat))
            (Nat.add_le_add_left
              (Nat.le_trans (ExpList.eventBound_le_of_armAt budget.weight hat)
                (Nat.le_max_left _ _))
              _)
        switchDefault := fun ih _ _ hD w =>
          Nat.le_trans (ih hD w.right) (Nat.add_le_add_left (Nat.le_max_right _ _) _)
        loop := by
          intro ty lo hi limit body st loVal hiVal out ih hLo hHi hFits hIter w
          have h1 :=
            Exp.iterate_le (fun s => World.count budget.counted s.world) (perIteration :=
              body.eventBound budget.weight)
              (fun i s o ho => by
                obtain ⟨o', hbody, rfl⟩ := Option.map_eq_some_iff.mp ho
                simpa [Outcome.pop, State.pop, State.push] using ih hbody w)
              (hiVal - loVal) loVal st.tick out hIter
          have h2 := Nat.mul_le_mul_right (body.eventBound budget.weight) hFits
          simp only [Exp.eventBound, State.tick] at h1 h2 ⊢
          omega }
      e st out ran weighs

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
most `site.fn.body.eventBound weight` of which `counted` admits. The count follows from
`Exp.eval_count_le`, and that the call only appends follows from `Fn.meaning_world`. -/
public theorem Fn.meaning_budget {counted : ExternName → Bool} {weight : Callee → Nat}
    (site : FnCallSite) {result : CallResult}
    (weighs : Weighs counted weight site.ctx.env site.fn.body.callees site.fn.body.externs)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    ∃ events : World,
      result.world = site.world ++ events ∧
        World.count counted events ≤ site.fn.body.eventBound weight := by
  -- the call only appends, because every callee does
  obtain ⟨events, appended⟩ :=
    Fn.meaning_world site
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
  have le := Exp.eval_count_le counted weight site.fn.body weighs _ ran
  simp only at le appended
  rw [← appended] at le
  simpa using le

end Millipede.Core

module

public import Millipede.Core.Sem

/-!
# Cost and stack bounds

The bounds on the time and stack of a function, computed from its Core term. A bound on time is
a linear function in named quantities, a `LinExpr`, whose quantities are the declared costs of
the functions the term calls, Millipede or C, so a caller's bound is written in terms of its callees' bounds
and a number appears only when every callee's cost is given.

A cost model gives the instructions that one evaluation of a node of a term may take on a target,
not counting the nodes inside it. `Exp.localBound` sums these over the worst path through a term,
taking the larger branch of each choice and multiplying a loop's body by its static bound.
`Exp.callCount` counts the calls of each callee on the worst path in the same way, and
`Exp.costBound` joins the two into a `LinExpr`.

The semantics counts one step for each node it evaluates. `Exp.eval_steps_le` proves that the
steps of a run of a term stay within `Exp.stepBound`, the bound of the cost model that charges
one instruction per node.

A bound on stack is the size of the function's frame and the largest declared stack of the
functions it calls. The size of the frame is the one the compiled function has, because which
values live in the frame is decided by the backend, so `Fn.stackBound` takes it as a number.
-/

namespace Millipede.Core

/-- A linear function in named quantities with natural coefficients: a constant plus a sum of
terms, each a coefficient times a quantity. This is data. -/
public structure LinExpr where
  /-- the constant -/
  const : Nat
  /-- the terms, each a quantity's name and its coefficient -/
  terms : List (String × Nat)
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The value of a linear function when each quantity has the value `quantity` gives it. -/
@[expose]
public def LinExpr.eval (e : LinExpr) (quantity : String → Nat) : Nat :=
  e.const + (e.terms.map fun term => term.2 * quantity term.1).sum

/-- A cost model of a target, which is data: the instructions one evaluation of a node may take,
not counting the nodes inside it and not counting the body of a called function. -/
public structure CostModel where
  /-- the instructions of one evaluation of a node, given the width of a word and the node -/
  node : Width → Exp → Nat
  /-- the instructions of a function's entry and exit, around its body -/
  entry : Nat

/-- The cost model that charges one instruction for every node, whose bound counts the steps of
the semantics. -/
@[expose]
public def CostModel.unit : CostModel :=
  ⟨fun _ _ => 1, 0⟩

mutual
/-- The instructions on the worst path through a term, not counting the bodies of called
functions. -/
@[expose]
public def Exp.localBound (model : CostModel) (width : Width) : Exp → Nat
  | .letIn ty bound body =>
    model.node width (.letIn ty bound body) + bound.localBound model width +
      body.localBound model width
  | .assign p rhs => model.node width (.assign p rhs) + rhs.localBound model width
  | .seq first second =>
    model.node width (.seq first second) + first.localBound model width +
      second.localBound model width
  | .ite cond thenBranch elseBranch =>
    model.node width (.ite cond thenBranch elseBranch) +
      max (thenBranch.localBound model width) (elseBranch.localBound model width)
  | .matchEnum scrut arms => model.node width (.matchEnum scrut arms) + arms.localBound model width
  | .switch scrut cases arms dflt =>
    model.node width (.switch scrut cases arms dflt) +
      max (arms.localBound model width) (dflt.localBound model width)
  | .loop ty lo hi limit body =>
    model.node width (.loop ty lo hi limit body) + limit * body.localBound model width
  | e => model.node width e
/-- The largest bound of a list of arms. -/
@[expose]
public def ExpList.localBound (model : CostModel) (width : Width) : ExpList → Nat
  | .nil => 0
  | .cons arm rest => max (arm.localBound model width) (rest.localBound model width)
end

mutual
/-- The number of calls of `callee` on the worst path through a term. -/
@[expose]
public def Exp.callCount (callee : Callee) : Exp → Nat
  | .call called _ _ => if called = callee then 1 else 0
  | .letIn _ bound body => bound.callCount callee + body.callCount callee
  | .assign _ rhs => rhs.callCount callee
  | .seq first second => first.callCount callee + second.callCount callee
  | .ite _ thenBranch elseBranch => max (thenBranch.callCount callee) (elseBranch.callCount callee)
  | .matchEnum _ arms => arms.callCount callee
  | .switch _ _ arms dflt => max (arms.callCount callee) (dflt.callCount callee)
  | .loop _ _ _ limit body => limit * body.callCount callee
  | _ => 0
/-- The largest number of calls of `callee` in an arm of a list. -/
@[expose]
public def ExpList.callCount (callee : Callee) : ExpList → Nat
  | .nil => 0
  | .cons arm rest => max (arm.callCount callee) (rest.callCount callee)
end

mutual
/-- The symbols of the functions a term calls, each once for every call. -/
@[expose]
public def Exp.callees : Exp → List String
  | .call (.fn sym) _ _ => [sym]
  | .letIn _ bound body => bound.callees ++ body.callees
  | .assign _ rhs => rhs.callees
  | .seq first second => first.callees ++ second.callees
  | .ite _ thenBranch elseBranch => thenBranch.callees ++ elseBranch.callees
  | .matchEnum _ arms => arms.callees
  | .switch _ _ arms dflt => arms.callees ++ dflt.callees
  | .loop _ _ _ _ body => body.callees
  | _ => []
/-- The symbols of the functions a list of arms calls. -/
@[expose]
public def ExpList.callees : ExpList → List String
  | .nil => []
  | .cons arm rest => arm.callees ++ rest.callees
end

mutual
/-- The symbols of the C functions a term calls, each once for every call. -/
@[expose]
public def Exp.cCallees : Exp → List String
  | .call (.externC sym) _ _ => [sym]
  | .letIn _ bound body => bound.cCallees ++ body.cCallees
  | .assign _ rhs => rhs.cCallees
  | .seq first second => first.cCallees ++ second.cCallees
  | .ite _ thenBranch elseBranch => thenBranch.cCallees ++ elseBranch.cCallees
  | .matchEnum _ arms => arms.cCallees
  | .switch _ _ arms dflt => arms.cCallees ++ dflt.cCallees
  | .loop _ _ _ _ body => body.cCallees
  | _ => []
/-- The symbols of the C functions a list of arms calls. -/
@[expose]
public def ExpList.cCallees : ExpList → List String
  | .nil => []
  | .cons arm rest => arm.cCallees ++ rest.cCallees
end

/-- The bound on the instructions of a run of a term, as a linear function in the declared
costs of the functions it calls, each named by its symbol: the Millipede functions and the C
functions, whose declared costs are trusted. -/
@[expose]
public def Exp.costBound (model : CostModel) (width : Width) (e : Exp) : LinExpr :=
  { const := e.localBound model width,
    terms :=
      e.callees.eraseDups.map (fun sym => (sym, e.callCount (.fn sym))) ++
        e.cCallees.eraseDups.map fun sym => (sym, e.callCount (.externC sym)) }

/-- The bound on the instructions of a call of a function, its entry and exit included. -/
@[expose]
public def Fn.costBound (model : CostModel) (width : Width) (f : Fn) : LinExpr :=
  let body := f.body.costBound model width
  { body with const := model.entry + body.const }

/-- The bound on the steps of a run of a term: one for every node on the worst path. -/
public abbrev Exp.stepBound (width : Width) (e : Exp) : Nat :=
  e.localBound .unit width

/-- A bound on stack: the bytes of a function's own frame and the functions it calls, whose
largest declared stack is added. This is data. -/
public structure StackBound where
  /-- the bytes of the function's own frame, its return address included -/
  frame : Nat
  /-- the symbols of the functions it calls -/
  callees : List String
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The value of a stack bound when each callee's declared stack is given by `stack`. -/
@[expose]
public def StackBound.eval (bound : StackBound) (stack : String → Nat) : Nat :=
  bound.frame + (bound.callees.map stack).foldl max 0

/-- The stack bound of a function whose compiled frame takes `frameBytes` bytes. The size of the
frame is the compiler's, because only the backend decides which values live in it. -/
@[expose]
public def Fn.stackBound (frameBytes : Nat) (f : Fn) : StackBound :=
  ⟨frameBytes, f.body.callees.eraseDups⟩

/-! ## The steps of a run stay within the bound -/

/-- Each run of `iterate` raises a measure of the state by at most `count` times what one
iteration raises it by, as the steps of a run and the events of a class are raised. -/
public theorem Exp.iterate_le (measure : State → Nat) {body : Nat → State → Option Outcome}
    {perIteration : Nat}
    (bodyLe : ∀ i st out, body i st = some out → measure out.state ≤ measure st + perIteration) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out →
        measure out.state ≤ measure st + count * perIteration := by
  intro count
  induction count with
  | zero =>
    intro counter st out h
    cases h
    simp
  | succ count ih =>
    intro counter st out h
    simp only [Exp.iterate] at h
    split at h <;> try cases h
    all_goals
      rename_i heq
      have := bodyLe _ _ _ heq
      rw [Nat.add_mul, Nat.one_mul]
    all_goals
      first
      | ( have := ih _ _ _ h
          simp at *
          omega)
      | ( simp at *
          omega)

/-- The step bound is the bound of the unit cost model. -/
private theorem Exp.stepBound_unfold (width : Width) (e : Exp) :
    e.stepBound width = e.localBound .unit width :=
  rfl

/-- Writing a place keeps the counted steps unchanged. -/
private theorem State.set_steps {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.steps = st.steps := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  rfl

/-- Writing back a call's final values leaves the step count unchanged. -/
private theorem State.writeBack_steps :
    ∀ {st st' : State} {tys : List Ty} {vals finals : List Val},
      st.writeBack tys vals finals = some st' → st'.steps = st.steps
  | _, _, [], [], [], h => by
    cases h
    rfl
  | _, _, [], [], _ :: _, h | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by
    simp [State.writeBack] at h
  | _, _, _ :: _, _ :: _, _, h => by
    simp only [State.writeBack] at h
    (repeat' split at h) <;> try contradiction
    all_goals
      refine (State.writeBack_steps h).trans ?_
      try rfl
    rename_i written
    unfold State.writeArg at written
    (repeat' split at written) <;>
      first
      | contradiction
      | exact State.set_steps written

/-- The fields of an `Exp.call` node grouped for step-bound helper lemmas. This is data. -/
private structure CostCallNode where
  /-- the callee invoked by the call -/
  callee : Callee
  /-- the callee signature -/
  sig : Sig
  /-- the call arguments -/
  args : List Atom

/-- A call expression advances the step count by one. -/
private theorem Exp.eval_call_steps_le {ctx : Ctx} {call : CostCallNode} {st : State}
    {out : Outcome} (h : (Exp.call call.callee call.sig call.args).eval ctx st = some out) :
    out.state.steps ≤ st.steps + 1 := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  have := State.writeBack_steps written
  simp only [Outcome.value]
  omega

/-- The fields of an `Exp.loop` node grouped for step-bound helper lemmas. This is data. -/
private structure CostLoopNode where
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

/-- A loop expression stays within its step bound when every body run stays within the body's
step bound. -/
private theorem Exp.eval_loop_steps_le {ctx : Ctx} {lp : CostLoopNode} {st : State} {out : Outcome}
    (ih :
      ∀ s o, lp.body.eval ctx s = some o → o.state.steps ≤ s.steps + lp.body.stepBound ctx.width)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval ctx st = some out) :
    out.state.steps ≤
      st.steps + (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).stepBound ctx.width := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  rename_i loVal hiVal _ _ hle
  have h1 :=
    Exp.iterate_le State.steps (perIteration := lp.body.stepBound ctx.width)
      (fun i s o ho => by
        obtain ⟨o', hbody, rfl⟩ := Option.map_eq_some_iff.mp ho
        simpa [Outcome.pop, State.pop, State.push] using ih _ _ hbody)
      (hiVal - loVal) loVal st.tick out h
  have h2 := Nat.mul_le_mul_right (lp.body.stepBound ctx.width) hle
  simp [Exp.stepBound_unfold, Exp.localBound, CostModel.unit, State.tick] at h1 h2 ⊢
  omega

/-- The fields of an `Exp.assign` node grouped for step-bound helper lemmas. This is data. -/
private structure CostAssignNode where
  /-- the target place being written -/
  place : Place
  /-- the right-hand side expression -/
  rhs : Exp

/-- An assignment stays within its step bound when its right-hand side does. -/
private theorem Exp.eval_assign_steps_le {ctx : Ctx} {node : CostAssignNode} {st : State}
    {out : Outcome}
    (ih :
      ∀ o,
        node.rhs.eval ctx st.tick = some o →
          o.state.steps ≤ st.tick.steps + node.rhs.stepBound ctx.width)
    (h : (Exp.assign node.place node.rhs).eval ctx st = some out) :
    out.state.steps ≤ st.steps + (Exp.assign node.place node.rhs).stepBound ctx.width := by
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have h1 := ih _ (by assumption)
    split at h <;> try contradiction
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp h
    have hsteps := State.set_steps hset
    simp [Exp.stepBound_unfold, Exp.localBound, CostModel.unit, State.tick, Outcome.value] at h1 ⊢
    omega
  · have h1 := ih _ (by assumption)
    cases h
    simp [Exp.stepBound_unfold, Exp.localBound, CostModel.unit, State.tick] at h1 ⊢
    omega

/-- The fields of an `Exp.letIn` node grouped for step-bound proofs. This is data. -/
private structure CostLetNode where
  /-- bound variable's type -/
  ty : Ty
  /-- bound expression -/
  bound : Exp
  /-- body expression -/
  body : Exp

/-- A before-state and resulting outcome paired for step-bound helpers. This is data. -/
private structure CostEvalPair where
  /-- state before evaluation -/
  st : State
  /-- outcome produced by evaluation -/
  out : Outcome

/-- A `letIn` expression advances steps by at most its local bound. -/
private theorem Exp.eval_letIn_steps_le {ctx : Ctx} {node : CostLetNode} {ev : CostEvalPair}
    (ihBound :
      ∀ o,
        node.bound.eval ctx ev.st.tick = some o →
          o.state.steps ≤ ev.st.tick.steps + node.bound.stepBound ctx.width)
    (ihBody :
      ∀ s o,
        node.body.eval ctx s = some o → o.state.steps ≤ s.steps + node.body.stepBound ctx.width)
    (h : (Exp.letIn node.ty node.bound node.body).eval ctx ev.st = some ev.out) :
    ev.out.state.steps ≤
      ev.st.steps + (Exp.letIn node.ty node.bound node.body).stepBound ctx.width := by
  obtain ⟨st, out⟩ := ev
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have h1 := ihBound _ (by assumption)
    obtain ⟨o, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
    have h2 := ihBody _ _ hbody
    simp [Exp.stepBound_unfold, Exp.localBound, CostModel.unit, Outcome.pop, State.pop, State.push,
      State.tick] at h1 h2 ⊢
    omega
  · have h1 := ihBound _ (by assumption)
    cases h
    simp [Exp.stepBound_unfold, Exp.localBound, CostModel.unit, State.tick] at h1 ⊢
    omega

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value CostModel.unit
    Exp.stepBound_unfold in
mutual
/-- Every outcome of a run of a term from `st` stays within the term's step bound. The proof
follows `Exp.eval` arm by arm: a node adds one step, a choice adds the steps of the branch taken,
which are within the larger bound, and a loop adds the steps of at most `limit` iterations. -/
public theorem Exp.eval_steps_le (ctx : Ctx) (e : Exp) (st : State) :
    ∀ out ∈ e.eval ctx st, out.state.steps ≤ st.steps + e.stepBound ctx.width := by
  intro out (h : e.eval ctx st = some out)
  cases e with
  | call callee sig args =>
    simpa [Exp.localBound] using Exp.eval_call_steps_le (call := ⟨callee, sig, args⟩) h
  | letIn ty bound body =>
    exact
      Exp.eval_letIn_steps_le (node := ⟨ty, bound, body⟩) (ev := ⟨st, out⟩)
        (fun o ho => Exp.eval_steps_le ctx bound st.tick o ho)
        (fun s o ho => Exp.eval_steps_le ctx body s o ho) h
  | assign p rhs =>
    exact
      Exp.eval_assign_steps_le (node := ⟨p, rhs⟩)
        (fun o ho => Exp.eval_steps_le ctx rhs st.tick o ho) h
  | seq first second =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · have h1 := Exp.eval_steps_le ctx first _ _ (by assumption)
      have h2 := Exp.eval_steps_le ctx second _ _ h
      simp [Exp.localBound] at h1 h2 ⊢
      omega
    · have h1 := Exp.eval_steps_le ctx first _ _ (by assumption)
      cases h
      simp [Exp.localBound] at h1 ⊢
      omega
  | ite cond thenBranch elseBranch =>
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · have h1 := Exp.eval_steps_le ctx thenBranch _ _ h
      simp [Exp.localBound] at h1 ⊢
      omega
    · have h1 := Exp.eval_steps_le ctx elseBranch _ _ h
      simp [Exp.localBound] at h1 ⊢
      omega
  | matchEnum scrut arms =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o, harm, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := ExpList.evalArm_steps_le ctx arms _ _ _ harm
    simp [Exp.localBound] at h1 ⊢
    omega
  | switch scrut cases arms dflt =>
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · have h1 := ExpList.evalArm_steps_le ctx arms _ _ _ h
      simp [Exp.localBound] at h1 ⊢
      omega
    · have h1 := Exp.eval_steps_le ctx dflt _ _ h
      simp [Exp.localBound] at h1 ⊢
      omega
  | loop ty lo hi limit body =>
    exact
      Exp.eval_loop_steps_le (lp := ⟨ty, lo, hi, limit, body⟩)
        (fun s o ho => Exp.eval_steps_le ctx body s o ho) h
  | _ => simpa [Exp.localBound] using (Exp.eval_leaf (by trivial) h).2.2
/-- Every outcome of a run of arm `k` from `st` stays within the largest bound of the arms. -/
private theorem ExpList.evalArm_steps_le (ctx : Ctx) (arms : ExpList) (k : Nat) (st : State) :
    ∀ out ∈ arms.evalArm ctx k st,
      out.state.steps ≤ st.steps + arms.localBound .unit ctx.width := by
  intro out (h : arms.evalArm ctx k st = some out)
  cases arms with
  | nil => cases h
  | cons arm rest =>
    simp only [ExpList.evalArm] at h
    split at h
    · have h1 := Exp.eval_steps_le ctx arm _ _ h
      simp [ExpList.localBound] at *
      omega
    · have h1 := ExpList.evalArm_steps_le ctx rest _ _ _ h
      simp [ExpList.localBound] at *
      omega
end

end Millipede.Core

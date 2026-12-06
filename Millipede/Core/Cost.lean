module

public import Millipede.Core.Sem
public import Millipede.Core.Layout

/-!
# Cost and stack bounds

The bounds on the time and stack of a function, computed from its Core term. A bound on time is
a linear function in named quantities, a `LinExpr`, whose quantities are the declared costs of
the functions the term calls, so a caller's bound is written in terms of its callees' bounds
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

@[expose] public section

namespace Millipede.Core

/-- A linear function in named quantities with natural coefficients: a constant plus a sum of
terms, each a coefficient times a quantity. This is data. -/
structure LinExpr where
  /-- the constant -/
  const : Nat
  /-- the terms, each a quantity's name and its coefficient -/
  terms : List (String × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The value of a linear function when each quantity has the value `quantity` gives it. -/
def LinExpr.eval (e : LinExpr) (quantity : String → Nat) : Nat :=
  e.const + (e.terms.map fun term => term.2 * quantity term.1).sum

/-- A cost model of a target, which is data: the instructions one evaluation of a node may take,
not counting the nodes inside it and not counting the body of a called function. -/
structure CostModel where
  /-- the instructions of one evaluation of a node, given the width of a word and the node -/
  node : Width → Exp → Nat
  /-- the instructions of a function's entry and exit, around its body -/
  entry : Nat

/-- The cost model that charges one instruction for every node, whose bound counts the steps of
the semantics. -/
def CostModel.unit : CostModel := ⟨fun _ _ => 1, 0⟩

mutual
/-- The instructions on the worst path through a term, not counting the bodies of called
functions. -/
def Exp.localBound (model : CostModel) (width : Width) : Exp → Nat
  | .letIn ty bound body => model.node width (.letIn ty bound body) +
      bound.localBound model width + body.localBound model width
  | .assign p rhs => model.node width (.assign p rhs) + rhs.localBound model width
  | .seq first second => model.node width (.seq first second) +
      first.localBound model width + second.localBound model width
  | .ite cond thenBranch elseBranch => model.node width (.ite cond thenBranch elseBranch) +
      max (thenBranch.localBound model width) (elseBranch.localBound model width)
  | .matchEnum scrut arms => model.node width (.matchEnum scrut arms) +
      arms.localBound model width
  | .switch scrut cases arms dflt => model.node width (.switch scrut cases arms dflt) +
      max (arms.localBound model width) (dflt.localBound model width)
  | .loop ty lo hi limit body => model.node width (.loop ty lo hi limit body) +
      limit * body.localBound model width
  | e => model.node width e
/-- The largest bound of a list of arms. -/
def ExpList.localBound (model : CostModel) (width : Width) : ExpList → Nat
  | .nil => 0
  | .cons arm rest => max (arm.localBound model width) (rest.localBound model width)
end

mutual
/-- The number of calls of the function `sym` on the worst path through a term. -/
def Exp.callCount (sym : String) : Exp → Nat
  | .call callee _ _ => if callee = .fn sym then 1 else 0
  | .letIn _ bound body => bound.callCount sym + body.callCount sym
  | .assign _ rhs => rhs.callCount sym
  | .seq first second => first.callCount sym + second.callCount sym
  | .ite _ thenBranch elseBranch => max (thenBranch.callCount sym) (elseBranch.callCount sym)
  | .matchEnum _ arms => arms.callCount sym
  | .switch _ _ arms dflt => max (arms.callCount sym) (dflt.callCount sym)
  | .loop _ _ _ limit body => limit * body.callCount sym
  | _ => 0
/-- The largest number of calls of `sym` in an arm of a list. -/
def ExpList.callCount (sym : String) : ExpList → Nat
  | .nil => 0
  | .cons arm rest => max (arm.callCount sym) (rest.callCount sym)
end

mutual
/-- The symbols of the functions a term calls, each once for every call. -/
def Exp.callees : Exp → List String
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
def ExpList.callees : ExpList → List String
  | .nil => []
  | .cons arm rest => arm.callees ++ rest.callees
end

/-- The bound on the instructions of a run of a term, as a linear function in the declared
costs of the functions it calls, each named by its symbol. -/
def Exp.costBound (model : CostModel) (width : Width) (e : Exp) : LinExpr :=
  { const := e.localBound model width,
    terms := e.callees.eraseDups.map fun sym => (sym, e.callCount sym) }

/-- The bound on the instructions of a call of a function, its entry and exit included. -/
def Fn.costBound (model : CostModel) (width : Width) (f : Fn) : LinExpr :=
  let body := f.body.costBound model width
  { body with const := model.entry + body.const }

/-- The bound on the steps of a run of a term: one for every node on the worst path. -/
abbrev Exp.stepBound (width : Width) (e : Exp) : Nat := e.localBound .unit width

/-- A bound on stack: the bytes of a function's own frame and the functions it calls, whose
largest declared stack is added. This is data. -/
structure StackBound where
  /-- the bytes of the function's own frame, its return address included -/
  frame : Nat
  /-- the symbols of the functions it calls -/
  callees : List String
  deriving DecidableEq, Repr, Inhabited

/-- The value of a stack bound when each callee's declared stack is given by `stack`. -/
def StackBound.eval (bound : StackBound) (stack : String → Nat) : Nat :=
  bound.frame + (bound.callees.map stack).foldl max 0

/-- The stack bound of a function whose compiled frame takes `frameBytes` bytes. The size of the
frame is the compiler's, because only the backend decides which values live in it. -/
def Fn.stackBound (frameBytes : Nat) (f : Fn) : StackBound :=
  ⟨frameBytes, f.body.callees.eraseDups⟩

/-! ## The steps of a run stay within the bound -/

/-- Every state that writing a path gives keeps the step count. -/
theorem State.set_steps {st : State} {path : Path} {v : Val} :
    ∀ st' ∈ st.set path v, st'.steps = st.steps := by
  intro st' (h : st.set path v = some st')
  unfold State.set at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- Each run of `iterate` takes at most `count` times the steps of one iteration. -/
theorem Exp.iterate_steps_le {body : Nat → State → Option Outcome} {perIteration : Nat}
    (bodyLe : ∀ i st out, body i st = some out → out.state.steps ≤ st.steps + perIteration) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out →
        out.state.steps ≤ st.steps + count * perIteration := by
  intro count
  induction count with
  | zero => intro counter st out h; simp [Exp.iterate] at h; cases h; simp
  | succ count ih =>
    intro counter st out h
    simp only [Exp.iterate] at h
    split at h <;> (try cases h)
    all_goals rename_i heq
    all_goals first
      | (have := bodyLe _ _ _ heq; simp at this; have := ih _ _ _ h; simp at this ⊢;
          rw [Nat.add_mul, Nat.one_mul]; omega)
      | (have := bodyLe _ _ _ heq; simp at this ⊢; rw [Nat.add_mul, Nat.one_mul]; omega)

/-- The step bound is the bound of the unit cost model. -/
theorem Exp.stepBound_unfold (width : Width) (e : Exp) :
    e.stepBound width = e.localBound .unit width := rfl

mutual
/-- Every outcome of a run of a term from `st` stays within the term's step bound. The proof
follows `Exp.eval` arm by arm: a node adds one step, a choice adds the steps of the branch taken,
which are within the larger bound, and a loop adds the steps of at most `limit` iterations. -/
theorem Exp.eval_steps_le (ctx : Ctx) (e : Exp) (st : State) :
    ∀ out ∈ e.eval ctx st, out.state.steps ≤ st.steps + e.stepBound ctx.width := by
  intro out (h : e.eval ctx st = some out)
  cases e with
  | letIn ty bound body =>
    simp only [Exp.eval] at h
    split at h
    · obtain ⟨o, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := Exp.eval_steps_le ctx bound _ _ (by assumption)
      have h2 := Exp.eval_steps_le ctx body _ _ hbody
      simp [Outcome.pop, State.pop, State.push, State.tick,
        Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 h2 ⊢
      omega
    · cases h
      have h1 := Exp.eval_steps_le ctx bound _ _ (by assumption)
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
      omega
    · cases h
  | assign p rhs =>
    simp only [Exp.eval] at h
    split at h
    · split at h
      · obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp h
        have h1 := Exp.eval_steps_le ctx rhs _ _ (by assumption)
        simp [State.set_steps _ hset, Outcome.value, State.tick,
          Exp.localBound, CostModel.unit, Exp.stepBound_unfold]
          at h1 ⊢
        omega
      · cases h
    · cases h
      have h1 := Exp.eval_steps_le ctx rhs _ _ (by assumption)
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
      omega
    · cases h
  | seq first second =>
    simp only [Exp.eval] at h
    split at h
    · have h1 := Exp.eval_steps_le ctx first _ _ (by assumption)
      have h2 := Exp.eval_steps_le ctx second _ _ h
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 h2 ⊢
      omega
    · cases h
      have h1 := Exp.eval_steps_le ctx first _ _ (by assumption)
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
      omega
    · cases h
  | ite cond thenBranch elseBranch =>
    simp only [Exp.eval] at h
    split at h
    · have h1 := Exp.eval_steps_le ctx thenBranch _ _ h
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
      omega
    · have h1 := Exp.eval_steps_le ctx elseBranch _ _ h
      simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
      omega
    · cases h
  | matchEnum scrut arms =>
    simp only [Exp.eval] at h
    split at h
    · split at h
      · obtain ⟨o, harm, rfl⟩ := Option.map_eq_some_iff.mp h
        have h1 := ExpList.evalArm_steps_le ctx arms _ _ _ harm
        simp [Outcome.pop, State.pop, State.push, State.tick,
          Exp.localBound, CostModel.unit, Exp.stepBound_unfold]
          at h1 ⊢
        omega
      · cases h
    · cases h
  | switch scrut cases arms dflt =>
    simp only [Exp.eval] at h
    split at h
    · split at h
      · have h1 := ExpList.evalArm_steps_le ctx arms _ _ _ h
        simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
        omega
      · have h1 := Exp.eval_steps_le ctx dflt _ _ h
        simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 ⊢
        omega
    · cases h
  | loop ty lo hi limit body =>
    simp only [Exp.eval] at h
    split at h
    · split at h
      · rename_i l hb _ _ hle
        have bodyLe : ∀ (i : Nat) (s : State) (o : Outcome),
            (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some o →
              o.state.steps ≤ s.steps + body.stepBound ctx.width := by
          intro i s o ho
          obtain ⟨o', hbody, rfl⟩ := Option.map_eq_some_iff.mp ho
          have := Exp.eval_steps_le ctx body _ _ hbody
          simpa [Outcome.pop, State.pop, State.push] using this
        have h1 := Exp.iterate_steps_le bodyLe _ _ _ _ h
        have h2 := Nat.mul_le_mul_right (body.stepBound ctx.width) hle
        simp [State.tick, Exp.localBound, CostModel.unit, Exp.stepBound_unfold] at h1 h2 ⊢
        omega
      · cases h
    · cases h
  | _ =>
    simp only [Exp.eval] at h
    all_goals (repeat' split at h) <;>
      simp_all [Option.map_eq_some_iff, Outcome.value, State.tick,
        Exp.localBound, CostModel.unit, Exp.stepBound_unfold]
    all_goals (try (obtain ⟨_, _, rfl⟩ := h; simp))
    all_goals (try (obtain ⟨_, rfl⟩ := h; simp))
/-- Every outcome of a run of arm `k` from `st` stays within the largest bound of the arms. -/
theorem ExpList.evalArm_steps_le (ctx : Ctx) (arms : ExpList) (k : Nat) (st : State) :
    ∀ out ∈ arms.evalArm ctx k st,
      out.state.steps ≤ st.steps + arms.localBound .unit ctx.width := by
  intro out (h : arms.evalArm ctx k st = some out)
  cases arms with
  | nil => cases h
  | cons arm rest =>
    simp only [ExpList.evalArm] at h
    split at h
    · have h1 := Exp.eval_steps_le ctx arm _ _ h
      simp [ExpList.localBound, Exp.stepBound_unfold] at h1 ⊢
      omega
    · have h1 := ExpList.evalArm_steps_le ctx rest _ _ _ h
      simp [ExpList.localBound] at h1 ⊢
      omega
end

end Millipede.Core

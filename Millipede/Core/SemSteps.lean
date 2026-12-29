module

public import Millipede.Core.Sem

/-!
# Evaluation and the counted steps

A state counts the term nodes evaluated so far, and nothing in Core's evaluation reads that
count. `Exp.eval_addSteps` says that a run from a state whose count is larger by `d` is the same
run with every count larger by `d`, and `Exp.eval_same` that runs from two states that differ
only in their counts end alike.

`Exp.eval_length` says that a term ends with as many cells as it started with, because every
binding ends with its scope.
-/

namespace Millipede.Core

/-- The state with `d` more steps counted. -/
@[expose]
public def State.addSteps (st : State) (d : Nat) : State :=
  { st with steps := st.steps + d }

/-- The outcome with `d` more steps counted. -/
@[expose]
public def Outcome.addSteps (out : Outcome) (d : Nat) : Outcome :=
  { out with state := out.state.addSteps d }

namespace State

variable {st : State} {d : Nat}

@[simp]
public theorem addSteps_cells : (st.addSteps d).cells = st.cells :=
  rfl

@[simp]
public theorem addSteps_world : (st.addSteps d).world = st.world :=
  rfl

@[simp]
public theorem addSteps_steps : (st.addSteps d).steps = st.steps + d :=
  rfl

public theorem addSteps_tick : (st.addSteps d).tick = st.tick.addSteps d := by
  simp only [tick, addSteps, mk.injEq, true_and]
  omega

public theorem addSteps_push (v : Val) : (st.addSteps d).push v = (st.push v).addSteps d :=
  rfl

public theorem addSteps_get (path : Path) : (st.addSteps d).get path = st.get path :=
  rfl

public theorem addSteps_set (path : Path) (v : Val) :
    (st.addSteps d).set path v = (st.set path v).map (·.addSteps d) := by
  simp only [set, addSteps_cells]
  rw [show (st.addSteps d).cellAt path.root = st.cellAt path.root from rfl]
  split <;> (try split) <;> rfl

public theorem addSteps_passArgs :
    ∀ (tys : List Ty) (vs : List Val), (st.addSteps d).passArgs tys vs = st.passArgs tys vs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | ty :: tys, v :: vs => by
    simp only [passArgs, addSteps_passArgs tys vs]
    rfl

public theorem addSteps_writeBack :
    ∀ (st : State) (tys : List Ty) (vs finals : List Val),
      (st.addSteps d).writeBack tys vs finals = (st.writeBack tys vs finals).map (·.addSteps d)
  | _, [], [], [] | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ => rfl
  | st, ty :: tys, v :: vs, finals => by
    simp only [writeBack]
    split <;> (try split) <;> try rfl
    · rename_i final _
      have arg : (st.addSteps d).writeArg v final = (st.writeArg v final).map (·.addSteps d) := by
        unfold writeArg
        simp only [addSteps_get]
        (repeat' split) <;>
          first
          | rfl
          | exact addSteps_set _ _
      rw [arg]
      cases st.writeArg v final <;>
        first
        | rfl
        | exact addSteps_writeBack _ tys vs _
    · exact addSteps_writeBack st tys vs finals

end State

public theorem Place.resolve_addSteps (width : Width) (st : State) (d : Nat) :
    ∀ p : Place, p.resolve width (st.addSteps d) = p.resolve width st
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by
    simp only [Place.resolve, Place.resolve_addSteps width st d base, State.addSteps_get,
      State.addSteps_cells]

/-- Iterating a loop body that commutes with counting more steps commutes with it too. -/
private theorem Exp.iterate_addSteps {body : Nat → State → Option Outcome} (d : Nat)
    (shift : ∀ i st, body i (st.addSteps d) = (body i st).map (·.addSteps d)) :
    ∀ (count counter : Nat) (st : State),
      Exp.iterate body count counter (st.addSteps d) =
        (Exp.iterate body count counter st).map (·.addSteps d)
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [Exp.iterate, shift]
    cases body counter st with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal <;> simp only [Option.map_some] <;>
        first
        | rfl
        | exact Exp.iterate_addSteps d shift count (counter + 1) st'

/-- The fields of an `Exp.call` node grouped for step-counting helper lemmas. This is data. -/
private structure StepCallNode where
  /-- the callee invoked by the call -/
  callee : Callee
  /-- the callee signature -/
  sig : Sig
  /-- the call arguments -/
  args : List Atom

/-- The fields of an `Exp.loop` node grouped for cell-length helper lemmas. This is data. -/
private structure StepLoopNode where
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

/-- Evaluating a call does not read the count of steps. -/
private theorem Exp.eval_addSteps_call (ctx : Ctx) (d : Nat) (call : StepCallNode) (st : State) :
    (Exp.call call.callee call.sig call.args).eval ctx (st.addSteps d) =
      ((Exp.call call.callee call.sig call.args).eval ctx st).map (·.addSteps d) := by
  simp only [Exp.eval, State.addSteps_cells, State.addSteps_passArgs, State.addSteps_world]
  (repeat' split) <;> try rfl
  rw [State.addSteps_writeBack]
  cases st.writeBack _ _ _ <;> simp [Outcome.addSteps, Outcome.value, State.addSteps]
  omega

/-- Evaluating an assignment commutes with adding `d` steps when its right-hand side does. -/
private theorem Exp.eval_addSteps_assign (ctx : Ctx) (d : Nat) {p : Place} {rhs : Exp} (st : State)
    (ih : rhs.eval ctx (st.addSteps d).tick = (rhs.eval ctx st.tick).map (·.addSteps d)) :
    (Exp.assign p rhs).eval ctx (st.addSteps d) =
      ((Exp.assign p rhs).eval ctx st).map (·.addSteps d) := by
  simp only [Exp.eval, ih]
  cases rhs.eval ctx st.tick with
  | none => rfl
  | some o =>
    obtain ⟨signal, st'⟩ := o
    cases signal <;> try rfl
    simp only [Option.map_some, Outcome.addSteps, Place.resolve_addSteps]
    split <;> try rfl
    rw [State.addSteps_set]
    cases st'.set _ _ <;> rfl

/-- The fields of an `Exp.letIn` node grouped for step-shift proofs. This is data. -/
private structure StepLetNode where
  /-- bound variable's type -/
  ty : Ty
  /-- bound expression -/
  bound : Exp
  /-- body expression -/
  body : Exp

/-- A `letIn` expression shifts step counts uniformly when its bound and body do. -/
private theorem Exp.eval_addSteps_letIn {ctx : Ctx} {d : Nat} {node : StepLetNode} (st : State)
    (hBound :
      node.bound.eval ctx (st.tick.addSteps d) = (node.bound.eval ctx st.tick).map (·.addSteps d))
    (hBody : ∀ s, node.body.eval ctx (s.addSteps d) = (node.body.eval ctx s).map (·.addSteps d)) :
    (Exp.letIn node.ty node.bound node.body).eval ctx (st.addSteps d) =
      ((Exp.letIn node.ty node.bound node.body).eval ctx st).map (·.addSteps d) := by
  simp only [Exp.eval, State.addSteps_tick, hBound]
  cases node.bound.eval ctx st.tick with
  | none => rfl
  | some o =>
    obtain ⟨signal, st'⟩ := o
    cases signal <;> try rfl
    simp only [Option.map_some, Outcome.addSteps, State.addSteps_push, hBody, Option.map_map]
    rfl

mutual
/-- Evaluation does not read the count of steps. A run from a state with `d` more steps counted
is the run from the state with `d` more steps counted in its outcome, because every node reads
only the cells and the world and adds to the count. -/
private theorem Exp.eval_addSteps (ctx : Ctx) (d : Nat) :
    ∀ (e : Exp) (st : State), e.eval ctx (st.addSteps d) = (e.eval ctx st).map (·.addSteps d)
  | .atom _, st | .borrow .., st | .mk .., st | .ctor .., st | .ret _, st | .brk, st | .cont, st |
    .bin .., st | .checked .., st | .un .., st | .read _, st | .borrow2 .., st | .slice .., st |
    .len _, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_cells,
      State.addSteps_tick]
    (repeat' split) <;>
      first
      | rfl
      | ( simp only [Option.map_map]
          rfl)
  | .call callee sig args, st => Exp.eval_addSteps_call ctx d ⟨callee, sig, args⟩ st
  | .letIn ty bound body, st =>
    Exp.eval_addSteps_letIn (node := ⟨ty, bound, body⟩) st (Exp.eval_addSteps ctx d bound st.tick)
      (fun s => Exp.eval_addSteps ctx d body s)
  | .assign p rhs, st =>
    Exp.eval_addSteps_assign ctx d st
      (by
        rw [State.addSteps_tick]
        exact Exp.eval_addSteps ctx d rhs st.tick)
  | .seq first second, st => by
    simp only [Exp.eval, State.addSteps_tick, Exp.eval_addSteps ctx d first]
    cases first.eval ctx st.tick with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal <;>
        first
        | rfl
        | exact Exp.eval_addSteps ctx d second st'
  | .ite cond a b, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split <;>
      first
      | rfl
      | exact Exp.eval_addSteps ctx d a _
      | exact Exp.eval_addSteps ctx d b _
  | .matchEnum scrut arms, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_tick]
    (repeat' split) <;> try rfl
    rw [State.addSteps_push, ExpList.evalArm_addSteps ctx d arms, Option.map_map, Option.map_map]
    rfl
  | .switch scrut cases arms dflt, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    (repeat' split) <;>
      first
      | rfl
      | exact ExpList.evalArm_addSteps ctx d arms _ _
      | exact Exp.eval_addSteps ctx d dflt _
  | .loop ty lo hi limit body, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    (repeat' split) <;> try rfl
    refine Exp.iterate_addSteps d (fun i s => ?_) _ _ _
    rw [State.addSteps_push, Exp.eval_addSteps ctx d body, Option.map_map, Option.map_map]
    rfl
/-- Evaluating an arm does not read the count of steps, as `Exp.eval_addSteps` says. -/
private theorem ExpList.evalArm_addSteps (ctx : Ctx) (d : Nat) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k (st.addSteps d) = (arms.evalArm ctx k st).map (·.addSteps d)
  | .nil, _, _ => rfl
  | .cons arm _, 0, st => Exp.eval_addSteps ctx d arm st
  | .cons _ rest, k + 1, st => ExpList.evalArm_addSteps ctx d rest k st
end

/-! ## States that differ only in their counts -/

/-- Two states hold the same cells and world, whatever steps each counts. This is a `Prop`. -/
@[expose]
public def State.Same (a b : State) : Prop :=
  a.cells = b.cells ∧ a.world = b.world

/-- Two outcomes have the same signal, cells and world, whatever steps each counts. This is a
`Prop`. -/
@[expose]
public def Outcome.Same (a b : Outcome) : Prop :=
  a.signal = b.signal ∧ a.state.Same b.state

public theorem State.Same.refl (st : State) : st.Same st :=
  ⟨rfl, rfl⟩

public theorem Outcome.Same.trans {a b c : Outcome} (ab : a.Same b) (bc : b.Same c) : a.Same c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

/-- A state is the state with the same cells and world and no steps, with its steps counted. -/
public theorem State.eq_addSteps (st : State) :
    st = ({ st with steps := 0 } : State).addSteps st.steps := by
  cases st
  simp [State.addSteps]

/-- Runs from states that differ only in their counts end alike. -/
public theorem Exp.eval_same {ctx : Ctx} {e : Exp} {a b : State} {out : Outcome} (same : a.Same b)
    (ran : e.eval ctx a = some out) : ∃ out', e.eval ctx b = some out' ∧ out.Same out' := by
  have reset : ({ a with steps := 0 } : State) = { b with steps := 0 } := by
    cases a
    cases b
    simp only [State.Same] at same
    simp [same.1, same.2]
  rw [State.eq_addSteps a, Exp.eval_addSteps, reset] at ran
  rw [State.eq_addSteps b, Exp.eval_addSteps]
  cases found : e.eval ctx { b with steps := 0 } <;> rw [found] at ran <;> cases ran
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## Evaluation keeps the number of cells -/

/-- Writing a place keeps the number of cells. -/
public theorem State.set_length {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.cells.length = st.cells.length := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  simp

/-- Writing back a call's final values keeps the number of cells. -/
private theorem State.writeBack_length :
    ∀ {st st' : State} {tys : List Ty} {vals finals : List Val},
      st.writeBack tys vals finals = some st' → st'.cells.length = st.cells.length
  | st, st', [], [], [], h => by
    cases h
    rfl
  | _, _, [], [], _ :: _, h | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by
    simp [State.writeBack] at h
  | st, st', ty :: tys, v :: vals, finals, h => by
    simp only [State.writeBack] at h
    (repeat' split at h) <;> try contradiction
    all_goals
      refine (State.writeBack_length h).trans ?_
      try rfl
    rename_i written
    unfold State.writeArg at written
    (repeat' split at written) <;>
      first
      | contradiction
      | exact State.set_length written

/-- Iterating a loop body that keeps the number of cells keeps it. -/
private theorem Exp.iterate_length {body : Nat → State → Option Outcome}
    (keeps : ∀ i st out, body i st = some out → out.state.cells.length = st.cells.length) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out → out.state.cells.length = st.cells.length
  | 0, _, st, out, h => by
    cases h
    rfl
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals
      rename_i hs
      have first := keeps _ _ _ hs
    all_goals
      first
      | ( cases h
          exact first)
      | exact (Exp.iterate_length keeps count (counter + 1) _ out h).trans first

/-- Popping an outcome whose state has one more cell than `st` restores `st.cells.length`. -/
private theorem Outcome.pop_cells_length {o : Outcome} {st : State} {v : Val}
    (h : o.state.cells.length = (st.push v).cells.length) :
    o.pop.state.cells.length = st.cells.length := by
  simp only [Outcome.pop, State.pop, List.length_tail, State.push, List.length_cons] at h ⊢
  omega

/-- Evaluating a call keeps the number of cells unchanged. -/
private theorem Exp.eval_length_call (ctx : Ctx) {call : StepCallNode} {st : State} {out : Outcome}
    (h : (Exp.call call.callee call.sig call.args).eval ctx st = some out) :
    out.state.cells.length = st.cells.length := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa [Outcome.value] using State.writeBack_length written

/-- Evaluating a loop keeps the number of cells unchanged when every body run does. -/
private theorem Exp.eval_length_loop (ctx : Ctx) {lp : StepLoopNode} {st : State} {out : Outcome}
    (ih : ∀ s o, lp.body.eval ctx s = some o → o.state.cells.length = s.cells.length)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval ctx st = some out) :
    out.state.cells.length = st.cells.length := by
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  refine Exp.iterate_length (fun i s o ran => ?_) _ _ st.tick _ h
  simp only [Option.map_eq_some_iff] at ran
  obtain ⟨o', ran, rfl⟩ := ran
  exact Outcome.pop_cells_length (ih _ _ ran)

mutual
/-- A term ends with as many cells as it started with, because a binding's cell is removed when
its scope ends and an assignment or a write-back only changes cells. -/
public theorem Exp.eval_length (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      e.eval ctx st = some out → out.state.cells.length = st.cells.length
  | .atom _, st, out, h | .bin .., st, out, h | .checked .., st, out, h | .un .., st, out, h |
    .read _, st, out, h | .borrow .., st, out, h | .borrow2 .., st, out, h | .slice .., st, out, h |
    .len _, st, out, h | .mk .., st, out, h | .ctor .., st, out, h | .brk, st, out, h | .cont, st,
    out, h | .ret _, st, out, h => by rw [(Exp.eval_leaf (by trivial) h).1]
  | .call callee sig args, _, _, h => Exp.eval_length_call ctx (call := ⟨callee, sig, args⟩) h
  | .letIn _ bound body, st, out, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i hb
      have first := Exp.eval_length ctx bound _ _ hb
      obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Outcome.pop_cells_length (Exp.eval_length ctx body _ _ ran)).trans first
    · rename_i hb
      cases h
      exact Exp.eval_length ctx bound st.tick _ hb
  | .assign p rhs, st, out, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i hb
      have first := Exp.eval_length ctx rhs _ _ hb
      split at h <;> try contradiction
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (State.set_length written).trans first
    · rename_i hb
      cases h
      exact Exp.eval_length ctx rhs st.tick _ hb
  | .seq first second, st, out, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i hb
      exact (Exp.eval_length ctx second _ _ h).trans (Exp.eval_length ctx first _ _ hb)
    · rename_i hb
      cases h
      exact Exp.eval_length ctx first st.tick _ hb
  | .ite cond a b, st, out, h => by
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact Exp.eval_length ctx a st.tick _ h
    · exact Exp.eval_length ctx b st.tick _ h
  | .matchEnum scrut arms, st, out, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Outcome.pop_cells_length (ExpList.evalArm_length ctx arms _ (st.tick.push _) _ ran)
  | .switch scrut cases arms dflt, st, out, h => by
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact ExpList.evalArm_length ctx arms _ st.tick _ h
    · exact Exp.eval_length ctx dflt st.tick _ h
  | .loop ty lo hi limit body, st, out, h =>
    Exp.eval_length_loop ctx (lp := ⟨ty, lo, hi, limit, body⟩)
      (fun s o ran => Exp.eval_length ctx body s o ran) h
/-- Evaluating an arm keeps the number of cells, as `Exp.eval_length` says of a term. -/
public theorem ExpList.evalArm_length (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      arms.evalArm ctx k st = some out → out.state.cells.length = st.cells.length
  | .nil, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm _, 0, st, out, h => Exp.eval_length ctx arm _ _ h
  | .cons _ rest, k + 1, st, out, h => ExpList.evalArm_length ctx rest k _ _ h
end

end Millipede.Core

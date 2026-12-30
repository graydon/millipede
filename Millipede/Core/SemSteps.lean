module

public import Millipede.Core.Sem
import Millipede.Core.SemProofs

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

@[simp]
public theorem addSteps_cells {st : State} {d : Nat} : (st.addSteps d).cells = st.cells :=
  rfl

@[simp]
public theorem addSteps_world {st : State} {d : Nat} : (st.addSteps d).world = st.world :=
  rfl

@[simp]
public theorem addSteps_steps {st : State} {d : Nat} : (st.addSteps d).steps = st.steps + d :=
  rfl

public theorem addSteps_tick {st : State} {d : Nat} :
    (st.addSteps d).tick = st.tick.addSteps d := by
  simp only [tick, addSteps, mk.injEq, true_and]
  omega

public theorem addSteps_push {st : State} {d : Nat} (v : Val) :
    (st.addSteps d).push v = (st.push v).addSteps d :=
  rfl

public theorem addSteps_get {st : State} {d : Nat} (path : Path) :
    (st.addSteps d).get path = st.get path :=
  rfl

public theorem addSteps_set {st : State} {d : Nat} (path : Path) (v : Val) :
    (st.addSteps d).set path v = (st.set path v).map (·.addSteps d) := by
  simp only [set, addSteps_cells]
  rw [show (st.addSteps d).cellAt path.root = st.cellAt path.root from rfl]
  split <;> (try split) <;> rfl

public theorem addSteps_passArgs {st : State} {d : Nat} :
    ∀ (tys : List Ty) (vs : List Val), (st.addSteps d).passArgs tys vs = st.passArgs tys vs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | ty :: tys, v :: vs => by
    simp only [passArgs, addSteps_passArgs tys vs]
    rfl

public theorem addSteps_writeBack {d : Nat} (st : State) (tys : List Ty) (vs finals : List Val) :
    (st.addSteps d).writeBack tys vs finals = (st.writeBack tys vs finals).map (·.addSteps d) :=
  State.writeBack_map (·.addSteps d)
    (fun s v final => by
      unfold writeArg
      simp only [addSteps_get]
      (repeat' split) <;>
        first
        | rfl
        | exact addSteps_set _ _)
    st tys vs finals

end State

public theorem Place.resolve_addSteps (width : Width) (st : State) (d : Nat) :
    ∀ p : Place, p.resolve width (st.addSteps d) = p.resolve width st
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by
    simp only [Place.resolve, Place.resolve_addSteps width st d base, State.addSteps_get,
      State.addSteps_cells]

/-- Evaluating a call does not read the count of steps. -/
private theorem Exp.eval_addSteps_call (ctx : Ctx) (d : Nat) (call : CallArgs) (st : State) :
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

/-- A `letIn` expression shifts step counts uniformly when its bound and body do. -/
private theorem Exp.eval_addSteps_letIn {ctx : Ctx} {d : Nat} {node : LetArgs} (st : State)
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
    refine Exp.iterate_map (·.addSteps d) (fun i s => ?_) _ _ _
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

/-- Popping an outcome whose state has one more cell than `st` restores `st.cells.length`. -/
private theorem Outcome.pop_cells_length {o : Outcome} {st : State} {v : Val}
    (h : o.state.cells.length = (st.push v).cells.length) :
    o.pop.state.cells.length = st.cells.length := by
  simp only [Outcome.pop, State.pop, List.length_tail, State.push, List.length_cons] at h ⊢
  omega

/-- A term ends with as many cells as it started with, because a binding's cell is removed when
its scope ends and an assignment or a write-back only changes cells. -/
public theorem Exp.eval_length (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      e.eval ctx st = some out → out.state.cells.length = st.cells.length :=
  Exp.eval_hoare (ctx := ctx) (P := fun _ st out => out.state.cells.length = st.cells.length)
    { leaf := fun hLeaf h => by rw [(Exp.eval_leaf hLeaf h).1]
      call := by
        intro callee sig args st vals passed r st' hv hp hc hw
        have hlen : st'.cells.length = st.cells.length := by
          refine
            State.writeBack_fold_inv (P := fun s => s.cells.length = st.cells.length) (ArgOk :=
              fun _ _ _ => True) ?_ rfl (fun _ _ _ => trivial) hw
          intro s s' ty v final _ hlen _ hwa
          refine ⟨?_, fun _ _ _ => trivial⟩
          unfold State.writeArg at hwa
          (repeat' split at hwa) <;>
            first
            | contradiction
            | exact (State.set_length hwa).trans hlen
        exact hlen
      letIn := fun ihB ihBody hB hBody =>
        (Outcome.pop_cells_length (ihBody hBody :)).trans (ihB hB :)
      letInEarly := fun ihB hB _ => (ihB hB :)
      assign := fun ihR hR _ hSet => (State.set_length hSet).trans (ihR hR :)
      assignEarly := fun ihR hR _ => (ihR hR :)
      seq := fun ih1 ih2 h1 h2 => (ih2 h2 :).trans (ih1 h1 :)
      seqEarly := fun ih1 h1 _ => (ih1 h1 :)
      iteTrue := fun ih _ hA => (ih hA :)
      iteFalse := fun ih _ hB => (ih hB :)
      matchEnum := fun ih _ _ _ hArm => (Outcome.pop_cells_length (ih hArm :) :)
      switchCase := fun ih _ _ _ hArm => (ih hArm :)
      switchDefault := fun ih _ _ hD => (ih hD :)
      loop := by
        intro ty lo hi limit body st loVal hiVal out ih hLo hHi hFits hIter
        refine
          Exp.iterate_inv (IterateSpec.ofState (P := fun s => s.cells.length = st.cells.length) ?_)
            (st := st.tick) rfl hIter
        intro i s o hlen ran
        obtain ⟨o', ran', rfl⟩ := Option.map_eq_some_iff.mp ran
        exact (Outcome.pop_cells_length (ih ran')).trans hlen }

/-- Evaluating an arm keeps the number of cells, as `Exp.eval_length` says of a term. -/
public theorem ExpList.evalArm_length (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      arms.evalArm ctx k st = some out → out.state.cells.length = st.cells.length := by
  intro arms k st out h
  obtain ⟨arm, _, ran⟩ := ExpList.evalArm_eq_some_iff.mp h
  exact Exp.eval_length ctx arm st out ran

end Millipede.Core

module

public import Millipede.Core.Sem

/-!
# Evaluation and the counted steps

A state counts the term nodes evaluated so far, and nothing in Core's evaluation reads that
count. `Exp.eval_addSteps` says that a run from a state whose count is larger by `d` is the same
run with every count larger by `d`, so two states that differ only in their counts lead to
outcomes that differ only in theirs. `Exp.Goes` says where a term goes from given cells and
world, without a count, and `Exp.goes_of_eval` and `Exp.eval_of_goes` move between it and
`Exp.eval`. The rules after them run the compound terms one part at a time in terms of `Goes`.

`Exp.eval_length` says that a term ends with as many cells as it started with, because every
binding ends with its scope.
-/

@[expose] public section

namespace Millipede.Core

/-- The state with `d` more steps counted. -/
def State.addSteps (st : State) (d : Nat) : State := { st with steps := st.steps + d }

/-- The outcome with `d` more steps counted. -/
def Outcome.addSteps (out : Outcome) (d : Nat) : Outcome :=
  { out with state := out.state.addSteps d }

namespace State

variable {st : State} {d : Nat}

@[simp] theorem addSteps_cells : (st.addSteps d).cells = st.cells := rfl
@[simp] theorem addSteps_world : (st.addSteps d).world = st.world := rfl
@[simp] theorem addSteps_steps : (st.addSteps d).steps = st.steps + d := rfl

theorem addSteps_tick : (st.addSteps d).tick = st.tick.addSteps d := by
  simp only [tick, addSteps, mk.injEq, true_and]; omega

theorem addSteps_push (v : Val) : (st.addSteps d).push v = (st.push v).addSteps d := rfl

theorem addSteps_pop : (st.addSteps d).pop = st.pop.addSteps d := rfl

theorem addSteps_get (path : Path) : (st.addSteps d).get path = st.get path := rfl

theorem addSteps_set (path : Path) (v : Val) :
    (st.addSteps d).set path v = (st.set path v).map (·.addSteps d) := by
  simp only [set, addSteps_cells]
  have cell : (st.addSteps d).cellAt path.root = st.cellAt path.root := rfl
  rw [cell]
  split <;> (try split) <;> rfl

theorem addSteps_passArgs :
    ∀ (tys : List Ty) (vs : List Val), (st.addSteps d).passArgs tys vs = st.passArgs tys vs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | ty :: tys, v :: vs => by
    simp only [passArgs, addSteps_passArgs tys vs]
    rfl

theorem addSteps_writeArg (v final : Val) :
    (st.addSteps d).writeArg v final = (st.writeArg v final).map (·.addSteps d) := by
  unfold writeArg
  split
  · exact addSteps_set _ _
  · rw [addSteps_get]; split
    · split
      · exact addSteps_set _ _
      · rfl
    · rfl
  · rfl

theorem addSteps_writeBack :
    ∀ (st : State) (tys : List Ty) (vs finals : List Val),
      (st.addSteps d).writeBack tys vs finals = (st.writeBack tys vs finals).map (·.addSteps d)
  | _, [], [], [] | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ => rfl
  | st, ty :: tys, v :: vs, finals => by
    simp only [writeBack]
    split
    · split
      · rw [addSteps_writeArg]
        cases st.writeArg v _ with
        | none => rfl
        | some st' => exact addSteps_writeBack st' tys vs _
      · rfl
    · exact addSteps_writeBack st tys vs finals

end State

theorem Place.resolve_addSteps (width : Width) (st : State) (d : Nat) :
    ∀ p : Place, p.resolve width (st.addSteps d) = p.resolve width st
  | .var _ => rfl
  | .field base _ => by simp only [Place.resolve, Place.resolve_addSteps width st d base]
  | .index base _ => by
    simp only [Place.resolve, Place.resolve_addSteps width st d base, State.addSteps_get,
      State.addSteps_cells]
  | .deref base => by
    simp only [Place.resolve, Place.resolve_addSteps width st d base, State.addSteps_get]

theorem Outcome.addSteps_pop (out : Outcome) (d : Nat) :
    (out.addSteps d).pop = out.pop.addSteps d := rfl

/-- Iterating a loop body that commutes with counting more steps commutes with it too. -/
theorem Exp.iterate_addSteps {body : Nat → State → Option Outcome} (d : Nat)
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
        first | rfl | exact Exp.iterate_addSteps d shift count (counter + 1) st'

mutual
/-- **Evaluation does not read the count of steps.** A run from a state with `d` more steps
counted is the run from the state, with `d` more steps counted in its outcome. The proof follows
the term: every node reads only the cells and the world, and adds to the count. -/
theorem Exp.eval_addSteps (ctx : Ctx) (d : Nat) :
    ∀ (e : Exp) (st : State), e.eval ctx (st.addSteps d) = (e.eval ctx st).map (·.addSteps d)
  | .atom a, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick, Option.map_map]; rfl
  | .bin .., st | .checked .., st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split <;> simp only [Option.map_map, Option.map_none] <;> rfl
  | .un .., st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split <;> simp only [Option.map_map, Option.map_none] <;> rfl
  | .read p, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_tick]
    split <;> simp only [Option.map_map, Option.map_none] <;> rfl
  | .borrow _ p, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_tick, Option.map_map]; rfl
  | .borrow2 p q, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_tick]
    repeat' split
    all_goals first | rfl | simp_all
  | .slice _ p lo hi, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_cells,
      State.addSteps_tick]
    repeat' split
    all_goals first | rfl | simp_all
  | .len p, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_tick]
    repeat' split
    all_goals first | rfl | simp_all
  | .mk _ args, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick, Option.map_map]; rfl
  | .ctor _ _ payload, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick, Option.map_map]; rfl
  | .call callee sig args, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_passArgs, State.addSteps_world]
    split
    · split
      · split
        · rw [State.addSteps_writeBack]
          cases st.writeBack _ _ _ with
          | none => rfl
          | some st' =>
            simp only [Option.map_some, Outcome.addSteps, Outcome.value, State.addSteps,
              Option.some.injEq, Outcome.mk.injEq, true_and, State.mk.injEq]
            omega
        · rfl
      · rfl
    · rfl
  | .letIn _ bound body, st => by
    simp only [Exp.eval, State.addSteps_tick, Exp.eval_addSteps ctx d bound]
    cases bound.eval ctx st.tick with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only [Option.map_some, Outcome.addSteps, State.addSteps_push,
          Exp.eval_addSteps ctx d body, Option.map_map]
        rfl
      all_goals rfl
  | .assign p rhs, st => by
    simp only [Exp.eval, State.addSteps_tick, Exp.eval_addSteps ctx d rhs]
    cases rhs.eval ctx st.tick with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only [Option.map_some, Outcome.addSteps, Place.resolve_addSteps]
        split
        · rw [State.addSteps_set]
          cases st'.set _ _ <;> rfl
        · rfl
      all_goals rfl
  | .seq first second, st => by
    simp only [Exp.eval, State.addSteps_tick, Exp.eval_addSteps ctx d first]
    cases first.eval ctx st.tick with
    | none => rfl
    | some o =>
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v => exact Exp.eval_addSteps ctx d second st'
      all_goals rfl
  | .ite cond a b, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split
    · exact Exp.eval_addSteps ctx d a _
    · exact Exp.eval_addSteps ctx d b _
    · rfl
  | .matchEnum scrut arms, st => by
    simp only [Exp.eval, Place.resolve_addSteps, State.addSteps_get, State.addSteps_tick]
    split
    · split
      · rw [State.addSteps_push, ExpList.evalArm_addSteps ctx d arms, Option.map_map,
          Option.map_map]
        rfl
      · rfl
    · rfl
  | .switch scrut cases arms dflt, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split
    · split
      · exact ExpList.evalArm_addSteps ctx d arms _ _
      · exact Exp.eval_addSteps ctx d dflt _
    · rfl
  | .loop ty lo hi limit body, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick]
    split
    · split
      · refine Exp.iterate_addSteps d (fun i s => ?_) _ _ _
        rw [State.addSteps_push, Exp.eval_addSteps ctx d body, Option.map_map, Option.map_map]
        rfl
      · rfl
    · rfl
  | .brk, st | .cont, st => by simp only [Exp.eval, State.addSteps_tick, Option.map_some]; rfl
  | .ret a, st => by
    simp only [Exp.eval, State.addSteps_cells, State.addSteps_tick, Option.map_map]; rfl

/-- Evaluating an arm does not read the count of steps, as `Exp.eval_addSteps` says. -/
theorem ExpList.evalArm_addSteps (ctx : Ctx) (d : Nat) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k (st.addSteps d) = (arms.evalArm ctx k st).map (·.addSteps d)
  | .nil, _, _ => rfl
  | .cons arm rest, k, st => by
    cases k with
    | zero => exact Exp.eval_addSteps ctx d arm st
    | succ k => exact ExpList.evalArm_addSteps ctx d rest k st
end

/-! ## States that differ only in their counts -/

/-- Two states hold the same cells and world, whatever steps each counts. This is a `Prop`. -/
def State.Same (a b : State) : Prop := a.cells = b.cells ∧ a.world = b.world

/-- Two outcomes have the same signal, cells and world, whatever steps each counts. This is a
`Prop`. -/
def Outcome.Same (a b : Outcome) : Prop := a.signal = b.signal ∧ a.state.Same b.state

theorem State.Same.refl (st : State) : st.Same st := ⟨rfl, rfl⟩

theorem Outcome.Same.refl (out : Outcome) : out.Same out := ⟨rfl, State.Same.refl _⟩

theorem Outcome.Same.trans {a b c : Outcome} (ab : a.Same b) (bc : b.Same c) : a.Same c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

theorem Outcome.Same.symm {a b : Outcome} (ab : a.Same b) : b.Same a :=
  ⟨ab.1.symm, ab.2.1.symm, ab.2.2.symm⟩

/-- A state is the state with the same cells and world and no steps, with its steps counted. -/
theorem State.eq_addSteps (st : State) :
    st = ({ st with steps := 0 } : State).addSteps st.steps := by
  cases st; simp [State.addSteps]

/-- **Runs from states that differ only in their counts end alike.** -/
theorem Exp.eval_same {ctx : Ctx} {e : Exp} {a b : State} {out : Outcome} (same : a.Same b)
    (ran : e.eval ctx a = some out) : ∃ out', e.eval ctx b = some out' ∧ out.Same out' := by
  have reset : ({ a with steps := 0 } : State) = { b with steps := 0 } := by
    cases a; cases b; simp only [State.Same] at same; simp [same.1, same.2]
  rw [State.eq_addSteps a, Exp.eval_addSteps, reset] at ran
  rw [State.eq_addSteps b, Exp.eval_addSteps]
  cases found : e.eval ctx { b with steps := 0 } with
  | none => rw [found] at ran; cases ran
  | some o =>
    rw [found] at ran
    obtain rfl := Option.some.inj ran
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ## Evaluation keeps the number of cells -/

theorem State.set_length {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.cells.length = st.cells.length := by
  unfold State.set at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  · cases h

theorem State.writeArg_length {st st' : State} {v final : Val}
    (h : st.writeArg v final = some st') : st'.cells.length = st.cells.length := by
  unfold State.writeArg at h
  split at h
  · exact State.set_length h
  · split at h
    · split at h
      · exact State.set_length h
      · cases h
    · cases h
  · cases h

theorem State.writeBack_length :
    ∀ {st st' : State} {tys : List Ty} {vals finals : List Val},
      st.writeBack tys vals finals = some st' → st'.cells.length = st.cells.length
  | st, st', [], [], [], h => by simp only [State.writeBack, Option.some.injEq] at h; rw [h]
  | _, _, [], [], _ :: _, h | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by
    simp [State.writeBack] at h
  | st, st', ty :: tys, v :: vals, finals, h => by
    simp only [State.writeBack] at h
    split at h
    · split at h
      · split at h
        · rename_i st'' written
          exact (State.writeBack_length h).trans (State.writeArg_length written)
        · cases h
      · cases h
    · exact State.writeBack_length h

/-- Iterating a loop body that keeps the number of cells keeps it. -/
theorem Exp.iterate_length {body : Nat → State → Option Outcome}
    (keeps : ∀ i st out, body i st = some out → out.state.cells.length = st.cells.length) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      Exp.iterate body count counter st = some out → out.state.cells.length = st.cells.length
  | 0, _, st, out, h => by simp only [Exp.iterate, Option.some.injEq] at h; subst h; rfl
  | count + 1, counter, st, out, h => by
    simp only [Exp.iterate] at h
    cases hs : body counter st with
    | none => simp [hs] at h
    | some o =>
      rw [hs] at h
      have first := keeps _ _ _ hs
      obtain ⟨signal, st'⟩ := o
      cases signal <;> simp only [Option.some.injEq] at h
      all_goals first
        | (subst h; exact first)
        | exact (Exp.iterate_length keeps count (counter + 1) st' out h).trans first

mutual
/-- **A term ends with as many cells as it started with**, because a binding's cell is removed
when its scope ends and an assignment or a write-back only changes cells. -/
theorem Exp.eval_length (ctx : Ctx) :
    ∀ (e : Exp) (st : State) (out : Outcome),
      e.eval ctx st = some out → out.state.cells.length = st.cells.length
  | .atom _, st, out, h | .bin .., st, out, h | .checked .., st, out, h
  | .un .., st, out, h | .read _, st, out, h | .borrow .., st, out, h
  | .borrow2 .., st, out, h | .slice .., st, out, h | .len _, st, out, h
  | .mk .., st, out, h | .ctor .., st, out, h | .brk, st, out, h
  | .cont, st, out, h | .ret _, st, out, h => by
    simp only [Exp.eval] at h
    repeat' split at h
    all_goals first
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
      | (cases h; rfl)
      | cases h
  | .call callee sig args, st, out, h => by
    simp only [Exp.eval] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨st', written, rfl⟩ := h
          simpa [Outcome.value] using State.writeBack_length written
        · cases h
      · cases h
    · cases h
  | .letIn _ bound body, st, out, h => by
    simp only [Exp.eval] at h
    cases hb : bound.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      have first := Exp.eval_length ctx bound _ _ hb
      rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o', ran, rfl⟩ := h
        have second := Exp.eval_length ctx body _ _ ran
        simp only [Outcome.pop, State.pop, List.length_tail, State.push,
          List.length_cons] at second ⊢
        simp only [State.tick] at first
        omega
      all_goals (cases h; exact first)
  | .assign p rhs, st, out, h => by
    simp only [Exp.eval] at h
    cases hb : rhs.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      have first := Exp.eval_length ctx rhs _ _ hb
      rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v =>
        simp only at h
        split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨st'', written, rfl⟩ := h
          exact (State.set_length written).trans first
        · cases h
      all_goals (cases h; exact first)
  | .seq first second, st, out, h => by
    simp only [Exp.eval] at h
    cases hb : first.eval ctx st.tick with
    | none => simp [hb] at h
    | some o =>
      have one := Exp.eval_length ctx first _ _ hb
      rw [hb] at h
      obtain ⟨signal, st'⟩ := o
      cases signal
      case normal v => exact (Exp.eval_length ctx second _ _ h).trans one
      all_goals (cases h; exact one)
  | .ite cond a b, st, out, h => by
    simp only [Exp.eval] at h
    split at h
    · exact Exp.eval_length ctx a st.tick _ h
    · exact Exp.eval_length ctx b st.tick _ h
    · cases h
  | .matchEnum scrut arms, st, out, h => by
    simp only [Exp.eval] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨o', ran, rfl⟩ := h
        have arm := ExpList.evalArm_length ctx arms _ _ _ ran
        simp only [Outcome.pop, State.pop, List.length_tail, State.push, State.tick,
          List.length_cons] at arm ⊢
        omega
      · cases h
    · cases h
  | .switch scrut cases arms dflt, st, out, h => by
    simp only [Exp.eval] at h
    split at h
    · split at h
      · exact ExpList.evalArm_length ctx arms _ st.tick _ h
      · exact Exp.eval_length ctx dflt st.tick _ h
    · cases h
  | .loop ty lo hi limit body, st, out, h => by
    simp only [Exp.eval] at h
    split at h
    · split at h
      · refine Exp.iterate_length (fun i s o ran => ?_) _ _ st.tick _ h
        simp only [Option.map_eq_some_iff] at ran
        obtain ⟨o', ran, rfl⟩ := ran
        have one := Exp.eval_length ctx body _ _ ran
        simp only [Outcome.pop, State.pop, List.length_tail, State.push,
          List.length_cons] at one ⊢
        omega
      · cases h
    · cases h

/-- Evaluating an arm keeps the number of cells, as `Exp.eval_length` says of a term. -/
theorem ExpList.evalArm_length (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Outcome),
      arms.evalArm ctx k st = some out → out.state.cells.length = st.cells.length
  | .nil, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, h => by
    cases k with
    | zero => exact Exp.eval_length ctx arm _ _ h
    | succ k => exact ExpList.evalArm_length ctx rest k _ _ h
end

end Millipede.Core

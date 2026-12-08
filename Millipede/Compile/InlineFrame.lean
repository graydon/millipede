module

public import Millipede.Compile.InlineProofs

/-!
# A run higher in the store

A substitute runs the callee's body in the caller's store, with the callee's frame above the
caller's cells and the substitute's own bindings. `eval_raise` says that a term runs the same way
when its cells sit higher in the store, with every reference and slice they hold moved up by the
same number of levels, `liftVal`, when the run's calls pass values without references and its
callees give back none. Those values are the same whether or not the frame moved, so every call
sees what it saw before. `State.raise` places a state's cells above other cells, and the lemmas
before `eval_raise` show that reading, writing, resolving, passing and writing back commute with
it.
-/

@[expose] public section

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree pointsBelow allPointBelow Visit visits visitArm visitIterate
  refFree_of_apply)

/-- The path with its root `m` levels higher. -/
def liftPath (m : Nat) (path : Path) : Path := { path with root := path.root + m }

mutual
/-- The value with every reference and slice it holds moved `m` levels up the store. -/
def liftVal (m : Nat) : Val → Val
  | .unit => .unit
  | .scalar ty n => .scalar ty n
  | .agg elems => .agg (liftVals m elems)
  | .enum tag payload => .enum tag (liftVal m payload)
  | .ref target => .ref (liftPath m target)
  | .slice array start len => .slice (liftPath m array) start len
/-- The values with every reference and slice moved `m` levels up the store. -/
def liftVals (m : Nat) : List Val → List Val
  | [] => []
  | v :: vs => liftVal m v :: liftVals m vs
end

@[simp] theorem liftVals_eq (m : Nat) : ∀ vs : List Val, liftVals m vs = vs.map (liftVal m)
  | [] => rfl
  | v :: vs => by simp [liftVals, liftVals_eq m vs]

mutual
/-- A value without references does not move. -/
theorem liftVal_free (m : Nat) : ∀ v : Val, refFree v = true → liftVal m v = v
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => by
    simp only [liftVal, liftVals_eq, Val.agg.injEq]
    exact liftVals_free m elems h
  | .enum _ payload, h => by
    simp only [liftVal, Val.enum.injEq, true_and]
    exact liftVal_free m payload h
  | .ref _, h | .slice .., h => by simp [pointsBelow] at h
/-- Values without references do not move. -/
theorem liftVals_free (m : Nat) :
    ∀ vs : List Val, allPointBelow 0 vs = true → vs.map (liftVal m) = vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp [liftVal_free m v h.1, liftVals_free m vs h.2]
end

theorem liftVals_free' {m : Nat} {vs : List Val} (h : ∀ v ∈ vs, refFree v = true) :
    vs.map (liftVal m) = vs :=
  (List.map_congr_left fun v member => liftVal_free m v (h v member)).trans (List.map_id' vs)

/-- Selecting a part of a moved value selects the moved part. -/
theorem get_lift (m : Nat) : ∀ (sel : List Nat) (v : Val),
    (liftVal m v).get sel = (v.get sel).map (liftVal m)
  | [], _ => rfl
  | k :: rest, v => by
    cases v <;> simp only [liftVal, liftVals_eq, Val.get, Option.map_none] <;>
      try rfl
    rename_i elems
    rw [List.getElem?_map]
    cases elems[k]? <;> simp [get_lift m rest]

/-- Replacing a part of a moved value by a moved value moves the replaced value. -/
theorem set_lift (m : Nat) : ∀ (sel : List Nat) (v new : Val),
    (liftVal m v).set sel (liftVal m new) = (v.set sel new).map (liftVal m)
  | [], _, _ => rfl
  | k :: rest, v, new => by
    cases v <;> simp only [liftVal, liftVals_eq, Val.set, Option.map_none] <;>
      try rfl
    rename_i elems
    rw [List.getElem?_map]
    cases elems[k]? with
    | none => rfl
    | some elem =>
      simp only [Option.map_some, set_lift m rest]
      cases elem.set rest new <;> simp [List.map_set, liftVal]

/-! ## A state above other cells -/

/-- The state with its cells above `below`, and every reference and slice they hold moved up by
as many levels. -/
def _root_.Millipede.Core.State.raise (below : List Val) (st : State) : State :=
  { st with cells := st.cells.map (liftVal below.length) ++ below }

/-- The signal with its value moved `m` levels up. -/
def liftSignal (m : Nat) : Signal → Signal
  | .normal v => .normal (liftVal m v)
  | .ret v => .ret (liftVal m v)
  | signal => signal

/-- The outcome with its state above `below`. -/
def _root_.Millipede.Core.Outcome.raise (below : List Val) (out : Core.Outcome) : Core.Outcome :=
  ⟨liftSignal below.length out.signal, out.state.raise below⟩

end Millipede.Inline

namespace Millipede.Core.State

open Millipede.Inline

variable {below : List Val}

@[simp] theorem raise_world (st : State) : (st.raise below).world = st.world := rfl

theorem raise_tick (st : State) : (st.raise below).tick = st.tick.raise below := rfl

theorem raise_push (st : State) (v : Val) :
    (st.raise below).push (liftVal below.length v) = (st.push v).raise below := rfl

theorem raise_cellAt (st : State) (level : Nat) :
    (st.raise below).cellAt (level + below.length) = (st.cellAt level).map (liftVal below.length) := by
  simp only [cellAt, raise, List.length_append, List.length_map]
  by_cases lt : level < st.cells.length
  · rw [ite_eq_left lt, ite_eq_left (by omega), show st.cells.length + below.length - 1 -
      (level + below.length) = st.cells.length - 1 - level by omega,
      List.getElem?_append_left (by simp; omega), List.getElem?_map]
  · rw [ite_eq_right lt, ite_eq_right (by omega)]; rfl

theorem raise_get (st : State) (path : Path) :
    (st.raise below).get (liftPath below.length path) =
      (st.get path).map (liftVal below.length) := by
  simp only [get, liftPath, raise_cellAt]
  cases st.cellAt path.root <;> simp [get_lift]

theorem raise_set (st : State) (path : Path) (v : Val) :
    (st.raise below).set (liftPath below.length path) (liftVal below.length v) =
      (st.set path v).map (raise below) := by
  simp only [set, liftPath, raise_cellAt]
  cases found : st.cellAt path.root with
  | none => rfl
  | some cell =>
    simp only [Option.map_some, set_lift]
    cases cell.set path.sel v with
    | none => rfl
    | some cell' =>
      have lt : path.root < st.cells.length := by
        simp only [cellAt] at found; split at found <;> first | omega | cases found
      simp only [Option.map_some, Option.some.injEq, raise, State.mk.injEq, and_true,
        List.length_append, List.length_map]
      rw [show st.cells.length + below.length - 1 - (path.root + below.length) =
        st.cells.length - 1 - path.root by omega, List.set_append_left _ _ (by simp; omega),
        List.map_set]

end Millipede.Core.State

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree pointsBelow allPointBelow Visit visits visitArm visitIterate
  refFree_of_apply)

/-! ## Atoms, places and calls -/

theorem atom_raise {width : Width} {st : State} {below : List Val} {a : Atom} {v : Val}
    (h : a.eval width st.cells = some v) :
    a.eval width (st.raise below).cells = some (liftVal below.length v) := by
  cases a with
  | var idx =>
    simp only [Atom.eval, State.raise] at h ⊢
    rw [List.getElem?_append_left (by simp; exact (List.getElem?_eq_some_iff.mp h).1),
      List.getElem?_map, h]; rfl
  | lit ty value => simp only [Atom.eval] at h ⊢; split at h <;> cases h; simp_all [liftVal]
  | unit => cases h; rfl

theorem scalar_raise {width : Width} {st : State} {below : List Val} {a : Atom} {ty : Scalar}
    {n : Nat} (h : a.evalScalar width st.cells ty = some n) :
    a.evalScalar width (st.raise below).cells ty = some n := by
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [atom_raise ‹_›]; simp only [liftVal]; exact h

theorem nat_raise {width : Width} {st : State} {below : List Val} {a : Atom} {n : Nat}
    (h : a.evalNat width st.cells = some n) : a.evalNat width (st.raise below).cells = some n := by
  simp only [Atom.evalNat] at h ⊢
  split at h <;> cases h
  rw [atom_raise ‹_›]; rfl

theorem mapM_raise {width : Width} {st : State} {below : List Val} :
    ∀ {as : List Atom} {vs : List Val}, as.mapM (Atom.eval width st.cells) = some vs →
      as.mapM (Atom.eval width (st.raise below).cells) = some (vs.map (liftVal below.length))
  | [], vs, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨v, found, rest, more, rfl⟩ := h
    exact ⟨_, atom_raise found, _, mapM_raise more, rfl⟩

theorem resolve_raise {width : Width} {st : State} {below : List Val} :
    ∀ {p : Place} {path : Path}, p.resolve width st = some path →
      p.resolve width (st.raise below) = some (liftPath below.length path)
  | .var idx, path, h => by
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    simp only [State.raise, List.length_append, List.length_map, liftPath]
    rw [ite_eq_left (by omega)]; congr 2; omega
  | .field base k, path, h => by
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    rw [resolve_raise ‹_›]; rfl
  | .deref base, path, h => by
    simp only [Place.resolve] at h ⊢
    split at h <;> try cases h
    rename_i found
    rw [resolve_raise found]; dsimp only; rw [State.raise_get]
    split at h <;> cases h
    rename_i got; rw [got]; rfl
  | .index base a, path, h => by
    simp only [Place.resolve] at h ⊢
    split at h <;> try cases h
    rename_i found index
    rw [resolve_raise found, scalar_raise index]; dsimp only; rw [State.raise_get]
    split at h <;> try cases h
    all_goals rename_i got; simp only [got, Option.map_some, liftVal, liftVals_eq,
      List.length_map]
    all_goals split at h <;> cases h
    all_goals rw [ite_eq_left ‹_›]; rfl

theorem raise_passArgs (st : State) (below : List Val) : ∀ (tys : List Ty) (vs : List Val),
    (st.raise below).passArgs tys (vs.map (liftVal below.length)) =
      (st.passArgs tys vs).map (·.map (liftVal below.length))
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | ty :: tys, v :: vs => by
    have one : (st.raise below).passArg ty (liftVal below.length v) =
        (st.passArg ty v).map (liftVal below.length) := by
      unfold State.passArg
      cases ty.isByRef <;> cases v <;> simp only [liftVal, State.raise_get] <;> try rfl
      rename_i array _ _
      cases st.get array <;> try rfl
      rename_i got; cases got <;> simp [liftVal, List.map_drop, List.map_take]
    simp only [List.map_cons, State.passArgs, one, raise_passArgs st below tys vs]
    cases st.passArg ty v <;> cases st.passArgs tys vs <;> rfl

theorem raise_writeBack (below : List Val) : ∀ (st : State) (tys : List Ty) (vs finals : List Val),
    (st.raise below).writeBack tys (vs.map (liftVal below.length))
        (finals.map (liftVal below.length)) = (st.writeBack tys vs finals).map (State.raise below)
  | _, [], [], [] | _, [], [], _ :: _ | _, [], _ :: _, _ | _, _ :: _, [], _ => rfl
  | st, ty :: tys, v :: vs, finals => by
    simp only [List.map_cons, State.writeBack]
    split
    · cases finals with
      | nil => rfl
      | cons final rest =>
        have arg : (st.raise below).writeArg (liftVal below.length v) (liftVal below.length final)
            = (st.writeArg v final).map (State.raise below) := by
          unfold State.writeArg
          cases v <;> try rfl
          · exact State.raise_set _ _ _
          · cases final <;> try rfl
            simp only [liftVal, liftVals_eq, State.raise_get, List.length_map]
            rename_i array _ _ _
            cases st.get array <;> try rfl
            rename_i got; cases got <;> try rfl
            simp only [Option.map_some, liftVal, liftVals_eq]
            split <;> try rfl
            rw [← State.raise_set]; simp [liftVal, List.map_take, List.map_drop]
        simp only [List.map_cons, arg]
        cases st.writeArg v final <;> first | rfl | exact raise_writeBack below _ tys vs rest
    · exact raise_writeBack below st tys vs finals

/-! ## Runs -/

/-- What a run needs to run the same way higher in the store, for the symbols `syms` its term
calls and the visits `run` of its run: the callees give back no reference when passed none, and
each call passes values without references. This is proof-only evidence. -/
structure Movable (ctx : Ctx) (syms : List String) (run : List Visit) : Prop where
  /-- the callees give back no reference when passed none -/
  refFree : ∀ sym ∈ syms, RefFree (ctx.env sym)
  /-- each call of the run passes values without references -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

theorem raise_mk {below : List Val} {signal : Signal} {st : State} :
    (⟨signal, st⟩ : Core.Outcome).raise below = ⟨liftSignal below.length signal, st.raise below⟩ :=
  rfl

/-- A value without references, the value of a node that ends normally, does not move. -/
theorem value_raise {below : List Val} {v : Val} {st : State} (free : refFree v = true) :
    Outcome.value v (st.raise below).tick = (Outcome.value v st.tick).raise below := by
  simp only [Outcome.value, raise_mk, liftSignal, liftVal_free _ _ free]; rfl

theorem raise_pop {below : List Val} {out : Core.Outcome} (nonempty : out.state.cells ≠ []) :
    (out.raise below).pop = out.pop.raise below := by
  obtain ⟨signal, cells, world, steps⟩ := out
  cases cells with
  | nil => contradiction
  | cons => rfl

/-- Iterating loop bodies that run the same way higher in the store does too. -/
theorem iterate_raise {body : Nat → State → Option Core.Outcome}
    {visitBody : Nat → State → List Visit} {good : Visit → Prop} {below : List Val}
    (step : ∀ i st out, (∀ visit ∈ visitBody i st, good visit) → body i st = some out →
      body i (st.raise below) = some (out.raise below)) :
    ∀ (count counter : Nat) (st : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody body count counter st, good visit) →
      Exp.iterate body count counter st = some out →
        Exp.iterate body count counter (st.raise below) = some (out.raise below)
  | 0, _, st, out, _, h => by cases h; rfl
  | count + 1, counter, st, out, goodAll, h => by
    simp only [visitIterate, List.mem_append] at goodAll
    simp only [Exp.iterate] at h ⊢
    cases found : body counter st with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      rw [step _ _ _ (fun visit member => goodAll visit (.inl member)) found]
      obtain ⟨signal, s⟩ := o
      cases signal <;> simp only [raise_mk, liftSignal] at h ⊢ <;> try (cases h; rfl)
      all_goals
        exact iterate_raise step count (counter + 1) s out
          (fun visit member => goodAll visit (.inr (by rw [found]; exact member))) h

mutual
/-- **A run higher in the store.** A term that runs from a state to an outcome, whose callees
give back no reference when passed none and whose calls pass values without references, runs
from the state with its cells above any others, every reference moved up as many levels, to the
outcome moved the same way. The proof follows the term: each node reads and writes the moved
cells at the moved paths, and a call passes and gets back the same values, which hold no
reference. -/
theorem eval_raise (ctx : Ctx) (below : List Val) :
    ∀ (e : Exp) (st : State) (out : Core.Outcome),
      Movable ctx e.callees (visits ctx e st) → e.eval ctx st = some out →
        e.eval ctx (st.raise below) = some (out.raise below)
  | .atom _, st, out, _, h | .ctor .., st, out, _, h | .ret _, st, out, _, h => by
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, found, rfl⟩ := h
    exact ⟨_, atom_raise found, rfl⟩
  | .brk, st, out, _, h | .cont, st, out, _, h => by cases h; rfl
  | .bin .., st, out, _, h | .checked .., st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i first second
    rw [scalar_raise first, scalar_raise second]
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    first
      | rw [found, Option.map_some, value_raise (refFree_of_apply.1 _ _ _ _ _ found)]
      | rw [found, Option.map_some, value_raise (refFree_of_apply.2.1 _ _ _ _ _ found)]
  | .un .., st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rw [scalar_raise ‹_›]
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    rw [found, Option.map_some, value_raise (refFree_of_apply.2.2 _ _ _ _ found)]
  | .read _, st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rw [resolve_raise ‹_›]; dsimp only; rw [State.raise_get]
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [found]; rfl
  | .borrow .., st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    obtain ⟨path, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [resolve_raise found]; rfl
  | .borrow2 .., st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rw [resolve_raise ‹_›, resolve_raise ‹_›]; dsimp only
    split at h <;> cases h
    rename_i disjoint
    rw [ite_eq_left (by simpa [Path.disjoint, liftPath] using disjoint)]; rfl
  | .slice .., st, out, _, h | .len _, st, out, _, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    first
      | (rw [resolve_raise ‹_›, scalar_raise ‹_›, scalar_raise ‹_›]; dsimp only; rw [State.raise_get])
      | (rw [resolve_raise ‹_›]; dsimp only; rw [State.raise_get])
    split at h <;> try cases h
    all_goals rename_i got; simp only [got, Option.map_some, liftVal, liftVals_eq,
      List.length_map]
    all_goals first | rfl | (split at h <;> cases h; rw [ite_eq_left ‹_›]; rfl)
  | .mk .., st, out, _, h => by
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨vs, found, rfl⟩ := h
    exact ⟨_, mapM_raise found, by simp [Outcome.raise, liftSignal, liftVal, Outcome.value, State.raise_tick]⟩
  | .call callee sig args, st, out, ⟨refFree', good⟩, h => by
    -- the call passes and gets back values without references, which do not move
    have passes : passesArgs ctx.width ⟨.call callee sig args, st⟩ := good _ (by simp [visits])
    simp only [passesArgs, ArgsPassed] at passes
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i vals found
    split at h <;> try cases h
    rename_i passed passedFound
    split at h <;> try cases h
    rename_i r called
    have free := (passes vals found).2 passed passedFound
    have back : refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true := by
      cases callee with
      | fn sym => exact refFree' sym (by simp [Exp.callees]) passed st.world r free called
      | externC _ | syscall _ => exact Borrow.NoAlias.callExtern_refFree (by simpa only [Ctx.call] using called)
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mapM_raise found]; dsimp only
    rw [raise_passArgs, passedFound, Option.map_some, liftVals_free' free]; dsimp only
    rw [State.raise_world, called]; dsimp only
    rw [← liftVals_free' (m := below.length) back.2, raise_writeBack, written]
    simp [Outcome.raise, Outcome.value, liftSignal, liftVal_free _ _ back.1, State.raise]
  | .letIn ty bound body, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [Exp.eval] at h ⊢
    cases found : bound.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      rw [State.raise_tick, eval_raise ctx below bound _ _
        ⟨fun sym member => refFree' sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ found]
      obtain ⟨signal, s⟩ := o
      cases signal
      case normal v =>
        obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Outcome.raise, liftSignal]
        rw [State.raise_push, eval_raise ctx below body _ _
          ⟨fun sym member => refFree' sym (.inr member),
            fun visit member => good visit (.inr (by rw [found]; exact member))⟩ ran2]
        simp only [Option.map_some, Option.some.injEq]
        refine raise_pop ?_
        have := Exp.eval_length ctx body _ _ ran2
        intro empty; simp [empty, State.push] at this
      all_goals (cases h; rfl)
  | .assign p rhs, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h ⊢
    cases found : rhs.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      rw [State.raise_tick, eval_raise ctx below rhs _ _
        ⟨refFree', fun visit member => good visit (.inr member)⟩ found]
      obtain ⟨signal, s⟩ := o
      cases signal
      case normal v =>
        simp only [Outcome.raise, liftSignal] at h ⊢
        split at h <;> try cases h
        rw [resolve_raise ‹_›]; dsimp only; rw [State.raise_set]
        obtain ⟨s', written, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [written]; rfl
      all_goals (cases h; rfl)
  | .seq first second, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [Exp.eval] at h ⊢
    cases found : first.eval ctx st.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      rw [State.raise_tick, eval_raise ctx below first _ _
        ⟨fun sym member => refFree' sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ found]
      obtain ⟨signal, s⟩ := o
      cases signal
      case normal v =>
        exact eval_raise ctx below second _ _ ⟨fun sym member => refFree' sym (.inr member),
          fun visit member => good visit (.inr (by rw [found]; exact member))⟩ h
      all_goals (cases h; rfl)
  | .ite cond a b, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i isTrue
      rw [scalar_raise isTrue]
      exact eval_raise ctx below a _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (.inr (by rw [isTrue]; exact member))⟩ h
    · rename_i isFalse
      rw [scalar_raise isFalse]
      exact eval_raise ctx below b _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (.inr (by rw [isFalse]; exact member))⟩ h
    · cases h
  | .matchEnum scrut arms, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i path resolved
    rw [resolve_raise resolved]; dsimp only; rw [State.raise_get]
    split at h <;> try cases h
    rename_i tag payload got
    obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [got, Option.map_some, liftVal]
    rw [State.raise_tick, State.raise_push, evalArm_raise ctx below arms _ _ _ ⟨refFree',
      fun visit member => good visit (.inr (by rw [resolved]; simp only [got]; exact member))⟩
      ran]
    simp only [Option.map_some, Option.some.injEq]
    refine raise_pop ?_
    have := ExpList.evalArm_length ctx arms _ _ _ ran
    intro empty; simp [empty, State.push] at this
  | .switch scrut cases arms dflt, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i n found
    rw [nat_raise found]; dsimp only; rw [State.raise_tick]
    split at h
    · rename_i k picked
      exact evalArm_raise ctx below arms _ _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (.inr (by rw [found]; simp only [picked]; exact member))⟩ h
    · rename_i none'
      exact eval_raise ctx below dflt _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (.inr (by rw [found]; simp only [none']; exact member))⟩ h
  | .loop ty lo hi limit body, st, out, ⟨refFree', good⟩, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i l u lOk uOk
    rw [scalar_raise lOk, scalar_raise uOk]; dsimp only
    split at h <;> try cases h
    rename_i fits
    rw [ite_eq_left fits, State.raise_tick]
    refine iterate_raise (good := passesArgs ctx.width) (fun i s o goodBody ran => ?_) _ _ _ _
      (fun visit member => good visit (.inr (by
        rw [lOk, uOk]; simp only [fits, ↓reduceIte]; exact member))) h
    obtain ⟨o', ran', rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [show Val.scalar ty i = liftVal below.length (.scalar ty i) from rfl, State.raise_push,
      eval_raise ctx below body _ _ ⟨refFree', goodBody⟩ ran']
    simp only [Option.map_some, Option.some.injEq]
    refine raise_pop ?_
    have := Exp.eval_length ctx body _ _ ran'
    intro empty; simp [empty, State.push] at this

/-- Arms run the same way higher in the store, as `eval_raise` says of a term. -/
theorem evalArm_raise (ctx : Ctx) (below : List Val) :
    ∀ (arms : ExpList) (k : Nat) (st : State) (out : Core.Outcome),
      Movable ctx arms.callees (visitArm ctx arms k st) → arms.evalArm ctx k st = some out →
        arms.evalArm ctx k (st.raise below) = some (out.raise below)
  | .nil, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, k, st, out, ⟨refFree', good⟩, h => by
    simp only [ExpList.callees, List.mem_append] at refFree'
    cases k with
    | zero =>
      exact eval_raise ctx below arm _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (by simp only [visitArm]; exact member)⟩ h
    | succ k =>
      exact evalArm_raise ctx below rest k _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (by simp only [visitArm]; exact member)⟩ h
end

end Millipede.Inline

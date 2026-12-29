module

public import Millipede.Meta.Data

/-!
# Loops in the normal form

The normal form of a Millipede loop is `Loop.run range limit init body`, which runs `body` once
for each counter value of `range`, from its lower bound up to but not including its upper one, threading the values of the variables
that the loop assigns, its carried state, from `init`. It mirrors the Core loop step for step:
`Loop.iterate` is `Core.Exp.iterate` over the carried state instead of a Core state, and an
iteration ends in a `Loop.Step` that plays the part of a Core signal. A loop that would run more
than `limit` times is stuck, as the Core loop is. The result is the carried state after the loop,
paired with the value of a `return` when the loop left the function.

`Loop.run_eq` restates a loop as Lean's `forIn` over the range's counter values, tagged `@[spec]`,
so that `vcgen` proves a loop with an invariant over the pair of that optional value and the
carried state.

`Loop.eval_agrees` is the simulation that the proofs of `f.denote_eq` use. When every iteration of
the normal form agrees with an iteration of the Core loop body, from states that hold the same
carried values, then the normal form's loop agrees with the Core loop. A Core state holds the
carried values when its cells are those that `Frame.cellsOf` gives for them, and its world is the one
`Frame.worldOf` gives. The proof is one induction on the number of iterations, in `iterate_agrees`.
-/

namespace Millipede.Loop

open Millipede.Core

/-- How one iteration of a loop's normal form ends, with the carried state after it: it goes on to
the next iteration, it leaves the loop with `break`, or it leaves the function with `return v`.
An iteration that ends normally or with `continue` goes on. -/
public inductive Step (ρ β : Type) where
  /-- the loop goes on -/
  | next (s : β)
  /-- the loop ends with `break` -/
  | brk (s : β)
  /-- the function returns `v` -/
  | ret (v : ρ) (s : β)

/-- Run `count` iterations of a loop body from counter value `counter`, as `Core.Exp.iterate`
does. The result is the carried state after the loop, with the value of a `return` that left it. -/
@[expose]
public def iterate {ρ β : Type} (body : Nat → β → Option (Step ρ β)) :
    Nat → Nat → β → Option (Option ρ × β)
  | 0, _, s => some (none, s)
  | count + 1, counter, s =>
    match body counter s with
    | some (.next s') => iterate body count (counter + 1) s'
    | some (.brk s') => some (none, s')
    | some (.ret v s') => some (some v, s')
    | none => none

/-- The loop `for i in range` over the carried state `init`, which is stuck when it would run
more than `limit` times. -/
@[expose]
public def run {α ρ β : Type} [Counter α] (range : Range α) (limit : Nat) (init : β)
    (body : α → β → Option (Step ρ β)) : Option (Option ρ × β) :=
  if Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit then
    iterate (fun i s => body (Counter.ofNat i) s) (Scalar.toNat range.hi - Scalar.toNat range.lo)
      (Scalar.toNat range.lo) init
  else none

/-- One iteration of a loop as a step of Lean's `forIn`, over the pair of the value of a `return`
and the carried state. -/
@[spec, expose]
public def forStep {α ρ β : Type} (body : α → β → Option (Step ρ β)) (i : α) (s : Option ρ × β) :
    Option (ForInStep (Option ρ × β)) := do
  match ← body i s.2 with
  | .next s' =>
    pure (.yield (none, s'))
  | .brk s' =>
    pure (.done (none, s'))
  | .ret v s' =>
    pure (.done (some v, s'))

/-- What follows a loop whose `return` gave `r`: the function's return of the value, or `next`
when the loop finished without one. `vcgen` splits on the two. -/
@[spec, expose]
public def after {ρ A : Type} (r : Option ρ) (ret : ρ → Option A) (next : Option A) : Option A :=
  match r with
  | some v => ret v
  | none => next

/-- What follows an `if` whose branch may return: the function's return of the value `v` the
branch returned, or `next` of the value it gave. `vcgen` splits on the two. -/
@[spec, expose]
public def afterIf {ρ β A : Type} (v : ρ ⊕ β) (ret : ρ → Option A) (next : β → Option A) :
    Option A :=
  match v with
  | .inl r => ret r
  | .inr x => next x

/-- How a branch of an `if` left the block: by `return` of a value, `break` or `continue`. -/
public inductive Leave (ρ : Type) where
  /-- `return` of the value -/
  | ret (v : ρ)
  /-- `break` -/
  | brk
  /-- `continue` -/
  | cont

/-- What follows an `if` whose branch may leave the block: the function's return of the value
the branch returned, the loop's `brk` or `cont`, or `next` of the value the branch gave. `vcgen`
splits on the four. -/
@[spec, expose]
public def afterLeave {ρ β A : Type} (v : Leave ρ ⊕ β) (ret : ρ → Option A) (brk cont : Option A)
    (next : β → Option A) : Option A :=
  match v with
  | .inl (.ret r) => ret r
  | .inl .brk => brk
  | .inl .cont => cont
  | .inr x => next x

/-- A `forIn` of `forStep` over counter values from `lo` is `iterate`. -/
theorem forIn_forStep {α ρ β : Type} [Counter α] (body : α → β → Option (Step ρ β)) :
    ∀ (count lo : Nat) (s : β),
      forIn ((List.range' lo count).map Counter.ofNat) (none, s) (forStep body) =
        iterate (fun i s => body (Counter.ofNat i) s) count lo s := by
  intro count
  induction count with
  | zero =>
    intro lo s
    rfl
  | succ count ih =>
    -- one iteration, then the rest by induction, or the end of the loop
    intro lo s
    rw [List.range'_succ, List.map_cons, List.forIn_cons]
    simp only [iterate, forStep, bind, Option.bind]
    cases body (Counter.ofNat lo) s with
    | none => rfl
    | some step =>
      cases step
      · exact ih (lo + 1) _
      all_goals rfl

/-- A loop is a `forIn` over its range's counter values, after the test of its static bound, so
`vcgen` proves it with an invariant. -/
@[spec]
public theorem run_eq {α ρ β : Type} [Counter α] (range : Range α) (limit : Nat) (init : β)
    (body : α → β → Option (Step ρ β)) :
    run range limit init body =
      if Scalar.toNat range.hi - Scalar.toNat range.lo ≤ limit then
        forIn range.toList (none, init) (forStep body)
      else throw () := by
  simp only [run, Range.toList, forIn_forStep]
  rfl

/-- Sequence a loop's result with its continuation. Being a regular `@[spec]` definition rather
than the `Bind.bind` projection, `vcgen` unfolds it while kernel `whnf_core` stops here instead
of forcing `Loop.run` to unroll constant-bound loops in `denote_eq`. -/
@[spec, expose]
public def seq {α β : Type} (x : Option α) (k : α → Option β) : Option β :=
  bind x k

/-! ## The simulation of a Core loop -/

/-- How a Core state holds a loop's carried state: the cells it has for each carried state, and
its world. This is data that a proof builds for one loop. -/
public structure Frame (β : Type) where
  /-- the cells of a state that holds the carried state `s` -/
  cellsOf : β → List Val
  /-- the world of a state that holds the carried state `s`, which is the same for every `s` in a
  loop that calls no extern, and is part of the carried state in one that does -/
  worldOf : β → World

/-- A Core state holds the carried state `s`. -/
@[expose]
public def Frame.Holds {β : Type} (frame : Frame β) (s : β) (st : State) : Prop :=
  st.cells = frame.cellsOf s ∧ st.world = frame.worldOf s

/-- An iteration of the normal form that ends in `step` agrees with a Core iteration that ends in
`out`: the two end alike, with a Core state that holds the carried state and the encoding of the
returned value. -/
@[expose]
public def StepAgrees {ρ β : Type} [Data ρ] (frame : Frame β) : Step ρ β → Option Outcome → Prop
  | .next s, some ⟨.normal _, st⟩ => st.cells = frame.cellsOf s ∧ st.world = frame.worldOf s
  | .next s, some ⟨.cont, st⟩ => st.cells = frame.cellsOf s ∧ st.world = frame.worldOf s
  | .brk s, some ⟨.brk, st⟩ => st.cells = frame.cellsOf s ∧ st.world = frame.worldOf s
  | .ret v s, some ⟨.ret w, st⟩ =>
    w = Data.toVal v ∧ st.cells = frame.cellsOf s ∧ st.world = frame.worldOf s
  | _, _ => False

/-- A loop of the normal form that ends in `result` agrees with a Core loop that ends in `out`:
the Core loop finishes normally or returns the encoding of the returned value, with a state that
holds the carried state. -/
@[expose]
public def ExitAgrees {ρ β : Type} [Data ρ] (frame : Frame β) : Option ρ × β → Option Outcome → Prop
  | (none, s), out => ∃ st : State, out = some ⟨.normal .unit, st⟩ ∧ frame.Holds s st
  | (some v, s), out => ∃ st : State, out = some ⟨.ret (Data.toVal v), st⟩ ∧ frame.Holds s st

/-- Data of a normal-form loop body and its Core counterpart over counter bounds `lo`..`hi`.
This is data. -/
private structure IterSetup (ρ β : Type) where
  /-- how a Core state encodes the loop's carried state -/
  frame : Frame β
  /-- one normal-form iteration at counter value `i` -/
  nf : Nat → β → Option (Step ρ β)
  /-- one Core iteration at counter value `i` -/
  core : Nat → State → Option Outcome
  /-- inclusive lower counter bound -/
  lo : Nat
  /-- exclusive upper counter bound -/
  hi : Nat

/-- Every iteration from `setup.lo` up to `setup.hi` of a normal-form loop body agrees with the
Core body's from a state that holds the same carried state. This is the hypothesis of the
simulation, proved for each loop by evaluating both bodies. -/
def StepsAgree {ρ β : Type} [Data ρ] (setup : IterSetup ρ β) : Prop :=
  ∀ (i : Nat) (s : β) (st : State),
    setup.lo ≤ i →
      i < setup.hi →
      setup.frame.Holds s st →
      ∀ step, setup.nf i s = some step → StepAgrees setup.frame step (setup.core i st)

/-- **The loops agree.** When every iteration agrees, `count` iterations of the normal form from a
state that a Core state holds agree with `count` iterations of the Core body from it. The proof is
by induction on `count`, with a case for each way an iteration ends. -/
theorem iterate_agrees {ρ β : Type} [Data ρ] {setup : IterSetup ρ β} (steps : StepsAgree setup) :
    ∀ (count counter : Nat) (s : β) (st : State) (result : Option ρ × β),
      setup.lo ≤ counter →
        count ≤ setup.hi - counter →
        setup.frame.Holds s st →
        iterate setup.nf count counter s = some result →
        ExitAgrees setup.frame result (Exp.iterate setup.core count counter st) := by
  intro count
  induction count with
  | zero =>
    intro counter s st result _ _ hold h
    simp only [iterate, Option.some.injEq] at h
    subst h
    exact ⟨st, rfl, hold⟩
  | succ count ih =>
    intro counter s st result hlo hfit hold h
    simp only [iterate] at h
    -- the first iteration agrees; it goes on, by induction, or it ends the loop
    cases hnf : setup.nf counter s with
    | none => simp [hnf] at h
    | some step =>
      rw [hnf] at h
      have hstep := steps counter s st hlo (by omega) hold step hnf
      simp only [Exp.iterate]
      rcases hc : setup.core counter st with _ | ⟨sig, st'⟩
      · cases step <;> simp [hc, StepAgrees] at hstep
      · simp only [hc] at hstep ⊢
        cases step with
        | next s' =>
          cases sig with
          | normal _
          | cont => exact ih (counter + 1) s' st' result (by omega) (by omega) hstep h
          | brk
          | ret _ => simp [StepAgrees] at hstep
        | brk s' =>
          cases sig with
          | brk =>
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨st', rfl, hstep⟩
          | normal _
          | cont
          | ret _ => simp [StepAgrees] at hstep
        | ret v s' =>
          cases sig with
          | ret w =>
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨st', by rw [hstep.1], hstep.2⟩
          | normal _
          | cont
          | brk => simp [StepAgrees] at hstep

/-- A Core loop, but for its static bound, which is the normal form's, and what it is evaluated
against. This is data. -/
public structure CoreLoop where
  /-- what the loop is evaluated against -/
  ctx : Ctx
  /-- the counter's type -/
  ty : Core.Scalar
  /-- the lower bound -/
  lo : Atom
  /-- the upper bound -/
  hi : Atom
  /-- the body, whose counter is index 0 -/
  body : Exp

/-- A loop of the normal form: `Loop.run range limit init body`. This is data. -/
public structure NfLoop (α ρ β : Type) where
  /-- the counter values -/
  range : Range α
  /-- the static bound on the number of iterations -/
  limit : Nat
  /-- the carried state before the loop -/
  init : β
  /-- one iteration -/
  body : α → β → Option (Step ρ β)

/-- What the proof of a Core loop from the state `st` needs: its bounds evaluate to the normal
form's, every iteration agrees, and `st` holds the initial carried state. This is proof-only
evidence. -/
public structure Agrees {α ρ β : Type} [Counter α] [Data ρ] (core : CoreLoop) (st : State)
    (frame : Frame β) (nf : NfLoop α ρ β) : Prop where
  /-- the Core loop's lower bound is the normal form's -/
  evalLo : core.lo.evalScalar core.ctx.width st.cells core.ty = some (Scalar.toNat nf.range.lo)
  /-- the Core loop's upper bound is the normal form's -/
  evalHi : core.hi.evalScalar core.ctx.width st.cells core.ty = some (Scalar.toNat nf.range.hi)
  /-- each iteration of the normal form agrees with the Core body's for the same counter -/
  steps :
    ∀ (c : α) (s : β) (st' : State),
      Scalar.toNat nf.range.lo ≤ Scalar.toNat c →
        Scalar.toNat c < Scalar.toNat nf.range.hi →
        frame.Holds s st' →
        ∀ step,
          nf.body c s = some step →
            StepAgrees frame step
              ((core.body.eval core.ctx (st'.push (.scalar core.ty (Scalar.toNat c)))).map
                Outcome.pop)
  /-- the state before the loop holds the initial carried state -/
  init : frame.Holds nf.init st

/-- **A loop of the normal form agrees with its Core loop.** When the bounds, the iterations and
the initial state agree, the result of the normal form's loop and the outcome of the Core loop
agree. The counter value `i` of a Core iteration is the normal form's `Counter.ofNat i`, which
stands for `i` because it is below the upper bound, so `iterate_agrees` applies. -/
-- readability-allow: binders (public simulation theorem consumed by Millipede/Translate/Sound.lean)
public theorem eval_agrees {α ρ β : Type} [Counter α] [Data ρ] {core : CoreLoop} {st : State}
    {frame : Frame β} {nf : NfLoop α ρ β} {result : Option ρ × β} (agrees : Agrees core st frame nf)
    (h : run nf.range nf.limit nf.init nf.body = some result) :
    ExitAgrees frame result
      (Exp.eval core.ctx (.loop core.ty core.lo core.hi nf.limit core.body) st) := by
  simp only [run] at h
  split at h
  · rename_i hlimit
    simp only [Exp.eval, agrees.evalLo, agrees.evalHi, hlimit, ite_true]
    let setup : IterSetup ρ β :=
      { frame
        nf := fun i s => nf.body (Counter.ofNat i) s
        core := fun i st' =>
          (core.body.eval core.ctx (st'.push (.scalar core.ty i))).map Outcome.pop
        lo := Scalar.toNat nf.range.lo
        hi := Scalar.toNat nf.range.hi }
    refine
      iterate_agrees (setup := setup) ?_ _ _ nf.init _ result (Nat.le_refl _) (Nat.le_refl _)
        ⟨agrees.init.1, agrees.init.2⟩ h
    -- an iteration at counter value `i` is the normal form's at `Counter.ofNat i`
    intro i s st' hlo hlt hold step hstep
    have hc : Scalar.toNat (Counter.ofNat i : α) = i := Counter.toNat_ofNat i nf.range.hi hlt
    have hlo' : Scalar.toNat nf.range.lo ≤ Scalar.toNat (Counter.ofNat i : α) := by
      rw [hc]
      exact hlo
    have hlt' : Scalar.toNat (Counter.ofNat i : α) < Scalar.toNat nf.range.hi := by
      rw [hc]
      exact hlt
    have := agrees.steps (Counter.ofNat i) s st' hlo' hlt' hold step hstep
    rwa [hc] at this
  · simp at h

end Millipede.Loop

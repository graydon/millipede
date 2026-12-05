module

public import Millipede.Core.Stack
public import Millipede.Core.Wf
public import Millipede.Core.Safe

@[expose] public section

/-!
# Programs

A program has no global variables. It owns one value, the root, of type `p.State`, which lives in
the data block of the entry function `main` on the stack. `init` runs once and produces the root, and `step` then runs again and again, each
time with `&mut root`. In the value semantics a `mut` parameter is a lens, so `step` receives the
root's value and hands back its updated value, and its type is `Exp [] [State] State`. Every
container the program uses is a field of the root or lives in a frame.

Each step is a bounded term, so the step is the unit of cost accounting. A program's behaviour is
its trace of extern events, given by finite prefixes: `p.events oracle n` is the trace after `init`
and `n` steps. The trace stops growing once `exit` has been called, by `events_halted`. The
resources of a program are `stepCost`, the bound on the steps of one reactor step, and
`stackOwn frameModel`, the stack measure when every activation keeps its data in its own block, so
`main`'s block of `mainData` bytes holds the root.

## Theorem map

`run_halted` says that a step after `exit` leaves the world as it was, from
`Exp.denote_halted`, and `events_halted` extends it to every later step. `safe_of_total` makes a
program without partial operations `Safe`, from `Exp.safe_of_total`.
-/

namespace Millipede

/-- A reactor program, given by the root's type, `init`, and `step`, which takes `&mut root`. This
is data, which the compiler compiles. -/
structure Program where
  /-- the type of the root -/
  State : Ty
  /-- builds the root -/
  init : Exp [] [] State
  /-- one reactor step with `&mut root`, which takes the root's value and returns its updated
  value -/
  step : Exp [] [State] State

/-- The state of a reactor between steps, a root of type `State` and the world. This is data, which
`Program.run` returns. -/
structure RunState (State : Ty) where
  /-- the root -/
  root : State.carrier
  /-- the world, with the events so far and whether the program has exited -/
  world : World

/-- The run state of a root and a world, as `Exp.denote` returns them. -/
@[reducible] def RunState.ofPair {State : Ty} (pair : State.carrier × World) : RunState State :=
  ⟨pair.1, pair.2⟩

namespace Program

/-- The root and the world after `init` and `n` steps, under oracle `oracle`. -/
def run (p : Program) (oracle : Oracle) : Nat → RunState p.State
  | 0 => .ofPair (p.init.denote oracle .nil .nil World.init)
  | n + 1 =>
    let s := p.run oracle n
    .ofPair (p.step.denote oracle .nil (.cons s.root .nil) s.world)

/-- The event trace after `init` and `n` steps. -/
def events (p : Program) (oracle : Oracle) (n : Nat) : List Event := (p.run oracle n).world.events

/-- Whether the program has called `exit` by the end of reactor step `n`, where step 0 is
`init`. -/
def halted (p : Program) (oracle : Oracle) (n : Nat) : Bool := (p.run oracle n).world.halted

/-- How the step hands back the root: in place when every tail of it is the root's variable, and
otherwise by a copy. `init` builds the root in place. -/
def stepHb (p : Program) : Hb := if p.step.tailVar 0 then .whole 0 else .copy

/-- The static step bound for reactor step `k`, where step 0 is `init`. It does not depend on
`oracle`, which it takes only so that it has the shape of the other per-step statements. -/
def stepCost (p : Program) (k : Nat) (_ω : Oracle) (costModel : CostModel) : Nat :=
  match k with
  | 0 => p.init.cost costModel .nil .copy
  | _ + 1 => p.step.cost costModel .nil p.stepHb

/-- The steps that reactor step `k` actually takes in the instrumented semantics, where step 0 is
`init`. -/
def stepSteps (p : Program) (oracle : Oracle) (costModel : CostModel) : Nat → Nat
  | 0 => (p.init.exec oracle .nil costModel .nil .copy .nil World.init).steps
  | k + 1 => (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle k).root .nil) (p.run oracle k).world).steps

/-- A program is well formed when `init` passes the checker and `step` passes it with its
parameter a `mut` binder that it hands back, so that a linear root is moved into the result
exactly once. -/
def wf (p : Program) : Bool :=
  p.init.wf && checkBody p.step.check [BS.fresh .mut p.State.linear]

/-- The program's obligations hold on every run, for every oracle. -/
def Safe (p : Program) : Prop :=
  ∀ oracle : Oracle, p.init.safe oracle .nil .nil World.init ∧
    ∀ n, p.step.safe oracle .nil (.cons (p.run oracle n).root .nil) (p.run oracle n).world

/-- A program without partial operations is `Safe`. -/
theorem safe_of_total (p : Program) (hi : p.init.total = true) (hs : p.step.total = true) :
    p.Safe :=
  fun oracle => ⟨Exp.safe_of_total oracle _ hi _ _, fun _ => Exp.safe_of_total oracle _ hs _ _⟩

/-- The bytes of `main`'s own block: the root, and the larger of `init`'s own data and `step`'s
own data above a temporary of the root's size. The temporary is charged even for a step that hands
back its root in place, so the measure does not depend on how the compiler runs a step. -/
def mainData (p : Program) : Nat :=
  p.State.size + max p.init.ownData (p.State.size + p.step.ownData)

/-- The stack bound of a program when every activation keeps its data in its own stack block: the
main frame, which holds the slots of the larger of `init` and `step`, `main`'s block rounded up to
whole words, and the deepest chain of calls, each callee charged its frame and its block. -/
def stackOwn (p : Program) (frameModel : FrameModel) : Nat :=
  frameModel.frame (frameWords (max p.init.slotWords p.step.slotWords)) + 8 * ((p.mainData + 7) / 8) +
    max (p.init.ownStackBytes frameModel) (p.step.ownStackBytes frameModel)

/-- The C functions that the program calls, each once, with what the program assumes about it. -/
def cExts (p : Program) : List (String × CExt) := (p.init.cExts ++ p.step.cExts).eraseDups

/-- After `exit`, a step changes nothing. -/
theorem run_halted (p : Program) (oracle : Oracle) (n : Nat) (h : p.halted oracle n = true) :
    (p.run oracle (n + 1)).world = (p.run oracle n).world :=
  Exp.denote_halted oracle FEnv.halts_nil _ _ _ h

/-- `exit` ends the trace, since once halted the program stays halted and its trace is final. -/
theorem events_halted (p : Program) (oracle : Oracle) (n : Nat) (h : p.halted oracle n = true) :
    ∀ k, (p.run oracle (n + k)).world = (p.run oracle n).world := by
  intro k
  induction k <;> grind [halted, run_halted]

end Program

end Millipede

module

public import Millipede.Tests.E2EPrograms
meta import Millipede.Tests.E2EPrograms

/-!
# Running the programs of the end-to-end test on a machine model

The tests of the targets other than x86-64 run each program of `Tests.E2E.programs` on their
machine model and compare the run with the source reactor's. `runMachine` runs any machine given
by its step function and the readings a test needs, and `machineAgrees` judges a run: it ends
with the events of the source reactor, keeps the stack pointer within the link's stack bound and
the instructions within the step bound.
-/

@[expose] public section

namespace Millipede.Tests.MachineRun

open Millipede.Tests.E2E

/-- What a test needs of a machine model: one step, and the stack pointer, events and exit status
of a state. This is data. -/
structure Machine (State : Type) where
  /-- one step, or `none` when the machine is stuck or has ended -/
  step : State → Option State
  /-- the stack pointer of a state -/
  sp : State → Nat
  /-- the events of the run so far -/
  world : State → World
  /-- the exit status, once the process has ended -/
  exitStatus : State → Option Nat

/-- What a run of the machine model shows: the events, the exit status, the least stack pointer
seen and the instructions run. This is data. -/
structure Run where
  /-- the events of the run -/
  events : List Event
  /-- the exit status, once the process has ended -/
  exitStatus : Option Nat
  /-- the least value the stack pointer held -/
  lowestSp : Nat
  /-- the number of instructions the machine ran -/
  steps : Nat
  deriving DecidableEq, Repr

/-- Run the machine for at most `fuel` steps from `state`, tracking the least stack pointer and
counting the steps after `taken`. -/
def runMachine {State : Type} (machine : Machine State) : Nat → State → Nat → Nat → Run
  | 0, state, lowest, taken => ⟨machine.world state, machine.exitStatus state, lowest, taken⟩
  | fuel + 1, state, lowest, taken =>
    let lowest : Nat := min lowest (machine.sp state)
    match machine.step state with
    | some next => runMachine machine fuel next lowest (taken + 1)
    | none => ⟨machine.world state, machine.exitStatus state, lowest, taken⟩

/-- Whether a machine model's run of a program agrees with the source reactor's: the same
events, the process ended, the stack pointer stayed within the stack bound, and the instructions
within the step bound for each call of `init` or `step`. -/
def machineAgrees (program : TestProgram) (machineRun : Option (Run × Link.Build)) : Bool :=
  match machineRun, runFromStart program, Link.Reactor.start .w64 program.entry with
  | some (run, built), some (events, true), some start =>
    match built.stackBound, built.stepBound with
    | some stack, some step =>
      run.events == events && run.exitStatus.isSome &&
        loadConfig.stackTop - stack ≤ run.lowestSp &&
        run.steps ≤ reactorCalls program 10 start * step
    | _, _ => false
  | _, _, _ => false

end Millipede.Tests.MachineRun

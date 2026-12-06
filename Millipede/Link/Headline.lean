module

public import Millipede.Link.Program

/-!
# The headline theorem

The headline theorem says that the executable Millipede builds for a program behaves as the
program does. It is stated about the bytes that `build` gives, run on the target's machine model
from the state the target's loader model gives for them, for every oracle and every way the
loader may start the program. When the source reactor never gets stuck, which the proofs of the
program's obligations establish, the machine's run has four properties.

- It never gets stuck, so it never faults, never meets bytes it cannot decode and never makes a
  system call the model does not support.
- Its finite trace prefixes are exactly the source reactor's.
- Its stack pointer stays within the stack bound the build computes, below where it starts.
- Its first `n` calls of `init` and `step` take at most `n` times the build's step bound in
  instructions.

`Headline.Holds` is these four properties of one run and `Headline.Statement` the claim that
they hold for every program a target builds. `Millipede.Link.Compose` proves the claim from the
claims of the passes.
-/

@[expose] public section

namespace Millipede.Link

open Sim

/-- The four properties of the headline theorem for one run, of the machine semantics `machine`
from `start` against the source reactor `source` from `sourceStart`. This is proof-only
evidence. -/
structure Headline.Holds (source machine : Semantics) (sourceStart : source.State)
    (start : machine.State) (stackPointer : machine.State → Nat) (stackTop : Nat)
    (stackBound stepBound : Option Nat) : Prop where
  /-- the machine never gets stuck -/
  safe : machine.Safe start
  /-- the machine's trace prefixes are the source's -/
  traces : ∀ trace : List Event,
    source.PrefixTraces sourceStart trace ↔ machine.PrefixTraces start trace
  /-- the stack pointer stays within the stack bound below the top of the stack -/
  stack : ∀ bound : Nat, stackBound = some bound →
    ∀ (steps : Nat) (trace : List Event) (state : machine.State),
      machine.StarN steps start trace state →
        stackTop - bound ≤ stackPointer state ∧ stackPointer state ≤ stackTop
  /-- each call of `init` or `step` costs at most the step bound in instructions: a source run
  of `n` reactor steps is matched by a machine run of at most `n * bound` instructions with the
  same trace -/
  steps : ∀ bound : Nat, stepBound = some bound →
    ∀ (trace : List Event) (last : source.State) (total : Nat),
      ForwardSim.CostRun source (fun _ => bound) sourceStart trace last total →
        ∃ (instructions : Nat) (state : machine.State),
          machine.StarN instructions start trace state ∧ instructions ≤ total

/-- The assumptions of the headline theorem about one run: the program is built, the reactor
has its starting state and never gets stuck from it, the loader loads the executable, and the
loader's stack region holds the stack bound. This is proof-only evidence. -/
structure Headline.Assumptions (target : Target) (program : Program) (built : Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Reactor.State) : Prop where
  /-- the program is built -/
  builds : build target.toolchain program = .ok built
  /-- the reactor starts in `sourceStart` -/
  starts : Reactor.start target.toolchain.width program = some sourceStart
  /-- the reactor never gets stuck, which the proofs of the program's obligations give -/
  safe : (Reactor.semantics target.toolchain.width oracle target.toolchain.exits program).Safe
    sourceStart
  /-- the loader loads the executable -/
  loads : target.toolchain.objectFormat.load config built.executable = .ok loaded
  /-- the loader's stack region holds the stack bound, when there is one -/
  stackFits : ∀ bound : Nat, built.stackBound = some bound → bound ≤ config.stackSize

/-- The headline theorem: for every program a target builds, every oracle and every way the
loader starts the executable, the machine's run from the loaded state has the four properties of
`Headline.Holds` against the source reactor. -/
def Headline.Statement (target : Target) : Prop :=
  ∀ (program : Program) (built : Build) (oracle : Oracle) (config : Loader.LoadConfig)
    (loaded : Loader.Loaded) (sourceStart : Reactor.State),
    Headline.Assumptions target program built oracle config loaded sourceStart →
      Headline.Holds
        (Reactor.semantics target.toolchain.width oracle target.toolchain.exits program)
        (target.machine.semantics oracle loaded) sourceStart
        (target.machine.start oracle loaded) (target.machine.stackPointer oracle loaded)
        config.stackTop built.stackBound built.stepBound

end Millipede.Link

module

public import Millipede.Link.Headline

/-!
# Composing the headline theorem

`Compose.headline` proves the headline theorem of a target from three claims about it. The first
is that the passes together give a simulation of the source reactor by the machine, which
starts matched and answers each reactor step within the step bound. The second is that the
machine keeps an invariant that holds the stack pointer within the stack bound. The third is
that the machine is deterministic, which `X64.machineSemantics_deterministic` proves for x86-64,
so `Compose.x64_headline` needs only the first two.

The four properties then follow from the theorems of `Millipede.Link.Simulation`: safety from
`ForwardSim.safe`, the trace prefixes from `ForwardSim.prefixTraces_iff`, the step bound from
`ForwardSim.BoundedBy.costRun`, and the stack bound from `Semantics.Invariant.holds`.

The first two claims are open, as `Pending.ReactorSim.Statement` and `Pending.Stack.Statement`.
Each will be proved from the claims of the passes and of the linker and loader, composed function
by function and module by module.
-/

@[expose] public section

namespace Millipede.Link

open Sim

/-- An invariant of a semantics from `start`: a property of states that holds at `start` and is
kept by every step. This is proof-only evidence. -/
structure Semantics.Invariant (sem : Semantics) (start : sem.State) (holds : sem.State → Prop) :
    Prop where
  /-- the property holds at the start -/
  atStart : holds start
  /-- each step keeps the property -/
  keeps : ∀ {state next : sem.State} {events : List Event},
    holds state → sem.Step state events next → holds next

/-- An invariant holds at every state a run from the start reaches. -/
theorem Semantics.Invariant.holds_of_starN {sem : Semantics} {start : sem.State}
    {holds : sem.State → Prop} (invariant : Semantics.Invariant sem start holds)
    {steps : Nat} {first last : sem.State} {trace : List Event} (atFirst : holds first)
    (run : sem.StarN steps first trace last) : holds last := by
  induction run with
  | refl => exact atFirst
  | step head _ ih => exact ih (invariant.keeps atFirst head)

/-- The source reactor's semantics for a target, program and oracle. -/
abbrev sourceSemantics (target : Target) (program : Program) (oracle : Oracle) : Semantics :=
  Reactor.semantics target.toolchain.width oracle target.toolchain.exits program

/-- The claim that the passes together simulate the source reactor by the machine: for every
run the headline is about, a simulation of the reactor by the machine matches the reactor's start
with the machine's, and answers each reactor step within the step bound when there is one. -/
def Pending.ReactorSim.Statement (target : Target) : Prop :=
  ∀ (program : Program) (built : Build) (oracle : Oracle) (config : Loader.LoadConfig)
    (loaded : Loader.Loaded) (sourceStart : Reactor.State),
    Headline.Assumptions target program built oracle config loaded sourceStart →
      ∃ (sim : ForwardSim (sourceSemantics target program oracle)
          (target.machine.semantics oracle loaded)) (index : sim.Index),
        sim.Match index sourceStart (target.machine.start oracle loaded) ∧
          ∀ bound : Nat, built.stepBound = some bound → sim.BoundedBy fun _ => bound

/-- The claim that the machine keeps its stack pointer within the stack bound: for every run the
headline is about with a stack bound, the machine has an invariant from its start under which
the stack pointer lies within the bound below the top of the stack. -/
def Pending.Stack.Statement (target : Target) : Prop :=
  ∀ (program : Program) (built : Build) (oracle : Oracle) (config : Loader.LoadConfig)
    (loaded : Loader.Loaded) (sourceStart : Reactor.State) (bound : Nat),
    Headline.Assumptions target program built oracle config loaded sourceStart →
      built.stackBound = some bound →
      ∃ holds : (target.machine.semantics oracle loaded).State → Prop,
        Semantics.Invariant (target.machine.semantics oracle loaded)
          (target.machine.start oracle loaded) holds ∧
        ∀ state, holds state →
          config.stackTop - bound ≤ target.machine.stackPointer oracle loaded state ∧
            target.machine.stackPointer oracle loaded state ≤ config.stackTop

/-- The headline theorem of a target follows from the simulation of the reactor by its machine,
the invariant that bounds its stack, and the determinism of its machine. -/
theorem Compose.headline (target : Target) (reactorSim : Pending.ReactorSim.Statement target)
    (stack : Pending.Stack.Statement target)
    (deterministic : ∀ (oracle : Oracle) (loaded : Loader.Loaded),
      (target.machine.semantics oracle loaded).Deterministic) :
    Headline.Statement target := by
  intro program built oracle config loaded sourceStart assumptions
  obtain ⟨sim, index, matched, bounded⟩ :=
    reactorSim program built oracle config loaded sourceStart assumptions
  refine ⟨sim.safe (deterministic oracle loaded) matched assumptions.safe,
    sim.prefixTraces_iff (deterministic oracle loaded) matched assumptions.safe, ?_, ?_⟩
  · -- the invariant holds at every reachable state, and it bounds the stack pointer
    intro bound hasBound steps trace state run
    obtain ⟨holds, invariant, inBounds⟩ :=
      stack program built oracle config loaded sourceStart bound assumptions hasBound
    exact inBounds state (invariant.holds_of_starN invariant.atStart run)
  · -- a costed source run is answered by a machine run of at most its cost
    intro bound hasBound trace last total costRun
    obtain ⟨_, instructions, state, run, -, fewer⟩ :=
      ForwardSim.BoundedBy.costRun (bounded bound hasBound) matched costRun
    exact ⟨instructions, state, run, fewer⟩

/-- The headline theorem of x86-64 Linux follows from the simulation of the reactor by the
machine and the invariant that bounds its stack, because the machine is deterministic. -/
theorem Compose.x64_headline (reactorSim : Pending.ReactorSim.Statement X64.linux)
    (stack : Pending.Stack.Statement X64.linux) : Headline.Statement X64.linux :=
  Compose.headline X64.linux reactorSim stack X64.machineSemantics_deterministic

end Millipede.Link

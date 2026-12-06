module

public import Millipede.Link.Headline
public import Millipede.Compile.LinearizeCorrect
public import Millipede.Target.X64.SelectCorrect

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

`flat_realises` is the composition of one function's passes below `lower`: the machine code of a
Flat function realises the function's Flat meaning, when its callees realise theirs. It joins
`Linearize.correct`, `Backend.runFn_sound` and `X64.Select.Statement`.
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

/-! ## The passes of one function from Flat to the machine -/

/-- How one Flat function was compiled to machine code and placed: the backend's passes accept
its linearized form, selection and the assembler accept the result, and the patched bytes are a
piece of the loaded code at the placement's address. This is proof-only evidence, the facts the build and
the loader establish for one part. -/
structure FlatCompiled (flatFn : Flat.Fn) (allocated : Lin.Fn (Lin.Loc X64.Reg))
    (env : X64.MachEnv) (placement : X64.Placement) : Prop where
  /-- the branch pass, register allocation and their checkers accept the linearized function -/
  backend : Backend.runFn (Linearize.fn flatFn) = .ok allocated
  /-- selection and the assembler accept the allocated function, and its calls are patched -/
  emitted : ∃ (instrs : List X64.Instr) (asm : X64.AsmOut) (bytes : List UInt8),
    X64.select allocated = .ok instrs ∧ X64.assemble instrs = .ok asm ∧
      X64.patchedBytes placement asm = some bytes ∧ ⟨placement.codeBase, bytes⟩ ∈ placement.code

/-- The meaning a Flat function gives a call from `rsp` on the machine memory `machMem`, with its
data block where the frame of the allocated function `allocated` puts it, holding the machine's
bytes there: the function returns `out`, its run adding the block's region at entry and removing
it at return. -/
def flatMeaning (ctx : Flat.Ctx 64) (flatFn : Flat.Fn) (allocated : Lin.Fn (Lin.Loc X64.Reg))
    (rsp : BitVec 64) (machMem : Memory) (world : World) (args : List (BitVec 64))
    (linMem : Memory) (outcome : CallOutcome 64) : Prop :=
  let frame : X64.Frame := X64.Frame.ofFn allocated
  let dataAddr : Nat := X64.dataAddrAt frame rsp
  ∃ (fuel : Nat) (out : Flat.Returned 64),
    flatFn.run ctx fuel dataAddr world args
        (X64.withMachineBlock linMem machMem dataAddr frame.dataBytes) =
      .returned out ∧
    outcome = out.outcome

/-- Realisation holds for any meaning that gives fewer outcomes. -/
theorem realises_mono {env : X64.MachEnv} {code : List X64.CodePiece} {addr need : Nat}
    {weaker stronger :
      BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop}
    (sub : ∀ rsp machMem world args mem outcome, weaker rsp machMem world args mem outcome →
      stronger rsp machMem world args mem outcome)
    (realises : X64.Realises env code addr need stronger) : X64.Realises env code addr need weaker :=
  fun entry rsp retAddr args linMem hidden outcome codeIn entryOk view defined holds =>
    realises entry rsp retAddr args linMem hidden outcome codeIn entryOk view defined
      (sub rsp entry.mem entry.world args linMem outcome holds)

/-- The machine code of a compiled Flat function realises the function's Flat meaning, when the
symbols it calls realise theirs. Linearize keeps every return, by `Linearize.correct`; the
backend's passes keep it under the setting in which calls destroy the caller-saved registers, by
`Backend.runFn_sound`; and selection gives code that realises the allocated function's Lin
meaning, by `Select.Statement`. -/
theorem flat_realises (select : X64.Select.Statement) {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc X64.Reg)} {env : X64.MachEnv} {placement : X64.Placement}
    {calls : CallEnv 64} (compiled : FlatCompiled flatFn allocated env placement)
    (callees : X64.CalleesRealise env placement calls) :
    X64.Realises env placement.code placement.codeBase (X64.stackNeed placement allocated)
      (flatMeaning { env := calls, oracle := env.oracle, syscalls := env.syscalls } flatFn
        allocated) := by
  obtain ⟨instrs, asm, bytes, selected, assembled, patched, placed⟩ := compiled.emitted
  apply realises_mono _ (select allocated instrs asm env placement bytes calls selected assembled
    patched placed callees)
  -- a Flat return is a Lin return of the linearized function, and then of the allocated one
  rintro rsp machMem world args linMem outcome ⟨fuel, out, ran, rfl⟩
  refine ⟨fun _ _ => 0, out, ?_, rfl⟩
  exact Backend.runFn_sound (by decide) compiled.backend
    { oracle := rfl, syscalls := rfl, calls := rfl, dataAddr := rfl, srcKeeps := fun _ => rfl,
      dstClobbers := fun _ clobbers => clobbers }
    (Linearize.correct 64 _ flatFn fuel _ world args _ out ran)

end Millipede.Link

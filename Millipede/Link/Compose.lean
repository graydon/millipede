module

public import Millipede.Link.Headline
public import Millipede.Compile.LinearizeCorrect
public import Millipede.Link.Target

/-!
# Composing the headline theorem

`Compose.headline` proves the headline theorem of a target from two facts about it. The first,
`ReactorSim`, is that the machine simulates the source reactor: the simulation starts matched,
answers each reactor step within the step bound, and keeps the stack pointer within the stack
bound at every matched state and along every answer. The second is that the machine is
deterministic, which `LinkTarget.semantics_deterministic` proves for every target whose machine is a
step function.

The four properties then follow from the theorems of `Millipede.Link.Simulation`: safety from
`ForwardSim.safe`, the trace prefixes from `ForwardSim.prefixTraces_iff`, the step bound from
`ForwardSim.BoundedBy.costRun`, and the stack bound from `ForwardSim.KeepsAlong.holds`.

For a `LinkTarget`, `Millipede.Link.reactorCode_holds` proves `ReactorCode.Holds` from the claims of
the passes, a target's own proof gives `ReactorSim` from it, and `Millipede.Link.Compose.link_headline`
joins the two. For a Linux target the proof is `Millipede.Link.reactorSim`, from the target's
`ReactorRun`, and `Millipede.Link.Compose.x64_headline` is the theorem for x86-64.

`flat_realises` is the composition of one function's passes below `lower`: the machine code of a
Flat function realises the function's Flat meaning, when its callees realise theirs. It joins
`Linearize.correct`, `Backend.runFn_sound` and the target's `SelectCorrect`.
-/

@[expose] public section

namespace Millipede.Link

open Sim

/-- The machine of a target whose machine is a step function is deterministic: the step is a
function, the events of a step are the part of the world it appends, and an ended process takes no
step. -/
theorem LinkTarget.semantics_deterministic {L : LinkTarget}
    (proved : L.Facts) (oracle : Oracle) (loaded : Loader.Loaded) : (L.semantics oracle loaded).Deterministic where
  step := by
    intro state next₁ next₂ events₁ events₂ ⟨step₁, world₁⟩ ⟨step₂, world₂⟩
    have same : next₁ = next₂ := Option.some.inj (step₁.symm.trans step₂)
    subst same
    exact ⟨List.append_cancel_left (world₁.symm.trans world₂), rfl⟩
  haltedNoStep := by
    intro state next events halted ⟨stepped, _⟩
    simp [proved.ended _ _ halted] at stepped

/-- Whether a machine state's stack pointer lies within `bound` bytes below the top of the
stack. -/
def StackWithin (target : Target) (oracle : Oracle) (loaded : Loader.Loaded) (stackTop bound : Nat)
    (state : (target.machine.semantics oracle loaded).State) : Prop :=
  stackTop - bound ≤ target.machine.stackPointer oracle loaded state ∧
    target.machine.stackPointer oracle loaded state ≤ stackTop

/-- The machine of a target simulates the source reactor: for every run the headline is about, a
simulation of the reactor by the machine matches the reactor's start with the machine's, answers
each reactor step within the step bound when there is one, and keeps the stack pointer within the
stack bound when there is one, at every matched state and along every answer. -/
def ReactorSim (target : Target) : Prop :=
  ∀ (meaning : Oracle → Core.Env) (units : List CompiledUnit) (entry : ProgramEntry)
    (built : Build) (oracle : Oracle) (config : Loader.LoadConfig)
    (loaded : Loader.Loaded) (sourceStart : Reactor.State),
    Headline.Assumptions target meaning units entry built oracle config loaded sourceStart →
      ∃ (sim : ForwardSim (sourceReactor target meaning entry oracle)
          (target.machine.semantics oracle loaded)) (index : sim.Index),
        sim.Match index sourceStart (target.machine.start oracle loaded) ∧
          (∀ bound : Nat, built.stepBound = some bound → sim.BoundedBy fun _ => bound) ∧
          ∀ bound : Nat, built.stackBound = some bound →
            (∀ {index : sim.Index} {source} {state}, sim.Match index source state →
              StackWithin target oracle loaded config.stackTop bound state) ∧
            sim.KeepsAlong (StackWithin target oracle loaded config.stackTop bound)

/-- The headline theorem of a target follows from the simulation of the reactor by its machine
and the determinism of its machine. Safety, the trace prefixes and the step bound follow from the
simulation by `ForwardSim.safe`, `ForwardSim.prefixTraces_iff` and `ForwardSim.BoundedBy.costRun`,
and the stack bound by `ForwardSim.KeepsAlong.holds`. -/
theorem Compose.headline (target : Target) (reactorSim : ReactorSim target)
    (deterministic : ∀ (oracle : Oracle) (loaded : Loader.Loaded),
      (target.machine.semantics oracle loaded).Deterministic) :
    Headline.Statement target := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  obtain ⟨sim, index, matched, bounded, stack⟩ :=
    reactorSim meaning units entry built oracle config loaded sourceStart assumptions
  refine ⟨sim.safe (deterministic oracle loaded) matched assumptions.safe,
    sim.prefixTraces_iff (deterministic oracle loaded) matched assumptions.safe, ?_, ?_⟩
  · -- the stack bound holds at matched states and along answers, so at every reachable state
    intro bound hasBound steps trace state run
    obtain ⟨atMatched, keeps⟩ := stack bound hasBound
    exact ForwardSim.KeepsAlong.holds keeps (deterministic oracle loaded) atMatched steps index
      matched assumptions.safe run
  · -- a costed source run is answered by a machine run of at most its cost
    intro bound hasBound trace last total costRun
    obtain ⟨_, instructions, state, run, -, fewer⟩ :=
      ForwardSim.BoundedBy.costRun (bounded bound hasBound) matched costRun
    exact ⟨instructions, state, run, fewer⟩

/-! ## The passes of one function from Flat to the machine -/

/-- How one Flat function was compiled to machine code and placed: the backend's passes accept
its linearized form, selection and the assembler accept the result, and the patched bytes, placed
at an address the code's alignment divides, are a piece of the loaded code at the placement's
address. This is proof-only evidence, the facts the build and the loader establish for one part. -/
structure FlatCompiled {L : LinkTarget} (flatFn : Flat.Fn) (allocated : Lin.Fn (Lin.Loc L.Reg))
    (env : L.Env) (placement : Backend.Placement) : Prop where
  /-- the branch pass, register allocation and their checkers accept the linearized function -/
  backend : Backend.runFn L.kit.conv (Linearize.fn flatFn) = .ok allocated
  /-- selection and the assembler accept the allocated function, and its calls are patched -/
  emitted : ∃ (instrs : List L.Instr) (asm : Backend.AsmOut) (bytes : List UInt8),
    L.kit.select allocated = .ok instrs ∧ L.assemble instrs = .ok asm ∧
      placement.codeBase % L.codeAlign = 0 ∧ L.patch placement asm = some bytes ∧
      ⟨placement.codeBase, bytes⟩ ∈ placement.code

/-- The meaning a Flat function gives a call from `sp` on the machine memory `machMem`, with its
data block where the frame of the allocated function `allocated` puts it, holding the machine's
bytes there: the function returns `out`, its run adding the block's region at entry and removing
it at return. -/
def flatMeaning (L : LinkTarget) (ctx : Flat.Ctx 64) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc L.Reg)) (sp : BitVec 64) (machMem : Memory) (world : World)
    (args : List (BitVec 64)) (linMem : Memory) (outcome : CallOutcome 64) : Prop :=
  let frame : Backend.Frame L.Reg := L.frameOf allocated
  let dataAddr : Nat := L.dataAddrAt frame sp
  ∃ (fuel : Nat) (out : Flat.Returned 64),
    flatFn.run ctx fuel dataAddr world args
        (Backend.withMachineBlock linMem machMem dataAddr frame.dataBytes) =
      .returned out ∧
    outcome = out.outcome

/-- Realisation holds for any meaning that gives fewer outcomes. -/
theorem realises_mono {L : LinkTarget} {env : L.Env} {code : List Backend.CodePiece}
    {addr need : Nat}
    {weaker stronger :
      BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop}
    (sub : ∀ sp machMem world args mem outcome, weaker sp machMem world args mem outcome →
      stronger sp machMem world args mem outcome)
    (realises : L.Realises env code addr need stronger) : L.Realises env code addr need weaker :=
  fun entry sp retAddr args linMem hidden outcome codeIn entryOk view defined holds =>
    realises entry sp retAddr args linMem hidden outcome codeIn entryOk view defined
      (sub sp (L.mem entry) (L.world entry) args linMem outcome holds)

/-- The machine code of a compiled Flat function realises the function's Flat meaning, when the
symbols it calls realise theirs. Linearize keeps every return, by `Linearize.correct`; the
backend's passes keep it under the setting in which calls destroy the caller-saved registers, by
`Backend.runFn_sound`; and selection gives code that realises the allocated function's Lin
meaning, by the target's `SelectCorrect`. -/
theorem flat_realises {L : LinkTarget} (proved : L.Facts) {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    {calls : CallEnv 64} (compiled : FlatCompiled flatFn allocated env placement)
    (callees : L.CalleesRealise env placement calls (Backend.callSyms allocated.code)
      allocated.cHidden) :
    L.Realises env placement.code placement.codeBase (L.stackNeed placement allocated)
      (flatMeaning L { env := calls, oracle := L.oracle env, syscalls := L.syscalls env } flatFn
        allocated) := by
  obtain ⟨instrs, asm, bytes, selected, assembled, aligned, patched, placed⟩ := compiled.emitted
  apply realises_mono _ (proved.select allocated instrs asm env placement bytes calls selected assembled
    aligned patched placed callees)
  -- a Flat return is a Lin return of the linearized function, and then of the allocated one
  rintro sp machMem world args linMem outcome ⟨fuel, out, ran, rfl⟩
  refine ⟨fun _ _ => 0, out, ?_, rfl⟩
  exact Backend.runFn_sound (by decide) ⟨_, _, compiled.backend⟩
    ⟨_, _, { oracle := rfl, syscalls := rfl, calls := rfl, dataAddr := rfl,
             srcKeeps := fun _ => rfl, dstClobbers := fun _ clobbers => clobbers }⟩
    ⟨args, _, world⟩ out (Linearize.correct 64 ⟨_, _, ⟨args, _, world⟩⟩ flatFn fuel out ran)

end Millipede.Link

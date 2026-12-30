module

public import Millipede.Link.Headline
public import Millipede.Compile.LinearizeCorrect
public import Millipede.Link.Target
public import Millipede.Link.Service
import Millipede.Object.LinkProofs

/-!
# Composing the headline theorem

`Compose.holds` proves the four properties of the headline theorem for one run from two facts
about it. The first, `BoundedSim`, is that the machine simulates the source reactor: the simulation
starts matched, answers each reactor step within the step bound, and keeps the stack pointer within
the stack bound at every matched state and along every answer. The second is that the machine is
deterministic, which `LinkTarget.semantics_deterministic` proves for every target whose machine is a
step function. The four properties then follow from the theorems of `Millipede.Link.Simulation`.

For a `LinkTarget`, `Millipede.Link.reactorCode_holds` proves `ReactorCode.Holds` from the claims of
the passes, a target's own proof gives `ReactorSim` from it, and `Millipede.Link.Compose.link_run`
joins the two for every run, with or without C functions. For a Linux target the proof of
`ReactorSim` is `Millipede.Link.reactorSim`, from the target's `ReactorRun`, and
`Millipede.Link.Compose.x64_headline` is the theorem for x86-64, and
`Millipede.Link.Compose.x64_cheadline` its form for programs that call C, which
`Millipede.Link.Compose.a64_cheadline` and `Millipede.Link.Compose.rv64_cheadline` give for AArch64
and RISC-V 64.

`flat_realises` is the composition of one function's passes below `lower`: the machine code of a
Flat function realises the function's Flat meaning, when its callees realise theirs. It joins
`Linearize.correct`, `Backend.runFn_sound` and the target's `SelectCorrect`.
-/

namespace Millipede.Link

open Sim

/-- A machine of a Linux target is deterministic, whatever it runs against: the step is a
function, the events of a step are the part of the world it appends, and an ended process takes no
step. -/
public theorem LinkTarget.semantics_deterministic {L : LinkTarget} (proved : L.Facts)
    (env : L.Env) : (L.semanticsOn env).Deterministic
    where
  step := by
    intro state next₁ next₂ events₁ events₂ ⟨step₁, world₁⟩ ⟨step₂, world₂⟩
    have same : next₁ = next₂ := Option.some.inj (step₁.symm.trans step₂)
    subst same
    exact ⟨List.append_cancel_left (world₁.symm.trans world₂), rfl⟩
  haltedNoStep := by
    intro state next events halted ⟨stepped, _⟩
    simp [proved.ended _ _ halted] at stepped

/-- Whether a stack pointer lies within `bound` bytes below the top of the stack. -/
@[expose]
public def StackWithin (stackTop bound sp : Nat) : Prop :=
  stackTop - bound ≤ sp ∧ sp ≤ stackTop

/-- A simulation of the source `source` by the machine `machine` that keeps the headline's bounds:
it matches the source's start with the machine's, answers each source step within the step bound
when there is one, and keeps the stack pointer within the stack bound when there is one, at every
matched state and along every answer. This is proof-only evidence. -/
@[expose]
public def BoundedSim (source machine : Semantics) (sourceStart : source.State)
    (start : machine.State) (stackPointer : machine.State → Nat) (stackTop : Nat)
    (stackBound stepBound : Option Nat) : Prop :=
  ∃ (sim : ForwardSim source machine) (index : sim.Index),
    sim.Match index sourceStart start ∧
      (∀ bound : Nat, stepBound = some bound → sim.BoundedBy fun _ => bound) ∧
      ∀ bound : Nat,
        stackBound = some bound →
          (∀ {index : sim.Index} {source} {state},
              sim.Match index source state → StackWithin stackTop bound (stackPointer state)) ∧
            sim.KeepsAlong fun state => StackWithin stackTop bound (stackPointer state)

/-- The source and machine semantics, starting states, stack layout, and optional resource bounds
for one run checked by the headline theorem. This is data. -/
public structure RunSpec where
  /-- the source semantics -/
  source : Semantics
  /-- the target machine semantics -/
  machine : Semantics
  /-- the starting source state -/
  sourceStart : source.State
  /-- the starting machine state -/
  start : machine.State
  /-- reads the stack pointer from a machine state -/
  stackPointer : machine.State → Nat
  /-- the top of the stack -/
  stackTop : Nat
  /-- optional upper bound on stack usage in bytes -/
  stackBound : Option Nat
  /-- optional upper bound on steps per source step -/
  stepBound : Option Nat

/-- The four properties of a run follow from a bounded simulation. When the machine is
deterministic and the source never gets stuck, safety and the trace prefixes follow from the
simulation by `ForwardSim.safe` and `ForwardSim.prefixTraces_iff`, the step bound by
`ForwardSim.BoundedBy.costRun`, and the stack bound by `ForwardSim.KeepsAlong.holds`. -/
public theorem Compose.holds (spec : RunSpec)
    (simulated :
      BoundedSim spec.source spec.machine spec.sourceStart spec.start spec.stackPointer
        spec.stackTop spec.stackBound spec.stepBound)
    (deterministic : spec.machine.Deterministic) (safe : spec.source.Safe spec.sourceStart) :
    Headline.Holds spec.source spec.machine spec.sourceStart spec.start spec.stackPointer
      spec.stackTop spec.stackBound spec.stepBound := by
  obtain ⟨sim, index, simFacts⟩ := simulated
  obtain ⟨matched, bounded, stack⟩ := simFacts
  refine
    ⟨sim.safe deterministic matched safe, sim.prefixTraces_iff deterministic matched safe, ?_, ?_⟩
  · -- the stack bound holds at matched states and along answers, so at every reachable state
    intro bound hasBound steps trace state run
    obtain ⟨atMatched, keeps⟩ := stack bound hasBound
    exact ForwardSim.KeepsAlong.holds keeps deterministic atMatched steps index matched safe run
  · -- a costed source run is answered by a machine run of at most its cost
    intro bound hasBound trace last total costRun
    obtain ⟨result, answered⟩ :=
      ForwardSim.BoundedBy.costRun (bounded bound hasBound)
        ⟨index, spec.sourceStart, last, spec.start, trace, total, matched, costRun⟩
    exact ⟨result.steps, result.state, answered.run, answered.within⟩

/-! ## The passes of one function from Flat to the machine -/

/-- How one Flat function was compiled to machine code and placed: any OS service-call lowering,
the backend's passes and their checkers accept its linearized form, selection and the assembler
accept the result, and the patched bytes, placed at an address the code's alignment divides, are a
piece of the loaded code at the placement's address. This is proof-only evidence, the facts the
build and the loader establish for one part. -/
public structure FlatCompiled {L : LinkTarget} (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc L.Reg)) (env : L.Env) (placement : Backend.Placement) : Prop where
  /-- service lowering, the branch pass, register allocation, and their checkers accept the
  linearized function -/
  backend :
    (serviceLowerFn L.os (Linearize.fn flatFn) >>= Backend.runFn L.kit.conv L.wordBits) =
      .ok allocated
  /-- selection and the assembler accept the allocated function, and its calls are patched -/
  emitted :
    ∃ (instrs : List L.Instr) (asm : Backend.AsmOut) (bytes : List UInt8),
      L.kit.select allocated = .ok instrs ∧
        L.assemble instrs = .ok asm ∧
        placement.codeBase % L.codeAlign = 0 ∧
        L.patch placement asm = some bytes ∧ ⟨placement.codeBase, bytes⟩ ∈ placement.code

/-- Splits `FlatCompiled.backend` into its service-lowering and register-allocation steps. -/
public theorem FlatCompiled.backend_split {L : LinkTarget} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    (compiled : FlatCompiled flatFn allocated env placement) :
    ∃ servicedFn,
      serviceLowerFn L.os (Linearize.fn flatFn) = .ok servicedFn ∧
        Backend.runFn L.kit.conv L.wordBits servicedFn = .ok allocated :=
  Bytes.bind_eq_ok.mp compiled.backend

/-- Inputs for lifting a returning Flat run through `serviceLowerFn` and `Backend.runFn` under a
world-interval guard. This is a mix of data and proof-only evidence. -/
public structure AllocatedRunGuardedSite (L : LinkTarget) where
  /-- target machine environment -/
  env : L.Env
  /-- call environment implementing `L.os.serviceCalls` under `guard` -/
  calls : CallEnv L.wordBits
  /-- world-interval guard satisfied by the run -/
  guard : World → World → Prop
  /-- source Flat function -/
  flatFn : Flat.Fn
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- stack pointer at entry -/
  sp : BitVec L.wordBits
  /-- machine memory at entry -/
  machMem : Memory
  /-- source Lin memory at entry -/
  linMem : Memory
  /-- world at entry -/
  world : World
  /-- argument words at entry -/
  args : List (BitVec L.wordBits)
  /-- Flat interpreter fuel -/
  fuel : Nat
  /-- returned Flat outcome and cost -/
  out : Flat.Returned L.wordBits
  /-- every call in `calls` appends to `world` -/
  callsAppend : ∀ sym w a m o, calls sym w a m = some o → w <+: o.world
  /-- `L.syscalls env` is `SyscallSpec.linux` -/
  syscalls : L.syscalls env = SyscallSpec.linux
  /-- `guard` is inherited by sub-intervals -/
  guardSub : ∀ {a b c d}, a <+: b → c <+: d → guard a d → guard b c
  /-- `calls` implements every OS service entry of `L` under `guard` -/
  impl : ImplementsServicesGuarded L guard (L.syscalls env) (L.oracle env) calls
  /-- the overall run satisfies `guard` -/
  guardHolds : guard world out.outcome.world

/-- A returning Flat run yields a matching `Lin.Fn.Runs` of the register-allocated function across
both `serviceLowerFn` and `Backend.runFn` under a world-interval guard. -/
public theorem flat_allocated_runs_guarded {L : LinkTarget} (proved : L.Facts)
    (s : AllocatedRunGuardedSite L)
    (backend :
      (serviceLowerFn L.os (Linearize.fn s.flatFn) >>= Backend.runFn L.kit.conv L.wordBits) =
        .ok s.allocated)
    (ran :
      s.flatFn.run { env := s.calls, oracle := L.oracle s.env, syscalls := L.syscalls s.env } s.fuel
          (L.dataAddrAt (L.frameOf s.allocated) s.sp) s.world s.args
          (Backend.withMachineBlock s.linMem s.machMem (L.dataAddrAt (L.frameOf s.allocated) s.sp)
            (L.frameOf s.allocated).dataBytes) =
        .returned s.out) :
    s.allocated.Runs
      { oracle := L.oracle s.env, syscalls := L.syscalls s.env, calls := s.calls,
        dataAddr := L.dataAddrAt (L.frameOf s.allocated) s.sp, junk := fun _ _ => 0,
        clobbered := L.kit.conv.callClobbers }
      s.args
      (Backend.withMachineBlock s.linMem s.machMem (L.dataAddrAt (L.frameOf s.allocated) s.sp)
        (L.frameOf s.allocated).dataBytes)
      s.world s.out := by
  obtain ⟨servicedFn, hServ, hRun⟩ := Bytes.bind_eq_ok.mp backend
  exact
    Backend.runFn_sound (by rcases proved.wordBits_eq with h | h <;> omega) ⟨_, _, hRun⟩
      ⟨_, _,
        { oracle := rfl, syscalls := rfl, calls := rfl, dataAddr := rfl, srcKeeps := fun _ => rfl,
          dstClobbers := fun _ clobbers => clobbers }⟩
      ⟨s.args, _, s.world⟩ s.out
      (serviceLowerFn_runs_guarded
        { target := L
          setting :=
            Linearize.setting
              { env := s.calls, oracle := L.oracle s.env, syscalls := L.syscalls s.env }
              (L.dataAddrAt (L.frameOf s.allocated) s.sp)
          guard := s.guard
          noClobber := fun _ => rfl
          callsAppend := s.callsAppend
          syscalls := s.syscalls
          guardSub := s.guardSub
          impl := s.impl } hServ
        ⟨s.guardHolds,
          Linearize.correct L.wordBits ⟨_, _, ⟨s.args, _, s.world⟩⟩ s.flatFn s.fuel s.out ran⟩)

/-- Inputs for lifting a returning Flat run through `serviceLowerFn` and `Backend.runFn`. This is a
mix of data and proof-only evidence. -/
public structure AllocatedRunSite (L : LinkTarget) where
  /-- target machine environment -/
  env : L.Env
  /-- call environment implementing `L.os.serviceCalls` -/
  calls : CallEnv L.wordBits
  /-- source Flat function -/
  flatFn : Flat.Fn
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- stack pointer at entry -/
  sp : BitVec L.wordBits
  /-- machine memory at entry -/
  machMem : Memory
  /-- source Lin memory at entry -/
  linMem : Memory
  /-- world at entry -/
  world : World
  /-- argument words at entry -/
  args : List (BitVec L.wordBits)
  /-- Flat interpreter fuel -/
  fuel : Nat
  /-- returned Flat outcome and cost -/
  out : Flat.Returned L.wordBits
  /-- `calls` implements every OS service entry of `L` -/
  impl : ImplementsServices L (L.syscalls env) (L.oracle env) calls

/-- A returning Flat run yields a matching `Lin.Fn.Runs` of the register-allocated function across
both `serviceLowerFn` and `Backend.runFn`. -/
public theorem flat_allocated_runs {L : LinkTarget} (proved : L.Facts) (s : AllocatedRunSite L)
    (backend :
      (serviceLowerFn L.os (Linearize.fn s.flatFn) >>= Backend.runFn L.kit.conv L.wordBits) =
        .ok s.allocated)
    (ran :
      s.flatFn.run { env := s.calls, oracle := L.oracle s.env, syscalls := L.syscalls s.env } s.fuel
          (L.dataAddrAt (L.frameOf s.allocated) s.sp) s.world s.args
          (Backend.withMachineBlock s.linMem s.machMem (L.dataAddrAt (L.frameOf s.allocated) s.sp)
            (L.frameOf s.allocated).dataBytes) =
        .returned s.out) :
    s.allocated.Runs
      { oracle := L.oracle s.env, syscalls := L.syscalls s.env, calls := s.calls,
        dataAddr := L.dataAddrAt (L.frameOf s.allocated) s.sp, junk := fun _ _ => 0,
        clobbered := L.kit.conv.callClobbers }
      s.args
      (Backend.withMachineBlock s.linMem s.machMem (L.dataAddrAt (L.frameOf s.allocated) s.sp)
        (L.frameOf s.allocated).dataBytes)
      s.world s.out := by
  obtain ⟨servicedFn, hServ, hRun⟩ := Bytes.bind_eq_ok.mp backend
  exact
    Backend.runFn_sound (by rcases proved.wordBits_eq with h | h <;> omega) ⟨_, _, hRun⟩
      ⟨_, _,
        { oracle := rfl, syscalls := rfl, calls := rfl, dataAddr := rfl, srcKeeps := fun _ => rfl,
          dstClobbers := fun _ clobbers => clobbers }⟩
      ⟨s.args, _, s.world⟩ s.out
      (serviceLowerFn_runs ⟨L, _, fun _ => rfl, s.impl⟩ hServ
        (Linearize.correct L.wordBits ⟨_, _, ⟨s.args, _, s.world⟩⟩ s.flatFn s.fuel s.out ran))

/-- The meaning a Flat function gives a call from `sp` on the machine memory `machMem`, with its
data block where the frame of the allocated function `allocated` puts it, holding the machine's
bytes there: the function returns `out`, its run adding the block's region at entry and removing
it at return. -/
@[expose]
public def flatMeaning (L : LinkTarget) (ctx : Flat.Ctx L.wordBits) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc L.Reg)) (sp : BitVec L.wordBits) (machMem : Memory) (world : World)
    (args : List (BitVec L.wordBits)) (linMem : Memory) (outcome : CallOutcome L.wordBits) : Prop :=
  let frame : Backend.Frame L.Reg := L.frameOf allocated
  let dataAddr : Nat := L.dataAddrAt frame sp
  ∃ (fuel : Nat) (out : Flat.Returned L.wordBits),
    flatFn.run ctx fuel dataAddr world args
          (Backend.withMachineBlock linMem machMem dataAddr frame.dataBytes) =
        .returned out ∧
      outcome = out.outcome

/-- Selected, assembled, and patched bytes for a compiled function. This is a mix of data and
proofs. -/
public structure EmittedCode (L : LinkTarget) (allocated : Lin.Fn (Lin.Loc L.Reg))
    (placement : Backend.Placement) where
  /-- selected target instructions -/
  instrs : List L.Instr
  /-- assembled machine code and relocations -/
  asm : Backend.AsmOut
  /-- patched bytes at the placement address -/
  bytes : List UInt8
  /-- instruction selection succeeds -/
  selected : L.kit.select allocated = .ok instrs
  /-- assembly succeeds -/
  assembled : L.assemble instrs = .ok asm
  /-- placement base is aligned to `L.codeAlign` -/
  aligned : placement.codeBase % L.codeAlign = 0
  /-- relocation patching succeeds -/
  patched : L.patch placement asm = some bytes
  /-- patched bytes appear in the loaded code pieces -/
  placed : ⟨placement.codeBase, bytes⟩ ∈ placement.code

/-- `FlatCompiled.emitted` yields an `EmittedCode` witness. -/
public theorem emittedCode_of {L : LinkTarget} {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    (compiled : FlatCompiled flatFn allocated env placement) :
    Nonempty (EmittedCode L allocated placement) := by
  obtain ⟨instrs, asm, hBytes⟩ := compiled.emitted
  obtain ⟨bytes, selected, hTail⟩ := hBytes
  exact ⟨⟨instrs, asm, bytes, selected, hTail.1, hTail.2.1, hTail.2.2.1, hTail.2.2.2⟩⟩

/-- Inputs of a compiled Flat function placed in a linked target environment. This is a mix of
data and proof-only evidence. -/
public structure FlatCompileSite where
  /-- the target being compiled for -/
  target : LinkTarget
  /-- the Flat function before linearization and backend passes -/
  flatFn : Flat.Fn
  /-- the register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc target.Reg)
  /-- the target machine environment -/
  env : target.Env
  /-- the linked placement of code and symbols -/
  placement : Backend.Placement
  /-- the call environment for callee meanings -/
  calls : CallEnv target.wordBits
  /-- `calls` implements every OS service entry of `target` -/
  impl : ImplementsServices target (target.syscalls env) (target.oracle env) calls

/-- The machine code of a compiled Flat function realises the function's Flat meaning, when the
symbols it calls realise theirs. Linearize keeps every return, by `Linearize.correct`; the
backend's passes keep it under the setting in which calls destroy the caller-saved registers, by
`Backend.runFn_sound`; and selection gives code that realises the allocated function's Lin
meaning, by the target's `SelectCorrect`. -/
public theorem flat_realises (site : FlatCompileSite) (proved : site.target.Facts)
    (compiled : FlatCompiled site.flatFn site.allocated site.env site.placement)
    (callees :
      site.target.CalleesRealise site.env site.placement site.calls
        (Backend.callSyms site.allocated.code) site.allocated.hiddenCalls) :
    site.target.Realises site.env site.placement.code site.placement.codeBase
      (site.target.stackNeed site.placement site.allocated) site.allocated.hiddenResult
      (flatMeaning site.target
        { env := site.calls, oracle := site.target.oracle site.env,
          syscalls := site.target.syscalls site.env }
        site.flatFn site.allocated) := by
  obtain ⟨em⟩ := emittedCode_of compiled
  have hSel :=
    proved.select site.allocated em.instrs em.asm site.env site.placement em.bytes site.calls
      em.selected em.assembled em.aligned em.patched em.placed callees
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined holds
  apply hSel entry sp retAddr args linMem hidden outcome codeIn entryOk view defined
  -- a Flat return is a Lin return of the linearized function, and then of the allocated one
  rcases holds with ⟨fuel, out, ran, rfl⟩
  exact
    ⟨fun _ _ => 0, out,
      flat_allocated_runs proved
        ⟨site.env, site.calls, site.flatFn, site.allocated, sp, site.target.mem entry, linMem,
          site.target.world entry, args, fuel, out, site.impl⟩
        compiled.backend ran,
      rfl⟩

end Millipede.Link

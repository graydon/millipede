module

public import Millipede.Link.Target
public import Millipede.Target.X64.SelProof
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Target.X64.Toolchain
public import Millipede.Target.X64.AsmLayout

/-!
# What the composition needs of x86-64

`link_facts` proves `LinkTarget.Facts` for `X64.link`. Selection is correct by `select_correct`,
a call pushes eight bytes, an ended process takes no step, and `step_events` shows that a step adds
at most one event, the event of a system call or of a call of C, which ends the process exactly
when Linux's `exit` or `exit_group` does.
-/

namespace Millipede.X64

/-- Writing the answer's bytes over a call's buffers keeps the exit status and the world. -/
private theorem MachState.writeBuffers_kept {args : List Nat} :
    ∀ {bufs : List Buffer} {out : List UInt8} {state : MachState},
      (state.writeBuffers args bufs out).exitStatus = state.exitStatus ∧
        (state.writeBuffers args bufs out).world = state.world
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: rest, _, _ => MachState.writeBuffers_kept (bufs := rest)

/-- A call of C adds one event, which does not end the process. The call appends the event of
its extern call, of a C function, which no Linux exit is, and keeps the exit status. -/
private theorem callC_events {env : MachEnv} {state next : MachState} {entry : CEntry}
    {nextRip : BitVec 64} (called : callC env state entry nextRip = some next) :
    next.exitStatus = state.exitStatus ∧
      ∃ event : Event,
        next.world = state.world ++ [event] ∧ Backend.linuxExits event.call = false := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at called
  obtain ⟨_, -, h1⟩ := called
  obtain ⟨_, -, h2⟩ := h1
  obtain ⟨_, -, h3⟩ := h2
  obtain ⟨_, pushedOk, rest⟩ := h3
  split at rest
  · cases rest
  cases rest
  refine ⟨?_, _, rfl, rfl⟩
  split <;> (try split) <;>
    simp [MachState.setReg, MachState.forgetRegs, MachState.writeBuffers_kept.1,
      MachState.pushOpt_exitStatus pushedOk]

/-- A step that keeps the world and the exit status adds no event. -/
private theorem stepEvents_nil {next : MachState} (running : next.exitStatus = none) :
    Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- Executing a `syscall` instruction appends one event and ends the process iff Linux exits on
that system call number. -/
private theorem step_events_syscall {env : MachEnv} {state next : MachState} {nextRip : BitVec 64}
    (executed : exec env state nextRip (.plain .syscall) = some next) :
    ∃ events,
      next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  simp only [exec, bind, Option.bind_eq_some_iff] at executed
  obtain ⟨effect, effectOk, rest⟩ := executed
  split at rest
  · cases rest
  cases rest
  simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at effectOk
  obtain ⟨number, -, h1⟩ := effectOk
  obtain ⟨_, -, h2⟩ := h1
  obtain ⟨_, -, h3⟩ := h2
  obtain ⟨_, performed, h4⟩ := h3
  obtain ⟨_, -, rfl⟩ := h4
  simp only [SyscallSpec.perform] at performed
  split at performed <;> cases performed
  refine ⟨_, rfl, ?_⟩
  cases hexit : linuxSyscallExits number.toNat <;>
    simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit]

/-- A step adds at most one event, which ends the process exactly when the step does. A step
from a running state either keeps the world and the exit status, or makes a system call, whose one
event ends the process when the call is `exit` or `exit_group`, and the step then records the exit
status, or calls a C entry, whose one event does not end it. -/
public theorem step_events {env : MachEnv} {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold step at stepped
  cases running : state.exitStatus with
  | some _ => simp [running] at stepped
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind,
      Option.bind_eq_some_iff] at stepped
    obtain ⟨decoded, -, executed⟩ := stepped
    generalize decoded.instr = instr at executed
    cases instr with
    | plain instr =>
      by_cases isSyscall : instr = .syscall
      · subst isSyscall
        exact step_events_syscall executed
      · have plain :
          exec env state (state.rip + BitVec.ofNat 64 decoded.length) (.plain instr) =
            execPlain state (state.rip + BitVec.ofNat 64 decoded.length) instr := by
          cases instr <;>
            first
            | rfl
            | exact absurd rfl isSyscall
        rw [plain] at executed
        exact
          ⟨[], by rw [(MemKept.of_execPlain executed).2.2, List.append_nil],
            stepEvents_nil (by rw [(MemKept.of_execPlain executed).2.1, running])⟩
    | jmpRel _
    | leaRel _ =>
      simp only [exec, pure, Option.some.injEq] at executed
      subst executed
      exact ⟨[], by simp [MachState.setReg], stepEvents_nil running⟩
    | jccRel _
      _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
      obtain ⟨_, -, rfl⟩ := executed
      exact ⟨[], by simp, stepEvents_nil running⟩
    | callRel _ =>
      simp only [exec] at executed
      split at executed
      · obtain ⟨exit, event, hev⟩ := callC_events executed
        exact
          ⟨[event], hev.1, by simp [Link.StepEvents, Link.Reactor.cutAtExit, hev.2, exit, running]⟩
      · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at executed
        obtain ⟨_, hpush, rfl⟩ := executed
        exact
          ⟨[], by simp [(MemKept.of_pushOpt hpush).2.2],
            stepEvents_nil (by rw [MachState.pushOpt_exitStatus hpush, running])⟩

/-! ## The assembled code and its patch -/

/-- The relocations of assembled x86-64 code are relative fields of four bytes inside the code. -/
public theorem assemble_relocs {instrs : List Instr} {asm : AsmOut}
    (assembled : assemble instrs = .ok asm) :
    ∀ reloc ∈ asm.relocs, reloc.kind = .pc32 ∧ reloc.offset + 4 ≤ asm.bytes.length := by
  intro reloc member
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  obtain ⟨_, instr, field⟩ := layout.reloc_field reloc member
  refine ⟨?_, layout.reloc_fit reloc member⟩
  have placed := field.relocEq
  cases instr <;> simp only [relocAt, reduceCtorEq, Option.some.injEq] at placed <;> rw [← placed]

/-- A fold of steps that agree on the items of the list gives the same result. -/
private theorem foldlM_congr {α β : Type} {f g : β → α → Option β} :
    ∀ (items : List α) (init : β),
      (∀ item ∈ items, ∀ b, f b item = g b item) → items.foldlM f init = items.foldlM g init
  | [], _, _ => rfl
  | item :: items, init, agree => by
    simp only [List.foldlM_cons, agree item List.mem_cons_self init]
    cases g init item with
    | none => rfl
    | some next =>
      exact foldlM_congr items next fun other member => agree other (List.mem_cons_of_mem _ member)

/-- The x86-64 patch of assembled code is the linker's, because every relocation is a relative
field of four bytes. -/
public theorem patchedBytes_eq {instrs : List Instr} {asm : AsmOut} (placement : Backend.Placement)
    (assembled : assemble instrs = .ok asm) :
    patchedBytes placement asm = Backend.patchedBytes placement asm := by
  refine foldlM_congr _ _ fun reloc member bytes => ?_
  obtain ⟨pc32, -⟩ := assemble_relocs assembled reloc member
  cases h : placement.symbolAddr reloc.symbol with
  | none => simp [patchStep, h]
  | some
    target =>
    simp only [patchStep, h, bind, Option.bind, pc32, Linker.relocField, fitsSigned,
      Int.natCast_add]
    by_cases inRange :
        (-2147483648 : Int) ≤ (target : Int) + reloc.addend - (placement.codeBase + reloc.offset) ∧
          (target : Int) + reloc.addend - (placement.codeBase + reloc.offset) < 2147483648 <;>
      simp [inRange, Except.toOption, Linker.patch, throw, throwThe, MonadExceptOf.throw] <;>
      try rfl

/-- `target.assemble` reduces to `X64.assemble`. -/
@[simp]
public theorem target_assemble : target.assemble = assemble :=
  rfl

/-- `target.patch` reduces to `patchedBytes`. -/
@[simp]
private theorem target_patch : target.patch = patchedBytes :=
  rfl

/-- `link.reactorInstrs` reduces to `reactorInstrs`. -/
@[simp]
public theorem link_reactorInstrs : link.reactorInstrs = reactorInstrs :=
  rfl

/-- A return slot on x86-64 occupies 8 bytes. -/
@[simp]
private theorem link_retBytes : link.retBytes = 8 :=
  rfl

/-- `link.mem` projects `MachState.mem`. -/
@[simp]
private theorem link_mem : link.mem = MachState.mem :=
  rfl

/-- `link.world` projects `MachState.world`. -/
@[simp]
private theorem link_world : link.world = MachState.world :=
  rfl

/-- `link.undef` projects `MachState.undef`. -/
@[simp]
private theorem link_undef : link.undef = MachState.undef :=
  rfl

/-- `link.exitStatus` projects `MachState.exitStatus`. -/
@[simp]
private theorem link_exitStatus : link.exitStatus = MachState.exitStatus :=
  rfl

/-- `link.stepN` agrees with `X64.stepN`. -/
@[simp]
private theorem link_stepN (env : MachEnv) (steps : Nat) (state : MachState) :
    link.stepN env steps state = stepN env steps state :=
  (Sel.stepN_eq env steps state).symm

/-- `link.stubStack` reduces to `reactorStack`. -/
@[simp]
private theorem link_stubStack : link.stubStack = reactorStack :=
  rfl

/-- `link.stubSteps` reduces to `reactorSteps`. -/
@[simp]
private theorem link_stubSteps : link.stubSteps = reactorSteps :=
  rfl

/-- A call of a C entry on the machine appends one event to the world and keeps the regions. -/
private theorem cCall_outcome {env : MachEnv} {addr : Nat} {meaning}
    (isC : target.cCall env addr = some meaning) {world args mem outcome}
    (called : meaning world args mem = some outcome) :
    world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
  exact cCallMeaning_outcome ⟨env.oracle, entry, world, args, mem⟩ called

/-- x86-64 gives the composition what it needs. -/
public theorem link_facts : link.Facts where
  withC_nil _ _ := rfl
  selectWithin := Backend.select_correct_within target Sel.laws Sel.patterns
  codeLength_ge fn count instrs counted selected := by
    simp only [X64.codeLength, show X64.select fn = .ok instrs from selected, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at counted
    exact Nat.le_of_eq counted
  retBytes_le := by decide
  wordBits_eq := Or.inr rfl
  ended _ state halted := by simp [target, step, show state.exitStatus.isSome = true from halted]
  stepEvents env state next _ stepped := step_events stepped
  codeKept env steps _ _ _ ran codeIn :=
    codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN Sel.laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable oracle loaded addr len := rfl
  loadEnv_noC _ _ _ := rfl
  cCall_appends env addr meaning isC world args mem outcome called := (cCall_outcome isC called).1
  cHidden_made env addr _ _ := fun ⟨_, found, ofSig⟩ => by
    simp [target, found, CEntry.ofSig_hiddenResult ofSig]
  cCall_keepsRegions env addr meaning isC world args mem outcome called :=
    (cCall_outcome isC called).2
  offset_zero := Sel.laws.offset_zero
  relocs _ _ assembled reloc member :=
    let ⟨pc32, fits⟩ := assemble_relocs assembled reloc member
    ⟨by simp [pc32, Obj.RelocKind.isAbsolute], by simp [pc32, Linker.fieldWidth, fits]⟩
  patch_eq _ _ placement assembled := patchedBytes_eq placement assembled
  fnAlign_pos := by decide
  fnAlign_dvd_page := by decide
  codeAlign_dvd := Nat.one_dvd _
  machineWidth := rfl

/-- `X64.link` targets Linux ELF with direct system calls. -/
public instance : Link.IsElfLinux link :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.X64

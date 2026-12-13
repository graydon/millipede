module

public import Millipede.Link.Target
public import Millipede.Target.A64.SelProof
public import Millipede.Target.A64.Toolchain

/-!
# What the composition needs of AArch64

`link_facts` proves `LinkTarget.Facts` for `A64.link`. Selection is correct by `select_correct`, a
call leaves its return address in `x30` and no bytes on the stack, an ended process takes no step,
and `step_events` shows that a step adds at most one event, the event of a system call, which ends the
process exactly when Linux's `exit` or `exit_group` does, or of a call of C, which does not.
-/

@[expose] public section

namespace Millipede.A64

/-- A step that keeps the world and the exit status adds no event. -/
theorem stepEvents_nil {next : MachState} (running : next.exitStatus = none) :
    Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- The number of a modelled system call is below `2 ^ 64`, so an event keeps it. -/
theorem linuxSyscallArity_lt {number arity : Nat} (modelled : linuxSyscallArity number = some arity) :
    (BitVec.ofNat 64 number).toNat = number := by
  simp only [linuxSyscallArity] at modelled
  split at modelled <;> first | cases modelled | skip
  all_goals simp [BitVec.toNat_ofNat, *]

/-- **A call of C adds one event, which does not end the process.** The call appends the event of
its extern call, of a C function, which no Linux exit is, and keeps the exit status. -/
theorem callC_events {env : MachEnv} {state next : MachState} {entry : CEntry} {pcNext : BitVec 64}
    (called : callC env state entry pcNext = some next) :
    next.exitStatus = state.exitStatus ∧ ∃ event : Event,
      next.world = state.world ++ [event] ∧ Backend.linuxExits event.call = false := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at called
  obtain ⟨sp, -, rest⟩ := called
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨regArgs, -, stackArgs, -, outcome, meant, rfl⟩ := rest
  obtain ⟨event, grown, named⟩ := cCallMeaning_event meant
  refine ⟨returned_exitStatus .., event, ?_, by simp [Backend.linuxExits, named]⟩
  split <;> exact grown

/-- **A step adds at most one event, which ends the process exactly when the step does.** A step
either keeps the world and the exit status, or makes a system call, whose one event ends the
process when the call is `exit` or `exit_group`, and the step then records the exit status, or
calls a C entry, whose one event does not end it. -/
theorem step_events {env : MachEnv} {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events, next.world = state.world ++ events ∧
        Link.StepEvents events next.exitStatus.isSome := by
  unfold step at stepped
  cases running : state.exitStatus with
  | some _ => simp [running] at stepped
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind,
    Option.bind_eq_some_iff] at stepped
  obtain ⟨decoded, -, executed⟩ := stepped
  cases decoded with
  | plain instr =>
    by_cases isSvc : instr = .svc
    · subst isSvc
      simp only [exec, execPlain, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at executed
      obtain ⟨effect, performed, rfl⟩ := executed
      unfold Backend.SyscallAbi.perform Backend.performService at performed
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at performed
      obtain ⟨native, -, number, -, arity, modelled, args, -, outcome, performed, result, -,
        rfl⟩ := performed
      unfold SyscallSpec.perform at performed
      split at performed
      · cases performed
      · rename_i same
        simp only [List.cons.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        simp only at performed
        split at performed
        · simp only [Option.some.injEq] at performed
          subst performed
          refine ⟨_, rfl, ?_⟩
          have kept := linuxSyscallArity_lt modelled
          cases hexit : linuxSyscallExits number <;>
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit, kept]
        · cases performed
    · have plain : exec env state (state.pc + BitVec.ofNat 64 instrLength) (.plain instr) =
          execBasic state (state.pc + BitVec.ofNat 64 instrLength) instr := by
        cases instr <;> first | rfl | exact absurd rfl isSvc
      rw [plain] at executed
      obtain ⟨exit, world, -⟩ := execBasic_kept executed
      exact ⟨[], by rw [world, List.append_nil], stepEvents_nil (by rw [exit, running])⟩
  | bRel offset =>
    simp only [exec, pure, Option.some.injEq] at executed
    subst executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | bcondRel cond offset =>
    simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
    obtain ⟨_, -, rfl⟩ := executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | blRel offset =>
    simp only [exec] at executed
    split at executed
    · -- a call of a C entry adds the event of its extern call
      obtain ⟨exit, event, grown, notExit⟩ := callC_events executed
      exact ⟨[event], grown, by simp [Link.StepEvents, Link.Reactor.cutAtExit, notExit, exit, running]⟩
    · simp only [pure, Option.some.injEq] at executed
      subst executed
      exact ⟨[], by simp, stepEvents_nil running⟩

/-- A call of a C entry on the machine appends one event to the world and keeps the regions. -/
theorem cCall_outcome {env : MachEnv} {addr : Nat} {meaning}
    (isC : target.cCall env addr = some meaning) {world args mem outcome}
    (called : meaning world args mem = some outcome) :
    world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
  exact cCallMeaning_outcome called

/-- **AArch64 gives the composition what it needs.** -/
theorem link_facts : link.Facts where
  withC_nil _ _ := rfl
  selectWithin := Backend.select_correct_within target laws patterns
  codeLength_ge fn count instrs counted selected := by
    have selected : A64.select fn = .ok instrs := selected
    have counted : A64.codeLength fn = .ok count := counted
    simp only [A64.codeLength, selected, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at counted
    exact Nat.le_of_eq counted
  retBytes_le := by decide
  ended := fun env state halted => by
    have halted : state.exitStatus.isSome = true := halted
    show step env state = none
    simp [step, halted]
  stepEvents _ _ _ _ stepped := step_events stepped
  codeKept _ steps _ _ _ ran codeIn :=
    codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable _ _ _ _ := rfl
  loadEnv_noC _ _ _ := rfl
  offset_zero := laws.offset_zero
  relocs _ _ assembled reloc member :=
    let ⟨width, fits⟩ := Backend.FixedAsm.relocs_fit fixedAsm_sound assembled reloc member
    ⟨fun abs => by rw [abs] at width; simp [Linker.fieldWidth] at width, by rw [width]; exact fits⟩
  patch_eq _ _ _ _ := rfl
  fnAlign_pos := by decide
  cCall_appends _ _ _ isC _ _ _ _ called := (cCall_outcome isC called).1
  cHidden_made env addr _ _ := fun ⟨_, found, ofSig⟩ => by
    show (env.cEntryAt addr).any (·.hiddenResult) = _
    rw [found]; exact CEntry.ofSig_hiddenResult ofSig
  cHidden_cCall _ _ h := Backend.isSome_map_of_any h
  cCall_keepsRegions _ _ _ isC _ _ _ _ called := (cCall_outcome isC called).2
  fnAlign_dvd_page := by decide
  codeAlign_dvd := by decide

end Millipede.A64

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

namespace Millipede.A64

/-- A step that keeps the world and the exit status adds no event. -/
private theorem stepEvents_nil {next : MachState} (running : next.exitStatus = none) :
    Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- The number of a modelled system call is below `2 ^ 64`, so an event keeps it. -/
public theorem linuxSyscallArity_lt {number arity : Nat}
    (modelled : linuxSyscallArity number = some arity) :
    (BitVec.ofNat 64 number).toNat = number := by
  have bounded := (linuxSyscallArity_bounds modelled).1
  exact Nat.mod_eq_of_lt (by omega)

/-- A successful `performService` on `env` and `state` appends one syscall event that ends the
process exactly when the effect records an exit status. -/
public theorem performService_events {env : MachEnv} {state : MachState} {argRegs : List Reg}
    {number : Nat} {effect : Backend.SyscallEffect 64}
    (performed :
      Backend.performService env.syscalls env.oracle ⟨state.regs, state.mem, state.world⟩ argRegs
          number =
        some effect) :
    ∃ event,
      effect.world = state.world ++ [event] ∧ Link.StepEvents [event] effect.exitStatus.isSome := by
  unfold Backend.performService at performed
  cases hArity : linuxSyscallArity number with
  | none => simp [hArity] at performed
  | some arity =>
    cases hArgs : (argRegs.take arity).mapM state.regs with
    | none => simp [hArity, hArgs] at performed
    | some args =>
      cases hOut :
        env.syscalls.perform env.oracle state.world state.mem (BitVec.ofNat 64 number :: args) with
      | none => simp [hArity, hArgs, hOut] at performed
      | some outcome =>
        cases hRes : outcome.results.head? with
        | none => simp [hArity, hArgs, hOut, hRes] at performed
        | some
          res =>
          simp only [hArity, hArgs, hOut, hRes, bind, Option.bind_some, pure,
            Option.some.injEq] at performed
          subst performed
          simp only [SyscallSpec.perform] at hOut
          split at hOut <;> cases hOut
          have kept := linuxSyscallArity_lt hArity
          refine ⟨_, rfl, ?_⟩
          cases hExit : linuxSyscallExits number <;>
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hExit, kept]

/-- A step adds at most one event, which ends the process exactly when the step does. A step
either keeps the world and the exit status, or makes a system call whose one event ends the
process when the call is `exit` or `exit_group`, or calls a C entry whose one event does not end
the process. -/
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
    cases decoded with
    | plain instr =>
      by_cases isSvc : instr = .svc
      · subst isSvc
        simp only [exec, execPlain, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at executed
        obtain ⟨effect, performed, rfl⟩ := executed
        unfold Backend.SyscallAbi.perform at performed
        cases hNum : state.regs syscallAbi.numberReg with
        | none => simp [hNum] at performed
        | some native =>
          cases hCanon : syscallAbi.canonical native.toNat with
          | none => simp [hNum, hCanon] at performed
          | some number =>
            simp only [hNum, hCanon, bind, Option.bind_some] at performed
            obtain ⟨event, grown, stepEv⟩ := performService_events performed
            exact ⟨[event], grown, stepEv⟩
      · have plain :
          exec env state (state.pc + BitVec.ofNat 64 instrLength) (.plain instr) =
            execBasic state (state.pc + BitVec.ofNat 64 instrLength) instr := by
          cases instr <;>
            first
            | rfl
            | exact absurd rfl isSvc
        rw [plain] at executed
        obtain ⟨exit, world, -⟩ := execBasic_kept executed
        exact ⟨[], by rw [world, List.append_nil], stepEvents_nil (by rw [exit, running])⟩
    | bRel _ =>
      simp only [exec, pure, Option.some.injEq] at executed
      subst executed
      exact ⟨[], by simp, stepEvents_nil running⟩
    | bcondRel _
      _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
      obtain ⟨_, -, rfl⟩ := executed
      exact ⟨[], by simp, stepEvents_nil running⟩
    | blRel _ =>
      simp only [exec] at executed
      split at executed
      · -- a call of a C entry adds the event of its extern call
        rename_i entry _
        obtain ⟨args, outcome, callPair⟩ := callC_outcome executed
        obtain ⟨meant, rfl⟩ := callPair
        obtain ⟨event, grown, named⟩ :=
          cCallMeaning_event ⟨env.oracle, entry, state.world, args, state.mem⟩ meant
        refine ⟨[event], ?_, ?_⟩
        · split <;> exact grown
        · simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, named,
            returned_exitStatus, running]
      · simp only [pure, Option.some.injEq] at executed
        subst executed
        exact ⟨[], by simp, stepEvents_nil running⟩

/-- A call of a C entry on the machine appends one event to the world and keeps the regions. -/
private theorem cCall_outcome {env : MachEnv} {addr : Nat} {meaning}
    (isC : target.cCall env addr = some meaning) {world args mem outcome}
    (called : meaning world args mem = some outcome) :
    world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
  exact cCallMeaning_outcome ⟨env.oracle, entry, world, args, mem⟩ called

/-- AArch64 gives the composition what it needs. -/
public theorem link_facts : link.Facts where
  withC_nil _ _ := rfl
  selectWithin := Backend.select_correct_within target laws patterns
  codeLength_ge fn count instrs counted selected := by
    simp only [A64.codeLength, show A64.select fn = .ok instrs from selected, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at counted
    exact Nat.le_of_eq counted
  retBytes_le := by decide
  wordBits_eq := Or.inr rfl
  ended _ state halted := by simp [step, show state.exitStatus.isSome = true from halted]
  stepEvents oracle loaded state next stepped := step_events stepped
  codeKept env steps state next code ran codeIn :=
    codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable oracle loaded addr len := rfl
  loadEnv_noC _ _ _ := rfl
  offset_zero := laws.offset_zero
  relocs instrs asm assembled reloc member :=
    let ⟨width, fits, rel⟩ := Backend.FixedAsm.relocs_fit fixedAsm_sound assembled reloc member
    ⟨rel, by
      rw [width]
      exact fits⟩
  patch_eq placement instrs asm bytes := rfl
  fnAlign_pos := by decide
  cCall_appends env addr meaning isC world args mem outcome called := (cCall_outcome isC called).1
  cHidden_made env addr entries cEntry := fun ⟨_, found, ofSig⟩ => by
    simp [found, CEntry.ofSig_hiddenResult ofSig]
  cCall_keepsRegions env addr meaning isC world args mem outcome called :=
    (cCall_outcome isC called).2
  fnAlign_dvd_page := by decide
  codeAlign_dvd := by decide
  machineWidth := rfl

/-- `A64.link` targets Linux ELF with direct system calls. -/
public instance : Link.IsElfLinux link :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.A64

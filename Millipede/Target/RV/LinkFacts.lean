module

public import Millipede.Link.Target
public import Millipede.Target.RV.SelProof
public import Millipede.Target.RV.Toolchain

/-!
# Shared RISC-V composition facts

`step_events_of` and `link_facts_of` prove `LinkTarget.Facts` once for any RISC-V `LawsSpec`.
-/

namespace Millipede.RV

/-- A step that keeps the world and the exit status adds no event. -/
private theorem stepEvents_nil {xlen : Nat} {next : MachState xlen}
    (running : next.exitStatus = none) :
    Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- A system call the model supports has a number below `2^xlen`. -/
private theorem arity_lt {xlen : Nat} (hx : xlen = 32 ∨ xlen = 64) {number arity : Nat}
    (h : linuxSyscallArity number = some arity) : number < 2 ^ xlen := by
  rcases hx with rfl | rfl <;>
    { unfold linuxSyscallArity at h
      split at h <;>
        first
        | omega
        | cases h }

/-- **A step adds at most one event, which ends the process exactly when the step does.** -/
public theorem step_events_of {W : Type} {xlen : Nat} (hx : xlen = 32 ∨ xlen = 64)
    (wBytes : W → Nat) (wordWidth : W) (wordBytes : Nat)
    (decodeBytes : List UInt8 → Option (MachInstr W))
    {env : MachEnv} {state next : MachState xlen}
    (stepped : step xlen wBytes wordWidth wordBytes decodeBytes env state = some next) :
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
      by_cases isEcall : instr = .ecall
      · subst isEcall
        simp only [exec, execPlain, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at executed
        obtain ⟨effect, effectOk, rfl⟩ := executed
        simp only [Backend.SyscallAbi.perform, Backend.performService, bind,
          Option.bind_eq_some_iff, pure, Option.some.injEq] at effectOk
        obtain ⟨_, -, number, -, _, known, _, -, _, performed, _, -, rfl⟩ := effectOk
        simp only [SyscallSpec.perform] at performed
        split at performed <;> cases performed
        refine ⟨_, rfl, ?_⟩
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (arity_lt hx known)]
        cases hexit : linuxSyscallExits _ <;>
          simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit]
      · have plain :
          exec xlen wBytes wordWidth wordBytes env state
              (state.pc + BitVec.ofNat xlen instrLength) (.plain instr) =
            execBasic xlen wBytes state (state.pc + BitVec.ofNat xlen instrLength) instr := by
          cases instr <;>
            first
            | rfl
            | exact absurd rfl isEcall
        rw [plain] at executed
        obtain ⟨world, exit, -⟩ := execBasic_kept executed
        exact ⟨[], by rw [world, List.append_nil], stepEvents_nil (by rw [exit, running])⟩
    | jalRel _ _ =>
      simp only [exec] at executed
      split at executed
      · obtain ⟨_, _, meant, rfl⟩ := callC_outcome wBytes wordWidth wordBytes executed
        obtain ⟨event, grown, named⟩ := cCallMeaning_event meant
        exact
          ⟨[event], by split <;> exact grown, by
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, named,
              returned_exitStatus, running]⟩
      · simp only [pure, Option.some.injEq] at executed; subst executed
        exact ⟨[], by simp, stepEvents_nil (by simpa using running)⟩
    | branchRel _ _ _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
      obtain ⟨_, -, _, -, rfl⟩ := executed
      exact ⟨[], by simp, stepEvents_nil running⟩

/-- A call of a C entry on the machine appends one event to the world and keeps the regions. -/
private theorem cCall_outcome {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {env : MachEnv} {addr : Nat} {meaning}
    (isC : spec.target.cCall env addr = some meaning) {world args mem outcome}
    (called : meaning world args mem = some outcome) :
    world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
  exact cCallMeaning_outcome called

/-- **RISC-V gives the composition what it needs.** -/
public theorem link_facts_of {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {t : Backend.SelTarget} (ht : t = spec.target) (pat : t.Patterns)
    (name : String) (textLayout : Backend.TextLayout)
    (reactorInstrs : ReactorStub → List (Instr W))
    (rootFits : ReactorStub → Bool) (stubStack : Nat → Nat) (stubSteps : Nat → Nat × Nat)
    (codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat) (entryCode : String)
    (start : Loader.Loaded → MachState xlen)
    (hcodeLen :
      ∀ fn count instrs,
        codeLength fn = .ok count → spec.kit.select fn = .ok instrs → instrs.length ≤ count)
    (hmachine32 : textLayout.machine.is32Bit = decide (xlen = 32))
    (hfnAlign : textLayout.fnAlign = 16) :
    Link.LinkTarget.Facts
      { toSelTarget := t
        inhabited := ht ▸ (inferInstance : Inhabited Reg)
        name := name
        textLayout := textLayout
        reactorInstrs := ht ▸ reactorInstrs
        rootFits := rootFits
        stubStack := stubStack
        stubSteps := stubSteps
        codeLength := ht ▸ codeLength
        entryCode := entryCode
        loadEnv := ht ▸ machEnv
        withC := ht ▸ Backend.MachEnv.withC
        start := ht ▸ start
        cMade := ht ▸ fun env addr sym sig =>
          ∃ entry, env.cEntryAt addr (wordBits := xlen) = some entry ∧
            CEntry.ofSig addr sym sig (if xlen = 32 then .w32 else .w64) = .ok entry } := by
  subst ht
  have hlaws := laws ls
  exact
    { withC_nil := fun _ _ => rfl
      selectWithin := Backend.select_correct_within spec.target hlaws pat
      codeLength_ge := hcodeLen
      retBytes_le := by simp
      wordBits_eq := by simp [spec.xlen_eq]
      ended := fun _ state halted => by
        simp [TargetSpec.target, step,
          show (state : MachState xlen).exitStatus.isSome = true from halted]
      stepEvents := fun _ _ _ _ stepped =>
        step_events_of spec.xlen_eq spec.wBytes spec.wordWidth spec.wordBytes
          spec.decodeBytes stepped
      codeKept := fun _ steps _ _ _ ran codeIn =>
        codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN hlaws steps ran)
      loadEnv_oracle := fun _ _ => rfl
      loadEnv_syscalls := fun _ _ => rfl
      loadEnv_executable := fun _ _ _ _ => rfl
      loadEnv_noC := fun _ _ _ => rfl
      offset_zero := hlaws.offset_zero
      relocs := fun instrs out assembled reloc member => by
        have hasm : (ls.fixedAsm (asmLong ls instrs)).assemble instrs = .ok out := by
          simpa [TargetSpec.target, ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong] using
            assembled
        obtain ⟨width, fits, rel⟩ :=
          Backend.FixedAsm.relocs_fit (fixedAsm_sound ls (asmLong ls instrs)) hasm reloc member
        exact ⟨rel, by rw [width]; exact fits⟩
      patch_eq := fun _ _ _ _ => rfl
      fnAlign_pos := by rw [hfnAlign]; decide
      cCall_appends := fun _ _ _ isC _ _ _ _ called => (cCall_outcome isC called).1
      cHidden_made := fun env addr _ sig ⟨_, found, ofSig⟩ => by
        simp [found, CEntry.ofSig_hiddenResult ofSig]
      cCall_keepsRegions := fun _ _ _ isC _ _ _ _ called => (cCall_outcome isC called).2
      fnAlign_dvd_page := by rw [hfnAlign]; decide
      codeAlign_dvd := by simp [hfnAlign]
      machine32 := hmachine32 }

end Millipede.RV

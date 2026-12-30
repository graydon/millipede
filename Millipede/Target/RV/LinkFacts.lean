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
    (running : next.exitStatus = none) : Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- A system call the model supports has a number below `2^xlen`. -/
private theorem arity_lt {xlen : Nat} (hx : xlen = 32 ∨ xlen = 64) {number arity : Nat}
    (h : linuxSyscallArity number = some arity) : number < 2 ^ xlen := by
  have hlt := (linuxSyscallArity_bounds h).1
  rcases hx with rfl | rfl <;> omega

/-- Executing `ecall` appends the syscall's events and exits exactly when that syscall exits. -/
private theorem ecall_step_events (spec : TargetSpec) {env : MachEnv}
    {state next : MachState spec.xlen}
    (executed :
      exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes env state
          (state.pc + BitVec.ofNat spec.xlen instrLength) (.plain .ecall) =
        some next) :
    ∃ events,
      next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  simp only [exec, execPlain, Backend.SyscallAbi.perform, Backend.performService, bind,
    pure] at executed
  cases hnum : state.get syscallAbi.numberReg with
  | none => simp [hnum] at executed
  | some rawNum =>
    cases hcanon : syscallAbi.canonical rawNum.toNat with
    | none => simp [hnum, hcanon] at executed
    | some num =>
      cases harity : linuxSyscallArity num with
      | none => simp [hnum, hcanon, harity] at executed
      | some arity =>
        cases hargs : (syscallAbi.argRegs.take arity).mapM state.get with
        | none => simp [hnum, hcanon, harity, hargs] at executed
        | some args =>
          cases hperf :
            env.syscalls.perform env.oracle state.world state.mem
              (BitVec.ofNat spec.xlen num :: args) with
          | none => simp [hnum, hcanon, harity, hargs, hperf] at executed
          | some outcome =>
            cases hres : outcome.results.head? with
            | none => simp [hnum, hcanon, harity, hargs, hperf, hres] at executed
            | some
              res =>
              simp only [hnum, hcanon, harity, hargs, hperf, hres, Option.bind_some,
                Option.some.injEq] at executed
              subst executed
              simp only [SyscallSpec.perform] at hperf
              split at hperf <;> cases hperf
              refine ⟨_, rfl, ?_⟩
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (arity_lt spec.xlen_eq harity)]
              cases hexit : linuxSyscallExits num <;>
                simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit]

/-- A machine step starts from a running state and adds at most one event, which ends the process
exactly when the step does. -/
public theorem step_events_of (spec : TargetSpec) {env : MachEnv} {state next : MachState spec.xlen}
    (stepped :
      step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
        some next) :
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
        exact ecall_step_events spec executed
      · have plain :
          exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes env state
              (state.pc + BitVec.ofNat spec.xlen instrLength) (.plain instr) =
            execBasic spec.xlen spec.wBytes state (state.pc + BitVec.ofNat spec.xlen instrLength)
              instr := by
          cases instr <;>
            first
            | rfl
            | exact absurd rfl isEcall
        rw [plain] at executed
        have kept := execBasic_kept (spec := spec) executed
        exact
          ⟨[], by rw [kept.world, List.append_nil],
            stepEvents_nil (by rw [kept.exitStatus, running])⟩
    | jalRel rd offset =>
      simp only [exec] at executed
      split at executed
      · rename_i entry _
        obtain ⟨args, outcome, hres⟩ :=
          callC_outcome (spec := spec) (params :=
            ⟨env, entry, state.pc + BitVec.ofNat spec.xlen instrLength⟩) executed
        obtain ⟨event, grown, named⟩ :=
          cCallMeaning_event ⟨env.oracle, entry, state.world, args, state.mem⟩ hres.1
        rw [hres.2]
        exact
          ⟨[event], by split <;> exact grown, by
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, named,
              returned_exitStatus, running]⟩
      · simp only [pure, Option.some.injEq] at executed
        subst executed
        exact ⟨[], by simp, stepEvents_nil (by simpa using running)⟩
    | branchRel cond lhs rhs offset =>
      simp only [exec, bind, pure] at executed
      cases hl : state.get lhs <;> cases hr : state.get rhs <;> simp [hl, hr] at executed
      subst executed
      exact ⟨[], by simp, stepEvents_nil running⟩

/-- Target-specific link configuration paired with a `TargetSpec`. This is data. -/
public structure LinkTargetSpec (spec : TargetSpec) where
  /-- target triple name -/
  name : String
  /-- ELF text layout for this target -/
  textLayout : Backend.TextLayout
  /-- reactor entry stub instructions parameterized by the stub descriptor -/
  reactorInstrs : ReactorStub → List (Instr spec.W)
  /-- step bounds for the init and step halves of the reactor stub -/
  stubSteps : Nat → Nat × Nat
  /-- upper bound on selected instruction count for a function -/
  codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat
  /-- human-readable description of the entry stub source -/
  entryCode : String
  /-- initial machine state built from a loaded image -/
  start : Loader.Loaded → MachState spec.xlen

/-- `LinkTargetSpec.linkTarget` builds the `LinkTarget` described by `cfg`. -/
@[expose]
public def LinkTargetSpec.linkTarget {spec : TargetSpec} (cfg : LinkTargetSpec spec) :
    Link.LinkTarget :=
  linkTargetOf spec.xlen spec.wordWidth spec.wordBytes spec.wBytes spec.decodeBytes spec.assemble
    spec.kit cfg.name cfg.textLayout cfg.reactorInstrs cfg.stubSteps cfg.codeLength cfg.entryCode
    cfg.start

/-- Validity obligations for a `LinkTargetSpec`. This is proof-only evidence. -/
public structure LinkTargetSpec.Valid {spec : TargetSpec} (cfg : LinkTargetSpec spec) : Prop where
  /-- `codeLength` bounds the selected instruction count -/
  codeLen :
    ∀ fn count instrs,
      cfg.codeLength fn = .ok count → spec.kit.select fn = .ok instrs → instrs.length ≤ count
  /-- the ELF machine width matches `spec.xlen` -/
  machineWidth : cfg.textLayout.machine.width.bits = spec.xlen
  /-- functions are aligned to 16 bytes -/
  fnAlign : cfg.textLayout.fnAlign = 16

/-- A valid RISC-V `LinkTargetSpec` satisfies all `LinkTarget.Facts` needed for composition. -/
public theorem link_facts_of {spec : TargetSpec} (ls : LawsSpec spec) (pat : spec.target.Patterns)
    (cfg : LinkTargetSpec spec) (valid : cfg.Valid) : Link.LinkTarget.Facts cfg.linkTarget := by
  have hlaws := laws ls
  exact
    { withC_nil := fun _ _ => rfl
      selectWithin := Backend.select_correct_within spec.target hlaws pat
      codeLength_ge := valid.codeLen
      retBytes_le := by simp [LinkTargetSpec.linkTarget]
      wordBits_eq := by simp [LinkTargetSpec.linkTarget, spec.xlen_eq]
      ended := fun _ state halted => by
        simp [LinkTargetSpec.linkTarget, step,
          show (state : MachState spec.xlen).exitStatus.isSome = true from halted]
      stepEvents := fun env state next _ stepped => step_events_of spec stepped
      codeKept := fun _ steps _ _ _ ran codeIn =>
        codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN hlaws steps ran)
      loadEnv_oracle := fun _ _ => rfl
      loadEnv_syscalls := fun _ _ => rfl
      loadEnv_executable := fun oracle loaded _ _ => rfl
      loadEnv_noC := fun _ _ _ => rfl
      offset_zero := hlaws.offset_zero
      relocs := fun instrs out assembled reloc member => by
        have hasm : (ls.fixedAsm (asmLong ls instrs)).assemble instrs = .ok out := by
          simpa [LinkTargetSpec.linkTarget, TargetSpec.target, ls.asm_eq, assembleWith,
            LawsSpec.fixedAsm, asmLong] using assembled
        obtain ⟨width, fits, rel⟩ :=
          Backend.FixedAsm.relocs_fit (fixedAsm_sound ls (asmLong ls instrs)) hasm reloc member
        exact
          ⟨rel, by
            rw [width]
            exact fits⟩
      patch_eq := fun image offset rel target => rfl
      fnAlign_pos := by
        dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
        rw [valid.fnAlign]
        decide
      cCall_appends := fun env addr meaning isC world args mem out called => by
        obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
        exact (cCallMeaning_outcome ⟨env.oracle, entry, world, args, mem⟩ called).1
      cHidden_made := fun env addr _ sig ⟨_, found, ofSig⟩ => by
        dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
        simp [found, CEntry.ofSig_hiddenResult ofSig]
      cCall_keepsRegions := fun env addr meaning isC world args mem out called => by
        obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
        exact (cCallMeaning_outcome ⟨env.oracle, entry, world, args, mem⟩ called).2
      fnAlign_dvd_page := by
        dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
        rw [valid.fnAlign]
        decide
      codeAlign_dvd := by simp [LinkTargetSpec.linkTarget, valid.fnAlign]
      machineWidth := valid.machineWidth }

/-- Any RISC-V `linkTargetOf` targets Linux ELF with direct system calls. -/
public instance {W : Type}
    {xlen wordWidth wordBytes wBytes decodeBytes assemble kit name textLayout reactorInstrs
      stubSteps codeLength entryCode start} :
    Link.IsElfLinux
      (linkTargetOf (W := W) xlen wordWidth wordBytes wBytes decodeBytes assemble kit name
        textLayout reactorInstrs stubSteps codeLength entryCode start) :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Any RISC-V `LinkTargetSpec.linkTarget` targets Linux ELF with direct system calls. -/
public instance {spec : TargetSpec} {cfg : LinkTargetSpec spec} : Link.IsElfLinux cfg.linkTarget :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.RV

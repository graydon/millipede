module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Target.A64.RoundTripReloc
public import Millipede.Backend.FixedAsmRuns
public import Millipede.Backend.SelCount
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of AArch64 selection

`laws` proves `Backend.SelTarget.Laws` for `target`: the model's laws, the register facts, which
`decide` checks, and `assembledRuns`, that the placed bytes of an assembled function step as its
instructions do. `codeStep` and `assembledRuns` rest on the shared `FixedAsm.Placed.fetch_plain`, with
`fixedAsm_sound` for the assembler's facts and `decode_encodeBytes` to read the fetched bytes back.

`ret_step`, `call_step`, `ccall_step` and `trap_step` are the machine-step fields of
`Backend.SelTarget.Patterns` for `target`. A call fetches the field the linker patched, which
`call26_field` shows is the encoding of `bl`, and `svc` makes the call that
`Backend.SyscallAbi.perform_ready` describes. A `bl` to the entry of a C function is one step,
`callC`, whose result `ccall_step` states with the shared `ExitOk.of_cCall`.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend

/-- An instruction other than `ret` runs alike from any address, and sets the next address to the
one it is given. -/
theorem execBasic_withPc (state : MachState) (pc next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic { state with pc } next instr = (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr <;> simp_all [execBasic, Option.map_bind, Function.comp_def, MachState.store,
    MachState.addr, MachState.setReg, MachState.load, MachState.idxOffset, Option.bind_assoc]

/-- The AArch64 assembler keeps the facts the shared proof of fetching needs. -/
theorem fixedAsm_sound : fixedAsm.Sound where
  encode_length _ _ h := by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  machInstrs_size labels instr _ _ h := by
    cases instr <;> first | (cases h; rfl) |
      (revert h; simp only [fixedAsm, machInstrAt]; cases findLabelOffset labels _ <;> rintro ⟨⟩; rfl)
  size_mod instr := by cases instr <;> simp [fixedAsm, instrLength]
  reloc instr _ _ h := by cases instr <;> cases h; exact ⟨rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    fixedAsm.Placed env mem placement instrs asm :=
  let ⟨bytes, hpatch, hpiece⟩ := placed.placed
  ⟨placed.assembled, bytes, hpatch, { placed.codeIn _ hpiece with aligned := placed.aligned }⟩

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
theorem step_fetched {env : MachEnv} {state : MachState} {word : List UInt8}
    {machInstr : MachInstr} (hrun : state.exitStatus = none)
    (hfetch : env.fetchBytes state.mem state.pc = some word) (henc : encodeBytes machInstr = some word) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstr := by
  simp [step, hrun, fetch, hfetch, show decode word = some machInstr by
    simpa using decode_encodeBytes henc []]

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl h
  cases instr <;> simp_all [target]

/-- The machine running at instruction `pc` of a placed function. This is proof-only evidence. -/
structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : target.Placed env placement instrs asm state.mem
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the instruction's -/
  pcAt : state.pc = SelTarget.codeAddr placement asm pc

/-- At an instruction without a relocation that stands for one machine instruction, the machine
executes that machine instruction, with the next instruction's address as the next. -/
theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} (at_ : At env placement instrs asm state pc) {instr : Instr}
    (hget : instrs[pc]? = some instr) {machInstr : MachInstr}
    (hmach : fixedAsm.machInstrsAt asm.labels instr (asm.offsets.getD pc 0) = .ok [machInstr])
    (noReloc : fixedAsm.relocAt instr (asm.offsets.getD pc 0) = none) :
    step env state = exec env state (SelTarget.codeAddr placement asm (pc + 1)) machInstr := by
  have fixed := placedFixed at_.placed
  obtain ⟨_, hmach', hfetch⟩ := fixed.fetch_plain fixedAsm_sound hget noReloc
  cases hmach.symm.trans hmach'
  obtain ⟨word, henc, hf⟩ := hfetch 0 (by simp)
  rw [FixedAsm.codeAddr_succ fixed.assembled hget, ← fixedAsm_sound.machInstrs_size _ _ _ _ hmach,
    ← at_.pcAt]
  exact step_fetched at_.running (by rw [at_.pcAt]; simpa [SelTarget.codeAddr] using hf) henc

/-- **AArch64's assembled bytes run as its instructions, one machine step for each.** From the
address of an instruction of a placed function, the machine takes the step `stepCode` takes, in one
step or, for a label, none. The proof fetches the instruction's machine instruction with
`FixedAsm.Placed.fetch_plain`, and a branch reads its label's offset with `FixedAsm.label_offset`. -/
theorem codeStep {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} {next : target.CodeStep}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc) (hstep : target.stepCode instrs pc state = some next) :
    target.RunsToIn env state (target.withPc next.state (SelTarget.codeAddr placement asm next.pc)) 1 := by
  have h := (placedFixed placed).assembled
  have at_ : At env placement instrs asm state pc := ⟨placed, hrun, hpc⟩
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  have hlabel {l k} (hk : target.labelIndex instrs l = some k) :=
    FixedAsm.label_offset h (labelIndex_label hk) rfl
  cases instr
  case label l =>
    cases hstep
    refine ⟨0, by omega, ?_, by intros; omega⟩
    simp [SelTarget.stepN, FixedAsm.codeAddr_succ h hget, ← hpc, fixedAsm]
  case b l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    refine SelTarget.runs_one_le ((at_.step hget (by simp [fixedAsm, machInstrAt, hlabel hk]; rfl)
      rfl).trans ?_)
    simp [exec, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]
  case bcond cond l =>
    cases hfound : findLabelOffset asm.labels l with
    | error e =>
      obtain ⟨_, hmach, -⟩ := (placedFixed placed).fetch_plain fixedAsm_sound hget rfl
      simp [fixedAsm, machInstrAt, hfound] at hmach; cases hmach
    | ok found =>
    refine SelTarget.runs_one_le ((at_.step hget (machInstr := .bcondRel cond (found -
      asm.offsets.getD pc 0)) (by simp [fixedAsm, machInstrAt, hfound]; rfl) rfl).trans ?_)
    obtain ⟨taken, hholds : cond.eval state.flags = some taken, hstep⟩ :=
      Option.bind_eq_some_iff.mp hstep
    cases taken
    · cases hstep
      simp [exec, hholds]
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
      cases (hlabel hk).symm.trans hfound
      simp [exec, hholds, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]
  case bl | ret | svc => cases hstep
  all_goals
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    refine SelTarget.runs_one_le ((at_.step hget rfl rfl).trans ?_)
    simp only [exec, execPlain]
    exact Eq.trans (execBasic_withPc state state.pc _ _ _ (by nofun))
      (congrArg (Option.map _) hafter)

/-- Each plain instruction of AArch64 is at most one machine step. -/
theorem oneStep : target.OneStep := fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
  codeStep placed hrun hpc (SelTarget.stepCode_plain hget plain ran)

/-- A plain instruction keeps the exit status, the events, the regions and every byte that may not
be written. -/
theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧ after.world = state.world ∧
      SelTarget.MemKept state.mem after.mem := by
  cases instr <;> simp [execBasic, MachState.setReg, MachState.store, MachState.load,
    Option.bind_eq_some_iff] at h
  case strIdx =>
    obtain ⟨_, -, _, -, _, ⟨_, -, _, hstore, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hstore⟩
  case cset => rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩
  case str =>
    obtain ⟨_, -, _, ⟨_, -, _, hstore, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hstore⟩
  all_goals repeat (obtain ⟨_, _, h⟩ := h)
  all_goals exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
theorem callC_outcome {env : MachEnv} {state final : MachState} {entry : CEntry}
    {next : BitVec 64} (h : callC env state entry next = some final) :
    ∃ args outcome, cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
      final = state.returned
        (if entry.hiddenResult then { outcome with results := [] } else outcome) next := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, outcome, hcall, rfl⟩ := h
  exact ⟨_, outcome, hcall, rfl⟩

/-- A step of the machine keeps the regions and every byte that may not be written. -/
theorem step_kept {env : MachEnv} {state next : MachState} (h : step env state = some next) :
    SelTarget.MemKept state.mem next.mem := by
  simp only [step, Option.bind_eq_bind] at h
  split at h
  · cases h
  obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h
  cases machInstr with
  | plain instr =>
    cases instr <;> simp only [exec, execPlain] at hexec
    case svc =>
      obtain ⟨_, hperform, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec
      exact SelTarget.MemKept.of_perform hperform
    all_goals exact (execBasic_kept hexec).2.2
  | bcondRel cond offset =>
    obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec
    exact ⟨rfl, fun _ _ => rfl⟩
  | blRel offset =>
    simp only [exec] at hexec
    split at hexec
    · obtain ⟨_, outcome, hcall, rfl⟩ := callC_outcome hexec
      split <;> exact SelTarget.MemKept.of_cCallMeaning hcall
    · cases hexec; exact ⟨rfl, fun _ _ => rfl⟩
  | _ => cases hexec; exact ⟨rfl, fun _ _ => rfl⟩

/-- The register numbers of liveness name the registers. -/
theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

/-- **AArch64's machine and registers obey the laws selection needs.** -/
theorem laws : target.Laws := by
  constructor
  case exec_withPc =>
    exact fun state addr instr hctl => execBasic_withPc state addr addr _ instr
      (by rintro rfl; simp [target] at hctl)
  case branch_withPc =>
    intro instr holds l state addr h
    cases instr <;> simp [target] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2.2
  case step_kept => exact fun _ _ _ => step_kept
  case assembledRuns =>
    exact fun env placement instrs asm state pc next placed hrun hpc hstep =>
      (codeStep placed hrun hpc hstep).runsTo (by omega)
  case offset_zero => exact fun _ _ h => FixedAsm.offset_zero h
  case call_symbol =>
    exact fun placement instrs asm _ i sym h hpatch hget => FixedAsm.reloc_symbol fixedAsm_sound h
      hpatch hget (reloc := ⟨asm.offsets.getD i 0, sym, .call26, 0⟩) rfl
  case regNum_inj =>
    exact fun r r' h =>
      (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  case regNum_lt => intro r; cases r <;> decide
  case saved_ok => intro r; cases r <;> decide
  case resultScratch_kept => exact .inl rfl
  all_goals first | (intros; rfl) | decide

/-- **`ret` returns.** At `ret`, the machine goes to the address in `x30` and changes nothing
else. -/
theorem ret_step : ∀ env placement instrs asm state i retAddr (sp : BitVec 64),
    target.Placed env placement instrs asm (target.mem state) → instrs[i]? = some target.kit.ret →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    target.retAt state retAddr → target.regs state target.sp = some sp →
    ∃ next, target.step env state = some next ∧ target.pc next = retAddr ∧
      target.regs next target.sp = some (sp + BitVec.ofNat 64 target.retBytes) ∧
      (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
      target.mem next = target.mem state ∧
      target.undef next = target.undef state ∧ target.world next = target.world state ∧
      target.exitStatus next = none := by
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun
    (hret : state.regs .x30 = _) hsp
  refine ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [target] using hsp, fun _ _ => rfl, rfl,
    rfl, rfl, hrun⟩
  refine (At.step ⟨placed, hrun, hpc⟩ hget (machInstr := .plain .ret) rfl rfl).trans ?_
  simp [exec, execPlain, execBasic, hret]

/-- **`bl` calls.** At `bl sym`, the machine jumps to the symbol's address, through the field the
linker patched. A call of the entry of a C function is one step, `callC`, and otherwise the step
puts the return address, the next instruction's, in `x30`. -/
theorem bl_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {callee : Nat}
    (placed : target.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i) (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) :
    step env state = match env.cEntryAt callee with
      | some entry => callC env state entry (SelTarget.codeAddr placement asm (i + 1))
      | none => some { state.setReg .x30 (SelTarget.codeAddr placement asm (i + 1)) with
          pc := BitVec.ofNat 64 callee } := by
  have fixed := placedFixed placed
  obtain ⟨field, ⟨address, haddress, hok⟩, hoffset, hfetch⟩ :=
    fixed.fetch_reloc fixedAsm_sound hget (reloc := ⟨asm.offsets.getD i 0, sym, .call26, 0⟩) rfl
  cases hsym.symm.trans haddress
  have hnext : state.pc + BitVec.ofNat 64 instrLength = SelTarget.codeAddr placement asm (i + 1) := by
    simp [FixedAsm.codeAddr_succ fixed.assembled hget, ← hpc, fixedAsm, kit, instrLength]
  have htarget : state.pc + BitVec.ofInt 64 ((callee : Int) - ↑(placement.codeBase +
      asm.offsets.getD i 0)) = BitVec.ofNat 64 callee := by
    simpa [hpc, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub 0 (placement.codeBase + asm.offsets.getD i 0) callee
  rw [step_fetched hrun (by rw [hpc]; exact hfetch) (call26_field hok)]
  simp only [exec, htarget, hnext, MachEnv.cEntryAt_ofNat]
  cases env.cEntryAt callee <;> rfl

/-- **`bl` calls.** At `bl sym` to an address that is no entry of a C function, the machine jumps
to the symbol's address with the return address, the next instruction's, in `x30`. -/
theorem call_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64),
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = none →
    target.regs state target.sp = some sp → sp.toNat % 16 = 0 → target.retBytes ≤ sp.toNat →
    (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
    (∀ a, target.undef state a = false) →
    ∃ next, target.step env state = some next ∧ target.pc next = BitVec.ofNat 64 callee ∧
      target.regs next target.sp = some (sp - BitVec.ofNat 64 target.retBytes) ∧
      target.retAt next (SelTarget.codeAddr placement asm (i + 1)) ∧
      (∀ hiddenResult r, r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
        target.regs next r = target.regs state r) ∧
      (∀ a, inRange (sp.toNat - target.retBytes) target.retBytes a = false →
        (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧
      (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm state i sym callee sp placed hget (hpc : state.pc = _)
    (hrun : state.exitStatus = none) hsym hc hsp _ _ _ _
  have noC : env.cEntryAt callee = none := by simpa [target] using hc
  have hstep := bl_step placed hget hpc hrun hsym
  rw [noC] at hstep
  exact ⟨_, hstep, rfl, by simpa [target, MachState.setReg] using hsp, by simp [MachState.setReg],
    fun b r hr => ite_eq_right (by rintro rfl; revert hr; cases b <;> decide), fun _ _ => rfl, rfl,
    fun _ => rfl,
    rfl, hrun⟩

/-- The registers a call of C does not clobber keep their values. -/
theorem returned_regs (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) {r : Reg}
    (kept : r ∉ callerSavedRegs) : (state.returned outcome next).regs r = state.regs r := by
  have x0 : r ≠ .x0 := by rintro rfl; exact kept (by decide)
  have x1 : r ≠ .x1 := by rintro rfl; exact kept (by decide)
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs, kept, x0, x1]

/-- A call of C leaves the exit status as it was. -/
theorem returned_exitStatus (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs]

/-- A call of C leaves its result words in `x0` and `x1`. -/
theorem returned_results (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64)
    (i : Nat) (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).regs [Reg.x0, .x1][i] = some outcome.results[i] := by
  unfold MachState.returned
  split
  · rename_i empty; simp [empty] at h
  · rename_i low empty
    have : i = 0 := by simp [empty] at h; omega
    subst this; simp [empty, MachState.setReg]
  · rename_i low high rest same
    rcases i with _ | _ | i
    · simp [same, MachState.setReg]
    · simp [same, MachState.setReg]
    · omega

/-- The argument words that `ArgsAt` places in registers `regs` and on the stack from `sp` up are
those `callC` reads. -/
theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)} {regs : List Reg}
    (hsp : state.regs .sp = some sp) (aligned : sp.toNat % 16 = 0)
    (regArgs : ∀ i (h : i < regs.length) (h' : i < args.length), state.regs regs[i] = some args[i])
    (stackArgs : ∀ i (h : i < args.length), regs.length ≤ i →
      target.wordAt state sp (8 * (i - regs.length)) = some args[i]) :
    (regs.take args.length).mapM state.regs = some (args.take regs.length) ∧
      (List.range (args.length - regs.length)).mapM (fun j => state.load .w8 .sp (8 * j)) =
        some (args.drop regs.length) := by
  refine ⟨mapM_some_iff.mpr ⟨by simp [Nat.min_comm], fun j h h' => ?_⟩,
    mapM_some_iff.mpr ⟨by simp, fun j h h' => ?_⟩⟩
  · simp only [List.getElem_take]
    exact regArgs j (by simp at h; omega) (by simp at h'; omega)
  · simp only [List.getElem_range, List.getElem_drop]
    have := stackArgs (regs.length + j) (by simp at h'; omega) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr,
      hsp, aligned, Flat.Width.bytes, target] using this

/-- **A call of C makes the call in one step, returning as its meaning says.** The step is
`callC`: it reads the argument words that `ArgsAt` places in `x0` to `x7` and on the stack, makes
the call that `cCallMeaning` gives on the machine's memory, which is the call Lin's view makes, and
returns with the results in `x0` and `x1`, the callee-saved registers and `sp` as they were. -/
theorem ccall_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args
      linMem hidden outcome,
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = some meaning →
    (target.kit.conv.hiddenArgs.isSome → target.cHiddenAt env callee = false) →
    target.regs state target.sp = some sp → sp.toNat % 16 = 0 → target.retBytes ≤ sp.toNat →
    (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    target.ArgsAt false state sp args →
    MemView linMem (target.mem state)
      (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
    meaning (target.world state) args linMem = some outcome →
    ∃ next, target.step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
        (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden outcome next := by
  intro env placement instrs asm state i sym callee sp meaning args linMem hidden outcome placed hget
    (hpc : state.pc = _) (hrun : state.exitStatus = none) hsym hc hnot hsp aligned _ _ _ _ argsAt view
    hmeaning
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, env.cEntryAt callee = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  have notHidden : entry.hiddenResult = false := by
    simpa [target, hentry] using hnot rfl
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ := SelTarget.cCallMeaning_view (hidden := fun a => hidden a ||
    inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have hsp' : state.regs .sp = some sp := hsp
  obtain ⟨regs, stack⟩ := callC_args (regs := cArgRegs) hsp' aligned argsAt.regArgs
    argsAt.stackArgs
  have called : callC env state entry (SelTarget.codeAddr placement asm (i + 1)) =
      some (state.returned machOut (SelTarget.codeAddr placement asm (i + 1))) := by
    have machine' : cCallMeaning env.oracle entry state.world args state.mem = some machOut :=
      machine
    rw [count] at regs stack
    simp [callC, hsp', aligned, notHidden, regs, stack, List.take_append_drop, machine']
  refine ⟨_, (bl_step placed hget hpc hrun hsym).trans (by rw [hentry]; exact called), ?_⟩
  exact SelTarget.ExitOk.of_cCall target rfl view hmeaning machine rfl
    ((returned_exitStatus state machOut (SelTarget.codeAddr placement asm (i + 1))).trans hrun)
    ((returned_regs state machOut (SelTarget.codeAddr placement asm (i + 1)) (by decide)).trans hsp)
    (fun r hr => returned_regs state machOut (SelTarget.codeAddr placement asm (i + 1)) ((by decide : ∀ r ∈ target.keptRegs, r ∉ callerSavedRegs) r hr))
    (fun j h h' => returned_results state machOut (SelTarget.codeAddr placement asm (i + 1)) j h (by
      have e : target.kit.conv.results.length = 2 := rfl
      omega)) rfl rfl
    fun _ => rfl

/-- **A call of C that returns through a hidden pointer makes the call in one step**: `callC`
reads the pointer from `x8`, the other argument words from `x0` to `x7` and the rest from the
stack, and returns with no result word in a register, the callee-saved registers and `sp` as they
were. -/
theorem hccall_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args
      linMem hidden outcome,
    target.kit.conv.hiddenArgs.isSome →
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = some meaning →
    target.cHiddenAt env callee = true →
    target.regs state target.sp = some sp → sp.toNat % 16 = 0 → target.retBytes ≤ sp.toNat →
    (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    target.ArgsAt true state sp args →
    MemView linMem (target.mem state)
      (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
    meaning (target.world state) args linMem = some outcome →
    ∃ next, target.step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
        (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden
        { outcome with results := [] } next := by
  intro env placement instrs asm state i sym callee sp meaning args linMem hidden outcome _
    placed hget (hpc : state.pc = _) (hrun : state.exitStatus = none) hsym hc isHidden hsp aligned
    _ _ _ _ argsAt view hmeaning
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, env.cEntryAt callee = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  have isHidden : entry.hiddenResult = true := by simpa [target, hentry] using isHidden
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ := SelTarget.cCallMeaning_view (hidden := fun a => hidden a ||
    inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have machine' : cCallMeaning env.oracle entry state.world args state.mem = some machOut := machine
  have hsp' : state.regs .sp = some sp := hsp
  obtain ⟨regs, stack⟩ := callC_args (regs := cHiddenArgRegs) hsp' aligned argsAt.regArgs
    argsAt.stackArgs
  have called : callC env state entry (SelTarget.codeAddr placement asm (i + 1)) =
      some (state.returned { machOut with results := [] }
        (SelTarget.codeAddr placement asm (i + 1))) := by
    rw [count] at regs stack
    simp [callC, hsp', aligned, isHidden, regs, stack, List.take_append_drop, machine']
  refine ⟨_, (bl_step placed hget hpc hrun hsym).trans (by rw [hentry]; exact called), ?_⟩
  exact SelTarget.ExitOk.of_cCallHidden target rfl view hmeaning machine rfl
    ((returned_exitStatus state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1))).trans hrun) ((returned_regs state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1)) (by decide)).trans hsp)
    (fun r hr => returned_regs state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1))
      ((by decide : ∀ r ∈ target.keptRegs, r ∉ callerSavedRegs) r hr)) rfl rfl fun _ => rfl

/-- **`svc` makes the system call.** At `svc` with the registers ready, the machine makes the call
the shared model makes, which ends the process at an exit and otherwise leaves its result in `x0`,
which `add x16, x0, #0` copies to `x16`. -/
theorem trap_step : ∀ env placement instrs asm state i vals outcome,
    target.Placed env placement instrs asm (target.mem state) → instrs[i]? = some target.kit.trap →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    target.trapReady state vals → (∀ a, target.undef state a = false) →
    (target.syscalls env).perform (target.oracle env) (target.world state) (target.mem state) vals =
      some outcome →
    ∃ next, target.step env state = some next ∧
      target.regs next target.sp = target.regs state target.sp ∧ target.world next = outcome.world ∧
      (linuxSyscallExits (vals.headD 0).toNat = true → (target.exitStatus next).isSome) ∧
      (linuxSyscallExits (vals.headD 0).toNat = false → target.exitStatus next = none ∧
        target.pc next = SelTarget.codeAddr placement asm (i + 1) ∧
        ∃ final, target.Straight target.kit.trapPost next final ∧
          target.regs final target.kit.resultScratch = outcome.results.head? ∧
          (∀ r, r ∉ target.kit.saveOrder → r ∉ target.kit.conv.scratch →
            target.regs final r = target.regs state r) ∧
          (∀ r, (target.regs state r).isSome → (target.regs final r).isSome) ∧
          target.mem final = outcome.mem ∧ (∀ a, target.undef final a = false) ∧
          target.world final = outcome.world ∧ target.exitStatus final = none) := by
  intro env placement instrs asm state i vals outcome placed hget hpc hrun hready _ hperform
  obtain ⟨number, rest, rfl, ready⟩ :=
    SyscallAbi.ready_of (abi := syscallAbi) (regs := state.regs) rfl rfl hready
  have hsys : syscallAbi.perform env.syscalls env.oracle
      { regs := state.regs, mem := state.mem, world := state.world } = _ :=
    SyscallAbi.perform_ready ready hperform
  have hstep := At.step ⟨placed, hrun, hpc⟩ hget (machInstr := .plain .svc) rfl rfl
  simp only [exec, execPlain, hsys, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] at hstep
  simp only [List.headD_cons]
  refine ⟨_, hstep, by simp [MachState.setReg], rfl, fun hexit => by simp [hexit],
    fun hexit => ⟨by simp [hexit], rfl, _, .cons _ _ _ _ _ rfl rfl (by simp [MachState.setReg,
    scratch0]) (.nil _), ?_, fun r => ?_, fun r => ?_, rfl, fun _ => trivial, rfl,
    by simp [hexit, MachState.setReg]⟩⟩
  · rw [perform_results hperform]; simp [kit, scratch0, MachState.setReg]
  · cases r <;> first | (intros; rfl) | (intro h; exact absurd (by decide) h) |
      (intro _ h; exact absurd (by decide) h)
  · cases r <;> first | exact id | exact fun _ => rfl

end Millipede.A64

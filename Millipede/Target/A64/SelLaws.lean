module

public import Millipede.Target.A64.SelectCorrect
import Millipede.Target.A64.RoundTripReloc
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

namespace Millipede.A64

open Millipede.Backend

/-- An instruction other than `ret` runs alike from any address, and sets the next address to the
one it is given. -/
private theorem execBasic_withPc (state : MachState) (pc next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic { state with pc } next instr =
      (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr with
  | ret => contradiction
  | b _
  | bcond _ _
  | bl _
  | label _
  | svc => rfl
  | cset _ _ =>
    simp only [execBasic]; cases Cond.eval _ _ <;> rfl
  | _ =>
    simp only [execBasic, MachState.load, MachState.store, MachState.setReg, MachState.addr,
      MachState.idxOffset, Option.bind_eq_bind, Option.pure_def, Option.map_bind, Option.bind_assoc,
      Option.map_some, Option.bind_some, Function.comp_def]

/-- The AArch64 assembler keeps the facts the shared proof of fetching needs. -/
public theorem fixedAsm_sound : fixedAsm.Sound where
  encode_length _ _ h := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  machInstrs_size labels instr _ _ h := by
    cases instr <;>
      first
      | (cases h; rfl)
      |
        (revert h; simp only [fixedAsm, machInstrAt]; cases findLabelOffset labels _ <;> rintro ⟨⟩;
         rfl)
  size_mod instr := by cases instr <;> (simp only [fixedAsm, instrLength]; try split) <;> rfl
  reloc instr _ _ h := by
    cases instr <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
public theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    fixedAsm.Placed env mem placement instrs asm :=
  let ⟨bytes, hpatch, hpiece⟩ := placed.placed
  ⟨placed.assembled, bytes, hpatch, { placed.codeIn _ hpiece with aligned := placed.aligned }⟩

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
private theorem step_fetched {env : MachEnv} {state : MachState} {word : List UInt8} {machInstr : MachInstr}
    (hrun : state.exitStatus = none) (hfetch : env.fetchBytes state.mem state.pc = some word)
    (henc : encodeBytes machInstr = some word) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstr := by
  simp only [step, hrun, fetch, hfetch, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some,
    show decode word = some machInstr by
        simpa only [List.append_nil] using decode_encodeBytes henc []]

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl h; cases instr <;> cases hctl; exact hget

/-- The machine running at instruction `pc` of a placed function. This is proof-only evidence. -/
public structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : target.Placed env placement instrs asm state.mem
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the instruction's -/
  pcAt : state.pc = SelTarget.codeAddr placement asm pc

/-- At an instruction without a relocation that stands for one machine instruction, the machine
executes that machine instruction, with the next instruction's address as the next. -/
public theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} (at_ : At env placement instrs asm state pc) {instr : Instr}
    (hget : instrs[pc]? = some instr) {machInstr : MachInstr}
    (hmach : fixedAsm.machInstrsAt asm.labels instr (asm.offsets.getD pc 0) = .ok [machInstr])
    (noReloc : fixedAsm.relocAt instr (asm.offsets.getD pc 0) = none) :
    step env state = exec env state (SelTarget.codeAddr placement asm (pc + 1)) machInstr := by
  have fixed := placedFixed at_.placed
  obtain ⟨_, hmach', hfetch⟩ := fixed.fetch_plain fixedAsm_sound hget noReloc
  cases hmach.symm.trans hmach'; obtain ⟨word, henc, hf⟩ := hfetch 0 (by simp)
  rw [FixedAsm.codeAddr_succ fixed.assembled hget, ← fixedAsm_sound.machInstrs_size _ _ _ _ hmach, ←
    at_.pcAt]
  exact
    step_fetched at_.running
      (by
        rw [at_.pcAt]; simpa [SelTarget.codeAddr] using hf)
      henc

/-- **AArch64's assembled bytes run as its instructions, one machine step for each.** From the
address of an instruction of a placed function, the machine takes the step `stepCode` takes, in one
step or, for a label, none. -/
public theorem codeStep {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} {next : target.CodeStep}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsToIn env state (target.withPc next.state (SelTarget.codeAddr placement asm next.pc))
      1 := by
  have hlabel {l k} (hk : target.labelIndex instrs l = some k) :=
    FixedAsm.label_offset (placedFixed placed).assembled (labelIndex_label hk) rfl
  have at_ : At env placement instrs asm state pc := ⟨placed, hrun, hpc⟩
  unfold SelTarget.stepCode at hstep; split at hstep; · cases hstep
  rename_i instr hget
  cases instr
  case label l =>
    cases hstep;
    exact
      ⟨0, by omega, by
        simp [SelTarget.stepN, FixedAsm.codeAddr_succ (placedFixed placed).assembled hget, ← hpc,
          fixedAsm],
        by
        intros; omega⟩
  case b l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact
      SelTarget.runs_one_le
        ((at_.step hget
              (by
                simp [fixedAsm, machInstrAt, hlabel hk]; rfl)
              rfl).trans
          (by simp [exec, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]))
  case bcond cond l =>
    cases hfound : findLabelOffset asm.labels l with
    | error =>
      obtain ⟨_, hmach, -⟩ := (placedFixed placed).fetch_plain fixedAsm_sound hget rfl;
      simp [fixedAsm, machInstrAt, hfound] at hmach; cases hmach
    | ok
      found =>
      refine
        SelTarget.runs_one_le
          ((at_.step hget (machInstr := .bcondRel cond (found - asm.offsets.getD pc 0))
                (by
                  simp [fixedAsm, machInstrAt, hfound]; rfl)
                rfl).trans
            ?_)
      obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep; cases taken
      · cases hstep; simp [exec, hholds]
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep; cases (hlabel hk).symm.trans hfound;
        simp [exec, hholds, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]
  case bl | ret | svc => cases hstep
  all_goals
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact
      SelTarget.runs_one_le
        ((at_.step hget rfl rfl).trans
          (by
            simp only [exec, execPlain];
            exact
              (execBasic_withPc state state.pc _ _ _ (by nofun)).trans
                (congrArg (Option.map _) hafter)))

/-- Each plain instruction of AArch64 is at most one machine step. -/
public theorem oneStep : target.OneStep := fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
  codeStep placed hrun hpc (SelTarget.stepCode_plain hget plain ran)

/-- A plain instruction keeps the exit status, the events, the regions and every byte that may not
be written. -/
public theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧
      after.world = state.world ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr with
  | str _ _ _
    _ =>
    obtain ⟨_, -, _, ⟨_, -, _, hs, rfl⟩, rfl⟩ := by
      simpa only [execBasic, MachState.store, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] using h
    exact ⟨rfl, rfl, .of_storeWord hs⟩
  | strIdx _ _ _ _
    _ =>
    obtain ⟨_, -, _, -, _, ⟨_, -, _, hs, rfl⟩, rfl⟩ := by
      simpa only [execBasic, MachState.store, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] using h
    exact ⟨rfl, rfl, .of_storeWord hs⟩
  | cset _
    _ =>
    obtain ⟨_, -, rfl⟩ := by
      simpa only [execBasic, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] using h
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩
  | b _
  | bcond _ _
  | bl _
  | label _
  | svc => cases h
  | _ =>
    simp only [execBasic, MachState.load, Option.bind_eq_bind, Option.pure_def] at h
    (repeat (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h)); cases h
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
public theorem callC_outcome {env : MachEnv} {state final : MachState} {entry : CEntry} {next : BitVec 64}
    (h : callC env state entry next = some final) :
    ∃ args outcome,
      cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
        final =
          state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
            next := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at h; obtain ⟨_, _, h⟩ := h; split at h;
  · simp at h
  obtain ⟨_, _, _, _, o, hc, rfl⟩ :=
    (by simpa only [Option.bind_eq_some_iff, Option.some.injEq] using h);
  exact ⟨_, o, hc, rfl⟩

/-- A step of the machine keeps the regions and every byte that may not be written. -/
public theorem step_kept {env : MachEnv} {state next : MachState} (h : step env state = some next) :
    SelTarget.MemKept state.mem next.mem := by
  simp only [step, Option.bind_eq_bind] at h; split at h; · cases h
  obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h;
  cases machInstr with
  | plain instr =>
    cases instr <;> simp only [exec, execPlain] at hexec
    case svc =>
      obtain ⟨_, hperform, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec; exact .of_perform hperform
    all_goals exact (execBasic_kept hexec).2.2
  | bcondRel =>
    obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec; exact ⟨rfl, fun _ _ => rfl⟩
  | blRel =>
    simp only [exec] at hexec; split at hexec
    · obtain ⟨_, _, hcall, rfl⟩ := callC_outcome hexec; split <;> exact .of_cCallMeaning hcall
    · cases hexec; exact ⟨rfl, fun _ _ => rfl⟩
  | _ =>
    cases hexec; exact ⟨rfl, fun _ _ => rfl⟩

/-- The register numbers of liveness name the registers. -/
private theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

private theorem reg_all {p : Reg → Bool} (h : (List.range 32).all (fun i => p (Reg.ofNum i)) = true)
    (r : Reg) : p r = true := by
  rw [← Reg.ofNum_num r]
  exact List.all_eq_true.mp h r.num (List.mem_range.mpr (by cases r <;> decide))

/-- **AArch64's machine and registers obey the laws selection needs.** -/
public theorem laws : target.Laws := by
  constructor
  case exec_withPc =>
    exact fun state addr instr hctl =>
      execBasic_withPc state addr addr _ instr
        (by
          rintro rfl; simp [target] at hctl)
  case branch_withPc =>
    exact fun instr _ _ _ _ h => by
      cases instr <;> cases h; rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2.2
  case step_kept => exact fun _ _ _ => step_kept
  case assembledRuns =>
    exact fun _ _ _ _ _ _ _ placed hrun hpc hstep =>
      (codeStep placed hrun hpc hstep).runsTo (by omega)
  case offset_zero => exact fun _ _ h => FixedAsm.offset_zero h
  case call_symbol =>
    exact fun _ _ asm _ i sym h hpatch hget =>
      FixedAsm.reloc_symbol fixedAsm_sound h hpatch hget (reloc :=
        ⟨asm.offsets.getD i 0, sym, .call26, 0⟩) rfl
  case regNum_inj =>
    exact fun r r' h =>
      (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  case regNum_lt =>
    exact fun r => of_decide_eq_true (reg_all (p := fun r => decide (r.num < 32)) (by decide) r)
  case saved_ok =>
    exact fun r =>
      of_decide_eq_true
        (reg_all (p := fun r =>
          decide
            (r ∉ regConv.reserved →
              r ∉ regConv.scratch →
              (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
                ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved)))
          (by decide) r)
  case resultScratch_kept => exact .inl rfl
  all_goals
    first
    | (intros; rfl)
    | decide

/-- **`ret` returns.** At `ret`, the machine goes to the address in `x30` and changes nothing
else. -/
public theorem ret_step :
    ∀ env placement instrs asm state i retAddr (sp : BitVec 64),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some target.kit.ret →
        target.pc state = SelTarget.codeAddr placement asm i →
        target.exitStatus state = none →
        target.retAt state retAddr →
        target.regs state target.sp = some sp →
        ∃ next,
          target.step env state = some next ∧
            target.pc next = retAddr ∧
            target.regs next target.sp = some (sp + BitVec.ofNat 64 target.retBytes) ∧
            (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
            target.mem next = target.mem state ∧
            target.undef next = target.undef state ∧
            target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun
    (hret : state.regs .x30 = _) hsp
  refine
    ⟨{ state with pc := retAddr },
      (At.step ⟨placed, hrun, hpc⟩ hget (machInstr := .plain .ret) rfl rfl).trans
        (by simp [exec, execPlain, execBasic, hret]),
      rfl, by simpa [target] using hsp, fun _ _ => rfl, rfl, rfl, rfl, hrun⟩

/-- **`bl` calls.** At `bl sym`, the machine jumps to the symbol's address, through the field the
linker patched. A call of the entry of a C function is one step, `callC`, and otherwise the step
puts the return address, the next instruction's, in `x30`. -/
private theorem bl_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {callee : Nat}
    (placed : target.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i) (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) :
    step env state =
      match env.cEntryAt callee with
      | some entry => callC env state entry (SelTarget.codeAddr placement asm (i + 1))
      | none =>
        some
          { state.setReg .x30 (SelTarget.codeAddr placement asm (i + 1)) with
            pc := BitVec.ofNat 64 callee } := by
  obtain ⟨_, ⟨address, haddress, hok⟩, _, hfetch⟩ :=
    (placedFixed placed).fetch_reloc fixedAsm_sound hget (reloc :=
      ⟨asm.offsets.getD i 0, sym, .call26, 0⟩) rfl
  cases hsym.symm.trans haddress
  rw [step_fetched hrun
      (by
        rw [hpc]; exact hfetch)
      (call26_field hok)]
  simp only [exec,
    show
        state.pc + BitVec.ofInt 64 ((callee : Int) - ↑(placement.codeBase + asm.offsets.getD i 0)) =
          BitVec.ofNat 64 callee
        by
        simpa [hpc, SelTarget.codeAddr] using
          ofNat_add_ofInt_sub 0 (placement.codeBase + asm.offsets.getD i 0) callee,
    show state.pc + BitVec.ofNat 64 instrLength = SelTarget.codeAddr placement asm (i + 1) by
        simp [FixedAsm.codeAddr_succ (placedFixed placed).assembled hget, ← hpc, fixedAsm, kit,
          instrLength],
    MachEnv.cEntryAt_ofNat]
  cases env.cEntryAt callee <;> rfl

/-- **`bl` calls.** At `bl sym` to an address that is no entry of a C function, the machine jumps
to the symbol's address with the return address, the next instruction's, in `x30`. -/
public theorem call_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 64),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = none →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        ∃ next,
          target.step env state = some next ∧
            target.pc next = BitVec.ofNat 64 callee ∧
            target.regs next target.sp = some (sp - BitVec.ofNat 64 target.retBytes) ∧
            target.retAt next (SelTarget.codeAddr placement asm (i + 1)) ∧
            (∀ hiddenResult r,
              r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
                target.regs next r = target.regs state r) ∧
            (∀ a,
              inRange (sp.toNat - target.retBytes) target.retBytes a = false →
                (target.mem next).bytes a = (target.mem state).bytes a) ∧
            (target.mem next).regions = (target.mem state).regions ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm state i sym callee sp placed hget (hpc : state.pc = _)
    (hrun : state.exitStatus = none) hsym hc hsp _ _ _ _
  have hstep := bl_step placed hget hpc hrun hsym;
  rw [show env.cEntryAt callee = none by simpa [target] using hc] at hstep
  exact
    ⟨_, hstep, rfl, by simpa [target, MachState.setReg] using hsp, by simp [MachState.setReg],
      fun b r hr =>
      ite_eq_right
        (by
          rintro rfl; revert hr; cases b <;> decide),
      fun _ _ => rfl, rfl, fun _ => rfl, rfl, hrun⟩

/-- The registers a call of C does not clobber keep their values. -/
private theorem returned_regs (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) {r : Reg}
    (kept : r ∉ callerSavedRegs) : (state.returned outcome next).regs r = state.regs r := by
  have x0 : r ≠ .x0 :=
    (by
      rintro rfl; exact kept (by decide))
  have x1 : r ≠ .x1 :=
    (by
      rintro rfl; exact kept (by decide))
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs, kept, x0, x1]

/-- A call of C leaves the exit status as it was. -/
public theorem returned_exitStatus (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned
  split <;> rfl

/-- A call of C leaves its result words in `x0` and `x1`. -/
private theorem returned_results (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) (i : Nat)
    (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).regs [Reg.x0, .x1][i] = some outcome.results[i] := by
  unfold MachState.returned; split
  · rename_i heq; simp [heq] at h
  · rename_i _ heq;
    obtain rfl : i = 0 :=
      (by
        simp [heq] at h; omega);
    simp [heq, MachState.setReg]
  · rcases i with _ | _ | i <;>
      first
      | (simp_all [MachState.setReg]; done)
      | omega

/-- The argument words that `ArgsAt` places in registers `regs` and on the stack from `sp` up are
those `callC` reads. -/
private theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)} {regs : List Reg}
    (hsp : state.regs .sp = some sp) (aligned : sp.toNat % 16 = 0)
    (regArgs : ∀ i (h : i < regs.length) (h' : i < args.length), state.regs regs[i] = some args[i])
    (stackArgs :
      ∀ i (h : i < args.length),
        regs.length ≤ i → target.wordAt state sp (8 * (i - regs.length)) = some args[i]) :
    (regs.take args.length).mapM state.regs = some (args.take regs.length) ∧
      (List.range (args.length - regs.length)).mapM (fun j => state.load .w8 .sp (8 * j)) =
        some (args.drop regs.length) := by
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simp only [List.getElem_take];
          exact
            regArgs j
              (by
                simp at h; omega)
              (by
                simp at h'; omega)⟩,
      mapM_some_iff.mpr ⟨by simp, fun j _ h' => ?_⟩⟩
  have :=
    stackArgs (regs.length + j)
      (by
        simp at h'; omega)
      (by omega);
  rw [Nat.add_sub_cancel_left] at this
  simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr, hsp,
    aligned, Flat.Width.bytes, target] using this

private theorem ccall_step_aux
    {env placement instrs asm state i sym callee sp meaning args linMem hidden outcome}
    (isHidden : Bool) (placed : target.Placed env placement instrs asm (target.mem state))
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : target.pc state = SelTarget.codeAddr placement asm i)
    (hrun : target.exitStatus state = none) (hsym : placement.symbolAddr sym = some callee)
    (hc : target.cCall env callee = some meaning) (hres : target.cHiddenAt env callee = isHidden)
    (hsp : target.regs state target.sp = some sp) (aligned : sp.toNat % 16 = 0)
    (argsAt : target.ArgsAt isHidden state sp args)
    (view :
      MemView linMem (target.mem state)
        (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a))
    (hmeaning : meaning (target.world state) args linMem = some outcome) :
    ∃ next,
      target.step env state = some next ∧
        target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
          (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden
          (if isHidden then { outcome with results := [] } else outcome) next := by
  obtain ⟨entry, hentry, rfl⟩ :
    ∃ entry, env.cEntryAt callee = some entry ∧ cCallMeaning env.oracle entry = meaning := by
    simpa [target] using hc
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (hidden := fun a =>
      hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have regArgs := argsAt.regArgs; have stackArgs := argsAt.stackArgs
  rw [show target.kit.conv.argRegs isHidden = if isHidden then cHiddenArgRegs else cArgRegs by
      cases isHidden <;> rfl] at regArgs stackArgs
  obtain ⟨regs, stack⟩ := callC_args hsp aligned regArgs stackArgs
  let resMach := if isHidden then { machOut with results := [] } else machOut;
  let pcNext := SelTarget.codeAddr placement asm (i + 1)
  have hiddenEq : entry.hiddenResult = isHidden := by simpa [target, hentry] using hres
  have called : callC env state entry pcNext = some (state.returned resMach pcNext) := by
    rw [count] at regs stack;
    cases isHidden <;> simp at regs stack <;>
      simp [callC, show state.regs .sp = some sp from hsp, aligned, hiddenEq, resMach, regs, stack,
        List.take_append_drop,
        show cCallMeaning env.oracle entry state.world args state.mem = some machOut from machine]
  have ok := fun {r} (hr : r ∉ callerSavedRegs) => returned_regs state resMach pcNext hr
  have ex := (returned_exitStatus state resMach pcNext).trans hrun;
  have spOk := (ok (by decide)).trans hsp
  have svOk := fun r hr => ok ((by decide : ∀ r ∈ target.keptRegs, r ∉ callerSavedRegs) r hr)
  refine
    ⟨_,
      (bl_step placed hget hpc hrun hsym).trans
        (by
          rw [hentry]; exact called),
      ?_⟩
  cases isHidden
  · exact
      SelTarget.ExitOk.of_cCall target rfl view hmeaning machine rfl ex spOk svOk
        (fun j h _ =>
          returned_results state machOut pcNext j h
            (by
              have e : target.kit.conv.results.length = 2 := rfl; omega))
        rfl rfl fun _ => rfl
  · exact
      SelTarget.ExitOk.of_cCallHidden target rfl view hmeaning machine rfl ex spOk svOk rfl rfl
        fun _ => rfl

/-- **A call of C makes the call in one step, returning as its meaning says.** The step is
`callC`: it reads the argument words that `ArgsAt` places in `x0` to `x7` and on the stack, makes
the call that `cCallMeaning` gives on the machine's memory, which is the call Lin's view makes, and
returns with the results in `x0` and `x1`, the callee-saved registers and `sp` as they were. -/
public theorem ccall_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args linMem hidden
      outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = some meaning →
        (target.kit.conv.hiddenArgs.isSome → target.cHiddenAt env callee = false) →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        target.ArgsAt false state sp args →
        MemView linMem (target.mem state)
          (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
        meaning (target.world state) args linMem = some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden outcome next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc hnot hsp aligned _ _ _ _ argsAt view
    hmeaning =>
  ccall_step_aux false placed hget hpc hrun hsym hc (hnot rfl) hsp aligned argsAt view hmeaning

/-- **A call of C that returns through a hidden pointer makes the call in one step**: `callC`
reads the pointer from `x8`, the other argument words from `x0` to `x7` and the rest from the
stack, and returns with no result word in a register, the callee-saved registers and `sp` as they
were. -/
public theorem hccall_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args linMem hidden
      outcome,
      target.kit.conv.hiddenArgs.isSome →
        target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i →
        target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        target.cCall env callee = some meaning →
        target.cHiddenAt env callee = true →
        target.regs state target.sp = some sp →
        sp.toNat % 16 = 0 →
        target.retBytes ≤ sp.toNat →
        (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
        (∀ a, target.undef state a = false) →
        (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
        target.ArgsAt true state sp args →
        MemView linMem (target.mem state)
          (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
        meaning (target.world state) args linMem = some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden
              { outcome with results := [] } next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc isHidden hsp aligned _ _ _ _ argsAt
    view hmeaning =>
  ccall_step_aux true placed hget hpc hrun hsym hc isHidden hsp aligned argsAt view hmeaning

/-- **`svc` makes the system call.** At `svc` with the registers ready, the machine makes the call
the shared model makes, which ends the process at an exit and otherwise leaves its result in `x0`,
which `add x16, x0, #0` copies to `x16`. -/
public theorem trap_step :
    ∀ env placement instrs asm state i vals outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some target.kit.trap →
        target.pc state = SelTarget.codeAddr placement asm i →
        target.exitStatus state = none →
        target.trapReady state vals →
        (∀ a, target.undef state a = false) →
        (target.syscalls env).perform (target.oracle env) (target.world state) (target.mem state)
            vals =
          some outcome →
        ∃ next,
          target.step env state = some next ∧
            target.regs next target.sp = target.regs state target.sp ∧
            target.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (target.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              target.exitStatus next = none ∧
                target.pc next = SelTarget.codeAddr placement asm (i + 1) ∧
                ∃ final,
                  target.Straight target.kit.trapPost next final ∧
                    target.regs final target.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ target.kit.saveOrder →
                        r ∉ target.kit.conv.scratch → target.regs final r = target.regs state r) ∧
                    (∀ r, (target.regs state r).isSome → (target.regs final r).isSome) ∧
                    target.mem final = outcome.mem ∧
                    (∀ a, target.undef final a = false) ∧
                    target.world final = outcome.world ∧ target.exitStatus final = none) := by
  intro env placement instrs asm state i vals outcome placed hget hpc hrun hready _ hperform
  obtain ⟨number, rest, rfl, ready⟩ :=
    SyscallAbi.ready_of (abi := syscallAbi) (regs := state.regs) rfl rfl hready (by decide)
  have hsys :
    syscallAbi.perform env.syscalls env.oracle
        { regs := state.regs, mem := state.mem, world := state.world } =
      _ :=
    SyscallAbi.perform_ready ready hperform
  have hstep := At.step ⟨placed, hrun, hpc⟩ hget (machInstr := .plain .svc) rfl rfl
  simp only [exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at hstep;
  simp only [List.headD_cons]
  refine
    ⟨_, hstep, by simp [MachState.setReg], rfl, fun he => by simp [he], fun he =>
      ⟨by simp [he], rfl, _,
        .cons _ _ _ _ _ rfl rfl (by simp [MachState.setReg, scratch0]) (.nil _), by
        rw [perform_results hperform]; simp [kit, scratch0, MachState.setReg], fun r h1 h2 => by
        simp [MachState.setReg, scratch0, show r ≠ .x0 from fun e => h1 (e ▸ by decide),
          show r ≠ .x16 from fun e => h2 (e ▸ by decide)],
        fun r hr => by
        by_cases h16 : r = .x16 <;> by_cases h0 : r = .x0 <;>
          simp [MachState.setReg, scratch0, h16, h0];
        exact hr, rfl, fun _ => trivial, rfl, by simp [he, MachState.setReg]⟩⟩

end Millipede.A64

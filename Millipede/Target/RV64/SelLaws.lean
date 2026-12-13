module

public import Millipede.Target.RV64.SelPatterns
public import Millipede.Target.RV64.RoundTripReloc
public import Millipede.Backend.FixedAsmRuns
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of RISC-V selection

`laws` proves `Backend.SelTarget.Laws` for `target`: the model's laws, the register facts, which
`decide` checks, and `assembledRuns`, that the placed bytes of an assembled function step as its
instructions do. A long conditional branch is two machine instructions, the inverted branch over a
`jal zero`, so when it is taken the machine takes two steps, the first of which only moves the
next address. `assembledRuns` rests on the shared `FixedAsm.Placed.fetch_plain`, with
`fixedAsm_sound` for the assembler's facts with either kind of branch, and `decode_encodeBytes` to
read the fetched bytes back.

`ret_step`, `call_step`, `ccall_step` and `trap_step` are the machine-step fields of
`Backend.SelTarget.Patterns` for `target`. A call fetches the field the linker patched, which
`jal_field` shows is the encoding of `jal ra`, and its return address is even, as `ret` needs, so
it returns there. `ecall` makes the call that `Backend.SyscallAbi.perform_ready` describes. A `jal ra` to the entry
of a C function is one step, `callC`, whose result `ccall_step` states with the shared
`ExitOk.of_cCall`.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend

/-- Whether a function's branches are long: the assembler's choice for a function of 4 KiB or
more. -/
def asmLong (instrs : List Instr) : Bool := 4096 ≤ ((fixedAsm false).offsets instrs 0).getLastD 0

/-- Setting a register other than `zero` sets it, and setting `zero` sets nothing. -/
@[simp] theorem setReg_regs (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).regs = if reg = .zero then state.regs
      else fun other => if other = reg then some value else state.regs other := by
  unfold MachState.setReg; split <;> rfl

/-- An instruction other than `ret` runs alike from any address, and sets the next address to the
one it is given. -/
theorem execBasic_next (state : MachState) (pc next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic { state with pc } next instr =
      (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr <;> simp_all [execBasic, Option.map_bind, Function.comp_def, MachState.store,
    MachState.addr, MachState.load, MachState.get, Option.bind_assoc]

/-- The RISC-V assembler keeps the facts the shared proof of fetching needs, with short branches
or long. -/
theorem fixedAsm_sound (long : Bool) : (fixedAsm long).Sound where
  encode_length machInstr word h := by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr <;> cases long <;> simp [fixedAsm, machInstrsAt, bind, Except.bind] at h <;>
      (try split at h) <;> cases h <;> rfl
  size_mod instr := by cases instr <;> (try cases long) <;> simp [fixedAsm, instrLength]
  reloc instr offset reloc h := by
    cases instr <;> simp [fixedAsm] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    (fixedAsm (asmLong instrs)).Placed env mem placement instrs asm := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have hcode := placed.codeIn _ hpiece
  exact ⟨placed.assembled, bytes, hpatch, hcode.bytesAt, hcode.fetchable, hcode.noWrap,
    placed.aligned⟩

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
theorem step_fetched {env : MachEnv} {state : MachState} {word : List UInt8}
    {machInstr : MachInstr} (hrun : state.exitStatus = none)
    (hfetch : env.fetchBytes state.mem state.pc = some word) (henc : encodeBytes machInstr = some word) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstr := by
  have hdecode := decode_encodeBytes henc []
  rw [List.append_nil] at hdecode
  simp [step, hrun, fetch, hfetch, hdecode]

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl h
  cases instr <;> simp [target] at hctl
  rwa [hctl] at hget

/-- The machine running at the `j`th machine instruction of instruction `i`, which is `instr`, of a
placed function. This is proof-only evidence. -/
structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i j : Nat) (instr : Instr) : Prop where
  /-- the function is placed in the state's memory -/
  placed : (fixedAsm (asmLong instrs)).Placed env state.mem placement instrs asm
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the machine instruction's -/
  pcAt : state.pc = BitVec.ofNat 64 (placement.codeBase + (asm.offsets.getD i 0 + 4 * j))
  /-- instruction `i` is `instr` -/
  get : instrs[i]? = some instr

/-- At the `j`th machine instruction of an instruction without a relocation, the machine executes
that machine instruction. -/
theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i j : Nat} {instr : Instr} {machInstrs : List MachInstr}
    (at_ : At env placement instrs asm state i j instr)
    (hmach : (fixedAsm (asmLong instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
      .ok machInstrs)
    (noReloc : (fixedAsm (asmLong instrs)).relocAt instr (asm.offsets.getD i 0) = none)
    (hj : j < machInstrs.length) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstrs[j] := by
  obtain ⟨_, hmach', hfetch⟩ := at_.placed.fetch_plain (fixedAsm_sound _) at_.get noReloc
  cases hmach.symm.trans hmach'
  obtain ⟨word, henc, hf⟩ := hfetch j hj
  exact step_fetched at_.running (at_.pcAt ▸ hf) henc

/-- An inverted condition holds exactly when the condition does not. -/
theorem Cond.eval_invert (cond : Cond) (lhs rhs : BitVec 64) :
    cond.invert.eval lhs rhs = !cond.eval lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- **A plain instruction takes one step.** At the address of a plain instruction of a placed
function, the machine takes the step the instruction takes, to the address after it. -/
theorem plain_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state after : MachState} {pc : Nat} {instr : Instr}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc) (hget : instrs[pc]? = some instr)
    (plain : target.ctl instr = .plain) (hafter : target.exec state instr = some after) :
    step env state = some { after with pc := SelTarget.codeAddr placement asm (pc + 1) } := by
  have fixed := placedFixed placed
  have at_ : At env placement instrs asm state pc 0 instr :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  cases instr
  case label | j | branch | call | ret | ecall => exact absurd plain (by simp [target])
  all_goals
    rw [target_exec] at hafter
    rw [at_.step rfl rfl (by simp), FixedAsm.codeAddr_succ fixed.assembled hget placement, ← hpc]
    simp only [List.getElem_cons_zero, exec, execPlain]
    rw [execBasic_next state state.pc _ state.pc, hafter]
    · rfl
    · nofun

/-- **A jump takes one step.** At a `j` of a placed function, the machine goes to the address of
its label in one step. -/
theorem j_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc l k : Nat}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc) (hget : instrs[pc]? = some (.j l))
    (hk : target.labelIndex instrs l = some k) :
    step env state = some { state with pc := SelTarget.codeAddr placement asm k } := by
  have fixed := placedFixed placed
  have at_ : At env placement instrs asm state pc 0 (.j l) :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
  rw [at_.step (by simp [fixedAsm, machInstrsAt, hoffset]; rfl) rfl (by simp)]
  simp [exec, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub, MachState.setReg]

/-- **RISC-V's assembled bytes run as its instructions.** From the address of an instruction of a
placed function, the machine takes the step `stepCode` takes, in one step, none for a label, or
two for a long branch taken, whose first step only moves the next address. The proof fetches
each machine instruction with `At.step`. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsTo env state (target.withPc next.state (SelTarget.codeAddr placement asm next.pc)) := by
  have fixed := placedFixed placed
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  have at_ : At env placement instrs asm state pc 0 instr :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  cases instr
  case label l =>
    cases hstep
    refine ⟨0, by omega, ?_, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
    change some state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
    simp [FixedAsm.codeAddr_succ fixed.assembled hget, ← hpc, fixedAsm]
  case j l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (j_step placed hrun hpc hget hk)
  case branch cond lhs rhs l =>
    obtain ⟨found, hfound⟩ : ∃ found, findLabelOffset asm.labels l = .ok found := by
      obtain ⟨_, hmach, -⟩ := fixed.fetch_plain (fixedAsm_sound _) hget rfl
      cases h : findLabelOffset asm.labels l <;>
        simp [fixedAsm, machInstrsAt, h, bind, Except.bind] at hmach ⊢
    have hmach : (fixedAsm (asmLong instrs)).machInstrsAt asm.labels (.branch cond lhs rhs l)
        (asm.offsets.getD pc 0) = .ok (if asmLong instrs then [.branchRel cond.invert lhs rhs 8,
          .jalRel .zero ((found : Int) - ↑(asm.offsets.getD pc 0 + 4 * 1))]
        else [.branchRel cond lhs rhs (found - (asm.offsets.getD pc 0 : Int))]) := by
      cases asmLong instrs <;> simp [fixedAsm, machInstrsAt, hfound] <;> rfl
    have hfirst := at_.step hmach rfl (by split <;> simp)
    obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    change ((state.get lhs).bind fun x => (state.get rhs).bind fun y => some (cond.eval x y)) =
      some taken at hholds
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hholds
    obtain ⟨lv, hl, rv, hr, rfl⟩ := hholds
    cases htaken : cond.eval lv rv <;> simp only [htaken] at hstep
    · -- not taken, the branch goes to the next instruction in one step
      cases hstep
      refine SelTarget.runs_one ?_
      change step env state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
      rw [hfirst, FixedAsm.codeAddr_succ fixed.assembled hget, ← hpc]
      cases asmLong instrs <;> simp [exec, hl, hr, htaken, Cond.eval_invert, fixedAsm, instrLength]
    -- taken, the branch goes to its label's offset, in two steps when long
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
    rw [hfound] at hoffset
    cases hoffset
    cases hlong : asmLong instrs
    · refine SelTarget.runs_one ?_
      change step env state = some { state with pc := SelTarget.codeAddr placement asm k }
      rw [hfirst]
      simp [hlong, exec, hl, hr, htaken, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub]
    have at1 : At env placement instrs asm { state with pc := state.pc + BitVec.ofNat 64 instrLength }
        pc 1 _ := ⟨fixed, hrun, by simp [at_.pcAt, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc],
          hget⟩
    refine SelTarget.runs_two (middle := { state with pc := state.pc + BitVec.ofNat 64 instrLength })
      (by change step env state = _; rw [hfirst]
          simp [hlong, exec, hl, hr, htaken, Cond.eval_invert]; rfl)
      rfl ?_
    change step env _ = some { state with pc := SelTarget.codeAddr placement asm k }
    rw [at1.step hmach rfl (by simp [hlong])]
    simp only [hlong, ite_true, List.getElem_cons_succ, List.getElem_cons_zero, exec]
    rw [show state.pc + BitVec.ofNat 64 instrLength = _ from at1.pcAt, ofNat_add_ofInt_sub]
    simp [SelTarget.codeAddr]
  case call | ret | ecall => simp [target] at hstep
  all_goals
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (plain_step placed hrun hpc hget rfl hafter)

/-- A plain instruction keeps the exit status, the regions and every byte that may not be
written. -/
theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr <;> simp [execBasic, MachState.store, MachState.load, Option.bind_eq_some_iff] at h
  case store =>
    obtain ⟨_, -, _, ⟨_, -, _, hstore, rfl⟩, rfl⟩ := h
    exact ⟨rfl, SelTarget.MemKept.of_storeWord hstore⟩
  all_goals repeat (obtain ⟨_, _, h⟩ := h)
  all_goals exact ⟨by simp, ⟨rfl, fun _ _ => rfl⟩⟩

/-- The register numbers of liveness name the registers. -/
theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

/-- A register outside the reserved and scratch registers is caller-saved or callee-saved, and not
both. -/
theorem regConv_saved (r : Reg) : r ∉ regConv.reserved → r ∉ regConv.scratch →
    (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
      ¬ (r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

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

/-- **RISC-V's machine and registers obey the laws selection needs.** -/
theorem laws : target.Laws := by
  constructor
  case exec_withPc =>
    exact fun state addr instr hctl =>
      execBasic_next state addr addr _ _ (by rintro rfl; simp [target] at hctl)
  case branch_withPc =>
    intro instr holds l state addr h
    cases instr <;> simp [target] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2
  case step_kept =>
    intro env (state : MachState) (next : MachState) h
    change step env state = some next at h
    simp only [step, Option.bind_eq_bind] at h
    split at h
    · cases h
    obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h
    cases machInstr with
    | plain instr =>
      cases instr <;> simp only [exec, execPlain] at hexec
      case ecall =>
        cases hperform : syscallAbi.perform env.syscalls env.oracle
          { regs := state.get, mem := state.mem, world := state.world } with
        | none => simp [hperform] at hexec
        | some effect =>
          simp only [hperform] at hexec
          cases hexec
          exact SelTarget.MemKept.of_perform hperform
      all_goals exact (execBasic_kept hexec).2
    | jalRel rd offset =>
      simp only [exec] at hexec
      split at hexec
      · obtain ⟨_, outcome, hcall, rfl⟩ := callC_outcome hexec
        split <;> exact SelTarget.MemKept.of_cCallMeaning hcall
      · cases hexec; exact ⟨by simp, fun _ _ => by simp⟩
    | branchRel =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hexec
      obtain ⟨_, -, _, -, rfl⟩ := hexec
      exact ⟨rfl, fun _ _ => rfl⟩
  case assembledRuns => exact assembledRuns
  case offset_zero => exact fun _ _ h => FixedAsm.offset_zero h
  case call_symbol =>
    exact fun placement instrs asm _ i sym h hpatch hget => FixedAsm.reloc_symbol
      (fixedAsm_sound _) h hpatch hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  case regNum_inj =>
    intro r r' h
    exact (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  case regNum_lt => intro r; cases r <;> decide
  case saved_ok => exact regConv_saved
  case resultScratch_kept => exact .inl rfl
  all_goals first | (intros; rfl) | decide

/-! ## The machine steps of selection's patterns -/

/-- An even address keeps its value when bit 0 is cleared. -/
theorem and_not_one (addr : BitVec 64) (even : addr.toNat % 2 = 0) : addr &&& ~~~1#64 = addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit, even]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, BitVec.getLsbD_one]; simp

/-- **`ret` returns.** At `ret`, the machine goes to the address in `ra`, which is even, and
changes nothing else. -/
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
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp
  change state.pc = _ at hpc
  have at_ : At env placement instrs asm state i 0 .ret :=
    ⟨placedFixed placed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  obtain ⟨hra, heven⟩ : state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := hret
  refine ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [target, MachState.get] using hsp,
    fun _ _ => rfl, rfl, rfl, rfl, hrun⟩
  change step env state = _
  rw [at_.step (machInstrs := [.plain .ret]) rfl rfl (by simp)]
  simp at heven
  simp [exec, execPlain, execBasic, hra, heven]
  rfl

/-- **`jal ra` calls.** At a call, the machine jumps to the symbol's address, through the field the
linker patched. A call of the entry of a C function is one step, `callC`, and otherwise the step
puts the return address, the next instruction's, in `ra`. -/
theorem call_stepped {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {callee : Nat}
    (placed : target.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i) (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) :
    step env state = match env.cEntryAt callee with
      | some entry => callC env state entry (SelTarget.codeAddr placement asm (i + 1))
      | none => some { state.setReg .ra (SelTarget.codeAddr placement asm (i + 1)) with
          pc := BitVec.ofNat 64 callee } := by
  have fixed := placedFixed placed
  obtain ⟨field, ⟨address, haddress, hok⟩, hoffset, hfetch⟩ :=
    fixed.fetch_reloc (fixedAsm_sound _) hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  rw [hsym, Option.some.injEq] at haddress
  subst haddress
  have hret := FixedAsm.codeAddr_succ fixed.assembled hget placement
  have hnext : state.pc + BitVec.ofNat 64 instrLength = SelTarget.codeAddr placement asm (i + 1) := by
    simp [hret, ← hpc, fixedAsm, kit, instrLength, target]
  have htarget : state.pc + BitVec.ofInt 64 ((callee : Int) - ↑(placement.codeBase +
      asm.offsets.getD i 0)) = BitVec.ofNat 64 callee := by
    simpa [hpc, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub 0 (placement.codeBase + asm.offsets.getD i 0) callee
  rw [step_fetched hrun (by rw [hpc]; exact hfetch) (jal_field hok)]
  simp only [exec, htarget, hnext, MachEnv.cEntryAt_ofNat, ite_true]
  cases env.cEntryAt callee <;> rfl

/-- **`jal ra` calls.** At a call to an address that is no entry of a C function, the machine
jumps to the symbol's address with the return address, the next instruction's, in `ra`. -/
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
      (∀ r, r ∈ target.kit.conv.args ∨ r ∈ target.keptRegs →
        target.regs next r = target.regs state r) ∧
      (∀ a, inRange (sp.toNat - target.retBytes) target.retBytes a = false →
        (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧
      (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm (state : MachState) i sym callee sp placed hget hpc hrun hsym hc hsp
  intro _ _ _ _
  change state.pc = _ at hpc
  change state.exitStatus = none at hrun
  have noC : env.cEntryAt callee = none := by simpa [target] using hc
  have hstep := call_stepped placed hget hpc hrun hsym
  rw [noC] at hstep
  have hret := FixedAsm.codeAddr_succ (placedFixed placed).assembled hget placement
  have heven : SelTarget.codeAddr placement asm (i + 1) &&& ~~~1 =
      SelTarget.codeAddr placement asm (i + 1) := by
    have := FixedAsm.offset_mod (fixedAsm_sound _) (placedFixed placed).assembled (i + 1)
    have : placement.codeBase % 4 = 0 := placed.aligned
    exact and_not_one _ (by simp only [SelTarget.codeAddr, BitVec.toNat_ofNat]; omega)
  have hkept : ∀ r : Reg, r ∈ regConv.args ∨ r ∈ Reg.s0 :: regConv.calleeSaved → r ≠ .ra := by
    intro r; cases r <;> decide
  refine ⟨_, hstep, rfl, by simpa [target, MachState.get] using hsp,
    ⟨by simp [MachState.get, MachState.setReg], heven⟩,
    fun r hr => by simp [target, MachState.get, MachState.setReg, hkept r hr], fun _ _ => rfl, rfl,
    fun _ => rfl, rfl, hrun⟩

/-- The registers a call of C does not clobber keep their values. -/
theorem returned_get (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) {r : Reg}
    (kept : r ∉ callerSavedRegs) : (state.returned outcome next).get r = state.get r := by
  have a0 : r ≠ .a0 := by rintro rfl; exact kept (by decide)
  have a1 : r ≠ .a1 := by rintro rfl; exact kept (by decide)
  unfold MachState.returned
  split <;> simp [MachState.get, MachState.setReg, MachState.forgetRegs, kept, a0, a1]

/-- A call of C leaves the exit status as it was. -/
theorem returned_exitStatus (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs]

/-- A call of C leaves its result words in `a0` and `a1`. -/
theorem returned_results (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64)
    (i : Nat) (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).get [Reg.a0, .a1][i] = some outcome.results[i] := by
  unfold MachState.returned
  split
  · rename_i empty; simp [empty] at h
  · rename_i low empty
    have : i = 0 := by simp [empty] at h; omega
    subst this; simp [empty, MachState.get, MachState.setReg]
  · rename_i low high rest same
    rcases i with _ | _ | i
    · simp [same, MachState.get, MachState.setReg]
    · simp [same, MachState.get, MachState.setReg]
    · omega

/-- **A call of C makes the call in one step, returning as its meaning says.** The step is
`callC`: it reads the argument words that `ArgsAt` places in `a0` to `a7` and on the stack, makes
the call that `cCallMeaning` gives on the machine's memory, which is the call Lin's view makes, and
returns with the results in `a0` and `a1`, the callee-saved registers and `sp` as they were. -/
theorem ccall_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args
      linMem hidden outcome,
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = some meaning →
    (target.kit.hidden.isSome → target.cHiddenAt env callee = false) →
    target.regs state target.sp = some sp → sp.toNat % 16 = 0 → target.retBytes ≤ sp.toNat →
    (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    target.ArgsAt state sp args →
    MemView linMem (target.mem state)
      (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
    meaning (target.world state) args linMem = some outcome →
    ∃ next, target.step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
        (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden outcome next := by
  intro env placement instrs asm (state : MachState) i sym callee sp meaning args linMem hidden outcome
    placed hget hpc (hrun : state.exitStatus = none) hsym hc hnot hsp aligned _ _ _ _ argsAt view
    hmeaning
  change state.pc = _ at hpc
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, env.cEntryAt callee = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  have notHidden : entry.hiddenResult = false := by
    simpa [target, hentry] using hnot rfl
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ := SelTarget.cCallMeaning_view (hidden := fun a => hidden a ||
    inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have hsp' : state.get .sp = some sp := hsp
  have regArgs : ∀ i (h : i < cArgRegs.length) (h' : i < args.length),
      state.get cArgRegs[i] = some args[i] := argsAt.regArgs
  have stackArgs : ∀ i (h : i < args.length), cArgRegs.length ≤ i →
      target.wordAt state sp (8 * (i - cArgRegs.length)) = some args[i] := argsAt.stackArgs
  have regs : (cArgRegs.take entry.arity).mapM state.get = some (args.take cArgRegs.length) := by
    refine mapM_some_iff.mpr ⟨by simp [cArgRegs, count, Nat.min_comm], fun j h h' => ?_⟩
    simp only [List.getElem_take]
    exact regArgs j (by simp [cArgRegs] at h ⊢; omega) (by simp at h'; omega)
  have stack : (List.range (entry.arity - cArgRegs.length)).mapM
      (fun j => state.load .w8 .sp (8 * (j : Nat) : Int)) = some (args.drop cArgRegs.length) := by
    refine mapM_some_iff.mpr ⟨by simp [cArgRegs, count], fun j h h' => ?_⟩
    simp only [List.getElem_range, List.getElem_drop]
    have := stackArgs (cArgRegs.length + j) (by simp at h'; omega) (by simp [cArgRegs])
    rw [Nat.add_sub_cancel_left] at this
    have offset : (8 * (j : Int) % 18446744073709551616).toNat = 8 * j % 18446744073709551616 := by
      omega
    simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr,
      hsp', aligned, Flat.Width.bytes, target, offset, Nat.add_mod_mod] using this
  have called : callC env state entry (SelTarget.codeAddr placement asm (i + 1)) =
      some (state.returned machOut (SelTarget.codeAddr placement asm (i + 1))) := by
    have machine' : cCallMeaning env.oracle entry state.world args state.mem = some machOut :=
      machine
    simp [callC, hsp', aligned, notHidden, regs, stack, List.take_append_drop, machine']
  refine ⟨_, (call_stepped placed hget hpc hrun hsym).trans (by rw [hentry]; exact called), ?_⟩
  exact SelTarget.ExitOk.of_cCall target rfl view hmeaning machine rfl
    ((returned_exitStatus state machOut (SelTarget.codeAddr placement asm (i + 1))).trans hrun)
    ((returned_get state machOut (SelTarget.codeAddr placement asm (i + 1))
      (by decide : Reg.sp ∉ callerSavedRegs)).trans hsp')
    (fun r hr => returned_get state machOut (SelTarget.codeAddr placement asm (i + 1))
      ((by decide : ∀ r ∈ Reg.s0 :: regConv.calleeSaved, r ∉ callerSavedRegs) r hr))
    (fun j h h' => returned_results state machOut (SelTarget.codeAddr placement asm (i + 1)) j h (by
      have e : target.kit.conv.results.length = 2 := rfl
      omega)) rfl rfl fun _ => rfl

/-- **A call of C that returns through a hidden pointer makes the call in one step**: `callC`
reads the pointer and the other argument words from `a0` to `a7`, and returns with no result word
in a register, the callee-saved registers and `sp` as they were. -/
theorem hccall_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args
      linMem hidden outcome regs,
    target.kit.hidden = some regs →
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = some meaning →
    target.cHiddenAt env callee = true →
    target.regs state target.sp = some sp → sp.toNat % 16 = 0 → target.retBytes ≤ sp.toNat →
    (target.mem state).writable (sp.toNat - target.retBytes) target.retBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    args.length ≤ regs.length →
    (∀ i (h : i < regs.length) (h' : i < args.length), target.regs state regs[i] = some args[i]) →
    MemView linMem (target.mem state)
      (fun a => hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) →
    meaning (target.world state) args linMem = some outcome →
    ∃ next, target.step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 target.retBytes)
        (SelTarget.codeAddr placement asm (i + 1)) target.retBytes hidden
        { outcome with results := [] } next := by
  intro env placement instrs asm (state : MachState) i sym callee sp meaning args linMem hidden
    outcome regs hk placed hget hpc (hrun : state.exitStatus = none) hsym hc isHidden hsp aligned
    _ _ _ _ few inRegs view hmeaning
  change state.pc = _ at hpc
  obtain rfl : regs = cArgRegs := (Option.some.inj hk).symm
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, env.cEntryAt callee = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  have isHidden : entry.hiddenResult = true := by simpa [target, hentry] using isHidden
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ := SelTarget.cCallMeaning_view (hidden := fun a => hidden a ||
    inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have machine' : cCallMeaning env.oracle entry state.world args state.mem = some machOut := machine
  have len : cArgRegs.length = 8 := rfl
  have few : args.length ≤ 8 := few
  have hsp' : state.get .sp = some sp := hsp
  have regsAt : (cArgRegs.take entry.arity).mapM state.get = some args := by
    refine mapM_some_iff.mpr ⟨by simp only [List.length_take]; omega, fun j h h' => ?_⟩
    simp only [List.getElem_take]
    exact inRegs j (by simp only [List.length_take] at h; omega) h'
  have noStack : entry.arity - cArgRegs.length = 0 := by omega
  have called : callC env state entry (SelTarget.codeAddr placement asm (i + 1)) =
      some (state.returned { machOut with results := [] }
        (SelTarget.codeAddr placement asm (i + 1))) := by
    simp [callC, hsp', aligned, isHidden, regsAt, noStack, machine']
  refine ⟨_, (call_stepped placed hget hpc hrun hsym).trans (by rw [hentry]; exact called), ?_⟩
  exact SelTarget.ExitOk.of_cCallHidden target rfl view hmeaning machine rfl
    ((returned_exitStatus state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1))).trans hrun)
    ((returned_get state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1)) (by decide : Reg.sp ∉ callerSavedRegs)).trans hsp')
    (fun r hr => returned_get state { machOut with results := [] } (SelTarget.codeAddr placement asm (i + 1))
      ((by decide : ∀ r ∈ Reg.s0 :: regConv.calleeSaved, r ∉ callerSavedRegs) r hr)) rfl rfl
    fun _ => rfl

/-- **`ecall` makes the system call.** At `ecall` with the registers ready, the machine makes the
call the shared model makes, which ends the process at an exit and otherwise leaves its result in
`a0`, which `addi t5, a0, 0` copies to `t5`. -/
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
  intro env placement instrs asm (state : MachState) i vals outcome placed hget hpc hrun hready _
    hperform
  change state.pc = _ at hpc
  change state.exitStatus = none at hrun
  obtain ⟨number, rest, rfl, ready⟩ :=
    SyscallAbi.ready_of (abi := syscallAbi) (regs := state.get) rfl rfl hready
  have hsys : syscallAbi.perform env.syscalls env.oracle
      { regs := state.get, mem := state.mem, world := state.world } = _ :=
    SyscallAbi.perform_ready ready hperform
  have at_ : At env placement instrs asm state i 0 .ecall :=
    ⟨placedFixed placed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  have hresults := perform_results hperform
  have hstep := at_.step (machInstrs := [.plain .ecall]) rfl rfl (by simp)
  simp only [List.getElem_cons_zero, exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at hstep
  simp only [List.headD_cons]
  refine ⟨_, hstep, by simp [target, MachState.get], rfl, fun hexit => by simp [hexit, target],
    fun hexit => ⟨by simp [hexit, target],
    by rw [FixedAsm.codeAddr_succ (placedFixed placed).assembled hget placement, ← hpc]; rfl, ?_⟩⟩
  refine ⟨_, .cons _ _ _ _ _ rfl rfl (by simp [target, kit, scratch0, MachState.get]) (.nil _), ?_,
    fun (r : Reg) hsave hscratch => ?_, fun (r : Reg) hr => ?_, by simp [target], fun _ => rfl,
    by simp [target], by simp [hexit, target]⟩
  · rw [hresults]
    simp [target, kit, scratch0, MachState.get, ImmOp.eval]
  · have h5 : r ≠ .t5 := by rintro rfl; exact hscratch (show Reg.t5 ∈ regConv.scratch by decide)
    have h0 : r ≠ .a0 := by rintro rfl; exact hsave (show Reg.a0 ∈ saveOrder by decide)
    simp [target, kit, scratch0, h5, h0, MachState.get]
  · simp only [target, kit, scratch0, MachState.get] at hr ⊢
    by_cases hz : r = .zero <;> simp [hz, apply_ite (f := Option.isSome)] at hr ⊢
    simp [hr]

end Millipede.RV64

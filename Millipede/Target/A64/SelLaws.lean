module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Target.A64.RoundTrip
public import Millipede.Backend.FixedAsmRuns
meta import Std.Tactic.BVDecide.Reflect

/-!
# The laws and machine steps of AArch64 selection

`laws` proves `Backend.SelTarget.Laws` for `target`: the model's laws, the register facts, which
`decide` checks, and `assembledRuns`, that the placed bytes of an assembled function step as its
instructions do. `assembledRuns` rests on the shared `FixedAsm.Placed.fetch_plain`, with
`fixedAsm_sound` for the assembler's facts and `decode_encodeBytes` to read the fetched bytes back.

`ret_step`, `call_step`, `ccall_step` and `trap_step` are the machine-step fields of
`Backend.SelTarget.Patterns` for `target`. A call fetches the field the linker patched, which
`call26_field` shows is the encoding of `bl`, and `svc` makes the call that
`Backend.SyscallAbi.perform_ready` describes. A call of C is stuck, so `ccall_step` holds of no
call.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend

/-- A plain instruction runs alike from any address, and sets the next address to the one it is
given. -/
theorem execBasic_withPc (state : MachState) (pc next : BitVec 64) (instr : Instr) :
    execBasic { state with pc } next instr = execBasic state next instr := by
  cases instr <;> try rfl
  simp [execBasic, MachState.store, MachState.addr, Option.bind_assoc]

/-- An instruction other than `ret` sets the next address to the one it is given. -/
theorem execBasic_next (state : MachState) (next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic state next instr = (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr <;> simp_all [execBasic, Option.map_bind, Function.comp_def, MachState.store, Option.bind_assoc]

/-- Whether an instruction runs and falls through: not a label, a branch, a call, `ret` or `svc`. -/
def Instr.isPlain : Instr → Bool
  | .label _ | .b _ | .bcond _ _ | .bl _ | .ret | .svc => false
  | _ => true

/-- What a plain instruction is to the assembler and the machine. This is proof-only evidence. -/
structure Instr.PlainFacts (instr : Instr) : Prop where
  /-- it stands for itself -/
  machInstrs : ∀ labels offset, fixedAsm.machInstrsAt labels instr offset = .ok [.plain instr]
  /-- it asks for no relocation -/
  noReloc : ∀ offset, fixedAsm.relocAt instr offset = none
  /-- it takes four bytes -/
  size : fixedAsm.size instr = 4
  /-- the machine runs it as `execBasic` -/
  execs : ∀ env state next, exec env state next (.plain instr) = execBasic state next instr
  /-- it is not `ret` -/
  notRet : instr ≠ .ret
  /-- the target runs it on its own -/
  ctl : target.ctl instr = .plain

/-- A plain instruction has the facts of `Instr.PlainFacts`. -/
theorem Instr.plainFacts {instr : Instr} (h : instr.isPlain = true) : instr.PlainFacts := by
  constructor <;> cases instr <;>
    simp_all [Instr.isPlain, fixedAsm, machInstrAt, exec, execPlain, instrLength, target]

/-- The AArch64 assembler keeps the facts the shared proof of fetching needs. -/
theorem fixedAsm_sound : fixedAsm.Sound where
  encode_length machInstr word h := by
    simp only [fixedAsm, encodeBytes, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr <;> simp [fixedAsm, machInstrAt, instrLength] at h ⊢ <;>
      first | (subst h; rfl) | (simp only [Functor.map, Except.map] at h; split at h <;> cases h; rfl)
  size_mod instr := by cases instr <;> simp [fixedAsm, instrLength]
  reloc instr offset reloc h := by
    cases instr <;> simp [fixedAsm] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    fixedAsm.Placed env mem placement instrs asm := by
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

/-- Only a label is a label to the target. -/
theorem ctl_eq_label {instr : Instr} {l : Nat} (h : target.ctl instr = .label l) :
    instr = .label l := by
  cases instr <;> simp_all [target]

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  unfold SelTarget.labelIndex at h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine List.getElem?_eq_some_iff.mpr ⟨hlt, ?_⟩
  split at hp
  · rename_i hctl
    simp only [beq_iff_eq] at hp
    subst hp
    exact ctl_eq_label hctl
  · cases hp

/-- The machine running at instruction `pc` of a placed function. This is proof-only evidence. -/
structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : fixedAsm.Placed env state.mem placement instrs asm
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the instruction's -/
  pcAt : state.pc = SelTarget.codeAddr placement asm pc

/-- At an instruction without a relocation that stands for one machine instruction, the machine
executes that machine instruction. -/
theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} (at_ : At env placement instrs asm state pc) {instr : Instr}
    (hget : instrs[pc]? = some instr) {machInstr : MachInstr}
    (hmach : fixedAsm.machInstrsAt asm.labels instr (asm.offsets.getD pc 0) = .ok [machInstr])
    (noReloc : fixedAsm.relocAt instr (asm.offsets.getD pc 0) = none) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstr := by
  obtain ⟨machInstrs, hmach', hfetch⟩ := at_.placed.fetch_plain fixedAsm_sound hget noReloc
  rw [hmach] at hmach'
  cases hmach'
  obtain ⟨word, henc, hf⟩ := hfetch 0 (by simp)
  exact step_fetched at_.running (by rw [at_.pcAt]; simpa [SelTarget.codeAddr] using hf) henc

/-- **AArch64's assembled bytes run as its instructions.** From the address of an instruction of a
placed function, the machine takes the step `stepCode` takes, in one step or, for a label, none.
The proof fetches the instruction's machine instruction with `FixedAsm.Placed.fetch_plain`, and a
branch reads its label's offset with `FixedAsm.label_offset`. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    ∃ steps, target.stepN env steps state =
        some (target.withPc next.state (SelTarget.codeAddr placement asm next.pc)) ∧
      ∀ k inner, k < steps → target.stepN env k state = some inner →
        target.regs inner target.sp = target.regs state target.sp := by
  have fixed := placedFixed placed
  have h := fixed.assembled
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  have hsucc := FixedAsm.offset_succ h hget
  have at_ : At env placement instrs asm state pc := ⟨fixed, hrun, hpc⟩
  have hnext : fixedAsm.size instr = 4 → state.pc + BitVec.ofNat 64 instrLength =
      SelTarget.codeAddr placement asm (pc + 1) := fun hsize => by
    simp only [hpc, SelTarget.codeAddr, BitVec.ofNat_add_ofNat, hsucc, hsize, instrLength,
      Nat.add_assoc]
  by_cases hplain : instr.isPlain = true
  · -- a plain instruction runs as `exec` and falls through
    have facts := Instr.plainFacts hplain
    simp only [facts.ctl] at hstep
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    refine SelTarget.runs_one ?_
    change step env state = some { after with pc := SelTarget.codeAddr placement asm (pc + 1) }
    change execBasic state state.pc instr = some after at hafter
    rw [at_.step hget (facts.machInstrs _ _) (facts.noReloc _), facts.execs, execBasic_next _ _ state.pc _ facts.notRet,
      hnext facts.size, hafter]
    rfl
  have hsame : fixedAsm.size instr = 0 → SelTarget.codeAddr placement asm (pc + 1) = state.pc :=
    fun hsize => by rw [hpc]; simp only [SelTarget.codeAddr, hsucc, hsize, Nat.add_zero]
  cases instr <;> simp [Instr.isPlain] at hplain
  case label l =>
    cases hstep
    refine ⟨0, ?_, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
    change some state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
    rw [hsame rfl]
  case b l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hoffset := FixedAsm.label_offset h (labelIndex_label hk) rfl
    refine SelTarget.runs_one ?_
    change step env state = some { state with pc := SelTarget.codeAddr placement asm k }
    rw [at_.step hget (by simp [fixedAsm, machInstrAt, hoffset]; rfl) rfl]
    simp [exec, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]
  case bcond cond l =>
    cases hfound : findLabelOffset asm.labels l with
    | error e =>
      obtain ⟨_, hmach, -⟩ := fixed.fetch_plain fixedAsm_sound hget rfl
      simp [fixedAsm, machInstrAt, hfound] at hmach
      cases hmach
    | ok found =>
    have hstepEq := at_.step hget (machInstr := .bcondRel cond (found - asm.offsets.getD pc 0))
      (by simp [fixedAsm, machInstrAt, hfound]; rfl) rfl
    change (cond.eval state.flags).bind (fun taken => if taken = true then
      (target.labelIndex instrs l).map (fun k => { pc := k, state }) else
      some { pc := pc + 1, state }) = some next at hstep
    cases hholds : cond.eval state.flags with
    | none => simp [hholds] at hstep
    | some taken =>
    refine SelTarget.runs_one ?_
    cases taken
    · simp only [hholds, Option.bind_some, Bool.false_eq_true, ite_false,
        Option.some.injEq] at hstep
      subst hstep
      change step env state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
      rw [hstepEq]
      simp [exec, hholds, hnext rfl]
    · simp only [hholds, Option.bind_some, ite_true, Option.map_eq_some_iff] at hstep
      obtain ⟨k, hk, rfl⟩ := hstep
      have hoffset := FixedAsm.label_offset h (labelIndex_label hk) rfl
      rw [hfound] at hoffset
      cases hoffset
      change step env state = some { state with pc := SelTarget.codeAddr placement asm k }
      rw [hstepEq]
      simp [exec, hholds, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub]
  all_goals simp [target] at hstep

/-- A plain instruction keeps the exit status, the regions and every byte that may not be
written. -/
theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr <;> simp [execBasic, MachState.setReg, MachState.store, MachState.load,
    Option.bind_eq_some_iff] at h
  case cset => rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, ⟨rfl, fun _ _ => rfl⟩⟩
  case str =>
    obtain ⟨_, -, _, ⟨_, -, _, hstore, rfl⟩, rfl⟩ := h
    exact ⟨rfl, SelTarget.MemKept.of_storeWord hstore⟩
  all_goals repeat (obtain ⟨_, _, h⟩ := h)
  all_goals exact ⟨rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- The register numbers of liveness name the registers. -/
theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

/-- A register outside the reserved and scratch registers is caller-saved or callee-saved, and not
both. -/
theorem regConv_saved (r : Reg) : r ∉ regConv.reserved → r ∉ regConv.scratch →
    (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
      ¬ (r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

/-- **AArch64's machine and registers obey the laws selection needs.** -/
theorem laws : target.Laws where
  pc_withPc _ _ := rfl
  regs_withPc _ _ := rfl
  mem_withPc _ _ := rfl
  undef_withPc _ _ := rfl
  world_withPc _ _ := rfl
  exitStatus_withPc _ _ := rfl
  withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl
  exec_withPc state addr instr hctl := by
    exact (execBasic_withPc (state : MachState) addr addr instr).trans
      (execBasic_next _ _ _ _ (by rintro rfl; simp [target] at hctl))
  retAt_withPc _ _ _ := Iff.rfl
  trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  exec_exitStatus _ _ _ h := (execBasic_kept h).1
  exec_kept _ _ _ h := (execBasic_kept h).2
  step_kept env state next h := by
    change step env state = some next at h
    simp only [step, Option.bind_eq_bind] at h
    split at h
    · cases h
    obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h
    cases machInstr with
    | plain instr =>
      cases instr <;> simp only [exec, execPlain] at hexec
      case svc =>
        cases hperform : syscallAbi.perform env.syscalls env.oracle
          { regs := state.regs, mem := state.mem, world := state.world } with
        | none => simp [hperform] at hexec
        | some effect =>
          simp only [hperform] at hexec
          cases hexec
          exact SelTarget.MemKept.of_perform hperform
      all_goals exact (execBasic_kept hexec).2
    | bcondRel cond offset =>
      simp only [exec] at hexec
      cases hholds : cond.eval state.flags <;> simp [hholds] at hexec
      cases hexec
      exact ⟨rfl, fun _ _ => rfl⟩
    | _ => simp only [exec] at hexec; cases hexec; exact ⟨rfl, fun _ _ => rfl⟩
  assembledRuns := assembledRuns
  offset_zero _ _ h := FixedAsm.offset_zero h
  regNum_inj r r' h := by
    change Reg.num r = Reg.num r' at h
    exact (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  regNum_lt r := by cases r <;> decide
  sp_reserved := by decide
  fp_reserved := by decide
  fp_ne_sp := by decide
  allocatable_ok := by decide
  saved_ok := regConv_saved
  args_ok := by decide
  results_ok := by decide
  saveOrder_ok := by decide
  saveOrder_nodup := by decide
  args_nodup := by decide
  results_nodup := by decide
  calleeSaved_ok := by decide
  temp_scratch := by decide
  resultScratch_scratch := by decide
  moveScratch_scratch := by decide
  temp_ne_moveScratch := by decide
  frameConv_calleeSaved := rfl
  frameConv_argRegCount := rfl
  frameConv_saves := rfl
  frameConv_syscall _ _ := rfl
  ctl_label _ := rfl
  ctl_jmp _ := rfl
  ctl_call _ := rfl
  ctl_trap := rfl
  ctl_ret := rfl

/-- The field the linker writes for a `call26` relocation is the encoding of `bl` to the symbol's
offset from the field. The word is the pattern of `bl` plus the offset in words, which `bv_decide`
shows is the pattern with the offset's 26 bits in its low bits. -/
theorem call26_field {callee place : Nat} {field : List UInt8}
    (h : Linker.relocField { kind := .call26, target := callee, place, addend := 0 } true =
      .ok field) :
    encodeBytes (.blRel ((callee : Int) - place)) = some field := by
  simp only [Linker.relocField] at h
  split at h
  · rename_i hfit
    cases h
    have hdiv : -(2 : Int) ^ 25 ≤ ((callee : Int) - place) / 4 ∧
        ((callee : Int) - place) / 4 < 2 ^ 25 := by omega
    have hpack : ∀ imm : BitVec 26, packB26 Form.bl.pattern imm = 0x94000000#32 + imm.setWidth 32 := by
      intro imm; simp only [packB26, Form.pattern]; bv_decide
    simp only [encodeBytes, encode, scaledField, simmField, show ((callee : Int) - place) % 4 = 0 by omega,
      hdiv, and_self, ite_true, Option.map_some, hpack, Backend.wordBytes_eq_le, Option.some.injEq]
    congr 1
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    simp only [Linker.call26Opcode]
    omega
  · cases h

/-! ## The machine steps of selection's patterns -/

/-- The address after an instruction of four bytes is four bytes on. -/
theorem codeAddr_succ {instrs : List Instr} {asm : AsmOut} (h : fixedAsm.assemble instrs = .ok asm)
    {i : Nat} {instr : Instr} (hget : instrs[i]? = some instr) (hsize : fixedAsm.size instr = 4)
    (placement : Placement) :
    SelTarget.codeAddr placement asm (i + 1) =
      SelTarget.codeAddr placement asm i + BitVec.ofNat 64 instrLength := by
  simp only [SelTarget.codeAddr, FixedAsm.offset_succ h hget, hsize, BitVec.ofNat_add_ofNat,
    instrLength, Nat.add_assoc]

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
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp
  have at_ : At env placement instrs asm state i := ⟨placedFixed placed, hrun, hpc⟩
  refine ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [target] using hsp, fun _ _ => rfl,
    rfl, rfl, rfl, hrun⟩
  change step env state = _
  rw [at_.step hget (machInstr := .plain .ret) rfl rfl]
  change state.regs .x30 = some retAddr at hret
  simp [exec, execPlain, execBasic, hret]
  rfl

/-- **`bl` calls.** At `bl sym`, the machine jumps to the symbol's address, through the field the
linker patched, with the return address, the next instruction's, in `x30`. -/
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
  intro env placement instrs asm state i sym callee sp placed hget hpc hrun hsym _ hsp
  intro _ _ _ _
  change state.pc = _ at hpc
  change state.exitStatus = none at hrun
  have fixed := placedFixed placed
  obtain ⟨field, ⟨address, haddress, hok⟩, hoffset, hfetch⟩ :=
    fixed.fetch_reloc fixedAsm_sound hget (reloc := ⟨asm.offsets.getD i 0, sym, .call26, 0⟩) rfl
  rw [hsym, Option.some.injEq] at haddress
  subst haddress
  have hstep := step_fetched hrun (by rw [hpc]; exact hfetch) (call26_field hok)
  have hret := codeAddr_succ fixed.assembled hget rfl placement
  have hkept : ∀ r : Reg, r ∈ regConv.args ∨ r ∈ Reg.x29 :: regConv.calleeSaved → r ≠ .x30 := by
    intro r; cases r <;> decide
  refine ⟨_, hstep, ?_, by simpa [target, MachState.setReg] using hsp,
    by simp [target, MachState.setReg, hret, ← hpc],
    fun r hr => by simp [target, MachState.setReg, hkept r hr], fun _ _ => rfl, rfl,
    fun _ => rfl, rfl, hrun⟩
  simpa [exec, hpc, SelTarget.codeAddr, target] using
    ofNat_add_ofInt_sub 0 (placement.codeBase + asm.offsets.getD i 0) callee

/-- **A call of C is stuck on AArch64**, so its step holds of no call. -/
theorem ccall_step : ∀ env placement instrs asm state i sym callee (sp : BitVec 64) meaning args
      linMem hidden outcome,
    target.Placed env placement instrs asm (target.mem state) →
    instrs[i]? = some (target.kit.call sym) →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    placement.symbolAddr sym = some callee → target.cCall env callee = some meaning →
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
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
  cases hc

/-- The registers `svc` reads hold a system call's number and arguments as the kernel reads
them. -/
theorem trapReady_ready {state : MachState} {vals : List (BitVec 64)} (h : trapReady state vals) :
    ∃ number rest, vals = number :: rest ∧ syscallAbi.Ready state.regs number rest := by
  obtain ⟨number, rest, native, rfl, hcanon, hreg, harity, hargs⟩ := h
  refine ⟨number, rest, rfl, ⟨native, genericCanonical_lt hcanon, hcanon, hreg⟩, harity, ?_, hargs⟩
  have := linuxSyscallArity_le harity
  simp only [syscallAbi, syscallArgRegs, List.length_cons, List.length_nil]
  omega

/-- **`svc` makes the system call.** At `svc` with the registers ready, the machine makes the call
the shared model makes, which ends the process at an exit and otherwise leaves its result in `x0`,
which `add x16, x0, #0` copies to `x16`. -/
theorem trap_step : ∀ env placement instrs asm state i vals outcome,
    target.Placed env placement instrs asm (target.mem state) → instrs[i]? = some target.kit.trap →
    target.pc state = SelTarget.codeAddr placement asm i → target.exitStatus state = none →
    target.trapReady state vals → (∀ a, target.undef state a = false) →
    (target.syscalls env).perform (target.oracle env) (target.world state) (target.mem state) vals =
      some outcome →
    ∃ next, target.step env state = some next ∧ target.world next = outcome.world ∧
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
  change state.pc = _ at hpc
  change state.exitStatus = none at hrun
  obtain ⟨number, rest, rfl, ready⟩ := trapReady_ready hready
  have hsys : syscallAbi.perform env.syscalls env.oracle
      { regs := state.regs, mem := state.mem, world := state.world } = _ :=
    SyscallAbi.perform_ready ready hperform
  have at_ : At env placement instrs asm state i := ⟨placedFixed placed, hrun, hpc⟩
  have hresults := perform_results hperform
  have hstep := at_.step hget (machInstr := .plain .svc) rfl rfl
  simp only [exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hstep
  simp only [List.headD_cons]
  refine ⟨_, hstep, rfl, fun hexit => by simp [hexit, target], fun hexit => ⟨by simp [hexit, target],
    by rw [codeAddr_succ (placedFixed placed).assembled hget rfl placement, ← hpc]; rfl, ?_⟩⟩
  refine ⟨_, .cons _ _ _ _ _ rfl rfl rfl (.nil _), ?_, fun (r : Reg) hsave hscratch => ?_,
    fun (r : Reg) hr => ?_, rfl, fun _ => rfl, rfl, by simp [hexit, target, MachState.setReg]⟩
  · rw [hresults]
    simp [target, kit, scratch0, MachState.setReg]
  · have h16 : r ≠ .x16 := by rintro rfl; exact hscratch (show Reg.x16 ∈ regConv.scratch by decide)
    have h0 : r ≠ .x0 := by rintro rfl; exact hsave (show Reg.x0 ∈ saveOrder by decide)
    simp [target, kit, scratch0, MachState.setReg, h16, h0]
  · simp only [target, kit, scratch0, MachState.setReg] at hr ⊢
    by_cases h16 : r = .x16 <;> by_cases h0 : r = .x0 <;> simp [h16, h0, hr]

end Millipede.A64

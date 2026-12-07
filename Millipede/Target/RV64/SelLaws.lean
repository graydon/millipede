module

public import Millipede.Target.RV64.SelectCorrect
public import Millipede.Target.RV64.RoundTrip
public import Millipede.Backend.FixedAsmRuns
meta import Std.Tactic.BVDecide.Reflect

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
it returns there. `ecall` makes the call that `Backend.SyscallAbi.perform_ready` describes. A
call of C is stuck, so `ccall_step` holds of no call.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend

/-- The field the linker writes for a `jal` relocation is the encoding of `jal ra` to the symbol's
offset from the field. `bv_decide` shows that the word of shape J is the opcode plus its four groups
of offset bits, each in its place, and `omega` matches them with the linker's groups. -/
theorem jal_field {callee site : Nat} {field : List UInt8}
    (h : Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
      .ok field) :
    encodeBytes (.jalRel .ra ((callee : Int) - site)) = some field := by
  simp only [Linker.relocField] at h
  split at h
  · rename_i hfit
    cases h
    have hdiv : -(2 : Int) ^ 19 ≤ ((callee : Int) - site) / 2 ∧
        ((callee : Int) - site) / 2 < 2 ^ 19 := by omega
    have hpat : Form.jal.pattern = 0x6F#32 := rfl
    have hra : Reg.ra.bits = 1#5 := rfl
    have hpack : ∀ imm : BitVec 20, packJ 0x6F#32 1#5 imm =
        0xEF#32 + place (imm.extractLsb' 11 8) 12 + place (imm.extractLsb' 10 1) 20 +
          place (imm.extractLsb' 0 10) 21 + place (imm.extractLsb' 19 1) 31 := by
      intro imm; simp only [packJ, RV64.place]; bv_decide
    simp only [encodeBytes, encode, scaledField, simmField,
      show ((callee : Int) - site) % 2 = 0 by omega, hdiv, and_self, ite_true, Option.map_some,
      hpat, hra, hpack, Backend.wordBytes_eq_le, Option.some.injEq]
    refine congrArg (Elf.le 4) ?_
    simp only [BitVec.toNat_add, RV64.place, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Linker.jalRaOpcode, Linker.jalImmBits, Int.add_zero]
    -- the offset's bits above bit 0, as a number below `2^20`
    generalize hv : (callee : Int) - site = v at hfit ⊢
    have hm : (v % 2 ^ 21).toNat = 2 * (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat := by omega
    have hlt : (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat < 2 ^ 20 := by omega
    rw [hm]
    generalize (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat = n at hlt ⊢
    -- the four groups of bits, which `omega` reads back one at a time
    have h1 : n / 2 ^ 11 % 2 ^ 8 = 2 * n / 2 ^ 12 % 2 ^ 8 := by omega
    have h2 : n / 2 ^ 10 % 2 ^ 1 = 2 * n / 2 ^ 11 % 2 := by omega
    have h3 : n / 2 ^ 0 % 2 ^ 10 = 2 * n / 2 % 2 ^ 10 := by omega
    have h4 : n / 2 ^ 19 % 2 ^ 1 = 2 * n / 2 ^ 20 % 2 := by omega
    rw [h1, h2, h3, h4]
    generalize 2 * n / 2 ^ 12 % 2 ^ 8 = a at *
    generalize 2 * n / 2 ^ 11 % 2 = b at *
    generalize 2 * n / 2 % 2 ^ 10 = c at *
    generalize 2 * n / 2 ^ 20 % 2 = d at *
    omega
  · cases h

/-- Whether a function's branches are long: the assembler's choice for a function of 4 KiB or
more. -/
def asmLong (instrs : List Instr) : Bool := 4096 ≤ ((fixedAsm false).offsets instrs 0).getLastD 0

/-- Setting a register keeps the next address. -/
@[simp] theorem setReg_pc (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).pc = state.pc := by unfold MachState.setReg; split <;> rfl

/-- Setting a register keeps the events. -/
@[simp] theorem setReg_world (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).world = state.world := by unfold MachState.setReg; split <;> rfl

/-- Setting a register keeps the memory. -/
@[simp] theorem setReg_mem (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).mem = state.mem := by unfold MachState.setReg; split <;> rfl

/-- Setting a register keeps the exit status. -/
@[simp] theorem setReg_exitStatus (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).exitStatus = state.exitStatus := by
  unfold MachState.setReg; split <;> rfl

/-- Setting a register other than `zero` sets it, and setting `zero` sets nothing. -/
@[simp] theorem setReg_regs (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).regs = if reg = .zero then state.regs
      else fun other => if other = reg then some value else state.regs other := by
  unfold MachState.setReg; split <;> rfl

/-- A plain instruction runs alike from any address. -/
theorem execBasic_withPc (state : MachState) (pc next : BitVec 64) (instr : Instr) :
    execBasic { state with pc } next instr = execBasic state next instr := by
  cases instr <;> simp [execBasic, MachState.store, MachState.addr, MachState.load, MachState.get,
    Option.bind_assoc]

/-- An instruction other than `ret` sets the next address to the one it is given. -/
theorem execBasic_next (state : MachState) (next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic state next instr = (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr <;> simp_all [execBasic, Option.map_bind, Function.comp_def, MachState.store,
    Option.bind_assoc]

/-- Whether an instruction runs and falls through: not a label, a jump, a branch, a call, `ret`
or `ecall`. -/
def Instr.isPlain : Instr → Bool
  | .label _ | .j _ | .branch _ _ _ _ | .call _ | .ret | .ecall => false
  | _ => true

/-- What a plain instruction is to the assembler and the machine. This is proof-only evidence. -/
structure Instr.PlainFacts (instr : Instr) : Prop where
  /-- it stands for itself -/
  machInstrs : ∀ long labels offset,
    (fixedAsm long).machInstrsAt labels instr offset = .ok [.plain instr]
  /-- it asks for no relocation -/
  noReloc : ∀ long offset, (fixedAsm long).relocAt instr offset = none
  /-- it takes four bytes -/
  size : ∀ long, (fixedAsm long).size instr = 4
  /-- the machine runs it as `execBasic` -/
  execs : ∀ env state next, exec env state next (.plain instr) = execBasic state next instr
  /-- it is not `ret` -/
  notRet : instr ≠ .ret
  /-- the target runs it on its own -/
  ctl : target.ctl instr = .plain

/-- A plain instruction has the facts of `Instr.PlainFacts`. -/
theorem Instr.plainFacts {instr : Instr} (h : instr.isPlain = true) : instr.PlainFacts := by
  constructor <;> cases instr <;>
    simp_all [Instr.isPlain, fixedAsm, machInstrsAt, exec, execPlain, instrLength, target]

/-- The RISC-V assembler keeps the facts the shared proof of fetching needs, with short branches
or long. -/
theorem fixedAsm_sound (long : Bool) : (fixedAsm long).Sound where
  encode_length machInstr word h := by
    simp only [fixedAsm, encodeBytes, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr
    case branch cond lhs rhs l =>
      cases hf : findLabelOffset labels l <;> cases long <;>
        simp [fixedAsm, machInstrsAt, hf, instrLength, bind, Except.bind, pure, Except.pure] at h ⊢ <;>
        subst h <;> rfl
    case j l =>
      cases hf : findLabelOffset labels l <;>
        simp [fixedAsm, machInstrsAt, hf, instrLength, bind, Except.bind, pure, Except.pure] at h ⊢
      subst h; rfl
    all_goals simp [fixedAsm, machInstrsAt, instrLength] at h ⊢; subst h; rfl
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

/-- Only a label is a label to the target. -/
theorem ctl_eq_label {instr : Instr} {l : Nat} (h : target.ctl instr = .label l) :
    instr = .label l := by
  cases instr <;> simp_all [target]

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl h
  exact ctl_eq_label hctl ▸ hget

/-- The machine running at the byte `at_` of a placed function. This is proof-only evidence. -/
structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (at_ : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : (fixedAsm (asmLong instrs)).Placed env state.mem placement instrs asm
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the byte's -/
  pcAt : state.pc = BitVec.ofNat 64 (placement.codeBase + at_)

/-- Instruction `i` of a function is `instr`, which stands for `machInstrs` and asks for no
relocation. This is proof-only evidence. -/
structure Stands (instrs : List Instr) (asm : AsmOut) (i : Nat) (instr : Instr)
    (machInstrs : List MachInstr) : Prop where
  /-- instruction `i` is `instr` -/
  get : instrs[i]? = some instr
  /-- it stands for `machInstrs` -/
  mach : (fixedAsm (asmLong instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
    .ok machInstrs
  /-- it asks for no relocation -/
  noReloc : (fixedAsm (asmLong instrs)).relocAt instr (asm.offsets.getD i 0) = none

/-- At the `j`th machine instruction of an instruction without a relocation, the machine
executes that machine instruction. -/
theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i j : Nat} {instr : Instr} {machInstrs : List MachInstr}
    (at_ : At env placement instrs asm state (asm.offsets.getD i 0 + 4 * j))
    (stands : Stands instrs asm i instr machInstrs) (hj : j < machInstrs.length) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstrs[j] := by
  have ⟨hget, hmach, noReloc⟩ := stands
  obtain ⟨machInstrs', hmach', hfetch⟩ := at_.placed.fetch_plain (fixedAsm_sound _) hget noReloc
  rw [hmach] at hmach'
  cases hmach'
  obtain ⟨word, henc, hf⟩ := hfetch j hj
  exact step_fetched at_.running (by rw [at_.pcAt]; exact hf) henc

/-- An inverted condition holds exactly when the condition does not. -/
theorem Cond.eval_invert (cond : Cond) (lhs rhs : BitVec 64) :
    cond.invert.eval lhs rhs = !cond.eval lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- **A branch runs as `stepCode` takes it.** A short branch is one machine step to the label's
offset or the next instruction's. A long branch is the inverted branch over a `jal zero`: not
taken, it skips the jump in one step, and taken, it falls through to the jump, which goes to the
label's offset. -/
theorem branchRuns {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} {next : target.CodeStep} {cond : Cond} {lhs rhs : Reg} {l : Nat}
    (at_ : At env placement instrs asm state (asm.offsets.getD pc 0 + 4 * 0))
    (hget : instrs[pc]? = some (.branch cond lhs rhs l))
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsTo env state (target.withPc next.state (SelTarget.codeAddr placement asm next.pc)) := by
  have fixed := at_.placed
  have h := fixed.assembled
  have hrun := at_.running
  have hpc : state.pc = SelTarget.codeAddr placement asm pc := by
    rw [at_.pcAt]; simp only [SelTarget.codeAddr, Nat.mul_zero, Nat.add_zero]
  have hsucc := FixedAsm.offset_succ h hget
  have hnext : (fixedAsm (asmLong instrs)).size (.branch cond lhs rhs l) = 4 →
      state.pc + BitVec.ofNat 64 instrLength = SelTarget.codeAddr placement asm (pc + 1) :=
    fun hsize => by
      simp only [hpc, SelTarget.codeAddr, BitVec.ofNat_add_ofNat, hsucc, hsize, instrLength,
        Nat.add_assoc]
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget'
  cases Option.some.inj (hget.symm.trans hget')
  cases hfound : findLabelOffset asm.labels l with
  | error e =>
    obtain ⟨_, hmach, -⟩ := fixed.fetch_plain (fixedAsm_sound _) hget rfl
    cases hlong : asmLong instrs <;>
      simp [fixedAsm, machInstrsAt, hfound, hlong, bind, Except.bind] at hmach
  | ok found =>
  cases hl : state.get lhs with
  | none => simp [target, hl] at hstep
  | some lhsValue =>
  cases hr : state.get rhs with
  | none => simp [target, hl, hr] at hstep
  | some rhsValue =>
  change (state.get lhs >>= fun x => state.get rhs >>= fun y => pure (cond.eval x y)).bind
    (fun taken => if taken = true then (target.labelIndex instrs l).map (fun k => { pc := k, state })
      else some { pc := pc + 1, state }) = some next at hstep
  simp only [hl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hstep
  -- a branch taken goes to its label's offset
  have taken : cond.eval lhsValue rhsValue = true → ∃ k, next = { pc := k, state } ∧
      found = asm.offsets.getD k 0 := fun htaken => by
    simp only [htaken, ite_true, Option.map_eq_some_iff] at hstep
    obtain ⟨k, hk, rfl⟩ := hstep
    have hoffset := FixedAsm.label_offset h (labelIndex_label hk) rfl
    rw [hfound] at hoffset
    cases hoffset
    exact ⟨k, rfl, rfl⟩
  have notTaken : cond.eval lhsValue rhsValue = false → next = { pc := pc + 1, state } :=
    fun hnot => by simpa [hnot] using hstep.symm
  have hjump : ∀ k at_, found = asm.offsets.getD k 0 →
      BitVec.ofNat 64 (placement.codeBase + at_) + BitVec.ofInt 64 ((found : Int) - at_) =
        SelTarget.codeAddr placement asm k := fun k at_ hk => by
    rw [ofNat_add_ofInt_sub, hk]; rfl
  cases hlong : asmLong instrs
  · -- a short branch is one machine instruction
    have hstepEq := at_.step
      (machInstrs := [.branchRel cond lhs rhs (found - (asm.offsets.getD pc 0 : Int))])
      ⟨hget, by simp [fixedAsm, machInstrsAt, hfound, hlong]; rfl, rfl⟩ (by simp)
    refine SelTarget.runs_one ?_
    cases htaken : cond.eval lhsValue rhsValue
    · rw [notTaken htaken]
      change step env state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
      rw [hstepEq, ← hnext (by simp [fixedAsm, hlong, instrLength])]
      simp [exec, hl, hr, htaken]
    · obtain ⟨k, rfl, hk⟩ := taken htaken
      change step env state = some { state with pc := SelTarget.codeAddr placement asm k }
      rw [hstepEq]
      simp [exec, hl, hr, htaken, at_.pcAt, hjump k _ hk]
  · -- a long branch is the inverted branch over a jump
    have hmach : (fixedAsm (asmLong instrs)).machInstrsAt asm.labels (.branch cond lhs rhs l)
        (asm.offsets.getD pc 0) = .ok [.branchRel cond.invert lhs rhs 8,
          .jalRel .zero ((found : Int) - ↑(asm.offsets.getD pc 0 + 4 * 1))] := by
      simp [fixedAsm, machInstrsAt, hfound, hlong, instrLength]; rfl
    have hfirst := at_.step ⟨hget, hmach, rfl⟩ (by simp)
    have hsize : (fixedAsm (asmLong instrs)).size (.branch cond lhs rhs l) = 8 := by
      simp [fixedAsm, hlong, instrLength]
    cases htaken : cond.eval lhsValue rhsValue
    · -- not taken: the inverted branch skips the jump
      rw [notTaken htaken]
      refine SelTarget.runs_one ?_
      change step env state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
      have hcode : SelTarget.codeAddr placement asm (pc + 1) = state.pc + 8#64 := by
        rw [hpc]
        simp only [SelTarget.codeAddr, hsucc, hsize, BitVec.ofNat_add_ofNat, Nat.add_assoc]
      rw [hfirst, hcode]
      simp [exec, hl, hr, Cond.eval_invert, htaken]
    · -- taken: the inverted branch falls through to the jump
      obtain ⟨k, rfl, hk⟩ := taken htaken
      have hmid : step env state = some { state with pc := state.pc + BitVec.ofNat 64 instrLength } := by
        rw [hfirst]; simp [exec, hl, hr, Cond.eval_invert, htaken]
      have at1 : At env placement instrs asm { state with pc := state.pc + BitVec.ofNat 64 instrLength }
          (asm.offsets.getD pc 0 + 4 * 1) :=
        ⟨fixed, hrun, by simp [at_.pcAt, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc]⟩
      refine SelTarget.runs_two hmid rfl ?_
      change step env _ = some { state with pc := SelTarget.codeAddr placement asm k }
      rw [at1.step ⟨hget, hmach, rfl⟩ (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, exec]
      have hpc1 : state.pc + BitVec.ofNat 64 instrLength =
          BitVec.ofNat 64 (placement.codeBase + (asm.offsets.getD pc 0 + 4 * 1)) := at1.pcAt
      rw [hpc1, hjump k _ hk]
      simp [MachState.setReg]


/-- **RISC-V's assembled bytes run as its instructions.** From the address of an instruction of a
placed function, the machine takes the step `stepCode` takes, in one step, none for a label, or
two for a long branch taken, whose first step only moves the next address. The proof fetches the
instruction's machine instructions with `FixedAsm.Placed.fetch_plain`, and a branch reads its
label's offset with `FixedAsm.label_offset`. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsTo env state (target.withPc next.state (SelTarget.codeAddr placement asm next.pc)) := by
  have fixed := placedFixed placed
  have h := fixed.assembled
  have hstep0 := hstep
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  have hsucc := FixedAsm.offset_succ h hget
  have at_ : At env placement instrs asm state (asm.offsets.getD pc 0 + 4 * 0) :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc⟩
  have hnext : (fixedAsm (asmLong instrs)).size instr = 4 →
      state.pc + BitVec.ofNat 64 instrLength = SelTarget.codeAddr placement asm (pc + 1) :=
    fun hsize => by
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
    rw [at_.step ⟨hget, facts.machInstrs _ _ _, facts.noReloc _ _⟩ (by simp)]
    simp only [List.getElem_cons_zero]
    rw [facts.execs, execBasic_next _ _ state.pc _ facts.notRet, hnext (facts.size _), hafter]
    rfl
  cases instr <;> simp [Instr.isPlain] at hplain
  case label l =>
    cases hstep
    refine ⟨0, ?_, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
    have hsame : SelTarget.codeAddr placement asm (pc + 1) = state.pc := by
      rw [hpc]; simp only [SelTarget.codeAddr, hsucc]; rfl
    change some state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) }
    rw [hsame]
  case j l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hoffset := FixedAsm.label_offset h (labelIndex_label hk) rfl
    refine SelTarget.runs_one ?_
    change step env state = some { state with pc := SelTarget.codeAddr placement asm k }
    rw [at_.step ⟨hget, by simp [fixedAsm, machInstrsAt, hoffset]; rfl, rfl⟩ (by simp)]
    simp [exec, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub, MachState.setReg]
  case branch cond lhs rhs l => exact branchRuns at_ hget hstep0
  all_goals simp [target] at hstep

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

/-- **RISC-V's machine and registers obey the laws selection needs.** -/
theorem laws : target.Laws where
  pc_withPc _ _ := rfl
  regs_withPc _ _ := rfl
  mem_withPc _ _ := rfl
  undef_withPc _ _ := rfl
  world_withPc _ _ := rfl
  exitStatus_withPc _ _ := rfl
  withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl
  exec_withPc state addr instr hctl :=
    (execBasic_withPc (state : MachState) addr addr instr).trans
      (execBasic_next _ _ _ _ (by rintro rfl; simp [target] at hctl))
  retAt_withPc _ _ _ := Iff.rfl
  trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target] at h
    obtain ⟨rfl, -⟩ := h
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
      case ecall =>
        cases hperform : syscallAbi.perform env.syscalls env.oracle
          { regs := state.get, mem := state.mem, world := state.world } with
        | none => simp [hperform] at hexec
        | some effect =>
          simp only [hperform] at hexec
          cases hexec
          exact SelTarget.MemKept.of_perform hperform
      all_goals exact (execBasic_kept hexec).2
    | branchRel cond lhs rhs offset =>
      simp only [exec] at hexec
      cases hl : state.get lhs <;> cases hr : state.get rhs <;> simp [hl, hr] at hexec
      cases hexec
      exact ⟨rfl, fun _ _ => rfl⟩
    | jalRel rd offset =>
      simp only [exec] at hexec
      cases hexec
      exact (setReg_mem (state : MachState) rd _).symm ▸ ⟨rfl, fun _ _ => rfl⟩
  assembledRuns := assembledRuns
  offset_zero _ _ h := FixedAsm.offset_zero h
  call_symbol placement instrs asm _ i sym h hpatch hget :=
    FixedAsm.reloc_symbol (fixedAsm_sound _) h hpatch hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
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
  resultScratch_kept := .inl rfl
  frameConv_calleeSaved := rfl
  frameConv_argRegCount := rfl
  frameConv_saves := rfl
  frameConv_syscall _ _ := rfl
  ctl_label _ := rfl
  ctl_jmp _ := rfl
  ctl_call _ := rfl
  ctl_trap := rfl
  ctl_ret := rfl

/-! ## The machine steps of selection's patterns -/

/-- An even address keeps its value when bit 0 is cleared. -/
theorem and_not_one (addr : BitVec 64) (even : addr.toNat % 2 = 0) : addr &&& ~~~1#64 = addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_one]
  by_cases h0 : i = 0
  · subst h0
    simp [BitVec.getLsbD, Nat.testBit, even]
  · simp [h0]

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
  have at_ : At env placement instrs asm state (asm.offsets.getD i 0 + 4 * 0) :=
    ⟨placedFixed placed, hrun, by simpa [SelTarget.codeAddr] using hpc⟩
  obtain ⟨hra, heven⟩ : state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := hret
  refine ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [target, MachState.get] using hsp,
    fun _ _ => rfl, rfl, rfl, rfl, hrun⟩
  change step env state = _
  rw [at_.step (machInstrs := [.plain .ret]) ⟨hget, rfl, rfl⟩ (by simp)]
  simp at heven
  simp [exec, execPlain, execBasic, hra, heven]
  rfl

/-- **`jal ra` calls.** At a call, the machine jumps to the symbol's address, through the field the
linker patched, with the return address, the next instruction's, in `ra`. -/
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
  intro env placement instrs asm (state : MachState) i sym callee sp placed hget hpc hrun hsym _ hsp
  intro _ _ _ _
  change state.pc = _ at hpc
  change state.exitStatus = none at hrun
  have fixed := placedFixed placed
  obtain ⟨field, ⟨address, haddress, hok⟩, hoffset, hfetch⟩ :=
    fixed.fetch_reloc (fixedAsm_sound _) hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  rw [hsym, Option.some.injEq] at haddress
  subst haddress
  have hstep := step_fetched hrun (by rw [hpc]; exact hfetch) (jal_field hok)
  have hret := FixedAsm.codeAddr_succ fixed.assembled hget placement
  have heven : SelTarget.codeAddr placement asm (i + 1) &&& ~~~1 =
      SelTarget.codeAddr placement asm (i + 1) := by
    have := FixedAsm.offset_mod (fixedAsm_sound _) fixed.assembled (i + 1)
    have : placement.codeBase % 4 = 0 := placed.aligned
    exact and_not_one _ (by simp only [SelTarget.codeAddr, BitVec.toNat_ofNat]; omega)
  have hkept : ∀ r : Reg, r ∈ regConv.args ∨ r ∈ Reg.s0 :: regConv.calleeSaved → r ≠ .ra := by
    intro r; cases r <;> decide
  refine ⟨_, hstep, ?_, by simpa [target, MachState.get] using hsp,
    ⟨by simp [MachState.get, hret, ← hpc, fixedAsm, kit, instrLength, target], heven⟩,
    fun r hr => by simp [target, MachState.get, hkept r hr], fun _ _ => rfl, rfl,
    fun _ => rfl, rfl, hrun⟩
  simpa [exec, hpc, SelTarget.codeAddr, target] using
    ofNat_add_ofInt_sub 0 (placement.codeBase + asm.offsets.getD i 0) callee

/-- **A call of C is stuck on RISC-V**, so its step holds of no call. -/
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
  have at_ : At env placement instrs asm state (asm.offsets.getD i 0 + 4 * 0) :=
    ⟨placedFixed placed, hrun, by simpa [SelTarget.codeAddr] using hpc⟩
  have hresults := perform_results hperform
  have hstep := at_.step (machInstrs := [.plain .ecall]) ⟨hget, rfl, rfl⟩ (by simp)
  simp only [List.getElem_cons_zero, exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at hstep
  simp only [List.headD_cons]
  refine ⟨_, hstep, by simp [target, MachState.get], rfl, fun hexit => by simp [hexit, target], fun hexit => ⟨by simp [hexit, target],
    by rw [FixedAsm.codeAddr_succ (placedFixed placed).assembled hget placement, ← hpc]; rfl, ?_⟩⟩
  refine ⟨_, .cons _ _ _ _ _ rfl rfl (by simp [target, kit, scratch0, MachState.get]) (.nil _), ?_,
    fun (r : Reg) hsave hscratch => ?_, fun (r : Reg) hr => ?_, by simp [target], fun _ => rfl,
    by simp [target], by simp [hexit, target]⟩
  · rw [hresults]
    simp [target, kit, scratch0, MachState.get, ImmOp.eval]
  · have h5 : r ≠ .t5 := by rintro rfl; exact hscratch (show Reg.t5 ∈ regConv.scratch by decide)
    have h0 : r ≠ .a0 := by rintro rfl; exact hsave (show Reg.a0 ∈ saveOrder by decide)
    simp [target, kit, scratch0, h5, h0, MachState.get]
  · simp only [target, kit, scratch0] at hr ⊢
    by_cases hz : r = .zero
    · subst hz; simp [MachState.get]
    by_cases h5 : r = .t5
    · subst h5; simp [MachState.get]
    by_cases h0 : r = .a0
    · subst h0; simp [MachState.get]
    simpa [MachState.get, hz, h5, h0] using hr

end Millipede.RV64

module

public import Millipede.Target.RV32.SelPatterns
public import Millipede.Target.RV32.RoundTripReloc
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of RISC-V 32 selection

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
it returns there. `ecall` makes the call that `Backend.SyscallAbi.perform_ready` describes. A `jal ra`
to the entry of a C function is one step, `callC`, whose result `ccall_step` states with the
shared `ExitOk.of_cCall`.
-/

namespace Millipede.RV32

open Millipede.Backend

/-- Whether a function's branches are long: the assembler's choice for a function of 4 KiB or
more. -/
@[expose] public def asmLong (instrs : List Instr) : Bool :=
  4096 ≤ ((fixedAsm false).offsets instrs 0).getLastD 0

/-- Setting a register other than `zero` sets it, and setting `zero` sets nothing. -/
@[simp]
public theorem setReg_regs (state : MachState) (reg : Reg) (value : BitVec 32) :
    (state.setReg reg value).regs =
      if reg = .zero then state.regs
      else fun other => if other = reg then some value else state.regs other := by
  unfold MachState.setReg; split <;> rfl

private theorem setReg_withPc (state : MachState) (pc : BitVec 32) (r : Reg) (v : BitVec 32) :
    ({ state with pc }.setReg r v) = { state.setReg r v with pc } := by
  unfold MachState.setReg; split <;> rfl

/-- An instruction other than `ret` runs alike from any address, and sets the next address to the
one it is given. -/
private theorem execBasic_next (state : MachState) (pc next next' : BitVec 32) (instr : Instr)
    (hret : instr ≠ .ret) :
    execBasic { state with pc } next instr =
      (execBasic state next' instr).map ({ · with pc := next }) := by
  cases instr <;>
    first
    | exact absurd rfl hret
    | rfl
    |
      simp only [execBasic, Option.bind_eq_bind, Option.pure_def, Option.map_bind,
        Option.bind_assoc, Option.map_some, Option.bind_some, Function.comp_def, setReg_withPc,
        MachState.store, MachState.addr, MachState.load, MachState.get]

/-- The RISC-V 32 assembler keeps the facts the shared proof of fetching needs, with short branches
or long. -/
public theorem fixedAsm_sound (long : Bool) : (fixedAsm long).Sound where
  encode_length machInstr word h := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr <;>
      first
      | (cases h; rfl)
      |
        cases long <;>
          { dsimp [fixedAsm, machInstrsAt, bind, Except.bind] at h; split at h <;> cases h <;> rfl
          }
  size_mod instr := by
    cases instr <;> simp only [fixedAsm, instrLength] <;>
      first
      | (cases long <;> rfl)
      | rfl
  reloc instr offset reloc h := by
    cases instr <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fetchBytes_ofNat_32_eq_64 {env : MachEnv} {mem : Memory} {addr : Nat}
    (hlt : addr < 2 ^ 32) :
    env.fetchBytes mem (BitVec.ofNat 32 addr) = env.fetchBytes mem (BitVec.ofNat 64 addr) := by
  simp [MachEnv.fetchBytes, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64)]

private theorem placed_offset_lt_32 {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem)
    {i : Nat} {instr : Instr} (hget : instrs[i]? = some instr) :
    placement.codeBase + (asm.offsets.getD i 0 + (fixedAsm (asmLong instrs)).size instr) <
      2 ^ 32 := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have hcode := placed.codeIn _ hpiece
  have hnoWrap : placement.codeBase + bytes.length < 2 ^ 32 := by simpa using hcode.noWrap
  have hsound := fixedAsm_sound (asmLong instrs)
  have hasm0 : (fixedAsm (asmLong instrs)).assemble instrs = .ok asm := placed.assembled
  have hplen := (FixedAsm.patched_of_ok hsound hasm0 hpatch).1
  obtain ⟨hoff, -, -, hasm⟩ := FixedAsm.assembled_of_ok hasm0
  obtain ⟨hlen, -⟩ := hasm hsound
  obtain ⟨hi, hget'⟩ := List.getElem?_eq_some_iff.mp hget
  have htake :
      asm.offsets.getD i 0 + (fixedAsm (asmLong instrs)).size instr ≤ asm.bytes.length := by
    rw [hoff, FixedAsm.offsets_getD _ instrs 0 i (Nat.le_of_lt hi), Nat.zero_add, hlen]
    have hsplit := List.take_append_drop (i + 1) instrs
    have hsum :
        ((instrs.take (i + 1)).map (fixedAsm (asmLong instrs)).size).sum ≤
          (instrs.map (fixedAsm (asmLong instrs)).size).sum := by
      have heq := congrArg (fun l => (l.map (fixedAsm (asmLong instrs)).size).sum) hsplit
      simp only [List.map_append, List.sum_append] at heq
      omega
    rw [List.take_add_one, hget] at hsum
    simpa using hsum
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hplen ▸ htake) _) hnoWrap

private theorem placed_lt_32 {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem)
    {i j : Nat} {instr : Instr} (hget : instrs[i]? = some instr)
    {machInstrs : List MachInstr}
    (hmach :
      (fixedAsm (asmLong instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok machInstrs)
    (hj : j < machInstrs.length) :
    placement.codeBase + (asm.offsets.getD i 0 + 4 * j) < 2 ^ 32 := by
  have hlt := placed_offset_lt_32 placed hget
  have hbound : 4 * j < (fixedAsm (asmLong instrs)).size instr := by
    cases instr <;> dsimp [fixedAsm, machInstrsAt, bind, Except.bind] at hmach ⊢
    case label => cases hmach; cases hj
    case j =>
      split at hmach <;> cases hmach
      simp [instrLength] at hj ⊢; omega
    case branch =>
      split at hmach
      · cases hmach
      · cases hlong : asmLong instrs <;> simp [hlong] at hmach <;> cases hmach <;>
          simp [instrLength] at hj ⊢ <;> omega
    all_goals cases hmach; simp [instrLength] at hj ⊢; omega
  omega

private theorem codeAddr_succ32 {asm : FixedAsm Instr MachInstr} {instrs : List Instr} {out : AsmOut}
    {i : Nat} {instr : Instr} (h : asm.assemble instrs = .ok out) (hget : instrs[i]? = some instr)
    (placement : Placement) :
    SelTarget.codeAddr placement out (i + 1) (wordBits := 32) =
      SelTarget.codeAddr placement out i (wordBits := 32) + BitVec.ofNat 32 (asm.size instr) := by
  simp only [SelTarget.codeAddr, FixedAsm.offset_succ h hget, BitVec.ofNat_add_ofNat, Nat.add_assoc]

private theorem ofNat_add_ofInt_sub32 (base addr tgt : Nat) :
    BitVec.ofNat 32 (base + addr) + BitVec.ofInt 32 ((tgt : Int) - addr) =
      BitVec.ofNat 32 (base + tgt) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
public theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    (fixedAsm (asmLong instrs)).Placed env mem placement instrs asm := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed; have hcode := placed.codeIn _ hpiece
  exact
    ⟨placed.assembled, bytes, hpatch, hcode.bytesAt, hcode.fetchable,
      by have : placement.codeBase + bytes.length < 2 ^ 32 := by simpa using hcode.noWrap
         omega,
      placed.aligned⟩

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
private theorem step_fetched {env : MachEnv} {state : MachState} {word : List UInt8} {machInstr : MachInstr}
    (hrun : state.exitStatus = none) (hfetch : env.fetchBytes state.mem state.pc = some word)
    (henc : encodeBytes machInstr = some word) :
    step env state = exec env state (state.pc + BitVec.ofNat 32 instrLength) machInstr := by
  simp [step, hrun, fetch, hfetch, List.append_nil _ ▸ decode_encodeBytes henc []]

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_label {code : List Instr} {l k : Nat} (h : target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨i, hget, hctl⟩ := SelTarget.labelIndex_ctl h; cases i <;> simp [target] at hctl
  rwa [hctl] at hget

/-- The machine running at the `j`th machine instruction of instruction `i`, which is `instr`, of a
placed function. This is proof-only evidence. -/
public structure At (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i j : Nat) (instr : Instr) : Prop where
  /-- the function is placed in the state's memory -/
  placed : (fixedAsm (asmLong instrs)).Placed env state.mem placement instrs asm
  /-- the address is within 32 bits -/
  lt32 : placement.codeBase + (asm.offsets.getD i 0 + 4 * j) < 2 ^ 32
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the machine instruction's -/
  pcAt : state.pc = BitVec.ofNat 32 (placement.codeBase + (asm.offsets.getD i 0 + 4 * j))
  /-- instruction `i` is `instr` -/
  get : instrs[i]? = some instr

/-- At the `j`th machine instruction of an instruction without a relocation, the machine executes
that machine instruction. -/
public theorem At.step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i j : Nat} {instr : Instr} {machInstrs : List MachInstr}
    (at_ : At env placement instrs asm state i j instr)
    (hmach :
      (fixedAsm (asmLong instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok machInstrs)
    (noReloc : (fixedAsm (asmLong instrs)).relocAt instr (asm.offsets.getD i 0) = none)
    (hj : j < machInstrs.length) :
    step env state = exec env state (state.pc + BitVec.ofNat 32 instrLength) machInstrs[j] := by
  obtain ⟨_, hmach', hfetch⟩ := at_.placed.fetch_plain (fixedAsm_sound _) at_.get noReloc
  cases hmach.symm.trans hmach'; obtain ⟨word, henc, hf⟩ := hfetch j hj
  rw [← fetchBytes_ofNat_32_eq_64 at_.lt32] at hf
  exact step_fetched at_.running (at_.pcAt ▸ hf) henc

private theorem step0 {env placement instrs asm state i instr machInstr}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm i (wordBits := 32))
    (hget : instrs[i]? = some instr)
    (hmach :
      (fixedAsm (asmLong instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok [machInstr])
    (noReloc : (fixedAsm (asmLong instrs)).relocAt instr (asm.offsets.getD i 0) = none)
    (hsize : (fixedAsm (asmLong instrs)).size instr = instrLength) :
    step env state =
      exec env state (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) machInstr := by
  have fixed := placedFixed placed
  have hlt := placed_lt_32 (j := 0) placed hget hmach (by simp)
  rw [At.step (j := 0) ⟨fixed, hlt, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩ hmach
      noReloc (by simp),
    codeAddr_succ32 fixed.assembled hget placement, ← hpc, hsize];
  rfl

/-- An inverted condition holds exactly when the condition does not. -/
private theorem Cond.eval_invert (cond : Cond) (lhs rhs : BitVec 32) :
    cond.invert.eval lhs rhs = !cond.eval lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- **A plain instruction takes one step.** At the address of a plain instruction of a placed
function, the machine takes the step the instruction takes, to the address after it. -/
public theorem plain_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state after : MachState} {pc : Nat} {instr : Instr}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := 32))
    (hget : instrs[pc]? = some instr)
    (plain : target.ctl instr = .plain) (hafter : target.exec state instr = some after) :
    step env state =
      some { after with pc := SelTarget.codeAddr placement asm (pc + 1) (wordBits := 32) } := by
  rw [target_exec] at hafter; cases instr
  case label | j | branch | call | ret | ecall => exact absurd plain (by simp [target])
  all_goals
    rw [step0 placed hrun hpc hget rfl rfl (by simp only [fixedAsm, instrLength])]
    simp only [exec, execPlain]
    rw [execBasic_next state state.pc _ state.pc _ (by nofun), hafter]
    rfl

/-- **A jump takes one step.** At a `j` of a placed function, the machine goes to the address of
its label in one step. -/
public theorem j_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc l k : Nat} (placed : target.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := 32))
    (hget : instrs[pc]? = some (.j l)) (hk : target.labelIndex instrs l = some k) :
    step env state = some { state with pc := SelTarget.codeAddr placement asm k (wordBits := 32) } := by
  have fixed := placedFixed placed
  have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
  have hlt : placement.codeBase + (asm.offsets.getD pc 0 + 4 * 0) < 2 ^ 32 := by
    have := placed_offset_lt_32 placed hget
    omega
  rw [At.step (j := 0) ⟨fixed, hlt, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
      (by
        simp [fixedAsm, machInstrsAt, hoffset]; rfl)
      rfl (by simp)]
  simp [exec, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub32, MachState.setReg]

/-- **RISC-V 32's assembled bytes run as its instructions.** From the address of an instruction of
a placed function, the machine takes the step `stepCode` takes, in one step, none for a label, or
two for a long branch taken, whose first step only moves the next address. The proof fetches
each machine instruction with `At.step`. -/
public theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := 32))
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsTo env state
      (target.withPc next.state (SelTarget.codeAddr placement asm next.pc (wordBits := 32))) := by
  unfold SelTarget.stepCode at hstep; split at hstep; · cases hstep
  rename_i instr hget; have fixed := placedFixed placed;
  have hlt0 : placement.codeBase + (asm.offsets.getD pc 0 + 4 * 0) < 2 ^ 32 := by
    have := placed_offset_lt_32 placed hget
    omega
  have at_ : At env placement instrs asm state pc 0 instr :=
    ⟨fixed, hlt0, hrun, by simpa [SelTarget.codeAddr] using hpc, hget⟩
  cases instr with
  | label l =>
    cases hstep; refine ⟨0, by omega, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
    change some state =
      some { state with pc := SelTarget.codeAddr placement asm (pc + 1) (wordBits := 32) }
    rw [codeAddr_succ32 fixed.assembled hget, ← hpc]; simp [fixedAsm, instrLength]
  | j l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (j_step placed hrun hpc hget hk)
  | branch cond lhs rhs l =>
    cases hf : findLabelOffset asm.labels l with
    | error =>
      obtain ⟨_, h, -⟩ := fixed.fetch_plain (fixedAsm_sound _) hget rfl
      simp [fixedAsm, machInstrsAt, hf, bind, Except.bind] at h
    | ok found =>
      obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
      obtain ⟨lv, hl, rv, hr, rfl⟩ :
        ∃ x, state.get lhs = some x ∧ ∃ y, state.get rhs = some y ∧ cond.eval x y = taken := by
        simpa only [target, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] using hholds
      cases htaken : cond.eval lv rv <;> simp only [htaken] at hstep
      · cases hstep; refine SelTarget.runs_one ?_;
        cases hlong : asmLong instrs <;>
          ( dsimp [target, SelTarget.withPc]
            rw [at_.step
                (by
                  simp [fixedAsm, machInstrsAt, hlong, hf]; rfl)
                rfl (by simp),
              codeAddr_succ32 fixed.assembled hget, ← hpc]
            simp [exec, hl, hr, htaken, Cond.eval_invert, hlong, fixedAsm, instrLength])
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
        have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
        rw [hf] at hoffset; cases hoffset; cases hlong : asmLong instrs
        · refine SelTarget.runs_one ?_; dsimp [target, SelTarget.withPc]
          rw [at_.step
              (by
                simp [fixedAsm, machInstrsAt, hlong, hf]; rfl)
              rfl (by simp)]
          simp [exec, hl, hr, htaken, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub32]
        · let mid := { state with pc := state.pc + BitVec.ofNat 32 instrLength }
          have hlt1 : placement.codeBase + (asm.offsets.getD pc 0 + 4 * 1) < 2 ^ 32 := by
            have hlt := placed_offset_lt_32 placed hget
            have hsize : (fixedAsm (asmLong instrs)).size (.branch cond lhs rhs l) = 8 := by
              simp [fixedAsm, hlong, instrLength]
            rw [hsize] at hlt
            omega
          have at1 : At env placement instrs asm mid pc 1 _ :=
            ⟨fixed, hlt1, hrun, by
              simp [mid, at_.pcAt, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc], hget⟩
          refine SelTarget.runs_two (middle := mid) ?_ rfl ?_
          · change step env state = _;
            rw [at_.step
                (by
                  simp [fixedAsm, machInstrsAt, hlong, hf]; rfl)
                rfl (by simp)]
            simp [exec, hl, hr, htaken, Cond.eval_invert]; rfl
          · change step env mid =
              some { state with pc := SelTarget.codeAddr placement asm k (wordBits := 32) }
            rw [at1.step
                (by
                  simp [fixedAsm, machInstrsAt, hlong, hf]; rfl)
                rfl (by simp),
              List.getElem_cons_succ, List.getElem_cons_zero]
            simp only [exec]; rw [at1.pcAt];
            simpa [mid, SelTarget.codeAddr, instrLength] using
              ofNat_add_ofInt_sub32 placement.codeBase (asm.offsets.getD pc 0 + 4)
                (asm.offsets.getD k 0)
  | call
  | ret
  | ecall => simp [target] at hstep
  | _ =>
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (plain_step placed hrun hpc hget rfl hafter)

/-- A plain instruction keeps the world, the exit status, the regions and every byte that may not
be written. -/
public theorem execBasic_kept {state after : MachState} {next : BitVec 32} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.world = state.world ∧
      after.exitStatus = state.exitStatus ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr with
  | label
  | j
  | branch
  | call
  | ecall => cases h
  | store =>
    simp [execBasic, MachState.store, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, ⟨_, -, _, hs, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hs⟩
  | _ =>
    simp only [execBasic, MachState.load, Option.bind_eq_bind, Option.pure_def] at h
    (repeat (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h))
    cases h
    try (simp only [MachState.setReg]; split)
    all_goals exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- The register numbers of liveness name the registers. -/
private theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

private theorem regNum_lt_32 (r : Reg) : r.num < 32 := by cases r <;> decide

private theorem reg_all {p : Reg → Bool} (h : (List.range 32).all (fun i => p (Reg.ofNum i)) = true)
    (r : Reg) : p r = true := by
  rw [← Reg.ofNum_num r]; exact List.all_eq_true.mp h r.num (List.mem_range.mpr (regNum_lt_32 r))

/-- A register outside the reserved and scratch registers is caller-saved or callee-saved, and not
both. -/
private theorem regConv_saved (r : Reg) :
    r ∉ regConv.reserved →
      r ∉ regConv.scratch →
      (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
        ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) :=
  of_decide_eq_true <|
    reg_all (p := fun r =>
      decide
        (r ∉ regConv.reserved →
          r ∉ regConv.scratch →
          (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
            ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved)))
      (by decide) r

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
public theorem callC_outcome {env : MachEnv} {state final : MachState} {entry : CEntry} {next : BitVec 32}
    (h : callC env state entry next = some final) :
    ∃ args outcome,
      cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
        final =
          state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
            next := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at h; obtain ⟨_, _, h⟩ := h
  split at h; · cases h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, outcome, hcall, rfl⟩ := h; exact ⟨_, outcome, hcall, rfl⟩

/-- **RISC-V 32's machine and registers obey the laws selection needs.** -/
public theorem laws : target.Laws := by
  constructor
  case exec_withPc =>
    exact fun _ _ _ h =>
      execBasic_next _ _ _ _ _
        (by
          rintro rfl; simp [target] at h)
  (case branch_withPc =>
      intro instr _ _ _ _ h; cases instr <;> simp [target] at h; rcases h with ⟨rfl, rfl⟩; rfl)
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).2.1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2.2
  case step_kept =>
    intro env (state : MachState) (next : MachState) h
    simp only [target, step, Option.bind_eq_bind] at h; split at h; · cases h
    obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h;
    cases machInstr with
    | plain instr =>
      cases instr <;> simp only [exec, execPlain] at hexec
      case
        ecall =>
        cases hp :
            syscallAbi.perform env.syscalls env.oracle
              { regs := state.get, mem := state.mem, world := state.world } <;>
          simp [hp] at hexec
        cases hexec; exact SelTarget.MemKept.of_perform hp
      all_goals exact (execBasic_kept hexec).2.2
    | jalRel _ _ =>
      simp only [exec] at hexec; split at hexec
      · obtain ⟨_, _, hc, rfl⟩ := callC_outcome hexec
        split <;> exact SelTarget.MemKept.of_cCallMeaning hc
      · cases hexec; exact ⟨by simp, fun _ _ => by simp⟩
    | branchRel =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hexec; obtain ⟨_, -, _, -, rfl⟩ := hexec
      exact SelTarget.MemKept.refl _
  (case assembledRuns => exact assembledRuns); (case resultScratch_kept => exact .inl rfl)
  case offset_zero => exact fun _ _ h => FixedAsm.offset_zero h
  case call_symbol =>
    exact fun _ _ asm _ i sym h hpatch hget =>
      FixedAsm.reloc_symbol (fixedAsm_sound _) h hpatch hget (reloc :=
        ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  case regNum_inj =>
    exact fun r r' h =>
      (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  (case regNum_lt => exact regNum_lt_32); (case saved_ok => exact regConv_saved)
  all_goals
    first
    | (intros; rfl)
    | decide

/-! ## The machine steps of selection's patterns -/

/-- An even address keeps its value when bit 0 is cleared. -/
private theorem and_not_one (addr : BitVec 32) (even : addr.toNat % 2 = 0) : addr &&& ~~~1#32 = addr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit, even]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, BitVec.getLsbD_one]; simp

/-- **`ret` returns.** At `ret`, the machine goes to the address in `ra`, which is even, and
changes nothing else. -/
public theorem ret_step :
    ∀ env placement instrs asm state i retAddr (sp : BitVec 32),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some target.kit.ret →
        target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32) →
        target.exitStatus state = none →
        target.retAt state retAddr →
        target.regs state target.sp = some sp →
        ∃ next,
          target.step env state = some next ∧
            target.pc next = retAddr ∧
            target.regs next target.sp = some (sp + BitVec.ofNat 32 target.retBytes) ∧
            (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
            target.mem next = target.mem state ∧
            target.undef next = target.undef state ∧
            target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp
  obtain ⟨hra, heven⟩ : state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := hret
  refine
    ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [target, MachState.get] using hsp, fun _ _ =>
      rfl, rfl, rfl, rfl, hrun⟩
  change step env state = _
  rw [step0 placed hrun hpc hget rfl rfl (by rfl)]
  simp only [exec, execPlain, execBasic, hra, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl] at heven ⊢
  rw [heven]
  rfl

/-- **`jal ra` calls.** At a call, the machine jumps to the symbol's address, through the field the
linker patched. A call of the entry of a C function is one step, `callC`, and otherwise the step
puts the return address, the next instruction's, in `ra`. -/
private theorem call_stepped {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {callee : Nat}
    (placed : target.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i (wordBits := 32))
    (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) :
    step env state =
      match env.cEntryAt callee (wordBits := 32) with
      | some entry =>
        callC env state entry (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32))
      | none =>
        some
          { state.setReg .ra (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) with
            pc := BitVec.ofNat 32 callee } := by
  have fixed := placedFixed placed
  obtain ⟨_, ⟨_, haddress, hok⟩, _, hfetch⟩ :=
    fixed.fetch_reloc (fixedAsm_sound _) hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  rw [hsym, Option.some.injEq] at haddress; subst haddress
  have hnext :
    state.pc + BitVec.ofNat 32 instrLength =
      SelTarget.codeAddr placement asm (i + 1) (wordBits := 32) := by
    simp [codeAddr_succ32 fixed.assembled hget placement, ← hpc, fixedAsm, kit, instrLength,
      target]
  have htarget :
    state.pc + BitVec.ofInt 32 ((callee : Int) - ↑(placement.codeBase + asm.offsets.getD i 0)) =
      BitVec.ofNat 32 callee := by
    simpa [hpc, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub32 0 (placement.codeBase + asm.offsets.getD i 0) callee
  rw [step_fetched hrun
      (by
        rw [hpc, SelTarget.codeAddr, fetchBytes_ofNat_32_eq_64]
        · exact hfetch
        · have := placed_offset_lt_32 placed hget; omega)
      (jal_field hok)]
  simp only [exec, htarget, hnext, MachEnv.cEntryAt_ofNat, ite_true]
  cases env.cEntryAt callee (wordBits := 32) <;> rfl

/-- **`jal ra` calls.** At a call to an address that is no entry of a C function, the machine
jumps to the symbol's address with the return address, the next instruction's, in `ra`. -/
public theorem call_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 32),
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32) →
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
            target.pc next = BitVec.ofNat 32 callee ∧
            target.regs next target.sp = some (sp - BitVec.ofNat 32 target.retBytes) ∧
            target.retAt next (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) ∧
            (∀ hiddenResult r,
              r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
                target.regs next r = target.regs state r) ∧
            (∀ a,
              inRange (sp.toNat - target.retBytes) target.retBytes a = false →
                (target.mem next).bytes a = (target.mem state).bytes a) ∧
            (target.mem next).regions = (target.mem state).regions ∧
            (∀ a, target.undef next a = false) ∧
            target.world next = target.world state ∧ target.exitStatus next = none := by
  intro env placement instrs asm (state : MachState) i sym callee sp placed hget hpc hrun hsym hc
    hsp _ _ _ _
  have hstep := call_stepped placed hget hpc hrun hsym
  rw [show env.cEntryAt callee (wordBits := 32) = none by simpa [target] using hc] at hstep
  have : placement.codeBase % 4 = 0 := placed.aligned
  have := FixedAsm.offset_mod (fixedAsm_sound _) (placedFixed placed).assembled (i + 1)
  refine
    ⟨_, hstep, rfl, by simpa [target, MachState.get] using hsp,
      ⟨by simp [MachState.get, MachState.setReg],
        and_not_one _
          (by
            simp only [SelTarget.codeAddr, BitVec.toNat_ofNat]; omega)⟩,
      fun b (r : Reg) hr => by
      have hne : r ≠ .ra := by
        rintro rfl; change _ ∈ regConv.argRegs b ∨ _ ∈ Reg.s0 :: regConv.calleeSaved at hr
        cases b <;> simp [regConv, RegConv.argRegs] at hr
      simp [target, MachState.get, MachState.setReg, hne], fun _ _ => rfl, rfl, fun _ => rfl, rfl,
      hrun⟩

/-- The registers a call of C does not clobber keep their values. -/
private theorem returned_get (state : MachState) (outcome : CallOutcome 32) (next : BitVec 32) {r : Reg}
    (kept : r ∉ callerSavedRegs) : (state.returned outcome next).get r = state.get r := by
  unfold MachState.returned;
  split <;>
    simp [MachState.get, MachState.setReg, MachState.forgetRegs, kept,
      show r ≠ .a0 from fun h => kept (h ▸ by decide),
      show r ≠ .a1 from fun h => kept (h ▸ by decide)]

/-- A call of C leaves the exit status as it was. -/
public theorem returned_exitStatus (state : MachState) (outcome : CallOutcome 32) (next : BitVec 32) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned; split <;> simp [MachState.setReg, MachState.forgetRegs]

/-- A call of C leaves its result words in `a0` and `a1`. -/
private theorem returned_results (state : MachState) (outcome : CallOutcome 32) (next : BitVec 32) (i : Nat)
    (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).get [Reg.a0, .a1][i] = some outcome.results[i] := by
  unfold MachState.returned; split <;> simp [MachState.get, MachState.setReg]
  · rename_i empty; simp [empty] at h
  · rename_i low empty;
    obtain rfl : i = 0 :=
      (by
        simp [empty] at h; omega);
    simp [empty]
  · rename_i low high rest same; rcases i with _ | _ | i <;> simp [same] <;> omega

/-- The argument words that `ArgsAt` places in registers `regs` and on the stack from `sp` up are
those `callC` reads. -/
private theorem callC_args {state : MachState} {sp : BitVec 32} {args : List (BitVec 32)} {regs : List Reg}
    (hsp : state.get .sp = some sp)
    (regArgs : ∀ i (h : i < regs.length) (h' : i < args.length), state.get regs[i] = some args[i])
    (stackArgs :
      ∀ i (h : i < args.length),
        regs.length ≤ i → target.wordAt state sp (4 * (i - regs.length)) = some args[i]) :
    (regs.take args.length).mapM state.get = some (args.take regs.length) ∧
      (List.range (args.length - regs.length)).mapM
          (fun j => state.load .w4 .sp (4 * (j : Nat) : Int)) =
        some (args.drop regs.length) := by
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simpa only [List.getElem_take] using
            regArgs j
              (by
                simp at h; omega)
              (by
                simp at h'; omega)⟩,
      mapM_some_iff.mpr ⟨by simp, fun j _ h' => ?_⟩⟩
  simp only [List.getElem_range, List.getElem_drop]
  have offset : (4 * (j : Int) % 4294967296).toNat = 4 * j % 4294967296 := by
    omega
  simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr, hsp,
    MemWidth.bytes, target_wordBytes, offset, Nat.add_mod_mod] using
    stackArgs (regs.length + j)
      (by
        simp at h'; omega)
      (by omega)

private theorem ccall_step_aux
    {env placement instrs asm state i sym callee sp meaning args linMem hidden outcome}
    (isHidden : Bool) (placed : target.Placed env placement instrs asm (target.mem state))
    (hget : instrs[i]? = some (target.kit.call sym))
    (hpc : target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32))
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
        target.ExitOk state (sp - BitVec.ofNat 32 target.retBytes)
          (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) target.retBytes hidden
          (if isHidden then { outcome with results := [] } else outcome) next := by
  obtain ⟨entry, hentry, rfl⟩ :
    ∃ entry,
      env.cEntryAt callee (wordBits := 32) = some entry ∧ cCallMeaning env.oracle entry = meaning := by
    simpa [target] using hc
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (hidden := fun a =>
      hidden a || inRange (sp.toNat - target.retBytes) target.retBytes a) view hmeaning
  have regArgsEq : target.kit.conv.argRegs isHidden = cArgRegs := by cases isHidden <;> rfl
  obtain ⟨regs, stack⟩ :=
    callC_args (regs := cArgRegs) hsp (regArgsEq ▸ argsAt.regArgs) (regArgsEq ▸ argsAt.stackArgs)
  let res := if isHidden then { machOut with results := [] } else machOut
  let pc' := SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)
  rw [count] at regs stack
  refine ⟨state.returned res pc', (call_stepped placed hget hpc hrun hsym).trans ?_, ?_⟩
  · rw [hentry];
    simp [callC, show (state : MachState).get .sp = some sp from hsp, aligned,
      show entry.hiddenResult = isHidden by simpa [target, hentry] using hres, res, regs, stack,
      List.take_append_drop,
      show cCallMeaning env.oracle entry state.world args state.mem = some machOut from machine];
    rfl
  · have exitOk := (returned_exitStatus state res pc').trans hrun
    have spOk := (returned_get state res pc' (by decide : Reg.sp ∉ callerSavedRegs)).trans hsp
    have savedOk := fun r hr =>
      returned_get state res pc'
        ((by decide : ∀ r ∈ Reg.s0 :: regConv.calleeSaved, r ∉ callerSavedRegs) r hr)
    cases isHidden
    · exact
        SelTarget.ExitOk.of_cCall target rfl view hmeaning machine rfl exitOk spOk savedOk
          (fun j h h' => returned_results state machOut pc' j h h') rfl rfl fun _ => rfl
    · exact
        SelTarget.ExitOk.of_cCallHidden target rfl view hmeaning machine rfl exitOk spOk savedOk rfl
          rfl fun _ => rfl

/-- **A call of C makes the call in one step, returning as its meaning says.** The step is
`callC`: it reads the argument words that `ArgsAt` places in `a0` to `a7` and on the stack, makes
the call that `cCallMeaning` gives on the machine's memory, which is the call Lin's view makes, and
returns with the results in `a0` and `a1`, the callee-saved registers and `sp` as they were. -/
public theorem ccall_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 32) meaning args linMem hidden
      outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32) →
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
            target.ExitOk state (sp - BitVec.ofNat 32 target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) target.retBytes hidden outcome next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc hnot hsp aligned _ _ _ _ argsAt view
    hmeaning =>
  ccall_step_aux false placed hget hpc hrun hsym hc (hnot rfl) hsp aligned argsAt view hmeaning

/-- **A call of C that returns through a hidden pointer makes the call in one step**: `callC`
reads the pointer and the other argument words from `a0` to `a7` and then from the stack, and
returns with no result word in a register, the callee-saved registers and `sp` as they were. -/
public theorem hccall_step :
    ∀ env placement instrs asm state i sym callee (sp : BitVec 32) meaning args linMem hidden
      outcome,
      target.kit.conv.hiddenArgs.isSome →
        target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some (target.kit.call sym) →
        target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32) →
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
            target.ExitOk state (sp - BitVec.ofNat 32 target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1) (wordBits := 32)) target.retBytes hidden
              { outcome with results := [] } next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc isHidden hsp aligned _ _ _ _ argsAt
    view hmeaning =>
  ccall_step_aux true placed hget hpc hrun hsym hc isHidden hsp aligned argsAt view hmeaning

/-- **`ecall` makes the system call.** At `ecall` with the registers ready, the machine makes the
call the shared model makes, which ends the process at an exit and otherwise leaves its result in
`a0`, which `addi t5, a0, 0` copies to `t5`. -/
public theorem trap_step :
    ∀ env placement instrs asm state i vals outcome,
      target.Placed env placement instrs asm (target.mem state) →
        instrs[i]? = some target.kit.trap →
        target.pc state = SelTarget.codeAddr placement asm i (wordBits := 32) →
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
                target.pc next = SelTarget.codeAddr placement asm (i + 1) (wordBits := 32) ∧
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
  intro env placement instrs asm (state : MachState) i vals outcome placed hget hpc hrun hready _
    hperform
  obtain ⟨number, rest, rfl, ready⟩ :=
    SyscallAbi.ready_of (abi := syscallAbi) (regs := state.get) rfl rfl hready (by decide)
  have hsys :
    syscallAbi.perform env.syscalls env.oracle
        { regs := state.get, mem := state.mem, world := state.world } =
      _ :=
    SyscallAbi.perform_ready ready hperform
  have hstep := step0 placed hrun hpc hget rfl rfl (by simp [fixedAsm, instrLength, kit])
  simp only [exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hstep
  refine
    ⟨_, hstep, by simp [target, MachState.get], rfl, fun hexit => by
      simp at *; simp [hexit], fun hexit =>
      ⟨by
        simp at hexit; simp [hexit], rfl, _,
        .cons _ _ _ _ _ rfl rfl (by simp [target, kit, scratch0, MachState.get]) (.nil _), ?_,
        fun (r : Reg) hsave hscratch => ?_, fun (r : Reg) hr => ?_, by simp [target], fun _ => rfl,
        by simp [target], by
        simp at hexit; simp [hexit]⟩⟩
  · rw [perform_results hperform]; simp [target, kit, scratch0, MachState.get, ImmOp.eval]
  · simp [target, kit, scratch0,
      show r ≠ .t5 from fun h => hscratch (h ▸ (by decide : Reg.t5 ∈ regConv.scratch)),
      show r ≠ .a0 from fun h => hsave (h ▸ (by decide : Reg.a0 ∈ saveOrder)), MachState.get]
  · simp only [target, kit, scratch0, MachState.get] at hr ⊢
    by_cases hz : r = .zero <;> simp [hz, apply_ite (f := Option.isSome)] at hr ⊢; simp [hr]

end Millipede.RV32

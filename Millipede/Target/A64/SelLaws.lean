module

public import Millipede.Target.A64.SelectCorrect
import Millipede.Target.A64.RoundTripReloc
public import Millipede.Backend.SelCount
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of AArch64 selection

`laws` proves `Backend.SelTarget.Laws` for `target`: the model's laws, the register facts checked
by `decide`, and `assembledRuns`, which shows that placed bytes of an assembled function step as
its instructions do. `codeStep` and `assembledRuns` rest on `FixedAsm.Placed.fetch_plain`, with
`fixedAsm_sound` for the assembler's facts and `decode_encodeBytes` to read fetched bytes back.

`ret_step`, `call_step`, `ccall_step_for`, and `trap_step` supply the machine-step fields of
`Backend.SelTarget.Patterns` for `target`. A call fetches the field the linker patched, which
`call26_field` shows is the encoding of `bl`, and `svc` makes the system call that
`Backend.SyscallAbi.perform_ready` describes. A `bl` to a C function entry executes `callC` in
one step, whose postcondition `ccall_step_for` proves through `ExitOk.of_cCall`.
-/

namespace Millipede.A64

open Millipede.Backend

/-- An instruction other than `ret` runs alike from any address and sets the next address to the
value it is given. -/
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
    simp only [execBasic]
    cases Cond.eval _ _ <;> rfl
  | _ =>
    simp only [execBasic, MachState.load, MachState.store, MachState.setReg, MachState.addr,
      MachState.idxOffset, Option.bind_eq_bind, Option.pure_def, Option.map_bind, Option.bind_assoc,
      Option.map_some, Option.bind_some, Function.comp_def]

/-- The AArch64 assembler keeps the facts the shared proof of fetching needs. -/
public theorem fixedAsm_sound : fixedAsm.Sound where
  encode_length instr bytes h := by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  machInstrs_size labels instr offset machs h := by
    cases instr with
    | b label
    | bcond _ label =>
      cases hfind : findLabelOffset labels label with
      | error err => simp [fixedAsm, machInstrAt, hfind, Functor.map, Except.map] at h
      | ok
        targetOff =>
        simp only [fixedAsm, machInstrAt, hfind, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at h
        cases h
        rfl
    | _ =>
      cases h
      rfl
  size_mod instr := by cases instr <;> simp [fixedAsm, instrLength]
  reloc instr offset reloc h := by
    cases instr <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
public theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    fixedAsm.Placed env mem placement instrs asm :=
  let ⟨bytes, hpatch, hpiece⟩ := placed.placed
  ⟨placed.assembled, bytes, hpatch, { placed.codeIn _ hpiece with aligned := placed.aligned }⟩

/-- Evidence that fetching at `state.pc` in `env` produces the encoded bytes of `machInstr`. This
is a mix: `word` is data, and `fetched` and `encoded` are proofs. -/
private structure FetchWitness (env : MachEnv) (state : MachState) (machInstr : MachInstr) where
  /-- the four bytes fetched from memory -/
  word : List UInt8
  /-- fetching from `state.pc` returns `word` -/
  fetched : env.fetchBytes state.mem state.pc = some word
  /-- `word` is the encoding of `machInstr` -/
  encoded : encodeBytes machInstr = some word

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
private theorem step_fetched {env : MachEnv} {state : MachState} {machInstr : MachInstr}
    (hrun : state.exitStatus = none) (witness : FetchWitness env state machInstr) :
    step env state = exec env state (state.pc + BitVec.ofNat 64 instrLength) machInstr := by
  have decoded : decode witness.word = some machInstr := by
    simpa only [List.append_nil] using decode_encodeBytes witness.encoded []
  simp only [step, hrun, fetch, witness.fetched, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, decoded]

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_label {code : List Instr} {l k : Nat}
    (h : target.labelIndex code l = some k) : code[k]? = some (.label l) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl h
  cases instr <;> cases hctl
  exact hget

/-- An assembled AArch64 function together with its execution environment and placement. This is
data. -/
public structure PlacedCode where
  /-- the machine execution environment -/
  env : MachEnv
  /-- the placement of the image -/
  placement : Placement
  /-- the selected instruction list -/
  instrs : List Instr
  /-- the assembled output of `instrs` -/
  asm : AsmOut

/-- The machine running at instruction `pc` of a placed function. This is proof-only evidence. -/
public structure At (code : PlacedCode) (state : MachState) (pc : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : target.Placed code.env code.placement code.instrs code.asm state.mem
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the instruction's -/
  pcAt : state.pc = SelTarget.codeAddr code.placement code.asm pc

/-- Evidence that instruction `pc` of `code` has no relocation and assembles to the single machine
instruction `machInstr`. This is a mix: `instr` is data, and the remaining fields are proofs. -/
private structure PlainAt (code : PlacedCode) (pc : Nat) (machInstr : MachInstr) where
  /-- the selector instruction at index `pc` -/
  instr : Instr
  /-- `code.instrs` holds `instr` at `pc` -/
  atPc : code.instrs[pc]? = some instr
  /-- `instr` assembles to `[machInstr]` -/
  asMach :
    fixedAsm.machInstrsAt code.asm.labels instr (code.asm.offsets.getD pc 0) = .ok [machInstr]
  /-- `instr` carries no relocation -/
  noReloc : fixedAsm.relocAt instr (code.asm.offsets.getD pc 0) = none

/-- At an instruction without a relocation that stands for one machine instruction, the machine
executes that machine instruction with the next instruction's address as the fallthrough PC. -/
private theorem At.step {code : PlacedCode} {state : MachState} {pc : Nat} {machInstr : MachInstr}
    (at_ : At code state pc) (plain : PlainAt code pc machInstr) :
    step code.env state =
      exec code.env state (SelTarget.codeAddr code.placement code.asm (pc + 1)) machInstr := by
  have fixed := placedFixed at_.placed
  obtain ⟨_, hmach', hfetch⟩ :=
    fixed.fetch_plain (ctx := ⟨code.env, state.mem, code.placement, code.instrs, code.asm⟩)
      fixedAsm_sound ⟨pc, plain.instr, plain.atPc, plain.noReloc⟩
  cases plain.asMach.symm.trans hmach'
  obtain ⟨word, henc, hf⟩ := hfetch 0 (by simp)
  have sizeEq :=
    fixedAsm_sound.machInstrs_size code.asm.labels plain.instr (code.asm.offsets.getD pc 0)
      [machInstr] plain.asMach
  rw [FixedAsm.codeAddr_succ ⟨_, _, fixed.assembled⟩ ⟨pc, plain.instr, plain.atPc⟩, ← sizeEq, ←
    at_.pcAt]
  have fetched : code.env.fetchBytes state.mem state.pc = some word := by
    rw [at_.pcAt]
    simpa [SelTarget.codeAddr] using hf
  exact step_fetched at_.running ⟨word, fetched, henc⟩

/-- A conditional branch instruction located at index `pc` of `code`. This is a mix: `pc`,
`cond`, and `label` are data, and `atPc` is a proof. -/
private structure BcondAt (code : PlacedCode) where
  /-- the instruction index of the conditional branch -/
  pc : Nat
  /-- the branch condition -/
  cond : Cond
  /-- the target label number -/
  label : Nat
  /-- `code.instrs` holds `bcond cond label` at `pc` -/
  atPc : code.instrs[pc]? = some (.bcond cond label)

/-- Executing a conditional branch instruction at `bcond.pc` takes one machine step matching
`stepCode`. -/
private theorem codeStep_bcond {code : PlacedCode} {state : MachState} {next : target.CodeStep}
    (bcond : BcondAt code) (at_ : At code state bcond.pc)
    (hstep : target.stepCode code.instrs bcond.pc state = some next) :
    target.RunsToIn code.env state
      (target.withPc next.state (SelTarget.codeAddr code.placement code.asm next.pc)) 1 := by
  have hlabel {l k} (hk : target.labelIndex code.instrs l = some k) :=
    FixedAsm.label_offset ⟨_, _, (placedFixed at_.placed).assembled⟩ ⟨k, _, labelIndex_label hk⟩ rfl
  cases hfound : findLabelOffset code.asm.labels bcond.label with
  | error =>
    obtain ⟨_, hmach, -⟩ :=
      (placedFixed at_.placed).fetch_plain (ctx :=
        ⟨code.env, state.mem, code.placement, code.instrs, code.asm⟩) fixedAsm_sound
        ⟨bcond.pc, _, bcond.atPc, rfl⟩
    simp [fixedAsm, machInstrAt, hfound, Functor.map, Except.map] at hmach
  | ok
    found =>
    have asMach :
      fixedAsm.machInstrsAt code.asm.labels (.bcond bcond.cond bcond.label)
          (code.asm.offsets.getD bcond.pc 0) =
        .ok [.bcondRel bcond.cond (found - code.asm.offsets.getD bcond.pc 0)] := by
      simp [fixedAsm, machInstrAt, hfound]
      rfl
    refine
      SelTarget.runs_one_le
        ((at_.step ⟨.bcond bcond.cond bcond.label, bcond.atPc, asMach, rfl⟩).trans ?_)
    simp only [SelTarget.stepCode, bcond.atPc, target] at hstep
    obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    cases taken
    · cases hstep
      simp [exec, hholds]
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
      cases (hlabel hk).symm.trans hfound
      simp [exec, hholds, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub]

/-- AArch64's assembled bytes run as its instructions, taking at most one machine step for each
instruction step. Labels advance in zero machine steps, branches and plain instructions in one. -/
public theorem codeStep {code : PlacedCode} {state : MachState} {pc : Nat} {next : target.CodeStep}
    (at_ : At code state pc) (hstep : target.stepCode code.instrs pc state = some next) :
    target.RunsToIn code.env state
      (target.withPc next.state (SelTarget.codeAddr code.placement code.asm next.pc)) 1 := by
  have hlabel {l k} (hk : target.labelIndex code.instrs l = some k) :=
    FixedAsm.label_offset ⟨_, _, (placedFixed at_.placed).assembled⟩ ⟨k, _, labelIndex_label hk⟩ rfl
  unfold SelTarget.stepCode at hstep
  cases hget : code.instrs[pc]? with
  | none => simp [hget] at hstep
  | some instr =>
    rw [hget] at hstep
    cases instr with
    | label l =>
      cases hstep
      refine ⟨0, by omega, ?_, fun _ _ h => by omega⟩
      simp [SelTarget.stepN,
        FixedAsm.codeAddr_succ ⟨_, _, (placedFixed at_.placed).assembled⟩ ⟨pc, _, hget⟩, ← at_.pcAt,
        fixedAsm]
    | b l =>
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
      have asMach :
        fixedAsm.machInstrsAt code.asm.labels (.b l) (code.asm.offsets.getD pc 0) =
          .ok [.bRel (code.asm.offsets.getD k 0 - code.asm.offsets.getD pc 0)] := by
        simp [fixedAsm, machInstrAt, hlabel hk]
        rfl
      exact
        SelTarget.runs_one_le
          ((at_.step ⟨.b l, hget, asMach, rfl⟩).trans
            (by simp [exec, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub]))
    | bcond cond l =>
      exact codeStep_bcond ⟨pc, cond, l, hget⟩ at_ (by simpa [SelTarget.stepCode, hget] using hstep)
    | bl _
    | ret
    | svc => cases hstep
    | _ =>
      obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
      refine SelTarget.runs_one_le ((at_.step ⟨_, hget, rfl, rfl⟩).trans ?_)
      simp only [exec, execPlain]
      exact
        (execBasic_withPc state state.pc _ _ _ (by nofun)).trans (congrArg (Option.map _) hafter)

/-- Each plain instruction of AArch64 runs in at most one machine step. -/
public theorem oneStep : target.OneStep :=
  fun env placement instrs asm _state _pc _next _instr placed hrun hpc hget plain ran =>
  codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩
    (SelTarget.stepCode_plain ⟨_, hget, plain, ran⟩)

/-- A plain load instruction preserves exit status, world, and memory. -/
private theorem execBasic_load_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    match instr with
    | .ldr .. | .ldrIdx .. =>
      after.exitStatus = state.exitStatus ∧ after.world = state.world ∧ after.mem = state.mem
    | _ => True := by
  cases instr with
  | ldr w dst base
    off =>
    cases h1 : state.load w base off <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | ldrIdx w dst base idx sc =>
    cases h1 : state.idxOffset w idx sc with
    | none => simp [execBasic, h1] at h
    | some off =>
      cases h2 : state.load w base off <;> simp [execBasic, h1, h2] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩
  | _ => trivial

/-- A plain instruction that does not store to memory preserves exit status, world, and memory. -/
private theorem execBasic_pure_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (notStore : ∀ w src base off, instr ≠ .str w src base off)
    (notStoreIdx : ∀ w src base idx sc, instr ≠ .strIdx w src base idx sc)
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧ after.world = state.world ∧ after.mem = state.mem := by
  cases instr with
  | str w src base off => exact absurd rfl (notStore w src base off)
  | strIdx w src base idx sc => exact absurd rfl (notStoreIdx w src base idx sc)
  | b _
  | bcond _ _
  | bl _
  | label _
  | svc => cases h
  | reg op dst lhs rhs =>
    cases h1 : state.regs lhs <;> simp [execBasic, h1] at h
    cases h2 : state.regs rhs <;> simp [h2] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | mvn dst src =>
    cases h1 : state.regs src <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | msub dst lhs rhs acc =>
    cases h1 : state.regs lhs <;> simp [execBasic, h1] at h
    cases h2 : state.regs rhs <;> simp [h2] at h
    cases h3 : state.regs acc <;> simp [h3] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | addImm dst src imm
  | subImm dst src imm =>
    cases h1 : state.regs src <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cmpImm lhs imm =>
    cases h1 : state.regs lhs <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cmp lhs rhs =>
    cases h1 : state.regs lhs <;> simp [execBasic, h1] at h
    cases h2 : state.regs rhs <;> simp [h2] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | movz dst imm shift =>
    simp only [execBasic, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | movk dst imm shift =>
    cases h1 : state.regs dst <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | cset dst cond =>
    cases h1 : cond.eval state.flags <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  | ldr w dst base off => exact execBasic_load_kept h
  | ldrIdx w dst base idx sc => exact execBasic_load_kept h
  | ret =>
    cases h1 : state.regs .x30 <;> simp [execBasic, h1] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

/-- A plain instruction keeps the exit status, the events, the regions, and every read-only byte. -/
public theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧
      after.world = state.world ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr with
  | str w src base off =>
    cases hval : state.regs src with
    | none => simp [execBasic, hval] at h
    | some val =>
      cases haddr : state.addr base off with
      | none => simp [execBasic, hval, haddr, MachState.store] at h
      | some addr =>
        cases hmem : storeWord state.mem w.bytes addr val with
        | none => simp [execBasic, hval, haddr, hmem, MachState.store] at h
        | some
          mem =>
          simp only [execBasic, hval, haddr, hmem, MachState.store, bind, Option.bind_some, pure,
            Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl, .of_storeWord hmem⟩
  | strIdx w src base idx sc =>
    cases hval : state.regs src with
    | none => simp [execBasic, hval] at h
    | some val =>
      cases hoff : state.idxOffset w idx sc with
      | none => simp [execBasic, hval, hoff] at h
      | some off =>
        cases haddr : state.addr base off with
        | none => simp [execBasic, hval, hoff, haddr, MachState.store] at h
        | some addr =>
          cases hmem : storeWord state.mem w.bytes addr val with
          | none => simp [execBasic, hval, hoff, haddr, hmem, MachState.store] at h
          | some
            mem =>
            simp only [execBasic, hval, hoff, haddr, hmem, MachState.store, bind, Option.bind_some,
              pure, Option.some.injEq] at h
            subst h
            exact ⟨rfl, rfl, .of_storeWord hmem⟩
  | _ =>
    obtain ⟨hexit, hworld, hmem⟩ :=
      execBasic_pure_kept (fun w s b o heq => by cases heq) (fun w s b i sc heq => by cases heq) h
    refine ⟨hexit, hworld, ?_⟩
    rw [hmem]
    exact .refl _

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
public theorem callC_outcome {env : MachEnv} {state final : MachState} {entry : CEntry}
    {next : BitVec 64} (h : callC env state entry next = some final) :
    ∃ args outcome,
      cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
        final =
          state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
            next := by
  unfold callC at h
  cases hsp : state.regs .sp with
  | none => simp [hsp] at h
  | some sp =>
    simp only [hsp, bind, Option.bind_some] at h
    split at h
    · simp at h
    cases hregs :
      ((if entry.hiddenResult then cHiddenArgRegs else cArgRegs).take entry.arity).mapM
        state.regs with
    | none => simp [hregs] at h
    | some regArgs =>
      cases hstack :
        (List.range
              (entry.arity - (if entry.hiddenResult then cHiddenArgRegs else cArgRegs).length)).mapM
          (fun j => state.load .w8 .sp (8 * j)) with
      | none => simp [hregs, hstack] at h
      | some stackArgs =>
        cases hcall :
          cCallMeaning env.oracle entry state.world (regArgs ++ stackArgs) state.mem with
        | none => simp [hregs, hstack, hcall] at h
        | some
          outcome =>
          simp only [hregs, hstack, hcall, Option.bind_some, pure, Option.some.injEq] at h
          subst h
          exact ⟨regArgs ++ stackArgs, outcome, hcall, rfl⟩

/-- A step of the machine keeps the regions and every byte that may not be written. -/
public theorem step_kept {env : MachEnv} {state next : MachState} (h : step env state = some next) :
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
      exact
        SelTarget.MemKept.of_perform (call :=
          ⟨syscallAbi, env.syscalls, env.oracle,
            { regs := state.regs, mem := state.mem, world := state.world }⟩)
          hperform
    all_goals exact (execBasic_kept hexec).2.2
  | bcondRel =>
    obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec
    exact ⟨rfl, fun _ _ => rfl⟩
  | blRel =>
    simp only [exec] at hexec
    split at hexec
    · obtain ⟨_, outcome, callPair⟩ := callC_outcome hexec
      obtain ⟨hcall, rfl⟩ := callPair
      split <;>
        exact
          SelTarget.MemKept.of_cCallMeaning (c := ⟨env.oracle, _, state.world, _, state.mem⟩) hcall
    · cases hexec
      exact ⟨rfl, fun _ _ => rfl⟩
  | _ =>
    cases hexec
    exact ⟨rfl, fun _ _ => rfl⟩

/-- The register numbers of liveness name the registers. -/
private theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

/-- A decidable boolean property that holds for all 32 register indices holds for every register. -/
private theorem reg_all {p : Reg → Bool} (h : (List.range 32).all (fun i => p (Reg.ofNum i)) = true)
    (r : Reg) : p r = true := by
  rw [← Reg.ofNum_num r]
  exact List.all_eq_true.mp h r.num (List.mem_range.mpr (by cases r <;> decide))

/-- AArch64's machine and registers obey the laws selection needs. -/
public theorem laws : target.Laws := by
  constructor
  case exec_withPc =>
    intro state addr instr hctl
    exact
      execBasic_withPc state addr addr _ instr
        (by
          rintro rfl
          simp [target] at hctl)
  case branch_withPc =>
    intro instr holds label state addr h
    cases instr <;> cases h
    rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2.2
  case step_kept => exact fun _ _ _ => step_kept
  case assembledRuns =>
    intro env placement instrs asm state pc next placed hrun hpc hstep
    exact
      (codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩ hstep).runsTo (by omega)
  case offset_zero => exact fun _ _ h => FixedAsm.offset_zero h
  case call_symbol =>
    intro placement instrs asm bytes i sym h hpatch hget
    exact
      FixedAsm.reloc_symbol fixedAsm_sound ⟨instrs, asm, h⟩ ⟨placement, bytes, hpatch⟩
        ⟨i, _, ⟨asm.offsets.getD i 0, sym, .call26, 0⟩, hget, rfl⟩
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
    | ( intros
        rfl)
    | decide

/-- Preconditions for stepping a `ret` instruction at `pc` in `code`. This is proof-only
evidence. -/
public structure RetReady (code : PlacedCode) (state : MachState) (pc : Nat)
    (retAddr sp : BitVec 64) : Prop where
  /-- `code.instrs` holds `ret` at `pc` -/
  atPc : code.instrs[pc]? = some target.kit.ret
  /-- the return address sits in `x30` -/
  retAt : target.retAt state retAddr
  /-- the stack pointer holds `sp` -/
  spAt : target.regs state target.sp = some sp

/-- Outcome of stepping a `ret` instruction. This is proof-only evidence. -/
public structure RetOut (env : MachEnv) (state : MachState) (retAddr sp : BitVec 64)
    (next : MachState) : Prop where
  /-- the machine takes one step to `next` -/
  stepped : target.step env state = some next
  /-- the program counter moves to `retAddr` -/
  pc : target.pc next = retAddr
  /-- the stack pointer stays at `sp + retBytes` -/
  sp : target.regs next target.sp = some (sp + BitVec.ofNat 64 target.retBytes)
  /-- every register other than `sp` is unchanged -/
  regs : ∀ r, r ≠ target.sp → target.regs next r = target.regs state r
  /-- memory is unchanged -/
  mem : target.mem next = target.mem state
  /-- undefined byte marks are unchanged -/
  undef : target.undef next = target.undef state
  /-- the event log is unchanged -/
  world : target.world next = target.world state
  /-- the process remains running -/
  running : target.exitStatus next = none

/-- At `ret`, the machine jumps to the address in `x30` and changes nothing else. -/
public theorem ret_step {code : PlacedCode} {state : MachState} {pc : Nat} {retAddr sp : BitVec 64}
    (at_ : At code state pc) (req : RetReady code state pc retAddr sp) :
    ∃ next, RetOut code.env state retAddr sp next := by
  have hret : state.regs .x30 = some retAddr := req.retAt
  have hstep : target.step code.env state = some { state with pc := retAddr } :=
    (at_.step ⟨.ret, req.atPc, rfl, rfl⟩).trans (by simp [exec, execPlain, execBasic, hret])
  exact
    ⟨{ state with pc := retAddr },
      { stepped := hstep
        pc := rfl
        sp := by simpa [target] using req.spAt
        regs := fun _ _ => rfl
        mem := rfl
        undef := rfl
        world := rfl
        running := at_.running }⟩

/-- A `bl` call site inside `code` resolving `sym` to `callee`. This is a mix: `pc`, `sym`, and
`callee` are data, and `atPc` and `symAddr` are proofs. -/
public structure CallSite (code : PlacedCode) where
  /-- the instruction index of the call -/
  pc : Nat
  /-- the called symbol name -/
  sym : String
  /-- the resolved address of `sym` -/
  callee : Nat
  /-- `code.instrs` holds `bl sym` at `pc` -/
  atPc : code.instrs[pc]? = some (target.kit.call sym)
  /-- `code.placement` maps `sym` to `callee` -/
  symAddr : code.placement.symbolAddr sym = some callee

/-- Proof-only witness that the patched `bl` instruction bytes at `site` encode the jump to
`site.callee` and fetch from `mem`. -/
private structure Call26Fetched (code : PlacedCode) (site : CallSite code) (mem : Memory)
    (word : List UInt8) : Prop where
  /-- the patched relocation field encodes the displacement to `site.callee` -/
  fieldOk :
    Linker.relocField
        { kind := .call26, target := site.callee,
          place := code.placement.codeBase + code.asm.offsets.getD site.pc 0, addend := 0 }
        true =
      .ok word
  /-- fetching four bytes at `site.pc` in `mem` yields `word` -/
  fetched : code.env.fetchBytes mem (SelTarget.codeAddr code.placement code.asm site.pc) = some word

/-- Fetching the patched `bl` instruction at `site` recovers its `Call26Fetched` bytes. -/
private theorem fetch_call26 {code : PlacedCode} {mem : Memory} (site : CallSite code)
    (placed : target.Placed code.env code.placement code.instrs code.asm mem) :
    ∃ word, Call26Fetched code site mem word := by
  have relocFetched :=
    (placedFixed placed).fetch_reloc (ctx := ⟨code.env, mem, code.placement, code.instrs, code.asm⟩)
      fixedAsm_sound
      ⟨site.pc, _, ⟨code.asm.offsets.getD site.pc 0, site.sym, .call26, 0⟩, site.atPc, rfl⟩
  obtain ⟨word, relocOut⟩ := relocFetched
  obtain ⟨address, haddress, hok⟩ := relocOut.patched
  cases site.symAddr.symm.trans haddress
  exact ⟨word, hok, relocOut.fetched⟩

/-- At `bl sym`, the machine jumps to the symbol's address through the field the linker patched.
A call to a C function entry executes `callC` in one step; otherwise `x30` receives the next
instruction's address. -/
private theorem bl_step {code : PlacedCode} {state : MachState} (site : CallSite code)
    (at_ : At code state site.pc) :
    step code.env state =
      match code.env.cEntryAt site.callee with
      | some entry =>
        callC code.env state entry (SelTarget.codeAddr code.placement code.asm (site.pc + 1))
      | none =>
        some
          { state.setReg .x30 (SelTarget.codeAddr code.placement code.asm (site.pc + 1)) with
            pc := BitVec.ofNat 64 site.callee } := by
  obtain ⟨word, cf⟩ := fetch_call26 site at_.placed
  have fetched : code.env.fetchBytes state.mem state.pc = some word := by
    rw [at_.pcAt]
    exact cf.fetched
  rw [step_fetched at_.running ⟨word, fetched, call26_field cf.fieldOk⟩]
  have targetPc :
    state.pc +
        BitVec.ofInt 64
          ((site.callee : Int) - ↑(code.placement.codeBase + code.asm.offsets.getD site.pc 0)) =
      BitVec.ofNat 64 site.callee := by
    simpa [at_.pcAt, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub 0 (code.placement.codeBase + code.asm.offsets.getD site.pc 0) site.callee
  have nextPc :
    state.pc + BitVec.ofNat 64 instrLength =
      SelTarget.codeAddr code.placement code.asm (site.pc + 1) := by
    simp [FixedAsm.codeAddr_succ ⟨_, _, (placedFixed at_.placed).assembled⟩ ⟨site.pc, _, site.atPc⟩,
      ← at_.pcAt, fixedAsm, kit, instrLength]
  simp only [exec, targetPc, nextPc, MachEnv.cEntryAt_ofNat]
  cases code.env.cEntryAt site.callee <;> rfl

/-- Preconditions for stepping a non-C `bl` call at `site`. This is proof-only evidence. -/
public structure CallReady (code : PlacedCode) (state : MachState) (site : CallSite code)
    (sp : BitVec 64) : Prop where
  /-- the callee address is not a C function entry -/
  notC : target.cCall code.env site.callee = none
  /-- the stack pointer holds `sp` -/
  spAt : target.regs state target.sp = some sp

/-- Outcome of stepping a non-C `bl` call at `site`. This is proof-only evidence. -/
public structure CallOut (code : PlacedCode) (state : MachState) (site : CallSite code)
    (spVal : BitVec 64) (next : MachState) : Prop where
  /-- the machine takes one step to `next` -/
  stepped : target.step code.env state = some next
  /-- the program counter moves to `site.callee` -/
  pc : target.pc next = BitVec.ofNat 64 site.callee
  /-- the stack pointer stays at `spVal - retBytes` -/
  sp : target.regs next target.sp = some (spVal - BitVec.ofNat 64 target.retBytes)
  /-- `x30` holds the return address after the call -/
  retAt : target.retAt next (SelTarget.codeAddr code.placement code.asm (site.pc + 1))
  /-- every argument and kept register is unchanged -/
  regs :
    ∀ hiddenResult r,
      r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
        target.regs next r = target.regs state r
  /-- every byte outside the return-address bytes is unchanged -/
  bytes :
    ∀ a,
      inRange (spVal.toNat - target.retBytes) target.retBytes a = false →
        (target.mem next).bytes a = (target.mem state).bytes a
  /-- memory regions are unchanged -/
  regions : (target.mem next).regions = (target.mem state).regions
  /-- no byte is undefined -/
  defined : ∀ a, target.undef next a = false
  /-- the event log is unchanged -/
  world : target.world next = target.world state
  /-- the process remains running -/
  running : target.exitStatus next = none

/-- At `bl sym` to an address that is not a C function entry, the machine jumps to the symbol's
address and stores the next instruction's address in `x30`. -/
public theorem call_step {code : PlacedCode} {state : MachState} {site : CallSite code}
    {sp : BitVec 64} (at_ : At code state site.pc) (req : CallReady code state site sp) :
    ∃ next, CallOut code state site sp next := by
  have hstep := bl_step site at_
  have noC : code.env.cEntryAt site.callee = none := by simpa [target] using req.notC
  rw [noC] at hstep
  refine
    ⟨_, {
        stepped := hstep
        pc := rfl
        sp := by simpa [target, MachState.setReg] using req.spAt
        retAt := by simp [MachState.setReg]
        regs := fun b r hr =>
          ite_eq_right
            (by
              rintro rfl
              revert hr
              cases b <;> decide)
        bytes := fun _ _ => rfl
        regions := rfl
        defined := fun _ => rfl
        world := rfl
        running := at_.running }⟩

/-- The registers a call of C does not clobber keep their values. -/
private theorem returned_regs (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64)
    {r : Reg} (kept : r ∉ callerSavedRegs) :
    (state.returned outcome next).regs r = state.regs r := by
  have x0 : r ≠ .x0 := by
    rintro rfl
    exact kept (by decide)
  have x1 : r ≠ .x1 := by
    rintro rfl
    exact kept (by decide)
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs, kept, x0, x1]

/-- A call of C leaves the exit status as it was. -/
public theorem returned_exitStatus (state : MachState) (outcome : CallOutcome 64)
    (next : BitVec 64) : (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned
  split <;> rfl

/-- A call of C leaves its result words in `x0` and `x1`. -/
private theorem returned_results {state : MachState} {outcome : CallOutcome 64} {next : BitVec 64}
    (i : Nat) (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).regs [Reg.x0, .x1][i] = some outcome.results[i] := by
  unfold MachState.returned
  split
  · rename_i heq
    simp [heq] at h
  · rename_i _ heq
    have hi : i = 0 := by
      simp [heq] at h
      omega
    subst hi
    simp [heq, MachState.setReg]
  · cases i with
    | zero => simp_all [MachState.setReg]
    | succ j =>
      cases j with
      | zero => simp_all [MachState.setReg]
      | succ k => omega

/-- Preconditions for reading C-call argument words from registers `regs` and the stack above `sp`.
This is proof-only evidence. -/
private structure CallCArgsReady (state : MachState) (sp : BitVec 64) (args : List (BitVec 64))
    (regs : List Reg) : Prop where
  /-- `sp` holds `sp` -/
  spAt : state.regs .sp = some sp
  /-- `sp` is 16-byte aligned -/
  aligned : sp.toNat % 16 = 0
  /-- leading arguments live in `regs` -/
  regArgs : ∀ i (h : i < regs.length) (h' : i < args.length), state.regs regs[i] = some args[i]
  /-- remaining arguments live on the stack from `sp` upward -/
  stackArgs :
    ∀ i (h : i < args.length),
      regs.length ≤ i → target.wordAt state sp (8 * (i - regs.length)) = some args[i]

/-- The argument words that `ArgsAt` places in registers `regs` and on the stack from `sp` up are
those `callC` reads. -/
private theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)}
    {regs : List Reg} (ready : CallCArgsReady state sp args regs) :
    (regs.take args.length).mapM state.regs = some (args.take regs.length) ∧
      (List.range (args.length - regs.length)).mapM (fun j => state.load .w8 .sp (8 * j)) =
        some (args.drop regs.length) := by
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simp only [List.getElem_take]
          exact
            ready.regArgs j
              (by
                simp at h
                omega)
              (by
                simp at h'
                omega)⟩,
      mapM_some_iff.mpr ⟨by simp, fun j _ h' => ?_⟩⟩
  have hstack :=
    ready.stackArgs (regs.length + j)
      (by
        simp at h'
        omega)
      (by omega)
  rw [Nat.add_sub_cancel_left] at hstack
  simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr,
    ready.spAt, ready.aligned, Flat.Width.bytes, target] using hstack

/-- Inputs for stepping a call to a C function entry. This is data. -/
public structure CCallCtx where
  /-- the placed code containing the call -/
  code : PlacedCode
  /-- the machine state at the call -/
  state : MachState
  /-- the stack pointer at the call -/
  sp : BitVec 64
  /-- the C entry meaning invoked at the callee address -/
  meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64)
  /-- the call's argument words -/
  args : List (BitVec 64)
  /-- Lin's view of memory at the call -/
  linMem : Memory
  /-- bytes hidden from Lin's memory view -/
  hidden : Nat → Bool
  /-- the outcome returned by `meaning` -/
  outcome : CallOutcome 64

/-- Preconditions for stepping a C call at `site` under calling convention `isHidden`. This is
proof-only evidence. -/
public structure CCallReady (isHidden : Bool) (c : CCallCtx) (site : CallSite c.code) : Prop where
  /-- the machine is running at `site.pc` in placed code -/
  atSite : At c.code c.state site.pc
  /-- `site.callee` is a C entry with meaning `c.meaning` -/
  isC : target.cCall c.code.env site.callee = some c.meaning
  /-- whether `site.callee` returns through a hidden pointer matches `isHidden` -/
  hiddenEq : target.cHiddenAt c.code.env site.callee = isHidden
  /-- the stack pointer holds `c.sp` -/
  spAt : target.regs c.state target.sp = some c.sp
  /-- the stack pointer is 16-byte aligned -/
  aligned : c.sp.toNat % 16 = 0
  /-- arguments are placed according to `isHidden` -/
  argsAt : target.ArgsAt isHidden c.state c.sp c.args
  /-- Lin's memory view matches the machine's outside hidden and return bytes -/
  view :
    MemView c.linMem (target.mem c.state)
      (fun a => c.hidden a || inRange (c.sp.toNat - target.retBytes) target.retBytes a)
  /-- `c.meaning` produces `c.outcome` on `c.linMem` -/
  meaningOk : c.meaning (target.world c.state) c.args c.linMem = some c.outcome

/-- Evidence tying a C entry and machine C-call outcome to a `CCallReady` site. This is a mix:
`entry` and `machOut` are data, and the remaining fields are proof-only evidence. -/
private structure CCallReturnedIn (isHidden : Bool) (c : CCallCtx) (site : CallSite c.code) where
  /-- resolved C function entry -/
  entry : CEntry
  /-- outcome of evaluating the C call on machine memory -/
  machOut : CallOutcome 64
  /-- preconditions of the C call site -/
  ready : CCallReady isHidden c site
  /-- C call evaluates to `c.outcome` on Lin's memory view -/
  hmeaning :
    cCallMeaning c.code.env.oracle entry (target.world c.state) c.args c.linMem = some c.outcome
  /-- C call evaluates to `machOut` on machine memory -/
  machine :
    cCallMeaning c.code.env.oracle entry (target.world c.state) c.args (target.mem c.state) =
      some machOut

/-- Builds `ExitOk` from the returned state of an AArch64 C call for both direct and hidden
results. -/
private theorem ccall_returned_exitOk (isHidden : Bool) {c : CCallCtx} {site : CallSite c.code}
    (r : CCallReturnedIn isHidden c site) :
    let resMach := if isHidden then { r.machOut with results := [] } else r.machOut
    let pcNext := SelTarget.codeAddr c.code.placement c.code.asm (site.pc + 1)
    target.ExitOk c.state (c.sp - BitVec.ofNat 64 target.retBytes) pcNext target.retBytes c.hidden
      (if isHidden then { c.outcome with results := [] } else c.outcome)
      (c.state.returned resMach pcNext) := by
  intro resMach pcNext
  have ok := fun {reg} (hr : reg ∉ callerSavedRegs) => returned_regs c.state resMach pcNext hr
  let exitCtx : SelTarget.CCallExitCtx target :=
    { oracle := c.code.env.oracle, entry := r.entry, state := c.state,
      final := c.state.returned resMach pcNext, sp := c.sp, retAddr := pcNext, args := c.args,
      linMem := c.linMem, hidden := c.hidden, outcome := c.outcome, machOut := r.machOut }
  have exitBase : SelTarget.CCallExitBase target exitCtx :=
    { view := r.ready.view, called := r.hmeaning, machine := r.machine, pc := rfl,
      running := (returned_exitStatus c.state resMach pcNext).trans r.ready.atSite.running,
      spKept := (ok (by decide)).trans r.ready.spAt,
      kept := fun reg hr =>
        ok ((by decide : ∀ reg ∈ target.keptRegs, reg ∉ callerSavedRegs) reg hr),
      world := by
        dsimp only [exitCtx, resMach]
        cases isHidden <;> rfl
      mem := by
        dsimp only [exitCtx, resMach]
        cases isHidden <;> rfl
      defined := fun _ => rfl }
  cases isHidden
  · refine
      SelTarget.ExitOk.of_cCall target rfl exitBase fun j h _ =>
        returned_results (next := pcNext) j h
          (by
            have e : target.kit.conv.results.length = 2 := rfl
            omega)
  · exact SelTarget.ExitOk.of_cCallHidden target rfl exitBase

/-- A call to a C entry executes `callC` in one step and exits with `ExitOk` matching the entry's
meaning, clearing register results when `isHidden` is `true`. -/
public theorem ccall_step_for (isHidden : Bool) {c : CCallCtx} {site : CallSite c.code}
    (ready : CCallReady isHidden c site) :
    ∃ next,
      target.step c.code.env c.state = some next ∧
        target.ExitOk c.state (c.sp - BitVec.ofNat 64 target.retBytes)
          (SelTarget.codeAddr c.code.placement c.code.asm (site.pc + 1)) target.retBytes c.hidden
          (if isHidden then { c.outcome with results := [] } else c.outcome) next := by
  obtain ⟨entry, hentry, hmeaningEq⟩ :
    ∃ entry,
      c.code.env.cEntryAt site.callee = some entry ∧
        cCallMeaning c.code.env.oracle entry = c.meaning :=
    by simpa [target] using ready.isC
  have hmeaning :
    cCallMeaning c.code.env.oracle entry (target.world c.state) c.args c.linMem =
      some c.outcome := by
    rw [hmeaningEq]
    exact ready.meaningOk
  obtain ⟨count, -⟩ :=
    cCallMeaning_arity ⟨c.code.env.oracle, entry, target.world c.state, c.args, c.linMem⟩ hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (c :=
      ⟨c.code.env.oracle, entry, target.world c.state, c.args, c.linMem⟩) (target :=
      ⟨target.mem c.state, fun a =>
        c.hidden a || inRange (c.sp.toNat - target.retBytes) target.retBytes a⟩)
      ready.view hmeaning
  have regArgs := ready.argsAt.regArgs
  have stackArgs := ready.argsAt.stackArgs
  rw [show target.kit.conv.argRegs isHidden = if isHidden then cHiddenArgRegs else cArgRegs by
      cases isHidden <;> rfl] at regArgs stackArgs
  obtain ⟨regs, stack⟩ := callC_args ⟨ready.spAt, ready.aligned, regArgs, stackArgs⟩
  let resMach := if isHidden then { machOut with results := [] } else machOut
  let pcNext := SelTarget.codeAddr c.code.placement c.code.asm (site.pc + 1)
  have hiddenEq : entry.hiddenResult = isHidden := by simpa [target, hentry] using ready.hiddenEq
  have called : callC c.code.env c.state entry pcNext = some (c.state.returned resMach pcNext) := by
    rw [count] at regs stack
    cases isHidden <;> simp at regs stack <;>
      simp [callC, show c.state.regs .sp = some c.sp from ready.spAt, ready.aligned, hiddenEq,
        resMach, regs, stack, List.take_append_drop,
        show cCallMeaning c.code.env.oracle entry c.state.world c.args c.state.mem = some machOut
            from machine]
  have stepped : target.step c.code.env c.state = some (c.state.returned resMach pcNext) := by
    change step c.code.env c.state = some (c.state.returned resMach pcNext)
    rw [bl_step site ready.atSite, hentry]
    exact called
  exact ⟨_, stepped, ccall_returned_exitOk isHidden ⟨entry, machOut, ready, hmeaning, machine⟩⟩

/-- Preconditions for stepping a system call `svc` at `pc` in `code`. This is proof-only
evidence. -/
public structure TrapReady (code : PlacedCode) (state : MachState) (pc : Nat)
    (vals : List (BitVec 64)) (outcome : CallOutcome 64) : Prop where
  /-- the machine is running at `pc` in placed code -/
  atPc : At code state pc
  /-- `code.instrs` holds `svc` at `pc` -/
  isTrap : code.instrs[pc]? = some target.kit.trap
  /-- syscall registers hold `vals` -/
  ready : target.trapReady state vals
  /-- the syscall specification produces `outcome` -/
  performed :
    (target.syscalls code.env).perform (target.oracle code.env) (target.world state)
        (target.mem state) vals =
      some outcome

/-- Post-trap straight-line run copying the syscall result to `resultScratch`. This is proof-only
evidence. -/
public structure TrapPostOut (state : MachState) (outcome : CallOutcome 64)
    (afterTrap final : MachState) : Prop where
  /-- `trapPost` runs straight from `afterTrap` to `final` -/
  ran : target.Straight target.kit.trapPost afterTrap final
  /-- `resultScratch` holds the first result word -/
  result : target.regs final target.kit.resultScratch = outcome.results.head?
  /-- every non-saved, non-scratch register is unchanged -/
  regsKept :
    ∀ r,
      r ∉ target.kit.saveOrder →
        r ∉ target.kit.conv.scratch → target.regs final r = target.regs state r
  /-- every defined register stays defined -/
  defRegs : ∀ r, (target.regs state r).isSome → (target.regs final r).isSome
  /-- memory is the syscall outcome's memory -/
  mem : target.mem final = outcome.mem
  /-- no byte is undefined -/
  defined : ∀ a, target.undef final a = false
  /-- the event log is the syscall outcome's world -/
  world : target.world final = outcome.world
  /-- the process remains running -/
  running : target.exitStatus final = none

/-- Outcome of stepping a system call `svc` at `pc`. This is proof-only evidence. -/
public structure TrapOut (code : PlacedCode) (state : MachState) (pc : Nat)
    (vals : List (BitVec 64)) (outcome : CallOutcome 64) (next : MachState) : Prop where
  /-- the machine takes one step to `next` -/
  stepped : target.step code.env state = some next
  /-- the stack pointer is unchanged -/
  spKept : target.regs next target.sp = target.regs state target.sp
  /-- the event log is updated to `outcome.world` -/
  world : target.world next = outcome.world
  /-- an exiting syscall sets the exit status -/
  exits : linuxSyscallExits (vals.headD 0).toNat = true → (target.exitStatus next).isSome
  /-- a non-exiting syscall keeps running, advances `pc`, and completes `trapPost` -/
  continues :
    linuxSyscallExits (vals.headD 0).toNat = false →
      target.exitStatus next = none ∧
        target.pc next = SelTarget.codeAddr code.placement code.asm (pc + 1) ∧
        ∃ final, TrapPostOut state outcome next final

/-- When a system call does not exit, the post-trap `addImm` instruction copies `x0` into `x16`
while preserving all remaining state. -/
private theorem trapPost_of {code : PlacedCode} {state : MachState} {pc : Nat}
    {vals : List (BitVec 64)} {outcome : CallOutcome 64}
    (req : TrapReady code state pc vals outcome) :
    ∃ final,
      TrapPostOut state outcome
        { state.setReg .x0 (outcome.results.headD 0) with
          pc := SelTarget.codeAddr code.placement code.asm (pc + 1), mem := outcome.mem,
          world := outcome.world, exitStatus := none }
        final := by
  let afterTrap : MachState :=
    { state.setReg .x0 (outcome.results.headD 0) with
      pc := SelTarget.codeAddr code.placement code.asm (pc + 1), mem := outcome.mem,
      world := outcome.world, exitStatus := none }
  have postSp :
    target.regs (afterTrap.setReg scratch0 (outcome.results.headD 0)) target.sp =
      target.regs afterTrap target.sp := by
    simp [target, afterTrap, MachState.setReg, scratch0]
  have postExec :
    target.exec afterTrap (Instr.addImm scratch0 .x0 0) =
      some (afterTrap.setReg scratch0 (outcome.results.headD 0)) := by
    simp [target, execBasic, afterTrap, MachState.setReg]
  have postStep :
    target.Straight target.kit.trapPost afterTrap
      (afterTrap.setReg scratch0 (outcome.results.headD 0)) :=
    SelTarget.Straight.cons (t := target) (Instr.addImm scratch0 .x0 0) [] afterTrap _ _ rfl
      postExec postSp (.nil _)
  refine ⟨afterTrap.setReg scratch0 (outcome.results.headD 0), ?_⟩
  exact
    { ran := postStep
      result := by
        rw [perform_results (c :=
            ⟨target.syscalls code.env, target.oracle code.env, target.world state, target.mem state,
              vals⟩)
            req.performed]
        simp [kit, scratch0, afterTrap, MachState.setReg]
      regsKept := fun r h1 h2 => by
        have notX0 : r ≠ .x0 := by
          rintro rfl
          exact h1 (by decide)
        have notX16 : r ≠ .x16 := by
          rintro rfl
          exact h2 (by decide)
        simp [afterTrap, MachState.setReg, scratch0, notX0, notX16]
      defRegs := fun r hr => by
        by_cases h16 : r = .x16 <;> by_cases h0 : r = .x0 <;>
          simp [afterTrap, MachState.setReg, scratch0, h16, h0]
        exact hr
      mem := rfl
      defined := fun _ => rfl
      world := rfl
      running := by simp [afterTrap, MachState.setReg] }

/-- At `svc` with registers ready, the machine performs the modelled system call, ending the
process on an exit and otherwise moving the result from `x0` into `x16`. -/
public theorem trap_step {code : PlacedCode} {state : MachState} {pc : Nat}
    {vals : List (BitVec 64)} {outcome : CallOutcome 64}
    (req : TrapReady code state pc vals outcome) :
    ∃ next, TrapOut code state pc vals outcome next := by
  have readyOf := SyscallAbi.ready_of ⟨syscallAbi, state.regs, vals⟩ ⟨rfl, rfl, by decide⟩ req.ready
  obtain ⟨number, rest, hHead⟩ := readyOf
  have hVals : vals = number :: rest := hHead.1
  have ready : syscallAbi.Ready state.regs number rest := hHead.2
  subst hVals
  have hsys :
    syscallAbi.perform code.env.syscalls code.env.oracle
        { regs := state.regs, mem := state.mem, world := state.world } =
      _ :=
    SyscallAbi.perform_ready (call :=
      ⟨syscallAbi, code.env.syscalls, code.env.oracle,
        { regs := state.regs, mem := state.mem, world := state.world }⟩)
      (inv := ⟨number, rest, outcome⟩) ready req.performed
  have hstep := req.atPc.step ⟨.svc, req.isTrap, rfl, rfl⟩
  simp only [exec, execPlain, hsys, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hstep
  refine
    ⟨_, {
        stepped := hstep
        spKept := by simp [MachState.setReg]
        world := rfl
        exits := fun he => by
          simp at he
          simp [he]
        continues := fun he => ?_ }⟩
  simp only [List.headD_cons] at he
  refine ⟨by simp [he], rfl, ?_⟩
  simpa [he] using trapPost_of req

end Millipede.A64

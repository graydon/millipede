module

public import Millipede.Target.A64.SelectCorrect
import Millipede.Target.A64.RoundTripReloc
public import Millipede.Backend.SelCount
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of AArch64 selection

`laws` proves `Backend.SelTarget.Laws` for `target`: the model's laws, the register facts checked
by `decide`, and `assembledRuns`, which shows that placed bytes of an assembled function step as
its instructions do. `fixedIsa` instantiates `Backend.FixedIsa` with `fixedAsm_sound` and
`decode_encodeBytes` so fetching, single-instruction stepping, and relocation stepping come from
`FixedAsmRuns`.

`ret_step`, `call_step`, `ccall_step_for`, and `trap_step` supply the machine-step fields of
`Backend.SelTarget.Patterns` for `target`. A call fetches the field the linker patched via
`FixedIsa.step_reloc` and `call26_field`, a C call delegates to `FixedCCall.step_of`, and `svc`
makes the system call that `Backend.SyscallAbi.perform_ready` describes.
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

/-- The shared fixed-width ISA view of AArch64. -/
private abbrev fixedIsa : FixedIsa target MachInstr where
  asmOf _ := fixedAsm
  machEnv := id
  exec := exec
  encode := encodeBytes
  asm_encode _ := rfl
  asm_sound _ := fixedAsm_sound
  asm_eq _ := rfl
  wordBits_eq := .inr rfl
  placed_bytes placed :=
    let ⟨bytes, hpatch, hpiece⟩ := placed.placed
    let hcode := placed.codeIn _ hpiece
    ⟨bytes, hpatch, { hcode with aligned := placed.aligned }, hcode.noWrap⟩
  step_of_fetch env state word machInstr hrun hfetch henc := by
    have hrun' : state.exitStatus = none := hrun
    have hfetch' : env.fetchBytes state.mem state.pc = some word := hfetch
    have decoded : decode word = some machInstr := by
      simpa only [List.append_nil] using decode_encodeBytes henc []
    simp only [target, step, hrun', fetch, hfetch', Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, decoded, instrLength]
  label_of_ctl _ instr label hctl := by
    cases instr <;> cases hctl
    rfl

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
public theorem placedFixed {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    fixedAsm.Placed env mem placement instrs asm :=
  fixedIsa.placedFixed (code := ⟨env, placement, instrs, asm⟩) placed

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

/-- AArch64's `PlacedCode` viewed as a `FixedIsa.Code`. -/
private abbrev PlacedCode.toIsa (code : PlacedCode) : FixedIsa.Code target :=
  ⟨code.env, code.placement, code.instrs, code.asm⟩

/-- AArch64's `At` converted to `FixedIsa.At` at `sub = 0`. -/
private theorem At.toIsa {code : PlacedCode} {state : MachState} {pc : Nat} {instr : Instr}
    (at_ : At code state pc) (hget : code.instrs[pc]? = some instr) :
    FixedIsa.At (site := ⟨code.toIsa, state, pc, 0, instr⟩) :=
  ⟨at_.placed, at_.running, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using at_.pcAt,
    hget⟩

/-- A conditional branch instruction located at index `pc` of `code`. This is a mix: `pc`,
`cond`, and `label` are data, and `atPc` is a proof. -/
private structure BcondAt (code : PlacedCode) where
  /-- instruction index of the conditional branch -/
  pc : Nat
  /-- branch comparison condition -/
  cond : Cond
  /-- target label number -/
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
    have hstepM := fixedIsa.step_single (at_.toIsa bcond.atPc) rfl asMach rfl
    refine SelTarget.runs_one_le (hstepM.trans ?_)
    simp only [SelTarget.stepCode, bcond.atPc, target] at hstep
    obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    cases taken
    · cases hstep
      simp [exec, hholds, FixedIsa.Code.addr]
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
      cases (fixedIsa.label_offset at_.placed.assembled hk).symm.trans hfound
      simp [exec, hholds, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub]

/-- AArch64's assembled bytes run as its instructions, taking at most one machine step for each
instruction step. Labels advance in zero machine steps, branches and plain instructions in one. -/
public theorem codeStep {code : PlacedCode} {state : MachState} {pc : Nat} {next : target.CodeStep}
    (at_ : At code state pc) (hstep : target.stepCode code.instrs pc state = some next) :
    target.RunsToIn code.env state
      (target.withPc next.state (SelTarget.codeAddr code.placement code.asm next.pc)) 1 := by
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
        simp [fixedAsm, machInstrAt, fixedIsa.label_offset at_.placed.assembled hk]
        rfl
      have hstepM := fixedIsa.step_single (at_.toIsa hget) rfl asMach rfl
      exact
        SelTarget.runs_one_le
          (hstepM.trans (by simp [exec, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub]))
    | bcond cond l =>
      exact codeStep_bcond ⟨pc, cond, l, hget⟩ at_ (by simpa [SelTarget.stepCode, hget] using hstep)
    | bl _
    | ret
    | svc => cases hstep
    | _ =>
      obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
      have hstepM := fixedIsa.step_single (at_.toIsa hget) rfl rfl rfl
      refine SelTarget.runs_one_le (hstepM.trans ?_)
      simp only [exec, execPlain, FixedIsa.Code.addr]
      exact
        (execBasic_withPc state state.pc _ _ _ (by nofun)).trans (congrArg (Option.map _) hafter)

/-- Each plain instruction of AArch64 runs in at most one machine step. -/
public theorem oneStep : target.OneStep :=
  fun env placement instrs asm _state _pc _next _instr placed hrun hpc hget plain ran =>
  codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩
    (SelTarget.stepCode_plain ⟨_, hget, plain, ran⟩)

/-- Unwraps one `Option.bind` layer when proving a property from `opt.bind f = some out`. -/
private theorem bind_elim {α : Type} {opt : Option α} {f : α → Option MachState} {out : MachState}
    (h : opt.bind f = some out) : ∀ {P : Prop}, (∀ val, f val = some out → P) → P := by
  intro _ k
  cases opt with
  | none => cases h
  | some val => exact k val h

/-- A plain instruction keeps the exit status, the events, the regions, and every read-only byte. -/
public theorem execBasic_kept {state after : MachState} {next : BitVec 64} {instr : Instr}
    (h : execBasic state next instr = some after) :
    after.exitStatus = state.exitStatus ∧
      after.world = state.world ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr with
  | b _
  | bcond _ _
  | bl _
  | label _
  | svc => cases h
  | str width src base
    offset =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    refine bind_elim h fun val h => bind_elim h fun addr h => ?_
    cases hm : storeWord state.mem width.bytes addr val with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, .of_storeWord hm⟩
  | strIdx width src base idx
    scaled =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    refine bind_elim h fun _ h => bind_elim h fun val h => bind_elim h fun addr h => ?_
    cases hm : storeWord state.mem width.bytes addr val with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, .of_storeWord hm⟩
  | movz _ _ _ =>
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | reg op dst lhs rhs
  | cmp lhs rhs
  | ldrIdx width dst base idx
    scaled =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    refine bind_elim h fun _ h => bind_elim h fun _ h => ?_
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | msub dst lhs rhs
    acc =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    refine bind_elim h fun _ h => bind_elim h fun _ h => bind_elim h fun _ h => ?_
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | cset _ _
  | mvn _ _
  | addImm _ _ _
  | subImm _ _ _
  | cmpImm _ _
  | movk _ _ _
  | ldr width dst base offset
  | ret =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    refine bind_elim h fun _ h => ?_
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
public theorem callC_outcome {env : MachEnv} {state final : MachState} {entry : CEntry}
    {next : BitVec 64} (h : callC env state entry next = some final) :
    ∃ args outcome,
      cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
        final =
          state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
            next := by
  simp only [callC, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  obtain ⟨regArgs, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨stackArgs, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨outcome, hcall, hfin⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨regArgs ++ stackArgs, outcome, hcall, (Option.some.inj hfin).symm⟩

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
    · obtain ⟨_, outcome, hPair⟩ := callC_outcome hexec
      have hcall := hPair.1
      rw [hPair.2]
      split <;>
        exact
          SelTarget.MemKept.of_cCallMeaning (c := ⟨env.oracle, _, state.world, _, state.mem⟩) hcall
    · cases hexec
      exact ⟨rfl, fun _ _ => rfl⟩
  | _ =>
    cases hexec
    exact ⟨rfl, fun _ _ => rfl⟩

/-- Enumeration of AArch64's 32 architectural registers. -/
private def regEnum : RegEnum Reg where
  count := 32
  num := Reg.num
  ofNum := Reg.ofNum
  ofNum_num r := by cases r <;> rfl
  num_lt r := by cases r <;> decide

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
  case offset_zero => exact fun _ _ h => fixedIsa.offset_zero h
  case call_symbol =>
    exact fixedIsa.call_symbol fun _ sym offset => ⟨⟨offset, sym, .call26, 0⟩, rfl, rfl⟩
  case regNum_inj => exact fun _ _ h => regEnum.inj h
  case regNum_lt => exact regEnum.num_lt
  case saved_ok =>
    exact fun r =>
      of_decide_eq_true
        (regEnum.all (pred := fun r =>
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
    (fixedIsa.step_single (at_.toIsa (instr := .ret) req.atPc) rfl rfl rfl).trans
      (by simp [exec, execPlain, execBasic, hret])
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
  have hstep :=
    fixedIsa.step_reloc (reloc := ⟨code.asm.offsets.getD site.pc 0, site.sym, .call26, 0⟩)
      (callee := site.callee) (machInstr :=
      .blRel
        ((site.callee : Int) -
          ((code.placement.codeBase + code.asm.offsets.getD site.pc 0 : Nat) : Int)))
      (at_.toIsa site.atPc) rfl rfl site.symAddr fun _ hok => call26_field hok
  have targetPc :
    state.pc +
        BitVec.ofInt 64
          ((site.callee : Int) - ↑(code.placement.codeBase + code.asm.offsets.getD site.pc 0)) =
      BitVec.ofNat 64 site.callee := by
    simpa [at_.pcAt, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub 0 (code.placement.codeBase + code.asm.offsets.getD site.pc 0) site.callee
  change step code.env state = _ at hstep
  rw [hstep]
  simp only [FixedIsa.Code.addr, exec, targetPc, MachEnv.cEntryAt_ofNat]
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

/-- Shared C-call model for AArch64. -/
private abbrev fixedCCall : FixedCCall target where
  noRet := rfl
  cEntryAt env addr := env.cEntryAt addr
  cCall_eq _ _ := rfl
  cHiddenAt_eq env addr := by
    dsimp only [target]
    cases env.cEntryAt addr <;> rfl
  returned := MachState.returned
  returned_pc _ _ _ := rfl
  returned_exitStatus := returned_exitStatus
  returned_sp state outcome nextPc := returned_regs state outcome nextPc (by decide)
  returned_kept state outcome nextPc reg hr :=
    returned_regs state outcome nextPc
      ((by decide : ∀ reg ∈ target.keptRegs, reg ∉ callerSavedRegs) reg hr)
  returned_world _ _ _ := rfl
  returned_mem _ _ _ := rfl
  returned_undef _ _ _ _ := rfl
  returned_results _ _ nextPc i h h' :=
    returned_results (next := nextPc) i h
      (by
        have e : target.kit.conv.results.length = 2 := rfl
        omega)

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

/-- A call to a C entry executes `callC` in one step and exits with `ExitOk` matching the entry's
meaning, clearing register results when `isHidden` is `true`. -/
public theorem ccall_step_for (isHidden : Bool) {c : CCallCtx} {site : CallSite c.code}
    (ready : CCallReady isHidden c site) :
    ∃ next,
      target.step c.code.env c.state = some next ∧
        target.ExitOk c.state (c.sp - BitVec.ofNat 64 target.retBytes)
          (SelTarget.codeAddr c.code.placement c.code.asm (site.pc + 1)) target.retBytes c.hidden
          (if isHidden then { c.outcome with results := [] } else c.outcome) next := by
  let argRegs := if isHidden then cHiddenArgRegs else cArgRegs
  have argRegsEq : target.kit.conv.argRegs isHidden = argRegs := by cases isHidden <;> rfl
  obtain ⟨regs, stack⟩ :=
    callC_args_of (reader := ⟨argRegs, c.state.regs, fun j => c.state.load .w8 .sp (8 * j)⟩)
      (args := c.args)
      (fun i hi h' => by
        have hreg := ready.argsAt.regArgs i (by rwa [argRegsEq]) h'
        simpa [argRegsEq] using hreg)
      (fun j hj => by
        have hstk :=
          ready.argsAt.stackArgs (argRegs.length + j) hj
            (by
              rw [argRegsEq]
              omega)
        rw [argRegsEq, Nat.add_sub_cancel_left] at hstk
        have hsp : c.state.regs .sp = some c.sp := ready.spAt
        simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load,
          MachState.addr, hsp, ready.aligned, Flat.Width.bytes, target] using hstk)
  refine
    fixedCCall.step_of
      ⟨c.code.env, c.state, site.callee, c.sp,
        SelTarget.codeAddr c.code.placement c.code.asm (site.pc + 1), isHidden, c.meaning, c.args,
        c.linMem, c.hidden, c.outcome, ready.atSite.running, ready.isC, ready.hiddenEq, ready.spAt,
        ready.aligned, ready.argsAt, ready.view, ready.meaningOk,
        fun entry machOut hentry hiddenEq count machine => ?_⟩
  change step c.code.env c.state = _
  rw [bl_step site ready.atSite]
  have hentry' : c.code.env.cEntryAt site.callee = some entry := hentry
  rw [hentry']
  rw [count] at regs stack
  simp [callC, show c.state.regs .sp = some c.sp from ready.spAt, ready.aligned, hiddenEq,
    show (if isHidden then cHiddenArgRegs else cArgRegs) = argRegs from rfl, regs, stack,
    List.take_append_drop,
    show cCallMeaning c.code.env.oracle entry c.state.world c.args c.state.mem = some machOut from
        machine]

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
  refine ⟨afterTrap.setReg scratch0 (outcome.results.headD 0), ?_⟩
  exact
    { ran :=
        SelTarget.Straight.cons (t := target) (Instr.addImm scratch0 .x0 0) [] afterTrap _ _ rfl
          (by simp [target, execBasic, afterTrap, MachState.setReg])
          (by simp [target, afterTrap, MachState.setReg, scratch0]) (.nil _)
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
  obtain ⟨number, rest, hTail⟩ :=
    SyscallAbi.ready_of ⟨syscallAbi, state.regs, vals⟩ ⟨rfl, rfl, by decide⟩ req.ready
  cases hTail.1
  have hsys :=
    SyscallAbi.perform_ready (call :=
      ⟨syscallAbi, code.env.syscalls, code.env.oracle,
        { regs := state.regs, mem := state.mem, world := state.world }⟩)
      (inv := ⟨number, rest, outcome⟩) hTail.2 req.performed
  have hstep := fixedIsa.step_single (req.atPc.toIsa req.isTrap) rfl rfl rfl
  simp only [exec, execPlain, hsys, FixedIsa.Code.addr, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at hstep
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

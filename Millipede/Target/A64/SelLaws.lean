module

public import Millipede.Target.A64.SelectCorrect
import Millipede.Target.A64.RoundTripReloc
public import Millipede.Backend.SelCount
public import Millipede.Backend.FixedCCall

/-!
# The laws and machine steps of AArch64 selection

`laws` proves `Backend.SelTarget.Laws` for `target`, and `fixedIsa` instantiates `Backend.FixedIsa`
with `fixedAsm_sound` and `decode_encodeBytes`. `codeStep` and `oneStep` show placed AArch64 code
steps identically to `stepCode`. `fixedSteps` instantiates `Backend.FixedSteps` from `FixedAsmRuns`
to supply the return, direct-call, C-ABI call, and Linux syscall fields of
`Backend.SelTarget.Patterns`.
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
public abbrev fixedIsa : FixedIsa target MachInstr where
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

/-- An assembled AArch64 function together with its execution environment and placement. -/
public abbrev PlacedCode :=
  FixedIsa.Code target

/-- The machine running at instruction `pc` of a placed function. This is proof-only evidence. -/
public structure At (code : PlacedCode) (state : MachState) (pc : Nat) : Prop where
  /-- the function is placed in the state's memory -/
  placed : target.Placed code.env code.placement code.instrs code.asm state.mem
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the next address is the instruction's -/
  pcAt : state.pc = SelTarget.codeAddr code.placement code.asm pc

/-- AArch64's `At` converted to `FixedIsa.At` at `sub = 0`. -/
private theorem At.toIsa {code : PlacedCode} {state : MachState} {pc : Nat} {instr : Instr}
    (at_ : At code state pc) (hget : code.instrs[pc]? = some instr) :
    FixedIsa.At (t := target) (site := ⟨code, state, pc, 0, instr⟩) :=
  ⟨at_.placed, at_.running, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using at_.pcAt,
    hget⟩

/-- Executing a conditional branch instruction at `pc` takes one machine step matching
`stepCode`. -/
private theorem codeStep_bcond {code : PlacedCode} {state : MachState} {next : target.CodeStep}
    {pc : Nat} (at_ : At code state pc) :
    ∀ {cond : Cond} {label : Nat},
      code.instrs[pc]? = some (.bcond cond label) →
        target.stepCode code.instrs pc state = some next →
        target.RunsToIn code.env state
          (target.withPc next.state (SelTarget.codeAddr code.placement code.asm next.pc)) 1 := by
  intro cond label atPc hstep
  cases hfound : findLabelOffset code.asm.labels label with
  | error =>
    obtain ⟨_, hmach, -⟩ :=
      (placedFixed at_.placed).fetch_plain (ctx :=
        ⟨code.env, state.mem, code.placement, code.instrs, code.asm⟩) fixedAsm_sound
        ⟨pc, _, atPc, rfl⟩
    simp [fixedAsm, machInstrAt, hfound, Functor.map, Except.map] at hmach
  | ok
    found =>
    have asMach :
      fixedAsm.machInstrsAt code.asm.labels (.bcond cond label) (code.asm.offsets.getD pc 0) =
        .ok [.bcondRel cond (found - code.asm.offsets.getD pc 0)] := by
      simp [fixedAsm, machInstrAt, hfound]
      rfl
    have hstepM := fixedIsa.step_single (at_.toIsa atPc) rfl asMach rfl
    refine SelTarget.runs_one_le (hstepM.trans ?_)
    simp only [SelTarget.stepCode, atPc, target] at hstep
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
      have hpc := fixedIsa.step_label_addr ⟨at_.placed, at_.pcAt, hget, rfl⟩
      exact
        ⟨0, by omega, by
          change some state = some { state with pc := code.addr (pc + 1) }
          rw [hpc], fun _ _ h => by omega⟩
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
      exact codeStep_bcond at_ hget (by simpa [SelTarget.stepCode, hget] using hstep)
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
  | str =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, rfl, .of_storeWord hm⟩
  | strIdx =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, rfl, .of_storeWord hm⟩
  | movz =>
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | reg
  | cmp
  | ldrIdx =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | msub =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨rfl, rfl, .refl _⟩
  | cset
  | mvn
  | addImm
  | subImm
  | cmpImm
  | movk
  | ldr
  | ret =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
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
    obtain rfl : i = 0 := by
      simp [heq] at h
      omega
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

/-- Non-C relative branch-and-link execution helper for `fixedSteps`. -/
private theorem fixedSteps_exec_nonC (site : CallExecSite target)
    (ready : NonCExecReady fixedCCall site) :
    ∃ next,
      fixedIsa.exec site.env site.state site.nextPc (.blRel site.delta) = some next ∧
        CallStepOut target site.state site.callee site.sp site.nextPc next := by
  have hnoC' : site.env.cEntryAt site.callee = none := ready.noC
  have htarget' : site.state.pc + BitVec.ofInt 64 site.delta = BitVec.ofNat 64 site.callee :=
    ready.target
  refine
    ⟨{ site.state.setReg .x30 site.nextPc with pc := BitVec.ofNat 64 site.callee }, ?_,
      { pc := rfl
        spAt := by simpa [target, MachState.setReg] using ready.spAt
        retAt := by simp [MachState.setReg]
        keptRegs := fun b r hr =>
          ite_eq_right
            (by
              rintro rfl
              revert hr
              cases b <;> decide)
        memBytes := fun _ _ => rfl
        memRegions := rfl
        defined := fun _ => rfl
        world := rfl
        running := ready.running }⟩
  change exec site.env site.state site.nextPc (.blRel site.delta) = _
  simp only [exec, htarget', MachEnv.cEntryAt_ofNat, hnoC']
  rfl

/-- C-call relative branch-and-link execution helper for `fixedSteps`. -/
private theorem fixedSteps_exec_c (site : CallExecSite target) (c : CExecArgs target)
    (ready : CExecReady fixedCCall site c) :
    fixedIsa.exec site.env site.state site.nextPc (.blRel site.delta) =
      some
        (fixedCCall.returned site.state
          (if c.isHidden then { c.machOut with results := [] } else c.machOut) site.nextPc) := by
  let argRegs := if c.isHidden then cHiddenArgRegs else cArgRegs
  obtain ⟨regs, stack⟩ :=
    callC_args_at ready.argsAt (argRegs := argRegs) (readStack := fun j =>
      site.state.load .w8 .sp (8 * j)) (by cases h : c.isHidden <;> simp [argRegs, h] <;> rfl)
      (fun j => by
        simp [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr,
          show site.state.regs .sp = some site.sp from ready.spAt, ready.aligned, Flat.Width.bytes,
          target])
  rw [ready.arity] at regs stack
  change exec site.env site.state site.nextPc (.blRel site.delta) = _
  simp only [exec,
    show site.state.pc + BitVec.ofInt 64 site.delta = BitVec.ofNat 64 site.callee from ready.target,
    MachEnv.cEntryAt_ofNat, show site.env.cEntryAt site.callee = some c.entry from ready.entryAt]
  simp [callC, show site.state.regs .sp = some site.sp from ready.spAt, ready.aligned,
    ready.hiddenEq, show (if c.isHidden then cHiddenArgRegs else cArgRegs) = argRegs from rfl, regs,
    stack, List.take_append_drop,
    show
        cCallMeaning site.env.oracle c.entry site.state.world c.args site.state.mem = some c.machOut
        from ready.meaning]

/-- Post-`svc` result-move execution helper for `fixedSteps`. -/
private theorem fixedSteps_trapPost_exec (state : MachState) (outcome : CallOutcome 64)
    (nextPc : BitVec 64) (hres : outcome.results = [outcome.results.headD 0]) :
    let after : MachState :=
      { state.setReg .x0 (outcome.results.headD 0) with
        pc := nextPc, mem := outcome.mem, world := outcome.world, exitStatus := none }
    ∃ final,
      target.exec after (.addImm scratch0 .x0 0) = some final ∧
        target.regs final target.sp = target.regs after target.sp ∧
        TrapContOut target state outcome final := by
  let after : MachState :=
    { state.setReg .x0 (outcome.results.headD 0) with
      pc := nextPc, mem := outcome.mem, world := outcome.world, exitStatus := none }
  refine
    ⟨after.setReg scratch0 (outcome.results.headD 0), by
      simp [target, execBasic, after, MachState.setReg], by
      simp [target, after, MachState.setReg, scratch0],
      { result := by
          rw [hres]
          simp [target, kit, scratch0, after, MachState.setReg]
        keptRegs := fun r h1 h2 => by
          have hne0 : r ≠ .x0 := by
            rintro rfl
            exact h1 (by decide)
          have hne16 : r ≠ scratch0 := by
            rintro rfl
            exact h2 (by decide)
          simp [after, MachState.setReg, hne16, hne0]
        definedRegs := fun r hr => by
          by_cases h16 : r = .x16 <;> by_cases h0 : r = .x0 <;>
            simp [after, MachState.setReg, scratch0, h16, h0]
          exact hr
        mem := rfl
        defined := fun _ => rfl
        world := rfl
        running := rfl }⟩

/-- Unified return, call, C-call, and Linux syscall stepping instance for AArch64. -/
public def fixedSteps : FixedSteps fixedIsa where
  laws := laws
  cc := fixedCCall
  hasHiddenArgs := rfl
  retMach := .plain .ret
  ret_asm _ _ _ := ⟨rfl, rfl⟩
  exec_ret _ state _ retAddr hret := by
    have h : state.regs .x30 = some retAddr := hret
    simp [exec, execPlain, execBasic, h, target]
  relocKind := .call26
  callMach := .blRel
  call_reloc _ _ _ := rfl
  reloc_field _ _ _ hok := call26_field hok
  exec_nonC := fixedSteps_exec_nonC
  exec_c := fixedSteps_exec_c
  abi := syscallAbi
  isGeneric := ⟨rfl, rfl, by decide⟩
  trapMach := .plain .svc
  afterTrap state effect nextPc :=
    { state.setReg .x0 effect.result with
      pc := nextPc, mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus }
  trap_asm _ _ _ := ⟨rfl, rfl⟩
  trapReady_eq _ _ h := h
  exec_trap env state nextPc effect hsys := by simp [exec, execPlain, hsys]
  afterTrap_fields _ _ _ := ⟨by simp [target, MachState.setReg], rfl, rfl, rfl⟩
  trapPostInstr := .addImm scratch0 .x0 0
  trapPost_ok := ⟨rfl, rfl⟩
  trapPost_exec := fixedSteps_trapPost_exec

end Millipede.A64

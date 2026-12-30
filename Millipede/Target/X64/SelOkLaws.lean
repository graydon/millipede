module

public import Millipede.Target.X64.Target
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Backend.SelCount

/-!
# The laws of the x86-64 machine for selection

`laws : target.Laws` gives what generic selection asks of the x86-64 model: facts about `withPc`,
which only sets `rip`, register facts that `decide` checks, `X64.MemKept`'s memory laws, and
`assembledRuns`, which follows from `codeStep`. `codeStep` reads `X64.assembledRuns` through
`stepCode_eq` and also gives `oneStep`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (MemKept codeAddr)

/-- How the target runs a plain instruction. -/
@[simp]
public theorem exec_eq (state : target.State) (instr : target.Instr) :
    target.exec state instr = execPlain state state.rip instr :=
  rfl

/-! ## The next address -/

/-- A plain instruction runs alike from any next address and keeps it. -/
public theorem exec_withPc (state : MachState) (addr : BitVec 64) (instr : Instr)
    (plain : ctlOf instr = .plain) :
    target.exec { state with rip := addr } instr =
      (target.exec state instr).map ({ · with rip := addr }) := by
  show execPlain _ addr instr = (execPlain state state.rip instr).map _
  have hnotRet : instr ≠ .ret := by
    rintro rfl
    cases plain
  rw [execPlain_withRip, execPlain_rip state state.rip addr instr hnotRet]
  rfl

/-! ## Assembled bytes run as their instructions -/

/-- x86-64's machine runs are the target's. -/
public theorem stepN_eq (env : MachEnv) :
    ∀ steps state, stepN env steps state = target.stepN env steps state
  | 0, _ => rfl
  | steps + 1, state => congrArg (step env state).bind (funext (stepN_eq env steps))

/-- A placed function in the sense of `SelTarget.Placed` is assembled at its address. -/
public theorem assembledAt {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    ∃ bytes, AssembledAt env placement instrs asm bytes mem := by
  obtain ⟨bytes, hpatch, hmem⟩ := placed.placed
  have piece := placed.codeIn _ hmem
  exact
    ⟨bytes, placed.assembled, hpatch,
      ⟨piece.bytesAt, piece.fetchable, piece.readOnly, piece.noWrap⟩, piece.noWrap⟩

/-- Inputs describing a non-relocated instruction step at `pc` inside a placed function. This is
data. -/
public structure PlacedStepSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- instruction index in `instrs` -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr
  /-- expected decoded machine instruction -/
  expected : MachInstr

/-- Preconditions ensuring that `site` executes `site.expected` at `site.pc` in placed code.
This is proof-only evidence. -/
public structure PlacedStepReady (site : PlacedStepSite) : Prop where
  /-- the assembled function is placed in `site.state.mem` -/
  placed : target.Placed site.env site.placement site.instrs site.asm site.state.mem
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `rip` points to `codeAddr site.placement site.asm site.pc` -/
  rip : site.state.rip = codeAddr site.placement site.asm site.pc
  /-- `site.instr` sits at `site.pc` -/
  instrAt : site.instrs[site.pc]? = some site.instr
  /-- `site.instr` is not a label pseudo-instruction -/
  notLabel : ∀ label, site.instr ≠ .label label
  /-- `site.instr` requires no relocation -/
  noReloc : relocAt site.instr (site.asm.offsets.getD site.pc 0) = none
  /-- the expected machine instruction at `site.pc` is `site.expected` -/
  expectedAt :
    expectedAt site.asm.labels site.instr (site.asm.offsets.getD site.pc 0) = some site.expected

/-- At an instruction with no relocation and no label, the machine runs what it stands for. -/
public theorem step_at (site : PlacedStepSite) (ready : PlacedStepReady site) :
    step site.env site.state =
      exec site.env site.state (codeAddr site.placement site.asm (site.pc + 1)) site.expected := by
  obtain ⟨bytes, code⟩ := assembledAt ready.placed
  have layout :=
    site.asm.layout_of_holds site.instrs (assemble_holds site.instrs site.asm code.assembled)
  exact
    X64.step_at
      { env := site.env
        state := site.state
        code := ⟨site.placement, site.instrs, site.asm, bytes⟩
        pc := site.pc
        instr := site.instr
        expected := site.expected }
      { valid := ⟨layout, code.patched⟩
        placed := code.placed
        running := ready.running
        rip := ready.rip
        instrAt := ready.instrAt
        notLabel := ready.notLabel
        noReloc := ready.noReloc
        expectedAt := ready.expectedAt }

/-- The index of a label in a list of instructions is where it first is. -/
public theorem labelIndex_eq (code : List Instr) (l : Nat) :
    target.labelIndex code l =
      code.findIdx? fun i =>
        match ctlOf i with
        | .label l' => l' == l
        | _ => false := by
  unfold SelTarget.labelIndex
  congr 1
  funext i
  cases i <;> rfl

/-- The target's `stepCode` steps as x86-64's own. -/
private theorem stepCode_eq (code : List Instr) (pc : Nat) (state : MachState) :
    target.stepCode code pc state =
      (stepCode code pc state).map fun next => ⟨next.pc, next.state⟩ := by
  have hlabel : ∀ l, target.labelIndex code l = labelIndex code l := fun l => by
    rw [labelIndex_eq]
    unfold labelIndex
    congr 1
    funext i
    cases i <;> simp [ctlOf] <;> exact Bool.eq_iff_iff.mpr (by simp)
  unfold SelTarget.stepCode stepCode
  cases hget : code[pc]? with
  | none =>
    erw [hget]
    rfl
  | some instr =>
    erw [hget]
    cases instr <;> simp only [Option.map_map, Function.comp_def, hlabel] <;> try rfl
    rename_i c l
    change (c.eval state.flags).bind _ = _
    cases c.eval state.flags with
    | none => rfl
    | some taken => cases taken <;> simp [Option.map_map, Function.comp_def]

/-- Inputs for stepping an assembled function under target `t`, holding the placed function,
machine state, instruction index, and target `CodeStep`. This is data. -/
public structure CodeStepSite (t : SelTarget) where
  /-- machine execution environment -/
  env : t.Env
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List t.Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : t.State
  /-- current instruction index -/
  pc : Nat
  /-- next instruction index and state produced by `t.stepCode` -/
  next : t.CodeStep

/-- Preconditions for stepping an assembled function under target `t`, ensuring that the function is
placed in memory, the machine is running at `site.pc`, and `t.stepCode` advances to `site.next`.
This is proof-only evidence. -/
public structure CodeStepReady {t : SelTarget} (site : CodeStepSite t) : Prop where
  /-- the assembled function is placed in `site.state`'s memory -/
  placed : t.Placed site.env site.placement site.instrs site.asm (t.mem site.state)
  /-- the machine is still running -/
  running : t.exitStatus site.state = none
  /-- `rip` points to `codeAddr site.placement site.asm site.pc t.wordBits` -/
  rip : t.pc site.state = codeAddr site.placement site.asm site.pc t.wordBits
  /-- `t.stepCode` steps `site.pc` and `site.state` to `site.next` -/
  stepped : t.stepCode site.instrs site.pc site.state = some site.next

/-- The assembler's bytes run as its instructions do, in at most one machine step each, by
`X64.assembledRuns`. -/
public theorem codeStep (site : CodeStepSite target) (ready : CodeStepReady site) :
    target.RunsToIn site.env site.state
      { site.next.state with rip := codeAddr site.placement site.asm site.next.pc } 1 := by
  obtain ⟨step, hstep', hnextEq⟩ :=
    Option.map_eq_some_iff.mp ((stepCode_eq ..).symm.trans ready.stepped)
  obtain ⟨bytes, code⟩ := assembledAt ready.placed
  obtain ⟨steps, hle, hsteps⟩ :=
    X64.assembledRuns
      { env := site.env
        code := ⟨site.placement, site.instrs, site.asm, bytes⟩
        state := site.state
        pc := site.pc
        next := step }
      { atMem := code
        running := ready.running
        rip := ready.rip
        stepped := hstep' }
  rw [← hnextEq]
  refine ⟨steps, hle, (stepN_eq ..).symm.trans hsteps, fun k inner hk h => ?_⟩
  obtain rfl : k = 0 := by omega
  cases h
  rfl

/-- Each plain instruction of x86-64 is at most one machine step. -/
public theorem oneStep : target.OneStep :=
  fun env placement instrs asm state pc _ next placed hrun hpc hget plain ran =>
  codeStep ⟨env, placement, instrs, asm, state, pc, ⟨pc + 1, next⟩⟩
    ⟨placed, hrun, hpc, SelTarget.stepCode_plain ⟨_, hget, plain, ran⟩⟩

/-- An assembled function's first instruction is at offset zero. -/
public theorem offset_zero (instrs : List Instr) (asm : AsmOut) (h : assemble instrs = .ok asm) :
    asm.offsets.getD 0 0 = 0 := by
  unfold assemble at h
  split at h
  · cases h
  rename_i out hout
  split at h <;> cases h
  unfold assembleUnchecked at hout
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hout
  split at hout
  · cases hout
  rename_i items _
  generalize growJumps _ items = grown at hout
  split at hout
  · cases hout
  split at hout
  · cases hout
  rename_i _ hres
  cases hout
  cases grown with
  | nil =>
    simp only [itemOffsets, List.zip_nil_left, List.forIn_nil] at hres
    cases hres
    rfl
  | cons _ _ => simp [itemOffsets]

/-- A register that is neither reserved nor scratch is caller-saved or callee-saved, not both. -/
public theorem saved_ok (r : Reg) :
    r ∉ regConv.reserved →
      r ∉ regConv.scratch →
      (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
        ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

/-- Evidence that `code` was assembled by `assemble` and patched by `patchedBytes`. This is
proof-only evidence. -/
public structure AssembledPatch (code : PatchedCode) : Prop where
  /-- `assemble` produced `code.asm` from `code.instrs` -/
  assembled : assemble code.instrs = .ok code.asm
  /-- `patchedBytes` patched `code.asm` for `code.placement` to `code.bytes` -/
  patched : patchedBytes code.placement code.asm = some code.bytes

/-- A symbol a call names has an address in every placement whose patch succeeds. -/
public theorem call_symbol (code : PatchedCode) (ok : AssembledPatch code) {index : Nat}
    {sym : String} (hget : code.instrs[index]? = some (.call sym)) :
    ∃ addr, code.placement.symbolAddr sym = some addr := by
  obtain ⟨_, _, h⟩ :=
    foldlM_some_mem (patchStep code.placement) _ _ _ ok.patched _
      ((code.asm.layout_of_holds code.instrs
            (assemble_holds code.instrs code.asm ok.assembled)).call_reloc
        hget)
  simp only [patchStep] at h
  cases ha : code.placement.symbolAddr sym <;> simp_all

/-- The laws of x86-64 that the proof of selection uses. -/
public theorem laws : target.Laws where
  pc_withPc _ _ := rfl
  regs_withPc _ _ := rfl
  mem_withPc _ _ := rfl
  undef_withPc _ _ := rfl
  wordBits_kit := rfl
  wordBits_eq := Or.inr rfl
  frameConv_wordBytes := rfl
  world_withPc _ _ := rfl
  exitStatus_withPc _ _ := rfl
  withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl
  exec_withPc := exec_withPc
  retAt_withPc _ _ _ := Iff.rfl
  trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target, ctlOf] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  exec_exitStatus _ _ _ h := (MemKept.of_execPlain h).2.1
  exec_kept _ _ _ h := (X64.MemKept.of_execPlain h).1
  step_kept _ _ _ h := X64.MemKept.of_step h
  assembledRuns env placement instrs asm state pc next placed hrun hpc hstep :=
    (codeStep ⟨env, placement, instrs, asm, state, pc, next⟩ ⟨placed, hrun, hpc, hstep⟩).runsTo
      (by omega)
  offset_zero := offset_zero
  call_symbol placement instrs asm bytes index sym assembled patched hget :=
    call_symbol ⟨placement, instrs, asm, bytes⟩ ⟨assembled, patched⟩ hget
  resultScratch_kept := .inr rfl
  regNum_inj := fun (r r' : Reg) (h : r.num = r'.num) => by
    cases r <;> cases r' <;>
      first
      | rfl
      | simp [Reg.num] at h
  regNum_lt r := by cases r <;> decide
  saved_ok := saved_ok
  sp_reserved := by decide
  fp_reserved := by decide
  fp_ne_sp := by decide
  allocatable_ok := by decide
  argRegs_ok b := by cases b <;> decide
  results_ok := by decide
  saveOrder_ok := by decide
  saveOrder_nodup := by decide
  argRegs_nodup b := by cases b <;> decide
  argRegs_long b := by cases b <;> decide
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

end Sel

end Millipede.X64

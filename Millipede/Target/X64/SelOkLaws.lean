module

public import Millipede.Target.X64.Target
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Backend.SelRuns

/-!
# The laws of the x86-64 machine for selection

`laws : target.Laws` gives what the generic proof of selection asks of the x86-64 model. Most of
its fields are facts about `withPc`, which only sets `rip`, and register facts that `decide`
checks. A plain instruction and a step of the machine keep every byte that may not be written,
`MemKept.of_execPlain` and `MemKept.of_step`, because each write is checked to be writable.
`assembledRuns` says that placed assembled bytes step as `stepCode` steps: `step_at` fetches and
executes an instruction that asks for no relocation, and a jump reads its label's offset from the
layout the assembler checked.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (MemKept codeAddr)

/-- How the target runs a plain instruction. -/
@[simp] theorem exec_eq (state : target.State) (instr : target.Instr) :
    target.exec state instr = execPlain state state.rip instr := rfl

/-! ## The next address -/

/-- A plain instruction runs alike from any next address and keeps it. -/
theorem exec_withPc (state : MachState) (addr : BitVec 64) (instr : Instr)
    (plain : ctlOf instr = .plain) :
    target.exec { state with rip := addr } instr =
      (target.exec state instr).map ({ · with rip := addr }) := by
  show execPlain _ addr instr = (execPlain state state.rip instr).map _
  rw [execPlain_withRip, execPlain_rip state state.rip addr instr (by rintro rfl; cases plain)]
  rfl

/-! ## Assembled bytes run as their instructions -/

/-- x86-64's machine runs are the target's. -/
theorem stepN_eq (env : MachEnv) : ∀ steps state, stepN env steps state = target.stepN env steps state
  | 0, _ => rfl
  | steps + 1, state => by
    show (step env state).bind (stepN env steps) = (step env state).bind (target.stepN env steps)
    exact congrArg _ (funext (stepN_eq env steps))

/-- A placed function in the sense of `SelTarget.Placed` is assembled at its address. -/
theorem assembledAt {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    ∃ bytes, AssembledAt env placement instrs asm bytes mem := by
  obtain ⟨bytes, hpatch, hmem⟩ := placed.placed
  have piece := placed.codeIn _ hmem
  exact ⟨bytes, placed.assembled, hpatch,
    ⟨piece.bytesAt, piece.fetchable, piece.readOnly, piece.noWrap⟩, piece.noWrap⟩

/-- From the address of an instruction of a placed function that is not a label and asks for no
relocation, the machine fetches and executes what it stands for, falling through to the next. -/
theorem step_at {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {state : MachState} {pc : Nat} {instr : Instr} {expected : MachInstr}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc)
    (hget : instrs[pc]? = some instr) (hnotLabel : ∀ label, instr ≠ .label label)
    (hreloc : relocAt instr (asm.offsets.getD pc 0) = none)
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) :
    step env state = exec env state (codeAddr placement asm (pc + 1)) expected := by
  obtain ⟨bytes, code⟩ := assembledAt placed
  exact X64.step_at (asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled))
    code.patched code.placed code.noWrap hrun hrip hget hnotLabel hreloc hexp

/-- The index of a label in a list of instructions is where it first is. -/
theorem labelIndex_eq (code : List Instr) (l : Nat) :
    target.labelIndex code l =
      code.findIdx? fun i => match ctlOf i with | .label l' => l' == l | _ => false := by
  unfold SelTarget.labelIndex; congr 1; funext i; cases i <;> rfl

/-- The target's `stepCode` steps as x86-64's own. -/
theorem stepCode_eq (code : List Instr) (pc : Nat) (state : MachState) :
    target.stepCode code pc state = (stepCode code pc state).map fun next => ⟨next.pc, next.state⟩ := by
  have hlabel : ∀ l, target.labelIndex code l = labelIndex code l := fun l => by
    rw [labelIndex_eq]; unfold labelIndex; congr 1; funext i
    cases i <;> simp [ctlOf] <;> exact Bool.eq_iff_iff.mpr (by simp)
  unfold SelTarget.stepCode stepCode
  cases hget : code[pc]? with
  | none => erw [hget]; rfl
  | some instr =>
    erw [hget]
    cases instr <;> simp only [Option.map_map, Function.comp_def, hlabel] <;> try rfl
    rename_i c l
    change (c.eval state.flags).bind _ = _
    cases c.eval state.flags with
    | none => rfl
    | some taken => cases taken <;> simp [Option.map_map, Function.comp_def]

/-- **The assembler's bytes run as its instructions do**, as `X64.assembledRuns` says, in at most
one step, before which `rsp` is as at the start. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    ∃ steps, target.stepN env steps state =
        some { next.state with rip := codeAddr placement asm next.pc } ∧
      ∀ k inner, k < steps → target.stepN env k state = some inner →
        inner.regs .rsp = state.regs .rsp := by
  obtain ⟨step, hstep', rfl⟩ := Option.map_eq_some_iff.mp ((stepCode_eq ..).symm.trans hstep)
  obtain ⟨bytes, code⟩ := assembledAt placed
  obtain ⟨steps, hle, hsteps⟩ := X64.assembledRuns env placement instrs asm bytes state pc step code
    hrun hrip hstep'
  refine ⟨steps, (stepN_eq ..).symm.trans hsteps, fun k inner hk h => ?_⟩
  obtain rfl : k = 0 := by omega
  cases h; rfl

/-- An assembled function's first instruction is at offset zero. -/
theorem offset_zero (instrs : List Instr) (asm : AsmOut) (h : assemble instrs = .ok asm) :
    asm.offsets.getD 0 0 = 0 := by
  unfold assemble at h
  split at h
  · cases h
  rename_i out hout
  split at h <;> cases h
  unfold assembleUnchecked at hout
  simp only [bind, Except.bind, pure, Except.pure] at hout
  split at hout
  · cases hout
  rename_i items _
  generalize growJumps _ items = grown at hout
  split at hout
  · simp [throw, throwThe, MonadExceptOf.throw] at hout
  split at hout
  · cases hout
  rename_i result hresult
  cases hout
  -- with no items the loop emits no bytes, and otherwise the first item is at zero
  cases grown with
  | nil => simp only [itemOffsets, List.zip_nil_left, List.forIn_nil] at hresult; cases hresult; rfl
  | cons item rest => simp [itemOffsets]

/-- The register numbers are distinct. -/
theorem regNum_inj (r r' : Reg) (h : r.num = r'.num) : r = r' := by
  cases r <;> cases r' <;> first | rfl | (simp [Reg.num] at h)

/-- A register that is neither reserved nor scratch is caller-saved or callee-saved, not both. -/
theorem saved_ok (r : Reg) : r ∉ regConv.reserved → r ∉ regConv.scratch →
    (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
      ¬ (r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

/-- **A symbol a call names has an address** in every placement whose patch succeeds: the call
asks for a relocation against it, and the patch of that relocation looks the symbol up. -/
theorem call_symbol (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (i : Nat) (sym : String) (assembled : assemble instrs = .ok asm)
    (patched : patchedBytes placement asm = some bytes) (hget : instrs[i]? = some (.call sym)) :
    ∃ addr, placement.symbolAddr sym = some addr := by
  obtain ⟨_, _, h⟩ := foldlM_some_mem (patchStep placement) _ _ _ patched _
    ((asm.layout_of_holds instrs (assemble_holds instrs asm assembled)).call_reloc hget)
  simp only [patchStep] at h
  cases ha : placement.symbolAddr sym <;> simp_all

/-- The laws of x86-64 that the proof of selection uses. -/
theorem laws : target.Laws where
  -- `withPc` sets only `rip`
  pc_withPc _ _ := rfl; regs_withPc _ _ := rfl; mem_withPc _ _ := rfl; undef_withPc _ _ := rfl
  world_withPc _ _ := rfl; exitStatus_withPc _ _ := rfl; withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl; exec_withPc := exec_withPc
  retAt_withPc _ _ _ := Iff.rfl; trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target, ctlOf] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  -- the machine keeps the code
  exec_exitStatus _ _ _ h := (MemKept.of_execPlain h).2
  exec_kept _ _ _ h := (X64.MemKept.of_execPlain h).1
  step_kept _ _ _ h := X64.MemKept.of_step h
  assembledRuns := assembledRuns
  offset_zero := offset_zero
  call_symbol := call_symbol
  resultScratch_kept := .inr rfl
  -- the registers and the convention
  regNum_inj := regNum_inj; regNum_lt r := (by cases r <;> decide); saved_ok := saved_ok
  sp_reserved := (by decide); fp_reserved := (by decide); fp_ne_sp := (by decide)
  allocatable_ok := (by decide); args_ok := (by decide); results_ok := (by decide)
  saveOrder_ok := (by decide); saveOrder_nodup := (by decide); args_nodup := (by decide)
  results_nodup := (by decide); calleeSaved_ok := (by decide); temp_scratch := (by decide)
  resultScratch_scratch := (by decide); moveScratch_scratch := (by decide)
  temp_ne_moveScratch := (by decide)
  frameConv_calleeSaved := rfl; frameConv_argRegCount := rfl; frameConv_saves := rfl
  frameConv_syscall _ _ := rfl
  -- how the target sees control
  ctl_label _ := rfl; ctl_jmp _ := rfl; ctl_call _ := rfl; ctl_trap := rfl; ctl_ret := rfl

end Sel

/-! ## Runs of the machine and of `stepCode`, through the target's laws -/

/-- A run of the machine keeps the code. -/
theorem MemKept.of_stepN {env : MachEnv} (steps : Nat) {state next : MachState}
    (hrun : stepN env steps state = some next) : MemKept state.mem next.mem :=
  Backend.SelTarget.MemKept.of_stepN Sel.laws steps ((Sel.stepN_eq env steps state).symm.trans hrun)

/-- `stepCode` keeps the exit status. -/
theorem stepCode_exitStatus {code : List Instr} {pc : Nat} {state : MachState} {next : CodeStep}
    (hstep : stepCode code pc state = some next) : next.state.exitStatus = state.exitStatus :=
  Backend.SelTarget.stepCode_exitStatus Sel.laws (next := ⟨next.pc, next.state⟩)
    ((Sel.stepCode_eq code pc state).trans (by rw [hstep]; rfl))

/-- `stepCode` does not read `rip`, and leaves it as it was. -/
theorem stepCode_withRip (code : List Instr) (pc : Nat) (state : MachState) (rip : BitVec 64) :
    stepCode code pc { state with rip } =
      (stepCode code pc state).map fun next => { next with state := { next.state with rip } } := by
  have h := (Sel.stepCode_eq code pc { state with rip }).symm.trans
    ((Backend.SelTarget.stepCode_withPc Sel.laws code pc state rip).trans
      (congrArg _ (Sel.stepCode_eq code pc state)))
  revert h
  cases stepCode code pc { state with rip } <;> cases stepCode code pc state <;> simp
  rename_i a b; cases a; cases b; intro h; cases h; rfl

end Millipede.X64

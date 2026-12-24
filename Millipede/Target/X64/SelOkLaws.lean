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
  rw [execPlain_withRip,
    execPlain_rip state state.rip addr instr
      (by
        rintro rfl; cases plain)]
  rfl

/-! ## Assembled bytes run as their instructions -/

/-- x86-64's machine runs are the target's. -/
public theorem stepN_eq (env : MachEnv) :
    ∀ steps state, stepN env steps state = target.stepN env steps state
  | 0, _ => rfl
  | steps + 1, state => congrArg (step env state).bind (funext (stepN_eq env steps))

/-- A placed function in the sense of `SelTarget.Placed` is assembled at its address. -/
public theorem assembledAt {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    ∃ bytes, AssembledAt env placement instrs asm bytes mem := by
  obtain ⟨bytes, hpatch, hmem⟩ := placed.placed
  have piece := placed.codeIn _ hmem
  exact
    ⟨bytes, placed.assembled, hpatch,
      ⟨piece.bytesAt, piece.fetchable, piece.readOnly, piece.noWrap⟩, piece.noWrap⟩

/-- At an instruction with no relocation and no label, the machine runs what it stands for. -/
public theorem step_at {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {state : MachState} {pc : Nat} {instr : Instr} {expected : MachInstr}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc) (hget : instrs[pc]? = some instr)
    (hnotLabel : ∀ label, instr ≠ .label label)
    (hreloc : relocAt instr (asm.offsets.getD pc 0) = none)
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) :
    step env state = exec env state (codeAddr placement asm (pc + 1)) expected := by
  obtain ⟨bytes, code⟩ := assembledAt placed
  exact
    X64.step_at (asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)) code.patched
      code.placed hrun hrip hget hnotLabel hreloc hexp

/-- The index of a label in a list of instructions is where it first is. -/
public theorem labelIndex_eq (code : List Instr) (l : Nat) :
    target.labelIndex code l =
      code.findIdx? fun i =>
        match ctlOf i with
        | .label l' => l' == l
        | _ => false := by
  unfold SelTarget.labelIndex; congr 1; funext i; cases i <;> rfl

/-- The target's `stepCode` steps as x86-64's own. -/
private theorem stepCode_eq (code : List Instr) (pc : Nat) (state : MachState) :
    target.stepCode code pc state =
      (stepCode code pc state).map fun next => ⟨next.pc, next.state⟩ := by
  have hlabel : ∀ l, target.labelIndex code l = labelIndex code l := fun l => by
    rw [labelIndex_eq]; unfold labelIndex; congr 1; funext i
    cases i <;> simp [ctlOf] <;> exact Bool.eq_iff_iff.mpr (by simp)
  unfold SelTarget.stepCode stepCode
  cases hget : code[pc]? with
  | none =>
    erw [hget]; rfl
  | some instr =>
    erw [hget]; cases instr <;> simp only [Option.map_map, Function.comp_def, hlabel] <;> try rfl
    rename_i c l; change (c.eval state.flags).bind _ = _
    cases c.eval state.flags with
    | none => rfl
    | some taken => cases taken <;> simp [Option.map_map, Function.comp_def]

/-- **The assembler's bytes run as its instructions do**, in at most one machine step each, by
`X64.assembledRuns`. -/
public theorem codeStep {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {pc : Nat} {next : target.CodeStep}
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    target.RunsToIn env state { next.state with rip := codeAddr placement asm next.pc } 1 := by
  obtain ⟨step, hstep', rfl⟩ := Option.map_eq_some_iff.mp ((stepCode_eq ..).symm.trans hstep)
  obtain ⟨bytes, code⟩ := assembledAt placed
  obtain ⟨steps, hle, hsteps⟩ :=
    X64.assembledRuns env placement instrs asm bytes state pc step code hrun hrip hstep'
  refine ⟨steps, hle, (stepN_eq ..).symm.trans hsteps, fun k inner hk h => ?_⟩
  obtain rfl : k = 0 := by omega
  cases h; rfl

/-- Each plain instruction of x86-64 is at most one machine step. -/
public theorem oneStep : target.OneStep := fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
  codeStep placed hrun hpc (SelTarget.stepCode_plain hget plain ran)

/-- An assembled function's first instruction is at offset zero. -/
public theorem offset_zero (instrs : List Instr) (asm : AsmOut) (h : assemble instrs = .ok asm) :
    asm.offsets.getD 0 0 = 0 := by
  unfold assemble at h; split at h; · cases h
  rename_i out hout; split at h <;> cases h
  unfold assembleUnchecked at hout
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hout
  split at hout; · cases hout
  rename_i items _; generalize growJumps _ items = grown at hout
  split at hout; · cases hout
  split at hout; · cases hout
  rename_i _ hres; cases hout
  cases grown with
  | nil =>
    simp only [itemOffsets, List.zip_nil_left, List.forIn_nil] at hres; cases hres; rfl
  | cons _ _ => simp [itemOffsets]

/-- A register that is neither reserved nor scratch is caller-saved or callee-saved, not both. -/
public theorem saved_ok (r : Reg) :
    r ∉ regConv.reserved →
      r ∉ regConv.scratch →
      (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
        ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

/-- **A symbol a call names has an address** in every placement whose patch succeeds. -/
public theorem call_symbol (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (i : Nat) (sym : String) (assembled : assemble instrs = .ok asm)
    (patched : patchedBytes placement asm = some bytes) (hget : instrs[i]? = some (.call sym)) :
    ∃ addr, placement.symbolAddr sym = some addr := by
  obtain ⟨_, _, h⟩ :=
    foldlM_some_mem (patchStep placement) _ _ _ patched _
      ((asm.layout_of_holds instrs (assemble_holds instrs asm assembled)).call_reloc hget)
  simp only [patchStep] at h
  cases ha : placement.symbolAddr sym <;> simp_all

/-- The laws of x86-64 that the proof of selection uses. -/
public theorem laws : target.Laws where
  -- `withPc` sets only `rip`
  pc_withPc _ _ := rfl; regs_withPc _ _ := rfl; mem_withPc _ _ := rfl; undef_withPc _ _ := rfl
  wordBits_kit := rfl; wordBits_eq := Or.inr rfl; frameConv_wordBytes := rfl
  world_withPc _ _ := rfl; exitStatus_withPc _ _ := rfl; withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl; exec_withPc := exec_withPc
  retAt_withPc _ _ _ := Iff.rfl; trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target, ctlOf] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  -- the machine keeps the code
  exec_exitStatus _ _ _ h := (MemKept.of_execPlain h).2.1
  exec_kept _ _ _ h := (X64.MemKept.of_execPlain h).1
  step_kept _ _ _ h := X64.MemKept.of_step h
  assembledRuns _ _ _ _ _ _ _ placed hrun hpc hstep :=
    (codeStep placed hrun hpc hstep).runsTo (by omega)
  offset_zero := offset_zero
  call_symbol := call_symbol
  resultScratch_kept := .inr rfl
  -- the registers and the convention
  regNum_inj := fun (r r' : Reg) (h : r.num = r'.num) => by
    cases r <;> cases r' <;>
      first
      | rfl
      | (simp [Reg.num] at h)
  regNum_lt r := (by cases r <;> decide); saved_ok := saved_ok
  sp_reserved := (by decide); fp_reserved := (by decide); fp_ne_sp := (by decide)
  allocatable_ok := (by decide); argRegs_ok b := (by cases b <;> decide)
  results_ok := (by decide); saveOrder_ok := (by decide); saveOrder_nodup := (by decide)
  argRegs_nodup b := (by cases b <;> decide); argRegs_long b := (by cases b <;> decide)
  results_nodup := (by decide); calleeSaved_ok := (by decide); temp_scratch := (by decide)
  resultScratch_scratch := (by decide); moveScratch_scratch := (by decide)
  temp_ne_moveScratch := (by decide)
  frameConv_calleeSaved := rfl; frameConv_argRegCount := rfl; frameConv_saves := rfl
  frameConv_syscall _ _ := rfl
  ctl_label _ := rfl; ctl_jmp _ := rfl; ctl_call _ := rfl; ctl_trap := rfl; ctl_ret := rfl

end Sel

/-! ## Runs of the machine and of `stepCode`, through the target's laws -/

end Millipede.X64

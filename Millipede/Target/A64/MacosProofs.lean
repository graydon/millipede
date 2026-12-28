module

public import Millipede.Target.A64.Macos
public import Millipede.Target.A64.ReactorRun
public import Millipede.Target.A64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Backend.OsProofs
public import Millipede.Object.LinkProofs
public import Millipede.Object.MachOLoadProofs
import Millipede.Target.A64.SelPatterns
import Millipede.Link.CoreChain
import Millipede.Link.StepFacts
import Millipede.Link.CostSteps
import Millipede.Link.Realise
import Millipede.Link.UnitBuilt
import Millipede.Link.Placed
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Correctness proofs for `arm64-macos`

Lifts `A64.target` laws and instruction-selection patterns to `A64.macosTarget`, proves that the
four Mach-O libSystem stubs realise Linux syscalls `0`, `1`, `60`, and `231` in one step on
`A64.macosStep`, connects `ObjectFormat.macho.link` and `MachO.load` layout invariants to user code
and symbol addresses, establishes module realisation and `ReactorCode` construction on `macosLink`,
and proves `A64.macosReactorRun`, `a64_macos_headline`, and `a64_macos_cheadline`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and libSystem stubs -/

/-- No loaded Mach-O import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def macosImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- On any import-free code range `[addr, addr + count)`, `macosStep` equals `A64.step`. -/
private theorem macosStep_eq_step {env : MachEnv} {imports : List Loader.LoadedImport}
    {state : MachState} {addr count : Nat} (hfree : macosImportFree imports addr count = true)
    (hlo : addr ≤ state.pc.toNat) (hhi : state.pc.toNat < addr + count) :
    macosStep env imports state = step env state := by
  unfold macosStep step;
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp;
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]; simp [Backend.inRange, hlo, hhi]
        simp_all
    simp [hnone]

/-- Selection target for `arm64-macos` whose execution steps via `macosStep`. -/
@[expose]
public def macosTarget : Backend.SelTarget :=
  { A64.target with
    Env := MachEnv × List Loader.LoadedImport, oracle := fun env => env.1.oracle,
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      MachEnv.executable env.1 addr count && macosImportFree env.2 addr count
    cCall := fun env addr => A64.target.cCall env.1 addr,
    cHiddenAt := fun env addr => A64.target.cHiddenAt env.1 addr,
    step := fun env state => macosStep env.1 env.2 state }

/-- Any placed code under `macosTarget` is placed under `A64.target` on an import-free range. -/
private theorem placed_toA64 {env : macosTarget.Env} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : macosTarget.Placed env placement instrs asm mem) :
    A64.target.Placed env.1 placement instrs asm mem ∧
      ∃ bytes,
        A64.target.patch placement asm = some bytes ∧
          { base := placement.codeBase, bytes := bytes } ∈ placement.code ∧
          macosImportFree env.2 placement.codeBase bytes.length = true := by
  rcases placed.placed with ⟨bytes, hpatch, hmem⟩
  have hfetch := (placed.codeIn _ hmem).fetchable
  simp only [macosTarget, Bool.and_eq_true] at hfetch
  exact
    ⟨⟨placed.assembled, placed.aligned, ⟨bytes, hpatch, hmem⟩, fun piece hp =>
        have hcp := placed.codeIn piece hp
        ⟨hcp.bytesAt, (Bool.and_eq_true _ _ |>.mp hcp.fetchable).1, hcp.readOnly, hcp.noWrap⟩⟩,
      bytes, hpatch, hmem, hfetch.2⟩

private theorem list_sum_take_le : ∀ (l : List Nat) (n : Nat), (l.take n).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, n + 1 => by
    simp [List.take_succ_cons]; exact list_sum_take_le xs n

/-- At any non-label instruction in placed `macosTarget` code, `macosStep` equals `A64.step`. -/
private theorem placed_pc_eq_step {env : macosTarget.Env} {placement : Placement}
    {instrs : List Instr} {asm : AsmOut} {state : MachState} {i : Nat} {instr : Instr}
    (placed : macosTarget.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some instr) (hnonzero : A64.fixedAsm.size instr ≠ 0)
    (hpc : state.pc = SelTarget.codeAddr placement asm i) :
    macosStep env.1 env.2 state = step env.1 state := by
  rcases placed_toA64 placed with ⟨_, bytes, hpatch, hmem, hfree⟩
  have hnoWrap := (placed.codeIn _ hmem).noWrap; dsimp only at hnoWrap
  have hplen := (FixedAsm.patched_of_ok A64.fixedAsm_sound placed.assembled hpatch).1
  obtain ⟨hoff, _, _, hlaid⟩ := FixedAsm.assembled_of_ok placed.assembled
  have hlt : i < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsucc := FixedAsm.offset_succ placed.assembled hget
  have hoff_s := FixedAsm.offsets_getD A64.fixedAsm instrs 0 (i + 1) hlt
  have hle : asm.offsets.getD (i + 1) 0 ≤ asm.bytes.length := by
    rw [(hlaid A64.fixedAsm_sound).1, hoff, hoff_s, Nat.zero_add]
    simpa [List.map_take] using list_sum_take_le (instrs.map A64.fixedAsm.size) (i + 1)
  have hpos : 0 < A64.fixedAsm.size instr := Nat.pos_of_ne_zero hnonzero
  have hltBytes : asm.offsets.getD i 0 < bytes.length := by
    rw [hplen]; omega
  have hnoWrap' : placement.codeBase + bytes.length < 2 ^ 64 := hnoWrap
  have hpcNat : state.pc.toNat = placement.codeBase + asm.offsets.getD i 0 := by
    rw [hpc, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact
    macosStep_eq_step hfree
      (by
        rw [hpcNat]; omega)
      (by
        rw [hpcNat]; omega)

/-- Writing bytes within a writable range preserves `SelTarget.MemKept`. -/
private theorem memKept_of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
    (hw : mem.writable addr count = true) (hlen : data.length ≤ count) :
    SelTarget.MemKept mem (mem.writeBytes addr data) :=
  SelTarget.MemKept.of_writeBytes data hw hlen

/-- Any Linux syscall effect produced by `performService` preserves `SelTarget.MemKept`. -/
private theorem memKept_of_performService {spec : SyscallSpec} {oracle : Oracle}
    {machine : Backend.SyscallMachine Reg} {argRegs : List Reg} {number : Nat}
    {effect : Backend.SyscallEffect}
    (h : Backend.performService spec oracle machine argRegs number = some effect) :
    SelTarget.MemKept machine.mem effect.mem := by
  unfold Backend.performService at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, args, _, outcome, hperf, _, _, rfl⟩ := h; simp only [SyscallSpec.perform] at hperf
  split at hperf
  · rename_i hacc; simp only [Option.some.injEq] at hperf; subst hperf; split
    · exact ⟨rfl, fun _ _ => rfl⟩
    rename_i hout
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
      List.cons_append, List.all_cons, Bool.and_eq_true] at hacc
    exact SelTarget.MemKept.of_writeBytes _ hacc.2.1 (List.length_take_le _ _)
  · cases hperf

private theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    macosTarget.labelIndex instrs l = A64.target.labelIndex instrs l := by
  simp only [SelTarget.labelIndex]; congr 1; funext instr; cases instr <;> rfl

private theorem stepCode_map (instrs : List Instr) (pc : Nat) (state : MachState) :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
        (macosTarget.stepCode instrs pc state) =
      A64.target.stepCode instrs pc state := by
  have optJ :
    ∀ {o₁ o₂ : Option Nat},
      o₁ = o₂ →
        Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
            (o₁.map fun pc => ({ pc := pc, state := state } : macosTarget.CodeStep)) =
          o₂.map fun pc => ({ pc := pc, state := state } : A64.target.CodeStep) :=
    fun h => by
    subst h; cases ‹Option Nat› <;> rfl
  have optS :
    ∀ {o : Option MachState},
      Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
          (o.map fun next => ({ pc := pc + 1, state := next } : macosTarget.CodeStep)) =
        o.map fun next => ({ pc := pc + 1, state := next } : A64.target.CodeStep) :=
    fun {o} => by cases o <;> rfl
  unfold SelTarget.stepCode;
  cases hget : instrs[pc]? with
  | none =>
    erw [hget]; rfl
  | some instr =>
    erw [hget];
    cases instr with
    | b l => exact optJ (labelIndex_pt instrs l)
    | bcond cond l =>
      dsimp only [macosTarget, A64.target];
      cases cond.eval state.flags with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => exact optJ (labelIndex_pt instrs l)
    | _ =>
      first
      | rfl
      | exact optS

private theorem stepCode_toA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : macosTarget.CodeStep} (h : macosTarget.stepCode instrs pc state = some next) :
    A64.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map, h]; rfl

private theorem stepCode_ofA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : A64.target.CodeStep} (h : A64.target.stepCode instrs pc state = some next) :
    macosTarget.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map] at h;
  cases hm : macosTarget.stepCode instrs pc state <;> simp_all [Option.map];
  cases ‹macosTarget.CodeStep›; cases next; cases h; rfl

/-- Each assembled instruction of `macosTarget` runs as `stepCode` in at most one `macosStep`. -/
private theorem macos_codeStep {env : macosTarget.Env} {placement : Backend.Placement}
    {instrs : List Instr} {asm : Backend.AsmOut} {state : MachState} {pc : Nat}
    {next : macosTarget.CodeStep} (placed : macosTarget.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : macosTarget.stepCode instrs pc state = some next) :
    macosTarget.RunsToIn env state
      (macosTarget.withPc next.state (SelTarget.codeAddr placement asm next.pc)) 1 := by
  obtain ⟨a64Placed, -, -, -, -⟩ := placed_toA64 placed;
  obtain ⟨steps, hle, hran, _⟩ := A64.codeStep a64Placed hrun hpc (stepCode_toA64 hstep)
  cases steps with
  | zero => exact ⟨0, Nat.zero_le _, hran, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain rfl : k = 0 := (by omega); unfold SelTarget.stepCode at hstep; split at hstep;
    · cases hstep
    rename_i instr hget; by_cases hl : ∃ l, instr = .label l
    · obtain ⟨l, rfl⟩ := hl;
      have hStepEq : next = { pc := pc + 1, state := state } := by
        simpa [macosTarget, A64.target] using (Option.some.inj hstep).symm
      have hSucc : SelTarget.codeAddr placement asm (pc + 1) = state.pc := by
        simpa [show BitVec.ofNat 64 (A64.fixedAsm.size (.label l)) = 0 from rfl, ← hpc] using
          FixedAsm.codeAddr_succ (A64.placedFixed a64Placed).assembled hget placement
      refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩;
      rw [hStepEq, hSucc]; exact congrArg some (A64.laws.withPc_pc state)
    · have hnz : A64.fixedAsm.size instr ≠ 0 := by
        cases instr <;> simp [A64.fixedAsm, A64.instrLength]; exact absurd rfl (fun h => hl ⟨_, h⟩)
      refine ⟨1, Nat.le_refl _, ?_, fun m _ hm hreach => ?_⟩
      · simp only [SelTarget.stepN] at hran ⊢;
        change Option.bind (macosStep env.1 env.2 state) some = _;
        rw [placed_pc_eq_step placed hget hnz hpc]; exact hran
      · obtain rfl : m = 0 := (by omega); cases hreach; rfl

/-- Machine laws for `macosTarget`, lifted directly from `A64.laws`. -/
private theorem macos_laws : macosTarget.Laws
    where
  pc_withPc := A64.laws.pc_withPc; regs_withPc := A64.laws.regs_withPc;
  mem_withPc := A64.laws.mem_withPc; undef_withPc := A64.laws.undef_withPc
  world_withPc := A64.laws.world_withPc; exitStatus_withPc := A64.laws.exitStatus_withPc;
  withPc_withPc := A64.laws.withPc_withPc
  withPc_pc := A64.laws.withPc_pc; exec_withPc := A64.laws.exec_withPc;
  retAt_withPc := A64.laws.retAt_withPc; trapReady_withPc := A64.laws.trapReady_withPc
  branch_withPc := A64.laws.branch_withPc; exec_exitStatus := A64.laws.exec_exitStatus;
  exec_kept := A64.laws.exec_kept
  step_kept env state next stepped := by
    simp only [macosTarget, macosStep] at stepped; split at stepped; · cases stepped
    split at stepped; · exact A64.laws.step_kept env.1 state next stepped
    · rcases Option.bind_eq_some_iff.mp stepped with ⟨_, _, rest⟩;
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, hperf, rest'⟩
      rcases Option.bind_eq_some_iff.mp rest' with ⟨_, _, retEq⟩; cases retEq;
      exact memKept_of_performService hperf
  assembledRuns _ _ _ _ _ _ _ placed hrun hpc hstep :=
    have ⟨s, hle, r, sp⟩ := macos_codeStep placed hrun hpc hstep;
    ⟨s, Nat.le_trans hle (by decide), r, sp⟩
  offset_zero := A64.laws.offset_zero; call_symbol := A64.laws.call_symbol
  regNum_inj := A64.laws.regNum_inj; regNum_lt := A64.laws.regNum_lt
  sp_reserved := A64.laws.sp_reserved; fp_reserved := A64.laws.fp_reserved
  fp_ne_sp := A64.laws.fp_ne_sp; allocatable_ok := A64.laws.allocatable_ok
  saved_ok := A64.laws.saved_ok; argRegs_ok := A64.laws.argRegs_ok
  results_ok := A64.laws.results_ok; saveOrder_ok := A64.laws.saveOrder_ok
  wordBits_kit := rfl; wordBits_eq := Or.inr rfl; frameConv_wordBytes := rfl
  saveOrder_nodup := A64.laws.saveOrder_nodup; argRegs_nodup := A64.laws.argRegs_nodup
  results_nodup := A64.laws.results_nodup; calleeSaved_ok := A64.laws.calleeSaved_ok
  temp_scratch := A64.laws.temp_scratch; resultScratch_scratch := A64.laws.resultScratch_scratch
  moveScratch_scratch := A64.laws.moveScratch_scratch
  temp_ne_moveScratch := A64.laws.temp_ne_moveScratch;
  resultScratch_kept := A64.laws.resultScratch_kept
  frameConv_calleeSaved := A64.laws.frameConv_calleeSaved
  frameConv_argRegCount := A64.laws.frameConv_argRegCount; argRegs_long := A64.laws.argRegs_long
  frameConv_saves := A64.laws.frameConv_saves; frameConv_syscall := A64.laws.frameConv_syscall
  ctl_label := A64.laws.ctl_label; ctl_jmp := A64.laws.ctl_jmp
  ctl_call := A64.laws.ctl_call; ctl_trap := A64.laws.ctl_trap; ctl_ret := A64.laws.ctl_ret

private theorem lift_regWrites {regs s next} (h : A64.target.RegWrites regs s next) :
    macosTarget.RegWrites regs s next :=
  ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩

private theorem lift_writes {regs words s next} (h : A64.target.Writes regs words s next) :
    macosTarget.Writes regs words s next :=
  ⟨lift_regWrites h.toRegWrites, h.bytes, h.regions, h.defined⟩

private theorem lift_straight :
    ∀ {code : List Instr} {s next : MachState},
      A64.target.Straight code s next → macosTarget.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil macosTarget s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons macosTarget instr rest s mid final hctl hexec hsp (lift_straight hrest)

private theorem lift_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      A64.target.RunsIn low high code s next → macosTarget.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil macosTarget _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons macosTarget _ _ instr rest s mid final hsp hctl hexec (lift_runsIn hrest)

private theorem lower_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      macosTarget.RunsIn low high code s next → A64.target.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil A64.target _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons A64.target _ _ instr rest s mid final hsp hctl hexec (lower_runsIn hrest)

private theorem lift_codeStepsIn :
    ∀ {code : List Instr} {low high steps pc : Nat} {s : MachState} {pc' : Nat} {s' : MachState},
      A64.target.CodeStepsIn code low high steps pc s pc' s' →
        macosTarget.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl macosTarget _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step macosTarget _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_ofA64 hstep) (lift_codeStepsIn hrest)

private theorem locOk_eq : macosTarget.LocOk = A64.target.LocOk := by
  funext f x; cases x <;> rfl

private theorem operandOk_eq : macosTarget.OperandOk = A64.target.OperandOk := by
  funext f x; cases x <;> simp [SelTarget.OperandOk, locOk_eq]

private theorem dstOk_eq : macosTarget.DstOk = A64.target.DstOk := by
  funext s x; cases x <;> rfl

private theorem spotValue_eq : macosTarget.spotValue = A64.target.spotValue := by
  funext s x; cases x <;> rfl

private theorem srcValue_eq : macosTarget.srcValue = A64.target.srcValue := by
  funext s x; cases x <;> simp [SelTarget.srcValue, spotValue_eq] <;> rfl

private theorem spotWords_eq : macosTarget.spotWords = A64.target.spotWords := by
  funext b x; cases x <;> rfl

private theorem spotRegs_eq : macosTarget.spotRegs = A64.target.spotRegs := by
  funext x; cases x <;> rfl

private theorem lift_patDone {ctx pc base dst s next}
    (h : A64.target.PatDone ctx pc base dst s next) : macosTarget.PatDone ctx pc base dst s next :=
  let ⟨r, w, hw, hsp, hr, hwd⟩ := h
  ⟨r, w, lift_writes hw, hsp, fun r' hr' => by
    have h1 : macosTarget.RegOk = A64.target.RegOk := by
      funext a b c d e f; simp only [SelTarget.RegOk, spotRegs_eq]; rfl
    rw [h1]; exact hr r' hr', fun w' hw' => by
    have h2 : macosTarget.WordOk = A64.target.WordOk := by
      funext a b c d; simp only [SelTarget.WordOk, spotWords_eq]; rfl
    rw [h2]; exact hwd w' hw'⟩

private theorem lift_exitOk {entry next sp retAddr need hidden outcome}
    (h : A64.target.ExitOk entry sp retAddr need hidden outcome next) :
    macosTarget.ExitOk entry sp retAddr need hidden outcome next :=
  ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined, h.readable,
    h.writable⟩

private theorem lift_inBody {b s n} (h : macosTarget.InBody b s n) : A64.target.InBody b s n :=
  ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩

private theorem placed_step_eq {env : macosTarget.Env} {pl instrs asm state i instr}
    (hpl : macosTarget.Placed env pl instrs asm state.mem) (hi : instrs[i]? = some instr)
    (hnz : A64.fixedAsm.size instr ≠ 0) (hpc : state.pc = SelTarget.codeAddr pl asm i) :
    A64.target.Placed env.1 pl instrs asm state.mem ∧
      (macosStep env.1 env.2 state = step env.1 state) :=
  ⟨(placed_toA64 hpl).1, placed_pc_eq_step hpl hi hnz hpc⟩

private theorem placed_step_eq_call {env : macosTarget.Env} {pl instrs asm state i sym}
    (hpl : macosTarget.Placed env pl instrs asm state.mem)
    (hi : instrs[i]? = some (macosTarget.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr pl asm i) :
    A64.target.Placed env.1 pl instrs asm state.mem ∧
      macosStep env.1 env.2 state = step env.1 state :=
  placed_step_eq hpl hi (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength])
    hpc

private theorem macos_patterns : macosTarget.Patterns where
  moveTo_runs base size state dst src v hin hdst hscr hval := by
    rw [dstOk_eq] at hdst; rw [srcValue_eq] at hval
    obtain ⟨n, hst, hv, r, hw, hr⟩ :=
      A64.patterns.moveTo_runs base size state dst src v (lift_inBody hin) hdst hscr hval
    exact
      ⟨n, lift_straight hst, (congrFun (congrFun spotValue_eq _) _).trans hv, r,
        spotWords_eq ▸ lift_writes hw, spotRegs_eq ▸ hr⟩
  moveTo_noLabels := A64.patterns.moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds hwb := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hlhs hrhs; rw [srcValue_eq] at hx hy
    obtain ⟨s, n, hle, hs, hsp, hv, hp⟩ :=
      A64.patterns.bin_runs ctx pc base state dst op lhs rhs x y (lift_inBody hin) hdst hlhs hrhs hx
        hy hkept hneeds hwb
    exact
      ⟨s, n, hle, lift_codeStepsIn hs, hsp, (congrFun (congrFun spotValue_eq _) _).trans hv,
        lift_patDone hp⟩
  bin_labels := A64.patterns.bin_labels
  frameAddr_runs ctx pc base state dst total code hc hin hdst := by
    rw [locOk_eq] at hdst
    obtain ⟨n, hs, hv, hp⟩ :=
      A64.patterns.frameAddr_runs ctx pc base state dst total code hc (lift_inBody hin) hdst
    exact ⟨n, lift_straight hs, (congrFun (congrFun spotValue_eq _) _).trans hv, lift_patDone hp⟩
  load_runs ctx pc base state dst width addr off code a v hc hin hdst hadr ha hv := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hadr; rw [srcValue_eq] at ha
    obtain ⟨n, hs, hv, hp⟩ :=
      A64.patterns.load_runs ctx pc base state dst width addr off code a v hc (lift_inBody hin) hdst
        hadr ha hv
    exact ⟨n, lift_straight hs, (congrFun (congrFun spotValue_eq _) _).trans hv, lift_patDone hp⟩
  store_runs ctx base state width addr off src code a v mem hc hin hadr hsrc ha hv hst := by
    rw [operandOk_eq] at hadr hsrc; rw [srcValue_eq] at ha hv
    obtain ⟨n, hs, hm, hd, r, hw, hscr⟩ :=
      A64.patterns.store_runs ctx base state width addr off src code a v mem hc (lift_inBody hin)
        hadr hsrc ha hv hst
    exact ⟨n, lift_straight hs, hm, hd, r, lift_regWrites hw, hscr⟩
  loadIdx_runs ctx pc base state dst width b i sc off code x y v hc hin hdst hb hi hx hy hv := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hb hi; rw [srcValue_eq] at hx hy
    obtain ⟨n, hs, hv, hp⟩ :=
      A64.patterns.loadIdx_runs ctx pc base state dst width b i sc off code x y v hc
        (lift_inBody hin) hdst hb hi hx hy hv
    exact ⟨n, lift_straight hs, (congrFun (congrFun spotValue_eq _) _).trans hv, lift_patDone hp⟩
  storeIdx_runs ctx base state width b i sc off src code x y v mem hc hin hb hi hsrc hx hy hv hst :=
    by
    rw [operandOk_eq] at hb hi hsrc; rw [srcValue_eq] at hx hy hv
    obtain ⟨n, hs, hm, hd, r, hw, hscr⟩ :=
      A64.patterns.storeIdx_runs ctx base state width b i sc off src code x y v mem hc
        (lift_inBody hin) hb hi hsrc hx hy hv hst
    exact ⟨n, lift_straight hs, hm, hd, r, lift_regWrites hw, hscr⟩
  idx_noLabels := A64.patterns.idx_noLabels
  jnz_runs ctx base state loc l v hin hloc hv := by
    rw [locOk_eq] at hloc; rw [spotValue_eq] at hv
    obtain ⟨pre, br, holds, n, heq, hctl, hs, hh, r, hw, hscr⟩ :=
      A64.patterns.jnz_runs ctx base state loc l v (lift_inBody hin) hloc hv
    exact ⟨pre, br, holds, n, heq, hctl, lift_straight hs, hh, r, lift_writes hw, hscr⟩
  jcmp_runs ctx base state cmp lhs rhs l x y hin hlhs hrhs hx hy := by
    rw [operandOk_eq] at hlhs hrhs; rw [srcValue_eq] at hx hy
    obtain ⟨pre, br, holds, n, heq, hctl, hs, hh, r, hw, hscr⟩ :=
      A64.patterns.jcmp_runs ctx base state cmp lhs rhs l x y (lift_inBody hin) hlhs hrhs hx hy
    exact ⟨pre, br, holds, n, heq, hctl, lift_straight hs, hh, r, lift_writes hw, hscr⟩
  pieces_noLabels := A64.patterns.pieces_noLabels
  enter_runs frame hwb state top retAddr hsp hret hlt hst hal hw hdef hkept hsav :=
    have ⟨n, hr, h⟩ :=
      A64.patterns.enter_runs frame hwb state top retAddr hsp hret hlt hst hal hw hdef hkept hsav
    ⟨n, lift_runsIn hr, h⟩
  leave_runs frame hwb entry headed state top retAddr hsp hlt hst hal hw hdef hkept hsav hret hruns hsp' hmem hreg hdef' :=
    have ⟨n, hr, h⟩ :=
      A64.patterns.leave_runs frame hwb entry headed state top retAddr hsp hlt hst hal hw hdef hkept
        hsav hret (lower_runsIn hruns) hsp' hmem hreg hdef'
    ⟨n, lift_runsIn hr, h⟩
  ret_step env pl instrs asm state i retAddr sp hpl hi hpc hex hret hsp := by
    obtain ⟨a64Pl, hpeq⟩ := placed_step_eq hpl hi (by decide) hpc
    obtain ⟨n, hs, hr⟩ :=
      A64.patterns.ret_step env.1 pl instrs asm state i retAddr sp a64Pl hi hpc hex hret hsp
    exact ⟨n, (hpeq ▸ hs : macosStep env.1 env.2 state = some n), hr⟩
  call_step env pl instrs asm state i sym tgt sp hpl hi hpc hex hsym hc hsp hal hr hw hdef := by
    obtain ⟨a64Pl, hpeq⟩ := placed_step_eq_call hpl hi hpc
    obtain ⟨n, hs, hr⟩ :=
      A64.patterns.call_step env.1 pl instrs asm state i sym tgt sp a64Pl hi hpc hex hsym hc hsp hal
        hr hw hdef
    exact ⟨n, (hpeq ▸ hs : macosStep env.1 env.2 state = some n), hr⟩
  ccall_step env pl instrs asm state i sym tgt sp m args lm hid out hpl hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept hargs hview hm :=
    by
    obtain ⟨a64Pl, hpeq⟩ := placed_step_eq_call hpl hi hpc
    obtain ⟨n, hs, hx⟩ :=
      A64.patterns.ccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out a64Pl hi hpc
        hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩ hview hm
    exact ⟨n, (hpeq ▸ hs : macosStep env.1 env.2 state = some n), lift_exitOk hx⟩
  hccall_step env pl instrs asm state i sym tgt sp m args lm hid out hha hpl hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept hargs hview hm :=
    by
    obtain ⟨a64Pl, hpeq⟩ := placed_step_eq_call hpl hi hpc
    obtain ⟨n, hs, hx⟩ :=
      A64.patterns.hccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out hha a64Pl hi
        hpc hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩ hview hm
    exact ⟨n, (hpeq ▸ hs : macosStep env.1 env.2 state = some n), lift_exitOk hx⟩
  setup_runs ctx hwb base state args code vals hc hin hargs hvals := by
    rw [srcValue_eq] at hvals; simp only [operandOk_eq] at hargs;
    obtain ⟨n, hs, ht, r, hw, hr⟩ :=
      A64.patterns.setup_runs ctx hwb base state args code vals hc (lift_inBody hin) hargs hvals;
    exact ⟨n, lift_straight hs, ht, r, lift_writes hw, hr⟩
  trap_step env pl instrs asm state i vals out hpl hi hpc hex htrap hdef hperf := by
    obtain ⟨a64Pl, hpeq⟩ := placed_step_eq hpl hi (by decide) hpc;
    obtain ⟨n, hs, hsp, hw, he, hne⟩ :=
      A64.patterns.trap_step env.1 pl instrs asm state i vals out a64Pl hi hpc hex htrap hdef hperf
    refine
      ⟨n, by
        change macosStep env.1 env.2 state = some n; rw [hpeq]; exact hs, hsp, hw, he, fun hf =>
        ?_⟩;
    obtain ⟨hx, hpc', final, hst, hrest⟩ := hne hf;
    exact ⟨hx, hpc', final, lift_straight hst, hrest⟩

/-- Instruction selection correctness within a step bound on `macosTarget`. -/
private theorem macos_select_within : macosTarget.SelectCorrectWithin :=
  Backend.select_correct_within macosTarget macos_laws macos_patterns

/-- Runtime call semantics seen on macOS: the four libSystem service names resolve to Linux syscalls
on `oracle`, while all other symbols defer to `calls`. -/
private def macosServiceCalls (oracle : Oracle) (calls : CallEnv macosTarget.wordBits)
    (sym : String) (world : World) (args : List (BitVec macosTarget.wordBits)) (mem : Memory) :
    Option (CallOutcome macosTarget.wordBits) :=
  match macosService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      SyscallSpec.linux.perform oracle world mem (BitVec.ofNat macosTarget.wordBits number :: args)
    else none
  | none => calls sym world args mem

private theorem callServiceStub_step {env : MachEnv} {imports : List Loader.LoadedImport}
    (hs : env.syscalls = SyscallSpec.linux) {imp : Loader.LoadedImport}
    (hfind :
      imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 imp.entry) = some imp)
    {number arity : Nat} (hsvc : macosService imp.symbol = some number)
    (har : linuxSyscallArity number = some arity) {entry : MachState} {sp retAddr : BitVec 64}
    {args : List (BitVec 64)} {need : Nat} (hlen : args.length = arity)
    (hentry : macosTarget.EntryOk imp.entry false args retAddr need entry sp)
    {out' : CallOutcome 64} {res' : BitVec 64}
    (hperf' :
      SyscallSpec.linux.perform env.oracle entry.world entry.mem (BitVec.ofNat 64 number :: args) =
        some out')
    (hresList : out'.results = [res']) :
    let nextState : MachState :=
      { regs := fun reg =>
          if reg = Reg.x0 then some res'
          else if A64.callClobbered.contains reg then none else entry.regs reg
        pc := retAddr, flags := Flags.undefined, mem := out'.mem, world := out'.world
        exitStatus := if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none }
    macosStep env imports entry = some nextState ∧ nextState.regs Reg.sp = some sp := by
  have har6 : arity ≤ 6 := (linuxSyscallArity_bounds har).2
  have hargRegs : (A64.syscallArgRegs.take arity).mapM entry.regs = some args :=
    Backend.mapM_regs entry.regs (A64.syscallArgRegs.take arity) args
      (by
        simp [A64.syscallArgRegs, har6]; exact hlen.symm)
      fun i hi1 hi2 => by
      have hi6 : i < 6 := by
        rw [List.length_take] at hi1; have : A64.syscallArgRegs.length = 6 := rfl; omega
      have hreg :
        (A64.syscallArgRegs.take arity)[i] =
          (macosTarget.kit.conv.argRegs false)[i]'(by
              have : (macosTarget.kit.conv.argRegs false).length = 8 := rfl; omega) := by
        rw [List.getElem_take]
        rcases i with _ | _ | _ | _ | _ | _ | i <;>
          first
          | rfl
          | omega
      rw [hreg]
      exact
        hentry.args.regArgs i
          (by
            have : (macosTarget.kit.conv.argRegs false).length = 8 := rfl; omega)
          hi2
  have hperfSvc :
    Backend.performService env.syscalls env.oracle
        { regs := entry.regs, mem := entry.mem, world := entry.world } A64.syscallArgRegs number =
      some
        { result := res', mem := out'.mem, world := out'.world,
          exitStatus :=
            if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none } := by
    have hperf'' :
      env.syscalls.perform env.oracle entry.world entry.mem
          (BitVec.ofNat 64 number :: (args : List (BitVec 64))) =
        some out' :=
      hs ▸ hperf'
    have hres0' : out'.results.head? = some res' := by
      rw [hresList]; rfl
    simp only [Backend.performService, bind, pure, har, Option.bind_some]
    erw [hargRegs]; dsimp only [Option.bind]; erw [hperf'']; dsimp only [Option.bind]
    erw [hres0']
  refine ⟨?_, ?_⟩
  · unfold macosStep
    have hrun : entry.exitStatus.isSome = false := by
      have : entry.exitStatus = none := hentry.running; simp [this]
    have hfind' : imports.find? (fun i => BitVec.ofNat 64 i.entry == entry.pc) = some imp := by
      have hpc64 : entry.pc = BitVec.ofNat 64 imp.entry := hentry.pc
      rwa [← hpc64] at hfind
    have hretAt : entry.regs Reg.x30 = some retAddr := hentry.retAt
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hfind', bind, pure, hsvc, hperfSvc, hretAt,
      Option.bind_some]
  · dsimp only
    simp only [show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
      show A64.callClobbered.contains Reg.sp = false by decide, Bool.false_eq_true]
    exact hentry.spAt

/-- Calling a loaded Mach-O libSystem stub realises the corresponding Linux syscall in at most 1 step. -/
private theorem callServiceStub_realises {env : MachEnv} {imports : List Loader.LoadedImport}
    (hs : env.syscalls = SyscallSpec.linux) {imp : Loader.LoadedImport}
    (hfind :
      imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 imp.entry) = some imp)
    {number : Nat} (hsvc : macosService imp.symbol = some number) {code : List CodePiece}
    {calls : CallEnv macosTarget.wordBits} {need : Nat} :
    macosTarget.RealisesWithin (env, imports) code imp.entry need false (some 1)
      (fun _ _ world args mem outcome =>
        macosServiceCalls env.oracle calls imp.symbol world args mem = some outcome) := by
  intro entry sp retAddr args linMem hidden outcome _ hentry hview _ hcall
  simp only [macosServiceCalls, hsvc] at hcall; split at hcall
  case isFalse => cases hcall
  case isTrue harity =>
    obtain ⟨arity, har, hlen⟩ := harity
    obtain ⟨out', hperf', hres, hworld, hview', hreg', hhid'⟩ := SelTarget.perform_view hview hcall
    obtain ⟨-, _, _, res', _, hlist, hresList, hworld', hname⟩ :=
      SelTarget.perform_shape (hs ▸ hperf')
    obtain ⟨hstep, hspKept⟩ := callServiceStub_step hs hfind hsvc har hlen hentry hperf' hresList
    let nextState : MachState :=
      { regs := fun reg =>
          if reg = Reg.x0 then some res'
          else if A64.callClobbered.contains reg then none else entry.regs reg
        pc := retAddr, flags := Flags.undefined, mem := out'.mem, world := out'.world
        exitStatus := if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none }
    refine
      ⟨1, nextState, by simp [SelTarget.stepN, macosTarget, hstep, nextState], ?_, ?_, fun _ hb =>
        by
        cases hb; exact Nat.le_refl 1⟩
    · cases hex : linuxSyscallExits number
      · left
        have hkeptNC :
          ∀ r ∈ A64.target.keptRegs, r ≠ Reg.x0 ∧ A64.callClobbered.contains r = false := by decide
        have hres0 : outcome.results = [res'] := hres.symm.trans hresList
        exact
          { pc := rfl, running := by simp [nextState, macosTarget, hex]
            spKept := by
              change nextState.regs Reg.sp = some (sp + BitVec.ofNat macosTarget.wordBits 0)
              simp only [BitVec.add_zero]; exact hspKept
            kept := fun r hr => by
              obtain ⟨h1, h2⟩ := hkeptNC r hr; change nextState.regs r = entry.regs r
              dsimp only [nextState];
              rw [ite_eq_right h1,
                ite_eq_right
                  (by
                    rw [h2]; exact Bool.false_ne_true)]
            results := fun i hi1 _ => by
              obtain rfl : i = 0 := by
                rw [hres0] at hi1; simp at hi1; omega
              cases outcome; dsimp only at hres0; subst hres0; simp [nextState]; rfl
            world := hworld
            mem := fun a ha => by
              dsimp only [nextState, macosTarget, A64.target] at ha hview' ⊢
              cases hhid : hidden a
              · rw [ite_eq_right Bool.false_ne_true];
                exact hview'.agree a (by simpa [hhid] using ha)
              · rw [ite_eq_left rfl]; exact hhid' a (by simp [hhid])
            regions := hreg', defined := fun _ => rfl
            readable := fun a hra => by
              have hr1 := hview'.readable a hra; refine ⟨hr1.1, ?_⟩
              cases hh : hidden a <;> simp_all
            writable := hview'.writable }
      · right
        have hnum : (BitVec.ofNat 64 number).toNat = number :=
          Nat.mod_eq_of_lt
            (by
              have := (linuxSyscallArity_bounds har).1; omega)
        simp only [List.cons.injEq] at hlist; obtain ⟨rfl, rfl⟩ := hlist
        exact
          ⟨by simp [nextState, macosTarget, hex], by
            dsimp [macosTarget]; rw [← hworld]; exact List.prefix_refl _,
            ⟨(BitVec.ofNat 64 number).toNat, by simp [nextState, macosTarget, hworld', hname], by
              rw [hnum]; exact hex⟩⟩
    · intro k next hk hstepN; obtain ⟨_, _⟩ := hentry.stackRoom
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · cases hstepN;
        exact
          ⟨sp, hentry.spAt, by
            change sp.toNat + 0 - need ≤ sp.toNat; omega, by
            change sp.toNat ≤ sp.toNat + 0; omega⟩
      · simp only [SelTarget.stepN, Option.bind_eq_some_iff] at hstepN
        obtain ⟨_, hsub, hsubEq⟩ := hstepN; cases hsubEq
        change macosStep env imports entry = some _ at hsub; rw [hstep] at hsub; cases hsub
        exact
          ⟨sp, hspKept, by
            change sp.toNat + 0 - need ≤ sp.toNat; omega, by
            change sp.toNat ≤ sp.toNat + 0; omega⟩

/-- Every step of `macosStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
private theorem macosStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {imports : List Loader.LoadedImport} {state next : MachState}
    (stepped : macosStep env imports state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold macosStep at stepped;
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped;
    split at stepped
    · have h := step_events stepped; rw [hrun] at h; exact h
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at stepped;
      obtain ⟨number, _, _, hperf, _, _, rfl⟩ := stepped
      unfold Backend.performService at hperf;
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hperf
      obtain ⟨arity, harity, args, _, outcome, hperfSpec, _, _, rfl⟩ := hperf;
      obtain ⟨-, _, _, _, call, heq, -, hworld, hname⟩ := SelTarget.perform_shape (hs ▸ hperfSpec)
      simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq;
      have hlt := linuxSyscallArity_lt harity
      refine ⟨rfl, [call], hworld, ?_⟩;
      cases hexit : linuxSyscallExits number <;>
        simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit, hlt, hname]

/-- An ended macOS process takes no step. -/
private theorem macosStep_ended {env : MachEnv} {imports : List Loader.LoadedImport}
    {state : MachState} (halted : state.exitStatus.isSome = true) :
    macosStep env imports state = none := by simp [macosStep, halted]

/-! ## Mach-O link and load layout -/

/-- The link and loader state for a Mach-O executable linked from `objects`: the underlying base
`LoadedLink` on `baseImage`, the Mach-O `LinkedImports` evidence, the code and slot bases of the
four libSystem stubs, and the `ImageFits` / `ImportsFit` facts from `MachO.load`. This is a mix of
data and proof-only evidence. -/
private structure MacosLoadedLink (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) (config : Loader.LoadConfig) (loaded : Loader.Loaded) where
  thunk : Linker.Thunk
  baseImage : Obj.Image
  resolution : Linker.Resolution
  runs : List Linker.KindRun
  code : Nat
  slots : Nat
  link : Link.LoadedLink
  resolutionEq : link.resolution = resolution
  optsEq : link.opts = MachO.linkOptions opts
  codeSeg : Obj.Segment
  restSegs : List Obj.Segment
  dataSeg : Obj.Segment
  objectsEq : link.objects = Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects
  preludeEq : opts.prelude = []
  imageEq : link.image = baseImage
  configEq : link.config = config
  linkedImports :
    Linker.LinkedImports objects (MachO.linkOptions opts) image thunk baseImage resolution runs code
      slots
  loadedIs : loaded = Loader.Loaded.ofImage config image
  stackPlaced : Loader.StackPlaced 0 config loaded
  imageFits : MachO.ImageFits image codeSeg restSegs
  importsFit : MachO.ImportsFit image codeSeg dataSeg
  mappingsEq : loaded.mappings = link.loaded.mappings
  execRegionsEq : loaded.executableRegions = link.loaded.executableRegions
  memRegionsEq : loaded.memory.regions = link.loaded.memory.regions
  entryEq : loaded.entry = link.bias + baseImage.entry
  spEq : loaded.stackPointer = config.stackTop
  thunkLen : thunk.bytes.length = 24
  codeEqVaddr : code = codeSeg.vaddr

/-- Constructing `MacosLoadedLink` from `ObjectFormat.macho.link` and `MachO.load`. -/
private theorem macosLoadedLink_of {objects : List Obj.Object} {opts : Linker.LinkOptions}
    (hpre : opts.prelude = []) {image : Obj.Image} {config : Loader.LoadConfig}
    {loaded : Loader.Loaded} (hlink : ObjectFormat.macho.link objects opts = .ok image)
    (hload :
      ObjectFormat.macho.load config (ObjectFormat.macho.writeExecutable image) = .ok loaded) :
    Nonempty (MacosLoadedLink objects opts image config loaded) := by
  simp only [ObjectFormat.macho, bind, Except.bind, Pure.pure, Except.pure] at hlink hload
  split at hlink; · cases hlink
  rename_i imgRes hlinkImp; split at hlink; · cases hlink
  cases hlink; rename_i hfitsNeg
  have hfits : MachO.imageFits image = true := by simpa using hfitsNeg
  rcases Linker.linkImports_ok hlinkImp with ⟨hnoImp, -⟩ |
    ⟨_, thunk, baseImage, resolution, runs, code, slots, hli⟩
  · simp [MachO.linkOptions, MachO.libSystemImports] at hnoImp
  obtain ⟨codeSeg, restSegs, himgFits⟩ := MachO.imageFits_fits hfits
  have himpLen : image.imports.length = 4 := by
    rw [hli.importsLength]; rfl
  rcases himgFits.imports with himpNil | ⟨dataSeg, himpFit⟩; · simp [himpNil] at himpLen
  have hloaded := MachO.load_executableBytes hfits loaded hload
  obtain ⟨hdisj, hsized⟩ := MachO.load_mappings hfits hload
  have hbias16 : config.loadBias % 16384 = 0 := MachO.load_bias_aligned hload
  have hthunk :
    thunk =
      {
        bytes :=
          Bytes.le 4 268435632 ++ Bytes.le 4 3112174097 ++ Bytes.le 4 2333147664 ++
            Bytes.le 4 4181721616 ++
            Bytes.le 4 3592356352 ++
            Bytes.le 4 0,
        field := 20, addend := 0 } := by
    have := hli.thunkIs; simp [MachO.linkOptions, Linker.thunkOf] at this; exact this.symm
  have hcodeEq : code = codeSeg.vaddr := by
    have :=
      (hli.importEach 0 (by omega)
          (by
            rw [← hli.importsLength]; omega)).2.2.1
    have := (himpFit.each 0 (by omega)).1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbaseNoImp⟩ := Linker.link_ok ⟨_, _, _, hli.baseOk⟩
  let baseObjs := Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects
  have hobjs :
    Linker.importObject (MachO.linkOptions opts).machine thunk (MachO.linkOptions opts).imports ::
          (MachO.linkOptions opts).prelude ++
        objects =
      baseObjs := by
    simp [baseObjs, MachO.linkOptions, hpre]
  let baseLoaded := Loader.Loaded.ofImage config baseImage
  have himpFalse : image.imports.isEmpty = false := by cases h : image.imports <;> simp_all
  have hbaseEmpty : baseImage.imports.isEmpty = true := by
    rw [hbaseNoImp]; rfl
  have hloadedEq :
    loaded.mappings = baseLoaded.mappings ∧
      loaded.executableRegions = baseLoaded.executableRegions ∧
      loaded.memory.regions = baseLoaded.memory.regions := by
    rw [hloaded]; dsimp only [baseLoaded, Loader.Loaded.ofImage]
    rw [hli.segments, hli.entry, hli.positionIndependent, hbaseEmpty, himpFalse]
    simp only [ite_eq_right Bool.false_ne_true, Loader.Loaded.ofSegments]; exact ⟨rfl, rfl, rfl⟩
  let hbaseLink : Link.LoadedLink :=
    { objects := baseObjs, opts := MachO.linkOptions opts, image := baseImage,
      resolution := resolution, config := config, loaded := baseLoaded,
      linked := hobjs ▸ hli.baseOk,
      resolved := by
        have h := hli.resolved; rw [hli.runsIs] at h; simpa [hobjs] using h,
      state := by simp [baseLoaded, Loader.Loaded.ofImage, hbaseEmpty],
      disjoint := hloadedEq.1 ▸ hdisj, sized := fun mp hmp => hsized mp (hloadedEq.1 ▸ hmp),
      biasAligned := fun _ => by
        change config.loadBias % 4096 = 0; omega }
  have hbiasEq : (if image.positionIndependent then config.loadBias else 0) = hbaseLink.bias := by
    unfold Link.LoadedLink.bias; dsimp only [hbaseLink]; rw [hli.positionIndependent]
  exact
    ⟨⟨thunk, baseImage, resolution, runs, code, slots, hbaseLink, rfl, rfl, codeSeg, restSegs,
        dataSeg, rfl, hpre, rfl, rfl, hli, hloaded, MachO.load_stackPlaced hload, himgFits, himpFit,
        hloadedEq.1, hloadedEq.2.1, hloadedEq.2.2, by
        rw [hloaded]; simp [Loader.Loaded.ofImage, himpFalse, hli.entry, hbiasEq]; rfl, by
        rw [hloaded]; simp [Loader.Loaded.ofImage, Loader.Loaded.ofSegments, himpFalse], by
        subst hthunk; decide, hcodeEq⟩⟩

namespace MacosLoadedLink

variable {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
  {config : Loader.LoadConfig} {loaded : Loader.Loaded}
  (m : MacosLoadedLink objects opts image config loaded)

/-- All user-code pieces of a Mach-O executable, lying strictly above the 4 libSystem stubs. -/
private def userCode : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 96 ≤ p.base)

private theorem imports_four (m : MacosLoadedLink objects opts image config loaded) :
    image.imports.length = 4 ∧ image.imports.isEmpty = false := by
  have hlen : image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]; rfl
  exact ⟨hlen, by cases h : image.imports <;> simp_all⟩

private theorem codeSeg_eq {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) : seg = m.codeSeg := by
  rw [m.imageEq, ← m.linkedImports.segments, m.imageFits.segments.1] at hseg;
  exact (List.mem_cons.mp hseg).elim id fun hrest => absurd hk (m.imageFits.segments.2.2 seg hrest)

private theorem impList_eq :
    loaded.imports =
      image.imports.map fun imp => { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  have hpi : (if image.positionIndependent then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias; rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]
  simpa [Loader.Loaded.ofImage, m.imports_four.2, hpi] using
    congrArg Loader.Loaded.imports m.loadedIs

/-- Bounds and exact addresses of the four loaded Mach-O libSystem stubs. -/
private theorem imports_bounds :
    loaded.imports.length = 4 ∧
      (∀ (i : Nat) (hi4 : i < 4) (hi : i < loaded.imports.length),
        loaded.imports[i].symbol = MachO.libSystemImports[i].symbol ∧
          loaded.imports[i].entry = m.link.bias + m.code + 24 * i ∧
          m.link.bias + m.code ≤ loaded.imports[i].entry ∧
          loaded.imports[i].entry + 24 ≤ m.link.bias + m.code + 96) ∧
      m.link.bias + m.code + 96 ≤ 2 ^ 47 := by
  have himpLen := m.imports_four.1
  refine ⟨by rw [m.impList_eq, List.length_map, himpLen], fun i hi4 hi => ?_, ?_⟩
  · have hie :=
      m.linkedImports.importEach i (by omega)
        (by
          rw [← m.linkedImports.importsLength]; omega)
    simp only [m.impList_eq, List.getElem_map, hie.2.1, hie.2.2.1, m.thunkLen]
    exact ⟨rfl, by omega, by omega, by omega⟩
  · have hmap :=
      (m.link.segment_mapped
          (by
            rw [m.imageEq, ← m.linkedImports.segments, m.imageFits.segments.1]; exact .head _)).2
    have hroom := m.importsFit.room.1
    have himpSz : MachO.stubSize * image.imports.length = 96 := by
      rw [himpLen]; rfl
    rw [m.codeEqVaddr]; omega

/-- Finding a loaded Mach-O import by its 64-bit entry address uniquely returns `imp`. -/
private theorem find_import (m : MacosLoadedLink objects opts image config loaded)
    {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  rw [List.find?_eq_some_iff_getElem]; refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have := hbounds i (by omega) hi; have := hbounds j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : loaded.imports[i].entry < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : loaded.imports[j].entry < 2 ^ 64)] at this
  omega

/-- Text bytes in `loaded.memory` agree with `m.link.loaded.memory` (import slots live in `__DATA`). -/
private theorem text_bytes_eq {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  obtain rfl := m.codeSeg_eq hseg hk
  have hdataMemF :=
    List.mem_filter.mp
      (by
        rw [m.importsFit.unique]; exact .head _ : m.dataSeg ∈ _)
  have hdataRest : m.dataSeg ∈ m.restSegs :=
    (List.mem_cons.mp (m.imageFits.segments.1 ▸ hdataMemF.1)).elim
      (fun heq => by
        exfalso; have := m.imageFits.segments.2.1
        rw [← heq, of_decide_eq_true hdataMemF.2] at this; cases this)
      id
  have hsegList : m.link.image.segments = m.codeSeg :: m.restSegs := by
    rw [m.imageEq, ← m.linkedImports.segments]; exact m.imageFits.segments.1
  have hdisj := m.link.disjoint; rw [m.link.loaded_eq, hsegList] at hdisj
  have hdisj1 :
    Loader.disjointRegions
        ((Loader.imageMapping m.link.bias m.codeSeg).region ::
          ((m.restSegs.map (Loader.imageMapping m.link.bias) ++
                [Loader.stackMapping m.link.config]).map
            (·.region))) =
      true := by
    simpa [Loader.Loaded.ofSegments] using hdisj
  simp only [Loader.disjointRegions, Bool.and_eq_true, List.all_eq_true] at hdisj1
  have hnoOv :=
    hdisj1.1 (Loader.imageMapping m.link.bias m.dataSeg).region
      (List.mem_map.mpr
        ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨m.dataSeg, hdataRest, rfl⟩), rfl⟩)
  have hcodeSz :=
    (m.link.segment_mapped
        (by
          rw [hsegList]; exact .head _)).2.1
  have hdataSz :=
    (m.link.segment_mapped
        (by
          rw [hsegList]; exact .tail _ hdataRest)).2.1
  have ⟨himpLen, himpFalse⟩ := m.imports_four; have hdataRoom := m.importsFit.room.2
  have hnotSlot : (image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
    rw [Bool.eq_false_iff]; intro hany; obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq,
      (m.importsFit.each i hi).2.1] at hin
    have hov :
      Loader.regionsOverlap (Loader.imageMapping m.link.bias m.codeSeg).region
          (Loader.imageMapping m.link.bias m.dataSeg).region =
        true := by
      unfold Loader.regionsOverlap Loader.imageMapping
      simp only [Bool.and_eq_true, decide_eq_true_eq];
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    simp [hov] at hnoOv
  have hpi : (if image.positionIndependent then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias; rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loader.Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, hpi,
    Loader.slotBytes, hnotSlot, Loader.Loaded.ofSegments, m.imageEq, m.configEq,
    ← m.linkedImports.segments]

/-- Every piece of `m.userCode` is placed and executable under `macosTarget` on `(env, loaded.imports)`. -/
private theorem userCode_in {env : MachEnv}
    (hexec :
      ∀ addr count,
        MachEnv.executable env addr count =
          (List.range count).all fun i =>
            loaded.executableRegions.any fun x => x.contains (addr + i)) :
    macosTarget.CodeIn (env, loaded.imports) loaded.memory m.userCode := by
  have hbaseIn : A64.link.CodeIn env m.link.loaded.memory m.link.textCode :=
    m.link.textCode_in
      (fun addr count => by simpa [A64.link, m.execRegionsEq] using hexec addr count)
      (by cases m.link.opts.machine <;> decide)
  intro piece hp; simp only [userCode, List.mem_filter, decide_eq_true_eq] at hp;
  obtain ⟨htc, habove⟩ := hp; have hpBase := hbaseIn piece htc
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, beq_iff_eq] at htc;
  obtain ⟨seg, ⟨hseg, hk⟩, low, hlow, count, hcount, rfl⟩ := htc
  obtain rfl := m.codeSeg_eq hseg hk;
  have hlen : (List.take count (List.drop low m.codeSeg.bytes)).length = count := by
    simp; omega
  have hread :
    loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + low) count =
      m.link.loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + low) count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq hseg hk (by omega)
        (by
          have := List.mem_range.mp hi; omega)
  have hfree :
    macosImportFree loaded.imports (m.link.bias + m.codeSeg.vaddr + low) count = true := by
    rw [macosImportFree, List.all_eq_true]; intro imp himp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
    obtain ⟨_, hbounds, hlt47⟩ := m.imports_bounds
    have hb := hbounds idx (by omega) hidx
    have himpLt : loaded.imports[idx].entry < 2 ^ 64 := by omega
    rw [m.codeEqVaddr] at hb hlt47 habove; dsimp only at habove
    simp [Backend.inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himpLt]; omega
  refine
    ⟨by
      rw [hlen, hread]; simpa [hlen] using hpBase.bytesAt, by
      simp only [macosTarget, Bool.and_eq_true, hexec, hlen, m.execRegionsEq]
      exact ⟨by simpa [A64.link, hexec, m.execRegionsEq, hlen] using hpBase.fetchable, hfree⟩,
      fun i hi => by
      simp only [Memory.writable, m.memRegionsEq]; exact hpBase.readOnly i hi, hpBase.noWrap⟩

/-- Every piece of `m.userCode` lies strictly below `2 ^ 64`. -/
private theorem userCode_lt_2p64 {piece : CodePiece} (hp : piece ∈ m.userCode) :
    piece.base < 2 ^ 64 := by
  simp only [userCode, List.mem_filter] at hp; have htc := hp.1
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, beq_iff_eq] at htc
  obtain ⟨seg, ⟨hseg, _⟩, _, _, _, _, rfl⟩ := htc; have := (m.link.segment_mapped hseg).2
  dsimp only; omega

/-- Every valid function in `objects` is placed in `m.userCode` strictly above all 4 libSystem stubs. -/
private theorem fn_placed_user {position : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (hobj : objects[position]? = some obj) (hfn : FnPlaced A64.link.textLayout obj fn)
    (hrelocs :
      ∀ (r : AsmReloc),
        r ∈ fn.asm.relocs →
          r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes,
      m.link.symbolAddr fn.name = some addr ∧
        A64.target.codeAlign ∣ addr ∧
        m.link.bias + m.code + 96 ≤ addr ∧
        (∀ (imp : Loader.LoadedImport), imp ∈ loaded.imports → imp.entry < addr) ∧
        (∀ (placement : Placement),
          placement.codeBase = addr →
            placement.symbolAddr = m.link.symbolAddr → patchedBytes placement fn.asm = some bytes) ∧
        { base := addr, bytes := bytes } ∈ m.userCode := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := A64.link.textLayout)
      (by
        rw [m.objectsEq]; exact hobj : m.link.objects[position + 1]? = some obj)
      hfn hrelocs (by decide) (by decide)
  obtain ⟨secBytes, hsecs, _, _⟩ := hfn.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hfn.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove (by simpa [MachO.linkOptions, m.preludeEq] using hobj)
      (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsecs]; rfl :
        obj.sections[0]? = some ⟨".text", .text, A64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove; obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr fn.name = some (m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol; rw [hexAddrSym] at hfatSym; cases hfatSym
  have habove : m.link.bias + m.code + 96 ≤ m.link.bias + ex.addr := by
    rw [hexAddr];
    rw [m.thunkLen, show (MachO.linkOptions opts).imports.length = 4 from rfl] at hsymAbove; omega
  refine
    ⟨m.link.bias + ex.addr, bytes, hexAddrSym, Nat.dvd_trans (by decide : 4 ∣ 16) hfat.aligned,
      habove, fun imp himp => ?_, hfat.patched, by
      simp only [userCode, List.mem_filter, decide_eq_true_eq]; exact ⟨hfat.piece, habove⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp; obtain ⟨_, hbounds, _⟩ := m.imports_bounds;
  have := (hbounds i (by omega) hi).2.2.2; omega

/-- Each loaded Mach-O import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
private theorem import_symbolAddr {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImp : i < image.imports.length := by
    have := m.imports_four.1; have := m.imports_bounds.1; omega
  obtain ⟨ex, hexFind, hexAddr, _⟩ :=
    (m.linkedImports.importEach i hiImp
        (by
          rw [← m.linkedImports.importsLength]; omega)).2.2.2.2.2
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImp, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]; simp only [Link.LoadedLink.symbolAddr, m.resolutionEq, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `opts.entry` resolves to `loaded.entry` in `m.link.symbolAddr`. -/
private theorem entry_symbolAddr : m.link.symbolAddr opts.entry = some loaded.entry := by
  obtain ⟨_, res, hresOk, _, -, ex, hexFind, -, hexEntry, -, _⟩ :=
    Linker.link_ok ⟨_, _, _, m.linkedImports.baseOk⟩
  have hres1 := m.link.resolved; rw [m.objectsEq, m.optsEq] at hres1
  have hresEq :
    Linker.resolve
        (Linker.imageLayout (Linker.importObject .aarch64 m.thunk MachO.libSystemImports :: objects)
          (MachO.linkOptions opts))
        0 (MachO.linkOptions opts).cExports
        (Linker.importObject .aarch64 m.thunk MachO.libSystemImports :: objects) =
      Linker.resolve
        (Linker.imageLayout
          (Linker.importObject (MachO.linkOptions opts).machine m.thunk
                (MachO.linkOptions opts).imports ::
              (MachO.linkOptions opts).prelude ++
            objects)
          (MachO.linkOptions opts))
        0 (MachO.linkOptions opts).cExports
        (Linker.importObject (MachO.linkOptions opts).machine m.thunk
              (MachO.linkOptions opts).imports ::
            (MachO.linkOptions opts).prelude ++
          objects) := by
    simp [MachO.linkOptions, m.preludeEq]
  rw [hresEq, hresOk] at hres1; cases hres1; dsimp only at hexFind hexEntry
  rw [show (MachO.linkOptions opts).entry = opts.entry from rfl] at hexFind; rw [m.entryEq]
  simp [Link.LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Under a Mach-O link, `Build.cAddress` equals `m.link.symbolAddr`. -/
private theorem symbolAddr_eq_cAddress {built : Link.Build} (hobjs : built.objects = objects)
    (hopts : opts = { entry := "_start", cSymbols := built.cSymbols }) (himg : built.image = image)
    (sym : String) :
    Link.Build.cAddress macosToolchain built config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  have hopts' : { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } = opts := by
    rw [hopts]; rfl
  have hresIn :
    (macosToolchain.objectFormat.resolveInputs built.objects
        { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols }) =
      (m.link.objects, m.link.opts) := by
    rw [hobjs, hopts']; simp only [macosToolchain, ObjectFormat.macho, Linker.linkImportInputs]
    have hth : Linker.thunkOf (MachO.linkOptions opts).machine = some m.thunk := by
      have := m.linkedImports.thunkIs; simpa [MachO.linkOptions] using this
    rw [show (MachO.linkOptions opts).imports.isEmpty = false from rfl, hth]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [m.objectsEq, m.optsEq]; simp only [MachO.linkOptions, m.preludeEq]; rfl
  have hsym :
    Link.symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold Link.symbolAddress Link.symbolExports Link.exportAddress; rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Linker.Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]; simp]
  have hbias :
    (if built.image.positionIndependent = true then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias
    rw [himg, m.imageEq, m.linkedImports.positionIndependent, m.configEq]
  rw [hresIn]; dsimp only; rw [hsym, hbias]; unfold Link.LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end MacosLoadedLink

/-! ## `macosLink` and Core / Flat realisation -/

/-- The link target for `arm64-macos` (`A64.macos`). -/
@[reducible, expose]
public def macosLink : Link.LinkTarget :=
  { toSelTarget := macosTarget, inhabited := (inferInstance : Inhabited Reg), name := "arm64-macos",
    textLayout := textLayout, reactorInstrs := reactorInstrs,
    rootFits := fun stub => decide (Backend.roundUp16 stub.rootBytes ≤ frameReach),
    stubStack := reactorStack, stubSteps := reactorSteps, codeLength := codeLength,
    entryCode := "A64.reactorInstrs, run on the macOS model by Millipede.A64.macosReactorRun",
    loadEnv := fun oracle loaded => (machEnv oracle loaded, loaded.imports),
    withC := fun env entries => (MachEnv.withC env.1 entries, env.2), start := startState,
    cMade := fun env addr sym sig =>
      ∃ entry, MachEnv.cEntryAt env.1 addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry }

/-- Executing `n` steps on `macosLink` preserves every placed code piece. -/
private theorem macosLink_codeKept {env : macosLink.Env} :
    ∀ (steps : Nat) {state next : macosLink.State} {code : List CodePiece},
      macosLink.stepN env steps state = some next →
        macosLink.CodeIn env (macosLink.mem state) code →
        macosLink.CodeIn env (macosLink.mem next) code
  | 0, _, _, _, hstep, hcode => (by simpa [SelTarget.stepN] using hstep : _ = _) ▸ hcode
  | steps + 1, state, next, code, hstep, hcode => by
    simp only [SelTarget.stepN, Option.bind_eq_some_iff] at hstep
    obtain ⟨mid, hmid, hrest⟩ := hstep; have kept := macos_laws.step_kept env state mid hmid
    refine
      macosLink_codeKept steps hrest fun piece hp =>
        let cp := hcode piece hp
        ⟨Link.Memory.readBytes_eq_iff.mpr fun i hi =>
            (kept.bytes _ (cp.readOnly i hi)).trans
              (Link.Memory.readBytes_eq_iff.mp cp.bytesAt i hi),
          cp.fetchable, fun i hi => by
          change (macosTarget.mem mid).writable (piece.base + i) 1 = false
          rw [(SelTarget.access_of_regions kept.regions _ _).2]; exact cp.readOnly i hi, cp.noWrap⟩

private theorem perform_appends_regions {oracle : Oracle} {world : World} {mem : Memory}
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (h : SyscallSpec.linux.perform oracle world mem args = some out) :
    world <+: out.world ∧ out.mem.regions = mem.regions := by
  cases args with
  | nil => simp [SyscallSpec.perform] at h
  | cons _ _ =>
    simp only [SyscallSpec.perform] at h; split at h <;> cases h;
    exact ⟨⟨[_], rfl⟩, by cases (SyscallSpec.linux.buffers _ _).output <;> rfl⟩

private theorem macosServiceCalls_implements {oracle : Oracle}
    {calls : CallEnv macosTarget.wordBits} {num : Nat} {sym : String}
    (hmem : (num, sym) ∈ Os.macos.serviceCalls.getD []) {world : World} {args : List (BitVec 64)}
    {mem : Memory} {out : CallOutcome 64}
    (harity : ∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity)
    (hperf : SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 num :: args) = some out) :
    macosServiceCalls oracle calls sym world args mem = some out := by
  have hsvc : macosService sym = some num := by
    simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  dsimp only [macosServiceCalls]; simp only [hsvc]; split
  · exact hperf
  · contradiction

private theorem callServiceFn_sameSetting_runs {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {setting : Lin.Setting Nat 64}
    (noClobber : ∀ loc, setting.clobbered loc = false)
    (implements :
      ∀ {num sym},
        (num, sym) ∈ table →
          ∀ {world args mem out},
            (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
              setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args) =
                some out →
              setting.calls sym world args mem = some out)
    (call : Lin.CallInputs 64) {out : Lin.Returned 64}
    (runs : fn.Runs setting call.args call.mem call.world out) :
    fn'.Runs setting call.args call.mem call.world out := by
  have stepSame :
    ∀ {s cfg}, Lin.step setting fn.code s = some cfg → Lin.step setting fn'.code s = some cfg :=
    fun {state cfg} hstep => by
    cases hfound : fn.code[state.pc]? with
    | none =>
      rw [step_none setting hfound] at hstep; cases hstep
    | some instr =>
      obtain ⟨instr', hfound', stepOk⟩ := callServiceFn_code_getElem? ok hfound
      rcases callService_ok stepOk with ⟨number, symbol, args, dstLoc, rfl, hlook, harity, rfl⟩ |
        ⟨notSys, rfl⟩
      · rw [step_syscall setting hfound] at hstep;
        obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hstep;
        obtain ⟨_, _, htab, -⟩ := List.lookup_eq_some_iff.mp hlook
        rw [step_call setting hfound',
          implements (htab ▸ List.mem_append_right _ List.mem_cons_self)
            ⟨args.length, harity, by simp [Lin.Operand.evalList]⟩
            (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf)]
        simpa [show
              (fun l =>
                  if setting.clobbered l = true then setting.junk (state.calls + 1) l
                  else state.vals l) =
                state.vals
              from funext fun l => by simp [noClobber l]] using
          hrest
      · cases instr' with
        | syscall _ _ => exact absurd rfl (notSys _ _)
        | call _ _ _ _ =>
          rw [step_call setting hfound] at hstep; rwa [step_call setting hfound']
        | frameAddr _ _ =>
          rw [step_frameAddr setting hfound] at hstep; rwa [step_frameAddr setting hfound']
        | _ =>
          simpa [Lin.step, hfound, hfound', Lin.State.jump, callServiceFn_findLabel ok] using hstep
  let rec recSteps :
    ∀ steps s c,
      Lin.runSteps setting fn.code steps (.running s) = some c →
        Lin.runSteps setting fn'.code steps (.running s) = some c
    | 0, _, _, h => by simpa [Lin.runSteps] using h
    | n + 1, s, c, h => by
      simp only [Lin.runSteps] at h ⊢
      cases hs : Lin.step setting fn.code s with
      | none =>
        rw [hs] at h; cases h
      | some nxt =>
        rw [hs] at h; rw [stepSame hs]
        cases nxt with
        | returned _ => simpa using h
        | running ns => exact recSteps n ns c h
  obtain ⟨⟨steps, hran⟩, hres⟩ := runs
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hran
  obtain ⟨es, he, inner, hs, hl⟩ := hran
  exact
    ⟨⟨steps, by
        simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        exact
          ⟨es, by
            simpa [Lin.Fn.entry, callServiceFn_dataBytes ok, callServiceFn_params ok] using he,
            inner, recSteps steps es inner hs, by simpa [callServiceFn_dataBytes ok] using hl⟩⟩,
      callServiceFn_results ok ▸ hres⟩

/-- A Flat function compiled through `Os.macos` service lowering, `A64.regConv` register
allocation, and `A64.assemble`/`patchedBytes`. -/
private structure MacosFlatCompiled (flatFn : Flat.Fn) (servicedFn : Lin.Fn Nat)
    (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement) : Prop where
  /-- Linux-numbered system calls were lowered to macOS libSystem stub calls -/
  serviced : callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- the register allocator and backend passes accepted the service-lowered function -/
  backend : Backend.runFn A64.regConv 64 servicedFn = .ok allocated
  /-- instruction selection, assembly, and patching placed its bytes into `placement.code` -/
  emitted :
    ∃ instrs asm bytes,
      macosTarget.kit.select allocated = .ok instrs ∧
        macosTarget.assemble instrs = .ok asm ∧
        placement.codeBase % macosTarget.codeAlign = 0 ∧
        macosTarget.patch placement asm = some bytes ∧ ⟨placement.codeBase, bytes⟩ ∈ placement.code

private theorem macos_allocated_runs {oracle : Oracle} {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement) (calls : CallEnv 64)
    (sp : BitVec 64) (machMem linMem : Memory) (world : World) (args : List (BitVec 64))
    (fuel : Nat) (out : Flat.Returned 64)
    (hflat :
      flatFn.run
          { env := macosServiceCalls oracle calls, oracle := oracle, syscalls := SyscallSpec.linux }
          fuel (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp) world args
          (withMachineBlock linMem machMem
            (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp)
            (macosTarget.frameOf allocated).dataBytes) =
        .returned out) :
    allocated.Runs
      { oracle := oracle, syscalls := SyscallSpec.linux, calls := macosServiceCalls oracle calls
        dataAddr := macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp
        clobbered := macosTarget.kit.conv.callClobbers, junk := fun _ _ => 0 } args
      (withMachineBlock linMem machMem (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp)
        (macosTarget.frameOf allocated).dataBytes)
      world out :=
  Backend.runFn_sound (R := Reg) (width := 64) (by decide) ⟨servicedFn, allocated, comp.backend⟩
    ⟨Linearize.setting
        { env := macosServiceCalls oracle calls, oracle := oracle, syscalls := SyscallSpec.linux }
        _,
      _, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩⟩
    ⟨args, _, world⟩ out
    (callServiceFn_sameSetting_runs comp.serviced (fun _ => rfl)
      (fun {_ _} hmem {_ _ _ _} har hperf => macosServiceCalls_implements hmem har hperf)
      ⟨args, _, world⟩ (Linearize.correct 64 ⟨_, _, ⟨args, _, world⟩⟩ flatFn fuel out hflat))

/-- Machine realisation of a compiled Flat function on `A64.macosTarget` without an instruction
step bound (used for unbounded functions calling libSystem stubs). -/
private theorem macos_flat_realises {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env} {placement : Placement}
    {calls : CallEnv 64} (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement)
    (callees :
      macosTarget.CalleesRealise env placement (macosServiceCalls (macosTarget.oracle env) calls)
        (Backend.callSyms allocated.code) allocated.hiddenCalls) :
    macosTarget.Realises env placement.code placement.codeBase
      (macosTarget.stackNeed placement allocated) allocated.hiddenResult
      (Link.flatMeaning macosLink
        { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
          syscalls := SyscallSpec.linux }
        flatFn allocated) := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  obtain ⟨fuel, out, hflat, rfl⟩ := hmean
  exact
    SelTarget.SelectCorrectWithin.selectCorrect macosTarget macos_select_within allocated instrs asm
      env placement bytes (macosServiceCalls (macosTarget.oracle env) calls) hsel hasm halign hpatch
      hpiece callees entry sp retAddr args linMem hidden out.outcome hcodeIn hentryOk hview hundef
      (hsys ▸
        ⟨fun _ _ => 0, out,
          macos_allocated_runs comp calls sp entry.mem linMem entry.world args fuel out hflat, rfl⟩)

/-- Machine realisation of a compiled Flat function on `A64.macosTarget` within `bound` machine
steps, using `Link.tickBounded_of_span`, `Lin.callBound_bounded`, and `macos_select_within`. -/
private theorem macos_flat_realises_within {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env} {placement : Placement}
    {calls : CallEnv 64} {cost : String → Option Nat} {span ticks : Nat} {callCost : String → Nat}
    {callBound : Lin.CallBound} (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement)
    (callees :
      macosTarget.CalleesWithin env placement (macosServiceCalls (macosTarget.oracle env) calls)
        cost (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound) {bound : Nat}
    (boundHolds :
      ∀ instrs : List Instr,
        macosTarget.kit.select allocated = .ok instrs →
          Link.machineBound ticks span instrs.length (macosTarget.kit.maxInstrLen allocated)
              callBound ≤
            bound) :
    macosTarget.RealisesWithin env placement.code placement.codeBase
      (macosTarget.stackNeed placement allocated) allocated.hiddenResult (some bound)
      (Link.flatMeaningWithin macosLink
        { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
          syscalls := SyscallSpec.linux }
        flatFn allocated ticks) := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded callsChecked
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  obtain ⟨fuel, out, hflat, hcostLe, rfl⟩ := hmean
  have hruns := macos_allocated_runs comp calls sp entry.mem linMem entry.world args fuel out hflat
  obtain ⟨linSteps, hLinStepsLe, hrun⟩ :=
    Link.tickBounded_of_span checked _ args _ entry.world out hruns
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hbound⟩ :=
    macos_select_within allocated instrs asm env placement bytes
      (macosServiceCalls (macosTarget.oracle env) calls) cost linSteps ticks hsel hasm halign hpatch
      hpiece callees entry sp retAddr args linMem hidden out.outcome hcodeIn hentryOk hview hundef
      (hsys ▸ ⟨fun _ _ => 0, out, hrun, hruns.2, rfl, hcostLe⟩)
  refine ⟨steps, final, hstepN, hexit, hspWithin, fun b hb => ?_⟩; cases hb
  exact
    Nat.le_trans
      (Link.steps_le_machineBound
        (hbound callCost potential callBound.perTick 0 costsLe hCallsBounded)
        (Nat.le_trans hLinStepsLe (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcostLe 1)))
        (Nat.le_refl _) hPot0 rfl)
      (boundHolds instrs hsel)

/-- A Core function compiled to a placed AArch64 macOS binary through `Lower.lowerFn`,
`Backend.callServiceFn`, and `Backend.runFn`. -/
private structure MacosCoreCompiled (core : Core.Ctx) (f : Core.Fn) (flatFn : Flat.Fn)
    (servicedFn : Lin.Fn Nat) (allocated : Lin.Fn (Lin.Loc Reg)) (env : macosTarget.Env)
    (placement : Placement) (calls : CallEnv 64) : Prop where
  /-- `lower` accepts the function -/
  lowered : Lower.lowerFn .w64 f = .ok flatFn
  /-- the macOS backend stages accept it and its bytes are placed -/
  compiled : MacosFlatCompiled flatFn servicedFn allocated placement
  /-- the premises of `Lower.Statement` hold at every aligned entry -/
  premises :
    ∀ sp : BitVec 64,
      (sp.toNat + macosLink.retBytes) % 16 = 0 →
        macosLink.stackNeed placement allocated ≤ sp.toNat →
        sp.toNat + macosLink.retBytes < 2 ^ 64 →
        Lower.Premises .w64 core
          (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls)) f flatFn
          (macosLink.dataAddrAt (macosLink.frameOf allocated) sp)
          (Link.callStack macosLink sp (macosLink.stackNeed placement allocated))

private theorem macos_hiddenResult_eq {f : Core.Fn} {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (lowered : Lower.lowerFn .w64 f = .ok flatFn)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement) :
    allocated.hiddenResult = Lower.Convention.hiddenOf .w64 f.sig := by
  rw [(Link.runFn_hidden comp.backend).1, callServiceFn_hiddenResult comp.serviced];
  exact (Link.lowerFn_hidden lowered).1

/-- Lift `Lower.statement` and machine realisation of a compiled Flat function to
`Link.RealisesCoreAt` on `macosLink`. -/
private theorem macos_core_realises_of_flat {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : List Core.Val → Option Nat}
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (machine :
      ∀ (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec macosLink.width.bits)
        (args : List (BitVec macosLink.width.bits)) (linMem : Memory) (hidden : Nat → Bool)
        (out : CallOutcome macosLink.width.bits) (fuel flatCost : Nat),
        macosLink.CodeIn env (macosLink.mem entry) placement.code →
          macosLink.EntryOk placement.codeBase allocated.hiddenResult args retAddr
            (macosLink.stackNeed placement allocated) entry sp →
          MemView linMem (macosLink.mem entry)
            (fun a =>
              hidden a ||
                inRange (sp.toNat + macosLink.retBytes - macosLink.stackNeed placement allocated)
                  (macosLink.stackNeed placement allocated) a) →
          (∀ addr, macosLink.undef entry addr = false) →
          flatFn.run (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls))
              fuel (macosLink.dataAddrAt (macosTarget.frameOf allocated) sp) (macosLink.world entry)
              args
              (withMachineBlock linMem (macosLink.mem entry)
                (macosLink.dataAddrAt (macosTarget.frameOf allocated) sp)
                (macosLink.frameOf allocated).dataBytes) =
            .returned { outcome := out, cost := flatCost } →
          flatCost ≤ Lower.tickBoundAt .w64 f flatFn vals →
          ∃ steps final,
            macosLink.stepN env steps entry = some final ∧
              (macosLink.ExitOk entry sp retAddr (macosLink.stackNeed placement allocated) hidden
                  out final ∨
                macosLink.ExitedEarly out final) ∧
              macosLink.SpWithin env entry steps
                (sp.toNat + macosLink.retBytes - macosLink.stackNeed placement allocated)
                (sp.toNat + macosLink.retBytes) ∧
              ∀ bound, cost vals = some bound → steps ≤ bound) :
    Link.RealisesCoreAt macosLink rfl env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) cost f.sig (Core.Fn.meaning core f) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  let need := macosLink.stackNeed placement allocated; let frame := macosLink.frameOf allocated;
  let dataAddr := macosLink.dataAddrAt frame sp
  let flatMem := withMachineBlock linMem (macosLink.mem entry) dataAddr frame.dataBytes
  have hdataBytesEq : flatFn.dataBytes = frame.dataBytes := by
    change flatFn.dataBytes = allocated.dataBytes;
    rw [(Link.runFn_keeps compiled.compiled.backend).2,
      callServiceFn_dataBytes compiled.compiled.serviced];
    rfl
  have notStack :
    ∀ addr, linMem.readable addr 1 = true → Link.callStack macosLink sp need addr = false :=
    fun addr r => (Bool.or_eq_false_iff.mp (view.readable addr r).2).2
  have outside :
    ∀ addr,
      Link.callStack macosLink sp need addr = false → flatMem.bytes addr = linMem.bytes addr :=
    fun addr notFree => by
    have notBlock : ¬(dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨a, b⟩ => by
      have hT :=
        Link.dataBlock_in_callStack (Link.stackBytes_le_stackNeed macosLink _ allocated)
          entryOk.stackRoom.1 a (hdataBytesEq ▸ b)
      rw [hT] at notFree; cases notFree
    simp [flatMem, withMachineBlock, notBlock]
  have agree : Link.AgreeAccessible linMem flatMem :=
    { regions := rfl, bytes := fun a r => outside a (notStack a r) }
  have sameView := agree.callView macosLink.width f.sig conv vals (args.map BitVec.toNat)
  have noRegion :
    ∀ addr,
      Link.callStack macosLink sp need addr = true →
        (flatMem.regions.any (·.contains addr)) = false :=
    fun addr free => by
    cases hcov : flatMem.regions.any (·.contains addr) with
    | false => rfl
    | true =>
      have hF :=
        notStack addr
          (by
            rw [Link.Memory.readable_one]; exact hcov)
      rw [free] at hF; cases hF
  obtain ⟨out, ⟨fuel, flatCost, ran, flatCostLe⟩, outRepresents⟩ :=
    Lower.statement macosLink.width core
      (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls)) f flatFn
      dataAddr (Link.callStack macosLink sp need) compiled.lowered
      (compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap) conv convOk vals
      (macosLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by
        rw [congrArg (·.represents) sameView]; exact represents)
      noRegion coreReturns
  erw [Link.map_ofNat_toNat args] at ran
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hcost⟩ :=
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn
      (macos_hiddenResult_eq compiled.lowered compiled.compiled ▸ entryOk) view defined ran
      flatCostLe
  exact
    ⟨out, steps, final,
      Link.Represents.of_agree (mem := linMem) (mem' := flatMem) rfl outside
        (by
          rw [← congrArg (·.spans) sameView]; exact outRepresents),
      hstepN, hexit, hspWithin, hcost⟩

/-- `Link.RealisesCore` for a compiled Core function without a step bound. -/
private theorem macos_core_realises {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees :
      macosTarget.CalleesRealise env placement (macosServiceCalls (macosTarget.oracle env) calls)
        (Backend.callSyms allocated.code) allocated.hiddenCalls) :
    Link.RealisesCore macosLink rfl env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) none f.sig (Core.Fn.meaning core f) :=
  macos_core_realises_of_flat compiled
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran _ =>
    let ⟨steps, final, hstepN, hexit, hspWithin⟩ :=
      macos_flat_realises hsys compiled.compiled callees entry sp retAddr args linMem hidden out
        codeIn entryOk view defined
        ⟨fuel, { outcome := out, cost := flatCost }, by simpa only [Link.flatCtx, hsys] using ran,
          rfl⟩
    ⟨steps, final, hstepN, hexit, hspWithin, fun _ h => by cases h⟩

/-- `Link.RealisesCoreAt` for a compiled Core function within a bound in `vals`. -/
private theorem macos_core_realises_within {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : String → Option Nat} {span : Nat}
    {bound : List Core.Val → Nat} {callCost : String → Nat} {callBound : Lin.CallBound}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees :
      macosTarget.CalleesWithin env placement (macosServiceCalls (macosTarget.oracle env) calls)
        cost (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound)
    (boundHolds :
      ∀ vals (instrs : List Instr),
        macosTarget.kit.select allocated = .ok instrs →
          Link.machineBound (Lower.tickBoundAt .w64 f flatFn vals) span instrs.length
              (macosTarget.kit.maxInstrLen allocated) callBound ≤
            bound vals) :
    Link.RealisesCoreAt macosLink rfl env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) (fun vals => some (bound vals)) f.sig
      (Core.Fn.meaning core f) :=
  macos_core_realises_of_flat compiled
    fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran
      flatCostLe =>
    macos_flat_realises_within hsys compiled.compiled callees checked costsLe callsChecked
      (boundHolds vals) entry sp retAddr args linMem hidden out codeIn entryOk view defined
      ⟨fuel, { outcome := out, cost := flatCost }, by simpa only [Link.flatCtx, hsys] using ran,
        flatCostLe, rfl⟩

/-! ## Separate compilation and program realisation on Mach-O -/

/-- The `Link.ProgramCode` view of a Mach-O linked `HeadlineRun`: symbols resolve through
`m.link.symbolAddr` (matching `MachO.load`), executable code is `m.userCode`, and declarations come
from `CompiledUnit.exports run.units` defaulting external/service stack allowances to
`Driver.cStack`. -/
private def macosProgram (run : Link.HeadlineRun) {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded) : Link.ProgramCode macosLink
    where
  hbits := rfl
  env := run.env macosLink; code := m.userCode; symbolAddr := m.link.symbolAddr
  symbolStack sym :=
    ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack
  symbolCost sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.bound);
  symbolSized sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  sigs sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig);
  core := run.meaning run.oracle

private theorem decl_find?_of_nodup {decls : List Core.Decl} (nodup : (decls.map (·.name)).Nodup)
    {d : Core.Decl} (hmem : d ∈ decls) : Core.Decl.find? decls d.name = some d := by
  cases hf : Core.Decl.find? decls d.name with
  | none => exact absurd (beq_self_eq_true d.name) (List.find?_eq_none.mp hf d hmem)
  | some d' =>
    exact
      congrArg some
        (Link.eq_of_key nodup (List.mem_of_find?_eq_some hf) hmem
          (by simpa [Core.Decl.find?] using List.find?_some hf))

private theorem canonicalCalls_keepsRegions {core : Core.Env} {sigs : String → Option Core.Sig}
    {sym : String} {world : World} {args : List (BitVec 64)} {mem : Memory}
    {outcome : CallOutcome 64}
    (hcall : Link.canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    outcome.mem.regions = mem.regions :=
  Link.canonicalCalls_keepsRegions hcall

private theorem macosServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv macosTarget.wordBits}
    {sym : String} (notSvc : macosService sym = none) :
    macosServiceCalls oracle calls sym = calls sym := by
  funext _ _ _; simp [macosServiceCalls, notSvc]

private theorem macosService_import_exists {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : MacosLoadedLink objects opts image config loaded) {sym : String}
    (hsym : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) :
    ∃ imp ∈ loaded.imports,
      imp.symbol = sym ∧
        m.link.symbolAddr sym = some imp.entry ∧
        imp.entry < m.link.bias + m.code + 96 ∧ ∃ num, macosService imp.symbol = some num := by
  simp only [Os.macos, Option.getD_some, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hsym
  obtain ⟨p, hp, rfl⟩ := hsym; obtain ⟨_, hEach, -⟩ := m.imports_bounds
  have mk :
    ∀ (i num : Nat) (hi : i < loaded.imports.length),
      loaded.imports[i].symbol = MachO.libSystemImports[i].symbol →
        macosService MachO.libSystemImports[i].symbol = some num →
        ∃ imp ∈ loaded.imports,
          imp.symbol = MachO.libSystemImports[i].symbol ∧
            m.link.symbolAddr _ = some imp.entry ∧
            imp.entry < m.link.bias + m.code + 96 ∧ ∃ num, macosService imp.symbol = some num :=
    fun i num hi heq hsv =>
    ⟨loaded.imports[i], List.getElem_mem hi, heq, heq ▸ m.import_symbolAddr (List.getElem_mem hi),
      by
      have := (hEach i (by omega) hi).2.2.2; omega, num, heq ▸ hsv⟩
  rcases hp with rfl | rfl | rfl | rfl
  · exact mk 0 0 (by omega) (hEach 0 (by omega) (by omega)).1 rfl
  · exact mk 1 1 (by omega) (hEach 1 (by omega) (by omega)).1 rfl
  · exact mk 2 60 (by omega) (hEach 2 (by omega) (by omega)).1 rfl
  · exact mk 3 231 (by omega) (hEach 3 (by omega) (by omega)).1 rfl

private theorem svc_mem_of_some {sym : String} {num : Nat} (h : macosService sym = some num) :
    sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := by
  simp only [macosService, Option.map_eq_some_iff] at h; obtain ⟨⟨_, s⟩, hf, rfl⟩ := h;
  exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

private theorem not_macosService_of_above96 {objects opts image config loaded}
    (m : MacosLoadedLink objects opts image config loaded) {sym : String} {addr : Nat}
    (haddr : m.link.symbolAddr sym = some addr) (habove : m.link.bias + m.code + 96 ≤ addr) :
    macosService sym = none := by
  cases hs : macosService sym with
  | none => rfl
  | some _ =>
    obtain ⟨imp, _, _, hia, hlt, -⟩ := macosService_import_exists m (svc_mem_of_some hs);
    rw [hia, Option.some.injEq] at haddr; omega

private theorem not_macosService_of_cCall {objects opts image config loaded}
    (m : MacosLoadedLink objects opts image config loaded) {env : macosTarget.Env}
    (himpNoC : ∀ imp ∈ loaded.imports, macosTarget.cCall env imp.entry = none) {sym : String}
    {addr : Nat} {meaning} (haddr : m.link.symbolAddr sym = some addr)
    (hcCall : macosTarget.cCall env addr = some meaning) : macosService sym = none := by
  cases hs : macosService sym with
  | none => rfl
  | some _ =>
    obtain ⟨imp, himp, _, hia, -⟩ := macosService_import_exists m (svc_mem_of_some hs);
    rw [hia, Option.some.injEq] at haddr; rw [← haddr, himpNoC imp himp] at hcCall; cases hcCall

private theorem svc_contra {objects opts image config loaded}
    (m : MacosLoadedLink objects opts image config loaded) {sym : String} {addr : Nat}
    (haddr : m.link.symbolAddr sym = some addr) (habove : m.link.bias + m.code + 96 ≤ addr)
    (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) : False := by
  obtain ⟨_, _, hs, _, _, _, hn⟩ := macosService_import_exists m hsvc;
  rw [hs, not_macosService_of_above96 m haddr habove] at hn; cases hn

private theorem svc_c_contra {objects opts image config loaded}
    (m : MacosLoadedLink objects opts image config loaded) {env : macosTarget.Env}
    (himpNoC : ∀ imp ∈ loaded.imports, macosTarget.cCall env imp.entry = none) {sym : String}
    {addr : Nat} {meaning} (haddr : m.link.symbolAddr sym = some addr)
    (hcCall : macosTarget.cCall env addr = some meaning)
    (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) : False := by
  obtain ⟨_, _, hs, _, _, _, hn⟩ := macosService_import_exists m hsvc;
  rw [hs, not_macosService_of_cCall m himpNoC haddr hcCall] at hn; cases hn

private theorem macos_allocated_of_compileUnitParts {imports : List Core.Decl}
    {module : Core.Module} {parts : Driver.UnitParts macosToolchain}
    (partsOk : Driver.compileUnitParts macosToolchain imports module = .ok parts) :
    ∃ flatModule servicedModule,
      Lower.lower .w64 parts.rewritten = .ok flatModule ∧
        Driver.checkDataAlign flatModule = .ok () ∧
        callServices Os.macos (linearize flatModule) = .ok servicedModule ∧
        Backend.run A64.regConv 64 servicedModule = .ok parts.allocated := by
  obtain ⟨flatModule, hlower, halign, halloc⟩ := (Driver.compileUnitParts_facts partsOk).lowered
  change
    (do
        let mid ← callServices Os.macos (linearize flatModule);
        Backend.run A64.regConv 64 mid) =
      .ok parts.allocated at halloc
  cases hserv : callServices Os.macos (linearize flatModule) with
  | error _ => simp [hserv, Bind.bind, Except.bind] at halloc
  | ok servicedModule =>
    simp only [hserv, Bind.bind, Except.bind] at halloc;
    exact ⟨flatModule, servicedModule, hlower, halign, hserv, halloc⟩

private theorem step_decl_in_exports {units : List CompiledUnit} {steps : List Link.CompileStep}
    {stepIdx : Nat} {step : Link.CompileStep} (hunitsEq : units = steps.map (·.unit))
    (hcompiles : Link.Steps macosToolchain units steps) (hstepAt : steps[stepIdx]? = some step)
    {decl : Core.Decl} (hmem : decl ∈ step.unit.interface.exports ++ step.known) :
    decl ∈ CompiledUnit.exports units := by
  have hafter := hcompiles.compile stepIdx step hstepAt; rw [hunitsEq]
  rcases List.mem_append.mp hmem with hexp | hknown
  · exact List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem (List.mem_of_getElem? hstepAt), hexp⟩
  · obtain ⟨u, hu, hdu⟩ := List.mem_flatMap.mp (hafter.imports decl hknown)
    obtain ⟨s, hs, hsu⟩ := List.mem_map.mp hu;
    exact List.mem_flatMap.mpr ⟨u, List.mem_map.mpr ⟨s, List.mem_of_mem_take hs, hsu⟩, hdu⟩

private theorem decl_find?_none {l : List Core.Decl} {sym : String} (h : sym ∉ l.map (·.name)) :
    Core.Decl.find? l sym = none :=
  List.find?_eq_none.mpr fun d hd hn =>
    h ((by simpa using hn : d.name = sym) ▸ List.mem_map_of_mem hd)

private structure MacosProgCtx (run : Link.HeadlineRun) where
  {objects : List Obj.Object}
  {opts : Linker.LinkOptions}
  {image : Obj.Image}
  m : MacosLoadedLink objects opts image run.config run.loaded
  {steps : List Link.CompileStep}
  compiles : Link.Steps macosToolchain run.units steps
  stepsMean : Link.StepsMean .w64 run.meaning steps
  nodup : (Link.declaredSymbols run.units).Nodup
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object
  userSym :
    ∀ (decl : Core.Decl),
      decl ∈ CompiledUnit.exports run.units →
        decl.generic = none →
        ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr
  noCUser :
    ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr,
        addr < 2 ^ 64 →
          m.link.symbolAddr sym = some addr → macosTarget.cCall (run.env macosLink) addr = none
  impNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none
  notDeclOfCImp :
    ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports → sym ∉ Link.declaredSymbols run.units
  extCFn :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step →
        ∀ {parts : Driver.UnitParts macosToolchain},
          Driver.compileUnitParts macosToolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body → (macosProgram run m).CFn sym sig
  genMeta :
    ∀ (d : Core.Decl),
      d ∈ CompiledUnit.exports run.units →
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const

private theorem svc_not_plain {run : Link.HeadlineRun} (ctx : MacosProgCtx run) {d : Core.Decl}
    {sym : String} (hmem : d ∈ CompiledUnit.exports run.units) (hn : d.name = sym)
    (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) : d.generic ≠ none := fun hg =>
  let ⟨_, ha', hab⟩ := ctx.userSym d hmem hg;
  svc_contra ctx.m (hn ▸ ha') hab hsvc

private theorem declareFns_generic_meta (toolchain : Toolchain)
    (scope : Driver.DeclScope toolchain) :
    ∀ (fns : List Core.Fn) (acc : Driver.KnownDecls) {decls : List Core.Decl},
      Driver.declareFns toolchain scope acc fns = .ok decls →
        (∀ d ∈ decls, d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const) ∧
          (∀ (k : Nat) (fn : Core.Fn) (d : Core.Decl),
            fns[k]? = some fn → decls[k]? = some d → fn.params.isEmpty = true → d.generic = none)
  | [], _, _, ok => by
    simp only [Driver.declareFns, Except.ok.injEq] at ok; subst ok;
    exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by simp at h)⟩
  | fn :: rest, acc, _, ok => by
    have stageOk {α : Type} {lbl : String} {x : Except String α} {v : α}
      (h : Driver.stage lbl x = .ok v) : x = .ok v := by
      cases x with
      | error _ => simp [Driver.stage] at h
      | ok _ => simpa [Driver.stage] using h
    have hOwnGen : ∀ {acc' fn' d}, Driver.declare toolchain acc' fn' = .ok d → d.generic = none :=
      fun h => by
      simp only [Driver.declare, bind, Except.bind, pure, Except.pure] at h; split at h <;> cases h
      rfl
    have hGenMeta :
      ∀ {acc' reqs fn' d},
        Driver.declareGeneric toolchain acc' reqs fn' = .ok d →
          d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const :=
      fun h => by
      unfold Driver.declareGeneric at h
      simp only [pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
      split at h; · cases h
      split at h
      · rw [Bytes.bind_eq_ok] at h; obtain ⟨_, -, hv⟩ := h; simp only [Except.ok.injEq] at hv
        exact hv ▸ ⟨rfl, rfl, Nat.one_le_two_pow⟩
      · simp [Bind.bind, Except.bind] at h
    by_cases hconc : fn.params.isEmpty = true
    · simp only [Driver.declareFns, hconc, ↓reduceIte, bind, Except.bind] at ok
      split at ok; · cases ok
      split at ok; · cases ok
      rename_i declOk; split at ok; · cases ok
      rename_i restOk; simp only [pure, Except.pure, Except.ok.injEq] at ok; subst ok
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine
        ⟨fun d mem hgen =>
          (List.mem_cons.mp mem).elim (fun h => absurd (h ▸ hOwnGen (stageOk declOk)) hgen)
            (ih.1 d · hgen),
          fun k f d fk dk hp => by
          cases k with
          | zero =>
            cases fk; cases dk; exact hOwnGen (stageOk declOk)
          | succ k' => exact ih.2 k' f d fk dk hp⟩
    · simp only [Driver.declareFns, hconc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
      split at ok; · cases ok
      rename_i declOk; split at ok; · cases ok
      split at ok; · cases ok
      rename_i restOk; simp only [pure, Except.pure, Except.ok.injEq] at ok; subst ok
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine
        ⟨fun d mem hgen =>
          (List.mem_cons.mp mem).elim (fun h => h ▸ hGenMeta (stageOk declOk)) (ih.1 d · hgen),
          fun k f d fk dk hp => by
          cases k with
          | zero =>
            cases fk; exact absurd hp hconc
          | succ k' => exact ih.2 k' f d fk dk hp⟩

private theorem compileStep_generic_meta {toolchain : Toolchain} {units : List CompiledUnit}
    {step : Link.CompileStep} (compiles : Link.CompileStep.Compiles toolchain units step) :
    (∀ d ∈ step.unit.interface.exports,
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const) ∧
      (∀ (k : Nat) (fn : Core.Fn) (d : Core.Decl),
        step.module.fns[k]? = some fn →
          step.unit.interface.exports[k]? = some d →
          fn.params.isEmpty = true → d.generic = none) := by
  cases compiles with
  | module _ _ hcu =>
    unfold Driver.compileUnit at hcu; dsimp only [bind, Except.bind, pure, Except.pure] at hcu
    cases hp : Driver.compileUnitParts toolchain step.imports step.module <;> (try simp [hp] at hcu)
    rename_i parts
    cases hi : Driver.importedInstances toolchain.width step.imports step.module.instances <;>
      (try simp [hi] at hcu)
    rename_i insts
    cases hd :
        Driver.declareFns toolchain { parts, imports := step.imports, module := step.module }
          { exports := [], instances := insts } step.module.fns <;>
      (try simp [hd] at hcu)
    rename_i decls
    cases hchk : Driver.checkDefines parts.object decls <;> simp [hchk] at hcu
    rw [← hcu]; exact declareFns_generic_meta toolchain _ _ _ hd
  | inst owner request _ _ _ _ _ _
    hinst =>
    have hnone : ∀ decl ∈ step.unit.interface.exports, decl.generic = none := by
      unfold Driver.compileInstance at hinst
      dsimp only [bind, Except.bind, pure, Except.pure, Driver.stage, throw, throwThe,
        MonadExcept.throw, MonadExceptOf.throw] at hinst
      cases h1 : Core.Decl.find? owner.interface.exports request.generic with
      | none => simp [h1] at hinst
      | some decl =>
        cases h2 : owner.generics.find? (·.name == request.generic) with
        | none => simp [h1, h2] at hinst
        | some _ =>
          simp only [h1, h2] at hinst; split at hinst <;> try cases hinst
          cases hpr : Core.Decl.instantiate toolchain.width decl request.args with
          | error _ => simp [hpr] at hinst
          | ok
            promised =>
            have hPromGen : promised.generic = none := by
              unfold Core.Decl.instantiate at hpr
              simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
                MonadExceptOf.throw] at hpr
              repeat' (split at hpr <;> try cases hpr)
              rfl
            simp only [hpr] at hinst
            repeat' (split at hinst <;> try cases hinst)
            intro d hd; rw [← congrArg (·.interface.exports) (Except.ok.inj hinst)] at hd
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; exact hd ▸ hPromGen
    exact
      ⟨fun d hd hgen => absurd (hnone d hd) hgen, fun _ _ d _ hd _ =>
        hnone d (List.mem_of_getElem? hd)⟩

private structure MacosFn {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  {stepIdx : Nat}
  {index : Nat}
  {step : Link.CompileStep}
  {parts : Driver.UnitParts macosToolchain}
  stepAt : ctx.steps[stepIdx]? = some step
  stepFacts : Link.StepFacts macosToolchain step parts
  concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true
  nodupModule : (step.module.fns.map (·.name)).Nodup
  src : Core.Fn
  fn : Driver.CompiledFn macosToolchain
  own : Core.Decl
  decl : Core.Decl
  flatFn : Flat.Fn
  servicedFn : Lin.Fn Nat
  addr : Nat
  found : step.module.fns[index]? = some src
  compiled : Driver.compiledFn macosToolchain parts src = .ok fn
  exported : step.unit.interface.exports[index]? = some decl
  declared :
    Driver.declare macosToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  covers : Driver.DeclCovers own decl
  core : fn.core = Link.inlinedAt step.imports step.module.fns index src
  placed : (macosProgram run ctx.m).symbolAddr src.name = some addr
  noCEntry : macosLink.cCall (macosProgram run ctx.m).env addr = none
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  flatCompiled :
    MacosFlatCompiled flatFn servicedFn fn.allocated ((macosProgram run ctx.m).placementAt addr)
  dataAligned :
    ∀ sp : BitVec 64,
      (sp.toNat + macosLink.retBytes) % 16 = 0 →
        macosLink.dataAddrAt (macosLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  dataFits : flatFn.dataBytes ≤ (macosLink.frameOf fn.allocated).dataBytes
  genExport :
    ∀ {k : Nat} {f : Core.Fn} {d : Core.Decl},
      step.module.fns[k]? = some f →
        step.unit.interface.exports[k]? = some d → f.params.isEmpty = true → d.generic = none

private def MacosFn.known {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    List Core.Decl :=
  fn.step.unit.interface.exports.take fn.index ++ fn.step.known

private def MacosFn.sourceCalls {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) : List String :=
  fn.fn.core.body.callees ++
    (fn.src.body.callees ++
      (Inline.callees (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src).flatMap
        (·.body.callees))

private theorem MacosFn.known_mem {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) {d : Core.Decl} (hd : d ∈ fn.known) :
    d ∈ fn.step.unit.interface.exports ++ fn.step.known :=
  (List.mem_append.mp hd).elim (fun ht => List.mem_append_left _ (List.mem_of_mem_take ht))
    (List.mem_append_right _)

private theorem MacosFn.rewritten {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    fn.parts.rewritten.fns = Link.inlined fn.step.imports fn.step.module.fns := by
  rw [fn.stepFacts.facts.rewritten];
  simp only [Inline.module, Driver.concreteModule, Link.inlined,
    List.filter_eq_self.mpr fn.concrete];
  rfl

private theorem MacosFn.coreMem {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) : fn.fn.core ∈ fn.parts.rewritten.fns :=
  List.mem_of_getElem? (i := fn.index)
    (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

private theorem MacosFn.recheck {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    Driver.checkFnCalls
        ⟨fn.step.known, fn.parts.rewritten, fn.parts.rewritten.fns.take fn.index, []⟩ fn.fn.core =
      .ok () := by
  have calls := fn.stepFacts.facts.recheckedCalls fn.step.instances fn.stepFacts.instances
  have own : Driver.ownInstances fn.step.imports fn.step.module = [] :=
    List.filterMap_eq_nil_iff.mpr fun request _ => by
      split
      · rename_i defined; obtain ⟨g, gMember, named⟩ := List.any_eq_true.mp defined
        cases found : fn.step.module.fns.find? (·.name == request.generic) with
        | none =>
          simp at found; exact absurd gMember (found g · |>.elim (by simpa using named))
        | some f =>
          simp [Driver.instanceSig, found,
            List.isEmpty_iff.mp (fn.concrete f (List.mem_of_find?_eq_some found))]
      · rfl
  rw [own] at calls
  have hconcr : ∀ g ∈ fn.parts.rewritten.fns, g.params.isEmpty = true := fun g member => by
    rw [fn.rewritten] at member; obtain ⟨index', found⟩ := List.getElem?_of_mem member;
    simp only [Link.inlined, List.getElem?_mapIdx] at found
    cases srcFound : fn.step.module.fns[index']? with
    | none => simp [srcFound] at found
    | some s =>
      simp only [srcFound, Option.map_some, Option.some.injEq] at found;
      exact found ▸ fn.concrete s (List.mem_of_getElem? srcFound)
  simpa [Link.CompileStep.known] using
    Driver.checkFnsCalls_at hconcr calls fn.index fn.fn.core
      (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

private theorem MacosFn.declMeta {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) {d : Core.Decl} (hd : d ∈ fn.step.unit.interface.exports ++ fn.step.known) :
    (macosProgram run ctx.m).sigs d.name = some d.sig ∧
      (macosProgram run ctx.m).symbolStack d.name = d.stack ∧
      (macosProgram run ctx.m).symbolCost d.name = d.bound ∧
      (macosProgram run ctx.m).symbolSized d.name = d.sizeCost := by
  simp [macosProgram,
    decl_find?_of_nodup ctx.nodup
        (step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt hd)]

private theorem MacosFn.declFacts {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    (macosProgram run ctx.m).sigs fn.src.name = some fn.src.sig ∧
      (macosProgram run ctx.m).symbolStack fn.src.name = fn.decl.stack ∧
      (macosProgram run ctx.m).symbolCost fn.src.name = fn.decl.bound ∧
      (macosProgram run ctx.m).symbolSized fn.src.name = fn.decl.sizeCost := by
  obtain ⟨named, signed, -⟩ := Driver.declare_name fn.declared
  have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? fn.exported))
  rw [fn.covers.name, named,
    show fn.fn.core.name = fn.src.name by
      rw [fn.core]; rfl] at d
  exact
    ⟨by
      have := d.1; rwa [fn.covers.sig, signed, fn.core] at this, d.2⟩

private theorem MacosFn.knownDecl {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) {sym : String} {d : Core.Decl}
    (hfk : Core.Decl.find? fn.known sym = some d) :
    d.name = sym ∧
      (macosProgram run ctx.m).symbolStack sym = d.stack ∧
      (macosProgram run ctx.m).symbolCost sym = d.bound ∧
      (macosProgram run ctx.m).symbolSized sym = d.sizeCost := by
  have hn : d.name = sym := by simpa using List.find?_some hfk
  have d' := fn.declMeta (fn.known_mem (List.mem_of_find?_eq_some hfk)); rw [hn] at d';
  exact ⟨hn, d'.2⟩

private theorem MacosFn.rewrittenSig {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    ∀ g ∈ fn.parts.rewritten.fns, (macosProgram run ctx.m).sigs g.name = some g.sig := fun g mem =>
  by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem;
  rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx] at hj
  cases srcFound : fn.step.module.fns[j]? with
  | none => simp [srcFound] at hj
  | some s =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at hj; subst hj
    obtain ⟨fnj, _, _, fnjOk, expj, decljOk, covj⟩ :=
      fn.stepFacts.declared j s srcFound (fn.concrete s (List.mem_of_getElem? srcFound))
    have rewAt :
      fn.parts.rewritten.fns[j]? =
        some (Link.inlinedAt fn.step.imports fn.step.module.fns j s) := by
      simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, srcFound]
    have hcore :=
      Link.find?_key
        (by
          rw [fn.rewritten, Link.inlined_names]; exact fn.nodupModule)
        (List.mem_of_getElem? rewAt) (test := (·.name == s.name))
        (fun _ => by simp [Link.inlinedAt])
    rw [(Driver.compiledFn_facts fnjOk).core] at hcore
    obtain ⟨named, signed, -⟩ := Driver.declare_name decljOk
    have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? expj))
    rw [covj.name, covj.sig, named, signed, Option.some.inj hcore] at d; exact d.1

private theorem MacosFn.callSigs {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body → (macosProgram run ctx.m).sigs sym = some sig :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem;
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, signed, -⟩
  · obtain ⟨g, early, named, signed⟩ := Link.lookup_fns own;
    have := fn.rewrittenSig g (List.mem_of_mem_take early); rwa [named, signed] at this
  · have := (fn.declMeta (List.mem_append_right _ (List.mem_of_find?_eq_some found))).1;
    rwa [(by simpa using List.find?_some found : d.name = sym), signed] at this

private theorem MacosFn.declMem {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        ∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem;
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, found, -, hgen⟩
  · obtain ⟨g, early, named, -⟩ := Link.lookup_fns own;
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp early
    have hlenRw : fn.parts.rewritten.fns.length = fn.step.module.fns.length := by
      simp [fn.rewritten, Link.inlined]
    have hlenExp : fn.step.unit.interface.exports.length = fn.step.module.fns.length := by
      have := congrArg List.length fn.stepFacts.names; simp at this; exact this
    have hkFns : k < fn.step.module.fns.length := by
      simp only [List.length_take] at hk; omega
    have hgAt : fn.parts.rewritten.fns[k]? = some g := by
      rw [List.getElem?_eq_getElem (by omega), ←
        List.getElem_take (xs := fn.parts.rewritten.fns) (i := k) (j := fn.index) (h := hk), hgk]
    have hgn : g.name = fn.step.module.fns[k].name := by
      rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx, List.getElem?_eq_getElem hkFns] at hgAt
      simpa [Link.inlinedAt] using congrArg (·.name) (Option.some.inj hgAt).symm
    have hdn : fn.step.unit.interface.exports[k].name = fn.step.module.fns[k].name := by
      have h := congrArg (·[k]?) fn.stepFacts.names
      simp [List.getElem?_eq_getElem (hlenExp ▸ hkFns), List.getElem?_eq_getElem hkFns] at h
      exact h
    exact
      ⟨fn.step.unit.interface.exports[k],
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (List.mem_append_left _ (List.getElem_mem (hlenExp ▸ hkFns))),
        by rw [hdn, ← hgn, named],
        fn.genExport (List.getElem?_eq_getElem hkFns) (List.getElem?_eq_getElem (hlenExp ▸ hkFns))
          (fn.concrete _ (List.getElem_mem hkFns))⟩
  · exact
      ⟨d,
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (List.mem_append_right _ (List.mem_of_find?_eq_some found)),
        by simpa using List.find?_some found, hgen⟩

private theorem MacosFn.codeCalls {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      sym ∈ fn.fn.core.body.callees ∨
        sym ∈ (Lower.externSites fn.fn.core.body).map (·.1) ∨
        sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd :=
  Link.checkCodeCalls_os (Driver.compiledFn_facts fn.compiled).calls

private theorem MacosFn.stackLe {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    macosLink.stackNeed ((macosProgram run ctx.m).placementAt fn.addr) fn.fn.allocated ≤
      (macosProgram run ctx.m).symbolStack fn.src.name := by
  let program := macosProgram run ctx.m
  have hFold :
    ∀ l : List String,
      (∀ sym ∈ l,
          (program.placementAt fn.addr).symbolStack sym ≤
            ((Core.Decl.find? fn.known sym).map (·.stack)).getD Driver.cStack) →
        List.foldr max 0 (l.map (program.placementAt fn.addr).symbolStack) ≤
          List.foldr max 0
            (l.map fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack) := by
    intro l
    induction l with
    | nil => simp
    | cons s r ih =>
      intro hl; simp only [List.map_cons, List.foldr_cons]
      exact
        Nat.max_le.mpr
          ⟨Nat.le_trans (hl s List.mem_cons_self) (Nat.le_max_left _ _),
            Nat.le_trans (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (Nat.le_max_right _ _)⟩
  refine
    Nat.le_trans
      (Nat.le_of_eq
        (Link.stackNeed_callSyms macosLink (program.placementAt fn.addr) fn.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_left (hFold _ fun sym mem => ?_) _)
        (Nat.le_trans (Nat.le_of_eq (Link.declare_stack fn.declared).symm)
          (Nat.le_trans fn.covers.stack (Nat.le_of_eq fn.declFacts.2.1.symm))))
  cases hfk : Core.Decl.find? fn.known sym with
  | some _ => simpa [hfk, MacosFn.known] using Nat.le_of_eq (fn.knownDecl hfk).2.1
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rcases fn.codeCalls sym mem with called | extern | svc
    · have hdef : ∃ d ∈ fn.known, d.name = sym := by
        rcases Driver.checkFnCalls_callees fn.recheck called with early | inSc | ⟨d, hd, hn, _⟩
        · rw [List.map_take, fn.rewritten, Link.inlined_names, ← fn.stepFacts.names, ←
            List.map_take] at early
          obtain ⟨d, hm, hn⟩ := List.mem_map.mp early; exact ⟨d, List.mem_append_left _ hm, hn⟩
        · simp at inSc
        · exact ⟨d, List.mem_append_right _ hd, hn⟩
      obtain ⟨d, hm, hn⟩ := hdef; exact absurd (by simpa using hn) (List.find?_eq_none.mp hfk d hm)
    · simp [program, macosProgram,
        decl_find?_none
            (ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym
              (Driver.cImports_externs fn.stepFacts.cImports fn.coreMem extern))]
    · cases hfAll : Core.Decl.find? (CompiledUnit.exports run.units) sym with
      | none => simp [program, macosProgram, hfAll]
      | some dLate =>
        simp [program, macosProgram, hfAll,
          (ctx.genMeta dLate (List.mem_of_find?_eq_some hfAll)
                (svc_not_plain ctx (List.mem_of_find?_eq_some hfAll)
                  (by simpa using List.find?_some hfAll) svc)).1]

private theorem MacosFn.checked {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {k : Nat} {f : Core.Fn} (fk : fn.step.module.fns[k]? = some f) :
    Inline.checked .w64 (Link.callableAt fn.step k) f := by
  have hc : (Driver.concreteModule fn.step.imports fn.step.module).fns = fn.step.module.fns :=
    List.filter_eq_self.mpr fn.concrete
  have types :=
    Link.check_module_at fn.stepFacts.facts.checked.1 k f
      (by
        rw [hc]; exact fk)
  rw [hc] at types
  exact
    ⟨types,
      Link.borrow_module_fn fn.stepFacts.facts.checked.2 f
        (by
          rw [hc]; exact List.mem_of_getElem? fk)⟩

private theorem macos_fn_sourceCalls {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (mfn : MacosFn ctx) :
    ∀ sym ∈ mfn.sourceCalls,
      sym ∈ (mfn.step.module.fns.take mfn.index).map (·.name) ∨
        ∃ decl ∈ mfn.step.known, decl.name = sym ∧ decl.generic = none := by
  intro sym hsym
  simp only [MacosFn.sourceCalls, List.mem_append, List.mem_flatMap] at hsym
  rcases hsym with hc | hs | ⟨g, hg, hcal⟩
  · rcases Driver.checkFnCalls_callees mfn.recheck hc with early | inSc | imp
    · left; rw [List.map_take, mfn.rewritten, Link.inlined_names, ← List.map_take] at early;
      simpa using early
    · simp at inSc
    · exact Or.inr imp
  · exact mfn.stepFacts.callees mfn.concrete mfn.index mfn.src mfn.found sym hs
  · rcases Link.visible_cases (List.mem_filter.mp hg).1 with ⟨d, hd, hbody⟩ | ⟨e, _, heAt⟩
    · obtain ⟨other, ho, hn, hg⟩ :=
        Link.checkPublishedCalls_mem mfn.stepFacts.facts.publishedCalls d hd g hbody sym hcal
      exact Or.inr ⟨other, List.mem_append_left _ ho, hn, hg⟩
    · rcases mfn.stepFacts.callees mfn.concrete e g heAt sym hcal with h | h
      · exact Or.inl (List.map_subset _ (List.take_subset_take_left _ (by omega)) h)
      · exact Or.inr h

private theorem macos_fn_at {run : Link.HeadlineRun} (ctx : MacosProgCtx run) {stepIdx : Nat}
    {step : Link.CompileStep} (hstepAt : ctx.steps[stepIdx]? = some step)
    {parts : Driver.UnitParts macosToolchain} (stepFacts : Link.StepFacts macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true) {index : Nat} {srcFn : Core.Fn}
    (hsrcAt : step.module.fns[index]? = some srcFn) :
    ∃ fn : MacosFn ctx,
      fn.src = srcFn ∧
        (∀ sym ∈ fn.sourceCalls,
          sym ∈ (step.module.fns.take index).map (·.name) ∨
            ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none) := by
  let program := macosProgram run ctx.m
  have unitNodup : (step.unit.interface.exports.map (·.name)).Nodup := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_of_getElem? hstepAt)
    have hnd : (Link.declaredSymbols ((pre ++ step :: post).map (·.unit))).Nodup := by
      rw [← hsplit, ← ctx.compiles.units]; exact ctx.nodup
    simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.1.1
  have nodupModule : (step.module.fns.map (·.name)).Nodup := by
    rw [← stepFacts.names]; exact unitNodup
  have hrew : parts.rewritten.fns = Link.inlined step.imports step.module.fns := by
    rw [stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, Link.inlined,
      List.filter_eq_self.mpr concrete];
    rfl
  have rwNodup : (parts.rewritten.fns.map (·.name)).Nodup := by
    rw [hrew, Link.inlined_names]; exact nodupModule
  obtain ⟨fn, own, decl, compiled, exported, declared, covers⟩ :=
    stepFacts.declared index srcFn hsrcAt (concrete srcFn (List.mem_of_getElem? hsrcAt))
  have rewAt :
    parts.rewritten.fns[index]? =
      some (Link.inlinedAt step.imports step.module.fns index srcFn) := by
    simp [hrew, Link.inlined, List.getElem?_mapIdx, hsrcAt]
  have hcore : fn.core = Link.inlinedAt step.imports step.module.fns index srcFn := by
    have :=
      Link.find?_key rwNodup (List.mem_of_getElem? rewAt) (test := (·.name == srcFn.name))
        (fun _ => by simp [Link.inlinedAt])
    rw [(Driver.compiledFn_facts compiled).core] at this; exact Option.some.inj this
  have facts := Driver.compiledFn_facts compiled
  have coreName : fn.core.name = srcFn.name := by
    rw [hcore]; rfl
  obtain ⟨flatModule, servicedMod, lowered, aligned, servOk, runOk⟩ :=
    macos_allocated_of_compileUnitParts stepFacts.partsOk
  obtain ⟨-, -, hlenR, hrunEach⟩ := Backend.run_ok runOk
  obtain ⟨-, -, hlenS, hservEach⟩ := Backend.callServices_ok rfl servOk
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : fn.allocated.name = srcFn.name := by simpa using List.find?_some facts.allocated
  obtain ⟨pos, allocAt⟩ := List.getElem?_of_mem allocMem
  have posServ : pos < servicedMod.fns.length := hlenR ▸ (List.getElem?_eq_some_iff.mp allocAt).1
  obtain ⟨servFn, servAt, fnRunOk⟩ := hrunEach pos _ (List.getElem?_eq_getElem posServ)
  obtain rfl : fn.allocated = servFn := Option.some.inj (allocAt.symm.trans servAt)
  have posLin : pos < (linearize flatModule).fns.length := hlenS ▸ posServ
  obtain ⟨linFn, linAt, servFnOk⟩ := hservEach pos _ (List.getElem?_eq_getElem posLin)
  have servEq : servicedMod.fns[pos] = linFn :=
    Option.some.inj ((List.getElem?_eq_getElem posServ).symm.trans linAt)
  have posFlat : pos < flatModule.fns.length := by simpa [linearize] using posLin
  obtain ⟨g, gMem, gLowered⟩ :=
    Linker.mapM_ok_result (Link.lower_fns lowered) _ (List.getElem_mem posFlat)
  have gIsCore : g = fn.core :=
    Link.eq_of_key rwNodup gMem
      (List.mem_of_getElem?
        (by
          rw [← hcore] at rewAt; exact rewAt))
      (by
        rw [← Link.lowerFn_name gLowered,
          (by simp [linearize, Linearize.fn] :
            flatModule.fns[pos].name = (linearize flatModule).fns[pos].name),
          ← callServiceFn_name servFnOk, ← servEq]
        simpa [coreName, ← allocName] using (Link.runFn_keeps fnRunOk).1.symm)
  subst gIsCore
  obtain ⟨instrs, asm, selected, assembled, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn A64.link_facts (stepFacts.object ▸ stepFacts.facts.emitted) allocMem
  obtain ⟨posObj, hposObj⟩ := ctx.objAt hstepAt
  obtain ⟨addr, bytes, _, halignDvd, _, _, hpatch, hpiece⟩ :=
    ctx.m.fn_placed_user hposObj hpfnPlaced (hpfnAsm ▸ A64.link_facts.relocs instrs asm assembled)
  obtain ⟨declName, -, -⟩ := Driver.declare_name declared
  have symPlaced : program.symbolAddr srcFn.name = some addr := by
    change ctx.m.link.symbolAddr srcFn.name = some addr; rwa [← allocName, ← hpfnName]
  have symInDecls : srcFn.name ∈ Link.declaredSymbols run.units := by
    have :=
      List.mem_map_of_mem (f := Core.Decl.name)
        (step_decl_in_exports ctx.compiles.units ctx.compiles hstepAt
          (List.mem_append_left _ (List.mem_of_getElem? exported)))
    rwa [covers.name, declName, coreName] at this
  let mfn : MacosFn ctx :=
    { stepAt := hstepAt, stepFacts := stepFacts, concrete := concrete, nodupModule := nodupModule,
      src := srcFn, fn := fn, own := own, decl := decl, flatFn := flatModule.fns[pos],
      servicedFn := linFn, addr := addr, found := hsrcAt, compiled := compiled,
      exported := exported, declared := declared, covers := covers, core := hcore,
      placed := symPlaced,
      noCEntry := ctx.noCUser srcFn.name symInDecls addr (ctx.m.userCode_lt_2p64 hpiece) symPlaced,
      lowered := gLowered,
      flatCompiled :=
        ⟨by simpa [linearize, Os.macos] using servFnOk, servEq ▸ fnRunOk, instrs, asm, bytes,
          selected, assembled, Nat.mod_eq_zero_of_dvd halignDvd,
          (A64.link_facts.patch_eq instrs asm (program.placementAt addr) assembled).trans
            (hpfnAsm ▸ hpatch (program.placementAt addr) rfl rfl),
          hpiece⟩,
      dataAligned := fun sp hsp =>
        Link.dataAddrAt_aligned _ hsp
          (Link.checkDataAlign_mem aligned _ (List.getElem_mem posFlat)),
      dataFits := by
        show flatModule.fns[pos].dataBytes ≤ fn.allocated.dataBytes;
        rw [(Link.runFn_keeps fnRunOk).2, servEq, callServiceFn_dataBytes servFnOk];
        simp [linearize, Linearize.fn],
      genExport := fun hk hf hp =>
        (compileStep_generic_meta (ctx.compiles.compile stepIdx step hstepAt).compiles).2 _ _ _ hk
          hf hp }
  exact ⟨mfn, rfl, macos_fn_sourceCalls mfn⟩

private theorem macos_fn_codeSyms {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (fn : MacosFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((macosProgram run ctx.m).narrow core' cost').Realises sym)
    (hCostEq :
      cost' =
          (fun sym =>
            (Driver.sizedCharge fn.known fn.fn.core sym).or
              ((macosProgram run ctx.m).symbolCost sym)) ∨
        cost' = (macosProgram run ctx.m).symbolCost)
    (hSvcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 1 ≤ c)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body) :
    let program := macosProgram run ctx.m
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ((∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none) ∧
          (program.narrow core' cost').Realises sym ∧
          fn.fn.allocated.hiddenCalls.contains sym = program.hiddenResult sym) ∨
        (∃ sig,
          program.CFn sym sig ∧
            fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig ∧
            cost' sym = none) ∨
        (sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd ∧ ∀ c, cost' sym = some c → 1 ≤ c) := by
  intro program sym hsym
  have hExtCFn : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.fn.core.body → program.CFn sym sig :=
    ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  have hNotDeclExt :
    ∀ sym sig,
      (sym, sig) ∈ Lower.externSites fn.fn.core.body → sym ∉ Link.declaredSymbols run.units :=
    fun sym sig hsite =>
    ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym
      (Driver.cImports_externs fn.stepFacts.cImports fn.coreMem
        (List.mem_map.mpr ⟨(sym, sig), hsite, rfl⟩))
  rcases fn.codeCalls sym hsym with called | extern | svc
  · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
    obtain ⟨decl, hdm, hdn, hgn⟩ := fn.declMem sym sig site; have hreal := hNarReal sym called
    refine Or.inl ⟨⟨decl, hdm, hdn, hgn⟩, hreal, ?_⟩
    rw [hHiddenEq, Link.ProgramCode.hiddenResult, fn.callSigs sym sig site, Option.any_some]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inl ⟨sig, site, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', hh⟩ | ⟨sig', site', -⟩
    · rwa [Option.some.inj ((fn.callSigs sym sig' site').symm.trans (fn.callSigs sym sig site))] at
        hh
    · obtain ⟨_, isC⟩ := (hExtCFn sym sig' site').entry
      obtain ⟨a', f', hc'⟩ := program.cMeaning_some isC; rw [hreal.noC a' f'] at hc'; cases hc'
  · obtain ⟨⟨s', sig⟩, site, heq⟩ := List.mem_map.mp extern; simp only at heq; rw [heq] at site
    have hcfn := hExtCFn sym sig site; have hnotDecl := hNotDeclExt sym sig site
    have hhid : fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig := by
      rw [hHiddenEq]
      refine
        Bool.eq_iff_iff.mpr
          ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inr ⟨sig, site, h⟩)⟩
      rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', -⟩ | ⟨sig', site', hh⟩
      · obtain ⟨_, hdm, hdn, -⟩ := fn.declMem sym sig' site'
        exact absurd (hdn ▸ List.mem_map_of_mem hdm) hnotDecl
      · obtain ⟨_, isC⟩ := hcfn.entry; obtain ⟨addr, placed, -⟩ := program.cMeaning_some isC
        exact
          ((A64.link_facts.cHidden_made _ _ _ _ (hcfn.made addr placed)).symm.trans
                (A64.link_facts.cHidden_made _ _ _ _
                  ((hExtCFn sym sig' site').made addr placed))).symm ▸
            hh
    have hNoneAll : Core.Decl.find? (CompiledUnit.exports run.units) sym = none :=
      decl_find?_none hnotDecl
    have hNoneKnown : Core.Decl.find? fn.known sym = none :=
      decl_find?_none fun hm =>
        hnotDecl
          (by
            obtain ⟨d, hd, hn⟩ := List.mem_map.mp hm
            exact
              hn ▸
                List.mem_map_of_mem
                  (step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
                    (fn.known_mem hd)))
    exact
      Or.inr
        (.inl
          ⟨sig, hcfn, hhid, by
            rcases hCostEq with rfl | rfl <;>
              simp [macosProgram, Driver.sizedCharge, hNoneKnown, hNoneAll]⟩)
  · exact Or.inr (.inr ⟨svc, hSvcCost sym svc hsym⟩)

private theorem macos_fn_callee_ok {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (fn : MacosFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((macosProgram run ctx.m).narrow core' cost').Realises sym)
    (hCostEq :
      cost' =
          (fun sym =>
            (Driver.sizedCharge fn.known fn.fn.core sym).or
              ((macosProgram run ctx.m).symbolCost sym)) ∨
        cost' = (macosProgram run ctx.m).symbolCost)
    (hSvcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 1 ≤ c)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body)
    {sym : String} (hsym : sym ∈ Backend.callSyms fn.fn.allocated.code) {addr : Nat}
    (haddr : ((macosProgram run ctx.m).placementAt fn.addr).symbolAddr sym = some addr)
    (hnoCEntry : macosTarget.cCall (macosProgram run ctx.m).env addr = none)
    (hImpAllowed :
      ∀ s ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        s ∉ fn.fn.allocated.hiddenCalls ∧
          macosTarget.retBytes ≤ (macosProgram run ctx.m).symbolStack s)
    (noSvc :
      ∀ {s} a,
        ((macosProgram run ctx.m).placementAt fn.addr).symbolAddr s = some a →
          (∃ decl ∈ CompiledUnit.exports run.units, decl.name = s ∧ decl.generic = none) ∨
            (∃ sig, (macosProgram run ctx.m).CFn s sig) →
          macosService s = none)
    (impEq :
      ∀ {s a},
        s ∈ (Os.macos.serviceCalls.getD []).map Prod.snd →
          ((macosProgram run ctx.m).placementAt fn.addr).symbolAddr s = some a →
          ∃ imp ∈ run.loaded.imports,
            imp.symbol = s ∧ a = imp.entry ∧ ∃ num, macosService imp.symbol = some num) :
    macosTarget.RealisesWithin (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr).code addr
      (((macosProgram run ctx.m).placementAt fn.addr).symbolStack sym)
      (fn.fn.allocated.hiddenCalls.contains sym) (cost' sym)
      (fun _ _ world args mem outcome =>
        macosServiceCalls (macosTarget.oracle (macosProgram run ctx.m).env)
            ((macosProgram run ctx.m).narrow core' cost').calls sym world args mem =
          some outcome) := by
  let program := macosProgram run ctx.m
  have hImpNoC :
    ∀ {imp}, imp ∈ run.loaded.imports → macosTarget.cCall program.env imp.entry = none :=
    fun himp => ctx.impNoC _ himp
  have hCodeSyms := macos_fn_codeSyms ctx fn core' cost' hNarReal hCostEq hSvcCost hHiddenEq
  rcases hCodeSyms sym hsym with ⟨hdecl, hreal, hhid⟩ | ⟨_, hcfn, -, -⟩ | ⟨hsvc, hcostPos⟩
  · rw [macosServiceCalls_eq_self (noSvc addr haddr (Or.inl hdecl))]
    have hrw := hreal.code addr (by simpa [Link.ProgramCode.narrow] using haddr)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    have hh1 :
      ((program.narrow core' cost').site addr sym).hiddenResult =
        fn.fn.allocated.hiddenCalls.contains sym :=
      hhid.symm
    exact
      hrw entry sp retAddr args linMem hidden outcome hcodeIn (hh1 ▸ hentryOk) hview hundef hmean
  · obtain ⟨entry, hcAt, -⟩ := hcfn.made addr haddr
    have hcMean :
      macosTarget.cCall program.env addr = some (cCallMeaning program.env.1.oracle entry) := by
      change
        Option.map (cCallMeaning program.env.1.oracle) (MachEnv.cEntryAt program.env.1 addr) =
          some (cCallMeaning program.env.1.oracle entry)
      rw [hcAt]; rfl
    rw [hcMean] at hnoCEntry; cases hnoCEntry
  · obtain ⟨imp, himp, rfl, rfl, _, hsvcNum⟩ := impEq hsvc haddr
    rw [show fn.fn.allocated.hiddenCalls.contains imp.symbol = false by
        simp [(hImpAllowed imp.symbol hsvc).1]]
    rcases heqEnv : program.env with ⟨env1, env2⟩
    have hstub :=
      callServiceStub_realises (env := env1) (imports := env2)
        (by
          have h : macosTarget.syscalls program.env = SyscallSpec.linux := rfl
          simpa [macosTarget, A64.target, heqEnv] using h)
        (by
          rw [show env2 = run.loaded.imports by
              have : program.env.2 = run.loaded.imports := rfl; simpa [heqEnv] using this]
          exact ctx.m.find_import himp)
        hsvcNum (code := (program.placementAt fn.addr).code) (calls :=
        (program.narrow core' cost').calls) (need :=
        (program.placementAt fn.addr).symbolStack imp.symbol)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    obtain ⟨steps, final, hstepN, hexit, hsp, hcost1⟩ :=
      hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    exact
      ⟨steps, final, hstepN, hexit, hsp, fun b hb => Nat.le_trans (hcost1 1 rfl) (hcostPos b hb)⟩

private theorem macos_fn_impAllowed {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (fn : MacosFn ctx)
    (hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body) :
    ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.fn.allocated.hiddenCalls ∧
        macosTarget.retBytes ≤ (macosProgram run ctx.m).symbolStack sym := by
  let program := macosProgram run ctx.m
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  refine fun sym hsvc => ⟨fun hmem => ?_, (show macosTarget.retBytes = 0 from rfl) ▸ Nat.zero_le _⟩
  rw [hHiddenEq] at hmem
  rcases Link.FnBuild.mem_hiddenCalls.mp (List.contains_iff_mem.mpr hmem) with ⟨sig, site, -⟩ |
    ⟨sig, site, -⟩
  · obtain ⟨decl, hdm, rfl, hgn⟩ := fn.declMem sym sig site;
    exact svc_not_plain ctx hdm rfl hsvc hgn
  · obtain ⟨_, isC⟩ := (hExtCFn sym sig site).entry
    obtain ⟨_, placed, hc⟩ := program.cMeaning_some isC
    exact svc_c_contra ctx.m ctx.impNoC placed hc hsvc

private theorem macos_fn_callees_realise {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (fn : MacosFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hNarReal :
      ∀ sym ∈ fn.fn.core.body.callees, ((macosProgram run ctx.m).narrow core' cost').Realises sym)
    (hCostEq :
      cost' =
          (fun sym =>
            (Driver.sizedCharge fn.known fn.fn.core sym).or
              ((macosProgram run ctx.m).symbolCost sym)) ∨
        cost' = (macosProgram run ctx.m).symbolCost)
    (hSvcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 1 ≤ c) :
    macosTarget.CalleesWithin (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr)
      (macosServiceCalls (macosTarget.oracle (macosProgram run ctx.m).env)
        ((macosProgram run ctx.m).narrow core' cost').calls)
      cost' (Backend.callSyms fn.fn.allocated.code) fn.fn.allocated.hiddenCalls := by
  let program := macosProgram run ctx.m
  have hHiddenEq : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body :=
    (Link.runFn_hidden fn.flatCompiled.backend).2.trans
      ((callServiceFn_hiddenCalls fn.flatCompiled.serviced).trans
        (Link.lowerFn_hidden fn.lowered).2)
  have hCodeSyms := macos_fn_codeSyms ctx fn core' cost' hNarReal hCostEq hSvcCost hHiddenEq
  have impEq :
    ∀ {sym addr},
      sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd →
        (program.placementAt fn.addr).symbolAddr sym = some addr →
        ∃ imp ∈ run.loaded.imports,
          imp.symbol = sym ∧ addr = imp.entry ∧ ∃ num, macosService imp.symbol = some num :=
    fun hsvc haddr => by
    obtain ⟨imp, himp, hsym, hia, _, num, hnum⟩ := macosService_import_exists ctx.m hsvc
    exact ⟨imp, himp, hsym, Option.some.inj (haddr.symm.trans (hsym ▸ hia)), num, hnum⟩
  have hImpNoC :
    ∀ {imp}, imp ∈ run.loaded.imports → macosTarget.cCall program.env imp.entry = none :=
    fun himp => ctx.impNoC _ himp
  have hImpAllowed := macos_fn_impAllowed ctx fn hHiddenEq
  have noSvc :
    ∀ {sym} addr,
      (program.placementAt fn.addr).symbolAddr sym = some addr →
        (∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none) ∨
          (∃ sig, program.CFn sym sig) →
        macosService sym = none := by
    rintro sym addr haddr (⟨decl, hdm, rfl, hgn⟩ | ⟨_, hcfn⟩)
    · obtain ⟨_, haddr', hab⟩ := ctx.userSym decl hdm hgn;
      exact not_macosService_of_above96 ctx.m haddr' hab
    · obtain ⟨entry, hc, -⟩ := hcfn.made addr haddr
      exact
        not_macosService_of_cCall ctx.m ctx.impNoC haddr
          (by
            change
              Option.map (cCallMeaning program.env.1.oracle) (MachEnv.cEntryAt program.env.1 addr) =
                some (cCallMeaning program.env.1.oracle entry)
            rw [hc]; rfl)
  have hCallOk :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ∀ world args mem outcome,
        macosServiceCalls (macosTarget.oracle program.env) ((program.narrow core' cost').calls) sym
              world args mem =
            some outcome →
          world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
    intro sym hsym world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨⟨decl, hdm, rfl, hgn⟩, hreal, -⟩ | ⟨_, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · obtain ⟨_, haddr', hab⟩ := ctx.userSym decl hdm hgn
      rw [macosServiceCalls_eq_self (not_macosService_of_above96 ctx.m haddr' hab),
        (program.narrow core' cost').calls_of_noC hreal.noC] at hcall
      exact ⟨Link.canonicalCalls_appends hcall, canonicalCalls_keepsRegions hcall⟩
    · obtain ⟨meaning, isC⟩ := hcfn.entry;
      obtain ⟨addr, placed, hcCall⟩ := program.cMeaning_some isC
      rw [macosServiceCalls_eq_self
          (not_macosService_of_cCall ctx.m ctx.impNoC placed hcCall)] at hcall
      have isC' : (program.narrow core' cost').cMeaning sym = some meaning := isC
      rw [Link.ProgramCode.calls, isC'] at hcall
      exact
        ⟨A64.link_facts.cCall_appends program.env.1 addr meaning hcCall world args mem outcome
            hcall,
          A64.link_facts.cCall_keepsRegions program.env.1 addr meaning hcCall world args mem outcome
            hcall⟩
    · obtain ⟨_, -, rfl, _, _, _, hsvcNum⟩ := macosService_import_exists ctx.m hsvc
      simp only [macosServiceCalls, hsvcNum] at hcall; split at hcall
      · exact perform_appends_regions hcall
      · cases hcall
  refine
    ⟨fun _ hsym _ haddr hnoCEntry =>
      macos_fn_callee_ok ctx fn core' cost' hNarReal hCostEq hSvcCost hHiddenEq hsym haddr hnoCEntry
        hImpAllowed noSvc impEq,
      ?_, (fun s hs w a m o hc => (hCallOk s hs w a m o hc).1),
      (fun s hs w a m o hc => (hCallOk s hs w a m o hc).2), ?_, ?_⟩
  · intro sym hsym addr meaning haddr hcCall world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨sig, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall; cases hcCall
    · rw [macosServiceCalls_eq_self (noSvc addr haddr (Or.inr ⟨sig, hcfn⟩))] at hcall
      have hcMean : (program.narrow core' cost').cMeaning sym = some meaning := by
        unfold Link.ProgramCode.cMeaning; have haddr' : program.symbolAddr sym = some addr := haddr
        rw [haddr', Option.bind_some]; exact hcCall
      rw [Link.ProgramCode.calls, hcMean] at hcall; exact hcall
    · obtain ⟨_, himp, _, rfl, -⟩ := impEq hsvc haddr; rw [hImpNoC himp] at hcCall; cases hcCall
  · intro sym hsym addr _ _ _ _ haddr _
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · exact hreal.stackRoom addr (by simpa [Link.ProgramCode.narrow] using haddr)
    · exact hcfn.stackRoom
    · exact (hImpAllowed sym hsvc).2
  · intro _ sym hsym addr haddr hcCall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, hhid, -⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall; simp at hcCall
    · rw [hhid];
      exact (Bool.eq_iff_iff.mp (A64.link_facts.cHidden_made _ _ _ _ (hcfn.made addr haddr))).symm
    · obtain ⟨_, himp, _, rfl, -⟩ := impEq hsvc haddr; rw [hImpNoC himp] at hcCall; simp at hcCall

private theorem macos_fn_coreCompiled {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (fn : MacosFn ctx) (core' : Core.Env) (cost' : String → Option Nat)
    (hCallees :
      ∀ sym ∈ fn.fn.core.body.callees, ((macosProgram run ctx.m).narrow core' cost').Realises sym) :
    MacosCoreCompiled ((macosProgram run ctx.m).narrow core' cost').coreCtx fn.fn.core fn.flatFn
      fn.servicedFn fn.fn.allocated (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr)
      ((macosProgram run ctx.m).narrow core' cost').calls :=
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  { lowered := fn.lowered, compiled := fn.flatCompiled
    premises := fun sp aligned room noWrap =>
      { sameWidth := rfl, sameOracle := rfl
        placed :=
          ⟨fn.dataAligned sp aligned, fun a above below =>
            Link.dataBlock_in_callStack (Link.stackBytes_le_stackNeed macosLink _ fn.fn.allocated)
              room above
              (by
                have := fn.dataFits; omega),
            Nat.le_trans (Nat.add_le_add_left fn.dataFits _)
              (Link.dataBlock_below (Link.stackBytes_le_stackNeed macosLink _ fn.fn.allocated) room
                noWrap)⟩
        callees := fun sym sig member => by
          obtain ⟨decl, hdm, rfl, hgn⟩ := fn.declMem sym sig member
          obtain ⟨_, ha', hab⟩ := ctx.userSym decl hdm hgn
          have callee := hCallees decl.name (Driver.mem_callees_of_callSites member)
          exact
            (Link.canonical_realises (fn.callSigs decl.name sig member)
                  ((callee.typed sig (fn.callSigs decl.name sig member)).representable _)
                  callee.appends _).flat
              fun world words mem out called => by
              show
                macosServiceCalls (macosTarget.oracle (macosProgram run ctx.m).env)
                    ((macosProgram run ctx.m).narrow core' cost').calls decl.name world _ mem =
                  some out
              rw [macosServiceCalls_eq_self (not_macosService_of_above96 ctx.m ha' hab),
                ((macosProgram run ctx.m).narrow core' cost').calls_of_noC callee.noC];
              exact called
        externs := fun sym sig member => by
          have hcfn :=
            ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem sym sig member
          obtain ⟨meaning, isC⟩ := hcfn.entry
          obtain ⟨addr, placed, hcCall⟩ := (macosProgram run ctx.m).cMeaning_some isC
          refine fun conv convOk vals world r words mem fits represents free' called => ?_
          obtain ⟨out, ⟨raw, ran, rfl⟩, reps⟩ :=
            hcfn.agrees meaning isC _ conv convOk vals world r words mem fits represents free'
              called
          have isC' : ((macosProgram run ctx.m).narrow core' cost').cMeaning sym = some meaning :=
            isC
          exact
            ⟨_,
              ⟨raw, by
                have hc : ((macosProgram run ctx.m).narrow core' cost').calls sym = meaning := by
                  unfold Link.ProgramCode.calls; erw [isC']
                dsimp only [Link.flatCtx]
                rw [macosServiceCalls_eq_self
                    (not_macosService_of_cCall ctx.m ctx.impNoC placed hcCall),
                  hc]
                exact ran, rfl⟩,
              reps⟩
        syscalls := fun n sig hs => Driver.linuxAgrees_sound (hCoreRec.2 n sig hs),
        checked := hCoreRec.1, calleesRefFree := fun sym member => (hCallees sym member).refFree } }

private theorem macos_fn_inlined {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym) :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        (macosProgram run ctx.m).core fn.src.name vals world = some r →
        fn.fn.core.meaning (macosProgram run ctx.m).coreCtx vals world = some r := by
  let program := macosProgram run ctx.m
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have pubMean :
    ∀ decl ∈ fn.step.imports,
      ∀ body, decl.inlineBody = some body → program.core body.name = body.meaning program.coreCtx :=
    fun decl hd body hb => by
    have hexp :=
      (ctx.compiles.compile fn.stepIdx fn.step fn.stepAt).imports decl (List.mem_append_left _ hd)
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hexp
    obtain ⟨_, ⟨s, hs, rfl⟩, hdu⟩ := hexp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hsAt : ctx.steps[j]? = some (ctx.steps.take fn.stepIdx)[j] := by
      rw [List.getElem_take]
      exact
        List.getElem?_eq_getElem
          (by
            simp only [List.length_take] at hj; omega)
    obtain ⟨_, sFacts⟩ := (ctx.compiles.compile j _ hsAt).compiles.facts
    obtain ⟨hmem, hplain'⟩ := sFacts.published decl hdu body hb
    exact ctx.stepsMean.self run.oracle _ (List.mem_of_getElem? hsAt) body hmem hplain'
  intro vals world r free called
  rw [hSrcMean] at called
  have same :=
    Inline.statement program.coreCtx (Link.callableAt fn.step fn.index)
      (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index)) fn.src vals world r
      ⟨fun g hg =>
        (Link.visible_cases (List.mem_filter.mp hg).1).elim (fun ⟨d, hi, hp⟩ => pubMean d hi g hp)
          (fun ⟨_, _, hf⟩ =>
            ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) g
              (List.mem_of_getElem? hf) (fn.concrete g (List.mem_of_getElem? hf))),
        fun g hg =>
        (Link.visible_cases (List.mem_filter.mp hg).1).elim
          (fun ⟨d, hi, hp⟩ =>
            ⟨_,
              (Driver.recheckFn_ok
                  (Driver.recheckFns_mem fn.stepFacts.facts.published g
                    (List.mem_filterMap.mpr ⟨d, hi, hp⟩))).1⟩)
          (fun ⟨_, _, hf⟩ => ⟨_, fn.checked hf⟩),
        fn.checked fn.found, fun sym member =>
        (hCallees sym
            (List.mem_append_right _ (by simpa [MacosFn.sourceCalls] using member))).refFree⟩
      free called
  have hcore' :
    fn.fn.core =
      { fn.src with
        body :=
          Inline.inlineExp (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src.body } :=
    fn.core
  rw [← hcore'] at same
  cases hres : fn.fn.core.meaning program.coreCtx vals world with
  | none => simp_all
  | some r' =>
    cases r; cases r'; simp_all

private theorem macos_fn_realisesCharged {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym) :
    let program := macosProgram run ctx.m
    let charges : String → Option Nat := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).or (program.symbolCost sym)
    let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
      (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
    ∀ sym ∈ fn.fn.core.body.callees,
      (program.narrow (program.core.restrict narrowing) charges).Realises sym := by
  intro program charges narrowing sym member
  have realised := hCallees sym (List.mem_append_left _ member)
  refine realised.narrow (fun vals world r called => ?_) (fun addr placed => ?_)
  · cases hn : narrowing sym with
    | none => simpa [Core.Env.restrict, hn] using called
    | some _ =>
      simp only [Core.Env.restrict, hn] at called; exact (Core.FnMeaning.restrict_some called).1
  · cases hch : Driver.sizedCharge fn.known fn.fn.core sym with
    | none =>
      exact
        (show charges sym = program.symbolCost sym by simp [charges, hch]) ▸
          (realised.codeCanonical placed).mono fun _ _ _ _ _ _ called =>
            Link.canonicalCalls_mono
              (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
              called
    | some
      c =>
      obtain ⟨callee, sized, isCallee, isSized, -, within⟩ := Driver.sizedCharge_some hch
      exact
        (show charges sym = some c by simp [charges, hch]) ▸
          (realised.sized sized (by rw [(fn.knownDecl isCallee).2.2.2, isSized]) addr placed
                (fn.fn.core.allowed sym) c within).mono
            fun _ _ _ _ _ _ called =>
            Link.canonicalCalls_mono
              (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
              called

private theorem macos_fn_coreWithinBy {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym)
    (hCodeLength :
      Driver.checkCodeLength macosToolchain (Driver.fnCostModel macosToolchain fn.fn.core)
          fn.fn.core fn.fn.allocated =
        .ok ())
    (svcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        ∀ c, (macosProgram run ctx.m).symbolCost sym = some c → 1 ≤ c)
    (svcSizedNone :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        Driver.sizedCharge fn.known fn.fn.core sym = none)
    {bound : List Core.Val → Nat} {length : Nat} {calls : Lin.CallBound}
    (lengthOk : macosToolchain.codeLength fn.fn.allocated = .ok length)
    (found :
      ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
        ∃ callee,
          Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const)
    (callsOk :
      Lin.callBound fn.fn.allocated.code (Driver.chargedCost fn.known fn.fn.core) = some calls)
    (le :
      ∀ vals,
        Link.machineBound (Lower.tickBoundAt .w64 fn.fn.core fn.flatFn vals)
            ((Lin.tickSpan fn.fn.allocated.code).getD 0) length
            (macosToolchain.maxInstrLen fn.fn.allocated) calls ≤
          bound vals) :
    Link.RealisesCoreAt macosLink rfl (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr).code
      ((macosProgram run ctx.m).placementAt fn.addr).codeBase
      (macosLink.stackNeed ((macosProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
      (fun vals => some (bound vals)) fn.fn.core.sig
      (fn.fn.core.meaning (macosProgram run ctx.m).coreCtx) := by
  let program := macosProgram run ctx.m
  let charges : String → Option Nat := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).or (program.symbolCost sym)
  let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
    (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
  have realisesCharged := macos_fn_realisesCharged ctx hCallees
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span hCodeLength
  have checked' : Lin.tickSpan fn.fn.allocated.code = some span := checked
  rw [checked', Option.getD_some] at le
  have charged :=
    macos_core_realises_within (bound := bound) rfl
      (macos_fn_coreCompiled ctx fn _ charges realisesCharged)
      (macos_fn_callees_realise ctx fn _ charges realisesCharged (.inl rfl) fun sym hsvc _ c hc =>
        svcCost sym hsvc c (by simpa [charges, svcSizedNone sym hsvc] using hc))
      checked
      (fun sym member => by
        obtain ⟨callee, isCallee, calleeBound⟩ := found sym member
        cases charge : Driver.sizedCharge fn.known fn.fn.core sym with
        | none =>
          exact
            ⟨callee.cost.const, by
              simp only [charges, charge, Option.none_or];
              rw [(fn.knownDecl isCallee).2.2.1, calleeBound], by
              simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]⟩
        | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩)
      callsOk fun vals instrs selected =>
      Nat.le_trans
        (Link.machineBound_mono_length _ span (A64.kit.maxInstrLen fn.fn.allocated) calls
          (A64.link_facts.codeLength_ge fn.fn.allocated length instrs lengthOk selected))
        (le vals)
  exact
    Link.RealisesCoreAt.narrow
      (fun vals world r free called =>
        ⟨Core.Fn.meaning_restrict program.coreCtx fn.fn.core _
            (Core.Fn.sitesAgree program.coreCtx fn.fn.core narrowing fun _ _ isSome => by
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp isSome; rfl)
            (fun v member => Link.isRef_of_refFree (free v member)) called,
          fun b' isSome => ⟨b', isSome, Nat.le_refl _⟩⟩)
      charged

private theorem macos_fn_withinCanonical {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx} {cost : String → Option Nat} {meaning : Core.FnMeaning}
    (hTyped : TypeSound.MeaningFits fn.src.sig meaning)
    (hCore :
      Link.RealisesCore macosLink rfl (macosProgram run ctx.m).env
        ((macosProgram run ctx.m).placementAt fn.addr).code
        ((macosProgram run ctx.m).placementAt fn.addr).codeBase
        (macosLink.stackNeed ((macosProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
        (cost fn.src.name) fn.src.sig meaning) :
    macosTarget.RealisesWithin (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr).code
      ((macosProgram run ctx.m).placementAt fn.addr).codeBase
      ((macosProgram run ctx.m).site fn.addr fn.src.name).need
      ((macosProgram run ctx.m).site fn.addr fn.src.name).hiddenResult (cost fn.src.name)
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls macosLink.width (fun _ => meaning) (macosProgram run ctx.m).sigs
            fn.src.name world args mem =
          some outcome) := by
  have kind :
    (macosProgram run ctx.m).hiddenResult fn.src.name =
      Lower.Convention.hiddenOf macosLink.width fn.src.sig := by
    rw [Link.ProgramCode.hiddenResult, fn.declFacts.1]; rfl
  have canonical :=
    Link.realisesCore_canonical (L := macosLink) (hbits := rfl) (core := fun _ => meaning)
      fn.declFacts.1 (hTyped.representable _) hCore
  rw [← kind] at canonical; exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stackLe canonical

private theorem macos_fn_unsizedCore {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym)
    (hDeclared :
      Driver.declare macosToolchain fn.known
          ⟨fn.src, fn.fn.core, Driver.fnCostModel macosToolchain fn.fn.core, fn.fn.allocated⟩ =
        .ok fn.own)
    (hCodeLength :
      Driver.checkCodeLength macosToolchain (Driver.fnCostModel macosToolchain fn.fn.core)
          fn.fn.core fn.fn.allocated =
        .ok ())
    (svcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        ∀ c, (macosProgram run ctx.m).symbolCost sym = some c → 1 ≤ c)
    (svcSizedNone :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        Driver.sizedCharge fn.known fn.fn.core sym = none) :
    Link.RealisesCore macosLink rfl (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt fn.addr).code
      ((macosProgram run ctx.m).placementAt fn.addr).codeBase
      (macosLink.stackNeed ((macosProgram run ctx.m).placementAt fn.addr) fn.fn.allocated)
      ((macosProgram run ctx.m).symbolCost fn.src.name) fn.fn.core.sig
      (fn.fn.core.meaning (macosProgram run ctx.m).coreCtx) := by
  let program := macosProgram run ctx.m
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    exact
      macos_core_realises rfl
        (macos_fn_coreCompiled ctx fn program.core program.symbolCost
          (fun sym mem => hCallees sym (List.mem_append_left _ mem)))
        (macos_fn_callees_realise ctx fn program.core program.symbolCost
            (fun sym mem => hCallees sym (List.mem_append_left _ mem)) (.inr rfl)
            fun sym hsvc _ c hc => svcCost sym hsvc c hc).toRealise
  | some
    n =>
    obtain ⟨bound, isBound, boundLe⟩ := fn.covers.bound n (fn.declFacts.2.2.1 ▸ symbolIs)
    obtain ⟨length, flatFn, calls, lengthOk, lowered, found', callsOk, le⟩ :=
      Driver.declare_bound hDeclared isBound
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
    exact
      Link.FnBuild.RealisesCoreAt.mono_cost (cost := fun _ => some bound)
        (fun _ b' isSome =>
          ⟨bound, rfl, by
            cases isSome; exact boundLe⟩)
        (macos_fn_coreWithinBy ctx hCallees hCodeLength svcCost svcSizedNone lengthOk found' callsOk
          fun vals =>
          Nat.le_trans (Link.machineBound_mono _ _ _ _ (Lower.tickBoundAt_le _ _ _ vals)) le)

private theorem macos_fn_realises_sized {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym)
    (inlined :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          (macosProgram run ctx.m).core fn.src.name vals world = some r →
          fn.fn.core.meaning (macosProgram run ctx.m).coreCtx vals world = some r)
    (typed : TypeSound.MeaningFits fn.src.sig ((macosProgram run ctx.m).core fn.src.name))
    (hDeclared :
      Driver.declare macosToolchain fn.known
          ⟨fn.src, fn.fn.core, Driver.fnCostModel macosToolchain fn.fn.core, fn.fn.allocated⟩ =
        .ok fn.own)
    (hCodeLength :
      Driver.checkCodeLength macosToolchain (Driver.fnCostModel macosToolchain fn.fn.core)
          fn.fn.core fn.fn.allocated =
        .ok ())
    (svcCost :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        ∀ c, (macosProgram run ctx.m).symbolCost sym = some c → 1 ≤ c)
    (svcSizedNone :
      ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        Driver.sizedCharge fn.known fn.fn.core sym = none)
    {b : Core.SizeLin} (isSized : (macosProgram run ctx.m).symbolSized fn.src.name = some b)
    {addr : Nat} (found : (macosProgram run ctx.m).symbolAddr fn.src.name = some addr)
    (allowed : List (List (Option Nat))) (n : Nat)
    (le : ∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) :
    macosTarget.RealisesWithin (macosProgram run ctx.m).env
      ((macosProgram run ctx.m).placementAt addr).code
      ((macosProgram run ctx.m).placementAt addr).codeBase
      ((macosProgram run ctx.m).site addr fn.src.name).need
      ((macosProgram run ctx.m).site addr fn.src.name).hiddenResult (some n)
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls macosLink.width
            (fun _ => ((macosProgram run ctx.m).core fn.src.name).restrict allowed)
            (macosProgram run ctx.m).sigs fn.src.name world args mem =
          some outcome) := by
  let program := macosProgram run ctx.m
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]; rfl
  obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
  obtain ⟨own, isOwn, ownLe⟩ := fn.covers.sized b (fn.declFacts.2.2.2.symm.trans isSized)
  obtain ⟨length, flatFn, calls, lengthOk, lowered, found', callsOk, leBound⟩ :=
    Driver.declare_sized hDeclared isOwn
  obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
  have core :=
    macos_fn_coreWithinBy ctx hCallees hCodeLength svcCost svcSizedNone lengthOk found' callsOk
      leBound
  rw [sameSig] at core
  have source :
    Link.RealisesCore macosLink rfl program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase
      (macosLink.stackNeed (program.placementAt fn.addr) fn.fn.allocated) (some n) fn.src.sig
      ((program.core fn.src.name).restrict allowed) :=
    Link.RealisesCoreAt.narrow
      (fun vals world r free called => by
        obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some called
        refine ⟨inlined vals world r free full, fun _ isN => ⟨_, rfl, ?_⟩⟩
        cases isN; obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
        obtain ⟨_, isM, mLe⟩ := le bounds member
        exact Nat.le_trans (ownLe _) (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe))
      core
  exact
    macos_fn_withinCanonical ctx (cost := fun _ => some n)
      (typed.mono fun _ _ _ _ called => (Core.FnMeaning.restrict_some called).1) source

private theorem macos_fn_realises {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {fn : MacosFn ctx}
    (hCallees : ∀ sym, sym ∈ fn.sourceCalls → (macosProgram run ctx.m).Realises sym) :
    (macosProgram run ctx.m).Realises fn.src.name := by
  let program := macosProgram run ctx.m; have hFacts := Driver.compiledFn_facts fn.compiled
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  have hSrcMean : program.core fn.src.name = fn.src.meaning program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have sameSig : fn.fn.core.sig = fn.src.sig := by
    rw [fn.core]; rfl
  have inlined := macos_fn_inlined ctx hCallees
  have premises :=
    TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.fn.core) hCoreRec.1.1 hCoreRec.1.2
      (fun sym sig member =>
        (hCallees sym (List.mem_append_left _ (Driver.mem_callees_of_callSites member))).typed sig
          (fn.callSigs sym sig member))
      (fun sym member => (hCallees sym (List.mem_append_left _ member)).refFree)
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) :=
    (sameSig ▸ TypeSound.fn_fits premises).mono inlined
  have appends : ∀ args world r, program.core fn.src.name args world = some r → world <+: r.world :=
    fun _ _ _ called =>
    Core.Fn.meaning_world (f := fn.src)
      (fun sym member =>
        (hCallees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
      (by
        rw [hSrcMean] at called; exact called)
  have svcCost :
    ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      ∀ c, program.symbolCost sym = some c → 1 ≤ c := by
    intro sym hsvc c hc
    cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
    | none => simp [program, macosProgram, hf] at hc
    | some
      d =>
      have hgn :=
        svc_not_plain ctx (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf) hsvc
      change
        (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind
            (fun d => if d.bounded && d.cost.terms.isEmpty then some d.cost.const else none) =
          some c at hc
      rw [hf, Option.bind_some] at hc; split at hc <;> cases hc
      exact (ctx.genMeta d (List.mem_of_find?_eq_some hf) hgn).2.2
  have svcSizedNone :
    ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      Driver.sizedCharge fn.known fn.fn.core sym = none :=
    fun sym hsvc => by
    cases hfk : Core.Decl.find? fn.known sym with
    | none => simp [Driver.sizedCharge, hfk]
    | some
      d =>
      have hdm :=
        step_decl_in_exports ctx.compiles.units ctx.compiles fn.stepAt
          (fn.known_mem (List.mem_of_find?_eq_some hfk))
      simp [Driver.sizedCharge, hfk,
        (ctx.genMeta d hdm (svc_not_plain ctx hdm (by simpa using List.find?_some hfk) hsvc)).2.1]
  have hDeclared :
    Driver.declare macosToolchain fn.known
        ⟨fn.src, fn.fn.core, Driver.fnCostModel macosToolchain fn.fn.core, fn.fn.allocated⟩ =
      .ok fn.own := by
    have declared := fn.declared
    rw [show fn.fn = ⟨fn.fn.published, fn.fn.core, fn.fn.model, fn.fn.allocated⟩ from rfl,
      hFacts.published, hFacts.model] at declared
    exact declared
  have hCodeLength :
    Driver.checkCodeLength macosToolchain (Driver.fnCostModel macosToolchain fn.fn.core) fn.fn.core
        fn.fn.allocated =
      .ok () :=
    hFacts.model ▸ hFacts.codeLength
  have noC :
    ∀ addr, program.symbolAddr fn.src.name = some addr → macosLink.cCall program.env addr = none :=
    fun addr found' => by
    rw [Option.some.inj (found'.symm.trans fn.placed)]; exact fn.noCEntry
  refine
    ⟨fun addr found => ?_, noC, fun addr found => ?_, fun sig found => by
      rw [Option.some.inj (found.symm.trans fn.declFacts.1)]; exact typed, appends,
      fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inlined passed world r free called),
      fun b isSized addr found allowed n le => ?_⟩
  · obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    have core := macos_fn_unsizedCore ctx hCallees hDeclared hCodeLength svcCost svcSizedNone
    refine
      Link.RealisesWithin.mono (site := program.site fn.addr fn.src.name)
        (fun _ _ world args mem outcome called => by
          change
            Link.canonicalCalls macosLink.width program.core program.sigs fn.src.name world args
                mem =
              some outcome
          have eq :
            program.calls fn.src.name =
              Link.canonicalCalls macosLink.width program.core program.sigs fn.src.name :=
            program.calls_of_noC noC
          erw [← eq]; exact called)
        (macos_fn_withinCanonical ctx typed (Link.RealisesCore.mono inlined (sameSig ▸ core)))
  · have := Link.stackBytes_le_stackNeed macosLink (program.placementAt fn.addr) fn.fn.allocated
    have : macosLink.retBytes = 0 := rfl; simp only [Backend.Frame.stackBytes] at *
    have := fn.stackLe; omega
  · exact
      macos_fn_realises_sized ctx hCallees inlined typed hDeclared hCodeLength svcCost svcSizedNone
        isSized found allowed n le

private theorem macos_steps_realise {run : Link.HeadlineRun} (ctx : MacosProgCtx run) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (index : Nat) (srcFn : Core.Fn),
          step.module.fns[index]? = some srcFn →
            srcFn.params.isEmpty = true → (macosProgram run ctx.m).Realises srcFn.name := by
  intro stepIdx
  induction stepIdx using Nat.strongRecOn with
  | ind stepIdx ihStep =>
    intro step hstepAt; have hafter := ctx.compiles.compile stepIdx step hstepAt
    obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
    intro index
    induction index using Nat.strongRecOn with
    | ind index ihFn =>
      intro srcFn hsrcAt hplain
      have concrete := Link.StepFacts.concrete stepFacts (List.mem_of_getElem? hsrcAt) hplain
      obtain ⟨fn, hFnSrc, hCalls⟩ := macos_fn_at ctx hstepAt stepFacts concrete hsrcAt
      rw [← hFnSrc]; refine macos_fn_realises ctx fun sym hsym => ?_
      rcases hCalls sym hsym with hEarly | ⟨decl, hdKnown, hdName, hdGen⟩
      · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        have hkLt : k < index := by
          simp only [List.length_take] at hk; omega
        have hkFns : k < step.module.fns.length := by
          simp only [List.length_take] at hk; omega
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem hkFns]; congr 1; simpa [List.getElem_take] using hgk
        exact ihFn k hkLt g hsrcK (concrete g (List.mem_of_getElem? hsrcK))
      · obtain ⟨u, ⟨s, hsTake, rfl⟩, hdu⟩ := by
          have := hafter.imports decl hdKnown
          simpa only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] using this
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsTake
        have hsAt : ctx.steps[j]? = some (ctx.steps.take stepIdx)[j] := by
          rw [List.getElem_take];
          exact
            List.getElem?_eq_getElem
              (by
                simp only [List.length_take] at hj; omega)
        obtain ⟨_, sFacts⟩ := (ctx.compiles.compile j _ hsAt).compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hdGen
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h;
          exact h.symm
        rw [← hdName, ← hfName]
        exact
          ihStep j
            (by
              simp only [List.length_take] at hj; omega)
            _ hsAt posDecl f hfAt hfPlain

/-! ### Part 3c: Target events, linking, stack placement, and `ReactorCode` -/

/-- Steps under `macosTarget` append to the oracle's event log cleanly. -/
private theorem macos_stepsAddEvent {oracle : Oracle} {loaded : Loader.Loaded}
    {entries : List CEntry} :
    macosLink.StepsAddEvent ((A64.machEnv oracle loaded).withC entries, loaded.imports) :=
  fun _ _ h => macosStep_events rfl h

/-- A call of a C entry in `macosLink` executes `cCallMeaning` against the machine's oracle. -/
private theorem macos_ccall : Link.Pending.CCall.Statement macosLink :=
  Link.Pending.CCall.of_table (fun env => env.1.cEntryAt) (fun _ _ _ _ made => made)
    (fun _ _ => rfl)

/-- Facts extracted from a successful `Link.linkUnits` on `A64.macosToolchain`. -/
private structure MacosLinked (units : List CompiledUnit) (entry : Link.ProgramEntry)
    (built : Link.Build) where
  /-- the declaration of `init` -/
  init : Core.Decl
  /-- the declaration of `step` -/
  step : Core.Decl
  /-- the reactor's object -/
  stub : Obj.Object
  /-- `init` is declared so -/
  initFound : Core.Decl.find? (CompiledUnit.exports units) entry.init = some init
  /-- `step` is declared so -/
  stepFound : Core.Decl.find? (CompiledUnit.exports units) entry.step = some step
  /-- `init` has the reactor's signature -/
  initSig : init.sig = entry.reactorSig
  /-- `step` has the reactor's signature -/
  stepSig : step.sig = entry.reactorSig
  /-- `init` is not generic -/
  initPlain : init.generic = none
  /-- `step` is not generic -/
  stepPlain : step.generic = none
  /-- the reactor's object was built so -/
  stubOk : A64.macosToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ = .ok stub
  /-- the linked objects are the units' and the reactor's -/
  objects : built.objects = units.map (·.object) ++ [stub]
  /-- the Mach-O linker built `built.image` -/
  linked :
    ObjectFormat.macho.link built.objects { entry := "_start", cSymbols := built.cSymbols } =
      .ok built.image
  /-- the executable bytes are Mach-O's writeExecutable of `built.image` -/
  executable : built.executable = ObjectFormat.macho.writeExecutable built.image
  /-- the code's stack is the reactor's frame plus the larger of `init`'s and `step`'s stacks -/
  codeStack : built.codeStack = A64.reactorStack (entry.root.size .w64) + max init.stack step.stack
  /-- a stack bound equals `built.codeStack` -/
  stackBound : ∀ bound, built.stackBound = some bound → bound = built.codeStack
  /-- a step bound rounds up the maximum cost of `init` and `step` with the reactor steps -/
  stepBound :
    ∀ bound,
      built.stepBound = some bound →
        init.bounded = true ∧
          step.bounded = true ∧
          init.cost.terms = [] ∧
          step.cost.terms = [] ∧
          bound =
            Driver.powerOfTwoAbove
              (max ((A64.reactorSteps (entry.root.size .w64)).1 + init.cost.const)
                ((A64.reactorSteps (entry.root.size .w64)).2 + step.cost.const))
  /-- no declared unit symbol aliases any C import symbol under Mach-O symbol resolution -/
  cApart :
    Link.cApart units
        (Link.symbolAddress
          (A64.macosToolchain.objectFormat.resolveInputs built.objects
              { entry := "_start", cSymbols := built.cSymbols }).1
          (A64.macosToolchain.objectFormat.resolveInputs built.objects
              { entry := "_start", cSymbols := built.cSymbols }).2) =
      true

/-- Unpack `Link.linkUnits A64.macosToolchain units entry cSymbols = .ok built`. -/
private theorem linkUnits_macos {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Link.Build}
    (links : Link.linkUnits A64.macosToolchain units entry cSymbols = .ok built) :
    Nonempty (MacosLinked units entry built) := by
  unfold Link.linkUnits at links;
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw] at links
  split at links; · cases links
  split at links; · cases links
  cases hInitFind : Core.Decl.find? (CompiledUnit.exports units) entry.init with
  | none => simp [hInitFind] at links
  | some init =>
    cases hStepFind : Core.Decl.find? (CompiledUnit.exports units) entry.step with
    | none =>
      simp [hInitFind] at links; split at links <;> simp [hStepFind] at links
    | some step =>
      simp only [hInitFind] at links
      by_cases hInitOk : init.sig = entry.reactorSig ∧ init.generic = none
      · simp only [ite_eq_left hInitOk, hStepFind] at links
        by_cases hStepOk : step.sig = entry.reactorSig ∧ step.generic = none
        · simp only [ite_eq_left hStepOk,
            show A64.macosToolchain.os.serviceCalls.isNone = false from rfl, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, show A64.macosToolchain.width = .w64 from rfl] at links
          cases hStub :
            A64.macosToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ with
          | error _ => simp [hStub] at links
          | ok
            stub =>
            simp only [hStub, show A64.macosToolchain.objectFormat = ObjectFormat.macho from rfl,
              show A64.macosToolchain.entrySymbol = "_start" from rfl] at links
            cases hImg :
              ObjectFormat.macho.link (units.map (·.object) ++ [stub])
                { entry := "_start", cSymbols := cSymbols } with
            | error _ => simp [hImg] at links
            | ok img =>
              simp only [hImg] at links; split at links
              · rename_i hApart; simp only [Except.ok.injEq] at links; subst links
                refine
                  ⟨⟨init, step, stub, hInitFind, hStepFind, hInitOk.1, hStepOk.1, hInitOk.2,
                      hStepOk.2, hStub, rfl, hImg, rfl, rfl,
                      (fun bound hb => by
                        dsimp only at hb; split at hb <;> cases hb; rfl),
                      (fun bound hb => by
                        dsimp only at hb; split at hb
                        · rename_i hBC; cases hb; have hb1 := (Bool.and_eq_true _ _).mp hBC;
                          have hb2 := (Bool.and_eq_true _ _).mp hb1.1;
                          have hb3 := (Bool.and_eq_true _ _).mp hb1.2
                          exact
                            ⟨hb2.1, hb2.2, List.isEmpty_iff.mp hb3.1, List.isEmpty_iff.mp hb3.2,
                              rfl⟩
                        · cases hb),
                      ((Bool.and_eq_true _ _).mp hApart).1⟩⟩
              · cases links
        · simp only [ite_eq_right hStepOk] at links; cases links
      · simp only [ite_eq_right hInitOk] at links; cases links

private theorem macos_stub_placed {run : Link.HeadlineRun} {objects opts image}
    (m : MacosLoadedLink objects opts image run.config run.loaded) {stub : Obj.Object}
    (hstub : A64.macosToolchain.entryStub run.stub = .ok stub) {pos : Nat}
    (hStubAt : objects[pos]? = some stub) (hEntOpt : opts.entry = "_start") :
    ∃ asm stubBytes,
      A64.assemble (A64.reactorInstrs run.stub) = .ok asm ∧
        run.loaded.entry % 4 = 0 ∧
        Backend.patchedBytes ((macosProgram run m).placementAt run.loaded.entry) asm =
          some stubBytes ∧
        ⟨run.loaded.entry, stubBytes⟩ ∈ m.userCode ∧
        Backend.SelTarget.codeAddr ((macosProgram run m).placementAt run.loaded.entry) asm 0 =
          BitVec.ofNat 64 run.loaded.entry := by
  have hUnfold :
    ∃ asm,
      A64.assemble (A64.reactorInstrs run.stub) = .ok asm ∧
        Backend.placeObject A64.link.textLayout [("_start", asm)] [run.entry.init, run.entry.step] =
          .ok stub := by
    change A64.link.toolchain.entryStub run.stub = .ok stub at hstub
    dsimp only [Link.LinkTarget.toolchain] at hstub; split at hstub
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at hstub
    cases hasm : A64.assemble (A64.reactorInstrs run.stub) <;>
      simp [Bind.bind, Except.bind, hasm] at hstub
    exact ⟨_, rfl, hstub⟩
  obtain ⟨asm, hasm, hPlace⟩ := hUnfold
  have hasm' : A64.link.assemble (A64.reactorInstrs run.stub) = .ok asm := hasm
  obtain ⟨_, hStartName, hStartAsm, hStartPlaced⟩ :=
    Link.placeObject_fn_of A64.link_facts hPlace
      (fun _ hi => by
        simp only [List.mem_singleton] at hi; rw [hi]; exact ⟨A64.reactorInstrs run.stub, hasm'⟩)
      (List.mem_singleton_self _)
  obtain ⟨startAddr, stubBytes, hStartSym, hStartAlign, _, _, hStartPatched, hStartPiece⟩ :=
    m.fn_placed_user hStubAt hStartPlaced
      (hStartAsm ▸ A64.link_facts.relocs (A64.reactorInstrs run.stub) asm hasm')
  obtain rfl : startAddr = run.loaded.entry :=
    Option.some.inj ((hStartName ▸ hStartSym).symm.trans (hEntOpt ▸ m.entry_symbolAddr))
  exact
    ⟨asm, stubBytes, hasm, Nat.dvd_iff_mod_eq_zero.mp hStartAlign, by
      rw [← hStartAsm];
      exact hStartPatched ((macosProgram run m).placementAt run.loaded.entry) rfl rfl, hStartPiece,
      by
      simp only [Backend.SelTarget.codeAddr, A64.link_facts.offset_zero _ asm hasm']; rfl⟩

private theorem export_step_fn {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hunitsEq : units = steps.map (·.unit)) (hcompiles : Link.Steps A64.macosToolchain units steps)
    {decl : Core.Decl} (hdecl : decl ∈ CompiledUnit.exports units) (hgen : decl.generic = none) :
    ∃ (stepIdx : Nat) (step : Link.CompileStep) (parts : Driver.UnitParts A64.macosToolchain)
      (posDecl : Nat) (srcFn : Core.Fn),
      steps[stepIdx]? = some step ∧
        Link.StepFacts A64.macosToolchain step parts ∧
        decl ∈ step.unit.interface.exports ∧
        step.unit.interface.exports[posDecl]? = some decl ∧
        step.module.fns[posDecl]? = some srcFn ∧
        srcFn.params.isEmpty = true ∧ srcFn.name = decl.name := by
  rw [hunitsEq] at hdecl; simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨_, ⟨_, hstepMem, rfl⟩, hdu⟩ := hdecl;
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter : steps[stepIdx].After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
    simpa only [← hunitsEq] using hcompiles.compile stepIdx _ hstepAt
  obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts;
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  have hnameEq : srcFn.name = decl.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names;
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h;
    exact h.symm
  exact
    ⟨stepIdx, steps[stepIdx], parts, posDecl, srcFn, hstepAt, stepFacts, hdu, hdeclAt, hsrcAt,
      hsrcPlain, hnameEq⟩

private theorem steps_plain_userSym {run : Link.HeadlineRun} {objects opts image}
    (m : MacosLoadedLink objects opts image run.config run.loaded) {steps : List Link.CompileStep}
    (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hObjAt :
      ∀ {stepIdx : Nat} {step : Link.CompileStep},
        steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object) :
    ∀ (decl : Core.Decl),
      decl ∈ CompiledUnit.exports run.units →
        decl.generic = none →
        ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr :=
  fun decl hdecl hgen => by
  obtain ⟨_, _, _, posDecl, src, hstepAt, stepFacts, _, _, hsrcAt, hsrcPlain, hnameEq⟩ :=
    export_step_fn hunitsEq hcompiles hdecl hgen
  obtain ⟨fn, _, _, hcomp, _, _, _⟩ := stepFacts.declared posDecl src hsrcAt hsrcPlain;
  have halloc := (Driver.compiledFn_facts hcomp).allocated
  obtain ⟨instrs, asm, _, hAsm, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn A64.link_facts stepFacts.facts.emitted (List.mem_of_find?_eq_some halloc)
  obtain ⟨_, hpos⟩ := hObjAt hstepAt;
  obtain ⟨addr, _, hsymAddr, _, habove, -⟩ :=
    m.fn_placed_user (stepFacts.object ▸ hpos) hpfnPlaced
      (hpfnAsm ▸ A64.link_facts.relocs instrs asm hAsm)
  rw [show pfn.name = decl.name by
      rw [hpfnName, (by simpa using List.find?_some halloc : fn.allocated.name = src.name),
        hnameEq]] at hsymAddr;
  exact ⟨addr, hsymAddr, habove⟩

/-- Extract `Loader.StackPlaced 0 run.config run.loaded` from `HeadlineRun.Assumptions A64.macos run`. -/
private theorem macos_stackPlaced_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    Loader.StackPlaced 0 run.config run.loaded :=
  (Classical.choice
      (macosLoadedLink_of rfl (Classical.choice (linkUnits_macos assumptions.links)).linked
        ((Classical.choice (linkUnits_macos assumptions.links)).executable ▸
          assumptions.loads))).stackPlaced

private theorem macos_entryCode {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (hStepRealise :
      ∀ (stepIdx : Nat) (step : Link.CompileStep),
        ctx.steps[stepIdx]? = some step →
          ∀ (pos : Nat) (fn : Core.Fn),
            step.module.fns[pos]? = some fn →
              fn.params.isEmpty = true → (macosProgram run ctx.m).Realises fn.name)
    {decl : Core.Decl} (stubSteps : Nat)
    (hfind : Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl)
    (hsig : decl.sig = run.entry.reactorSig) (hgen : decl.generic = none)
    (hBndStack :
      ∀ bound,
        run.built.stackBound = some bound → macosLink.stubStack run.rootBytes + decl.stack ≤ bound)
    (hBndStep :
      ∀ bound,
        run.built.stepBound = some bound →
          decl.bounded = true ∧ decl.cost.terms = [] ∧ stubSteps + decl.cost.const ≤ bound)
    (hFitsStack : macosLink.stubStack run.rootBytes + decl.stack ≤ run.config.stackSize) :
    ∃ callee : Link.Callee,
      callee.sym = decl.name ∧
        Link.EntryCode macosLink run ((macosProgram run ctx.m).placementAt run.loaded.entry)
          stubSteps callee := by
  have hdeclMem := List.mem_of_find?_eq_some hfind
  obtain ⟨addr, haddr, _⟩ := ctx.userSym decl hdeclMem hgen
  obtain ⟨stepIdx, step, _, posDecl, srcFn, hstepAt, _, _, _, hsrcAt, hsrcPlain, hnameEq⟩ :=
    export_step_fn ctx.compiles.units ctx.compiles hdeclMem hgen
  have hRealSym : (macosProgram run ctx.m).Realises decl.name :=
    hnameEq ▸ hStepRealise stepIdx step hstepAt posDecl srcFn hsrcAt hsrcPlain
  have hDecls :
    (macosProgram run ctx.m).sigs decl.name = some decl.sig ∧
      (macosProgram run ctx.m).symbolStack decl.name = decl.stack ∧
      (macosProgram run ctx.m).symbolCost decl.name = decl.bound ∧
      (macosProgram run ctx.m).symbolSized decl.name = decl.sizeCost := by
    simp [macosProgram, decl_find?_of_nodup ctx.nodup hdeclMem]
  let callee : Link.Callee :=
    { sym := decl.name, addr, need := decl.stack, cost := decl.bound,
      meaning := run.meaning run.oracle decl.name }
  have hSigOf : (macosProgram run ctx.m).sigs decl.name = some run.entry.reactorSig :=
    hDecls.1.trans (congrArg some hsig)
  have hCanon :=
    Link.canonical_realisesCore (L := macosLink) (hbits := rfl) (site :=
      (macosProgram run ctx.m).site addr decl.name) (cost := callee.cost) hSigOf
      (TypeSound.MeaningFits.representable _ (hRealSym.typed run.entry.reactorSig hSigOf))
      (by
        change (macosProgram run ctx.m).hiddenResult decl.name = _
        rw [Link.ProgramCode.hiddenResult, hSigOf, Option.any_some])
      hRealSym.appends
      (by
        have hCodeAt := hRealSym.code addr haddr; unfold Link.ProgramCode.canonical at hCodeAt
        rw [(macosProgram run ctx.m).calls_of_noC hRealSym.noC, hDecls.2.2.1] at hCodeAt
        exact hCodeAt)
  rw [show
      ((macosProgram run ctx.m).site addr decl.name).code =
        ((macosProgram run ctx.m).placementAt run.loaded.entry).code
      from rfl,
    show ((macosProgram run ctx.m).site addr decl.name).need = callee.need from
      hDecls.2.1] at hCanon
  refine
    ⟨callee, rfl, rfl, haddr, rfl, hCanon, Nat.zero_le _, hFitsStack, hBndStack, fun bound hb => ?_,
      hRealSym.noC addr haddr⟩
  obtain ⟨hBnd, hTerms, hLe⟩ := hBndStep bound hb
  exact ⟨decl.cost.const, by simp [callee, Core.Decl.bound, hBnd, List.isEmpty_iff.mpr hTerms], hLe⟩

private theorem macos_reactorCode_core {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (ml : MacosLinked (run.cUnits ++ run.units) run.entry run.built)
    (hEntOpt : ctx.opts.entry = "_start") {stubPos : Nat}
    (hStubAt : ctx.objects[stubPos]? = some ml.stub)
    (hInitFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.init = some ml.init)
    (hStepFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.step = some ml.step) :
    Nonempty (Link.ReactorCode macosLink run) := by
  obtain ⟨asm, stubBytes, hasm, hAlignedStart, hPatchedStart, hPieceStart, hStartAt⟩ :=
    macos_stub_placed ctx.m ml.stubOk hStubAt hEntOpt
  have hStepRealise := macos_steps_realise ctx
  have hInitName : ml.init.name = run.entry.init := by
    simpa [beq_iff_eq] using List.find?_some hInitFound
  have hStepName : ml.step.name = run.entry.step := by
    simpa [beq_iff_eq] using List.find?_some hStepFound
  have macosLink_stubStack_eq : macosLink.stubStack = A64.reactorStack := rfl
  have macosLink_stubSteps_eq : macosLink.stubSteps = A64.reactorSteps := rfl
  have hCodeStackEq :
    run.built.codeStack = macosLink.stubStack run.rootBytes + max ml.init.stack ml.step.stack :=
    macosLink_stubStack_eq ▸ ml.codeStack
  have hStackFits' :
    macosLink.stubStack run.rootBytes + max ml.init.stack ml.step.stack ≤ run.config.stackSize :=
    hCodeStackEq ▸ assumptions.stackFits
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ :=
    macos_entryCode ctx hStepRealise (macosLink.stubSteps run.rootBytes).1 (hInitName ▸ hInitFound)
      ml.initSig ml.initPlain
      (fun bound hb => by
        rw [ml.stackBound bound hb, hCodeStackEq];
        exact Nat.add_le_add_left (Nat.le_max_left _ _) _)
      (fun bound hb => by
        obtain ⟨hb1, _, ht1, _, hbe⟩ := ml.stepBound bound hb
        exact
          ⟨hb1, ht1, by
            rw [hbe, macosLink_stubSteps_eq];
            exact Nat.le_trans (Nat.le_max_left _ _) (Link.le_powerOfTwoAbove _)⟩)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left ml.init.stack ml.step.stack) _)
        hStackFits')
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ :=
    macos_entryCode ctx hStepRealise (macosLink.stubSteps run.rootBytes).2 (hStepName ▸ hStepFound)
      ml.stepSig ml.stepPlain
      (fun bound hb => by
        rw [ml.stackBound bound hb, hCodeStackEq];
        exact Nat.add_le_add_left (Nat.le_max_right _ _) _)
      (fun bound hb => by
        obtain ⟨_, hb2, _, ht2, hbe⟩ := ml.stepBound bound hb
        exact
          ⟨hb2, ht2, by
            rw [hbe, macosLink_stubSteps_eq];
            exact Nat.le_trans (Nat.le_max_right _ _) (Link.le_powerOfTwoAbove _)⟩)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right ml.init.stack ml.step.stack) _)
        hStackFits')
  exact
    ⟨Link.ReactorCode.mk ((macosProgram run ctx.m).placementAt run.loaded.entry) asm stubBytes
        initCallee stepCallee
        (by
          change A64.assemble _ = _; exact hasm)
        (by
          change run.loaded.entry % 4 = 0; exact hAlignedStart)
        (by
          change Backend.patchedBytes _ _ = _; exact hPatchedStart)
        hPieceStart hStartAt
        (ctx.m.userCode_in (A64.link_facts.loadEnv_executable run.oracle run.loaded))
        (hInitCalSym.trans hInitName) (hStepCalSym.trans hStepName) hInitCode hStepCode⟩

private def macos_progCtx_of_table {run : Link.HeadlineRun} {calls : List (String × Core.Sig)}
    (sites :
      ∀ steps,
        Link.Steps A64.macosToolchain run.units steps →
          Link.CallSites A64.macosToolchain steps calls)
    (table :
      Link.cEntries (run.built.cAddress A64.macosToolchain run.config) calls = .ok run.entries)
    (m :
      MacosLoadedLink run.built.objects { entry := "_start", cSymbols := run.built.cSymbols }
        run.built.image run.config run.loaded)
    {steps : List Link.CompileStep} (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hmeanOfNodup : (Link.declaredSymbols run.units).Nodup → Link.StepsMean .w64 run.meaning steps)
    (hLinks :
      Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
        .ok run.built)
    (hDeclEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (hObjAt :
      ∀ {stepIdx : Nat} {step : Link.CompileStep},
        steps[stepIdx]? = some step →
          ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object) :
    MacosProgCtx run :=
  let facts := Link.cEntries_facts table
  let hImported : ∀ site ∈ calls, ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports :=
    fun site member => by
    obtain ⟨step, stepMember, parts, partsOk, fn, fnMember, siteMember⟩ :=
      ((sites steps hcompiles) site).mp member
    obtain ⟨index, found⟩ := List.getElem?_of_mem stepMember
    obtain ⟨parts', stepFacts⟩ := (hcompiles.compile index step found).compiles.facts
    obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans partsOk)
    exact
      ⟨step.unit,
        List.mem_append_right _
          (by
            rw [hcompiles.units]; exact List.mem_map_of_mem stepMember),
        Driver.cImports_externs stepFacts.cImports fnMember
          (List.mem_map_of_mem (f := Prod.fst) siteMember)⟩
  let hSymAddrEq : ∀ s, run.built.cAddress A64.macosToolchain run.config s = m.link.symbolAddr s :=
    fun s => m.symbolAddr_eq_cAddress rfl rfl rfl s
  { m, compiles := hcompiles, stepsMean := hmeanOfNodup nodup, nodup, objAt := hObjAt,
    userSym := steps_plain_userSym m hcompiles.units hcompiles hObjAt,
    noCUser := fun sym hdecl addr hbelow haddr => by
      have hcNone :=
        Backend.MachEnv.cEntryAt_withC_none (A64.machEnv run.oracle run.loaded) (wordBits := 64)
          hbelow fun entry hmem heq => by
          obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
          obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
          exact
            Link.Build.cAddress_apart hLinks run.config sym (hDeclEq ▸ hdecl) unit unitMem site.1
              isImport addr (hSymAddrEq sym ▸ haddr) (heq ▸ siteAddr)
      simp [macosTarget, A64.target, Link.HeadlineRun.env, hcNone],
    impNoC := fun imp himp => by
      obtain ⟨_, hEach, _⟩ := m.imports_bounds; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
      have hSvc : run.loaded.imports[i].symbol ∈ Link.serviceSymbols A64.macosToolchain := by
        rw [(hEach i (by omega) hi).1]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp [Link.serviceSymbols, A64.macosToolchain, Os.macos, MachO.libSystemImports]
      have hpow : 2 ^ 47 < 2 ^ 64 := by decide
      have hImp64 : run.loaded.imports[i].entry < 2 ^ 64 := by
        have := (hEach i (by omega) hi).2.2.2; omega
      have hcNone :=
        Backend.MachEnv.cEntryAt_withC_none (A64.machEnv run.oracle run.loaded) (wordBits := 64)
          hImp64 fun entry hmem heq => by
          obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
          obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
          exact
            Link.Build.cAddress_osApart hLinks run.config _ hSvc unit unitMem site.1 isImport _
              (hSymAddrEq _ ▸ m.import_symbolAddr himp) (heq ▸ siteAddr)
      simp [macosTarget, A64.target, Link.HeadlineRun.env, hcNone],
    notDeclOfCImp := fun step hstepMem sym hImp => by
      have hc := (Link.Steps.cDefined hcompiles hLinks step hstepMem sym hImp).1
      rwa [hDeclEq] at hc,
    extCFn := fun {stepIdx step} hstepAt {parts} hpartsOk fn hfnMem sym sig hsite => by
      obtain ⟨entry, entryMem, addrIs, below, ofSig⟩ :=
        facts.site (sym, sig)
          (((sites steps hcompiles) (sym, sig)).mpr
            ⟨step, List.mem_of_getElem? hstepAt, parts, hpartsOk, fn, hfnMem, hsite⟩)
      have hEntryAt :=
        Backend.MachEnv.cEntryAt_withC_alone (A64.machEnv run.oracle run.loaded) entryMem
          (facts.unique entry entryMem) (wordBits := 64) below
      have hSymE : (macosProgram run m).symbolAddr sym = some entry.addr := by
        change m.link.symbolAddr sym = some entry.addr; exact hSymAddrEq sym ▸ addrIs
      refine
        Link.ProgramCode.CFn.of_claim macos_ccall (macosProgram run m)
          (fun addr haddr => by
            cases Option.some.inj (haddr.symm.trans hSymE); exact ⟨entry, hEntryAt, ofSig⟩)
          ⟨cCallMeaning run.oracle entry, by
            simp only [Link.ProgramCode.cMeaning, hSymE, Option.bind_some]
            change
              Option.map
                  (cCallMeaning ((A64.machEnv run.oracle run.loaded).withC run.entries).oracle)
                  (((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt entry.addr) =
                _
            rw [hEntryAt]
            exact
              congrArg some
                (congrArg (fun o => cCallMeaning o entry)
                  (A64.link_facts.loadEnv_oracle run.oracle run.loaded))⟩
          (Nat.zero_le _),
    genMeta := fun d hd hgen => by
      rw [hcompiles.units] at hd;
      simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hd
      obtain ⟨_, ⟨_, hsMem, rfl⟩, hdu⟩ := hd; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsMem
      exact
        (compileStep_generic_meta
              (hcompiles.compile j steps[j] (List.getElem?_eq_getElem hj)).compiles).1
          d hdu hgen }

/-- Build `Link.ReactorCode macosLink run` for programs that call C functions, using `CallSites`,
`Link.cEntries`, `Build.cAddress_apart`, and `Build.cAddress_osApart`. -/
private theorem macos_reactorCode_of_table {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) {calls : List (String × Core.Sig)}
    (sites :
      ∀ steps,
        Link.Steps A64.macosToolchain run.units steps →
          Link.CallSites A64.macosToolchain steps calls)
    (table :
      Link.cEntries (run.built.cAddress A64.macosToolchain run.config) calls = .ok run.entries) :
    Nonempty (Link.ReactorCode macosLink run) := by
  have hLinks := assumptions.links; obtain ⟨ml⟩ := linkUnits_macos hLinks
  have m :=
    Classical.choice
      (macosLoadedLink_of (opts := { entry := "_start", cSymbols := run.built.cSymbols }) rfl
        ml.linked (ml.executable ▸ assumptions.loads))
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps assumptions.compiles
  have hExportsEq :
    CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
    simp only [CompiledUnit.exports, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr fun c hc => assumptions.cDeclare c hc, List.nil_append]
  have hDeclEq :
    Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units := by
    simp only [Link.declaredSymbols, hExportsEq]
  have nodup : (Link.declaredSymbols run.units).Nodup := hDeclEq ▸ (Link.linkUnits_symbols hLinks).1
  have hObjAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object :=
    fun {stepIdx _} hstepAt =>
    ⟨run.cUnits.length + stepIdx, by
      have hlt : stepIdx < run.units.length := by
        rw [hcompiles.units, List.length_map]; exact (List.getElem?_eq_some_iff.mp hstepAt).1
      rw [ml.objects,
        List.getElem?_append_left
          (by
            simp; omega),
        List.getElem?_map, List.getElem?_append_right (by simp)]
      simp only [Nat.add_sub_cancel_left, hcompiles.units, List.getElem?_map, hstepAt]; rfl⟩
  let ctx := macos_progCtx_of_table sites table m hcompiles hmeanOfNodup hLinks hDeclEq nodup hObjAt
  exact
    macos_reactorCode_core ctx assumptions ml rfl (stubPos := run.cUnits.length + run.units.length)
      (by
        change run.built.objects[run.cUnits.length + run.units.length]? = some ml.stub
        rw [ml.objects, List.getElem?_append_right (by simp)]; simp)
      (hExportsEq ▸ ml.initFound) (hExportsEq ▸ ml.stepFound)

/-- Build `Link.ReactorCode macosLink run` from `HeadlineRun.Assumptions A64.macos run` when there
are no C units, C symbols, or C entries. -/
private theorem macos_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) (hNoCUnits : run.cUnits = [])
    (hNoCSyms : run.cSymbols = []) (hNoEntries : run.entries = []) :
    Nonempty (Link.ReactorCode macosLink run) :=
  macos_reactorCode_of_table assumptions (calls := [])
    (fun steps hcompiles site =>
      ⟨(fun h => by cases h), fun ⟨step, hstepMem, parts, hpartsOk, fn, hfnMem, hsite⟩ => by
        have hLinks : Link.linkUnits A64.macosToolchain run.units run.entry = .ok run.built := by
          have hL := assumptions.links; rwa [hNoCUnits, hNoCSyms, List.nil_append] at hL
        obtain ⟨idx, hstepAt⟩ := List.getElem?_of_mem hstepMem
        obtain ⟨parts', stepFacts⟩ := (hcompiles.compile idx step hstepAt).compiles.facts
        obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
        have hmemC : site.1 ∈ step.unit.cImports := by
          rw [stepFacts.cImports, Driver.cImports, List.mem_flatMap]
          exact ⟨fn, hfnMem, List.mem_map.mpr ⟨site, hsite, rfl⟩⟩
        rw [Link.Steps.noC hcompiles hLinks step hstepMem] at hmemC; cases hmemC⟩)
    (by
      simp [Link.cEntries, hNoEntries]; rfl)

/-! ## Reactor execution and the headline theorem on macOS -/

private theorem macosTarget_keptRegs_eq :
    macosTarget.keptRegs = [.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] :=
  rfl

private theorem macosTarget_argRegs_false_eq :
    macosTarget.kit.conv.argRegs false = [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] :=
  rfl

private theorem mem_keptRegs_ne :
    ∀ r ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      r ≠ .sp ∧ r ≠ .x0 :=
  fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr;
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private theorem macosTarget_exec_addImm_x0_sp_zero (s : MachState) (rootAddr : Nat)
    (h : s.regs .sp = some (BitVec.ofNat 64 rootAddr)) :
    macosTarget.exec s (.addImm .x0 .sp 0) = some (s.setReg .x0 (BitVec.ofNat 64 rootAddr)) := by
  change A64.execBasic s s.pc (.addImm .x0 .sp 0) = _;
  simp only [A64.execBasic, h, Bind.bind, Option.bind]
  change some { s.setReg .x0 (BitVec.ofNat 64 rootAddr + 0#64) with pc := s.pc } = _;
  rw [BitVec.add_zero]; rfl

private theorem roundUp16_dvd_16 (n : Nat) : 16 ∣ Backend.roundUp16 n :=
  ⟨(n + 15) / 16, by
    unfold Backend.roundUp16; omega⟩

private theorem frameHoldsRoot_le (rootBytes : Nat) : rootBytes ≤ A64.reactorStack rootBytes := by
  unfold A64.reactorStack Backend.roundUp16; omega

private theorem macosLink_stubStack_eq : macosLink.stubStack = A64.reactorStack :=
  rfl

/-- Each plain instruction of `macosTarget` takes at most one machine step. -/
private theorem macos_oneStep : macosTarget.OneStep :=
  fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
  macos_codeStep placed hrun hpc (SelTarget.stepCode_plain hget plain ran)

/-- Run the reactor's prologue on `macosTarget` from `start`, zeroing registers and the root on
the stack and setting `x0` to the root's address. -/
private theorem macos_prologue_runs {env : macosTarget.Env} {placement : Backend.Placement}
    {asm : Backend.AsmOut} {stub : ReactorStub} {top stackLow : Nat} {start : MachState}
    (placed : macosTarget.Placed env placement (A64.reactorInstrs stub) asm start.mem)
    (hpc : start.pc = SelTarget.codeAddr placement asm 0) (hrun : start.exitStatus = none)
    (hsp : start.regs .sp = some (BitVec.ofNat 64 top)) (halign : top % 16 = 0) (hlt : top < 2 ^ 63)
    (hroom : stackLow + A64.reactorStack stub.rootBytes ≤ top)
    (hwrit : start.mem.writable stackLow (top - stackLow) = true) :
    ∃ steps final,
      steps ≤ (A64.prologue stub.rootBytes).length ∧
        macosTarget.stepN env steps start = some final ∧
        final.pc = SelTarget.codeAddr placement asm (A64.prologue stub.rootBytes).length ∧
        final.exitStatus = none ∧
        final.regs .sp = some (BitVec.ofNat 64 (top - A64.reactorStack stub.rootBytes)) ∧
        final.regs .x0 = some (BitVec.ofNat 64 (top - A64.reactorStack stub.rootBytes)) ∧
        (∀ r ∈ macosTarget.keptRegs, (final.regs r).isSome = true) ∧
        final.world = start.world ∧
        final.mem.regions = start.mem.regions ∧
        final.mem.readBytes (top - A64.reactorStack stub.rootBytes) stub.rootBytes =
          List.replicate stub.rootBytes 0 ∧
        macosTarget.SpWithin env start steps (top - A64.reactorStack stub.rootBytes) top := by
  obtain ⟨final, whole, hexit, hspF, hx0F, hkeptF, hworldF, hregF, hbytesF⟩ :=
    A64.prologue_runsIn hsp halign hlt hroom hwrit
  obtain ⟨steps, hStepsLe, hStepN, hWithin⟩ :=
    SelTarget.RunsIn.machine_le macos_laws macos_oneStep (lift_runsIn whole) (start := 0)
      (fun i hi => by
        rw [Nat.zero_add]
        exact
          (congrArg (·[i]?) (A64.reactorInstrs_eq stub)).trans
            ((List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)))
      placed hrun
  have hWithPc :
    macosTarget.withPc start (SelTarget.codeAddr placement asm 0 macosTarget.wordBits) = start := by
    erw [← hpc]; exact macos_laws.withPc_pc start
  rw [hWithPc] at hStepN hWithin; rw [Nat.zero_add] at hStepN
  exact
    ⟨steps, _, hStepsLe, hStepN, rfl, hexit.trans hrun, hspF, hx0F, fun r hr =>
      hkeptF r
        (by
          change r ∈ macosTarget.keptRegs at hr; rwa [macosTarget_keptRegs_eq] at hr),
      hworldF, hregF, hbytesF, hWithin⟩

private theorem macos_placed {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    {mem : Memory} (hIn : macosLink.CodeIn (run.env macosLink) mem code.placement.code) :
    macosTarget.Placed (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm
      mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hIn⟩

private theorem macos_stackFits {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) : Link.StackFits macosLink run := by
  obtain ⟨ml⟩ := linkUnits_macos assumptions.links; have hSp := macos_stackPlaced_of assumptions
  have hStubLeFits : A64.reactorStack run.rootBytes ≤ run.config.stackSize :=
    Nat.le_trans (Nat.le_add_right _ (max ml.init.stack ml.step.stack))
      (ml.codeStack ▸ assumptions.stackFits)
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  refine
    ⟨hSp.2.1, by
      have := hSp.2.2.1.1; change 8 ≤ run.config.stackTop - run.config.stackSize; omega,
      hSp.2.2.1.2, by
      have := hSp.2.2.1.2; change run.config.stackTop < 2 ^ 64; omega, by
      rw [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow, hrb, macosLink_stubStack_eq]; omega,
      by
      rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq]; have := hSp.2.1;
      have := frameHoldsRoot_le run.rootBytes; omega⟩

private theorem macos_root_facts {run : Link.HeadlineRun}
    (loads : Loader.StackPlaced 0 run.config run.loaded) :
    run.rootAddr macosLink < 2 ^ 64 ∧
      (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat = run.rootAddr macosLink ∧
      (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat % 16 = 0 := by
  have hLtRoot : run.rootAddr macosLink < 2 ^ 64 := by
    have := loads.2.2.1.2; rw [Link.HeadlineRun.rootAddr]; omega
  have hRootNat : (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLtRoot]
  obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero loads.1
  obtain ⟨q2, hq2⟩ := roundUp16_dvd_16 run.rootBytes
  have hDvd16 : macosLink.stubStack run.rootBytes = 16 * (1 + q2) := by
    rw [macosLink_stubStack_eq]; simp [A64.reactorStack, hq2]; omega
  have hSub : run.config.stackTop - macosLink.stubStack run.rootBytes = 16 * (q1 - (1 + q2)) := by
    rw [hDvd16]; omega
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  exact
    ⟨hLtRoot, hRootNat, by
      rw [hRootNat, Link.HeadlineRun.rootAddr, hrb, hSub]; omega⟩

private theorem macos_stepN_succ {env : macosLink.Env} {steps : Nat} {s mid entry : MachState}
    (h1 : macosTarget.stepN env steps s = some mid) (h2 : macosTarget.step env mid = some entry) :
    macosLink.stepN env (steps + 1) s = some (entry : macosLink.State) :=
  (SelTarget.stepN_add macosTarget env steps 1 s).trans
    (by
      change (macosTarget.stepN env steps s).bind (macosTarget.stepN env 1) = some entry
      rw [h1]; change (macosTarget.step env mid).bind (macosTarget.stepN env 0) = some entry
      rw [h2]; rfl)

private theorem macos_call_entered {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (loads : Loader.StackPlaced 0 run.config run.loaded) {callee : Link.Callee}
    (reaches : code.CallReaches callee) {state : MachState} (inFrame : code.InFrame state)
    (x0Root : state.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))) {i : Nat}
    (hget : (A64.reactorInstrs run.stub)[i]? = some (macosTarget.kit.call callee.sym))
    (hpc : state.pc = SelTarget.codeAddr code.placement code.asm i) :
    ∃ entry,
      macosTarget.step (run.env macosLink) state = some entry ∧
        code.Entered callee (SelTarget.codeAddr code.placement code.asm (i + 1)) entry ∧
        macosTarget.world entry = macosTarget.world state ∧
        (∀ a, run.rootAddr macosLink ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
        macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes) (run.rootAddr macosLink)
          entry := by
  obtain ⟨hLtRoot, hRootNat, hAlign⟩ := macos_root_facts loads
  obtain ⟨entry, hStep, hPc, hSp, hRetAt, hKeptArgs, hMem, hRegions, hDef, hWorld, hRun⟩ :=
    macos_patterns.call_step (run.env macosLink) code.placement (A64.reactorInstrs run.stub)
      code.asm state i callee.sym callee.addr (BitVec.ofNat 64 (run.rootAddr macosLink))
      (macos_placed code inFrame.code) hget hpc inFrame.running reaches.placed reaches.noC
      inFrame.sp hAlign (Nat.zero_le _) rfl inFrame.defined
  have hSpNat : (run.entrySp macosLink).toNat = run.rootAddr macosLink := by
    change (BitVec.ofNat 64 (run.rootAddr macosLink) - 0#64).toNat = _; rwa [BitVec.sub_zero]
  have hArgsAt :
    macosTarget.ArgsAt false entry (run.entrySp macosLink + BitVec.ofNat macosLink.wordBits 0)
      [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)] := by
    refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
    · obtain rfl : k = 0 := by
        simp only [List.length_singleton] at hk2; omega
      have hRegAt0 : (macosTarget.kit.conv.argRegs false)[0]'hk1 = .x0 :=
        Option.some.inj
          ((List.getElem?_eq_getElem hk1).symm.trans
            (by
              rw [macosTarget_argRegs_false_eq]; rfl))
      rw [hRegAt0]
      exact
        (hKeptArgs false .x0
              (.inl
                (by
                  rw [macosTarget_argRegs_false_eq]; exact .head _))).trans
          x0Root
    · have hLen : (macosTarget.kit.conv.argRegs false).length = 8 := by
        rw [macosTarget_argRegs_false_eq]; rfl
      rw [hLen] at hk2; simp only [List.length_singleton] at hk1; omega
  have hRegions' : entry.mem.regions = state.mem.regions := hRegions
  have hWritStack :
    entry.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions hRegions' _ _).2]; exact inFrame.stack
  have hStackRoom :
    callee.need ≤ (run.entrySp macosLink).toNat ∧
      (macosTarget.mem entry).writable
          ((run.entrySp macosLink).toNat + macosTarget.retBytes - callee.need) callee.need =
        true := by
    have hFits := reaches.fits; have hSized := loads.2.1
    rw [hSpNat, show macosTarget.retBytes = 0 from rfl, Nat.add_zero]
    refine
      ⟨by
        simp only [Link.HeadlineRun.stackLow] at hFits; omega, ?_⟩
    rw [(SelTarget.access_of_regions hRegions _ _).2]
    exact
      SelTarget.writable_sub inFrame.stack
        (by
          simp only [Link.HeadlineRun.stackLow] at *; omega)
        (by
          have := Nat.sub_le run.config.stackTop (macosLink.stubStack run.rootBytes)
          change run.rootAddr macosLink ≤ run.config.stackTop at this
          simp only [Link.HeadlineRun.stackLow] at *; omega)
  refine
    ⟨entry, hStep,
      ⟨⟨hPc, hRun, hSp, by
          rw [hSpNat, show macosTarget.retBytes = 0 from rfl, Nat.add_zero, ← hRootNat];
          exact hAlign, hRetAt, hArgsAt, fun r hr => by
          rw [hKeptArgs false r (.inr hr)]; exact inFrame.kept r hr, hStackRoom, by
          rw [hSpNat, show macosTarget.retBytes = 0 from rfl, Nat.add_zero]; exact hLtRoot⟩,
        hDef, hWritStack, SelTarget.CodeIn.of_kept inFrame.code (macos_laws.step_kept _ _ _ hStep)⟩,
      hWorld, fun a _ => hMem a (by simp [Backend.inRange, show macosTarget.retBytes = 0 from rfl]),
      ⟨run.entrySp macosLink, hSp, by
        rw [hSpNat, show macosTarget.retBytes = 0 from rfl, Nat.sub_zero];
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩⟩

/-- The machine loop address right after `init` returns (`label 0`). -/
private def macosLoopAddr {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)

/-- The return address after `step` (`b 0`). -/
private def macosStepRet {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 4)

private theorem reactorInstrs_after_prologue (stub : ReactorStub) (k : Nat) (x : Instr)
    (h : [Instr.bl stub.init, .label 0, .addImm .x0 .sp 0, Instr.bl stub.step, .b 0][k]? = some x) :
    (A64.reactorInstrs stub)[(A64.prologue stub.rootBytes).length + k]? = some x := by
  rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h

/-- Start-state obligations for `A64.macos` programs under `macosLink`. -/
private theorem macos_start {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) : Link.StartOk macosLink run :=
  have hSp := macos_stackPlaced_of assumptions
  ⟨rfl, rfl, by
    change
      (if Reg.sp = Reg.sp then some (BitVec.ofNat macosLink.wordBits run.loaded.stackPointer)
        else none) =
        _
    simp [hSp.2.2.2.1]⟩

/-- Execution of the reactor prologue and first call to `init` on `macosLink`. -/
private theorem macos_initEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.init) :
    Link.InitEnters code (macosLoopAddr code) := by
  have hSp := macos_stackPlaced_of assumptions; have hStart := macos_start assumptions
  have hWrit :
    (macosLink.start run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    change
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        have := hSp.2.1; omega]
    exact hSp.2.2.2.2
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  have hRoom : run.stackLow + A64.reactorStack run.rootBytes ≤ run.config.stackTop := by
    obtain ⟨ml⟩ := linkUnits_macos assumptions.links
    have :=
      Nat.le_trans
        (Nat.le_add_right (A64.reactorStack run.rootBytes) (max ml.init.stack ml.step.stack))
        (ml.codeStack ▸ assumptions.stackFits)
    have := hSp.2.1; simp only [Link.HeadlineRun.stackLow] at *; omega
  obtain
    ⟨steps1, mid, hLe1, hStepN1, hPc1, hRun1, hSp1, hX01, hKept1, hWorld1, hReg1, hBytes1,
      hWithin1⟩ :=
    macos_prologue_runs (macos_placed code code.codeIn) code.start.symm hStart.running hStart.sp
      hSp.1
      (by
        have := hSp.2.2.1.2; omega)
      hRoom hWrit
  have hGetCall :
    (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length]? =
      some (macosTarget.kit.call code.init.sym) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      code.initSym];
    rfl
  obtain ⟨entry, hStepCall, hEntered, hWorldCall, hBytesKept, hSpInEntry⟩ :=
    macos_call_entered code hSp hReaches
      ⟨hRun1, hSp1, hKept1, (SelTarget.access_of_regions hReg1 _ _).2 ▸ hWrit, fun _ => rfl,
        SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN macos_laws steps1 hStepN1)⟩
      hX01 hGetCall hPc1
  have hStepN2 := macos_stepN_succ hStepN1 hStepCall
  have hwb : macosLink.wordBits = 64 := rfl
  have hLt : run.rootAddr macosLink < 2 ^ macosLink.wordBits := (macos_root_facts hSp).1
  refine
    ⟨steps1 + 1, entry, Nat.succ_pos _, by
      have hBnd := Nat.add_le_add_right hLe1 1;
      change steps1 + 1 ≤ (A64.reactorSteps run.rootBytes).1
      simp only [A64.prologue, A64.pushRecord, A64.zeroRoot_length, A64.reactorSteps,
        List.length_append, List.length_map, List.length_cons, List.length_nil] at hBnd ⊢;
      omega, hStepN2, hEntered, hWorldCall.trans hWorld1,
      (Link.Memory.readBytes_congr fun i _ => hBytesKept _ (Nat.le_add_right _ _)).trans
        (by
          rw [← macosLink_stubStack_eq] at hBytes1; exact hBytes1),
      SelTarget.SpWithin.append
        (hWithin1.widen
          (by
            rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq]; exact Nat.sub_le _ _)
          (Nat.le_refl _))
        hStepN1
        (SelTarget.SpWithin.one
          ⟨BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink), hSp1, by
            rw [show macosLink.retBytes = 0 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
            exact
              ⟨Nat.sub_le _ _, by
                rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq]; omega⟩⟩
          hStepCall
          (hSpInEntry.widen (Nat.le_refl _)
            (by
              rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq]; omega)))⟩

/-- Execution of the reactor loop preamble and call to `step` on `macosLink`. -/
private theorem macos_stepEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.step) :
    Link.StepEnters code (macosLoopAddr code) (macosStepRet code) 1 := by
  intro state inFrame atLoop; have hSp := macos_stackPlaced_of assumptions
  have hFits := macos_stackFits assumptions
  let midRaw : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink))
  let mid : MachState :=
    { midRaw with
      pc := SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3) }
  have hAddrLbl :
    SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
      macosLoopAddr code := by
    simpa [show BitVec.ofNat 64 (A64.fixedAsm.size (.label 0)) = 0 from rfl, Nat.add_assoc,
      macosLoopAddr] using
      FixedAsm.codeAddr_succ code.assembled (reactorInstrs_after_prologue run.stub 1 (.label 0) rfl)
        code.placement
  have hSpState : (state : MachState).regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) :=
    inFrame.sp
  obtain ⟨steps1, hLe1, hStepN1, hSpKeep1⟩ :=
    macos_oneStep (run.env macosLink) code.placement _ code.asm state
      ((A64.prologue run.rootBytes).length + 2) (.addImm .x0 .sp 0) midRaw
      (macos_placed code inFrame.code) inFrame.running (atLoop.trans hAddrLbl.symm)
      (reactorInstrs_after_prologue run.stub 2 _ rfl) rfl
      (macosTarget_exec_addImm_x0_sp_zero state _ hSpState)
  have hMidSp : mid.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simpa [mid, midRaw, MachState.setReg] using hSpState
  have hMidKept : ∀ r ∈ macosTarget.keptRegs, (mid.regs r).isSome = true := fun r hr => by
    let r' : Reg := r;
    have hr' :
      r' ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg) := by
      change r' ∈ macosTarget.keptRegs at hr; rwa [macosTarget_keptRegs_eq] at hr
    have hKept := inFrame.kept r hr; change (state.regs r').isSome = true at hKept;
    change (mid.regs r').isSome = true;
    simpa [mid, midRaw, MachState.setReg, (mem_keptRegs_ne r' hr').2] using hKept
  have hGetStep :
    (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 3]? =
      some (macosTarget.kit.call code.step.sym) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _), code.stepSym]
    simp [Nat.add_sub_cancel_left]; rfl
  obtain ⟨entry, hStepCall, hEntered, hWorldCall, hBytesKept, hSpInEntry⟩ :=
    macos_call_entered code hSp hReaches
      (⟨inFrame.running, hMidSp, hMidKept, inFrame.stack, fun _ => rfl, inFrame.code⟩ :
        code.InFrame mid)
      (by simp [mid, midRaw, MachState.setReg]) hGetStep rfl
  have hStepN2 := macos_stepN_succ hStepN1 hStepCall
  have hwb : macosTarget.wordBits = 64 := rfl
  have hLt : run.rootAddr macosLink < 2 ^ macosTarget.wordBits := (macos_root_facts hSp).1
  have hSpInState :
    macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes) (run.rootAddr macosLink)
      state :=
    ⟨BitVec.ofNat macosTarget.wordBits (run.rootAddr macosLink), inFrame.sp, by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩⟩
  refine
    ⟨steps1 + 1, entry, Nat.succ_pos _, by
      change steps1 + 1 + 1 ≤ (A64.reactorSteps run.rootBytes).2; simp [A64.reactorSteps]; omega,
      hStepN2, by simpa [macosStepRet, Nat.add_assoc] using hEntered, hWorldCall, hBytesKept,
      fun k inner hk hreach => ?_⟩
  by_cases hLtK : k < steps1
  · exact hSpInState.of_sp (hSpKeep1 k inner hLtK hreach)
  · obtain rfl | rfl : k = steps1 ∨ k = steps1 + 1 := by omega
    · cases Option.some.inj (hStepN1.symm.trans hreach)
      exact
        hSpInState.of_sp
          (by
            change mid.regs .sp = (state : MachState).regs .sp; rw [hMidSp, hSpState])
    · cases Option.some.inj (hStepN2.symm.trans hreach); exact hSpInEntry

private theorem macosTarget_stepCode_jump (instrs : List macosTarget.Instr) (pc targetPc : Nat)
    (state : macosTarget.State) (l : Nat) (hget : (instrs : List Instr)[pc]? = some (.b l))
    (hlbl : macosTarget.labelIndex instrs l = some targetPc) :
    macosTarget.stepCode instrs pc state = some { pc := targetPc, state := state } := by
  unfold SelTarget.stepCode; have hget' : instrs[pc]? = some (Instr.b l : macosTarget.Instr) := hget
  have hCtl : macosTarget.ctl (Instr.b l : macosTarget.Instr) = .jump l := rfl
  rw [hget']; dsimp only; rw [hCtl]; dsimp only; rw [hlbl]; rfl

/-- Return jump back to the reactor loop top on `macosLink`. -/
private theorem macos_stepReturns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) :
    Link.StepReturns code (macosStepRet code) (macosLoopAddr code) 1 := by
  intro state inFrame atRet; have hFits := macos_stackFits assumptions
  obtain ⟨steps, hLe, hStepN, hSpKeep⟩ :=
    macos_codeStep (macos_placed code inFrame.code) inFrame.running atRet
      (macosTarget_stepCode_jump _ _ _ state 0 (reactorInstrs_after_prologue run.stub 4 _ rfl)
        (by
          rw [labelIndex_pt]; exact A64.labelIndex_loop run.stub))
  have hwb : macosTarget.wordBits = 64 := rfl
  have hLt : run.rootAddr macosLink < 2 ^ macosTarget.wordBits := by
    have := hFits.below; change run.config.stackTop - A64.reactorStack run.rootBytes < _; rw [hwb]
    omega
  have hSpInState : macosTarget.SpIn (run.rootAddr macosLink) (run.rootAddr macosLink) state :=
    ⟨BitVec.ofNat macosTarget.wordBits (run.rootAddr macosLink), inFrame.sp, by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  refine
    ⟨steps, { (state : MachState) with pc := macosLoopAddr code }, hLe, hStepN,
      ⟨inFrame.running, inFrame.sp, inFrame.kept, inFrame.stack, fun _ => rfl, inFrame.code⟩, rfl,
      rfl, rfl, fun k inner hk hreach => ?_⟩
  by_cases hLtK : k < steps; · exact hSpInState.of_sp (hSpKeep k inner hLtK hreach)
  obtain rfl : k = steps := (by omega); rw [← Option.some.inj (hStepN.symm.trans hreach)]
  exact hSpInState.of_sp rfl

/-- A complete reactor runner specification for `A64.macos` over `macosLink`, mirroring
`Link.ReactorRun` for `HeadlineRun.Assumptions A64.macos`. -/
private structure MacosReactorRun where
  /-- address in the reactor stub to which `init` returns and around which `step` loops -/
  loopAddr : {run : Link.HeadlineRun} → Link.ReactorCode macosLink run → BitVec 64
  /-- return address in the reactor stub for calls to `step` -/
  stepRet : {run : Link.HeadlineRun} → Link.ReactorCode macosLink run → BitVec 64
  /-- steps between `step` returning and the loop top (`b 0`) -/
  tailSteps : Nat → Nat
  /-- the reactor frame fits at least `rootBytes` bytes -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ macosLink.stubStack rootBytes
  /-- start-state facts -/
  start :
    ∀ {run : Link.HeadlineRun},
      Link.HeadlineRun.Assumptions A64.macos run → Link.StartOk macosLink run
  /-- prologue + call to `init` -/
  initEnters :
    ∀ {run : Link.HeadlineRun},
      Link.HeadlineRun.Assumptions A64.macos run →
        ∀ code : Link.ReactorCode macosLink run,
          code.CallReaches code.init → Link.InitEnters code (loopAddr code)
  /-- setup + call to `step` -/
  stepEnters :
    ∀ {run : Link.HeadlineRun},
      Link.HeadlineRun.Assumptions A64.macos run →
        ∀ code : Link.ReactorCode macosLink run,
          code.CallReaches code.step →
            Link.StepEnters code (loopAddr code) (stepRet code) (tailSteps run.rootBytes)
  /-- return jump back to loop top -/
  stepReturns :
    ∀ {run : Link.HeadlineRun},
      Link.HeadlineRun.Assumptions A64.macos run →
        ∀ code : Link.ReactorCode macosLink run,
          Link.StepReturns code (stepRet code) (loopAddr code) (tailSteps run.rootBytes)

/-- **The AArch64 macOS reactor runner**, proving that `A64.reactorInstrs` implements the reactor
loop on `A64.macosStep`. Referenced by `A64.macosToolchain.entryCode`. -/
private def macosReactorRun : MacosReactorRun
    where
  loopAddr := macosLoopAddr; stepRet := macosStepRet; tailSteps := fun _ => 1
  frameHoldsRoot := fun rootBytes => by
    rw [macosLink_stubStack_eq]; exact frameHoldsRoot_le rootBytes
  start := macos_start; initEnters := fun h => macos_initEnters h;
  stepEnters := fun h => macos_stepEnters h; stepReturns := fun h => macos_stepReturns h

private theorem macos_callee_ok {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {stubSteps : Nat} {callee : Link.Callee}
    (entry : Link.EntryCode macosLink run code.placement stubSteps callee) :
    Link.ReactorCode.Callee.Ok code callee :=
  have hSp := macos_stackPlaced_of assumptions
  have ⟨_, _, _, hConv⟩ := Link.linkUnits_root assumptions.links
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  ⟨⟨entry.placed, entry.noC, entry.room, by
      change
        run.config.stackTop - run.config.stackSize + callee.need ≤
          run.config.stackTop - macosLink.stubStack run.rootBytes
      have := entry.fits; rw [hrb] at this; have := hSp.2.1; omega, by
      have := hSp.2.2.1.1; change 8 ≤ run.config.stackTop - run.config.stackSize; omega⟩,
    entry.hbits, entry.realises, hConv⟩

private theorem macos_rootMemView {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (fits : Link.StackFits macosLink run) {callee : Link.Callee}
    (calleeOk : Link.ReactorCode.Callee.Ok code callee) {ret : BitVec 64} {entry : MachState}
    (entered : code.Entered callee ret entry) {root : Core.Val} {bytes : List UInt8}
    (encoded : Core.Ty.encode .w64 run.entry.root root = some bytes)
    (held : entry.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes) :
    let linMem : Memory :=
      { bytes := entry.mem.bytes,
        regions := [{ base := run.rootAddr macosLink, size := run.rootBytes, writable := true }] }
    (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink ∧
      Backend.MemView linMem entry.mem
        (fun a => false || Link.callStack macosLink (run.entrySp macosLink) callee.need a) ∧
      [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)].map BitVec.toNat =
        [run.rootAddr macosLink] ∧
      Lower.callView macosLink.width run.entry.reactorSig Link.reactorConvention [root]
          [run.rootAddr macosLink] linMem =
        { represents := true,
          spans :=
            [{ addr := run.rootAddr macosLink, len := bytes.length, exclusive := true }] } := by
  have hwb : macosLink.wordBits = 64 := rfl
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  have hBytesLen : bytes.length = run.rootBytes :=
    (Core.Ty.encode_roundTrip .w64 run.entry.root root bytes encoded).1
  let linMem : Memory :=
    { bytes := entry.mem.bytes,
      regions := [{ base := run.rootAddr macosLink, size := run.rootBytes, writable := true }] }
  have hLt : run.rootAddr macosLink < 2 ^ 64 := by
    have := fits.below; have := fits.root
    rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *; omega
  have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
    change (BitVec.ofNat 64 (run.rootAddr macosLink) - BitVec.ofNat 64 0).toNat + 0 = _
    rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.add_zero]
  have hNeedLe : callee.need ≤ run.rootAddr macosLink := by
    have := calleeOk.reaches.fits; rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *;
    omega
  have hView :
    Backend.MemView linMem entry.mem
      (fun a => false || Link.callStack macosLink (run.entrySp macosLink) callee.need a) := by
    refine ⟨fun _ _ => rfl, fun addr hRead => ?_, fun addr hWrit => ?_⟩
    · simp only [Memory.readable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
        List.any_cons, List.any_nil, Bool.or_false, linMem, Region.contains, Bool.and_eq_true,
        decide_eq_true_eq, Nat.add_zero] at hRead
      exact
        ⟨Memory.readable_of_writable
            (SelTarget.writable_sub entered.stack (at_ := addr) (size := 1)
              (by
                have := fits.frame;
                rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *; omega)
              (by
                have := fits.root; rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *;
                omega)),
          by
          simp only [Link.callStack, Backend.inRange, hSpNat, Bool.false_or, Bool.and_eq_false_iff,
            decide_eq_false_iff_not];
          right; omega⟩
    · simp only [Memory.writable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
        List.any_cons, List.any_nil, Bool.or_false, linMem, Region.contains, Bool.and_eq_true,
        decide_eq_true_eq, Nat.add_zero] at hWrit
      exact
        SelTarget.writable_sub entered.stack (at_ := addr) (size := 1)
          (by
            have := fits.frame; rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *;
            omega)
          (by
            have := fits.root; rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *;
            omega)
  have hLinWrit : linMem.writable (run.rootAddr macosLink) bytes.length = true := by
    simp only [Memory.writable, List.all_eq_true, List.mem_range, List.any_cons, List.any_nil,
      Bool.or_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq, linMem]
    intro _ _; exact ⟨trivial, by omega, by omega⟩
  have hRootNat :
    (BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hwb ▸ hLt)]
  have hLinHeld : linMem.readBytes (run.rootAddr macosLink) bytes.length = bytes :=
    (Link.Memory.readBytes_congr fun _ _ => rfl).trans held
  have hViewRoot :
    Lower.callView macosLink.width run.entry.reactorSig Link.reactorConvention [root]
        [run.rootAddr macosLink] linMem =
      { represents := true,
        spans :=
          [{ addr := run.rootAddr macosLink, len := bytes.length, exclusive := true }] } := by
    have hLt64 : run.rootAddr macosLink + bytes.length ≤ 2 ^ 64 := by
      have := fits.below; have := fits.root
      rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *; omega
    have hw : macosLink.width = .w64 := rfl; rw [hw]
    simpa [Link.ProgramEntry.reactorSig] using
      Link.callView_root (rootTy := run.entry.root) encoded hLinHeld hLinWrit hLt64
  exact ⟨hSpNat, hView, by simp [hRootNat], hViewRoot⟩

private theorem macos_call_answers {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (fits : Link.StackFits macosLink run) {callee : Link.Callee}
    (calleeOk : Link.ReactorCode.Callee.Ok code callee) {ret : BitVec 64} {entry : MachState}
    (entered : code.Entered callee ret entry) {root : Core.Val} {bytes : List UInt8}
    (encoded : Core.Ty.encode .w64 run.entry.root root = some bytes)
    (held : entry.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes) {r : Core.CallResult}
    (called : callee.meaning [root] (macosLink.world entry) = some r) :
    ∃ steps final,
      macosLink.stepN (run.env macosLink) steps entry = some final ∧
        (∀ c, callee.cost = some c → steps ≤ c) ∧
        macosLink.SpWithin (run.env macosLink) entry steps (run.rootAddr macosLink - callee.need)
          (run.rootAddr macosLink) ∧
        code.CallEnds ret r final := by
  have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
  let linMem : Memory :=
    { bytes := entry.mem.bytes,
      regions := [{ base := run.rootAddr macosLink, size := run.rootBytes, writable := true }] }
  obtain ⟨hSpNat, hView, hArgsNat, hViewRoot⟩ :=
    macos_rootMemView fits calleeOk entered encoded held
  have hHidFalse : Lower.Convention.hiddenOf macosLink.width run.entry.reactorSig = false := by
    have hw : macosLink.width = .w64 := rfl
    have hc := calleeOk.conv; rw [hw] at hc ⊢
    simp [Lower.Convention.hiddenOf, hc, Link.reactorConvention, Lower.ResultClass.isHidden]
  obtain ⟨outcome, steps, final, hRepr, hStepN, hExit, hWithin, hCost⟩ :=
    calleeOk.realises entry (run.entrySp macosLink) ret
      [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)] linMem (fun _ => false)
      Link.reactorConvention [root] r entered.code (hHidFalse ▸ entered.entryOk) hView
      entered.defined calleeOk.conv (by rw [hArgsNat, hViewRoot]) called
  refine ⟨steps, final, hStepN, hCost, by rwa [hSpNat] at hWithin, ?_⟩
  rcases hExit with hOk | hEarly
  · left
    have hSpFinal : final.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
      have h := hOk.spKept
      change
        (final : MachState).regs .sp =
          some
            (BitVec.ofNat 64 (run.rootAddr macosLink) - BitVec.ofNat 64 macosTarget.retBytes +
              BitVec.ofNat 64 macosTarget.retBytes) at h
      simpa [show macosTarget.retBytes = 0 from rfl] using h
    refine
      ⟨⟨hOk.running, hSpFinal, fun reg hr => by
          rw [hOk.kept reg hr]; exact entered.entryOk.keptDefined reg hr,
          (SelTarget.access_of_regions hOk.regions _ _).2 ▸ entered.stack, hOk.defined,
          SelTarget.CodeIn.of_kept entered.code
            (SelTarget.MemKept.of_stepN macos_laws steps hStepN)⟩,
        hOk.pc, hOk.world.trans hRepr.world, fun root' hFinals => ?_⟩
    have hFinRepr := hRepr.finals; rw [hFinals, hArgsNat, hViewRoot] at hFinRepr
    obtain ⟨bytes', hEnc', hReadOut⟩ := Link.finalsRepresent_root hFinRepr
    refine ⟨bytes', hEnc', Link.Memory.readBytes_eq_iff.mpr fun i hi => ?_⟩
    have hBytesLen' : bytes'.length = run.rootBytes :=
      (Core.Ty.encode_roundTrip .w64 run.entry.root root' bytes' hEnc').1
    have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
      have hwb : macosLink.wordBits = 64 := rfl
      have hLt : run.rootAddr macosLink < 2 ^ 64 := by
        have := fits.below; have := fits.root
        rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *; omega
      change (BitVec.ofNat 64 (run.rootAddr macosLink) - BitVec.ofNat 64 0).toNat + 0 = _
      rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.add_zero]
    have hNeedLe : callee.need ≤ run.rootAddr macosLink := by
      have := calleeOk.reaches.fits
      rw [Link.HeadlineRun.rootAddr, hrb, macosLink_stubStack_eq] at *; omega
    have hOutRange :
      Backend.inRange ((run.entrySp macosLink).toNat + macosLink.retBytes - callee.need) callee.need
          (run.rootAddr macosLink + i) =
        false := by
      simp only [Backend.inRange, hSpNat, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hMemByte := hOk.mem (run.rootAddr macosLink + i) hOutRange
    simp only [Bool.false_eq_true, ↓reduceIte] at hMemByte
    exact hMemByte.trans (Link.Memory.readBytes_eq_iff.mp hReadOut i hi)
  · have hw : outcome.world = r.world := hRepr.world
    exact Or.inr ⟨hEarly.ended, by simpa [hw] using hEarly.eventsPrefix⟩

private theorem macos_stepN_events {env : macosLink.Env} (adds : macosLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state last : macosLink.State},
      macosLink.exitStatus state = none →
        macosLink.stepN env steps state = some last →
        ∃ events,
          macosLink.world last = macosLink.world state ++ events ∧
            Link.StepEvents events (macosLink.exitStatus last).isSome
  | 0, state, _, running, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran; subst ran
    exact
      ⟨[], by simp, by
        simp [Link.StepEvents, Link.Reactor.cutAtExit,
          show (macosLink.exitStatus state).isSome = false by
              change macosTarget.exitStatus state = none at running; simp [running]]⟩
  | steps + 1, state, last, _, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran;
    obtain ⟨middle, stepped, rest⟩ := ran; obtain ⟨-, first, grown, cut⟩ := adds _ _ stepped
    cases ended : macosLink.exitStatus middle with
    | some _ =>
      cases steps with
      | zero =>
        simp only [Backend.SelTarget.stepN, Option.some.injEq] at rest; subst rest
        have hEnd : (macosLink.exitStatus middle).isSome = true := by
          change ((middle : MachState).exitStatus).isSome = true;
          simp [show (middle : MachState).exitStatus = _ from ended]
        exact
          ⟨first, grown, by
            rw [hEnd]; exact hEnd ▸ cut⟩
      | succ
        steps =>
        have hNone : macosTarget.step env middle = none :=
          macosStep_ended
            (by
              change (middle : MachState).exitStatus = _ at ended; simp [ended])
        change (macosTarget.step env middle).bind (macosTarget.stepN env steps) = some last at rest;
        rw [hNone] at rest; cases rest
    | none =>
      obtain ⟨later, grown', cut'⟩ := macos_stepN_events adds ended rest
      have hNot : (macosLink.exitStatus middle).isSome = false := by
        change ((middle : MachState).exitStatus).isSome = false;
        simp [show (middle : MachState).exitStatus = _ from ended]
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩;
      unfold Link.StepEvents at cut' ⊢; rw [Link.cutAtExit_append later (hNot ▸ cut), cut']

private theorem macos_after_call {run : Link.HeadlineRun}
    (adds : macosLink.StepsAddEvent (run.env macosLink)) (code : Link.ReactorCode macosLink run)
    {loop : BitVec 64} {state last : macosLink.State} {steps : Nat} {root' : Core.Val}
    {world world' : World} (ran : macosLink.stepN (run.env macosLink) steps state = some last)
    (running : macosLink.exitStatus state = none) (atWorld : macosLink.world state = world)
    (ends :
      (code.InFrame last ∧
          macosLink.pc last = loop ∧
          macosLink.world last = world' ∧
          ∃ bytes,
            Core.Ty.encode .w64 run.entry.root root' = some bytes ∧
              (macosLink.mem last).readBytes (run.rootAddr macosLink) bytes.length = bytes) ∨
        ((macosLink.exitStatus last).isSome = true ∧ macosLink.world last <+: world'))
    (lastIn : macosLink.SpIn code.lowest run.config.stackTop last) :
    (run.machine macosLink).StarN steps state
        (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1 last ∧
      code.Match loop
        (if (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).2 = true then
          .ended (world ++ (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1)
        else .running root' world')
        last := by
  obtain ⟨events, grown, cut⟩ := macos_stepN_events adds running ran;
  obtain ⟨events', grown', star⟩ := Link.starN_of_stepN adds ran
  obtain rfl : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  rcases ends with ⟨inFrame, atLoop, atWorld', hasRoot⟩ | ⟨ended, pref⟩
  · have hRunLast : (macosLink.exitStatus last).isSome = false := by
      have hR : macosLink.exitStatus last = none := inFrame.running
      change ((last : MachState).exitStatus).isSome = false
      simp [show (last : MachState).exitStatus = none from hR]
    rw [show Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) = (events', false)
        by
        rw [← atWorld', grown', atWorld, List.drop_left]; exact hRunLast ▸ cut]
    exact ⟨star, inFrame, atLoop, atWorld', hasRoot⟩
  · obtain ⟨others, othersEq⟩ := pref
    rw [show Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) = (events', true)
        by
        rw [← othersEq, grown', atWorld, List.append_assoc, List.drop_left]
        exact Link.cutAtExit_ended_append others (by rw [cut, ended])]
    exact ⟨star, ended, by rw [← atWorld, ← grown'], lastIn⟩

private theorem macos_answers_init {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (adds : macosLink.StepsAddEvent (run.env macosLink)) (code : Link.ReactorCode macosLink run)
    {root : Core.Val} {world : World} {next : Link.Reactor.State} {state : macosLink.State}
    {events : List Event} (matched : code.Match (macosLoopAddr code) (.beforeInit root world) state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.beforeInit root world) =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine macosLink).StarN steps state events state' ∧
        code.Match (macosLoopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        macosLink.SpWithin (run.env macosLink) state steps code.lowest run.config.stackTop := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop := by
    have := fits.root; omega
  have initOk := macos_callee_ok assumptions code code.initCode
  have lowestBelow : code.lowest ≤ run.rootAddr macosLink - code.init.need := by
    simp only [Link.ReactorCode.lowest]; omega
  obtain ⟨rfl, rfl, zeroBytes⟩ := matched
  obtain ⟨root', world', called, transition⟩ := Link.Reactor.call_some stepped; cases transition
  have hStart := macos_start assumptions
  obtain ⟨steps1, entry, _, _, ran1, entered, world1, read1, within1⟩ :=
    macos_initEnters assumptions code initOk.reaches
  obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
    macos_call_answers fits initOk entered zeroBytes
      (by
        simpa [macosTarget, A64.target,
          show run.rootBytes macosLink.width = run.rootBytes from rfl] using read1)
      (by
        rw [code.initCode.meaning, code.initSym, world1, hStart.world]; exact called)
  have ran :
    macosLink.stepN (run.env macosLink) (steps1 + steps2) (macosLink.start run.loaded) =
      some final := by
    rw [SelTarget.stepN_add, ran1, Option.bind_some]; exact ran2
  obtain ⟨star, matched'⟩ :=
    macos_after_call adds code ran hStart.running hStart.world
      (ends.imp (fun ⟨f2, p2, w2, fin2⟩ => ⟨f2, p2, w2, fin2 root' rfl⟩) id)
      ((within2 _ _ (Nat.le_refl _) ran2).widen lowestBelow rootBelow)
  refine
    ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_,
      SelTarget.SpWithin.append
        (within1.widen
          (by
            have := initOk.reaches.room; omega)
          (Nat.le_refl _))
        ran1 (within2.widen lowestBelow rootBelow)⟩
  obtain ⟨cost, costIs, _⟩ := code.initCode.steps bound hasBound; have := cost2 cost costIs; omega

private theorem macos_answers_running {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (adds : macosLink.StepsAddEvent (run.env macosLink)) (code : Link.ReactorCode macosLink run)
    {root : Core.Val} {world : World} {next : Link.Reactor.State} {state : macosLink.State}
    {events : List Event} (matched : code.Match (macosLoopAddr code) (.running root world) state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.running root world) =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine macosLink).StarN steps state events state' ∧
        code.Match (macosLoopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        macosLink.SpWithin (run.env macosLink) state steps code.lowest run.config.stackTop := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop := by
    have := fits.root; omega
  have stepOk := macos_callee_ok assumptions code code.stepCode
  have lowestBelow : code.lowest ≤ run.rootAddr macosLink - code.step.need := by
    simp only [Link.ReactorCode.lowest]; omega
  obtain ⟨frame, atLoop, atWorld, bytes, encoded, held⟩ := matched
  obtain ⟨root', world', called, transition⟩ := Link.Reactor.call_some stepped; cases transition
  obtain ⟨steps1, entry, _, _, ran1, entered, world1, bytesKept, within1⟩ :=
    macos_stepEnters assumptions code stepOk.reaches state frame atLoop
  obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
    macos_call_answers fits stepOk entered encoded
      ((Link.Memory.readBytes_congr fun i _ => bytesKept _ (Nat.le_add_right _ _)).trans held)
      (by
        rw [code.stepCode.meaning, code.stepSym, world1, atWorld]; exact called)
  have ran12 : macosLink.stepN (run.env macosLink) (steps1 + steps2) state = some final := by
    rw [SelTarget.stepN_add, ran1, Option.bind_some]; exact ran2
  have within12 :=
    SelTarget.SpWithin.append
      (within1.widen
        (by
          have := stepOk.reaches.room; omega)
        rootBelow)
      ran1 (within2.widen lowestBelow rootBelow)
  rcases ends with ⟨frame2, ret2, world2, finals2⟩ | ended
  · obtain ⟨steps3, next3, _, ran3, frame3, atLoop3, world3, mem3, within3⟩ :=
      macos_stepReturns assumptions code final frame2 ret2
    have ran :
      macosLink.stepN (run.env macosLink) (steps1 + steps2 + steps3) state = some next3 := by
      rw [SelTarget.stepN_add, ran12, Option.bind_some]; exact ran3
    have next3In : macosLink.SpIn code.lowest run.config.stackTop next3 :=
      ⟨BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink), frame3.sp, by
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt
            (Nat.lt_of_le_of_lt rootBelow (Nat.lt_of_le_of_lt fits.below (by decide)))]
        exact
          ⟨by
            simp only [Link.ReactorCode.lowest]; omega, rootBelow⟩⟩
    obtain ⟨star, matched'⟩ :=
      macos_after_call adds code ran frame.running atWorld
        (Or.inl
          ⟨frame3, atLoop3, world3.trans world2, by
            obtain ⟨bs, enc, h⟩ := finals2 root' rfl;
            exact
              ⟨bs, enc, by
                rw [mem3]; exact h⟩⟩)
        next3In
    refine
      ⟨steps1 + steps2 + steps3, next3, by omega, star, matched', fun bound hasBound => ?_,
        SelTarget.SpWithin.append within12 ran12
          (within3.widen
            (by
              simp only [Link.ReactorCode.lowest]; omega)
            rootBelow)⟩
    obtain ⟨cost, costIs, _⟩ := code.stepCode.steps bound hasBound; have := cost2 cost costIs; omega
  · obtain ⟨star, matched'⟩ :=
      macos_after_call adds code ran12 frame.running atWorld (Or.inr ended)
        ((within2 _ _ (Nat.le_refl _) ran2).widen lowestBelow rootBelow)
    refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, within12⟩
    obtain ⟨cost, costIs, _⟩ := code.stepCode.steps bound hasBound; have := cost2 cost costIs; omega

private theorem macos_answers {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (adds : macosLink.StepsAddEvent (run.env macosLink)) (code : Link.ReactorCode macosLink run)
    {source next : Link.Reactor.State} {state : macosLink.State} {events : List Event}
    (matched : code.Match (macosLoopAddr code) source state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine macosLink).StarN steps state events state' ∧
        code.Match (macosLoopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        macosLink.SpWithin (run.env macosLink) state steps code.lowest run.config.stackTop := by
  cases source with
  | ended => simp [Link.Reactor.transition] at stepped
  | beforeInit => exact macos_answers_init assumptions adds code matched stepped
  | running => exact macos_answers_running assumptions adds code matched stepped

private theorem macos_match_spIn {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {source : Link.Reactor.State} {state : MachState}
    (matched : code.Match (macosLoopAddr code) source state) :
    macosLink.SpIn code.lowest run.config.stackTop state := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop := by
    have := fits.root; omega
  have rootNat :
    (BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt rootBelow (Nat.lt_of_le_of_lt fits.below (by decide)))]
  have topNat :
    (BitVec.ofNat macosLink.wordBits run.config.stackTop).toNat = run.config.stackTop := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits.below (by decide))]
  have lowestBelow : code.lowest ≤ run.rootAddr macosLink := by
    simp only [Link.ReactorCode.lowest]; omega
  cases source with
  | beforeInit _ _ =>
    obtain ⟨rfl, -, -⟩ := matched
    refine ⟨_, (macos_start assumptions).sp, ?_, ?_⟩ <;> rw [topNat] <;> omega
  | running _ _ =>
    obtain ⟨frame, -, -, -⟩ := matched; refine ⟨_, frame.sp, ?_, ?_⟩ <;> rw [rootNat] <;> omega
  | ended _ => exact matched.2.2

/-- `macosLink` semantics are deterministic once the environment `(machEnv, imports)` is fixed. -/
private theorem macos_deterministic (env : macosLink.Env) :
    (macosLink.semanticsOn env).Deterministic where
  step h1 h2 := by
    obtain rfl : _ = _ := Option.some.inj (h1.1.symm.trans h2.1)
    exact ⟨List.append_cancel_left (h1.2.symm.trans h2.2), rfl⟩
  haltedNoStep halted step := by
    have hNone : macosStep env.1 env.2 _ = none := macosStep_ended halted
    have hSome : macosStep env.1 env.2 _ = some _ := step.1; rw [hNone] at hSome; cases hSome

/-- The macOS machine semantics with C function entries: runs `macosStep ((machEnv oracle loaded).withC entries) loaded.imports`
with events from `SyscallSpec.linux` and `cCallMeaning`, matching `macosLink.semanticsOn`. -/
@[expose]
public def macosSemanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  macosLink.semanticsOn ((A64.machEnv oracle loaded).withC entries, loaded.imports)

/-- **The headline theorem statement for `arm64-macos` programs that call C**: an exact mirror
of `Headline.CStatement` for `A64.macos`, `A64.macosToolchain`, and `A64.macosSemanticsC`. -/
@[expose]
public def macosCStatement : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit)
    (cSymbols : List (String × Nat)) (entry : Link.ProgramEntry) (built : Link.Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Link.Reactor.State) (calls : List (String × Core.Sig)) (entries : List CEntry),
    Link.Headline.CAssumptions A64.macos meaning cUnits units cSymbols entry built oracle config
        loaded sourceStart →
      (∀ steps,
        Link.Steps A64.macosToolchain units steps → Link.CallSites A64.macosToolchain steps calls) →
      Link.cEntries (built.cAddress A64.macosToolchain config) calls = .ok entries →
      Link.Headline.Holds (Link.sourceReactor A64.macos meaning entry oracle)
        (macosSemanticsC oracle loaded entries) sourceStart (A64.macos.machine.start oracle loaded)
        (A64.macos.machine.stackPointer oracle loaded) config.stackTop built.stackBound
        built.stepBound

end Millipede.A64

namespace Millipede.Link.Compose

private theorem a64_macos_holds (run : HeadlineRun)
    (assumptions : HeadlineRun.Assumptions A64.macos run) (code : ReactorCode A64.macosLink run) :
    Headline.Holds (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) run.sourceStart (A64.macosLink.start run.loaded)
      (fun state => ((A64.macosLink.regs state A64.macosLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  have adds : A64.macosLink.StepsAddEvent (run.env A64.macosLink) := A64.macos_stepsAddEvent
  let sim :
    Sim.ForwardSim (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) :=
    { Index := Unit, order := fun _ _ => False,
      wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩,
      Match := fun _ => code.Match (A64.macosLoopAddr code),
      halted := by
        intro _ source state matched halted; obtain ⟨world, rfl⟩ := halted; exact matched.1,
      step := by
        intro _ _ _ _ _ matched stepped;
        obtain ⟨steps, state', pos, ran, matched', -, -⟩ :=
          A64.macos_answers assumptions adds code matched stepped;
        exact ⟨(), steps, state', ran, matched', Or.inl pos⟩ }
  refine
    Compose.holds (⟨sim, (), ?_, fun bound hasBound => ?_, fun bound hasBound => ⟨?_, ?_⟩⟩)
      (A64.macos_deterministic _) assumptions.safe
  · obtain ⟨_, found, zero, -⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts;
    simp only [Reactor.start, found, Option.map_some, Option.some.injEq] at starts; rw [← starts];
    exact ⟨rfl, rfl, zero⟩
  · intro _ source next state events matched stepped;
    obtain ⟨steps, state', positive, ran, matched', fewer, -⟩ :=
      A64.macos_answers assumptions adds code matched stepped;
    exact ⟨(), steps, state', ran, matched', Or.inl positive, fewer bound hasBound⟩
  · intro _ _ _ matched;
    exact code.stackWithin_of_spIn hasBound (A64.macos_match_spIn assumptions code matched)
  · intro _ source next state events matched stepped;
    obtain ⟨steps, state', positive, ran, matched', -, within⟩ :=
      A64.macos_answers assumptions adds code matched stepped
    exact
      ⟨(), steps, state', ran, matched', Or.inl positive, fun k trace reached le star =>
        code.stackWithin_of_spIn hasBound (within k reached le (stepN_of_starN star))⟩

/-- **The headline theorem for `arm64-macos` (`A64.macos`)**: every program compiled one module at a
time and linked into a Mach-O executable, loaded by `ObjectFormat.macho.load`, safely simulates the
source reactor with matching trace prefixes, stack bound, and step bound on `A64.macosStep`. -/
public theorem a64_macos_headline : Headline.Statement A64.macos := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, [], [], []⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of hAssump rfl rfl rfl;
  exact a64_macos_holds run hAssump code

/-- **The headline theorem for `arm64-macos` (`A64.macos`) programs that call C**: every program
compiled one module at a time and linked with C units or C symbols into a Mach-O executable,
loaded by `ObjectFormat.macho.load`, safely simulates the source reactor on `A64.macosSemanticsC`. -/
public theorem a64_macos_cheadline : A64.macosCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions sites table
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of_table hAssump sites table;
  exact a64_macos_holds run hAssump code

end Millipede.Link.Compose

module

public import Millipede.Target.A64.Macos
public import Millipede.Target.A64.ReactorRun
public import Millipede.Backend.OsProofs
public import Millipede.Object.LinkProofs
public import Millipede.Object.MachOLoadProofs
public import Millipede.Link.CHeadline
public import Millipede.Compile.InlineCall
public import Millipede.Compile.TypeSoundRefFree
public import Millipede.Core.SemProofs

/-!
# Correctness of the arm64-macos compiler and linker

This file lifts instruction selection and reactor simulation for `arm64-macos` (`A64.macos`),
proves that Mach-O linking (`ObjectFormat.macho.link`) and loading (`MachO.load`) place the four
libSystem stubs in `[codeBase, codeBase + 96)` disjoint from every compiled function and `_start`,
proves that each libSystem stub realises its Linux-numbered system call specification on
`A64.macosStep`, and derives `A64.macosReactorRun` and `Link.Compose.a64_macos_headline`.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and libSystem stubs -/

/-- Whether every dynamically imported stub in `imports` lies outside `[addr, addr + count)`. -/
def macosImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- On any code region marked `macosImportFree`, `A64.macosStep` agrees with `A64.step`. -/
theorem macosStep_eq_step {env : MachEnv} {imports : List Loader.LoadedImport} {state : MachState}
    {addr count : Nat} (free : macosImportFree imports addr count = true)
    (lo : addr ≤ state.pc.toNat) (hi : state.pc.toNat < addr + count) :
    macosStep env imports state = step env state := by
  have noneFound : imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) = none := by
    rw [List.find?_eq_none]
    intro imp mem eq
    have impOut := List.all_eq_true.mp free imp mem
    have eq' : BitVec.ofNat 64 imp.entry = state.pc := by simpa using eq
    simp only [Bool.not_eq_true', Backend.inRange, eq', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at impOut
    omega
  by_cases exited : state.exitStatus.isSome
  · simp [macosStep, step, exited]
  · simp [macosStep, exited, noneFound]

/-- The selection target for `arm64-macos`: `A64.target` running `A64.macosStep` and requiring
executable regions to be disjoint from dynamically imported libSystem stubs. -/
def macosTarget : Backend.SelTarget :=
  { A64.target with
    Env := MachEnv × List Loader.LoadedImport
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count => env.1.executable addr count && macosImportFree env.2 addr count
    cCall := fun env addr => A64.target.cCall env.1 addr
    cHiddenAt := fun env addr => A64.target.cHiddenAt env.1 addr
    step := fun env state => macosStep env.1 env.2 state }

/-- Every code piece placed in `macosTarget` is also placed in `A64.target` with `macosImportFree`. -/
theorem placed_toA64 {env : macosTarget.Env} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : macosTarget.Placed env placement instrs asm mem) :
    A64.target.Placed env.1 placement instrs asm mem ∧
      ∃ bytes, A64.target.patch placement asm = some bytes ∧
        { base := placement.codeBase, bytes } ∈ placement.code ∧
        macosImportFree env.2 placement.codeBase bytes.length = true := by
  obtain ⟨bytes, hpatch, memPiece⟩ := placed.placed
  have cp := placed.codeIn _ memPiece
  have hexec := (Bool.and_eq_true _ _).mp cp.fetchable
  refine ⟨{ assembled := placed.assembled, aligned := placed.aligned,
            placed := ⟨bytes, hpatch, memPiece⟩, codeIn := fun piece hmem => ?_ },
    bytes, hpatch, memPiece, hexec.2⟩
  have cpPiece := placed.codeIn piece hmem
  exact { bytesAt := cpPiece.bytesAt, fetchable := ((Bool.and_eq_true _ _).mp cpPiece.fetchable).1,
          readOnly := cpPiece.readOnly, noWrap := cpPiece.noWrap }

/-- Every non-label instruction at index `i` of a placed function executes at a `pc` inside
the function's `[codeBase, codeBase + bytes.length)` region, where `macosStep` equals `A64.step`. -/
theorem placed_pc_eq_step {env : macosTarget.Env} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {state : MachState} {i : Nat} {instr : Instr}
    (placed : macosTarget.Placed env placement instrs asm state.mem)
    (found : instrs[i]? = some instr) (nonEmpty : A64.fixedAsm.size instr ≠ 0)
    (pcAt : state.pc = SelTarget.codeAddr placement asm i) :
    macosStep env.1 env.2 state = step env.1 state := by
  obtain ⟨a64Placed, bytes, hpatch, -, free⟩ := placed_toA64 placed
  have fixedPlaced := A64.placedFixed a64Placed
  obtain ⟨bytes', hpatch', hbp⟩ := fixedPlaced.placed
  have hpeq : A64.target.patch placement asm = Backend.patchedBytes placement asm := rfl
  rw [hpeq] at hpatch
  rw [hpatch] at hpatch'
  cases hpatch'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨_, hitem⟩ := FixedAsm.patched_of_ok A64.fixedAsm_sound placed.assembled hpatch
  obtain ⟨⟨machInstrs, hmach, hwords⟩, _⟩ := hitem i hi
  have hsize := A64.fixedAsm_sound.machInstrs_size asm.labels instrs[i] (asm.offsets.getD i 0) machInstrs hmach
  have hpos : 0 < machInstrs.length := by omega
  obtain ⟨word, henc, hpref⟩ := hwords 0 hpos
  have hfour := A64.fixedAsm_sound.encode_length _ _ henc
  have hlenPref : word.length ≤ (List.drop (asm.offsets.getD i 0) asm.bytes).length :=
    hpref.length_le
  have hoffLt : asm.offsets.getD i 0 < bytes.length := by
    rw [List.length_drop] at hlenPref
    omega
  have noWrap := hbp.noWrap
  have pcVal : state.pc.toNat = placement.codeBase + asm.offsets.getD i 0 := by
    rw [pcAt, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact macosStep_eq_step free (by omega) (by omega)

/-- Writing to bytes that are all `writable` preserves `SelTarget.MemKept`. -/
theorem memKept_of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
    (writable : mem.writable addr count = true) (_ : data.length ≤ count) :
    SelTarget.MemKept mem (mem.writeBytes addr data) := by
  refine ⟨rfl, fun a notWr => ?_⟩
  simp only [Memory.writeBytes]
  split
  · rename_i inWr
    have wr1 : mem.writable (addr + (a - addr)) 1 = true := by
      simp only [Memory.writable, List.all_eq_true, List.mem_range] at writable ⊢
      intro i hi
      have h1 : i = 0 := by omega
      subst h1
      simpa using writable (a - addr) (by omega)
    rw [show addr + (a - addr) = a by omega, notWr] at wr1
    contradiction
  · rfl

/-- `Backend.performService` preserves memory regions and every non-writable byte. -/
theorem memKept_of_performService {spec : SyscallSpec} {oracle : Oracle}
    {machine : SyscallMachine Reg} {argRegs : List Reg} {number : Nat} {effect : SyscallEffect}
    (h : Backend.performService spec oracle machine argRegs number = some effect) :
    SelTarget.MemKept machine.mem effect.mem := by
  simp only [Backend.performService, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨arity, _, args, _, outcome, hperf, _, _, hmem⟩ := h
  simp only [SyscallSpec.perform] at hperf
  split at hperf
  · rename_i haccess
    cases hperf
    cases hmem
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i buf hout
      simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at haccess
      have bufMem : buf ∈ (spec.buffers (BitVec.ofNat 64 number).toNat
          (args.map BitVec.toNat)).writes := by
        rw [SyscallBuffers.writes, hout]
        simp
      exact memKept_of_writeBytes _ (haccess.2 buf bufMem) (List.length_take_le _ _)
  · cases hperf

private theorem option_map_codeStep_succ {pc : Nat} {o : Option MachState} :
    Option.map (fun s : macosTarget.CodeStep => (⟨s.pc, s.state⟩ : A64.target.CodeStep))
      (o.map fun next => ({ pc := pc + 1, state := next } : macosTarget.CodeStep)) =
    o.map fun next => ({ pc := pc + 1, state := next } : A64.target.CodeStep) := by
  cases o <;> rfl

private theorem option_map_codeStep_jump {state : MachState} {o₁ o₂ : Option Nat} (h : o₁ = o₂) :
    Option.map (fun s : macosTarget.CodeStep => (⟨s.pc, s.state⟩ : A64.target.CodeStep))
      (o₁.map fun target => ({ pc := target, state } : macosTarget.CodeStep)) =
    o₂.map fun target => ({ pc := target, state } : A64.target.CodeStep) := by
  cases h; cases o₁ <;> rfl

private theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    macosTarget.labelIndex instrs l = A64.target.labelIndex instrs l := by
  unfold SelTarget.labelIndex
  exact congrArg (fun p : Instr → Bool => List.findIdx? p instrs)
    (funext fun i => by cases i <;> rfl)

private theorem stepCode_map (instrs : List Instr) (pc : Nat) (state : MachState) :
    (macosTarget.stepCode instrs pc state).map (fun s => (⟨s.pc, s.state⟩ : A64.target.CodeStep)) =
      A64.target.stepCode instrs pc state := by
  unfold SelTarget.stepCode
  cases hget : instrs[pc]? with
  | none => erw [hget]; rfl
  | some instr =>
    erw [hget]
    cases instr with
    | b l => exact option_map_codeStep_jump (labelIndex_pt instrs l)
    | bcond cond l =>
      dsimp only [macosTarget, A64.target]
      cases cond.eval state.flags with
      | none => rfl
      | some b =>
        cases b
        · rfl
        · exact option_map_codeStep_jump (labelIndex_pt instrs l)
    | _ => first | rfl | exact option_map_codeStep_succ

private theorem stepCode_toA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : macosTarget.CodeStep} (h : macosTarget.stepCode instrs pc state = some next) :
    A64.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map, h]
  rfl

private theorem stepCode_ofA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : A64.target.CodeStep} (h : A64.target.stepCode instrs pc state = some next) :
    macosTarget.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map] at h
  cases hm : macosTarget.stepCode instrs pc state with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    cases m; cases next; cases h; rfl

/-- Machine laws for `macosTarget`, lifted directly from `A64.laws`. -/
theorem macos_laws : macosTarget.Laws where
  pc_withPc := A64.laws.pc_withPc
  regs_withPc := A64.laws.regs_withPc
  mem_withPc := A64.laws.mem_withPc
  undef_withPc := A64.laws.undef_withPc
  world_withPc := A64.laws.world_withPc
  exitStatus_withPc := A64.laws.exitStatus_withPc
  withPc_withPc := A64.laws.withPc_withPc
  withPc_pc := A64.laws.withPc_pc
  exec_withPc := A64.laws.exec_withPc
  retAt_withPc := A64.laws.retAt_withPc
  trapReady_withPc := A64.laws.trapReady_withPc
  branch_withPc := A64.laws.branch_withPc
  exec_exitStatus := A64.laws.exec_exitStatus
  exec_kept := A64.laws.exec_kept
  step_kept env state next stepped := by
    simp only [macosTarget, macosStep] at stepped
    split at stepped
    · cases stepped
    · split at stepped
      · exact A64.laws.step_kept env.1 state next stepped
      · rcases Option.bind_eq_some_iff.mp stepped with ⟨number, _, rest⟩
        rcases Option.bind_eq_some_iff.mp rest with ⟨effect, hperf, rest'⟩
        rcases Option.bind_eq_some_iff.mp rest' with ⟨back, _, retEq⟩
        cases retEq
        exact memKept_of_performService hperf
  assembledRuns env placement instrs asm state pc next placed hrun hpc hstep := by
    obtain ⟨a64Placed, -⟩ := placed_toA64 placed
    cases found : instrs[pc]? with
    | none => simp [SelTarget.stepCode, found] at hstep
    | some instr =>
      by_cases hlab : ∃ l, instr = .label l
      · rcases hlab with ⟨l, rfl⟩
        simp only [SelTarget.stepCode, found] at hstep
        change some ({ pc := pc + 1, state := state } : macosTarget.CodeStep) = some next at hstep
        cases hstep
        have succAddr := FixedAsm.codeAddr_succ placed.assembled found placement
        have sizeZero : BitVec.ofNat 64 (A64.fixedAsm.size (.label l)) = 0#64 := rfl
        rw [sizeZero, BitVec.add_zero, ← hpc] at succAddr
        refine ⟨0, Nat.zero_le 2, ?_, fun k _ hk => (Nat.not_lt_zero k hk).elim⟩
        rw [SelTarget.stepN, succAddr]
        exact congrArg some (A64.laws.withPc_pc state).symm
      · have nonZero : A64.fixedAsm.size instr ≠ 0 := by
          cases instr <;> simp [A64.fixedAsm, A64.instrLength]
          exact hlab ⟨_, rfl⟩
        have hstepA64 := stepCode_toA64 hstep
        obtain ⟨steps, leOne, runA64, _⟩ := A64.codeStep a64Placed hrun hpc hstepA64
        have hstepEq := placed_pc_eq_step placed found nonZero hpc
        refine ⟨steps, Nat.le_trans leOne (by decide), ?_, fun k inner hk hinner => ?_⟩
        · cases steps with
          | zero => exact runA64
          | succ s =>
            have hs0 : s = 0 := by omega
            subst hs0
            change (macosStep env.1 env.2 state).bind some = _
            rw [hstepEq]
            exact runA64
        · have hk0 : k = 0 := by omega
          subst hk0
          cases hinner
          rfl
  offset_zero := A64.laws.offset_zero
  call_symbol := A64.laws.call_symbol
  regNum_inj := A64.laws.regNum_inj
  regNum_lt := A64.laws.regNum_lt
  sp_reserved := A64.laws.sp_reserved
  fp_reserved := A64.laws.fp_reserved
  fp_ne_sp := A64.laws.fp_ne_sp
  allocatable_ok := A64.laws.allocatable_ok
  saved_ok := A64.laws.saved_ok
  argRegs_ok := A64.laws.argRegs_ok
  results_ok := A64.laws.results_ok
  saveOrder_ok := A64.laws.saveOrder_ok
  saveOrder_nodup := A64.laws.saveOrder_nodup
  argRegs_nodup := A64.laws.argRegs_nodup
  results_nodup := A64.laws.results_nodup
  calleeSaved_ok := A64.laws.calleeSaved_ok
  temp_scratch := A64.laws.temp_scratch
  resultScratch_scratch := A64.laws.resultScratch_scratch
  moveScratch_scratch := A64.laws.moveScratch_scratch
  temp_ne_moveScratch := A64.laws.temp_ne_moveScratch
  resultScratch_kept := A64.laws.resultScratch_kept
  frameConv_calleeSaved := A64.laws.frameConv_calleeSaved
  frameConv_argRegCount := A64.laws.frameConv_argRegCount
  argRegs_long := A64.laws.argRegs_long
  frameConv_saves := A64.laws.frameConv_saves
  frameConv_syscall := A64.laws.frameConv_syscall
  ctl_label := A64.laws.ctl_label
  ctl_jmp := A64.laws.ctl_jmp
  ctl_call := A64.laws.ctl_call
  ctl_trap := A64.laws.ctl_trap
  ctl_ret := A64.laws.ctl_ret

private theorem lift_regWrites {regs : List Reg} {s next : MachState}
    (h : A64.target.RegWrites regs s next) : macosTarget.RegWrites regs s next :=
  { regs := h.regs, defRegs := h.defRegs, world := h.world, exitStatus := h.exitStatus }

private theorem lift_writes {regs : List Reg} {words : List Nat} {s next : MachState}
    (h : A64.target.Writes regs words s next) : macosTarget.Writes regs words s next :=
  { toRegWrites := lift_regWrites h.toRegWrites, bytes := h.bytes,
    regions := h.regions, defined := h.defined }

private theorem lift_straight : ∀ {code : List Instr} {s next : MachState},
    A64.target.Straight code s next → macosTarget.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil macosTarget s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons macosTarget instr rest s mid final hctl hexec hsp (lift_straight hrest)

private theorem lift_runsIn : ∀ {low high : Nat} {code : List Instr} {s next : MachState},
    A64.target.RunsIn low high code s next → macosTarget.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil macosTarget _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons macosTarget _ _ instr rest s mid final hsp hctl hexec (lift_runsIn hrest)

private theorem lower_runsIn : ∀ {low high : Nat} {code : List Instr} {s next : MachState},
    macosTarget.RunsIn low high code s next → A64.target.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil A64.target _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons A64.target _ _ instr rest s mid final hsp hctl hexec (lower_runsIn hrest)

private theorem lift_codeStepsIn : ∀ {code : List Instr} {low high steps pc : Nat}
    {s : MachState} {pc' : Nat} {s' : MachState},
    A64.target.CodeStepsIn code low high steps pc s pc' s' →
    macosTarget.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl macosTarget _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step macosTarget _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_ofA64 hstep) (lift_codeStepsIn hrest)

private theorem lower_inBody {base : BitVec 64} {size : Nat} {state : MachState}
    (h : macosTarget.InBody base size state) : A64.target.InBody base size state :=
  { sp := h.sp, aligned := h.aligned, writable := h.writable, noWrap := h.noWrap, defined := h.defined }

private theorem lift_argsAt {hidden : Bool} {s : MachState} {top : BitVec 64} {args : List (BitVec 64)}
    (h : macosTarget.ArgsAt hidden s top args) : A64.target.ArgsAt hidden s top args :=
  { regArgs := h.regArgs, stackArgs := h.stackArgs }

private theorem lift_exitOk {entry next : MachState} {sp retAddr : BitVec 64} {need : Nat}
    {hidden : Nat → Bool} {outcome : CallOutcome 64}
    (h : A64.target.ExitOk entry sp retAddr need hidden outcome next) :
    macosTarget.ExitOk entry sp retAddr need hidden outcome next :=
  { pc := h.pc, running := h.running, spKept := h.spKept, kept := h.kept, results := h.results,
    world := h.world, mem := h.mem, regions := h.regions, defined := h.defined,
    readable := h.readable, writable := h.writable }

private theorem locOk_eq : macosTarget.LocOk = A64.target.LocOk := by
  funext f x; cases x <;> rfl

private theorem operandOk_eq : macosTarget.OperandOk = A64.target.OperandOk := by
  funext f x; cases x <;> simp [SelTarget.OperandOk, locOk_eq]

private theorem dstOk_eq : macosTarget.DstOk = A64.target.DstOk := by
  funext s x; cases x <;> rfl

private theorem spotValue_pt (st : macosTarget.State) (x : Backend.Spot macosTarget.Reg) :
    macosTarget.spotValue st x = A64.target.spotValue st x := by
  cases x <;> rfl

private theorem spotValue_eq : macosTarget.spotValue = A64.target.spotValue := by
  funext st x; exact spotValue_pt st x

private theorem srcValue_eq : macosTarget.srcValue = A64.target.srcValue := by
  funext st x; cases x <;> simp [SelTarget.srcValue, spotValue_eq]

private theorem spotWords_eq : macosTarget.spotWords = A64.target.spotWords := by
  funext b x; cases x <;> rfl

private theorem spotRegs_pt (x : Backend.Spot macosTarget.Reg) :
    macosTarget.spotRegs x = A64.target.spotRegs x := by
  cases x <;> rfl

private theorem spotRegs_eq : macosTarget.spotRegs = A64.target.spotRegs := by
  funext x; exact spotRegs_pt x

private theorem keptRegs_eq : macosTarget.keptRegs = A64.target.keptRegs := rfl

private theorem regOk_eq : macosTarget.RegOk = A64.target.RegOk := by
  funext ctx pc dst state next r
  simp only [SelTarget.RegOk, spotRegs_eq]
  rfl

private theorem wordOk_eq : macosTarget.WordOk = A64.target.WordOk := by
  funext frame base dst w
  simp only [SelTarget.WordOk, spotWords_eq]
  rfl

private theorem lift_patDone {ctx : Backend.SelCtx Reg} {pc : Nat} {base : BitVec 64} {dst : Backend.Spot Reg}
    {s next : MachState} (h : A64.target.PatDone ctx pc base dst s next) :
    macosTarget.PatDone ctx pc base dst s next := by
  rcases h with ⟨regs, words, hw, hsp, hreg, hword⟩
  refine ⟨regs, words, lift_writes hw, hsp, fun r hr => ?_, fun w hw' => ?_⟩
  · simpa [regOk_eq] using hreg r hr
  · simpa [wordOk_eq] using hword w hw'

/-- Selection patterns for `macosTarget`, lifted directly from `A64.patterns`. -/
theorem macos_patterns : macosTarget.Patterns where
  moveTo_runs base size state dst src value body dstOk regOk srcVal := by
    rw [dstOk_eq] at dstOk
    rw [srcValue_eq] at srcVal
    obtain ⟨next, st, spv, regs, hw, hreg⟩ :=
      A64.patterns.moveTo_runs base size state dst src value (lower_inBody body) dstOk regOk srcVal
    refine ⟨next, lift_straight st, (spotValue_pt next dst).trans spv, regs,
      by simpa [spotWords_eq] using lift_writes hw, fun r hr => ?_⟩
    exact Or.elim (hreg r hr) (fun h => Or.inl ((congrArg (r ∈ ·) (spotRegs_pt dst)).mpr h)) Or.inr
  moveTo_noLabels := A64.patterns.moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y body locOk lOk rOk sx sy kept saves := by
    rw [locOk_eq] at locOk
    rw [operandOk_eq] at lOk rOk
    rw [srcValue_eq] at sx sy
    obtain ⟨steps, next, hle, cs, hsp, hval, pd⟩ :=
      A64.patterns.bin_runs ctx pc base state dst op lhs rhs x y (lower_inBody body)
        locOk lOk rOk sx sy kept saves
    exact ⟨steps, next, hle, lift_codeStepsIn cs, hsp,
      (spotValue_pt next (ctx.spot dst)).trans hval, lift_patDone pd⟩
  bin_labels := A64.patterns.bin_labels
  frameAddr_runs ctx pc base state dst total code hok body locOk := by
    rw [locOk_eq] at locOk
    obtain ⟨next, st, hval, pd⟩ :=
      A64.patterns.frameAddr_runs ctx pc base state dst total code hok (lower_inBody body) locOk
    exact ⟨next, lift_straight st, (spotValue_pt next (ctx.spot dst)).trans hval, lift_patDone pd⟩
  load_runs ctx pc base state dst width addr off code x val hok body locOk addrOk ax hx := by
    rw [locOk_eq] at locOk
    rw [operandOk_eq] at addrOk
    rw [srcValue_eq] at ax
    obtain ⟨next, st, hval, pd⟩ :=
      A64.patterns.load_runs ctx pc base state dst width addr off code x val hok (lower_inBody body)
        locOk addrOk ax hx
    exact ⟨next, lift_straight st, (spotValue_pt next (ctx.spot dst)).trans hval, lift_patDone pd⟩
  store_runs ctx base state width addr off src code x val mem' hok body addrOk srcOk ax sx hmem := by
    rw [operandOk_eq] at addrOk srcOk
    rw [srcValue_eq] at ax sx
    obtain ⟨next, st, hm, hu, regs, hrw, hscr⟩ :=
      A64.patterns.store_runs ctx base state width addr off src code x val mem' hok
        (lower_inBody body) addrOk srcOk ax sx hmem
    exact ⟨next, lift_straight st, hm, hu, regs, lift_regWrites hrw, hscr⟩
  loadIdx_runs ctx pc base state dst width b i scale off code x y val hok body locOk bOk iOk bx iy hl := by
    rw [locOk_eq] at locOk
    rw [operandOk_eq] at bOk iOk
    rw [srcValue_eq] at bx iy
    obtain ⟨next, st, hval, pd⟩ :=
      A64.patterns.loadIdx_runs ctx pc base state dst width b i scale off code x y val hok
        (lower_inBody body) locOk bOk iOk bx iy hl
    exact ⟨next, lift_straight st, (spotValue_pt next (ctx.spot dst)).trans hval, lift_patDone pd⟩
  storeIdx_runs ctx base state width b i scale off src code x y val mem' hok body bOk iOk sOk bx iy sv hmem := by
    rw [operandOk_eq] at bOk iOk sOk
    rw [srcValue_eq] at bx iy sv
    obtain ⟨next, st, hm, hu, regs, hrw, hscr⟩ :=
      A64.patterns.storeIdx_runs ctx base state width b i scale off src code x y val mem' hok
        (lower_inBody body) bOk iOk sOk bx iy sv hmem
    exact ⟨next, lift_straight st, hm, hu, regs, lift_regWrites hrw, hscr⟩
  idx_noLabels := A64.patterns.idx_noLabels
  jnz_runs ctx base state loc l value body locOk hv := by
    rw [locOk_eq] at locOk
    rw [spotValue_eq] at hv
    obtain ⟨pre, branch, holds, next, hcode, hctl, st, hh, regs, hw, hscr⟩ :=
      A64.patterns.jnz_runs ctx base state loc l value (lower_inBody body) locOk hv
    exact ⟨pre, branch, holds, next, hcode, hctl, lift_straight st, hh, regs, lift_writes hw, hscr⟩
  jcmp_runs ctx base state cmp lhs rhs l x y body lOk rOk sx sy := by
    rw [operandOk_eq] at lOk rOk
    rw [srcValue_eq] at sx sy
    obtain ⟨pre, branch, holds, next, hcode, hctl, st, hh, regs, hw, hscr⟩ :=
      A64.patterns.jcmp_runs ctx base state cmp lhs rhs l x y (lower_inBody body) lOk rOk sx sy
    exact ⟨pre, branch, holds, next, hcode, hctl, lift_straight st, hh, regs, lift_writes hw, hscr⟩
  pieces_noLabels := A64.patterns.pieces_noLabels
  enter_runs frame state top retAddr hsp hret htop hfit halign hwr hundef hkept hsaved := by
    rw [keptRegs_eq] at hkept
    obtain ⟨next, hrun, hsp', hfp, hregs, hdef, hmem, hregn, hu, hw, hexit⟩ :=
      A64.patterns.enter_runs frame state top retAddr hsp hret htop hfit halign hwr hundef hkept hsaved
    exact ⟨next, lift_runsIn hrun, hsp', hfp, hregs, hdef, hmem, hregn, hu, hw, hexit⟩
  leave_runs frame entry headed state top retAddr hsp htop hfit halign hwr hundef hkept hsaved
      hret henter hsp' hbytes hregn hundef' := by
    rw [keptRegs_eq] at hkept
    obtain ⟨next, hrun, hsp2, hret2, hfp, hregs, hm, hu, hw, hexit⟩ :=
      A64.patterns.leave_runs frame entry headed state top retAddr hsp htop hfit halign hwr hundef
        hkept hsaved hret (lower_runsIn henter) hsp' hbytes hregn hundef'
    exact ⟨next, lift_runsIn hrun, hsp2, hret2, hfp, hregs, hm, hu, hw, hexit⟩
  ret_step env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp := by
    have hstepEq := placed_pc_eq_step placed hget
      (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
    simpa [macosTarget, hstepEq] using
      A64.patterns.ret_step env.1 placement instrs asm state i retAddr sp
        (placed_toA64 placed).1 hget hpc hrun hret hsp
  call_step env placement instrs asm state i sym target sp placed hget hpc hrun hsym hc hsp halign hroom hw hundef := by
    have hstepEq := placed_pc_eq_step placed hget
      (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
    obtain ⟨next, hst, hpc', hsp', hlr, hkept, hm, hregn, hu, hw, hexit⟩ :=
      A64.patterns.call_step env.1 placement instrs asm state i sym target sp
        (placed_toA64 placed).1 hget hpc hrun hsym hc hsp halign hroom hw hundef
    exact ⟨next, hstepEq.trans hst, hpc', hsp', hlr, hkept, hm, hregn, by simp [macosTarget], hw, hexit⟩
  ccall_step env placement instrs asm state i sym target sp meaning args linMem hidden outcome
      placed hget hpc hrun hsym hc hnohid hsp halign hroom hw hundef hkept hargs hview hmean := by
    rw [keptRegs_eq] at hkept
    have hstepEq := placed_pc_eq_step placed hget
      (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
    obtain ⟨next, hst, hexit⟩ :=
      A64.patterns.ccall_step env.1 placement instrs asm state i sym target sp meaning args linMem hidden outcome
        (placed_toA64 placed).1 hget hpc hrun hsym hc hnohid hsp halign hroom hw hundef hkept
        (lift_argsAt hargs) hview hmean
    exact ⟨next, by simpa [macosTarget, hstepEq] using hst, lift_exitOk hexit⟩
  hccall_step env placement instrs asm state i sym target sp meaning args linMem hidden outcome
      hhid placed hget hpc hrun hsym hc hch hsp halign hroom hw hundef hkept hargs hview hmean := by
    rw [keptRegs_eq] at hkept
    have hstepEq := placed_pc_eq_step placed hget
      (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
    obtain ⟨next, hst, hexit⟩ :=
      A64.patterns.hccall_step env.1 placement instrs asm state i sym target sp meaning args linMem hidden outcome
        hhid (placed_toA64 placed).1 hget hpc hrun hsym hc hch hsp halign hroom hw hundef hkept
        (lift_argsAt hargs) hview hmean
    exact ⟨next, by simpa [macosTarget, hstepEq] using hst, lift_exitOk hexit⟩
  setup_runs ctx base state args code vals hok body argsOk hmap := by
    simp only [operandOk_eq] at argsOk
    simp only [srcValue_eq] at hmap
    obtain ⟨next, st, hr, regs, hw, hscr⟩ :=
      A64.patterns.setup_runs ctx base state args code vals hok (lower_inBody body) argsOk hmap
    exact ⟨next, lift_straight st, hr, regs, lift_writes hw, hscr⟩
  trap_step env placement instrs asm state i vals outcome placed hget hpc hrun htrap hundef hperf := by
    have hstepEq := placed_pc_eq_step placed hget
      (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
    obtain ⟨next, hst, hsp, hw, hex, hstay⟩ :=
      A64.patterns.trap_step env.1 placement instrs asm state i vals outcome
        (placed_toA64 placed).1 hget hpc hrun htrap hundef hperf
    refine ⟨next, by simpa [macosTarget, hstepEq] using hst, hsp, hw, hex, fun hf => ?_⟩
    obtain ⟨hne, hpc', final, st, hrs, hregs, hdef, hm, hu, hwo, he2⟩ := hstay hf
    exact ⟨hne, hpc', final, lift_straight st, hrs, hregs, hdef, hm, hu, hwo, he2⟩

/-- Instruction selection is correct and cost-bounded on `macosTarget`. -/
theorem macos_select_within : macosTarget.SelectCorrectWithin :=
  Backend.select_correct_within macosTarget macos_laws macos_patterns

/-- The call environment for Lin after `callServices Os.macos`: each symbol of `Os.macos` makes
the corresponding Linux-numbered system call on `SyscallSpec.linux` when passed a modelled arity,
and every other symbol calls `calls`. -/
def macosServiceCalls (oracle : Oracle) (calls : CallEnv 64) (sym : String)
    (world : World) (args : List (BitVec 64)) (mem : Memory) : Option (CallOutcome 64) :=
  match macosService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 number :: args)
    else none
  | none => calls sym world args mem

private theorem linuxSyscallArity_le_six {number arity : Nat}
    (h : linuxSyscallArity number = some arity) : arity ≤ 6 := by
  unfold linuxSyscallArity at h
  split at h <;> simp at h <;> omega

private theorem syscallArgRegs_eq_conv {i : Nat} (hi : i < 6) :
    syscallArgRegs[i]'hi = (A64.target.kit.conv.argRegs false)[i]'(by
      have hlen : (A64.target.kit.conv.argRegs false).length = 8 := by decide
      omega) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private theorem keptRegs_not_clobbered :
    ∀ r ∈ macosTarget.keptRegs, r ≠ .x0 ∧ callClobbered.contains r = false := by
  have hall : ∀ r ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      r ≠ .x0 ∧ callClobbered.contains r = false := by decide
  intro r hr
  exact hall r hr

/-- **Each libSystem stub realises its Linux system call in one step.** From an entry at an import
stub `imp` whose address resolves uniquely in `imports`, `macosStep` performs `macosService imp.symbol`
on `entry.mem` and returns in `x0` to `x30`, or exits at `__exit` / `_exit`. -/
theorem callServiceStub_realises {env : MachEnv} {imports : List Loader.LoadedImport}
    (hs : env.syscalls = SyscallSpec.linux) {imp : Loader.LoadedImport}
    (impFound : imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 imp.entry) = some imp)
    {number : Nat} (hsvc : macosService imp.symbol = some number)
    {code : List CodePiece} {calls : CallEnv 64} {need : Nat} :
    macosTarget.RealisesWithin (env, imports) code imp.entry need false (some 1)
      fun _ _ world args mem outcome =>
        macosServiceCalls env.oracle calls imp.symbol world args mem = some outcome := by
  refine SelTarget.RealisesWithin.mono_need _ (Nat.zero_le need) ?_
  intro entry sp retAddr args linMem hidden outcome _ entryOk view _ hcall
  simp only [macosServiceCalls, hsvc] at hcall
  split at hcall
  · rename_i harityExists
    obtain ⟨arity, harity, hlen⟩ := harityExists
    have arityLe6 := linuxSyscallArity_le_six harity
    have hargs : (syscallArgRegs.take arity).mapM entry.regs = some args := by
      refine mapM_regs entry.regs (syscallArgRegs.take arity) args
        (by simp [syscallArgRegs]; omega) fun i hi hi' => ?_
      have lt6 : i < 6 := by omega
      have ltArgRegsA64 : i < (A64.target.kit.conv.argRegs false).length := by
        have hlen' : (A64.target.kit.conv.argRegs false).length = 8 := by decide
        omega
      have regEq : entry.regs ((A64.target.kit.conv.argRegs false)[i]'ltArgRegsA64) = some args[i] :=
        entryOk.args.regArgs i ltArgRegsA64 hi'
      have keyEq : (syscallArgRegs.take arity)[i] = (A64.target.kit.conv.argRegs false)[i]'ltArgRegsA64 := by
        simp only [List.getElem_take]
        exact syscallArgRegs_eq_conv lt6
      exact (congrArg entry.regs keyEq).trans regEq
    have sameMask : (fun a => hidden a || inRange (sp.toNat + macosTarget.retBytes - 0) 0 a) =
        hidden := by
      funext a
      have hc : inRange (sp.toNat + macosTarget.retBytes - 0) 0 a = false := by
        simp only [Backend.inRange, Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [hc, Bool.or_false]
    rw [sameMask] at view
    obtain ⟨out', hperf', hres', hworld', hview', hreg', hhid'⟩ :=
      SelTarget.perform_view view hcall
    have hperf'' : SyscallSpec.linux.perform env.oracle entry.world entry.mem
        (BitVec.ofNat 64 number :: args) = some out' := hperf'
    have hresList : out'.results = [out'.results.headD 0] := perform_results hperf'
    have hret30 : entry.regs .x30 = some retAddr := entryOk.retAt
    have hrun : entry.exitStatus.isSome = false := congrArg Option.isSome entryOk.running
    have hpc : entry.pc = BitVec.ofNat 64 imp.entry := entryOk.pc
    let exitVal : Option Nat :=
      if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none
    let next : MachState :=
      { regs := fun reg =>
          if reg = .x0 then some (out'.results.headD 0)
          else if callClobbered.contains reg then none else entry.regs reg
        pc := retAddr
        flags := Flags.undefined
        mem := out'.mem
        world := out'.world
        exitStatus := exitVal }
    have hstep : macosStep env imports entry = some next := by
      unfold macosStep
      simp only [hrun, Bool.false_eq_true, ↓reduceIte, hpc]
      rw [impFound]
      dsimp only [bind, Option.bind]
      rw [hsvc]
      dsimp only [Option.bind]
      have hperfSvc : performService env.syscalls env.oracle
          { regs := entry.regs, mem := entry.mem, world := entry.world } syscallArgRegs number =
          some { result := out'.results.headD 0, mem := out'.mem, world := out'.world,
                 exitStatus := exitVal } := by
        unfold performService
        rw [harity]
        dsimp only [bind, Option.bind]
        rw [hargs]
        dsimp only [Option.bind]
        rw [hs, hperf'']
        dsimp only [Option.bind]
        rw [hresList]
        rfl
      rw [hperfSvc]
      dsimp only [Option.bind]
      rw [hret30]
      rfl
    have hstepN : macosTarget.stepN (env, imports) 1 entry = some next := by
      change (macosStep env imports entry).bind some = some next
      rw [hstep]
      rfl
    have spMem : Reg.sp ≠ .x0 ∧ callClobbered.contains Reg.sp = false := by decide
    have retZero : macosTarget.retBytes = 0 := rfl
    have spWithin : macosTarget.SpWithin (env, imports) entry 1
        (sp.toNat + macosTarget.retBytes - 0) (sp.toNat + macosTarget.retBytes) := by
      simp only [retZero, Nat.add_zero, Nat.sub_zero]
      intro k state hk hran
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simp only [SelTarget.stepN, Option.some.injEq] at hran
        subst hran
        exact ⟨sp, entryOk.spAt, by omega, by omega⟩
      · rw [hstepN] at hran
        cases hran
        refine ⟨sp, ?_, by omega, by omega⟩
        change next.regs .sp = some sp
        dsimp only [next]
        split
        · cases spMem.1 ‹_›
        · split
          · cases (by rw [spMem.2] at *; contradiction : False)
          · exact entryOk.spAt
    refine ⟨1, next, hstepN, ?_, spWithin, fun b hb => by cases hb; exact Nat.le_refl 1⟩
    by_cases hexit : linuxSyscallExits number = true
    · obtain ⟨_, w, _, result, call, heq, -, hcallWorld, hcallName⟩ := SelTarget.perform_shape hcall
      injection heq with hw _
      refine Or.inr ⟨by change exitVal.isSome = true; simp [exitVal, hexit], ?_, ?_⟩
      · change out'.world <+: outcome.world
        rw [hworld']
        exact List.prefix_rfl
      · refine ⟨number, ?_, hexit⟩
        change (next.world.getLast?.map (·.call.name)) = some (.syscall number)
        rw [show next.world = out'.world from rfl, hworld', hcallWorld, List.getLast?_concat]
        simp only [Option.map_some, hcallName, ← hw, A64.linuxSyscallArity_lt harity]
    · have hexitFalse : linuxSyscallExits number = false := Bool.eq_false_iff.mpr hexit
      refine Or.inl ⟨rfl, by show exitVal = none; simp [exitVal, hexitFalse], ?_, ?_, ?_, hworld', ?_,
          by exact hreg', fun _ => rfl, ?_, ?_⟩
      · change next.regs .sp = some (sp + 0#64)
        rw [BitVec.add_zero]
        dsimp only [next]
        split
        · cases spMem.1 ‹_›
        · split
          · cases (by rw [spMem.2] at *; contradiction : False)
          · exact entryOk.spAt
      · intro r hr
        obtain ⟨hne, hnc⟩ := keptRegs_not_clobbered r hr
        change next.regs r = entry.regs r
        dsimp only [next]
        split
        · exact absurd ‹_› hne
        · split
          · cases (by rw [hnc] at *; contradiction : False)
          · rfl
      · intro i hi hi'
        have hresLen : outcome.results.length = 1 := by rw [← hres', hresList]; rfl
        have hi0 : i = 0 := by omega
        subst hi0
        have hr0 : macosTarget.kit.conv.results[0] = .x0 := rfl
        change macosTarget.regs next macosTarget.kit.conv.results[0] = some outcome.results[0]
        rw [hr0]
        change next.regs .x0 = some outcome.results[0]
        dsimp only [next]
        simp only [↓reduceIte]
        congr 1
        have hresEq : outcome.results = [out'.results.headD 0] := hres'.symm.trans hresList
        simp only [hresEq, List.getElem_cons_zero]
      · intro a _
        change out'.mem.bytes a = if hidden a = true then entry.mem.bytes a else outcome.mem.bytes a
        split
        · exact hhid' a ‹_›
        · rename_i notHidden
          exact hview'.agree a (Bool.eq_false_iff.mpr notHidden)
      · intro a hread
        exact hview'.readable a hread
      · intro a hwrite
        exact hview'.writable a hwrite
  · cases hcall

/-- **One step on `macosStep` adds at most one event**, matching `Link.StepEvents`, whether the
step executes a non-import instruction or calls a libSystem stub. -/
theorem macosStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {imports : List Loader.LoadedImport} {state next : MachState}
    (stepped : macosStep env imports state = some next) :
    state.exitStatus = none ∧ ∃ events, next.world = state.world ++ events ∧
      Link.StepEvents events next.exitStatus.isSome := by
  unfold macosStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := step_events stepped
      rw [hrun] at h
      exact h
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at stepped
      obtain ⟨number, _, effect, hperf, back, _, rfl⟩ := stepped
      unfold Backend.performService at hperf
      simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hperf
      obtain ⟨arity, harity, args, _, outcome, hperfSpec, result, _, rfl⟩ := hperf
      obtain ⟨-, numVec, restVec, _, call, heq, -, hworld, hname⟩ :=
        SelTarget.perform_shape (hs ▸ hperfSpec)
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hlt := linuxSyscallArity_lt harity
      refine ⟨rfl, [call], hworld, ?_⟩
      cases hexit : linuxSyscallExits number <;>
        simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit, hlt, hname]

/-- An ended macOS process takes no step. -/
theorem macosStep_ended {env : MachEnv} {imports : List Loader.LoadedImport} {state : MachState}
    (halted : state.exitStatus.isSome = true) : macosStep env imports state = none := by
  simp [macosStep, halted]

/-! ## Mach-O link and load layout -/

/-- The link and loader state for a Mach-O executable linked from `objects`: the underlying base
`LoadedLink` on `baseImage`, the Mach-O `LinkedImports` evidence, the code and slot bases of the
four libSystem stubs, and the `ImageFits` / `ImportsFit` facts from `MachO.load`. This is a mix of
data and proof-only evidence. -/
structure MacosLoadedLink (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) (config : Loader.LoadConfig) (loaded : Loader.Loaded) where
  /-- the Mach-O thunk template (`24` bytes on arm64) -/
  thunk : Linker.Thunk
  /-- the import-free base image used by `LoadedLink` -/
  baseImage : Obj.Image
  /-- symbol resolution of the base objects and thunks -/
  resolution : Linker.Resolution
  /-- section runs of the linked objects -/
  runs : List Linker.KindRun
  /-- base address of the libSystem stub table in `.text` -/
  code : Nat
  /-- base address of the import slot table in `.data` -/
  slots : Nat
  /-- the base `LoadedLink` whose `.text` segments match `loaded` -/
  link : Link.LoadedLink
  /-- `link.resolution` equals `resolution` -/
  resolutionEq : link.resolution = resolution
  /-- `link.opts` equals `MachO.linkOptions opts` -/
  optsEq : link.opts = MachO.linkOptions opts
  /-- the first `.text` segment of `image` -/
  codeSeg : Obj.Segment
  /-- the remaining segments of `image` -/
  restSegs : List Obj.Segment
  /-- the unique `.data` segment holding the import slots -/
  dataSeg : Obj.Segment
  /-- `link.objects` is `importObject :: objects` -/
  objectsEq : link.objects =
    Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects
  /-- the linker options carry no prelude objects -/
  preludeEq : opts.prelude = []
  /-- the image of `LoadedLink` is `baseImage` -/
  imageEq : link.image = baseImage
  /-- the configuration matches `config` -/
  configEq : link.config = config
  /-- the Mach-O `LinkedImports` facts -/
  linkedImports : Linker.LinkedImports objects (MachO.linkOptions opts) image thunk baseImage
    resolution runs code slots
  /-- `loaded` is `Loader.Loaded.ofImage config image` -/
  loadedIs : loaded = Loader.Loaded.ofImage config image
  /-- stack placement from `MachO.load` -/
  stackPlaced : Loader.StackPlaced 0 config loaded
  /-- Mach-O image fit facts -/
  imageFits : MachO.ImageFits image codeSeg restSegs
  /-- Mach-O import table fit facts -/
  importsFit : MachO.ImportsFit image codeSeg dataSeg
  /-- `loaded` mappings agree with `link.loaded` mappings -/
  mappingsEq : loaded.mappings = link.loaded.mappings
  /-- `loaded` executable regions agree with `link.loaded` -/
  execRegionsEq : loaded.executableRegions = link.loaded.executableRegions
  /-- `loaded` memory regions agree with `link.loaded` -/
  memRegionsEq : loaded.memory.regions = link.loaded.memory.regions
  /-- `loaded` entry equals `link.bias + baseImage.entry` -/
  entryEq : loaded.entry = link.bias + baseImage.entry
  /-- `loaded.stackPointer = config.stackTop` -/
  spEq : loaded.stackPointer = config.stackTop
  /-- Mach-O thunk size is `24` (`MachO.stubSize`) -/
  thunkLen : thunk.bytes.length = 24
  /-- `code` equals `codeSeg.vaddr`, so `[code, code + 96)` lies inside `codeSeg` -/
  codeEqVaddr : code = codeSeg.vaddr

private theorem thunkOf_aarch64_len {thunk : Linker.Thunk}
    (h : Linker.thunkOf .aarch64 = some thunk) : thunk.bytes.length = 24 := by
  simp only [Linker.thunkOf, Option.some.injEq] at h
  subst h
  decide

private theorem ofImage_mappings (config : Loader.LoadConfig) (img : Obj.Image) :
    (Loader.Loaded.ofImage config img).mappings =
      (Loader.Loaded.ofSegments config
        (img.segments.map (Loader.imageMapping (if img.positionIndependent then config.loadBias else 0)))
        ((if img.positionIndependent then config.loadBias else 0) + img.entry)).mappings := by
  unfold Loader.Loaded.ofImage
  split <;> split <;> rfl

private theorem ofImage_regions (config : Loader.LoadConfig) (img : Obj.Image) :
    (Loader.Loaded.ofImage config img).memory.regions =
      (Loader.Loaded.ofSegments config
        (img.segments.map (Loader.imageMapping (if img.positionIndependent then config.loadBias else 0)))
        ((if img.positionIndependent then config.loadBias else 0) + img.entry)).memory.regions := by
  unfold Loader.Loaded.ofImage
  split <;> split <;> rfl

private theorem ofImage_entry (config : Loader.LoadConfig) (img : Obj.Image) :
    (Loader.Loaded.ofImage config img).entry =
      (if img.positionIndependent then config.loadBias else 0) + img.entry := by
  unfold Loader.Loaded.ofImage
  split <;> split <;> rfl

/-- Extract `MacosLoadedLink` from `ObjectFormat.macho.link` and `ObjectFormat.macho.load`. -/
theorem macosLoadedLink_of {objects : List Obj.Object} {opts : Linker.LinkOptions}
    (hpre : opts.prelude = []) {image : Obj.Image} {config : Loader.LoadConfig}
    {loaded : Loader.Loaded}
    (hlink : ObjectFormat.macho.link objects opts = .ok image)
    (hload : ObjectFormat.macho.load config (ObjectFormat.macho.writeExecutable image) = .ok loaded) :
    Nonempty (MacosLoadedLink objects opts image config loaded) := by
  have hlink0 : ObjectFormat.macho.link objects opts = .ok image := hlink
  simp only [ObjectFormat.macho, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok,
    false_and, exists_false, and_false, false_or, pure, Except.pure, Except.ok.injEq] at hlink
  obtain ⟨linkedImg, himports, hfitsImg, hImgEq⟩ := hlink
  rw [hImgEq] at himports hfitsImg
  have neImports : (MachO.linkOptions opts).imports ≠ [] := by
    simp [MachO.linkOptions, MachO.libSystemImports]
  rcases Linker.linkImports_ok himports with ⟨hEmpty, -⟩ |
      ⟨-, thunk, baseImage, resolution, runs, code, slots, li⟩
  · exact absurd hEmpty neImports
  have loadedIs : loaded = Loader.Loaded.ofImage config image :=
    ObjectFormat.macho_verified.loadLinked objects opts image hlink0 config loaded hload
  have hloadMacho : MachO.load config (MachO.executableBytes image) = .ok loaded := by
    simpa only [ObjectFormat.macho] using hload
  have hfits : MachO.imageFits image = true := by simpa using hfitsImg
  have stackPlaced : Loader.StackPlaced 0 config loaded :=
    ObjectFormat.macho_verified.loadStack config (MachO.executableBytes image) loaded hload
  obtain ⟨disjoint, sized⟩ := MachO.load_mappings hfits hloadMacho
  have biasAligned := MachO.load_bias_aligned hloadMacho
  obtain ⟨codeSeg, restSegs, imgFits⟩ := MachO.imageFits_fits hfits
  obtain ⟨dataSeg, impFits⟩ : ∃ dataSeg, MachO.ImportsFit image codeSeg dataSeg := by
    rcases imgFits.imports with hNone | hSome
    · have := li.importsLength
      rw [hNone] at this
      cases this
    · exact hSome
  clear hloadMacho linkedImg hImgEq
  -- Build base `LoadedLink` on `baseImage`.
  have hpre' : (MachO.linkOptions opts).prelude = [] := by
    simp [MachO.linkOptions, hpre]
  have objsEq : Linker.importObject (MachO.linkOptions opts).machine thunk
        (MachO.linkOptions opts).imports :: (MachO.linkOptions opts).prelude ++ objects =
      Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects := by
    simp [MachO.linkOptions, hpre]
  have hbaseOk : Linker.link
      (Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects)
      (MachO.linkOptions opts) = .ok baseImage := by
    rw [← objsEq]
    exact li.baseOk
  have hresOk : Linker.resolve
      (Linker.imageLayout
        (Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects)
        (MachO.linkOptions opts))
      0 (MachO.linkOptions opts).cExports
      (Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects) = .ok resolution := by
    have := li.resolved
    rw [li.runsIs, objsEq] at this
    exact this
  obtain ⟨-, -, -, -, -, -, -, hSegBase, hEntBase, hPiBase, hNoImpBase⟩ :=
    Linker.link_ok ⟨_, _, _, hbaseOk⟩
  have hMapEq : loaded.mappings = (Loader.Loaded.ofImage config baseImage).mappings := by
    rw [congrArg Loader.Loaded.mappings loadedIs, ofImage_mappings, ofImage_mappings,
      li.segments, li.entry, li.positionIndependent]
  have hDisjointBase : Loader.disjointRegions
      ((Loader.Loaded.ofImage config baseImage).mappings.map Loader.Mapping.region) = true := by
    rwa [← hMapEq]
  have hSizedBase : ∀ m ∈ (Loader.Loaded.ofImage config baseImage).mappings,
      m.bytes.length ≤ m.region.size ∧ m.region.base + m.region.size ≤ 2 ^ 47 := by
    intro m hm
    exact sized m (hMapEq ▸ hm)
  have hBiasElf : baseImage.positionIndependent = true → config.loadBias % Elf.pageSize = 0 := by
    intro _
    have h16 : config.loadBias % MachO.pageSize = 0 := biasAligned
    have hdiv : Elf.pageSize ∣ MachO.pageSize := by decide
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero h16))
  let l : Link.LoadedLink :=
    { objects := Linker.importObject .aarch64 thunk MachO.libSystemImports :: objects
      opts := MachO.linkOptions opts
      image := baseImage
      resolution := resolution
      config := config
      loaded := Loader.Loaded.ofImage config baseImage
      linked := hbaseOk
      resolved := hresOk
      state := rfl
      disjoint := hDisjointBase
      sized := hSizedBase
      biasAligned := hBiasElf }
  have hExecEq : loaded.executableRegions = l.loaded.executableRegions :=
    congrArg (fun ms => (ms.filter (·.executable)).map (·.region)) hMapEq
  have hMemRegEq : loaded.memory.regions = l.loaded.memory.regions := by
    change loaded.memory.regions = (Loader.Loaded.ofImage config baseImage).memory.regions
    rw [congrArg (fun x => x.memory.regions) loadedIs, ofImage_regions, ofImage_regions,
      li.segments, li.entry, li.positionIndependent]
  have hEntryEq : loaded.entry = l.bias + baseImage.entry := by
    rw [congrArg Loader.Loaded.entry loadedIs, ofImage_entry, li.entry, li.positionIndependent]
    rfl
  have hSpEq : loaded.stackPointer = config.stackTop := stackPlaced.2.2.2.1
  have hThunkIs : Linker.thunkOf .aarch64 = some thunk := li.thunkIs
  have hThunkLen := thunkOf_aarch64_len hThunkIs
  have hCodeEq : code = codeSeg.vaddr := by
    have hOptsLen : 0 < (MachO.linkOptions opts).imports.length := by
      simp [MachO.linkOptions, MachO.libSystemImports]
    have hImpLen : 0 < image.imports.length := by
      rw [li.importsLength]; exact hOptsLen
    have h1 := (li.importEach 0 hImpLen hOptsLen).2.2.1
    have h2 := (impFits.each 0 hImpLen).1
    omega
  exact ⟨{
    thunk := thunk, baseImage := baseImage, resolution := resolution, runs := runs,
    code := code, slots := slots, link := l, resolutionEq := rfl, optsEq := rfl,
    codeSeg := codeSeg, restSegs := restSegs, dataSeg := dataSeg,
    objectsEq := rfl, preludeEq := hpre, imageEq := rfl, configEq := rfl,
    linkedImports := li, loadedIs := loadedIs, stackPlaced := stackPlaced,
    imageFits := imgFits, importsFit := impFits, mappingsEq := hMapEq,
    execRegionsEq := hExecEq, memRegionsEq := hMemRegEq,
    entryEq := hEntryEq, spEq := hSpEq, thunkLen := hThunkLen, codeEqVaddr := hCodeEq }⟩

namespace MacosLoadedLink

variable {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : MacosLoadedLink objects opts image config loaded)

/-- Code pieces placed at `[bias + code + 96, ...)` inside the image's `.text` segment. -/
def userCode : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 96 ≤ p.base)

/-- Every libSystem stub lies in `[bias + code, bias + code + 96)` with stride `24` bytes. -/
theorem imports_bounds :
    loaded.imports.length = 4 ∧
      (∀ (i : Nat) (hi4 : i < 4) (hi : i < loaded.imports.length),
        loaded.imports[i].symbol =
          (MachO.libSystemImports[i]'(by simp [MachO.libSystemImports]; omega)).symbol ∧
        loaded.imports[i].entry = m.link.bias + m.code + 24 * i ∧
        m.link.bias + m.code ≤ loaded.imports[i].entry ∧
        loaded.imports[i].entry + 24 ≤ m.link.bias + m.code + 96) ∧
      m.link.bias + m.code + 96 ≤ 2 ^ 47 := by
  have hImpLenImg : image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]
    rfl
  have hNonEmpty : image.imports.isEmpty = false := by
    cases h : image.imports with
    | nil => rw [h] at hImpLenImg; cases hImpLenImg
    | cons _ _ => rfl
  have hLoadedImp : loaded.imports = image.imports.map fun imp =>
      { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
    rw [show loaded.imports = (Loader.Loaded.ofImage config image).imports from
      congrArg Loader.Loaded.imports m.loadedIs]
    simp only [Loader.Loaded.ofImage, hNonEmpty, Bool.false_eq_true, ↓reduceIte, Link.LoadedLink.bias,
      m.imageEq, m.linkedImports.positionIndependent, m.configEq]
  have hLen : loaded.imports.length = 4 := by simp [hLoadedImp, hImpLenImg]
  have hCodeSegMem : m.codeSeg ∈ m.link.image.segments := by
    rw [m.imageEq, ← m.linkedImports.segments, m.imageFits.segments.1]
    exact List.mem_cons_self
  obtain ⟨_, hCodeSize, hCodeTop, -⟩ := m.link.segment_mapped hCodeSegMem
  have hRoom : 96 ≤ m.codeSeg.memSize := by
    have := m.importsFit.room.1
    rw [MachO.stubSize, hImpLenImg] at this
    omega
  have hTop47 : m.link.bias + m.code + 96 ≤ 2 ^ 47 := by
    rw [m.codeEqVaddr]
    omega
  refine ⟨hLen, fun i hi4 hi => ?_, hTop47⟩
  have hOptsLen : i < (MachO.linkOptions opts).imports.length := by
    simp [MachO.linkOptions, MachO.libSystemImports]; omega
  obtain ⟨-, hSym, hThunk, -⟩ := m.linkedImports.importEach i (hImpLenImg ▸ hi4) hOptsLen
  have hEntry : loaded.imports[i] =
      { symbol := image.imports[i].symbol, entry := m.link.bias + image.imports[i].thunk } := by
    simp [hLoadedImp]
  have hOptSym : ((MachO.linkOptions opts).imports[i]'hOptsLen).symbol =
      (MachO.libSystemImports[i]'(by simp [MachO.libSystemImports]; omega)).symbol := rfl
  rw [hEntry]
  dsimp only
  rw [hSym, hOptSym, hThunk, m.thunkLen]
  refine ⟨rfl, by omega, by omega, by omega⟩

private theorem entry_ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h1 : (BitVec.ofNat 64 a).toNat = (BitVec.ofNat 64 b).toNat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- Looking up any loaded import by its 64-bit entry address in `loaded.imports` finds that import. -/
theorem find_import (m : MacosLoadedLink objects opts image config loaded)
    {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) = some imp := by
  obtain ⟨hLen, hEach, hTop47⟩ := m.imports_bounds
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hpow : 2 ^ 47 < 2 ^ 64 := by decide
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨beq_self_eq_true _, i, hi, rfl, fun j hj => ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro heq
  rw [beq_iff_eq] at heq
  have hjLen : j < loaded.imports.length := Nat.lt_trans hj hi
  have hi4 : i < 4 := hLen ▸ hi
  have hj4 : j < 4 := Nat.lt_trans hj hi4
  have hEntryJ := (hEach j hj4 hjLen).2.1
  have hUpperJ := (hEach j hj4 hjLen).2.2.2
  have hEntryI := (hEach i hi4 hi).2.1
  have hUpperI := (hEach i hi4 hi).2.2.2
  have hj64 : loaded.imports[j].entry < 2 ^ 64 := Nat.lt_trans (by omega) hpow
  have hi64 : loaded.imports[i].entry < 2 ^ 64 := Nat.lt_trans (by omega) hpow
  have hEqNat := entry_ofNat64_inj hj64 hi64 heq
  omega

private theorem disjointRegions_contains {addr : Nat} :
    ∀ {regions : List Region}, Loader.disjointRegions regions = true →
      ∀ {r₁ r₂}, r₁ ∈ regions → r₂ ∈ regions →
      r₁.contains addr = true → r₂.contains addr = true → r₁ = r₂
  | [], _, _, _, h1, _, _, _ => by cases h1
  | r :: rest, disj, r₁, r₂, h1, h2, c1, c2 => by
    simp only [Loader.disjointRegions, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at disj
    have noOverlap : ∀ o ∈ rest, ¬ (r.contains addr = true ∧ o.contains addr = true) := by
      intro o ho ⟨cr, co⟩
      have hno := disj.1 o ho
      simp only [Loader.regionsOverlap, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hno
      simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at cr co
      omega
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd ⟨c1, c2⟩ (noOverlap r₂ h2')
    · exact absurd ⟨c2, c1⟩ (noOverlap r₁ h1')
    · exact disjointRegions_contains disj.2 h1' h2' c1 c2

/-- Reading `loaded.memory` at any byte in a `.text` segment returns the same byte as `m.link.loaded.memory`. -/
theorem text_bytes_eq {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (htext : seg.kind = .text) {addr : Nat}
    (hlo : m.link.bias + seg.vaddr ≤ addr) (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  have hImpLen4 : image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]; rfl
  have hNonEmpty : image.imports.isEmpty = false := by
    cases h : image.imports with
    | nil => rw [h] at hImpLen4; cases hImpLen4
    | cons _ _ => rfl
  have hCodeSegIs : seg = m.codeSeg := by
    rw [m.imageEq, ← m.linkedImports.segments, m.imageFits.segments.1] at hseg
    rcases List.mem_cons.mp hseg with rfl | hrest
    · rfl
    · exact absurd htext (m.imageFits.segments.2.2 seg hrest)
  subst hCodeSegIs
  have hDataSegMem : m.dataSeg ∈ image.segments :=
    (List.mem_filter.mp (m.importsFit.unique ▸ List.mem_cons_self)).1
  have hCodeImgMem : m.codeSeg ∈ image.segments := by
    rw [m.imageFits.segments.1]; exact List.mem_cons_self
  have hdk : m.dataSeg.kind = .data := by
    have h := (List.mem_filter.mp (m.importsFit.unique ▸ List.mem_cons_self)).2
    simpa using h
  have hDataSegBaseMem : m.dataSeg ∈ m.link.image.segments := by
    rwa [m.imageEq, ← m.linkedImports.segments]
  obtain ⟨-, hDataSize, -, -⟩ := m.link.segment_mapped hDataSegBaseMem
  obtain ⟨-, hCodeSize, -, -⟩ := m.link.segment_mapped hseg
  have hSegDisjoint :
      addr < m.link.bias + m.dataSeg.vaddr ∨
        m.link.bias + m.dataSeg.vaddr + m.dataSeg.memSize ≤ addr := by
    by_cases hInData : (Loader.imageMapping m.link.bias m.dataSeg).region.contains addr = true
    · have hInCode : (Loader.imageMapping m.link.bias m.codeSeg).region.contains addr = true := by
        simp only [Loader.imageMapping, Region.contains, Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      have hCodeMapMem : Loader.imageMapping m.link.bias m.codeSeg ∈ m.link.loaded.mappings := by
        rw [m.link.loaded_eq]
        exact List.mem_append_left _ (List.mem_map_of_mem hseg)
      have hDataMapMem : Loader.imageMapping m.link.bias m.dataSeg ∈ m.link.loaded.mappings := by
        rw [m.link.loaded_eq]
        exact List.mem_append_left _ (List.mem_map_of_mem hDataSegBaseMem)
      have hRegEq := disjointRegions_contains m.link.disjoint
        (List.mem_map_of_mem hCodeMapMem) (List.mem_map_of_mem hDataMapMem) hInCode hInData
      have hW : (Loader.imageMapping m.link.bias m.codeSeg).region.writable =
          (Loader.imageMapping m.link.bias m.dataSeg).region.writable :=
        congrArg Region.writable hRegEq
      simp [Loader.imageMapping, htext, hdk] at hW
    · simp only [Loader.imageMapping, Region.contains, Bool.and_eq_true] at hInData
      by_cases hLe : m.link.bias + m.dataSeg.vaddr ≤ addr
      · exact Or.inr (Nat.le_of_not_lt fun hLt => hInData ⟨decide_eq_true hLe, decide_eq_true hLt⟩)
      · exact Or.inl (Nat.lt_of_not_le hLe)
  have hLoadedMem : (Loader.Loaded.ofSegments config
      (image.segments.map (Loader.imageMapping m.link.bias))
      (m.link.bias + image.entry)).memory.bytes addr = m.link.loaded.memory.bytes addr := by
    have hSegs : m.link.image.segments = image.segments := by
      rw [m.imageEq, ← m.linkedImports.segments]
    have hEnt : m.link.image.entry = image.entry := by
      rw [m.imageEq, m.linkedImports.entry]
    have hCfg : config = m.link.config := m.configEq.symm
    rw [m.link.loaded_eq, hSegs, hEnt, ← hCfg]
  have hBytesEq : loaded.memory.bytes addr =
      Loader.slotBytes config m.link.bias image.imports
        (Loader.Loaded.ofSegments config (image.segments.map (Loader.imageMapping m.link.bias))
          (m.link.bias + image.entry)).memory.bytes addr := by
    rw [show loaded.memory.bytes addr = (Loader.Loaded.ofImage config image).memory.bytes addr from
      congrArg (·.memory.bytes addr) m.loadedIs]
    simp only [Loader.Loaded.ofImage, hNonEmpty, Bool.false_eq_true, ↓reduceIte,
      Link.LoadedLink.bias, m.imageEq, m.linkedImports.positionIndependent, m.configEq]
  rw [hBytesEq, Loader.slotBytes]
  have hNotSlot : (image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
    rw [List.any_eq_false]
    intro imp himp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp himp
    have hSlot := (m.importsFit.each k hk).2.1
    have hRoomData : 8 * image.imports.length ≤ m.dataSeg.bytes.length := m.importsFit.room.2
    simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq]
    rw [hSlot]
    omega
  simpa [hNotSlot] using hLoadedMem

/-- Every piece in `m.userCode` lies strictly above the four libSystem stubs and holds its bytes
in executable, read-only `loaded.memory`, disjoint from all imports. -/
theorem userCode_in {env : MachEnv}
    (hexec : ∀ addr count, env.executable addr count =
      (List.range count).all fun i => loaded.executableRegions.any (·.contains (addr + i))) :
    macosTarget.CodeIn (env, loaded.imports) loaded.memory m.userCode := by
  intro piece hmem
  simp only [userCode, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨hInText, hAbove96⟩ := hmem
  have hPieceBase := m.link.textCode_in
    (L := A64.link) (env := env) (fun addr count => by
      simpa [A64.link, A64.target, m.execRegionsEq] using hexec addr count)
    piece hInText
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    beq_iff_eq] at hInText
  obtain ⟨seg, ⟨hSegMem, hKind⟩, low, hLowLt, count, hCountLt, rfl⟩ := hInText
  obtain ⟨_, hSegSize, hSegTop, hSegReads⟩ := m.link.segment_mapped hSegMem
  have hLenCount : ((seg.bytes.drop low).take count).length = count := by simp; omega
  have hNoSlotBytes : loaded.memory.readBytes (m.link.bias + seg.vaddr + low)
      ((seg.bytes.drop low).take count).length = (seg.bytes.drop low).take count := by
    rw [hLenCount, ← hSegReads (by omega)]
    exact Link.Memory.readBytes_congr fun i hi => m.text_bytes_eq hSegMem hKind (by omega) (by omega)
  obtain ⟨hLenImp, hEachImp, hTopImp⟩ := m.imports_bounds
  have hFree : macosImportFree loaded.imports (m.link.bias + seg.vaddr + low)
      ((seg.bytes.drop low).take count).length = true := by
    rw [macosImportFree, List.all_eq_true]
    intro imp himp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
    have hEntry := (hEachImp idx (by omega) hidx).2.2.2
    have hUpper47 := hTopImp
    have hImpLt : (BitVec.ofNat 64 loaded.imports[idx].entry).toNat = loaded.imports[idx].entry := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Bool.not_eq_true', Backend.inRange, hImpLt, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    left
    dsimp only at hAbove96
    omega
  refine ⟨hNoSlotBytes, ?_, ?_, ?_⟩
  · show (env.executable (m.link.bias + seg.vaddr + low)
      ((seg.bytes.drop low).take count).length &&
      macosImportFree loaded.imports (m.link.bias + seg.vaddr + low)
      ((seg.bytes.drop low).take count).length) = true
    exact (Bool.and_eq_true _ _).mpr ⟨hPieceBase.fetchable, hFree⟩
  · intro i hi
    have hWr := hPieceBase.readOnly i hi
    simpa [Memory.writable, m.memRegionsEq] using hWr
  · dsimp only
    omega

/-- Every code piece in `m.userCode` lies below `2 ^ 64` (within `2 ^ 47`). -/
theorem userCode_lt_2p64 {piece : Backend.CodePiece} (hp : piece ∈ m.userCode) :
    piece.base < 2 ^ 64 := by
  simp only [userCode, List.mem_filter, Link.LoadedLink.textCode, List.mem_flatMap,
    List.mem_filter, List.mem_range, List.mem_map, beq_iff_eq] at hp
  obtain ⟨⟨seg, ⟨hSegMem, _⟩, low, hLowLt, count, _, rfl⟩, _⟩ := hp
  obtain ⟨_, hSegSize, hSegTop, -⟩ := m.link.segment_mapped hSegMem
  have hpow : 2 ^ 47 < 2 ^ 64 := by decide
  dsimp only
  omega

/-- Placing a `PlacedFn` from any object in `objects` gives a symbol address `≥ bias + code + 96`
and a piece in `m.userCode`. -/
theorem fn_placed_user {position : Nat} {obj : Obj.Object} {fn : Backend.PlacedFn}
    (found : objects[position]? = some obj)
    (placed : Backend.FnPlaced A64.link.textLayout obj fn)
    (relocs : ∀ r ∈ fn.asm.relocs,
      r.kind ≠ .abs64 ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes,
      m.link.symbolAddr fn.name = some addr ∧
      A64.target.codeAlign ∣ addr ∧
      m.link.bias + m.code + 96 ≤ addr ∧
      (∀ imp ∈ loaded.imports, imp.entry < addr) ∧
      (∀ placement : Backend.Placement, placement.codeBase = addr →
        placement.symbolAddr = m.link.symbolAddr →
        Backend.patchedBytes placement fn.asm = some bytes) ∧
      ⟨addr, bytes⟩ ∈ m.userCode := by
  have foundLink : m.link.objects[position + 1]? = some obj := by
    rw [m.objectsEq]
    exact found
  obtain ⟨addr, bytes, hFnAt⟩ :=
    m.link.fn_placed foundLink placed relocs (by decide) (by decide)
  obtain ⟨bytesText, hSecEq, -⟩ := placed.text
  obtain ⟨symIdx, hSymAt⟩ := List.getElem?_of_mem placed.symbol
  have hPreEq : (MachO.linkOptions opts).prelude = [] := by
    simp [MachO.linkOptions, m.preludeEq]
  have hFoundPre : ((MachO.linkOptions opts).prelude ++ objects)[position]? = some obj := by
    simpa [hPreEq] using found
  have hSecAt : obj.sections[0]? =
      some { name := ".text", kind := .text, align := A64.link.textLayout.fnAlign,
             bytes := bytesText } := by
    rw [hSecEq]; rfl
  obtain ⟨hAbove0, hEx⟩ :=
    m.linkedImports.textSymbolAbove hFoundPre hSymAt rfl hSecAt rfl
  obtain ⟨ex, hExFind, hExAddr⟩ := hEx rfl
  have hSymAddr := hFnAt.symbol
  simp only [Link.LoadedLink.symbolAddr, m.resolutionEq] at hSymAddr
  rw [hExFind] at hSymAddr
  simp only [Option.map_some, Option.some.injEq] at hSymAddr
  have hLenOpts : (MachO.linkOptions opts).imports.length = 4 := by
    simp [MachO.linkOptions, MachO.libSystemImports]
  rw [hLenOpts, m.thunkLen] at hAbove0
  have hAboveBias : m.link.bias + m.code + 96 ≤ addr := by
    rw [← hSymAddr, hExAddr]
    omega
  have hImpLt : ∀ imp ∈ loaded.imports, imp.entry < addr := by
    intro imp himp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    have hLenImp := m.imports_bounds.1
    have hImpBound := (m.imports_bounds.2.1 i (by omega) hi).2.2.2
    omega
  have hPieceUser : ⟨addr, bytes⟩ ∈ m.userCode := by
    simp only [userCode, List.mem_filter, decide_eq_true_eq]
    exact ⟨hFnAt.piece, hAboveBias⟩
  have hAlign4 : A64.target.codeAlign ∣ addr :=
    Nat.dvd_trans (by decide : A64.target.codeAlign ∣ A64.link.textLayout.fnAlign) hFnAt.aligned
  exact ⟨addr, bytes, hFnAt.symbol, hAlign4, hAboveBias, hImpLt, hFnAt.patched, hPieceUser⟩

/-- Each libSystem stub symbol resolves in `m.link.symbolAddr` to its loaded import entry. -/
theorem import_symbolAddr {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨hLen, hEach, -⟩ := m.imports_bounds
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hImpImg : i < image.imports.length := by
    rw [m.linkedImports.importsLength]
    change i < (MachO.linkOptions opts).imports.length
    simp only [MachO.linkOptions, MachO.libSystemImports, List.length_map, List.length_cons,
      List.length_nil]
    omega
  have hOptsLen : i < (MachO.linkOptions opts).imports.length := by
    simp only [MachO.linkOptions, MachO.libSystemImports, List.length_map, List.length_cons,
      List.length_nil]
    omega
  obtain ⟨-, hSym, hThunk, -, -, ex, hExFind, hExAddr, -⟩ := m.linkedImports.importEach i hImpImg hOptsLen
  have hEntry := (hEach i (by omega) hi).2.1
  have hSymEq := (hEach i (by omega) hi).1
  have hOptSym : ((MachO.linkOptions opts).imports[i]'hOptsLen).symbol =
      (MachO.libSystemImports[i]'(by simp [MachO.libSystemImports]; omega)).symbol := rfl
  simp only [Link.LoadedLink.symbolAddr, m.resolutionEq, hSymEq, ← hOptSym, ← hSym, hExFind,
    Option.map_some, hExAddr, hThunk, hEntry, m.thunkLen]
  congr 1
  rw [Nat.mul_comm i 24, Nat.add_assoc]

/-- The link's entry symbol `opts.entry` resolves to `loaded.entry`. -/
theorem entry_symbolAddr : m.link.symbolAddr opts.entry = some loaded.entry := by
  obtain ⟨-, resolution', hres', -, -, ex, hExFind, -, hEnt, -⟩ :=
    Linker.link_ok ⟨_, _, _, m.link.linked⟩
  have hSameRes : resolution' = m.resolution := by
    have h1 := m.link.resolved
    rw [hres'] at h1
    cases h1
    exact m.resolutionEq
  subst hSameRes
  have hOptEnt : m.link.opts.entry = opts.entry := by
    rw [m.optsEq]
    rfl
  rw [hOptEnt] at hExFind
  simp only [Link.LoadedLink.symbolAddr, m.resolutionEq, hExFind, Option.map_some,
    ← hEnt, m.imageEq, m.entryEq]

/-- Under Mach-O `resolveInputs`, `Build.cAddress` agrees with `m.link.symbolAddr` for every symbol. -/
theorem symbolAddr_eq_cAddress {built : Link.Build}
    (hObj : built.objects = objects)
    (hCSym : opts = { entry := "_start", cSymbols := built.cSymbols })
    (hImg : built.image = image) (sym : String) :
    built.cAddress A64.macosToolchain config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  change ((Link.symbolAddress
      (ObjectFormat.macho.resolveInputs built.objects
        { entry := "_start", cSymbols := built.cSymbols }).1
      (ObjectFormat.macho.resolveInputs built.objects
        { entry := "_start", cSymbols := built.cSymbols }).2 sym).map
    (· + if built.image.positionIndependent then config.loadBias else 0)) =
      m.link.symbolAddr sym
  have hOptsEq : (MachO.linkOptions { entry := "_start", cSymbols := built.cSymbols }) =
      m.link.opts := by
    rw [← hCSym, ← m.optsEq]
  have hNeImp : (MachO.linkOptions { entry := "_start", cSymbols := built.cSymbols }).imports.isEmpty =
      false := by
    simp [MachO.linkOptions, MachO.libSystemImports]
  have hPreNil : (MachO.linkOptions { entry := "_start", cSymbols := built.cSymbols }).prelude = [] := by
    rw [← hCSym]
    simp [MachO.linkOptions, m.preludeEq]
  have hObjEq : (Linker.linkImportInputs built.objects
      (MachO.linkOptions { entry := "_start", cSymbols := built.cSymbols })).getD built.objects =
      m.link.objects := by
    simp only [Linker.linkImportInputs, hNeImp, Bool.false_eq_true, ↓reduceIte]
    have hMach : (MachO.linkOptions { entry := "_start", cSymbols := built.cSymbols }).machine =
        .aarch64 := rfl
    have hThunk : Linker.thunkOf Obj.Machine.aarch64 = some m.thunk := m.linkedImports.thunkIs
    rw [hMach, hThunk]
    simp only [Option.map_some, Option.getD_some, hPreNil, hObj, m.objectsEq]
    rfl
  have hResEq : ObjectFormat.macho.resolveInputs built.objects
      { entry := "_start", cSymbols := built.cSymbols } = (m.link.objects, m.link.opts) := by
    change ((Linker.linkImportInputs built.objects _).getD built.objects, MachO.linkOptions _) = _
    rw [hObjEq, hOptsEq]
  rw [hResEq]
  unfold Link.symbolAddress Link.exportAddress Link.symbolExports
  have hResOk : (Linker.resolve (Linker.imageLayout m.link.objects m.link.opts) 0
      m.link.opts.cExports m.link.objects).toOption.map (·.exports) =
      some m.link.resolution.exports := by
    rw [m.link.resolved]
    rfl
  rw [hResOk]
  simp only [Bind.bind, Option.bind]
  have hBiasEq : (if built.image.positionIndependent then config.loadBias else 0) = m.link.bias := by
    change _ = if m.link.image.positionIndependent then m.link.config.loadBias else 0
    have hCfgLoad : config.loadBias = m.link.config.loadBias :=
      congrArg Loader.LoadConfig.loadBias m.configEq.symm
    rw [hImg, m.linkedImports.positionIndependent, ← m.imageEq, hCfgLoad]
  have hFind : (m.link.resolution.exports.find? fun ex => ex.name == sym) =
      m.link.resolution.exports.find? (fun ex => decide (ex.name = sym)) := rfl
  rw [hBiasEq, Link.LoadedLink.symbolAddr, hFind, Option.map_map]
  congr 1
  funext ex
  dsimp only [Function.comp_apply]
  exact Nat.add_comm _ _

end MacosLoadedLink

/-! ## Module realisation through macOS service lowering -/

/-- A helper `LinkTarget` sharing `A64.link`'s data layout and reactor stub parameters, while
executing on `A64.macosTarget`. Used only as a parameter container for shared `Link` definitions
(`RealisesCore`, `ReactorCode`, `Match`); `A64.macos` keeps `A64.macosToolchain` (Mach-O and
`Os.macos`). -/
@[reducible] def macosLink : Link.LinkTarget :=
  { toSelTarget := macosTarget
    inhabited := show Inhabited macosTarget.Reg from (inferInstance : Inhabited Reg)
    name := "arm64-macos"
    textLayout := A64.textLayout
    reactorInstrs := A64.reactorInstrs
    rootFits := fun stub => decide (Backend.roundUp16 stub.rootBytes ≤ A64.frameReach)
    stubStack := A64.reactorStack
    stubSteps := A64.reactorSteps
    codeLength := A64.codeLength
    entryCode := "A64.reactorInstrs, run on the macOS model by Millipede.A64.macosReactorRun"
    loadEnv := fun oracle loaded => (A64.machEnv oracle loaded, loaded.imports)
    withC := fun env entries => (env.1.withC entries, env.2)
    start := A64.startState
    cMade := fun env addr sym sig =>
      ∃ entry, Backend.MachEnv.cEntryAt env.1 addr = some entry ∧
        CEntry.ofSig addr sym sig = .ok entry }

/-- Any multi-step execution on `macosLink` preserves placed code in memory. -/
theorem macosLink_codeKept {env : macosLink.Env} :
    ∀ (steps : Nat) {state next : macosLink.State} {code : List CodePiece},
      macosLink.stepN env steps state = some next →
      macosLink.CodeIn env (macosLink.mem state) code →
      macosLink.CodeIn env (macosLink.mem next) code
  | 0, state, next, _, hstep, hcode => by
    cases hstep
    exact hcode
  | steps + 1, state, next, code, hstep, hcode => by
    change (macosTarget.step env state).bind (macosTarget.stepN env steps) = some next at hstep
    cases h1 : macosTarget.step env state with
    | none => simp [h1] at hstep
    | some mid =>
      rw [h1, Option.bind_some] at hstep
      exact macosLink_codeKept steps hstep
        (SelTarget.CodeIn.of_kept hcode (macos_laws.step_kept env state mid h1))

private theorem perform_appends_regions {oracle : Oracle} {world : World} {mem : Memory}
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (h : SyscallSpec.linux.perform oracle world mem args = some out) :
    world <+: out.world ∧ out.mem.regions = mem.regions := by
  cases args with
  | nil => simp [SyscallSpec.perform] at h
  | cons number rest =>
    simp only [SyscallSpec.perform] at h
    split at h
    · cases h
      constructor
      · exact ⟨[_], rfl⟩
      · cases (SyscallSpec.linux.buffers number.toNat (rest.map BitVec.toNat)).output <;> rfl
    · cases h

private theorem macosService_of_mem {num : Nat} {sym : String}
    (hmem : (num, sym) ∈ Os.macos.serviceCalls.getD []) : macosService sym = some num := by
  simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem macosServiceCalls_implements {oracle : Oracle} {calls : CallEnv 64}
    {num : Nat} {sym : String} (hmem : (num, sym) ∈ Os.macos.serviceCalls.getD [])
    {world : World} {args : List (BitVec 64)} {mem : Memory}
    (harity : linuxSyscallArity num = some args.length) :
    macosServiceCalls oracle calls sym world args mem =
      SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 num :: args) := by
  have hsvc : macosService sym = some num := macosService_of_mem hmem
  simp only [macosServiceCalls, hsvc]
  have hex : ∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity := ⟨_, harity, rfl⟩
  simp [hex]

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {k : α} {v : β} : ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      rename_i heq
      rw [beq_iff_eq] at heq
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private theorem step_callService_sameSetting {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn table fn = .ok fn')
    {setting : Lin.Setting Nat 64}
    (noClobber : ∀ slot, setting.clobbered slot = false)
    (implements : ∀ num sym, (num, sym) ∈ table →
      ∀ world args mem, linuxSyscallArity num = some args.length →
        setting.calls sym world args mem =
          setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args))
    {s : Lin.State Nat 64} {cfg : Lin.Config Nat 64}
    (hstep : Lin.step setting fn.code s = some cfg) :
    Lin.step setting fn'.code s = some cfg := by
  simp only [Lin.step] at hstep ⊢
  cases hget : fn.code[s.pc]? with
  | none => simp [hget] at hstep
  | some instr =>
    rw [hget] at hstep
    obtain ⟨instr', hget', hcall⟩ := callServiceFn_code_getElem? ok hget
    rw [hget']
    rcases callService_ok hcall with ⟨num, sym, args, dst, hinstr, hlook, harity, hinstr'⟩ | ⟨_, hinstr'⟩
    · subst hinstr
      subst hinstr'
      have hmem : (num, sym) ∈ table := mem_of_lookup_eq_some hlook
      have hlen : (Lin.Operand.evalList s.vals args).length = args.length := by
        simp [Lin.Operand.evalList]
      have himpl := implements num sym hmem s.world (Lin.Operand.evalList s.vals args) s.mem
        (by simpa [hlen] using harity)
      dsimp only at hstep ⊢
      rw [himpl]
      have hEval : Lin.Operand.evalList s.vals (Lin.Operand.imm num :: args) =
          BitVec.ofNat 64 num :: Lin.Operand.evalList s.vals args := rfl
      rw [hEval] at hstep
      have hSurv : (fun l => if setting.clobbered l then setting.junk (s.calls + 1) l else s.vals l) =
          s.vals := by
        funext l
        simp [noClobber l]
      rw [hSurv]
      exact hstep
    · subst hinstr'
      cases instr' with
      | jmp l =>
        simpa [Lin.State.jump, callServiceFn_findLabel ok] using hstep
      | jnz cond l =>
        dsimp only at hstep ⊢
        split at hstep <;> simp_all [Lin.State.jump, callServiceFn_findLabel ok]
      | jcmp cmp lhs rhs l =>
        dsimp only at hstep ⊢
        split at hstep <;> simp_all [Lin.State.jump, callServiceFn_findLabel ok]
      | _ => exact hstep

private theorem runSteps_callService_sameSetting {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn table fn = .ok fn')
    {setting : Lin.Setting Nat 64}
    (noClobber : ∀ slot, setting.clobbered slot = false)
    (implements : ∀ num sym, (num, sym) ∈ table →
      ∀ world args mem, linuxSyscallArity num = some args.length →
        setting.calls sym world args mem =
          setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args)) :
    ∀ (steps : Nat) {cfg cfg' : Lin.Config Nat 64},
      Lin.runSteps setting fn.code steps cfg = some cfg' →
      Lin.runSteps setting fn'.code steps cfg = some cfg'
  | 0, _, _, h => h
  | _ + 1, .returned _, _, h => h
  | steps + 1, .running s, cfg', h => by
    simp only [Lin.runSteps] at h ⊢
    cases h1 : Lin.step setting fn.code s with
    | none => simp [h1] at h
    | some mid =>
      rw [h1] at h
      rw [step_callService_sameSetting ok noClobber implements h1]
      exact runSteps_callService_sameSetting ok noClobber implements steps h

private theorem callServiceFn_sameSetting_runs {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn table fn = .ok fn')
    {setting : Lin.Setting Nat 64}
    (noClobber : ∀ slot, setting.clobbered slot = false)
    (implements : ∀ num sym, (num, sym) ∈ table →
      ∀ world args mem, linuxSyscallArity num = some args.length →
        setting.calls sym world args mem =
          setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args))
    (call : Lin.CallInputs 64) {out : Lin.Returned 64}
    (runs : fn.Runs setting call.args call.mem call.world out) :
    fn'.Runs setting call.args call.mem call.world out := by
  refine ⟨?_, by rw [callServiceFn_results ok]; exact runs.2⟩
  obtain ⟨steps, hrun⟩ := runs.1
  refine ⟨steps, ?_⟩
  simp only [Lin.Fn.run, Lin.Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    callServiceFn_dataBytes ok, callServiceFn_params ok] at hrun ⊢
  obtain ⟨state, ⟨entryMem, hEnt, vals, hVals, rfl⟩, cfg', hSteps, hLeave⟩ := hrun
  exact ⟨_, ⟨entryMem, hEnt, vals, hVals, rfl⟩, cfg',
    runSteps_callService_sameSetting ok noClobber implements steps hSteps, hLeave⟩

/-- A Flat function compiled through `Os.macos` service lowering, `A64.regConv` register allocation,
and `A64.assemble`/`patchedBytes`. -/
structure MacosFlatCompiled (flatFn : Flat.Fn) (servicedFn : Lin.Fn Nat)
    (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement) : Prop where
  /-- Linux-numbered system calls were lowered to macOS libSystem stub calls -/
  serviced : Backend.callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- the register allocator and backend passes accepted the service-lowered function -/
  backend : Backend.runFn A64.regConv 64 servicedFn = .ok allocated
  /-- instruction selection, assembly, and patching placed its bytes into `placement.code` -/
  emitted : ∃ instrs asm bytes,
    macosTarget.kit.select allocated = .ok instrs ∧
    macosTarget.assemble instrs = .ok asm ∧
    placement.codeBase % macosTarget.codeAlign = 0 ∧
    macosTarget.patch placement asm = some bytes ∧
    ⟨placement.codeBase, bytes⟩ ∈ placement.code

private theorem macos_allocated_runs {oracle : Oracle} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement)
    (calls : CallEnv 64) (sp : BitVec 64) (machMem linMem : Memory)
    (world : World) (args : List (BitVec 64)) (fuel : Nat) (out : Flat.Returned 64)
    (hflat : flatFn.run
      { env := macosServiceCalls oracle calls, oracle := oracle, syscalls := SyscallSpec.linux }
      fuel (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp) world args
      (withMachineBlock linMem machMem
        (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp)
        (macosTarget.frameOf allocated).dataBytes) = .returned out) :
    allocated.Runs
      { oracle := oracle, syscalls := SyscallSpec.linux, calls := macosServiceCalls oracle calls,
        dataAddr := macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp,
        clobbered := macosTarget.kit.conv.callClobbers, junk := fun _ _ => 0 }
      args (withMachineBlock linMem machMem
        (macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp)
        (macosTarget.frameOf allocated).dataBytes) world out := by
  let dataAddr := macosTarget.dataAddrAt (macosTarget.frameOf allocated) sp
  let flatMem := withMachineBlock linMem machMem dataAddr (macosTarget.frameOf allocated).dataBytes
  let flatCtx : Flat.Ctx 64 :=
    { env := macosServiceCalls oracle calls, oracle := oracle, syscalls := SyscallSpec.linux }
  let src := Linearize.setting flatCtx dataAddr
  have hlin : (Linearize.fn flatFn).Runs src args flatMem world out :=
    Linearize.correct 64 ⟨flatCtx, dataAddr, ⟨args, flatMem, world⟩⟩ flatFn fuel out hflat
  have hserv : servicedFn.Runs src args flatMem world out :=
    callServiceFn_sameSetting_runs comp.serviced (fun _ => rfl)
      (fun num sym hmem _ _ _ harity => macosServiceCalls_implements hmem harity)
      ⟨args, flatMem, world⟩ hlin
  let dst : Lin.Setting (Lin.Loc Reg) 64 :=
    { oracle := oracle, syscalls := SyscallSpec.linux, calls := macosServiceCalls oracle calls,
      dataAddr := dataAddr, clobbered := A64.regConv.callClobbers, junk := fun _ _ => 0 }
  have hagree : Backend.SettingsAgree A64.regConv.callClobbers src dst :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩
  exact Backend.runFn_sound (R := Reg) (width := 64) (by decide)
    ⟨servicedFn, allocated, comp.backend⟩ ⟨src, dst, hagree⟩ ⟨args, flatMem, world⟩ out hserv

/-- Machine realisation of a compiled Flat function on `A64.macosTarget` without an instruction
step bound (used for unbounded functions calling libSystem stubs). -/
theorem macos_flat_realises {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)}
    {env : macosTarget.Env} {placement : Placement} {calls : CallEnv 64}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement)
    (callees : macosTarget.CalleesRealise env placement (macosServiceCalls (macosTarget.oracle env) calls)
      (Backend.callSyms allocated.code) allocated.hiddenCalls) :
    macosTarget.Realises env placement.code placement.codeBase
      (macosTarget.stackNeed placement allocated) allocated.hiddenResult
      (Link.flatMeaning macosLink
        { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
          syscalls := SyscallSpec.linux }
        flatFn allocated) := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  have hselOk := SelTarget.SelectCorrectWithin.selectCorrect macosTarget macos_select_within
    allocated instrs asm env placement bytes
    (macosServiceCalls (macosTarget.oracle env) calls) hsel hasm halign hpatch hpiece callees
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  obtain ⟨fuel, out, hflat, rfl⟩ := hmean
  have hruns := macos_allocated_runs comp calls sp entry.mem linMem entry.world args fuel out hflat
  refine hselOk entry sp retAddr args linMem hidden out.outcome hcodeIn hentryOk hview hundef ?_
  rw [hsys]
  exact ⟨fun _ _ => 0, out, hruns, rfl⟩

/-- Machine realisation of a compiled Flat function on `A64.macosTarget` within `bound` machine
steps, using `Link.tickBounded_of_span`, `Lin.callBound_bounded`, and `macos_select_within`. -/
theorem macos_flat_realises_within {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)}
    {env : macosTarget.Env} {placement : Placement} {calls : CallEnv 64}
    {cost : String → Option Nat} {span ticks : Nat} {callCost : String → Nat}
    {callBound : Lin.CallBound}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement)
    (callees : macosTarget.CalleesWithin env placement (macosServiceCalls (macosTarget.oracle env) calls)
      cost (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound)
    {bound : Nat}
    (boundHolds : ∀ instrs : List Instr, macosTarget.kit.select allocated = .ok instrs →
      Link.machineBound ticks span instrs.length callBound ≤ bound) :
    macosTarget.RealisesWithin env placement.code placement.codeBase
      (macosTarget.stackNeed placement allocated) allocated.hiddenResult (some bound)
      (Link.flatMeaningWithin macosLink
        { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
          syscalls := SyscallSpec.linux }
        flatFn allocated ticks) := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  have hTick := Link.tickBounded_of_span checked
  obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded callsChecked
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
  obtain ⟨fuel, out, hflat, hcostLe, rfl⟩ := hmean
  have hruns := macos_allocated_runs comp calls sp entry.mem linMem entry.world args fuel out hflat
  obtain ⟨linSteps, hLinStepsLe, hrun⟩ := hTick _ args _ entry.world out hruns
  have hLinMean : macosTarget.linMeaningWithin (macosTarget.oracle env) (macosTarget.syscalls env)
      (macosServiceCalls (macosTarget.oracle env) calls) allocated linSteps ticks sp entry.mem
      entry.world args linMem out.outcome := by
    rw [hsys]
    exact ⟨fun _ _ => 0, out, hrun, hruns.2, rfl, hcostLe⟩
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hbound⟩ :=
    macos_select_within allocated instrs asm env placement bytes
      (macosServiceCalls (macosTarget.oracle env) calls) cost linSteps ticks
      hsel hasm halign hpatch hpiece callees entry sp retAddr args linMem hidden out.outcome
      hcodeIn hentryOk hview hundef hLinMean
  refine ⟨steps, final, hstepN, hexit, hspWithin, fun b hb => ?_⟩
  cases hb
  have hSelBound := hbound callCost potential callBound.perTick 0 costsLe hCallsBounded
  have hSpanBound : linSteps ≤ (ticks + 1) * span :=
    Nat.le_trans hLinStepsLe (Nat.mul_le_mul_right span (Nat.add_le_add_right hcostLe 1))
  have hPerTick : callBound.perTick * out.cost ≤ callBound.perTick * ticks :=
    Nat.mul_le_mul_left callBound.perTick hcostLe
  have hMach := boundHolds instrs hsel
  rw [Link.machineBound] at hMach
  rw [hPot0, Nat.zero_mul, Nat.add_zero] at hSelBound
  have hMul : (linSteps + 1) * (2 * instrs.length) ≤ ((ticks + 1) * span + 1) * (2 * instrs.length) :=
    Nat.mul_le_mul_right (2 * instrs.length) (Nat.add_le_add_right hSpanBound 1)
  have hSum : steps ≤ ((ticks + 1) * span + 1) * (2 * instrs.length) + callBound.entry +
      callBound.perTick * ticks := by
    omega
  exact Nat.le_trans hSum hMach

/-- A Core function compiled to a placed AArch64 macOS binary through `Lower.lowerFn`,
`Backend.callServiceFn`, and `Backend.runFn`. -/
structure MacosCoreCompiled (core : Core.Ctx) (f : Core.Fn) (flatFn : Flat.Fn)
    (servicedFn : Lin.Fn Nat) (allocated : Lin.Fn (Lin.Loc Reg)) (env : macosTarget.Env)
    (placement : Placement) (calls : CallEnv 64) : Prop where
  /-- lowering the Core function produced `flatFn` -/
  lowered : Lower.lowerFn .w64 f = .ok flatFn
  /-- compilation of `flatFn` produced `allocated` and placed it at `placement` -/
  compiled : MacosFlatCompiled flatFn servicedFn allocated placement
  /-- `Lower.statement`'s premises hold at every valid call entry -/
  premises : ∀ sp : BitVec 64,
    (sp.toNat + macosLink.retBytes) % 16 = 0 →
    macosLink.stackNeed placement allocated ≤ sp.toNat →
    sp.toNat + macosLink.retBytes < 2 ^ 64 →
    Lower.Premises .w64 core
      (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls))
      f flatFn (macosLink.dataAddrAt (macosLink.frameOf allocated) sp)
      (Link.callStack macosLink sp (macosLink.stackNeed placement allocated))

private theorem macos_hiddenResult_eq {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (lowered : Lower.lowerFn .w64 f = .ok flatFn)
    (comp : MacosFlatCompiled flatFn servicedFn allocated placement) :
    allocated.hiddenResult = Lower.Convention.hiddenOf .w64 f.sig := by
  have h1 := (Link.runFn_hidden comp.backend).1
  have h2 := Backend.callServiceFn_hiddenResult comp.serviced
  have h3 := Link.lowerFn_hidden lowered
  have h4 : (Linearize.fn flatFn).hiddenResult = flatFn.hiddenResult := rfl
  rw [h1, h2, h4, h3.1]

/-- Lift `Lower.statement` and machine realisation of a compiled Flat function to `Link.RealisesCoreAt`
on `macosLink`. -/
theorem macos_core_realises_of_flat {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : List Core.Val → Option Nat}
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (machine : ∀ (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec 64)
      (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool)
      (out : CallOutcome 64) (fuel flatCost : Nat),
      macosLink.CodeIn env (macosLink.mem entry) placement.code →
      macosLink.EntryOk placement.codeBase allocated.hiddenResult args retAddr
        (macosLink.stackNeed placement allocated) entry sp →
      Backend.MemView linMem (macosLink.mem entry) (fun a => hidden a ||
        Backend.inRange (sp.toNat + macosLink.retBytes - macosLink.stackNeed placement allocated)
          (macosLink.stackNeed placement allocated) a) →
      (∀ addr, macosLink.undef entry addr = false) →
      flatFn.run
        (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls))
        fuel (macosLink.dataAddrAt (macosLink.frameOf allocated) sp) (macosLink.world entry) args
        (withMachineBlock linMem (macosLink.mem entry)
          (macosLink.dataAddrAt (macosLink.frameOf allocated) sp)
          (macosLink.frameOf allocated).dataBytes) =
        .returned { outcome := out, cost := flatCost } →
      flatCost ≤ Lower.tickBoundAt .w64 f flatFn vals →
      ∃ steps final, macosLink.stepN env steps entry = some final ∧
        (macosLink.ExitOk entry sp retAddr (macosLink.stackNeed placement allocated) hidden out final ∨
          macosLink.ExitedEarly out final) ∧
        macosLink.SpWithin env entry steps
          (sp.toNat + macosLink.retBytes - macosLink.stackNeed placement allocated)
          (sp.toNat + macosLink.retBytes) ∧
        ∀ bound, cost vals = some bound → steps ≤ bound) :
    Link.RealisesCoreAt macosLink env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) cost f.sig (Core.Fn.meaning core f) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined
    convOk represents coreReturns
  let need := macosLink.stackNeed placement allocated
  let frame := macosLink.frameOf allocated
  let dataAddr := macosLink.dataAddrAt frame sp
  let flatMem := withMachineBlock linMem (macosLink.mem entry) dataAddr frame.dataBytes
  have hdataBytesEq : flatFn.dataBytes = frame.dataBytes := by
    have h1 := (Link.runFn_keeps compiled.compiled.backend).2
    have h2 := Backend.callServiceFn_dataBytes compiled.compiled.serviced
    have h3 : (Linearize.fn flatFn).dataBytes = flatFn.dataBytes := rfl
    have h4 : frame.dataBytes = allocated.dataBytes := rfl
    rw [h4, h1, h2, h3]
  have inBlock : ∀ addr, dataAddr ≤ addr → addr < dataAddr + flatFn.dataBytes →
      Link.callStack macosLink sp need addr = true := fun addr above below =>
    Link.dataBlock_in_callStack (Link.stackBytes_le_stackNeed macosLink _ allocated)
      entryOk.stackRoom.1 above (hdataBytesEq ▸ below)
  have outside : ∀ addr, Link.callStack macosLink sp need addr = false →
      flatMem.bytes addr = linMem.bytes addr := by
    intro addr notFree
    have notBlock : ¬ (dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨a, b⟩ => by
      have hT := inBlock addr a (hdataBytesEq ▸ b)
      rw [hT] at notFree
      cases notFree
    simp [flatMem, Backend.withMachineBlock, notBlock]
  have notStack : ∀ addr, linMem.readable addr 1 = true →
      Link.callStack macosLink sp need addr = false := fun addr readable => by
    have hNR := (view.readable addr readable).2
    rw [Bool.or_eq_false_iff] at hNR
    exact hNR.2
  have agree : Link.AgreeAccessible linMem flatMem :=
    { regions := rfl, bytes := fun addr readable => outside addr (notStack addr readable) }
  have sameView := Link.AgreeAccessible.callView agree .w64 f.sig conv vals (args.map BitVec.toNat)
  have noRegion : ∀ addr, Link.callStack macosLink sp need addr = true →
      (flatMem.regions.any (·.contains addr)) = false := by
    intro addr free
    cases hcov : flatMem.regions.any (·.contains addr) with
    | false => rfl
    | true =>
      have readable : linMem.readable addr 1 = true := by
        rw [Link.Memory.readable_one]
        exact hcov
      have hF := notStack addr readable
      rw [free] at hF
      cases hF
  have premises := compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap
  obtain ⟨out, ⟨fuel, flatCost, ran, flatCostLe⟩, outRepresents⟩ :=
    Lower.statement .w64 core
      (Link.flatCtx macosLink env (macosServiceCalls (macosTarget.oracle env) calls))
      f flatFn dataAddr (Link.callStack macosLink sp need) compiled.lowered premises conv convOk vals
      (macosLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by rw [congrArg (·.represents) sameView]; exact represents) noRegion coreReturns
  have hHiddenEq := macos_hiddenResult_eq compiled.lowered compiled.compiled
  change Flat.Fn.run _ _ _ _ _ ((args.map BitVec.toNat).map (BitVec.ofNat 64)) _ = _ at ran
  rw [Link.map_ofNat_toNat args] at ran
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hcost⟩ :=
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn
      (hHiddenEq ▸ entryOk) view defined ran flatCostLe
  refine ⟨out, steps, final, Link.Represents.of_agree (mem := linMem) (mem' := flatMem) rfl
      (fun a h => outside a h) ?_, hstepN, hexit, hspWithin, hcost⟩
  rw [← congrArg (·.spans) sameView]
  exact outRepresents

/-- `Link.RealisesCore` for a compiled Core function without a step bound. -/
theorem macos_core_realises {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees : macosTarget.CalleesRealise env placement (macosServiceCalls (macosTarget.oracle env) calls)
      (Backend.callSyms allocated.code) allocated.hiddenCalls) :
    Link.RealisesCore macosLink env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) none f.sig (Core.Fn.meaning core f) := by
  have hflat := macos_flat_realises hsys compiled.compiled callees
  refine macos_core_realises_of_flat compiled fun vals entry sp retAddr args linMem hidden out
      fuel flatCost codeIn entryOk view defined ran _ => ?_
  have hran' : flatFn.run
      { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
        syscalls := SyscallSpec.linux }
      fuel (macosLink.dataAddrAt (macosLink.frameOf allocated) sp) (macosLink.world entry) args
      (withMachineBlock linMem (macosLink.mem entry)
        (macosLink.dataAddrAt (macosLink.frameOf allocated) sp)
        (macosLink.frameOf allocated).dataBytes) =
      .returned { outcome := out, cost := flatCost } := by
    simpa only [Link.flatCtx, hsys] using ran
  obtain ⟨steps, final, hstepN, hexit, hspWithin⟩ :=
    hflat entry sp retAddr args linMem hidden out codeIn entryOk view defined
      ⟨fuel, { outcome := out, cost := flatCost }, hran', rfl⟩
  exact ⟨steps, final, hstepN, hexit, hspWithin, fun _ h => by cases h⟩

/-- `Link.RealisesCoreAt` for a compiled Core function within a bound in `vals`. -/
theorem macos_core_realises_within {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : macosTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : String → Option Nat}
    {span : Nat} {bound : List Core.Val → Nat} {callCost : String → Nat}
    {callBound : Lin.CallBound}
    (hsys : macosTarget.syscalls env = SyscallSpec.linux)
    (compiled : MacosCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees : macosTarget.CalleesWithin env placement (macosServiceCalls (macosTarget.oracle env) calls)
      cost (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound)
    (boundHolds : ∀ vals (instrs : List Instr), macosTarget.kit.select allocated = .ok instrs →
      Link.machineBound (Lower.tickBoundAt .w64 f flatFn vals) span instrs.length callBound ≤ bound vals) :
    Link.RealisesCoreAt macosLink env placement.code placement.codeBase
      (macosLink.stackNeed placement allocated) (fun vals => some (bound vals)) f.sig
      (Core.Fn.meaning core f) := by
  refine macos_core_realises_of_flat compiled fun vals entry sp retAddr args linMem hidden out
      fuel flatCost codeIn entryOk view defined ran flatCostLe => ?_
  have hran' : flatFn.run
      { env := macosServiceCalls (macosTarget.oracle env) calls, oracle := macosTarget.oracle env,
        syscalls := SyscallSpec.linux }
      fuel (macosLink.dataAddrAt (macosLink.frameOf allocated) sp) (macosLink.world entry) args
      (withMachineBlock linMem (macosLink.mem entry)
        (macosLink.dataAddrAt (macosLink.frameOf allocated) sp)
        (macosLink.frameOf allocated).dataBytes) =
      .returned { outcome := out, cost := flatCost } := by
    simpa only [Link.flatCtx, hsys] using ran
  have hflat := macos_flat_realises_within hsys compiled.compiled callees checked costsLe
    callsChecked (boundHolds vals)
  exact hflat entry sp retAddr args linMem hidden out codeIn entryOk view defined
    ⟨fuel, { outcome := out, cost := flatCost }, hran', flatCostLe, rfl⟩

/-! ## Separate compilation and program realisation on Mach-O -/

/-- The `Link.ProgramCode` view of a Mach-O linked `HeadlineRun`: symbols resolve through
`m.link.symbolAddr` (matching `MachO.load`), executable code is `m.userCode`, and declarations come
from `CompiledUnit.exports run.units` defaulting external/service stack allowances to
`Driver.cStack`. -/
def macosProgram (run : Link.HeadlineRun) {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} (m : MacosLoadedLink objects opts image run.config run.loaded) :
    Link.ProgramCode macosLink where
  env := run.env macosLink
  code := m.userCode
  symbolAddr := m.link.symbolAddr
  symbolStack := fun sym =>
    ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack
  symbolCost := fun sym => (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.bound)
  symbolSized := fun sym => (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  sigs := fun sym => (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig)
  core := run.meaning run.oracle

private theorem decl_find?_of_nodup {decls : List Decl} (nodup : (decls.map (·.name)).Nodup)
    {decl : Decl} (hmem : decl ∈ decls) :
    Core.Decl.find? decls decl.name = some decl := by
  unfold Core.Decl.find?
  exact Link.find?_key nodup hmem (fun other => decide_eq_true_iff)

private theorem macosProgram_decls_eq {run : Link.HeadlineRun} {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    {decl : Decl} (hmem : decl ∈ CompiledUnit.exports run.units) :
    (macosProgram run m).sigs decl.name = some decl.sig ∧
    (macosProgram run m).symbolStack decl.name = decl.stack ∧
    (macosProgram run m).symbolCost decl.name = decl.bound ∧
    (macosProgram run m).symbolSized decl.name = decl.sizeCost := by
  have hfind := decl_find?_of_nodup nodup hmem
  simp [macosProgram, hfind]

private theorem canonicalOutcome_keepsRegions {sig : Core.Sig} {conv : Lower.Convention}
    {words : List Nat} {mem : Memory} {spans : List Lower.Span} {result : Core.CallResult}
    {outcome : CallOutcome 64}
    (h : Link.canonicalOutcome .w64 sig conv words mem spans result = some outcome) :
    outcome.mem.regions = mem.regions := by
  simp only [Link.canonicalOutcome, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨written, writtenOk, placed, placedOk, rfl⟩ := h
  exact (Link.placeResult_regions placedOk).trans (Link.writeFinals_regions writtenOk)

private theorem canonicalCalls_keepsRegions {core : Core.Env} {sigs : String → Option Core.Sig}
    {sym : String} {world : World} {args : List (BitVec 64)} {mem : Memory}
    {outcome : CallOutcome 64}
    (h : Link.canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    outcome.mem.regions = mem.regions := by
  simp only [Link.canonicalCalls, bind, Option.bind_eq_some_iff, Except.toOption] at h
  obtain ⟨sig, _, conv, _, vals, _, rest⟩ := h
  split at rest
  · cases rest
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨result, _, rest⟩ := rest
    split at rest
    · cases rest
    · exact canonicalOutcome_keepsRegions rest

private theorem macosServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv 64} {sym : String}
    (notSvc : macosService sym = none) :
    macosServiceCalls oracle calls sym = calls sym := by
  funext world args mem
  simp [macosServiceCalls, notSvc]

private theorem macosService_some_mem {sym : String} {num : Nat} (h : macosService sym = some num) :
    (num, sym) ∈ Os.macos.serviceCalls.getD [] := by
  simp only [macosService, Option.map_eq_some_iff] at h
  obtain ⟨⟨n, s⟩, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have heq := List.find?_some hfind
  simp only [beq_iff_eq] at heq
  simpa [heq] using hmem

private theorem not_macosService_of_above96 {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : MacosLoadedLink objects opts image config loaded)
    {sym : String} {addr : Nat}
    (haddr : m.link.symbolAddr sym = some addr) (habove : m.link.bias + m.code + 96 ≤ addr) :
    macosService sym = none := by
  by_cases hnone : macosService sym = none
  · exact hnone
  · obtain ⟨num, hsvc⟩ := Option.ne_none_iff_exists'.mp hnone
    have hmemSvc := macosService_some_mem hsvc
    obtain ⟨hLen, hEach, -⟩ := m.imports_bounds
    have hexImp : ∃ imp ∈ loaded.imports, imp.symbol = sym := by
      simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmemSvc
      rcases hmemSvc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨loaded.imports[0]'(by omega), List.getElem_mem _, (hEach 0 (by omega) (by omega)).1⟩
      · exact ⟨loaded.imports[1]'(by omega), List.getElem_mem _, (hEach 1 (by omega) (by omega)).1⟩
      · exact ⟨loaded.imports[2]'(by omega), List.getElem_mem _, (hEach 2 (by omega) (by omega)).1⟩
      · exact ⟨loaded.imports[3]'(by omega), List.getElem_mem _, (hEach 3 (by omega) (by omega)).1⟩
    obtain ⟨imp, himp, rfl⟩ := hexImp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    have himpAddr := m.import_symbolAddr (List.getElem_mem hi)
    have hImpLt := (hEach i (by omega) hi).2.2.2
    rw [himpAddr, Option.some.injEq] at haddr
    omega

private theorem macos_bind_run {a : Lin.Module Nat} {b : Lin.Module (Lin.Loc Reg)}
    (h : (Backend.callServices Os.macos a >>= Backend.run A64.regConv 64) = .ok b) :
    ∃ s, Backend.callServices Os.macos a = .ok s ∧ Backend.run A64.regConv 64 s = .ok b := by
  cases hs : Backend.callServices Os.macos a with
  | error _ => simp [Bind.bind, Except.bind, hs] at h
  | ok s => exact ⟨s, rfl, by simpa [Bind.bind, Except.bind, hs] using h⟩

private theorem macos_allocated_of_compileUnitParts {imports : List Decl} {module : Core.Module}
    {parts : Driver.UnitParts A64.macosToolchain}
    (facts : Driver.PartsFacts A64.macosToolchain imports module parts)
    {nodup : (parts.rewritten.fns.map (·.name)).Nodup}
    {coreFn : Core.Fn} (hcoreMem : coreFn ∈ parts.rewritten.fns)
    {allocated : Lin.Fn (Lin.Loc Reg)}
    (hallocMem : allocated ∈ parts.allocated.fns) (hname : allocated.name = coreFn.name) :
    ∃ flatFn servicedFn,
      Lower.lowerFn .w64 coreFn = .ok flatFn ∧
      Backend.callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn ∧
      Backend.runFn A64.regConv 64 servicedFn = .ok allocated ∧
      16 % flatFn.dataAlign = 0 ∧
      flatFn.dataBytes = allocated.dataBytes := by
  obtain ⟨flatModule, lowered, aligned, allocOk⟩ := facts.lowered
  obtain ⟨servicedMod, hservOk, hrunModOk⟩ := macos_bind_run (b := parts.allocated) allocOk
  obtain ⟨_, _, hservLen, hservAt⟩ := Backend.callServices_ok rfl hservOk
  obtain ⟨_, _, hrunLen, hrunAt⟩ := Backend.run_ok hrunModOk
  obtain ⟨position, hallocAt⟩ := List.getElem?_of_mem hallocMem
  have hltServ : position < servicedMod.fns.length := by
    rw [← hrunLen]; exact (List.getElem?_eq_some_iff.mp hallocAt).1
  have hltFlat : position < flatModule.fns.length := by
    have : servicedMod.fns.length = (linearize flatModule).fns.length := hservLen
    simp only [linearize, List.length_map] at this
    omega
  have hflatAt : flatModule.fns[position]? = some flatModule.fns[position] := by simp [hltFlat]
  obtain ⟨servicedFn, hservFnAt, hservFnOk⟩ :=
    hservAt position (Linearize.fn flatModule.fns[position]) (by simp [linearize, hflatAt])
  obtain ⟨allocated', hallocAt', hrunFnOk⟩ := hrunAt position servicedFn hservFnAt
  obtain rfl : allocated = allocated' := Option.some.inj (hallocAt.symm.trans hallocAt')
  have hflatMem := List.mem_of_getElem? hflatAt
  obtain ⟨g, gMem, gLowered⟩ := Linker.mapM_ok_result (Link.lower_fns lowered) _ hflatMem
  have hgName : g.name = coreFn.name := by
    have h1 := Link.lowerFn_name gLowered
    have h2 := Backend.callServiceFn_name hservFnOk
    have h3 := (Link.runFn_keeps hrunFnOk).1
    have h4 : (Linearize.fn flatModule.fns[position]).name = flatModule.fns[position].name := rfl
    rw [← hname, h3, h2, h4, h1]
  have gIsCore : g = coreFn := Link.eq_of_key nodup gMem hcoreMem hgName
  subst gIsCore
  have hAlign := Link.checkDataAlign_mem aligned flatModule.fns[position] hflatMem
  have hBytes : flatModule.fns[position].dataBytes = allocated.dataBytes := by
    have h2 := Backend.callServiceFn_dataBytes hservFnOk
    have h3 := (Link.runFn_keeps hrunFnOk).2
    have h4 : (Linearize.fn flatModule.fns[position]).dataBytes = flatModule.fns[position].dataBytes := rfl
    rw [h3, h2, h4]
  exact ⟨flatModule.fns[position], servicedFn, gLowered, hservFnOk, hrunFnOk, hAlign, hBytes⟩

private theorem step_concrete_of_fn {step : Link.CompileStep} {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    {fn : Core.Fn} (hmem : fn ∈ step.module.fns) (hplain : fn.params.isEmpty = true) :
    ∀ g ∈ step.module.fns, g.params.isEmpty = true :=
  Link.CompileStep.separable_concrete stepFacts.separable hmem hplain

private theorem step_rewritten_fns_eq {step : Link.CompileStep}
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true) :
    parts.rewritten.fns = Link.inlined step.imports step.module.fns := by
  have hfilt : (Driver.concreteModule step.imports step.module).fns = step.module.fns :=
    List.filter_eq_self.mpr concrete
  rw [stepFacts.facts.rewritten]
  simp only [Inline.module, hfilt]
  rfl

private theorem step_ownInstances_eq_nil {step : Link.CompileStep} {parts : Driver.UnitParts A64.macosToolchain}
    (_stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true) :
    Driver.ownInstances step.imports step.module = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun request _ => ?_
  split
  · rename_i defined
    simp only [Driver.instanceSig]
    obtain ⟨g, gMem, named⟩ := List.any_eq_true.mp defined
    cases found : step.module.fns.find? (·.name == request.generic) with
    | none =>
      simp at found
      exact absurd gMem (fun hg => by have := found g hg; simp_all)
    | some f =>
      have plain := concrete f (List.mem_of_find?_eq_some found)
      simp only [List.isEmpty_iff] at plain
      simp [plain]
  · rfl

private theorem step_recheckFn
    {step : Link.CompileStep} {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    {index : Nat} {coreFn : Core.Fn}
    (hcoreAt : parts.rewritten.fns[index]? = some coreFn) :
    Driver.checkFnCalls ⟨step.known, parts.rewritten, parts.rewritten.fns.take index, []⟩ coreFn = .ok () ∧
    ∀ sym ∈ coreFn.body.callees,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none := by
  have calls := stepFacts.facts.recheckedCalls step.instances stepFacts.instances
  rw [step_ownInstances_eq_nil stepFacts concrete] at calls
  have rwEq := step_rewritten_fns_eq stepFacts concrete
  have concreteRw : ∀ g ∈ parts.rewritten.fns, g.params.isEmpty = true := by
    intro g hg
    rw [rwEq] at hg
    obtain ⟨idx', found⟩ := List.getElem?_of_mem hg
    simp only [Link.inlined, List.getElem?_mapIdx] at found
    cases hSrc' : step.module.fns[idx']? with
    | none => simp [hSrc'] at found
    | some s =>
      simp only [hSrc', Option.map_some, Option.some.injEq] at found
      rw [← found]
      exact concrete s (List.mem_of_getElem? hSrc')
  have hchk := Driver.checkFnsCalls_at concreteRw calls index coreFn hcoreAt
  refine ⟨hchk, fun sym hsym => ?_⟩
  rcases Driver.checkFnCalls_callees hchk hsym with early | inScope | imported
  · left
    have hnames := Link.inlined_names step.imports step.module.fns
    have hnamesRw : (parts.rewritten.fns.map (·.name)) = step.module.fns.map (·.name) := by
      rw [rwEq]; exact hnames
    rwa [List.map_take, ← hnamesRw, ← List.map_take]
  · simp at inScope
  · exact Or.inr imported

private theorem macos_decl_in_exports {steps : List Link.CompileStep} {step : Link.CompileStep}
    (hstep : step ∈ steps) {decl : Decl} (hdecl : decl ∈ step.unit.interface.exports) :
    decl ∈ CompiledUnit.exports (steps.map (·.unit)) :=
  List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem hstep, hdecl⟩

private theorem macos_known_in_exports {steps : List Link.CompileStep}
    {stepIdx : Nat} {step : Link.CompileStep} (_ : steps[stepIdx]? = some step)
    (hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)))
    {decl : Decl} (hdecl : decl ∈ step.known) :
    decl ∈ CompiledUnit.exports (steps.map (·.unit)) := by
  have hmem := hafter.imports decl hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hmem ⊢
  obtain ⟨u, ⟨s, hsTake, rfl⟩, hdu⟩ := hmem
  exact ⟨s.unit, ⟨s, List.mem_of_mem_take hsTake, rfl⟩, hdu⟩

private theorem macos_sys_eq_linux {oracle : Oracle} {loaded : Loader.Loaded} {entries : List CEntry} :
    macosTarget.syscalls ((A64.machEnv oracle loaded).withC entries, loaded.imports) =
      SyscallSpec.linux := by
  have h1 : (A64.machEnv oracle loaded).syscalls = SyscallSpec.linux :=
    A64.link_facts.loadEnv_syscalls oracle loaded
  simpa [macosTarget, Backend.MachEnv.withC] using h1

private theorem macos_oracle_eq {oracle : Oracle} {loaded : Loader.Loaded} {entries : List CEntry} :
    macosTarget.oracle ((A64.machEnv oracle loaded).withC entries, loaded.imports) = oracle := by
  have h1 : (A64.machEnv oracle loaded).oracle = oracle :=
    A64.link_facts.loadEnv_oracle oracle loaded
  simpa [macosTarget, Backend.MachEnv.withC] using h1

private theorem macos_program_env_eq {run : Link.HeadlineRun} :
    run.env macosLink = ((A64.machEnv run.oracle run.loaded).withC run.entries, run.loaded.imports) :=
  rfl

private theorem declare_generic_none {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {decl : Core.Decl}
    (h : Driver.declare toolchain known fn = .ok decl) : decl.generic = none := by
  unfold Driver.declare at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    rw [← h]

private theorem declareGeneric_meta {toolchain : Toolchain} {known : List Core.Decl}
    {reqs : List Core.Instance} {fn : Core.Fn} {decl : Core.Decl}
    (h : Driver.declareGeneric toolchain known reqs fn = .ok decl) :
    decl.stack = 0 ∧ decl.sizeCost = none ∧ 1 ≤ decl.cost.const := by
  unfold Driver.declareGeneric at h
  simp only [pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · rw [Bytes.bind_eq_ok] at h
      obtain ⟨v, -, hv⟩ := h
      simp only [Except.ok.injEq] at hv
      rw [← hv]
      exact ⟨rfl, rfl, Nat.one_le_two_pow⟩
    · simp [Bind.bind, Except.bind] at h

private theorem compileInstance_exports_meta {toolchain : Toolchain} {known : List Core.Decl}
    {owner : CompiledUnit} {req : Core.Instance} {unit : CompiledUnit}
    (hinst : Driver.compileInstance toolchain known owner req = .ok unit) :
    ∀ decl ∈ unit.interface.exports, decl.generic = none := by
  unfold Driver.compileInstance at hinst
  dsimp only [bind, Except.bind, pure, Except.pure, Driver.stage] at hinst
  cases h1 : Core.Decl.find? owner.interface.exports req.generic with
  | none => simp [h1, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
  | some d =>
    simp only [h1] at hinst
    cases h2 : owner.generics.find? (·.name == req.generic) with
    | none => simp [h2, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
    | some g =>
      simp only [h2] at hinst
      by_cases hsig : d.sig = g.sig
      · simp only [hsig, ↓reduceIte] at hinst
        cases hpr : Core.Decl.instantiate toolchain.width d req.args with
        | error e => simp [hpr] at hinst
        | ok promised =>
          have hPromGen : promised.generic = none := by
            unfold Core.Decl.instantiate at hpr
            split at hpr
            · dsimp only at hpr
              split at hpr
              · simp only [pure, Except.pure, Except.ok.injEq] at hpr; rw [← hpr]
              · cases hpr
            · cases hpr
          simp only [hpr] at hinst
          cases hp : Driver.compileUnitParts toolchain known (Driver.instanceModule (Driver.instanceFn owner g promised.name req)) with
          | error e => simp [hp] at hinst
          | ok parts =>
            simp only [hp] at hinst
            cases hc : Driver.compiledFn toolchain parts (Driver.instanceFn owner g promised.name req) with
            | error e => simp [hc] at hinst
            | ok compiled =>
              simp only [hc] at hinst
              cases ho : Driver.declare toolchain known compiled with
              | error e => simp [ho] at hinst
              | ok own =>
                simp only [ho] at hinst
                by_cases hcost : own.cost.terms.isEmpty = true ∧ own.cost.const ≤ promised.cost.const
                · simp only [hcost.1, hcost.2, Bool.and_self, decide_true, ↓reduceIte] at hinst
                  by_cases hstk : own.stack ≤ promised.stack
                  · simp only [hstk, ↓reduceIte] at hinst
                    by_cases hbnd : (own.bounded || !promised.bounded) = true
                    · simp only [hbnd, ↓reduceIte] at hinst
                      cases hd : Driver.checkDefines parts.object [promised] with
                      | error e => simp [hd] at hinst
                      | ok _ =>
                        simp only [hd, Except.ok.injEq] at hinst
                        rw [← hinst]
                        intro decl hmem
                        simp only [List.mem_singleton] at hmem
                        rwa [hmem]
                    · simp [hbnd, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
                  · simp [hstk, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
                · have hcf : (own.cost.terms.isEmpty && decide (own.cost.const ≤ promised.cost.const)) = false := by
                    cases hte : own.cost.terms.isEmpty <;> simp_all
                  simp [hcf, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
      · simp [hsig, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst

private theorem declareFns_exports_meta (toolchain : Toolchain) (scope : Driver.DeclScope toolchain) :
    ∀ (known : Driver.KnownDecls) (fns : List Core.Fn) (exports : List Core.Decl),
      Driver.declareFns toolchain scope known fns = .ok exports →
      (∀ (i : Nat) (fn : Core.Fn) (decl : Core.Decl),
        fns[i]? = some fn → exports[i]? = some decl →
        fn.params.isEmpty = true → decl.generic = none) ∧
      (∀ decl ∈ exports, decl.generic ≠ none →
        decl.stack = 0 ∧ decl.sizeCost = none ∧ 1 ≤ decl.cost.const)
  | _, [], _, h => by
    simp only [Driver.declareFns, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ _ _ h1 _ _ => (by cases h1), fun _ h1 _ => (by cases h1)⟩
  | known, published :: rest, exports, h => by
    by_cases hplain : published.params.isEmpty = true
    · simp only [Driver.declareFns, hplain, ↓reduceIte, Driver.stage, bind, Except.bind,
        pure, Except.pure] at h
      split at h
      · cases h
      · rename_i fn hcomp
        split at h
        · cases h
        · rename_i decl hdecl
          have hdecl' : Driver.declare toolchain (known.exports ++ (scope.imports ++ known.instances)) fn = .ok decl := by
            simp only [List.append_assoc] at hdecl
            cases hd : Driver.declare toolchain (known.exports ++ (scope.imports ++ known.instances)) fn with
            | error e => simp [hd] at hdecl
            | ok d =>
              simp only [hd, Except.ok.injEq] at hdecl
              rw [hdecl]
          split at h
          · cases h
          · rename_i later hrest
            simp only [Except.ok.injEq] at h
            subst h
            have hDeclGen := declare_generic_none hdecl'
            have ih := declareFns_exports_meta toolchain scope
              { known with exports := known.exports ++ [decl] } rest later hrest
            refine ⟨fun i fn' decl' hfi hdi hp => ?_, fun d hd hgen => ?_⟩
            · cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hdi
                subst hdi
                exact hDeclGen
              | succ j =>
                simp only [List.getElem?_cons_succ] at hfi hdi
                exact ih.1 j fn' decl' hfi hdi hp
            · simp only [List.mem_cons] at hd
              rcases hd with rfl | hd'
              · exact absurd hDeclGen hgen
              · exact ih.2 d hd' hgen
    · simp only [Driver.declareFns, hplain, Bool.false_eq_true, ↓reduceIte, Driver.stage, bind,
        Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · rename_i decl hdecl
        have hdecl' : Driver.declareGeneric toolchain (known.exports ++ (scope.imports ++ known.instances))
            scope.module.instances published = .ok decl := by
          simp only [List.append_assoc] at hdecl
          cases hd : Driver.declareGeneric toolchain (known.exports ++ (scope.imports ++ known.instances))
              scope.module.instances published with
          | error e => simp [hd] at hdecl
          | ok d =>
            simp only [hd, Except.ok.injEq] at hdecl
            rw [hdecl]
        split at h
        · cases h
        · rename_i more hmore
          split at h
          · cases h
          · rename_i later hrest
            simp only [Except.ok.injEq] at h
            subst h
            have hDeclMeta := declareGeneric_meta hdecl'
            have ih := declareFns_exports_meta toolchain scope
              { exports := known.exports ++ [decl], instances := known.instances ++ more } rest later hrest
            refine ⟨fun i fn' decl' hfi hdi hp => ?_, fun d hd hgen => ?_⟩
            · cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi
                subst hfi
                exact absurd hp hplain
              | succ j =>
                simp only [List.getElem?_cons_succ] at hfi hdi
                exact ih.1 j fn' decl' hfi hdi hp
            · simp only [List.mem_cons] at hd
              rcases hd with rfl | hd'
              · exact hDeclMeta
              · exact ih.2 d hd' hgen

private theorem compileStep_exports_meta {toolchain : Toolchain} {units : List CompiledUnit}
    {step : Link.CompileStep} (hcomp : step.Compiles toolchain units) :
    (∀ (i : Nat) (fn : Core.Fn) (decl : Core.Decl),
      step.module.fns[i]? = some fn → step.unit.interface.exports[i]? = some decl →
      fn.params.isEmpty = true → decl.generic = none) ∧
    (∀ decl ∈ step.unit.interface.exports, decl.generic ≠ none →
      decl.stack = 0 ∧ decl.sizeCost = none ∧ 1 ≤ decl.cost.const) := by
  cases hcomp with
  | module _ _ hunit =>
    unfold Driver.compileUnit at hunit
    simp only [bind, Except.bind, pure, Except.pure] at hunit
    split at hunit
    · cases hunit
    · split at hunit
      · cases hunit
      · split at hunit
        · cases hunit
        · rename_i exps he
          split at hunit
          · cases hunit
          · simp only [Except.ok.injEq] at hunit
            have hExpEq : step.unit.interface.exports = exps := by rw [← hunit]
            rw [hExpEq]
            exact declareFns_exports_meta toolchain _ _ _ _ he
  | inst owner req gen _ _ _ _ _ hinst =>
    have hMeta := compileInstance_exports_meta hinst
    exact ⟨fun _ _ decl _ hdi _ => hMeta decl (List.mem_of_getElem? hdi),
      fun d hd hgen => absurd (hMeta d hd) hgen⟩

private theorem macos_program_calleesWithin {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    {program : Link.ProgramCode macosLink}
    (henv : program.env = run.env macosLink)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (himpNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none)
    (hsymAddrEq : program.symbolAddr = m.link.symbolAddr)
    {placement : Placement} (hplaceCode : placement.code = program.code)
    (hplaceAddr : placement.symbolAddr = program.symbolAddr)
    (hplaceStack : placement.symbolStack = program.symbolStack)
    {allocated : Lin.Fn (Lin.Loc Reg)}
    (core' : Core.Env) (cost' : String → Option Nat)
    (hCodeSyms : ∀ sym ∈ Backend.callSyms allocated.code,
      ((∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none) ∧
        (program.narrow core' cost').Realises sym ∧
        allocated.hiddenCalls.contains sym = program.hiddenResult sym) ∨
      (∃ sig, program.CFn sym sig ∧ allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig ∧
        cost' sym = none) ∨
      (sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd ∧ ∀ c, cost' sym = some c → 1 ≤ c))
    (hImpAllowed : ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∉ allocated.hiddenCalls ∧ macosTarget.retBytes ≤ program.symbolStack sym) :
    macosTarget.CalleesWithin program.env placement
      (macosServiceCalls (macosTarget.oracle program.env) (program.narrow core' cost').calls)
      cost' (Backend.callSyms allocated.code) allocated.hiddenCalls := by
  have himpEx : ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      ∃ imp ∈ run.loaded.imports, imp.symbol = sym ∧ ∃ num, macosService imp.symbol = some num := by
    intro sym hsym
    simp only [Os.macos, Option.getD_some, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hsym
    obtain ⟨p, hp, rfl⟩ := hsym
    obtain ⟨hLen, hEach, -⟩ := m.imports_bounds
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨run.loaded.imports[0]'(by omega), List.getElem_mem _,
        (hEach 0 (by omega) (by omega)).1, 0, ?_⟩
      rw [(hEach 0 (by omega) (by omega)).1]; rfl
    · refine ⟨run.loaded.imports[1]'(by omega), List.getElem_mem _,
        (hEach 1 (by omega) (by omega)).1, 1, ?_⟩
      rw [(hEach 1 (by omega) (by omega)).1]; rfl
    · refine ⟨run.loaded.imports[2]'(by omega), List.getElem_mem _,
        (hEach 2 (by omega) (by omega)).1, 60, ?_⟩
      rw [(hEach 2 (by omega) (by omega)).1]; rfl
    · refine ⟨run.loaded.imports[3]'(by omega), List.getElem_mem _,
        (hEach 3 (by omega) (by omega)).1, 231, ?_⟩
      rw [(hEach 3 (by omega) (by omega)).1]; rfl
  have hsysEnv : macosTarget.syscalls program.env = SyscallSpec.linux := by
    rw [henv]; exact macos_sys_eq_linux
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- realise
    intro sym hsym addr haddr hnoCEntry
    rcases hCodeSyms sym hsym with ⟨hdecl, hreal, hhid⟩ | ⟨sig, hcfn, -, -⟩ | ⟨hsvc, hcostPos⟩
    · obtain ⟨decl, hdeclMem, rfl, hgen⟩ := hdecl
      obtain ⟨addr', haddr', habove⟩ := huserSym decl hdeclMem hgen
      have hnotSvc : macosService decl.name = none := not_macosService_of_above96 m haddr' habove
      rw [macosServiceCalls_eq_self hnotSvc]
      have haddrProg : (program.narrow core' cost').symbolAddr decl.name = some addr := by
        simpa [Link.ProgramCode.narrow, hplaceAddr] using haddr
      have hrw := hreal.code addr haddrProg
      intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
      have hcodeIn' : macosLink.CodeIn (program.narrow core' cost').env (macosLink.mem entry)
          ((program.narrow core' cost').site addr decl.name).code := by
        simpa [hplaceCode] using hcodeIn
      have hh1 : ((program.narrow core' cost').site addr decl.name).hiddenResult =
          allocated.hiddenCalls.contains decl.name := by
        change (program.narrow core' cost').hiddenResult decl.name = allocated.hiddenCalls.contains decl.name
        rw [show (program.narrow core' cost').hiddenResult decl.name = program.hiddenResult decl.name from rfl, ← hhid]
      have hn1 : ((program.narrow core' cost').site addr decl.name).need = placement.symbolStack decl.name :=
        congrFun hplaceStack.symm decl.name
      have hentryOk' : macosLink.EntryOk addr ((program.narrow core' cost').site addr decl.name).hiddenResult
          args retAddr ((program.narrow core' cost').site addr decl.name).need entry sp := by
        rwa [hh1, hn1]
      have hview' : MemView linMem (macosLink.mem entry) (fun a => hidden a ||
          Backend.inRange (sp.toNat + macosLink.retBytes - ((program.narrow core' cost').site addr decl.name).need)
            ((program.narrow core' cost').site addr decl.name).need a) := by
        rwa [hn1]
      obtain ⟨steps, final, hstepN, hexit, hsp, hcost⟩ :=
        hrw entry sp retAddr args linMem hidden outcome hcodeIn' hentryOk' hview' hundef hmean
      refine ⟨steps, final, hstepN, hn1 ▸ hexit, hn1 ▸ hsp, fun b hb => hcost b hb⟩
    · obtain ⟨entry, hcAt, -⟩ := hcfn.made addr (by simpa [hplaceAddr] using haddr)
      have hSome : (macosTarget.cCall program.env addr).isSome = true := by
        simp [macosTarget, A64.target, hcAt]
      rw [hnoCEntry] at hSome
      cases hSome
    · obtain ⟨imp, himp, rfl, num, hsvcNum⟩ := himpEx sym hsvc
      have himpAddr : program.symbolAddr imp.symbol = some imp.entry := by
        rw [hsymAddrEq]; exact m.import_symbolAddr himp
      have hImpEq : addr = imp.entry := by
        rw [hplaceAddr, himpAddr, Option.some.injEq] at haddr
        exact haddr.symm
      subst hImpEq
      have hnotHid : allocated.hiddenCalls.contains imp.symbol = false := by
        simp [(hImpAllowed imp.symbol hsvc).1]
      rw [hnotHid]
      rcases heqEnv : program.env with ⟨env1, env2⟩
      have hsys1 : env1.syscalls = SyscallSpec.linux := by
        simpa [macosTarget, A64.target, heqEnv] using hsysEnv
      have himp2 : env2 = run.loaded.imports := by
        have h : program.env.2 = run.loaded.imports := by rw [henv]
        simpa [heqEnv] using h
      have hstub := callServiceStub_realises
        (env := env1) (imports := env2)
        hsys1 (imp := imp) (by rw [himp2]; exact m.find_import himp)
        hsvcNum (code := placement.code) (calls := (program.narrow core' cost').calls)
        (need := placement.symbolStack imp.symbol)
      have horac : env1.oracle = macosTarget.oracle (env1, env2) := rfl
      intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
      obtain ⟨steps, final, hstepN, hexit, hsp, hcost1⟩ :=
        hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef (by simpa [horac] using hmean)
      exact ⟨steps, final, hstepN, hexit, hsp, fun b hb => Nat.le_trans (hcost1 1 rfl) (hcostPos b hb)⟩
  · -- realiseC
    intro sym hsym addr meaning haddr hcCall world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨hdecl, hreal, -⟩ | ⟨sig, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · have hcNone : macosTarget.cCall program.env addr = none :=
        hreal.noC addr (by simpa [Link.ProgramCode.narrow, hplaceAddr] using haddr)
      rw [hcNone] at hcCall
      cases hcCall
    · have hnotSvc : macosService sym = none := by
        by_cases hs : macosService sym = none
        · exact hs
        · obtain ⟨num, hsvc⟩ := Option.ne_none_iff_exists'.mp hs
          have hmemSvc := macosService_some_mem hsvc
          have himpMem : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd :=
            List.mem_map.mpr ⟨(num, sym), hmemSvc, rfl⟩
          obtain ⟨imp, himp, himpSym, _⟩ := himpEx sym himpMem
          have himpAddr : placement.symbolAddr sym = some imp.entry := by
            rw [hplaceAddr, hsymAddrEq, ← himpSym]; exact m.import_symbolAddr himp
          rw [himpAddr, Option.some.injEq] at haddr
          subst haddr
          have himpNc := himpNoC imp himp
          rw [← henv] at himpNc
          rw [himpNc] at hcCall
          cases hcCall
      rw [macosServiceCalls_eq_self hnotSvc] at hcall
      have hcMean : (program.narrow core' cost').cMeaning sym = some meaning := by
        simp only [Link.ProgramCode.cMeaning, ← hplaceAddr, haddr, Option.bind_some]
        exact hcCall
      simp only [Link.ProgramCode.calls, hcMean] at hcall
      exact hcall
    · obtain ⟨imp, himp, rfl, num, _⟩ := himpEx sym hsvc
      have himpAddr : placement.symbolAddr imp.symbol = some imp.entry := by
        rw [hplaceAddr, hsymAddrEq]; exact m.import_symbolAddr himp
      rw [himpAddr, Option.some.injEq] at haddr
      subst haddr
      have himpNc := himpNoC imp himp
      rw [← henv] at himpNc
      rw [himpNc] at hcCall
      cases hcCall
  · -- appends
    intro sym hsym world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨hdecl, hreal, -⟩ | ⟨sig, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · obtain ⟨decl, hdeclMem, rfl, hgen⟩ := hdecl
      obtain ⟨addr', haddr', habove⟩ := huserSym decl hdeclMem hgen
      rw [macosServiceCalls_eq_self (not_macosService_of_above96 m haddr' habove)] at hcall
      have hcNone := hreal.noC
      rw [(program.narrow core' cost').calls_of_noC hcNone] at hcall
      exact Link.canonicalCalls_appends hcall
    · by_cases hs : macosService sym = none
      · rw [macosServiceCalls_eq_self hs] at hcall
        cases hcm : (program.narrow core' cost').cMeaning sym with
        | none =>
          simp only [Link.ProgramCode.calls, hcm] at hcall
          exact Link.canonicalCalls_appends hcall
        | some meaning =>
          simp only [Link.ProgramCode.calls, hcm] at hcall
          obtain ⟨addr, -, hcCall⟩ := (program.narrow core' cost').cMeaning_some hcm
          exact A64.link_facts.cCall_appends program.env.1 addr meaning hcCall world args mem outcome hcall
      · obtain ⟨num, hsvcNum⟩ := Option.ne_none_iff_exists'.mp hs
        simp only [macosServiceCalls, hsvcNum] at hcall
        split at hcall
        · exact (perform_appends_regions hcall).1
        · cases hcall
    · obtain ⟨imp, -, rfl, num, hsvcNum⟩ := himpEx sym hsvc
      simp only [macosServiceCalls, hsvcNum] at hcall
      split at hcall
      · exact (perform_appends_regions hcall).1
      · cases hcall
  · -- keepsRegions
    intro sym hsym world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨hdecl, hreal, -⟩ | ⟨sig, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · obtain ⟨decl, hdeclMem, rfl, hgen⟩ := hdecl
      obtain ⟨addr', haddr', habove⟩ := huserSym decl hdeclMem hgen
      rw [macosServiceCalls_eq_self (not_macosService_of_above96 m haddr' habove)] at hcall
      rw [(program.narrow core' cost').calls_of_noC hreal.noC] at hcall
      exact canonicalCalls_keepsRegions hcall
    · by_cases hs : macosService sym = none
      · rw [macosServiceCalls_eq_self hs] at hcall
        cases hcm : (program.narrow core' cost').cMeaning sym with
        | none =>
          simp only [Link.ProgramCode.calls, hcm] at hcall
          exact canonicalCalls_keepsRegions hcall
        | some meaning =>
          simp only [Link.ProgramCode.calls, hcm] at hcall
          obtain ⟨addr, -, hcCall⟩ := (program.narrow core' cost').cMeaning_some hcm
          exact A64.link_facts.cCall_keepsRegions program.env.1 addr meaning hcCall world args mem outcome hcall
      · obtain ⟨num, hsvcNum⟩ := Option.ne_none_iff_exists'.mp hs
        simp only [macosServiceCalls, hsvcNum] at hcall
        split at hcall
        · exact (perform_appends_regions hcall).2
        · cases hcall
    · obtain ⟨imp, -, rfl, num, hsvcNum⟩ := himpEx sym hsvc
      simp only [macosServiceCalls, hsvcNum] at hcall
      split at hcall
      · exact (perform_appends_regions hcall).2
      · cases hcall
  · -- stackRoom
    intro sym hsym addr world args mem outcome haddr _
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn, -, -⟩ | ⟨hsvc, -⟩
    · rw [hplaceStack]
      exact hreal.stackRoom addr (by simpa [Link.ProgramCode.narrow, hplaceAddr] using haddr)
    · rw [hplaceStack]
      exact hcfn.stackRoom
    · rw [hplaceStack]
      exact (hImpAllowed sym hsvc).2
  · -- hiddenAt
    intro _ sym hsym addr haddr hsome
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨sig, hcfn, hhid, -⟩ | ⟨hsvc, -⟩
    · have hno : macosTarget.cCall program.env addr = none :=
        hreal.noC addr (by simpa [Link.ProgramCode.narrow, hplaceAddr] using haddr)
      rw [hno] at hsome
      cases hsome
    · rw [hhid]
      obtain ⟨entry, hcAt, hsig⟩ := hcfn.made addr (by simpa [hplaceAddr] using haddr)
      have hc := A64.link_facts.cHidden_made program.env.1 addr sym sig ⟨entry, hcAt, hsig⟩
      simpa [macosTarget, A64.target] using hc.symm
    · obtain ⟨imp, himp, rfl, num, _⟩ := himpEx sym hsvc
      have himpAddr : placement.symbolAddr imp.symbol = some imp.entry := by
        rw [hplaceAddr, hsymAddrEq]; exact m.import_symbolAddr himp
      rw [himpAddr, Option.some.injEq] at haddr
      subst haddr
      have himpNc := himpNoC imp himp
      rw [← henv] at himpNc
      simp [himpNc] at hsome

private theorem each_passedFits_refFree :
    ∀ {tys : List Core.Ty} {vs : List Core.Val},
      TypeSound.Each TypeSound.PassedFits tys vs →
      ∀ v ∈ vs, Borrow.NoAlias.refFree v = true
  | [], [], _, _, hv => by cases hv
  | _ :: _, _ :: _, ⟨h, hs⟩, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact TypeSound.PassedFits.refFree h
    · exact each_passedFits_refFree hs v hv'

private abbrev stepInlinedFn (step : Link.CompileStep) (index : Nat) (srcFn : Core.Fn) : Core.Fn :=
  { srcFn with
    body := Inline.inlineExp (Inline.visible step.imports (step.module.fns.take index)) srcFn.body }

private theorem step_inlined_at {step : Link.CompileStep}
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    {index : Nat} {srcFn : Core.Fn} (hsrcAt : step.module.fns[index]? = some srcFn) :
    parts.rewritten.fns[index]? = some (stepInlinedFn step index srcFn) := by
  rw [step_rewritten_fns_eq stepFacts concrete]
  simp only [Link.inlined, List.getElem?_mapIdx, hsrcAt, Option.map_some, Option.some.injEq]
  rfl

private theorem step_decl_of_index {steps : List Link.CompileStep}
    {step : Link.CompileStep} {parts : Driver.UnitParts A64.macosToolchain}
    (hstep : step ∈ steps) (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    (nodup : (Link.declaredSymbols (steps.map (·.unit))).Nodup)
    {index : Nat} {srcFn : Core.Fn} (hsrcAt : step.module.fns[index]? = some srcFn) :
    ∃ fn own decl,
      Driver.compiledFn A64.macosToolchain parts srcFn = .ok fn ∧
      fn.core = stepInlinedFn step index srcFn ∧
      step.unit.interface.exports[index]? = some decl ∧
      decl ∈ CompiledUnit.exports (steps.map (·.unit)) ∧
      decl.name = srcFn.name ∧
      Driver.declare A64.macosToolchain (step.unit.interface.exports.take index ++ step.known) fn = .ok own ∧
      Driver.DeclCovers own decl := by
  obtain ⟨fn, own, decl, hcomp, hdeclAt, hdeclOk, hcov⟩ :=
    stepFacts.declared index srcFn hsrcAt (concrete srcFn (List.mem_of_getElem? hsrcAt))
  have hdeclMem : decl ∈ CompiledUnit.exports (steps.map (·.unit)) :=
    macos_decl_in_exports hstep (List.mem_of_getElem? hdeclAt)
  have hnameEq : decl.name = srcFn.name := by
    have h := congrArg (·[index]?) stepFacts.names
    simpa [hdeclAt, hsrcAt] using h
  have hcoreFacts := Driver.compiledFn_facts hcomp
  have hUnitNodup : (step.unit.interface.exports.map (·.name)).Nodup := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hstep
    have hnd : (Link.declaredSymbols ((pre ++ step :: post).map (·.unit))).Nodup := hsplit ▸ nodup
    simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.1.1
  have hSrcNodup : (step.module.fns.map (·.name)).Nodup := by
    rwa [← stepFacts.names]
  have hRwNodup : (parts.rewritten.fns.map (·.name)).Nodup := by
    rw [step_rewritten_fns_eq stepFacts concrete, Link.inlined_names]
    exact hSrcNodup
  have hAt := step_inlined_at stepFacts concrete hsrcAt
  have hcoreMemAt := List.mem_of_getElem? hAt
  have hfindKey : parts.rewritten.fns.find? (·.name == srcFn.name) =
      some (stepInlinedFn step index srcFn) :=
    Link.find?_key hRwNodup hcoreMemAt (fun other => decide_eq_true_iff)
  have hcf := hcoreFacts.core
  rw [hfindKey, Option.some.injEq] at hcf
  exact ⟨fn, own, decl, hcomp, hcf.symm, hdeclAt, hdeclMem, hnameEq, hdeclOk, hcov⟩

private theorem step_inline_premises {steps : List Link.CompileStep} {stepIdx : Nat}
    {step : Link.CompileStep} {parts : Driver.UnitParts A64.macosToolchain}
    (hcompiles : Link.Steps A64.macosToolchain (steps.map (·.unit)) steps)
    (hstepAt : steps[stepIdx]? = some step)
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    (_nodup : (Link.declaredSymbols (steps.map (·.unit))).Nodup)
    (oracle : Oracle) (meaning : Oracle → Core.Env)
    (hstepsMean : Link.StepsMean .w64 meaning steps)
    {index : Nat} {srcFn : Core.Fn} (hsrcAt : step.module.fns[index]? = some srcFn)
    (programCore : Core.Env) (hcoreEq : programCore = meaning oracle)
    (calleesRefFree : ∀ sym, sym ∈ srcFn.body.callees ++
      (Inline.callees (Inline.visible step.imports (step.module.fns.take index)) srcFn).flatMap (·.body.callees) →
      Inline.RefFree (programCore sym)) :
    Inline.Premises { width := .w64, env := programCore, oracle }
      (Link.callableAt step index) (Inline.visible step.imports (step.module.fns.take index)) srcFn := by
  have hafter := hcompiles.compile stepIdx step hstepAt
  have hfilt : (Driver.concreteModule step.imports step.module).fns = step.module.fns :=
    List.filter_eq_self.mpr concrete
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have hgInVis : g ∈ Inline.visible step.imports (step.module.fns.take index) :=
      (List.mem_filter.mp hg).1
    simp only [Inline.visible, List.mem_append, List.mem_filterMap, List.mem_filter] at hgInVis
    rcases hgInVis with ⟨decl, hdeclImp, hinline⟩ | ⟨hgTake, -⟩
    · have hexp : decl ∈ CompiledUnit.exports ((steps.take stepIdx).map (·.unit)) :=
        hafter.imports decl (List.mem_append_left _ hdeclImp)
      simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hexp
      obtain ⟨u, ⟨s, hsTake, rfl⟩, hdu⟩ := hexp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsTake
      have hjlt : j < steps.length := by
        simp only [List.length_take] at hj
        omega
      have hsAt : steps[j]? = some ((steps.take stepIdx)[j]) := by
        rw [List.getElem_take]
        exact List.getElem?_eq_getElem hjlt
      obtain ⟨_, sFacts⟩ := (hcompiles.compile j _ hsAt).compiles.facts
      obtain ⟨hgMem, hgPlain⟩ := sFacts.published decl hdu g hinline
      rw [hcoreEq]
      exact hstepsMean.self oracle _ (List.mem_of_getElem? hsAt) g hgMem hgPlain
    · have hgMem : g ∈ step.module.fns := List.mem_of_mem_take hgTake
      rw [hcoreEq]
      exact hstepsMean.self oracle step (List.mem_of_getElem? hstepAt) g hgMem (concrete g hgMem)
  · intro g hg
    have hgInVis : g ∈ Inline.visible step.imports (step.module.fns.take index) :=
      (List.mem_filter.mp hg).1
    simp only [Inline.visible, List.mem_append, List.mem_filterMap, List.mem_filter] at hgInVis
    rcases hgInVis with ⟨decl, hdeclImp, hinline⟩ | ⟨hgTake, -⟩
    · have hrec := Driver.recheckFns_mem stepFacts.facts.published g
        (List.mem_filterMap.mpr ⟨decl, hdeclImp, hinline⟩)
      exact ⟨Lower.callSites g.body, (Driver.recheckFn_ok hrec).1⟩
    · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
      have hkLt : k < step.module.fns.length := by
        simp only [List.length_take] at hk
        omega
      have hkAt : (Driver.concreteModule step.imports step.module).fns[k]? = some g := by
        rw [hfilt, List.getElem?_eq_getElem hkLt]
        congr 1
        simpa [List.getElem_take] using hgk
      refine ⟨_, Link.check_module_at stepFacts.facts.checked.1 k g hkAt,
        Link.borrow_module_fn stepFacts.facts.checked.2 g (List.mem_of_getElem? hkAt)⟩
  · have hfnAt : (Driver.concreteModule step.imports step.module).fns[index]? = some srcFn := by
      rw [hfilt]; exact hsrcAt
    have hchk := Link.check_module_at stepFacts.facts.checked.1 index srcFn hfnAt
    have hw : A64.macosToolchain.width = .w64 := rfl
    rw [hw] at hchk
    change Inline.checked .w64 (Link.callableAt step index) srcFn
    rw [Link.callableAt]
    rw [hfilt] at hchk
    exact ⟨hchk, Link.borrow_module_fn stepFacts.facts.checked.2 srcFn (List.mem_of_getElem? hfnAt)⟩
  · exact calleesRefFree

private theorem macos_callSites_sig {steps : List Link.CompileStep} {stepIdx : Nat}
    {step : Link.CompileStep} (hstepAt : steps[stepIdx]? = some step)
    (hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)))
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    (nodup : (Link.declaredSymbols (steps.map (·.unit))).Nodup)
    {index : Nat} {coreFn : Core.Fn} (hcoreAt : parts.rewritten.fns[index]? = some coreFn)
    {sym : String} {sig : Core.Sig} (hsite : (sym, sig) ∈ Lower.callSites coreFn.body) :
    ∃ decl ∈ CompiledUnit.exports (steps.map (·.unit)),
      decl.name = sym ∧ decl.sig = sig ∧ decl.generic = none := by
  have hstep : step ∈ steps := List.mem_of_getElem? hstepAt
  have hchk := (step_recheckFn stepFacts concrete hcoreAt).1
  have hsigs := Driver.checkFnCalls_sigs hchk
  rcases Driver.checkCallSigs_mem hsigs sym sig hsite with hEarly | ⟨callee, hfind, hsig, hgen⟩
  · simp only [List.append_nil] at hEarly
    have hmem : (sym, sig) ∈ (parts.rewritten.fns.take index).map (fun f => (f.name, f.sig)) :=
      mem_of_lookup_eq_some hEarly
    obtain ⟨g, hgTake, hgp⟩ := List.mem_map.mp hmem
    have hgName : g.name = sym := congrArg Prod.fst hgp
    have hgSig : g.sig = sig := congrArg Prod.snd hgp
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
    have hkLt : k < parts.rewritten.fns.length := by
      simp only [List.length_take] at hk
      omega
    have hkRwAt : parts.rewritten.fns[k]? = some g := by
      rw [List.getElem?_eq_getElem hkLt]
      congr 1
      simpa [List.getElem_take] using hgk
    rw [step_rewritten_fns_eq stepFacts concrete, Link.inlined, List.getElem?_mapIdx] at hkRwAt
    cases hsrcK : step.module.fns[k]? with
    | none => simp [hsrcK] at hkRwAt
    | some sg =>
      simp only [hsrcK, Option.map_some, Option.some.injEq] at hkRwAt
      obtain ⟨fnk, own, decl, -, hfnkEq, hdeclAt, hdeclMem, hnameEq, hdeclOk, hcov⟩ :=
        step_decl_of_index hstep stepFacts concrete nodup hsrcK
      have hsgName : sg.name = sym := by
        simpa [Link.inlinedAt] using (congrArg Core.Fn.name hkRwAt).trans hgName
      have hsgSig : sg.sig = sig := by
        simpa [Link.inlinedAt] using (congrArg Core.Fn.sig hkRwAt).trans hgSig
      have hownSig := (Driver.declare_name hdeclOk).2.1
      have hgenNone : decl.generic = none :=
        (compileStep_exports_meta hafter.compiles).1 k sg decl hsrcK hdeclAt
          (concrete sg (List.mem_of_getElem? hsrcK))
      refine ⟨decl, hdeclMem, hnameEq.trans hsgName, ?_, hgenNone⟩
      rw [hcov.sig, hownSig, hfnkEq]
      exact hsgSig
  · have hmemKnown := List.mem_of_find?_eq_some hfind
    have hname : callee.name = sym := by
      simpa [beq_iff_eq] using List.find?_some hfind
    exact ⟨callee, macos_known_in_exports hstepAt hafter hmemKnown, hname, hsig, hgen⟩

private theorem macos_dataAddr_placed {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement} {sp : BitVec 64}
    (hAlign : 16 % flatFn.dataAlign = 0) (hBytes : flatFn.dataBytes = allocated.dataBytes)
    (hSpAlign : (sp.toNat + macosLink.retBytes) % 16 = 0)
    (hRoom : macosLink.stackNeed placement allocated ≤ sp.toNat)
    (_hNoWrap : sp.toNat + macosLink.retBytes < 2 ^ 64) :
    let frame := macosLink.frameOf allocated
    let dataAddr := macosLink.dataAddrAt frame sp
    let free := Link.callStack macosLink sp (macosLink.stackNeed placement allocated)
    dataAddr % flatFn.dataAlign = 0 ∧
    (∀ a, dataAddr ≤ a → a < dataAddr + flatFn.dataBytes → free a = true) ∧
    dataAddr + flatFn.dataBytes ≤ 2 ^ 64 := by
  intro frame dataAddr free
  have hRetZero : macosLink.retBytes = 0 := rfl
  rw [hRetZero, Nat.add_zero] at hSpAlign
  have hStackNeed : frame.stackBytes ≤ macosLink.stackNeed placement allocated :=
    Link.stackBytes_le_stackNeed macosLink placement allocated
  have hStackAlign : frame.stackBytes % 16 = 0 := Backend.Frame.stackBytes_aligned frame
  have hOffAlign : frame.dataOffset % 16 = 0 := by
    rw [Backend.Frame.dataOffset.eq_1, Backend.roundUp16.eq_1]
    exact Nat.mul_mod_left _ 16
  have hDataLe : frame.dataOffset + frame.dataBytes ≤ frame.stackBytes := by
    have h1 := Backend.Frame.data_below_saved frame
    have h2 : frame.bodyBytes ≤ frame.rbpOffset := by
      rw [Backend.Frame.rbpOffset.eq_1]
      omega
    have h3 : frame.rbpOffset ≤ frame.stackBytes := by
      rw [Backend.Frame.stackBytes.eq_1]
      omega
    omega
  have hDvdData : 16 ∣ dataAddr := by
    change 16 ∣ (sp.toNat + macosLink.retBytes - frame.stackBytes + frame.dataOffset)
    rw [hRetZero, Nat.add_zero]
    exact Nat.dvd_add (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hSpAlign)
      (Nat.dvd_of_mod_eq_zero hStackAlign)) (Nat.dvd_of_mod_eq_zero hOffAlign)
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hAlign) hDvdData), ?_, ?_⟩
  · intro a hlo hhi
    have hframeBytes : frame.dataBytes = allocated.dataBytes := rfl
    have hhi' : a < dataAddr + frame.dataBytes := by
      rw [hframeBytes, ← hBytes]
      exact hhi
    exact Link.dataBlock_in_callStack hStackNeed hRoom hlo hhi'
  · have hframeBytes : frame.dataBytes = allocated.dataBytes := rfl
    change sp.toNat + macosLink.retBytes - frame.stackBytes + frame.dataOffset + flatFn.dataBytes ≤ 2 ^ 64
    rw [hRetZero, Nat.add_zero, hBytes, ← hframeBytes]
    omega

private theorem macosService_import_exists {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : MacosLoadedLink objects opts image config loaded)
    {sym : String} (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) :
    ∃ imp ∈ loaded.imports, imp.symbol = sym ∧ ∃ num, macosService sym = some num := by
  simp only [Os.macos, Option.getD_some, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hsvc
  obtain ⟨hLen, hEach, -⟩ := m.imports_bounds
  rcases hsvc with ⟨p, rfl | rfl | rfl | rfl, rfl⟩
  · exact ⟨loaded.imports[0]'(by omega), List.getElem_mem _, (hEach 0 (by omega) (by omega)).1, 0, rfl⟩
  · exact ⟨loaded.imports[1]'(by omega), List.getElem_mem _, (hEach 1 (by omega) (by omega)).1, 1, rfl⟩
  · exact ⟨loaded.imports[2]'(by omega), List.getElem_mem _, (hEach 2 (by omega) (by omega)).1, 60, rfl⟩
  · exact ⟨loaded.imports[3]'(by omega), List.getElem_mem _, (hEach 3 (by omega) (by omega)).1, 231, rfl⟩

private theorem macos_fn_coreCompiled {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (himpNoC : ∀ imp ∈ run.loaded.imports,
      macosTarget.cCall (run.env macosLink) imp.entry = none)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    {steps : List Link.CompileStep} (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    {stepIdx : Nat} {step : Link.CompileStep} (hstepAt : steps[stepIdx]? = some step)
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    {index : Nat} {srcFn : Core.Fn} (_hsrcAt : step.module.fns[index]? = some srcFn)
    {fn : Driver.CompiledFn A64.macosToolchain}
    (hcomp : Driver.compiledFn A64.macosToolchain parts srcFn = .ok fn)
    (hcoreAt : parts.rewritten.fns[index]? = some fn.core)
    {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    (hLower : Lower.lowerFn .w64 fn.core = .ok flatFn)
    (hServ : Backend.callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn)
    (hRunFn : Backend.runFn A64.regConv 64 servicedFn = .ok fn.allocated)
    (hAlign : 16 % flatFn.dataAlign = 0)
    (hBytes : flatFn.dataBytes = fn.allocated.dataBytes)
    {addr : Nat} {bytes : List UInt8} {instrs : List Instr} {asm : AsmOut}
    (hSel : macosTarget.kit.select fn.allocated = .ok instrs)
    (hAsm : macosTarget.assemble instrs = .ok asm)
    (hAligned : addr % macosTarget.codeAlign = 0)
    (hPatched : macosTarget.patch ((macosProgram run m).placementAt addr) asm = some bytes)
    (hPiece : ⟨addr, bytes⟩ ∈ (macosProgram run m).code)
    (core' : Core.Env) (cost' : String → Option Nat)
    (hCallees : ∀ sym,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        (∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none) →
      ((macosProgram run m).narrow core' cost').Realises sym)
    (hCostSvc : ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∈ Backend.callSyms fn.allocated.code → ∀ c, cost' sym = some c → 1 ≤ c)
    (hCostCFn : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body →
      sym ∈ Backend.callSyms fn.allocated.code → cost' sym = none)
    (hExtCFn : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body →
      (macosProgram run m).CFn sym sig) :
    MacosCoreCompiled ((macosProgram run m).narrow core' cost').coreCtx fn.core flatFn servicedFn
        fn.allocated (macosProgram run m).env ((macosProgram run m).placementAt addr)
        ((macosProgram run m).narrow core' cost').calls ∧
      macosTarget.CalleesWithin (macosProgram run m).env ((macosProgram run m).placementAt addr)
        (macosServiceCalls (macosTarget.oracle (macosProgram run m).env)
          ((macosProgram run m).narrow core' cost').calls)
        cost' (Backend.callSyms fn.allocated.code) fn.allocated.hiddenCalls := by
  let program := macosProgram run m
  let progN := program.narrow core' cost'
  have hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
    have hcompStep := hcompiles.compile stepIdx step hstepAt
    simpa only [← hunitsEq] using hcompStep
  have nodupSteps : (Link.declaredSymbols (steps.map (·.unit))).Nodup := by
    rwa [← hunitsEq]
  have hcoreFacts := Driver.compiledFn_facts hcomp
  have hcoreMem : fn.core ∈ parts.rewritten.fns := List.mem_of_getElem? hcoreAt
  have hrec := Driver.recheckFn_ok (Driver.recheckFns_mem stepFacts.facts.rechecked _ hcoreMem)
  have hHidEq : fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.core.body :=
    (Link.runFn_hidden hRunFn).2.trans ((Backend.callServiceFn_hiddenCalls hServ).trans (Link.lowerFn_hidden hLower).2)
  have hImpAllowed : ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.allocated.hiddenCalls ∧ macosTarget.retBytes ≤ program.symbolStack sym := by
    intro sym hsvc
    have hnotCall : ∀ sig, (sym, sig) ∉ Lower.callSites fn.core.body := by
      intro sig hsite
      obtain ⟨decl, hdeclMem, hname, -, hgen⟩ :=
        macos_callSites_sig hstepAt hafter stepFacts concrete nodupSteps hcoreAt hsite
      obtain ⟨addr', haddr', habove⟩ := huserSym decl (hunitsEq.symm ▸ hdeclMem) hgen
      rw [hname] at haddr'
      have hnot := not_macosService_of_above96 m haddr' habove
      obtain ⟨_, _, _, num, hsvcNum⟩ := macosService_import_exists m hsvc
      rw [hnot] at hsvcNum
      cases hsvcNum
    have hnotExt : ∀ sig, (sym, sig) ∉ Lower.externSites fn.core.body := by
      intro sig hsite
      have hcfn := hExtCFn sym sig hsite
      obtain ⟨meaning, hcMean⟩ := hcfn.entry
      obtain ⟨addr', haddr', hcAt⟩ := Link.ProgramCode.cMeaning_some program hcMean
      obtain ⟨imp, himp, himpSym, -⟩ := macosService_import_exists m hsvc
      have himpAddr : program.symbolAddr sym = some imp.entry := by
        change m.link.symbolAddr sym = some imp.entry
        rw [← himpSym]
        exact m.import_symbolAddr himp
      have hEq : addr' = imp.entry := by
        have := (haddr'.symm.trans himpAddr)
        simpa using this
      subst hEq
      have hno := himpNoC imp himp
      change macosTarget.cCall (run.env macosLink) imp.entry = none at hno
      change macosTarget.cCall program.env imp.entry = some meaning at hcAt
      have he : program.env = run.env macosLink := rfl
      rw [he, hno] at hcAt
      cases hcAt
    have hnotHid : sym ∉ fn.allocated.hiddenCalls := by
      rw [hHidEq]
      intro hin
      have hc : (Lower.hiddenCalls .w64 fn.core.body).contains sym = true :=
        decide_eq_true hin
      rw [Link.FnBuild.mem_hiddenCalls] at hc
      rcases hc with ⟨sig, hsite, -⟩ | ⟨sig, hsite, -⟩
      · exact hnotCall sig hsite
      · exact hnotExt sig hsite
    exact ⟨hnotHid, Nat.zero_le _⟩
  have hFlat : MacosFlatCompiled flatFn servicedFn fn.allocated (program.placementAt addr) :=
    ⟨hServ, hRunFn, instrs, asm, bytes, hSel, hAsm, hAligned, hPatched, hPiece⟩
  have hCoreCal : ∀ sym sig, (sym, sig) ∈ Lower.callSites fn.core.body →
      progN.Realises sym ∧ progN.sigs sym = some sig ∧
      (∃ addr, m.link.symbolAddr sym = some addr ∧ m.link.bias + m.code + 96 ≤ addr) := by
    intro sym sig hsite
    obtain ⟨decl, hdeclMem, hname, hsig, hgen⟩ :=
      macos_callSites_sig hstepAt hafter stepFacts concrete nodupSteps hcoreAt hsite
    have hdeclRun : decl ∈ CompiledUnit.exports run.units := hunitsEq.symm ▸ hdeclMem
    obtain ⟨addr', haddr', habove⟩ := huserSym decl hdeclRun hgen
    rw [hname] at haddr'
    have hsymCal : sym ∈ fn.core.body.callees := Driver.mem_callees_of_callSites hsite
    have hreal : progN.Realises sym := by
      rcases (step_recheckFn stepFacts concrete hcoreAt).2 sym hsymCal with hEarly | hKnown
      · exact hCallees sym (.inl hEarly)
      · exact hCallees sym (.inr hKnown)
    have hsigEq : progN.sigs sym = some sig := by
      change (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig) = some sig
      have hfd := decl_find?_of_nodup nodup hdeclRun
      rw [hname] at hfd
      simp [hfd, hsig]
    exact ⟨hreal, hsigEq, addr', haddr', habove⟩
  have hCoreComp : MacosCoreCompiled progN.coreCtx fn.core flatFn servicedFn
      fn.allocated program.env (program.placementAt addr) progN.calls := by
    refine ⟨hLower, hFlat, fun sp hsp hroom hnowrap => ?_⟩
    have hPlaced := macos_dataAddr_placed hAlign hBytes hsp hroom hnowrap
    have hSys : (Link.flatCtx macosLink program.env (macosServiceCalls (macosTarget.oracle program.env) progN.calls)).syscalls =
        SyscallSpec.linux :=
      @macos_sys_eq_linux run.oracle run.loaded run.entries
    refine ⟨rfl, rfl, hPlaced, ?_, ?_, ?_, hrec.1, ?_⟩
    · intro sym sig hsite
      obtain ⟨hreal, hsigEq, addr', haddr', habove⟩ := hCoreCal sym sig hsite
      have hnotSvc := not_macosService_of_above96 m haddr' habove
      have hcallsEq : (Link.flatCtx macosLink program.env
          (macosServiceCalls (macosTarget.oracle program.env) progN.calls)).env sym =
          Link.canonicalCalls .w64 progN.core progN.sigs sym := by
        change macosServiceCalls (macosTarget.oracle program.env) progN.calls sym = _
        rw [macosServiceCalls_eq_self hnotSvc, progN.calls_of_noC hreal.noC]
      have hrep : Link.MeaningRepresentable sig (progN.core sym) :=
        TypeSound.MeaningFits.representable (hreal.typed sig hsigEq)
      intro conv convOk vals world r words mem hfits hrepr hfree hcoreEq
      obtain ⟨out, hout, hreprOut⟩ :=
        Link.canonical_realises hsigEq hrep hreal.appends _ conv convOk vals world r words mem
          hfits hrepr hfree hcoreEq
      refine ⟨out, ?_, hreprOut⟩
      change (Link.flatCtx macosLink program.env
          (macosServiceCalls (macosTarget.oracle program.env) progN.calls)).env sym world
          (List.map (BitVec.ofNat 64) words) mem = some out
      rw [hcallsEq]
      exact hout
    · intro sym sig hsite
      have hcfn := hExtCFn sym sig hsite
      obtain ⟨meaning, hcMean⟩ := hcfn.entry
      obtain ⟨addr', haddr', hcAt⟩ := Link.ProgramCode.cMeaning_some program hcMean
      have hnotSvc : macosService sym = none := by
        by_cases h : macosService sym = none
        · exact h
        · obtain ⟨num, hsvcNum⟩ := Option.ne_none_iff_exists'.mp h
          have hmemSvc := macosService_some_mem hsvcNum
          have hsvcIn : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd :=
            List.mem_map.mpr ⟨(num, sym), hmemSvc, rfl⟩
          obtain ⟨imp, himp, himpSym, -⟩ := macosService_import_exists m hsvcIn
          have himpAddr : program.symbolAddr sym = some imp.entry := by
            change m.link.symbolAddr sym = some imp.entry
            rw [← himpSym]
            exact m.import_symbolAddr himp
          have hEq : addr' = imp.entry := by
            have := haddr'.symm.trans himpAddr
            simpa using this
          subst hEq
          have hno := himpNoC imp himp
          change macosTarget.cCall (run.env macosLink) imp.entry = none at hno
          have he : program.env = run.env macosLink := rfl
          rw [he, hno] at hcAt
          cases hcAt
      have hcallsEq : (Link.flatCtx macosLink program.env
          (macosServiceCalls (macosTarget.oracle program.env) progN.calls)).env sym = meaning := by
        change macosServiceCalls (macosTarget.oracle program.env) progN.calls sym = meaning
        rw [macosServiceCalls_eq_self hnotSvc]
        funext world args mem
        simp only [Link.ProgramCode.calls]
        have hcMeanN : progN.cMeaning sym = some meaning := hcMean
        rw [hcMeanN]
      have heqExtern : progN.coreCtx.callExtern = program.coreCtx.callExtern := by
        funext name
        cases name <;> rfl
      have hag := hcfn.agrees meaning hcMean (fun a =>
        Link.callStack macosLink sp (macosTarget.stackNeed (program.placementAt addr) fn.allocated) a &&
          !(decide (macosTarget.dataAddrAt (macosTarget.frameOf fn.allocated) sp ≤ a) &&
            decide (a < macosTarget.dataAddrAt (macosTarget.frameOf fn.allocated) sp + flatFn.dataBytes)))
      rw [← heqExtern] at hag
      rw [hcallsEq]
      exact hag
    · intro number sig hsys
      have hSys1 : macosTarget.syscalls program.env = SyscallSpec.linux := by
        change macosTarget.syscalls ((A64.machEnv run.oracle run.loaded).withC run.entries, run.loaded.imports) =
          SyscallSpec.linux
        exact @macos_sys_eq_linux run.oracle run.loaded run.entries
      change Lower.SyscallAgrees .w64 (macosTarget.syscalls program.env) number sig
      rw [hSys1]
      exact Driver.linuxAgrees_sound (hrec.2 number sig hsys)
    · intro sym hsym passed world r hfree hcall
      have hreal : progN.Realises sym := by
        rcases (step_recheckFn stepFacts concrete hcoreAt).2 sym hsym with hEarly | hKnown
        · exact hCallees sym (.inl hEarly)
        · exact hCallees sym (.inr hKnown)
      exact hreal.refFree passed world r hfree hcall
  refine ⟨hCoreComp, macos_program_calleesWithin m rfl huserSym himpNoC rfl rfl rfl rfl core' cost' ?_ hImpAllowed⟩
  intro sym hsym
  rcases Link.checkCodeCalls_os hcoreFacts.calls sym hsym with hCall | hExt | hSvc
  · have hsiteMem : ∃ sig, (sym, sig) ∈ Lower.callSites fn.core.body :=
      Driver.exists_callSites_of_callees hCall
    obtain ⟨sig, hsite⟩ := hsiteMem
    obtain ⟨decl, hdeclMem, hname, -, hgen⟩ :=
      macos_callSites_sig hstepAt hafter stepFacts concrete nodupSteps hcoreAt hsite
    have hdeclRun : decl ∈ CompiledUnit.exports run.units := hunitsEq.symm ▸ hdeclMem
    have hdeclSym : sym ∈ Link.declaredSymbols run.units :=
      List.mem_map.mpr ⟨decl, hdeclRun, hname⟩
    have hreal : progN.Realises sym := by
      rcases (step_recheckFn stepFacts concrete hcoreAt).2 sym hCall with hEarly | hKnown
      · exact hCallees sym (.inl hEarly)
      · exact hCallees sym (.inr hKnown)
    have hnotExt : ∀ sig', (sym, sig') ∉ Lower.externSites fn.core.body := by
      intro sig' hsite'
      obtain ⟨meaning, hcMean⟩ := (hExtCFn sym sig' hsite').entry
      obtain ⟨addr'', haddr'', hcAt⟩ := Link.ProgramCode.cMeaning_some program hcMean
      have hno := hreal.noC addr'' (by simpa [Link.ProgramCode.narrow] using haddr'')
      rw [hno] at hcAt
      cases hcAt
    have hhidEqSym : fn.allocated.hiddenCalls.contains sym = program.hiddenResult sym := by
      rw [hHidEq]
      obtain ⟨-, hsigEq, -, -, -⟩ := hCoreCal sym sig hsite
      rw [Link.ProgramCode.hiddenResult, show program.sigs sym = some sig from hsigEq, Option.any_some]
      apply Bool.eq_iff_iff.mpr
      rw [Link.FnBuild.mem_hiddenCalls]
      constructor
      · rintro (⟨sig', hsite', hhid'⟩ | ⟨sig', hsite', -⟩)
        · obtain ⟨-, hsigEq', -, -, -⟩ := hCoreCal sym sig' hsite'
          have : sig' = sig := Option.some.inj (hsigEq'.symm.trans hsigEq)
          rwa [← this]
        · exact absurd hsite' (hnotExt sig')
      · exact fun h => .inl ⟨sig, hsite, h⟩
    exact .inl ⟨⟨decl, hdeclRun, hname, hgen⟩, hreal, hhidEqSym⟩
  · obtain ⟨sig0, hsite0, rfl⟩ := List.mem_map.mp hExt
    have hnotCall : ∀ sig', (sig0.1, sig') ∉ Lower.callSites fn.core.body := by
      intro sig' hsite'
      have hreal : progN.Realises sig0.1 := by
        rcases (step_recheckFn stepFacts concrete hcoreAt).2 sig0.1
            (Driver.mem_callees_of_callSites hsite') with hEarly | hKnown
        · exact hCallees sig0.1 (.inl hEarly)
        · exact hCallees sig0.1 (.inr hKnown)
      obtain ⟨meaning, hcMean⟩ := (hExtCFn sig0.1 sig0.2 hsite0).entry
      obtain ⟨addr'', haddr'', hcAt⟩ := Link.ProgramCode.cMeaning_some program hcMean
      have hno := hreal.noC addr'' (by simpa [Link.ProgramCode.narrow] using haddr'')
      rw [hno] at hcAt
      cases hcAt
    by_cases hInHid : fn.allocated.hiddenCalls.contains sig0.1 = true
    · have hc := hInHid
      rw [hHidEq, Link.FnBuild.mem_hiddenCalls] at hc
      rcases hc with ⟨sig', hsite', -⟩ | ⟨sig', hsite', hhid'⟩
      · exact absurd hsite' (hnotCall sig')
      · exact .inr (.inl ⟨sig', hExtCFn sig0.1 sig' hsite', by rw [hInHid, hhid'],
          hCostCFn sig0.1 sig' hsite' hsym⟩)
    · have hFalse : fn.allocated.hiddenCalls.contains sig0.1 = false :=
        Bool.eq_false_iff.mpr hInHid
      have hHidFalse : Lower.Convention.hiddenOf .w64 sig0.2 = false := by
        cases hbc : Lower.Convention.hiddenOf .w64 sig0.2 with
        | false => rfl
        | true =>
          have hc : (Lower.hiddenCalls .w64 fn.core.body).contains sig0.1 = true :=
            Link.FnBuild.mem_hiddenCalls.mpr (.inr ⟨sig0.2, hsite0, hbc⟩)
          rw [← hHidEq, hFalse] at hc
          cases hc
      exact .inr (.inl ⟨sig0.2, hExtCFn sig0.1 sig0.2 hsite0, by rw [hFalse, hHidFalse],
        hCostCFn sig0.1 sig0.2 hsite0 hsym⟩)
  · have hSvc' : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := hSvc
    exact .inr (.inr ⟨hSvc', hCostSvc sym hSvc' hsym⟩)

private theorem macos_realisesCore_inlined {L : Link.LinkTarget} {env : L.Env}
    {code : List Backend.CodePiece} {addr need : Nat} {cost : List Core.Val → Option Nat}
    {ctx : Core.Ctx} {callable : List (String × Core.Sig)}
    {inlinable : List Core.Fn} {srcFn : Core.Fn} {coreMeaning : Core.FnMeaning}
    (hPrem : Inline.Premises ctx callable inlinable srcFn)
    (hCoreEq : coreMeaning = Core.Fn.meaning ctx srcFn)
    (hReal : Link.RealisesCoreAt L env code addr need cost srcFn.sig
      (Core.Fn.meaning ctx { srcFn with body := Inline.inlineExp inlinable srcFn.body })) :
    Link.RealisesCoreAt L env code addr need cost srcFn.sig coreMeaning := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defd convOk repr hcall
  rw [hCoreEq] at hcall
  have hfree : ∀ v ∈ vals, Borrow.NoAlias.refFree v = true := Lower.callView_refFree repr
  have hinl := Inline.statement ctx callable inlinable srcFn vals (L.world entry) result hPrem hfree hcall
  cases hRes : Core.Fn.meaning ctx { srcFn with body := Inline.inlineExp inlinable srcFn.body } vals (L.world entry) with
  | none => simp [hRes] at hinl
  | some r' =>
    simp only [hRes, Option.map_some, Option.some.injEq] at hinl
    have hEqR : r' = result := by
      rcases r' with ⟨a, b, c⟩
      rcases result with ⟨a', b', c'⟩
      simp only [Prod.mk.injEq] at hinl
      rcases hinl with ⟨rfl, rfl, rfl⟩
      rfl
    exact hReal entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defd convOk repr
      (hEqR ▸ hRes)

private theorem macos_stackNeed_le {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (hGenMeta : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic ≠ none →
      decl.stack = 0 ∧ decl.sizeCost = none ∧ 1 ≤ decl.cost.const)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    {steps : List Link.CompileStep} (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    {stepIdx : Nat} {step : Link.CompileStep} (hstepAt : steps[stepIdx]? = some step)
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    {index : Nat} {srcFn : Core.Fn} (_hsrcAt : step.module.fns[index]? = some srcFn)
    {fn : Driver.CompiledFn A64.macosToolchain}
    (hcomp : Driver.compiledFn A64.macosToolchain parts srcFn = .ok fn)
    (hcoreAt : parts.rewritten.fns[index]? = some fn.core)
    {own decl : Core.Decl}
    (hdeclOk : Driver.declare A64.macosToolchain (step.unit.interface.exports.take index ++ step.known) fn = .ok own)
    (hcov : Driver.DeclCovers own decl)
    (hNotDeclOfExt : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body →
      sym ∉ Link.declaredSymbols run.units)
    (addr : Nat) (hDeclStack : (macosProgram run m).symbolStack srcFn.name = decl.stack) :
    macosLink.stackNeed ((macosProgram run m).placementAt addr) fn.allocated ≤
      (macosProgram run m).symbolStack srcFn.name := by
  let program := macosProgram run m
  have hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
    have hcompStep := hcompiles.compile stepIdx step hstepAt
    simpa only [← hunitsEq] using hcompStep
  have nodupSteps : (Link.declaredSymbols (steps.map (·.unit))).Nodup := by
    rwa [← hunitsEq]
  have hcoreFacts := Driver.compiledFn_facts hcomp
  have hstepMem : step ∈ steps := List.mem_of_getElem? hstepAt
  have h1 := Link.declare_stack hdeclOk
  have h2 := Link.stackNeed_callSyms macosLink (program.placementAt addr) fn.allocated
  rw [hDeclStack]
  have hCovStack := hcov.stack
  have hFrameEq : (macosLink.frameOf fn.allocated).stackBytes = A64.macosToolchain.frameBytes fn.allocated := rfl
  rw [h2, hFrameEq]
  refine Nat.le_trans ?_ hCovStack
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  have hPerSym : ∀ sym ∈ Backend.callSyms fn.allocated.code,
      program.symbolStack sym ≤
        (Option.map (·.stack) (Core.Decl.find? (step.unit.interface.exports.take index ++ step.known) sym)).getD
          Driver.cStack := by
    intro sym hsym
    cases hfk : Core.Decl.find? (step.unit.interface.exports.take index ++ step.known) sym with
    | some dKnown =>
      simp only [Option.map_some, Option.getD_some]
      have hdKnownMem : dKnown ∈ CompiledUnit.exports run.units := by
        rcases List.mem_append.mp (List.mem_of_find?_eq_some hfk) with hTake | hKnown
        · exact hunitsEq.symm ▸ macos_decl_in_exports hstepMem (List.mem_of_mem_take hTake)
        · exact hunitsEq.symm ▸ macos_known_in_exports hstepAt hafter hKnown
      have hdn : dKnown.name = sym := by simpa [beq_iff_eq] using List.find?_some hfk
      have hs := (macosProgram_decls_eq m nodup hdKnownMem).2.1
      rw [hdn] at hs
      rw [hs]
      exact Nat.le_refl _
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rcases Link.checkCodeCalls_os hcoreFacts.calls sym hsym with hCall | hExt | hSvc
      · exfalso
        rcases (step_recheckFn stepFacts concrete hcoreAt).2 sym hCall with hEarly | hKnown
        · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
          obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
          have hkLt : k < index := by
            simp only [List.length_take] at hk
            exact (Nat.lt_min.mp hk).1
          have hkFnsLt : k < step.module.fns.length := by
            simp only [List.length_take] at hk
            exact (Nat.lt_min.mp hk).2
          have hkExpLt : k < step.unit.interface.exports.length := by
            have hln := congrArg List.length stepFacts.names
            simp only [List.length_map] at hln
            omega
          have hexpK : step.unit.interface.exports[k]? = some step.unit.interface.exports[k] := by
            simp [hkExpLt]
          have hsrcK : step.module.fns[k]? = some ((step.module.fns.take index)[k]) := by
            rw [List.getElem_take]; exact List.getElem?_eq_getElem hkFnsLt
          have hkName : step.unit.interface.exports[k].name = g.name := by
            have h := congrArg (·[k]?) stepFacts.names
            simpa [hexpK, hsrcK, List.getElem_take, hgk] using h
          have hmemTake : step.unit.interface.exports[k] ∈ step.unit.interface.exports.take index := by
            have hmin : k < (step.unit.interface.exports.take index).length := by
              simp only [List.length_take]
              exact Nat.lt_min.mpr ⟨hkLt, hkExpLt⟩
            have htakeEq : (step.unit.interface.exports.take index)[k]'hmin =
                step.unit.interface.exports[k]'hkExpLt := List.getElem_take
            rw [← htakeEq]
            exact List.getElem_mem hmin
          exact List.find?_eq_none.mp hfk _ (List.mem_append_left _ hmemTake)
            (by simp [hkName])
        · obtain ⟨d, hdKnown, rfl, -⟩ := hKnown
          exact List.find?_eq_none.mp hfk d (List.mem_append_right _ hdKnown) (by simp)
      · obtain ⟨sig, hsite, rfl⟩ := List.mem_map.mp hExt
        have hfindNone : Core.Decl.find? (CompiledUnit.exports run.units) sig.1 = none := by
          refine List.find?_eq_none.mpr fun d hd hbeq => hNotDeclOfExt sig.1 sig.2 hsite ?_
          have : d.name = sig.1 := by simpa [beq_iff_eq] using hbeq
          exact List.mem_map.mpr ⟨d, hd, this⟩
        change ((Core.Decl.find? (CompiledUnit.exports run.units) sig.1).map (·.stack)).getD Driver.cStack ≤
          Driver.cStack
        simp [hfindNone]
      · cases hfAll : Core.Decl.find? (CompiledUnit.exports run.units) sym with
        | none =>
          change ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack ≤
            Driver.cStack
          simp [hfAll]
        | some dLate =>
          have hLateMem := List.mem_of_find?_eq_some hfAll
          have hLateName : dLate.name = sym := by simpa [beq_iff_eq] using List.find?_some hfAll
          by_cases hg : dLate.generic = none
          · exfalso
            obtain ⟨addr', haddr', habove⟩ := huserSym dLate hLateMem hg
            rw [hLateName] at haddr'
            have hnot := not_macosService_of_above96 m haddr' habove
            obtain ⟨_, _, _, num, hsvcNum⟩ := macosService_import_exists m hSvc
            rw [hnot] at hsvcNum
            cases hsvcNum
          · change ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack ≤
              Driver.cStack
            simp only [hfAll, Option.map_some, Option.getD_some]
            rw [(hGenMeta dLate hLateMem hg).1]
            exact Nat.zero_le _
  clear h1 h2 hCovStack hFrameEq
  have hFold : ∀ (l : List String),
      (∀ s ∈ l, program.symbolStack s ≤
        (Option.map (·.stack) (Core.Decl.find? (step.unit.interface.exports.take index ++ step.known) s)).getD
          Driver.cStack) →
      List.foldr max 0 (List.map (program.placementAt addr).symbolStack l) ≤
        List.foldr max 0 (List.map (fun sym => (Option.map (·.stack)
          (Core.Decl.find? (step.unit.interface.exports.take index ++ step.known) sym)).getD Driver.cStack) l) := by
    intro l hl
    induction l with
    | nil => simp
    | cons sym rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      have hs1 : program.symbolStack sym ≤ _ := hl sym List.mem_cons_self
      have ih' := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
      exact Nat.max_le.mpr ⟨Nat.le_trans hs1 (Nat.le_max_left _ _), Nat.le_trans ih' (Nat.le_max_right _ _)⟩
  exact hFold (Backend.callSyms fn.allocated.code) hPerSym

private theorem calleesRealise_of_within_none {t : Backend.SelTarget} {env : t.Env}
    {placement : Placement} {calls : CallEnv 64} {syms : List String} {hiddenCalls : List String}
    (h : t.CalleesWithin env placement calls (fun _ => none) syms hiddenCalls) :
    t.CalleesRealise env placement calls syms hiddenCalls :=
  ⟨fun sym hsym addr haddr hnoC =>
      fun entry sp retAddr args linMem hidden outcome hci heo hv hud hm =>
        let ⟨s, f, h1, h2, h3, _⟩ :=
          h.realise sym hsym addr haddr hnoC entry sp retAddr args linMem hidden outcome hci heo hv hud hm
        ⟨s, f, h1, h2, h3⟩,
    h.realiseC, h.appends, h.keepsRegions, h.stackRoom, h.hiddenAt⟩

private theorem macos_narrow_realises {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (known : List Core.Decl)
    (hKnownMem : ∀ d ∈ known, d ∈ CompiledUnit.exports run.units)
    (coreFn : Core.Fn) (sym : String) (hreal : (macosProgram run m).Realises sym) :
    let program := macosProgram run m
    let charges := fun sym => (Driver.sizedCharge known coreFn sym).or (program.symbolCost sym)
    let narrowing := fun sym => Option.map (fun _ => coreFn.allowed sym) (Driver.sizedCharge known coreFn sym)
    let coreCharge : Core.Env := fun sym =>
      match narrowing sym with
      | some allowed => (program.core sym).restrict allowed
      | none => program.core sym
    (program.narrow coreCharge charges).Realises sym := by
  intro program charges narrowing coreCharge
  refine hreal.narrow ?_ ?_
  · intro vals world r hcall
    simp only [coreCharge, narrowing] at hcall
    cases hsc : Driver.sizedCharge known coreFn sym with
    | none =>
      rw [hsc, Option.map_none] at hcall
      exact hcall
    | some c =>
      rw [hsc, Option.map_some] at hcall
      exact (Core.FnMeaning.restrict_some hcall).1
  · intro addr haddr
    cases hsc : Driver.sizedCharge known coreFn sym with
    | none =>
      have hce : coreCharge sym = program.core sym := by
        simp [coreCharge, narrowing, hsc]
      have hcost : charges sym = program.symbolCost sym := by
        simp [charges, hsc]
      rw [hcost]
      refine (hreal.code addr haddr).mono fun _ _ _ _ _ _ h => ?_
      have hc := Link.canonicalCalls_mono (core := coreCharge) (core' := program.core)
        (sigs := program.sigs) (sym := sym) (fun _ _ _ hw => hce ▸ hw) h
      change program.calls sym _ _ _ = some _
      rw [program.calls_of_noC hreal.noC]
      exact hc
    | some c =>
      have hce : coreCharge sym = (program.core sym).restrict (coreFn.allowed sym) := by
        simp [coreCharge, narrowing, hsc]
      have hcost : charges sym = some c := by
        simp [charges, hsc]
      rw [hcost]
      obtain ⟨callee, sCost, hfind, hsz, _, hbounds⟩ := Driver.sizedCharge_some hsc
      have hmemKnown := List.mem_of_find?_eq_some hfind
      have hname : callee.name = sym := by simpa [beq_iff_eq] using List.find?_some hfind
      have hcalleeExp : callee ∈ CompiledUnit.exports run.units := hKnownMem callee hmemKnown
      have hsizedEq : program.symbolSized sym = some sCost := by
        have hs := (macosProgram_decls_eq m nodup hcalleeExp).2.2.2
        rw [hname] at hs
        rw [hs, hsz]
      exact (hreal.sized sCost hsizedEq addr haddr (coreFn.allowed sym) c hbounds).mono
        fun _ _ _ _ _ _ h =>
          Link.canonicalCalls_mono (fun _ _ _ hw => hce ▸ hw) h

private theorem macos_narrowed_data {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (known : List Core.Decl)
    (hKnownMem : ∀ d ∈ known, d ∈ CompiledUnit.exports run.units)
    (coreFn : Core.Fn) :
    let program := macosProgram run m
    let charges := fun sym => (Driver.sizedCharge known coreFn sym).or (program.symbolCost sym)
    let narrowing := fun sym => Option.map (fun _ => coreFn.allowed sym) (Driver.sizedCharge known coreFn sym)
    let coreCharge : Core.Env := fun sym =>
      match narrowing sym with
      | some allowed => (program.core sym).restrict allowed
      | none => program.core sym
    Core.SitesAgree program.coreCtx coreCharge coreFn.sites ∧
    (∀ sym, (∃ callee, Core.Decl.find? known sym = some callee ∧ callee.bound = some callee.cost.const) →
      ∃ b, charges sym = some b ∧ b ≤ Driver.chargedCost known coreFn sym) := by
  intro program charges narrowing coreCharge
  refine ⟨?_, ?_⟩
  · intro sym bounds hsite passed world hwithin
    simp only [coreCharge, narrowing]
    cases hsc : Driver.sizedCharge known coreFn sym with
    | none => simp only [Option.map_none]
    | some c =>
      simp only [Option.map_some]
      have hall : (coreFn.allowed sym).any (fun x => Core.Within x (passed.map Core.Val.size)) = true := by
        refine List.any_eq_true.mpr ⟨bounds, ?_, hwithin⟩
        simp only [Core.Fn.allowed, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨(sym, bounds), ⟨hsite, rfl⟩, rfl⟩
      simp [Core.FnMeaning.restrict, hall]
  · intro sym ⟨callee, hfind, hbound⟩
    have hmemKnown := List.mem_of_find?_eq_some hfind
    have hname : callee.name = sym := by simpa [beq_iff_eq] using List.find?_some hfind
    have hcalleeExp : callee ∈ CompiledUnit.exports run.units := hKnownMem callee hmemKnown
    have hcostEq : program.symbolCost sym = some callee.cost.const := by
      have hs := (macosProgram_decls_eq m nodup hcalleeExp).2.2.1
      rw [hname] at hs
      rw [hs, hbound]
    rw [Driver.chargedCost.eq_def]
    cases hsc : Driver.sizedCharge known coreFn sym with
    | none =>
      rw [Option.getD_none]
      refine ⟨callee.cost.const, ?_, ?_⟩
      · simp [charges, hsc, hcostEq]
      · simp [Driver.declaredCost, hfind]
    | some c =>
      refine ⟨c, ?_, Nat.le_refl _⟩
      simp [charges, hsc]

private theorem macos_fn_realises {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (hnoCUser : ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr, addr < 2 ^ 64 → m.link.symbolAddr sym = some addr → macosTarget.cCall (run.env macosLink) addr = none)
    (himpNoC : ∀ imp ∈ run.loaded.imports,
      macosTarget.cCall (run.env macosLink) imp.entry = none)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    {steps : List Link.CompileStep} (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hstepsMean : Link.StepsMean .w64 run.meaning steps)
    (hNotDeclOfCImp : ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports →
      sym ∉ Link.declaredSymbols run.units)
    (hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, objects[pos]? = some step.unit.object)
    (hExtCFn : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∀ {parts : Driver.UnitParts A64.macosToolchain},
        Driver.compileUnitParts A64.macosToolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body →
          (macosProgram run m).CFn sym sig)
    {stepIdx : Nat} {step : Link.CompileStep} (hstepAt : steps[stepIdx]? = some step)
    {parts : Driver.UnitParts A64.macosToolchain}
    (stepFacts : Link.StepFacts A64.macosToolchain step parts)
    (concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true)
    {index : Nat} {srcFn : Core.Fn} (hsrcAt : step.module.fns[index]? = some srcFn)
    (hCallees : ∀ sym,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        (∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none) →
      (macosProgram run m).Realises sym) :
    (macosProgram run m).Realises srcFn.name := by
  let program := macosProgram run m
  have hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
    have hcompStep := hcompiles.compile stepIdx step hstepAt
    simpa only [← hunitsEq] using hcompStep
  have nodupSteps : (Link.declaredSymbols (steps.map (·.unit))).Nodup := by
    rwa [← hunitsEq]
  have hstepMem : step ∈ steps := List.mem_of_getElem? hstepAt
  obtain ⟨fn, own, decl, hcomp, hfnCoreEq, hdeclAt, hdeclMemSteps, hdeclNameEq, hdeclOk, hcov⟩ :=
    step_decl_of_index hstepMem stepFacts concrete nodupSteps hsrcAt
  have hdeclRun : decl ∈ CompiledUnit.exports run.units := hunitsEq.symm ▸ hdeclMemSteps
  have hcoreFacts := Driver.compiledFn_facts hcomp
  have hAt : parts.rewritten.fns[index]? = some fn.core := by
    rw [hfnCoreEq]
    exact step_inlined_at stepFacts concrete hsrcAt
  have hcoreMem : fn.core ∈ parts.rewritten.fns := List.mem_of_getElem? hAt
  have hGenMeta : ∀ d ∈ CompiledUnit.exports run.units, d.generic ≠ none →
      d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const := by
    intro d hd hgen
    rw [hunitsEq] at hd
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨u, ⟨s, hsMem, rfl⟩, hdu⟩ := hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsMem
    have hsAt : steps[j]? = some steps[j] := List.getElem?_eq_getElem hj
    have ha := hcompiles.compile j steps[j] hsAt
    have hc := by simpa only [← hunitsEq] using ha
    exact (compileStep_exports_meta hc.compiles).2 d hdu hgen
  have hNotDeclOfExt : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body →
      sym ∉ Link.declaredSymbols run.units := by
    intro sym sig hsite
    have hsymIn : sym ∈ step.unit.cImports := by
      rw [stepFacts.cImports, Driver.cImports, List.mem_flatMap]
      exact ⟨fn.core, hcoreMem, List.mem_map.mpr ⟨(sym, sig), hsite, rfl⟩⟩
    exact hNotDeclOfCImp step hstepMem sym hsymIn
  have hSrcNodup : (step.module.fns.map (·.name)).Nodup := by
    have hUnitNodup : (step.unit.interface.exports.map (·.name)).Nodup := by
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hstepMem
      have hnd : (Link.declaredSymbols ((pre ++ step :: post).map (·.unit))).Nodup :=
        hsplit ▸ nodupSteps
      simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
        List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.1.1
    rwa [← stepFacts.names]
  have hRwNodup : (parts.rewritten.fns.map (·.name)).Nodup := by
    rw [step_rewritten_fns_eq stepFacts concrete, Link.inlined_names]
    exact hSrcNodup
  have hallocMem : fn.allocated ∈ parts.allocated.fns :=
    List.mem_of_find?_eq_some hcoreFacts.allocated
  have hallocName : fn.allocated.name = fn.core.name := by
    have hname := List.find?_some hcoreFacts.allocated
    simp only [decide_eq_true_eq] at hname
    rw [hfnCoreEq]
    exact hname
  obtain ⟨flatFn, servicedFn, hLower, hServ, hRunFn, hAlign, hBytes⟩ :=
    macos_allocated_of_compileUnitParts stepFacts.facts (nodup := hRwNodup) hcoreMem hallocMem hallocName
  obtain ⟨posObj, hPosObj⟩ := hObjAt hstepAt
  have hEmit : A64.macosToolchain.emit parts.allocated = .ok step.unit.object := by
    rw [stepFacts.object]
    exact stepFacts.facts.emitted
  obtain ⟨instrs, asm, hSel, hAsm, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn A64.link_facts hEmit hallocMem
  obtain ⟨addr0, bytes, hSymAddr0, hAlign4, _, -, hPatched0, hPiece⟩ :=
    m.fn_placed_user hPosObj hpfnPlaced (by rw [hpfnAsm]; exact A64.link_facts.relocs instrs asm hAsm)
  have hpfnName' : pfn.name = srcFn.name := by
    have hname := List.find?_some hcoreFacts.allocated
    simp only [decide_eq_true_eq] at hname
    exact hpfnName.trans hname
  have hSymAddrSrc : program.symbolAddr srcFn.name = some addr0 := by
    change m.link.symbolAddr srcFn.name = some addr0
    rwa [← hpfnName']
  have hAligned0 : addr0 % macosTarget.codeAlign = 0 :=
    Nat.mod_eq_zero_of_dvd hAlign4
  have hPatched : macosTarget.patch (program.placementAt addr0) asm = some bytes := by
    have hpatchEq := A64.link_facts.patch_eq instrs asm (program.placementAt addr0) hAsm
    change A64.target.patch (program.placementAt addr0) asm = some bytes
    rw [show A64.target.patch = A64.link.patch from rfl, hpatchEq, ← hpfnAsm]
    exact hPatched0 (program.placementAt addr0) rfl rfl
  have hExt : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body → program.CFn sym sig :=
    fun sym sig hsite => hExtCFn hstepAt stepFacts.partsOk fn.core hcoreMem sym sig hsite
  have hDeclMeta := macosProgram_decls_eq m nodup hdeclRun
  rw [hdeclNameEq] at hDeclMeta
  have hSrcMeaning : program.core srcFn.name = Core.Fn.meaning program.coreCtx srcFn :=
    hstepsMean.self run.oracle step hstepMem srcFn (List.mem_of_getElem? hsrcAt)
      (concrete srcFn (List.mem_of_getElem? hsrcAt))
  have hCalSource : ∀ sym,
      sym ∈ srcFn.body.callees ++
        (Inline.callees (Inline.visible step.imports (step.module.fns.take index)) srcFn).flatMap
          (·.body.callees) →
      program.Realises sym := by
    intro sym hsym
    simp only [List.mem_append, List.mem_flatMap] at hsym
    rcases hsym with hSrcCal | ⟨g, hg, hgCal⟩
    · rcases Link.StepFacts.callees stepFacts concrete index srcFn hsrcAt sym hSrcCal with hEarly | hKnown
      · exact hCallees sym (.inl hEarly)
      · exact hCallees sym (.inr hKnown)
    · have hgInVis : g ∈ Inline.visible step.imports (step.module.fns.take index) :=
        (List.mem_filter.mp hg).1
      simp only [Inline.visible, List.mem_append, List.mem_filterMap, List.mem_filter] at hgInVis
      rcases hgInVis with ⟨d, hdImp, hinline⟩ | ⟨hgTake, -⟩
      · obtain ⟨other, hotherImp, hotherName, hotherGen⟩ :=
          Link.checkPublishedCalls_mem stepFacts.facts.publishedCalls d hdImp g hinline sym hgCal
        exact hCallees sym (.inr ⟨other, List.mem_append_left _ hotherImp, hotherName, hotherGen⟩)
      · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        have hkLt : k < step.module.fns.length := by simp at hk; omega
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem hkLt]
          congr 1
          simpa [List.getElem_take] using hgk
        rcases Link.StepFacts.callees stepFacts concrete k g hsrcK sym hgCal with hEarlyK | hKnownK
        · obtain ⟨g', hg'Take, rfl⟩ := List.mem_map.mp hEarlyK
          obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.mp hg'Take
          have hkLtIdx : k < index := by
            simp only [List.length_take] at hk
            exact (Nat.lt_min.mp hk).1
          have hm'LtIdx : m' < index := by
            simp only [List.length_take] at hm'
            have := (Nat.lt_min.mp hm').1
            omega
          have hm'LtFns : m' < step.module.fns.length := by
            simp only [List.length_take] at hm'
            exact (Nat.lt_min.mp hm').2
          have hminIdx : m' < (step.module.fns.take index).length := by
            simp only [List.length_take]
            exact Nat.lt_min.mpr ⟨hm'LtIdx, hm'LtFns⟩
          have htakeK : (step.module.fns.take k)[m']'hm' = step.module.fns[m']'hm'LtFns :=
            List.getElem_take
          have hTakeEq : (step.module.fns.take index)[m']'hminIdx = step.module.fns[m']'hm'LtFns :=
            List.getElem_take
          refine hCallees _ (.inl (List.mem_map.mpr ⟨_, ?_, rfl⟩))
          rw [htakeK, ← hTakeEq]
          exact List.getElem_mem hminIdx
        · exact hCallees sym (.inr hKnownK)
  let ctx := program.coreCtx
  have hPrem : Inline.Premises ctx (Link.callableAt step index)
      (Inline.visible step.imports (step.module.fns.take index)) srcFn :=
    step_inline_premises (hunitsEq ▸ hcompiles) hstepAt stepFacts concrete nodupSteps
      run.oracle run.meaning hstepsMean hsrcAt program.core rfl
      (fun sym hsym => (hCalSource sym hsym).refFree)
  have hCoreRec := Driver.recheckFn_ok (Driver.recheckFns_mem stepFacts.facts.rechecked _ hcoreMem)
  have hCorePrem : TypeSound.FnPremises ctx fn.core := by
    refine ⟨rfl, hCoreRec.1.1, hCoreRec.1.2, ?_, ?_⟩
    · intro sym sig hsite
      have hsym := Driver.mem_callees_of_callSites hsite
      obtain ⟨d', hd'Mem, hd'Name, hd'Sig⟩ :=
        macos_callSites_sig hstepAt hafter stepFacts concrete nodupSteps hAt hsite
      have hsigEq : program.sigs sym = some sig := by
        have hd'Run : d' ∈ CompiledUnit.exports run.units := hunitsEq.symm ▸ hd'Mem
        have hfd := decl_find?_of_nodup nodup hd'Run
        rw [hd'Name] at hfd
        simp [program, macosProgram, hfd, hd'Sig]
      rcases (step_recheckFn stepFacts concrete hAt).2 sym hsym with hEarly | hKnown
      · exact (hCallees sym (.inl hEarly)).typed sig hsigEq
      · exact (hCallees sym (.inr hKnown)).typed sig hsigEq
    · intro sym hsym
      rcases (step_recheckFn stepFacts concrete hAt).2 sym hsym with hEarly | hKnown
      · exact (hCallees sym (.inl hEarly)).refFree
      · exact (hCallees sym (.inr hKnown)).refFree
  have hCoreFits : TypeSound.MeaningFits fn.core.sig (Core.Fn.meaning program.coreCtx fn.core) :=
    TypeSound.fn_fits hCorePrem
  have hCoreRefFree : Inline.RefFree (Core.Fn.meaning program.coreCtx fn.core) :=
    TypeSound.fn_refFree hCorePrem
  have hOwnNameSig := Driver.declare_name hdeclOk
  have hDeclSigEq : decl.sig = srcFn.sig := by
    rw [hcov.sig, hOwnNameSig.2.1, hfnCoreEq]
  have hStackLe : ∀ addr,
      macosLink.stackNeed (program.placementAt addr) fn.allocated ≤ program.symbolStack srcFn.name :=
    fun addr => macos_stackNeed_le m huserSym hGenMeta nodup hunitsEq hcompiles hstepAt stepFacts concrete
      hsrcAt hcomp hAt hdeclOk hcov hNotDeclOfExt addr hDeclMeta.2.1
  have hNoC : ∀ addr, program.symbolAddr srcFn.name = some addr →
      macosTarget.cCall program.env addr = none := by
    intro addr haddr
    have hEq0 : addr = addr0 := Option.some.inj (haddr.symm.trans hSymAddrSrc)
    have hlt64 : addr < 2 ^ 64 := hEq0 ▸ m.userCode_lt_2p64 hPiece
    have hdeclSym : srcFn.name ∈ Link.declaredSymbols run.units :=
      List.mem_map.mpr ⟨decl, hdeclRun, hdeclNameEq⟩
    exact hnoCUser srcFn.name hdeclSym addr hlt64 haddr
  have hStackRoom : ∀ addr, program.symbolAddr srcFn.name = some addr →
      macosLink.retBytes ≤ program.symbolStack srcFn.name := by
    intro _ _
    change 0 ≤ program.symbolStack srcFn.name
    omega
  have hTyped : ∀ sig, program.sigs srcFn.name = some sig →
      TypeSound.MeaningFits sig (program.core srcFn.name) := by
    intro sig hsig
    have hsigEq : sig = srcFn.sig := by
      have : some sig = some srcFn.sig := hsig.symm.trans (by rw [hDeclMeta.1, hDeclSigEq])
      exact Option.some.inj this
    subst hsigEq
    intro passed world r hpassed hcall
    rw [hSrcMeaning] at hcall
    have hfree : ∀ v ∈ passed, Borrow.NoAlias.refFree v = true := each_passedFits_refFree hpassed
    have hinl := Inline.statement program.coreCtx (Link.callableAt step index)
      (Inline.visible step.imports (step.module.fns.take index)) srcFn passed world r hPrem hfree hcall
    have hInlEq : Core.Fn.meaning program.coreCtx fn.core = Core.Fn.meaning program.coreCtx
        { srcFn with body := Inline.inlineExp (Inline.visible step.imports (step.module.fns.take index)) srcFn.body } := by
      rw [hfnCoreEq]
    rw [← hInlEq] at hinl
    cases hRes : Core.Fn.meaning program.coreCtx fn.core passed world with
    | none =>
      rw [hRes] at hinl
      cases hinl
    | some r' =>
      rw [hRes] at hinl
      simp only [Option.map_some, Option.some.injEq] at hinl
      have hEqR : r' = r := by
        rcases r' with ⟨a, b, c⟩
        rcases r with ⟨a', b', c'⟩
        simp only [Prod.mk.injEq] at hinl
        rcases hinl with ⟨rfl, rfl, rfl⟩
        rfl
      have hsigCore : fn.core.sig = srcFn.sig := by rw [hfnCoreEq]
      rw [hsigCore] at hCoreFits
      subst hEqR
      exact hCoreFits passed world r' hpassed hRes
  have hAppends : ∀ args world r, program.core srcFn.name args world = some r → world <+: r.world := by
    intro args world r hcall
    rw [hSrcMeaning] at hcall
    refine Core.Fn.meaning_world (ctx := program.coreCtx) (f := srcFn) ?_ hcall
    intro sym hsym
    rcases Link.StepFacts.callees stepFacts concrete index srcFn hsrcAt sym hsym with hEarly | hKnown
    · exact (hCallees sym (.inl hEarly)).appends
    · exact (hCallees sym (.inr hKnown)).appends
  have hRefFree : Inline.RefFree (program.core srcFn.name) := by
    intro passed world r hfree hcall
    rw [hSrcMeaning] at hcall
    have hinl := Inline.statement program.coreCtx (Link.callableAt step index)
      (Inline.visible step.imports (step.module.fns.take index)) srcFn passed world r hPrem hfree hcall
    have hInlEq : Core.Fn.meaning program.coreCtx fn.core = Core.Fn.meaning program.coreCtx
        { srcFn with body := Inline.inlineExp (Inline.visible step.imports (step.module.fns.take index)) srcFn.body } := by
      rw [hfnCoreEq]
    rw [← hInlEq] at hinl
    cases hRes : Core.Fn.meaning program.coreCtx fn.core passed world with
    | none =>
      rw [hRes] at hinl
      cases hinl
    | some r' =>
      rw [hRes] at hinl
      simp only [Option.map_some, Option.some.injEq] at hinl
      have hEqR : r' = r := by
        rcases r' with ⟨a, b, c⟩
        rcases r with ⟨a', b', c'⟩
        simp only [Prod.mk.injEq] at hinl
        rcases hinl with ⟨rfl, rfl, rfl⟩
        rfl
      exact hEqR ▸ hCoreRefFree passed world r' hfree hRes
  let knownFn := step.unit.interface.exports.take index ++ step.known
  have hKnownMem : ∀ d ∈ knownFn, d ∈ CompiledUnit.exports run.units := by
    intro d hd
    rcases List.mem_append.mp hd with hTake | hKnown
    · exact hunitsEq.symm ▸ macos_decl_in_exports hstepMem (List.mem_of_mem_take hTake)
    · exact hunitsEq.symm ▸ macos_known_in_exports hstepAt hafter hKnown
  have hRealisesCharged : ∀ (found : ∀ sym ∈ Backend.callSyms fn.allocated.code,
        ∃ callee, Core.Decl.find? knownFn sym = some callee ∧ callee.bound = some callee.cost.const)
      {length : Nat} {calls : Lin.CallBound}
      (hLen : A64.macosToolchain.codeLength fn.allocated = .ok length)
      (hCallsOk : Lin.callBound fn.allocated.code (Driver.chargedCost knownFn fn.core) = some calls)
      (bound : List Core.Val → Nat)
      (hLe : ∀ vals, Link.machineBound (Lower.tickBoundAt .w64 fn.core flatFn vals)
        ((Lin.tickSpan fn.allocated.code).getD 0) length calls ≤ bound vals),
      Link.RealisesCoreAt macosLink program.env (program.placementAt addr0).code addr0
        (macosLink.stackNeed (program.placementAt addr0) fn.allocated) (fun vals => some (bound vals))
        srcFn.sig (program.core srcFn.name) := by
    intro found length calls hLen hCallsOk bound hLe
    let charges : String → Option Nat := fun sym =>
      (Driver.sizedCharge knownFn fn.core sym).or (program.symbolCost sym)
    let narrowing : String → Option (List (List (Option Nat))) := fun sym =>
      Option.map (fun _ => fn.core.allowed sym) (Driver.sizedCharge knownFn fn.core sym)
    let coreCharge : Core.Env := fun sym =>
      match narrowing sym with
      | some allowed => (program.core sym).restrict allowed
      | none => program.core sym
    obtain ⟨hAgree, hCharges⟩ := macos_narrowed_data m nodup knownFn hKnownMem fn.core
    have hNarCal : ∀ sym,
        sym ∈ (step.module.fns.take index).map (·.name) ∨
          (∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none) →
        (program.narrow coreCharge charges).Realises sym :=
      fun sym hsym => macos_narrow_realises m nodup knownFn hKnownMem fn.core sym (hCallees sym hsym)
    have hCostSvc : ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
        sym ∈ Backend.callSyms fn.allocated.code → ∀ c, charges sym = some c → 1 ≤ c := by
      intro sym hsvc hsym c hc
      obtain ⟨callee, hfind, -⟩ := found sym hsym
      have hmemKnown := List.mem_of_find?_eq_some hfind
      have hname : callee.name = sym := by simpa [beq_iff_eq] using List.find?_some hfind
      have hmemRun := hKnownMem callee hmemKnown
      by_cases hg : callee.generic = none
      · obtain ⟨addr', haddr', habove⟩ := huserSym callee hmemRun hg
        rw [hname] at haddr'
        have hnot := not_macosService_of_above96 m haddr' habove
        obtain ⟨_, _, _, num, hsvcNum⟩ := macosService_import_exists m hsvc
        rw [hnot] at hsvcNum
        cases hsvcNum
      · obtain ⟨-, hSzNone, hConstPos⟩ := hGenMeta callee hmemRun hg
        have hds : Driver.sizedCharge knownFn fn.core sym = none := by
          simp [Driver.sizedCharge, hfind, hSzNone]
        have hfindAll := decl_find?_of_nodup nodup hmemRun
        rw [hname] at hfindAll
        have hcEq : charges sym = program.symbolCost sym := by
          change (Driver.sizedCharge knownFn fn.core sym).or (program.symbolCost sym) = _
          rw [hds]; rfl
        rw [hcEq] at hc
        change (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind
            (fun d => if d.bounded && d.cost.terms.isEmpty then some d.cost.const else none) = some c at hc
        rw [hfindAll, Option.bind_some] at hc
        split at hc
        · cases hc; exact hConstPos
        · cases hc
    have hCostCFn : ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.core.body →
        sym ∈ Backend.callSyms fn.allocated.code → charges sym = none := by
      intro sym sig hsite hsym
      obtain ⟨callee, hfind, -⟩ := found sym hsym
      have hmemKnown := List.mem_of_find?_eq_some hfind
      have hname : callee.name = sym := by simpa [beq_iff_eq] using List.find?_some hfind
      have hdeclSym : sym ∈ Link.declaredSymbols run.units := by
        rw [← hname]
        exact List.mem_map_of_mem (hKnownMem callee hmemKnown)
      exact absurd hdeclSym (hNotDeclOfExt sym sig hsite)
    obtain ⟨hCC, hCal⟩ := macos_fn_coreCompiled m huserSym himpNoC nodup hunitsEq hcompiles
      hstepAt stepFacts concrete hsrcAt hcomp hAt hLower hServ hRunFn hAlign hBytes hSel hAsm hAligned0
      hPatched hPiece coreCharge charges hNarCal hCostSvc hCostCFn hExt
    obtain ⟨span, hSpan⟩ := Driver.checkCodeLength_span hcoreFacts.codeLength
    have hCostsLe : ∀ sym ∈ Backend.callSyms fn.allocated.code,
        ∃ b, charges sym = some b ∧ b ≤ Driver.chargedCost knownFn fn.core sym :=
      fun sym hsym => hCharges sym (found sym hsym)
    have hCoreWithin : Link.RealisesCoreAt macosLink program.env (program.placementAt addr0).code addr0
        (macosLink.stackNeed (program.placementAt addr0) fn.allocated) (fun vals => some (bound vals))
        fn.core.sig (Core.Fn.meaning (program.narrow coreCharge charges).coreCtx fn.core) := by
      refine macos_core_realises_within macos_sys_eq_linux hCC hCal hSpan hCostsLe hCallsOk ?_
      intro vals instrs' hSel'
      have hInstrsEq : instrs' = instrs :=
        Except.ok.inj (hSel'.symm.trans hSel)
      subst hInstrsEq
      have hLenLe : instrs'.length ≤ length :=
        A64.link_facts.codeLength_ge fn.allocated length instrs' hLen hSel'
      refine Nat.le_trans ?_ (hLe vals)
      rw [hSpan, Option.getD_some]
      simp only [Link.machineBound]
      have hMul : ((Lower.tickBoundAt .w64 fn.core flatFn vals + 1) * span + 1) * (2 * instrs'.length) ≤
          ((Lower.tickBoundAt .w64 fn.core flatFn vals + 1) * span + 1) * (2 * length) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hLenLe)
      omega
    have hCoreUnrestricted : Link.RealisesCoreAt macosLink program.env (program.placementAt addr0).code addr0
        (macosLink.stackNeed (program.placementAt addr0) fn.allocated) (fun vals => some (bound vals))
        fn.core.sig (Core.Fn.meaning program.coreCtx fn.core) := by
      refine Link.RealisesCoreAt.narrow (fun vals world r hfree hcall => ⟨?_, fun b' hb' => ⟨b', hb', Nat.le_refl _⟩⟩)
        hCoreWithin
      have hagree' : Core.SitesAgree program.coreCtx (program.narrow coreCharge charges).coreCtx.env fn.core.sites :=
        hAgree
      exact Core.Fn.meaning_restrict program.coreCtx fn.core _ hagree'
        (fun v hv => Link.isRef_of_refFree (hfree v hv)) hcall
    refine macos_realisesCore_inlined hPrem hSrcMeaning ?_
    have hsigCore : fn.core.sig = srcFn.sig := by rw [hfnCoreEq]
    rw [hsigCore] at hCoreUnrestricted
    have hInlEq : Core.Fn.meaning program.coreCtx fn.core = Core.Fn.meaning program.coreCtx
        { srcFn with body := Inline.inlineExp (Inline.visible step.imports (step.module.fns.take index)) srcFn.body } := by
      rw [hfnCoreEq]
    exact hInlEq ▸ hCoreUnrestricted
  have hSigOf : program.sigs srcFn.name = some srcFn.sig := by
    rw [hDeclMeta.1, hDeclSigEq]
  have hRep : Link.MeaningRepresentable srcFn.sig (program.core srcFn.name) :=
    TypeSound.MeaningFits.representable (hTyped srcFn.sig hSigOf)
  refine ⟨?_, hNoC, hStackRoom, hTyped, hAppends, hRefFree, ?_⟩
  · -- code
    intro addr haddr
    have hEq : addr = addr0 := Option.some.inj (haddr.symm.trans hSymAddrSrc)
    subst hEq
    have hSiteHid : (program.site addr srcFn.name).hiddenResult = Lower.Convention.hiddenOf .w64 srcFn.sig := by
      change program.hiddenResult srcFn.name = Lower.Convention.hiddenOf .w64 srcFn.sig
      rw [Link.ProgramCode.hiddenResult, hDeclMeta.1, hDeclSigEq, Option.any_some]
    cases hCostCase : program.symbolCost srcFn.name with
    | none =>
      have hCalNone : ∀ sym,
          sym ∈ (step.module.fns.take index).map (·.name) ∨
            (∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none) →
          ((macosProgram run m).narrow program.core (fun _ => none)).Realises sym := by
        intro sym hsym
        refine (hCallees sym hsym).narrow (fun _ _ _ h => h) (fun addr' haddr' => ?_)
        intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
        have hmean' := hmean
        change Link.canonicalCalls .w64 program.core program.sigs sym (macosLink.world entry) args linMem = some outcome at hmean'
        rw [← (macosProgram run m).calls_of_noC (hCallees sym hsym).noC] at hmean'
        obtain ⟨steps', final', hstepN, hexit, hsp, -⟩ :=
          (hCallees sym hsym).code addr' haddr' entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean'
        exact ⟨steps', final', hstepN, hexit, hsp, fun _ hc => by cases hc⟩
      obtain ⟨hCC, hCal⟩ := macos_fn_coreCompiled m huserSym himpNoC nodup hunitsEq hcompiles
        hstepAt stepFacts concrete hsrcAt hcomp hAt hLower hServ hRunFn hAlign hBytes hSel hAsm hAligned0
        hPatched hPiece program.core (fun _ => none) hCalNone (fun _ _ _ c hc => by cases hc)
        (fun _ _ _ _ => rfl) hExt
      have hCoreNone : Link.RealisesCore macosLink program.env (program.placementAt addr).code addr
          (macosLink.stackNeed (program.placementAt addr) fn.allocated) none fn.core.sig
          (Core.Fn.meaning program.coreCtx fn.core) :=
        macos_core_realises macos_sys_eq_linux hCC (calleesRealise_of_within_none hCal)
      have hCoreSrc : Link.RealisesCore macosLink program.env (program.placementAt addr).code addr
          (macosLink.stackNeed (program.placementAt addr) fn.allocated) none srcFn.sig
          (program.core srcFn.name) := by
        refine macos_realisesCore_inlined hPrem hSrcMeaning ?_
        have hsigCore : fn.core.sig = srcFn.sig := by rw [hfnCoreEq]
        rw [hsigCore] at hCoreNone
        have hInlEq : Core.Fn.meaning program.coreCtx fn.core = Core.Fn.meaning program.coreCtx
            { srcFn with body := Inline.inlineExp (Inline.visible step.imports (step.module.fns.take index)) srcFn.body } := by
          rw [hfnCoreEq]
        exact hInlEq ▸ hCoreNone
      have hCanon := Link.realisesCore_canonical hSigOf hRep hCoreSrc
      have hNeed := Backend.SelTarget.RealisesWithin.mono_need macosTarget (hStackLe addr) hCanon
      intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
      change program.calls srcFn.name (macosLink.world entry) args linMem = some outcome at hmean
      rw [program.calls_of_noC hNoC] at hmean
      exact hNeed entry sp retAddr args linMem hidden outcome hcodeIn (hSiteHid ▸ hentryOk) hview hundef hmean
    | some n =>
      have hDeclBoundEq : decl.bound = some n := by
        rw [← hDeclMeta.2.2.1]; exact hCostCase
      simp only [Core.Decl.bound] at hDeclBoundEq
      split at hDeclBoundEq
      · rename_i hBndFlags
        cases hDeclBoundEq
        have hBndBool := (Bool.and_eq_true _ _).mp hBndFlags
        have hOwnCov := hcov.cost hBndBool.1 (List.isEmpty_iff.mp hBndBool.2)
        have hOwnBound : own.bound = some own.cost.const := by
          simp [Core.Decl.bound, hOwnCov.1, hOwnCov.2.1]
        obtain ⟨length, flatFn', calls, hLen, hLow', found, hCallsOk, hLe⟩ :=
          Driver.declare_bound hdeclOk hOwnBound
        have hFlatEq : flatFn' = flatFn := Except.ok.inj (hLow'.symm.trans hLower)
        rw [hFlatEq] at hLe
        have hCoreBound : Link.RealisesCoreAt macosLink program.env (program.placementAt addr).code addr
            (macosLink.stackNeed (program.placementAt addr) fn.allocated) (fun _ => some own.cost.const)
            srcFn.sig (program.core srcFn.name) := by
          refine hRealisesCharged found hLen hCallsOk (fun _ => own.cost.const) (fun vals => ?_)
          have hwEq : A64.macosToolchain.width = .w64 := rfl
          rw [hwEq] at hLe
          refine Nat.le_trans ?_ hLe
          simp only [Link.machineBound]
          have hTickLe := Lower.tickBoundAt_le .w64 fn.core flatFn vals
          have hMul : ((Lower.tickBoundAt .w64 fn.core flatFn vals + 1) * ((Lin.tickSpan fn.allocated.code).getD 0) + 1) * (2 * length) ≤
              ((Lower.tickBound .w64 fn.core flatFn + 1) * ((Lin.tickSpan fn.allocated.code).getD 0) + 1) * (2 * length) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hTickLe 1)) 1)
          have hPer := Nat.mul_le_mul_left calls.perTick hTickLe
          omega
        have hCoreN : Link.RealisesCore macosLink program.env (program.placementAt addr).code addr
            (macosLink.stackNeed (program.placementAt addr) fn.allocated) (some decl.cost.const)
            srcFn.sig (program.core srcFn.name) :=
          Link.FnBuild.RealisesCoreAt.mono_cost (fun _ b' hb' => ⟨own.cost.const, rfl, by cases hb'; exact hOwnCov.2.2⟩) hCoreBound
        have hCanon := Link.realisesCore_canonical hSigOf hRep hCoreN
        have hNeed := Backend.SelTarget.RealisesWithin.mono_need macosTarget (hStackLe addr) hCanon
        intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
        change program.calls srcFn.name (macosLink.world entry) args linMem = some outcome at hmean
        rw [program.calls_of_noC hNoC] at hmean
        exact hNeed entry sp retAddr args linMem hidden outcome hcodeIn (hSiteHid ▸ hentryOk) hview hundef hmean
      · cases hDeclBoundEq
  · -- sized
    intro b hB addr haddr allowed n hAllowedLe
    have hEq : addr = addr0 := Option.some.inj (haddr.symm.trans hSymAddrSrc)
    subst hEq
    have hDeclSzEq : decl.sizeCost = some b := by
      rw [← hDeclMeta.2.2.2]; exact hB
    obtain ⟨b', hOwnSz, hb'Le⟩ := hcov.sized b hDeclSzEq
    obtain ⟨length, flatFn', calls, hLen, hLow', found, hCallsOk, hLe⟩ :=
      Driver.declare_sized hdeclOk hOwnSz
    have hFlatEq : flatFn' = flatFn := Except.ok.inj (hLow'.symm.trans hLower)
    rw [hFlatEq] at hLe
    have hCoreSz : Link.RealisesCoreAt macosLink program.env (program.placementAt addr).code addr
        (macosLink.stackNeed (program.placementAt addr) fn.allocated)
        (fun vals => some (b'.eval (vals.map Core.Val.size)))
        srcFn.sig (program.core srcFn.name) :=
      hRealisesCharged found hLen hCallsOk (fun vals => b'.eval (vals.map Core.Val.size)) hLe
    have hCoreRestr : Link.RealisesCore macosLink program.env (program.placementAt addr).code addr
        (macosLink.stackNeed (program.placementAt addr) fn.allocated) (some n)
        srcFn.sig ((program.core srcFn.name).restrict allowed) := by
      refine Link.RealisesCoreAt.narrow ?_ hCoreSz
      intro vals world r _ hcall
      obtain ⟨hOrig, hAny⟩ := Core.FnMeaning.restrict_some hcall
      refine ⟨hOrig, fun _ hn => ?_⟩
      cases hn
      obtain ⟨bounds, hbMem, hWithin⟩ := List.any_eq_true.mp hAny
      obtain ⟨m, hmEval, hmLe⟩ := hAllowedLe bounds hbMem
      have hSizeLe := Core.SizeLin.eval_le_evalWithin hWithin hmEval
      exact ⟨_, rfl, Nat.le_trans (hb'Le _) (Nat.le_trans hSizeLe hmLe)⟩
    have hRepR : Link.MeaningRepresentable srcFn.sig ((program.core srcFn.name).restrict allowed) := by
      intro call hcallSig hcallOk world r hrestr
      exact hRep call hcallSig hcallOk world r (Core.FnMeaning.restrict_some hrestr).1
    have hCanon := Link.realisesCore_canonical (core := fun _ => (program.core srcFn.name).restrict allowed)
      hSigOf hRepR hCoreRestr
    have hNeed := Backend.SelTarget.RealisesWithin.mono_need macosTarget (hStackLe addr) hCanon
    have hSiteHid : (program.site addr srcFn.name).hiddenResult = Lower.Convention.hiddenOf .w64 srcFn.sig := by
      change program.hiddenResult srcFn.name = Lower.Convention.hiddenOf .w64 srcFn.sig
      rw [Link.ProgramCode.hiddenResult, hDeclMeta.1, hDeclSigEq, Option.any_some]
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    exact hNeed entry sp retAddr args linMem hidden outcome hcodeIn (hSiteHid ▸ hentryOk) hview hundef hmean

private theorem macos_steps_realise {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (hnoCUser : ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr, addr < 2 ^ 64 → m.link.symbolAddr sym = some addr → macosTarget.cCall (run.env macosLink) addr = none)
    (himpNoC : ∀ imp ∈ run.loaded.imports,
      macosTarget.cCall (run.env macosLink) imp.entry = none)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    {steps : List Link.CompileStep} (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hstepsMean : Link.StepsMean .w64 run.meaning steps)
    (hNotDeclOfCImp : ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports →
      sym ∉ Link.declaredSymbols run.units)
    (hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, objects[pos]? = some step.unit.object)
    (hExtCFn : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∀ {parts : Driver.UnitParts A64.macosToolchain},
        Driver.compileUnitParts A64.macosToolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body →
          (macosProgram run m).CFn sym sig) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep), steps[stepIdx]? = some step →
      ∀ (index : Nat) (srcFn : Core.Fn),
        step.module.fns[index]? = some srcFn →
        srcFn.params.isEmpty = true →
        (macosProgram run m).Realises srcFn.name := by
  intro stepIdx
  induction stepIdx using Nat.strongRecOn with
  | ind stepIdx ihStep =>
    intro step hstepAt
    have hafter : step.After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
      have hcompStep := hcompiles.compile stepIdx step hstepAt
      simpa only [← hunitsEq] using hcompStep
    obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
    intro index
    induction index using Nat.strongRecOn with
    | ind index ihFn =>
      intro srcFn hsrcAt hplain
      have concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true :=
        Link.StepFacts.concrete stepFacts (List.mem_of_getElem? hsrcAt) hplain
      refine macos_fn_realises m huserSym hnoCUser himpNoC nodup hunitsEq hcompiles hstepsMean
        hNotDeclOfCImp hObjAt hExtCFn hstepAt stepFacts concrete hsrcAt ?_
      intro sym hsym
      rcases hsym with hEarly | ⟨decl, hdeclKnown, hdeclName, hdeclGen⟩
      · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        have hkLt : k < step.module.fns.length := by simp at hk; omega
        have hkLtIdx : k < index := by simp at hk; omega
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem hkLt]
          congr 1
          simpa [List.getElem_take] using hgk
        exact ihFn k hkLtIdx g hsrcK (concrete g (List.mem_of_getElem? hsrcK))
      · have hexp : decl ∈ CompiledUnit.exports ((steps.take stepIdx).map (·.unit)) :=
          hafter.imports decl hdeclKnown
        simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hexp
        obtain ⟨u, ⟨s, hsTake, rfl⟩, hdu⟩ := hexp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsTake
        have hjLtIdx : j < stepIdx := by
          simp only [List.length_take] at hj
          omega
        have hjLt : j < steps.length := by
          simp only [List.length_take] at hj
          omega
        have hsAt : steps[j]? = some ((steps.take stepIdx)[j]) := by
          rw [List.getElem_take]
          exact List.getElem?_eq_getElem hjLt
        have hafterJ : (steps.take stepIdx)[j].After A64.macosToolchain ((steps.take j).map (·.unit)) := by
          have hcompJ := hcompiles.compile j _ hsAt
          simpa only [← hunitsEq] using hcompJ
        obtain ⟨_, sFacts⟩ := hafterJ.compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hdeclGen
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h
          exact h.symm
        rw [← hdeclName, ← hfName]
        exact ihStep j hjLtIdx _ hsAt posDecl f hfAt hfPlain

/-! ## Linking and building `ReactorCode` on macOS -/

/-- Every machine step on a macOS environment backed by Linux syscall semantics emits only valid
trace events. -/
theorem macos_stepsAddEvent {oracle : Oracle} {loaded : Loader.Loaded} {entries : List CEntry} :
    macosLink.StepsAddEvent ((A64.machEnv oracle loaded).withC entries, loaded.imports) :=
  fun _ _ h => macosStep_events (@macos_sys_eq_linux oracle loaded entries) h

/-- A call of a C entry in `macosLink` executes `cCallMeaning` against the machine's oracle, so
it realises Core's extern call. -/
theorem macos_ccall : Link.Pending.CCall.Statement macosLink :=
  Link.Pending.CCall.of_table (fun env => env.1.cEntryAt)
    (fun _ _ _ _ made => made) fun _ _ => rfl

/-- Facts extracted from a successful `Link.linkUnits` on `A64.macosToolchain`. -/
structure MacosLinked (units : List CompiledUnit) (entry : Link.ProgramEntry)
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
  linked : ObjectFormat.macho.link built.objects
      { entry := "_start", cSymbols := built.cSymbols } = .ok built.image
  /-- the executable bytes are Mach-O's writeExecutable of `built.image` -/
  executable : built.executable = ObjectFormat.macho.writeExecutable built.image
  /-- the code's stack is the reactor's frame plus the larger of `init`'s and `step`'s stacks -/
  codeStack : built.codeStack = A64.reactorStack (entry.root.size .w64) + max init.stack step.stack
  /-- a stack bound equals `built.codeStack` -/
  stackBound : ∀ bound, built.stackBound = some bound → bound = built.codeStack
  /-- a step bound rounds up the maximum cost of `init` and `step` with the reactor steps -/
  stepBound : ∀ bound, built.stepBound = some bound →
    init.bounded = true ∧ step.bounded = true ∧
    init.cost.terms = [] ∧ step.cost.terms = [] ∧
    bound = Driver.powerOfTwoAbove
      (max ((A64.reactorSteps (entry.root.size .w64)).1 + init.cost.const)
           ((A64.reactorSteps (entry.root.size .w64)).2 + step.cost.const))
  /-- no declared unit symbol aliases any C import symbol under Mach-O symbol resolution -/
  cApart : Link.cApart units (Link.symbolAddress
    (A64.macosToolchain.objectFormat.resolveInputs built.objects
      { entry := "_start", cSymbols := built.cSymbols }).1
    (A64.macosToolchain.objectFormat.resolveInputs built.objects
      { entry := "_start", cSymbols := built.cSymbols }).2) = true

/-- Unpack `Link.linkUnits A64.macosToolchain units entry cSymbols = .ok built`. -/
theorem linkUnits_macos {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Link.Build}
    (links : Link.linkUnits A64.macosToolchain units entry cSymbols = .ok built) :
    Nonempty (MacosLinked units entry built) := by
  unfold Link.linkUnits at links
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw] at links
  split at links
  · cases links
  · split at links
    · cases links
    · cases hInitFind : Core.Decl.find? (CompiledUnit.exports units) entry.init with
      | none => simp [hInitFind] at links
      | some init =>
        simp only [hInitFind] at links
        by_cases hInitOk : init.sig = entry.reactorSig ∧ init.generic = none
        · simp only [ite_eq_left hInitOk] at links
          cases hStepFind : Core.Decl.find? (CompiledUnit.exports units) entry.step with
          | none => simp [hStepFind] at links
          | some step =>
            simp only [hStepFind] at links
            by_cases hStepOk : step.sig = entry.reactorSig ∧ step.generic = none
            · simp only [ite_eq_left hStepOk] at links
              have hOsNone : A64.macosToolchain.os.serviceCalls.isNone = false := rfl
              simp only [hOsNone, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at links
              have hWidth64 : A64.macosToolchain.width = .w64 := rfl
              rw [hWidth64] at links
              cases hStub : A64.macosToolchain.entryStub ⟨entry.init, entry.step, entry.root.size .w64⟩ with
              | error e => simp [hStub] at links
              | ok stub =>
                simp only [hStub] at links
                have hObjFmt : A64.macosToolchain.objectFormat = ObjectFormat.macho := rfl
                have hEntSym : A64.macosToolchain.entrySymbol = "_start" := rfl
                rw [hObjFmt, hEntSym] at links
                cases hImg : ObjectFormat.macho.link (units.map (·.object) ++ [stub])
                    { entry := "_start", cSymbols := cSymbols } with
                | error e => simp [hImg] at links
                | ok img =>
                  simp only [hImg] at links
                  by_cases hApart : (Link.cApart units (Link.symbolAddress
                      (ObjectFormat.macho.resolveInputs (units.map (·.object) ++ [stub])
                        { entry := "_start", cSymbols := cSymbols }).1
                      (ObjectFormat.macho.resolveInputs (units.map (·.object) ++ [stub])
                        { entry := "_start", cSymbols := cSymbols }).2) &&
                      Link.osApart A64.macosToolchain units (Link.symbolAddress
                      (ObjectFormat.macho.resolveInputs (units.map (·.object) ++ [stub])
                        { entry := "_start", cSymbols := cSymbols }).1
                      (ObjectFormat.macho.resolveInputs (units.map (·.object) ++ [stub])
                        { entry := "_start", cSymbols := cSymbols }).2)) = true
                  · simp only [ite_eq_left hApart, Except.ok.injEq] at links
                    subst links
                    refine ⟨⟨init, step, stub, hInitFind, hStepFind, hInitOk.1, hStepOk.1,
                      hInitOk.2, hStepOk.2, hStub, rfl, hImg, rfl, rfl,
                      fun bound hb => ?_, fun bound hb => ?_, ((Bool.and_eq_true _ _).mp hApart).1⟩⟩
                    · dsimp only at hb
                      by_cases hBnd : (init.bounded && step.bounded) = true
                      · simp only [ite_eq_left hBnd, Option.some.injEq] at hb
                        exact hb.symm
                      · simp [hBnd] at hb
                    · dsimp only at hb
                      by_cases hBC : ((init.bounded && step.bounded) &&
                          (init.cost.terms.isEmpty && step.cost.terms.isEmpty)) = true
                      · simp only [ite_eq_left hBC, Option.some.injEq] at hb
                        have hb1 := (Bool.and_eq_true _ _).mp hBC
                        have hb2 := (Bool.and_eq_true _ _).mp hb1.1
                        have hb3 := (Bool.and_eq_true _ _).mp hb1.2
                        exact ⟨hb2.1, hb2.2, List.isEmpty_iff.mp hb3.1,
                          List.isEmpty_iff.mp hb3.2, hb.symm⟩
                      · simp [hBC] at hb
                  · simp [hApart] at links
            · simp only [ite_eq_right hStepOk] at links
              cases links
        · simp only [ite_eq_right hInitOk] at links
          cases links

private theorem a64Link_assemble_eq : A64.link.assemble = A64.assemble := rfl
private theorem a64Link_textLayout_eq : A64.link.textLayout = A64.textLayout := rfl
private theorem macosLink_stubStack_eq : macosLink.stubStack = A64.reactorStack := rfl
private theorem macosLink_stubSteps_eq : macosLink.stubSteps = A64.reactorSteps := rfl
private theorem macosLink_assemble_eq : macosLink.assemble = A64.assemble := rfl
private theorem macosLink_reactorInstrs_eq : macosLink.reactorInstrs = A64.reactorInstrs := rfl
private theorem macosLink_codeAlign_eq : macosLink.codeAlign = 4 := rfl
private theorem macosLink_patch_eq : macosLink.patch = Backend.patchedBytes := rfl

private theorem macos_entryStub_ok {stubSpec : ReactorStub} {stub : Obj.Object}
    (h : A64.macosToolchain.entryStub stubSpec = .ok stub) :
    Backend.roundUp16 stubSpec.rootBytes ≤ A64.frameReach ∧
      ∃ asm, A64.assemble (A64.reactorInstrs stubSpec) = .ok asm ∧
        Backend.placeObject A64.textLayout [("_start", asm)] [stubSpec.init, stubSpec.step] = .ok stub := by
  change A64.link.toolchain.entryStub stubSpec = .ok stub at h
  dsimp only [Link.LinkTarget.toolchain] at h
  by_cases hfits : Backend.roundUp16 stubSpec.rootBytes ≤ A64.frameReach
  · have hrf : (!A64.link.rootFits stubSpec) = false := by
      change (!decide (Backend.roundUp16 stubSpec.rootBytes ≤ A64.frameReach)) = false
      simp [hfits]
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at h
    cases hasm : A64.assemble (A64.reactorInstrs stubSpec) with
    | error e => simp [hasm] at h
    | ok asm =>
      simp only [hasm] at h
      exact ⟨hfits, asm, rfl, h⟩
  · have hrf : (!A64.link.rootFits stubSpec) = true := by
      change (!decide (Backend.roundUp16 stubSpec.rootBytes ≤ A64.frameReach)) = true
      simp [hfits]
    simp [hrf, Bind.bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h

private theorem steps_plain_userSym {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    {steps : List Link.CompileStep} (hunitsEq : run.units = steps.map (·.unit))
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, objects[pos]? = some step.unit.object) :
    ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr := by
  intro decl hdecl hgen
  rw [hunitsEq] at hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨u, ⟨step, hstepMem, rfl⟩, hdu⟩ := hdecl
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter : steps[stepIdx].After A64.macosToolchain ((steps.take stepIdx).map (·.unit)) := by
    have hc := hcompiles.compile stepIdx steps[stepIdx] hstepAt
    simpa only [← hunitsEq] using hc
  obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨src, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  obtain ⟨fn, _, _, hcomp, _, _, _⟩ := stepFacts.declared posDecl src hsrcAt hsrcPlain
  have hcoreFacts := Driver.compiledFn_facts hcomp
  have hallocMem := List.mem_of_find?_eq_some hcoreFacts.allocated
  have hallocName : fn.allocated.name = src.name := by
    simpa [beq_iff_eq] using List.find?_some hcoreFacts.allocated
  have hdeclName : decl.name = src.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simpa [hdeclAt, hsrcAt] using h
  have hEmit : A64.link.toolchain.emit parts.allocated = .ok parts.object :=
    stepFacts.facts.emitted
  obtain ⟨instrs, asm, _, hAsm, pfn, hpfnName, hpfnAsm, hpfnPlaced⟩ :=
    Link.emitModule_fn A64.link_facts hEmit hallocMem
  obtain ⟨pos, hpos⟩ := hObjAt hstepAt
  rw [stepFacts.object] at hpos
  have hrelocs : ∀ r ∈ pfn.asm.relocs,
      r.kind ≠ .abs64 ∧ r.offset + Linker.fieldWidth r.kind ≤ pfn.asm.bytes.length := by
    rw [hpfnAsm]
    exact A64.link_facts.relocs instrs asm hAsm
  obtain ⟨addr, _, hsymAddr, _, habove, -⟩ := m.fn_placed_user hpos hpfnPlaced hrelocs
  have hpfnDeclName : pfn.name = decl.name := by
    rw [hpfnName, hallocName, hdeclName]
  rw [hpfnDeclName] at hsymAddr
  exact ⟨addr, hsymAddr, habove⟩

/-- Extract `Loader.StackPlaced 0 run.config run.loaded` from `HeadlineRun.Assumptions A64.macos run`. -/
theorem macos_stackPlaced_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    Loader.StackPlaced 0 run.config run.loaded := by
  have hLinks : Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
      .ok run.built := assumptions.links
  obtain ⟨ml⟩ := linkUnits_macos hLinks
  have hLoadsRaw : ObjectFormat.macho.load run.config run.built.executable = .ok run.loaded :=
    assumptions.loads
  have hloads : ObjectFormat.macho.load run.config (ObjectFormat.macho.writeExecutable run.built.image) =
      .ok run.loaded := ml.executable ▸ hLoadsRaw
  exact (Classical.choice (macosLoadedLink_of rfl ml.linked hloads)).stackPlaced

private theorem macos_stub_placed {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    {stub : Obj.Object}
    (hStubOk : A64.macosToolchain.entryStub ⟨run.entry.init, run.entry.step, run.entry.root.size .w64⟩ = .ok stub)
    (hStubAt : objects[run.units.length]? = some stub)
    (hEntOpt : opts.entry = "_start") :
    ∃ asm bytes,
      A64.assemble (A64.reactorInstrs run.stub) = .ok asm ∧
      run.loaded.entry % 4 = 0 ∧
      Backend.patchedBytes ((macosProgram run m).placementAt run.loaded.entry) asm = some bytes ∧
      { base := run.loaded.entry, bytes := bytes } ∈ (macosProgram run m).code ∧
      Backend.SelTarget.codeAddr ((macosProgram run m).placementAt run.loaded.entry) asm 0 =
        BitVec.ofNat 64 run.loaded.entry := by
  obtain ⟨_, asm, hasm, hplace⟩ := macos_entryStub_ok hStubOk
  have hStartPlace : ∃ instrs, A64.link.assemble instrs = .ok asm :=
    ⟨A64.reactorInstrs run.stub, by rw [a64Link_assemble_eq]; exact hasm⟩
  have hPlace' : Backend.placeObject A64.link.textLayout [("_start", asm)] [run.entry.init, run.entry.step] = .ok stub := by
    rw [a64Link_textLayout_eq]; exact hplace
  obtain ⟨startFn, hStartName, hStartAsm, hStartPlaced⟩ :=
    Link.placeObject_fn_of A64.link_facts hPlace'
      (fun item hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hStartPlace)
      (List.mem_singleton_self _)
  have hStubAt : objects[run.units.length]? = some stub := hStubAt
  have hStartRelocs : ∀ r ∈ startFn.asm.relocs,
      r.kind ≠ .abs64 ∧ r.offset + Linker.fieldWidth r.kind ≤ startFn.asm.bytes.length := by
    rw [hStartAsm]
    exact A64.link_facts.relocs (A64.reactorInstrs run.stub) asm (by rw [a64Link_assemble_eq]; exact hasm)
  obtain ⟨startAddr, stubBytes, hStartSym, hStartAlign, _, _, hStartPatched, hStartPiece⟩ :=
    m.fn_placed_user hStubAt hStartPlaced hStartRelocs
  rw [hStartName] at hStartSym
  have hStartAddrEq : startAddr = run.loaded.entry := by
    have he := m.entry_symbolAddr
    rw [hEntOpt] at he
    exact Option.some.inj (hStartSym.symm.trans he)
  subst hStartAddrEq
  refine ⟨asm, stubBytes, hasm, Nat.dvd_iff_mod_eq_zero.mp hStartAlign, ?_, hStartPiece, ?_⟩
  · rw [← hStartAsm]
    exact hStartPatched ((macosProgram run m).placementAt run.loaded.entry) rfl rfl
  · simp only [Backend.SelTarget.codeAddr]
    have hOff : asm.offsets.getD 0 0 = 0 :=
      A64.link_facts.offset_zero (A64.reactorInstrs run.stub) asm (by rw [a64Link_assemble_eq]; exact hasm)
    rw [hOff]
    rfl

private theorem macos_stub_placed_at {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    {stub : Obj.Object}
    (hstub : A64.macosToolchain.entryStub run.stub = .ok stub)
    {pos : Nat} (hStubAt : objects[pos]? = some stub)
    (hEntOpt : opts.entry = "_start") :
    ∃ asm stubBytes,
      A64.assemble (A64.reactorInstrs run.stub) = .ok asm ∧
      run.loaded.entry % A64.target.codeAlign = 0 ∧
      A64.target.patch ((macosProgram run m).placementAt run.loaded.entry) asm = some stubBytes ∧
      ⟨run.loaded.entry, stubBytes⟩ ∈ m.userCode ∧
      Backend.SelTarget.codeAddr ((macosProgram run m).placementAt run.loaded.entry) asm 0 =
        BitVec.ofNat 64 run.loaded.entry := by
  obtain ⟨_, asm, hasm, hplace⟩ := macos_entryStub_ok hstub
  have hStartPlace : ∃ instrs, A64.link.assemble instrs = .ok asm :=
    ⟨A64.reactorInstrs run.stub, by rw [a64Link_assemble_eq]; exact hasm⟩
  have hPlace' :
      Backend.placeObject A64.link.textLayout [("_start", asm)] [run.entry.init, run.entry.step] =
        .ok stub := by
    rw [a64Link_textLayout_eq]; exact hplace
  obtain ⟨startFn, hStartName, hStartAsm, hStartPlaced⟩ :=
    Link.placeObject_fn_of A64.link_facts hPlace'
      (fun item hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hStartPlace)
      (List.mem_singleton_self _)
  have hStartRelocs : ∀ r ∈ startFn.asm.relocs,
      r.kind ≠ .abs64 ∧ r.offset + Linker.fieldWidth r.kind ≤ startFn.asm.bytes.length := by
    rw [hStartAsm]
    exact A64.link_facts.relocs (A64.reactorInstrs run.stub) asm
      (by rw [a64Link_assemble_eq]; exact hasm)
  obtain ⟨startAddr, stubBytes, hStartSym, hStartAlign, _, _, hStartPatched, hStartPiece⟩ :=
    m.fn_placed_user hStubAt hStartPlaced hStartRelocs
  rw [hStartName] at hStartSym
  have hStartAddrEq : startAddr = run.loaded.entry := by
    have he := m.entry_symbolAddr
    rw [hEntOpt] at he
    exact Option.some.inj (hStartSym.symm.trans he)
  subst hStartAddrEq
  refine ⟨asm, stubBytes, hasm, Nat.dvd_iff_mod_eq_zero.mp hStartAlign, ?_, hStartPiece, ?_⟩
  · rw [← hStartAsm]
    exact hStartPatched ((macosProgram run m).placementAt run.loaded.entry) rfl rfl
  · simp only [Backend.SelTarget.codeAddr]
    have hOff : asm.offsets.getD 0 0 = 0 :=
      A64.link_facts.offset_zero (A64.reactorInstrs run.stub) asm
        (by rw [a64Link_assemble_eq]; exact hasm)
    rw [hOff]
    rfl

private theorem macos_entryCode_of {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (hAllRealise : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      (macosProgram run m).Realises decl.name)
    {decl : Core.Decl} (stubSteps : Nat)
    (hfind : Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl)
    (hsig : decl.sig = run.entry.reactorSig)
    (hgen : decl.generic = none)
    (hBndStack : ∀ bound, run.built.stackBound = some bound →
      macosLink.stubStack run.rootBytes + decl.stack ≤ bound)
    (hBndStep : ∀ bound, run.built.stepBound = some bound →
      decl.bounded = true ∧ decl.cost.terms = [] ∧ stubSteps + decl.cost.const ≤ bound)
    (hFitsStack : macosLink.stubStack run.rootBytes + decl.stack ≤ run.config.stackSize) :
    ∃ callee : Link.Callee,
      callee.sym = decl.name ∧
      Link.EntryCode macosLink run ((macosProgram run m).placementAt run.loaded.entry) stubSteps callee := by
  have hdeclMem := List.mem_of_find?_eq_some hfind
  obtain ⟨addr, haddr, _⟩ := huserSym decl hdeclMem hgen
  have hRealSym := hAllRealise decl hdeclMem hgen
  have hDecls := macosProgram_decls_eq m nodup hdeclMem
  let program := macosProgram run m
  let placement := program.placementAt run.loaded.entry
  let callee : Link.Callee :=
    { sym := decl.name
      addr := addr
      need := decl.stack
      cost := decl.bound
      meaning := run.meaning run.oracle decl.name }
  refine ⟨callee, rfl, ?_⟩
  refine ⟨rfl, haddr, ?_, Nat.zero_le _, hFitsStack, hBndStack, ?_, hRealSym.noC addr haddr⟩
  · have hSigOf : program.sigs decl.name = some run.entry.reactorSig := hDecls.1.trans (congrArg some hsig)
    have hRep : Link.MeaningRepresentable run.entry.reactorSig (program.core decl.name) :=
      TypeSound.MeaningFits.representable (hRealSym.typed run.entry.reactorSig hSigOf)
    have hSiteHid : (program.site addr decl.name).hiddenResult =
        Lower.Convention.hiddenOf .w64 run.entry.reactorSig := by
      change program.hiddenResult decl.name = Lower.Convention.hiddenOf .w64 run.entry.reactorSig
      rw [Link.ProgramCode.hiddenResult, hSigOf, Option.any_some]
    have hCanon := Link.canonical_realisesCore (L := macosLink) (site := program.site addr decl.name)
      (cost := callee.cost) hSigOf hRep hSiteHid hRealSym.appends (by
        have hCodeAt := hRealSym.code addr haddr
        unfold Link.ProgramCode.canonical at hCodeAt
        rw [program.calls_of_noC hRealSym.noC] at hCodeAt
        have hCostEq : callee.cost = program.symbolCost decl.name := hDecls.2.2.1.symm
        rw [hCostEq]
        exact hCodeAt)
    have hSiteCodeEq : (program.site addr decl.name).code = placement.code := rfl
    have hSiteNeedEq : (program.site addr decl.name).need = callee.need := by
      change program.symbolStack decl.name = decl.stack
      exact hDecls.2.1
    have hSiteEnvEq : (program.site addr decl.name).env = run.env macosLink := rfl
    have hSiteAddrEq : (program.site addr decl.name).addr = addr := rfl
    rw [hSiteCodeEq, hSiteNeedEq, hSiteEnvEq, hSiteAddrEq] at hCanon
    exact hCanon
  · intro bound hb
    obtain ⟨hBnd, hTerms, hLe⟩ := hBndStep bound hb
    refine ⟨decl.cost.const, ?_, hLe⟩
    simp [callee, Core.Decl.bound, hBnd, List.isEmpty_iff.mpr hTerms]

private theorem macos_allRealise_of {run : Link.HeadlineRun}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    {steps : List Link.CompileStep}
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hstepsMean : Link.StepsMean .w64 run.meaning steps)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, objects[pos]? = some step.unit.object)
    (hnoCUser : ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr, addr < 2 ^ 64 → m.link.symbolAddr sym = some addr →
        macosTarget.cCall (run.env macosLink) addr = none)
    (himpNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none)
    (hNotDeclOfCImp : ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports →
      sym ∉ Link.declaredSymbols run.units)
    (hExtCFn : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∀ {parts : Driver.UnitParts A64.macosToolchain},
        Driver.compileUnitParts A64.macosToolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body →
          (macosProgram run m).CFn sym sig) :
    (∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr) ∧
    (∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      (macosProgram run m).Realises decl.name) := by
  have hunitsEq : run.units = steps.map (·.unit) := hcompiles.units
  have huserSym := steps_plain_userSym m hunitsEq hcompiles hObjAt
  have hStepRealise := macos_steps_realise m huserSym hnoCUser himpNoC nodup hunitsEq hcompiles
    hstepsMean hNotDeclOfCImp hObjAt hExtCFn
  refine ⟨huserSym, fun decl hdeclMem hgen => ?_⟩
  have hd' := hdeclMem
  rw [hunitsEq] at hd'
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hd'
  obtain ⟨u, ⟨s, hsMem, rfl⟩, hdu⟩ := hd'
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hsMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  have hafter := hcompiles.compile stepIdx steps[stepIdx] hstepAt
  have hafter' := by simpa only [← hunitsEq] using hafter
  obtain ⟨parts, stepFacts⟩ := hafter'.compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  have hnameEq : srcFn.name = decl.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h
    exact h.symm
  rw [← hnameEq]
  exact hStepRealise stepIdx steps[stepIdx] hstepAt posDecl srcFn hsrcAt hsrcPlain

private theorem macos_entryCodes_of {run : Link.HeadlineRun} {lUnits : List CompiledUnit}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink objects opts image run.config run.loaded)
    (ml : MacosLinked lUnits run.entry run.built)
    (nodup : (Link.declaredSymbols run.units).Nodup)
    (hInitDecl : Core.Decl.find? (CompiledUnit.exports run.units) ml.init.name = some ml.init)
    (hStepDecl : Core.Decl.find? (CompiledUnit.exports run.units) ml.step.name = some ml.step)
    (hInitName : ml.init.name = run.entry.init) (hStepName : ml.step.name = run.entry.step)
    (hStackFits : run.built.codeStack ≤ run.config.stackSize)
    (huserSym : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr)
    (hAllRealise : ∀ (decl : Decl), decl ∈ CompiledUnit.exports run.units → decl.generic = none →
      (macosProgram run m).Realises decl.name) :
    ∃ initCallee stepCallee,
      initCallee.sym = run.entry.init ∧
      stepCallee.sym = run.entry.step ∧
      Link.EntryCode macosLink run ((macosProgram run m).placementAt run.loaded.entry)
        (macosLink.stubSteps run.rootBytes).1 initCallee ∧
      Link.EntryCode macosLink run ((macosProgram run m).placementAt run.loaded.entry)
        (macosLink.stubSteps run.rootBytes).2 stepCallee := by
  have hCodeStackEq :
      run.built.codeStack = macosLink.stubStack run.rootBytes + max ml.init.stack ml.step.stack := by
    rw [macosLink_stubStack_eq]
    exact ml.codeStack
  have hStackFits' :
      macosLink.stubStack run.rootBytes + max ml.init.stack ml.step.stack ≤ run.config.stackSize := by
    rwa [← hCodeStackEq]
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ := macos_entryCode_of m nodup huserSym hAllRealise
    (macosLink.stubSteps run.rootBytes).1 hInitDecl ml.initSig ml.initPlain
    (fun bound hb => by
      rw [ml.stackBound bound hb, hCodeStackEq]; exact Nat.add_le_add_left (Nat.le_max_left _ _) _)
    (fun bound hb => by
      obtain ⟨hb1, _, ht1, _, hbe⟩ := ml.stepBound bound hb
      refine ⟨hb1, ht1, ?_⟩
      rw [hbe, macosLink_stubSteps_eq]
      exact Nat.le_trans (Nat.le_max_left _ _) (Link.le_powerOfTwoAbove _))
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left ml.init.stack ml.step.stack) _) hStackFits')
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ := macos_entryCode_of m nodup huserSym hAllRealise
    (macosLink.stubSteps run.rootBytes).2 hStepDecl ml.stepSig ml.stepPlain
    (fun bound hb => by
      rw [ml.stackBound bound hb, hCodeStackEq]; exact Nat.add_le_add_left (Nat.le_max_right _ _) _)
    (fun bound hb => by
      obtain ⟨_, hb2, _, ht2, hbe⟩ := ml.stepBound bound hb
      refine ⟨hb2, ht2, ?_⟩
      rw [hbe, macosLink_stubSteps_eq]
      exact Nat.le_trans (Nat.le_max_right _ _) (Link.le_powerOfTwoAbove _))
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right ml.init.stack ml.step.stack) _) hStackFits')
  exact ⟨initCallee, stepCallee, hInitCalSym.trans hInitName, hStepCalSym.trans hStepName,
    hInitCode, hStepCode⟩

/-- Build `Link.ReactorCode macosLink run` from `HeadlineRun.Assumptions A64.macos run` when there
are no C units, C symbols, or C entries. -/
theorem macos_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (hNoCUnits : run.cUnits = []) (hNoCSyms : run.cSymbols = []) (hNoEntries : run.entries = []) :
    Nonempty (Link.ReactorCode macosLink run) := by
  have hLinks : Link.linkUnits A64.macosToolchain run.units run.entry = .ok run.built := by
    have hL : Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
        .ok run.built := assumptions.links
    rwa [hNoCUnits, hNoCSyms, List.nil_append] at hL
  obtain ⟨ml⟩ := linkUnits_macos hLinks
  have hLoadsRaw : ObjectFormat.macho.load run.config run.built.executable = .ok run.loaded :=
    assumptions.loads
  have hloads : ObjectFormat.macho.load run.config (ObjectFormat.macho.writeExecutable run.built.image) =
      .ok run.loaded := ml.executable ▸ hLoadsRaw
  have m := Classical.choice (macosLoadedLink_of rfl ml.linked hloads)
  have hStubAt : run.built.objects[run.units.length]? = some ml.stub := by
    rw [ml.objects, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨asm, stubBytes, hasm, hAlignedStart, hPatchedStart, hPieceStart, hStartAt⟩ :=
    macos_stub_placed m ml.stubOk hStubAt rfl
  have hCompilesRaw : Link.Separate A64.macosToolchain run.meaning run.units := assumptions.compiles
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps hCompilesRaw
  have nodup : (Link.declaredSymbols run.units).Nodup :=
    (Link.linkUnits_symbols hLinks).1
  have hstepsMean := hmeanOfNodup nodup
  have hunitsEq : run.units = steps.map (·.unit) := hcompiles.units
  have hStepsNoC : ∀ s ∈ steps, s.unit.cImports = [] :=
    Link.Steps.noC hcompiles hLinks
  have hNotDeclOfCImp : ∀ s ∈ steps, ∀ sym, sym ∈ s.unit.cImports →
      sym ∉ Link.declaredSymbols run.units := by
    intro s hs sym hmem
    rw [hStepsNoC s hs] at hmem
    cases hmem
  have hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object := by
    intro stepIdx step hstepAt
    refine ⟨stepIdx, ?_⟩
    have hlt : stepIdx < run.units.length := by
      rw [hunitsEq, List.length_map]
      exact (List.getElem?_eq_some_iff.mp hstepAt).1
    rw [ml.objects, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_map, hunitsEq, List.getElem?_map, hstepAt]
    rfl
  have hWithCNil : (A64.machEnv run.oracle run.loaded).withC [] = A64.machEnv run.oracle run.loaded :=
    A64.link_facts.withC_nil run.oracle run.loaded
  have hNoCAt : ∀ addr, macosTarget.cCall (run.env macosLink) addr = none := by
    intro addr
    have hEnvEq : run.env macosLink = (A64.machEnv run.oracle run.loaded, run.loaded.imports) := by
      change ((A64.machEnv run.oracle run.loaded).withC run.entries, run.loaded.imports) = _
      rw [hNoEntries, hWithCNil]
    rw [hEnvEq]
    exact A64.link_facts.loadEnv_noC run.oracle run.loaded addr
  have hnoCUser : ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr, addr < 2 ^ 64 → m.link.symbolAddr sym = some addr →
        macosTarget.cCall (run.env macosLink) addr = none :=
    fun _ _ _ _ _ => hNoCAt _
  have himpNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none :=
    fun imp _ => hNoCAt imp.entry
  have hExtCFn : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∀ {parts : Driver.UnitParts A64.macosToolchain},
        Driver.compileUnitParts A64.macosToolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body →
          (macosProgram run m).CFn sym sig := by
    intro stepIdx step hstepAt parts hpartsOk fn hfnMem sym sig hsite
    have hstepMem := List.mem_of_getElem? hstepAt
    have hafter := hcompiles.compile stepIdx step hstepAt
    have hafter' := by simpa only [← hunitsEq] using hafter
    obtain ⟨parts', stepFacts⟩ := hafter'.compiles.facts
    have hpEq : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
    subst hpEq
    have hmemC : sym ∈ step.unit.cImports := by
      rw [stepFacts.cImports, Driver.cImports, List.mem_flatMap]
      exact ⟨fn, hfnMem, List.mem_map.mpr ⟨(sym, sig), hsite, rfl⟩⟩
    rw [hStepsNoC step hstepMem] at hmemC
    cases hmemC
  obtain ⟨huserSym, hAllRealise⟩ := macos_allRealise_of m hcompiles hstepsMean nodup hObjAt
    hnoCUser himpNoC hNotDeclOfCImp hExtCFn
  have hCodeIn : macosLink.CodeIn (run.env macosLink) run.loaded.memory
      ((macosProgram run m).placementAt run.loaded.entry).code := by
    have hEnvEq : run.env macosLink = (A64.machEnv run.oracle run.loaded, run.loaded.imports) := by
      change ((A64.machEnv run.oracle run.loaded).withC run.entries, run.loaded.imports) = _
      rw [hNoEntries, hWithCNil]
    rw [hEnvEq]
    exact m.userCode_in (A64.link_facts.loadEnv_executable run.oracle run.loaded)
  have hInitName : ml.init.name = run.entry.init := by
    simpa [beq_iff_eq] using List.find?_some ml.initFound
  have hStepName : ml.step.name = run.entry.step := by
    simpa [beq_iff_eq] using List.find?_some ml.stepFound
  have hInitFind' : Core.Decl.find? (CompiledUnit.exports run.units) ml.init.name = some ml.init := by
    rw [hInitName]; exact ml.initFound
  have hStepFind' : Core.Decl.find? (CompiledUnit.exports run.units) ml.step.name = some ml.step := by
    rw [hStepName]; exact ml.stepFound
  obtain ⟨initCallee, stepCallee, hInitCal, hStepCal, hInitCode, hStepCode⟩ :=
    macos_entryCodes_of m ml nodup hInitFind' hStepFind' hInitName hStepName assumptions.stackFits
      huserSym hAllRealise
  refine ⟨Link.ReactorCode.mk ((macosProgram run m).placementAt run.loaded.entry) asm stubBytes
    initCallee stepCallee ?_ ?_ ?_ hPieceStart hStartAt hCodeIn
    hInitCal hStepCal hInitCode hStepCode⟩
  · rw [macosLink_assemble_eq, macosLink_reactorInstrs_eq]; exact hasm
  · rw [macosLink_codeAlign_eq]; exact hAlignedStart
  · rw [macosLink_patch_eq]; exact hPatchedStart

/-- Build `Link.ReactorCode macosLink run` for programs that call C functions, using `CallSites`,
`Link.cEntries`, `Build.cAddress_apart`, and `Build.cAddress_osApart`. -/
theorem macos_reactorCode_of_table {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    {calls : List (String × Core.Sig)}
    (sites : ∀ steps, Link.Steps A64.macosToolchain run.units steps →
      Link.CallSites A64.macosToolchain steps calls)
    (table : Link.cEntries (run.built.cAddress A64.macosToolchain run.config) calls = .ok run.entries) :
    Nonempty (Link.ReactorCode macosLink run) := by
  have hLinks : Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
      .ok run.built := assumptions.links
  obtain ⟨ml⟩ := linkUnits_macos hLinks
  have hloads : ObjectFormat.macho.load run.config (ObjectFormat.macho.writeExecutable run.built.image) =
      .ok run.loaded := ml.executable ▸ assumptions.loads
  have hCSymEq : run.built.cSymbols = run.cSymbols := (Link.linkUnits_apart hLinks).1
  obtain ⟨m⟩ := macosLoadedLink_of (opts := { entry := "_start", cSymbols := run.built.cSymbols }) rfl
    ml.linked hloads
  have hStubAt : run.built.objects[run.cUnits.length + run.units.length]? = some ml.stub := by
    rw [ml.objects, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨asm, stubBytes, hasm, hAlignedStart, hPatchedStart, hPieceStart, hStartAt⟩ :=
    macos_stub_placed_at m ml.stubOk hStubAt rfl
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps assumptions.compiles
  have hExportsEq : CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
    simp only [CompiledUnit.exports, List.flatMap_append]
    have hNil : (run.cUnits.flatMap fun c => c.interface.exports) = [] :=
      List.flatMap_eq_nil_iff.mpr fun c hc => assumptions.cDeclare c hc
    rw [hNil, List.nil_append]
  have hDeclEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units := by
    simp only [Link.declaredSymbols, hExportsEq]
  have nodupAll : (Link.declaredSymbols (run.cUnits ++ run.units)).Nodup :=
    (Link.linkUnits_symbols hLinks).1
  have nodup : (Link.declaredSymbols run.units).Nodup := hDeclEq ▸ nodupAll
  have hstepsMean := hmeanOfNodup nodup
  have hunitsEq : run.units = steps.map (·.unit) := hcompiles.units
  have hObjAt : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object := by
    intro stepIdx step hstepAt
    refine ⟨run.cUnits.length + stepIdx, ?_⟩
    have hlt : stepIdx < run.units.length := by
      rw [hunitsEq, List.length_map]
      exact (List.getElem?_eq_some_iff.mp hstepAt).1
    rw [ml.objects, List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_append_right (by simp)]
    simp only [Nat.add_sub_cancel_left]
    rw [hunitsEq, List.getElem?_map, hstepAt]
    rfl
  have facts := Link.cEntries_facts table
  have hImported : ∀ site ∈ calls, ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports := by
    intro site member
    obtain ⟨step, stepMember, parts, partsOk, fn, fnMember, siteMember⟩ :=
      ((sites steps hcompiles) site).mp member
    obtain ⟨index, found⟩ := List.getElem?_of_mem stepMember
    obtain ⟨parts', stepFacts⟩ := (hcompiles.compile index step found).compiles.facts
    obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans partsOk)
    refine ⟨step.unit, List.mem_append_right _ ?_,
      Driver.cImports_externs stepFacts.cImports fnMember
        (List.mem_map_of_mem (f := Prod.fst) siteMember)⟩
    rw [hunitsEq]
    exact List.mem_map_of_mem stepMember
  have hSymAddrEq : ∀ s, run.built.cAddress A64.macosToolchain run.config s = m.link.symbolAddr s :=
    fun s => m.symbolAddr_eq_cAddress rfl rfl rfl s
  have hnoCUser : ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr, addr < 2 ^ 64 → m.link.symbolAddr sym = some addr →
        macosTarget.cCall (run.env macosLink) addr = none := by
    intro sym hdecl addr hbelow haddr
    have hcNone : ((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt addr = none := by
      refine Backend.MachEnv.cEntryAt_withC_none (A64.machEnv run.oracle run.loaded) hbelow
        fun entry hmem heq => ?_
      obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
      obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
      exact Link.Build.cAddress_apart hLinks run.config sym (hDeclEq ▸ hdecl) unit unitMem site.1
        isImport addr (by rw [hSymAddrEq]; exact haddr) (heq ▸ siteAddr)
    simp [macosTarget, A64.target, Link.HeadlineRun.env, hcNone]
  have himpNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none := by
    intro imp himp
    have hSvc : imp.symbol ∈ Link.serviceSymbols A64.macosToolchain := by
      obtain ⟨hLen, hEach, -⟩ := m.imports_bounds
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
      have hi4 : i < 4 := by omega
      have hSymEq := (hEach i hi4 hi).1
      rw [hSymEq]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [Link.serviceSymbols, A64.macosToolchain, Os.macos, MachO.libSystemImports]
    have hImp64 : imp.entry < 2 ^ 64 := by
      obtain ⟨hLen, hEach, hTop47⟩ := m.imports_bounds
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
      have hi4 : i < 4 := by omega
      have hUpper := (hEach i hi4 hi).2.2.2
      have hpow : 2 ^ 47 < 2 ^ 64 := by decide
      omega
    have hcNone : ((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt imp.entry = none := by
      refine Backend.MachEnv.cEntryAt_withC_none (A64.machEnv run.oracle run.loaded) hImp64
        fun entry hmem heq => ?_
      obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
      obtain ⟨unit, unitMem, isImport⟩ := hImported site siteMem
      exact Link.Build.cAddress_osApart hLinks run.config imp.symbol hSvc unit unitMem site.1
        isImport imp.entry (by rw [hSymAddrEq]; exact m.import_symbolAddr himp) (heq ▸ siteAddr)
    simp [macosTarget, A64.target, Link.HeadlineRun.env, hcNone]
  have hNotDeclOfCImp : ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports →
      sym ∉ Link.declaredSymbols run.units := by
    intro step hstepMem sym hImp
    have hc := (Link.Steps.cDefined hcompiles hLinks step hstepMem sym hImp).1
    rwa [hDeclEq] at hc
  have hExtCFn : ∀ {stepIdx : Nat} {step : Link.CompileStep}, steps[stepIdx]? = some step →
      ∀ {parts : Driver.UnitParts A64.macosToolchain},
        Driver.compileUnitParts A64.macosToolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body →
          (macosProgram run m).CFn sym sig := by
    intro stepIdx step hstepAt parts hpartsOk fn hfnMem sym sig hsite
    have called : (sym, sig) ∈ calls := ((sites steps hcompiles) (sym, sig)).mpr
      ⟨step, List.mem_of_getElem? hstepAt, parts, hpartsOk, fn, hfnMem, hsite⟩
    obtain ⟨entry, entryMem, addrIs, below, ofSig⟩ := facts.site (sym, sig) called
    have hEntryAt :
        ((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt entry.addr = some entry :=
      Backend.MachEnv.cEntryAt_withC_alone (A64.machEnv run.oracle run.loaded) entryMem
        (facts.unique entry entryMem) below
    have hSymE : (macosProgram run m).symbolAddr sym = some entry.addr := by
      change m.link.symbolAddr sym = some entry.addr
      rw [← hSymAddrEq]
      exact addrIs
    have hMade : ∀ addr, (macosProgram run m).symbolAddr sym = some addr →
        macosLink.cMade (macosProgram run m).env addr sym sig := by
      intro addr haddr
      have hSame : addr = entry.addr := Option.some.inj (haddr.symm.trans hSymE)
      subst hSame
      exact ⟨entry, hEntryAt, ofSig⟩
    have hEntry : ∃ meaning, (macosProgram run m).cMeaning sym = some meaning := by
      refine ⟨cCallMeaning run.oracle entry, ?_⟩
      have hOrac : (A64.machEnv run.oracle run.loaded).oracle = run.oracle :=
        A64.link_facts.loadEnv_oracle run.oracle run.loaded
      simp only [Link.ProgramCode.cMeaning, hSymE, Option.bind_some]
      change Option.map (cCallMeaning ((A64.machEnv run.oracle run.loaded).withC run.entries).oracle)
        (((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt entry.addr) =
        some (cCallMeaning run.oracle entry)
      rw [hEntryAt]
      exact congrArg some (congrArg (fun o => cCallMeaning o entry) hOrac)
    exact Link.ProgramCode.CFn.of_claim macos_ccall (macosProgram run m) hMade hEntry (Nat.zero_le _)
  obtain ⟨huserSym, hAllRealise⟩ := macos_allRealise_of m hcompiles hstepsMean nodup hObjAt
    hnoCUser himpNoC hNotDeclOfCImp hExtCFn
  have hCodeIn : macosLink.CodeIn (run.env macosLink) run.loaded.memory
      ((macosProgram run m).placementAt run.loaded.entry).code :=
    m.userCode_in (A64.link_facts.loadEnv_executable run.oracle run.loaded)
  have hInitFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.init = some ml.init := by
    rw [← hExportsEq]; exact ml.initFound
  have hStepFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.step = some ml.step := by
    rw [← hExportsEq]; exact ml.stepFound
  have hInitName : ml.init.name = run.entry.init := by
    simpa [beq_iff_eq] using List.find?_some hInitFound
  have hStepName : ml.step.name = run.entry.step := by
    simpa [beq_iff_eq] using List.find?_some hStepFound
  have hInitFind' : Core.Decl.find? (CompiledUnit.exports run.units) ml.init.name = some ml.init := by
    rw [hInitName]; exact hInitFound
  have hStepFind' : Core.Decl.find? (CompiledUnit.exports run.units) ml.step.name = some ml.step := by
    rw [hStepName]; exact hStepFound
  obtain ⟨initCallee, stepCallee, hInitCal, hStepCal, hInitCode, hStepCode⟩ :=
    macos_entryCodes_of m ml nodup hInitFind' hStepFind' hInitName hStepName assumptions.stackFits
      huserSym hAllRealise
  refine ⟨Link.ReactorCode.mk ((macosProgram run m).placementAt run.loaded.entry) asm stubBytes
    initCallee stepCallee ?_ ?_ ?_ hPieceStart hStartAt hCodeIn
    hInitCal hStepCal hInitCode hStepCode⟩
  · rw [macosLink_assemble_eq, macosLink_reactorInstrs_eq]; exact hasm
  · rw [macosLink_codeAlign_eq]; exact hAlignedStart
  · rw [macosLink_patch_eq]; exact hPatchedStart

/-! ## Reactor execution and the headline theorem on macOS -/

private theorem macosTarget_regs_eq (s : MachState) : macosTarget.regs s = s.regs := rfl
private theorem macosTarget_mem_eq (s : MachState) : macosTarget.mem s = s.mem := rfl
private theorem macosTarget_sp_eq : macosTarget.sp = .sp := rfl
private theorem macosTarget_fp_eq : macosTarget.fp = .x29 := rfl
private theorem macosTarget_retBytes_eq : macosTarget.retBytes = 0 := rfl
private theorem macosTarget_keptRegs_eq :
    macosTarget.keptRegs = [.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] := rfl
private theorem macosTarget_argRegs_false_eq :
    macosTarget.kit.conv.argRegs false = [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] := rfl
private theorem macosTarget_scratch_eq :
    macosTarget.kit.conv.scratch = [.x16, .x17] := rfl
private theorem mem_keptRegs_ne :
    ∀ r ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      r ≠ .sp ∧ r ≠ .x0 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
private theorem macosTarget_exec_addImm_x0_sp_zero (s : MachState) (rootAddr : Nat)
    (h : s.regs .sp = some (BitVec.ofNat 64 rootAddr)) :
    macosTarget.exec s (.addImm .x0 .sp 0) =
      some (s.setReg .x0 (BitVec.ofNat 64 rootAddr)) := by
  change A64.execBasic s s.pc (.addImm .x0 .sp 0) = _
  simp only [A64.execBasic, h, Bind.bind, Option.bind]
  change some { s.setReg .x0 (BitVec.ofNat 64 rootAddr + 0#64) with pc := s.pc } =
    some (s.setReg .x0 (BitVec.ofNat 64 rootAddr))
  rw [BitVec.add_zero]
  rfl
private theorem macosTarget_stepCode_jump (instrs : List macosTarget.Instr) (pc targetPc : Nat)
    (state : macosTarget.State) (l : Nat) (hget : (instrs : List Instr)[pc]? = some (.b l))
    (hlbl : macosTarget.labelIndex instrs l = some targetPc) :
    macosTarget.stepCode instrs pc state = some { pc := targetPc, state := state } := by
  unfold SelTarget.stepCode
  let bInstr : macosTarget.Instr := (Instr.b l : Instr)
  have hget' : instrs[pc]? = some bInstr := hget
  have hCtl : macosTarget.ctl bInstr = .jump l := rfl
  rw [hget']
  dsimp only
  rw [hCtl]
  dsimp only
  rw [hlbl]
  rfl
private theorem macosLink_mem_eq (s : macosLink.State) : macosLink.mem s = (s : MachState).mem := rfl
private theorem macosLink_exitStatus_eq (s : macosLink.State) :
    macosLink.exitStatus s = macosTarget.exitStatus s := rfl
private theorem macosLink_stepN_one (env : macosLink.Env) (s : macosLink.State) :
    macosLink.stepN env 1 s = macosTarget.step env s := by
  cases h : macosTarget.step env s <;> simp [Backend.SelTarget.stepN, h]
private theorem macosLink_regs_eq (s : MachState) : macosLink.regs s = s.regs := rfl
private theorem macosLink_sp_eq : macosLink.sp = .sp := rfl
private theorem macosLink_stepN_add (env : macosLink.Env) (a b : Nat) (s : macosLink.State) :
    macosLink.stepN env (a + b) s = (macosLink.stepN env a s).bind (macosLink.stepN env b) :=
  SelTarget.stepN_add macosLink.toSelTarget env a b s
private theorem macosLink_stepN_zero (env : macosLink.Env) (s : macosLink.State) :
    macosLink.stepN env 0 s = some s := rfl
private theorem macosLink_stepN_succ (env : macosLink.Env) (n : Nat) (s : macosLink.State) :
    macosLink.stepN env (n + 1) s = (macosStep env.1 env.2 s).bind (macosLink.stepN env n) := rfl

private theorem nonLabel_size_ne_zero : ∀ (instr : Instr),
    (∀ l, instr ≠ .label l) → A64.fixedAsm.size instr ≠ 0 := by
  intro instr h
  cases instr <;> simp [A64.fixedAsm, A64.instrLength]
  exact absurd rfl (h _)

/-- Each assembled instruction of `macosTarget` runs as `stepCode` in at most one `macosStep`. -/
theorem macos_codeStep {env : macosTarget.Env} {placement : Backend.Placement}
    {instrs : List Instr} {asm : Backend.AsmOut} {state : MachState} {pc : Nat}
    {next : macosTarget.CodeStep}
    (placed : macosTarget.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hpc : state.pc = SelTarget.codeAddr placement asm pc)
    (hstep : macosTarget.stepCode instrs pc state = some next) :
    macosTarget.RunsToIn env state
      (macosTarget.withPc next.state (SelTarget.codeAddr placement asm next.pc)) 1 := by
  obtain ⟨a64Placed, -, -, -, -⟩ := placed_toA64 placed
  have hstep' := stepCode_toA64 hstep
  obtain ⟨steps, hle, hran, hsp⟩ := A64.codeStep a64Placed hrun hpc hstep'
  cases steps with
  | zero =>
    exact ⟨0, Nat.zero_le _, hran, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain rfl : k = 0 := by omega
    unfold SelTarget.stepCode at hstep
    split at hstep
    · cases hstep
    · rename_i instr hget
      by_cases hl : ∃ l, instr = .label l
      · obtain ⟨l, rfl⟩ := hl
        have hStepEq : next = { pc := pc + 1, state := state } := by
          simpa [macosTarget, A64.target] using (Option.some.inj hstep).symm
        have hSucc := FixedAsm.codeAddr_succ (A64.placedFixed a64Placed).assembled hget placement
        have hSize0 : BitVec.ofNat 64 (A64.fixedAsm.size (.label l)) = 0 := rfl
        have hSucc' : SelTarget.codeAddr placement asm (pc + 1) = state.pc := by
          simpa [hSize0, ← hpc] using hSucc
        refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
        rw [hStepEq, hSucc']
        exact congrArg some (macos_laws.withPc_pc state)
      · have hne : A64.fixedAsm.size instr ≠ 0 :=
          nonLabel_size_ne_zero instr (fun l h => hl ⟨l, h⟩)
        have hStepEq := placed_pc_eq_step placed hget hne hpc
        refine ⟨1, Nat.le_refl _, ?_, fun m inner hm hreach => ?_⟩
        · simp only [SelTarget.stepN] at hran ⊢
          change Option.bind (macosStep env.1 env.2 state) some = _
          rw [hStepEq]
          exact hran
        · obtain rfl : m = 0 := by omega
          simp only [SelTarget.stepN] at hreach
          cases hreach
          rfl

/-- Each plain instruction of `macosTarget` takes at most one machine step. -/
theorem macos_oneStep : macosTarget.OneStep :=
  fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
    macos_codeStep placed hrun hpc (SelTarget.stepCode_plain hget plain ran)

/-- Calling a user function at a non-C symbol in `macosTarget` executes `A64.call_step` on `macosStep`. -/
theorem macos_call_step (env : macosTarget.Env) (placement : Backend.Placement)
    (instrs : List Instr) (asm : Backend.AsmOut) (state : MachState) (i : Nat)
    (sym : String) (callee : Nat) (sp : BitVec 64)
    (placed : macosTarget.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (macosTarget.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i) (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) (hnoC : macosTarget.cCall env callee = none)
    (hsp : state.regs macosTarget.sp = some sp) (halign : sp.toNat % 16 = 0)
    (hret : macosTarget.retBytes ≤ sp.toNat)
    (hwrit : state.mem.writable (sp.toNat - macosTarget.retBytes) macosTarget.retBytes = true)
    (hdef : ∀ a, macosTarget.undef state a = false) :
    ∃ next : MachState,
      macosTarget.step env state = some next ∧
        macosTarget.pc next = BitVec.ofNat 64 callee ∧
        macosTarget.regs next macosTarget.sp = some (sp - BitVec.ofNat 64 macosTarget.retBytes) ∧
        macosTarget.retAt next (SelTarget.codeAddr placement asm (i + 1)) ∧
        (∀ hiddenResult r, r ∈ macosTarget.kit.conv.argRegs hiddenResult ∨ r ∈ macosTarget.keptRegs →
          macosTarget.regs next r = macosTarget.regs state r) ∧
        (∀ a, Backend.inRange (sp.toNat - macosTarget.retBytes) macosTarget.retBytes a = false →
          (macosTarget.mem next).bytes a = (macosTarget.mem state).bytes a) ∧
        (macosTarget.mem next).regions = (macosTarget.mem state).regions ∧
        (∀ a, macosTarget.undef next a = false) ∧
        macosTarget.world next = macosTarget.world state ∧
        macosTarget.exitStatus next = none := by
  obtain ⟨a64Placed, -, -, -, -⟩ := placed_toA64 placed
  obtain ⟨next, hstep, hrest⟩ :=
    A64.call_step env.1 placement instrs asm state i sym callee sp a64Placed
      hget hpc hrun hsym hnoC hsp halign hret hwrit hdef
  have hStepEq : macosStep env.1 env.2 state = A64.step env.1 state :=
    placed_pc_eq_step placed hget (by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength]) hpc
  refine ⟨next, ?_, hrest⟩
  change macosStep env.1 env.2 state = some next
  rw [hStepEq]
  exact hstep

private theorem prologue_length_add_one (rootBytes : Nat) :
    (A64.prologue rootBytes).length + 1 = (A64.reactorSteps rootBytes).1 := by
  simp only [A64.prologue, A64.pushRecord, A64.zeroRoot_eq, A64.zeroStores, A64.reactorSteps,
    List.length_append, List.length_map, List.length_cons, List.length_nil, List.length_range]
  omega

private theorem roundUp16_ge (n : Nat) : n ≤ Backend.roundUp16 n := by
  unfold Backend.roundUp16
  omega

private theorem roundUp16_dvd_16 (n : Nat) : 16 ∣ Backend.roundUp16 n := by
  unfold Backend.roundUp16
  exact ⟨(n + 15) / 16, by omega⟩

private theorem frameHoldsRoot (rootBytes : Nat) : rootBytes ≤ A64.reactorStack rootBytes := by
  have h := roundUp16_ge rootBytes
  simp only [A64.reactorStack]
  omega

/-- Run the reactor's prologue on `macosTarget` from `start`, zeroing registers and the root on
the stack and setting `x0` to the root's address. -/
theorem macos_prologue_runs {env : macosTarget.Env} {placement : Backend.Placement}
    {asm : Backend.AsmOut} {stub : ReactorStub} {top stackLow : Nat} {start : MachState}
    (placed : macosTarget.Placed env placement (A64.reactorInstrs stub) asm start.mem)
    (hpc : start.pc = SelTarget.codeAddr placement asm 0) (hrun : start.exitStatus = none)
    (hsp : start.regs .sp = some (BitVec.ofNat 64 top))
    (halign : top % 16 = 0) (hlt : top < 2 ^ 63)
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
  let rootAddr := top - A64.reactorStack stub.rootBytes
  have hlt64 : top < 2 ^ 64 := by omega
  have hFrameLe : (A64.reactorFrame stub.rootBytes).stackBytes ≤ top := by
    rw [A64.reactorFrame_stackBytes]
    omega
  -- 1. Zero all general-purpose registers
  obtain ⟨regs1, hZeroRegs, hRegs1⟩ := A64.zeroRegs_runs A64.zeroedRegs start (by decide)
  let s1 : MachState :=
    { regs := regs1, pc := start.pc, flags := start.flags, mem := start.mem,
      world := start.world, exitStatus := start.exitStatus }
  have hSp1 : s1.regs .sp = some (BitVec.ofNat 64 top) := by
    simp only [s1, hRegs1, show ¬A64.Reg.sp ∈ A64.zeroedRegs from by decide, ↓reduceIte, hsp]
  have hSpInStart : macosTarget.SpIn rootAddr top start :=
    ⟨BitVec.ofNat 64 top, hsp, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, rootAddr]⟩
  have hSpIn1 : macosTarget.SpIn rootAddr top s1 :=
    ⟨BitVec.ofNat 64 top, hSp1, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, rootAddr]⟩
  have hRuns1 : macosTarget.RunsIn rootAddr top
      (List.map (fun r => Instr.movz r 0 0) A64.zeroedRegs) start s1 :=
    SelTarget.Straight.runsIn (lift_straight hZeroRegs) hSpInStart
  have hKept1 : ∀ r ∈ macosTarget.keptRegs, (s1.regs r).isSome = true := by
    intro r hr
    let r' : Reg := r
    have hr' : r' ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg) := by
      change r' ∈ macosTarget.keptRegs at hr
      rwa [macosTarget_keptRegs_eq] at hr
    have hNe : r' ≠ .sp := (mem_keptRegs_ne r' hr').1
    change (regs1 r').isSome = true
    rw [hRegs1]
    simp [A64.mem_zeroedRegs r' hNe]
  have hRet30 : macosTarget.retAt s1 (BitVec.ofNat 64 0) := by
    change s1.regs .x30 = some 0
    dsimp only [s1]
    rw [hRegs1]
    simp [A64.mem_zeroedRegs .x30 (by decide)]
  have hX0_1 : s1.regs .x0 = some 0 := by
    simp only [s1, hRegs1, A64.mem_zeroedRegs .x0 (by decide), ↓reduceIte]
  -- 2. Enter reactor frame
  have hWritFrame : (macosTarget.mem s1).writable
      (top - (A64.reactorFrame stub.rootBytes).stackBytes)
      (A64.reactorFrame stub.rootBytes).stackBytes = true := by
    change s1.mem.writable (top - (A64.reactorFrame stub.rootBytes).stackBytes)
      (A64.reactorFrame stub.rootBytes).stackBytes = true
    rw [A64.reactorFrame_stackBytes]
    exact SelTarget.writable_sub hwrit (by omega) (by omega)
  obtain ⟨s2Raw, hEnter2, hSp2, -, hReg2, hSome2, -, hRegMem2, -, hWorld2, hExit2⟩ :=
    macos_patterns.enter_runs (A64.reactorFrame stub.rootBytes) s1 top (BitVec.ofNat 64 0)
      (by change s1.regs .sp = some (BitVec.ofNat 64 (top - 0)); rw [Nat.sub_zero]; exact hSp1)
      hRet30 hlt64 hFrameLe halign hWritFrame (fun _ => rfl) hKept1
      (fun _ hr => by cases hr)
  let s2 : MachState := s2Raw
  have hEnter2' : macosTarget.RunsIn rootAddr top
      (A64.pushRecord ++ A64.moveSp true (Backend.roundUp16 stub.rootBytes)) s1 s2 := by
    change macosTarget.RunsIn (top - (A64.reactorFrame stub.rootBytes).stackBytes) top
      (A64.target.kit.enter (A64.reactorFrame stub.rootBytes)) s1 s2 at hEnter2
    rw [A64.reactorFrame_stackBytes, A64.enter_reactorFrame] at hEnter2
    exact hEnter2
  have hSp2' : s2.regs .sp = some (BitVec.ofNat 64 rootAddr) := by
    change s2.regs .sp = some (BitVec.ofNat 64 (top - (A64.reactorFrame stub.rootBytes).stackBytes)) at hSp2
    rw [A64.reactorFrame_stackBytes] at hSp2
    exact hSp2
  have hX0_2 : s2.regs .x0 = some 0 := by
    have h0 := hReg2 .x0
      (by rw [macosTarget_sp_eq]; intro h; cases h)
      (by rw [macosTarget_fp_eq]; intro h; cases h)
      (by rw [macosTarget_scratch_eq]; intro h; cases h with | tail _ h => cases h with | tail _ h => cases h)
    change s2.regs .x0 = s1.regs .x0 at h0
    exact h0.trans hX0_1
  -- 3. Zero the root bytes on the stack
  have hDvd16 : 16 ∣ A64.reactorStack stub.rootBytes := by
    obtain ⟨q, hq⟩ := roundUp16_dvd_16 stub.rootBytes
    refine ⟨1 + q, ?_⟩
    simp only [A64.reactorStack, hq]; omega
  have hRootAddrAlign : (BitVec.ofNat 64 rootAddr).toNat % 16 = 0 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]
    obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero halign
    obtain ⟨q2, hq2⟩ := hDvd16
    have hsub : top - A64.reactorStack stub.rootBytes = 16 * (q1 - q2) := by omega
    dsimp only [rootAddr]
    rw [hsub]; omega
  have hRootBounds : rootAddr ≤ (BitVec.ofNat 64 rootAddr).toNat ∧
      (BitVec.ofNat 64 rootAddr).toNat ≤ top := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]
    omega
  have hRegMem2' : s2.mem.regions = s1.mem.regions := hRegMem2
  have hStoresWrit : ∀ store ∈ A64.zeroStores stub.rootBytes,
      (BitVec.ofNat 64 rootAddr).toNat + store.2 + store.1.bytes < 2 ^ 64 ∧
      s2.mem.writable ((BitVec.ofNat 64 rootAddr).toNat + store.2) store.1.bytes = true := by
    intro store hs
    have hle := A64.zeroStores_le hs
    have hr := frameHoldsRoot stub.rootBytes
    have h2lt : (BitVec.ofNat 64 rootAddr).toNat = rootAddr := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]
    rw [h2lt]
    refine ⟨by omega, ?_⟩
    rw [(SelTarget.access_of_regions hRegMem2' _ _).2]
    exact SelTarget.writable_sub hwrit (by omega) (by omega)
  obtain ⟨mem3, hZeroStores3, hRegMem3, hZeroBytes3, -⟩ :=
    A64.zeroStores_runs (low := rootAddr) (high := top) hRootAddrAlign hRootBounds
      (A64.zeroStores stub.rootBytes) s2 hSp2' hX0_2 hStoresWrit
  let s3 : MachState :=
    { regs := s2.regs, pc := s2.pc, flags := s2.flags, mem := mem3,
      world := s2.world, exitStatus := s2.exitStatus }
  have hRuns3 : macosTarget.RunsIn rootAddr top (A64.zeroRoot stub.rootBytes) s2 s3 := by
    rw [A64.zeroRoot_eq]
    exact lift_runsIn hZeroStores3
  -- 4. Set `x0` to `sp` (`rootAddr`)
  let final : MachState := s3.setReg .x0 (BitVec.ofNat 64 rootAddr)
  have hSp3 : s3.regs .sp = some (BitVec.ofNat 64 rootAddr) := hSp2'
  have hSpIn3 : macosTarget.SpIn rootAddr top s3 :=
    ⟨BitVec.ofNat 64 rootAddr, hSp3, by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]; omega⟩
  have hSp4 : final.regs .sp = some (BitVec.ofNat 64 rootAddr) := by
    simp [final, MachState.setReg, hSp3]
  have hSpIn4 : macosTarget.SpIn rootAddr top final :=
    ⟨BitVec.ofNat 64 rootAddr, hSp4, by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]; omega⟩
  have hExec4 : macosTarget.exec s3 (Instr.addImm .x0 .sp 0) = some final :=
    macosTarget_exec_addImm_x0_sp_zero s3 rootAddr hSp3
  have hRuns4 : macosTarget.RunsIn rootAddr top [Instr.addImm .x0 .sp 0] s3 final :=
    SelTarget.RunsIn.cons (t := macosTarget) (Instr.addImm .x0 .sp 0) [] s3 final final hSpIn3 rfl hExec4
      (SelTarget.RunsIn.nil (t := macosTarget) final hSpIn4)
  -- Chain the whole prologue
  have hPrologueRuns : macosTarget.RunsIn rootAddr top (A64.prologue stub.rootBytes) start final := by
    rw [A64.prologue]
    let pZ : List macosTarget.Instr :=
      List.map (fun r => (Instr.movz r 0 0 : macosTarget.Instr)) A64.zeroedRegs
    let pRec : List macosTarget.Instr := A64.pushRecord
    let pMove : List macosTarget.Instr := A64.moveSp true (Backend.roundUp16 stub.rootBytes)
    let pRoot : List macosTarget.Instr := A64.zeroRoot stub.rootBytes
    let pAdd : List macosTarget.Instr := [Instr.addImm .x0 .sp 0]
    have h1 : macosTarget.RunsIn rootAddr top pZ start s1 := hRuns1
    have h2 : macosTarget.RunsIn rootAddr top (pRec ++ pMove) s1 s2 := hEnter2'
    have h3 : macosTarget.RunsIn rootAddr top pRoot s2 s3 := hRuns3
    have h4 : macosTarget.RunsIn rootAddr top pAdd s3 final := hRuns4
    have h12 := SelTarget.RunsIn.append h1 h2
    rw [← List.append_assoc] at h12
    exact SelTarget.RunsIn.append (SelTarget.RunsIn.append h12 h3) h4
  have hPiece : SelTarget.PieceAt (A64.reactorInstrs stub) (A64.prologue stub.rootBytes) 0 := by
    intro i hi
    rw [A64.reactorInstrs_eq, Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  obtain ⟨steps, hStepsLe, hStepN, hWithin⟩ :=
    SelTarget.RunsIn.machine_le macos_laws macos_oneStep hPrologueRuns hPiece placed hrun
  have hStartWithPc : macosTarget.withPc start (SelTarget.codeAddr placement asm 0) = start := by
    rw [← hpc]; exact macos_laws.withPc_pc start
  rw [hStartWithPc] at hStepN hWithin
  rw [Nat.zero_add] at hStepN
  let finalPc : MachState :=
    { final with pc := SelTarget.codeAddr placement asm (A64.prologue stub.rootBytes).length }
  have hStepNPc : macosTarget.stepN env steps start = some finalPc := hStepN
  refine ⟨steps, finalPc, hStepsLe, hStepNPc, rfl, ?_, hSp4, ?_, ?_, hWorld2, ?_, ?_, hWithin⟩
  · change final.exitStatus = none
    have hEx4 : macosTarget.exitStatus final = macosTarget.exitStatus s3 :=
      macos_laws.exec_exitStatus s3 (Instr.addImm .x0 .sp 0) final hExec4
    change final.exitStatus = s3.exitStatus at hEx4
    exact hEx4.trans (hExit2.trans hrun)
  · change final.regs .x0 = some (BitVec.ofNat 64 rootAddr)
    simp [final, MachState.setReg]
  · intro r hr
    let r' : Reg := r
    have hr' : r' ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg) := by
      change r' ∈ macosTarget.keptRegs at hr
      rwa [macosTarget_keptRegs_eq] at hr
    have hNe : r' ≠ .x0 := (mem_keptRegs_ne r' hr').2
    change (final.regs r').isSome = true
    simp only [final, MachState.setReg, hNe, ↓reduceIte]
    have hKept1' : ∀ r ∈ macosTarget.keptRegs, (s1.regs r).isSome = true := hKept1
    exact hSome2 r (hKept1' r hr)
  · change mem3.regions = start.mem.regions
    exact hRegMem3.trans hRegMem2'
  · change final.mem.readBytes (top - A64.reactorStack stub.rootBytes) stub.rootBytes =
      List.replicate stub.rootBytes 0
    have hRead : final.mem.readBytes (top - A64.reactorStack stub.rootBytes)
        (List.replicate stub.rootBytes (0 : UInt8)).length =
        List.replicate stub.rootBytes (0 : UInt8) :=
      Link.Memory.readBytes_eq_iff.mpr fun i hi => by
        simp only [List.length_replicate] at hi
        simp only [List.getElem_replicate]
        obtain ⟨store, hStoreMem, hLo, hHi⟩ := A64.zeroStores_cover hi
        have hStoreAt : store ∈ A64.zeroStores stub.rootBytes ∧
            (BitVec.ofNat 64 rootAddr).toNat + store.2 ≤ rootAddr + i ∧
            rootAddr + i < (BitVec.ofNat 64 rootAddr).toNat + store.2 + store.1.bytes := by
          refine ⟨hStoreMem, ?_, ?_⟩ <;>
            · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rootAddr < 2 ^ 64)]
              omega
        exact hZeroBytes3 (rootAddr + i) ⟨store, hStoreAt⟩
    simpa [List.length_replicate] using hRead

private theorem macos_placed {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) {mem : Memory}
    (hIn : macosLink.CodeIn (run.env macosLink) mem code.placement.code) :
    macosTarget.Placed (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm mem := by
  change macosLink.Placed (run.env macosLink) code.placement (macosLink.reactorInstrs run.stub)
    code.asm mem
  exact ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hIn⟩

private theorem macos_stub_le_stackSize {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    macosLink.stubStack run.rootBytes ≤ run.config.stackSize := by
  have hL : Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
      .ok run.built := assumptions.links
  obtain ⟨ml⟩ := linkUnits_macos hL
  have hCodeStackEq : run.built.codeStack =
      macosLink.stubStack run.rootBytes + max ml.init.stack ml.step.stack := by
    rw [macosLink_stubStack_eq]; exact ml.codeStack
  exact Nat.le_trans (Nat.le_add_right _ (max ml.init.stack ml.step.stack))
    (hCodeStackEq ▸ assumptions.stackFits)

private theorem macos_stackFits {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    Link.StackFits macosLink run := by
  have hSp := macos_stackPlaced_of assumptions
  have hSized := hSp.2.1
  have hStubLeFits := macos_stub_le_stackSize assumptions
  refine ⟨hSized, by have := hSp.2.2.1.1; change 8 ≤ run.config.stackTop - run.config.stackSize; omega,
    hSp.2.2.1.2, ?_, ?_⟩
  · change run.config.stackTop - run.config.stackSize ≤ run.config.stackTop - macosLink.stubStack run.rootBytes
    omega
  · change run.config.stackTop - macosLink.stubStack run.rootBytes + run.rootBytes ≤ run.config.stackTop
    have hHold : run.rootBytes ≤ macosLink.stubStack run.rootBytes := by
      rw [macosLink_stubStack_eq]; exact frameHoldsRoot run.rootBytes
    omega

private theorem macos_callee_ok {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {stubSteps : Nat} {callee : Link.Callee}
    (entry : Link.EntryCode macosLink run code.placement stubSteps callee) :
    Link.ReactorCode.Callee.Ok code callee := by
  have hSp := macos_stackPlaced_of assumptions
  have hRoot := Link.linkUnits_root assumptions.links
  obtain ⟨_, _, _, hConv⟩ := hRoot
  have hConv' : Lower.Convention.ofSig Core.Width.w64 run.entry.reactorSig =
      Except.ok Link.reactorConvention := hConv
  have hReaches : code.CallReaches callee :=
    ⟨entry.placed, entry.noC, entry.room, by
      change run.config.stackTop - run.config.stackSize + callee.need ≤
        run.config.stackTop - macosLink.stubStack run.rootBytes
      have := entry.fits
      have := hSp.2.1
      omega, by
      have := hSp.2.2.1.1
      change 8 ≤ run.config.stackTop - run.config.stackSize
      omega⟩
  exact ⟨hReaches, entry.realises, hConv'⟩

private theorem macos_call_entered {run : Link.HeadlineRun}
    (code : Link.ReactorCode macosLink run)
    (loads : Loader.StackPlaced 0 run.config run.loaded)
    {callee : Link.Callee} (reaches : code.CallReaches callee)
    {state : MachState} (inFrame : code.InFrame state)
    (x0Root : state.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink)))
    {i : Nat} (hget : (A64.reactorInstrs run.stub)[i]? = some (macosTarget.kit.call callee.sym))
    (hpc : state.pc = SelTarget.codeAddr code.placement code.asm i) :
    ∃ entry,
      macosTarget.step (run.env macosLink) state = some entry ∧
        code.Entered callee (SelTarget.codeAddr code.placement code.asm (i + 1)) entry ∧
        macosTarget.world entry = macosTarget.world state ∧
        (∀ a, run.rootAddr macosLink ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
        macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes) (run.rootAddr macosLink) entry := by
  have hPlaced := macos_placed code inFrame.code
  have hAlign : (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat % 16 = 0 := by
    have hDvd16 : 16 ∣ macosLink.stubStack run.rootBytes := by
      rw [macosLink_stubStack_eq]
      obtain ⟨q, hq⟩ := roundUp16_dvd_16 run.rootBytes
      exact ⟨1 + q, by simp [A64.reactorStack, hq]; omega⟩
    change (BitVec.ofNat 64 (run.config.stackTop - macosLink.stubStack run.rootBytes)).toNat % 16 = 0
    have hLt : run.config.stackTop - macosLink.stubStack run.rootBytes < 2 ^ 64 := by
      have := loads.2.2.1.2; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero loads.1
    obtain ⟨q2, hq2⟩ := hDvd16
    have : run.config.stackTop - macosLink.stubStack run.rootBytes = 16 * (q1 - q2) := by omega
    rw [this]; omega
  have hRetLe : macosTarget.retBytes ≤ (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat :=
    Nat.zero_le _
  have hWritRet : state.mem.writable
      ((BitVec.ofNat 64 (run.rootAddr macosLink)).toNat - macosTarget.retBytes) macosTarget.retBytes = true := by
    rw [macosTarget_retBytes_eq]
    rfl
  obtain ⟨entry, hStep, hPc, hSp, hRetAt, hKeptArgs, hMem, hRegions, hDef, hWorld, hRun⟩ :=
    macos_call_step (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm state i
      callee.sym callee.addr (BitVec.ofNat 64 (run.rootAddr macosLink)) hPlaced hget hpc inFrame.running
      reaches.placed reaches.noC inFrame.sp hAlign hRetLe hWritRet inFrame.defined
  have hSpEq : macosTarget.regs entry macosTarget.sp = some (run.entrySp macosLink) := hSp
  have hArg0Reg := macosTarget_argRegs_false_eq
  have hArgsAt : macosTarget.ArgsAt false entry (run.entrySp macosLink + BitVec.ofNat 64 macosTarget.retBytes)
      [BitVec.ofNat 64 (run.rootAddr macosLink)] := by
    refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
    · obtain rfl : k = 0 := by
        simp only [List.length_singleton] at hk2; omega
      have hGet0 : (macosTarget.kit.conv.argRegs false)[0]? = some .x0 := by
        rw [hArg0Reg]; rfl
      have hRegAt0 : (macosTarget.kit.conv.argRegs false)[0]'hk1 = .x0 :=
        Option.some.inj ((List.getElem?_eq_getElem hk1).symm.trans hGet0)
      rw [hRegAt0]
      have hX0In : (Reg.x0 : macosTarget.Reg) ∈ macosTarget.kit.conv.argRegs false := by
        change Reg.x0 ∈ ([.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] : List Reg)
        simp only [List.mem_cons, true_or]
      have hEqX0 := hKeptArgs false .x0 (.inl hX0In)
      change entry.regs .x0 = state.regs .x0 at hEqX0
      change entry.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))
      rw [hEqX0, x0Root]
    · have hLen : (macosTarget.kit.conv.argRegs false).length = 8 := by
        change ([.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] : List Reg).length = 8
        rfl
      rw [hLen] at hk2
      simp only [List.length_singleton] at hk1
      omega
  have hLtRoot : run.rootAddr macosLink < 2 ^ 64 := by
    have := loads.2.2.1.2
    have hLe : run.rootAddr macosLink ≤ run.config.stackTop := Nat.sub_le _ _
    omega
  have hSpNat : (run.entrySp macosLink).toNat = run.rootAddr macosLink := by
    change (BitVec.ofNat 64 (run.rootAddr macosLink) - 0#64).toNat = _
    rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLtRoot]
  have hRootNat : (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLtRoot]
  have hRegions' : entry.mem.regions = state.mem.regions := hRegions
  have hWritStack : entry.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions hRegions' _ _).2]
    exact inFrame.stack
  have hStackRoom : callee.need ≤ (run.entrySp macosLink).toNat ∧
      (macosTarget.mem entry).writable
        ((run.entrySp macosLink).toNat + macosTarget.retBytes - callee.need) callee.need = true := by
    have hFits := reaches.fits
    have hSized := loads.2.1
    have hLowDef : run.stackLow = run.config.stackTop - run.config.stackSize := rfl
    have hRootDef : run.rootAddr macosLink = run.config.stackTop - macosLink.stubStack run.rootBytes := rfl
    rw [hSpNat, macosTarget_retBytes_eq, Nat.add_zero]
    change callee.need ≤ run.rootAddr macosLink ∧
      entry.mem.writable (run.rootAddr macosLink - callee.need) callee.need = true
    refine ⟨by rw [hLowDef] at hFits; omega, ?_⟩
    rw [(SelTarget.access_of_regions hRegions' _ _).2]
    exact SelTarget.writable_sub inFrame.stack
      (by rw [hLowDef]; rw [hLowDef] at hFits; omega)
      (by
        rw [hLowDef] at hFits ⊢
        have hSub : run.rootAddr macosLink ≤ run.config.stackTop := by rw [hRootDef]; exact Nat.sub_le _ _
        omega)
  have hNoWrap : (run.entrySp macosLink).toNat + macosTarget.retBytes < 2 ^ 64 := by
    rw [hSpNat, macosTarget_retBytes_eq, Nat.add_zero]; exact hLtRoot
  have hEntryOk : macosTarget.EntryOk callee.addr false [BitVec.ofNat 64 (run.rootAddr macosLink)]
      (SelTarget.codeAddr code.placement code.asm (i + 1)) callee.need entry (run.entrySp macosLink) :=
    ⟨hPc, hRun, hSpEq, by rw [hSpNat, macosTarget_retBytes_eq, Nat.add_zero, ← hRootNat]; exact hAlign,
      hRetAt, hArgsAt,
      fun r hr => (by
        have hEq := hKeptArgs false r (.inr hr)
        rw [hEq]
        exact inFrame.kept r hr),
      hStackRoom, hNoWrap⟩
  let entryL : macosLink.State := entry
  let stateL : macosLink.State := state
  have hStepL : macosTarget.step (run.env macosLink) stateL = some entryL := hStep
  have hStep1L : macosLink.stepN (run.env macosLink) 1 stateL = some entryL := by
    rw [macosLink_stepN_one]; exact hStepL
  have hCodeIn : macosTarget.CodeIn (run.env macosLink) entryL.mem code.placement.code :=
    macosLink_codeKept 1 hStep1L inFrame.code
  have hBytesKept : ∀ a, run.rootAddr macosLink ≤ a → entry.mem.bytes a = state.mem.bytes a := by
    intro a ha
    have hM := hMem a (by simp [Backend.inRange, macosTarget_retBytes_eq])
    exact hM
  have hSpIn : macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes) (run.rootAddr macosLink) entry := by
    refine ⟨run.entrySp macosLink, hSpEq, ?_⟩
    rw [hSpNat, macosTarget_retBytes_eq, Nat.sub_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨entry, hStep, ⟨hEntryOk, hDef, hWritStack, hCodeIn⟩, hWorld, hBytesKept, hSpIn⟩

/-- The machine loop address right after `init` returns (`label 0`). -/
def macosLoopAddr {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)

/-- The return address after `step` (`b 0`). -/
def macosStepRet {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 4)

private theorem macos_addr_label {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
      macosLoopAddr code := by
  have hAsm : A64.assemble (A64.reactorInstrs run.stub) = .ok code.asm := by
    rw [← macosLink_assemble_eq, ← macosLink_reactorInstrs_eq]; exact code.assembled
  have hGet : (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 1]? = some (.label 0) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left]
  have hSucc := FixedAsm.codeAddr_succ hAsm hGet code.placement
  have hSz0 : BitVec.ofNat 64 (A64.fixedAsm.size (.label 0)) = 0 := rfl
  simpa [hSz0, Nat.add_assoc, macosLoopAddr] using hSucc

/-- Start-state obligations for `A64.macos` programs under `macosLink`. -/
theorem macos_start {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    Link.StartOk macosLink run := by
  have hSp := macos_stackPlaced_of assumptions
  refine ⟨rfl, rfl, ?_⟩
  change (if Reg.sp = Reg.sp then some (BitVec.ofNat 64 run.loaded.stackPointer) else none) =
    some (BitVec.ofNat 64 run.config.stackTop)
  simp [hSp.2.2.2.1]

/-- Execution of the reactor prologue and first call to `init` on `macosLink`. -/
theorem macos_initEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.init) :
    Link.InitEnters code (macosLoopAddr code) := by
  have hSp := macos_stackPlaced_of assumptions
  have hStart := macos_start assumptions
  have hFits := macos_stackFits assumptions
  have hPlaced := macos_placed code code.codeIn
  have hPc0 : (macosLink.start run.loaded).pc = SelTarget.codeAddr code.placement code.asm 0 :=
    code.start.symm
  have hTopLt : run.config.stackTop < 2 ^ 63 := by
    have := hSp.2.2.1.2; omega
  have hRoom : run.stackLow + A64.reactorStack run.rootBytes ≤ run.config.stackTop := by
    rw [← macosLink_stubStack_eq]
    have hStubLe := macos_stub_le_stackSize assumptions
    have hSized := hFits.sized
    change run.config.stackTop - run.config.stackSize + macosLink.stubStack run.rootBytes ≤
      run.config.stackTop
    omega
  have hWrit : (macosLink.start run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    change run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
      (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true
    have hEq : run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize := by
      have := hSp.2.1; omega
    rw [hEq]
    exact hSp.2.2.2.2
  let startState : MachState := A64.startState run.loaded
  have hPc0' : startState.pc = SelTarget.codeAddr code.placement code.asm 0 := hPc0
  have hStartRun : startState.exitStatus = none := hStart.running
  have hStartSp : startState.regs .sp = some (BitVec.ofNat 64 run.config.stackTop) := hStart.sp
  have hWrit' : startState.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := hWrit
  have hPlaced' : macosTarget.Placed (run.env macosLink) code.placement (A64.reactorInstrs run.stub)
      code.asm startState.mem := hPlaced
  obtain ⟨steps1, mid, hLe1, hStepN1, hPc1, hRun1, hSp1, hX01, hKept1, hWorld1, hReg1, hBytes1, hWithin1⟩ :=
    macos_prologue_runs hPlaced' hPc0' hStartRun hStartSp hSp.1 hTopLt hRoom hWrit'
  let midL : macosLink.State := mid
  have hStepN1L : macosLink.stepN (run.env macosLink) steps1 (macosLink.start run.loaded) = some midL := hStepN1
  have hMidCode : macosTarget.CodeIn (run.env macosLink) mid.mem code.placement.code :=
    macosLink_codeKept steps1 hStepN1L code.codeIn
  have hMidWrit : mid.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    change mid.mem.regions = startState.mem.regions at hReg1
    rw [(SelTarget.access_of_regions hReg1 _ _).2]; exact hWrit'
  have hSp1' : mid.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    rw [← macosLink_stubStack_eq] at hSp1
    exact hSp1
  have hX01' : mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    rw [← macosLink_stubStack_eq] at hX01
    exact hX01
  have hInFrame1 : code.InFrame mid :=
    ⟨hRun1, hSp1', hKept1, hMidWrit, fun _ => rfl, hMidCode⟩
  have hGetCall : (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length]? =
      some (macosTarget.kit.call code.init.sym) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, code.initSym]
    rfl
  obtain ⟨entry, hStepCall, hEntered, hWorldCall, hBytesKept, hSpInEntry⟩ :=
    macos_call_entered code hSp hReaches hInFrame1 hX01' hGetCall hPc1
  let entryL : macosLink.State := entry
  have hStepCallL : macosTarget.step (run.env macosLink) midL = some entryL := hStepCall
  have hStepN2 : macosLink.stepN (run.env macosLink) (steps1 + 1) (macosLink.start run.loaded) = some entryL := by
    rw [macosLink_stepN_add, hStepN1L, Option.bind_some, macosLink_stepN_one]
    exact hStepCallL
  have hW1 : macosLink.SpWithin (run.env macosLink) (macosLink.start run.loaded) steps1
      (run.rootAddr macosLink - macosLink.retBytes) run.config.stackTop := by
    intro k inner hk hreach
    have hSpI := hWithin1 k inner hk hreach
    rw [← macosLink_stubStack_eq] at hSpI
    exact hSpI.widen (Nat.sub_le _ _) (Nat.le_refl _)
  have hStepOneEq : macosLink.stepN (run.env macosLink) 1 midL = some entryL := by
    rw [macosLink_stepN_one]; exact hStepCallL
  have hWithinTotal : macosLink.SpWithin (run.env macosLink) (macosLink.start run.loaded) (steps1 + 1)
      (run.rootAddr macosLink - macosLink.retBytes) run.config.stackTop := by
    refine SelTarget.SpWithin.append hW1 hStepN1L (fun k inner hk hreach => ?_)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [macosLink_stepN_zero] at hreach
      obtain rfl := Option.some.inj hreach
      exact ⟨BitVec.ofNat 64 (run.rootAddr macosLink), hSp1', by
        have hLt : run.rootAddr macosLink < 2 ^ 64 := by
          change run.config.stackTop - macosLink.stubStack run.rootBytes < 2 ^ 64
          have := hSp.2.2.1.2; omega
        change _ ∧ (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat ≤ _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
        exact ⟨Nat.sub_le _ _, by change run.config.stackTop - macosLink.stubStack run.rootBytes ≤ _; omega⟩⟩
    · have hEqE : inner = entryL := Option.some.inj (hreach.symm.trans hStepOneEq)
      rw [hEqE]
      exact hSpInEntry.widen (Nat.le_refl _)
        (by change run.config.stackTop - macosLink.stubStack run.rootBytes ≤ _; omega)
  have hBytesEntry : entryL.mem.readBytes (run.rootAddr macosLink) run.rootBytes =
      List.replicate run.rootBytes 0 := by
    rw [Link.Memory.readBytes_congr fun i _ => hBytesKept (run.rootAddr macosLink + i) (by omega)]
    rw [← macosLink_stubStack_eq] at hBytes1
    exact hBytes1
  have hWorldInit : macosLink.world entryL = macosLink.world (macosLink.start run.loaded) := by
    change entry.world = startState.world
    change mid.world = startState.world at hWorld1
    change entry.world = mid.world at hWorldCall
    exact hWorldCall.trans hWorld1
  refine ⟨steps1 + 1, entryL, Nat.succ_pos _, ?_, hStepN2, hEntered, hWorldInit,
    hBytesEntry, hWithinTotal⟩
  · dsimp only [Link.HeadlineRun.stub] at hLe1
    rw [macosLink_stubSteps_eq, ← prologue_length_add_one]
    exact Nat.add_le_add_right hLe1 1

/-- Execution of the reactor loop preamble and call to `step` on `macosLink`. -/
theorem macos_stepEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.step) :
    Link.StepEnters code (macosLoopAddr code) (macosStepRet code) 1 := by
  intro state inFrame atLoop
  have hSp := macos_stackPlaced_of assumptions
  have hFits := macos_stackFits assumptions
  have hPlaced := macos_placed code inFrame.code
  have hPc2 : state.pc = SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) :=
    atLoop.trans (macos_addr_label code).symm
  let midRaw : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink))
  let mid : MachState :=
    { midRaw with pc := SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3) }
  have hGetAdd : (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 2]? =
      some (.addImm .x0 .sp 0) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left]
  have hSpState : (state : MachState).regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) :=
    inFrame.sp
  have hExecAdd : macosTarget.exec state (.addImm .x0 .sp 0) = some midRaw :=
    macosTarget_exec_addImm_x0_sp_zero state (run.rootAddr macosLink) hSpState
  obtain ⟨steps1, hLe1, hStepN1, hSpKeep1⟩ :=
    macos_oneStep (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm state
      ((A64.prologue run.rootBytes).length + 2) (.addImm .x0 .sp 0) midRaw
      hPlaced inFrame.running hPc2 hGetAdd rfl hExecAdd
  have hMidCode : macosTarget.CodeIn (run.env macosLink) mid.mem code.placement.code := inFrame.code
  have hMidSp : mid.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simpa [mid, midRaw, MachState.setReg] using hSpState
  have hMidX0 : mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simp [mid, midRaw, MachState.setReg]
  have hMidKept : ∀ r ∈ macosTarget.keptRegs, (mid.regs r).isSome = true := by
    intro r hr
    let r' : Reg := r
    have hr' : r' ∈ ([.x29, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg) := by
      change r' ∈ macosTarget.keptRegs at hr
      rwa [macosTarget_keptRegs_eq] at hr
    have hNe : r' ≠ .x0 := (mem_keptRegs_ne r' hr').2
    have hKept := inFrame.kept r hr
    change (state.regs r').isSome = true at hKept
    change (mid.regs r').isSome = true
    simpa [mid, midRaw, MachState.setReg, hNe] using hKept
  have hMidInFrame : code.InFrame mid :=
    ⟨inFrame.running, hMidSp, hMidKept, inFrame.stack, fun _ => rfl, hMidCode⟩
  have hGetStep : (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 3]? =
      some (macosTarget.kit.call code.step.sym) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _), code.stepSym]
    simp [Nat.add_sub_cancel_left]
    rfl
  obtain ⟨entry, hStepCall, hEntered, hWorldCall, hBytesKept, hSpInEntry⟩ :=
    macos_call_entered code hSp hReaches hMidInFrame hMidX0 hGetStep rfl
  let midL : macosLink.State := mid
  let entryL : macosLink.State := entry
  have hStepN1' : macosLink.stepN (run.env macosLink) steps1 state = some midL := hStepN1
  have hStepCallL : macosTarget.step (run.env macosLink) midL = some entryL := hStepCall
  have hStepN2 : macosLink.stepN (run.env macosLink) (steps1 + 1) state = some entryL := by
    rw [macosLink_stepN_add, hStepN1', Option.bind_some, macosLink_stepN_one]
    exact hStepCallL
  have hStubSnd : (macosLink.stubSteps run.rootBytes).2 = 3 := by
    rw [macosLink_stubSteps_eq]; rfl
  have hSpInState : macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes)
      (run.rootAddr macosLink) state := by
    refine ⟨BitVec.ofNat 64 (run.rootAddr macosLink), inFrame.sp, ?_⟩
    have hLt : run.rootAddr macosLink < 2 ^ 64 := by
      have := hFits.below; change run.config.stackTop - macosLink.stubStack run.rootBytes < 2 ^ 64; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  have hW1 : macosTarget.SpIn (run.rootAddr macosLink - macosTarget.retBytes)
      (run.rootAddr macosLink) (entry : macosTarget.State) := hSpInEntry
  have hStepEq : macosLink.stepN (run.env macosLink) (steps1 + 1) state = some entry := hStepN2
  have hWithin : macosLink.SpWithin (run.env macosLink) state (steps1 + 1)
      (run.rootAddr macosLink - macosLink.retBytes) (run.rootAddr macosLink) := by
    intro k inner hk hreach
    by_cases hLt : k < steps1
    · exact hSpInState.of_sp (hSpKeep1 k inner hLt hreach)
    · obtain hEq | hEq : k = steps1 ∨ k = steps1 + 1 := by omega
      · subst hEq
        have hm := Option.some.inj (hStepN1'.symm.trans hreach)
        subst hm
        exact hSpInState.of_sp (by
          change mid.regs .sp = (state : MachState).regs .sp
          rw [hMidSp, hSpState])
      · subst hEq
        have he := Option.some.inj (hStepEq.symm.trans hreach)
        subst he
        exact hW1
  refine ⟨steps1 + 1, entry, Nat.succ_pos _, by rw [hStubSnd]; omega, hStepN2, ?_, hWorldCall,
    hBytesKept, hWithin⟩
  simpa [macosStepRet, Nat.add_assoc] using hEntered

/-- Return jump back to the reactor loop top on `macosLink`. -/
theorem macos_stepReturns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) :
    Link.StepReturns code (macosStepRet code) (macosLoopAddr code) 1 := by
  intro state inFrame atRet
  have hFits := macos_stackFits assumptions
  have hPlaced := macos_placed code inFrame.code
  have hGetB : (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 4]? = some (.b 0) := by
    dsimp only [Link.HeadlineRun.stub]
    rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left]
  have hLbl : macosTarget.labelIndex (A64.reactorInstrs run.stub) 0 =
      some ((A64.prologue run.rootBytes).length + 1) := by
    rw [labelIndex_pt (A64.reactorInstrs run.stub) 0]
    exact A64.labelIndex_loop run.stub
  have hStepCode : macosTarget.stepCode (A64.reactorInstrs run.stub)
      ((A64.prologue run.rootBytes).length + 4) state =
      some { pc := (A64.prologue run.rootBytes).length + 1, state := state } :=
    macosTarget_stepCode_jump (A64.reactorInstrs run.stub) _ _ state 0 hGetB hLbl
  obtain ⟨steps, hLe, hStepN, hSpKeep⟩ :=
    macos_codeStep hPlaced inFrame.running atRet hStepCode
  let next : MachState := { (state : MachState) with pc := macosLoopAddr code }
  have hStepN' : macosLink.stepN (run.env macosLink) steps state = some next := hStepN
  have hNextInFrame : code.InFrame next :=
    ⟨inFrame.running, inFrame.sp, inFrame.kept, inFrame.stack, fun _ => rfl, inFrame.code⟩
  have hSpInState : macosTarget.SpIn (run.rootAddr macosLink) (run.rootAddr macosLink) state := by
    refine ⟨BitVec.ofNat 64 (run.rootAddr macosLink), inFrame.sp, ?_⟩
    have hLt : run.rootAddr macosLink < 2 ^ 64 := by
      have := hFits.below; change run.config.stackTop - macosLink.stubStack run.rootBytes < 2 ^ 64; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hWithin : macosLink.SpWithin (run.env macosLink) state steps
      (run.rootAddr macosLink) (run.rootAddr macosLink) := by
    intro k inner hk hreach
    by_cases hLt : k < steps
    · exact hSpInState.of_sp (hSpKeep k inner hLt hreach)
    · obtain rfl : k = steps := by omega
      have hn := Option.some.inj (hStepN'.symm.trans hreach)
      rw [← hn]
      exact hSpInState.of_sp rfl
  exact ⟨steps, next, hLe, hStepN', hNextInFrame, rfl, rfl, rfl, hWithin⟩

/-- A complete reactor runner specification for `A64.macos` over `macosLink`, mirroring
`Link.ReactorRun` for `HeadlineRun.Assumptions A64.macos`. -/
structure MacosReactorRun where
  /-- address in the reactor stub to which `init` returns and around which `step` loops -/
  loopAddr : {run : Link.HeadlineRun} → Link.ReactorCode macosLink run → BitVec 64
  /-- return address in the reactor stub for calls to `step` -/
  stepRet : {run : Link.HeadlineRun} → Link.ReactorCode macosLink run → BitVec 64
  /-- steps between `step` returning and the loop top (`b 0`) -/
  tailSteps : Nat → Nat
  /-- the reactor frame fits at least `rootBytes` bytes -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ macosLink.stubStack rootBytes
  /-- start-state facts -/
  start : ∀ {run : Link.HeadlineRun}, Link.HeadlineRun.Assumptions A64.macos run → Link.StartOk macosLink run
  /-- prologue + call to `init` -/
  initEnters : ∀ {run : Link.HeadlineRun}, Link.HeadlineRun.Assumptions A64.macos run →
    ∀ code : Link.ReactorCode macosLink run, code.CallReaches code.init → Link.InitEnters code (loopAddr code)
  /-- setup + call to `step` -/
  stepEnters : ∀ {run : Link.HeadlineRun}, Link.HeadlineRun.Assumptions A64.macos run →
    ∀ code : Link.ReactorCode macosLink run, code.CallReaches code.step →
      Link.StepEnters code (loopAddr code) (stepRet code) (tailSteps run.rootBytes)
  /-- return jump back to loop top -/
  stepReturns : ∀ {run : Link.HeadlineRun}, Link.HeadlineRun.Assumptions A64.macos run →
    ∀ code : Link.ReactorCode macosLink run,
      Link.StepReturns code (stepRet code) (loopAddr code) (tailSteps run.rootBytes)

/-- **The AArch64 macOS reactor runner**, proving that `A64.reactorInstrs` implements the reactor
loop on `A64.macosStep`. Referenced by `A64.macosToolchain.entryCode`. -/
def macosReactorRun : MacosReactorRun where
  loopAddr := macosLoopAddr
  stepRet := macosStepRet
  tailSteps := fun _ => 1
  frameHoldsRoot := fun rootBytes => by rw [macosLink_stubStack_eq]; exact frameHoldsRoot rootBytes
  start := macos_start
  initEnters := fun h => macos_initEnters h
  stepEnters := fun h => macos_stepEnters h
  stepReturns := fun h => macos_stepReturns h

private theorem macos_call_answers {run : Link.HeadlineRun}
    {code : Link.ReactorCode macosLink run} (fits : Link.StackFits macosLink run)
    {callee : Link.Callee} (calleeOk : Link.ReactorCode.Callee.Ok code callee)
    {ret : BitVec 64} {entry : MachState} (entered : code.Entered callee ret entry)
    {root : Core.Val} {bytes : List UInt8}
    (encoded : Core.Ty.encode .w64 run.entry.root root = some bytes)
    (held : entry.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes)
    {r : Core.CallResult} (called : callee.meaning [root] (macosLink.world entry) = some r) :
    ∃ steps final,
      macosLink.stepN (run.env macosLink) steps entry = some final ∧
        (∀ c, callee.cost = some c → steps ≤ c) ∧
        macosLink.SpWithin (run.env macosLink) entry steps
          (run.rootAddr macosLink - callee.need) (run.rootAddr macosLink) ∧
        code.CallEnds ret r final := by
  have hBytesLen : bytes.length = run.rootBytes :=
    (Core.Ty.encode_roundTrip .w64 run.entry.root root bytes encoded).1
  let linMem : Memory :=
    { bytes := entry.mem.bytes
      regions := [{ base := run.rootAddr macosLink, size := run.rootBytes, writable := true }] }
  have hView : Backend.MemView linMem entry.mem
      (fun a => false || Link.callStack macosLink (run.entrySp macosLink) callee.need a) := by
    refine ⟨fun _ _ => rfl, fun addr hRead => ?_, fun addr hWrit => ?_⟩
    · simp only [Memory.readable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
        List.any_cons, List.any_nil, Bool.or_false, linMem, Region.contains, Bool.and_eq_true,
        decide_eq_true_eq, Nat.add_zero] at hRead
      have hWritEntry : entry.mem.writable addr 1 = true :=
        SelTarget.writable_sub entered.stack (by have := fits.frame; omega)
          (by have := fits.root; omega)
      have hReadEntry : entry.mem.readable addr 1 = true := by
        simp only [Memory.writable, Memory.readable, List.range_one, List.all_cons, List.all_nil,
          Bool.and_true, List.any_eq_true, Bool.and_eq_true] at hWritEntry ⊢
        obtain ⟨reg, hrm, _, hrc⟩ := hWritEntry
        exact ⟨reg, hrm, hrc⟩
      have hCallStackFalse : Link.callStack macosLink (run.entrySp macosLink) callee.need addr = false := by
        have hLt : run.rootAddr macosLink < 2 ^ 64 := by
          have := fits.below; have := fits.root; omega
        have hNeedLe : callee.need ≤ run.rootAddr macosLink := by
          have := calleeOk.reaches.fits; omega
        have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
          change (BitVec.ofNat 64 (run.rootAddr macosLink) - 0#64).toNat + 0 = _
          rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.add_zero]
        simp only [Link.callStack, Backend.inRange, hSpNat, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right
        omega
      exact ⟨hReadEntry, by simp [hCallStackFalse]⟩
    · simp only [Memory.writable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
        List.any_cons, List.any_nil, Bool.or_false, linMem, Region.contains, Bool.and_eq_true,
        decide_eq_true_eq, Nat.add_zero] at hWrit
      exact SelTarget.writable_sub entered.stack (by have := fits.frame; omega)
        (by have := fits.root; omega)
  have hLinHeld : linMem.readBytes (run.rootAddr macosLink) bytes.length = bytes :=
    (Link.Memory.readBytes_congr (mem' := linMem) (mem := entry.mem) fun _ _ => rfl).trans held
  have hLinWrit : linMem.writable (run.rootAddr macosLink) bytes.length = true := by
    simp only [Memory.writable, List.all_eq_true, List.mem_range, List.any_cons, List.any_nil,
      Bool.or_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq, linMem]
    intro i hi
    exact ⟨trivial, by omega, by omega⟩
  have hRootNat : (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := fits.below; have := fits.root; omega)]
  have hArgsNat : [BitVec.ofNat 64 (run.rootAddr macosLink)].map BitVec.toNat =
      [run.rootAddr macosLink] := by
    simp [hRootNat]
  have hViewRoot : Lower.callView .w64 run.entry.reactorSig Link.reactorConvention
      [root] [run.rootAddr macosLink] linMem =
      { represents := true, spans := [{ addr := run.rootAddr macosLink, len := bytes.length, exclusive := true }] } := by
    simpa [Link.ProgramEntry.reactorSig] using
      Link.callView_root (rootTy := run.entry.root) encoded hLinHeld hLinWrit
        (by have := fits.below; have := fits.root; simp only [Core.Width.w64]; omega)
  have hHidFalse : Lower.Convention.hiddenOf .w64 run.entry.reactorSig = false := by
    simp [Lower.Convention.hiddenOf, calleeOk.conv, Link.reactorConvention, Lower.ResultClass.isHidden]
  have hEntryOk' := hHidFalse ▸ entered.entryOk
  obtain ⟨outcome, steps, final, hRepr, hStepN, hExit, hWithin, hCost⟩ :=
    calleeOk.realises entry (run.entrySp macosLink) ret [BitVec.ofNat 64 (run.rootAddr macosLink)]
      linMem (fun _ => false) Link.reactorConvention [root] r entered.code hEntryOk' hView
      entered.defined calleeOk.conv (by rw [hArgsNat, hViewRoot]) called
  have hWithin' : macosLink.SpWithin (run.env macosLink) entry steps
      (run.rootAddr macosLink - callee.need) (run.rootAddr macosLink) := by
    have hLt : run.rootAddr macosLink < 2 ^ 64 := by
      have := fits.below; have := fits.root; omega
    have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
      change (BitVec.ofNat 64 (run.rootAddr macosLink) - 0#64).toNat + 0 = _
      rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.add_zero]
    rwa [hSpNat] at hWithin
  refine ⟨steps, final, hStepN, hCost, hWithin', ?_⟩
  rcases hExit with hOk | hEarly
  · left
    have hSpFinal : final.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
      have h := hOk.spKept
      change (final : MachState).regs .sp =
        some (BitVec.ofNat 64 (run.rootAddr macosLink) - BitVec.ofNat 64 macosTarget.retBytes +
          BitVec.ofNat 64 macosTarget.retBytes) at h
      simpa [macosTarget_retBytes_eq] using h
    have hWritFinal : (final : MachState).mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
      have hRegFinal : (final : MachState).mem.regions = entry.mem.regions := hOk.regions
      rw [(SelTarget.access_of_regions hRegFinal _ _).2]
      exact entered.stack
    have hInFrameFinal : code.InFrame final :=
      ⟨hOk.running, hSpFinal, fun reg hr => by
          rw [hOk.kept reg hr]
          exact entered.entryOk.keptDefined reg hr,
        hWritFinal, hOk.defined, macosLink_codeKept steps hStepN entered.code⟩
    refine ⟨hInFrameFinal, hOk.pc, hOk.world.trans hRepr.world, fun root' hFinals => ?_⟩
    have hFinRepr := hRepr.finals
    rw [hFinals, hArgsNat, hViewRoot] at hFinRepr
    obtain ⟨bytes', hEnc', hReadOut⟩ := Link.finalsRepresent_root hFinRepr
    refine ⟨bytes', hEnc', Link.Memory.readBytes_eq_iff.mpr fun i hi => ?_⟩
    have hBytesLen' : bytes'.length = run.rootBytes :=
      (Core.Ty.encode_roundTrip .w64 run.entry.root root' bytes' hEnc').1
    have hLt : run.rootAddr macosLink < 2 ^ 64 := by
      have := fits.below; have := fits.root; omega
    have hNeedLe : callee.need ≤ run.rootAddr macosLink := by
      have := calleeOk.reaches.fits; omega
    have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
      change (BitVec.ofNat 64 (run.rootAddr macosLink) - 0#64).toNat + 0 = _
      rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.add_zero]
    have hOutRange : Backend.inRange ((run.entrySp macosLink).toNat + macosLink.retBytes - callee.need)
        callee.need (run.rootAddr macosLink + i) = false := by
      simp only [Backend.inRange, hSpNat, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hMemByte := hOk.mem (run.rootAddr macosLink + i) hOutRange
    simp only [Bool.false_eq_true, ↓reduceIte] at hMemByte
    have hOutByte := Link.Memory.readBytes_eq_iff.mp hReadOut i hi
    exact hMemByte.trans hOutByte
  · right
    exact ⟨hEarly.ended, by simpa [hRepr.world] using hEarly.eventsPrefix⟩

private theorem macos_stepN_events {env : macosLink.Env} (adds : macosLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state last : macosLink.State},
      macosLink.exitStatus state = none →
      macosLink.stepN env steps state = some last →
      ∃ events, macosLink.world last = macosLink.world state ++ events ∧
        Link.StepEvents events (macosLink.exitStatus last).isSome
  | 0, state, last, running, ran => by
    simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    have hRun : (macosLink.exitStatus state).isSome = false := by
      change (macosTarget.exitStatus state) = none at running
      simp [running]
    exact ⟨[], by simp, by simp [Link.StepEvents, Link.Reactor.cutAtExit, hRun]⟩
  | steps + 1, state, last, _, ran => by
    simp only [Backend.SelTarget.stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    obtain ⟨-, first, grown, cut⟩ := adds _ _ stepped
    cases ended : macosLink.exitStatus middle with
    | some status =>
      cases steps with
      | zero =>
        simp only [Backend.SelTarget.stepN, Option.some.injEq] at rest
        subst rest
        have hEnd : (macosLink.exitStatus middle).isSome = true := by
          rw [macosLink_exitStatus_eq] at ended
          simp [ended]
        refine ⟨first, grown, ?_⟩
        rw [hEnd]
        change Link.Reactor.cutAtExit Backend.linuxExits first = (first, true)
        have hCut' : Link.Reactor.cutAtExit Backend.linuxExits first =
            (first, (macosLink.exitStatus middle).isSome) := cut
        rwa [hEnd] at hCut'
      | succ steps =>
        have halted : (macosTarget.exitStatus middle).isSome = true := by
          rw [macosLink_exitStatus_eq] at ended
          simp [ended]
        have hNone : macosTarget.step env middle = none := macosStep_ended halted
        change (macosTarget.step env middle).bind (macosTarget.stepN env steps) = some last at rest
        rw [hNone] at rest
        cases rest
    | none =>
      obtain ⟨later, grown', cut'⟩ := macos_stepN_events adds ended rest
      have firstCut : Link.Reactor.cutAtExit Backend.linuxExits first = (first, false) := by
        have hNot : (macosLink.exitStatus middle).isSome = false := by
          rw [macosLink_exitStatus_eq] at ended
          simp [ended]
        have hCut' : Link.Reactor.cutAtExit Backend.linuxExits first =
            (first, (macosLink.exitStatus middle).isSome) := cut
        rwa [hNot] at hCut'
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩
      unfold Link.StepEvents at cut' ⊢
      rw [Link.cutAtExit_append later firstCut, cut']

private theorem macos_after_call {run : Link.HeadlineRun}
    (adds : macosLink.StepsAddEvent (run.env macosLink))
    (code : Link.ReactorCode macosLink run) {loop : BitVec 64} {state last : macosLink.State}
    {steps : Nat} {root' : Core.Val} {world world' : World}
    (ran : macosLink.stepN (run.env macosLink) steps state = some last)
    (running : macosLink.exitStatus state = none)
    (atWorld : macosLink.world state = world)
    (ends : (code.InFrame last ∧ macosLink.pc last = loop ∧ macosLink.world last = world' ∧
        ∃ bytes, Core.Ty.encode .w64 run.entry.root root' = some bytes ∧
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
  obtain ⟨events, grown, cut⟩ := macos_stepN_events adds running ran
  obtain ⟨events', grown', star⟩ := Link.starN_of_stepN adds ran
  have same : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  subst same
  rcases ends with ⟨inFrame, atLoop, atWorld', hasRoot⟩ | ⟨ended, pref⟩
  · have isCut : Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) =
        (events', false) := by
      have tail : world'.drop world.length = events' := by
        rw [← atWorld', grown', atWorld, List.drop_left]
      have hRunLast : (macosLink.exitStatus last).isSome = false := by
        have hR : macosLink.exitStatus last = none := inFrame.running
        change (last : MachState).exitStatus = none at hR
        change ((last : MachState).exitStatus).isSome = false
        simp [hR]
      rw [tail]
      exact hRunLast ▸ cut
    rw [isCut]
    exact ⟨star, inFrame, atLoop, atWorld', hasRoot⟩
  · obtain ⟨others, othersEq⟩ := pref
    have isCut : Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length) =
        (events', true) := by
      have tail : world'.drop world.length = events' ++ others := by
        rw [← othersEq, grown', atWorld, List.append_assoc, List.drop_left]
      rw [tail]
      exact Link.cutAtExit_ended_append others (by rw [cut, ended])
    rw [isCut]
    exact ⟨star, ended, by rw [← atWorld, ← grown'], lastIn⟩

private theorem macos_answers {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (adds : macosLink.StepsAddEvent (run.env macosLink))
    (code : Link.ReactorCode macosLink run) {source next : Link.Reactor.State}
    {state : macosLink.State} {events : List Event}
    (matched : code.Match (macosLoopAddr code) source state)
    (stepped : Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
      some { events, next }) :
    ∃ (steps : Nat) (state' : MachState), 0 < steps ∧
      (run.machine macosLink).StarN steps state events state' ∧
      code.Match (macosLoopAddr code) next state' ∧
      (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
      macosLink.SpWithin (run.env macosLink) state steps code.lowest run.config.stackTop := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop := by have := fits.root; omega
  have initOk := macos_callee_ok assumptions code code.initCode
  have stepOk := macos_callee_ok assumptions code code.stepCode
  have lowestBelow : code.lowest ≤ run.rootAddr macosLink - code.init.need ∧
      code.lowest ≤ run.rootAddr macosLink - code.step.need := by
    simp only [Link.ReactorCode.lowest]
    omega
  have lastIn : ∀ {need : Nat} {entry final : MachState} {steps : Nat},
      macosLink.SpWithin (run.env macosLink) entry steps
        (run.rootAddr macosLink - need) (run.rootAddr macosLink) →
      macosLink.stepN (run.env macosLink) steps entry = some final →
      need ≤ max code.init.need code.step.need →
      macosLink.SpIn code.lowest run.config.stackTop final := by
    intro need entry final steps within ran fit
    exact (within steps final (Nat.le_refl _) ran).widen
      (by simp only [Link.ReactorCode.lowest]; omega) rootBelow
  cases source with
  | beforeInit root world =>
    obtain ⟨rfl, rfl, zeroBytes⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Link.Reactor.call_some stepped
    simp only [Link.Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    have hStart := macos_start assumptions
    obtain ⟨steps1, entry, positive, fewer1, ran1, entered, world1, read1, within1⟩ :=
      macos_initEnters assumptions code initOk.reaches
    have hZeroRead : (entry : MachState).mem.readBytes (run.rootAddr macosLink)
        (List.replicate run.rootBytes (0 : UInt8)).length =
        List.replicate run.rootBytes (0 : UInt8) := by
      have read1' : (entry : MachState).mem.readBytes (run.rootAddr macosLink) run.rootBytes =
          List.replicate run.rootBytes 0 := read1
      simpa [List.length_replicate] using read1'
    have called' : code.init.meaning [root] (macosLink.world entry) =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.initCode.meaning, code.initSym, world1, hStart.world]
      exact called
    obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
      macos_call_answers fits initOk entered zeroBytes hZeroRead called'
    have ran : macosLink.stepN (run.env macosLink) (steps1 + steps2)
        (macosLink.start run.loaded) = some final := by
      rw [macosLink_stepN_add, ran1, Option.bind_some]
      exact ran2
    have finalIn := lastIn within2 ran2 (Nat.le_max_left _ _)
    have within12 : macosLink.SpWithin (run.env macosLink) (macosLink.start run.loaded)
        (steps1 + steps2) code.lowest run.config.stackTop :=
      SelTarget.SpWithin.append
        (SelTarget.SpWithin.widen within1 (by have := initOk.reaches.room; omega) (Nat.le_refl _))
        ran1 (SelTarget.SpWithin.widen within2 lowestBelow.1 rootBelow)
    rcases ends with ⟨frame2, pc2, world2, finals2⟩ | ended
    · obtain ⟨star, matched'⟩ := macos_after_call adds code ran hStart.running hStart.world
        (Or.inl ⟨frame2, pc2, world2, finals2 root' rfl⟩) finalIn
      refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, within12⟩
      obtain ⟨cost, costIs, fitsCost⟩ := code.initCode.steps bound hasBound
      have := cost2 cost costIs
      omega
    · obtain ⟨star, matched'⟩ := macos_after_call adds code ran hStart.running hStart.world
        (Or.inr ended) finalIn
      refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, within12⟩
      obtain ⟨cost, costIs, fitsCost⟩ := code.initCode.steps bound hasBound
      have := cost2 cost costIs
      omega
  | running root world =>
    obtain ⟨frame, atLoop, atWorld, bytes, encoded, held⟩ := matched
    obtain ⟨root', world', called, transition⟩ := Link.Reactor.call_some stepped
    simp only [Link.Reactor.Transition.mk.injEq] at transition
    obtain ⟨rfl, rfl⟩ := transition
    obtain ⟨steps1, entry, positive, fewer1, ran1, entered, world1, bytesKept, within1⟩ :=
      macos_stepEnters assumptions code stepOk.reaches state frame atLoop
    have heldEntry : entry.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes := by
      rw [macosLink_mem_eq] at held
      refine (Link.Memory.readBytes_congr (mem' := entry.mem) (mem := state.mem)
        fun i _ => ?_).trans held
      have hK := bytesKept (run.rootAddr macosLink + i) (Nat.le_add_right _ _)
      rw [macosLink_mem_eq, macosLink_mem_eq] at hK
      exact hK
    have called' : code.step.meaning [root] (macosLink.world entry) =
        some { result := .unit, finals := [root'], world := world' } := by
      rw [code.stepCode.meaning, code.stepSym, world1, atWorld]
      exact called
    obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
      macos_call_answers fits stepOk entered encoded heldEntry called'
    have ran12 : macosLink.stepN (run.env macosLink) (steps1 + steps2) state = some final := by
      rw [macosLink_stepN_add, ran1, Option.bind_some]
      exact ran2
    have within12 : macosLink.SpWithin (run.env macosLink) state (steps1 + steps2)
        code.lowest run.config.stackTop :=
      SelTarget.SpWithin.append
        (SelTarget.SpWithin.widen within1 (by have := stepOk.reaches.room; omega) rootBelow)
        ran1 (SelTarget.SpWithin.widen within2 lowestBelow.2 rootBelow)
    rcases ends with ⟨frame2, ret2, world2, finals2⟩ | ended
    · obtain ⟨steps3, next3, fewer3, ran3, frame3, atLoop3, world3, mem3, within3⟩ :=
        macos_stepReturns assumptions code final frame2 ret2
      have ran : macosLink.stepN (run.env macosLink) (steps1 + steps2 + steps3) state = some next3 := by
        rw [macosLink_stepN_add, ran12, Option.bind_some]
        exact ran3
      have nextIn : macosLink.SpIn code.lowest run.config.stackTop next3 :=
        (within3 steps3 next3 (Nat.le_refl _) ran3).widen
          (by simp only [Link.ReactorCode.lowest]; omega) rootBelow
      have mem3' : next3.mem = final.mem := by
        rw [← macosLink_mem_eq next3, ← macosLink_mem_eq final]; exact mem3
      obtain ⟨star, matched'⟩ := macos_after_call adds code ran frame.running atWorld
        (Or.inl ⟨frame3, atLoop3, world3.trans world2,
          (finals2 root' rfl).imp fun b ⟨enc, hRead⟩ => ⟨enc, by
            change (macosLink.mem final).readBytes (run.rootAddr macosLink) b.length = b at hRead
            change (macosLink.mem next3).readBytes (run.rootAddr macosLink) b.length = b
            rw [mem3]; exact hRead⟩⟩)
        nextIn
      refine ⟨steps1 + steps2 + steps3, next3, by omega, star, matched', fun bound hasBound => ?_,
        SelTarget.SpWithin.append within12 ran12
          (SelTarget.SpWithin.widen within3 (by omega) rootBelow)⟩
      obtain ⟨cost, costIs, fitsCost⟩ := code.stepCode.steps bound hasBound
      have := cost2 cost costIs
      omega
    · have finalIn := lastIn within2 ran2 (Nat.le_max_right _ _)
      obtain ⟨star, matched'⟩ := macos_after_call adds code ran12 frame.running atWorld
        (Or.inr ended) finalIn
      refine ⟨steps1 + steps2, final, by omega, star, matched', fun bound hasBound => ?_, within12⟩
      obtain ⟨cost, costIs, fitsCost⟩ := code.stepCode.steps bound hasBound
      have := cost2 cost costIs
      omega
  | ended world =>
    simp [Link.Reactor.transition] at stepped

private theorem macos_match_spIn {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {source : Link.Reactor.State}
    {state : MachState}
    (matched : code.Match (macosLoopAddr code) source state) :
    macosLink.SpIn code.lowest run.config.stackTop state := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop := by have := fits.root; omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr macosLink)).toNat = run.rootAddr macosLink := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := fits.below; omega)]
  have topNat : (BitVec.ofNat 64 run.config.stackTop).toNat = run.config.stackTop := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := fits.below; omega)]
  have lowestBelow : code.lowest ≤ run.rootAddr macosLink := by
    simp only [Link.ReactorCode.lowest]
    omega
  cases source with
  | beforeInit root world =>
    obtain ⟨rfl, -, -⟩ := matched
    refine ⟨_, (macos_start assumptions).sp, ?_, ?_⟩ <;> rw [topNat] <;> omega
  | running root world =>
    obtain ⟨frame, -, -, -⟩ := matched
    refine ⟨_, frame.sp, ?_, ?_⟩ <;> rw [rootNat] <;> omega
  | ended world =>
    exact matched.2.2

private def macos_sim {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (adds : macosLink.StepsAddEvent (run.env macosLink))
    (code : Link.ReactorCode macosLink run) :
    Sim.ForwardSim (Link.sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine macosLink) where
  Index := Unit
  order _ _ := False
  wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
  Match _ := code.Match (macosLoopAddr code)
  halted := by
    intro _ source state matched halted
    obtain ⟨world, rfl⟩ := halted
    exact matched.1
  step := by
    intro _ source next state events matched stepped
    obtain ⟨steps, state', positive, ran, matched', -, -⟩ :=
      macos_answers assumptions adds code matched stepped
    exact ⟨(), steps, state', ran, matched', Or.inl positive⟩

/-- `macosLink` semantics are deterministic once the environment `(machEnv, imports)` is fixed. -/
theorem macos_deterministic (env : macosLink.Env) :
    (macosLink.semanticsOn env).Deterministic where
  step := by
    intro state next1 next2 events1 events2 h1 h2
    have hNext : next1 = next2 := Option.some.inj (h1.1.symm.trans h2.1)
    subst hNext
    have hEv : state.world ++ events1 = state.world ++ events2 := h1.2.symm.trans h2.2
    exact ⟨List.append_cancel_left hEv, rfl⟩
  haltedNoStep := by
    intro state next events halted step
    have hNone : macosStep env.1 env.2 state = none := macosStep_ended halted
    have hSome : macosStep env.1 env.2 state = some next := step.1
    rw [hNone] at hSome
    cases hSome

/-- The macOS machine semantics with C function entries: runs `macosStep ((machEnv oracle loaded).withC entries) loaded.imports`
with events from `SyscallSpec.linux` and `cCallMeaning`, matching `macosLink.semanticsOn`. -/
def macosSemanticsC (oracle : Oracle) (loaded : Loader.Loaded)
    (entries : List CEntry) : Sim.Semantics :=
  macosLink.semanticsOn ((A64.machEnv oracle loaded).withC entries, loaded.imports)

/-- **The headline theorem statement for `arm64-macos` programs that call C**: an exact mirror
of `Headline.CStatement` for `A64.macos`, `A64.macosToolchain`, and `A64.macosSemanticsC`. -/
def macosCStatement : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit)
    (cSymbols : List (String × Nat)) (entry : Link.ProgramEntry) (built : Link.Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Link.Reactor.State) (calls : List (String × Core.Sig)) (entries : List CEntry),
    Link.Headline.CAssumptions A64.macos meaning cUnits units cSymbols entry built oracle config
      loaded sourceStart →
    (∀ steps, Link.Steps A64.macosToolchain units steps →
      Link.CallSites A64.macosToolchain steps calls) →
    Link.cEntries (built.cAddress A64.macosToolchain config) calls = .ok entries →
      Link.Headline.Holds (Link.sourceReactor A64.macos meaning entry oracle)
        (macosSemanticsC oracle loaded entries) sourceStart
        (A64.macos.machine.start oracle loaded)
        (A64.macos.machine.stackPointer oracle loaded)
        config.stackTop built.stackBound built.stepBound

end Millipede.A64

namespace Millipede.Link.Compose

private theorem a64_macos_holds (run : HeadlineRun) (assumptions : HeadlineRun.Assumptions A64.macos run)
    (code : ReactorCode A64.macosLink run) :
    Headline.Holds (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) run.sourceStart (A64.macosLink.start run.loaded)
      (fun state => ((A64.macosLink.regs state A64.macosLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  have adds : A64.macosLink.StepsAddEvent (run.env A64.macosLink) :=
    fun _ _ h => A64.macosStep_events (@A64.macos_sys_eq_linux run.oracle run.loaded run.entries) h
  have sim : BoundedSim (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) run.sourceStart (A64.macosLink.start run.loaded)
      (fun state => ((A64.macosLink.regs state A64.macosLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
    refine ⟨A64.macos_sim assumptions adds code, (), ?_, fun bound hasBound => ?_,
      fun bound hasBound => ⟨?_, ?_⟩⟩
    · obtain ⟨root, found, zero, -⟩ := linkUnits_root assumptions.links
      have starts := assumptions.starts
      simp only [Reactor.start, found, Option.map_some, Option.some.injEq] at starts
      rw [← starts]
      exact ⟨rfl, rfl, zero⟩
    · intro _ source next state events matched stepped
      obtain ⟨steps, state', positive, ran, matched', fewer, -⟩ :=
        A64.macos_answers assumptions adds code matched stepped
      exact ⟨(), steps, state', ran, matched', Or.inl positive, fewer bound hasBound⟩
    · intro _ source state matched
      exact code.stackWithin_of_spIn hasBound (A64.macos_match_spIn assumptions code matched)
    · intro _ source next state events matched stepped
      obtain ⟨steps, state', positive, ran, matched', -, within⟩ :=
        A64.macos_answers assumptions adds code matched stepped
      refine ⟨(), steps, state', ran, matched', Or.inl positive, fun k trace reached le star => ?_⟩
      obtain ⟨sp, held, above, below⟩ :=
        within k reached le (stepN_of_starN star)
      exact code.stackWithin_of_spIn hasBound ⟨sp, held, above, below⟩
  have det : (run.machine A64.macosLink).Deterministic :=
    A64.macos_deterministic (run.env A64.macosLink)
  exact Compose.holds sim det assumptions.safe

/-- **The headline theorem for `arm64-macos` (`A64.macos`)**: every program compiled one module at a
time and linked into a Mach-O executable, loaded by `ObjectFormat.macho.load`, safely simulates the
source reactor with matching trace prefixes, stack bound, and step bound on `A64.macosStep`. -/
theorem a64_macos_headline : Headline.Statement A64.macos := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, [], [], []⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of hAssump rfl rfl rfl
  exact a64_macos_holds run hAssump code

/-- **The headline theorem for `arm64-macos` (`A64.macos`) programs that call C**: every program
compiled one module at a time and linked with C units or C symbols into a Mach-O executable,
loaded by `ObjectFormat.macho.load`, safely simulates the source reactor on `A64.macosSemanticsC`. -/
theorem a64_macos_cheadline : A64.macosCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions sites table
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of_table hAssump sites table
  exact a64_macos_holds run hAssump code

end Millipede.Link.Compose

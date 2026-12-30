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
import Millipede.Link.ReactorCall
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Correctness proofs for `arm64-macos`

Lifts `A64.target` laws and instruction-selection patterns to `A64.macosTarget`, proves that the
four Mach-O libSystem stubs realise Linux syscalls `0`, `1`, `60`, and `231` in one step on
`A64.macosStep`, connects `ObjectFormat.macho.link` and `MachO.load` layout invariants to user code
and symbol addresses, establishes module realisation and `ReactorCode` construction on `macosLink`,
and proves `a64_macos_headline` and `a64_macos_cheadline`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and libSystem stubs -/

/-- No loaded Mach-O import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def macosImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- Selection target for `arm64-macos` whose execution steps via `macosStep`. -/
@[expose]
public def macosTarget : Backend.SelTarget :=
  { A64.target with
    Env := MachEnv × List Loader.LoadedImport
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      MachEnv.executable env.1 addr count && macosImportFree env.2 addr count
    cCall := fun env addr => A64.target.cCall env.1 addr
    cHiddenAt := fun env addr => A64.target.cHiddenAt env.1 addr
    step := fun env state => macosStep env.1 env.2 state }

/-- On any import-free code range `[addr, addr + count)`, `macosStep` equals `A64.step`. -/
private theorem macosStep_eq_step {env : macosTarget.Env} {state : MachState} {addr count : Nat}
    (hfree : macosImportFree env.2 addr count = true) (hlo : addr ≤ state.pc.toNat)
    (hhi : state.pc.toNat < addr + count) : macosStep env.1 env.2 state = step env.1 state := by
  unfold macosStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : env.2.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]
          simp [Backend.inRange, hlo, hhi]
        simp_all
    simp [hnone]

/-- Bundled assembled code context on `macosTarget`. This is data. -/
private structure MacosCode where
  /-- macOS machine environment and loaded import table -/
  env : macosTarget.Env
  /-- placement of the code in memory -/
  placement : Placement
  /-- instructions of the function or stub -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut

/-- `MacosCode.toA64` lowers a `MacosCode` context to its underlying `A64.PlacedCode`. -/
private def MacosCode.toA64 (code : MacosCode) : PlacedCode :=
  { env := code.env.1, placement := code.placement, instrs := code.instrs, asm := code.asm }

/-- Evidence that `state` is running at instruction index `pc` in placed `code`. This is
proof-only evidence. -/
private structure MacosAt (code : MacosCode) (state : MachState) (pc : Nat) : Prop where
  /-- the code is placed in `state.mem` -/
  placed : macosTarget.Placed code.env code.placement code.instrs code.asm state.mem
  /-- `state` has not exited -/
  running : state.exitStatus = none
  /-- `state.pc` points to instruction `pc` -/
  pc : state.pc = SelTarget.codeAddr code.placement code.asm pc

/-- Evidence that `macosTarget.Placed` implies `A64.target.Placed` on an import-free code range.
This is proof-only evidence. -/
private structure MacosPlacedA64 (code : MacosCode) (mem : Memory) (bytes : List UInt8) : Prop where
  /-- the code is placed under `A64.target` -/
  a64 : A64.target.Placed code.env.1 code.placement code.instrs code.asm mem
  /-- patching the assembled bytes yields `bytes` -/
  patched : A64.target.patch code.placement code.asm = some bytes
  /-- the patched piece belongs to `code.placement.code` -/
  piece : { base := code.placement.codeBase, bytes := bytes } ∈ code.placement.code
  /-- the placed range is free of loaded Mach-O import stubs -/
  importFree : macosImportFree code.env.2 code.placement.codeBase bytes.length = true

/-- Any placed code under `macosTarget` is placed under `A64.target` on an import-free range. -/
private theorem placed_toA64 {code : MacosCode} {mem : Memory}
    (placed : macosTarget.Placed code.env code.placement code.instrs code.asm mem) :
    ∃ bytes, MacosPlacedA64 code mem bytes := by
  rcases placed.placed with ⟨bytes, hpatch, hmem⟩
  have hfetch := (placed.codeIn _ hmem).fetchable
  simp only [macosTarget, Bool.and_eq_true] at hfetch
  exact
    ⟨bytes,
      { a64 :=
          ⟨placed.assembled, placed.aligned, ⟨bytes, hpatch, hmem⟩, fun piece hp =>
            have hcp := placed.codeIn piece hp
            ⟨hcp.bytesAt, (Bool.and_eq_true _ _ |>.mp hcp.fetchable).1, hcp.readOnly, hcp.noWrap⟩⟩
        patched := hpatch
        piece := hmem
        importFree := hfetch.2 }⟩

/-- Taking a prefix of a list of natural numbers does not increase its sum. -/
private theorem list_sum_take_le : ∀ (l : List Nat) (n : Nat), (l.take n).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, n + 1 => by
    simp [List.take_succ_cons]
    exact list_sum_take_le xs n

/-- Evidence that `state.pc` is at a non-zero-length instruction `instr` in placed `macosTarget`
code. This is proof-only evidence. -/
private structure MacosInstrAt (code : MacosCode) (state : MachState) (i : Nat) (instr : Instr) :
    Prop where
  /-- the code is placed in `state.mem` -/
  placed : macosTarget.Placed code.env code.placement code.instrs code.asm state.mem
  /-- `code.instrs` holds `instr` at index `i` -/
  atPc : code.instrs[i]? = some instr
  /-- `instr` emits a non-zero number of bytes -/
  nonzero : A64.fixedAsm.size instr ≠ 0
  /-- `state.pc` points to instruction `i` -/
  pc : state.pc = SelTarget.codeAddr code.placement code.asm i

/-- At any non-label instruction in placed `macosTarget` code, `macosStep` equals `A64.step`. -/
private theorem placed_pc_eq_step {code : MacosCode} {state : MachState} {i : Nat} {instr : Instr}
    (at_ : MacosInstrAt code state i instr) :
    macosStep code.env.1 code.env.2 state = step code.env.1 state := by
  obtain ⟨bytes, a64Out⟩ := placed_toA64 at_.placed
  have hnoWrap := (at_.placed.codeIn _ a64Out.piece).noWrap
  dsimp only at hnoWrap
  have hplen : bytes.length = code.asm.bytes.length :=
    (FixedAsm.patched_of_ok A64.fixedAsm_sound ⟨_, _, at_.placed.assembled⟩
        ⟨_, _, a64Out.patched⟩).1
  obtain ⟨hoff, _, htail⟩ := FixedAsm.assembled_of_ok at_.placed.assembled
  have hlt : i < code.instrs.length := (List.getElem?_eq_some_iff.mp at_.atPc).1
  have hsucc :
    code.asm.offsets.getD (i + 1) 0 = code.asm.offsets.getD i 0 + A64.fixedAsm.size instr :=
    FixedAsm.offset_succ ⟨_, _, at_.placed.assembled⟩ ⟨i, _, at_.atPc⟩
  have hoff_s := FixedAsm.offsets_getD A64.fixedAsm code.instrs 0 (i + 1) hlt
  have hle : code.asm.offsets.getD (i + 1) 0 ≤ code.asm.bytes.length := by
    rw [(htail.2 A64.fixedAsm_sound).1, hoff, hoff_s, Nat.zero_add]
    simpa [List.map_take] using list_sum_take_le (code.instrs.map A64.fixedAsm.size) (i + 1)
  have hpos : 0 < A64.fixedAsm.size instr := Nat.pos_of_ne_zero at_.nonzero
  have hltBytes : code.asm.offsets.getD i 0 < bytes.length := by
    rw [hplen]
    omega
  have hnoWrap' : code.placement.codeBase + bytes.length < 2 ^ 64 := hnoWrap
  have hpcNat : state.pc.toNat = code.placement.codeBase + code.asm.offsets.getD i 0 := by
    rw [at_.pc, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact
    macosStep_eq_step a64Out.importFree
      (by
        rw [hpcNat]
        omega)
      (by
        rw [hpcNat]
        omega)

/-- Any Linux syscall effect produced by `performService` on `A64.syscallArgRegs` preserves
`SelTarget.MemKept`. -/
private theorem memKept_of_performService {spec : SyscallSpec} {oracle : Oracle}
    {machine : Backend.SyscallMachine Reg} {number : Nat} {effect : Backend.SyscallEffect 64}
    (h : Backend.performService spec oracle machine A64.syscallArgRegs number = some effect) :
    SelTarget.MemKept machine.mem effect.mem := by
  unfold Backend.performService at h
  cases hArity : linuxSyscallArity number with
  | none => simp [hArity] at h
  | some arity =>
    cases hArgs : (A64.syscallArgRegs.take arity).mapM machine.regs with
    | none => simp [hArity, hArgs] at h
    | some args =>
      cases hOut :
        spec.perform oracle machine.world machine.mem (BitVec.ofNat 64 number :: args) with
      | none => simp [hArity, hArgs, hOut] at h
      | some outcome =>
        cases hRes : outcome.results.head? with
        | none => simp [hArity, hArgs, hOut, hRes] at h
        | some
          res =>
          simp only [hArity, hArgs, hOut, hRes, bind, pure, Option.bind_some,
            Option.some.injEq] at h
          subst h
          simp only [SyscallSpec.perform] at hOut
          split at hOut
          · rename_i hacc
            simp only [Option.some.injEq] at hOut
            subst hOut
            split
            · exact ⟨rfl, fun _ _ => rfl⟩
            · rename_i hout
              simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
                List.cons_append, List.all_cons, Bool.and_eq_true] at hacc
              exact SelTarget.MemKept.of_writeBytes _ hacc.2.1 (List.length_take_le _ _)
          · cases hOut

/-- `macosTarget.labelIndex` agrees with `A64.target.labelIndex`. -/
private theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    macosTarget.labelIndex instrs l = A64.target.labelIndex instrs l := by
  simp only [SelTarget.labelIndex]
  congr 1
  funext instr
  cases instr <;> rfl

/-- Mapping `macosTarget.stepCode` states to `A64.target.CodeStep` recovers `A64.target.stepCode`. -/
private theorem stepCode_map (instrs : List Instr) (pc : Nat) (state : MachState) :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
        (macosTarget.stepCode instrs pc state) =
      A64.target.stepCode instrs pc state := by
  have optJ {o₁ o₂ : Option Nat} (h : o₁ = o₂) :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
        (o₁.map fun pc => ({ pc, state } : macosTarget.CodeStep)) =
      o₂.map fun pc => ({ pc, state } : A64.target.CodeStep) := by
    subst h
    cases o₁ <;> rfl
  have optS {o : Option MachState} :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : A64.target.CodeStep))
        (o.map fun next => ({ pc := pc + 1, state := next } : macosTarget.CodeStep)) =
      o.map fun next => ({ pc := pc + 1, state := next } : A64.target.CodeStep) := by
    cases o <;> rfl
  unfold SelTarget.stepCode
  cases hget : instrs[pc]? with
  | none =>
    erw [hget]
    rfl
  | some instr =>
    erw [hget]
    cases instr with
    | b l => exact optJ (labelIndex_pt instrs l)
    | bcond cond l =>
      dsimp only [macosTarget, A64.target]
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

/-- A `macosTarget.stepCode` step projects to an `A64.target.stepCode` step. -/
private theorem stepCode_toA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : macosTarget.CodeStep} (h : macosTarget.stepCode instrs pc state = some next) :
    A64.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map, h]
  rfl

/-- An `A64.target.stepCode` step lifts to a `macosTarget.stepCode` step. -/
private theorem stepCode_ofA64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : A64.target.CodeStep} (h : A64.target.stepCode instrs pc state = some next) :
    macosTarget.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map] at h
  cases hm : macosTarget.stepCode instrs pc state with
  | none => simp [hm] at h
  | some stepRes =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    cases stepRes
    cases next
    cases h
    rfl

/-- Each assembled instruction of `macosTarget` runs as `stepCode` in at most one `macosStep`. -/
private theorem macos_codeStep {code : MacosCode} {state : MachState} {pc : Nat}
    {next : macosTarget.CodeStep} (at_ : MacosAt code state pc)
    (hstep : macosTarget.stepCode code.instrs pc state = some next) :
    macosTarget.RunsToIn code.env state
      (macosTarget.withPc next.state (SelTarget.codeAddr code.placement code.asm next.pc)) 1 := by
  obtain ⟨_, a64Out⟩ := placed_toA64 at_.placed
  obtain ⟨steps, hle, hranSp⟩ :=
    A64.codeStep (code := code.toA64)
      { placed := a64Out.a64, running := at_.running, pcAt := at_.pc } (stepCode_toA64 hstep)
  cases steps with
  | zero => exact ⟨0, Nat.zero_le _, hranSp.1, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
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
        have hSucc : SelTarget.codeAddr code.placement code.asm (pc + 1) = state.pc := by
          simpa [show BitVec.ofNat 64 (A64.fixedAsm.size (.label l)) = 0 from rfl, ← at_.pc] using
            FixedAsm.codeAddr_succ ⟨_, _, (A64.placedFixed a64Out.a64).assembled⟩ ⟨pc, _, hget⟩
              code.placement
        refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
        rw [hStepEq, hSucc]
        exact congrArg some (A64.laws.withPc_pc state)
      · have hnz : A64.fixedAsm.size instr ≠ 0 := by
          cases instr <;> simp [A64.fixedAsm, A64.instrLength]
          exact absurd rfl (fun h => hl ⟨_, h⟩)
        refine ⟨1, Nat.le_refl _, ?_, fun m _ hm hreach => ?_⟩
        · simp only [SelTarget.stepN] at hranSp ⊢
          change Option.bind (macosStep code.env.1 code.env.2 state) some = _
          rw [placed_pc_eq_step (code := code) ⟨at_.placed, hget, hnz, at_.pc⟩]
          exact hranSp.1
        · obtain rfl : m = 0 := by omega
          cases hreach
          rfl

/-- Every `macosStep` preserves memory regions and read-only bytes. -/
private theorem macos_step_kept (env : macosTarget.Env) (state next : MachState)
    (stepped : macosTarget.step env state = some next) : SelTarget.MemKept state.mem next.mem := by
  simp only [macosTarget, macosStep] at stepped
  split at stepped
  · cases stepped
  · split at stepped
    · exact A64.laws.step_kept env.1 state next stepped
    · rcases Option.bind_eq_some_iff.mp stepped with ⟨_, _, rest⟩
      rcases Option.bind_eq_some_iff.mp rest with ⟨_, hperf, rest'⟩
      rcases Option.bind_eq_some_iff.mp rest' with ⟨_, _, retEq⟩
      cases retEq
      exact memKept_of_performService hperf

/-- Machine laws for `macosTarget`, lifted directly from `A64.laws`. -/
private theorem macos_laws : macosTarget.Laws where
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
  step_kept := macos_step_kept
  assembledRuns env placement instrs asm state pc next placed hrun hpc hstep :=
    have ⟨s, hle, r, sp⟩ :=
      macos_codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩ hstep
    ⟨s, Nat.le_trans hle (by decide), r, sp⟩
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
  wordBits_kit := rfl
  wordBits_eq := Or.inr rfl
  frameConv_wordBytes := rfl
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

/-- `macosTarget.RegWrites` equals `A64.target.RegWrites`. -/
private theorem regWrites_eq : macosTarget.RegWrites = A64.target.RegWrites := by
  funext regs s next
  exact
    propext
      ⟨fun h => ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, fun h =>
        ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩⟩

/-- `macosTarget.Writes` equals `A64.target.Writes`. -/
private theorem writes_eq : macosTarget.Writes = A64.target.Writes := by
  funext regs words s next
  exact
    propext
      ⟨fun h => ⟨⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, h.bytes, h.regions, h.defined⟩,
        fun h => ⟨⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, h.bytes, h.regions, h.defined⟩⟩

/-- Straight-line runs lift from `A64.target` to `macosTarget`. -/
private theorem lift_straight :
    ∀ {code : List Instr} {s next : MachState},
      A64.target.Straight code s next → macosTarget.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil macosTarget s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons macosTarget instr rest s mid final hctl hexec hsp (lift_straight hrest)

/-- Straight-line runs lower from `macosTarget` to `A64.target`. -/
private theorem lower_straight :
    ∀ {code : List Instr} {s next : MachState},
      macosTarget.Straight code s next → A64.target.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil A64.target s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons A64.target instr rest s mid final hctl hexec hsp (lower_straight hrest)

/-- `macosTarget.Straight` equals `A64.target.Straight`. -/
private theorem straight_eq : macosTarget.Straight = A64.target.Straight := by
  funext code s next
  exact propext ⟨lower_straight, lift_straight⟩

/-- Bounded-stack straight-line runs lift from `A64.target` to `macosTarget`. -/
private theorem lift_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      A64.target.RunsIn low high code s next → macosTarget.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil macosTarget _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons macosTarget _ _ instr rest s mid final hsp hctl hexec (lift_runsIn hrest)

/-- Bounded-stack straight-line runs lower from `macosTarget` to `A64.target`. -/
private theorem lower_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      macosTarget.RunsIn low high code s next → A64.target.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil A64.target _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons A64.target _ _ instr rest s mid final hsp hctl hexec (lower_runsIn hrest)

/-- `macosTarget.RunsIn` equals `A64.target.RunsIn`. -/
private theorem runsIn_eq : macosTarget.RunsIn = A64.target.RunsIn := by
  funext low high code s next
  exact propext ⟨lower_runsIn, lift_runsIn⟩

/-- Bounded-stack `CodeStepsIn` runs lift from `A64.target` to `macosTarget`. -/
private theorem lift_codeStepsIn :
    ∀ {code : List Instr} {low high steps pc : Nat} {s : MachState} {pc' : Nat} {s' : MachState},
      A64.target.CodeStepsIn code low high steps pc s pc' s' →
        macosTarget.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl macosTarget _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step macosTarget _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_ofA64 hstep) (lift_codeStepsIn hrest)

/-- Bounded-stack `CodeStepsIn` runs lower from `macosTarget` to `A64.target`. -/
private theorem lower_codeStepsIn :
    ∀ {code : List Instr} {low high steps pc : Nat} {s : MachState} {pc' : Nat} {s' : MachState},
      macosTarget.CodeStepsIn code low high steps pc s pc' s' →
        A64.target.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl A64.target _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step A64.target _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_toA64 hstep) (lower_codeStepsIn hrest)

/-- `macosTarget.CodeStepsIn` equals `A64.target.CodeStepsIn`. -/
private theorem codeStepsIn_eq : macosTarget.CodeStepsIn = A64.target.CodeStepsIn := by
  funext code low high steps pc s pc' s'
  exact propext ⟨lower_codeStepsIn, lift_codeStepsIn⟩

/-- `macosTarget.InBody` equals `A64.target.InBody`. -/
private theorem inBody_eq : macosTarget.InBody = A64.target.InBody := by
  funext b s n
  exact
    propext
      ⟨fun h => ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩, fun h =>
        ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩⟩

/-- `macosTarget.LocOk` equals `A64.target.LocOk`. -/
private theorem locOk_eq : macosTarget.LocOk = A64.target.LocOk := by
  funext f x
  cases x <;> rfl

/-- `macosTarget.OperandOk` equals `A64.target.OperandOk`. -/
private theorem operandOk_eq : macosTarget.OperandOk = A64.target.OperandOk := by
  funext f x
  cases x <;> simp [SelTarget.OperandOk, locOk_eq]

/-- `macosTarget.DstOk` equals `A64.target.DstOk`. -/
private theorem dstOk_eq : macosTarget.DstOk = A64.target.DstOk := by
  funext s x
  cases x <;> rfl

/-- `macosTarget.spotValue` equals `A64.target.spotValue`. -/
private theorem spotValue_eq : macosTarget.spotValue = A64.target.spotValue := by
  funext s x
  cases x <;> rfl

/-- `macosTarget.srcValue` equals `A64.target.srcValue`. -/
private theorem srcValue_eq : macosTarget.srcValue = A64.target.srcValue := by
  funext s x
  cases x <;> simp [SelTarget.srcValue, spotValue_eq] <;> rfl

/-- `macosTarget.spotWords` equals `A64.target.spotWords`. -/
private theorem spotWords_eq : macosTarget.spotWords = A64.target.spotWords := by
  funext b x
  cases x <;> rfl

/-- `macosTarget.spotRegs` equals `A64.target.spotRegs`. -/
private theorem spotRegs_eq : macosTarget.spotRegs = A64.target.spotRegs := by
  funext x
  cases x <;> rfl

/-- `macosTarget.PatDone` equals `A64.target.PatDone`. -/
private theorem patDone_eq : macosTarget.PatDone = A64.target.PatDone := by
  have hRegOk : macosTarget.RegOk = A64.target.RegOk := by
    funext a b c d e f
    simp only [SelTarget.RegOk, spotRegs_eq]
    rfl
  have hWordOk : macosTarget.WordOk = A64.target.WordOk := by
    funext a b c d
    simp only [SelTarget.WordOk, spotWords_eq]
    rfl
  funext ctx pc base dst s next
  simp only [SelTarget.PatDone, writes_eq, hRegOk, hWordOk]
  rfl

/-- `macosTarget.KeptHeld` equals `A64.target.KeptHeld`. -/
private theorem keptHeld_eq : macosTarget.KeptHeld = A64.target.KeptHeld :=
  rfl

/-- `ExitOk` lifts from `A64.target` to `macosTarget`. -/
private theorem lift_exitOk {entry next sp retAddr need hidden outcome}
    (h : A64.target.ExitOk entry sp retAddr need hidden outcome next) :
    macosTarget.ExitOk entry sp retAddr need hidden outcome next :=
  ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined, h.readable,
    h.writable⟩

/-- `macosTarget.ArgsAt` lowers to `A64.target.ArgsAt`. -/
private theorem lift_argsAt {h s top args} (a : macosTarget.ArgsAt h s top args) :
    A64.target.ArgsAt h s top args :=
  ⟨a.regArgs, a.stackArgs⟩

/-- Evidence that `code` is placed on `A64.target` in `state.mem` and `macosStep` agrees with
`A64.step` at `state`. This is proof-only evidence. -/
private structure PlacedStepEq (code : MacosCode) (state : MachState) : Prop where
  /-- `code` is placed on `A64.target` in `state.mem` -/
  placed : A64.target.Placed code.env.1 code.placement code.instrs code.asm state.mem
  /-- `macosStep` and `A64.step` agree at `state` -/
  stepEq : macosStep code.env.1 code.env.2 state = step code.env.1 state

/-- Placed non-zero-length code under `macosTarget` is placed under `A64.target` and steps
identically. -/
private theorem placed_step_eq {code : MacosCode} {state : MachState} {i : Nat} {instr : Instr}
    (at_ : MacosInstrAt code state i instr) : PlacedStepEq code state :=
  ⟨(placed_toA64 at_.placed).choose_spec.a64, placed_pc_eq_step at_⟩

/-- Placed `bl` call code under `macosTarget` is placed under `A64.target` and steps identically. -/
private theorem placed_step_eq_call {code : MacosCode} {state : MachState} {i : Nat} {sym : String}
    (at_ : MacosAt code state i) (hi : code.instrs[i]? = some (macosTarget.kit.call sym)) :
    PlacedStepEq code state :=
  placed_step_eq (code := code)
    ⟨at_.placed, hi, by simp [macosTarget, A64.target, A64.kit, A64.fixedAsm, A64.instrLength],
      at_.pc⟩

/-- A `PlacedStepEq` witness lifts an `A64.step` postcondition on `code` to `macosStep`. -/
private theorem lift_codeStep {P Q : MachState → Prop} {code : MacosCode} {state : MachState}
    (heq : PlacedStepEq code state) (hmap : ∀ n, P n → Q n)
    (h :
      A64.target.Placed code.env.1 code.placement code.instrs code.asm state.mem →
        ∃ n, step code.env.1 state = some n ∧ P n) :
    ∃ n, macosStep code.env.1 code.env.2 state = some n ∧ Q n := by
  obtain ⟨n, hs, hp⟩ := h heq.placed
  exact ⟨n, heq.stepEq.trans hs, hmap n hp⟩

/-- A `PlacedStepEq` witness lifts an `A64.step` postcondition unchanged to `macosStep`. -/
private theorem lift_codeStepId {P : MachState → Prop} {code : MacosCode} {state : MachState}
    (heq : PlacedStepEq code state)
    (h :
      A64.target.Placed code.env.1 code.placement code.instrs code.asm state.mem →
        ∃ n, step code.env.1 state = some n ∧ P n) :
    ∃ n, macosStep code.env.1 code.env.2 state = some n ∧ P n :=
  lift_codeStep heq (fun _ => id) h

/-- Return, direct call, and syscall step fields of `macosTarget.Patterns`. This is proof-only
evidence. -/
private structure MacosDirectSteps : Prop where
  /-- return step on `macosTarget` -/
  ret_step :
    ∀ env placement instrs asm state idx retAddr (sp : BitVec macosTarget.wordBits),
      macosTarget.Placed env placement instrs asm (macosTarget.mem state) →
        instrs[idx]? = some macosTarget.kit.ret →
        macosTarget.pc state = SelTarget.codeAddr placement asm idx macosTarget.wordBits →
        macosTarget.exitStatus state = none →
        macosTarget.retAt state retAddr →
        macosTarget.regs state macosTarget.sp = some sp →
        ∃ next,
          macosTarget.step env state = some next ∧
            macosTarget.pc next = retAddr ∧
            macosTarget.regs next macosTarget.sp =
              some (sp + BitVec.ofNat macosTarget.wordBits macosTarget.retBytes) ∧
            (∀ r, r ≠ macosTarget.sp → macosTarget.regs next r = macosTarget.regs state r) ∧
            macosTarget.mem next = macosTarget.mem state ∧
            macosTarget.undef next = macosTarget.undef state ∧
            macosTarget.world next = macosTarget.world state ∧ macosTarget.exitStatus next = none
  /-- direct call step on `macosTarget` -/
  call_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec macosTarget.wordBits),
      macosTarget.Placed env placement instrs asm (macosTarget.mem state) →
        instrs[idx]? = some (macosTarget.kit.call sym) →
        macosTarget.pc state = SelTarget.codeAddr placement asm idx macosTarget.wordBits →
        macosTarget.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        macosTarget.cCall env callee = none →
        macosTarget.regs state macosTarget.sp = some sp →
        sp.toNat % 16 = 0 →
        macosTarget.retBytes ≤ sp.toNat →
        (macosTarget.mem state).writable (sp.toNat - macosTarget.retBytes) macosTarget.retBytes =
          true →
        (∀ a, macosTarget.undef state a = false) →
        ∃ next,
          macosTarget.step env state = some next ∧
            macosTarget.pc next = BitVec.ofNat macosTarget.wordBits callee ∧
            macosTarget.regs next macosTarget.sp =
              some (sp - BitVec.ofNat macosTarget.wordBits macosTarget.retBytes) ∧
            macosTarget.retAt next
              (SelTarget.codeAddr placement asm (idx + 1) macosTarget.wordBits) ∧
            (∀ hiddenResult r,
              r ∈ macosTarget.kit.conv.argRegs hiddenResult ∨ r ∈ macosTarget.keptRegs →
                macosTarget.regs next r = macosTarget.regs state r) ∧
            (∀ a,
              Backend.inRange (sp.toNat - macosTarget.retBytes) macosTarget.retBytes a = false →
                (macosTarget.mem next).bytes a = (macosTarget.mem state).bytes a) ∧
            (macosTarget.mem next).regions = (macosTarget.mem state).regions ∧
            (∀ a, macosTarget.undef next a = false) ∧
            macosTarget.world next = macosTarget.world state ∧ macosTarget.exitStatus next = none
  /-- system call trap step on `macosTarget` -/
  trap_step :
    ∀ env placement instrs asm state idx vals outcome,
      macosTarget.Placed env placement instrs asm (macosTarget.mem state) →
        instrs[idx]? = some macosTarget.kit.trap →
        macosTarget.pc state = SelTarget.codeAddr placement asm idx macosTarget.wordBits →
        macosTarget.exitStatus state = none →
        macosTarget.trapReady state vals →
        (∀ a, macosTarget.undef state a = false) →
        (macosTarget.syscalls env).perform (macosTarget.oracle env) (macosTarget.world state)
            (macosTarget.mem state) vals =
          some outcome →
        ∃ next,
          macosTarget.step env state = some next ∧
            macosTarget.regs next macosTarget.sp = macosTarget.regs state macosTarget.sp ∧
            macosTarget.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (macosTarget.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              macosTarget.exitStatus next = none ∧
                macosTarget.pc next =
                  SelTarget.codeAddr placement asm (idx + 1) macosTarget.wordBits ∧
                ∃ final,
                  macosTarget.Straight macosTarget.kit.trapPost next final ∧
                    macosTarget.regs final macosTarget.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ macosTarget.kit.saveOrder →
                        r ∉ macosTarget.kit.conv.scratch →
                        macosTarget.regs final r = macosTarget.regs state r) ∧
                    (∀ r, (macosTarget.regs state r).isSome → (macosTarget.regs final r).isSome) ∧
                    macosTarget.mem final = outcome.mem ∧
                    (∀ a, macosTarget.undef final a = false) ∧
                    macosTarget.world final = outcome.world ∧ macosTarget.exitStatus final = none)

/-- Regular and hidden-result C-call step fields of `macosTarget.Patterns`. This is proof-only
evidence. -/
private structure MacosCCallSteps : Prop where
  /-- regular C-call step on `macosTarget` -/
  ccall_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec macosTarget.wordBits) meaning args
      linMem hidden outcome,
      macosTarget.Placed env placement instrs asm (macosTarget.mem state) →
        instrs[idx]? = some (macosTarget.kit.call sym) →
        macosTarget.pc state = SelTarget.codeAddr placement asm idx macosTarget.wordBits →
        macosTarget.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        macosTarget.cCall env callee = some meaning →
        (macosTarget.kit.conv.hiddenArgs.isSome → macosTarget.cHiddenAt env callee = false) →
        macosTarget.regs state macosTarget.sp = some sp →
        sp.toNat % 16 = 0 →
        macosTarget.retBytes ≤ sp.toNat →
        (macosTarget.mem state).writable (sp.toNat - macosTarget.retBytes) macosTarget.retBytes =
          true →
        (∀ a, macosTarget.undef state a = false) →
        (∀ r ∈ macosTarget.keptRegs, (macosTarget.regs state r).isSome) →
        macosTarget.ArgsAt false state sp args →
        Backend.MemView linMem (macosTarget.mem state)
          (fun a =>
            hidden a || Backend.inRange (sp.toNat - macosTarget.retBytes) macosTarget.retBytes a) →
        meaning (macosTarget.world state) args linMem = some outcome →
        ∃ next,
          macosTarget.step env state = some next ∧
            macosTarget.ExitOk state (sp - BitVec.ofNat macosTarget.wordBits macosTarget.retBytes)
              (SelTarget.codeAddr placement asm (idx + 1) macosTarget.wordBits) macosTarget.retBytes
              hidden outcome next
  /-- hidden-result C-call step on `macosTarget` -/
  hccall_step :
    ∀ env placement instrs asm state idx sym callee (sp : BitVec macosTarget.wordBits) meaning args
      linMem hidden outcome,
      macosTarget.kit.conv.hiddenArgs.isSome →
        macosTarget.Placed env placement instrs asm (macosTarget.mem state) →
        instrs[idx]? = some (macosTarget.kit.call sym) →
        macosTarget.pc state = SelTarget.codeAddr placement asm idx macosTarget.wordBits →
        macosTarget.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        macosTarget.cCall env callee = some meaning →
        macosTarget.cHiddenAt env callee = true →
        macosTarget.regs state macosTarget.sp = some sp →
        sp.toNat % 16 = 0 →
        macosTarget.retBytes ≤ sp.toNat →
        (macosTarget.mem state).writable (sp.toNat - macosTarget.retBytes) macosTarget.retBytes =
          true →
        (∀ a, macosTarget.undef state a = false) →
        (∀ r ∈ macosTarget.keptRegs, (macosTarget.regs state r).isSome) →
        macosTarget.ArgsAt true state sp args →
        Backend.MemView linMem (macosTarget.mem state)
          (fun a =>
            hidden a || Backend.inRange (sp.toNat - macosTarget.retBytes) macosTarget.retBytes a) →
        meaning (macosTarget.world state) args linMem = some outcome →
        ∃ next,
          macosTarget.step env state = some next ∧
            macosTarget.ExitOk state (sp - BitVec.ofNat macosTarget.wordBits macosTarget.retBytes)
              (SelTarget.codeAddr placement asm (idx + 1) macosTarget.wordBits) macosTarget.retBytes
              hidden { outcome with results := [] } next

/-- Single-step return, direct call, and syscall rules lift from `A64.patterns` to
`macosTarget`. -/
private theorem macos_directSteps : MacosDirectSteps where
  ret_step env placement instrs asm state idx retAddr sp placed atPc pcOk running retOk spOk :=
    lift_codeStepId
      (placed_step_eq (code := ⟨env, placement, instrs, asm⟩) ⟨placed, atPc, by decide, pcOk⟩)
      fun a64Placed =>
      A64.patterns.ret_step env.1 placement instrs asm state idx retAddr sp a64Placed atPc pcOk
        running retOk spOk
  call_step env placement instrs asm state idx sym callee sp placed atPc pcOk running symOk noC spOk
    aligned room writable
    defined :=
    lift_codeStepId
      (placed_step_eq_call (code := ⟨env, placement, instrs, asm⟩) ⟨placed, running, pcOk⟩ atPc)
      fun a64Placed =>
      A64.patterns.call_step env.1 placement instrs asm state idx sym callee sp a64Placed atPc pcOk
        running symOk noC spOk aligned room writable defined
  trap_step env placement instrs asm state idx vals outcome placed atPc pcOk running ready defined
    performed := by
    simp only [straight_eq]
    exact
      lift_codeStepId
        (placed_step_eq (code := ⟨env, placement, instrs, asm⟩) ⟨placed, atPc, by decide, pcOk⟩)
        fun a64Placed =>
        A64.patterns.trap_step env.1 placement instrs asm state idx vals outcome a64Placed atPc pcOk
          running ready defined performed

/-- Regular and hidden-result C-call step rules lift from `A64.patterns` to `macosTarget`. -/
private theorem macos_ccallSteps : MacosCCallSteps where
  ccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    placed atPc pcOk running symOk cAt notHidden spOk aligned room writable defined kept argsAt view
    hmeaning :=
    lift_codeStep
      (placed_step_eq_call (code := ⟨env, placement, instrs, asm⟩) ⟨placed, running, pcOk⟩ atPc)
      (fun _ => lift_exitOk) fun a64Placed =>
      A64.patterns.ccall_step env.1 placement instrs asm state idx sym callee sp meaning args linMem
        hidden outcome a64Placed atPc pcOk running symOk cAt notHidden spOk aligned room writable
        defined kept (lift_argsAt argsAt) view hmeaning
  hccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    hiddenSome placed atPc pcOk running symOk cAt isHidden spOk aligned room writable defined kept
    argsAt view
    hmeaning :=
    lift_codeStep
      (placed_step_eq_call (code := ⟨env, placement, instrs, asm⟩) ⟨placed, running, pcOk⟩ atPc)
      (fun _ => lift_exitOk) fun a64Placed =>
      A64.patterns.hccall_step env.1 placement instrs asm state idx sym callee sp meaning args
        linMem hidden outcome hiddenSome a64Placed atPc pcOk running symOk cAt isHidden spOk aligned
        room writable defined kept (lift_argsAt argsAt) view hmeaning

/-- `moveTo_runs` lifts from `A64.patterns.moveTo_runs` to `macosTarget`. -/
private theorem macos_moveTo_runs : macosTarget.MoveToRuns := by
  dsimp only [SelTarget.MoveToRuns]
  simp only [inBody_eq, dstOk_eq, srcValue_eq, straight_eq, spotValue_eq, writes_eq, spotWords_eq,
    spotRegs_eq]
  exact A64.patterns.moveTo_runs

/-- `enter_runs` lifts from `A64.patterns.enter_runs` to `macosTarget`. -/
private theorem macos_enter_runs : macosTarget.EnterRuns := by
  dsimp only [SelTarget.EnterRuns]
  simp only [runsIn_eq]
  exact A64.patterns.enter_runs

/-- `leave_runs` lifts from `A64.patterns.leave_runs` to `macosTarget`. -/
private theorem macos_leave_runs : macosTarget.LeaveRuns := by
  dsimp only [SelTarget.LeaveRuns]
  simp only [runsIn_eq]
  exact A64.patterns.leave_runs

/-- `setup_runs` lifts from `A64.patterns.setup_runs` to `macosTarget`. -/
private theorem macos_setup_runs : macosTarget.SetupRunsFor macosTarget.trapReady := by
  dsimp only [SelTarget.SetupRunsFor]
  simp only [inBody_eq, operandOk_eq, srcValue_eq, straight_eq, writes_eq]
  exact A64.patterns.setup_runs

/-- Pattern soundness for `macosTarget`, lifted from `A64.patterns`. -/
private theorem macos_patterns : macosTarget.Patterns where
  moveTo_runs := macos_moveTo_runs
  moveTo_noLabels := A64.patterns.moveTo_noLabels
  bin_runs := by
    simp only [inBody_eq, locOk_eq, operandOk_eq, srcValue_eq, keptHeld_eq, codeStepsIn_eq,
      spotValue_eq, patDone_eq]
    exact A64.patterns.bin_runs
  bin_labels := A64.patterns.bin_labels
  frameAddr_runs := by
    simp only [inBody_eq, locOk_eq, straight_eq, spotValue_eq, patDone_eq]
    exact A64.patterns.frameAddr_runs
  load_runs := by
    simp only [inBody_eq, locOk_eq, operandOk_eq, srcValue_eq, straight_eq, spotValue_eq,
      patDone_eq]
    exact A64.patterns.load_runs
  store_runs := by
    simp only [inBody_eq, operandOk_eq, srcValue_eq, straight_eq, regWrites_eq]
    exact A64.patterns.store_runs
  loadIdx_runs := by
    simp only [inBody_eq, locOk_eq, operandOk_eq, srcValue_eq, straight_eq, spotValue_eq,
      patDone_eq]
    exact A64.patterns.loadIdx_runs
  storeIdx_runs := by
    simp only [inBody_eq, operandOk_eq, srcValue_eq, straight_eq, regWrites_eq]
    exact A64.patterns.storeIdx_runs
  idx_noLabels := A64.patterns.idx_noLabels
  jnz_runs := by
    simp only [inBody_eq, locOk_eq, spotValue_eq, straight_eq, writes_eq]
    exact A64.patterns.jnz_runs
  jcmp_runs := by
    simp only [inBody_eq, operandOk_eq, srcValue_eq, straight_eq, writes_eq]
    exact A64.patterns.jcmp_runs
  pieces_noLabels := A64.patterns.pieces_noLabels
  enter_runs := macos_enter_runs
  leave_runs := macos_leave_runs
  ret_step := macos_directSteps.ret_step
  call_step := macos_directSteps.call_step
  ccall_step := macos_ccallSteps.ccall_step
  hccall_step := macos_ccallSteps.hccall_step
  setup_runs := macos_setup_runs
  trap_step := macos_directSteps.trap_step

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

/-- Post-state of a single `macosStep` executing a libSystem service stub. -/
private def serviceStubNext (entry : MachState) (retAddr res : BitVec 64) (out : CallOutcome 64)
    (number : Nat) (args : List (BitVec 64)) : MachState :=
  { regs := fun reg =>
      if reg = Reg.x0 then some res
      else if A64.callClobbered.contains reg then none else entry.regs reg
    pc := retAddr
    flags := Flags.undefined
    mem := out.mem
    world := out.world
    exitStatus := if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none }

/-- Data for a single `macosStep` at a libSystem service stub. This is data. -/
private structure ServiceStubStepData where
  /-- machine environment -/
  env : MachEnv
  /-- loaded Mach-O import table -/
  imports : List Loader.LoadedImport
  /-- loaded import stub at `entry.pc` -/
  imp : Loader.LoadedImport
  /-- Linux syscall number corresponding to `imp.symbol` -/
  number : Nat
  /-- syscall argument arity -/
  arity : Nat
  /-- machine state at stub entry -/
  entry : MachState
  /-- entry stack pointer -/
  sp : BitVec 64
  /-- return address in `x30` -/
  retAddr : BitVec 64
  /-- syscall argument words -/
  args : List (BitVec 64)
  /-- stack room required by the caller -/
  need : Nat
  /-- Linux syscall outcome on machine memory -/
  out : CallOutcome 64
  /-- single result word in `out.results` -/
  res : BitVec 64

/-- Preconditions for stepping a libSystem service stub in one `macosStep`. This is proof-only
evidence. -/
private structure ServiceStubStepReady (d : ServiceStubStepData) : Prop where
  /-- the environment uses the Linux syscall table -/
  syscalls : d.env.syscalls = SyscallSpec.linux
  /-- `d.imports.find?` at `d.imp.entry` returns `d.imp` -/
  found :
    d.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 d.imp.entry) = some d.imp
  /-- `d.imp.symbol` maps to Linux syscall `d.number` -/
  service : macosService d.imp.symbol = some d.number
  /-- `d.number` has arity `d.arity` -/
  arityEq : linuxSyscallArity d.number = some d.arity
  /-- `d.args` has length `d.arity` -/
  argsLen : d.args.length = d.arity
  /-- `d.entry` satisfies `EntryOk` at `d.imp.entry` -/
  entryOk : macosTarget.EntryOk d.imp.entry false d.args d.retAddr d.need d.entry d.sp
  /-- Linux syscall execution on `d.entry` produces `d.out` -/
  performed :
    SyscallSpec.linux.perform d.env.oracle d.entry.world d.entry.mem
        (BitVec.ofNat 64 d.number :: d.args) =
      some d.out
  /-- `d.out` returns the single result word `d.res` -/
  resList : d.out.results = [d.res]

/-- The first `d.arity` AArch64 syscall argument registers hold `d.args` at service stub entry. -/
private theorem callServiceStub_argRegs {d : ServiceStubStepData} (ready : ServiceStubStepReady d) :
    (A64.syscallArgRegs.take d.arity).mapM d.entry.regs = some d.args := by
  have har6 : d.arity ≤ 6 := (linuxSyscallArity_bounds ready.arityEq).2
  refine
    Backend.mapM_regs d.entry.regs (A64.syscallArgRegs.take d.arity) d.args
      (by
        simp [A64.syscallArgRegs, har6]
        exact ready.argsLen.symm)
      fun i hi1 hi2 => ?_
  have hi6 : i < 6 := by
    rw [List.length_take] at hi1
    have hlen6 : A64.syscallArgRegs.length = 6 := rfl
    omega
  have hreg :
    (A64.syscallArgRegs.take d.arity)[i] =
      (macosTarget.kit.conv.argRegs false)[i]'(by
          have hlen8 : (macosTarget.kit.conv.argRegs false).length = 8 := rfl
          omega) := by
    rw [List.getElem_take]
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      first
      | rfl
      | omega
  rw [hreg]
  exact
    ready.entryOk.args.regArgs i
      (by
        have hlen8 : (macosTarget.kit.conv.argRegs false).length = 8 := rfl
        omega)
      hi2

/-- Executing a libSystem service stub advances `macosStep` to `serviceStubNext` and preserves
`sp`. -/
private theorem callServiceStub_step {d : ServiceStubStepData} (ready : ServiceStubStepReady d) :
    macosStep d.env d.imports d.entry =
        some (serviceStubNext d.entry d.retAddr d.res d.out d.number d.args) ∧
      (serviceStubNext d.entry d.retAddr d.res d.out d.number d.args).regs Reg.sp = some d.sp := by
  have hargRegs := callServiceStub_argRegs ready
  have hperfSvc :
    Backend.performService d.env.syscalls d.env.oracle
        { regs := d.entry.regs, mem := d.entry.mem, world := d.entry.world } A64.syscallArgRegs
        d.number =
      some
        { result := d.res, mem := d.out.mem, world := d.out.world,
          exitStatus :=
            if linuxSyscallExits d.number then some ((d.args.headD 0).toNat % 256) else none } := by
    have hperf'' :
      d.env.syscalls.perform d.env.oracle d.entry.world d.entry.mem
          (BitVec.ofNat 64 d.number :: d.args) =
        some d.out := by
      rw [ready.syscalls]
      exact ready.performed
    have hres0' : d.out.results.head? = some d.res := by
      rw [ready.resList]
      rfl
    simp only [Backend.performService, bind, pure, ready.arityEq, Option.bind_some]
    erw [hargRegs]
    dsimp only [Option.bind]
    erw [hperf'']
    dsimp only [Option.bind]
    erw [hres0']
  refine ⟨?_, ?_⟩
  · unfold macosStep serviceStubNext
    have hrun : d.entry.exitStatus.isSome = false := by
      have hex : d.entry.exitStatus = none := ready.entryOk.running
      simp [hex]
    have hfind' :
      d.imports.find? (fun i => BitVec.ofNat 64 i.entry == d.entry.pc) = some d.imp := by
      have hpc64 : d.entry.pc = BitVec.ofNat 64 d.imp.entry := ready.entryOk.pc
      rw [hpc64]
      exact ready.found
    have hretAt : d.entry.regs Reg.x30 = some d.retAddr := ready.entryOk.retAt
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hfind', bind, pure, ready.service, hperfSvc,
      hretAt, Option.bind_some]
  · simp only [serviceStubNext, show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
      show A64.callClobbered.contains Reg.sp = false by decide, Bool.false_eq_true]
    exact ready.entryOk.spAt

/-- Context for proving that a loaded Mach-O libSystem stub realises its Linux syscall. This is
data. -/
private structure ServiceStubCtx where
  /-- machine environment -/
  env : MachEnv
  /-- loaded Mach-O import table -/
  imports : List Loader.LoadedImport
  /-- loaded import stub -/
  imp : Loader.LoadedImport
  /-- Linux syscall number corresponding to `imp.symbol` -/
  number : Nat
  /-- executable user code pieces -/
  code : List CodePiece
  /-- fallback call environment for non-service symbols -/
  calls : CallEnv macosTarget.wordBits
  /-- stack room required by the caller -/
  need : Nat

/-- Preconditions for `callServiceStub_realises`. This is proof-only evidence. -/
private structure ServiceStubReady (c : ServiceStubCtx) : Prop where
  /-- the environment uses the Linux syscall table -/
  syscalls : c.env.syscalls = SyscallSpec.linux
  /-- `c.imports.find?` at `c.imp.entry` returns `c.imp` -/
  found :
    c.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 c.imp.entry) = some c.imp
  /-- `c.imp.symbol` maps to Linux syscall `c.number` -/
  service : macosService c.imp.symbol = some c.number

/-- Call-site data for establishing `macosTarget.ExitOk` on a non-exiting libSystem stub step. This
is data. -/
private structure ServiceStubExitSite (c : ServiceStubCtx) where
  /-- machine state on entry to the stub -/
  entry : MachState
  /-- stack pointer on entry -/
  sp : BitVec 64
  /-- return address in `x30` -/
  retAddr : BitVec 64
  /-- return value placed in `x0` -/
  res' : BitVec 64
  /-- syscall arguments after the syscall number -/
  args : List (BitVec 64)
  /-- source Lin memory -/
  linMem : Memory
  /-- predicate identifying hidden stack bytes -/
  hidden : Nat → Bool
  /-- syscall outcome on `linMem` -/
  outcome : CallOutcome 64
  /-- syscall outcome on `entry.mem` -/
  out' : CallOutcome 64

/-- A non-exiting libSystem stub step satisfies `macosTarget.ExitOk`. -/
private theorem callServiceStub_exitOk {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (pv :
      SelTarget.PerformView SyscallSpec.linux c.env.oracle s.entry.world s.linMem s.entry.mem
        (fun a => s.hidden a || inRange (s.sp.toNat + macosTarget.retBytes - c.need) c.need a)
        (BitVec.ofNat 64 c.number :: s.args) s.outcome s.out')
    (hresList : s.out'.results = [s.res'])
    (hspKept :
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args).regs Reg.sp = some s.sp)
    (hex : linuxSyscallExits c.number = false) :
    macosTarget.ExitOk s.entry s.sp s.retAddr c.need s.hidden s.outcome
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args) := by
  let nextState := serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args
  have hkeptNC : ∀ r ∈ A64.target.keptRegs, r ≠ Reg.x0 ∧ A64.callClobbered.contains r = false := by
    decide
  have hres0 : s.outcome.results = [s.res'] := pv.results.symm.trans hresList
  exact
    { pc := rfl
      running := by simp [serviceStubNext, macosTarget, hex]
      spKept := by
        change nextState.regs Reg.sp = some (s.sp + BitVec.ofNat 64 0)
        simp only [BitVec.add_zero]
        exact hspKept
      kept := fun r hr => by
        obtain ⟨h1, h2⟩ := hkeptNC r hr
        change nextState.regs r = s.entry.regs r
        dsimp only [nextState, serviceStubNext]
        have hnotClob : A64.callClobbered.contains r ≠ true := by
          rw [h2]
          exact Bool.false_ne_true
        rw [ite_eq_right h1, ite_eq_right hnotClob]
      results := fun i hi1 _ => by
        obtain rfl : i = 0 := by
          rw [hres0] at hi1
          exact Nat.lt_one_iff.mp hi1
        have h0? : s.outcome.results[0]? = some s.res' := by
          rw [hres0]
          rfl
        have h0 : s.outcome.results[0] = s.res' :=
          Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans h0?)
        change nextState.regs Reg.x0 = some s.outcome.results[0]
        rw [h0]
        rfl
      world := pv.world
      mem := fun a ha => by
        have hv := pv.view
        dsimp only [nextState, serviceStubNext, macosTarget, A64.target] at ha hv ⊢
        cases hhid : s.hidden a
        · rw [ite_eq_right Bool.false_ne_true]
          exact hv.agree a (by simpa [hhid] using ha)
        · rw [ite_eq_left rfl]
          exact pv.hiddenEq a (by simp [hhid])
      regions := pv.regions
      defined := fun _ => rfl
      readable := fun a hra => by
        have hr1 := pv.view.readable a hra
        refine ⟨hr1.1, ?_⟩
        cases hh : s.hidden a <;> simp_all
      writable := pv.view.writable }

/-- Inputs for establishing `macosTarget.ExitedEarly` on an exiting libSystem stub call. This is a
mix of data and proof-only evidence. -/
private structure ServiceStubEarlyReady (c : ServiceStubCtx) (s : ServiceStubExitSite c) where
  /-- expected arity of Linux syscall `c.number` -/
  arity : Nat
  /-- unpacked syscall result and event -/
  pd : SelTarget.PerformData 64
  /-- `linuxSyscallArity c.number` equals `some arity` -/
  har : linuxSyscallArity c.number = some arity
  /-- `PerformView` connecting `s.linMem` and `s.entry.mem` -/
  pv :
    SelTarget.PerformView SyscallSpec.linux c.env.oracle s.entry.world s.linMem s.entry.mem
      (fun a => s.hidden a || inRange (s.sp.toNat + macosTarget.retBytes - c.need) c.need a)
      (BitVec.ofNat 64 c.number :: s.args) s.outcome s.out'
  /-- `PerformUnpacked` relating `s.out'` and `pd` -/
  pu :
    SelTarget.PerformUnpacked
      ⟨c.env.syscalls, c.env.oracle, s.entry.world, s.entry.mem, BitVec.ofNat 64 c.number :: s.args⟩
      s.out' pd
  /-- syscall `c.number` exits the process -/
  hex : linuxSyscallExits c.number = true

/-- An exiting libSystem stub step satisfies `macosTarget.ExitedEarly`. -/
private theorem callServiceStub_exitedEarly {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (r : ServiceStubEarlyReady c s) :
    macosTarget.ExitedEarly s.outcome
      (serviceStubNext s.entry s.retAddr r.pd.result s.out' c.number s.args) := by
  have hnum : (BitVec.ofNat 64 c.number).toNat = c.number :=
    Nat.mod_eq_of_lt
      (by
        have hlt := (linuxSyscallArity_bounds r.har).1
        omega)
  have hlist := r.pu.callShape.argsEq
  simp only [List.cons.injEq] at hlist
  obtain ⟨hnumEq, _⟩ := hlist
  refine
    ⟨by simp [serviceStubNext, macosTarget, r.hex], by
      dsimp [macosTarget]
      rw [← r.pv.world]
      exact List.prefix_refl _,
      ⟨(BitVec.ofNat 64 c.number).toNat, ?_, by
        rw [hnum]
        exact r.hex⟩⟩
  have hworldEq := r.pu.callShape.worldEq
  have hnameEq := r.pu.callShape.nameEq
  rw [← hnumEq] at hnameEq
  simp [serviceStubNext, macosTarget, hworldEq, hnameEq]

/-- A 1-step libSystem stub call keeps the stack pointer within `[sp - c.need, sp]`. -/
private theorem callServiceStub_spWithin {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (hstep :
      macosStep c.env c.imports s.entry =
        some (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args))
    (hspAt : s.entry.regs Reg.sp = some s.sp)
    (hspKept :
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args).regs Reg.sp = some s.sp)
    (hroom : c.need ≤ s.sp.toNat) :
    macosTarget.SpWithin (c.env, c.imports) s.entry 1 (s.sp.toNat + macosTarget.retBytes - c.need)
      (s.sp.toNat + macosTarget.retBytes) := by
  intro k next hk hstepN
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · cases hstepN
    exact
      ⟨s.sp, hspAt, by
        change s.sp.toNat + 0 - c.need ≤ s.sp.toNat
        omega, by
        change s.sp.toNat ≤ s.sp.toNat + 0
        omega⟩
  · simp only [SelTarget.stepN, Option.bind_eq_some_iff] at hstepN
    obtain ⟨_, hsub, hsubEq⟩ := hstepN
    cases hsubEq
    change macosStep c.env c.imports s.entry = some _ at hsub
    rw [hstep] at hsub
    cases hsub
    exact
      ⟨s.sp, hspKept, by
        change s.sp.toNat + 0 - c.need ≤ s.sp.toNat
        omega, by
        change s.sp.toNat ≤ s.sp.toNat + 0
        omega⟩

/-- Calling a loaded Mach-O libSystem stub realises the corresponding Linux syscall in at most 1
step. -/
private theorem callServiceStub_realises {c : ServiceStubCtx} (ready : ServiceStubReady c) :
    macosTarget.RealisesWithin (c.env, c.imports) c.code c.imp.entry c.need false (some 1)
      (fun _ _ world args mem outcome =>
        macosServiceCalls c.env.oracle c.calls c.imp.symbol world args mem = some outcome) := by
  intro entry sp retAddr args linMem hidden outcome _ hentry hview _ hcall
  simp only [macosServiceCalls, ready.service] at hcall
  split at hcall
  case isFalse => cases hcall
  case isTrue harity =>
    obtain ⟨arity, har, hlen⟩ := harity
    obtain ⟨out', pv⟩ :=
      SelTarget.perform_view (c :=
        ⟨SyscallSpec.linux, c.env.oracle, entry.world, linMem, BitVec.ofNat 64 c.number :: args⟩)
        (target := ⟨entry.mem, fun a => hidden a || inRange (sp.toNat + 0 - c.need) c.need a⟩) hview
        hcall
    have hperfEnv :
      c.env.syscalls.perform c.env.oracle entry.world entry.mem (BitVec.ofNat 64 c.number :: args) =
        some out' := by
      rw [ready.syscalls]
      exact pv.perform
    obtain ⟨pd, pu⟩ :=
      SelTarget.perform_unpacked (c :=
        ⟨c.env.syscalls, c.env.oracle, entry.world, entry.mem, BitVec.ofNat 64 c.number :: args⟩)
        hperfEnv
    obtain ⟨hstep, hspKept⟩ :=
      callServiceStub_step (d :=
        ⟨c.env, c.imports, c.imp, c.number, arity, entry, sp, retAddr, args, c.need, out',
          pd.result⟩)
        ⟨ready.syscalls, ready.found, ready.service, har, hlen, hentry, pv.perform,
          pu.callShape.resultsEq⟩
    let s : ServiceStubExitSite c :=
      ⟨entry, sp, retAddr, pd.result, args, linMem, hidden, outcome, out'⟩
    let nextState := serviceStubNext entry retAddr pd.result out' c.number args
    refine
      ⟨1, nextState, by simp [SelTarget.stepN, macosTarget, hstep, nextState], ?_,
        callServiceStub_spWithin (s := s) hstep hentry.spAt hspKept hentry.stackRoom.1, fun _ hb =>
        by
        cases hb
        exact Nat.le_refl 1⟩
    cases hex : linuxSyscallExits c.number
    · exact Or.inl (callServiceStub_exitOk (s := s) pv pu.callShape.resultsEq hspKept hex)
    · exact Or.inr (callServiceStub_exitedEarly (s := s) ⟨arity, pd, har, pv, pu, hex⟩)

/-- Every step of `macosStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
private theorem macosStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {imports : List Loader.LoadedImport} {state next : MachState}
    (stepped : macosStep env imports state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold macosStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := step_events stepped
      rw [hrun] at h
      exact h
    · rename_i imp _
      cases hsvc : macosService imp.symbol with
      | none => simp [hsvc] at stepped
      | some number =>
        cases hperf :
          Backend.performService env.syscalls env.oracle ⟨state.regs, state.mem, state.world⟩
            A64.syscallArgRegs number with
        | none => simp [hsvc, hperf] at stepped
        | some effect =>
          cases hret : state.regs Reg.x30 with
          | none => simp [hsvc, hret] at stepped
          | some
            retAddr =>
            simp only [hsvc, hperf, hret, bind, pure, Option.bind_some,
              Option.some.injEq] at stepped
            subst stepped
            have _ := hs
            obtain ⟨event, hworld, hstepEv⟩ := A64.performService_events hperf
            exact ⟨rfl, [event], hworld, hstepEv⟩

/-- An ended macOS process takes no step. -/
private theorem macosStep_ended {env : MachEnv} {imports : List Loader.LoadedImport}
    {state : MachState} (halted : state.exitStatus.isSome = true) :
    macosStep env imports state = none := by simp [macosStep, halted]

/-! ## Mach-O link and load layout -/

/-- Inputs identifying a linked and loaded Mach-O executable. This is data. -/
private structure MacosLoadInputs where
  /-- object files passed to the Mach-O linker -/
  objects : List Obj.Object
  /-- linker options passed to `ObjectFormat.macho.link` -/
  opts : Linker.LinkOptions
  /-- linked Mach-O image -/
  image : Obj.Image
  /-- loader configuration -/
  config : Loader.LoadConfig
  /-- loaded process image -/
  loaded : Loader.Loaded

/-- The link and loader state for a Mach-O executable linked from `inp.objects`: the underlying base
`LoadedLink` on `baseImage`, the Mach-O `LinkedImports` evidence, the code and slot bases of the
four libSystem stubs, and the `ImageFits` / `ImportsFit` facts from `MachO.load`. This is a mix of
data and proof-only evidence. -/
private structure MacosLoadedLink (inp : MacosLoadInputs) where
  /-- AArch64 import thunk template used by `Linker.linkImports` -/
  thunk : Linker.Thunk
  /-- base linked image before attaching Mach-O import descriptors -/
  baseImage : Obj.Image
  /-- symbol resolution produced by the base linker -/
  resolution : Linker.Resolution
  /-- kind runs computed by the base linker -/
  runs : List Linker.KindRun
  /-- virtual base address of the four libSystem stub thunks -/
  code : Nat
  /-- virtual base address of the four libSystem import slots -/
  slots : Nat
  /-- underlying `LoadedLink` for `baseImage` -/
  link : Link.LoadedLink
  /-- `link.resolution` equals `resolution` -/
  resolutionEq : link.resolution = resolution
  /-- `link.opts` equals `MachO.linkOptions inp.opts` -/
  optsEq : link.opts = MachO.linkOptions inp.opts
  /-- primary `__TEXT` segment of `inp.image` -/
  codeSeg : Obj.Segment
  /-- remaining segments of `inp.image` after `codeSeg` -/
  restSegs : List Obj.Segment
  /-- `__DATA` segment holding the import slots -/
  dataSeg : Obj.Segment
  /-- `link.objects` prepends the synthetic libSystem import object to `inp.objects` -/
  objectsEq :
    link.objects = Linker.importObject .aarch64 thunk MachO.libSystemImports :: inp.objects
  /-- `inp.opts.prelude` is empty -/
  preludeEq : inp.opts.prelude = []
  /-- `link.image` equals `baseImage` -/
  imageEq : link.image = baseImage
  /-- `link.config` equals `inp.config` -/
  configEq : link.config = inp.config
  /-- `Linker.LinkedImports` evidence connecting `baseImage` and `inp.image` -/
  linkedImports :
    Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image thunk baseImage
      resolution runs code slots
  /-- `inp.loaded` is `Loader.Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loader.Loaded.ofImage inp.config inp.image
  /-- the loaded stack satisfies `Loader.StackPlaced 0` -/
  stackPlaced : Loader.StackPlaced 0 inp.config inp.loaded
  /-- `inp.image` fits the Mach-O writer layout -/
  imageFits : MachO.ImageFits inp.image codeSeg restSegs
  /-- the four libSystem imports fit in `codeSeg` and `dataSeg` -/
  importsFit : MachO.ImportsFit inp.image codeSeg dataSeg
  /-- `inp.loaded.mappings` equals `link.loaded.mappings` -/
  mappingsEq : inp.loaded.mappings = link.loaded.mappings
  /-- `inp.loaded.executableRegions` equals `link.loaded.executableRegions` -/
  execRegionsEq : inp.loaded.executableRegions = link.loaded.executableRegions
  /-- `inp.loaded.memory.regions` equals `link.loaded.memory.regions` -/
  memRegionsEq : inp.loaded.memory.regions = link.loaded.memory.regions
  /-- `inp.loaded.entry` equals `link.bias + baseImage.entry` -/
  entryEq : inp.loaded.entry = link.bias + baseImage.entry
  /-- `inp.loaded.stackPointer` equals `inp.config.stackTop` -/
  spEq : inp.loaded.stackPointer = inp.config.stackTop
  /-- each AArch64 libSystem stub thunk is 24 bytes long -/
  thunkLen : thunk.bytes.length = 24
  /-- the stub code starts at `codeSeg.vaddr` -/
  codeEqVaddr : code = codeSeg.vaddr

/-- Intermediate Mach-O base-link outputs produced by `Linker.linkImports`. This is data. -/
private structure MacosImportData where
  /-- AArch64 import thunk template -/
  thunk : Linker.Thunk
  /-- base linked image before attaching Mach-O import descriptors -/
  baseImage : Obj.Image
  /-- symbol resolution produced by the base linker -/
  resolution : Linker.Resolution
  /-- kind runs computed by the base linker -/
  runs : List Linker.KindRun
  /-- virtual base address of the four libSystem stub thunks -/
  code : Nat
  /-- virtual base address of the four libSystem import slots -/
  slots : Nat

/-- The loaded Mach-O image shares mappings, executable regions, and memory regions with the base
loaded image. -/
private theorem macos_loaded_regions_eq {inp : MacosLoadInputs} {d : MacosImportData}
    (hli :
      Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image d.thunk d.baseImage
        d.resolution d.runs d.code d.slots)
    (hloaded : inp.loaded = Loader.Loaded.ofImage inp.config inp.image)
    (himpFalse : inp.image.imports.isEmpty = false)
    (hbaseEmpty : d.baseImage.imports.isEmpty = true) :
    let baseLoaded := Loader.Loaded.ofImage inp.config d.baseImage
    inp.loaded.mappings = baseLoaded.mappings ∧
      inp.loaded.executableRegions = baseLoaded.executableRegions ∧
      inp.loaded.memory.regions = baseLoaded.memory.regions := by
  dsimp only
  rw [hloaded]
  dsimp only [Loader.Loaded.ofImage]
  rw [hli.segments, hli.entry, hli.positionIndependent, hbaseEmpty, himpFalse]
  simp only [ite_eq_right Bool.false_ne_true, Loader.Loaded.ofSegments]
  exact ⟨rfl, rfl, rfl⟩

/-- The AArch64 libSystem thunk template is 24 bytes long. -/
private theorem macos_thunk_len {opts : Linker.LinkOptions} {thunk : Linker.Thunk}
    (hthunk : Linker.thunkOf (MachO.linkOptions opts).machine = some thunk) :
    thunk.bytes.length = 24 := by
  simp only [MachO.linkOptions, Linker.thunkOf, Option.some.injEq] at hthunk
  rw [← hthunk]
  decide

/-- Proof-only obligations for constructing the base `Link.LoadedLink` underneath a Mach-O image. -/
private structure MacosBaseLinkReady (inp : MacosLoadInputs) (d : MacosImportData) : Prop where
  /-- `inp.opts.prelude` is empty -/
  preludeEq : inp.opts.prelude = []
  /-- `Linker.LinkedImports` evidence for `d` -/
  linkedImports :
    Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image d.thunk d.baseImage
      d.resolution d.runs d.code d.slots
  /-- `inp.loaded` is `Loader.Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loader.Loaded.ofImage inp.config inp.image
  /-- `inp.image` has non-empty imports -/
  impFalse : inp.image.imports.isEmpty = false
  /-- `d.baseImage` has empty imports -/
  baseEmpty : d.baseImage.imports.isEmpty = true
  /-- loaded mappings of `inp.loaded` are disjoint -/
  disjoint : Loader.disjointRegions (inp.loaded.mappings.map Loader.Mapping.region) = true
  /-- loaded mappings of `inp.loaded` satisfy Mach-O size bounds -/
  sized :
    ∀ mp ∈ inp.loaded.mappings,
      mp.bytes.length ≤ mp.region.size ∧ mp.region.base + mp.region.size ≤ 2 ^ 47
  /-- load bias is 16 KiB aligned -/
  bias16 : inp.config.loadBias % 16384 = 0

/-- The base `Link.LoadedLink` for `d.baseImage` underlying a linked and loaded Mach-O image. -/
private def macosBaseLoadedLink {inp : MacosLoadInputs} {d : MacosImportData}
    (ready : MacosBaseLinkReady inp d) : Link.LoadedLink :=
  let baseObjs := Linker.importObject .aarch64 d.thunk MachO.libSystemImports :: inp.objects
  have hobjs :
    Linker.importObject (MachO.linkOptions inp.opts).machine d.thunk
            (MachO.linkOptions inp.opts).imports ::
          (MachO.linkOptions inp.opts).prelude ++
        inp.objects =
      baseObjs := by
    simp [baseObjs, MachO.linkOptions, ready.preludeEq]
  have hloadedEq :=
    macos_loaded_regions_eq ready.linkedImports ready.loadedIs ready.impFalse ready.baseEmpty
  { objects := baseObjs
    opts := MachO.linkOptions inp.opts
    image := d.baseImage
    resolution := d.resolution
    config := inp.config
    loaded := Loader.Loaded.ofImage inp.config d.baseImage
    linked := by
      rw [← hobjs]
      exact ready.linkedImports.baseOk
    resolved := by
      have h := ready.linkedImports.resolved
      rw [ready.linkedImports.runsIs] at h
      simpa [hobjs] using h
    state := by simp [Loader.Loaded.ofImage, ready.baseEmpty]
    disjoint := by
      rw [← hloadedEq.1]
      exact ready.disjoint
    sized := fun mp hmp => by
      apply ready.sized mp
      rw [hloadedEq.1]
      exact hmp
    biasAligned := fun _ => by
      change inp.config.loadBias % 4096 = 0
      have := ready.bias16
      omega }

/-- Constructing `MacosLoadedLink` from `ObjectFormat.macho.link` and `MachO.load`. -/
private theorem macosLoadedLink_of {inp : MacosLoadInputs} (hpre : inp.opts.prelude = [])
    (hlink : ObjectFormat.macho.link inp.objects inp.opts = .ok inp.image)
    (hload :
      ObjectFormat.macho.load inp.config (ObjectFormat.macho.writeExecutable inp.image) =
        .ok inp.loaded) :
    Nonempty (MacosLoadedLink inp) := by
  simp only [ObjectFormat.macho, bind, Except.bind, Pure.pure, Except.pure] at hlink hload
  split at hlink
  · cases hlink
  · rename_i imgRes hlinkImp
    split at hlink
    · cases hlink
    · cases hlink
      rename_i hfitsNeg
      have hfits : MachO.imageFits inp.image = true := by simpa using hfitsNeg
      rcases Linker.linkImports_ok hlinkImp with ⟨hnoImp, -⟩ |
        ⟨_, thunk, baseImage, resolution, runs, code, slots, hli⟩
      · simp [MachO.linkOptions, MachO.libSystemImports] at hnoImp
      · let d : MacosImportData := ⟨thunk, baseImage, resolution, runs, code, slots⟩
        obtain ⟨codeSeg, restSegs, himgFits⟩ := MachO.imageFits_fits hfits
        have himpLen : inp.image.imports.length = 4 := by
          rw [hli.importsLength]
          rfl
        rcases himgFits.imports with himpNil | ⟨dataSeg, himpFit⟩
        · simp [himpNil] at himpLen
        · have hloaded := MachO.load_executableBytes hfits inp.loaded hload
          obtain ⟨hdisj, hsized⟩ := MachO.load_mappings hfits hload
          have hcodeEq : code = codeSeg.vaddr := by
            have h1 :=
              (hli.importEach 0 (by omega)
                  (by
                    rw [← hli.importsLength]
                    omega)).2.2.1
            have h2 := (himpFit.each 0 (by omega)).1
            omega
          obtain ⟨_, baseSpec⟩ := Linker.link_spec ⟨_, _, _, hli.baseOk⟩
          have himpFalse : inp.image.imports.isEmpty = false := by
            cases h : inp.image.imports <;> simp_all
          have hbaseEmpty : baseImage.imports.isEmpty = true := by
            rw [baseSpec.noImports]
            rfl
          have hloadedEq := macos_loaded_regions_eq (d := d) hli hloaded himpFalse hbaseEmpty
          let hbaseLink :=
            macosBaseLoadedLink (d := d)
              ⟨hpre, hli, hloaded, himpFalse, hbaseEmpty, hdisj, hsized,
                MachO.load_bias_aligned hload⟩
          have hbiasEq :
            (if inp.image.positionIndependent then inp.config.loadBias else 0) =
              hbaseLink.bias := by
            unfold Link.LoadedLink.bias
            dsimp only [hbaseLink, macosBaseLoadedLink, d]
            rw [hli.positionIndependent]
            rfl
          refine
            ⟨⟨thunk, baseImage, resolution, runs, code, slots, hbaseLink, rfl, rfl, codeSeg,
                restSegs, dataSeg, rfl, hpre, rfl, rfl, hli, hloaded, MachO.load_stackPlaced hload,
                himgFits, himpFit, hloadedEq.1, hloadedEq.2.1, hloadedEq.2.2, ?_, ?_,
                macos_thunk_len hli.thunkIs, hcodeEq⟩⟩
          · rw [hloaded]
            simp [Loader.Loaded.ofImage, himpFalse, hli.entry, hbiasEq]
            rfl
          · rw [hloaded]
            simp [Loader.Loaded.ofImage, Loader.Loaded.ofSegments, himpFalse]

namespace MacosLoadedLink

/-- All user-code pieces of a Mach-O executable, lying strictly above the 4 libSystem stubs. -/
private def userCode {inp : MacosLoadInputs} (m : MacosLoadedLink inp) : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 96 ≤ p.base)

/-- The linked Mach-O image carries exactly the four libSystem imports. -/
private theorem imports_four {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.image.imports.length = 4 ∧ inp.image.imports.isEmpty = false := by
  have hlen : inp.image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]
    rfl
  exact ⟨hlen, by cases h : inp.image.imports <;> simp_all⟩

/-- The load bias of `inp.image` agrees with `m.link.bias`. -/
private theorem bias_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    (if inp.image.positionIndependent then inp.config.loadBias else 0) = m.link.bias := by
  unfold Link.LoadedLink.bias
  rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]

/-- The segments of `m.link.image` split into `m.codeSeg :: m.restSegs`. -/
private theorem segments_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.link.image.segments = m.codeSeg :: m.restSegs := by
  rw [m.imageEq, ← m.linkedImports.segments]
  exact m.imageFits.segments.1

/-- The unique `.text` segment of `m.link.image` is `m.codeSeg`. -/
private theorem codeSeg_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {seg : Obj.Segment}
    (hseg : seg ∈ m.link.image.segments) (hk : seg.kind = .text) : seg = m.codeSeg := by
  rw [m.segments_eq] at hseg
  exact (List.mem_cons.mp hseg).elim id fun hrest => absurd hk (m.imageFits.segments.2.2 seg hrest)

/-- The loaded import table maps each image import to its biased thunk address. -/
private theorem impList_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.loaded.imports =
      inp.image.imports.map fun imp =>
        { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  simpa [Loader.Loaded.ofImage, m.imports_four.2, m.bias_eq] using
    congrArg Loader.Loaded.imports m.loadedIs

/-- Bounds and exact addresses of the four loaded Mach-O libSystem stubs. -/
private theorem imports_bounds {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.loaded.imports.length = 4 ∧
      (∀ (i : Nat) (hi4 : i < 4) (hi : i < inp.loaded.imports.length),
        inp.loaded.imports[i].symbol = MachO.libSystemImports[i].symbol ∧
          inp.loaded.imports[i].entry = m.link.bias + m.code + 24 * i ∧
          m.link.bias + m.code ≤ inp.loaded.imports[i].entry ∧
          inp.loaded.imports[i].entry + 24 ≤ m.link.bias + m.code + 96) ∧
      m.link.bias + m.code + 96 ≤ 2 ^ 47 := by
  have himpLen := m.imports_four.1
  refine ⟨by rw [m.impList_eq, List.length_map, himpLen], fun i hi4 hi => ?_, ?_⟩
  · have hie :=
      m.linkedImports.importEach i (by omega)
        (by
          rw [← m.linkedImports.importsLength]
          omega)
    simp only [m.impList_eq, List.getElem_map, hie.2.1, hie.2.2.1, m.thunkLen]
    exact ⟨rfl, by omega, by omega, by omega⟩
  · have hmap :=
      (m.link.segment_mapped
          (by
            rw [m.segments_eq]
            exact .head _)).2
    have hroom := m.importsFit.room.1
    have himpSz : MachO.stubSize * inp.image.imports.length = 96 := by
      rw [himpLen]
      rfl
    rw [m.codeEqVaddr]
    omega

/-- Finding a loaded Mach-O import by its 64-bit entry address uniquely returns `imp`. -/
private theorem find_import {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {imp : Loader.LoadedImport} (hmem : imp ∈ inp.loaded.imports) :
    inp.loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have hbi := hbounds i (by omega) hi
  have hbj := hbounds j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inp.loaded.imports[i].entry < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : inp.loaded.imports[j].entry < 2 ^ 64)] at hnat
  omega

/-- The unique `__DATA` segment `m.dataSeg` lies in `m.restSegs`, separate from `m.codeSeg`. -/
private theorem dataSeg_in_restSegs {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.dataSeg ∈ m.restSegs := by
  have hdataMemF :=
    List.mem_filter.mp
      (by
        rw [m.importsFit.unique]
        exact .head _ : m.dataSeg ∈ _)
  have hdataIn : m.dataSeg ∈ m.codeSeg :: m.restSegs := by
    rw [← m.imageFits.segments.1]
    exact hdataMemF.1
  exact
    (List.mem_cons.mp hdataIn).elim
      (fun heq => by
        exfalso
        have hkind := m.imageFits.segments.2.1
        rw [← heq, of_decide_eq_true hdataMemF.2] at hkind
        cases hkind)
      id

/-- Text bytes in `inp.loaded.memory` agree with `m.link.loaded.memory`, because import slots live
in `__DATA`. -/
private theorem text_bytes_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {addr : Nat}
    (hlo : m.link.bias + m.codeSeg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + m.codeSeg.vaddr + m.codeSeg.bytes.length) :
    inp.loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  have hdataRest := m.dataSeg_in_restSegs
  have hdisj := m.link.disjoint
  rw [m.link.loaded_eq, m.segments_eq] at hdisj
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
          rw [m.segments_eq]
          exact .head _)).2.1
  have hdataSz :=
    (m.link.segment_mapped
        (by
          rw [m.segments_eq]
          exact .tail _ hdataRest)).2.1
  have ⟨himpLen, himpFalse⟩ := m.imports_four
  have hdataRoom := m.importsFit.room.2
  have hnotSlot :
    (inp.image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq,
      (m.importsFit.each i hi).2.1] at hin
    have hov :
      Loader.regionsOverlap (Loader.imageMapping m.link.bias m.codeSeg).region
          (Loader.imageMapping m.link.bias m.dataSeg).region =
        true := by
      unfold Loader.regionsOverlap Loader.imageMapping
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    simp [hov] at hnoOv
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loader.Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, m.bias_eq,
    Loader.slotBytes, hnotSlot, Loader.Loaded.ofSegments, m.imageEq, m.configEq,
    ← m.linkedImports.segments]

/-- Witness unpacking a code piece from `Link.LoadedLink.textCode`. This is data. -/
private structure TextCodeWitness where
  /-- source text segment -/
  seg : Obj.Segment
  /-- starting byte offset within `seg` -/
  low : Nat
  /-- byte length of the code slice -/
  count : Nat

/-- Proof-only evidence that `piece` arises from `w` inside `m.link.textCode`. -/
private structure TextCodePiece (m : Link.LoadedLink) (piece : CodePiece) (w : TextCodeWitness) :
    Prop where
  /-- `w.seg` is a segment of `m.image` -/
  inSegs : w.seg ∈ m.image.segments
  /-- `w.seg` is a `.text` segment -/
  isText : w.seg.kind = .text
  /-- `w.low` lies within `w.seg.bytes.length` -/
  lowLe : w.low ≤ w.seg.bytes.length
  /-- `w.low + w.count` lies within `w.seg.bytes.length` -/
  countLe : w.low + w.count ≤ w.seg.bytes.length
  /-- `piece` equals the slice at `m.bias + w.seg.vaddr + w.low` of length `w.count` -/
  pieceEq :
    piece =
      { base := m.bias + w.seg.vaddr + w.low
        bytes := (w.seg.bytes.drop w.low).take w.count }

/-- Every piece of `m.textCode` comes from a `.text` segment slice described by `TextCodePiece`. -/
private theorem textCode_witness {m : Link.LoadedLink} {piece : CodePiece}
    (hp : piece ∈ m.textCode) : ∃ w : TextCodeWitness, TextCodePiece m piece w := by
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  obtain ⟨seg, hsegKind, hlowMem⟩ := hp
  obtain ⟨low, hlowRange, hcountMem⟩ := hlowMem
  simp only [List.mem_map, List.mem_range] at hlowRange hcountMem
  obtain ⟨count, hcountRange, hpieceEq⟩ := hcountMem
  exact
    ⟨⟨seg, low, count⟩,
      { inSegs := hsegKind.1
        isText := hsegKind.2
        lowLe := by
          dsimp only
          omega
        countLe := by
          dsimp only
          omega
        pieceEq := hpieceEq.symm }⟩

/-- Every piece of `m.userCode` is placed and executable under `macosTarget` on
`(env, inp.loaded.imports)`. -/
private theorem userCode_in {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {env : MachEnv}
    (hexec :
      ∀ addr count,
        MachEnv.executable env addr count =
          (List.range count).all fun i =>
            inp.loaded.executableRegions.any fun x => x.contains (addr + i)) :
    macosTarget.CodeIn (env, inp.loaded.imports) inp.loaded.memory m.userCode := by
  have hbaseIn : A64.link.CodeIn env m.link.loaded.memory m.link.textCode :=
    m.link.textCode_in
      (fun addr count => by simpa [A64.link, m.execRegionsEq] using hexec addr count)
      (by cases m.link.opts.machine <;> decide)
  intro piece hp
  simp only [userCode, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨htc, habove⟩ := hp
  have hpBase := hbaseIn piece htc
  obtain ⟨w, hw⟩ := textCode_witness htc
  have hsegEq := m.codeSeg_eq hw.inSegs hw.isText
  have hpieceEq := hw.pieceEq
  have hlowLe := hw.lowLe
  have hcountLe := hw.countLe
  rw [hsegEq] at hpieceEq hlowLe hcountLe
  subst hpieceEq
  have hlen : (List.take w.count (List.drop w.low m.codeSeg.bytes)).length = w.count := by
    simp
    omega
  have hread :
    inp.loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + w.low) w.count =
      m.link.loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + w.low) w.count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq (by omega)
        (by
          have hlt := List.mem_range.mp hi
          omega)
  have hfree :
    macosImportFree inp.loaded.imports (m.link.bias + m.codeSeg.vaddr + w.low) w.count = true := by
    rw [macosImportFree, List.all_eq_true]
    intro imp himp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
    obtain ⟨_, hbounds, hlt47⟩ := m.imports_bounds
    have hb := hbounds idx (by omega) hidx
    have himpLt : inp.loaded.imports[idx].entry < 2 ^ 64 := by omega
    rw [m.codeEqVaddr] at hb hlt47 habove
    dsimp only at habove
    simp [Backend.inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himpLt]
    omega
  refine
    ⟨by
      rw [hlen, hread]
      simpa [hlen] using hpBase.bytesAt, by
      simp only [macosTarget, Bool.and_eq_true, hexec, hlen, m.execRegionsEq]
      exact ⟨by simpa [A64.link, hexec, m.execRegionsEq, hlen] using hpBase.fetchable, hfree⟩,
      fun i hi => by
      simp only [Memory.writable, m.memRegionsEq]
      exact hpBase.readOnly i hi, hpBase.noWrap⟩

/-- Every piece of `m.userCode` lies strictly below `2 ^ 64`. -/
private theorem userCode_lt_2p64 {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {piece : CodePiece} (hp : piece ∈ m.userCode) : piece.base < 2 ^ 64 := by
  simp only [userCode, List.mem_filter] at hp
  obtain ⟨w, hw⟩ := textCode_witness hp.1
  have hmap := (m.link.segment_mapped hw.inSegs).2
  have hlowLe := hw.lowLe
  rw [hw.pieceEq]
  dsimp only
  omega

/-- Proof-only evidence that a placed user function lives in `m.userCode` strictly above the four
libSystem stubs. -/
private structure UserFnPlaced {inp : MacosLoadInputs} (m : MacosLoadedLink inp) (fn : PlacedFn)
    (addr : Nat) (bytes : List UInt8) : Prop where
  /-- `fn.name` resolves to `addr` -/
  symbol : m.link.symbolAddr fn.name = some addr
  /-- `addr` is aligned to `A64.target.codeAlign` -/
  aligned : A64.target.codeAlign ∣ addr
  /-- `addr` lies strictly above the four 24-byte libSystem stubs -/
  aboveStubs : m.link.bias + m.code + 96 ≤ addr
  /-- every loaded import entry lies strictly below `addr` -/
  aboveImports : ∀ imp ∈ inp.loaded.imports, imp.entry < addr
  /-- patching `fn.asm` at `addr` yields `bytes` -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = m.link.symbolAddr → patchedBytes placement fn.asm = some bytes
  /-- the patched code piece belongs to `m.userCode` -/
  inUserCode : { base := addr, bytes } ∈ m.userCode

/-- Inputs for placing a single user function from `inp.objects` into `m.userCode`. This is a mix
of data and proof-only evidence. -/
private structure UserFnReq (inp : MacosLoadInputs) where
  /-- index of the source object in `inp.objects` -/
  position : Nat
  /-- source object file -/
  obj : Obj.Object
  /-- placed function within `obj` -/
  fn : PlacedFn
  /-- `obj` sits at `position` in `inp.objects` -/
  atPos : inp.objects[position]? = some obj
  /-- `fn` is placed in `obj` under `A64.link.textLayout` -/
  placed : FnPlaced A64.link.textLayout obj fn
  /-- every relocation of `fn.asm` is PC-relative and fits inside `fn.asm.bytes` -/
  relocs :
    ∀ r ∈ fn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length

/-- Every valid function in `inp.objects` is placed in `m.userCode` strictly above all 4 libSystem
stubs. -/
private theorem fn_placed_user {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    (req : UserFnReq inp) : ∃ addr bytes, UserFnPlaced m req.fn addr bytes := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := A64.link.textLayout)
      ⟨req.position + 1, req.obj, req.fn, by
        rw [m.objectsEq]
        exact req.atPos, req.placed, req.relocs, by decide, by decide⟩
  obtain ⟨secBytes, hsec⟩ := req.placed.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp req.placed.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove (by simpa [MachO.linkOptions, m.preludeEq] using req.atPos)
      (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsec.1]
        rfl : req.obj.sections[0]? = some ⟨".text", .text, A64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr req.fn.name = some (m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol
  rw [hexAddrSym] at hfatSym
  cases hfatSym
  have habove : m.link.bias + m.code + 96 ≤ m.link.bias + ex.addr := by
    rw [hexAddr]
    rw [m.thunkLen, show (MachO.linkOptions inp.opts).imports.length = 4 from rfl] at hsymAbove
    omega
  refine
    ⟨m.link.bias + ex.addr, bytes,
      { symbol := hexAddrSym
        aligned := Nat.dvd_trans (by decide : 4 ∣ 16) hfat.aligned
        aboveStubs := habove
        aboveImports := fun imp himp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
          have hlen4 := m.imports_bounds.1
          have hb := (m.imports_bounds.2.1 i (by omega) hi).2.2.2
          omega
        patched := hfat.patched
        inUserCode := by
          simp only [userCode, List.mem_filter, decide_eq_true_eq]
          exact ⟨hfat.piece, habove⟩ }⟩

/-- For each import index `i`, `m.linkedImports.importEach` yields the export entry at
`inp.image.imports[i].thunk` in `m.link.resolution.exports`. -/
private theorem linkedImports_export_at {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {i : Nat}
    (hi : i < inp.image.imports.length) :
    ∃ ex,
      m.link.resolution.exports.find? (fun ex => decide (ex.name = inp.image.imports[i].symbol)) =
          some ex ∧
        ex.addr = inp.image.imports[i].thunk := by
  have hie :=
    m.linkedImports.importEach i hi
      (by
        rw [← m.linkedImports.importsLength]
        omega)
  dsimp only at hie
  have ⟨_, _, hThunkTail⟩ := hie
  have ⟨_, _, hSymAndEx⟩ := hThunkTail
  obtain ⟨ex, hexFind, hexRest⟩ := hSymAndEx.2
  rw [m.resolutionEq]
  exact ⟨ex, hexFind, hexRest.1⟩

/-- Each loaded Mach-O import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
private theorem import_symbolAddr {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {imp : Loader.LoadedImport} (hmem : imp ∈ inp.loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImp : i < inp.image.imports.length := by
    have h4 := m.imports_four.1
    have hb := m.imports_bounds.1
    omega
  obtain ⟨ex, hexFind, hexAddr⟩ := m.linkedImports_export_at hiImp
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImp, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]
  simp only [Link.LoadedLink.symbolAddr, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `inp.opts.entry` resolves to `inp.loaded.entry` in `m.link.symbolAddr`. -/
private theorem entry_symbolAddr {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.link.symbolAddr inp.opts.entry = some inp.loaded.entry := by
  obtain ⟨linkData, linkSpec⟩ := Linker.link_spec ⟨_, _, _, m.linkedImports.baseOk⟩
  have hresOk := linkSpec.resolved
  have hexFind := linkSpec.entryFound
  have hexEntry := linkSpec.imageEntry
  have hres1 := m.link.resolved
  rw [m.objectsEq, m.optsEq] at hres1
  simp only [MachO.linkOptions, m.preludeEq] at hresOk hres1
  simp only [List.singleton_append] at hresOk
  rw [hresOk] at hres1
  have hResEq : linkData.resolution = m.link.resolution := Except.ok.inj hres1
  dsimp only at hexFind hexEntry
  rw [hResEq, show (MachO.linkOptions inp.opts).entry = inp.opts.entry from rfl] at hexFind
  rw [m.entryEq]
  simp [Link.LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Proof-only evidence that `inp` matches the objects, options, and image of `built`. -/
private structure MacosBuildInputs (inp : MacosLoadInputs) (built : Link.Build) : Prop where
  /-- the build objects match `inp.objects` -/
  objectsEq : built.objects = inp.objects
  /-- `inp.opts` uses entry `"_start"` and `built.cSymbols` -/
  optsEq : inp.opts = { entry := "_start", cSymbols := built.cSymbols }
  /-- the built image matches `inp.image` -/
  imageEq : built.image = inp.image

/-- Under a Mach-O link, `Build.cAddress` equals `m.link.symbolAddr`. -/
private theorem symbolAddr_eq_cAddress {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {built : Link.Build} (hb : MacosBuildInputs inp built) (sym : String) :
    Link.Build.cAddress macosToolchain built inp.config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  have hopts' : { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } = inp.opts := by
    rw [hb.optsEq]
    rfl
  have hresIn :
    macosToolchain.objectFormat.resolveInputs built.objects
        { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } =
      (m.link.objects, m.link.opts) := by
    rw [hb.objectsEq, hopts']
    simp only [macosToolchain, ObjectFormat.macho, Linker.linkImportInputs]
    have hth : Linker.thunkOf (MachO.linkOptions inp.opts).machine = some m.thunk := by
      simpa [MachO.linkOptions] using m.linkedImports.thunkIs
    rw [show (MachO.linkOptions inp.opts).imports.isEmpty = false from rfl, hth]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [m.objectsEq, m.optsEq]
    simp only [MachO.linkOptions, m.preludeEq]
    rfl
  have hsym :
    Link.symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold Link.symbolAddress Link.symbolExports Link.exportAddress
    rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Linker.Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]
            simp]
  rw [hresIn]
  dsimp only
  rw [hsym, hb.imageEq, m.bias_eq]
  unfold Link.LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end MacosLoadedLink

/-! ## `macosLink` and Core / Flat realisation -/

/-- The link target for `arm64-macos`, backing `A64.macos`. -/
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

/-- A Linux syscall performed via `SyscallSpec.linux.perform` appends to `world` and preserves
memory regions. -/
private theorem perform_appends_regions {oracle : Oracle} {world : World} {mem : Memory}
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (h : SyscallSpec.linux.perform oracle world mem args = some out) :
    world <+: out.world ∧ out.mem.regions = mem.regions := by
  cases args with
  | nil => simp [SyscallSpec.perform] at h
  | cons _ _ =>
    simp only [SyscallSpec.perform] at h
    split at h <;> cases h
    exact ⟨⟨[_], rfl⟩, by cases (SyscallSpec.linux.buffers _ _).output <;> rfl⟩

/-- Inputs to a macOS libSystem service call lookup. This is data. -/
private structure MacosServiceCall where
  /-- oracle supplying syscall results -/
  oracle : Oracle
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv macosTarget.wordBits
  /-- Linux syscall number -/
  num : Nat
  /-- macOS libSystem stub symbol name -/
  sym : String
  /-- world before the syscall -/
  world : World
  /-- syscall arguments after the syscall number -/
  args : List (BitVec 64)
  /-- memory before the syscall -/
  mem : Memory
  /-- syscall outcome -/
  out : CallOutcome 64

/-- Any `(num, sym)` pair listed in `Os.macos.serviceCalls` is implemented by `macosServiceCalls`. -/
private theorem macosServiceCalls_implements {c : MacosServiceCall}
    (hmem : (c.num, c.sym) ∈ Os.macos.serviceCalls.getD [])
    (harity : ∃ arity, linuxSyscallArity c.num = some arity ∧ c.args.length = arity)
    (hperf :
      SyscallSpec.linux.perform c.oracle c.world c.mem (BitVec.ofNat 64 c.num :: c.args) =
        some c.out) :
    macosServiceCalls c.oracle c.calls c.sym c.world c.args c.mem = some c.out := by
  have hsvc : macosService c.sym = some c.num := by
    simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1, h2]
        rfl
  dsimp only [macosServiceCalls]
  simp only [hsvc]
  split
  · exact hperf
  · contradiction

/-- A successful `List.lookup` entry belongs to the association list. -/
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h
      cases h
      have heq : k = k' := eq_of_beq hk
      rw [heq]
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- A service-call translation table and `Lin.Setting` under which service-lowered calls execute
identically to the original `syscall` instructions. This is a mix of data and proof-only evidence. -/
private structure ServiceCallSetting where
  /-- table mapping Linux syscall numbers to service symbol names -/
  table : List (Nat × String)
  /-- Lin execution setting -/
  setting : Lin.Setting Nat 64
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false
  /-- every `(num, sym)` in `table` is implemented by `setting.calls sym` -/
  implements :
    ∀ {num sym},
      (num, sym) ∈ table →
        ∀ {world args mem out},
          (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
            setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args) =
              some out →
            setting.calls sym world args mem = some out

/-- A single `Lin.step` in `fn` matches the corresponding step in `callServiceFn hs.table fn` when
`hs` satisfies `ServiceCallSetting`. -/
private theorem callServiceFn_step_same (hs : ServiceCallSetting) {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn hs.table fn = .ok fn') {state cfg}
    (hstep : Lin.step hs.setting fn.code state = some cfg) :
    Lin.step hs.setting fn'.code state = some cfg := by
  cases hfound : fn.code[state.pc]? with
  | none =>
    rw [step_none hs.setting hfound] at hstep
    cases hstep
  | some instr =>
    obtain ⟨instr', hfound', stepOk⟩ := callServiceFn_code_getElem? ok hfound
    cases instr with
    | syscall args dst =>
      cases args with
      | nil => simp [callService] at stepOk
      | cons head rest =>
        cases head with
        | loc _ => simp [callService] at stepOk
        | imm number =>
          simp only [callService] at stepOk
          cases hlook : hs.table.lookup number with
          | none => simp [hlook] at stepOk
          | some symbol =>
            simp only [hlook] at stepOk
            split at stepOk
            · rename_i harity
              simp only [pure, Except.pure, Except.ok.injEq] at stepOk
              subst stepOk
              rw [step_syscall hs.setting hfound] at hstep
              obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hstep
              have hmem := mem_of_lookup_eq_some hlook
              rw [step_call hs.setting hfound',
                hs.implements hmem ⟨rest.length, harity, by simp [Lin.Operand.evalList]⟩
                  (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf)]
              simpa [show
                    (fun l =>
                        if hs.setting.clobbered l = true then hs.setting.junk (state.calls + 1) l
                        else state.vals l) =
                      state.vals
                    from funext fun l => by simp [hs.noClobber l]] using
                hrest
            · cases stepOk
    | call sym args dsts
      cCall =>
      simp only [callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [step_call hs.setting hfound] at hstep
      rwa [step_call hs.setting hfound']
    | frameAddr dst
      off =>
      simp only [callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [step_frameAddr hs.setting hfound] at hstep
      rwa [step_frameAddr hs.setting hfound']
    | _ =>
      simp only [callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      simpa [Lin.step, hfound, hfound', Lin.State.jump, callServiceFn_findLabel ok] using hstep

/-- Service-lowering preserves `Lin.Fn.Runs` whenever `hs` satisfies `ServiceCallSetting`. -/
private theorem callServiceFn_sameSetting_runs (hs : ServiceCallSetting) {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn hs.table fn = .ok fn') {call : Lin.CallInputs 64} {out : Lin.Returned 64}
    (runs : fn.Runs hs.setting call.args call.mem call.world out) :
    fn'.Runs hs.setting call.args call.mem call.world out := by
  let rec recSteps :
    ∀ steps s c,
      Lin.runSteps hs.setting fn.code steps (.running s) = some c →
        Lin.runSteps hs.setting fn'.code steps (.running s) = some c
    | 0, _, _, h => by simpa [Lin.runSteps] using h
    | n + 1, s, c, h => by
      simp only [Lin.runSteps] at h ⊢
      cases hst : Lin.step hs.setting fn.code s with
      | none =>
        rw [hst] at h
        cases h
      | some nxt =>
        rw [hst] at h
        rw [callServiceFn_step_same hs ok hst]
        cases nxt with
        | returned _ => simpa using h
        | running ns => exact recSteps n ns c h
  obtain ⟨⟨steps, hran⟩, hres⟩ := runs
  unfold Lin.Fn.run at hran
  obtain ⟨es, he, hrun⟩ := Option.bind_eq_some_iff.mp hran
  obtain ⟨inner, hinner, hl⟩ := Option.map_eq_some_iff.mp hrun
  refine ⟨⟨steps, ?_⟩, ?_⟩
  · simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact
      ⟨es, by simpa [Lin.Fn.entry, callServiceFn_dataBytes ok, callServiceFn_params ok] using he,
        inner, recSteps steps es inner hinner, by simpa [callServiceFn_dataBytes ok] using hl⟩
  · rw [callServiceFn_results ok]
    exact hres

/-- Selected instructions, assembled output, and patched bytes of a compiled macOS function. This is
data. -/
private structure MacosEmittedData where
  /-- selected AArch64 instructions -/
  instrs : List Instr
  /-- assembled instruction bytes and relocations -/
  asm : AsmOut
  /-- patched machine-code bytes -/
  bytes : List UInt8

/-- Proof-only evidence that `allocated` compiles through selection, assembly, and patching into
`placement.code`. -/
private structure MacosEmitted (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement)
    (d : MacosEmittedData) : Prop where
  /-- instruction selection produces `d.instrs` -/
  selected : macosTarget.kit.select allocated = .ok d.instrs
  /-- assembly produces `d.asm` -/
  assembled : macosTarget.assemble d.instrs = .ok d.asm
  /-- `placement.codeBase` is aligned to `macosTarget.codeAlign` -/
  aligned : placement.codeBase % macosTarget.codeAlign = 0
  /-- patching `d.asm` at `placement` yields `d.bytes` -/
  patched : macosTarget.patch placement d.asm = some d.bytes
  /-- the patched code piece belongs to `placement.code` -/
  piece : ⟨placement.codeBase, d.bytes⟩ ∈ placement.code

/-- Proof-only evidence that a Flat function compiled through `Os.macos` service lowering,
`A64.regConv` register allocation, and `A64.assemble` / `patchedBytes`. -/
private structure MacosFlatCompiled (flatFn : Flat.Fn) (servicedFn : Lin.Fn Nat)
    (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement) : Prop where
  /-- Linux-numbered system calls were lowered to macOS libSystem stub calls -/
  serviced : callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- the register allocator and backend passes accepted the service-lowered function -/
  backend : Backend.runFn A64.regConv 64 servicedFn = .ok allocated
  /-- instruction selection, assembly, and patching placed its bytes into `placement.code` -/
  emitted : ∃ d : MacosEmittedData, MacosEmitted allocated placement d

/-- Call-site data for lifting a Flat execution through `callServiceFn` and `Backend.runFn` on
macOS. This is data. -/
private structure MacosFlatSite where
  /-- oracle supplying syscall results -/
  oracle : Oracle
  /-- source Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- code placement of `allocated` -/
  placement : Placement
  /-- underlying call environment for non-service calls -/
  calls : CallEnv 64
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- machine memory at entry -/
  machMem : Memory
  /-- source Lin memory at entry -/
  linMem : Memory
  /-- world at entry -/
  world : World
  /-- argument words at entry -/
  args : List (BitVec 64)
  /-- Flat evaluation fuel -/
  fuel : Nat
  /-- returned Flat outcome and cost -/
  out : Flat.Returned 64

/-- A returning Flat run yields a matching `Lin.Fn.Runs` of the register-allocated macOS function. -/
private theorem macos_allocated_runs {s : MacosFlatSite}
    (comp : MacosFlatCompiled s.flatFn s.servicedFn s.allocated s.placement)
    (hflat :
      s.flatFn.run
          { env := macosServiceCalls s.oracle s.calls
            oracle := s.oracle
            syscalls := SyscallSpec.linux } s.fuel
          (macosTarget.dataAddrAt (macosTarget.frameOf s.allocated) s.sp) s.world s.args
          (withMachineBlock s.linMem s.machMem
            (macosTarget.dataAddrAt (macosTarget.frameOf s.allocated) s.sp)
            (macosTarget.frameOf s.allocated).dataBytes) =
        .returned s.out) :
    s.allocated.Runs
      { oracle := s.oracle
        syscalls := SyscallSpec.linux
        calls := macosServiceCalls s.oracle s.calls
        dataAddr := macosTarget.dataAddrAt (macosTarget.frameOf s.allocated) s.sp
        clobbered := macosTarget.kit.conv.callClobbers
        junk := fun _ _ => 0 } s.args
      (withMachineBlock s.linMem s.machMem
        (macosTarget.dataAddrAt (macosTarget.frameOf s.allocated) s.sp)
        (macosTarget.frameOf s.allocated).dataBytes)
      s.world s.out :=
  Backend.runFn_sound (R := Reg) (width := 64) (by decide) ⟨s.servicedFn, s.allocated, comp.backend⟩
    ⟨Linearize.setting
        { env := macosServiceCalls s.oracle s.calls
          oracle := s.oracle
          syscalls := SyscallSpec.linux } _,
      _, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩⟩
    ⟨s.args, _, s.world⟩ s.out
    (callServiceFn_sameSetting_runs
      ⟨Os.macos.serviceCalls.getD [], _, fun _ => rfl,
        fun {num sym} hmem {world args mem out} har hperf =>
        macosServiceCalls_implements (c := ⟨s.oracle, s.calls, num, sym, world, args, mem, out⟩)
          hmem har hperf⟩
      comp.serviced (Linearize.correct 64 ⟨_, _, ⟨s.args, _, s.world⟩⟩ s.flatFn s.fuel s.out hflat))

/-- Compiled Core-to-macOS function bundle passed to realisation theorems. This is data. -/
private structure MacosCoreSite where
  /-- Core evaluation context -/
  core : Core.Ctx
  /-- source Core function -/
  f : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- machine environment -/
  env : macosTarget.Env
  /-- code placement of `allocated` -/
  placement : Placement
  /-- call environment for non-service calls -/
  calls : CallEnv 64

/-- Proof-only evidence that `s` compiled through `Lower.lowerFn`, `Backend.callServiceFn`, and
`Backend.runFn` and satisfies `Lower.Premises` at every aligned entry. -/
private structure MacosCoreCompiled (s : MacosCoreSite) : Prop where
  /-- `lower` accepts the function -/
  lowered : Lower.lowerFn .w64 s.f = .ok s.flatFn
  /-- the macOS backend stages accept it and its bytes are placed -/
  compiled : MacosFlatCompiled s.flatFn s.servicedFn s.allocated s.placement
  /-- the premises of `Lower.Statement` hold at every aligned entry -/
  premises :
    ∀ sp : BitVec 64,
      (sp.toNat + macosLink.retBytes) % 16 = 0 →
        macosLink.stackNeed s.placement s.allocated ≤ sp.toNat →
        sp.toNat + macosLink.retBytes < 2 ^ 64 →
        Lower.Premises .w64 s.core
          (Link.flatCtx macosLink s.env (macosServiceCalls (macosTarget.oracle s.env) s.calls)) s.f
          s.flatFn (macosLink.dataAddrAt (macosLink.frameOf s.allocated) sp)
          (Link.callStack macosLink sp (macosLink.stackNeed s.placement s.allocated))

/-- Entry state and memory view inputs for `macos_flatMem_agree`. This is data. -/
private structure MacosFlatMemSite where
  /-- machine state at function entry -/
  entry : MachState
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- source Lin memory -/
  linMem : Memory
  /-- predicate identifying hidden stack bytes -/
  hidden : Nat → Bool

/-- Memory outside `callStack` agrees between `m.linMem` and the `withMachineBlock`-augmented Flat
memory, and no `callStack` byte lies in a `flatMem` region. -/
private theorem macos_flatMem_agree {s : MacosCoreSite} {m : MacosFlatMemSite}
    (hroom : macosLink.stackNeed s.placement s.allocated ≤ m.sp.toNat)
    (view :
      MemView m.linMem (macosLink.mem m.entry)
        (fun a =>
          m.hidden a ||
            inRange (m.sp.toNat + macosLink.retBytes - macosLink.stackNeed s.placement s.allocated)
              (macosLink.stackNeed s.placement s.allocated) a)) :
    let need := macosLink.stackNeed s.placement s.allocated
    let frame := macosLink.frameOf s.allocated
    let dataAddr := macosLink.dataAddrAt frame m.sp
    let flatMem := withMachineBlock m.linMem (macosLink.mem m.entry) dataAddr frame.dataBytes
    (∀ addr,
        Link.callStack macosLink m.sp need addr = false →
          flatMem.bytes addr = m.linMem.bytes addr) ∧
      Link.AgreeAccessible m.linMem flatMem ∧
      (∀ addr,
        Link.callStack macosLink m.sp need addr = true →
          (flatMem.regions.any (·.contains addr)) = false) := by
  dsimp only
  let need := macosLink.stackNeed s.placement s.allocated
  let frame := macosLink.frameOf s.allocated
  let dataAddr := macosLink.dataAddrAt frame m.sp
  let flatMem := withMachineBlock m.linMem (macosLink.mem m.entry) dataAddr frame.dataBytes
  have notStack :
    ∀ addr, m.linMem.readable addr 1 = true → Link.callStack macosLink m.sp need addr = false :=
    fun addr r => (Bool.or_eq_false_iff.mp (view.readable addr r).2).2
  have outside :
    ∀ addr,
      Link.callStack macosLink m.sp need addr = false → flatMem.bytes addr = m.linMem.bytes addr :=
    fun addr notFree => by
    have notBlock : ¬(dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨a, b⟩ => by
      have hT :=
        Link.dataBlock_in_callStack
          ⟨frame, m.sp, need, Link.stackBytes_le_stackNeed macosLink _ s.allocated, hroom⟩ a b
      rw [hT] at notFree
      cases notFree
    simp [flatMem, withMachineBlock, notBlock]
  have noRegion :
    ∀ addr,
      Link.callStack macosLink m.sp need addr = true →
        (flatMem.regions.any (·.contains addr)) = false :=
    fun addr free => by
    cases hcov : flatMem.regions.any (·.contains addr) with
    | false => rfl
    | true =>
      have hF :=
        notStack addr
          (by
            rw [Link.Memory.readable_one]
            exact hcov)
      rw [free] at hF
      cases hF
  exact ⟨outside, { regions := rfl, bytes := fun a r => outside a (notStack a r) }, noRegion⟩

/-- Proof-only machine outcome produced by executing a compiled Core function on `macosLink`. -/
private structure MacosCoreRunOut (s : MacosCoreSite) (cost : List Core.Val → Option Nat)
    (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec 64) (hidden : Nat → Bool)
    (out : CallOutcome 64) (steps : Nat) (final : MachState) : Prop where
  /-- the machine reaches `final` in `steps` steps -/
  stepN : macosLink.stepN s.env steps entry = some final
  /-- execution either exits cleanly or exits early via an exiting syscall -/
  exit :
    macosLink.ExitOk entry sp retAddr (macosLink.stackNeed s.placement s.allocated) hidden out
        final ∨
      macosLink.ExitedEarly out final
  /-- the stack pointer stays inside the callee's frame -/
  spWithin :
    macosLink.SpWithin s.env entry steps
      (sp.toNat + macosLink.retBytes - macosLink.stackNeed s.placement s.allocated)
      (sp.toNat + macosLink.retBytes)
  /-- `steps` respects any step bound returned by `cost vals` -/
  bounded : ∀ bound, cost vals = some bound → steps ≤ bound

/-- Lifting `Lower.statement` and machine realisation of a compiled Flat function yields
`Link.RealisesCoreAt` on `macosLink`. -/
private theorem macos_core_realises_of_flat {s : MacosCoreSite} {cost : List Core.Val → Option Nat}
    (compiled : MacosCoreCompiled s)
    (machine :
      ∀ (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec macosLink.width.bits)
        (args : List (BitVec macosLink.width.bits)) (linMem : Memory) (hidden : Nat → Bool)
        (out : CallOutcome macosLink.width.bits) (fuel flatCost : Nat),
        macosLink.CodeIn s.env (macosLink.mem entry) s.placement.code →
          macosLink.EntryOk s.placement.codeBase s.allocated.hiddenResult args retAddr
            (macosLink.stackNeed s.placement s.allocated) entry sp →
          MemView linMem (macosLink.mem entry)
            (fun a =>
              hidden a ||
                inRange
                  (sp.toNat + macosLink.retBytes - macosLink.stackNeed s.placement s.allocated)
                  (macosLink.stackNeed s.placement s.allocated) a) →
          (∀ addr, macosLink.undef entry addr = false) →
          s.flatFn.run
              (Link.flatCtx macosLink s.env (macosServiceCalls (macosTarget.oracle s.env) s.calls))
              fuel (macosLink.dataAddrAt (macosLink.frameOf s.allocated) sp) (macosLink.world entry)
              args
              (withMachineBlock linMem (macosLink.mem entry)
                (macosLink.dataAddrAt (macosLink.frameOf s.allocated) sp)
                (macosLink.frameOf s.allocated).dataBytes) =
            .returned { outcome := out, cost := flatCost } →
          flatCost ≤ Lower.tickBoundAt .w64 s.f s.flatFn vals →
          ∃ steps final, MacosCoreRunOut s cost vals entry sp retAddr hidden out steps final) :
    Link.RealisesCoreAt (L := macosLink)
      { env := s.env, code := s.placement.code, addr := s.placement.codeBase,
        need := macosLink.stackNeed s.placement s.allocated, sig := s.f.sig, hbits := rfl }
      cost (Core.Fn.meaning s.core s.f) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  let need := macosLink.stackNeed s.placement s.allocated
  let frame := macosLink.frameOf s.allocated
  let dataAddr := macosLink.dataAddrAt frame sp
  let flatMem := withMachineBlock linMem (macosLink.mem entry) dataAddr frame.dataBytes
  obtain ⟨outside, agree, noRegion⟩ :=
    macos_flatMem_agree (s := s) (m := ⟨entry, sp, linMem, hidden⟩) entryOk.stackRoom.1 view
  have sameView := agree.callView ⟨macosLink.width, s.f.sig, conv, vals, args.map BitVec.toNat⟩
  dsimp only at sameView
  obtain ⟨out, hFlatRan, outRepresents⟩ :=
    Lower.statement macosLink.width s.core
      (Link.flatCtx macosLink s.env (macosServiceCalls (macosTarget.oracle s.env) s.calls)) s.f
      s.flatFn dataAddr (Link.callStack macosLink sp need) compiled.lowered
      (compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap) conv convOk vals
      (macosLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by
        rw [congrArg (·.represents) sameView]
        exact represents)
      noRegion coreReturns
  obtain ⟨fuel, flatCost, hRanCost⟩ := hFlatRan
  have ran := hRanCost.1
  erw [Link.map_ofNat_toNat args] at ran
  have hHidden : s.allocated.hiddenResult = Lower.Convention.hiddenOf .w64 s.f.sig := by
    let runInput : Link.RunFnInput Reg := ⟨A64.regConv, s.servicedFn, s.allocated, 64⟩
    rw [(Link.runFn_hidden runInput compiled.compiled.backend).1,
      callServiceFn_hiddenResult compiled.compiled.serviced]
    exact (Link.lowerFn_hidden compiled.lowered).1
  have entryOk' :
    macosLink.EntryOk s.placement.codeBase s.allocated.hiddenResult args retAddr need entry sp := by
    rw [hHidden]
    exact entryOk
  obtain ⟨steps, final, runOut⟩ :=
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk' view defined
      ran hRanCost.2
  let repCall : Link.RepresentsCall :=
    ⟨macosLink.width, s.f.sig, conv, args.map BitVec.toNat,
      (Lower.callView macosLink.width s.f.sig conv vals (args.map BitVec.toNat) linMem).spans,
      result, out⟩
  exact
    ⟨out, steps, final,
      Link.Represents.of_agree (mem := linMem) (mem' := flatMem) ⟨rfl, outside⟩ repCall
        (by
          dsimp only [repCall]
          rw [← congrArg (·.spans) sameView]
          exact outRepresents),
      runOut.stepN, runOut.exit, runOut.spWithin, runOut.bounded⟩

/-- A compiled macOS Core function satisfies `Link.RealisesCore` without a step bound. -/
private theorem macos_core_realises {s : MacosCoreSite}
    (hsys : macosTarget.syscalls s.env = SyscallSpec.linux) (compiled : MacosCoreCompiled s)
    (callees :
      macosTarget.CalleesRealise s.env s.placement
        (macosServiceCalls (macosTarget.oracle s.env) s.calls) (Backend.callSyms s.allocated.code)
        s.allocated.hiddenCalls) :
    Link.RealisesCore (L := macosLink)
      { env := s.env, code := s.placement.code, addr := s.placement.codeBase,
        need := macosLink.stackNeed s.placement s.allocated, sig := s.f.sig, hbits := rfl }
      none (Core.Fn.meaning s.core s.f) := by
  obtain ⟨em, hem⟩ := compiled.compiled.emitted
  refine
    macos_core_realises_of_flat compiled
      fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran
        _ =>
      ?_
  simp only [Link.flatCtx, hsys] at ran
  have hRuns :=
    macos_allocated_runs (s :=
      ⟨macosTarget.oracle s.env, s.flatFn, s.servicedFn, s.allocated, s.placement, s.calls, sp,
        entry.mem, linMem, entry.world, args, fuel, { outcome := out, cost := flatCost }⟩)
      compiled.compiled ran
  have hLinMean :
    macosTarget.linMeaning (macosTarget.oracle s.env) (macosTarget.syscalls s.env)
      (macosServiceCalls (macosTarget.oracle s.env) s.calls) s.allocated sp entry.mem entry.world
      args linMem out := by
    rw [hsys]
    exact ⟨fun _ _ => 0, { outcome := out, cost := flatCost }, hRuns, rfl⟩
  have hSel :=
    SelTarget.SelectCorrectWithin.selectCorrect macosTarget macos_select_within s.allocated
      em.instrs em.asm s.env s.placement em.bytes
      (macosServiceCalls (macosTarget.oracle s.env) s.calls) hem.selected hem.assembled hem.aligned
      hem.patched hem.piece callees entry sp retAddr args linMem hidden out codeIn entryOk view
      defined hLinMean
  obtain ⟨steps, final, hSelOut⟩ := hSel
  exact ⟨steps, final, hSelOut.1, hSelOut.2.1, hSelOut.2.2, fun _ h => by cases h⟩

/-- Cost-bounding inputs and proof obligations for `macos_core_realises_within`. This is a mix of
data and proof-only evidence. -/
private structure MacosWithinSpec (s : MacosCoreSite) where
  /-- declared callee step bounds -/
  cost : String → Option Nat
  /-- tick span checked by `Lin.tickSpan` -/
  span : Nat
  /-- target machine-step bound as a function of Core arguments -/
  bound : List Core.Val → Nat
  /-- numeric upper bound per callee charged by `Lin.callBound` -/
  callCost : String → Nat
  /-- call-cost potential bound -/
  callBound : Lin.CallBound
  /-- `Lin.tickSpan` succeeds with `span` -/
  checked : Lin.tickSpan s.allocated.code = some span
  /-- every callee's declared bound is at most `callCost` -/
  costsLe : ∀ sym ∈ Backend.callSyms s.allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym
  /-- `Lin.callBound` succeeds with `callBound` -/
  callsChecked : Lin.callBound s.allocated.code callCost = some callBound
  /-- `machineBound` fits within `bound vals` -/
  boundHolds :
    ∀ vals (instrs : List Instr),
      macosTarget.kit.select s.allocated = .ok instrs →
        Link.machineBound (Lower.tickBoundAt .w64 s.f s.flatFn vals) span instrs.length
            (macosTarget.kit.maxInstrLen s.allocated) callBound ≤
          bound vals

/-- A compiled macOS Core function satisfies `Link.RealisesCoreAt` within `spec.bound`. -/
private theorem macos_core_realises_within {s : MacosCoreSite} (spec : MacosWithinSpec s)
    (hsys : macosTarget.syscalls s.env = SyscallSpec.linux) (compiled : MacosCoreCompiled s)
    (callees :
      macosTarget.CalleesWithin s.env s.placement
        (macosServiceCalls (macosTarget.oracle s.env) s.calls) spec.cost
        (Backend.callSyms s.allocated.code) s.allocated.hiddenCalls) :
    Link.RealisesCoreAt (L := macosLink)
      { env := s.env, code := s.placement.code, addr := s.placement.codeBase,
        need := macosLink.stackNeed s.placement s.allocated, sig := s.f.sig, hbits := rfl }
      (fun vals => some (spec.bound vals)) (Core.Fn.meaning s.core s.f) := by
  obtain ⟨em, hem⟩ := compiled.compiled.emitted
  obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded spec.callsChecked
  refine
    macos_core_realises_of_flat compiled
      fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran
        flatCostLe =>
      ?_
  simp only [Link.flatCtx, hsys] at ran
  have hruns :=
    macos_allocated_runs (s :=
      ⟨macosTarget.oracle s.env, s.flatFn, s.servicedFn, s.allocated, s.placement, s.calls, sp,
        entry.mem, linMem, entry.world, args, fuel, { outcome := out, cost := flatCost }⟩)
      compiled.compiled ran
  obtain ⟨linSteps, hLinStepsLe, hrun⟩ :=
    Link.tickBounded_of_span spec.checked _ args _ entry.world _ hruns
  have hLinWithin :
    macosTarget.linMeaningWithin (macosTarget.oracle s.env) (macosTarget.syscalls s.env)
      (macosServiceCalls (macosTarget.oracle s.env) s.calls) s.allocated linSteps
      (Lower.tickBoundAt .w64 s.f s.flatFn vals) sp entry.mem entry.world args linMem out := by
    rw [hsys]
    exact ⟨fun _ _ => 0, { outcome := out, cost := flatCost }, hrun, hruns.2, rfl, flatCostLe⟩
  have hSel :=
    macos_select_within s.allocated em.instrs em.asm s.env s.placement em.bytes
      (macosServiceCalls (macosTarget.oracle s.env) s.calls) spec.cost linSteps
      (Lower.tickBoundAt .w64 s.f s.flatFn vals) hem.selected hem.assembled hem.aligned hem.patched
      hem.piece callees entry sp retAddr args linMem hidden out codeIn entryOk view defined
      hLinWithin
  obtain ⟨steps, final, hSelOut⟩ := hSel
  refine ⟨steps, final, hSelOut.1, hSelOut.2.1, hSelOut.2.2.1, fun b hb => ?_⟩
  cases hb
  have hSel :=
    hSelOut.2.2.2 spec.callCost potential spec.callBound.perTick 0 spec.costsLe hCallsBounded
  rw [hPot0] at hSel
  exact
    Nat.le_trans
      (Link.steps_le_machineBound
        ⟨steps, linSteps, Lower.tickBoundAt .w64 s.f s.flatFn vals,
          Lower.tickBoundAt .w64 s.f s.flatFn vals, spec.span, em.instrs.length,
          macosTarget.kit.maxInstrLen s.allocated, spec.callBound, hSel,
          Nat.le_trans hLinStepsLe (Nat.mul_le_mul_right _ (Nat.add_le_add_right flatCostLe 1)),
          Nat.le_refl _⟩)
      (spec.boundHolds vals em.instrs hem.selected)

/-! ## Separate compilation and program realisation on Mach-O -/

/-- The `Link.ProgramCode` view of a Mach-O linked `HeadlineRun`: symbols resolve through
`m.link.symbolAddr`, executable code is `m.userCode`, and declarations come from
`CompiledUnit.exports run.units` defaulting external and service stack allowances to
`Driver.cStack`. -/
private def macosProgram (run : Link.HeadlineRun) {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink ⟨objects, opts, image, run.config, run.loaded⟩) :
    Link.ProgramCode macosLink
    where
  hbits := rfl
  env := run.env macosLink
  code := m.userCode
  symbolAddr := m.link.symbolAddr
  symbolStack sym :=
    ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack
  symbolCost sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.bound)
  symbolSized sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  sigs sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig)
  core := run.meaning run.oracle

/-- Finding `d.name` in a duplicate-free list of declarations returns `d`. -/
private theorem decl_find?_of_nodup {decls : List Core.Decl} (nodup : (decls.map (·.name)).Nodup)
    {d : Core.Decl} (hmem : d ∈ decls) : Core.Decl.find? decls d.name = some d := by
  cases hf : Core.Decl.find? decls d.name with
  | none => exact absurd (beq_self_eq_true d.name) (List.find?_eq_none.mp hf d hmem)
  | some d' =>
    exact
      congrArg some
        (Link.eq_of_key nodup (List.mem_of_find?_eq_some hf) hmem
          (by simpa [Core.Decl.find?] using List.find?_some hf))

/-- On non-service symbols, `macosServiceCalls` delegates unchanged to `calls`. -/
private theorem macosServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv macosTarget.wordBits}
    {sym : String} (notSvc : macosService sym = none) :
    macosServiceCalls oracle calls sym = calls sym := by
  funext _ _ _
  simp [macosServiceCalls, notSvc]

/-- Proof-only evidence that a macOS service symbol resolves to a loaded libSystem import stub
below `m.link.bias + m.code + 96`. -/
private structure MacosServiceImport {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    (sym : String) (imp : Loader.LoadedImport) : Prop where
  /-- `imp` belongs to `inp.loaded.imports` -/
  inImports : imp ∈ inp.loaded.imports
  /-- `imp.symbol` equals `sym` -/
  symEq : imp.symbol = sym
  /-- `m.link.symbolAddr sym` resolves to `imp.entry` -/
  addrEq : m.link.symbolAddr sym = some imp.entry
  /-- `imp.entry` lies inside the 96-byte libSystem stub region -/
  below96 : imp.entry < m.link.bias + m.code + 96
  /-- `macosService` assigns `imp.symbol` a Linux syscall number -/
  serviceNum : ∃ num, macosService imp.symbol = some num

/-- Every service symbol listed in `Os.macos.serviceCalls` has a loaded Mach-O libSystem import. -/
private theorem macosService_import_exists {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {sym : String} (hsym : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) :
    ∃ imp, MacosServiceImport m sym imp := by
  simp only [Os.macos, Option.getD_some, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hsym
  obtain ⟨p, hp, rfl⟩ := hsym
  obtain ⟨_, hEach, -⟩ := m.imports_bounds
  have mk (i num : Nat) (hi : i < inp.loaded.imports.length)
    (heq : inp.loaded.imports[i].symbol = MachO.libSystemImports[i].symbol)
    (hsv : macosService MachO.libSystemImports[i].symbol = some num) :
    ∃ imp, MacosServiceImport m MachO.libSystemImports[i].symbol imp := by
    refine ⟨inp.loaded.imports[i], List.getElem_mem hi, heq, ?_, ?_, num, ?_⟩
    · rw [← heq]
      exact m.import_symbolAddr (List.getElem_mem hi)
    · have := (hEach i (by omega) hi).2.2.2
      omega
    · rw [heq]
      exact hsv
  rcases hp with rfl | rfl | rfl | rfl
  · exact mk 0 0 (by omega) (hEach 0 (by omega) (by omega)).1 rfl
  · exact mk 1 1 (by omega) (hEach 1 (by omega) (by omega)).1 rfl
  · exact mk 2 60 (by omega) (hEach 2 (by omega) (by omega)).1 rfl
  · exact mk 3 231 (by omega) (hEach 3 (by omega) (by omega)).1 rfl

/-- Any symbol accepted by `macosService` appears in `Os.macos.serviceCalls`. -/
private theorem svc_mem_of_some {sym : String} {num : Nat} (h : macosService sym = some num) :
    sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := by
  simp only [macosService, Option.map_eq_some_iff] at h
  obtain ⟨p, hf, _⟩ := h
  exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- Any symbol placed at or above `m.link.bias + m.code + 96` is not a macOS service symbol. -/
private theorem not_macosService_of_above96 {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {sym : String} {addr : Nat} (haddr : m.link.symbolAddr sym = some addr)
    (habove : m.link.bias + m.code + 96 ≤ addr) : macosService sym = none := by
  cases hs : macosService sym with
  | none => rfl
  | some _ =>
    obtain ⟨_, himp⟩ := macosService_import_exists m (svc_mem_of_some hs)
    rw [himp.addrEq, Option.some.injEq] at haddr
    have hlt := himp.below96
    omega

/-- Intermediate Flat and service-lowered modules produced by `Driver.compileUnitParts` on macOS.
This is data. -/
private structure MacosUnitModules where
  /-- lowered Flat module -/
  flatModule : Flat.Module
  /-- service-lowered Lin module -/
  servicedModule : Lin.Module Nat

/-- Proof-only evidence relating `parts` to its intermediate `MacosUnitModules`. -/
private structure MacosUnitModulesOk (parts : Driver.UnitParts macosToolchain)
    (mods : MacosUnitModules) : Prop where
  /-- `Lower.lower` produces `mods.flatModule` -/
  lowered : Lower.lower .w64 parts.rewritten = .ok mods.flatModule
  /-- `Driver.checkDataAlign` accepts `mods.flatModule` -/
  aligned : Driver.checkDataAlign mods.flatModule = .ok ()
  /-- `callServices Os.macos` produces `mods.servicedModule` -/
  serviced : callServices Os.macos (linearize mods.flatModule) = .ok mods.servicedModule
  /-- `Backend.run` produces `parts.allocated` -/
  allocated : Backend.run A64.regConv 64 mods.servicedModule = .ok parts.allocated

/-- Unpacking `Driver.compileUnitParts` on `macosToolchain` yields the intermediate Flat and
service-lowered modules. -/
private theorem macos_allocated_of_compileUnitParts {imports : List Core.Decl}
    {module : Core.Module} {parts : Driver.UnitParts macosToolchain}
    (partsOk : Driver.compileUnitParts macosToolchain imports module = .ok parts) :
    ∃ mods : MacosUnitModules, MacosUnitModulesOk parts mods := by
  obtain ⟨flatModule, hlow⟩ := (Driver.compileUnitParts_facts partsOk).lowered
  have halloc :
    (callServices Os.macos (linearize flatModule) >>= Backend.run A64.regConv 64) =
      .ok parts.allocated :=
    hlow.2.2
  obtain ⟨servicedModule, hserv, hrun⟩ := Bytes.bind_eq_ok.mp halloc
  exact ⟨⟨flatModule, servicedModule⟩, ⟨hlow.1, hlow.2.1, hserv, hrun⟩⟩

/-- A declaration lookup returns `none` when the symbol does not appear in the list's names. -/
private theorem decl_find?_none {l : List Core.Decl} {sym : String} (h : sym ∉ l.map (·.name)) :
    Core.Decl.find? l sym = none :=
  List.find?_eq_none.mpr fun d hd hn => by
    have hname : d.name = sym := by simpa using hn
    rw [← hname] at h
    exact h (List.mem_map_of_mem hd)

/-- Program-wide linking, symbol-resolution, and compilation invariants for a macOS `HeadlineRun`.
This is a mix of data and proof-only evidence. -/
private structure MacosProgCtx (run : Link.HeadlineRun) where
  /-- linked object files -/
  {objects : List Obj.Object}
  /-- linker options -/
  {opts : Linker.LinkOptions}
  /-- linked Mach-O image -/
  {image : Obj.Image}
  /-- loaded Mach-O layout evidence -/
  m : MacosLoadedLink ⟨objects, opts, image, run.config, run.loaded⟩
  /-- separate compilation steps producing `run.units` -/
  {steps : List Link.CompileStep}
  /-- every compilation step succeeded -/
  compiles : Link.Steps macosToolchain run.units steps
  /-- each compilation step agrees with `run.meaning` -/
  stepsMean : Link.StepsMean .w64 run.meaning steps
  /-- declared symbol names across `run.units` have no duplicates -/
  nodup : (Link.declaredSymbols run.units).Nodup
  /-- every compiled unit's object appears in `objects` -/
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, objects[pos]? = some step.unit.object
  /-- every concrete exported symbol resolves above the four libSystem stubs -/
  userSym :
    ∀ (decl : Core.Decl),
      decl ∈ CompiledUnit.exports run.units →
        decl.generic = none →
        ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr
  /-- no declared symbol resolves to a C entry -/
  noCUser :
    ∀ sym ∈ Link.declaredSymbols run.units,
      ∀ addr,
        addr < 2 ^ 64 →
          m.link.symbolAddr sym = some addr → macosTarget.cCall (run.env macosLink) addr = none
  /-- no loaded libSystem import entry is a C entry -/
  impNoC : ∀ imp ∈ run.loaded.imports, macosTarget.cCall (run.env macosLink) imp.entry = none
  /-- no C import of a compiled unit is declared by `run.units` -/
  notDeclOfCImp :
    ∀ step ∈ steps, ∀ sym, sym ∈ step.unit.cImports → sym ∉ Link.declaredSymbols run.units
  /-- every extern call site in a rewritten unit resolves to a valid `CFn` -/
  extCFn :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step →
        ∀ {parts : Driver.UnitParts macosToolchain},
          Driver.compileUnitParts macosToolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body → (macosProgram run m).CFn sym sig
  /-- generic declarations carry zero stack, no sized cost, and positive constant cost -/
  genMeta :
    ∀ (d : Core.Decl),
      d ∈ CompiledUnit.exports run.units →
        d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const

/-- A compilation step indexed inside `ctx.steps`. This is a mix of data and proof-only evidence. -/
private structure MacosStepSite {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  /-- index of `step` in `ctx.steps` -/
  stepIdx : Nat
  /-- compilation step at `stepIdx` -/
  step : Link.CompileStep
  /-- `ctx.steps[stepIdx]?` equals `some step` -/
  stepAt : ctx.steps[stepIdx]? = some step

/-- Every declaration exported by `st.step` or in `st.step.known` belongs to
`CompiledUnit.exports run.units`. -/
private theorem MacosStepSite.decl_in_exports {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (st : MacosStepSite ctx) {decl : Core.Decl}
    (hmem : decl ∈ st.step.unit.interface.exports ++ st.step.known) :
    decl ∈ CompiledUnit.exports run.units := by
  have hafter := ctx.compiles.compile st.stepIdx st.step st.stepAt
  rw [ctx.compiles.units]
  rcases List.mem_append.mp hmem with hexp | hknown
  · exact
      List.mem_flatMap.mpr
        ⟨st.step.unit, List.mem_map_of_mem (List.mem_of_getElem? st.stepAt), hexp⟩
  · obtain ⟨u, hu, hdu⟩ := List.mem_flatMap.mp (hafter.imports decl hknown)
    obtain ⟨s, hs, hsu⟩ := List.mem_map.mp hu
    exact List.mem_flatMap.mpr ⟨u, List.mem_map.mpr ⟨s, List.mem_of_mem_take hs, hsu⟩, hdu⟩

/-- An earlier compilation step exporting a declaration needed by a later step. This is data. -/
private structure EarlierImport where
  /-- index of the earlier step in `ctx.steps` -/
  stepIdx : Nat
  /-- earlier compilation step -/
  step : Link.CompileStep

/-- Proof-only evidence that `w` is an earlier step before `bound` exporting `decl`. -/
private structure EarlierImportOk {run : Link.HeadlineRun} (ctx : MacosProgCtx run) (bound : Nat)
    (decl : Core.Decl) (w : EarlierImport) : Prop where
  /-- `w.stepIdx` precedes `bound` -/
  lt : w.stepIdx < bound
  /-- `w.step` sits at `w.stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[w.stepIdx]? = some w.step
  /-- `decl` is exported by `w.step.unit` -/
  exported : decl ∈ w.step.unit.interface.exports

/-- Every declaration in `st.step.known` is exported by an earlier compilation step in
`ctx.steps`. -/
private theorem MacosStepSite.import_earlier {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (st : MacosStepSite ctx) {decl : Core.Decl} (hd : decl ∈ st.step.known) :
    ∃ w : EarlierImport, EarlierImportOk ctx st.stepIdx decl w := by
  have hexp := (ctx.compiles.compile st.stepIdx st.step st.stepAt).imports decl hd
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hexp
  obtain ⟨_, hMap, hdu⟩ := hexp
  obtain ⟨s, hs, rfl⟩ := hMap
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  simp only [List.length_take] at hj
  refine
    ⟨⟨j, (ctx.steps.take st.stepIdx)[j]⟩, by
      dsimp only
      omega, ?_, hdu⟩
  dsimp only
  rw [List.getElem_take]
  exact List.getElem?_eq_getElem (by omega)

/-- Any symbol pointing to a C entry in `ctx` is not a macOS service symbol. -/
private theorem MacosProgCtx.notService_of_cCall {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {sym : String} {addr : Nat} (haddr : ctx.m.link.symbolAddr sym = some addr)
    (hcCall : (macosTarget.cCall (run.env macosLink) addr).isSome = true) :
    macosService sym = none := by
  cases hs : macosService sym with
  | none => rfl
  | some _ =>
    obtain ⟨imp, himp⟩ := macosService_import_exists ctx.m (svc_mem_of_some hs)
    rw [himp.addrEq, Option.some.injEq] at haddr
    rw [← haddr, ctx.impNoC imp himp.inImports] at hcCall
    cases hcCall

/-- Any exported declaration whose name is a macOS service symbol must be generic. -/
private theorem MacosProgCtx.svc_not_plain {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {d : Core.Decl} (hmem : d ∈ CompiledUnit.exports run.units)
    (hsvc : d.name ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) : d.generic ≠ none := fun hg =>
  by
  obtain ⟨_, ha', hab⟩ := ctx.userSym d hmem hg
  obtain ⟨_, himp⟩ := macosService_import_exists ctx.m hsvc
  obtain ⟨_, hnum⟩ := himp.serviceNum
  rw [himp.symEq, not_macosService_of_above96 ctx.m ha' hab] at hnum
  cases hnum

/-- `Driver.stage` succeeding implies the wrapped computation succeeded with the same value. -/
private theorem stage_ok_inner {α : Type} {lbl : String} {x : Except String α} {v : α}
    (h : Driver.stage lbl x = .ok v) : x = .ok v := by
  cases x with
  | error _ => simp [Driver.stage] at h
  | ok _ => simpa [Driver.stage] using h

/-- `Driver.declare` always produces a non-generic declaration. -/
private theorem declare_generic_none {toolchain : Toolchain} {acc : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {d : Core.Decl}
    (h : Driver.declare toolchain acc fn = .ok d) : d.generic = none := by
  simp only [Driver.declare, bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  rfl

/-- `Driver.declareGeneric` produces zero stack, no sized cost, and positive constant cost. -/
private theorem declareGeneric_meta {toolchain : Toolchain} {acc : List Core.Decl}
    {reqs : List Core.Instance} {fn : Core.Fn} {d : Core.Decl}
    (h : Driver.declareGeneric toolchain acc reqs fn = .ok d) :
    d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const := by
  unfold Driver.declareGeneric at h
  simp only [pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · obtain ⟨_, _, hv⟩ := Bytes.bind_eq_ok.mp h
    simp only [Except.ok.injEq] at hv
    rw [← hv]
    exact ⟨rfl, rfl, Nat.one_le_two_pow⟩
  · simp [Bind.bind, Except.bind] at h

/-- `Driver.declareFns` gives generic declarations zero stack, no sized cost, and positive constant
cost, and gives concrete functions `generic = none`. -/
private theorem declareFns_generic_meta (toolchain : Toolchain)
    (scope : Driver.DeclScope toolchain) :
    ∀ (fns : List Core.Fn) (acc : Driver.KnownDecls) {decls : List Core.Decl},
      Driver.declareFns toolchain scope acc fns = .ok decls →
        (∀ d ∈ decls, d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const) ∧
          (∀ (k : Nat) (fn : Core.Fn) (d : Core.Decl),
            fns[k]? = some fn → decls[k]? = some d → fn.params.isEmpty = true → d.generic = none)
  | [], _, _, ok => by
    simp only [Driver.declareFns, Except.ok.injEq] at ok
    subst ok
    exact ⟨(fun _ h => by cases h), (fun _ _ _ h => by simp at h)⟩
  | fn :: rest, acc, _, ok => by
    by_cases hconc : fn.params.isEmpty = true
    · simp only [Driver.declareFns, hconc, ↓reduceIte] at ok
      obtain ⟨_, _, hStep1⟩ := Bytes.bind_eq_ok.mp ok
      obtain ⟨decl, declOk, hStep2⟩ := Bytes.bind_eq_ok.mp hStep1
      obtain ⟨restDecls, restOk, hret⟩ := Bytes.bind_eq_ok.mp hStep2
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      have hNone := declare_generic_none (stage_ok_inner declOk)
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine ⟨fun d mem hgen => ?_, fun k f d fk dk hp => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | htail
        · exact absurd hNone hgen
        · exact ih.1 d htail hgen
      · cases k with
        | zero =>
          cases fk
          cases dk
          exact hNone
        | succ k' => exact ih.2 k' f d fk dk hp
    · simp only [Driver.declareFns, hconc, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨decl, declOk, hStep1⟩ := Bytes.bind_eq_ok.mp ok
      obtain ⟨_, _, hStep2⟩ := Bytes.bind_eq_ok.mp hStep1
      obtain ⟨restDecls, restOk, hret⟩ := Bytes.bind_eq_ok.mp hStep2
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      have hMeta := declareGeneric_meta (stage_ok_inner declOk)
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      refine ⟨fun d mem hgen => ?_, fun k f d fk dk hp => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | htail
        · exact hMeta
        · exact ih.1 d htail hgen
      · cases k with
        | zero =>
          cases fk
          exact absurd hp hconc
        | succ k' => exact ih.2 k' f d fk dk hp

/-- Every declaration exported by `Driver.compileInstance` has `generic = none`. -/
private theorem compileInstance_generic_none {toolchain : Toolchain} {known : List Core.Decl}
    {owner : CompiledUnit} {request : Core.Instance} {unit : CompiledUnit}
    (hinst : Driver.compileInstance toolchain known owner request = .ok unit) :
    ∀ decl ∈ unit.interface.exports, decl.generic = none := by
  unfold Driver.compileInstance at hinst
  cases h1 : Core.Decl.find? owner.interface.exports request.generic with
  | none => simp [h1] at hinst
  | some decl =>
    cases h2 : owner.generics.find? (·.name == request.generic) with
    | none => simp [h1, h2] at hinst
    | some generic =>
      simp only [h1, h2] at hinst
      split at hinst
      · obtain ⟨promised, hpr, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        have hpr' := stage_ok_inner hpr
        have hPromGen : promised.generic = none := by
          unfold Core.Decl.instantiate at hpr'
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
            MonadExceptOf.throw] at hpr'
          repeat' (split at hpr' <;> try cases hpr')
          rfl
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        split at hinst
        · split at hinst
          · split at hinst
            · obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
              simp only [pure, Except.pure] at hinst
              have hUnit := Except.ok.inj hinst
              subst hUnit
              intro d hd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rw [hd]
              exact hPromGen
            · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw,
                MonadExceptOf.throw] at hinst
          · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw,
              MonadExceptOf.throw] at hinst
        · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
      · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst

/-- Generic metadata and non-generic concrete-function invariants for any `CompileStep`. -/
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
    obtain ⟨w⟩ := (Driver.compileUnit_facts hcu).partsWitness
    exact declareFns_generic_meta toolchain _ _ _ w.declared
  | inst owner request _ _ a b c d
    hinst =>
    have hnone := compileInstance_generic_none hinst
    exact
      ⟨fun d hd hgen => absurd (hnone d hd) hgen, fun _ _ d _ hd _ =>
        hnone d (List.mem_of_getElem? hd)⟩

/-- A concrete function indexed inside `step.module.fns`. This is a mix of data and proof-only
evidence. -/
private structure ConcreteFnAt (step : Link.CompileStep) where
  /-- index of `src` in `step.module.fns` -/
  index : Nat
  /-- source Core function at `index` -/
  src : Core.Fn
  /-- `step.module.fns[index]?` equals `some src` -/
  srcAt : step.module.fns[index]? = some src
  /-- `src` has no type parameters -/
  plain : src.params.isEmpty = true

/-- Unpacked witness from `Link.StepFacts.declared` for a concrete function at `index`. This is a
mix of data and proof-only evidence. -/
private structure MacosDeclaredFn (step : Link.CompileStep)
    (parts : Driver.UnitParts macosToolchain) (index : Nat) (src : Core.Fn) where
  /-- compiled form of `src` -/
  fn : Driver.CompiledFn macosToolchain
  /-- declaration computed by `Driver.declare` -/
  own : Core.Decl
  /-- exported declaration at `index` -/
  decl : Core.Decl
  /-- `Driver.compiledFn` accepts `src` -/
  compiled : Driver.compiledFn macosToolchain parts src = .ok fn
  /-- `decl` sits at `index` in `step.unit.interface.exports` -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- `Driver.declare` produces `own` -/
  declared :
    Driver.declare macosToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  /-- `own` covers `decl` -/
  covers : Driver.DeclCovers own decl

/-- `StepFacts.declared` provides a named `MacosDeclaredFn` witness for any concrete function in
`step`. -/
private theorem stepFacts_declared {step : Link.CompileStep}
    {parts : Driver.UnitParts macosToolchain} (facts : Link.StepFacts macosToolchain step parts)
    (at_ : ConcreteFnAt step) : Nonempty (MacosDeclaredFn step parts at_.index at_.src) := by
  have ⟨fn, hOwn⟩ := facts.declared at_.index at_.src at_.srcAt at_.plain
  have ⟨own, decl, hFacts⟩ := hOwn
  have ⟨hComp, hExp, hTail⟩ := hFacts
  exact ⟨⟨fn, own, decl, hComp, hExp, hTail.1, hTail.2⟩⟩

/-- All per-function compilation, placement, and declaration evidence for a concrete function in a
Mach-O linked program. This is a mix of data and proof-only evidence. -/
private structure MacosFn {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  /-- index of the function's compilation step in `ctx.steps` -/
  {stepIdx : Nat}
  /-- index of the function within `step.module.fns` -/
  {index : Nat}
  /-- compilation step owning the function -/
  {step : Link.CompileStep}
  /-- compiled unit parts for `step` -/
  {parts : Driver.UnitParts macosToolchain}
  /-- `step` sits at `stepIdx` in `ctx.steps` -/
  stepAt : ctx.steps[stepIdx]? = some step
  /-- compilation facts for `step` and `parts` -/
  stepFacts : Link.StepFacts macosToolchain step parts
  /-- every function in `step.module` is concrete -/
  concrete : ∀ g ∈ step.module.fns, g.params.isEmpty = true
  /-- function names in `step.module` have no duplicates -/
  nodupModule : (step.module.fns.map (·.name)).Nodup
  /-- source Core function -/
  src : Core.Fn
  /-- compiled function record from `Driver.compiledFn` -/
  fn : Driver.CompiledFn macosToolchain
  /-- declaration computed by `Driver.declare` -/
  own : Core.Decl
  /-- declaration exported by `step.unit` -/
  decl : Core.Decl
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- resolved virtual address of `src.name` -/
  addr : Nat
  /-- `src` sits at `index` in `step.module.fns` -/
  found : step.module.fns[index]? = some src
  /-- `Driver.compiledFn` produced `fn` -/
  compiled : Driver.compiledFn macosToolchain parts src = .ok fn
  /-- `decl` sits at `index` in `step.unit.interface.exports` -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- `Driver.declare` produced `own` -/
  declared :
    Driver.declare macosToolchain (step.unit.interface.exports.take index ++ step.known) fn =
      .ok own
  /-- `own` covers `decl` -/
  covers : Driver.DeclCovers own decl
  /-- `fn.core` is `Link.inlinedAt` applied to `src` -/
  core : fn.core = Link.inlinedAt step.imports step.module.fns index src
  /-- `src.name` resolves to `addr` -/
  placed : (macosProgram run ctx.m).symbolAddr src.name = some addr
  /-- `addr` is not a C entry -/
  noCEntry : macosLink.cCall (macosProgram run ctx.m).env addr = none
  /-- `Lower.lowerFn` produced `flatFn` -/
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  /-- `flatFn` compiled and assembled into the Mach-O image at `addr` -/
  flatCompiled :
    MacosFlatCompiled flatFn servicedFn fn.allocated ((macosProgram run ctx.m).placementAt addr)
  /-- the stack data slot is aligned to `flatFn.dataAlign` at every 16-byte-aligned entry -/
  dataAligned :
    ∀ sp : BitVec 64,
      (sp.toNat + macosLink.retBytes) % 16 = 0 →
        macosLink.dataAddrAt (macosLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside the allocated frame's data section -/
  dataFits : flatFn.dataBytes ≤ (macosLink.frameOf fn.allocated).dataBytes
  /-- concrete functions in `step.module` have `generic = none` exports -/
  genExport :
    ∀ {k : Nat} {f : Core.Fn} {d : Core.Decl},
      step.module.fns[k]? = some f →
        step.unit.interface.exports[k]? = some d → f.params.isEmpty = true → d.generic = none

/-- Any constant cost assigned to a macOS service symbol in `macosProgram` is at least 1. -/
private theorem MacosProgCtx.svcCost {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    {sym : String} (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) {c : Nat}
    (hc : (macosProgram run ctx.m).symbolCost sym = some c) : 1 ≤ c := by
  cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
  | none => simp [macosProgram, hf] at hc
  | some d =>
    have hdName : d.name = sym := by simpa using List.find?_some hf
    have hSvcD : d.name ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := by
      rw [hdName]
      exact hsvc
    have hgn := ctx.svc_not_plain (List.mem_of_find?_eq_some hf) hSvcD
    change
      (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind
          (fun d => if d.bounded && d.cost.terms.isEmpty then some d.cost.const else none) =
        some c at hc
    rw [hf, Option.bind_some] at hc
    split at hc <;> cases hc
    exact (ctx.genMeta d (List.mem_of_find?_eq_some hf) hgn).2.2

/-- A resolved macOS service symbol matches a loaded libSystem import entry at `addr`. -/
private theorem MacosProgCtx.impEq {run : Link.HeadlineRun} (ctx : MacosProgCtx run) {sym : String}
    {addr : Nat} (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd)
    (haddr : ctx.m.link.symbolAddr sym = some addr) :
    ∃ imp, MacosServiceImport ctx.m sym imp ∧ addr = imp.entry := by
  obtain ⟨imp, himp⟩ := macosService_import_exists ctx.m hsvc
  exact ⟨imp, himp, Option.some.inj (haddr.symm.trans himp.addrEq)⟩

/-- Proof-only classification of a symbol that is not a macOS service stub. -/
private inductive MacosNonSvcSym {run : Link.HeadlineRun} (ctx : MacosProgCtx run) (sym : String) :
    Prop where
  /-- a concrete exported Millipede declaration -/
  |
  user (decl : Core.Decl) (mem : decl ∈ CompiledUnit.exports run.units) (name : decl.name = sym)
    (plain : decl.generic = none)
  /-- an external C function symbol -/
  | extern (sig : Core.Sig) (cfn : (macosProgram run ctx.m).CFn sym sig)

/-- Neither a concrete exported symbol nor an external C function symbol is a macOS service
symbol. -/
private theorem MacosProgCtx.noSvc {run : Link.HeadlineRun} (ctx : MacosProgCtx run) {sym : String}
    {addr : Nat} (haddr : ctx.m.link.symbolAddr sym = some addr) (h : MacosNonSvcSym ctx sym) :
    macosService sym = none := by
  cases h with
  | user decl hdm hname hgn =>
    subst hname
    obtain ⟨_, haddr', hab⟩ := ctx.userSym decl hdm hgn
    exact not_macosService_of_above96 ctx.m haddr' hab
  | extern _ hcfn =>
    obtain ⟨entry, hc, -⟩ := hcfn.made addr haddr
    exact
      ctx.notService_of_cCall haddr
        (by
          change
            (Option.map (cCallMeaning (macosProgram run ctx.m).env.1.oracle)
                  (MachEnv.cEntryAt (macosProgram run ctx.m).env.1 addr)).isSome =
              true
          rw [hc]
          rfl)

namespace MacosFn

/-- The `Link.ProgramCode` view associated with `fn`. -/
private abbrev program {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (_ : MacosFn ctx) :
    Link.ProgramCode macosLink :=
  macosProgram run ctx.m

/-- The `MacosStepSite` indexing `fn.step` inside `ctx.steps`. -/
private def stepSite {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    MacosStepSite ctx :=
  ⟨fn.stepIdx, fn.step, fn.stepAt⟩

/-- Declarations in scope when `fn` is declared. -/
private def known {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    List Core.Decl :=
  fn.step.unit.interface.exports.take fn.index ++ fn.step.known

/-- Source-level callees reachable from `fn.fn.core`, `fn.src`, and bodies visible to the inliner. -/
private def sourceCalls {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    List String :=
  fn.fn.core.body.callees ++
    (fn.src.body.callees ++
      (Inline.callees (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src).flatMap
        (·.body.callees))

/-- Inlining preserves the signature of `fn.src`. -/
private theorem sameSig {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    fn.fn.core.sig = fn.src.sig := by
  rw [fn.core]
  rfl

/-- Hidden-result callees of `fn.fn.allocated` match `Lower.hiddenCalls` of `fn.fn.core.body`. -/
private theorem hiddenCalls_eq {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) : fn.fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.fn.core.body :=
  (Link.runFn_hidden ⟨A64.regConv, fn.servicedFn, fn.fn.allocated, 64⟩
        fn.flatCompiled.backend).2.trans
    ((callServiceFn_hiddenCalls fn.flatCompiled.serviced).trans (Link.lowerFn_hidden fn.lowered).2)

/-- Every declaration in `fn.known` belongs to `fn.step.unit.interface.exports ++ fn.step.known`. -/
private theorem known_mem {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {d : Core.Decl} (hd : d ∈ fn.known) : d ∈ fn.step.unit.interface.exports ++ fn.step.known :=
  (List.mem_append.mp hd).elim (fun ht => List.mem_append_left _ (List.mem_of_mem_take ht))
    (List.mem_append_right _)

/-- `fn.parts.rewritten.fns` equals `Link.inlined` applied to `fn.step.module.fns`. -/
private theorem rewritten {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    fn.parts.rewritten.fns = Link.inlined fn.step.imports fn.step.module.fns := by
  rw [fn.stepFacts.facts.rewritten]
  simp only [Inline.module, Driver.concreteModule, Link.inlined,
    List.filter_eq_self.mpr fn.concrete]
  rfl

/-- `fn.fn.core` belongs to `fn.parts.rewritten.fns`. -/
private theorem coreMem {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    fn.fn.core ∈ fn.parts.rewritten.fns :=
  List.mem_of_getElem? (i := fn.index)
    (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

/-- `fn.declared` holds with the unpacked `Driver.CompiledFn` fields of `fn.fn`. -/
private theorem declared' {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    Driver.declare macosToolchain fn.known
        ⟨fn.src, fn.fn.core, Driver.fnCostModel macosToolchain fn.fn.core, fn.fn.allocated⟩ =
      .ok fn.own := by
  have hFacts := Driver.compiledFn_facts fn.compiled
  have h := fn.declared
  rw [show fn.fn = ⟨fn.fn.published, fn.fn.core, fn.fn.model, fn.fn.allocated⟩ from rfl,
    hFacts.published, hFacts.model] at h
  exact h

/-- `Driver.checkCodeLength` accepted `fn.fn.allocated` against `fn.fn.core`'s cost model. -/
private theorem codeLength' {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    Driver.checkCodeLength macosToolchain (Driver.fnCostModel macosToolchain fn.fn.core) fn.fn.core
        fn.fn.allocated =
      .ok () := by
  have hFacts := Driver.compiledFn_facts fn.compiled
  rw [← hFacts.model]
  exact hFacts.codeLength

/-- `Driver.checkFnCalls` accepted `fn.fn.core` in its concrete module scope. -/
private theorem recheck {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    Driver.checkFnCalls
        ⟨fn.step.known, fn.parts.rewritten, fn.parts.rewritten.fns.take fn.index, []⟩ fn.fn.core =
      .ok () := by
  have calls := fn.stepFacts.facts.recheckedCalls fn.step.instances fn.stepFacts.instances
  have own : Driver.ownInstances fn.step.imports fn.step.module = [] :=
    List.filterMap_eq_nil_iff.mpr fun request _ => by
      split
      · rename_i defined
        obtain ⟨g, gMember, named⟩ := List.any_eq_true.mp defined
        cases found : fn.step.module.fns.find? (·.name == request.generic) with
        | none =>
          simp at found
          exact absurd gMember (found g · |>.elim (by simpa using named))
        | some f =>
          simp [Driver.instanceSig, found,
            List.isEmpty_iff.mp (fn.concrete f (List.mem_of_find?_eq_some found))]
      · rfl
  rw [own] at calls
  have hconcr : ∀ g ∈ fn.parts.rewritten.fns, g.params.isEmpty = true := fun g member => by
    rw [fn.rewritten] at member
    obtain ⟨index', found⟩ := List.getElem?_of_mem member
    simp only [Link.inlined, List.getElem?_mapIdx] at found
    cases srcFound : fn.step.module.fns[index']? with
    | none => simp [srcFound] at found
    | some s =>
      simp only [srcFound, Option.map_some, Option.some.injEq] at found
      rw [← found]
      exact fn.concrete s (List.mem_of_getElem? srcFound)
  simpa [Link.CompileStep.known] using
    Driver.checkFnsCalls_at hconcr calls fn.index fn.fn.core
      (by simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, fn.found, fn.core])

/-- Any declaration in `fn.step.unit.interface.exports ++ fn.step.known` determines its program
signature, stack, constant bound, and sized cost. -/
private theorem declMeta {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {d : Core.Decl} (hd : d ∈ fn.step.unit.interface.exports ++ fn.step.known) :
    fn.program.sigs d.name = some d.sig ∧
      fn.program.symbolStack d.name = d.stack ∧
      fn.program.symbolCost d.name = d.bound ∧ fn.program.symbolSized d.name = d.sizeCost := by
  simp [program, macosProgram, decl_find?_of_nodup ctx.nodup (fn.stepSite.decl_in_exports hd)]

/-- `fn.src.name` has the signature, stack, constant bound, and sized cost of `fn.decl`. -/
private theorem declFacts {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    fn.program.sigs fn.src.name = some fn.src.sig ∧
      fn.program.symbolStack fn.src.name = fn.decl.stack ∧
      fn.program.symbolCost fn.src.name = fn.decl.bound ∧
      fn.program.symbolSized fn.src.name = fn.decl.sizeCost := by
  obtain ⟨named, signed, -⟩ := Driver.declare_name fn.declared
  have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? fn.exported))
  have hCoreName : fn.fn.core.name = fn.src.name := by
    rw [fn.core]
    rfl
  rw [fn.covers.name, named, hCoreName] at d
  refine ⟨?_, d.2⟩
  have h1 := d.1
  rwa [fn.covers.sig, signed, fn.core] at h1

/-- Any declaration found in `fn.known` determines its program stack, constant bound, and sized
cost. -/
private theorem knownDecl {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {sym : String} {d : Core.Decl} (hfk : Core.Decl.find? fn.known sym = some d) :
    d.name = sym ∧
      fn.program.symbolStack sym = d.stack ∧
      fn.program.symbolCost sym = d.bound ∧ fn.program.symbolSized sym = d.sizeCost := by
  have hn : d.name = sym := by simpa using List.find?_some hfk
  have d' := fn.declMeta (fn.known_mem (List.mem_of_find?_eq_some hfk))
  rw [hn] at d'
  exact ⟨hn, d'.2⟩

/-- Every function in `fn.parts.rewritten.fns` has its signature recorded in `fn.program.sigs`. -/
private theorem rewrittenSig {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    ∀ g ∈ fn.parts.rewritten.fns, fn.program.sigs g.name = some g.sig := fun g mem => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx] at hj
  cases srcFound : fn.step.module.fns[j]? with
  | none => simp [srcFound] at hj
  | some s =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at hj
    subst hj
    obtain ⟨dj⟩ :=
      stepFacts_declared fn.stepFacts
        ⟨j, s, srcFound, fn.concrete s (List.mem_of_getElem? srcFound)⟩
    have rewAt :
      fn.parts.rewritten.fns[j]? =
        some (Link.inlinedAt fn.step.imports fn.step.module.fns j s) := by
      simp [fn.rewritten, Link.inlined, List.getElem?_mapIdx, srcFound]
    have hRwNodup : (fn.parts.rewritten.fns.map (·.name)).Nodup := by
      rw [fn.rewritten, Link.inlined_names]
      exact fn.nodupModule
    have hcore :=
      Link.find?_key (test := (·.name == s.name))
        ⟨Core.Fn.name, hRwNodup, List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts dj.compiled).core] at hcore
    obtain ⟨named, signed, -⟩ := Driver.declare_name dj.declared
    have d := fn.declMeta (List.mem_append_left _ (List.mem_of_getElem? dj.exported))
    rw [dj.covers.name, dj.covers.sig, named, signed, Option.some.inj hcore] at d
    exact d.1

/-- Every internal call site in `fn.fn.core.body` matches the signature recorded in
`fn.program.sigs`. -/
private theorem callSigs {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    ∀ sym sig, (sym, sig) ∈ Lower.callSites fn.fn.core.body → fn.program.sigs sym = some sig :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, hd⟩
  · obtain ⟨g, early, hgs⟩ := Link.lookup_fns own
    have := fn.rewrittenSig g (List.mem_of_mem_take early)
    rwa [hgs.1, hgs.2] at this
  · obtain ⟨found, signed, _⟩ := hd
    have := (fn.declMeta (List.mem_append_right _ (List.mem_of_find?_eq_some found))).1
    rwa [(by simpa using List.find?_some found : d.name = sym), signed] at this

/-- Every internal call site in `fn.fn.core.body` names a concrete exported declaration. -/
private theorem declMem {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites fn.fn.core.body →
        ∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none :=
  fun sym sig mem => by
  have sigs := Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs fn.recheck) sym sig mem
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, hd⟩
  · obtain ⟨g, early, hgs⟩ := Link.lookup_fns own
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp early
    have hlenRw : fn.parts.rewritten.fns.length = fn.step.module.fns.length := by
      simp [fn.rewritten, Link.inlined]
    have hlenExp : fn.step.unit.interface.exports.length = fn.step.module.fns.length := by
      have := congrArg List.length fn.stepFacts.names
      simp at this
      exact this
    have hkFns : k < fn.step.module.fns.length := by
      simp only [List.length_take] at hk
      omega
    have hkExp : k < fn.step.unit.interface.exports.length := by omega
    have hgAt : fn.parts.rewritten.fns[k]? = some g := by
      rw [List.getElem?_eq_getElem (by omega), ←
        List.getElem_take (xs := fn.parts.rewritten.fns) (i := k) (j := fn.index) (h := hk), hgk]
    have hgn : g.name = fn.step.module.fns[k].name := by
      rw [fn.rewritten, Link.inlined, List.getElem?_mapIdx, List.getElem?_eq_getElem hkFns] at hgAt
      simpa [Link.inlinedAt] using congrArg (·.name) (Option.some.inj hgAt).symm
    have hdn : fn.step.unit.interface.exports[k].name = fn.step.module.fns[k].name := by
      have h := congrArg (·[k]?) fn.stepFacts.names
      simp [List.getElem?_eq_getElem hkExp, List.getElem?_eq_getElem hkFns] at h
      exact h
    exact
      ⟨fn.step.unit.interface.exports[k],
        fn.stepSite.decl_in_exports (List.mem_append_left _ (List.getElem_mem hkExp)), by
        rw [hdn, ← hgn, hgs.1],
        fn.genExport (List.getElem?_eq_getElem hkFns) (List.getElem?_eq_getElem hkExp)
          (fn.concrete _ (List.getElem_mem hkFns))⟩
  · obtain ⟨found, _, hgen⟩ := hd
    exact
      ⟨d, fn.stepSite.decl_in_exports (List.mem_append_right _ (List.mem_of_find?_eq_some found)),
        by simpa using List.find?_some found, hgen⟩

/-- Every symbol called by `fn.fn.allocated.code` is a Core callee, an extern C call, or a macOS
service stub. -/
private theorem codeCalls {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      sym ∈ fn.fn.core.body.callees ∨
        sym ∈ (Lower.externSites fn.fn.core.body).map (·.1) ∨
        sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd :=
  Link.checkCodeCalls_os (Driver.compiledFn_facts fn.compiled).calls

/-- The stack requirement of `fn.fn.allocated` fits within `fn.program.symbolStack fn.src.name`. -/
private theorem stackLe {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated ≤
      fn.program.symbolStack fn.src.name := by
  have hFold (l : List String)
    (hl :
      ∀ sym ∈ l,
        (fn.program.placementAt fn.addr).symbolStack sym ≤
          ((Core.Decl.find? fn.known sym).map (·.stack)).getD Driver.cStack) :
    List.foldr max 0 (l.map (fn.program.placementAt fn.addr).symbolStack) ≤
      List.foldr max 0
        (l.map fun s => ((Core.Decl.find? fn.known s).map (·.stack)).getD Driver.cStack) := by
    induction l with
    | nil => simp
    | cons s r ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact
        Nat.max_le.mpr
          ⟨Nat.le_trans (hl s List.mem_cons_self) (Nat.le_max_left _ _),
            Nat.le_trans (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) (Nat.le_max_right _ _)⟩
  refine
    Nat.le_trans
      (Nat.le_of_eq
        (Link.stackNeed_callSyms macosLink (fn.program.placementAt fn.addr) fn.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_left (hFold _ fun sym mem => ?_) _)
        (Nat.le_trans (Nat.le_of_eq (Link.declare_stack fn.declared).symm)
          (Nat.le_trans fn.covers.stack (Nat.le_of_eq fn.declFacts.2.1.symm))))
  cases hfk : Core.Decl.find? fn.known sym with
  | some _ => simpa [hfk, MacosFn.known] using Nat.le_of_eq (fn.knownDecl hfk).2.1
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rcases fn.codeCalls sym mem with called | extern | svc
    · have hdef : ∃ d ∈ fn.known, d.name = sym := by
        rcases Driver.checkFnCalls_callees fn.recheck called with early | inSc | ⟨d, hm, hd⟩
        · rw [List.map_take, fn.rewritten, Link.inlined_names, ← fn.stepFacts.names, ←
            List.map_take] at early
          obtain ⟨d, hm, hn⟩ := List.mem_map.mp early
          exact ⟨d, List.mem_append_left _ hm, hn⟩
        · simp at inSc
        · exact ⟨d, List.mem_append_right _ hm, hd.1⟩
      obtain ⟨d, hm, hn⟩ := hdef
      exact absurd (by simpa using hn) (List.find?_eq_none.mp hfk d hm)
    · simp [program, macosProgram,
        decl_find?_none
            (ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) sym
              (Driver.cImports_externs fn.stepFacts.cImports ⟨fn.fn.core, fn.coreMem, extern⟩))]
    · cases hfAll : Core.Decl.find? (CompiledUnit.exports run.units) sym with
      | none => simp [program, macosProgram, hfAll]
      | some dLate =>
        have hname : dLate.name = sym := by simpa using List.find?_some hfAll
        have hSvcLate : dLate.name ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := by
          rw [hname]
          exact svc
        simp [program, macosProgram, hfAll,
          (ctx.genMeta dLate (List.mem_of_find?_eq_some hfAll)
                (ctx.svc_not_plain (List.mem_of_find?_eq_some hfAll) hSvcLate)).1]

/-- Every function in `fn.step.module` passed Core type-checking and borrow-checking. -/
private theorem checked {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {k : Nat} {f : Core.Fn} (fk : fn.step.module.fns[k]? = some f) :
    Inline.checked .w64 (Link.callableAt fn.step k) f := by
  have hc : (Driver.concreteModule fn.step.imports fn.step.module).fns = fn.step.module.fns :=
    List.filter_eq_self.mpr fn.concrete
  have fk' : (Driver.concreteModule fn.step.imports fn.step.module).fns[k]? = some f := by
    rw [hc]
    exact fk
  have types := Link.check_module_at fn.stepFacts.facts.checked.1 k f fk'
  rw [hc] at types
  have fMem : f ∈ (Driver.concreteModule fn.step.imports fn.step.module).fns := by
    rw [hc]
    exact List.mem_of_getElem? fk
  exact ⟨types, Link.borrow_module_fn fn.stepFacts.facts.checked.2 f fMem⟩

/-- Every symbol in `fn.sourceCalls` is either an earlier function in the same module or a concrete
declaration in `fn.step.known`. -/
private theorem sourceCalls_ok {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) :
    ∀ sym ∈ fn.sourceCalls,
      sym ∈ (fn.step.module.fns.take fn.index).map (·.name) ∨
        ∃ decl ∈ fn.step.known, decl.name = sym ∧ decl.generic = none := by
  intro sym hsym
  simp only [sourceCalls, List.mem_append, List.mem_flatMap] at hsym
  rcases hsym with hc | hs | ⟨g, hg, hcal⟩
  · rcases Driver.checkFnCalls_callees fn.recheck hc with early | inSc | imp
    · left
      rw [List.map_take, fn.rewritten, Link.inlined_names, ← List.map_take] at early
      simpa using early
    · simp at inSc
    · exact Or.inr imp
  · exact fn.stepFacts.callees fn.concrete fn.index fn.src fn.found sym hs
  · rcases Link.visible_cases (List.mem_filter.mp hg).1 with ⟨d, hd, hbody⟩ | ⟨e, _, heAt⟩
    · obtain ⟨other, ho, hng⟩ :=
        Link.checkPublishedCalls_mem fn.stepFacts.facts.publishedCalls d hd g hbody sym hcal
      exact Or.inr ⟨other, List.mem_append_left _ ho, hng.1, hng.2⟩
    · rcases fn.stepFacts.callees fn.concrete e g heAt sym hcal with h | h
      · exact Or.inl (List.map_subset _ (List.take_subset_take_left _ (by omega)) h)
      · exact Or.inr h

/-- `Driver.sizedCharge` returns `none` on every macOS service symbol. -/
private theorem svcSizedNone {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {sym : String} (hsvc : sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd) :
    Driver.sizedCharge fn.known fn.fn.core sym = none := by
  cases hfk : Core.Decl.find? fn.known sym with
  | none => simp [Driver.sizedCharge, hfk]
  | some
    d =>
    have hdm := fn.stepSite.decl_in_exports (fn.known_mem (List.mem_of_find?_eq_some hfk))
    have hname : d.name = sym := by simpa using List.find?_some hfk
    have hSvcD : d.name ∈ (Os.macos.serviceCalls.getD []).map Prod.snd := by
      rw [hname]
      exact hsvc
    simp [Driver.sizedCharge, hfk, (ctx.genMeta d hdm (ctx.svc_not_plain hdm hSvcD)).2.1]

/-- No macOS service symbol appears in `fn.fn.allocated.hiddenCalls`, and its stack allowance covers
`macosTarget.retBytes`. -/
private theorem impAllowed {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx) :
    ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∉ fn.fn.allocated.hiddenCalls ∧ macosTarget.retBytes ≤ fn.program.symbolStack sym := by
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  refine fun sym hsvc =>
    ⟨fun hmem => ?_, by
      change 0 ≤ _
      exact Nat.zero_le _⟩
  rw [fn.hiddenCalls_eq] at hmem
  rcases Link.FnBuild.mem_hiddenCalls.mp (List.contains_iff_mem.mpr hmem) with ⟨sig, site, -⟩ |
    ⟨sig, site, -⟩
  · obtain ⟨decl, hdm, hdn⟩ := fn.declMem sym sig site
    rw [← hdn.1] at hsvc
    exact ctx.svc_not_plain hdm hsvc hdn.2
  · obtain ⟨_, isC⟩ := (hExtCFn sym sig site).entry
    obtain ⟨_, placed, hc⟩ := fn.program.cMeaning_some isC
    obtain ⟨_, himp⟩ := macosService_import_exists ctx.m hsvc
    obtain ⟨_, hnum⟩ := himp.serviceNum
    rw [himp.symEq, ctx.notService_of_cCall placed (congrArg Option.isSome hc)] at hnum
    cases hnum

/-- Narrowed Core environment and callee cost table for proving `CalleesWithin` on `fn`. This is a
mix of data and proof-only evidence. -/
private structure MacosNarrowCtx {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- narrowed Core environment -/
  core' : Core.Env
  /-- callee step-bound table -/
  cost' : String → Option Nat
  /-- every Core callee in `fn.fn.core.body.callees` realises its narrowed specification -/
  narReal : ∀ sym ∈ fn.fn.core.body.callees, (fn.program.narrow core' cost').Realises sym
  /-- `cost'` is either the sized-charge overlay or `fn.program.symbolCost` -/
  costEq :
    cost' =
        (fun sym => (Driver.sizedCharge fn.known fn.fn.core sym).or (fn.program.symbolCost sym)) ∨
      cost' = fn.program.symbolCost
  /-- every macOS service call in `fn.fn.allocated.code` has a positive cost when bounded -/
  svcCost :
    ∀ sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd,
      sym ∈ Backend.callSyms fn.fn.allocated.code → ∀ c, cost' sym = some c → 1 ≤ c

/-- Proof-only evidence that a called symbol is an external C function matching `fn`'s hidden-result
set and having no declared step bound. -/
private structure MacosCodeSymCFn {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    {fn : MacosFn ctx} (nc : MacosNarrowCtx fn) (sym : String) (sig : Core.Sig) : Prop where
  /-- `sym` is a verified C function at signature `sig` -/
  cfn : fn.program.CFn sym sig
  /-- `hiddenCalls.contains sym` matches `Lower.Convention.hiddenOf .w64 sig` -/
  hiddenEq : fn.fn.allocated.hiddenCalls.contains sym = Lower.Convention.hiddenOf .w64 sig
  /-- `nc.cost' sym` is `none` -/
  costNone : nc.cost' sym = none

/-- An external C call site inside `fn.fn.core.body`. This is a mix of data and proof-only
evidence. -/
private structure MacosExternSite {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- external C symbol name -/
  sym : String
  /-- declared Core signature of the C function -/
  sig : Core.Sig
  /-- the pair `(sym, sig)` appears in `Lower.externSites fn.fn.core.body` -/
  mem : (sym, sig) ∈ Lower.externSites fn.fn.core.body

/-- Every external C call site inside `fn.fn.core.body` yields `MacosCodeSymCFn`. -/
private theorem codeSyms_extern {run : Link.HeadlineRun} {ctx : MacosProgCtx run} {fn : MacosFn ctx}
    (nc : MacosNarrowCtx fn) (site : MacosExternSite fn) :
    MacosCodeSymCFn nc site.sym site.sig := by
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  have hcfn := hExtCFn site.sym site.sig site.mem
  have hnotDecl : site.sym ∉ Link.declaredSymbols run.units :=
    ctx.notDeclOfCImp fn.step (List.mem_of_getElem? fn.stepAt) site.sym
      (Driver.cImports_externs fn.stepFacts.cImports
        ⟨fn.fn.core, fn.coreMem, List.mem_map.mpr ⟨(site.sym, site.sig), site.mem, rfl⟩⟩)
  have hhid :
    fn.fn.allocated.hiddenCalls.contains site.sym = Lower.Convention.hiddenOf .w64 site.sig := by
    rw [fn.hiddenCalls_eq]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inr ⟨site.sig, site.mem, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', -⟩ | ⟨sig', site', hh⟩
    · obtain ⟨decl', hdm, hdn⟩ := fn.declMem site.sym sig' site'
      rw [← hdn.1] at hnotDecl
      exact absurd (List.mem_map_of_mem hdm) hnotDecl
    · obtain ⟨_, isC⟩ := hcfn.entry
      obtain ⟨addr, placed, -⟩ := fn.program.cMeaning_some isC
      have hEq : Lower.Convention.hiddenOf .w64 site.sig = Lower.Convention.hiddenOf .w64 sig' :=
        (A64.link_facts.cHidden_made fn.program.env.1 addr site.sym site.sig
              (hcfn.made addr placed)).symm.trans
          (A64.link_facts.cHidden_made fn.program.env.1 addr site.sym sig'
            ((hExtCFn site.sym sig' site').made addr placed))
      rw [hEq]
      exact hh
  have hNoneKnown : Core.Decl.find? fn.known site.sym = none :=
    decl_find?_none fun hm => by
      obtain ⟨d, hd, hn⟩ := List.mem_map.mp hm
      rw [← hn] at hnotDecl
      exact hnotDecl (List.mem_map_of_mem (fn.stepSite.decl_in_exports (fn.known_mem hd)))
  refine ⟨hcfn, hhid, ?_⟩
  rcases nc.costEq with hEq | hEq
  · rw [hEq]
    simp [program, macosProgram, Driver.sizedCharge, hNoneKnown, decl_find?_none hnotDecl]
  · rw [hEq]
    simp [program, macosProgram, decl_find?_none hnotDecl]

/-- Every symbol called by `fn.fn.allocated.code` is a concrete Core callee, an external C function,
or a macOS libSystem service stub. -/
private theorem codeSyms {run : Link.HeadlineRun} {ctx : MacosProgCtx run} {fn : MacosFn ctx}
    (nc : MacosNarrowCtx fn) :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ((∃ decl ∈ CompiledUnit.exports run.units, decl.name = sym ∧ decl.generic = none) ∧
          (fn.program.narrow nc.core' nc.cost').Realises sym ∧
          fn.fn.allocated.hiddenCalls.contains sym = fn.program.hiddenResult sym) ∨
        (∃ sig, MacosCodeSymCFn nc sym sig) ∨
        (sym ∈ (Os.macos.serviceCalls.getD []).map Prod.snd ∧
          ∀ c, nc.cost' sym = some c → 1 ≤ c) := by
  intro sym hsym
  have hExtCFn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem
  rcases fn.codeCalls sym hsym with called | extern | svc
  · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
    obtain ⟨decl, hdm, hdn⟩ := fn.declMem sym sig site
    have hreal := nc.narReal sym called
    refine Or.inl ⟨⟨decl, hdm, hdn.1, hdn.2⟩, hreal, ?_⟩
    rw [fn.hiddenCalls_eq, Link.ProgramCode.hiddenResult, fn.callSigs sym sig site, Option.any_some]
    refine
      Bool.eq_iff_iff.mpr
        ⟨fun h => ?_, fun h => Link.FnBuild.mem_hiddenCalls.mpr (.inl ⟨sig, site, h⟩)⟩
    rcases Link.FnBuild.mem_hiddenCalls.mp h with ⟨sig', site', hh⟩ | ⟨sig', site', -⟩
    · rwa [Option.some.inj ((fn.callSigs sym sig' site').symm.trans (fn.callSigs sym sig site))] at
        hh
    · obtain ⟨_, isC⟩ := (hExtCFn sym sig' site').entry
      obtain ⟨a', f', hc'⟩ := fn.program.cMeaning_some isC
      rw [hreal.noC a' f'] at hc'
      cases hc'
  · obtain ⟨p, site, heq⟩ := List.mem_map.mp extern
    rcases p with ⟨s', sig⟩
    simp only at heq
    rw [heq] at site
    exact Or.inr (.inl ⟨sig, fn.codeSyms_extern nc ⟨sym, sig, site⟩⟩)
  · exact Or.inr (.inr ⟨svc, nc.svcCost sym svc hsym⟩)

/-- A resolved non-C callee site inside `fn.fn.allocated.code`. This is a mix of data and proof-only
evidence. -/
private structure MacosCalleeSite {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- called symbol name -/
  sym : String
  /-- resolved virtual address of `sym` -/
  addr : Nat
  /-- `sym` appears in `Backend.callSyms fn.fn.allocated.code` -/
  inCode : sym ∈ Backend.callSyms fn.fn.allocated.code
  /-- `sym` resolves to `addr` -/
  addrEq : (fn.program.placementAt fn.addr).symbolAddr sym = some addr
  /-- `addr` is not a C entry -/
  noCEntry : macosTarget.cCall fn.program.env addr = none

/-- Every non-C callee in `fn.fn.allocated.code` realises its `macosServiceCalls` meaning within
`nc.cost'`. -/
private theorem callee_ok {run : Link.HeadlineRun} {ctx : MacosProgCtx run} {fn : MacosFn ctx}
    (nc : MacosNarrowCtx fn) (site : MacosCalleeSite fn) :
    macosTarget.RealisesWithin fn.program.env (fn.program.placementAt fn.addr).code site.addr
      ((fn.program.placementAt fn.addr).symbolStack site.sym)
      (fn.fn.allocated.hiddenCalls.contains site.sym) (nc.cost' site.sym)
      (fun _ _ world args mem outcome =>
        macosServiceCalls (macosTarget.oracle fn.program.env)
            (fn.program.narrow nc.core' nc.cost').calls site.sym world args mem =
          some outcome) := by
  rcases fn.codeSyms nc site.sym site.inCode with ⟨hdecl, hreal, hhid⟩ | ⟨_, hcfn⟩ |
    ⟨hsvc, hcostPos⟩
  · obtain ⟨decl, hdm, hdn⟩ := hdecl
    rw [macosServiceCalls_eq_self (ctx.noSvc site.addrEq (.user decl hdm hdn.1 hdn.2))]
    have hrw := hreal.code site.addr (by simpa [Link.ProgramCode.narrow] using site.addrEq)
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    have hh1 :
      ((fn.program.narrow nc.core' nc.cost').site site.addr site.sym).hiddenResult =
        fn.fn.allocated.hiddenCalls.contains site.sym :=
      hhid.symm
    have hentryOk' :
      macosTarget.EntryOk site.addr
        ((fn.program.narrow nc.core' nc.cost').site site.addr site.sym).hiddenResult args retAddr
        ((fn.program.narrow nc.core' nc.cost').site site.addr site.sym).need entry sp := by
      rw [hh1]
      exact hentryOk
    exact hrw entry sp retAddr args linMem hidden outcome hcodeIn hentryOk' hview hundef hmean
  · obtain ⟨entry, hcAt, -⟩ := hcfn.cfn.made site.addr site.addrEq
    have hcMean :
      macosTarget.cCall fn.program.env site.addr =
        some (cCallMeaning fn.program.env.1.oracle entry) := by
      change
        Option.map (cCallMeaning fn.program.env.1.oracle)
            (MachEnv.cEntryAt fn.program.env.1 site.addr) =
          _
      rw [hcAt]
      rfl
    have hnoC := site.noCEntry
    rw [hcMean] at hnoC
    cases hnoC
  · obtain ⟨imp, himp, hEntry⟩ := ctx.impEq hsvc site.addrEq
    have hnotHid : fn.fn.allocated.hiddenCalls.contains site.sym = false := by
      simp [(fn.impAllowed site.sym hsvc).1]
    rw [hnotHid, hEntry, ← himp.symEq]
    obtain ⟨num, hsvcNum⟩ := himp.serviceNum
    rcases heqEnv : fn.program.env with ⟨env1, env2⟩
    have hstub :=
      callServiceStub_realises (c :=
        ⟨env1, env2, imp, num, (fn.program.placementAt fn.addr).code,
          (fn.program.narrow nc.core' nc.cost').calls,
          (fn.program.placementAt fn.addr).symbolStack imp.symbol⟩)
        ⟨by
          have h : macosTarget.syscalls fn.program.env = SyscallSpec.linux := rfl
          simpa [macosTarget, A64.target, heqEnv] using h, by
          rw [show env2 = run.loaded.imports
              by
              have : fn.program.env.2 = run.loaded.imports := rfl
              simpa [heqEnv] using this]
          exact ctx.m.find_import himp.inImports, hsvcNum⟩
    intro entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    have hrun :=
      hstub entry sp retAddr args linMem hidden outcome hcodeIn hentryOk hview hundef hmean
    obtain ⟨steps, final, hOut⟩ := hrun
    refine ⟨steps, final, hOut.1, hOut.2.1, hOut.2.2.1, fun b hb => ?_⟩
    rw [himp.symEq] at hb
    exact Nat.le_trans (hOut.2.2.2 1 rfl) (hcostPos b hb)

/-- A single `macosServiceCalls` invocation inside `fn.fn.allocated.code`. This is a mix of data and
proof-only evidence. -/
private structure MacosServiceCallSite {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    {fn : MacosFn ctx} (nc : MacosNarrowCtx fn) where
  /-- called symbol name -/
  sym : String
  /-- `sym` appears in `Backend.callSyms fn.fn.allocated.code` -/
  inCode : sym ∈ Backend.callSyms fn.fn.allocated.code
  /-- event log before the call -/
  world : World
  /-- argument words passed to the call -/
  args : List (BitVec macosTarget.wordBits)
  /-- memory before the call -/
  mem : Memory
  /-- call outcome returned by `macosServiceCalls` -/
  outcome : CallOutcome macosTarget.wordBits
  /-- `macosServiceCalls` returns `some outcome` -/
  called :
    macosServiceCalls (macosTarget.oracle fn.program.env)
        (fn.program.narrow nc.core' nc.cost').calls sym world args mem =
      some outcome

/-- Every `macosServiceCalls` callee in `fn.fn.allocated.code` appends to `world` and preserves
memory regions. -/
private theorem callee_world_regions {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    {fn : MacosFn ctx} {nc : MacosNarrowCtx fn} (cs : MacosServiceCallSite nc) :
    cs.world <+: cs.outcome.world ∧ cs.outcome.mem.regions = cs.mem.regions := by
  have hcall := cs.called
  rcases fn.codeSyms nc cs.sym cs.inCode with ⟨⟨decl, hdm, hdn⟩, hreal, -⟩ | ⟨_, hcfn⟩ | ⟨hsvc, -⟩
  · obtain ⟨_, haddr', hab⟩ := ctx.userSym decl hdm hdn.2
    rw [← hdn.1] at hcall hreal
    rw [macosServiceCalls_eq_self (not_macosService_of_above96 ctx.m haddr' hab),
      (fn.program.narrow nc.core' nc.cost').calls_of_noC hreal.noC] at hcall
    exact
      ⟨Link.canonicalCalls_appends (width := macosLink.width)
          ⟨(fn.program.narrow nc.core' nc.cost').core, (fn.program.narrow nc.core' nc.cost').sigs,
            decl.name, cs.world, cs.args, cs.mem⟩
          hcall,
        Link.canonicalCalls_keepsRegions (width := macosLink.width)
          ⟨(fn.program.narrow nc.core' nc.cost').core, (fn.program.narrow nc.core' nc.cost').sigs,
            decl.name, cs.world, cs.args, cs.mem⟩
          hcall⟩
  · obtain ⟨meaning, isC⟩ := hcfn.cfn.entry
    obtain ⟨addr, placed, hcCall⟩ := fn.program.cMeaning_some isC
    rw [macosServiceCalls_eq_self
        (ctx.notService_of_cCall placed (congrArg Option.isSome hcCall))] at hcall
    have isC' : (fn.program.narrow nc.core' nc.cost').cMeaning cs.sym = some meaning := isC
    rw [Link.ProgramCode.calls, isC'] at hcall
    exact
      ⟨A64.link_facts.cCall_appends fn.program.env.1 addr meaning hcCall cs.world cs.args cs.mem
          cs.outcome hcall,
        A64.link_facts.cCall_keepsRegions fn.program.env.1 addr meaning hcCall cs.world cs.args
          cs.mem cs.outcome hcall⟩
  · obtain ⟨imp, himp⟩ := macosService_import_exists ctx.m hsvc
    obtain ⟨_, hsvcNum⟩ := himp.serviceNum
    rw [himp.symEq] at hsvcNum
    simp only [macosServiceCalls, hsvcNum] at hcall
    split at hcall
    · exact perform_appends_regions hcall
    · cases hcall

/-- All callees of `fn.fn.allocated.code` satisfy `macosTarget.CalleesWithin` under `nc`. -/
private theorem callees_realise {run : Link.HeadlineRun} {ctx : MacosProgCtx run} {fn : MacosFn ctx}
    (nc : MacosNarrowCtx fn) :
    macosTarget.CalleesWithin fn.program.env (fn.program.placementAt fn.addr)
      (macosServiceCalls (macosTarget.oracle fn.program.env)
        (fn.program.narrow nc.core' nc.cost').calls)
      nc.cost' (Backend.callSyms fn.fn.allocated.code) fn.fn.allocated.hiddenCalls := by
  have hCodeSyms := fn.codeSyms nc
  have hImpNoC {imp} (himp : imp ∈ run.loaded.imports) :
    macosTarget.cCall fn.program.env imp.entry = none := ctx.impNoC _ himp
  refine
    ⟨fun sym hsym addr haddr hnoC => fn.callee_ok nc ⟨sym, addr, hsym, haddr, hnoC⟩, ?_,
      fun s hs w a m o hc => (fn.callee_world_regions (nc := nc) ⟨s, hs, w, a, m, o, hc⟩).1,
      fun s hs w a m o hc => (fn.callee_world_regions (nc := nc) ⟨s, hs, w, a, m, o, hc⟩).2, ?_, ?_⟩
  · intro sym hsym addr meaning haddr hcCall world args mem outcome hcall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨sig, hcfn⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall
      cases hcCall
    · rw [macosServiceCalls_eq_self (ctx.noSvc haddr (.extern sig hcfn.cfn))] at hcall
      have hcMean : (fn.program.narrow nc.core' nc.cost').cMeaning sym = some meaning := by
        unfold Link.ProgramCode.cMeaning
        have haddr' : fn.program.symbolAddr sym = some addr := haddr
        rw [haddr', Option.bind_some]
        exact hcCall
      rw [Link.ProgramCode.calls, hcMean] at hcall
      exact hcall
    · obtain ⟨_, himp, hEntry⟩ := ctx.impEq hsvc haddr
      rw [hEntry, hImpNoC himp.inImports] at hcCall
      cases hcCall
  · intro sym hsym addr _world _args _mem _out haddr _
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨_, hcfn⟩ | ⟨hsvc, -⟩
    · exact hreal.stackRoom addr (by simpa [Link.ProgramCode.narrow] using haddr)
    · exact hcfn.cfn.stackRoom
    · exact (fn.impAllowed sym hsvc).2
  · intro _ sym hsym addr haddr hcCall
    rcases hCodeSyms sym hsym with ⟨_, hreal, -⟩ | ⟨sig, hcfn⟩ | ⟨hsvc, -⟩
    · rw [hreal.noC addr (by simpa [Link.ProgramCode.narrow] using haddr)] at hcCall
      simp at hcCall
    · rw [hcfn.hiddenEq]
      exact
        (Bool.eq_iff_iff.mp
            (A64.link_facts.cHidden_made fn.program.env.1 addr sym sig
              (hcfn.cfn.made addr haddr))).symm
    · obtain ⟨_, himp, hEntry⟩ := ctx.impEq hsvc haddr
      rw [hEntry, hImpNoC himp.inImports] at hcCall
      simp at hcCall

/-- Narrowed Core environment and cost map whose callees are realised for `fn`. This is a mix of
data and proof-only evidence. -/
private structure MacosCoreNarrow {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- narrowed Core function environment -/
  core' : Core.Env
  /-- narrowed per-symbol step-cost map -/
  cost' : String → Option Nat
  /-- every Core callee of `fn` is realised in the narrowed program -/
  callees : ∀ sym ∈ fn.fn.core.body.callees, (fn.program.narrow core' cost').Realises sym

/-- Every internal call site of `fn.fn.core.body` realises its Flat call meaning under
`macosServiceCalls`. -/
private theorem coreCompiled_callees {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    {fn : MacosFn ctx} (cn : MacosCoreNarrow fn) (free : Nat → Bool) :
    Lower.EnvRealises .w64 free (Lower.callSites fn.fn.core.body)
      (fn.program.narrow cn.core' cn.cost').coreCtx.env
      (Link.flatCtx macosLink fn.program.env
          (macosServiceCalls (macosTarget.oracle fn.program.env)
            (fn.program.narrow cn.core' cn.cost').calls)).env :=
  fun sym sig member => by
  obtain ⟨decl, hdm, hdn⟩ := fn.declMem sym sig member
  obtain ⟨_, ha', hab⟩ := ctx.userSym decl hdm hdn.2
  rw [← hdn.1] at member ⊢
  have callee := cn.callees decl.name (Driver.mem_callees_of_callSites member)
  exact
    (Link.canonical_realises
          ⟨(fn.program.narrow cn.core' cn.cost').core, fn.program.sigs, decl.name,
            fn.callSigs decl.name sig member,
            (callee.typed sig (fn.callSigs decl.name sig member)).representable _⟩
          callee.appends _).flat
      fun world words mem out called => by
      show
        macosServiceCalls (macosTarget.oracle fn.program.env)
            (fn.program.narrow cn.core' cn.cost').calls decl.name world _ mem =
          some out
      rw [macosServiceCalls_eq_self (not_macosService_of_above96 ctx.m ha' hab),
        (fn.program.narrow cn.core' cn.cost').calls_of_noC callee.noC]
      exact called

/-- Every external C call site of `fn.fn.core.body` realises its Flat call meaning under
`macosServiceCalls`. -/
private theorem coreCompiled_externs {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) (core' : Core.Env) (cost' : String → Option Nat) (free : Nat → Bool) :
    ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.externSites fn.fn.core.body →
        Lower.RealisesC .w64 free sig
          (fun vals world =>
            (fn.program.narrow core' cost').coreCtx.callExtern (.cfn sym) sig vals world)
          fun world words mem out =>
          (Link.flatCtx macosLink fn.program.env
                  (macosServiceCalls (macosTarget.oracle fn.program.env)
                    (fn.program.narrow core' cost').calls)).env
              sym world (words.map (BitVec.ofNat Core.Width.w64.bits)) mem =
            some out :=
  fun sym sig member => by
  have hcfn := ctx.extCFn fn.stepAt fn.stepFacts.partsOk fn.fn.core fn.coreMem sym sig member
  obtain ⟨meaning, isC⟩ := hcfn.entry
  obtain ⟨addr, placed, hcCall⟩ := fn.program.cMeaning_some isC
  refine fun conv convOk vals world r words mem fits represents free' called => ?_
  obtain ⟨out, hraw, reps⟩ :=
    hcfn.agrees meaning isC _ conv convOk vals world r words mem fits represents free' called
  obtain ⟨raw, ran, hEq⟩ := hraw
  have isC' : (fn.program.narrow core' cost').cMeaning sym = some meaning := isC
  refine ⟨out, ⟨raw, ?_, hEq⟩, reps⟩
  have hc : (fn.program.narrow core' cost').calls sym = meaning := by
    unfold Link.ProgramCode.calls
    erw [isC']
  dsimp only [Link.flatCtx]
  rw [macosServiceCalls_eq_self (ctx.notService_of_cCall placed (congrArg Option.isSome hcCall)),
    hc]
  exact ran

/-- `fn` satisfies `MacosCoreCompiled` against any narrowed environment whose Core callees are
realised. -/
private theorem coreCompiled {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (core' : Core.Env) (cost' : String → Option Nat)
    (hCallees : ∀ sym ∈ fn.fn.core.body.callees, (fn.program.narrow core' cost').Realises sym) :
    MacosCoreCompiled
      ⟨(fn.program.narrow core' cost').coreCtx, fn.fn.core, fn.flatFn, fn.servicedFn,
        fn.fn.allocated, fn.program.env, fn.program.placementAt fn.addr,
        (fn.program.narrow core' cost').calls⟩ :=
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  { lowered := fn.lowered
    compiled := fn.flatCompiled
    premises := fun sp aligned room noWrap =>
      { sameWidth := rfl
        sameOracle := rfl
        placed :=
          ⟨fn.dataAligned sp aligned, fun _a above below =>
            Link.dataBlock_in_callStack
              ⟨macosLink.frameOf fn.fn.allocated, sp,
                macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
                Link.stackBytes_le_stackNeed macosLink _ fn.fn.allocated, room⟩
              above (Nat.lt_of_lt_of_le below (Nat.add_le_add_left fn.dataFits _)),
            Nat.le_trans (Nat.add_le_add_left fn.dataFits _)
              (Link.dataBlock_below
                ⟨macosLink.frameOf fn.fn.allocated, sp,
                  macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
                  Link.stackBytes_le_stackNeed macosLink _ fn.fn.allocated, room⟩
                noWrap)⟩
        callees := coreCompiled_callees (fn := fn) ⟨core', cost', hCallees⟩ _
        externs := fn.coreCompiled_externs core' cost' _
        syscalls := fun n sig hs => Driver.linuxAgrees_sound (hCoreRec.2 n sig hs)
        checked := hCoreRec.1
        calleesRefFree := fun sym member => (hCallees sym member).refFree } }

/-- A reference-free Core call to `fn.src` for `MacosFn.inlined`. This is a mix of data and
proof-only evidence. -/
private structure MacosInlinedCall {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- Core argument values -/
  vals : List Core.Val
  /-- event world before the call -/
  world : World
  /-- Core call result -/
  r : Core.CallResult
  /-- every argument is reference-free -/
  free : ∀ v ∈ vals, Borrow.NoAlias.refFree v = true
  /-- `fn.program.core fn.src.name` returns `some r` -/
  called : fn.program.core fn.src.name vals world = some r

/-- The inlined function `fn.fn.core` preserves the Core meaning of `fn.src` on reference-free
arguments. -/
private theorem inlined {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (hCallees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym) (call : MacosInlinedCall fn) :
    fn.fn.core.meaning fn.program.coreCtx call.vals call.world = some call.r := by
  have hSrcMean : fn.program.core fn.src.name = fn.src.meaning fn.program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have pubMean decl (hd : decl ∈ fn.step.imports) body (hb : decl.inlineBody = some body) :
    fn.program.core body.name = body.meaning fn.program.coreCtx := by
    obtain ⟨w, hw⟩ := fn.stepSite.import_earlier (List.mem_append_left _ hd)
    obtain ⟨_, sFacts⟩ := (ctx.compiles.compile w.stepIdx w.step hw.stepAt).compiles.facts
    obtain ⟨hmem, hplain'⟩ := sFacts.published decl hw.exported body hb
    exact ctx.stepsMean.self run.oracle w.step (List.mem_of_getElem? hw.stepAt) body hmem hplain'
  have called := call.called
  rw [hSrcMean] at called
  have same :=
    Inline.statement fn.program.coreCtx (Link.callableAt fn.step fn.index)
      (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index)) fn.src call.vals
      call.world call.r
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
        (hCallees sym (List.mem_append_right _ (by simpa [sourceCalls] using member))).refFree⟩
      call.free called
  have hcore' :
    fn.fn.core =
      { fn.src with
        body :=
          Inline.inlineExp (Inline.visible fn.step.imports (fn.step.module.fns.take fn.index))
            fn.src.body } :=
    fn.core
  rw [← hcore'] at same
  cases hres : fn.fn.core.meaning fn.program.coreCtx call.vals call.world with
  | none => simp_all
  | some r' =>
    cases hr : call.r
    cases r'
    simp_all

/-- Every Core callee of `fn.fn.core` realises its size-narrowed specification under `sizedCharge`. -/
private theorem realisesCharged {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (hCallees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym) :
    let charges sym := (Driver.sizedCharge fn.known fn.fn.core sym).or (fn.program.symbolCost sym)
    let narrowing sym :=
      (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
    ∀ sym ∈ fn.fn.core.body.callees,
      (fn.program.narrow (fn.program.core.restrict narrowing) charges).Realises sym := by
  intro charges narrowing sym member
  have realised := hCallees sym (List.mem_append_left _ member)
  refine realised.narrow (fun vals world r called => ?_) (fun addr placed => ?_)
  · cases hn : narrowing sym with
    | none => simpa [Core.Env.restrict, hn] using called
    | some _ =>
      simp only [Core.Env.restrict, hn] at called
      exact (Core.FnMeaning.restrict_some called).1
  · cases hch : Driver.sizedCharge fn.known fn.fn.core sym with
    | none =>
      have hChargeEq : charges sym = fn.program.symbolCost sym := by simp [charges, hch]
      rw [hChargeEq]
      exact
        (realised.codeCanonical placed).mono fun _sp _mem world args linMem _out called =>
          Link.canonicalCalls_mono (width := macosLink.width)
            ⟨fn.program.core.restrict narrowing, fn.program.sigs, sym, world, args, linMem⟩
            (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
            called
    | some c =>
      obtain ⟨callee, sized, hcharge⟩ := Driver.sizedCharge_some hch
      have hChargeEq : charges sym = some c := by simp [charges, hch]
      rw [hChargeEq]
      exact
        (realised.sized sized (by rw [(fn.knownDecl hcharge.found).2.2.2, hcharge.isSized]) addr
              placed (fn.fn.core.allowed sym) c hcharge.within).mono
          fun _sp _mem world args linMem _out called =>
          Link.canonicalCalls_mono (width := macosLink.width)
            ⟨fn.program.core.restrict narrowing, fn.program.sigs, sym, world, args, linMem⟩
            (fun _ _ _ narrowed => by simpa [Core.Env.restrict, narrowing, hch] using narrowed)
            called

/-- Step-bound obligations passed to `MacosFn.coreWithinBy`. This is a mix of data and proof-only
evidence. -/
private structure MacosWithinReq {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- step bound as a function of Core arguments -/
  bound : List Core.Val → Nat
  /-- checked selected-code length -/
  length : Nat
  /-- callee call-cost potential bound -/
  calls : Lin.CallBound
  /-- `codeLength` accepted `fn.fn.allocated` -/
  lengthOk : macosToolchain.codeLength fn.fn.allocated = .ok length
  /-- every callee in `fn.fn.allocated.code` has a constant bound in `fn.known` -/
  found :
    ∀ sym ∈ Backend.callSyms fn.fn.allocated.code,
      ∃ callee, Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const
  /-- `Lin.callBound` succeeded against `Driver.chargedCost` -/
  callsOk : Lin.callBound fn.fn.allocated.code (Driver.chargedCost fn.known fn.fn.core) = some calls
  /-- `machineBound` fits within `bound vals` -/
  le :
    ∀ vals,
      Link.machineBound (Lower.tickBoundAt .w64 fn.fn.core fn.flatFn vals)
          ((Lin.tickSpan fn.fn.allocated.code).getD 0) length
          (macosToolchain.maxInstrLen fn.fn.allocated) calls ≤
        bound vals

/-- A `MacosWithinReq` induces a `MacosWithinSpec` for `fn` under the sized-charge cost overlay. -/
private def withinSpec {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (req : MacosWithinReq fn) {span : Nat}
    (checked : Lin.tickSpan fn.fn.allocated.code = some span) :
    let charges sym := (Driver.sizedCharge fn.known fn.fn.core sym).or (fn.program.symbolCost sym)
    let narrowing sym :=
      (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
    MacosWithinSpec
      ⟨(fn.program.narrow (fn.program.core.restrict narrowing) charges).coreCtx, fn.fn.core,
        fn.flatFn, fn.servicedFn, fn.fn.allocated, fn.program.env, fn.program.placementAt fn.addr,
        (fn.program.narrow (fn.program.core.restrict narrowing) charges).calls⟩ :=
  let charges sym := (Driver.sizedCharge fn.known fn.fn.core sym).or (fn.program.symbolCost sym)
  { cost := charges
    span := span
    bound := req.bound
    callCost := Driver.chargedCost fn.known fn.fn.core
    callBound := req.calls
    checked := checked
    costsLe := fun sym member => by
      obtain ⟨callee, isCallee, calleeBound⟩ := req.found sym member
      cases charge : Driver.sizedCharge fn.known fn.fn.core sym with
      | none =>
        refine ⟨callee.cost.const, ?_, ?_⟩
        · simp only [charges, charge, Option.none_or]
          rw [(fn.knownDecl isCallee).2.2.1, calleeBound]
        · simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]
      | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩
    callsChecked := req.callsOk
    boundHolds := fun vals instrs selected =>
      Nat.le_trans
        (Link.machineBound_mono_length _ span (A64.kit.maxInstrLen fn.fn.allocated) req.calls
          (A64.link_facts.codeLength_ge fn.fn.allocated req.length instrs req.lengthOk selected))
        (by
          have h := req.le vals
          rw [checked, Option.getD_some] at h
          exact h) }

/-- `fn.fn.core` realises its meaning within any `MacosWithinReq` bound. -/
private theorem coreWithinBy {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (hCallees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym) (req : MacosWithinReq fn) :
    Link.RealisesCoreAt (L := macosLink)
      { env := fn.program.env, code := (fn.program.placementAt fn.addr).code,
        addr := (fn.program.placementAt fn.addr).codeBase,
        need := macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (fun vals => some (req.bound vals)) (fn.fn.core.meaning fn.program.coreCtx) := by
  let charges sym := (Driver.sizedCharge fn.known fn.fn.core sym).or (fn.program.symbolCost sym)
  let narrowing sym :=
    (Driver.sizedCharge fn.known fn.fn.core sym).map fun _ => fn.fn.core.allowed sym
  have hCharged := fn.realisesCharged hCallees
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span fn.codeLength'
  let nc : MacosNarrowCtx fn :=
    ⟨fn.program.core.restrict narrowing, charges, hCharged, .inl rfl, fun sym hsvc _ c hc =>
      ctx.svcCost hsvc (by simpa [charges, fn.svcSizedNone hsvc] using hc)⟩
  have hCalleesWithin :
    macosTarget.CalleesWithin fn.program.env (fn.program.placementAt fn.addr)
      (macosServiceCalls (macosTarget.oracle fn.program.env)
        (fn.program.narrow (fn.program.core.restrict narrowing) charges).calls)
      charges (Backend.callSyms fn.fn.allocated.code) fn.fn.allocated.hiddenCalls :=
    fn.callees_realise nc
  have charged :=
    macos_core_realises_within (fn.withinSpec req checked) rfl (fn.coreCompiled _ charges hCharged)
      hCalleesWithin
  exact
    Link.RealisesCoreAt.narrow
      (fun vals world r free called =>
        ⟨Core.Fn.meaning_restrict ⟨fn.program.coreCtx, fn.fn.core, vals, world⟩
            (Core.Fn.sitesAgree fn.program.coreCtx fn.fn.core narrowing fun _ _ isSome => by
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp isSome
              rfl)
            (fun v member => Link.isRef_of_refFree (free v member)) called,
          fun b' isSome => ⟨b', isSome, Nat.le_refl _⟩⟩)
      charged

/-- Inputs for lifting a Core realisation of `fn` to canonical call semantics. This is a mix of data
and proof-only evidence. -/
private structure MacosCanonicalReq {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) where
  /-- optional step bound for `fn.src.name` -/
  cost : Option Nat
  /-- Core meaning realised by `fn` -/
  meaning : Core.FnMeaning
  /-- `meaning` respects `fn.src.sig` -/
  typed : TypeSound.MeaningFits fn.src.sig meaning
  /-- `fn`'s placed code realises `meaning` within `cost` -/
  core :
    Link.RealisesCore (L := macosLink)
      { env := fn.program.env, code := (fn.program.placementAt fn.addr).code,
        addr := (fn.program.placementAt fn.addr).codeBase,
        need := macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
        sig := fn.src.sig, hbits := rfl }
      cost meaning

/-- A Core realisation of `fn` lifts to `macosTarget.RealisesWithin` on `Link.canonicalCalls`. -/
private theorem withinCanonical {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (req : MacosCanonicalReq fn) :
    macosTarget.RealisesWithin fn.program.env (fn.program.placementAt fn.addr).code
      (fn.program.placementAt fn.addr).codeBase (fn.program.site fn.addr fn.src.name).need
      (fn.program.site fn.addr fn.src.name).hiddenResult req.cost
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls macosLink.width (fun _ => req.meaning) fn.program.sigs fn.src.name world
            args mem =
          some outcome) := by
  have kind :
    fn.program.hiddenResult fn.src.name = Lower.Convention.hiddenOf macosLink.width fn.src.sig := by
    rw [Link.ProgramCode.hiddenResult, fn.declFacts.1]
    rfl
  have canonical :=
    Link.realisesCore_canonical
      ⟨fun _ => req.meaning, fn.program.sigs, fn.src.name, fn.declFacts.1,
        req.typed.representable _⟩
      req.core
  rw [← kind] at canonical
  exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stackLe canonical

/-- Witness data returned by `Driver.declare_bound` and `Driver.declare_sized`. This is data. -/
private structure MacosDeclaredBoundData where
  /-- checked selected-code length -/
  length : Nat
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- callee call-cost potential bound -/
  calls : Lin.CallBound

/-- `Driver.declare_bound` yields a `MacosDeclaredBoundData` and `Link.DeclareBoundFacts` witness. -/
private theorem macos_declare_bound {known : List Core.Decl} {fn : Driver.CompiledFn macosToolchain}
    {decl : Core.Decl} {bound : Nat} (declared : Driver.declare macosToolchain known fn = .ok decl)
    (isBound : decl.bound = some bound) :
    ∃ w : MacosDeclaredBoundData,
      Link.DeclareBoundFacts macosToolchain known fn bound w.length w.flatFn w.calls :=
  Exists.elim (Driver.declare_bound ⟨known, fn, decl, declared⟩ isBound) fun length h1 =>
    Exists.elim h1 fun flatFn h2 => Exists.elim h2 fun calls hbf => ⟨⟨length, flatFn, calls⟩, hbf⟩

/-- `Driver.declare_sized` yields a `MacosDeclaredBoundData` and `Link.DeclareSizedFacts` witness. -/
private theorem macos_declare_sized {known : List Core.Decl} {fn : Driver.CompiledFn macosToolchain}
    {decl : Core.Decl} {sized : Core.SizeLin}
    (declared : Driver.declare macosToolchain known fn = .ok decl)
    (isSized : decl.sizeCost = some sized) :
    ∃ w : MacosDeclaredBoundData,
      Link.DeclareSizedFacts macosToolchain known fn sized w.length w.flatFn w.calls :=
  Exists.elim (Driver.declare_sized ⟨known, fn, decl, declared⟩ isSized) fun length h1 =>
    Exists.elim h1 fun flatFn h2 => Exists.elim h2 fun calls hsf => ⟨⟨length, flatFn, calls⟩, hsf⟩

/-- `fn.fn.core` realises its meaning within `fn.program.symbolCost fn.src.name`. -/
private theorem realises_core_bound {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (fn : MacosFn ctx) (hCallees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym) :
    Link.RealisesCore (L := macosLink)
      { env := fn.program.env, code := (fn.program.placementAt fn.addr).code,
        addr := (fn.program.placementAt fn.addr).codeBase,
        need := macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
        sig := fn.src.sig, hbits := rfl }
      (fn.program.symbolCost fn.src.name) (fn.fn.core.meaning fn.program.coreCtx) := by
  have core :
    Link.RealisesCore (L := macosLink)
      { env := fn.program.env, code := (fn.program.placementAt fn.addr).code,
        addr := (fn.program.placementAt fn.addr).codeBase,
        need := macosLink.stackNeed (fn.program.placementAt fn.addr) fn.fn.allocated,
        sig := fn.fn.core.sig, hbits := rfl }
      (fn.program.symbolCost fn.src.name) (fn.fn.core.meaning fn.program.coreCtx) := by
    cases symbolIs : fn.program.symbolCost fn.src.name with
    | none =>
      exact
        macos_core_realises rfl
          (fn.coreCompiled fn.program.core fn.program.symbolCost
            (fun sym mem => hCallees sym (List.mem_append_left _ mem)))
          (fn.callees_realise
              ⟨fn.program.core, fn.program.symbolCost, fun sym mem =>
                hCallees sym (List.mem_append_left _ mem), .inr rfl, fun sym hsvc _ c hc =>
                ctx.svcCost hsvc hc⟩).toRealise
    | some
      n =>
      have hDeclBound : fn.decl.bound = some n := by
        rw [← fn.declFacts.2.2.1]
        exact symbolIs
      obtain ⟨bound, isBound, boundLe⟩ := fn.covers.bound n hDeclBound
      obtain ⟨w, hbf⟩ := macos_declare_bound fn.declared' isBound
      have hFlatEq : w.flatFn = fn.flatFn := Except.ok.inj (hbf.lowered.symm.trans fn.lowered)
      exact
        Link.FnBuild.RealisesCoreAt.mono_cost (cost := fun _ => some bound)
          (fun _ b' isSome =>
            ⟨bound, rfl, by
              cases isSome
              exact boundLe⟩)
          (fn.coreWithinBy hCallees
            ⟨fun _ => bound, w.length, w.calls, hbf.lengthOk, hbf.calleesBounded, hbf.callsOk,
              fun vals => by
              rw [← hFlatEq]
              exact
                Nat.le_trans
                  (Link.machineBound_mono ((Lin.tickSpan fn.fn.allocated.code).getD 0) w.length
                    (macosToolchain.maxInstrLen fn.fn.allocated) w.calls
                    (Lower.tickBoundAt_le .w64 fn.fn.core w.flatFn vals))
                  hbf.leBound⟩)
  rw [fn.sameSig] at core
  exact core

/-- Proof-only context for proving `MacosFn.realises_sized`. -/
private structure MacosSizedCtx {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (b : Core.SizeLin) : Prop where
  /-- every source callee of `fn` realises its specification -/
  callees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym
  /-- the Core meaning of `fn.src.name` respects `fn.src.sig` -/
  typed : TypeSound.MeaningFits fn.src.sig (fn.program.core fn.src.name)
  /-- `fn.src.name` has sized cost `b` -/
  isSized : fn.program.symbolSized fn.src.name = some b

/-- Call-site size bound parameters for `MacosFn.realises_sized`. This is a mix of data and
proof-only evidence. -/
private structure MacosSizedAt {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (b : Core.SizeLin) where
  /-- resolved virtual address of `fn.src.name` -/
  addr : Nat
  /-- `fn.src.name` resolves to `addr` -/
  found : fn.program.symbolAddr fn.src.name = some addr
  /-- allowed argument-size tuples for the restricted specification -/
  allowed : List (List (Option Nat))
  /-- target step bound -/
  n : Nat
  /-- every allowed size tuple evaluates `b` within `n` -/
  le : ∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n

/-- `fn` realises any size-dependent cost bound declared in `fn.program.symbolSized`. -/
private theorem realises_sized {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    {b : Core.SizeLin} (sc : MacosSizedCtx fn b) (at_ : MacosSizedAt fn b) :
    macosTarget.RealisesWithin fn.program.env (fn.program.placementAt at_.addr).code at_.addr
      (fn.program.site at_.addr fn.src.name).need
      (fn.program.site at_.addr fn.src.name).hiddenResult (some at_.n)
      (fun _ _ world args mem outcome =>
        Link.canonicalCalls macosLink.width
            (fun _ => (fn.program.core fn.src.name).restrict at_.allowed) fn.program.sigs
            fn.src.name world args mem =
          some outcome) := by
  have hAddrEq : at_.addr = fn.addr := Option.some.inj (at_.found.symm.trans fn.placed)
  rw [hAddrEq]
  obtain ⟨own, isOwn, ownLe⟩ := fn.covers.sized b (fn.declFacts.2.2.2.symm.trans sc.isSized)
  obtain ⟨w, hsf⟩ := macos_declare_sized fn.declared' isOwn
  have hFlatEq : w.flatFn = fn.flatFn := Except.ok.inj (hsf.lowered.symm.trans fn.lowered)
  have core :=
    fn.coreWithinBy sc.callees
      ⟨fun vals => own.eval (vals.map Core.Val.size), w.length, w.calls, hsf.lengthOk,
        hsf.calleesBounded, hsf.callsOk, fun vals => by
        rw [← hFlatEq]
        exact hsf.leSized vals⟩
  rw [fn.sameSig] at core
  exact
    fn.withinCanonical
      ⟨some at_.n, (fn.program.core fn.src.name).restrict at_.allowed,
        sc.typed.mono fun _vals _world _r _free called => (Core.FnMeaning.restrict_some called).1,
        Link.RealisesCoreAt.narrow
          (fun vals world r free called => by
            obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some called
            refine ⟨fn.inlined sc.callees ⟨vals, world, r, free, full⟩, fun _ isN => ⟨_, rfl, ?_⟩⟩
            cases isN
            obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
            obtain ⟨_, isM, mLe⟩ := at_.le bounds member
            exact
              Nat.le_trans (ownLe _) (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe))
          core⟩

/-- `fn` satisfies `fn.program.Realises fn.src.name` whenever all its source callees do. -/
private theorem realises {run : Link.HeadlineRun} {ctx : MacosProgCtx run} (fn : MacosFn ctx)
    (hCallees : ∀ sym ∈ fn.sourceCalls, fn.program.Realises sym) :
    fn.program.Realises fn.src.name := by
  have hSrcMean : fn.program.core fn.src.name = fn.src.meaning fn.program.coreCtx :=
    ctx.stepsMean.self run.oracle fn.step (List.mem_of_getElem? fn.stepAt) fn.src
      (List.mem_of_getElem? fn.found) (fn.concrete fn.src (List.mem_of_getElem? fn.found))
  have inl vals world r free called := fn.inlined hCallees ⟨vals, world, r, free, called⟩
  have hCoreRec :=
    Driver.recheckFn_ok (Driver.recheckFns_mem fn.stepFacts.facts.rechecked _ fn.coreMem)
  have premises :=
    TypeSound.FnPremises.mk (ctx := fn.program.coreCtx) (f := fn.fn.core) hCoreRec.1.1 hCoreRec.1.2
      (fun sym sig member =>
        (hCallees sym (List.mem_append_left _ (Driver.mem_callees_of_callSites member))).typed sig
          (fn.callSigs sym sig member))
      (fun sym member => (hCallees sym (List.mem_append_left _ member)).refFree)
  have typed : TypeSound.MeaningFits fn.src.sig (fn.program.core fn.src.name) := by
    have hFits := TypeSound.fn_fits premises
    rw [fn.sameSig] at hFits
    exact hFits.mono inl
  have noC addr (found' : fn.program.symbolAddr fn.src.name = some addr) :
    macosLink.cCall fn.program.env addr = none := by
    rw [Option.some.inj (found'.symm.trans fn.placed)]
    exact fn.noCEntry
  refine
    ⟨fun addr found => ?_, noC, fun addr _ => ?_, fun sig found => by
      rw [Option.some.inj (found.symm.trans fn.declFacts.1)]
      exact typed, fun args world _ called =>
      Core.Fn.meaning_world ⟨fn.program.coreCtx, fn.src, args, world⟩
        (fun sym member =>
          (hCallees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
        (by
          rw [hSrcMean] at called
          exact called),
      fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inl passed world r free called),
      fun _ isSized addr found allowed n le =>
      fn.realises_sized ⟨hCallees, typed, isSized⟩ ⟨addr, found, allowed, n, le⟩⟩
  · obtain rfl : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    exact
      Link.RealisesWithin.mono (site := fn.program.site fn.addr fn.src.name)
        (fun _ _ world args mem outcome called => by
          change
            Link.canonicalCalls macosLink.width fn.program.core fn.program.sigs fn.src.name world
                args mem =
              some outcome
          have eq :
            fn.program.calls fn.src.name =
              Link.canonicalCalls macosLink.width fn.program.core fn.program.sigs fn.src.name :=
            fn.program.calls_of_noC noC
          erw [← eq]
          exact called)
        (fn.withinCanonical
          ⟨fn.program.symbolCost fn.src.name, fn.program.core fn.src.name, typed,
            Link.RealisesCore.mono inl (fn.realises_core_bound hCallees)⟩)
  · have := Link.stackBytes_le_stackNeed macosLink (fn.program.placementAt fn.addr) fn.fn.allocated
    have : macosLink.retBytes = 0 := rfl
    simp only [Backend.Frame.stackBytes] at *
    have := fn.stackLe
    omega

end MacosFn

/-- Concrete function site inside a compiled macOS module, used to build a `MacosFn`. This is a mix
of data and proof-only evidence. -/
private structure MacosFnSite {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  /-- indexed compilation step -/
  st : MacosStepSite ctx
  /-- compiled unit parts for `st.step` -/
  parts : Driver.UnitParts macosToolchain
  /-- compilation facts for `st.step` and `parts` -/
  stepFacts : Link.StepFacts macosToolchain st.step parts
  /-- every function in `st.step.module` is concrete -/
  concrete : ∀ g ∈ st.step.module.fns, g.params.isEmpty = true
  /-- index of `srcFn` in `st.step.module.fns` -/
  index : Nat
  /-- source Core function at `index` -/
  srcFn : Core.Fn
  /-- `st.step.module.fns[index]?` equals `some srcFn` -/
  srcAt : st.step.module.fns[index]? = some srcFn

/-- Lowered Flat, service-lowered Lin, and data-alignment facts for a single compiled function in a
unit. This is a mix of data and proof-only evidence. -/
private structure MacosFnBackend (fn : Driver.CompiledFn macosToolchain) where
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- `Lower.lowerFn` produces `flatFn` -/
  lowered : Lower.lowerFn .w64 fn.core = .ok flatFn
  /-- `callServiceFn` lowers `flatFn` to `servicedFn` -/
  serviced : callServiceFn (Os.macos.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- `Backend.runFn` allocates `servicedFn` to `fn.allocated` -/
  backend : Backend.runFn A64.regConv 64 servicedFn = .ok fn.allocated
  /-- the stack data slot is aligned to `flatFn.dataAlign` at every 16-byte-aligned entry -/
  dataAligned :
    ∀ sp : BitVec 64,
      (sp.toNat + macosLink.retBytes) % 16 = 0 →
        macosLink.dataAddrAt (macosLink.frameOf fn.allocated) sp % flatFn.dataAlign = 0
  /-- `flatFn.dataBytes` fits inside the allocated frame's data section -/
  dataFits : flatFn.dataBytes ≤ (macosLink.frameOf fn.allocated).dataBytes

/-- Inlined function, declaration, and duplicate-free module facts at `site`. This is a mix of data
and proof-only evidence. -/
private structure MacosFnInlined {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) where
  /-- function names in `site.st.step.module` have no duplicates -/
  nodupModule : (site.st.step.module.fns.map (·.name)).Nodup
  /-- rewritten function names have no duplicates -/
  rwNodup : (site.parts.rewritten.fns.map (·.name)).Nodup
  /-- unpacked declaration witness for `site.srcFn` -/
  declFn : MacosDeclaredFn site.st.step site.parts site.index site.srcFn
  /-- `declFn.fn.core` equals `Link.inlinedAt` at `site` -/
  core :
    declFn.fn.core =
      Link.inlinedAt site.st.step.imports site.st.step.module.fns site.index site.srcFn
  /-- `site.parts.rewritten.fns[site.index]?` holds the inlined function -/
  rewAt :
    site.parts.rewritten.fns[site.index]? =
      some (Link.inlinedAt site.st.step.imports site.st.step.module.fns site.index site.srcFn)

/-- Every concrete function site yields a `MacosFnInlined` witness with inlined-body and
uniqueness facts. -/
private theorem macos_fn_inlined {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) : Nonempty (MacosFnInlined site) := by
  have unitNodup : (site.st.step.unit.interface.exports.map (·.name)).Nodup := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_of_getElem? site.st.stepAt)
    have hnd : (Link.declaredSymbols ((pre ++ site.st.step :: post).map (·.unit))).Nodup := by
      rw [← hsplit, ← ctx.compiles.units]
      exact ctx.nodup
    simp only [Link.declaredSymbols, CompiledUnit.exports, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.1.1
  have nodupModule : (site.st.step.module.fns.map (·.name)).Nodup := by
    rw [← site.stepFacts.names]
    exact unitNodup
  have hrew :
    site.parts.rewritten.fns = Link.inlined site.st.step.imports site.st.step.module.fns := by
    rw [site.stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, Link.inlined,
      List.filter_eq_self.mpr site.concrete]
    rfl
  have rwNodup : (site.parts.rewritten.fns.map (·.name)).Nodup := by
    rw [hrew, Link.inlined_names]
    exact nodupModule
  obtain ⟨declFn⟩ :=
    stepFacts_declared site.stepFacts
      ⟨site.index, site.srcFn, site.srcAt,
        site.concrete site.srcFn (List.mem_of_getElem? site.srcAt)⟩
  have rewAt :
    site.parts.rewritten.fns[site.index]? =
      some (Link.inlinedAt site.st.step.imports site.st.step.module.fns site.index site.srcFn) := by
    simp [hrew, Link.inlined, List.getElem?_mapIdx, site.srcAt]
  have hcore :
    declFn.fn.core =
      Link.inlinedAt site.st.step.imports site.st.step.module.fns site.index site.srcFn := by
    have hfind :=
      Link.find?_key (test := (·.name == site.srcFn.name))
        ⟨Core.Fn.name, rwNodup, List.mem_of_getElem? rewAt, fun _ => by simp [Link.inlinedAt]⟩
    rw [(Driver.compiledFn_facts declFn.compiled).core] at hfind
    exact Option.some.inj hfind
  exact ⟨⟨nodupModule, rwNodup, declFn, hcore, rewAt⟩⟩

/-- `site.stepFacts` yields the per-function Flat and service-lowered backend stages for
`inl.declFn.fn`. -/
private theorem macos_fn_backend {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) (inl : MacosFnInlined site) :
    Nonempty (MacosFnBackend inl.declFn.fn) := by
  have facts := Driver.compiledFn_facts inl.declFn.compiled
  have coreName : inl.declFn.fn.core.name = site.srcFn.name := by
    rw [inl.core]
    rfl
  obtain ⟨mods, hmods⟩ := macos_allocated_of_compileUnitParts site.stepFacts.partsOk
  have hRun := Backend.run_ok hmods.allocated
  have hServ := Backend.callServices_ok rfl hmods.serviced
  have allocMem := List.mem_of_find?_eq_some facts.allocated
  have allocName : inl.declFn.fn.allocated.name = site.srcFn.name := by
    simpa using List.find?_some facts.allocated
  obtain ⟨pos, allocAt⟩ := List.getElem?_of_mem allocMem
  have posServ : pos < mods.servicedModule.fns.length := by
    rw [← hRun.2.2.1]
    exact (List.getElem?_eq_some_iff.mp allocAt).1
  obtain ⟨servFn, servAt, fnRunOk⟩ := hRun.2.2.2 pos _ (List.getElem?_eq_getElem posServ)
  obtain rfl : inl.declFn.fn.allocated = servFn := Option.some.inj (allocAt.symm.trans servAt)
  have posLin : pos < (linearize mods.flatModule).fns.length := by
    rw [← hServ.2.2.1]
    exact posServ
  obtain ⟨linFn, linAt, servFnOk⟩ := hServ.2.2.2 pos _ (List.getElem?_eq_getElem posLin)
  have servEq : mods.servicedModule.fns[pos] = linFn :=
    Option.some.inj ((List.getElem?_eq_getElem posServ).symm.trans linAt)
  have posFlat : pos < mods.flatModule.fns.length := by simpa [linearize] using posLin
  obtain ⟨g, gMem, gLowered⟩ :=
    Linker.mapM_ok_result (Link.lower_fns hmods.lowered) _ (List.getElem_mem posFlat)
  let runInput : Link.RunFnInput Reg :=
    ⟨A64.regConv, mods.servicedModule.fns[pos], inl.declFn.fn.allocated, 64⟩
  have gIsCore : g = inl.declFn.fn.core :=
    Link.eq_of_key inl.rwNodup gMem
      (List.mem_of_getElem?
        (by
          have hRewAt := inl.rewAt
          rw [← inl.core] at hRewAt
          exact hRewAt))
      (by
        rw [← Link.lowerFn_name gLowered,
          (by simp [linearize, Linearize.fn] :
            mods.flatModule.fns[pos].name = (linearize mods.flatModule).fns[pos].name),
          ← callServiceFn_name servFnOk, ← servEq]
        simpa [coreName, ← allocName] using (Link.runFn_keeps runInput fnRunOk).1.symm)
  subst gIsCore
  have fnRunOk' : Backend.runFn A64.regConv 64 linFn = .ok inl.declFn.fn.allocated := by
    rw [← servEq]
    exact fnRunOk
  exact
    ⟨{  flatFn := mods.flatModule.fns[pos]
        servicedFn := linFn
        lowered := gLowered
        serviced := by simpa [linearize, Os.macos] using servFnOk
        backend := fnRunOk'
        dataAligned := fun sp hsp =>
          Link.dataAddrAt_aligned _ hsp
            (Link.checkDataAlign_mem hmods.aligned _ (List.getElem_mem posFlat))
        dataFits := by
          show mods.flatModule.fns[pos].dataBytes ≤ inl.declFn.fn.allocated.dataBytes
          rw [(Link.runFn_keeps runInput fnRunOk).2]
          dsimp only [runInput]
          rw [servEq, callServiceFn_dataBytes servFnOk]
          simp [linearize, Linearize.fn] }⟩

/-- Placed code, address, and non-C-entry facts for `inl.declFn.fn` inside `macosProgram`. This is a
mix of data and proof-only evidence. -/
private structure MacosFnPlaced {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) (inl : MacosFnInlined site) where
  /-- resolved virtual address of `site.srcFn.name` -/
  addr : Nat
  /-- `site.srcFn.name` resolves to `addr` -/
  placed : (macosProgram run ctx.m).symbolAddr site.srcFn.name = some addr
  /-- `addr` is not a C entry -/
  noCEntry : macosLink.cCall (macosProgram run ctx.m).env addr = none
  /-- emitted code witness for `inl.declFn.fn.allocated` at `addr` -/
  emitted :
    ∃ d : MacosEmittedData,
      MacosEmitted inl.declFn.fn.allocated ((macosProgram run ctx.m).placementAt addr) d

/-- `inl.declFn.fn.allocated` is placed into `ctx.m.userCode` with a `MacosFnPlaced` witness. -/
private theorem macos_fn_placed {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) (inl : MacosFnInlined site) : Nonempty (MacosFnPlaced site inl) := by
  let program := macosProgram run ctx.m
  have allocMem := List.mem_of_find?_eq_some (Driver.compiledFn_facts inl.declFn.compiled).allocated
  have allocName : inl.declFn.fn.allocated.name = site.srcFn.name := by
    simpa using List.find?_some (Driver.compiledFn_facts inl.declFn.compiled).allocated
  have hEmittedObj : macosToolchain.emit site.parts.allocated = .ok site.st.step.unit.object := by
    rw [site.stepFacts.object]
    exact site.stepFacts.facts.emitted
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn A64.link_facts ⟨site.parts.allocated, site.st.step.unit.object, hEmittedObj⟩
      allocMem
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨posObj, hposObj⟩ := ctx.objAt site.st.stepAt
  have hRelocs :
    ∀ r ∈ pfn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ pfn.asm.bytes.length := by
    rw [hpfn.asmEq]
    exact A64.link_facts.relocs instrs asm hem.assembled
  obtain ⟨addr, bytes, hup⟩ :=
    ctx.m.fn_placed_user ⟨posObj, site.st.step.unit.object, pfn, hposObj, hpfn.placed, hRelocs⟩
  obtain ⟨declName, -, -⟩ := Driver.declare_name inl.declFn.declared
  have symPlaced : program.symbolAddr site.srcFn.name = some addr := by
    change ctx.m.link.symbolAddr site.srcFn.name = some addr
    rw [← allocName, ← hpfn.nameEq]
    exact hup.symbol
  have hCoreName : inl.declFn.fn.core.name = site.srcFn.name := by
    rw [inl.core]
    rfl
  have symInDecls : site.srcFn.name ∈ Link.declaredSymbols run.units := by
    have hMem :=
      List.mem_map_of_mem (f := Core.Decl.name)
        (site.st.decl_in_exports
          (List.mem_append_left _ (List.mem_of_getElem? inl.declFn.exported)))
    rw [inl.declFn.covers.name, declName, hCoreName] at hMem
    exact hMem
  have hPatch : macosTarget.patch (program.placementAt addr) asm = some bytes := by
    have h1 := A64.link_facts.patch_eq instrs asm (program.placementAt addr) hem.assembled
    have h2 := hup.patched (program.placementAt addr) rfl rfl
    rw [hpfn.asmEq] at h2
    exact h1.trans h2
  exact
    ⟨{  addr
        placed := symPlaced
        noCEntry :=
          ctx.noCUser site.srcFn.name symInDecls addr (ctx.m.userCode_lt_2p64 hup.inUserCode)
            symPlaced
        emitted :=
          ⟨⟨instrs, asm, bytes⟩, hem.selected, hem.assembled, Nat.mod_eq_zero_of_dvd hup.aligned,
            hPatch, hup.inUserCode⟩ }⟩

/-- Proof-only evidence that a callee symbol `sym` matches a non-generic declaration in `step.known`. -/
private structure KnownCallee (step : Link.CompileStep) (sym : String) (decl : Core.Decl) :
    Prop where
  /-- `decl` belongs to `step.known` -/
  mem : decl ∈ step.known
  /-- `decl.name` equals `sym` -/
  name : decl.name = sym
  /-- `decl` is not generic -/
  plain : decl.generic = none

/-- Every concrete function at `site` builds a `MacosFn` whose `sourceCalls` lie earlier in the
module or in `site.st.step.known`. -/
private theorem macos_fn_at {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (site : MacosFnSite ctx) :
    ∃ fn : MacosFn ctx,
      fn.src = site.srcFn ∧
        (∀ sym ∈ fn.sourceCalls,
          sym ∈ (site.st.step.module.fns.take site.index).map (·.name) ∨
            ∃ decl, KnownCallee site.st.step sym decl) := by
  obtain ⟨inl⟩ := macos_fn_inlined site
  obtain ⟨bk⟩ := macos_fn_backend site inl
  obtain ⟨pl⟩ := macos_fn_placed site inl
  let mfn : MacosFn ctx :=
    { stepAt := site.st.stepAt
      stepFacts := site.stepFacts
      concrete := site.concrete
      nodupModule := inl.nodupModule
      src := site.srcFn
      fn := inl.declFn.fn
      own := inl.declFn.own
      decl := inl.declFn.decl
      flatFn := bk.flatFn
      servicedFn := bk.servicedFn
      addr := pl.addr
      found := site.srcAt
      compiled := inl.declFn.compiled
      exported := inl.declFn.exported
      declared := inl.declFn.declared
      covers := inl.declFn.covers
      core := inl.core
      placed := pl.placed
      noCEntry := pl.noCEntry
      lowered := bk.lowered
      flatCompiled :=
        { serviced := bk.serviced
          backend := bk.backend
          emitted := pl.emitted }
      dataAligned := bk.dataAligned
      dataFits := bk.dataFits
      genExport := fun hk hf hp =>
        (compileStep_generic_meta
              (ctx.compiles.compile site.st.stepIdx site.st.step site.st.stepAt).compiles).2
          _ _ _ hk hf hp }
  refine ⟨mfn, rfl, fun sym hsym => ?_⟩
  rcases mfn.sourceCalls_ok sym hsym with hEarly | ⟨decl, hMem, hName, hGen⟩
  · exact .inl hEarly
  · exact .inr ⟨decl, hMem, hName, hGen⟩

/-- Every concrete function compiled in `ctx.steps` realises its Core meaning in `macosProgram`. -/
private theorem macos_steps_realise {run : Link.HeadlineRun} (ctx : MacosProgCtx run) :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (index : Nat) (srcFn : Core.Fn),
          step.module.fns[index]? = some srcFn →
            srcFn.params.isEmpty = true → (macosProgram run ctx.m).Realises srcFn.name := by
  intro stepIdx
  induction stepIdx using Nat.strongRecOn with
  | ind stepIdx ihStep =>
    intro step hstepAt
    have hafter := ctx.compiles.compile stepIdx step hstepAt
    obtain ⟨parts, stepFacts⟩ := hafter.compiles.facts
    let st : MacosStepSite ctx := ⟨stepIdx, step, hstepAt⟩
    intro index
    induction index using Nat.strongRecOn with
    | ind index ihFn =>
      intro srcFn hsrcAt hplain
      have concrete :=
        Link.StepFacts.concrete stepFacts ⟨srcFn, List.mem_of_getElem? hsrcAt, hplain⟩
      obtain ⟨fn, hFnSrc, hCalls⟩ :=
        macos_fn_at (ctx := ctx) ⟨st, parts, stepFacts, concrete, index, srcFn, hsrcAt⟩
      dsimp only [st] at hFnSrc hCalls
      rw [← hFnSrc]
      refine fn.realises fun sym hsym => ?_
      rcases hCalls sym hsym with hEarly | ⟨decl, hd⟩
      · obtain ⟨g, hgTake, rfl⟩ := List.mem_map.mp hEarly
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hgTake
        simp only [List.length_take] at hk
        have hsrcK : step.module.fns[k]? = some g := by
          rw [List.getElem?_eq_getElem (by omega)]
          congr 1
          simpa [List.getElem_take] using hgk
        exact ihFn k (by omega) g hsrcK (concrete g (List.mem_of_getElem? hsrcK))
      · obtain ⟨w, hw⟩ := st.import_earlier hd.mem
        obtain ⟨_, sFacts⟩ := (ctx.compiles.compile w.stepIdx w.step hw.stepAt).compiles.facts
        obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hw.exported
        obtain ⟨f, hfAt, hfPlain⟩ := sFacts.generic posDecl decl hdeclAt hd.plain
        have hfName : f.name = decl.name := by
          have h := congrArg (·[posDecl]?) sFacts.names
          simp only [List.getElem?_map, hdeclAt, hfAt, Option.map_some, Option.some.injEq] at h
          exact h.symm
        rw [← hd.name, ← hfName]
        exact ihStep w.stepIdx hw.lt w.step hw.stepAt posDecl f hfAt hfPlain

/-! ### Part 3c: Target events, linking, stack placement, and `ReactorCode` -/

/-- Steps under `macosTarget` append to the oracle's event log cleanly. -/
private theorem macos_stepsAddEvent {oracle : Oracle} {loaded : Loader.Loaded}
    {entries : List CEntry} :
    macosLink.StepsAddEvent ((A64.machEnv oracle loaded).withC entries, loaded.imports) :=
  fun _ _ h => macosStep_events rfl h

/-- A call of a C entry in `macosLink` executes `cCallMeaning` against the machine's oracle. -/
private theorem macos_ccall : Link.Pending.CCall.Statement macosLink :=
  Link.Pending.CCall.of_table (fun env => env.1.cEntryAt) (fun _env _addr _sym _sig made => made)
    (fun _ _ => rfl)

/-- Proof-only step-bound facts for a Mach-O build whose `stepBound` is `some bound`. -/
private structure MacosStepBoundFacts (entry : Link.ProgramEntry) (init step : Core.Decl)
    (bound : Nat) : Prop where
  /-- `init` is declared bounded -/
  initBounded : init.bounded = true
  /-- `step` is declared bounded -/
  stepBounded : step.bounded = true
  /-- `init` has no linear cost terms -/
  initNoTerms : init.cost.terms = []
  /-- `step` has no linear cost terms -/
  stepNoTerms : step.cost.terms = []
  /-- `bound` rounds up the maximum cost of `init` and `step` with the reactor steps -/
  boundEq :
    bound =
      Driver.powerOfTwoAbove
        (max ((A64.reactorSteps (entry.root.size .w64)).1 + init.cost.const)
          ((A64.reactorSteps (entry.root.size .w64)).2 + step.cost.const))

/-- Facts extracted from a successful `Link.linkUnits` on `A64.macosToolchain`. This is a mix of
data and proof-only evidence. -/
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
  /-- `init` has the reactor's signature and is not generic -/
  initOk : init.sig = entry.reactorSig ∧ init.generic = none
  /-- `step` has the reactor's signature and is not generic -/
  stepOk : step.sig = entry.reactorSig ∧ step.generic = none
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
  /-- a step bound yields `MacosStepBoundFacts` for `init` and `step` -/
  stepBound : ∀ bound, built.stepBound = some bound → MacosStepBoundFacts entry init step bound

/-- A successful reactor entry declaration lookup inside `Link.linkUnits` finds a non-generic
declaration with `entry.reactorSig`. -/
private theorem linkUnits_decl_ok {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {sym : String} {d : Core.Decl}
    (h :
      (match Core.Decl.find? (CompiledUnit.exports units) sym with
        | none => Except.error s!"link: no unit declares {sym}"
        | some decl =>
          if decl.sig = entry.reactorSig ∧ decl.generic = none then Except.ok decl
          else
            Except.error
              s!"link: {sym} is generic or does not have the signature (&mut root) → Unit") =
        .ok d) :
    Core.Decl.find? (CompiledUnit.exports units) sym = some d ∧
      d.sig = entry.reactorSig ∧ d.generic = none := by
  cases hf : Core.Decl.find? (CompiledUnit.exports units) sym with
  | none => simp [hf] at h
  | some decl =>
    simp only [hf] at h
    split at h
    · cases h
      exact ⟨rfl, ‹_›⟩
    · cases h

/-- A successful `Link.linkUnits` on `A64.macosToolchain` yields a `MacosLinked` witness. -/
private theorem linkUnits_macos {units : List CompiledUnit} {entry : Link.ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Link.Build}
    (links : Link.linkUnits A64.macosToolchain units entry cSymbols = .ok built) :
    Nonempty (MacosLinked units entry built) := by
  unfold Link.linkUnits at links
  simp only [show A64.macosToolchain.os.serviceCalls.isNone = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, show A64.macosToolchain.width = .w64 from rfl,
    show A64.macosToolchain.objectFormat = ObjectFormat.macho from rfl,
    show A64.macosToolchain.entrySymbol = "_start" from rfl] at links
  obtain ⟨_, _, h1⟩ := Bytes.bind_eq_ok.mp links
  obtain ⟨_, _, h2⟩ := Bytes.bind_eq_ok.mp h1
  obtain ⟨init, hInit, h3⟩ := Bytes.bind_eq_ok.mp h2
  obtain ⟨step, hStep, h4⟩ := Bytes.bind_eq_ok.mp h3
  obtain ⟨stub, hStub, h5⟩ := Bytes.bind_eq_ok.mp h4
  obtain ⟨img, hImg, h6⟩ := Bytes.bind_eq_ok.mp h5
  split at h6
  · obtain ⟨hInitFind, hInitOk⟩ := linkUnits_decl_ok hInit
    obtain ⟨hStepFind, hStepOk⟩ := linkUnits_decl_ok hStep
    simp only [pure, Except.pure] at h6
    have hBuilt := Except.ok.inj h6
    subst hBuilt
    refine
      ⟨⟨init, step, stub, hInitFind, hStepFind, hInitOk, hStepOk, hStub, rfl, hImg, rfl, rfl,
          fun _ hb => by
          dsimp only at hb
          split at hb <;> cases hb
          rfl, fun _ hb => ?_⟩⟩
    dsimp only at hb
    split at hb
    · rename_i hBC
      cases hb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hBC
      exact ⟨hBC.1.1, hBC.1.2, hBC.2.1, hBC.2.2, rfl⟩
    · cases hb
  · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h6

/-- Inputs requesting placement facts for the reactor entry stub object in `inp`. This is a mix of
data and proof-only evidence. -/
private structure MacosStubReq (run : Link.HeadlineRun) (inp : MacosLoadInputs) where
  /-- assembled reactor entry stub object -/
  stub : Obj.Object
  /-- index of `stub` in `inp.objects` -/
  pos : Nat
  /-- `A64.macosToolchain.entryStub` produced `stub` -/
  stubOk : A64.macosToolchain.entryStub run.stub = .ok stub
  /-- `stub` sits at `pos` in `inp.objects` -/
  atPos : inp.objects[pos]? = some stub
  /-- linker entry symbol is `"_start"` -/
  entOpt : inp.opts.entry = "_start"

/-- Proof-only evidence that the reactor stub is assembled, aligned, patched, and placed in
`m.userCode` at `run.loaded.entry`. -/
private structure MacosStubPlaced {run : Link.HeadlineRun} {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink ⟨objects, opts, image, run.config, run.loaded⟩) (asm : AsmOut)
    (stubBytes : List UInt8) : Prop where
  /-- `A64.assemble` accepts `A64.reactorInstrs run.stub` -/
  assembled : A64.assemble (A64.reactorInstrs run.stub) = .ok asm
  /-- `run.loaded.entry` is 4-byte aligned -/
  aligned : run.loaded.entry % 4 = 0
  /-- patching `asm` at `run.loaded.entry` yields `stubBytes` -/
  patched :
    Backend.patchedBytes ((macosProgram run m).placementAt run.loaded.entry) asm = some stubBytes
  /-- the patched stub piece belongs to `m.userCode` -/
  piece : ⟨run.loaded.entry, stubBytes⟩ ∈ m.userCode
  /-- instruction 0 of `asm` sits at `run.loaded.entry` -/
  codeAddr0 :
    Backend.SelTarget.codeAddr ((macosProgram run m).placementAt run.loaded.entry) asm 0 =
      BitVec.ofNat 64 run.loaded.entry

/-- The reactor entry stub built by `A64.macosToolchain.entryStub` is placed in `m.userCode` at
`run.loaded.entry`. -/
private theorem macos_stub_placed {run : Link.HeadlineRun} {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : MacosLoadedLink ⟨objects, opts, image, run.config, run.loaded⟩)
    (req : MacosStubReq run ⟨objects, opts, image, run.config, run.loaded⟩) :
    ∃ asm stubBytes, MacosStubPlaced m asm stubBytes := by
  have hstub := req.stubOk
  change A64.link.toolchain.entryStub run.stub = .ok req.stub at hstub
  dsimp only [Link.LinkTarget.toolchain] at hstub
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at hstub
  obtain ⟨_, hAsmPlace⟩ := hstub
  obtain ⟨asm, hasm, hPlace⟩ := hAsmPlace
  have hasm' : A64.link.assemble (A64.reactorInstrs run.stub) = .ok asm := hasm
  obtain ⟨pfn, hpfn⟩ :=
    Link.placeObject_fn_of A64.link_facts
      ⟨[("_start", asm)], [run.entry.init, run.entry.step], req.stub, hPlace, fun item hi => by
        simp only [List.mem_singleton] at hi
        rw [hi]
        exact ⟨_, hasm'⟩⟩
      (List.mem_singleton_self _)
  have hRelocs :
    ∀ r ∈ pfn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ pfn.asm.bytes.length := by
    rw [hpfn.asmEq]
    exact A64.link_facts.relocs (A64.reactorInstrs run.stub) asm hasm'
  obtain ⟨startAddr, stubBytes, hup⟩ :=
    m.fn_placed_user ⟨req.pos, req.stub, pfn, req.atPos, hpfn.placed, hRelocs⟩
  have hStartSym : m.link.symbolAddr "_start" = some startAddr := by
    rw [← hpfn.nameEq]
    exact hup.symbol
  have hEntrySym : m.link.symbolAddr "_start" = some run.loaded.entry := by
    rw [← req.entOpt]
    exact m.entry_symbolAddr
  obtain rfl : startAddr = run.loaded.entry := Option.some.inj (hStartSym.symm.trans hEntrySym)
  have hPatched :
    Backend.patchedBytes ((macosProgram run m).placementAt run.loaded.entry) asm =
      some stubBytes := by
    have h := hup.patched ((macosProgram run m).placementAt run.loaded.entry) rfl rfl
    rw [hpfn.asmEq] at h
    exact h
  exact
    ⟨asm, stubBytes, hasm, Nat.dvd_iff_mod_eq_zero.mp hup.aligned, hPatched, hup.inUserCode, by
      simp only [Backend.SelTarget.codeAddr, A64.link_facts.offset_zero _ asm hasm']
      rfl⟩

/-- Step and module location of a concrete exported declaration. This is data. -/
private structure ExportStepData where
  /-- index of `step` in `steps` -/
  stepIdx : Nat
  /-- compilation step exporting the declaration -/
  step : Link.CompileStep
  /-- compiled unit parts for `step` -/
  parts : Driver.UnitParts A64.macosToolchain
  /-- index of the declaration and function within `step` -/
  posDecl : Nat
  /-- source Core function at `posDecl` -/
  srcFn : Core.Fn

/-- Proof-only evidence locating a concrete exported declaration inside `steps` at `d`. -/
private structure ExportStepOut (steps : List Link.CompileStep) (decl : Core.Decl)
    (d : ExportStepData) : Prop where
  /-- `d.step` sits at `d.stepIdx` in `steps` -/
  stepAt : steps[d.stepIdx]? = some d.step
  /-- compilation facts for `d.step` and `d.parts` -/
  stepFacts : Link.StepFacts A64.macosToolchain d.step d.parts
  /-- `decl` belongs to `d.step.unit.interface.exports` -/
  inExports : decl ∈ d.step.unit.interface.exports
  /-- `decl` sits at `d.posDecl` in `d.step.unit.interface.exports` -/
  exportAt : d.step.unit.interface.exports[d.posDecl]? = some decl
  /-- `d.srcFn` sits at `d.posDecl` in `d.step.module.fns` -/
  fnAt : d.step.module.fns[d.posDecl]? = some d.srcFn
  /-- `d.srcFn` is concrete -/
  plain : d.srcFn.params.isEmpty = true
  /-- `d.srcFn.name` equals `decl.name` -/
  nameEq : d.srcFn.name = decl.name

/-- Every concrete exported declaration originates from a concrete function in one of `steps`. -/
private theorem export_step_fn {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hcompiles : Link.Steps A64.macosToolchain units steps) {decl : Core.Decl}
    (hdecl : decl ∈ CompiledUnit.exports units) (hgen : decl.generic = none) :
    ∃ d : ExportStepData, ExportStepOut steps decl d := by
  rw [hcompiles.units] at hdecl
  simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hdecl
  obtain ⟨_, hStepMap, hdu⟩ := hdecl
  obtain ⟨_, hstepMem, rfl⟩ := hStepMap
  obtain ⟨stepIdx, hstepLt, rfl⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some steps[stepIdx] := List.getElem?_eq_getElem hstepLt
  obtain ⟨parts, stepFacts⟩ := (hcompiles.compile stepIdx _ hstepAt).compiles.facts
  obtain ⟨posDecl, hdeclAt⟩ := List.getElem?_of_mem hdu
  obtain ⟨srcFn, hsrcAt, hsrcPlain⟩ := stepFacts.generic posDecl decl hdeclAt hgen
  have hnameEq : srcFn.name = decl.name := by
    have h := congrArg (·[posDecl]?) stepFacts.names
    simp only [List.getElem?_map, hdeclAt, hsrcAt, Option.map_some, Option.some.injEq] at h
    exact h.symm
  exact
    ⟨⟨stepIdx, steps[stepIdx], parts, posDecl, srcFn⟩,
      ⟨hstepAt, stepFacts, hdu, hdeclAt, hsrcAt, hsrcPlain, hnameEq⟩⟩

/-- Every concrete exported symbol of `run.units` resolves above the four libSystem stubs. -/
private theorem steps_plain_userSym {run : Link.HeadlineRun} {inp : MacosLoadInputs}
    (m : MacosLoadedLink inp) {steps : List Link.CompileStep}
    (hcompiles : Link.Steps A64.macosToolchain run.units steps)
    (hObjAt :
      ∀ {stepIdx : Nat} {step : Link.CompileStep},
        steps[stepIdx]? = some step → ∃ pos : Nat, inp.objects[pos]? = some step.unit.object) :
    ∀ (decl : Core.Decl),
      decl ∈ CompiledUnit.exports run.units →
        decl.generic = none →
        ∃ addr, m.link.symbolAddr decl.name = some addr ∧ m.link.bias + m.code + 96 ≤ addr :=
  fun decl hdecl hgen => by
  obtain ⟨ed, hed⟩ := export_step_fn hcompiles hdecl hgen
  obtain ⟨declFn⟩ := stepFacts_declared hed.stepFacts ⟨ed.posDecl, ed.srcFn, hed.fnAt, hed.plain⟩
  have halloc := (Driver.compiledFn_facts declFn.compiled).allocated
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn A64.link_facts
      ⟨ed.parts.allocated, ed.parts.object, hed.stepFacts.facts.emitted⟩
      (List.mem_of_find?_eq_some halloc)
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨posObj, hpos⟩ := hObjAt hed.stepAt
  have hObjPos : inp.objects[posObj]? = some ed.parts.object := by
    rw [← hed.stepFacts.object]
    exact hpos
  have hRelocs :
    ∀ r ∈ pfn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ pfn.asm.bytes.length := by
    rw [hpfn.asmEq]
    exact A64.link_facts.relocs instrs asm hem.assembled
  obtain ⟨addr, _, hup⟩ :=
    m.fn_placed_user ⟨posObj, ed.parts.object, pfn, hObjPos, hpfn.placed, hRelocs⟩
  have hpfnName : pfn.name = decl.name := by
    rw [hpfn.nameEq,
      (by simpa using List.find?_some halloc : declFn.fn.allocated.name = ed.srcFn.name),
      hed.nameEq]
  have hsymAddr := hup.symbol
  rw [hpfnName] at hsymAddr
  exact ⟨addr, hsymAddr, hup.aboveStubs⟩

/-- `HeadlineRun.Assumptions A64.macos run` implies `Loader.StackPlaced 0 run.config run.loaded`. -/
private theorem macos_stackPlaced_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    Loader.StackPlaced 0 run.config run.loaded := by
  obtain ⟨ml⟩ := linkUnits_macos assumptions.links
  have hloads :
    ObjectFormat.macho.load run.config (ObjectFormat.macho.writeExecutable run.built.image) =
      .ok run.loaded := by
    rw [← ml.executable]
    exact assumptions.loads
  have hlink :
    Nonempty
      (MacosLoadedLink
        ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
          run.config, run.loaded⟩) :=
    macosLoadedLink_of rfl ml.linked hloads
  exact (Classical.choice hlink).stackPlaced

/-- Inputs for constructing a `Link.EntryCode` witness for `init` or `step` on macOS. This is a mix
of data and proof-only evidence. -/
private structure MacosEntryReq {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  /-- exported reactor entry declaration -/
  decl : Core.Decl
  /-- reactor stub steps preceding the call -/
  stubSteps : Nat
  /-- all compiled concrete functions realise their Core meanings -/
  stepRealise :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (pos : Nat) (fn : Core.Fn),
          step.module.fns[pos]? = some fn →
            fn.params.isEmpty = true → (macosProgram run ctx.m).Realises fn.name
  /-- `decl` is found in `CompiledUnit.exports run.units` -/
  find : Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl
  /-- `decl` has the reactor entry signature -/
  sig : decl.sig = run.entry.reactorSig
  /-- `decl` is not generic -/
  gen : decl.generic = none
  /-- the declared stack fits within `run.built.stackBound` -/
  bndStack :
    ∀ bound,
      run.built.stackBound = some bound → macosLink.stubStack run.rootBytes + decl.stack ≤ bound
  /-- the declared step cost fits within `run.built.stepBound` -/
  bndStep :
    ∀ bound,
      run.built.stepBound = some bound →
        decl.bounded = true ∧ decl.cost.terms = [] ∧ stubSteps + decl.cost.const ≤ bound
  /-- the reactor frame plus `decl.stack` fits in `run.config.stackSize` -/
  fitsStack : macosLink.stubStack run.rootBytes + decl.stack ≤ run.config.stackSize

/-- Every reactor entry declaration satisfying `MacosEntryReq` builds a `Link.EntryCode`. -/
private theorem macos_entryCode {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (req : MacosEntryReq ctx) :
    ∃ callee : Link.Callee,
      callee.sym = req.decl.name ∧
        Link.EntryCode macosLink run ((macosProgram run ctx.m).placementAt run.loaded.entry)
          req.stubSteps callee := by
  let program := macosProgram run ctx.m
  have hdeclMem := List.mem_of_find?_eq_some req.find
  obtain ⟨addr, haddr, _⟩ := ctx.userSym req.decl hdeclMem req.gen
  obtain ⟨ed, hed⟩ := export_step_fn ctx.compiles hdeclMem req.gen
  have hRealSym : program.Realises req.decl.name := by
    rw [← hed.nameEq]
    exact req.stepRealise ed.stepIdx ed.step hed.stepAt ed.posDecl ed.srcFn hed.fnAt hed.plain
  have hDecls :
    program.sigs req.decl.name = some req.decl.sig ∧
      program.symbolStack req.decl.name = req.decl.stack ∧
      program.symbolCost req.decl.name = req.decl.bound := by
    simp [program, macosProgram, decl_find?_of_nodup ctx.nodup hdeclMem]
  let callee : Link.Callee :=
    { sym := req.decl.name
      addr
      need := req.decl.stack
      cost := req.decl.bound
      meaning := run.meaning run.oracle req.decl.name }
  have hSigOf : program.sigs req.decl.name = some run.entry.reactorSig :=
    hDecls.1.trans (congrArg some req.sig)
  have hKind :
    program.hiddenResult req.decl.name =
      Lower.Convention.hiddenOf macosLink.width run.entry.reactorSig := by
    simp [Link.ProgramCode.hiddenResult, hSigOf]
  have hCodeAt :
    macosLink.RealisesWithin program.env program.code addr callee.need
      (Lower.Convention.hiddenOf macosLink.width run.entry.reactorSig) callee.cost
      fun _ _ world args mem outcome =>
      Link.canonicalCalls macosLink.width program.core program.sigs req.decl.name world args mem =
        some outcome := by
    have hCode := hRealSym.code addr haddr
    unfold Link.ProgramCode.canonical at hCode
    rw [program.calls_of_noC hRealSym.noC, hDecls.2.2] at hCode
    simp only [Link.RealisesWithin, hKind, hDecls.2.1] at hCode
    exact hCode
  have hCanon :=
    Link.canonical_realisesCore (site :=
      { env := program.env, code := program.code, addr := addr, need := callee.need,
        sig := run.entry.reactorSig, hbits := rfl })
      (cost := callee.cost)
      ⟨program.core, program.sigs, req.decl.name, hSigOf,
        (hRealSym.typed run.entry.reactorSig hSigOf).representable _⟩
      hRealSym.appends hCodeAt
  refine
    ⟨callee, rfl, rfl, haddr, rfl, hCanon, Nat.zero_le _, req.fitsStack, req.bndStack,
      fun bound hb => ?_, hRealSym.noC addr haddr⟩
  obtain ⟨hBnd, hTerms, hLe⟩ := req.bndStep bound hb
  exact
    ⟨req.decl.cost.const, by simp [callee, Core.Decl.bound, hBnd, List.isEmpty_iff.mpr hTerms], hLe⟩

/-- Inputs for assembling `Link.ReactorCode macosLink run` from `ctx` and `MacosLinked`. This is a
mix of data and proof-only evidence. -/
private structure MacosReactorCoreReq {run : Link.HeadlineRun} (ctx : MacosProgCtx run) where
  /-- headline assumptions for `run` -/
  assumptions : Link.HeadlineRun.Assumptions A64.macos run
  /-- unpacked `Link.linkUnits` facts -/
  ml : MacosLinked (run.cUnits ++ run.units) run.entry run.built
  /-- linker entry symbol is `"_start"` -/
  entOpt : ctx.opts.entry = "_start"
  /-- index of `ml.stub` in `ctx.objects` -/
  stubPos : Nat
  /-- `ml.stub` sits at `stubPos` in `ctx.objects` -/
  stubAt : ctx.objects[stubPos]? = some ml.stub
  /-- `init` declaration is exported by `run.units` -/
  initFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.init = some ml.init
  /-- `step` declaration is exported by `run.units` -/
  stepFound : Core.Decl.find? (CompiledUnit.exports run.units) run.entry.step = some ml.step

/-- Inputs for lifting a single reactor entry, either `init` or `step`, inside
`macos_reactorCode_core`. This is a mix of data and proof-only evidence. -/
private structure MacosCoreEntrySpec {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    (req : MacosReactorCoreReq ctx) where
  /-- exported entry declaration -/
  decl : Core.Decl
  /-- exported entry symbol name -/
  sym : String
  /-- reactor stub steps preceding the call -/
  stubSteps : Nat
  /-- all compiled concrete functions realise their Core meanings -/
  stepRealise :
    ∀ (stepIdx : Nat) (step : Link.CompileStep),
      ctx.steps[stepIdx]? = some step →
        ∀ (pos : Nat) (fn : Core.Fn),
          step.module.fns[pos]? = some fn →
            fn.params.isEmpty = true → (macosProgram run ctx.m).Realises fn.name
  /-- `sym` resolves to `decl` in `CompiledUnit.exports run.units` -/
  find : Core.Decl.find? (CompiledUnit.exports run.units) sym = some decl
  /-- `decl` has the reactor signature and is not generic -/
  ok : decl.sig = run.entry.reactorSig ∧ decl.generic = none
  /-- `decl.stack` is bounded by the max of `init` and `step` stacks -/
  stackMax : decl.stack ≤ max req.ml.init.stack req.ml.step.stack
  /-- `stubSteps + decl.cost.const` is bounded by the max of `init` and `step` totals -/
  stepMax :
    stubSteps + decl.cost.const ≤
      max ((A64.reactorSteps run.rootBytes).1 + req.ml.init.cost.const)
        ((A64.reactorSteps run.rootBytes).2 + req.ml.step.cost.const)
  /-- a declared `stepBound` implies `decl` is bounded with no linear terms -/
  bndOf : ∀ b, run.built.stepBound = some b → decl.bounded = true ∧ decl.cost.terms = []

/-- A declared reactor entry symbol `init` or `step` yields a `Link.EntryCode` witness inside
`macos_reactorCode_core`. -/
private theorem macos_reactorCode_entry {run : Link.HeadlineRun} {ctx : MacosProgCtx run}
    {req : MacosReactorCoreReq ctx} (es : MacosCoreEntrySpec req) :
    ∃ callee : Link.Callee,
      callee.sym = es.sym ∧
        Link.EntryCode macosLink run ((macosProgram run ctx.m).placementAt run.loaded.entry)
          es.stubSteps callee := by
  have hStubStack : macosLink.stubStack = A64.reactorStack := rfl
  have hCodeStack :
    run.built.codeStack =
      macosLink.stubStack run.rootBytes + max req.ml.init.stack req.ml.step.stack := by
    rw [hStubStack]
    exact req.ml.codeStack
  have hStackFits :
    macosLink.stubStack run.rootBytes + max req.ml.init.stack req.ml.step.stack ≤
      run.config.stackSize := by
    rw [← hCodeStack]
    exact req.assumptions.stackFits
  have hName : es.decl.name = es.sym := by simpa [beq_iff_eq] using List.find?_some es.find
  have hfindName :
    Core.Decl.find? (CompiledUnit.exports run.units) es.decl.name = some es.decl := by
    rw [hName]
    exact es.find
  obtain ⟨callee, hSym, hCode⟩ :=
    macos_entryCode ctx
      ⟨es.decl, es.stubSteps, es.stepRealise, hfindName, es.ok.1, es.ok.2, fun b hb => by
        rw [req.ml.stackBound b hb, hCodeStack]
        exact Nat.add_le_add_left es.stackMax _, fun b hb =>
        ⟨(es.bndOf b hb).1, (es.bndOf b hb).2, by
          rw [(req.ml.stepBound b hb).boundEq]
          exact Nat.le_trans es.stepMax (Link.le_powerOfTwoAbove _)⟩,
        Nat.le_trans (Nat.add_le_add_left es.stackMax _) hStackFits⟩
  exact ⟨callee, hSym.trans hName, hCode⟩

/-- Assembling `Link.ReactorCode macosLink run` from `ctx` and `req`. -/
private theorem macos_reactorCode_core {run : Link.HeadlineRun} (ctx : MacosProgCtx run)
    (req : MacosReactorCoreReq ctx) : Nonempty (Link.ReactorCode macosLink run) := by
  obtain ⟨asm, stubBytes, hst⟩ :=
    macos_stub_placed ctx.m ⟨req.ml.stub, req.stubPos, req.ml.stubOk, req.stubAt, req.entOpt⟩
  have hStepRealise := macos_steps_realise ctx
  have hStubSteps : macosLink.stubSteps = A64.reactorSteps := rfl
  obtain ⟨initCallee, hInitCalSym, hInitCode⟩ :=
    macos_reactorCode_entry (req := req)
      ⟨req.ml.init, run.entry.init, (macosLink.stubSteps run.rootBytes).1, hStepRealise,
        req.initFound, req.ml.initOk, Nat.le_max_left _ _, by
        rw [hStubSteps]
        exact Nat.le_max_left _ _, fun b hb =>
          let h := req.ml.stepBound b hb
          ⟨h.initBounded, h.initNoTerms⟩⟩
  obtain ⟨stepCallee, hStepCalSym, hStepCode⟩ :=
    macos_reactorCode_entry (req := req)
      ⟨req.ml.step, run.entry.step, (macosLink.stubSteps run.rootBytes).2, hStepRealise,
        req.stepFound, req.ml.stepOk, Nat.le_max_right _ _, by
        rw [hStubSteps]
        exact Nat.le_max_right _ _, fun b hb =>
          let h := req.ml.stepBound b hb
          ⟨h.stepBounded, h.stepNoTerms⟩⟩
  exact
    ⟨Link.ReactorCode.mk ((macosProgram run ctx.m).placementAt run.loaded.entry) asm stubBytes
        initCallee stepCallee
        (by
          change A64.assemble _ = _
          exact hst.assembled)
        (by
          change run.loaded.entry % 4 = 0
          exact hst.aligned)
        (by
          change Backend.patchedBytes _ _ = _
          exact hst.patched)
        hst.piece hst.codeAddr0
        (ctx.m.userCode_in (A64.link_facts.loadEnv_executable run.oracle run.loaded)) hInitCalSym
        hStepCalSym hInitCode hStepCode⟩

/-- Bundled C-table, linking, and separate-compilation evidence for building `MacosProgCtx`. This is
a mix of data and proof-only evidence. -/
private structure MacosTableCtx (run : Link.HeadlineRun) where
  /-- extern C call sites collected across `run.units` -/
  calls : List (String × Core.Sig)
  /-- `calls` matches the extern call sites of any valid compilation steps -/
  sites :
    ∀ steps,
      Link.Steps A64.macosToolchain run.units steps → Link.CallSites A64.macosToolchain steps calls
  /-- `Link.cEntries` built `run.entries` from `calls` -/
  table : Link.cEntries (run.built.cAddress A64.macosToolchain run.config) calls = .ok run.entries
  /-- loaded Mach-O layout witness -/
  m :
    MacosLoadedLink
      ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
        run.config, run.loaded⟩
  /-- separate compilation steps producing `run.units` -/
  steps : List Link.CompileStep
  /-- every compilation step succeeded -/
  compiles : Link.Steps A64.macosToolchain run.units steps
  /-- `StepsMean` follows from duplicate-free declared symbols -/
  meanOfNodup : (Link.declaredSymbols run.units).Nodup → Link.StepsMean .w64 run.meaning steps
  /-- `Link.linkUnits` produced `run.built` -/
  links :
    Link.linkUnits A64.macosToolchain (run.cUnits ++ run.units) run.entry run.cSymbols =
      .ok run.built
  /-- C units declare no symbols -/
  declEq : Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units
  /-- declared symbols of `run.units` have no duplicates -/
  nodup : (Link.declaredSymbols run.units).Nodup
  /-- every compiled unit's object appears in `run.built.objects` -/
  objAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object

/-- Every extern call site in `tc.steps` belongs to a unit's `cImports`. -/
private theorem MacosTableCtx.site_imported {run : Link.HeadlineRun} (tc : MacosTableCtx run)
    {site : String × Core.Sig} (member : site ∈ tc.calls) :
    ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports := by
  have hSite := ((tc.sites tc.steps tc.compiles) site).mp member
  obtain ⟨step, stepMember, hParts⟩ := hSite
  obtain ⟨parts, partsOk, hFn⟩ := hParts
  obtain ⟨fn, fnMember, siteMember⟩ := hFn
  obtain ⟨index, found⟩ := List.getElem?_of_mem stepMember
  obtain ⟨parts', stepFacts⟩ := (tc.compiles.compile index step found).compiles.facts
  obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans partsOk)
  have hUnitMem : step.unit ∈ run.units := by
    rw [tc.compiles.units]
    exact List.mem_map_of_mem stepMember
  exact
    ⟨step.unit, List.mem_append_right _ hUnitMem,
      Driver.cImports_externs stepFacts.cImports
        ⟨fn, fnMember, List.mem_map_of_mem (f := Prod.fst) siteMember⟩⟩

/-- Any address disjoint from all C imports of `run.cUnits ++ run.units` has no C entry in
`run.env macosLink`. -/
private theorem MacosTableCtx.noCAt {run : Link.HeadlineRun} (tc : MacosTableCtx run) {addr : Nat}
    (hbelow : addr < 2 ^ 64)
    (hapart :
      ∀ unit ∈ run.cUnits ++ run.units,
        ∀ c ∈ unit.cImports, run.built.cAddress A64.macosToolchain run.config c ≠ some addr) :
    macosTarget.cCall (run.env macosLink) addr = none := by
  have facts := Link.cEntries_facts tc.table
  have hcNone :=
    Backend.MachEnv.cEntryAt_withC_none (A64.machEnv run.oracle run.loaded) (wordBits := 64) hbelow
      fun entry hmem heq => by
      obtain ⟨site, siteMem, siteAddr⟩ := facts.placed entry hmem
      obtain ⟨unit, unitMem, isImport⟩ := tc.site_imported siteMem
      rw [heq] at siteAddr
      exact hapart unit unitMem site.1 isImport siteAddr
  simp [macosTarget, A64.target, Link.HeadlineRun.env, hcNone]

/-- An extern C call site inside a compiled unit of `tc`. This is a mix of data and proof-only
evidence. -/
private structure MacosExternCallSite {run : Link.HeadlineRun} (tc : MacosTableCtx run) where
  /-- index of `step` in `tc.steps` -/
  stepIdx : Nat
  /-- compilation step owning the rewritten function -/
  step : Link.CompileStep
  /-- `step` sits at `stepIdx` in `tc.steps` -/
  stepAt : tc.steps[stepIdx]? = some step
  /-- compiled unit parts for `step` -/
  parts : Driver.UnitParts macosToolchain
  /-- `Driver.compileUnitParts` produced `parts` -/
  partsOk : Driver.compileUnitParts macosToolchain step.imports step.module = .ok parts
  /-- rewritten function containing the extern call site -/
  fn : Core.Fn
  /-- `fn` belongs to `parts.rewritten.fns` -/
  fnMem : fn ∈ parts.rewritten.fns
  /-- called external C symbol -/
  sym : String
  /-- declared Core signature of the C function -/
  sig : Core.Sig
  /-- `(sym, sig)` appears in `Lower.externSites fn.body` -/
  site : (sym, sig) ∈ Lower.externSites fn.body

/-- Every extern call site in a rewritten unit of `tc` resolves to a valid `CFn` in
`macosProgram run tc.m`. -/
private theorem MacosTableCtx.extCFn_at {run : Link.HeadlineRun} (tc : MacosTableCtx run)
    (cs : MacosExternCallSite tc) : (macosProgram run tc.m).CFn cs.sym cs.sig := by
  have facts := Link.cEntries_facts tc.table
  have hSymAddrEq :
    ∀ s, run.built.cAddress A64.macosToolchain run.config s = tc.m.link.symbolAddr s := fun s =>
    tc.m.symbolAddr_eq_cAddress ⟨rfl, rfl, rfl⟩ s
  have hSiteMem : (cs.sym, cs.sig) ∈ tc.calls :=
    ((tc.sites tc.steps tc.compiles) (cs.sym, cs.sig)).mpr
      ⟨cs.step, List.mem_of_getElem? cs.stepAt, cs.parts, cs.partsOk, cs.fn, cs.fnMem, cs.site⟩
  obtain ⟨entry, entryMem, hEntry⟩ := facts.site (cs.sym, cs.sig) hSiteMem
  have hEntryAt :=
    Backend.MachEnv.cEntryAt_withC_alone (A64.machEnv run.oracle run.loaded) (wordBits := 64)
      ⟨entryMem, facts.unique entry entryMem, hEntry.2.1⟩
  have hSymE : (macosProgram run tc.m).symbolAddr cs.sym = some entry.addr := by
    change tc.m.link.symbolAddr cs.sym = _
    rw [← hSymAddrEq cs.sym]
    exact hEntry.1
  refine
    Link.ProgramCode.CFn.of_claim macos_ccall (macosProgram run tc.m)
      ⟨fun _ haddr => by
        cases Option.some.inj (haddr.symm.trans hSymE)
        exact ⟨entry, hEntryAt, hEntry.2.2⟩,
        ⟨cCallMeaning run.oracle entry, by
          simp only [Link.ProgramCode.cMeaning, hSymE, Option.bind_some]
          change
            Option.map (cCallMeaning ((A64.machEnv run.oracle run.loaded).withC run.entries).oracle)
                (((A64.machEnv run.oracle run.loaded).withC run.entries).cEntryAt entry.addr) =
              _
          rw [hEntryAt]
          rfl⟩,
        Nat.zero_le _⟩

/-- `tc : MacosTableCtx run` constructs a `MacosProgCtx run`. -/
private def macos_progCtx_of_table {run : Link.HeadlineRun} (tc : MacosTableCtx run) :
    MacosProgCtx run :=
  have hSymAddrEq :
    ∀ s, run.built.cAddress A64.macosToolchain run.config s = tc.m.link.symbolAddr s := fun s =>
    tc.m.symbolAddr_eq_cAddress ⟨rfl, rfl, rfl⟩ s
  { m := tc.m
    compiles := tc.compiles
    stepsMean := tc.meanOfNodup tc.nodup
    nodup := tc.nodup
    objAt := tc.objAt
    userSym := steps_plain_userSym tc.m tc.compiles tc.objAt
    noCUser := fun sym hdecl addr hbelow haddr => by
      have hdeclAll : sym ∈ Link.declaredSymbols (run.cUnits ++ run.units) := by
        rw [tc.declEq]
        exact hdecl
      have hAddrC : run.built.cAddress A64.macosToolchain run.config sym = some addr := by
        rw [hSymAddrEq sym]
        exact haddr
      exact
        tc.noCAt hbelow
          (Link.Build.cAddress_apart tc.links run.config sym hdeclAll · · · · addr hAddrC)
    impNoC := fun imp himp => by
      obtain ⟨hlen4, hEach, h47⟩ := tc.m.imports_bounds
      dsimp only at hlen4 hEach
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
      have hSvc : run.loaded.imports[i].symbol ∈ Link.serviceSymbols A64.macosToolchain := by
        rw [(hEach i (by omega) hi).1]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp [Link.serviceSymbols, A64.macosToolchain, Os.macos, MachO.libSystemImports]
      have hImpC :
        run.built.cAddress A64.macosToolchain run.config run.loaded.imports[i].symbol =
          some run.loaded.imports[i].entry := by
        rw [hSymAddrEq]
        exact tc.m.import_symbolAddr himp
      have hEntryLt : run.loaded.imports[i].entry < 2 ^ 64 := by
        have := (hEach i (by omega) hi).2.2.2
        omega
      exact
        tc.noCAt hEntryLt (Link.Build.cAddress_osApart tc.links run.config _ hSvc · · · · _ hImpC)
    notDeclOfCImp := fun step hstepMem sym hImp => by
      rw [← tc.declEq]
      exact
        (Link.Steps.cDefined tc.compiles ⟨run.entry, run.built, tc.links⟩ step hstepMem sym hImp).1
    extCFn := fun hstepAt parts hpartsOk fn hfnMem sym sig hsite =>
      tc.extCFn_at ⟨_, _, hstepAt, parts, hpartsOk, fn, hfnMem, sym, sig, hsite⟩
    genMeta := fun d hd hgen => by
      rw [tc.compiles.units] at hd
      simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at hd
      obtain ⟨_, hStepMap, hdu⟩ := hd
      obtain ⟨_, hsMem, rfl⟩ := hStepMap
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsMem
      exact
        (compileStep_generic_meta
              (tc.compiles.compile j tc.steps[j] (List.getElem?_eq_getElem hj)).compiles).1
          d hdu hgen }

/-- Programs that call C functions yield a `Link.ReactorCode macosLink run` via `CallSites`,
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
  have hLinks := assumptions.links
  obtain ⟨ml⟩ := linkUnits_macos hLinks
  have hloads :
    ObjectFormat.macho.load run.config (ObjectFormat.macho.writeExecutable run.built.image) =
      .ok run.loaded := by
    rw [← ml.executable]
    exact assumptions.loads
  have m :=
    Classical.choice
      (macosLoadedLink_of (inp :=
        ⟨run.built.objects, { entry := "_start", cSymbols := run.built.cSymbols }, run.built.image,
          run.config, run.loaded⟩)
        rfl ml.linked hloads)
  obtain ⟨steps, hcompiles, hmeanOfNodup⟩ := Link.Separate.steps assumptions.compiles
  have hExportsEq :
    CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
    simp only [CompiledUnit.exports, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr fun c hc => assumptions.cDeclare c hc, List.nil_append]
  have hDeclEq :
    Link.declaredSymbols (run.cUnits ++ run.units) = Link.declaredSymbols run.units := by
    simp only [Link.declaredSymbols, hExportsEq]
  have nodup : (Link.declaredSymbols run.units).Nodup := by
    rw [← hDeclEq]
    exact (Link.linkUnits_symbols hLinks).1
  have hObjAt :
    ∀ {stepIdx : Nat} {step : Link.CompileStep},
      steps[stepIdx]? = some step → ∃ pos : Nat, run.built.objects[pos]? = some step.unit.object :=
    fun {stepIdx _} hstepAt =>
    ⟨run.cUnits.length + stepIdx, by
      have hlt : stepIdx < run.units.length := by
        rw [hcompiles.units, List.length_map]
        exact (List.getElem?_eq_some_iff.mp hstepAt).1
      rw [ml.objects,
        List.getElem?_append_left
          (by
            simp
            omega),
        List.getElem?_map, List.getElem?_append_right (by simp)]
      simp only [Nat.add_sub_cancel_left, hcompiles.units, List.getElem?_map, hstepAt]
      rfl⟩
  let ctx :=
    macos_progCtx_of_table
      ⟨calls, sites, table, m, steps, hcompiles, hmeanOfNodup, hLinks, hDeclEq, nodup, hObjAt⟩
  have hInitFound :
    Core.Decl.find? (CompiledUnit.exports run.units) run.entry.init = some ml.init := by
    rw [← hExportsEq]
    exact ml.initFound
  have hStepFound :
    Core.Decl.find? (CompiledUnit.exports run.units) run.entry.step = some ml.step := by
    rw [← hExportsEq]
    exact ml.stepFound
  have hStubAt : ctx.objects[run.cUnits.length + run.units.length]? = some ml.stub := by
    change run.built.objects[run.cUnits.length + run.units.length]? = some ml.stub
    rw [ml.objects, List.getElem?_append_right (by simp)]
    simp
  exact
    macos_reactorCode_core ctx
      ⟨assumptions, ml, rfl, run.cUnits.length + run.units.length, hStubAt, hInitFound, hStepFound⟩

/-- `HeadlineRun.Assumptions A64.macos run` yields a `Link.ReactorCode macosLink run` when there are
no C units, C symbols, or C entries. -/
private theorem macos_reactorCode_of {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) (hNoCUnits : run.cUnits = [])
    (hNoCSyms : run.cSymbols = []) (hNoEntries : run.entries = []) :
    Nonempty (Link.ReactorCode macosLink run) :=
  macos_reactorCode_of_table assumptions (calls := [])
    (fun steps hcompiles site =>
      ⟨(fun h => by cases h), fun hSite => by
        obtain ⟨step, hstepMem, hParts⟩ := hSite
        obtain ⟨parts, hpartsOk, hFn⟩ := hParts
        obtain ⟨fn, hfnMem, hsite⟩ := hFn
        have hLinks : Link.linkUnits A64.macosToolchain run.units run.entry = .ok run.built := by
          have hL := assumptions.links
          rwa [hNoCUnits, hNoCSyms, List.nil_append] at hL
        obtain ⟨idx, hstepAt⟩ := List.getElem?_of_mem hstepMem
        obtain ⟨parts', stepFacts⟩ := (hcompiles.compile idx step hstepAt).compiles.facts
        obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans hpartsOk)
        have hmemC : site.1 ∈ step.unit.cImports :=
          Driver.cImports_externs stepFacts.cImports ⟨fn, hfnMem, List.mem_map_of_mem hsite⟩
        rw [Link.Steps.noC hcompiles ⟨run.entry, run.built, hLinks⟩ step hstepMem] at hmemC
        cases hmemC⟩)
    (by
      simp [Link.cEntries, hNoEntries]
      rfl)

/-! ## Reactor execution and the headline theorem on macOS -/

/-- `macosLink` uses 64-bit machine words. -/
private theorem macosLink_wordBits : macosLink.wordBits = 64 :=
  rfl

/-- `macosLink` uses Core width `.w64`. -/
private theorem macosLink_width : macosLink.width = .w64 :=
  rfl

/-- Converting a natural number below `2 ^ 64` to a `macosLink` word and back is the identity. -/
private theorem macos_ofNat_toNat {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat macosLink.wordBits n).toNat = n := by
  have hlt' : n < 2 ^ macosLink.wordBits := by
    rw [macosLink_wordBits]
    exact hlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']

/-- A stack pointer equal to `BitVec.ofNat 64 n` within `[low, high]` satisfies `macosLink.SpIn`. -/
private theorem macos_spIn_ofNat {low high n : Nat} {state : MachState}
    (hsp : state.regs .sp = some (BitVec.ofNat 64 n)) (hlt : n < 2 ^ 64) (hlo : low ≤ n)
    (hhi : n ≤ high) : macosLink.SpIn low high state := by
  have hnat := macos_ofNat_toNat hlt
  refine ⟨BitVec.ofNat macosLink.wordBits n, hsp, ?_, ?_⟩
  · rw [hnat]
    exact hlo
  · rw [hnat]
    exact hhi

/-- Each plain instruction of `macosTarget` takes at most one machine step. -/
private theorem macos_oneStep : macosTarget.OneStep :=
  fun env placement instrs asm _state _pc _instr _next placed hrun hpc hget plain ran =>
  macos_codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩
    (SelTarget.stepCode_plain ⟨_, hget, plain, ran⟩)

/-- A `ReactorCode` with `CodeIn` at `mem` satisfies `macosTarget.Placed` for `reactorInstrs`. -/
private theorem macos_placed {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    {mem : Memory} (hIn : macosLink.CodeIn (run.env macosLink) mem code.placement.code) :
    macosTarget.Placed (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm
      mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hIn⟩

/-- `HeadlineRun.Assumptions A64.macos run` implies `Link.StackFits macosLink run`. -/
private theorem macos_stackFits {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) : Link.StackFits macosLink run := by
  obtain ⟨ml⟩ := linkUnits_macos assumptions.links
  have hSp := A64.StackInfo.ofPlaced (macos_stackPlaced_of assumptions)
  have hCodeFits :
    A64.reactorStack run.rootBytes + max ml.init.stack ml.step.stack ≤ run.config.stackSize := by
    rw [← ml.codeStack]
    exact assumptions.stackFits
  have hStubLe : A64.reactorStack run.rootBytes ≤ run.config.stackSize :=
    Nat.le_trans (Nat.le_add_right _ (max ml.init.stack ml.step.stack)) hCodeFits
  have hRootLe : run.rootBytes ≤ A64.reactorStack run.rootBytes := by
    unfold A64.reactorStack Backend.roundUp16
    omega
  have hBelow := hSp.below
  have hLow := hSp.low
  have hSized := hSp.sized
  have hrb : run.rootBytes macosLink.width = run.rootBytes := by rw [macosLink_width]
  refine
      ⟨hSized, by
        change 8 ≤ run.config.stackTop - run.config.stackSize
        omega, hBelow, by
        change run.config.stackTop < 2 ^ 64
        omega, ?_, ?_⟩ <;>
    ( simp only [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow, hrb, macosLink]
      omega)

/-- The root address `run.rootAddr macosLink` is 16-byte aligned when the loaded stack top is. -/
private theorem macos_rootAligned {run : Link.HeadlineRun}
    (loads : Loader.StackPlaced 0 run.config run.loaded) : run.rootAddr macosLink % 16 = 0 := by
  have hTop := (A64.StackInfo.ofPlaced loads).topAligned
  change (run.config.stackTop - (16 + Backend.roundUp16 run.rootBytes)) % 16 = 0
  unfold Backend.roundUp16
  omega

/-- Concatenating two `macosTarget.stepN` runs yields a combined `macosLink.stepN` run. -/
private theorem macos_stepN_add {env : macosLink.Env} {n m : Nat} {s mid last : MachState}
    (h1 : macosTarget.stepN env n s = some mid) (h2 : macosTarget.stepN env m mid = some last) :
    macosLink.stepN env (n + m) s = some (last : macosLink.State) :=
  (SelTarget.stepN_add macosTarget env n m s).trans
    (by
      change Option.bind (macosTarget.stepN env n s) _ = _
      rw [h1]
      exact h2)

/-- Appending one `macosTarget.step` to a `macosTarget.stepN` run advances the step count by 1. -/
private theorem macos_stepN_succ {env : macosLink.Env} {n : Nat} {s mid entry : MachState}
    (h1 : macosTarget.stepN env n s = some mid) (h2 : macosTarget.step env mid = some entry) :
    macosLink.stepN env (n + 1) s = some (entry : macosLink.State) :=
  macos_stepN_add h1
    (by
      change Option.bind (macosTarget.step env mid) some = _
      rw [h2]
      rfl)

/-- Running the reactor prologue on `macosTarget` from `s.start` zeroes registers and the root on
the stack and puts the root address in `x0`. -/
private theorem macos_prologue_runs {s : A64.PrologueSite macosTarget.Env}
    (req : A64.ProloguePlaced macosTarget.Placed s) :
    ∃ steps final, A64.PrologueRunOut macosTarget.stepN macosTarget.SpWithin s final steps := by
  obtain ⟨final, out⟩ := A64.prologue_runsIn req.ready
  obtain ⟨steps, hRun⟩ :=
    SelTarget.RunsIn.machine_le macos_laws macos_oneStep (site :=
      ⟨s.env, s.placement, A64.reactorInstrs s.stub, s.asm,
        s.top - A64.reactorStack s.stub.rootBytes, s.top⟩)
      (slice := ⟨A64.prologue s.stub.rootBytes, 0, s.start, final⟩)
      { run := lift_runsIn out.run
        at_ := fun i hi => by
          rw [Nat.zero_add]
          exact
            (congrArg (·[i]?) (A64.reactorInstrs_eq s.stub)).trans
              ((List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi))
        placed := req.placed
        running := req.running }
  have hStepN := hRun.2.1
  have hWithin := hRun.2.2
  have hWithPc :
    macosTarget.withPc s.start (SelTarget.codeAddr s.placement s.asm 0 macosTarget.wordBits) =
      s.start := by
    erw [← req.pc]
    exact macos_laws.withPc_pc s.start
  rw [hWithPc] at hStepN hWithin
  rw [Nat.zero_add] at hStepN
  exact
    ⟨steps, _,
      { fewer := hRun.1
        ran := hStepN
        pc := rfl
        running := out.exitStatus.trans req.running
        sp := out.sp
        x0 := out.x0
        kept := out.kept
        world := out.world
        regions := out.regions
        rootZero := out.rootZero
        within := hWithin }⟩

/-- The machine loop address at `label 0`, right after `init` returns. -/
private def macosLoopAddr {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec macosLink.wordBits :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)
    macosLink.wordBits

/-- The return address at `b 0`, right after `step` returns. -/
private def macosStepRet {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec macosLink.wordBits :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 4)
    macosLink.wordBits

/-- Instructions after the prologue in `A64.reactorInstrs stub` match the 5-instruction loop body. -/
private theorem reactorInstrs_after_prologue (stub : ReactorStub) (k : Nat) (x : Instr)
    (h : [Instr.bl stub.init, .label 0, .addImm .x0 .sp 0, Instr.bl stub.step, .b 0][k]? = some x) :
    (A64.reactorInstrs stub)[(A64.prologue stub.rootBytes).length + k]? = some x := by
  rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h

/-- Start-state obligations for `A64.macos` programs under `macosLink`. -/
private theorem macos_start {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) : Link.StartOk macosLink run :=
  ⟨rfl, rfl, by
    have hPtr := (A64.StackInfo.ofPlaced (macos_stackPlaced_of assumptions)).pointer
    change
      (if Reg.sp = Reg.sp then some (BitVec.ofNat macosLink.wordBits run.loaded.stackPointer)
        else none) =
        _
    simp [hPtr]⟩

/-- Proof-only outcome of running the reactor prologue and calling `init` on `macosLink`. -/
private structure MacosInitOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (steps : Nat) (entry : MachState) : Prop where
  /-- at least one machine step ran -/
  pos : 0 < steps
  /-- `steps` fits within `(A64.reactorSteps run.rootBytes).1` -/
  stepsLe : steps ≤ (macosLink.stubSteps (run.rootBytes macosLink.width)).1
  /-- the loaded start state reaches `entry` in `steps` steps -/
  stepN : macosLink.stepN (run.env macosLink) steps (macosLink.start run.loaded) = some entry
  /-- `entry` enters `code.init` returning to `macosLoopAddr code` -/
  entered : code.Entered code.init (macosLoopAddr code) entry
  /-- the event log is unchanged from `start` -/
  world : macosLink.world entry = macosLink.world (macosLink.start run.loaded)
  /-- the root bytes at `rootAddr` are zeroed -/
  rootZero :
    (macosLink.mem entry).readBytes (run.rootAddr macosLink) (run.rootBytes macosLink.width) =
      List.replicate (run.rootBytes macosLink.width) 0
  /-- the stack pointer stays between `rootAddr - retBytes` and `stackTop` -/
  spWithin :
    macosLink.SpWithin (run.env macosLink) (macosLink.start run.loaded) steps
      (run.rootAddr macosLink - macosLink.retBytes) run.config.stackTop

/-- Initial stack writability and frame-room obligations for running the reactor prologue. -/
private theorem macos_init_stack_ready {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run) :
    (macosLink.start run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
        true ∧
      run.stackLow + A64.reactorStack run.rootBytes ≤ run.config.stackTop := by
  have hSp := A64.StackInfo.ofPlaced (macos_stackPlaced_of assumptions)
  have hFits := macos_stackFits assumptions
  refine ⟨?_, ?_⟩
  · change
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
        by
        have := hSp.sized
        omega]
    exact hSp.writable
  · obtain ⟨ml⟩ := linkUnits_macos assumptions.links
    have hCodeFits :
      A64.reactorStack run.rootBytes + max ml.init.stack ml.step.stack ≤ run.config.stackSize := by
      rw [← ml.codeStack]
      exact assumptions.stackFits
    have hStubLe : A64.reactorStack run.rootBytes ≤ run.config.stackSize :=
      Nat.le_trans (Nat.le_add_right _ (max ml.init.stack ml.step.stack)) hCodeFits
    have hS := hFits.sized
    simp only [Link.HeadlineRun.stackLow]
    omega

/-- Running the reactor prologue and first call to `init` on `macosLink` satisfies
`MacosInitOut`. -/
private theorem macos_initEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.init) :
    ∃ steps entry, MacosInitOut code steps entry := by
  have hSpRaw := macos_stackPlaced_of assumptions
  have hSp := A64.StackInfo.ofPlaced hSpRaw
  have hStart := macos_start assumptions
  have hFits := macos_stackFits assumptions
  have hrb : run.rootBytes macosLink.width = run.rootBytes := by rw [macosLink_width]
  obtain ⟨hWrit, hRoom⟩ := macos_init_stack_ready assumptions
  have hBelow63 : run.config.stackTop < 2 ^ 63 := by
    have := hSp.below
    omega
  obtain ⟨steps1, mid, pro⟩ :=
    macos_prologue_runs (s :=
      ⟨run.env macosLink, code.placement, code.asm, run.stub, run.config.stackTop, run.stackLow,
        macosLink.start run.loaded⟩)
      ⟨macos_placed code code.codeIn, code.start.symm, hStart.running,
        ⟨hStart.sp, hSp.topAligned, hBelow63, hRoom, hWrit⟩⟩
  have hMidStack : mid.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions pro.regions _ _).2]
    exact hWrit
  have hMidFrame : code.InFrame mid :=
    ⟨pro.running, pro.sp, pro.kept, hMidStack, fun _ => rfl,
      SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN macos_laws steps1 pro.ran)⟩
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned hSpRaw, by decide⟩ code
      ⟨hReaches, hMidFrame, pro.pc, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length]? =
            some (.bl code.init.sym)
        rw [code.initSym]
        exact reactorInstrs_after_prologue run.stub 0 (.bl run.stub.init) rfl, ⟨.x0, rfl, pro.x0⟩⟩
  have hRootTop : run.rootAddr macosLink ≤ run.config.stackTop := by
    have := hFits.root
    omega
  refine
    ⟨steps1 + 1, entry, Nat.succ_pos _, ?_, macos_stepN_succ pro.ran callOut.stepped,
      callOut.entered, callOut.world.trans pro.world,
      (Link.Memory.readBytes_congr fun i _ => callOut.memKept _ (Nat.le_add_right _ _)).trans
        pro.rootZero,
      SelTarget.SpWithin.append
        (pro.within.widen
          (by
            simp only [Link.HeadlineRun.rootAddr, hrb, macosLink]
            exact Nat.sub_le _ _)
          (Nat.le_refl _))
        ⟨_, pro.ran, callOut.spWithin.widen (Nat.le_refl _) hRootTop⟩⟩
  have hLe1 := pro.fewer
  change steps1 + 1 ≤ (A64.reactorSteps run.rootBytes).1
  simp only [A64.prologue, A64.pushRecord, A64.zeroRoot_length, A64.reactorSteps,
    List.length_append, List.length_map, List.length_cons, List.length_nil] at hLe1 ⊢
  omega

/-- Proof-only outcome of running the reactor loop preamble and calling `step` on `macosLink`. -/
private structure MacosStepEnterOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (state : MachState) (steps : Nat) (entry : MachState) : Prop where
  /-- at least one machine step ran -/
  pos : 0 < steps
  /-- `steps + 1` fits within `(A64.reactorSteps run.rootBytes).2` -/
  stepsLe : steps + 1 ≤ (macosLink.stubSteps (run.rootBytes macosLink.width)).2
  /-- `state` reaches `entry` in `steps` steps -/
  stepN : macosLink.stepN (run.env macosLink) steps state = some entry
  /-- `entry` enters `code.step` returning to `macosStepRet code` -/
  entered : code.Entered code.step (macosStepRet code) entry
  /-- the event log is unchanged -/
  world : macosLink.world entry = macosLink.world state
  /-- bytes from `rootAddr` upward are preserved -/
  memKept :
    ∀ a, run.rootAddr macosLink ≤ a → (macosLink.mem entry).bytes a = (macosLink.mem state).bytes a
  /-- the stack pointer stays between `rootAddr - retBytes` and `rootAddr` -/
  spWithin :
    macosLink.SpWithin (run.env macosLink) state steps (run.rootAddr macosLink - macosLink.retBytes)
      (run.rootAddr macosLink)

/-- Proof-only outcome of the `add x0, sp, #0` preamble instruction before calling `step`. -/
private structure MacosStepAddOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (state : MachState) (steps1 : Nat) (mid : MachState) : Prop where
  /-- the preamble instruction takes at most 1 step -/
  stepsLe : steps1 ≤ 1
  /-- `state` steps to `mid` in `steps1` steps -/
  stepN : macosTarget.stepN (run.env macosLink) steps1 state = some mid
  /-- `mid` remains in the reactor frame -/
  inFrame : code.InFrame mid
  /-- `mid.pc` sits at the `bl step` instruction -/
  pcAt :
    mid.pc = SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3)
  /-- `mid.regs .x0` holds `run.rootAddr macosLink` -/
  x0At : mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))
  /-- `mid.world` equals `state.world` -/
  world : mid.world = state.world
  /-- `mid.mem` equals `state.mem` -/
  mem : mid.mem = state.mem
  /-- the stack pointer stays within `[rootAddr - retBytes, rootAddr]` -/
  spWithin :
    macosTarget.SpWithin (run.env macosLink) state steps1
      (run.rootAddr macosLink - macosLink.retBytes) (run.rootAddr macosLink)

/-- Running the `add x0, sp, #0` instruction at the top of the reactor loop satisfies
`MacosStepAddOut`. -/
private theorem macos_stepEnters_add {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {state : MachState} (inFrame : code.InFrame state)
    (atLoop : macosLink.pc state = macosLoopAddr code) :
    ∃ steps1 mid, MacosStepAddOut code state steps1 mid := by
  have hFits := macos_stackFits assumptions
  have hSpState : (state : MachState).regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) :=
    inFrame.sp
  let midRaw : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink))
  let mid : MachState :=
    { midRaw with
      pc := SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3) }
  have hAddrLbl :
    SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
      macosLoopAddr code := by
    have h :=
      FixedAsm.codeAddr_succ ⟨_, _, code.assembled⟩
        ⟨_, _, reactorInstrs_after_prologue run.stub 1 (.label 0) rfl⟩ code.placement
    change
      SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
        SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)
    simpa [show BitVec.ofNat 64 (A64.fixedAsm.size (.label 0)) = 0 from rfl, Nat.add_assoc] using h
  have hExecAdd : macosTarget.exec state (.addImm .x0 .sp 0) = some midRaw := by
    change A64.execBasic state state.pc (.addImm .x0 .sp 0) = _
    simp only [A64.execBasic, hSpState, Bind.bind, Option.bind]
    change
      some
          { state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink) + 0#64) with
            pc := state.pc } =
        _
    rw [BitVec.add_zero]
    rfl
  have hLtRoot : run.rootAddr macosLink < 2 ^ 64 := by
    have := hFits.below
    simp only [Link.HeadlineRun.rootAddr]
    omega
  have hMidSp : mid.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simpa [mid, midRaw, MachState.setReg] using hSpState
  obtain ⟨steps1, hRun⟩ :=
    (macos_oneStep (run.env macosLink) code.placement _ code.asm state
          ((A64.prologue run.rootBytes).length + 2) (.addImm .x0 .sp 0) midRaw
          (macos_placed code inFrame.code) inFrame.running (atLoop.trans hAddrLbl.symm)
          (reactorInstrs_after_prologue run.stub 2 _ rfl) rfl hExecAdd).within
      (macos_spIn_ofNat hSpState hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
      (macos_spIn_ofNat hMidSp hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
  have hMidFrame : code.InFrame mid :=
    ⟨inFrame.running, hMidSp, fun r hr => by
      let r' : Reg := r
      have hne : r' ≠ Reg.x0 := (by decide : ∀ x ∈ A64.target.keptRegs, x ≠ Reg.x0) r' hr
      have hk : ((state : MachState).regs r').isSome = true := inFrame.kept r hr
      change (if r' = Reg.x0 then _ else (state : MachState).regs r').isSome = true
      rw [ite_eq_right hne]
      exact hk, inFrame.stack, fun _ => rfl, inFrame.code⟩
  exact
    ⟨steps1, mid, hRun.1, hRun.2.1, hMidFrame, rfl, by
      change mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))
      simp [mid, midRaw, MachState.setReg], rfl, rfl, hRun.2.2⟩

/-- Running the reactor loop preamble and call to `step` on `macosLink` satisfies
`MacosStepEnterOut`. -/
private theorem macos_stepEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) (hReaches : code.CallReaches code.step) :
    ∀ state,
      code.InFrame state →
        macosLink.pc state = macosLoopAddr code →
        ∃ steps entry, MacosStepEnterOut code state steps entry := by
  intro state inFrame atLoop
  have hSp := macos_stackPlaced_of assumptions
  have hFits := macos_stackFits assumptions
  obtain ⟨steps1, mid, addOut⟩ := macos_stepEnters_add assumptions code inFrame atLoop
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned hSp, by decide⟩ code
      ⟨hReaches, addOut.inFrame, addOut.pcAt, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 3]? =
            some (.bl code.step.sym)
        rw [code.stepSym]
        exact reactorInstrs_after_prologue run.stub 3 (.bl run.stub.step) rfl,
        ⟨.x0, rfl, addOut.x0At⟩⟩
  have hLe1 := addOut.stepsLe
  exact
    ⟨steps1 + 1, entry, Nat.succ_pos _, by
      change steps1 + 1 + 1 ≤ (A64.reactorSteps run.rootBytes).2
      simp [A64.reactorSteps]
      omega, macos_stepN_succ addOut.stepN callOut.stepped, by
      simpa [macosStepRet, Nat.add_assoc] using callOut.entered, callOut.world.trans addOut.world,
      fun a ha =>
      (callOut.memKept a ha).trans
        (by
          change mid.mem.bytes a = state.mem.bytes a
          rw [addOut.mem]),
      SelTarget.SpWithin.append addOut.spWithin ⟨_, addOut.stepN, callOut.spWithin⟩⟩

/-- Proof-only outcome of the return branch `b 0` back to `macosLoopAddr code`. -/
private structure MacosStepReturnOut {run : Link.HeadlineRun}
    (code : Link.ReactorCode macosLink run) (state : MachState) (steps : Nat) (next : MachState) :
    Prop where
  /-- the branch takes at most 1 step -/
  stepsLe : steps ≤ 1
  /-- `state` reaches `next` in `steps` steps -/
  stepN : macosLink.stepN (run.env macosLink) steps state = some next
  /-- `next` remains in the reactor frame -/
  inFrame : code.InFrame next
  /-- `next.pc` equals `macosLoopAddr code` -/
  atLoop : macosLink.pc next = macosLoopAddr code
  /-- the event log is unchanged -/
  world : macosLink.world next = macosLink.world state
  /-- memory is unchanged -/
  mem : macosLink.mem next = macosLink.mem state
  /-- the stack pointer stays at `rootAddr` -/
  spWithin :
    macosLink.SpWithin (run.env macosLink) state steps (run.rootAddr macosLink)
      (run.rootAddr macosLink)

/-- The return branch `b 0` jumps back to `macosLoopAddr code` in at most 1 step. -/
private theorem macos_stepReturns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) :
    ∀ state,
      code.InFrame state →
        macosLink.pc state = macosStepRet code →
        ∃ steps next, MacosStepReturnOut code state steps next := by
  intro state inFrame atRet
  have hFits := macos_stackFits assumptions
  have hStepCode :
    macosTarget.stepCode (A64.reactorInstrs run.stub) ((A64.prologue run.rootBytes).length + 4)
        state =
      some { pc := (A64.prologue run.rootBytes).length + 1, state := state } := by
    have hget := reactorInstrs_after_prologue run.stub 4 (.b 0) rfl
    unfold SelTarget.stepCode
    erw [hget]
    change (macosTarget.labelIndex (A64.reactorInstrs run.stub) 0).map _ = _
    rw [labelIndex_pt, A64.labelIndex_loop]
    rfl
  have hLt : run.rootAddr macosLink < 2 ^ 64 := by
    have := hFits.below
    simp only [Link.HeadlineRun.rootAddr]
    omega
  have hSpIn := macos_spIn_ofNat inFrame.sp hLt (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨steps, hRun⟩ :=
    (macos_codeStep (code :=
          ⟨run.env macosLink, code.placement, A64.reactorInstrs run.stub, code.asm⟩)
          ⟨macos_placed code inFrame.code, inFrame.running, atRet⟩ hStepCode).within
      hSpIn (hSpIn.of_sp rfl)
  exact
    ⟨steps, { (state : MachState) with pc := macosLoopAddr code }, hRun.1, hRun.2.1,
      ⟨inFrame.running, inFrame.sp, inFrame.kept, inFrame.stack, fun _ => rfl, inFrame.code⟩, rfl,
      rfl, rfl, hRun.2.2⟩

/-- Every `Link.EntryCode` for `init` or `step` satisfies `Link.ReactorCode.Callee.Ok`. -/
private theorem macos_callee_ok {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {stubSteps : Nat} {callee : Link.Callee}
    (entry : Link.EntryCode macosLink run code.placement stubSteps callee) :
    Link.ReactorCode.Callee.Ok code callee := by
  have hSp := A64.StackInfo.ofPlaced (macos_stackPlaced_of assumptions)
  obtain ⟨_, hRoot⟩ := Link.linkUnits_root assumptions.links
  have hrb : run.rootBytes macosLink.width = run.rootBytes := by rw [macosLink_width]
  refine ⟨⟨entry.placed, entry.noC, entry.room, ?_, ?_⟩, entry.hbits, entry.realises, hRoot.conv⟩
  · have hF : A64.reactorStack run.rootBytes + callee.need ≤ run.config.stackSize := by
      have h := entry.fits
      rw [hrb] at h
      exact h
    have hS := hSp.sized
    change
      run.config.stackTop - run.config.stackSize + callee.need ≤
        run.config.stackTop - A64.reactorStack run.rootBytes
    omega
  · have := hSp.low
    change 8 ≤ run.config.stackTop - run.config.stackSize
    omega

/-- Call-site inputs for executing a reactor callee, either `init` or `step`, on `macosLink`. This
is a mix of data and proof-only evidence. -/
private structure MacosCallAnswerCtx {run : Link.HeadlineRun}
    (code : Link.ReactorCode macosLink run) where
  /-- reactor callee being called, either `init` or `step` -/
  callee : Link.Callee
  /-- return address in `x30` -/
  ret : BitVec 64
  /-- machine state on entry to `callee` -/
  entry : MachState
  /-- expected Core call result -/
  r : Core.CallResult
  /-- stack bounds hold for `run` -/
  fits : Link.StackFits macosLink run
  /-- `callee` satisfies `Callee.Ok` -/
  calleeOk : Link.ReactorCode.Callee.Ok code callee
  /-- root value passed to `callee` -/
  root : Core.Val
  /-- encoded bytes of `root` -/
  bytes : List UInt8
  /-- `entry` enters `callee` returning to `ret` -/
  entered : code.Entered callee ret entry
  /-- `root` encodes to `bytes` -/
  encoded : Core.Ty.encode .w64 run.entry.root root = some bytes
  /-- `entry.mem` holds `bytes` at `rootAddr` -/
  held : entry.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes
  /-- `callee.meaning` returns `r` -/
  called : callee.meaning [root] (macosLink.world entry) = some r

/-- Proof-only evidence that a reactor callee returned cleanly into the reactor frame at `ret`. -/
private structure MacosCallReturned {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (ret : BitVec 64) (r : Core.CallResult) (final : MachState) : Prop where
  /-- `final` stays inside the reactor frame -/
  inFrame : code.InFrame final
  /-- `final.pc` equals `ret` -/
  atRet : macosLink.pc final = ret
  /-- `final.world` equals `r.world` -/
  atWorld : macosLink.world final = r.world
  /-- any singleton `r.finals = [root']` is encoded at `rootAddr` in `final.mem` -/
  finals :
    ∀ root',
      r.finals = [root'] →
        ∃ bytes,
          run.entry.root.encode macosLink.width root' = some bytes ∧
            (macosLink.mem final).readBytes (run.rootAddr macosLink) bytes.length = bytes

/-- Proof-only outcome of running a reactor callee from `ctx.entry` on `macosLink`. -/
private structure MacosCallAnswerOut {run : Link.HeadlineRun}
    {code : Link.ReactorCode macosLink run} (ctx : MacosCallAnswerCtx code) (steps : Nat)
    (final : MachState) : Prop where
  /-- `ctx.entry` reaches `final` in `steps` steps -/
  stepN : macosLink.stepN (run.env macosLink) steps ctx.entry = some final
  /-- `steps` respects any declared cost of `ctx.callee` -/
  cost : ∀ c, ctx.callee.cost = some c → steps ≤ c
  /-- the stack pointer stays within `[rootAddr - callee.need, rootAddr]` -/
  spWithin :
    macosLink.SpWithin (run.env macosLink) ctx.entry steps
      (run.rootAddr macosLink - ctx.callee.need) (run.rootAddr macosLink)
  /-- execution ends either back in the reactor frame or via an exiting syscall -/
  ends :
    MacosCallReturned code ctx.ret ctx.r final ∨
      ((macosLink.exitStatus final).isSome = true ∧ macosLink.world final <+: ctx.r.world)

/-- Bundled exit facts for converting `ExitOk ∨ ExitedEarly` into `MacosCallAnswerOut.ends`. This
is a mix of data and proof-only evidence. -/
private structure MacosCallExitCtx {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (ctx : MacosCallAnswerCtx code) where
  /-- final machine state -/
  final : MachState
  /-- number of machine steps taken -/
  steps : Nat
  /-- call outcome returned by `RealisesCore` -/
  outcome : CallOutcome 64
  /-- `(entrySp).toNat + retBytes` equals `rootAddr` -/
  spNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink
  /-- `ctx.entry` reaches `final` in `steps` steps -/
  stepN : macosLink.stepN (run.env macosLink) steps ctx.entry = some final
  /-- `outcome.world` matches `ctx.r.world` -/
  reprWorld : outcome.world = ctx.r.world
  /-- `outcome.mem` represents `ctx.r.finals` at `rootAddr` -/
  reprFinals :
    Lower.finalsRepresent .w64 outcome.mem [.ref true run.entry.root]
        [⟨run.rootAddr macosLink, ctx.bytes.length, true⟩] ctx.r.finals =
      true
  /-- execution ended either with `ExitOk` or `ExitedEarly` -/
  exit :
    macosLink.ExitOk ctx.entry (run.entrySp macosLink) ctx.ret ctx.callee.need (fun _ => false)
        outcome final ∨
      macosLink.ExitedEarly outcome final

/-- An `ExitOk ∨ ExitedEarly` outcome of `ctx.callee` establishes either `MacosCallReturned` or an
early-exit prefix of `ctx.r.world`. -/
private theorem macos_callEnds_of_exit {run : Link.HeadlineRun}
    {code : Link.ReactorCode macosLink run} {ctx : MacosCallAnswerCtx code}
    (ex : MacosCallExitCtx ctx) :
    MacosCallReturned code ctx.ret ctx.r ex.final ∨
      ((macosLink.exitStatus ex.final).isSome = true ∧
        macosLink.world ex.final <+: ctx.r.world) := by
  rcases ex.exit with hOk | hEarly
  · refine
      .inl
        ⟨⟨hOk.running, by simpa [Link.HeadlineRun.entrySp, BitVec.sub_add_cancel] using hOk.spKept,
            fun reg hr => by
            rw [hOk.kept reg hr]
            exact ctx.entered.entryOk.keptDefined reg hr, by
            rw [(SelTarget.access_of_regions hOk.regions _ _).2]
            exact ctx.entered.stack, hOk.defined,
            SelTarget.CodeIn.of_kept ctx.entered.code
              (SelTarget.MemKept.of_stepN macos_laws ex.steps ex.stepN)⟩,
          hOk.pc, hOk.world.trans ex.reprWorld, fun root' hFinals => ?_⟩
    have hFinRep :
      Lower.finalsRepresent .w64 ex.outcome.mem [.ref true run.entry.root]
          [⟨run.rootAddr macosLink, ctx.bytes.length, true⟩] [root'] =
        true := by
      rw [← hFinals]
      exact ex.reprFinals
    obtain ⟨bytes', hEnc', hReadOut⟩ := Link.finalsRepresent_root hFinRep
    refine ⟨bytes', hEnc', ?_⟩
    refine (Link.Memory.readBytes_congr (mem := ex.outcome.mem) fun i _ => ?_).trans hReadOut
    have hOut :
      Backend.inRange ((run.entrySp macosLink).toNat + macosLink.retBytes - ctx.callee.need)
          ctx.callee.need (run.rootAddr macosLink + i) =
        false := by
      have hFits := ctx.calleeOk.reaches.fits
      have hSized := ctx.fits.sized
      simp only [Backend.inRange, ex.spNat, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      omega
    simpa using hOk.mem (run.rootAddr macosLink + i) hOut
  · refine .inr ⟨hEarly.ended, ?_⟩
    rw [← ex.reprWorld]
    exact hEarly.eventsPrefix

/-- Proof-only memory and Core call views for passing the root slice to `ctx.callee`. -/
private structure MacosCallMemView {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (ctx : MacosCallAnswerCtx code) : Prop where
  /-- `(entrySp).toNat + retBytes` equals `rootAddr` -/
  spNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink
  /-- `Link.rootView` agrees with `ctx.entry.mem` outside the callee stack -/
  view :
    Backend.MemView (Link.rootView ctx.entry.mem (run.rootAddr macosLink) run.rootBytes)
      ctx.entry.mem
      (fun a => false || Link.callStack macosLink (run.entrySp macosLink) ctx.callee.need a)
  /-- the single argument word decodes to `run.rootAddr macosLink` -/
  argsNat :
    [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)].map BitVec.toNat =
      [run.rootAddr macosLink]
  /-- `Lower.callView` represents `ctx.root` at `run.rootAddr macosLink` -/
  callView :
    Lower.callView macosLink.width run.entry.reactorSig Link.reactorConvention [ctx.root]
        [run.rootAddr macosLink]
        (Link.rootView ctx.entry.mem (run.rootAddr macosLink) run.rootBytes) =
      ⟨true, [⟨run.rootAddr macosLink, ctx.bytes.length, true⟩]⟩

/-- Memory view and Core call view for the root slice passed to a reactor callee on `macosLink`. -/
private theorem macos_call_memView {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (ctx : MacosCallAnswerCtx code) : MacosCallMemView ctx := by
  have hrb : run.rootBytes macosLink.width = run.rootBytes := by rw [macosLink_width]
  have hRoot := ctx.fits.root
  rw [hrb] at hRoot
  have hBelow := ctx.fits.below
  have hFrame := ctx.fits.frame
  have hCFits := ctx.calleeOk.reaches.fits
  have hBytesLen : ctx.bytes.length = run.rootBytes :=
    (Core.Ty.encode_roundTrip .w64 run.entry.root ctx.root ctx.bytes ctx.encoded).1
  have hLtRoot : run.rootAddr macosLink < 2 ^ 64 := by
    simp only [Link.HeadlineRun.rootAddr]
    omega
  have hRootNat := macos_ofNat_toNat hLtRoot
  have hSpNat : (run.entrySp macosLink).toNat + macosLink.retBytes = run.rootAddr macosLink := by
    change
      (BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink) -
              BitVec.ofNat macosLink.wordBits 0).toNat +
          0 =
        _
    rw [BitVec.sub_zero, hRootNat, Nat.add_zero]
  let linMem := Link.rootView ctx.entry.mem (run.rootAddr macosLink) run.rootBytes
  have hMemOk {a} (hr : linMem.readable a 1 = true) :
    (run.rootAddr macosLink ≤ a ∧ a < run.rootAddr macosLink + run.rootBytes) ∧
      ctx.entry.mem.writable a 1 = true :=
    let ⟨lo, hi⟩ : run.rootAddr macosLink ≤ a ∧ a < run.rootAddr macosLink + run.rootBytes := by
      simpa [linMem, Link.rootView, Memory.readable, Region.contains] using hr
    ⟨⟨lo, hi⟩, SelTarget.writable_sub ctx.entered.stack (by omega) (by omega)⟩
  refine
    ⟨hSpNat,
      ⟨fun _ _ => rfl, fun a hr =>
        let ⟨⟨_, _⟩, hw⟩ := hMemOk hr
        ⟨Memory.readable_of_writable hw, by
          simp only [Link.callStack, Backend.inRange, hSpNat, Bool.false_or, Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          omega⟩,
        fun a hw => (hMemOk (Memory.readable_of_writable hw)).2⟩,
      by simp [hRootNat], ?_⟩
  rw [macosLink_width]
  exact
    Link.callView_root
      ⟨run.entry.root, ctx.root, ctx.bytes, linMem, run.rootAddr macosLink, ctx.encoded,
        (Link.Memory.readBytes_congr fun _ _ => rfl).trans ctx.held, by
        simp [linMem, Link.rootView, Memory.writable, Region.contains, hBytesLen], by
        change run.rootAddr macosLink + ctx.bytes.length ≤ 2 ^ 64
        omega⟩

/-- Running a reactor callee from its entry state satisfies `MacosCallAnswerOut`. -/
private theorem macos_call_answers {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    (ctx : MacosCallAnswerCtx code) : ∃ steps final, MacosCallAnswerOut ctx steps final := by
  let linMem := Link.rootView ctx.entry.mem (run.rootAddr macosLink) run.rootBytes
  have hv := macos_call_memView ctx
  have hHidFalse : Lower.Convention.hiddenOf macosLink.width run.entry.reactorSig = false := by
    unfold Lower.Convention.hiddenOf
    rw [ctx.calleeOk.conv]
    rfl
  have hEntryOk' :
    macosLink.EntryOk ctx.callee.addr
      (Lower.Convention.hiddenOf macosLink.width run.entry.reactorSig)
      [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)] ctx.ret ctx.callee.need ctx.entry
      (run.entrySp macosLink) := by
    rw [hHidFalse]
    exact ctx.entered.entryOk
  obtain ⟨outcome, steps, hRun⟩ :=
    ctx.calleeOk.realises ctx.entry (run.entrySp macosLink) ctx.ret
      [BitVec.ofNat macosLink.wordBits (run.rootAddr macosLink)] linMem (fun _ => false)
      Link.reactorConvention [ctx.root] ctx.r ctx.entered.code hEntryOk' hv.view ctx.entered.defined
      ctx.calleeOk.conv (by rw [hv.argsNat, hv.callView]) ctx.called
  obtain ⟨final, hRepr, hRunTail⟩ := hRun
  obtain ⟨hStepN, hExit, hBounds⟩ := hRunTail
  rw [hv.argsNat, hv.callView] at hRepr
  have hWithin :
    macosLink.SpWithin (run.env macosLink) ctx.entry steps
      (run.rootAddr macosLink - ctx.callee.need) (run.rootAddr macosLink) := by
    rw [← hv.spNat]
    exact hBounds.1
  exact
    ⟨steps, final, hStepN, hBounds.2, hWithin,
      macos_callEnds_of_exit
        ⟨final, steps, outcome, hv.spNat, hStepN, hRepr.world, hRepr.finals, hExit⟩⟩

/-- Every `macosLink.stepN` run from a running state appends a valid `StepEvents` list to `world`. -/
private theorem macos_stepN_events {env : macosLink.Env} (adds : macosLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state last : macosLink.State},
      macosLink.exitStatus state = none →
        macosLink.stepN env steps state = some last →
        ∃ events,
          macosLink.world last = macosLink.world state ++ events ∧
            Link.StepEvents events (macosLink.exitStatus last).isSome
  | 0, state, _, running, ran => by
    obtain rfl : state = _ := Option.some.inj ran
    exact
      ⟨[], by simp, by
        simp only [Link.StepEvents, Link.Reactor.cutAtExit]
        rw [running]
        rfl⟩
  | steps + 1, state, last, _, ran => by
    obtain ⟨middle, stepped, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, hEv⟩ := adds _ _ stepped
    obtain ⟨first, grown, cut⟩ := hEv
    cases ended : (middle : MachState).exitStatus with
    | some _ =>
      cases steps with
      | zero =>
        obtain rfl : middle = last := Option.some.inj rest
        exact ⟨first, grown, by simpa [Link.StepEvents, macosTarget, A64.target, ended] using cut⟩
      | succ
        steps =>
        have hNone : macosTarget.step env middle = none := macosStep_ended (by simp [ended])
        change Option.bind (macosTarget.step env middle) (macosTarget.stepN env steps) = _ at rest
        rw [hNone] at rest
        cases rest
    | none =>
      obtain ⟨later, grown', cut'⟩ := macos_stepN_events adds ended rest
      have hCut : Link.Reactor.cutAtExit Backend.linuxExits first = (first, false) := by
        simpa [Link.StepEvents, macosTarget, A64.target, ended] using cut
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩
      unfold Link.StepEvents at cut' ⊢
      rw [Link.cutAtExit_append later hCut, cut']

/-- Proof-only post-call frame state back at `loop` with `root'` encoded at `rootAddr`. -/
private structure MacosReturnedFrame {run : Link.HeadlineRun}
    (code : Link.ReactorCode macosLink run) (loop : BitVec 64) (root' : Core.Val) (world' : World)
    (last : MachState) : Prop where
  /-- `last` stays inside the reactor frame -/
  inFrame : code.InFrame last
  /-- `last.pc` equals `loop` -/
  atLoop : macosLink.pc last = loop
  /-- `last.world` equals `world'` -/
  atWorld : macosLink.world last = world'
  /-- `root'` is encoded at `rootAddr` in `last.mem` -/
  hasRoot :
    ∃ bytes,
      Core.Ty.encode .w64 run.entry.root root' = some bytes ∧
        (macosLink.mem last).readBytes (run.rootAddr macosLink) bytes.length = bytes

/-- Inputs for re-establishing `code.Match` and `StarN` after a call to `init` or `step`. This is a
mix of data and proof-only evidence. -/
private structure MacosAfterCallCtx {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (loop : BitVec 64) where
  /-- step-event property for `run.env macosLink` -/
  adds : macosLink.StepsAddEvent (run.env macosLink)
  /-- machine state before the reactor transition -/
  state : macosLink.State
  /-- machine state after the reactor transition -/
  last : macosLink.State
  /-- number of machine steps taken -/
  steps : Nat
  /-- new Core root value -/
  root' : Core.Val
  /-- world before the transition -/
  world : World
  /-- world produced by the source callee -/
  world' : World
  /-- `state` reaches `last` in `steps` steps -/
  ran : macosLink.stepN (run.env macosLink) steps state = some last
  /-- `state` is running -/
  running : macosLink.exitStatus state = none
  /-- `state` has world `world` -/
  atWorld : macosLink.world state = world
  /-- `last` either returned cleanly to `loop` with `root'` encoded or exited early -/
  ends :
    MacosReturnedFrame code loop root' world' last ∨
      ((macosLink.exitStatus last).isSome = true ∧ macosLink.world last <+: world')
  /-- `last`'s stack pointer stays within `[code.lowest, stackTop]` -/
  lastIn : macosLink.SpIn code.lowest run.config.stackTop last

/-- A multi-step reactor transition satisfying `MacosAfterCallCtx` produces a `StarN` step matching
the post-call reactor state. -/
private theorem macos_after_call {run : Link.HeadlineRun} {code : Link.ReactorCode macosLink run}
    {loop : BitVec 64} (ctx : MacosAfterCallCtx code loop) :
    (run.machine macosLink).StarN ctx.steps ctx.state
        (Link.Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).1 ctx.last ∧
      code.Match loop
        (if
            (Link.Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).2 =
              true then
          .ended
            (ctx.world ++
              (Link.Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length)).1)
        else .running ctx.root' ctx.world')
        ctx.last := by
  obtain ⟨events, grown, cut⟩ := macos_stepN_events ctx.adds ctx.running ctx.ran
  obtain ⟨events', grown', star⟩ := Link.starN_of_stepN ctx.adds ctx.ran
  obtain rfl : events' = events := List.append_cancel_left (grown'.symm.trans grown)
  rw [ctx.atWorld] at grown
  rcases ctx.ends with ret | ⟨ended, others, othersEq⟩
  · have hRunLast : (macosLink.exitStatus ctx.last).isSome = false := by
      rw [ret.inFrame.running]
      rfl
    have hCut :
      Link.Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length) =
        (events', false) := by
      rw [← ret.atWorld, grown, List.drop_left]
      rw [hRunLast] at cut
      exact cut
    rw [hCut]
    exact ⟨star, ret.inFrame, ret.atLoop, ret.atWorld, ret.hasRoot⟩
  · have hCut :
      Link.Reactor.cutAtExit Backend.linuxExits (ctx.world'.drop ctx.world.length) =
        (events', true) := by
      rw [← othersEq, grown, List.append_assoc, List.drop_left]
      exact Link.cutAtExit_ended_append others (by rw [cut, ended])
    rw [hCut]
    exact ⟨star, ended, grown, ctx.lastIn⟩

/-- Step counts for the preamble, callee, and epilogue of one reactor transition. This is data. -/
private structure MacosStepCounts where
  /-- preamble steps before entering the callee -/
  pre : Nat
  /-- steps taken inside the callee -/
  call : Nat
  /-- epilogue steps after the callee returns -/
  post : Nat
  /-- reactor stub budget covering `pre + post` -/
  stubSteps : Nat
  /-- overall step bound from `run.built.stepBound` -/
  bound : Nat

/-- Bundled inputs for bounding total reactor-transition steps by `run.built.stepBound`. This is a
mix of data and proof-only evidence. -/
private structure MacosStepBoundReq (run : Link.HeadlineRun) where
  /-- step counts for preamble, callee, epilogue, stub budget, and overall bound -/
  c : MacosStepCounts
  /-- placement containing the callee -/
  placement : Backend.Placement
  /-- callee being bounded -/
  callee : Link.Callee
  /-- entry code evidence tying `callee` to `run.built.stepBound` -/
  entryCode : Link.EntryCode macosLink run placement c.stubSteps callee
  /-- `run.built.stepBound` equals `some c.bound` -/
  hasBound : run.built.stepBound = some c.bound
  /-- `c.call` respects any declared `callee.cost` -/
  cost2 : ∀ k, callee.cost = some k → c.call ≤ k
  /-- preamble and epilogue steps fit within `c.stubSteps` -/
  fewer : c.pre + c.post ≤ c.stubSteps

/-- Combining stub steps and callee steps stays within `req.c.bound`. -/
private theorem macos_stepBound_le {run : Link.HeadlineRun} (req : MacosStepBoundReq run) :
    req.c.pre + req.c.call + req.c.post ≤ req.c.bound := by
  obtain ⟨k, costIs, fits⟩ := req.entryCode.steps req.c.bound req.hasBound
  have := req.cost2 k costIs
  have := req.fewer
  omega

/-- Bundled inputs for answering a source reactor transition on `macosLink`. This is a mix of data
and proof-only evidence. -/
private structure MacosAnswerSite where
  /-- headline run being verified -/
  run : Link.HeadlineRun
  /-- headline assumptions for `run` -/
  assumptions : Link.HeadlineRun.Assumptions A64.macos run
  /-- step-event property for `run.env macosLink` -/
  adds : macosLink.StepsAddEvent (run.env macosLink)
  /-- verified reactor code for `run` -/
  code : Link.ReactorCode macosLink run
  /-- source reactor state before the step -/
  source : Link.Reactor.State
  /-- source reactor state after the step -/
  next : Link.Reactor.State
  /-- machine state before the step -/
  state : macosLink.State
  /-- events emitted by the source step -/
  events : List Event
  /-- `state` matches `source` -/
  matched : code.Match (macosLoopAddr code) source state
  /-- the source reactor steps from `source` to `next` emitting `events` -/
  stepped :
    Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
      some { events, next }

/-- Proof-only outcome of one forward-simulation step answering a source reactor transition on
`macosLink`. -/
private structure MacosAnswerOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (next : Link.Reactor.State) (state : macosLink.State) (events : List Event) (steps : Nat)
    (state' : MachState) : Prop where
  /-- at least one machine step ran -/
  pos : 0 < steps
  /-- `state` reaches `state'` emitting `events` in `steps` steps -/
  star : (run.machine macosLink).StarN steps state events state'
  /-- `state'` matches the next source reactor state `next` -/
  matched : code.Match (macosLoopAddr code) next state'
  /-- `steps` respects any declared `run.built.stepBound` -/
  stepBound : ∀ bound, run.built.stepBound = some bound → steps ≤ bound
  /-- the stack pointer stays within `[code.lowest, stackTop]` throughout the transition -/
  spWithin : macosLink.SpWithin (run.env macosLink) state steps code.lowest run.config.stackTop

/-- Every `.beforeInit` transition of the source reactor is answered by `macosLink` with
`MacosAnswerOut`. -/
private theorem macos_answers_beforeInit (site : MacosAnswerSite) {root : Core.Val} {world : World}
    (hsrc : site.source = .beforeInit root world) :
    ∃ steps state', MacosAnswerOut site.code site.next site.state site.events steps state' := by
  have fits := macos_stackFits site.assumptions
  have rootBelow : site.run.rootAddr macosLink ≤ site.run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have initLow : site.code.lowest ≤ site.run.rootAddr macosLink - site.code.init.need :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  have matched := site.matched
  have stepped := site.stepped
  rw [hsrc] at matched stepped
  obtain ⟨hState, hWorld, zero⟩ := matched
  obtain ⟨root', world', hTr⟩ :=
    Link.Reactor.call_some
      ⟨Backend.linuxExits, site.run.meaning site.run.oracle, site.run.entry.init, root, world⟩
      stepped
  have called := hTr.1
  have hStepEq := hTr.2
  have hStart := macos_start site.assumptions
  have initOk := macos_callee_ok site.assumptions site.code site.code.initCode
  obtain ⟨steps1, entry, initOut⟩ := macos_initEnters site.assumptions site.code initOk.reaches
  obtain ⟨steps2, final, callOut⟩ :=
    macos_call_answers (code := site.code)
      ⟨site.code.init, macosLoopAddr site.code, entry, ⟨.unit, [root'], world'⟩, fits, initOk, root,
        List.replicate (site.run.rootBytes macosLink.width) 0, initOut.entered, zero, by
        rw [List.length_replicate]
        exact initOut.rootZero, by
        rw [site.code.initCode.meaning, site.code.initSym, initOut.world, hStart.world, ← hWorld]
        exact called⟩
  obtain ⟨star, matched'⟩ :=
    macos_after_call (code := site.code)
      ⟨site.adds, macosLink.start site.run.loaded, final, steps1 + steps2, root', [], world',
        macos_stepN_add initOut.stepN callOut.stepN, hStart.running, hStart.world,
        callOut.ends.imp (fun ret => ⟨ret.inFrame, ret.atRet, ret.atWorld, ret.finals root' rfl⟩)
          id,
        (callOut.spWithin _ _ (Nat.le_refl _) callOut.stepN).widen initLow rootBelow⟩
  rw [hState]
  rw [hWorld] at hStepEq
  have hEvEq : site.events = (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop 0)).1 :=
    congrArg (·.events) hStepEq
  have hNextEq :
    site.next =
      if (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop 0)).2 = true then
        .ended ([] ++ (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop 0)).1)
      else .running root' world' :=
    congrArg (·.next) hStepEq
  rw [hEvEq, hNextEq]
  exact
    ⟨steps1 + steps2, final, Nat.add_pos_left initOut.pos _, star, matched', fun bound hb =>
      macos_stepBound_le
        ⟨⟨steps1, steps2, 0, _, bound⟩, _, _, site.code.initCode, hb, callOut.cost, by
          have := initOut.stepsLe
          omega⟩,
      SelTarget.SpWithin.append
        (initOut.spWithin.widen (Nat.le_trans initLow (Nat.sub_le_sub_left initOk.reaches.room _))
          (Nat.le_refl _))
        ⟨_, initOut.stepN, callOut.spWithin.widen initLow rootBelow⟩⟩

/-- Post-call state for finishing a `.running` reactor transition after `step` returns or exits.
This is a mix of data and proof-only evidence. -/
private structure MacosRunningFinishCtx (site : MacosAnswerSite) where
  /-- stack bounds for `site.run` -/
  fits : Link.StackFits macosLink site.run
  /-- lower stack bound for `step` -/
  stepLow : site.code.lowest ≤ site.run.rootAddr macosLink - site.code.step.need
  /-- upper stack bound at `rootAddr` -/
  rootBelow : site.run.rootAddr macosLink ≤ site.run.config.stackTop
  /-- pre-step world -/
  world : World
  /-- post-step root value -/
  root' : Core.Val
  /-- post-step world -/
  world' : World
  /-- preamble steps taken before entering `step` -/
  steps1 : Nat
  /-- steps taken inside `step` -/
  steps2 : Nat
  /-- machine state on entry to `step` -/
  entry : MachState
  /-- machine state after `step` finishes -/
  final : MachState
  /-- `site.state` is in the reactor frame -/
  frame : site.code.InFrame site.state
  /-- `site.state` has world `world` -/
  atWorld : macosLink.world site.state = world
  /-- preamble steps are positive -/
  pos1 : 0 < steps1
  /-- preamble steps fit inside `reactorSteps.2 - 1` -/
  steps1Le : steps1 + 1 ≤ (A64.reactorSteps site.run.rootBytes).2
  /-- `entry` reaches `final` in `steps2` steps -/
  callStepN : macosLink.stepN (site.run.env macosLink) steps2 entry = some final
  /-- `steps2` respects any declared `step.cost` -/
  callCost : ∀ k, site.code.step.cost = some k → steps2 ≤ k
  /-- `sp` stays inside `[rootAddr - step.need, rootAddr]` during `step` -/
  callSpWithin :
    macosLink.SpWithin (site.run.env macosLink) entry steps2
      (site.run.rootAddr macosLink - site.code.step.need) (site.run.rootAddr macosLink)
  /-- `site.state` reaches `final` in `steps1 + steps2` steps -/
  ran12 : macosLink.stepN (site.run.env macosLink) (steps1 + steps2) site.state = some final
  /-- `sp` stays inside `[code.lowest, stackTop]` through `final` -/
  within12 :
    macosLink.SpWithin (site.run.env macosLink) site.state (steps1 + steps2) site.code.lowest
      site.run.config.stackTop
  /-- `final` either returned cleanly to `macosStepRet` or exited early -/
  ends :
    MacosCallReturned site.code (macosStepRet site.code) ⟨.unit, [root'], world'⟩ final ∨
      ((macosLink.exitStatus final).isSome = true ∧ macosLink.world final <+: world')
  /-- `site.events` matches the cut events of `world'` -/
  evEq : site.events = (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1
  /-- `site.next` matches the cut post-step reactor state -/
  nextEq :
    site.next =
      if (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).2 = true then
        .ended (world ++ (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop world.length)).1)
      else .running root' world'

/-- A `.running` transition finishes with `MacosAnswerOut` after `step` either returns to the loop
branch or exits early. -/
private theorem macos_answers_running_finish {site : MacosAnswerSite}
    (ctx : MacosRunningFinishCtx site) :
    ∃ steps state', MacosAnswerOut site.code site.next site.state site.events steps state' := by
  rw [ctx.evEq, ctx.nextEq]
  rcases ctx.ends with ret | ended
  · obtain ⟨steps3, next3, retOut⟩ :=
      macos_stepReturns site.assumptions site.code ctx.final ret.inFrame ret.atRet
    have next3In : macosLink.SpIn site.code.lowest site.run.config.stackTop next3 :=
      macos_spIn_ofNat retOut.inFrame.sp (Nat.lt_of_le_of_lt ctx.rootBelow ctx.fits.belowBits)
        (Nat.sub_le _ _) ctx.rootBelow
    obtain ⟨star, matched'⟩ :=
      macos_after_call (code := site.code)
        ⟨site.adds, site.state, next3, ctx.steps1 + ctx.steps2 + steps3, ctx.root', ctx.world,
          ctx.world', macos_stepN_add ctx.ran12 retOut.stepN, ctx.frame.running, ctx.atWorld,
          .inl
            ⟨retOut.inFrame, retOut.atLoop, retOut.world.trans ret.atWorld,
              (ret.finals ctx.root' rfl).imp fun _ ⟨enc, h⟩ =>
                ⟨enc, by
                  rw [retOut.mem]
                  exact h⟩⟩,
          next3In⟩
    exact
      ⟨ctx.steps1 + ctx.steps2 + steps3, next3, by
        have := ctx.pos1
        omega, star, matched', fun bound hb =>
        macos_stepBound_le
          ⟨⟨ctx.steps1, ctx.steps2, steps3, _, bound⟩, _, _, site.code.stepCode, hb, ctx.callCost,
            by
            change ctx.steps1 + steps3 ≤ (A64.reactorSteps (site.run.rootBytes macosLink.width)).2
            rw [macosLink_width]
            have := ctx.steps1Le
            have := retOut.stepsLe
            omega⟩,
        SelTarget.SpWithin.append ctx.within12
          ⟨_, ctx.ran12, retOut.spWithin.widen (Nat.sub_le _ _) ctx.rootBelow⟩⟩
  · obtain ⟨star, matched'⟩ :=
      macos_after_call (code := site.code)
        ⟨site.adds, site.state, ctx.final, ctx.steps1 + ctx.steps2, ctx.root', ctx.world,
          ctx.world', ctx.ran12, ctx.frame.running, ctx.atWorld, .inr ended,
          (ctx.callSpWithin _ _ (Nat.le_refl _) ctx.callStepN).widen ctx.stepLow ctx.rootBelow⟩
    exact
      ⟨ctx.steps1 + ctx.steps2, ctx.final, Nat.add_pos_left ctx.pos1 _, star, matched',
        fun bound hb =>
        macos_stepBound_le
          ⟨⟨ctx.steps1, ctx.steps2, 0, _, bound⟩, _, _, site.code.stepCode, hb, ctx.callCost, by
            change ctx.steps1 + 0 ≤ (A64.reactorSteps (site.run.rootBytes macosLink.width)).2
            rw [macosLink_width]
            have := ctx.steps1Le
            omega⟩,
        ctx.within12⟩

/-- Named unpacking of `code.Match (macosLoopAddr code) (.running root world) state`. This is a
mix of data and proof-only evidence. -/
private structure MacosRunningMatch {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (root : Core.Val) (world : World) (state : MachState) where
  /-- `state` lies inside the reactor frame -/
  frame : code.InFrame state
  /-- `state.pc` is at `macosLoopAddr code` -/
  atLoop : macosLink.pc state = macosLoopAddr code
  /-- `state.world` equals `world` -/
  atWorld : macosLink.world state = world
  /-- encoded bytes of `root` -/
  bytes : List UInt8
  /-- `root` encodes to `bytes` -/
  encoded : Core.Ty.encode .w64 run.entry.root root = some bytes
  /-- `state.mem` holds `bytes` at `rootAddr` -/
  held : state.mem.readBytes (run.rootAddr macosLink) bytes.length = bytes

/-- A `code.Match` hypothesis on `.running root world` yields a `MacosRunningMatch` witness. -/
private theorem macos_runningMatch_of {run : Link.HeadlineRun}
    {code : Link.ReactorCode macosLink run} {root : Core.Val} {world : World} {state : MachState}
    (matched : code.Match (macosLoopAddr code) (.running root world) state) :
    Nonempty (MacosRunningMatch code root world state) :=
  have ⟨hFrame, hLoop, hTail⟩ := matched
  have ⟨bytes, encoded, held⟩ := hTail.2
  ⟨⟨hFrame, hLoop, hTail.1, bytes, encoded, held⟩⟩

/-- Every `.running` transition of the source reactor is answered by `macosLink` with
`MacosAnswerOut`. -/
private theorem macos_answers_running (site : MacosAnswerSite) {root : Core.Val} {world : World}
    (hsrc : site.source = .running root world) :
    ∃ steps state', MacosAnswerOut site.code site.next site.state site.events steps state' := by
  have fits := macos_stackFits site.assumptions
  have rootBelow : site.run.rootAddr macosLink ≤ site.run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : site.code.lowest ≤ site.run.rootAddr macosLink - site.code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  have matched := site.matched
  have stepped := site.stepped
  rw [hsrc] at matched stepped
  obtain ⟨rm⟩ := macos_runningMatch_of matched
  obtain ⟨root', world', hTr⟩ :=
    Link.Reactor.call_some
      ⟨Backend.linuxExits, site.run.meaning site.run.oracle, site.run.entry.step, root, world⟩
      stepped
  have stepOk := macos_callee_ok site.assumptions site.code site.code.stepCode
  obtain ⟨steps1, entry, enterOut⟩ :=
    macos_stepEnters site.assumptions site.code stepOk.reaches site.state rm.frame rm.atLoop
  obtain ⟨steps2, final, callOut⟩ :=
    macos_call_answers (code := site.code)
      ⟨site.code.step, macosStepRet site.code, entry, ⟨.unit, [root'], world'⟩, fits, stepOk, root,
        rm.bytes, enterOut.entered, rm.encoded,
        (Link.Memory.readBytes_congr fun i _ => enterOut.memKept _ (Nat.le_add_right _ _)).trans
          rm.held,
        by
        rw [site.code.stepCode.meaning, site.code.stepSym, enterOut.world, rm.atWorld]
        exact hTr.1⟩
  exact
    macos_answers_running_finish (site := site)
      ⟨fits, stepLow, rootBelow, world, root', world', steps1, steps2, entry, final, rm.frame,
        rm.atWorld, enterOut.pos, enterOut.stepsLe, callOut.stepN, callOut.cost, callOut.spWithin,
        macos_stepN_add enterOut.stepN callOut.stepN,
        SelTarget.SpWithin.append
          (enterOut.spWithin.widen
            (Nat.le_trans stepLow (Nat.sub_le_sub_left stepOk.reaches.room _)) rootBelow)
          ⟨_, enterOut.stepN, callOut.spWithin.widen stepLow rootBelow⟩,
        callOut.ends, congrArg (·.events) hTr.2, congrArg (·.next) hTr.2⟩

/-- Every transition of the source reactor is answered by `macosLink` with matching events, stack
bounds, and step bounds. -/
private theorem macos_answers (site : MacosAnswerSite) :
    ∃ steps state', MacosAnswerOut site.code site.next site.state site.events steps state' := by
  cases hsrc : site.source with
  | ended =>
    have hstep := site.stepped
    rw [hsrc] at hstep
    simp [Link.Reactor.transition] at hstep
  | beforeInit _ _ => exact macos_answers_beforeInit site hsrc
  | running _ _ => exact macos_answers_running site hsrc

/-- Every machine state matched to a source reactor state has its stack pointer in
`[code.lowest, stackTop]`. -/
private theorem macos_match_spIn {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions A64.macos run)
    (code : Link.ReactorCode macosLink run) {source : Link.Reactor.State} {state : MachState}
    (matched : code.Match (macosLoopAddr code) source state) :
    macosLink.SpIn code.lowest run.config.stackTop state := by
  have fits := macos_stackFits assumptions
  have rootBelow : run.rootAddr macosLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  cases source with
  | beforeInit _
    _ =>
    have hsp : state.regs .sp = some (BitVec.ofNat 64 run.config.stackTop) := by
      rw [matched.1]
      exact (macos_start assumptions).sp
    exact
      macos_spIn_ofNat hsp fits.belowBits (Nat.le_trans (Nat.sub_le _ _) rootBelow) (Nat.le_refl _)
  | running _ _ =>
    exact
      macos_spIn_ofNat matched.1.sp (Nat.lt_of_le_of_lt rootBelow fits.belowBits) (Nat.sub_le _ _)
        rootBelow
  | ended _ => exact matched.2.2

/-- `macosLink` semantics are deterministic once the environment `(machEnv, imports)` is fixed. -/
private theorem macos_deterministic (env : macosLink.Env) :
    (macosLink.semanticsOn env).Deterministic where
  step h1 h2 := by
    obtain rfl : _ = _ := Option.some.inj (h1.1.symm.trans h2.1)
    exact ⟨List.append_cancel_left (h1.2.symm.trans h2.2), rfl⟩
  haltedNoStep halted step := by
    have hSome : macosStep env.1 env.2 _ = some _ := step.1
    rw [macosStep_ended halted] at hSome
    cases hSome

/-- The macOS machine semantics with C function entries run `macosStep` with `SyscallSpec.linux`
and `cCallMeaning`, matching `macosLink.semanticsOn`. -/
@[expose]
public def macosSemanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  macosLink.semanticsOn ((A64.machEnv oracle loaded).withC entries, loaded.imports)

/-- The headline theorem statement for `arm64-macos` programs that call C mirrors
`Headline.CStatement` for `A64.macos`, `A64.macosToolchain`, and `A64.macosSemanticsC`. -/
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

/-- Any `arm64-macos` run with a verified `ReactorCode` satisfies `Headline.Holds`. -/
private theorem a64_macos_holds (run : HeadlineRun)
    (assumptions : HeadlineRun.Assumptions A64.macos run) (code : ReactorCode A64.macosLink run) :
    Headline.Holds (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) run.sourceStart (A64.macosLink.start run.loaded)
      (fun state => ((A64.macosLink.regs state A64.macosLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  let adds := @A64.macos_stepsAddEvent run.oracle run.loaded run.entries
  let sim :
    Sim.ForwardSim (sourceReactor A64.macos run.meaning run.entry run.oracle)
      (run.machine A64.macosLink) :=
    { Index := Unit
      order := fun _ _ => False
      wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
      Match := fun _ => code.Match (A64.macosLoopAddr code)
      halted := fun matched ⟨_, eq⟩ => by
        rw [eq] at matched
        exact matched.1
      step := fun matched stepped =>
        let ⟨steps, state', out⟩ :=
          A64.macos_answers ⟨run, assumptions, adds, code, _, _, _, _, matched, stepped⟩
        ⟨(), steps, state', out.star, out.matched, Or.inl out.pos⟩ }
  refine
    Compose.holds
      { source := sourceReactor A64.macos run.meaning run.entry run.oracle
        machine := run.machine A64.macosLink
        sourceStart := run.sourceStart
        start := A64.macosLink.start run.loaded
        stackPointer := fun state =>
          ((A64.macosLink.regs state A64.macosLink.sp).map BitVec.toNat).getD 0
        stackTop := run.config.stackTop
        stackBound := run.built.stackBound
        stepBound := run.built.stepBound } ⟨sim, (), ?_, ?_, ?_⟩ (A64.macos_deterministic _)
      assumptions.safe
  · obtain ⟨_, hRoot⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts
    simp only [Reactor.start, hRoot.found, Option.map_some, Option.some.injEq] at starts
    rw [← starts]
    exact ⟨rfl, rfl, hRoot.encoded⟩
  · intro bound hasBound _idx _src _src' _st _ev matched stepped
    obtain ⟨steps, state', out⟩ :=
      A64.macos_answers ⟨run, assumptions, adds, code, _, _, _, _, matched, stepped⟩
    exact ⟨(), steps, state', out.star, out.matched, Or.inl out.pos, out.stepBound bound hasBound⟩
  · intro bound hasBound
    refine
      ⟨fun {_ _ _} matched =>
        code.stackWithin_of_spIn hasBound (A64.macos_match_spIn assumptions code matched),
        fun {s1 s2 s3 s4 s5} matched stepped => ?_⟩
    obtain ⟨steps, state', out⟩ :=
      A64.macos_answers ⟨run, assumptions, adds, code, _, _, _, _, matched, stepped⟩
    exact
      ⟨(), steps, state', out.star, out.matched, Or.inl out.pos, fun k _ reached le star =>
        code.stackWithin_of_spIn hasBound (out.spWithin k reached le (stepN_of_starN star))⟩

/-- Every `arm64-macos` program compiled one module at a time, linked into a Mach-O executable, and
loaded by `ObjectFormat.macho.load` safely simulates the source reactor with matching trace
prefixes, stack bound, and step bound on `A64.macosStep`. -/
public theorem a64_macos_headline : Headline.Statement A64.macos := by
  intro meaning units entry built oracle config loaded sourceStart assumptions
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, [], [], []⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of hAssump rfl rfl rfl
  exact a64_macos_holds run hAssump code

/-- Every `arm64-macos` program compiled one module at a time and linked with C units or C symbols
into a Mach-O executable safely simulates the source reactor on `A64.macosSemanticsC`. -/
public theorem a64_macos_cheadline : A64.macosCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions sites table
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : HeadlineRun.Assumptions A64.macos run := assumptions
  obtain ⟨code⟩ := A64.macos_reactorCode_of_table hAssump sites table
  exact a64_macos_holds run hAssump code

end Millipede.Link.Compose

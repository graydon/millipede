module

public import Millipede.Target.X64.WindowsProofs
public import Millipede.Target.X64.ReactorRun
public import Millipede.Target.X64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Backend.OsProofs
import Millipede.Target.X64.SelOk
import Millipede.Link.Realise

/-!
# Windows target lifting and runtime service stub realisation
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and Windows step laws -/

/-- No loaded PE import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def windowsImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- On any import-free code range `[addr, addr + count)`, `windowsStep` equals `X64.step`. -/
private theorem windowsStep_eq_step {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    {addr count : Nat} (hfree : windowsImportFree loaded.imports addr count = true)
    (hlo : addr ≤ state.rip.toNat) (hhi : state.rip.toNat < addr + count) :
    windowsStep env loaded state = step env state := by
  unfold windowsStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.rip) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]; simp [Backend.inRange, hlo, hhi]
        simp_all
    simp [hnone]

/-- Selection target for `x86_64-windows` whose execution steps via `windowsStep`. -/
@[expose]
public def windowsTarget : Backend.SelTarget :=
  { X64.target with
    Env := MachEnv × Loader.Loaded
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      executable env.1 addr count && windowsImportFree env.2.imports addr count
    cCall := fun env addr => X64.target.cCall env.1 addr
    cHiddenAt := fun env addr => X64.target.cHiddenAt env.1 addr
    step := fun env state => windowsStep env.1 env.2 state }

/-- Any placed code under `windowsTarget` is placed under `X64.target` on an import-free range. -/
private theorem placed_toX64 {env : windowsTarget.Env} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : windowsTarget.Placed env placement instrs asm mem) :
    X64.target.Placed env.1 placement instrs asm mem ∧
      ∃ bytes,
        X64.target.patch placement asm = some bytes ∧
          { base := placement.codeBase, bytes := bytes } ∈ placement.code ∧
          windowsImportFree env.2.imports placement.codeBase bytes.length = true := by
  rcases placed.placed with ⟨bytes, hpatch, hmem⟩
  have hfetch := (placed.codeIn _ hmem).fetchable
  simp only [windowsTarget, Bool.and_eq_true] at hfetch
  exact
    ⟨⟨placed.assembled, placed.aligned, ⟨bytes, hpatch, hmem⟩, fun piece hp =>
        have hcp := placed.codeIn piece hp
        ⟨hcp.bytesAt, (Bool.and_eq_true _ _ |>.mp hcp.fetchable).1, hcp.readOnly, hcp.noWrap⟩⟩,
      bytes, hpatch, hmem, hfetch.2⟩

private theorem enc_pos' {i : MachInstr} {e : List UInt8} (h : encode i = some e) :
    0 < e.length := by
  have hm : ∀ {p op r m e}, 0 < op.length → memForm p op r m = some e → 0 < e.length := by
    intro _ _ _ _ _ h m
    simp only [memForm, Option.map_eq_some_iff] at m
    rcases m with ⟨_, _, rfl⟩
    simp
    omega
  cases i <;> simp only [encode, encodeInstr, encodeMovImm, encodeAluImm] at h <;>
    repeat' (split at h)
  all_goals
    first
    | exact hm (by simp) h
    | ((try cases h); try subst_vars)
  all_goals (try simp [regForm, Prefix.bytes, leBytes, leSigned, leaRelPrefix]; try omega)

private theorem placed_rip_eq_step {env : windowsTarget.Env} {placement : Placement}
    {instrs : List Instr} {asm : AsmOut} {state : MachState} {i : Nat} {instr : Instr}
    (placed : windowsTarget.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some instr) (hnl : ∀ l, instr ≠ .label l)
    (hrip : state.rip = SelTarget.codeAddr placement asm i) :
    windowsStep env.1 env.2 state = step env.1 state := by
  rcases placed_toX64 placed with ⟨_, bytes, hpatch, hmem, hfree⟩
  have hnoWrap := (placed.codeIn _ hmem).noWrap
  dsimp only at hnoWrap
  have hasm : assemble instrs = .ok asm := placed.assembled
  have hlayout := X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm)
  have hok := hlayout.instrOk i instr hget
  unfold AsmOut.instrOk at hok
  have hlt : asm.offsets.getD i 0 < bytes.length := by
    cases instr with
    | label l => exact absurd rfl (hnl l)
    | _ =>
      dsimp only at hok
      (split at hok <;> try cases hok); (split at hok <;> try cases hok)
      rename_i enc henc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      have := enc_pos' henc
      have := (List.getElem?_eq_some_iff.mp hget).1
      have := hlayout.le_length (i + 1) (by omega)
      have :=
        (patched_keeps hlayout hpatch asm.bytes.length fun _ hr => .inr (hlayout.reloc_fit _ hr)).1
      omega
  have hnw : placement.codeBase + bytes.length < 2 ^ 64 := hnoWrap
  have hlt : asm.offsets.getD i 0 < bytes.length := by omega
  have hripNat : state.rip.toNat = placement.codeBase + asm.offsets.getD i 0 := by
    rw [hrip, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact
    windowsStep_eq_step hfree
      (by
        rw [hripNat]; omega)
      (by
        rw [hripNat]; omega)

public theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    windowsTarget.labelIndex instrs l = X64.target.labelIndex instrs l := by
  simp only [SelTarget.labelIndex]; congr 1; funext instr; cases instr <;> rfl

private theorem stepCode_map (instrs : List Instr) (pc : Nat) (state : MachState) :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
        (windowsTarget.stepCode instrs pc state) =
      X64.target.stepCode instrs pc state := by
  have optJ :
    ∀ {o₁ o₂ : Option Nat},
      o₁ = o₂ →
        Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
            (o₁.map fun pc => ({ pc := pc, state := state } : windowsTarget.CodeStep)) =
          o₂.map fun pc => ({ pc := pc, state := state } : X64.target.CodeStep) :=
    fun h => by
    subst h; cases ‹Option Nat› <;> rfl
  have optS :
    ∀ {o : Option MachState},
      Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
          (o.map fun next => ({ pc := pc + 1, state := next } : windowsTarget.CodeStep)) =
        o.map fun next => ({ pc := pc + 1, state := next } : X64.target.CodeStep) :=
    fun {o} => by cases o <;> rfl
  unfold SelTarget.stepCode
  cases hget : instrs[pc]? with
  | none =>
    erw [hget]; rfl
  | some instr =>
    erw [hget]
    cases instr with
    | jmp l => exact optJ (labelIndex_pt instrs l)
    | jcc cond l =>
      simp only [windowsTarget, X64.target, ctlOf]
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

private theorem stepCode_toX64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : windowsTarget.CodeStep} (h : windowsTarget.stepCode instrs pc state = some next) :
    X64.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map, h]; rfl

private theorem stepCode_ofX64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : X64.target.CodeStep} (h : X64.target.stepCode instrs pc state = some next) :
    windowsTarget.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map] at h
  cases hm : windowsTarget.stepCode instrs pc state <;> simp_all [Option.map]
  cases ‹windowsTarget.CodeStep›; cases next; cases h; rfl

/-- Each assembled instruction of `windowsTarget` runs as `stepCode` in at
  most one `windowsStep`. -/
public theorem windows_codeStep {env : windowsTarget.Env} {placement : Backend.Placement}
    {instrs : List Instr} {asm : Backend.AsmOut} {state : MachState} {pc : Nat}
    {next : windowsTarget.CodeStep}
    (placed : windowsTarget.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hrip : state.rip = SelTarget.codeAddr placement asm pc)
    (hstep : windowsTarget.stepCode instrs pc state = some next) :
    windowsTarget.RunsToIn env state
      (windowsTarget.withPc next.state (SelTarget.codeAddr placement asm next.pc)) 1 := by
  obtain ⟨x64Placed, -, -, -, -⟩ := placed_toX64 placed
  obtain ⟨steps, hle, hran, _⟩ := X64.Sel.codeStep x64Placed hrun hrip (stepCode_toX64 hstep)
  cases steps with
  | zero => exact ⟨0, Nat.zero_le _, hran, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain rfl : k = 0 := by omega
    unfold SelTarget.stepCode at hstep
    split at hstep; · cases hstep
    rename_i instr hget
    by_cases hl : ∃ l, instr = .label l
    · obtain ⟨l, rfl⟩ := hl
      have hStepEq : next = { pc := pc + 1, state := state } := by
        simpa [windowsTarget, X64.target] using (Option.some.inj hstep).symm
      have hasm : assemble instrs = .ok asm := placed.assembled
      have hlayout := X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm)
      have hok := hlayout.instrOk pc (.label l) hget
      simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
      have hSucc : SelTarget.codeAddr placement asm (pc + 1) = state.rip := by
        simp only [SelTarget.codeAddr, hok.1] at *; exact hrip.symm
      refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      rw [hStepEq, hSucc]; exact congrArg some (X64.Sel.laws.withPc_pc state)
    · have hnl : ∀ l, instr ≠ .label l := fun l h => hl ⟨l, h⟩
      refine ⟨1, Nat.le_refl _, ?_, fun m _ hm hreach => ?_⟩
      · simp only [SelTarget.stepN] at hran ⊢
        change Option.bind (windowsStep env.1 env.2 state) some = _
        rw [placed_rip_eq_step placed hget hnl hrip]; exact hran
      · obtain rfl : m = 0 := by omega
        cases hreach; rfl

private theorem memKept_of_systemCall {env : MachEnv} {s t : MachState} {n : Nat}
    {a : List (BitVec 64)} (h : systemCall env s n a = some t) : SelTarget.MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, he, h⟩ := h
  split at h <;> cases h; exact MemKept.of_linuxSyscall he

private theorem memKept_of_kernel32Call {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (h : kernel32Call env handles sym state = some next) :
    SelTarget.MemKept state.mem next.mem := by
  unfold kernel32Call at h
  cases hrsp : state.regs .rsp with
  | none => simp [hrsp, bind] at h
  | some rsp =>
    simp only [hrsp, bind, Option.bind_some] at h
    by_cases hbad : rsp.toNat % 16 ≠ 8 ∨ state.mem.writable (rsp.toNat + 8) 32 = false
    · simp [hbad] at h
    · obtain ⟨halign, hwrit⟩ : rsp.toNat % 16 = 8 ∧ state.mem.writable (rsp.toNat + 8) 32 = true :=
        ⟨Classical.byContradiction fun hn => hbad (.inl hn), by
          cases hb : state.mem.writable (rsp.toNat + 8) 32 <;> simp_all⟩
      simp only [halign, ne_eq, not_true_eq_false, decide_false, hwrit, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨popped, _, back, _, rest⟩ := h
      by_cases h1 : sym = "GetStdHandle"
      · subst h1; simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at rest
        obtain ⟨_, _, _, _, _, _, rfl⟩ := rest; exact SelTarget.MemKept.refl _
      · by_cases h2 : sym = "ReadFile" ∨ sym = "WriteFile"
        · rcases h2 with rfl | rfl <;>
            · simp only [Option.bind_eq_some_iff] at rest
              obtain ⟨_, _, _, _, _, _, l, _, rest'⟩ := rest
              by_cases hl : l ≠ some 0
              · simp at rest'; exact absurd rest'.1 hl
              · simp only [hl, ↓reduceIte, Option.bind_eq_some_iff, pure,
                  Option.some.injEq] at rest'
                obtain ⟨_, _, called, hsys, _, _, counted, hstore, rfl⟩ := rest'
                exact (memKept_of_systemCall hsys).trans (MemKept.of_storeAt hstore).1
        · by_cases h3 : sym = "ExitProcess"
          · subst h3; simp only [Option.bind_eq_some_iff] at rest
            obtain ⟨_, _, hsys⟩ := rest; exact memKept_of_systemCall hsys
          · have hne :
              sym ≠ "GetStdHandle" ∧ sym ≠ "ReadFile" ∧ sym ≠ "WriteFile" ∧ sym ≠ "ExitProcess" :=
              ⟨h1, fun h => h2 (.inl h), fun h => h2 (.inr h), h3⟩
            simp [hne.2.1, hne.2.2.1] at rest

/-- Machine laws for `windowsTarget`, lifted directly from `X64.Sel.laws`. -/
public theorem windows_laws : windowsTarget.Laws where
  pc_withPc := X64.Sel.laws.pc_withPc
  regs_withPc := X64.Sel.laws.regs_withPc
  mem_withPc := X64.Sel.laws.mem_withPc
  undef_withPc := X64.Sel.laws.undef_withPc
  world_withPc := X64.Sel.laws.world_withPc
  exitStatus_withPc := X64.Sel.laws.exitStatus_withPc
  withPc_withPc := X64.Sel.laws.withPc_withPc
  withPc_pc := X64.Sel.laws.withPc_pc
  wordBits_kit := X64.Sel.laws.wordBits_kit
  wordBits_eq := X64.Sel.laws.wordBits_eq
  frameConv_wordBytes := X64.Sel.laws.frameConv_wordBytes
  exec_withPc := X64.Sel.laws.exec_withPc
  retAt_withPc := X64.Sel.laws.retAt_withPc
  trapReady_withPc := X64.Sel.laws.trapReady_withPc
  branch_withPc := X64.Sel.laws.branch_withPc
  exec_exitStatus := X64.Sel.laws.exec_exitStatus
  exec_kept := X64.Sel.laws.exec_kept
  step_kept env state next stepped := by
    simp only [windowsTarget, windowsStep] at stepped
    split at stepped; · cases stepped
    split at stepped
    · exact X64.Sel.laws.step_kept env.1 state next stepped
    · exact memKept_of_kernel32Call stepped
  assembledRuns _ _ _ _ _ _ _ placed hrun hrip hstep :=
    have ⟨s, hle, r, sp⟩ := windows_codeStep placed hrun hrip hstep
    ⟨s, Nat.le_trans hle (by decide), r, sp⟩
  offset_zero := X64.Sel.laws.offset_zero
  call_symbol := X64.Sel.laws.call_symbol
  regNum_inj := X64.Sel.laws.regNum_inj
  regNum_lt := X64.Sel.laws.regNum_lt
  sp_reserved := X64.Sel.laws.sp_reserved
  fp_reserved := X64.Sel.laws.fp_reserved
  fp_ne_sp := X64.Sel.laws.fp_ne_sp
  allocatable_ok := X64.Sel.laws.allocatable_ok
  saved_ok := X64.Sel.laws.saved_ok
  argRegs_ok := X64.Sel.laws.argRegs_ok
  results_ok := X64.Sel.laws.results_ok
  saveOrder_ok := X64.Sel.laws.saveOrder_ok
  saveOrder_nodup := X64.Sel.laws.saveOrder_nodup
  argRegs_nodup := X64.Sel.laws.argRegs_nodup
  results_nodup := X64.Sel.laws.results_nodup
  calleeSaved_ok := X64.Sel.laws.calleeSaved_ok
  temp_scratch := X64.Sel.laws.temp_scratch
  resultScratch_scratch := X64.Sel.laws.resultScratch_scratch
  moveScratch_scratch := X64.Sel.laws.moveScratch_scratch
  temp_ne_moveScratch := X64.Sel.laws.temp_ne_moveScratch
  resultScratch_kept := X64.Sel.laws.resultScratch_kept
  frameConv_calleeSaved := X64.Sel.laws.frameConv_calleeSaved
  frameConv_argRegCount := X64.Sel.laws.frameConv_argRegCount
  argRegs_long := X64.Sel.laws.argRegs_long
  frameConv_saves := X64.Sel.laws.frameConv_saves
  frameConv_syscall := X64.Sel.laws.frameConv_syscall
  ctl_label := X64.Sel.laws.ctl_label
  ctl_jmp := X64.Sel.laws.ctl_jmp
  ctl_call := X64.Sel.laws.ctl_call
  ctl_trap := X64.Sel.laws.ctl_trap
  ctl_ret := X64.Sel.laws.ctl_ret

private theorem lift_regWrites {regs s next} (h : X64.target.RegWrites regs s next) :
    windowsTarget.RegWrites regs s next :=
  ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩

private theorem lift_writes {regs words s next} (h : X64.target.Writes regs words s next) :
    windowsTarget.Writes regs words s next :=
  ⟨lift_regWrites h.toRegWrites, h.bytes, h.regions, h.defined⟩

private theorem lift_straight :
    ∀ {code : List Instr} {s next : MachState},
      X64.target.Straight code s next → windowsTarget.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil windowsTarget s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons windowsTarget instr rest s mid final hctl hexec hsp
      (lift_straight hrest)

public theorem lift_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      X64.target.RunsIn low high code s next → windowsTarget.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil windowsTarget _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons windowsTarget _ _ instr rest s mid final hsp hctl hexec
      (lift_runsIn hrest)

private theorem lower_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      windowsTarget.RunsIn low high code s next → X64.target.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil X64.target _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons X64.target _ _ instr rest s mid final hsp hctl hexec (lower_runsIn hrest)

private theorem lift_codeStepsIn :
    ∀ {code : List Instr} {low high steps pc : Nat} {s : MachState} {pc' : Nat} {s' : MachState},
      X64.target.CodeStepsIn code low high steps pc s pc' s' →
        windowsTarget.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl windowsTarget _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step windowsTarget _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_ofX64 hstep) (lift_codeStepsIn hrest)

private theorem locOk_eq : windowsTarget.LocOk = X64.target.LocOk := by
  funext f x; cases x <;> rfl

private theorem operandOk_eq : windowsTarget.OperandOk = X64.target.OperandOk := by
  funext f x; cases x <;> simp [SelTarget.OperandOk, locOk_eq]

private theorem dstOk_eq : windowsTarget.DstOk = X64.target.DstOk := by
  funext s x; cases x <;> rfl

private theorem spotValue_pt s x : windowsTarget.spotValue s x = X64.target.spotValue s x := by
  cases x <;> rfl

private theorem spotValue_eq : windowsTarget.spotValue = X64.target.spotValue :=
  funext fun s => funext (spotValue_pt s)

private theorem srcValue_eq : windowsTarget.srcValue = X64.target.srcValue := by
  funext s x; cases x <;> simp [SelTarget.srcValue, spotValue_eq] <;> rfl

private theorem spotWords_eq : windowsTarget.spotWords = X64.target.spotWords := by
  funext b x; cases x <;> rfl

private theorem spotRegs_pt x : windowsTarget.spotRegs x = X64.target.spotRegs x := by
  cases x <;> rfl

private theorem spotRegs_eq : windowsTarget.spotRegs = X64.target.spotRegs :=
  funext spotRegs_pt

private theorem regOk_eq : windowsTarget.RegOk = X64.target.RegOk := by
  funext ctx pc dst state next r; simp only [SelTarget.RegOk, spotRegs_eq]; rfl

private theorem wordOk_eq : windowsTarget.WordOk = X64.target.WordOk := by
  funext frame base dst w; simp only [SelTarget.WordOk, spotWords_eq]; rfl

private theorem lift_patDone {ctx pc base dst s next}
    (h : X64.target.PatDone ctx pc base dst s next) :
    windowsTarget.PatDone ctx pc base dst s next :=
  let ⟨r, w, hw, hsp, hr, hwd⟩ := h
  ⟨r, w, lift_writes hw, hsp, fun r' hr' => by simpa [regOk_eq] using hr r' hr', fun w' hw' => by
    simpa [wordOk_eq] using hwd w' hw'⟩

private theorem lift_exitOk {entry next sp retAddr need hidden outcome}
    (h : X64.target.ExitOk entry sp retAddr need hidden outcome next) :
    windowsTarget.ExitOk entry sp retAddr need hidden outcome next :=
  ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined, h.readable,
    h.writable⟩

private theorem lift_inBody {b s n} (h : windowsTarget.InBody b s n) : X64.target.InBody b s n :=
  ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩

private theorem placed_step_eq {env : windowsTarget.Env} {pl instrs asm state i instr}
    (hpl : windowsTarget.Placed env pl instrs asm state.mem) (hi : instrs[i]? = some instr)
    (hnl : ∀ l, instr ≠ .label l) (hrip : state.rip = SelTarget.codeAddr pl asm i) :
    X64.target.Placed env.1 pl instrs asm state.mem ∧
      (windowsStep env.1 env.2 state = step env.1 state) :=
  ⟨(placed_toX64 hpl).1, placed_rip_eq_step hpl hi hnl hrip⟩

/-- Instruction-selection pattern correctness for `windowsTarget`,
  lifted from `X64.Sel.patterns`. -/
public theorem windows_patterns : windowsTarget.Patterns where
  moveTo_runs base size state dst src v hin hdst hscr hval := by
    rw [dstOk_eq] at hdst; rw [srcValue_eq] at hval
    obtain ⟨n, hst, hv, r, hw, hr⟩ :=
      X64.Sel.patterns.moveTo_runs base size state dst src v (lift_inBody hin) hdst hscr hval
    exact
      ⟨n, lift_straight hst, (spotValue_pt _ _).trans hv, r, spotWords_eq ▸ lift_writes hw,
        spotRegs_eq ▸ hr⟩
  moveTo_noLabels := X64.Sel.patterns.moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds hwb := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hlhs hrhs; rw [srcValue_eq] at hx hy
    obtain ⟨s, n, hle, hs, hsp, hv, hp⟩ :=
      X64.Sel.patterns.bin_runs ctx pc base state dst op lhs rhs x y (lift_inBody hin) hdst hlhs
        hrhs hx hy hkept hneeds hwb
    exact ⟨s, n, hle, lift_codeStepsIn hs, hsp, (spotValue_pt _ _).trans hv, lift_patDone hp⟩
  bin_labels := X64.Sel.patterns.bin_labels
  frameAddr_runs ctx pc base state dst total code hc hin hdst := by
    rw [locOk_eq] at hdst
    obtain ⟨n, hs, hv, hp⟩ :=
      X64.Sel.patterns.frameAddr_runs ctx pc base state dst total code hc (lift_inBody hin) hdst
    exact ⟨n, lift_straight hs, (spotValue_pt _ _).trans hv, lift_patDone hp⟩
  load_runs ctx pc base state dst width addr off code a v hc hin hdst hadr ha hv := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hadr; rw [srcValue_eq] at ha
    obtain ⟨n, hs, hv, hp⟩ :=
      X64.Sel.patterns.load_runs ctx pc base state dst width addr off code a v hc (lift_inBody hin)
        hdst hadr ha hv
    exact ⟨n, lift_straight hs, (spotValue_pt _ _).trans hv, lift_patDone hp⟩
  store_runs ctx base state width addr off src code a v mem hc hin hadr hsrc ha hv hst := by
    rw [operandOk_eq] at hadr hsrc; rw [srcValue_eq] at ha hv
    obtain ⟨n, hs, hm, hd, r, hw, hscr⟩ :=
      X64.Sel.patterns.store_runs ctx base state width addr off src code a v mem hc
        (lift_inBody hin) hadr hsrc ha hv hst
    exact ⟨n, lift_straight hs, hm, hd, r, lift_regWrites hw, hscr⟩
  loadIdx_runs ctx pc base state dst width b i sc off code x y v hc hin hdst hb hi hx hy hv := by
    rw [locOk_eq] at hdst; rw [operandOk_eq] at hb hi; rw [srcValue_eq] at hx hy
    obtain ⟨n, hs, hv, hp⟩ :=
      X64.Sel.patterns.loadIdx_runs ctx pc base state dst width b i sc off code x y v hc
        (lift_inBody hin) hdst hb hi hx hy hv
    exact ⟨n, lift_straight hs, (spotValue_pt _ _).trans hv, lift_patDone hp⟩
  storeIdx_runs ctx base state width b i sc off src code x y v mem hc hin hb hi hsrc hx hy hv hst :=
    by
    rw [operandOk_eq] at hb hi hsrc; rw [srcValue_eq] at hx hy hv
    obtain ⟨n, hs, hm, hd, r, hw, hscr⟩ :=
      X64.Sel.patterns.storeIdx_runs ctx base state width b i sc off src code x y v mem hc
        (lift_inBody hin) hb hi hsrc hx hy hv hst
    exact ⟨n, lift_straight hs, hm, hd, r, lift_regWrites hw, hscr⟩
  idx_noLabels := X64.Sel.patterns.idx_noLabels
  jnz_runs ctx base state loc l v hin hloc hv := by
    rw [locOk_eq] at hloc; rw [spotValue_eq] at hv
    obtain ⟨pre, br, holds, n, heq, hctl, hs, hh, r, hw, hscr⟩ :=
      X64.Sel.patterns.jnz_runs ctx base state loc l v (lift_inBody hin) hloc hv
    exact ⟨pre, br, holds, n, heq, hctl, lift_straight hs, hh, r, lift_writes hw, hscr⟩
  jcmp_runs ctx base state cmp lhs rhs l x y hin hlhs hrhs hx hy := by
    rw [operandOk_eq] at hlhs hrhs; rw [srcValue_eq] at hx hy
    obtain ⟨pre, br, holds, n, heq, hctl, hs, hh, r, hw, hscr⟩ :=
      X64.Sel.patterns.jcmp_runs ctx base state cmp lhs rhs l x y (lift_inBody hin) hlhs hrhs hx hy
    exact ⟨pre, br, holds, n, heq, hctl, lift_straight hs, hh, r, lift_writes hw, hscr⟩
  pieces_noLabels := X64.Sel.patterns.pieces_noLabels
  enter_runs frame state top retAddr hwb hsp hret hlt hst hal hw hdef hkept hsav :=
    have ⟨n, hr, h⟩ :=
      X64.Sel.patterns.enter_runs frame state top retAddr hwb hsp hret hlt hst hal hw hdef hkept
        hsav
    ⟨n, lift_runsIn hr, h⟩
  leave_runs frame entry headed state top retAddr hwb hsp hlt hst hal hw hdef hkept hsav hret hruns hsp' hmem hreg hdef' :=
    have ⟨n, hr, h⟩ :=
      X64.Sel.patterns.leave_runs frame entry headed state top retAddr hwb hsp hlt hst hal hw hdef
        hkept hsav hret (lower_runsIn hruns) hsp' hmem hreg hdef'
    ⟨n, lift_runsIn hr, h⟩
  ret_step env pl instrs asm state i retAddr sp hpl hi hpc hex hret hsp := by
    obtain ⟨x64Pl, hpeq⟩ := placed_step_eq hpl hi (fun _ h => by cases h) hpc
    obtain ⟨n, hs, hr⟩ :=
      X64.Sel.patterns.ret_step env.1 pl instrs asm state i retAddr sp x64Pl hi hpc hex hret hsp
    exact ⟨n, (hpeq ▸ hs : windowsStep env.1 env.2 state = some n), hr⟩
  call_step env pl instrs asm state i sym tgt sp hpl hi hpc hex hsym hc hsp hal hr hw hdef := by
    obtain ⟨x64Pl, hpeq⟩ := placed_step_eq hpl hi (fun _ h => by cases h) hpc
    obtain ⟨n, hs, hr⟩ :=
      X64.Sel.patterns.call_step env.1 pl instrs asm state i sym tgt sp x64Pl hi hpc hex hsym hc hsp
        hal hr hw hdef
    exact ⟨n, (hpeq ▸ hs : windowsStep env.1 env.2 state = some n), hr⟩
  ccall_step env pl instrs asm state i sym tgt sp m args lm hid out hpl hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept hargs hview hm :=
    by
    obtain ⟨x64Pl, hpeq⟩ := placed_step_eq hpl hi (fun _ h => by cases h) hpc
    obtain ⟨n, hs, hx⟩ :=
      X64.Sel.patterns.ccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out x64Pl hi
        hpc hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩ hview hm
    exact ⟨n, (hpeq ▸ hs : windowsStep env.1 env.2 state = some n), lift_exitOk hx⟩
  hccall_step env pl instrs asm state i sym tgt sp m args lm hid out hha hpl hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept hargs hview hm :=
    by
    obtain ⟨x64Pl, hpeq⟩ := placed_step_eq hpl hi (fun _ h => by cases h) hpc
    obtain ⟨n, hs, hx⟩ :=
      X64.Sel.patterns.hccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out hha
        x64Pl hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩
        hview hm
    exact ⟨n, (hpeq ▸ hs : windowsStep env.1 env.2 state = some n), lift_exitOk hx⟩
  setup_runs ctx base state args code vals hwb hc hin hargs hvals := by
    rw [srcValue_eq] at hvals; simp only [operandOk_eq] at hargs
    obtain ⟨n, hs, ht, r, hw, hr⟩ :=
      X64.Sel.patterns.setup_runs ctx base state args code vals hwb hc (lift_inBody hin) hargs hvals
    exact ⟨n, lift_straight hs, ht, r, lift_writes hw, hr⟩
  trap_step env pl instrs asm state i vals out hpl hi hpc hex htrap hdef hperf := by
    obtain ⟨x64Pl, hpeq⟩ := placed_step_eq hpl hi (fun _ h => by cases h) hpc
    obtain ⟨n, hs, hsp, hw, he, hne⟩ :=
      X64.Sel.patterns.trap_step env.1 pl instrs asm state i vals out x64Pl hi hpc hex htrap hdef
        hperf
    refine ⟨n, (hpeq ▸ hs : windowsStep env.1 env.2 state = some n), hsp, hw, he, fun hf => ?_⟩
    obtain ⟨hx, hpc', final, hst, hrest⟩ := hne hf;
    exact ⟨hx, hpc', final, lift_straight hst, hrest⟩

/-- Instruction selection correctness within a step bound on `windowsTarget`. -/
public theorem windows_select_within : windowsTarget.SelectCorrectWithin :=
  Backend.select_correct_within windowsTarget windows_laws windows_patterns

/-! ## Events and runtime service stub realisation -/

/-- Every step of `windowsStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
public theorem windowsStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {loaded : Loader.Loaded} {state next : MachState}
    (stepped : windowsStep env loaded state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold windowsStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := X64.step_events stepped; rw [hrun] at h; exact h
    · rename_i imp _
      refine ⟨rfl, ?_⟩
      unfold kernel32Call at stepped
      cases hrsp : state.regs .rsp with
      | none => simp [hrsp, bind] at stepped
      | some rsp =>
        simp only [hrsp, bind, Option.bind_some] at stepped
        by_cases hbad : rsp.toNat % 16 ≠ 8 ∨ state.mem.writable (rsp.toNat + 8) 32 = false
        · simp [hbad] at stepped
        · obtain ⟨halign, hwrit⟩ :
            rsp.toNat % 16 = 8 ∧ state.mem.writable (rsp.toNat + 8) 32 = true :=
            ⟨Classical.byContradiction fun hn => hbad (.inl hn), by
              cases hb : state.mem.writable (rsp.toNat + 8) 32 <;> simp_all⟩
          simp only [halign, ne_eq, not_true_eq_false, decide_false, hwrit, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at stepped
          obtain ⟨popped, _, back, _, rest⟩ := stepped
          have sysEvents :
            ∀ {n args called},
              n < 2 ^ 64 →
                systemCall env state n args = some called →
                ∃ event,
                  called.world = state.world ++ [event] ∧
                    event.call.name = .syscall n ∧
                    called.exitStatus.isSome = linuxSyscallExits n := by
            intro n args called hn64 hsys
            simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at hsys
            obtain ⟨effect, heff, hsys'⟩ := hsys
            have hmem : called.world = effect.world ∧ called.exitStatus = effect.exitStatus := by
              by_cases hdef : effect.buffers.definedIn effect.args state = true
              · simp only [hdef, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hsys'
                cases hbuf : effect.buffers.output <;> simp only [hbuf] at hsys' <;> cases hsys' <;>
                  exact ⟨rfl, rfl⟩
              · simp [hdef] at hsys'
            simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at heff
            obtain ⟨num, hnum, _, _, _, _, outcome, hperf, _, _, hEffEq⟩ := heff
            have hnumEq : num = BitVec.ofNat 64 n := by simpa using hnum.symm
            obtain ⟨-, _, _, _, call, heq, -, hworld, hname⟩ := SelTarget.perform_shape (hs ▸ hperf)
            obtain ⟨rfl, -⟩ := List.cons.inj heq
            refine
              ⟨call,
                hmem.1.trans
                  (by
                    rw [← hEffEq]; exact hworld),
                by rw [hname, hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64], ?_⟩
            rw [hmem.2, ← hEffEq]
            cases hEx : linuxSyscallExits n <;>
              simp [hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hEx]
          generalize imp.symbol = sym at rest
          by_cases h1 : sym = "GetStdHandle"
          · subst h1; simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at rest
            obtain ⟨_, _, _, _, _, _, rfl⟩ := rest
            exact
              ⟨[], by simp [MachState.setReg, MachState.forgetRegs], by
                simp [Link.StepEvents, Link.Reactor.cutAtExit, MachState.setReg,
                  MachState.forgetRegs, hrun]⟩
          · by_cases h2 : sym = "ReadFile" ∨ sym = "WriteFile"
            · rcases h2 with rfl | rfl
              all_goals
                simp only [Option.bind_eq_some_iff] at rest
                obtain ⟨_, _, _, _, _, _, l, _, rest'⟩ := rest
                by_cases hl : l = some 0
                · subst hl
                  simp only [not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff, pure,
                    Option.some.injEq] at rest'
                  obtain ⟨_, _, called, hsys, _, _, counted, hstore, rfl⟩ := rest'
                  obtain ⟨ev, hw, hn, hex⟩ := sysEvents (by decide) hsys
                  have hmk := MemKept.of_storeAt hstore
                  refine ⟨[ev], by simp [MachState.setReg, MachState.forgetRegs, hmk.2.2, hw], ?_⟩
                  have hex' : counted.exitStatus.isSome = false := by
                    rw [hmk.2.1, hex]; simp [linuxSyscallExits]
                  simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hn, hex',
                    MachState.setReg, MachState.forgetRegs, hmk.2.2, hw, linuxSyscallExits]
                · simp only [hl, not_false_eq_true, ↓reduceIte] at rest'; cases rest'
            · by_cases h3 : sym = "ExitProcess"
              · subst h3; simp only [Option.bind_eq_some_iff] at rest; obtain ⟨_, _, hsys⟩ := rest
                obtain ⟨ev, hw, hn, hex⟩ := sysEvents (by decide) hsys
                exact
                  ⟨[ev], hw, by
                    simp only [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hn, hex]
                    split <;> simp_all⟩
              · have hne :
                  sym ≠ "GetStdHandle" ∧
                    sym ≠ "ReadFile" ∧ sym ≠ "WriteFile" ∧ sym ≠ "ExitProcess" :=
                  ⟨h1, fun h => h2 (.inl h), fun h => h2 (.inr h), h3⟩
                simp [hne.2.1, hne.2.2.1] at rest

/-- An ended Windows process takes no step. -/
public theorem windowsStep_ended {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    (halted : state.exitStatus.isSome = true) : windowsStep env loaded state = none := by
  simp [windowsStep, halted]

/-- Map a Windows runtime function name (`__mp_read`, `__mp_write`, `__mp_exit`) to its Linux
syscall number (`0`, `1`, `60`). -/
@[expose]
public def windowsService (sym : String) : Option Nat :=
  ((Os.windows.serviceCalls.getD []).find? (·.2 == sym)).map (·.1)

/-- Runtime call semantics seen on Windows: the three runtime functions resolve to Linux syscalls on
`oracle` when `read`/`write` use standard streams (`fd < 3`) and 32-bit lengths (`len < 2^32`),
while all other symbols defer to `calls`. -/
@[expose]
public def windowsServiceCalls (oracle : Oracle) (calls : CallEnv 64) (sym : String) (world : World)
    (args : List (BitVec 64)) (mem : Memory) : Option (CallOutcome 64) :=
  match windowsService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      if number = 60 ∨ ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 then
        SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 number :: args)
      else none
    else none
  | none => calls sym world args mem

/-- Evidence that a runtime function (`__mp_read`, `__mp_write`, or `__mp_exit`) is placed in
`code` at `placement.codeBase` and its kernel32 calls resolve to `loaded.imports`. -/
public structure RuntimeStubPlaced (loaded : Loader.Loaded) (code : List CodePiece)
    (placement : Placement) (number : Nat) where
  symbol : String
  instrs : List Instr
  asm : AsmOut
  bytes : List UInt8
  service : (Os.windows.serviceCalls.getD []).lookup number = some symbol
  runtimeFn : runtimeFns.lookup symbol = some instrs
  assembled : assemble instrs = .ok asm
  patched : Backend.patchedBytes placement asm = some bytes
  piece : { base := placement.codeBase, bytes := bytes } ∈ code
  thunks :
    ∀ sym addr,
      placement.symbolAddr sym = some addr →
        loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 addr) =
          some { symbol := sym, entry := addr }

private theorem windowsRun_eq_stepN (env : MachEnv) (loaded : Loader.Loaded) :
    ∀ (steps : Nat) (state : MachState),
      windowsRun env loaded steps state = windowsTarget.stepN (env, loaded) steps state
  | 0, _ => rfl
  | steps + 1, state => by
    dsimp only [windowsRun, SelTarget.stepN, windowsTarget]
    cases windowsStep env loaded state with
    | none => rfl
    | some nxt => exact windowsRun_eq_stepN env loaded steps nxt

private theorem callServiceStub_args {env : MachEnv} {number : Nat} {args : List (BitVec 64)}
    {entry : MachState} {sp retAddr : BitVec 64} {linMem : Memory} {hidden : Nat → Bool}
    {need : Nat} {outcome : CallOutcome 64} {codeBase : Nat}
    (hnumSet : number = 0 ∨ number = 1 ∨ number = 60)
    (hbounds :
      (number = 60 ∧ True) ∨
        ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32)
    (hargsPos : 0 < args.length) (hspMin : 128 ≤ sp.toNat) (hneed : 136 ≤ need)
    (hentry : windowsTarget.EntryOk codeBase false args retAddr need entry sp)
    (hview :
      MemView linMem entry.mem
        (fun a => hidden a || inRange (sp.toNat + windowsTarget.retBytes - need) need a))
    (hundef : ∀ a, entry.undef a = false)
    (hcall :
      SyscallSpec.linux.perform env.oracle entry.world linMem (BitVec.ofNat 64 number :: args) =
        some outcome) :
    (entry.regs .rdi).isSome ∧
      (number ≠ 60 →
        (∃ fd, entry.regs .rdi = some fd ∧ fd.toNat < 3) ∧
          ∃ buf len,
            entry.regs .rsi = some buf ∧
              entry.regs .rdx = some len ∧
              len.toNat < 2 ^ 32 ∧
              (number = 0 → entry.mem.writable buf.toNat len.toNat = true) ∧
              (number = 1 →
                entry.mem.readable buf.toNat len.toNat = true ∧
                  !entry.anyUndef buf.toNat len.toNat) ∧
              ∀ rsp,
                entry.regs .rsp = some rsp →
                  0 < len.toNat →
                  buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat) := by
  dsimp only [windowsTarget, X64.target] at entry hentry hview hundef
  have hargRegs := hentry.args.regArgs
  refine
    ⟨by simp [show entry.regs .rdi = some args[0] from hargRegs 0 (by decide) hargsPos], fun hne =>
      ?_⟩
  rcases hbounds with ⟨rfl, _⟩ | ⟨fd, buf, len, rfl, hfd3, hlen32⟩; · exact absurd rfl hne
  have hregRdi : entry.regs .rdi = some fd := hargRegs 0 (by decide) (by simp)
  have h1 := hargRegs 1 (by decide) (by simp)
  have h2 := hargRegs 2 (by decide) (by simp)
  have hbufDef : ¬entry.anyUndef buf.toNat len.toNat = true := by
    simp only [MachState.anyUndef, List.any_eq_true, not_exists, not_and]
    intro i _; rw [hundef]; decide
  have hnum01 : number = 0 ∨ number = 1 :=
    hnumSet.elim Or.inl fun h => h.elim Or.inr (fun h60 => absurd h60 hne)
  have hacc :
    (SyscallSpec.linux.buffers number [fd.toNat, buf.toNat, len.toNat]).accessible
        [fd.toNat, buf.toNat, len.toNat] linMem =
      true := by
    have hp := hcall
    rcases hnum01 with rfl | rfl <;>
      · simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hp
        split at hp
        · rename_i hacc'; exact hacc'
        · cases hp
  have haccBuf :
    (number = 0 → linMem.writable buf.toNat len.toNat = true) ∧
      (number = 1 → linMem.readable buf.toNat len.toNat = true) := by
    constructor <;> intro hn <;> subst hn <;>
      simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
        Buffer.ofSlot, Buffer.addr] using hacc
  have hdisj :
    ∀ rsp,
      entry.regs .rsp = some rsp →
        0 < len.toNat → buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat := by
    intro rsp hrsp hpos
    have hspEq : sp = rsp := Option.some.inj (hentry.spAt.symm.trans hrsp)
    subst hspEq
    exact
      Classical.byContradiction fun hnot => by
        let a := if buf.toNat ≤ sp.toNat - 128 then sp.toNat - 128 else buf.toNat
        have ha1 : buf.toNat ≤ a := by
          dsimp [a]; split <;> omega
        have ha2 : a < buf.toNat + len.toNat := by
          dsimp [a]; split
          · exact Nat.lt_of_not_ge fun h => hnot (.inl h)
          · exact Nat.lt_add_of_pos_right hpos
        have ha3 : sp.toNat - 128 ≤ a := by
          dsimp [a]; split <;> omega
        have ha4 : a < sp.toNat + 8 := by
          dsimp [a]; split
          · have : 128 ≤ (sp : BitVec 64).toNat := hspMin; omega
          · exact Nat.lt_of_not_ge fun h => hnot (.inr h)
        have hlinRead : linMem.readable a 1 = true := by
          rcases hnum01 with rfl | rfl
          · exact
              Memory.readable_of_writable
                (SelTarget.writable_sub (haccBuf.1 rfl) (by omega) (by omega))
          · have hr := haccBuf.2 rfl
            simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
            intro j hj;
            simpa [show a + j = buf.toNat + (a - buf.toNat) by omega] using
              hr (a - buf.toNat) (by omega)
        have hnotHid := (hview.readable a hlinRead).2
        simp only [Bool.or_eq_false_iff, Backend.inRange, Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hnotHid
        change
          hidden a = false ∧
            (¬(sp : BitVec 64).toNat + 8 - need ≤ a ∨
              ¬a < (sp : BitVec 64).toNat + 8 - need + need) at hnotHid
        rcases hnotHid.2 with hlt | hge <;> omega
  refine ⟨⟨fd, hregRdi, hfd3⟩, buf, len, h1, h2, hlen32, fun hn0 => ?_, fun hn1 => ?_, hdisj⟩
  · have hwAcc := haccBuf.1 hn0; simp only [Memory.writable, List.all_eq_true, List.mem_range]
    intro i hi
    have hw1 := hview.writable (buf.toNat + i) (SelTarget.writable_sub hwAcc (by omega) (by omega))
    simp only [Memory.writable, List.all_eq_true, List.mem_range] at hw1
    simpa [Nat.add_zero] using hw1 0 (by omega)
  · have hrAcc := haccBuf.2 hn1
    refine ⟨?_, by simp [hbufDef]⟩
    simp only [Memory.readable, List.all_eq_true, List.mem_range]; intro i hi
    have hread1 : linMem.readable (buf.toNat + i) 1 = true := by
      simp only [Memory.readable, List.all_eq_true, List.mem_range] at hrAcc ⊢
      intro j hj; rw [Nat.add_assoc]; exact hrAcc (i + j) (by omega)
    have hr1 := (hview.readable (buf.toNat + i) hread1).1
    simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr1
    simpa [Nat.add_zero] using hr1 0 (by omega)

private theorem callServiceStub_entered {env : MachEnv} {loaded : Loader.Loaded}
    {code : List CodePiece} {rtPlacement : Placement} {number arity : Nat} {args : List (BitVec 64)}
    (hs : env.syscalls = SyscallSpec.linux)
    (hhandles :
      loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup ∧ ∀ h ∈ loaded.stdHandles, h < 2 ^ 64)
    (himp64 : ∀ imp ∈ loaded.imports, imp.entry < 2 ^ 64)
    (hplaced : RuntimeStubPlaced loaded code rtPlacement number)
    (hnumSet : number = 0 ∨ number = 1 ∨ number = 60)
    (hbounds :
      (number = 60 ∧ True) ∨
        ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32)
    (har : linuxSyscallArity number = some arity) (hlen : args.length = arity) {entry : MachState}
    {sp retAddr : BitVec 64} {linMem : Memory} {hidden : Nat → Bool} {need : Nat}
    {outcome : CallOutcome 64} (hneed : 136 ≤ need)
    (hcodeIn : windowsTarget.CodeIn (env, loaded) entry.mem code)
    (hentry : windowsTarget.EntryOk rtPlacement.codeBase false args retAddr need entry sp)
    (hview :
      MemView linMem entry.mem
        (fun a => hidden a || inRange (sp.toNat + windowsTarget.retBytes - need) need a))
    (hundef : ∀ a, entry.undef a = false)
    (hcall :
      SyscallSpec.linux.perform env.oracle entry.world linMem (BitVec.ofNat 64 number :: args) =
        some outcome) :
    RuntimeCall.Entered ⟨number, { env with cEntries := [] }, loaded, rtPlacement, entry⟩ ∧
      (if number = 60 then [(entry.regs .rdi).getD 0]
        else [(entry.regs .rdi).getD 0, (entry.regs .rsi).getD 0, (entry.regs .rdx).getD 0]) =
        args ∧
      entry.loadAt 8 sp.toNat = some (some retAddr) := by
  dsimp only [windowsTarget, X64.target] at entry hcodeIn hentry hview hundef
  have hcp := hcodeIn _ hplaced.piece
  have hfetch := (Bool.and_eq_true _ _ |>.mp hcp.fetchable)
  have hsp8 : sp.toNat % 16 = 8 := by
    have := hentry.aligned; change (sp.toNat + 8) % 16 = 0 at this; omega
  have hroom := hentry.stackRoom
  change need ≤ sp.toNat ∧ entry.mem.writable (sp.toNat + 8 - need) need = true at hroom
  have hspMin : 128 ≤ sp.toNat := by omega
  have hretAt : entry.loadAt 8 sp.toNat = some (some retAddr) := by
    have hspEq : entry.regs .rsp = some (sp : BitVec 64) := hentry.spAt
    have haddr0 : entry.addr (Sel.slotMem 0) = some sp.toNat := by
      simp [MachState.addr, hspEq, Sel.slotMem]
    have hr := hentry.retAt
    change
      (entry.addr (Sel.slotMem 0)).bind (fun a => (entry.loadAt 8 a).bind id) = some retAddr at hr
    rw [haddr0, Option.bind_some] at hr
    cases hld : entry.loadAt 8 sp.toNat with
    | none => simp [hld] at hr
    | some v =>
      simp [hld] at hr; subst hr; rfl
  have hargRegs := hentry.args.regArgs
  have hargsPos : 0 < args.length := by
    rcases hbounds with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩
    · simp [linuxSyscallArity, linuxBufferSlots] at har; erw [hlen, ← har]; exact Nat.zero_lt_one
    · exact Nat.zero_lt_succ 2
  have hregRdi : entry.regs .rdi = some args[0] := hargRegs 0 (by decide) hargsPos
  have hargsEntered :=
    callServiceStub_args hnumSet hbounds hargsPos hspMin hneed hentry hview hundef hcall
  refine
    ⟨{
        code :=
          ⟨hplaced.symbol, hplaced.instrs, hplaced.asm, hplaced.bytes, hplaced.service,
            hplaced.runtimeFn, hplaced.assembled, hplaced.patched, hcp.bytesAt, hfetch.1, hentry.pc,
            hcp.noWrap, hcp.readOnly, fun off hoff => by
            have hall := List.all_eq_true.mp hfetch.2
            exact
              List.find?_eq_none.mpr fun imp himp heq => by
                have h1 := hall imp himp; have h2 := himp64 imp himp
                have hnw : rtPlacement.codeBase + hplaced.bytes.length < 2 ^ 64 := hcp.noWrap
                have hb := congrArg BitVec.toNat (beq_iff_eq.mp heq)
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
                  Nat.mod_eq_of_lt (by omega : rtPlacement.codeBase + off < 2 ^ 64)] at hb
                simp [Backend.inRange, Nat.mod_eq_of_lt h2] at h1; omega⟩,
        thunks := hplaced.thunks, machine := ⟨hentry.running, rfl, hs⟩,
        stack :=
          ⟨sp, hentry.spAt, hsp8, hspMin, hentry.noWrap,
            SelTarget.writable_sub hroom.2 (by omega) (by omega), retAddr, hretAt⟩,
        args := hargsEntered, saved := hentry.keptDefined, handles := hhandles },
      ?_, hretAt⟩
  rcases hbounds with ⟨rfl, _⟩ | ⟨fd, buf, len, rfl, -⟩
  · simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at har
    rcases args with _ | ⟨a0, _ | _⟩
    · have h0' : ([] : List (BitVec 64)).length = arity := hlen; rw [← har] at h0'; cases h0'
    · simp [hregRdi]
    · have h2' : (a0 :: _ :: _ : List (BitVec 64)).length = arity := hlen
      rw [← har] at h2'; cases h2'
  · have hne : number ≠ 60 :=
      hnumSet.elim (fun h => by omega) fun h =>
        h.elim (fun h => by omega) fun h => by
          exfalso; rw [h] at har; simp [linuxSyscallArity, linuxBufferSlots] at har; simp at hlen
          omega
    obtain ⟨buf', len', h1, h2, -⟩ := (hargsEntered.2 hne).2
    have h0' : entry.regs .rdi = some fd := hargRegs 0 (by decide) (by simp)
    have hbufEq : buf' = buf := Option.some.inj (h1.symm.trans (hargRegs 1 (by decide) (by simp)))
    have hlenEq : len' = len := Option.some.inj (h2.symm.trans (hargRegs 2 (by decide) (by simp)))
    simp [hne, h0', h1, h2, hbufEq, hlenEq]

private theorem callServiceStub_retMem {sp : BitVec 64} {need : Nat} {hidden : Nat → Bool}
    {linMem : Memory} {entry final : MachState} {out' : CallOutcome 64}
    (hview' : MemView linMem out'.mem (fun a => hidden a || inRange (sp.toNat + 8 - need) need a))
    (hneed : 136 ≤ need) (hneedLe : need ≤ sp.toNat)
    (hhid' :
      ∀ a,
        (hidden a || inRange (sp.toNat + windowsTarget.retBytes - need) need a) = true →
          out'.mem.bytes a = entry.mem.bytes a)
    (hmemOut :
      ∀ addr,
        addr < sp.toNat - 128 ∨ sp.toNat ≤ addr → final.mem.bytes addr = out'.mem.bytes addr) :
    ∀ a,
      inRange (sp.toNat + windowsTarget.retBytes - need) need a = false →
        final.mem.bytes a = if hidden a = true then entry.mem.bytes a else linMem.bytes a := by
  intro a ha; have hrb8 : windowsTarget.retBytes = 8 := rfl; rw [hrb8] at ha
  simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
  have hle8 : sp.toNat + 8 - need + need = sp.toNat + 8 :=
    Nat.sub_add_cancel (Nat.le_trans hneedLe (Nat.le_add_right _ 8))
  have ha1 : a < sp.toNat + 8 - need ∨ sp.toNat + 8 ≤ a :=
    ha.elim (fun h1 => Or.inl (Nat.lt_of_not_ge h1)) (fun h2 => Or.inr (hle8 ▸ Nat.le_of_not_lt h2))
  have hm1 := hmemOut a (ha1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  cases hhid : hidden a
  · rw [ite_eq_right Bool.false_ne_true]; refine hm1.trans (hview'.agree a ?_)
    simp only [hhid, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact
      ha1.elim (fun h1 => Or.inl (Nat.not_le_of_gt h1))
        (fun h2 => Or.inr (Nat.not_lt_of_ge (hle8.symm ▸ h2)))
  · rw [ite_eq_left rfl]; exact hm1.trans (hhid' a (by simp [hhid]))

private theorem callServiceStub_retView {env : MachEnv} {number : Nat}
    (horacle :
      ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (env.oracle w c).result < 2 ^ 32)
    (hnumSet : number = 0 ∨ number = 1 ∨ number = 60) (h60 : number ≠ 60) {codeBase : Nat}
    {entry final : MachState} {sp retAddr : BitVec 64} {args : List (BitVec 64)}
    {hidden : Nat → Bool} {need : Nat} {outcome out' : CallOutcome 64} {res' : BitVec 64}
    {call' evR : Event} (hneed : 136 ≤ need)
    (hentry : windowsTarget.EntryOk codeBase false args retAddr need entry sp)
    (hview' :
      MemView outcome.mem out'.mem
        (fun a => hidden a || inRange (sp.toNat + windowsTarget.retBytes - need) need a))
    (hundef : ∀ a, entry.undef a = false) (hretAt : entry.loadAt 8 sp.toNat = some (some retAddr))
    (hperf' :
      SyscallSpec.linux.perform env.oracle entry.world entry.mem (BitVec.ofNat 64 number :: args) =
        some out')
    (hres : out'.results = outcome.results) (hworld : out'.world = outcome.world)
    (hreg' : out'.mem.regions = entry.mem.regions)
    (hhid' :
      ∀ a,
        (hidden a || inRange (sp.toNat + windowsTarget.retBytes - need) need a) = true →
          out'.mem.bytes a = entry.mem.bytes a)
    (hresList : out'.results = [res']) (hworld' : out'.world = entry.world ++ [call'])
    (hname : call'.call.name = .syscall number)
    (hworldR :
      out'.world = entry.world ++ [evR] ∧
        final.world = out'.world ∧ evR.call.name = .syscall number)
    (hregR : final.mem.regions = entry.mem.regions)
    (hmemOut :
      ∀ addr,
        addr < ((entry.regs .rsp).getD 0).toNat - 128 ∨ ((entry.regs .rsp).getD 0).toNat ≤ addr →
          final.mem.bytes addr = out'.mem.bytes addr)
    (hundefAll : number ≠ 60 → (∀ a, entry.undef a = false) → ∀ a, final.undef a = false)
    (hfinR :
      final.exitStatus = none ∧
        entry.loadAt 8 (((entry.regs .rsp).getD 0).toNat) = some (some final.rip) ∧
        final.regs .rsp = (entry.regs .rsp).map (· + 8) ∧
        (evR.answer.result < 2 ^ 32 → final.regs .rax = some (BitVec.ofNat 64 evR.answer.result)) ∧
        ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = entry.regs reg) :
    windowsTarget.ExitOk entry sp retAddr need hidden outcome final := by
  obtain ⟨hfinRun, hfinRip, hfinRsp, hfinRax, hfinSaved⟩ := hfinR
  have hevEq : evR = call' :=
    (List.cons.inj (List.append_cancel_left (hworldR.1.symm.trans hworld'))).1
  have hspAt : entry.regs .rsp = some sp := hentry.spAt
  have hrsp0 : (entry.regs .rsp).getD 0 = sp := by
    rw [hspAt]; rfl
  have hripEq : final.rip = retAddr := by
    change entry.loadAt 8 ((entry.regs .rsp).getD 0).toNat = some (some final.rip) at hfinRip
    rw [hrsp0, hretAt] at hfinRip; cases hfinRip; rfl
  have hnum01 : number = 0 ∨ number = 1 :=
    hnumSet.elim Or.inl fun h => h.elim Or.inr (fun h60' => absurd h60' h60)
  have hperfUnfold := hperf'
  unfold SyscallSpec.perform at hperfUnfold; simp only at hperfUnfold
  split at hperfUnfold
  · simp only [Option.some.injEq] at hperfUnfold
    have hcallShape :
      call'.answer = env.oracle entry.world call'.call ∧
        res' = BitVec.ofNat 64 call'.answer.result := by
      have hw1 := congrArg CallOutcome.world hperfUnfold
      have hr1 := congrArg CallOutcome.results hperfUnfold
      rw [hworld'] at hw1; rw [hresList] at hr1
      rw [← (List.cons.inj (List.append_cancel_left hw1)).1]
      exact ⟨rfl, (List.cons.inj hr1).1.symm⟩
    have hevLt : evR.answer.result < 2 ^ 32 := by
      rw [hevEq, hcallShape.1]
      exact
        horacle entry.world call'.call
          (by
            rw [hname]; rcases hnum01 with rfl | rfl <;> simp)
    have hres0 : outcome.results = [res'] := hres.symm.trans hresList
    rw [hrsp0] at hmemOut
    refine
      { pc := hripEq, running := hfinRun,
        spKept := by
          change final.regs .rsp = some (sp + 8); rw [hfinRsp, hspAt]; rfl,
        kept := fun r hr => hfinSaved r hr,
        results := fun i hi _ => by
          have hlenRes : outcome.results.length = 1 := by
            rw [hres0]; rfl
          have hi1 : i < 1 := hlenRes ▸ hi; obtain rfl : i = 0 := by omega
          change final.regs .rax = some (outcome.results[0]'(by omega))
          simp only [hfinRax hevLt, hres0, hcallShape.2, hevEq]; rfl,
        world := hworldR.2.1.trans hworld,
        mem := callServiceStub_retMem hview' hneed hentry.stackRoom.1 hhid' hmemOut,
        regions := hregR, defined := fun a => hundefAll h60 hundef a,
        readable := fun a ha => by
          have hr1 := hview'.readable a ha
          refine
            ⟨by
              change
                ((List.range 1).all fun i => final.mem.regions.any fun r => r.contains (a + i)) =
                  true;
              rw [hregR, ← hreg']; exact hr1.1, ?_⟩
          cases hh : hidden a <;> simp_all,
        writable := fun a ha => by
          change final.mem.writable a 1 = true; simp only [Memory.writable, hregR, ← hreg']
          exact hview'.writable a ha }
  · cases hperfUnfold

/-- Calling a placed Windows runtime function realises the corresponding Linux syscall within 25
steps on `windowsStep`, provided `oracle` returns 32-bit counts for `read`/`write`, `need ≥ 136`,
and `loaded.stdHandles` are 64-bit. -/
public theorem callServiceStub_realises {env : MachEnv} {loaded : Loader.Loaded}
    (hs : env.syscalls = SyscallSpec.linux)
    (hhandles :
      loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup ∧ ∀ h ∈ loaded.stdHandles, h < 2 ^ 64)
    (himp64 : ∀ imp ∈ loaded.imports, imp.entry < 2 ^ 64)
    (horacle :
      ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (env.oracle w c).result < 2 ^ 32)
    {code : List CodePiece} {rtPlacement : Placement}
    (hnoC :
      ∀ sym addr,
        rtPlacement.symbolAddr sym = some addr →
          env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    {number : Nat}
    (hplaced : RuntimeStubPlaced loaded code rtPlacement number) {calls : CallEnv 64} {need : Nat}
    (hneed : 136 ≤ need) :
    windowsTarget.RealisesWithin (env, loaded) code rtPlacement.codeBase need false (some 30)
      (fun _ _ world args mem outcome =>
        windowsServiceCalls env.oracle calls hplaced.symbol world args mem = some outcome) := by
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentry hview hundef hcall
  dsimp only [windowsTarget, X64.target] at entry hcodeIn hentry hview hundef hcall
  have hnumSet : number = 0 ∨ number = 1 ∨ number = 60 := by
    have h := hplaced.service
    by_cases h0 : number = 0; · exact .inl h0
    by_cases h1 : number = 1; · exact .inr (.inl h1)
    by_cases h60 : number = 60; · exact .inr (.inr h60)
    exfalso; simp only [Os.windows, Option.getD_some] at h
    have : ([(0, "__mp_read"), (1, "__mp_write"), (60, "__mp_exit")].lookup number) = none := by
      simp only [List.lookup, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h60]
    rw [this] at h; cases h
  have hsvcNum : windowsService hplaced.symbol = some number := by
    have h := hplaced.service
    rcases hnumSet with rfl | rfl | rfl <;>
      · have h' : some _ = some hplaced.symbol := h
        rw [← Option.some.inj h']; rfl
  simp only [windowsServiceCalls, hsvcNum] at hcall
  split at hcall
  case isFalse => cases hcall
  case isTrue harity =>
    split at hcall
    case isFalse => cases hcall
    case isTrue hbounds =>
      obtain ⟨arity, har, hlen⟩ := harity
      obtain ⟨out', hperf', hres, hworld, hview', hreg', hhid'⟩ :=
        SelTarget.perform_view hview hcall
      obtain ⟨-, _, _, res', call', heqCall, hresList, hworld', hname⟩ :=
        SelTarget.perform_shape hperf'
      have hbounds' :
        (number = 60 ∧ True) ∨
          ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 := by
        rcases hbounds with rfl | ⟨fd, buf, len, rfl, hfd3, hlen32⟩
        · exact Or.inl ⟨rfl, trivial⟩
        · exact Or.inr ⟨fd, buf, len, rfl, hfd3, hlen32⟩
      obtain ⟨hcallEntered, hargsMatch, hretAt⟩ :=
        callServiceStub_entered hs hhandles himp64 hplaced hnumSet hbounds' har hlen hneed
          hcodeIn hentry hview hundef hcall
      obtain
        ⟨steps, final, outR, evR, hrunR, hsteps30, hspWithin, hsysR, hworldR, hregR, hmemOut, _,
          hundefAll, hfinR⟩ :=
        X64.runtimeCall_realises_c ⟨number, env, loaded, rtPlacement, entry⟩ hcallEntered hnoC
      have hOutEq : outR = out' :=
        Option.some.inj
          (hsysR.symm.trans
            (by
              rw [hargsMatch]; exact hperf'))
      subst hOutEq
      have hstepN : windowsTarget.stepN (env, loaded) steps entry = some final :=
        (windowsRun_eq_stepN env loaded steps entry).symm.trans hrunR
      refine
        ⟨steps, final, hstepN, ?_, ?_, fun _ hb => by
          cases hb; exact hsteps30⟩
      · by_cases h60 : number = 60
        · subst h60; simp only [↓reduceIte] at hfinR
          right; refine ⟨hfinR, ?_, 60, ?_, rfl⟩
          · change final.world <+: outcome.world; rw [hworldR.2.1, ← hworld];
            exact List.prefix_refl _
          · change (final.world.getLast?.map (·.call.name)) = some (.syscall 60)
            rw [hworldR.2.1, hworldR.1]; simp [hworldR.2.2]
        · simp only [h60, ↓reduceIte] at hfinR; left
          have hnum64 : (BitVec.ofNat 64 number).toNat = number := by
            rcases hnumSet with rfl | rfl | rfl <;> decide
          rw [← (List.cons.inj heqCall).1, hnum64] at hname
          exact
            callServiceStub_retView horacle hnumSet h60 hneed hentry hview' hundef hretAt hperf'
              hres hworld hreg' hhid' hresList hworld' hname hworldR hregR hmemOut hundefAll hfinR
      · intro k mid hk hstepMid
        obtain ⟨spMid, hspMid, hlo, hhi⟩ :=
          hspWithin k mid hk ((windowsRun_eq_stepN env loaded k entry).trans hstepMid)
        let sp64 : BitVec 64 := sp
        have hrsp0 : (entry.regs .rsp).getD 0 = sp64 := by
          rw [show entry.regs .rsp = some sp64 from hentry.spAt]; rfl
        rw [hrsp0] at hlo hhi
        have hrb8 : windowsTarget.retBytes = 8 := rfl
        have hneedLe : need ≤ sp64.toNat := hentry.stackRoom.1
        have hsub : sp64.toNat + 8 - need ≤ sp64.toNat - 128 := by omega
        exact
          ⟨spMid, hspMid, by
            rw [hrb8]; exact Nat.le_trans hsub hlo, by
            rw [hrb8]; exact hhi⟩

end Millipede.X64

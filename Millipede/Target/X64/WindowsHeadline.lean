module

public import Millipede.Target.X64.WindowsProgram

/-!
# Headline theorems for `x86_64-windows`

Proves `X64.windowsReactorRun`, `Millipede.Link.Compose.x64_windows_headline`, and
`Millipede.Link.Compose.x64_windows_cheadline` under `X64.WindowsIO`.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Section 5: Windows reactor execution and `x64_windows_headline` -/

/-- Entry address of the reactor loop label in the assembled Windows `_start` stub. -/
private abbrev winLoopAddr {run : Link.HeadlineRun} (code : Link.ReactorCode windowsLink run) :
    BitVec 64 :=
  Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 1)

/-- Return address after calling `step` in the assembled Windows `_start` stub. -/
private abbrev winStepRet {run : Link.HeadlineRun} (code : Link.ReactorCode windowsLink run) :
    BitVec 64 :=
  Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 4)

/-- An explicit `BitVec.ofNat 64 n` stack pointer within bounds establishes `windowsLink.SpIn`. -/
private theorem windows_spIn_ofNat {state : MachState} {low high n : Nat}
    (sp : state.regs .rsp = some (BitVec.ofNat 64 n)) (lt : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : windowsLink.SpIn low high state :=
  ⟨_, sp, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact lo, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact hi⟩

/-- Every plain instruction of `windowsTarget` advances `pc` by one in at most one `windowsStep`. -/
private theorem windows_oneStep : windowsTarget.OneStep :=
  fun env placement instrs asm state pc instr next placed running atPc atInstr isPlain stepped => by
  have stepCode : windowsTarget.stepCode instrs pc state = some ⟨pc + 1, next⟩ := by
    unfold Backend.SelTarget.stepCode
    rw [atInstr]
    have hctl : windowsTarget.ctl instr = .plain := isPlain
    have hexec : execPlain state state.rip instr = some next := stepped
    dsimp only [windowsTarget, target, ctlOf] at hctl ⊢
    rw [hctl, hexec]
    rfl
  exact
    windows_codeStep (s := ⟨env, placement, instrs, asm, state, pc, ⟨pc + 1, next⟩⟩)
      { placed, running, rip := atPc, stepped := stepCode }

/-- `codeIn` for the reactor stub lifts to `windowsTarget.Placed`. -/
private theorem windows_reactor_placed {run : Link.HeadlineRun}
    (code : Link.ReactorCode windowsLink run) {mem : Memory}
    (codeIn : windowsLink.CodeIn (run.env windowsLink) mem code.placement.code) :
    windowsTarget.Placed (run.env windowsLink) code.placement
      (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- Stack layout bounds for a PE-loaded Windows reactor run. This is proof-only evidence. -/
private structure WindowsStackFits (run : Link.HeadlineRun) : Prop where
  /-- the configured stack fits below `run.config.stackTop` -/
  sized : run.config.stackSize ≤ run.config.stackTop
  /-- at least 8 bytes lie below `run.stackLow` -/
  above : 8 ≤ run.stackLow
  /-- `run.config.stackTop` stays within canonical 47-bit user addresses -/
  below : run.config.stackTop ≤ 2 ^ 47
  /-- the root address lies at or above `run.stackLow` -/
  frameFits : run.stackLow ≤ run.rootAddr windowsLink
  /-- the root bytes end at or below `run.config.stackTop` -/
  root : run.rootAddr windowsLink + run.rootBytes ≤ run.config.stackTop

/-- `assumptions.loads` yields `LoadedStackInfo 8`. -/
private theorem pe_stack_info {run : Link.HeadlineRun} (assumptions : run.Assumptions X64.windows) :
    LoadedStackInfo 8 run :=
  loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)

/-- PE stack placement and `code.initCode.fits` yield `WindowsStackFits`. -/
private theorem windows_stackFits {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run) :
    WindowsStackFits run := by
  have sp := pe_stack_info assumptions
  have hsized := sp.sized
  have hlow := sp.low
  have hbelow := sp.below
  have hfits := code.initCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  have hroot : run.rootBytes ≤ reactorStack run.rootBytes + 8 := by
    simp [reactorStack, rootReserve, Backend.roundUp16]
    omega
  refine ⟨hsized, Nat.le_trans (by decide) hlow, hbelow, ?_, ?_⟩ <;>
    ( simp only [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow] at hfits ⊢
      try rw [hrb]
      omega)

/-- Every Windows entry callee satisfies `Link.ReactorCode.Callee.Ok`. -/
private theorem windows_callee_ok {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run)
    {stubSteps : Nat} {callee : Link.Callee}
    (entryCode : Link.EntryCode windowsLink run code.placement stubSteps callee) :
    Link.ReactorCode.Callee.Ok code callee := by
  obtain ⟨_, rc⟩ := Link.linkUnits_root assumptions.links
  have sp := pe_stack_info assumptions
  have hsized := sp.sized
  have hlow := sp.low
  have hfits := entryCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  refine
      ⟨⟨entryCode.placed, entryCode.noC, entryCode.room, ?_, ?_⟩, entryCode.hbits,
        entryCode.realises, rc.conv⟩ <;>
    ( simp only [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow] at hfits ⊢
      try rw [hrb]
      omega)

/-- The Windows reactor root address is 16-byte aligned. -/
private theorem windows_reactor_aligned {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run) :
    run.rootAddr windowsLink % 16 = 0 := by
  have sp := pe_stack_info assumptions
  have hsized := sp.sized
  have hfits := code.initCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  have hMod : reactorStack run.rootBytes % 16 = 0 := by
    simp only [reactorStack, rootReserve, Backend.roundUp16]
    omega
  have hLe : reactorStack run.rootBytes + 8 ≤ run.config.stackTop := by
    simp only [windowsLink] at hfits
    omega
  have hTop : run.config.stackTop % 16 = 8 := by simpa using sp.aligned
  change (run.config.stackTop - (reactorStack run.rootBytes + 8)) % 16 = 0
  omega

/-- The loop label occupies zero bytes, so its address equals the move instruction after it. -/
private theorem windows_reactor_addr_loop {run : Link.HeadlineRun}
    (code : Link.ReactorCode windowsLink run) :
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) =
      Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 2) := by
  have asmLayout :=
    X64.AsmOut.layout_of_holds code.asm _
      (assemble_holds _ _ (by simpa [windowsLink, windowsTarget] using code.assembled))
  have ok :=
    asmLayout.instrOk (loopIndex run.rootBytes + 1) (.label 0)
      (by
        change
          (.aluRI .sub .rsp 8 :: reactorInstrs run.stub :
                List Instr)[loopIndex run.rootBytes + 1]? =
            _
        rw [List.getElem?_cons_succ]
        exact reactorInstrs_tail run.stub 2)
  simp only [X64.AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [Backend.SelTarget.codeAddr, ok.1]

/-- Writing `rdi := rootAddr` and advancing `rip` preserves `code.InFrame`. -/
private theorem windows_enter_frameMid {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {s : ReactorEnterSite windowsLink run code}
    (frame : code.InFrame s.state) :
    code.InFrame
      { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
        rip := Backend.SelTarget.codeAddr code.placement code.asm (s.pc + 2) } := by
  have sp : s.state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) := frame.sp
  refine
    ⟨frame.running, by
      show (s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink))).regs .rsp = _
      simp [MachState.setReg, sp]
      rfl, fun r member => ?_, frame.stack, frame.defined, frame.code⟩
  have member' : r ∈ Reg.rbp :: calleeSaved := member
  have notRdi : r ≠ .rdi := by
    rintro rfl
    exact absurd member' (by decide)
  have kept : (s.state.regs r).isSome := frame.kept r member
  show ((s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink))).regs r).isSome
  simp only [MachState.setReg]
  split
  · exact absurd ‹_› notRdi
  · exact kept

/-- The `mov rdi, rsp` and `call s.callee.sym` pair in the Windows reactor stub enters `s.callee`. -/
private theorem windows_reactor_enter {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) {code : Link.ReactorCode windowsLink run}
    {s : ReactorEnterSite windowsLink run code} (ready : ReactorEnterReady s 1) :
    ∃ (steps : Nat) (entry : MachState), ReactorEnterOut s 1 steps entry := by
  have fits := windows_stackFits assumptions code
  have below := fits.below
  have rootFits := fits.root
  have hFits : Link.StackFits windowsLink run :=
    ⟨fits.sized, fits.above, fits.below, by
      change run.config.stackTop < 2 ^ 64
      omega, fits.frameFits, fits.root⟩
  let mid : MachState :=
    { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
      rip := Backend.SelTarget.codeAddr code.placement code.asm (s.pc + 2) }
  have sp : s.state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) := ready.frame.sp
  have frameMid : code.InFrame mid := windows_enter_frameMid ready.frame
  have spIn :
    ∀ st : MachState,
      st.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) →
        windowsLink.SpIn (run.rootAddr windowsLink - 8) (run.rootAddr windowsLink) st :=
    fun _ held => windows_spIn_ofNat held (by omega) (Nat.sub_le _ _) (Nat.le_refl _)
  have movExec :
    windowsTarget.exec s.state (.movRR .rdi .rsp) =
      some
        { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
          rip := s.state.rip } := by
    change execPlain s.state s.state.rip (.movRR .rdi .rsp) = _
    simp [execPlain, sp]
    rfl
  obtain ⟨first, movOut⟩ :=
    stepWithin_of
      ((windows_oneStep (run.env windowsLink) code.placement _ code.asm s.state (s.pc + 1) _ _
            (windows_reactor_placed code ready.frame.code) ready.frame.running ready.atMove
            (by
              change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[s.pc + 1]? = _
              rw [List.getElem?_cons_succ]
              exact ready.getMove)
            rfl movExec).within
        (spIn _ sp) (spIn _ frameMid.sp))
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters windows_laws windows_patterns code hFits ready.reaches
      (windows_reactor_aligned assumptions code) (by decide) frameMid rfl
      (by
        change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[s.pc + 2]? = _
        rw [List.getElem?_cons_succ]
        exact ready.getCall)
      ⟨.rdi, rfl, by
        show mid.regs .rdi = _
        simp [mid, MachState.setReg]
        rfl⟩
  have hf := movOut.fewer
  refine
    ⟨first + 1, entry, by omega, by omega, ?_, callOut.entered, callOut.world, fun a above =>
      (callOut.memKept a above).trans rfl,
      Backend.SelTarget.SpWithin.append movOut.within movOut.ran callOut.spWithin⟩
  refine (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) first 1 s.state).trans ?_
  rw [movOut.ran, Option.bind_some]
  show
    (windowsTarget.step (run.env windowsLink) mid).bind
        (windowsTarget.stepN (run.env windowsLink) 0) =
      _
  rw [show windowsTarget.step (run.env windowsLink) mid = some entry from callOut.stepped]
  rfl

/-- Initial stack pointer, stack writability, and root address identity at PE entry. This is
proof-only evidence. -/
private structure WindowsStartStack (run : Link.HeadlineRun) : Prop where
  /-- `rsp` starts at `run.config.stackTop` -/
  sp : (startState run.loaded).regs .rsp = some (BitVec.ofNat 64 run.config.stackTop)
  /-- the configured stack region `[run.stackLow, run.config.stackTop)` is writable -/
  writable :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
  /-- `run.rootAddr windowsLink` equals `stackTop - 8 - reactorStack run.rootBytes` -/
  rootEq : run.rootAddr windowsLink = run.config.stackTop - 8 - reactorStack run.rootBytes

/-- PE stack placement and `WindowsStackFits` yield `WindowsStartStack`. -/
private theorem windows_start_stack {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run) :
    WindowsStartStack run := by
  have fits := windows_stackFits assumptions code
  have sp := pe_stack_info assumptions
  have hsized := sp.sized
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  refine ⟨by simp [startState, sp.pointer], ?_, ?_⟩
  · show
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
    exact sp.writable
  · simp only [Link.HeadlineRun.rootAddr, windowsLink, hrb]
    omega

/-- Machine state right after the Windows `_start` stub executes its initial `sub rsp, 8`. -/
private def initAfterSub (run : Link.HeadlineRun) (code : Link.ReactorCode windowsLink run) :
    MachState :=
  { (startState run.loaded).setReg .rsp
      (BitVec.ofNat 64
        (run.config.stackTop -
          8)) with
    rip := Backend.SelTarget.codeAddr code.placement code.asm 1
    flags := (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags }

/-- Outcome of running the Windows `_start` alignment subtract and reactor prologue. This is
proof-only evidence. -/
private structure WindowsPrologueOut (run : Link.HeadlineRun)
    (code : Link.ReactorCode windowsLink run) (subSteps steps1 : Nat) (final : MachState) :
    Prop where
  /-- the initial `sub rsp, 8` takes at most one step -/
  subLe : subSteps ≤ 1
  /-- the prologue takes at most `(prologue run.rootBytes).length` steps -/
  steps1Le : steps1 ≤ (prologue run.rootBytes).length
  /-- `sub rsp, 8` reaches `initAfterSub run code` -/
  ranSub :
    windowsTarget.stepN (run.env windowsLink) subSteps (startState run.loaded) =
      some (initAfterSub run code)
  /-- the prologue reaches `final` positioned at `initIndex run.rootBytes + 1` -/
  ranPrologue :
    windowsTarget.stepN (run.env windowsLink) steps1 (initAfterSub run code) =
      some
        (windowsTarget.withPc final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1)))
  /-- the machine is still running -/
  running : final.exitStatus = none
  /-- `rsp` points at the reserved root base -/
  rsp :
    final.regs .rsp = some (BitVec.ofNat 64 (run.config.stackTop - 8 - reactorStack run.rootBytes))
  /-- callee-saved registers and `rbp` hold defined values -/
  kept : ∀ r ∈ X64.target.keptRegs, (final.regs r).isSome = true
  /-- memory regions are preserved -/
  regions : final.mem.regions = (startState run.loaded).mem.regions
  /-- every byte in `final` is defined -/
  defined : ∀ a, final.undef a = false
  /-- world state is preserved -/
  world : final.world = (startState run.loaded).world
  /-- the root bytes are zeroed -/
  rootZero :
    final.mem.readBytes (run.config.stackTop - 8 - reactorStack run.rootBytes) run.rootBytes =
      List.replicate run.rootBytes 0
  /-- `rsp` stays within bounds during `sub rsp, 8` -/
  withinSub :
    windowsTarget.SpWithin (run.env windowsLink) (startState run.loaded) subSteps
      (run.config.stackTop - 8 - reactorStack run.rootBytes) run.config.stackTop
  /-- `rsp` stays within bounds during the prologue -/
  withinPrologue :
    windowsTarget.SpWithin (run.env windowsLink) (initAfterSub run code) steps1
      (run.config.stackTop - 8 - reactorStack run.rootBytes) (run.config.stackTop - 8)

/-- Outcome of executing the initial `sub rsp, 8` instruction in the Windows `_start` stub. This is
proof-only evidence. -/
private structure WindowsSubStepOut (run : Link.HeadlineRun)
    (code : Link.ReactorCode windowsLink run) (subSteps : Nat) : Prop where
  /-- at most one step is taken -/
  subLe : subSteps ≤ 1
  /-- stepping reaches `initAfterSub run code` -/
  ranSub :
    windowsTarget.stepN (run.env windowsLink) subSteps (startState run.loaded) =
      some (initAfterSub run code)
  /-- `rsp` stays within `[stackTop - 8 - reactorStack, stackTop]` -/
  withinSub :
    windowsTarget.SpWithin (run.env windowsLink) (startState run.loaded) subSteps
      (run.config.stackTop - 8 - reactorStack run.rootBytes) run.config.stackTop

/-- The initial `sub rsp, 8` of the Windows `_start` stub steps to `initAfterSub run code`. -/
private theorem windows_sub_step {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) :
    ∃ subSteps, WindowsSubStepOut run code subSteps := by
  have fits := windows_stackFits assumptions code
  have ss := windows_start_stack assumptions code
  have hbelow := fits.below
  have habove := fits.above
  have hsized := fits.sized
  have top8Lt : run.config.stackTop - 8 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hbelow (by decide))
  have topNat : (BitVec.ofNat 64 run.config.stackTop).toNat = run.config.stackTop := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbelow (by decide))]
  have top8Nat : (BitVec.ofNat 64 (run.config.stackTop - 8)).toNat = run.config.stackTop - 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans top8Lt (by decide))]
  let afterSub0 : MachState :=
    { (startState run.loaded).setReg .rsp (BitVec.ofNat 64 (run.config.stackTop - 8)) with
      flags := (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags }
  have subExec :
    windowsTarget.exec (startState run.loaded) (.aluRI .sub .rsp 8) = some afterSub0 := by
    change execPlain (startState run.loaded) (startState run.loaded).rip (.aluRI .sub .rsp 8) = _
    have hSub :
      (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).value =
        some (BitVec.ofNat 64 (run.config.stackTop - 8)) := by
      simp only [AluOp.eval]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have h8 : (BitVec.ofInt 64 8).toNat = 8 := rfl
      rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr
            (by
              rw [topNat, h8]
              simp only [Link.HeadlineRun.stackLow] at habove
              omega)),
        topNat, top8Nat, h8]
    simp only [execPlain, ss.sp, bind, Option.bind]
    rw [hSub]
    rfl
  obtain ⟨subSteps, subOut⟩ :=
    stepWithin_of
      ((windows_oneStep (run.env windowsLink) code.placement _ code.asm (startState run.loaded) 0
            (.aluRI .sub .rsp 8) _ (windows_reactor_placed code code.codeIn) rfl code.start.symm rfl
            rfl subExec).within
        (low := run.config.stackTop - 8 - reactorStack run.rootBytes) (high := run.config.stackTop)
        (windows_spIn_ofNat ss.sp (by omega) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
          (Nat.le_refl _))
        (windows_spIn_ofNat
          (by
            show (initAfterSub run code).regs .rsp = _
            simp [initAfterSub, MachState.setReg])
          (by omega) (Nat.sub_le _ _) (by omega)))
  exact ⟨subSteps, subOut.fewer, subOut.ran, subOut.within⟩

/-- Step counts and ending machine state produced by `windows_initPrologue`. This is data. -/
private structure WindowsPrologueData where
  /-- steps taken by `sub rsp, 8` -/
  subSteps : Nat
  /-- steps taken by `prologue run.rootBytes` -/
  steps1 : Nat
  /-- machine state after `prologue run.rootBytes` -/
  final : MachState

/-- The Windows `_start` initial `sub rsp, 8` followed by `prologue run.rootBytes` reaches
`WindowsPrologueOut`. -/
private theorem windows_initPrologue {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) :
    ∃ d : WindowsPrologueData, WindowsPrologueOut run code d.subSteps d.steps1 d.final := by
  have fits := windows_stackFits assumptions code
  have ss := windows_start_stack assumptions code
  have hsized := fits.sized
  have habove := fits.above
  have hbelow := fits.below
  have hframe := fits.frameFits
  have hrootEq := ss.rootEq
  obtain ⟨subSteps, hsub⟩ := windows_sub_step assumptions code
  have top8Lt : run.config.stackTop - 8 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hbelow (by decide))
  obtain ⟨final, pro⟩ :=
    prologue_state (s :=
      { start := initAfterSub run code
        top := run.config.stackTop - 8
        low := run.stackLow
        rootBytes := run.rootBytes })
      { rsp := by
          show (initAfterSub run code).regs .rsp = _
          simp [initAfterSub, MachState.setReg]
        below := top8Lt
        frame := by
          dsimp only
          rw [hrootEq] at hframe
          simp only [Link.HeadlineRun.stackLow] at hframe habove ⊢
          omega
        stack :=
          Backend.SelTarget.writable_sub ss.writable
            (by
              dsimp only
              omega)
            (by
              dsimp only
              simp only [Link.HeadlineRun.stackLow] at habove ⊢
              omega)
        defined := fun _ => rfl }
  obtain ⟨steps1, run1⟩ :=
    stepWithin_of
      (Backend.SelTarget.RunsIn.machine_le windows_laws windows_oneStep (env := run.env windowsLink)
        (placement := code.placement) (instrs := .aluRI .sub .rsp 8 :: reactorInstrs run.stub)
        (asm := code.asm) (lift_runsIn pro.ran) (start := 1)
        (fun i hi => by
          change
            (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[1 + i]? =
              some ((prologue run.rootBytes)[i]'hi)
          rw [Nat.add_comm 1 i, List.getElem?_cons_succ]
          have hp := reactorInstrs_pieceAt run.stub i hi
          rw [Nat.zero_add] at hp
          exact hp)
        (windows_reactor_placed code
          (code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ hsub.ranSub)))
        rfl)
  have ran1 := run1.ran
  rw [Nat.add_comm 1 _] at ran1
  exact
    ⟨⟨subSteps, steps1, final⟩, hsub.subLe, run1.fewer, hsub.ranSub, ran1, pro.exitStatus, pro.rsp,
      pro.kept, pro.regions, pro.defined, pro.world, pro.rootZero, hsub.withinSub, run1.within⟩

/-- Outcome of running the Windows `_start` stub from program entry to the entry of `init`. This is
proof-only evidence. -/
private structure WindowsInitEnterOut (run : Link.HeadlineRun)
    (code : Link.ReactorCode windowsLink run) (steps : Nat) (entry : MachState) : Prop where
  /-- at least one step is taken -/
  positive : 0 < steps
  /-- step count fits within `(windowsLink.stubSteps run.rootBytes).1` -/
  fewer : steps ≤ (windowsLink.stubSteps run.rootBytes).1
  /-- stepping `steps` times from `windowsLink.start run.loaded` reaches `entry` -/
  ran : windowsLink.stepN (run.env windowsLink) steps (windowsLink.start run.loaded) = some entry
  /-- `entry` has entered `code.init` with return address `winLoopAddr code` -/
  entered : code.Entered code.init (winLoopAddr code) entry
  /-- world state is preserved -/
  world : windowsLink.world entry = (windowsLink.start run.loaded).world
  /-- the root memory bytes are zeroed -/
  rootZero :
    (windowsLink.mem entry).readBytes (run.rootAddr windowsLink) run.rootBytes =
      List.replicate run.rootBytes 0
  /-- `rsp` stays within `[rootAddr - 8, stackTop]` throughout -/
  within :
    windowsLink.SpWithin (run.env windowsLink) (windowsLink.start run.loaded) steps
      (run.rootAddr windowsLink - 8) run.config.stackTop

/-- The state reached right after `windows_initPrologue` satisfies `code.InFrame`. -/
private theorem windows_initPrologue_inFrame {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {d : WindowsPrologueData} (ss : WindowsStartStack run)
    (pro : WindowsPrologueOut run code d.subSteps d.steps1 d.final) :
    code.InFrame
      (windowsTarget.withPc d.final
        (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) := by
  have ran01 :
    windowsTarget.stepN (run.env windowsLink) (d.subSteps + d.steps1) (startState run.loaded) =
      some
        (windowsTarget.withPc d.final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) :=
    (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) d.subSteps d.steps1 _).trans
      (by
        rw [pro.ranSub]
        exact pro.ranPrologue)
  exact
    ⟨pro.running, by
      rw [ss.rootEq]
      exact pro.rsp, pro.kept, by
      show d.final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
      simpa [Memory.writable, pro.regions, MachState.setReg] using ss.writable, pro.defined,
      code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ ran01)⟩

/-- The Windows `_start` stub runs from `startState` into the entry of `code.init`. -/
private theorem windows_initEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) (reaches : code.CallReaches code.init) :
    ∃ (steps : Nat) (entry : MachState), WindowsInitEnterOut run code steps entry := by
  have ss := windows_start_stack assumptions code
  have rootIs := ss.rootEq
  obtain ⟨d, pro⟩ := windows_initPrologue assumptions code
  have ran01 :
    windowsTarget.stepN (run.env windowsLink) (d.subSteps + d.steps1) (startState run.loaded) =
      some
        (windowsTarget.withPc d.final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) :=
    (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) d.subSteps d.steps1 _).trans
      (by
        rw [pro.ranSub]
        exact pro.ranPrologue)
  obtain ⟨steps2, entry, ent⟩ :=
    windows_reactor_enter assumptions (s := ⟨code.init, _, initIndex run.rootBytes⟩)
      { reaches, frame := windows_initPrologue_inFrame ss pro, atMove := rfl
        getMove := reactorInstrs_tail run.stub 0
        getCall := by
          rw [code.initSym]
          exact reactorInstrs_tail run.stub 1 }
  have hsubLe := pro.subLe
  have hpos := ent.positive
  have hfew2 := ent.fewer
  have hle := Nat.le_trans pro.steps1Le (Nat.le_of_eq (prologue_length run.rootBytes))
  have hwithinSub := pro.withinSub
  have hwithinPro := pro.withinPrologue
  rw [← rootIs] at hwithinSub hwithinPro
  refine
    ⟨d.subSteps + d.steps1 + steps2, entry, by omega, by
      change d.subSteps + d.steps1 + steps2 ≤ (12 + run.rootBytes / 8 + run.rootBytes % 8) + 1
      omega,
      (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) (d.subSteps + d.steps1)
            steps2 _).trans
        (by
          rw [ran01]
          exact ent.ran),
      ent.entered, ent.world.trans pro.world,
      (Link.Memory.readBytes_congr fun i _ => ent.bytes _ (Nat.le_add_right _ _)).trans
        (by
          rw [rootIs]
          exact pro.rootZero),
      Backend.SelTarget.SpWithin.append
        (Backend.SelTarget.SpWithin.append (hwithinSub.widen (Nat.sub_le _ _) (Nat.le_refl _))
          pro.ranSub (hwithinPro.widen (Nat.sub_le _ _) (by omega)))
        ran01
        (ent.within.widen (Nat.le_refl _)
          (by
            rw [rootIs]
            omega))⟩

/-- Outcome of stepping the Windows reactor stub's loop-closing `jmp 0` after `step` returns. This
is proof-only evidence. -/
private structure WindowsStepReturnOut (run : Link.HeadlineRun)
    (code : Link.ReactorCode windowsLink run) (state : MachState) (steps : Nat) (next : MachState) :
    Prop where
  /-- at most one step is taken -/
  fewer : steps ≤ 1
  /-- stepping `steps` times from `state` reaches `next` -/
  ran : windowsLink.stepN (run.env windowsLink) steps state = some next
  /-- `next` stays in `code.InFrame` -/
  inFrame : code.InFrame next
  /-- `rip` points at `winLoopAddr code` -/
  atLoop : windowsLink.pc next = winLoopAddr code
  /-- world state is preserved -/
  world : next.world = state.world
  /-- every byte from `run.rootAddr windowsLink` up is preserved -/
  bytes : ∀ a, run.rootAddr windowsLink ≤ a → next.mem.bytes a = state.mem.bytes a
  /-- `rsp` stays at `run.rootAddr windowsLink` -/
  within :
    windowsLink.SpWithin (run.env windowsLink) state steps (run.rootAddr windowsLink)
      (run.rootAddr windowsLink)

/-- The Windows reactor stub's jump after `step` returns reaches `winLoopAddr code`. -/
private theorem windows_stepReturns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    {code : Link.ReactorCode windowsLink run} {state : MachState} (frame : code.InFrame state)
    (atRet : windowsLink.pc state = winStepRet code) :
    ∃ (steps : Nat) (next : MachState), WindowsStepReturnOut run code state steps next := by
  have fits := windows_stackFits assumptions code
  have below := fits.below
  have root := fits.root
  have jumpAt :
    (.aluRI .sub .rsp 8 :: reactorInstrs run.stub :
          List windowsTarget.Instr)[loopIndex run.rootBytes + 4]? =
      some (.jmp 0) := by
    change
      (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[loopIndex run.rootBytes + 4]? = _
    rw [List.getElem?_cons_succ]
    exact reactorInstrs_tail run.stub 5
  have hlab :
    windowsTarget.labelIndex (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) 0 =
      some (loopIndex run.rootBytes + 1) := by
    have h' : X64.target.labelIndex (reactorInstrs run.stub) 0 = some (loopIndex run.rootBytes) :=
      reactorInstrs_labelIndex run.stub
    refine (labelIndex_pt (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) 0).trans ?_
    simp only [Backend.SelTarget.labelIndex, target] at h' ⊢
    rw [List.findIdx?_cons]
    change
      (if false then some 0 else Option.map (· + 1) (List.findIdx? _ (reactorInstrs run.stub))) = _
    rw [h']
    rfl
  have stepped :
    windowsTarget.stepCode (.aluRI .sub .rsp 8 :: reactorInstrs run.stub)
        (loopIndex run.rootBytes + 4) state =
      some { pc := loopIndex run.rootBytes + 1, state } := by
    have hstep :
      windowsTarget.stepCode (.aluRI .sub .rsp 8 :: reactorInstrs run.stub)
          (loopIndex run.rootBytes + 4) state =
        Option.map (fun target => { pc := target, state := state })
          (windowsTarget.labelIndex (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) 0) := by
      unfold Backend.SelTarget.stepCode
      rw [jumpAt]
      rfl
    rw [hstep, hlab]
    rfl
  have spAt := windows_spIn_ofNat frame.sp (by omega) (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨steps, csOut⟩ :=
    stepWithin_of
      ((windows_codeStep (s :=
            ⟨run.env windowsLink, code.placement, .aluRI .sub .rsp 8 :: reactorInstrs run.stub,
              code.asm, state, loopIndex run.rootBytes + 4,
              { pc := loopIndex run.rootBytes + 1, state }⟩)
            { placed := windows_reactor_placed code frame.code
              running := frame.running
              rip := atRet
              stepped }).within
        spAt spAt)
  exact
    ⟨steps, _, csOut.fewer, csOut.ran,
      ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl,
      fun _ _ => rfl, csOut.within⟩

/-- `windowsLink` semantics are deterministic once the environment pair is fixed. -/
private theorem windows_deterministic (env : windowsLink.Env) :
    (windowsLink.semanticsOn env).Deterministic
    where
  step h1 h2 := by
    obtain rfl : _ = _ := Option.some.inj (h1.1.symm.trans h2.1)
    exact ⟨List.append_cancel_left (h1.2.symm.trans h2.2), rfl⟩
  haltedNoStep halted step := by
    have hNone : windowsStep env.1 env.2 _ = none := windowsStep_ended halted
    have hSome : windowsStep env.1 env.2 _ = some _ := step.1
    rw [hNone] at hSome
    cases hSome

/-- Multi-step event-trace witness connecting `windowsLink.stepN` to `Sim.Semantics.StarN`. This is
proof-only evidence. -/
private structure WindowsStarOut (env : windowsTarget.Env) (steps : Nat)
    (state next : windowsTarget.State) (events : List Event) : Prop where
  /-- `next.world` appends `events` onto `state.world` -/
  world : next.world = state.world ++ events
  /-- `events` obeys `Link.StepEvents` with `next.exitStatus.isSome` -/
  stepEvents : Link.StepEvents events next.exitStatus.isSome
  /-- `windowsLink.semanticsOn env` steps `state` to `next` emitting `events` -/
  star : (windowsLink.semanticsOn env).StarN steps state events next

/-- `windowsLink.stepN` lifts to `Sim.Semantics.StarN` with matching event traces. -/
private theorem windows_stepN_star_events {env : windowsTarget.Env}
    (adds : windowsLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state next : windowsTarget.State},
      state.exitStatus = none →
        windowsLink.stepN env steps state = some next →
        ∃ events, WindowsStarOut env steps state next events
  | 0, _, _, hrun, h => by
    cases h
    exact ⟨[], by simp, by simp [Link.StepEvents, Link.Reactor.cutAtExit, hrun], .refl _⟩
  | n + 1, state, next, hrun, h => by
    simp only [Backend.SelTarget.stepN, Option.bind] at h
    cases hs : windowsTarget.step env state with
    | none =>
      rw [hs] at h
      cases h
    | some mid =>
      rw [hs] at h
      obtain ⟨_, ev1, hstepEv⟩ := adds state mid hs
      have hw1 : mid.world = state.world ++ ev1 := hstepEv.1
      have hse1 := hstepEv.2
      by_cases hex : mid.exitStatus.isSome = true
      · cases n with
        | zero =>
          cases h
          exact
            ⟨ev1, hw1, hse1, by
              simpa using Sim.Semantics.StarN.single (sem := windowsLink.semanticsOn env) ⟨hs, hw1⟩⟩
        | succ _ =>
          have hnone : windowsTarget.step env mid = none := windowsStep_ended hex
          simp [Backend.SelTarget.stepN, hnone] at h
      · have hrun' : mid.exitStatus = none := by cases hm : mid.exitStatus <;> simp_all
        obtain ⟨ev2, out2⟩ := windows_stepN_star_events adds hrun' h
        have hfalse : (windowsLink.exitStatus mid).isSome = false := by
          change mid.exitStatus.isSome = false
          simp [hrun']
        rw [hfalse] at hse1
        exact
          ⟨ev1 ++ ev2, by rw [out2.world, hw1, List.append_assoc], by
            simp only [Link.StepEvents] at hse1
            have hse2 := out2.stepEvents
            simp only [Link.StepEvents] at hse2 ⊢
            rw [Link.cutAtExit_append ev2 hse1, hse2], .step ⟨hs, hw1⟩ out2.star⟩

/-- Parameters describing a reactor call to `init` or `step` on Windows. This is data. -/
private structure WindowsCallSite (run : Link.HeadlineRun)
    (code : Link.ReactorCode windowsLink run) where
  /-- called reactor entry (`init` or `step`) -/
  callee : Link.Callee
  /-- machine state at entry to `callee` -/
  entry : MachState
  /-- return address on the stack -/
  ret : BitVec 64
  /-- current Core root value -/
  root : Core.Val
  /-- encoded bytes of `root` -/
  bytes : List UInt8
  /-- current world event log -/
  world : World
  /-- Core call result returned by `callee.meaning` -/
  result : Core.CallResult

/-- Preconditions for `windows_callRuns`. This is proof-only evidence. -/
private structure WindowsCallReady {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} (s : WindowsCallSite run code) : Prop where
  /-- `s.callee` is verified as a reactor callee -/
  ok : Link.ReactorCode.Callee.Ok code s.callee
  /-- `s.entry` has entered `s.callee` with return address `s.ret` -/
  entered : code.Entered s.callee s.ret s.entry
  /-- `s.entry`'s world equals `s.world` -/
  worldEq : windowsLink.world s.entry = s.world
  /-- `s.bytes` encodes `s.root` -/
  encoded : run.entry.root.encode .w64 s.root = some s.bytes
  /-- `s.entry`'s memory holds `s.bytes` at `run.rootAddr windowsLink` -/
  held : (windowsLink.mem s.entry).readBytes (run.rootAddr windowsLink) s.bytes.length = s.bytes
  /-- `s.callee.meaning` evaluates `[s.root]` to `s.result` -/
  called : s.callee.meaning [s.root] s.world = some s.result

/-- Postconditions when a Windows reactor callee returns normally to `s.ret`. This is proof-only
evidence. -/
private structure WindowsCallReturned {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} (s : WindowsCallSite run code) (final : MachState) :
    Prop where
  /-- `final` stays in `code.InFrame` -/
  inFrame : code.InFrame final
  /-- `rip` equals `s.ret` -/
  pc : windowsLink.pc final = s.ret
  /-- world matches `s.result.world` -/
  world : windowsLink.world final = s.result.world
  /-- the updated root value is encoded in memory at `run.rootAddr windowsLink` -/
  finals :
    ∀ root',
      s.result.finals = [root'] →
        ∃ bytes',
          run.entry.root.encode .w64 root' = some bytes' ∧
            (windowsLink.mem final).readBytes (run.rootAddr windowsLink) bytes'.length = bytes'

/-- Outcome of running a Windows reactor callee from `s.entry` to `final`. This is proof-only
evidence. -/
private structure WindowsCallOut {run : Link.HeadlineRun} {code : Link.ReactorCode windowsLink run}
    (s : WindowsCallSite run code) (steps : Nat) (final : MachState) : Prop where
  /-- stepping `steps` times reaches `final` -/
  ran : windowsLink.stepN (run.env windowsLink) steps s.entry = some final
  /-- step count obeys `s.callee.cost` when present -/
  cost : ∀ bound, s.callee.cost = some bound → steps ≤ bound
  /-- `rsp` stays within `[rootAddr - callee.need, rootAddr]` throughout -/
  within :
    windowsLink.SpWithin (run.env windowsLink) s.entry steps
      (run.rootAddr windowsLink - s.callee.need) (run.rootAddr windowsLink)
  /-- `final` either returned normally or exited early with a prefix of `s.result.world` -/
  outcome :
    WindowsCallReturned s final ∨
      ((windowsLink.exitStatus final).isSome = true ∧ windowsLink.world final <+: s.result.world)

/-- At callee entry, the reactor's root region and machine memory satisfy `windowsLink.MemView`. -/
private theorem windows_rootMemView {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {s : WindowsCallSite run code}
    (fits : WindowsStackFits run) (ready : WindowsCallReady s) :
    (run.entrySp windowsLink).toNat = run.rootAddr windowsLink - 8 ∧
      MemView (Link.rootView (windowsLink.mem s.entry) (run.rootAddr windowsLink) run.rootBytes)
        (windowsLink.mem s.entry)
        (fun a =>
          false || Link.callStack windowsLink (run.entrySp windowsLink) s.callee.need a) := by
  have hlo : 8 ≤ run.stackLow := ready.ok.reaches.above
  have hfits : run.stackLow + s.callee.need ≤ run.rootAddr windowsLink := ready.ok.reaches.fits
  have hroom : 8 ≤ s.callee.need := ready.ok.reaches.room
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := fits.below
  have hroot : run.rootAddr windowsLink + run.rootBytes ≤ run.config.stackTop := fits.root
  have spNat : (run.entrySp windowsLink).toNat = run.rootAddr windowsLink - 8 := by
    simp only [Link.HeadlineRun.entrySp]
    have hlt : run.rootAddr windowsLink < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub_of_le
        (by
          change (BitVec.ofNat 64 8).toNat ≤ (BitVec.ofNat 64 (run.rootAddr windowsLink)).toNat
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (by decide)]
          omega)]
    change (BitVec.ofNat 64 (run.rootAddr windowsLink)).toNat - (BitVec.ofNat 64 8).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide)]
  let linMem := Link.rootView (windowsLink.mem s.entry) (run.rootAddr windowsLink) run.rootBytes
  have memOk :
    ∀ {a},
      linMem.readable a 1 = true →
        (run.rootAddr windowsLink ≤ a ∧ a < run.rootAddr windowsLink + run.rootBytes) ∧
          (windowsLink.mem s.entry).writable a 1 = true :=
    fun {a} hr =>
      let ⟨lo, hi⟩ : run.rootAddr windowsLink ≤ a ∧ a < run.rootAddr windowsLink + run.rootBytes :=
      by simpa [linMem, Link.rootView, Memory.readable, Region.contains] using hr
      ⟨⟨lo, hi⟩, Backend.SelTarget.writable_sub ready.entered.stack (by omega) (by omega)⟩
  refine
    ⟨spNat, fun _ _ => rfl, fun a hr => ?_, fun a hw => (memOk (Memory.readable_of_writable hw)).2⟩
  obtain ⟨⟨_, _⟩, w⟩ := memOk hr
  refine ⟨Memory.readable_of_writable w, ?_⟩
  simp only [Link.callStack, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, spNat]
  rw [show windowsLink.retBytes = 8 from rfl]
  omega

/-- Call outcome, step count, and ending state for `windows_callReturned_of_exitOk`. This is
data. -/
private structure WindowsCallRetOut where
  /-- machine-level call outcome -/
  out : CallOutcome 64
  /-- steps taken by the callee -/
  steps : Nat
  /-- machine state at return -/
  final : MachState

/-- Preconditions converting a normal `windowsLink.ExitOk` into `WindowsCallReturned`. This is
proof-only evidence. -/
private structure WindowsCallRetReady {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} (s : WindowsCallSite run code)
    (r : WindowsCallRetOut) : Prop where
  /-- call preconditions hold -/
  ready : WindowsCallReady s
  /-- entry stack pointer equals `rootAddr - 8` -/
  spNat : (run.entrySp windowsLink).toNat = run.rootAddr windowsLink - 8
  /-- stepping `r.steps` times reaches `r.final` -/
  ran : windowsLink.stepN (run.env windowsLink) r.steps s.entry = some r.final
  /-- `r.out.world` equals `s.result.world` -/
  worldEq : r.out.world = s.result.world
  /-- any final root value in `s.result.finals` is encoded at `run.rootAddr windowsLink` in
  `r.out.mem` -/
  finalsRoot :
    ∀ root',
      s.result.finals = [root'] →
        ∃ bytes',
          run.entry.root.encode .w64 root' = some bytes' ∧
            r.out.mem.readBytes (run.rootAddr windowsLink) bytes'.length = bytes'
  /-- `r.final` satisfies `windowsLink.ExitOk` -/
  returned :
    windowsLink.ExitOk s.entry (run.entrySp windowsLink) s.ret s.callee.need (fun _ => false) r.out
      r.final

/-- A normal `windowsLink.ExitOk` yields `WindowsCallReturned`. -/
private theorem windows_callReturned_of_exitOk {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {s : WindowsCallSite run code} {r : WindowsCallRetOut}
    (retReady : WindowsCallRetReady s r) : WindowsCallReturned s r.final := by
  have hlo : 8 ≤ run.stackLow := retReady.ready.ok.reaches.above
  have hfits : run.stackLow + s.callee.need ≤ run.rootAddr windowsLink :=
    retReady.ready.ok.reaches.fits
  have hroom : 8 ≤ s.callee.need := retReady.ready.ok.reaches.room
  exact
    { inFrame :=
        ⟨retReady.returned.running, by
          have hsp : windowsLink.regs r.final windowsLink.sp = _ := retReady.returned.spKept
          rw [hsp, Link.HeadlineRun.entrySp]
          exact congrArg some (BitVec.sub_add_cancel _ _), fun reg m => by
          have hkept := retReady.returned.kept reg m
          rw [hkept]
          exact retReady.ready.entered.entryOk.keptDefined reg m, by
          have hreg := retReady.returned.regions
          change r.final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
          simp only [Memory.writable]
          change r.final.mem.regions = s.entry.mem.regions at hreg
          rw [hreg]
          exact retReady.ready.entered.stack, retReady.returned.defined,
          retReady.ready.entered.code.of_kept
            (Backend.SelTarget.MemKept.of_stepN windows_laws _ retReady.ran)⟩
      pc := retReady.returned.pc
      world := by
        change windowsTarget.world r.final = s.result.world
        exact retReady.returned.world.trans retReady.worldEq
      finals := fun root' finals => by
        obtain ⟨bytes', encoded', held'⟩ := retReady.finalsRoot root' finals
        exact
          ⟨bytes', encoded',
            (Link.Memory.readBytes_congr fun i hi =>
                  retReady.returned.mem (run.rootAddr windowsLink + i)
                    (by
                      simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                        retReady.spNat]
                      rw [show windowsLink.retBytes = 8 from rfl]
                      omega)).trans
              held'⟩ }

/-- Evaluates `Lower.callView` on the single-pointer reactor argument at `run.rootAddr`. -/
private theorem windows_callView_root {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {s : WindowsCallSite run code}
    (fits : WindowsStackFits run) (ready : WindowsCallReady s) :
    Lower.callView .w64 run.entry.reactorSig Link.reactorConvention [s.root]
        ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat)
        (Link.rootView (windowsLink.mem s.entry) (run.rootAddr windowsLink) run.rootBytes) =
      ⟨true, [⟨run.rootAddr windowsLink, s.bytes.length, true⟩]⟩ := by
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := fits.below
  have hroot : run.rootAddr windowsLink + run.rootBytes ≤ run.config.stackTop := fits.root
  have length : s.bytes.length = run.rootBytes :=
    (Core.Layout.roundTrip .w64 run.entry.root s.root s.bytes ready.encoded).1
  have argsNat :
    [BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat = [run.rootAddr windowsLink] := by
    simp [Nat.mod_eq_of_lt (show run.rootAddr windowsLink < 2 ^ 64 by omega)]
  rw [argsNat]
  exact
    Link.callView_root ready.encoded ((Link.Memory.readBytes_congr fun _ _ => rfl).trans ready.held)
      (by simp [Link.rootView, Memory.writable, Region.contains, length])
      (by
        rw [length]
        have hwb : Core.Width.w64.bits = 64 := rfl
        rw [hwb]
        omega)

/-- Named witness unpacked from `Link.RealisesCore` for one Windows reactor call. This is proof-only
evidence. -/
private structure CoreCallOut {run : Link.HeadlineRun} {code : Link.ReactorCode windowsLink run}
    (s : WindowsCallSite run code) (linMem : Memory) (r : WindowsCallRetOut) : Prop where
  /-- the call outcome represents `s.result` against `linMem` -/
  represents :
    Lower.Represents windowsLink.width
      (Link.callStack windowsLink (run.entrySp windowsLink) s.callee.need) run.entry.reactorSig
      Link.reactorConvention ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem
      (Lower.callView windowsLink.width run.entry.reactorSig Link.reactorConvention [s.root]
          ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem).spans
      s.result r.out
  /-- stepping `r.steps` times from `s.entry` reaches `r.final` -/
  ran : windowsLink.stepN (run.env windowsLink) r.steps s.entry = some r.final
  /-- `r.final` either returns normally or ends via an exit event -/
  exit :
    windowsLink.ExitOk s.entry (run.entrySp windowsLink) s.ret s.callee.need (fun _ => false) r.out
        r.final ∨
      windowsLink.ExitedEarly r.out r.final
  /-- `rsp` stays within `[entrySp + retBytes - need, entrySp + retBytes]` throughout -/
  within :
    windowsLink.SpWithin (run.env windowsLink) s.entry r.steps
      ((run.entrySp windowsLink).toNat + windowsLink.retBytes - s.callee.need)
      ((run.entrySp windowsLink).toNat + windowsLink.retBytes)
  /-- `r.steps` obeys the callee's static step bound when present -/
  cost : ∀ bound, s.callee.cost = some bound → r.steps ≤ bound

/-- A `Link.RealisesCore` existential unpacks into a `WindowsCallRetOut` and `CoreCallOut`. -/
private theorem coreCallOut_of {run : Link.HeadlineRun} {code : Link.ReactorCode windowsLink run}
    {s : WindowsCallSite run code} {linMem : Memory}
    (h :
      ∃ outcome steps final,
        Lower.Represents windowsLink.width
            (Link.callStack windowsLink (run.entrySp windowsLink) s.callee.need)
            run.entry.reactorSig Link.reactorConvention
            ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem
            (Lower.callView windowsLink.width run.entry.reactorSig Link.reactorConvention [s.root]
                ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem).spans
            s.result outcome ∧
          windowsLink.stepN (run.env windowsLink) steps s.entry = some final ∧
          (windowsLink.ExitOk s.entry (run.entrySp windowsLink) s.ret s.callee.need (fun _ => false)
              outcome final ∨
            windowsLink.ExitedEarly outcome final) ∧
          windowsLink.SpWithin (run.env windowsLink) s.entry steps
            ((run.entrySp windowsLink).toNat + windowsLink.retBytes - s.callee.need)
            ((run.entrySp windowsLink).toNat + windowsLink.retBytes) ∧
          ∀ bound, s.callee.cost = some bound → steps ≤ bound) :
    ∃ r : WindowsCallRetOut, CoreCallOut s linMem r := by
  refine
    Classical.byContradiction fun hne => by
      have hall :
        ∀ outcome steps final,
          Lower.Represents windowsLink.width
              (Link.callStack windowsLink (run.entrySp windowsLink) s.callee.need)
              run.entry.reactorSig Link.reactorConvention
              ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem
              (Lower.callView windowsLink.width run.entry.reactorSig Link.reactorConvention [s.root]
                  ([BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat) linMem).spans
              s.result outcome →
            windowsLink.stepN (run.env windowsLink) steps s.entry = some final →
            (windowsLink.ExitOk s.entry (run.entrySp windowsLink) s.ret s.callee.need
                (fun _ => false) outcome final ∨
              windowsLink.ExitedEarly outcome final) →
            windowsLink.SpWithin (run.env windowsLink) s.entry steps
              ((run.entrySp windowsLink).toNat + windowsLink.retBytes - s.callee.need)
              ((run.entrySp windowsLink).toNat + windowsLink.retBytes) →
            ¬(∀ bound, s.callee.cost = some bound → steps ≤ bound) :=
        fun outcome steps final hrep hran hexit hwithin hcost =>
        hne ⟨⟨outcome, steps, final⟩, ⟨hrep, hran, hexit, hwithin, hcost⟩⟩
      grind

/-- A Windows reactor callee runs from `s.entry` to return or early exit. -/
private theorem windows_callRuns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    {code : Link.ReactorCode windowsLink run} {s : WindowsCallSite run code}
    (ready : WindowsCallReady s) :
    ∃ (steps : Nat) (final : MachState), WindowsCallOut s steps final := by
  have fits := windows_stackFits assumptions code
  have hlo : 8 ≤ run.stackLow := ready.ok.reaches.above
  have hfits : run.stackLow + s.callee.need ≤ run.rootAddr windowsLink := ready.ok.reaches.fits
  have hroom : 8 ≤ s.callee.need := ready.ok.reaches.room
  obtain ⟨spNat, view⟩ := windows_rootMemView fits ready
  let linMem := Link.rootView (windowsLink.mem s.entry) (run.rootAddr windowsLink) run.rootBytes
  have viewIs := windows_callView_root fits ready
  have notHidden : Lower.Convention.hiddenOf windowsLink.width run.entry.reactorSig = false := by
    erw [Lower.Convention.hiddenOf, ready.ok.conv]
    rfl
  have entryOk' :
    windowsLink.EntryOk s.callee.addr
      (Lower.Convention.hiddenOf windowsLink.width run.entry.reactorSig)
      [BitVec.ofNat 64 (run.rootAddr windowsLink)] s.ret s.callee.need s.entry
      (run.entrySp windowsLink) := by
    rw [notHidden]
    exact ready.entered.entryOk
  have called' : s.callee.meaning [s.root] (windowsLink.world s.entry) = some s.result := by
    rw [ready.worldEq]
    exact ready.called
  obtain ⟨r, res⟩ :=
    coreCallOut_of
      (ready.ok.realises s.entry (run.entrySp windowsLink) s.ret
        [BitVec.ofNat 64 (run.rootAddr windowsLink)] linMem (fun _ => false) Link.reactorConvention
        [s.root] s.result ready.entered.code entryOk' view ready.entered.defined ready.ok.conv
        (by erw [viewIs]) called')
  have represents := res.represents
  have within := res.within
  erw [viewIs] at represents
  rw [spNat,
    show
      run.rootAddr windowsLink - 8 + windowsLink.retBytes - s.callee.need =
        run.rootAddr windowsLink - s.callee.need
      by
      change _ + 8 - _ = _
      omega,
    show run.rootAddr windowsLink - 8 + windowsLink.retBytes = run.rootAddr windowsLink
      by
      change _ + 8 = _
      omega] at within
  rcases res.exit with returned | ended
  · exact
      ⟨r.steps, r.final, res.ran, res.cost, within,
        .inl
          (windows_callReturned_of_exitOk (r := r)
            { ready, spNat, ran := res.ran, worldEq := represents.world,
              finalsRoot := fun root' finals => by
                have hfin := represents.finals
                rw [finals] at hfin
                exact Link.finalsRepresent_root hfin
              returned })⟩
  · exact
      ⟨r.steps, r.final, res.ran, res.cost, within,
        .inr
          ⟨ended.ended, by
            have hp := ended.eventsPrefix
            rw [represents.world] at hp
            exact hp⟩⟩

/-- Parameters describing the completion of a Windows reactor transition. This is data. -/
private structure WindowsAfterCallSite where
  /-- step count taken by the machine -/
  steps : Nat
  /-- starting machine state -/
  state : MachState
  /-- ending machine state -/
  final : MachState
  /-- world log at `state` -/
  world : World
  /-- Core call result for the transition -/
  result : Core.CallResult
  /-- next Core root value when the call returns -/
  root' : Core.Val

/-- Postconditions of a returned reactor step positioned at `winLoopAddr code`. This is proof-only
evidence. -/
private structure WindowsLoopEnd {run : Link.HeadlineRun} (code : Link.ReactorCode windowsLink run)
    (s : WindowsAfterCallSite) : Prop where
  /-- `s.final` stays in `code.InFrame` -/
  inFrame : code.InFrame s.final
  /-- `rip` points at `winLoopAddr code` -/
  atLoop : windowsLink.pc s.final = winLoopAddr code
  /-- world matches `s.result.world` -/
  world : windowsLink.world s.final = s.result.world
  /-- encoded bytes of `s.root'` reside at `run.rootAddr windowsLink` -/
  held :
    ∃ bytes',
      run.entry.root.encode .w64 s.root' = some bytes' ∧
        (windowsLink.mem s.final).readBytes (run.rootAddr windowsLink) bytes'.length = bytes'

/-- Preconditions for `windows_afterCall`. This is proof-only evidence. -/
private structure WindowsAfterCallReady {run : Link.HeadlineRun}
    (code : Link.ReactorCode windowsLink run) (s : WindowsAfterCallSite) : Prop where
  /-- `s.state` is still running -/
  running : s.state.exitStatus = none
  /-- `s.state`'s world equals `s.world` -/
  worldEq : windowsLink.world s.state = s.world
  /-- `windowsLink.stepN` reaches `s.final` in `s.steps` steps -/
  ran : windowsLink.stepN (run.env windowsLink) s.steps s.state = some s.final
  /-- `s.final` either returned to `winLoopAddr code` or exited early -/
  ends :
    WindowsLoopEnd code s ∨
      ((windowsLink.exitStatus s.final).isSome = true ∧
        windowsLink.world s.final <+: s.result.world)
  /-- `rsp` in `s.final` lies within `[code.lowest, run.config.stackTop]` -/
  spIn : windowsLink.SpIn code.lowest run.config.stackTop s.final

/-- A completed Windows reactor call satisfies `Sim.Semantics.StarN` and `code.Match`. -/
private theorem windows_afterCall {run : Link.HeadlineRun}
    (adds : windowsLink.StepsAddEvent (run.env windowsLink))
    {code : Link.ReactorCode windowsLink run} {s : WindowsAfterCallSite}
    (ready : WindowsAfterCallReady code s) :
    (run.machine windowsLink).StarN s.steps s.state
        (Link.Reactor.cutAtExit Backend.linuxExits (s.result.world.drop s.world.length)).1 s.final ∧
      code.Match (winLoopAddr code)
        (if (Link.Reactor.cutAtExit Backend.linuxExits (s.result.world.drop s.world.length)).2 then
          .ended
            (s.world ++
              (Link.Reactor.cutAtExit Backend.linuxExits (s.result.world.drop s.world.length)).1)
        else .running s.root' s.result.world)
        s.final := by
  obtain ⟨ev, starOut⟩ := windows_stepN_star_events adds ready.running ready.ran
  have grown : s.final.world = s.state.world ++ ev := starOut.world
  have hworld : s.state.world = s.world := ready.worldEq
  rw [hworld] at grown
  rcases ready.ends with loopEnd | ⟨ended, others, othersIs'⟩
  · have lastWorld : s.final.world = s.result.world := loopEnd.world
    have hdrop : List.drop s.world.length s.result.world = ev := by
      simpa [List.drop_left] using congrArg (List.drop s.world.length) (lastWorld.symm.trans grown)
    have hcut :
      Link.Reactor.cutAtExit Backend.linuxExits (s.result.world.drop s.world.length) =
        (ev, false) := by
      change
        Link.Reactor.cutAtExit Backend.linuxExits (List.drop s.world.length s.result.world) =
          (ev, false)
      rw [hdrop, starOut.stepEvents, show s.final.exitStatus = none from loopEnd.inFrame.running]
      rfl
    rw [hcut]
    exact ⟨starOut.star, loopEnd.inFrame, loopEnd.atLoop, lastWorld, loopEnd.held⟩
  · have hcut :
      Link.Reactor.cutAtExit Backend.linuxExits (s.result.world.drop s.world.length) =
        (ev, true) := by
      change s.final.world ++ others = s.result.world at othersIs'
      rw [← othersIs', grown, List.append_assoc, List.drop_left]
      exact
        Link.cutAtExit_ended_append others
          (by rw [starOut.stepEvents, show s.final.exitStatus.isSome = true from ended])
    rw [hcut]
    exact ⟨starOut.star, ended, grown, ready.spIn⟩

/-- Composes two consecutive `windowsLink.stepN` executions. -/
private theorem windows_stepN_add {env : windowsTarget.Env} {a b : Nat}
    {s m t : windowsTarget.State} (h1 : windowsLink.stepN env a s = some m)
    (h2 : windowsLink.stepN env b m = some t) : windowsLink.stepN env (a + b) s = some t := by
  change windowsTarget.stepN env (a + b) s = some t
  rw [Backend.SelTarget.stepN_add, show windowsTarget.stepN env a s = some m from h1,
    Option.bind_some]
  exact h2

/-- Context shared across the Windows reactor forward-simulation step theorems. This mixes data and
proofs. -/
private structure WindowsAnswerCtx (run : Link.HeadlineRun) where
  /-- headline assumptions for the Windows run -/
  assumptions : Link.HeadlineRun.Assumptions X64.windows run
  /-- every `windowsStep` appends events obeying `StepEvents` -/
  adds : windowsLink.StepsAddEvent (run.env windowsLink)
  /-- compiled reactor code witness -/
  code : Link.ReactorCode windowsLink run

/-- Source and machine transition endpoints for `windows_answers`. This is data. -/
private structure WindowsStepTarget where
  /-- source reactor state before the step -/
  source : Link.Reactor.State
  /-- source reactor state after the step -/
  next : Link.Reactor.State
  /-- machine state before the step -/
  state : MachState
  /-- events emitted by the source transition -/
  events : List Event

/-- Forward-simulation step outcome for `windows_answers`. This is proof-only evidence. -/
private structure WindowsAnswerOut {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    (t : WindowsStepTarget) (steps : Nat) (state' : MachState) : Prop where
  /-- at least one machine step is taken -/
  positive : 0 < steps
  /-- the machine reaches `state'` emitting `t.events` -/
  star : (run.machine windowsLink).StarN steps t.state t.events state'
  /-- `state'` matches `t.next` -/
  matched : ctx.code.Match (winLoopAddr ctx.code) t.next state'
  /-- `steps` obeys `run.built.stepBound` when present -/
  stepBound : ∀ bound, run.built.stepBound = some bound → steps ≤ bound
  /-- `rsp` stays within `[ctx.code.lowest, run.config.stackTop]` throughout -/
  spWithin :
    windowsLink.SpWithin (run.env windowsLink) t.state steps ctx.code.lowest run.config.stackTop

/-- Root value and event log pair for a reactor state before `init` or `step`. This is data. -/
private structure WindowsRootWorld where
  /-- current Core root value -/
  root : Core.Val
  /-- current event log -/
  world : World

/-- Run data produced by entering and executing `init` on Windows. This is data. -/
private structure WindowsInitRunData where
  /-- next Core root value returned by `init` -/
  root' : Core.Val
  /-- next world returned by `init` -/
  world' : World
  /-- machine steps spent entering `init` -/
  steps1 : Nat
  /-- machine steps spent inside `init` -/
  steps2 : Nat
  /-- machine state at `init` entry -/
  entry : MachState
  /-- machine state after `init` finishes -/
  final : MachState

/-- Inputs for closing the `beforeInit` reactor transition after `init` finishes. This is proof-only
evidence. -/
private structure WindowsInitFinishReady {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    (t : WindowsStepTarget) (rw0 : WindowsRootWorld) (d : WindowsInitRunData) : Prop where
  /-- the initial machine state equals `windowsLink.start run.loaded` -/
  stateEq : t.state = windowsLink.start run.loaded
  /-- the initial world is empty -/
  worldEq : rw0.world = []
  /-- the reactor events match the cut prefix of `d.world'` -/
  evEq : t.events = (Link.Reactor.cutAtExit Backend.linuxExits (d.world'.drop rw0.world.length)).1
  /-- the next reactor state matches cutting `d.world'` at exit -/
  nxtEq :
    t.next =
      let cut := Link.Reactor.cutAtExit Backend.linuxExits (d.world'.drop rw0.world.length)
      if cut.2 then .ended (rw0.world ++ cut.1) else .running d.root' d.world'
  /-- `init` callee satisfies `Link.ReactorCode.Callee.Ok` -/
  initOk : Link.ReactorCode.Callee.Ok ctx.code ctx.code.init
  /-- `init` entry transition outcome -/
  initEnt : WindowsInitEnterOut run ctx.code d.steps1 d.entry
  /-- `init` call outcome -/
  callOut :
    WindowsCallOut (run := run) (code := ctx.code)
      ⟨ctx.code.init, d.entry, winLoopAddr ctx.code, rw0.root, List.replicate run.rootBytes 0,
        (windowsLink.start run.loaded).world, ⟨.unit, [d.root'], d.world'⟩⟩
      d.steps2 d.final

/-- The `init` entry and call outcomes assemble into `WindowsAnswerOut` for `beforeInit`. -/
private theorem windows_init_finish {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} {rw0 : WindowsRootWorld} {d : WindowsInitRunData}
    (ready : WindowsInitFinishReady ctx t rw0 d) :
    WindowsAnswerOut ctx t (d.steps1 + d.steps2) d.final := by
  have fits := windows_stackFits ctx.assumptions ctx.code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have initLow : ctx.code.lowest ≤ run.rootAddr windowsLink - ctx.code.init.need :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  have ran12 := windows_stepN_add ready.initEnt.ran ready.callOut.ran
  obtain ⟨star, matched'⟩ :=
    windows_afterCall ctx.adds (s :=
      ⟨d.steps1 + d.steps2, windowsLink.start run.loaded, d.final,
        (windowsLink.start run.loaded).world, ⟨.unit, [d.root'], d.world'⟩, d.root'⟩)
      { running := rfl
        worldEq := rfl
        ran := ran12
        ends :=
          ready.callOut.outcome.imp
            (fun ret => ⟨ret.inFrame, ret.pc, ret.world, ret.finals d.root' rfl⟩) id
        spIn :=
          (ready.callOut.within d.steps2 d.final (Nat.le_refl _) ready.callOut.ran).widen initLow
            rootBelow }
  have hevEq := ready.evEq
  have hnxtEq := ready.nxtEq
  have hsw : (windowsLink.start run.loaded).world = [] := rfl
  rw [hsw] at star matched'
  rw [ready.worldEq] at hevEq hnxtEq
  rw [← ready.stateEq] at star
  rw [← hevEq] at star
  rw [← hnxtEq] at matched'
  have hpos := ready.initEnt.positive
  exact
    ⟨by omega, star, matched', fun bound hb =>
      let ⟨c, costIs, hfits⟩ := ctx.code.initCode.steps bound hb
      Nat.le_trans (Nat.add_le_add ready.initEnt.fewer (ready.callOut.cost c costIs)) hfits,
      by
      rw [ready.stateEq]
      exact
        Backend.SelTarget.SpWithin.append
          (ready.initEnt.within.widen
            (Nat.le_trans initLow (Nat.sub_le_sub_left ready.initOk.reaches.room _))
            (Nat.le_refl _))
          ready.initEnt.ran (ready.callOut.within.widen initLow rootBelow)⟩

/-- The Windows machine simulates the initial `beforeInit` reactor transition. -/
private theorem windows_answers_init {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} {rw0 : WindowsRootWorld}
    (matched : ctx.code.Match (winLoopAddr ctx.code) (.beforeInit rw0.root rw0.world) t.state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.beforeInit rw0.root rw0.world) =
        some { events := t.events, next := t.next }) :
    ∃ (steps : Nat) (state' : MachState), WindowsAnswerOut ctx t steps state' := by
  obtain ⟨hstate, hworld, zero⟩ := matched
  obtain ⟨root', world', hcall⟩ := Link.Reactor.call_some stepped
  exact
    hcall.elim fun called tr => by
      have initOk := windows_callee_ok ctx.assumptions ctx.code ctx.code.initCode
      obtain ⟨steps1, entry, initEnt⟩ := windows_initEnters ctx.assumptions ctx.code initOk.reaches
      obtain ⟨steps2, final, callOut⟩ :=
        windows_callRuns ctx.assumptions (s :=
          ⟨ctx.code.init, entry, winLoopAddr ctx.code, rw0.root, List.replicate run.rootBytes 0,
            (windowsLink.start run.loaded).world, ⟨.unit, [root'], world'⟩⟩)
          { ok := initOk
            entered := initEnt.entered
            worldEq := initEnt.world
            encoded := zero
            held := by
              rw [List.length_replicate]
              exact initEnt.rootZero
            called := by
              rw [ctx.code.initCode.meaning, ctx.code.initSym]
              rw [hworld] at called
              exact called }
      exact
        ⟨steps1 + steps2, final,
          windows_init_finish ctx (d := ⟨root', world', steps1, steps2, entry, final⟩)
            ⟨hstate, hworld, congrArg (·.events) tr, congrArg (·.next) tr, initOk, initEnt,
              callOut⟩⟩

/-- State carried across the call-and-return half of `windows_answers_running`. This is data. -/
private structure WindowsRunningMid where
  /-- steps taken to enter `step` -/
  steps1 : Nat
  /-- steps taken inside `step` -/
  steps2 : Nat
  /-- entry state to `step` -/
  entry : MachState
  /-- return state from `step` -/
  final : MachState
  /-- initial root value -/
  root : Core.Val
  /-- initial encoded root bytes -/
  bytes : List UInt8
  /-- initial world log -/
  world : World
  /-- updated root value -/
  root' : Core.Val
  /-- updated world log -/
  world' : World

/-- Preconditions for completing a normally-returned `running` reactor step via `jmp 0`. This is
proof-only evidence. -/
private structure WindowsRunningRetReady {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    (t : WindowsStepTarget) (m : WindowsRunningMid) : Prop where
  /-- initial state stays in `ctx.code.InFrame` -/
  frame : ctx.code.InFrame t.state
  /-- initial world equals `m.world` -/
  atWorld : windowsLink.world t.state = m.world
  /-- source transition events equal `cutAtExit` of the world suffix -/
  eventsEq : t.events = (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).1
  /-- source next state matches `cutAtExit` -/
  nextEq :
    t.next =
      if (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).2 then
        .ended
          (m.world ++ (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).1)
      else .running m.root' m.world'
  /-- `windows_reactor_enter` outcome -/
  ent :
    ReactorEnterOut (L := windowsLink) (run := run) (code := ctx.code)
      ⟨ctx.code.step, t.state, loopIndex run.rootBytes + 1⟩ 1 m.steps1 m.entry
  /-- `windows_callRuns` outcome -/
  callOut :
    WindowsCallOut (run := run) (code := ctx.code)
      ⟨ctx.code.step, m.entry, winStepRet ctx.code, m.root, m.bytes, m.world,
        ⟨.unit, [m.root'], m.world'⟩⟩
      m.steps2 m.final
  /-- normal return from `step` -/
  ret :
    WindowsCallReturned (run := run) (code := ctx.code)
      ⟨ctx.code.step, m.entry, winStepRet ctx.code, m.root, m.bytes, m.world,
        ⟨.unit, [m.root'], m.world'⟩⟩
      m.final
  /-- `rsp` stays within bounds across entry and call -/
  within12 :
    windowsLink.SpWithin (run.env windowsLink) t.state (m.steps1 + m.steps2) ctx.code.lowest
      run.config.stackTop

/-- Finishes the normal-return branch of `windows_answers_running` by stepping `jmp 0` back to the
loop label. -/
private theorem windows_answers_running_ret {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} {m : WindowsRunningMid} (ready : WindowsRunningRetReady ctx t m) :
    ∃ (steps : Nat) (state' : MachState), WindowsAnswerOut ctx t steps state' := by
  have fits := windows_stackFits ctx.assumptions ctx.code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : ctx.code.lowest ≤ run.rootAddr windowsLink - ctx.code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  have ran12 := windows_stepN_add ready.ent.ran ready.callOut.ran
  obtain ⟨steps3, next, retOut⟩ :=
    windows_stepReturns ctx.assumptions ready.ret.inFrame ready.ret.pc
  have ran123 := windows_stepN_add ran12 retOut.ran
  obtain ⟨star, matched'⟩ :=
    windows_afterCall ctx.adds (s :=
      ⟨m.steps1 + m.steps2 + steps3, t.state, next, m.world, ⟨.unit, [m.root'], m.world'⟩, m.root'⟩)
      { running := ready.frame.running
        worldEq := ready.atWorld
        ran := ran123
        ends :=
          .inl
            { inFrame := retOut.inFrame
              atLoop := retOut.atLoop
              world := retOut.world.trans ready.ret.world
              held :=
                (ready.ret.finals m.root' rfl).imp fun _ ⟨e, h'⟩ =>
                  ⟨e,
                    (Link.Memory.readBytes_congr fun i _ =>
                          retOut.bytes (run.rootAddr windowsLink + i) (Nat.le_add_right _ _)).trans
                      h'⟩ }
        spIn :=
          windows_spIn_ofNat retOut.inFrame.sp
            (by
              have := fits.below
              omega)
            (Nat.le_trans stepLow (Nat.sub_le _ _)) rootBelow }
  have hpos := ready.ent.positive
  rw [← ready.eventsEq] at star
  rw [← ready.nextEq] at matched'
  exact
    ⟨m.steps1 + m.steps2 + steps3, next, by omega, star, matched', fun bound hb =>
        let ⟨c, costIs, hfits⟩ := ctx.code.stepCode.steps bound hb
        Nat.le_trans
        (Nat.add_le_add (Nat.add_le_add ready.ent.fewer (ready.callOut.cost c costIs)) retOut.fewer)
        (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm 2 c 1)) hfits),
      Backend.SelTarget.SpWithin.append ready.within12 ran12
        (retOut.within.widen (Nat.le_trans stepLow (Nat.sub_le _ _)) rootBelow)⟩

/-- Preconditions for completing an early-exit `running` reactor step. This is proof-only
evidence. -/
private structure WindowsRunningEndReady {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    (t : WindowsStepTarget) (m : WindowsRunningMid) : Prop where
  /-- initial state stays in `ctx.code.InFrame` -/
  frame : ctx.code.InFrame t.state
  /-- initial world equals `m.world` -/
  atWorld : windowsLink.world t.state = m.world
  /-- source transition events equal `cutAtExit` of the world suffix -/
  eventsEq : t.events = (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).1
  /-- source next state matches `cutAtExit` -/
  nextEq :
    t.next =
      if (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).2 then
        .ended
          (m.world ++ (Link.Reactor.cutAtExit Backend.linuxExits (m.world'.drop m.world.length)).1)
      else .running m.root' m.world'
  /-- `windows_reactor_enter` outcome -/
  ent :
    ReactorEnterOut (L := windowsLink) (run := run) (code := ctx.code)
      ⟨ctx.code.step, t.state, loopIndex run.rootBytes + 1⟩ 1 m.steps1 m.entry
  /-- `windows_callRuns` outcome -/
  callOut :
    WindowsCallOut (run := run) (code := ctx.code)
      ⟨ctx.code.step, m.entry, winStepRet ctx.code, m.root, m.bytes, m.world,
        ⟨.unit, [m.root'], m.world'⟩⟩
      m.steps2 m.final
  /-- early exit from `step` -/
  ended : (windowsLink.exitStatus m.final).isSome = true ∧ windowsLink.world m.final <+: m.world'
  /-- `rsp` stays within bounds across entry and call -/
  within12 :
    windowsLink.SpWithin (run.env windowsLink) t.state (m.steps1 + m.steps2) ctx.code.lowest
      run.config.stackTop

/-- Finishes the early-exit branch of `windows_answers_running`. -/
private theorem windows_answers_running_end {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} {m : WindowsRunningMid} (ready : WindowsRunningEndReady ctx t m) :
    ∃ (steps : Nat) (state' : MachState), WindowsAnswerOut ctx t steps state' := by
  have fits := windows_stackFits ctx.assumptions ctx.code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : ctx.code.lowest ≤ run.rootAddr windowsLink - ctx.code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  have hpos := ready.ent.positive
  obtain ⟨star, matched'⟩ :=
    windows_afterCall ctx.adds (s :=
      ⟨m.steps1 + m.steps2, t.state, m.final, m.world, ⟨.unit, [m.root'], m.world'⟩, m.root'⟩)
      { running := ready.frame.running
        worldEq := ready.atWorld
        ran := windows_stepN_add ready.ent.ran ready.callOut.ran
        ends := .inr ready.ended
        spIn :=
          (ready.callOut.within m.steps2 m.final (Nat.le_refl _) ready.callOut.ran).widen stepLow
            rootBelow }
  rw [← ready.eventsEq] at star
  rw [← ready.nextEq] at matched'
  exact
    ⟨m.steps1 + m.steps2, m.final, by omega, star, matched', fun bound hb =>
        let ⟨c, costIs, hfits⟩ := ctx.code.stepCode.steps bound hb
        Nat.le_trans (Nat.add_le_add ready.ent.fewer (ready.callOut.cost c costIs))
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ 2) c) hfits),
      ready.within12⟩

/-- Named view of `code.Match` for a `.running` reactor state. This is proof-only evidence. -/
private structure RunningMatchOut {run : Link.HeadlineRun} (code : Link.ReactorCode windowsLink run)
    (rw0 : WindowsRootWorld) (state : MachState) (bytes : List UInt8) : Prop where
  /-- `state` satisfies `code.InFrame` -/
  frame : code.InFrame state
  /-- `rip` points at `winLoopAddr code` -/
  atLoop : windowsLink.pc state = winLoopAddr code
  /-- machine world matches `rw0.world` -/
  atWorld : windowsLink.world state = rw0.world
  /-- `bytes` encodes `rw0.root` -/
  encoded : Core.Ty.encode windowsLink.width run.entry.root rw0.root = some bytes
  /-- the root region in `state` holds `bytes` -/
  held : (windowsLink.mem state).readBytes (run.rootAddr windowsLink) bytes.length = bytes

/-- `code.Match` on a `.running` state unpacks into `RunningMatchOut`. -/
private theorem runningMatch_of {run : Link.HeadlineRun} {code : Link.ReactorCode windowsLink run}
    {rw0 : WindowsRootWorld} {state : MachState}
    (matched : code.Match (winLoopAddr code) (.running rw0.root rw0.world) state) :
    ∃ bytes, RunningMatchOut code rw0 state bytes := by
  unfold Link.ReactorCode.Match at matched
  have ⟨bytes, hbytes⟩ :
    ∃ bytes,
      Core.Ty.encode windowsLink.width run.entry.root rw0.root = some bytes ∧
        (windowsLink.mem state).readBytes (run.rootAddr windowsLink) bytes.length = bytes :=
    by simp_all
  exact ⟨bytes, by constructor <;> grind⟩

/-- Named view of `Link.Reactor.call_some` for a `running` transition. This is proof-only
evidence. -/
private structure RunningStepCallOut (run : Link.HeadlineRun) (t : WindowsStepTarget)
    (rw0 : WindowsRootWorld) (root' : Core.Val) (world' : World) : Prop where
  /-- `run.entry.step` returns `root'` and `world'` -/
  called :
    run.meaning run.oracle run.entry.step [rw0.root] rw0.world = some ⟨.unit, [root'], world'⟩
  /-- `t.events` matches the cut prefix of `world'` -/
  evEq : t.events = (Link.Reactor.cutAtExit Backend.linuxExits (world'.drop rw0.world.length)).1
  /-- `t.next` matches the post-cut reactor state -/
  nxtEq :
    t.next =
      let cut := Link.Reactor.cutAtExit Backend.linuxExits (world'.drop rw0.world.length)
      if cut.2 then .ended (rw0.world ++ cut.1) else .running root' world'

/-- `Link.Reactor.call_some` on a `running` transition unpacks into `RunningStepCallOut`. -/
private theorem runningStepCall_of {run : Link.HeadlineRun} {t : WindowsStepTarget}
    {rw0 : WindowsRootWorld}
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.running rw0.root rw0.world) =
        some { events := t.events, next := t.next }) :
    ∃ root' world', RunningStepCallOut run t rw0 root' world' := by
  obtain ⟨root', world', hcall⟩ := Link.Reactor.call_some stepped
  exact ⟨root', world', hcall.1, congrArg (·.events) hcall.2, congrArg (·.next) hcall.2⟩

/-- The Windows machine simulates one `running` reactor transition. -/
private theorem windows_answers_running {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} {rw0 : WindowsRootWorld}
    (matched : ctx.code.Match (winLoopAddr ctx.code) (.running rw0.root rw0.world) t.state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.running rw0.root rw0.world) =
        some { events := t.events, next := t.next }) :
    ∃ (steps : Nat) (state' : MachState), WindowsAnswerOut ctx t steps state' := by
  have fits := windows_stackFits ctx.assumptions ctx.code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : ctx.code.lowest ≤ run.rootAddr windowsLink - ctx.code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  obtain ⟨bytes, mMatch⟩ := runningMatch_of matched
  obtain ⟨root', world', rCall⟩ := runningStepCall_of stepped
  have hevEq := rCall.evEq
  have hnxtEq := rCall.nxtEq
  have stepOk := windows_callee_ok ctx.assumptions ctx.code ctx.code.stepCode
  obtain ⟨steps1, entry, ent⟩ :=
    windows_reactor_enter ctx.assumptions (s :=
      ⟨ctx.code.step, t.state, loopIndex run.rootBytes + 1⟩)
      { reaches := stepOk.reaches
        frame := mMatch.frame
        atMove := mMatch.atLoop.trans (windows_reactor_addr_loop ctx.code)
        getMove := reactorInstrs_tail run.stub 3
        getCall := by
          rw [ctx.code.stepSym]
          exact reactorInstrs_tail run.stub 4 }
  obtain ⟨steps2, final, callOut⟩ :=
    windows_callRuns ctx.assumptions (s :=
      ⟨ctx.code.step, entry, winStepRet ctx.code, rw0.root, bytes, rw0.world,
        ⟨.unit, [root'], world'⟩⟩)
      { ok := stepOk
        entered := ent.entered
        worldEq := by
          change entry.world = rw0.world
          have hw1 : entry.world = t.state.world := ent.world
          have hw2 : t.state.world = rw0.world := mMatch.atWorld
          exact hw1.trans hw2
        encoded := mMatch.encoded
        held :=
          (Link.Memory.readBytes_congr fun i _ =>
                ent.bytes (run.rootAddr windowsLink + i) (Nat.le_add_right _ _)).trans
            mMatch.held
        called := by
          rw [ctx.code.stepCode.meaning, ctx.code.stepSym]
          exact rCall.called }
  have within12 :=
    Backend.SelTarget.SpWithin.append
      (ent.within.widen (Nat.le_trans stepLow (Nat.sub_le_sub_left stepOk.reaches.room _))
        rootBelow)
      ent.ran (callOut.within.widen stepLow rootBelow)
  let m : WindowsRunningMid :=
    ⟨steps1, steps2, entry, final, rw0.root, bytes, rw0.world, root', world'⟩
  rcases callOut.outcome with ret | ended
  · exact
      windows_answers_running_ret ctx (m := m)
        ⟨mMatch.frame, mMatch.atWorld, hevEq, hnxtEq, ent, callOut, ret, within12⟩
  · exact
      windows_answers_running_end ctx (m := m)
        ⟨mMatch.frame, mMatch.atWorld, hevEq, hnxtEq, ent, callOut, ended, within12⟩

/-- The Windows machine simulates any non-ended source reactor transition. -/
private theorem windows_answers {run : Link.HeadlineRun} (ctx : WindowsAnswerCtx run)
    {t : WindowsStepTarget} (matched : ctx.code.Match (winLoopAddr ctx.code) t.source t.state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry t.source =
        some { events := t.events, next := t.next }) :
    ∃ (steps : Nat) (state' : MachState), WindowsAnswerOut ctx t steps state' := by
  cases hsrc : t.source with
  | ended =>
    rw [hsrc] at stepped
    simp [Link.Reactor.transition] at stepped
  | beforeInit root world =>
    rw [hsrc] at matched stepped
    exact windows_answers_init ctx (rw0 := ⟨root, world⟩) matched stepped
  | running root world =>
    rw [hsrc] at matched stepped
    exact windows_answers_running ctx (rw0 := ⟨root, world⟩) matched stepped

/-- Every matched reactor state keeps `rsp` within `[code.lowest, run.config.stackTop]`. -/
private theorem windows_match_spIn {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) {source : Link.Reactor.State} {state : MachState}
    (matched : code.Match (winLoopAddr code) source state) :
    windowsLink.SpIn code.lowest run.config.stackTop state := by
  have fits := windows_stackFits assumptions code
  have hi : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have hbelow := fits.below
  cases source with
  | beforeInit _ _ =>
    have hsp := (windows_start_stack assumptions code).sp
    have hst : state = startState run.loaded := matched.1
    rw [← hst] at hsp
    exact windows_spIn_ofNat hsp (by omega) (Nat.le_trans (Nat.sub_le _ _) hi) (Nat.le_refl _)
  | running _ _ => exact windows_spIn_ofNat matched.1.sp (by omega) (Nat.sub_le _ _) hi
  | ended _ => exact matched.2.2

/-- The x86-64 Windows machine semantics with C function entries, running
`windowsStep ((machEnv oracle loaded).withC entries) loaded` with events from `SyscallSpec.linux`
and `cCallMeaning`, matching `windowsLink.semanticsOn`. -/
@[expose]
public def windowsSemanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  windowsLink.semanticsOn (X64.withC (X64.machEnv oracle loaded) entries, loaded)

/-- Headline theorem statement for `x86_64-windows` programs that call C functions, mirroring
`Headline.CStatement` for `X64.windows`, `X64.windowsToolchain`, and `X64.windowsSemanticsC` under
`X64.WindowsIO` and disjointness of C entries from kernel32 import thunks. -/
@[expose]
public def windowsCStatement : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit)
    (cSymbols : List (String × Nat)) (entry : Link.ProgramEntry) (built : Link.Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Link.Reactor.State) (calls : List (String × Core.Sig)) (entries : List CEntry),
    Link.Headline.CAssumptions X64.windows meaning cUnits units cSymbols entry built oracle config
        loaded sourceStart →
      X64.WindowsIO (meaning oracle) oracle units built config →
      (∀ steps,
        Link.Steps X64.windowsToolchain units steps →
          Link.CallSites X64.windowsToolchain steps calls) →
      Link.cEntries (built.cAddress X64.windowsToolchain config) calls = .ok entries →
      (∀ imp ∈ loaded.imports, ∀ entry ∈ entries, entry.addr ≠ imp.entry) →
      Link.Headline.Holds (Link.sourceReactor X64.windows meaning entry oracle)
        (windowsSemanticsC oracle loaded entries) sourceStart
        (X64.windows.machine.start oracle loaded) (X64.windows.machine.stackPointer oracle loaded)
        config.stackTop built.stackBound built.stepBound

end Millipede.X64

namespace Millipede.Link.Compose

/-- A `ReactorCode X64.windowsLink run` witness yields `Headline.Holds` on `X64.windows`. -/
private theorem x64_windows_holds (run : HeadlineRun)
    (assumptions : HeadlineRun.Assumptions X64.windows run)
    (code : ReactorCode X64.windowsLink run) :
    Headline.Holds (sourceReactor X64.windows run.meaning run.entry run.oracle)
      (run.machine X64.windowsLink) run.sourceStart (X64.windowsLink.start run.loaded)
      (fun state => ((X64.windowsLink.regs state X64.windowsLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  have adds : X64.windowsLink.StepsAddEvent (run.env X64.windowsLink) := fun _ _ h =>
    X64.windowsStep_events rfl h
  let ctx : X64.WindowsAnswerCtx run := ⟨assumptions, adds, code⟩
  let sim :
    Sim.ForwardSim (sourceReactor X64.windows run.meaning run.entry run.oracle)
      (run.machine X64.windowsLink) :=
    { Index := Unit
      order := fun _ _ => False
      wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩
      Match := fun _ => code.Match (X64.winLoopAddr code)
      halted := by
        intro _ _ _ matched halted
        obtain ⟨_, rfl⟩ := halted
        exact matched.1
      step := by
        intro _ src nxt state ev matched stepped
        obtain ⟨steps, state', out⟩ :=
          X64.windows_answers ctx (t := ⟨src, nxt, state, ev⟩) matched stepped
        exact ⟨(), steps, state', out.star, out.matched, Or.inl out.positive⟩ }
  refine
    Compose.holds ⟨sim, (), ?_, fun bound hasBound => ?_, fun bound hasBound => ⟨?_, ?_⟩⟩
      (X64.windows_deterministic (run.env X64.windowsLink)) assumptions.safe
  · obtain ⟨_, rc⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts
    simp only [Reactor.start, rc.found, Option.map_some, Option.some.injEq] at starts
    rw [← starts]
    exact ⟨rfl, rfl, rc.encoded⟩
  · intro _ src nxt state ev matched stepped
    obtain ⟨steps, state', out⟩ :=
      X64.windows_answers ctx (t := ⟨src, nxt, state, ev⟩) matched stepped
    exact
      ⟨(), steps, state', out.star, out.matched, Or.inl out.positive, out.stepBound bound hasBound⟩
  · intro _ _ _ matched
    exact code.stackWithin_of_spIn hasBound (X64.windows_match_spIn assumptions code matched)
  · intro _ src nxt state ev matched stepped
    obtain ⟨steps, state', out⟩ :=
      X64.windows_answers ctx (t := ⟨src, nxt, state, ev⟩) matched stepped
    exact
      ⟨(), steps, state', out.star, out.matched, Or.inl out.positive, fun k _ reached le star =>
        code.stackWithin_of_spIn hasBound (out.spWithin k reached le (stepN_of_starN star))⟩

/-- Every `x86_64-windows` program compiled one module at a time and linked into a PE executable,
loaded by `ObjectFormat.pe.load`, safely simulates the source reactor with matching trace prefixes,
stack bound, and step bound on `X64.windowsStep` under `X64.WindowsIO`. -/
public theorem x64_windows_headline :
    ∀ (meaning : Oracle → Core.Env) (units : List CompiledUnit) (entry : ProgramEntry)
      (built : Build) (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
      (sourceStart : Reactor.State),
      Headline.Assumptions X64.windows meaning units entry built oracle config loaded sourceStart →
        X64.WindowsIO (meaning oracle) oracle units built config →
        Headline.Holds (sourceReactor X64.windows meaning entry oracle)
          (X64.windowsMachine.semantics oracle loaded) sourceStart
          (X64.windowsMachine.start oracle loaded) (X64.windowsMachine.stackPointer oracle loaded)
          config.stackTop built.stackBound built.stepBound := by
  intro meaning units entry built oracle config loaded sourceStart assumptions wio
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, [], [], []⟩
  have hAssump : HeadlineRun.Assumptions X64.windows run := assumptions
  obtain ⟨code⟩ := X64.windows_reactorCode_of hAssump wio ⟨rfl, rfl, rfl⟩
  exact x64_windows_holds run hAssump code

/-- Every `x86_64-windows` program compiled one module at a time and linked with C units or C symbols
into a PE executable, loaded by `ObjectFormat.pe.load`, safely simulates the source reactor on
`X64.windowsSemanticsC` under `X64.WindowsIO` and disjointness of C entries from kernel32 import
thunks. -/
public theorem x64_windows_cheadline : X64.windowsCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions wio sites table hImpNoC
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : HeadlineRun.Assumptions X64.windows run := assumptions
  obtain ⟨code⟩ := X64.windows_reactorCode_of_table hAssump wio ⟨sites, table, hImpNoC⟩
  exact x64_windows_holds run hAssump code

end Millipede.Link.Compose

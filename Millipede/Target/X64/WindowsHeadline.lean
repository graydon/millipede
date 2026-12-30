module

public import Millipede.Target.X64.WindowsProgram
public import Millipede.Link.Reactor
import Millipede.Target.X64.ReactorRun
import Millipede.Object.PeLoadProofs

/-!
# Headline theorems for `x86_64-windows`

Proves `X64.windowsReactorRun`, `Millipede.Link.Compose.x64_windows_headline`, and
`Millipede.Link.Compose.x64_windows_cheadline` under `X64.WindowsIO`, reusing
`Link.reactorSim_of_code` and `Link.Compose.link_run_of_code`.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Windows reactor execution -/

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
    (sp : state.regs .rsp = some (BitVec.ofNat 64 n)) (hlt : n < 2 ^ 64) (hlo : low ≤ n)
    (hhi : n ≤ high) : windowsLink.SpIn low high state :=
  ⟨_, sp, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hlo, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hhi⟩

/-- `codeIn` for the reactor stub lifts to `windowsTarget.Placed`. -/
private theorem windows_reactor_placed {run : Link.HeadlineRun}
    (code : Link.ReactorCode windowsLink run) {mem : Memory}
    (codeIn : windowsLink.CodeIn (run.env windowsLink) mem code.placement.code) :
    windowsTarget.Placed (run.env windowsLink) code.placement
      (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The Windows reactor frame holds the root bytes. -/
private theorem windows_frameHoldsRoot (rootBytes : Nat) :
    rootBytes ≤ windowsLink.stubStack rootBytes := by
  simp [reactorStack, rootReserve, Backend.roundUp16]
  omega

/-- PE stack placement and `code.initCode.fits` yield `Link.StackFits windowsLink run`. -/
private theorem windows_stackFits {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    Link.StackFits windowsLink run :=
  code.stackFits_of
    ⟨windowsLink_facts, fun _ _ _ h => Pe.load_stackPlaced h, windows_frameHoldsRoot⟩ assumptions

/-- The Windows reactor root address is 16-byte aligned. -/
private theorem windows_rootAligned {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    run.rootAddr windowsLink % 16 = 0 := by
  have spInfo := loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)
  have hsized := spInfo.sized
  have hTop : run.config.stackTop % 16 = 8 := by simpa using spInfo.aligned
  have hCode : reactorStack run.rootBytes + 8 + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  have hMod : reactorStack run.rootBytes % 16 = 0 := by
    simp only [reactorStack, rootReserve, Backend.roundUp16]
    omega
  change (run.config.stackTop - (reactorStack run.rootBytes + 8)) % 16 = 0
  omega

/-- Setting `rdi` to `rootAddr` and advancing `rip` preserves `code.InFrame`. -/
private theorem windows_enter_frameMid {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {s : ReactorEnterSite windowsLink run code}
    (hframe : code.InFrame s.state) :
    code.InFrame
      { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
        rip := Backend.SelTarget.codeAddr code.placement code.asm (s.pc + 2) } :=
  ⟨hframe.running, by
    change
      ({ s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
              rip := Backend.SelTarget.codeAddr code.placement code.asm (s.pc + 2) }).regs
          .rsp =
        some (BitVec.ofNat 64 (run.rootAddr windowsLink))
    simp [MachState.setReg,
      show s.state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) from hframe.sp],
    fun r member => by
    let r' : Reg := r
    have notRdi : r' ≠ Reg.rdi := by
      rintro h
      change r' ∈ Reg.rbp :: calleeSaved at member
      rw [h] at member
      simp [calleeSaved] at member
    change (if r' = Reg.rdi then _ else s.state.regs r').isSome = true
    rw [ite_eq_right notRdi]
    exact hframe.kept r member, hframe.stack, hframe.defined, hframe.code⟩

/-- The `mov rdi, rsp` and `call s.callee.sym` pair in the Windows reactor stub enters `s.callee`. -/
private theorem windows_reactor_enter {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) {code : Link.ReactorCode windowsLink run}
    {s : ReactorEnterSite windowsLink run code} (ready : ReactorEnterReady s 1) :
    ∃ (steps : Nat) (entry : MachState), ReactorEnterOut s 1 steps entry := by
  have hFits := windows_stackFits assumptions code
  have below := hFits.below
  have rootFits := hFits.root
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
  obtain ⟨first, movOut⟩ :=
    stepWithin_of
      ((windows_oneStep (run.env windowsLink) code.placement _ code.asm s.state (s.pc + 1)
            (.movRR .rdi .rsp)
            { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
              rip := s.state.rip }
            (windows_reactor_placed code ready.frame.code) ready.frame.running ready.atMove
            (by
              change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[s.pc + 1]? = _
              rw [List.getElem?_cons_succ]
              exact ready.getMove)
            rfl
            (by
              change execPlain s.state s.state.rip (.movRR .rdi .rsp) = _
              simp [execPlain, sp]
              rfl)).within
        (spIn _ sp) (spIn _ frameMid.sp))
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨windows_laws, windows_patterns, hFits, windows_rootAligned assumptions code, by decide⟩ code
      ⟨ready.reaches, frameMid, rfl, by
        change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[s.pc + 2]? = _
        rw [List.getElem?_cons_succ]
        exact ready.getCall,
        ⟨.rdi, rfl, by
          change mid.regs .rdi = some (BitVec.ofNat 64 (run.rootAddr windowsLink))
          simp [mid, MachState.setReg]⟩⟩
  have hf := movOut.fewer
  exact
    ⟨first + 1, entry, by omega, by omega,
      (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) first 1 s.state).trans
        (by
          rw [movOut.ran, Option.bind_some]
          show (windowsTarget.step (run.env windowsLink) mid).bind (windowsTarget.stepN _ 0) = _
          rw [show windowsTarget.step (run.env windowsLink) mid = some entry from callOut.stepped]
          rfl),
      callOut.entered, callOut.world, fun a above => (callOut.memKept a above).trans rfl,
      Backend.SelTarget.SpWithin.append movOut.within ⟨_, movOut.ran, callOut.spWithin⟩⟩

/-- Machine state right after the Windows `_start` stub executes its initial `sub rsp, 8`. -/
private def initAfterSub (run : Link.HeadlineRun) (code : Link.ReactorCode windowsLink run) :
    MachState :=
  { (startState run.loaded).setReg .rsp
      (BitVec.ofNat 64
        (run.config.stackTop -
          8)) with
    rip := Backend.SelTarget.codeAddr code.placement code.asm 1
    flags := (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags }

/-- The initial `sub rsp, 8` of the Windows `_start` stub steps to `initAfterSub run code`. -/
private theorem windows_sub_step {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    ∃ subSteps,
      StepWithinOut (t := windowsTarget) (run.env windowsLink) (startState run.loaded)
        (initAfterSub run code) 1 (run.config.stackTop - 8 - reactorStack run.rootBytes)
        run.config.stackTop subSteps := by
  have fits := windows_stackFits assumptions code
  have spInfo := loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)
  have hsp : (startState run.loaded).regs .rsp = some (BitVec.ofNat 64 run.config.stackTop) := by
    simp [startState, spInfo.pointer]
  have hbelow := fits.below
  have habove := fits.above
  have hsized := fits.sized
  have top8Lt : run.config.stackTop - 8 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hbelow (by decide))
  have topNat : (BitVec.ofNat 64 run.config.stackTop).toNat = run.config.stackTop := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbelow (by decide))]
  have top8Nat : (BitVec.ofNat 64 (run.config.stackTop - 8)).toNat = run.config.stackTop - 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans top8Lt (by decide))]
  have subExec :
    windowsTarget.exec (startState run.loaded) (.aluRI .sub .rsp 8) =
      some
        { (startState run.loaded).setReg .rsp (BitVec.ofNat 64 (run.config.stackTop - 8)) with
          flags :=
            (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags } := by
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
    simp only [execPlain, hsp, bind, Option.bind]
    rw [hSub]
    rfl
  exact
    stepWithin_of
      ((windows_oneStep (run.env windowsLink) code.placement _ code.asm (startState run.loaded) 0
            (.aluRI .sub .rsp 8) _ (windows_reactor_placed code code.codeIn) rfl code.start.symm rfl
            rfl subExec).within
        (low := run.config.stackTop - 8 - reactorStack run.rootBytes) (high := run.config.stackTop)
        (windows_spIn_ofNat hsp (by omega) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
          (Nat.le_refl _))
        (windows_spIn_ofNat
          (by
            change
              (initAfterSub run code).regs .rsp = some (BitVec.ofNat 64 (run.config.stackTop - 8))
            simp [initAfterSub, MachState.setReg])
          (by omega) (Nat.sub_le _ _) (by omega)))

/-- Outcome of running the Windows `_start` alignment subtract and reactor prologue up to
`initIndex + 1`. This is proof-only evidence. -/
private structure WinPrologueOut {run : Link.HeadlineRun} (code : Link.ReactorCode windowsLink run)
    (steps : Nat) (final : MachState) : Prop where
  /-- step count bounded by prologue length plus one -/
  fewer : steps ≤ (prologue run.rootBytes).length + 1
  /-- execution reaches `final` at `initIndex + 1` -/
  ran :
    windowsTarget.stepN (run.env windowsLink) steps (startState run.loaded) =
      some
        (windowsTarget.withPc final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1)))
  /-- frame invariants hold at `initIndex + 1` -/
  inFrame :
    code.InFrame
      (windowsTarget.withPc final
        (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1)))
  /-- no external events occur during the prologue -/
  world : final.world = []
  /-- the root buffer on the stack is zero-initialized -/
  rootZero :
    final.mem.readBytes (run.rootAddr windowsLink) run.rootBytes = List.replicate run.rootBytes 0
  /-- `rsp` stays within `[rootAddr - 8, stackTop]` throughout -/
  within :
    windowsTarget.SpWithin (run.env windowsLink) (startState run.loaded) steps
      (run.rootAddr windowsLink - 8) run.config.stackTop

/-- Runs `prologue_state` from `initAfterSub run code` for the Windows reactor stub. -/
private theorem windows_prologue_after_sub {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    ∃ final,
      PrologueOut ⟨initAfterSub run code, run.config.stackTop - 8, run.stackLow, run.rootBytes⟩
        final := by
  have fits := windows_stackFits assumptions code
  have hsized := fits.sized
  have habove := fits.above
  have hbelow := fits.below
  have hframe := fits.frame
  have hwrit :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    simpa [startState, Link.HeadlineRun.stackLow,
      show run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
          by omega] using
      (loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)).writable
  exact
    prologue_state (s :=
      ⟨initAfterSub run code, run.config.stackTop - 8, run.stackLow, run.rootBytes⟩)
      ⟨by simp [initAfterSub, MachState.setReg],
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hbelow (by decide)), by
        have hrootEq :
          run.rootAddr windowsLink = run.config.stackTop - 8 - reactorStack run.rootBytes := by
          change run.config.stackTop - (reactorStack run.rootBytes + 8) = _
          omega
        dsimp only
        rw [hrootEq] at hframe
        simp only [Link.HeadlineRun.stackLow] at hframe habove ⊢
        omega,
        Backend.SelTarget.writable_sub hwrit (Nat.le_refl _)
          (by
            simp only [Link.HeadlineRun.stackLow] at habove ⊢
            omega),
        fun _ => rfl⟩

/-- Runs the alignment subtract and reactor prologue of Windows `_start` up to `initIndex + 1`. -/
private theorem windows_prologue_run {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    ∃ (steps : Nat) (final : MachState), WinPrologueOut code steps final := by
  have hsized := (windows_stackFits assumptions code).sized
  have hrootEq :
    run.rootAddr windowsLink = run.config.stackTop - 8 - reactorStack run.rootBytes := by
    change run.config.stackTop - (reactorStack run.rootBytes + 8) = _
    omega
  have hwrit :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    simpa [startState, Link.HeadlineRun.stackLow,
      show run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
          by omega] using
      (loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)).writable
  obtain ⟨subSteps, hsub⟩ := windows_sub_step assumptions code
  obtain ⟨final, pro⟩ := windows_prologue_after_sub assumptions code
  obtain ⟨steps1, run1⟩ :=
    stepWithin_of
      (Backend.SelTarget.RunsIn.machine_le windows_laws windows_oneStep (site :=
        ⟨run.env windowsLink, code.placement, .aluRI .sub .rsp 8 :: reactorInstrs run.stub,
          code.asm, run.config.stackTop - 8 - reactorStack run.rootBytes, run.config.stackTop - 8⟩)
        (slice := ⟨prologue run.rootBytes, 1, initAfterSub run code, final⟩)
        ⟨lift_runsIn pro.ran, fun i hi => by
          change
            (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[1 + i]? =
              some ((prologue run.rootBytes)[i]'hi)
          rw [Nat.add_comm 1 i, List.getElem?_cons_succ]
          simpa using reactorInstrs_pieceAt run.stub i hi,
          windows_reactor_placed code
            (code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ hsub.ran)),
          rfl⟩)
  have ran01 :
    windowsTarget.stepN (run.env windowsLink) (subSteps + steps1) (startState run.loaded) =
      some
        (windowsTarget.withPc final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) :=
    (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) subSteps steps1 _).trans
      (by
        rw [hsub.ran]
        change windowsTarget.stepN (run.env windowsLink) steps1 (initAfterSub run code) = _
        have hrun := run1.ran
        dsimp only [windowsTarget, X64.target, initAfterSub] at hrun ⊢
        simpa [initIndex, Nat.add_comm 1] using hrun)
  have hsubLe := hsub.fewer
  have hfew1 : steps1 ≤ (prologue run.rootBytes).length := run1.fewer
  have hws := hsub.within
  have hwp := run1.within
  rw [← hrootEq] at hws hwp
  exact
    ⟨subSteps + steps1, final, by omega, ran01,
      ⟨pro.exitStatus, by
        change final.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink))
        rw [hrootEq]
        exact pro.rsp, pro.kept, by
        show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
        simpa [Memory.writable, pro.regions, initAfterSub, MachState.setReg] using hwrit,
        pro.defined, code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ ran01)⟩,
      pro.world, by simpa [hrootEq] using pro.rootZero,
      Backend.SelTarget.SpWithin.append (hws.widen (Nat.sub_le _ _) (Nat.le_refl _))
        ⟨_, hsub.ran, hwp.widen (Nat.sub_le _ _) (Nat.sub_le _ _)⟩⟩

/-- The Windows `_start` stub runs from `startState` into the entry of `code.init`. -/
private theorem windows_initEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run)
    (reaches : code.CallReaches code.init) : Link.InitEnters code (winLoopAddr code) := by
  have fits := windows_stackFits assumptions code
  have rootFits := fits.root
  obtain ⟨steps01, final, pro⟩ := windows_prologue_run assumptions code
  obtain ⟨steps2, entry, ent⟩ :=
    windows_reactor_enter assumptions (s := ⟨code.init, _, initIndex run.rootBytes⟩)
      ⟨reaches, pro.inFrame, rfl, reactorInstrs_tail run.stub 0, by
        rw [code.initSym]
        exact reactorInstrs_tail run.stub 1⟩
  have hfew01 := pro.fewer
  have hpos := ent.positive
  have hfew2 := ent.fewer
  have hproLen := prologue_length run.rootBytes
  refine
    ⟨steps01 + steps2, entry, by omega, by
      change steps01 + steps2 ≤ (12 + run.rootBytes / 8 + run.rootBytes % 8) + 1
      omega,
      (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) steps01 steps2 _).trans
        (by
          rw [pro.ran]
          exact ent.ran),
      ent.entered, ent.world.trans pro.world,
      (Link.Memory.readBytes_congr fun i _ => ent.bytes _ (Nat.le_add_right _ _)).trans
        pro.rootZero,
      Backend.SelTarget.SpWithin.append pro.within
        ⟨_, pro.ran, ent.within.widen (Nat.le_refl _) (by omega)⟩⟩

/-- The Windows reactor stub's loop entry calls `code.step`. -/
private theorem windows_stepEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run)
    (reaches : code.CallReaches code.step) :
    Link.StepEnters code (winLoopAddr code) (winStepRet code) 1 := by
  intro state frame atLoop
  have hloopEq :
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
  obtain ⟨steps, entry, ent⟩ :=
    windows_reactor_enter assumptions (s := ⟨code.step, state, loopIndex run.rootBytes + 1⟩)
      ⟨reaches, frame, atLoop.trans hloopEq, reactorInstrs_tail run.stub 3, by
        rw [code.stepSym]
        exact reactorInstrs_tail run.stub 4⟩
  have hfew := ent.fewer
  exact
    ⟨steps, entry, ent.positive, by
      change steps + 1 ≤ 3
      omega, ent.ran, ent.entered, ent.world, ent.bytes, ent.within⟩

/-- The Windows reactor stub's jump after `step` returns reaches `winLoopAddr code`. -/
private theorem windows_stepReturns {run : Link.HeadlineRun}
    (assumptions : run.Assumptions windowsLink.target) (code : Link.ReactorCode windowsLink run) :
    Link.StepReturns code (winStepRet code) (winLoopAddr code) 1 := by
  intro state frame atRet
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
            ⟨windows_reactor_placed code frame.code, frame.running, atRet, stepped⟩).within
        spAt spAt)
  exact
    ⟨steps, _, csOut.fewer, csOut.ran,
      ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl, rfl,
      csOut.within⟩

/-- Reactor execution proofs for `x86_64-windows`, pairing the PE `_start` alignment subtract
with the shared x86-64 reactor prologue, `init`/`step` calls, and loop return. -/
public def windowsReactorRun : Link.ReactorRun windowsLink where
  loopAddr := fun code => winLoopAddr code
  stepRet := fun code => winStepRet code
  tailSteps := fun _ => 1
  frameHoldsRoot := windows_frameHoldsRoot
  start := fun assumptions =>
    ⟨rfl, rfl, by
      change (startState _).regs .rsp = some (BitVec.ofNat 64 _)
      simp [startState, (loadedStackInfo_of (Pe.load_stackPlaced assumptions.loads)).pointer]⟩
  initEnters := windows_initEnters
  stepEnters := windows_stepEnters
  stepReturns := windows_stepReturns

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

/-- A `RunLinked X64.windowsLink run` together with `X64.WindowsIO` and kernel32-thunk
disjointness yields `Headline.Holds` on `X64.windows` via `Compose.link_run_of_code`. -/
private theorem x64_windows_run_holds {run : HeadlineRun}
    (wio : X64.WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (impNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry)
    (ready : RunLinked X64.windowsLink run) :
    Headline.Holds (sourceReactor X64.windows run.meaning run.entry run.oracle)
      (run.machine X64.windowsLink) run.sourceStart (X64.windowsLink.start run.loaded)
      (fun state => ((X64.windowsLink.regs state X64.windowsLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  have h :=
    Compose.link_run_of_code X64.windowsLink_facts (X64.windowsLinkFormat wio impNoC)
      (fun code =>
        reactorSim_of_code
          ⟨X64.windowsLink_facts, fun _ _ _ hload => Pe.load_stackPlaced hload,
            X64.windowsReactorRun, ready.assumptions, ready.linked.stepEvents, code⟩)
      ready
  rwa [X64.windowsLink_target_eq] at h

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
  have hAssump : run.Assumptions X64.windowsLink.target := by
    rw [X64.windowsLink_target_eq]
    exact assumptions
  exact
    x64_windows_run_holds wio (fun _ _ _ hm => by cases hm)
      ⟨hAssump, HeadlineRun.CLinked.of_noC X64.windowsLink_facts rfl rfl hAssump.links⟩

/-- Every `x86_64-windows` program compiled one module at a time and linked with C units or C symbols
into a PE executable, loaded by `ObjectFormat.pe.load`, safely simulates the source reactor on
`X64.windowsSemanticsC` under `X64.WindowsIO` and disjointness of C entries from kernel32 import
thunks. -/
public theorem x64_windows_cheadline : X64.windowsCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions wio sites table hImpNoC
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : run.Assumptions X64.windowsLink.target := by
    rw [X64.windowsLink_target_eq]
    exact assumptions
  exact
    x64_windows_run_holds wio hImpNoC
      ⟨hAssump,
        HeadlineRun.CLinked.of_table X64.windowsLink_facts X64.windowsLink_cfacts
          ⟨by rwa [X64.windowsLink_toolchain_eq], by rwa [X64.windowsLink_toolchain_eq], hAssump⟩⟩

end Millipede.Link.Compose

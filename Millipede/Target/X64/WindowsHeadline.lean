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

private theorem windows_oneStep (env : windowsTarget.Env) (placement : Placement)
    (instrs : List windowsTarget.Instr) (asm : AsmOut) (state : MachState) (pc : Nat)
    (instr : Instr) (next : MachState)
    (placed : windowsTarget.Placed env placement instrs asm state.mem)
    (running : state.exitStatus = none)
    (atPc : state.rip = Backend.SelTarget.codeAddr placement asm pc)
    (atInstr : instrs[pc]? = some instr) (isPlain : X64.target.ctl instr = .plain)
    (stepped : windowsTarget.exec state instr = some next) :
    windowsTarget.RunsToIn env state
      (windowsTarget.withPc next (Backend.SelTarget.codeAddr placement asm (pc + 1))) 1 := by
  have stepCode : windowsTarget.stepCode instrs pc state = some ⟨pc + 1, next⟩ := by
    unfold Backend.SelTarget.stepCode
    rw [atInstr]
    have hctl : windowsTarget.ctl instr = .plain := isPlain
    have hexec : execPlain state state.rip instr = some next := stepped
    dsimp only [windowsTarget, target, ctlOf] at hctl ⊢
    rw [hctl, hexec]
    rfl
  exact windows_codeStep placed running atPc stepCode

private theorem windows_reactor_placed {run : Link.HeadlineRun}
    (code : Link.ReactorCode windowsLink run) {mem : Memory}
    (codeIn : windowsLink.CodeIn (run.env windowsLink) mem code.placement.code) :
    windowsTarget.Placed (run.env windowsLink) code.placement
      (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

private structure WindowsStackFits (run : Link.HeadlineRun) : Prop where
  sized : run.config.stackSize ≤ run.config.stackTop
  above : 8 ≤ run.stackLow
  below : run.config.stackTop ≤ 2 ^ 47
  frameFits : run.stackLow ≤ run.rootAddr windowsLink
  root : run.rootAddr windowsLink + run.rootBytes ≤ run.config.stackTop

private theorem windows_stackFits {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run) :
    WindowsStackFits run := by
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := Pe.load_stackPlaced assumptions.loads
  have hfits := code.initCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  have hroot : run.rootBytes ≤ reactorStack run.rootBytes + 8 := by
    simp [reactorStack, rootReserve, Backend.roundUp16]; omega
  refine ⟨sized, Nat.le_trans (by decide) low, below, ?_, ?_⟩ <;>
    ( simp only [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow] at hfits ⊢
      try rw [hrb]
      omega)

private theorem windows_callee_ok {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run)
    {stubSteps : Nat} {callee : Link.Callee}
    (entryCode : Link.EntryCode windowsLink run code.placement stubSteps callee) :
    Link.ReactorCode.Callee.Ok code callee := by
  obtain ⟨-, -, -, linked⟩ := Link.linkUnits_root assumptions.links
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := Pe.load_stackPlaced assumptions.loads
  have hfits := entryCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  refine
      ⟨⟨entryCode.placed, entryCode.noC, entryCode.room, ?_, ?_⟩, entryCode.hbits,
        entryCode.realises, linked⟩ <;>
    ( simp only [Link.HeadlineRun.rootAddr, Link.HeadlineRun.stackLow] at hfits ⊢
      try rw [hrb]
      omega)

private theorem windows_reactor_aligned {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run) :
    run.rootAddr windowsLink % 16 = 0 := by
  obtain ⟨aligned, sized, -, -, -⟩ := Pe.load_stackPlaced assumptions.loads
  have hfits := code.initCode.fits
  have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
  rw [hrb] at hfits
  have hMod : reactorStack run.rootBytes % 16 = 0 := by
    simp only [reactorStack, rootReserve, Backend.roundUp16]
    omega
  have hLe : reactorStack run.rootBytes + 8 ≤ run.config.stackTop := by
    simp only [windowsLink] at hfits
    omega
  have hTop : run.config.stackTop % 16 = 8 := by simpa using aligned
  change (run.config.stackTop - (reactorStack run.rootBytes + 8)) % 16 = 0
  omega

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
        rw [List.getElem?_cons_succ]; exact reactorInstrs_tail run.stub 2)
  simp only [X64.AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [Backend.SelTarget.codeAddr, ok.1]

private theorem windows_reactor_enter {run : Link.HeadlineRun}
    (assumptions : run.Assumptions X64.windows) (code : Link.ReactorCode windowsLink run)
    {callee : Link.Callee} (reaches : code.CallReaches callee) {state : MachState}
    (frame : code.InFrame state) {pc : Nat}
    (atMove : state.rip = Backend.SelTarget.codeAddr code.placement code.asm (pc + 1))
    (getMove : (reactorInstrs run.stub)[pc]? = some (.movRR .rdi .rsp))
    (getCall : (reactorInstrs run.stub)[pc + 1]? = some (.call callee.sym)) :
    ∃ (steps : Nat) (entry : MachState),
      0 < steps ∧
        steps ≤ 2 ∧
        windowsLink.stepN (run.env windowsLink) steps state = some entry ∧
        code.Entered callee (Backend.SelTarget.codeAddr code.placement code.asm (pc + 3)) entry ∧
        entry.world = state.world ∧
        (∀ a, run.rootAddr windowsLink ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
        windowsLink.SpWithin (run.env windowsLink) state steps (run.rootAddr windowsLink - 8)
          (run.rootAddr windowsLink) := by
  have fits := windows_stackFits assumptions code
  have below := fits.below
  have rootFits := fits.root
  have hFits : Link.StackFits windowsLink run :=
    ⟨fits.sized, fits.above, fits.below, by
      change run.config.stackTop < 2 ^ 64; omega, fits.frameFits, fits.root⟩
  have rootNat : (BitVec.ofNat 64 (run.rootAddr windowsLink)).toNat = run.rootAddr windowsLink := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  let mid : MachState :=
    { state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
      rip := Backend.SelTarget.codeAddr code.placement code.asm (pc + 2) }
  have sp : state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) := frame.sp
  have frameMid : code.InFrame mid := by
    refine
      ⟨frame.running, by
        show mid.regs .rsp = _; simp [mid, MachState.setReg, sp]; rfl, fun r member => ?_,
        frame.stack, frame.defined, frame.code⟩
    have member' : r ∈ Reg.rbp :: calleeSaved := member
    have notRdi : r ≠ .rdi := by
      rintro rfl; exact absurd member' (by decide)
    have kept : (state.regs r).isSome := frame.kept r member
    show (mid.regs r).isSome; simp only [mid, MachState.setReg]; split
    · exact absurd ‹_› notRdi
    · exact kept
  have spIn :
    ∀ st : MachState,
      st.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr windowsLink)) →
        windowsLink.SpIn (run.rootAddr windowsLink - 8) (run.rootAddr windowsLink) st :=
    fun st held =>
    ⟨_, held, by
      erw [rootNat]; omega, by
      erw [rootNat]; omega⟩
  have movExec :
    windowsTarget.exec state (.movRR .rdi .rsp) =
      some
        { state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr windowsLink)) with
          rip := state.rip } := by
    change execPlain state state.rip (.movRR .rdi .rsp) = _; simp [execPlain, sp]; rfl
  obtain ⟨first, fewer, moved, within⟩ :=
    (windows_oneStep (run.env windowsLink) code.placement _ code.asm state (pc + 1) _ _
          (windows_reactor_placed code frame.code) frame.running atMove
          (by
            change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[pc + 1]? = _
            rw [List.getElem?_cons_succ]; exact getMove)
          rfl movExec).within
      (spIn _ sp) (spIn _ frameMid.sp)
  obtain ⟨entry, stepped, entered, world, bytes, within'⟩ :=
    Link.ReactorCode.call_enters windows_laws windows_patterns code hFits reaches
      (windows_reactor_aligned assumptions code) (by decide) frameMid rfl
      (by
        change (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[pc + 2]? = _
        rw [List.getElem?_cons_succ]; exact getCall)
      ⟨.rdi, rfl, by
        show mid.regs .rdi = _; simp [mid, MachState.setReg]; rfl⟩
  refine
    ⟨first + 1, entry, by omega, by omega, ?_, entered, world, fun a above =>
      (bytes a above).trans rfl, Backend.SelTarget.SpWithin.append within moved within'⟩
  refine (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) first 1 state).trans ?_
  rw [moved, Option.bind_some]
  show
    (windowsTarget.step (run.env windowsLink) mid).bind
        (windowsTarget.stepN (run.env windowsLink) 0) =
      _
  rw [show windowsTarget.step (run.env windowsLink) mid = some entry from stepped]; rfl

private structure WindowsAtStart (run : Link.HeadlineRun) : Prop where
  running : (windowsLink.start run.loaded).exitStatus = none
  world : (windowsLink.start run.loaded).world = []
  sp : (windowsLink.start run.loaded).regs .rsp = some (BitVec.ofNat 64 run.config.stackTop)

/-- What `windowsLink` needs to run the Windows reactor on `X64.windows` assumptions. -/
private structure WindowsReactorRun where
  loopAddr : ∀ {run : Link.HeadlineRun}, Link.ReactorCode windowsLink run → BitVec 64
  stepRet : ∀ {run : Link.HeadlineRun}, Link.ReactorCode windowsLink run → BitVec 64
  tailSteps : Nat → Nat
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ windowsLink.stubStack rootBytes
  start : ∀ {run : Link.HeadlineRun}, run.Assumptions X64.windows → WindowsAtStart run
  initEnters :
    ∀ {run : Link.HeadlineRun},
      run.Assumptions X64.windows →
        (code : Link.ReactorCode windowsLink run) →
          code.CallReaches code.init →
            ∃ (steps : Nat) (entry : MachState),
              0 < steps ∧
                steps ≤ (windowsLink.stubSteps run.rootBytes).1 ∧
                windowsLink.stepN (run.env windowsLink) steps (windowsLink.start run.loaded) =
                  some entry ∧
                code.Entered code.init (loopAddr code) entry ∧
                entry.world = (windowsLink.start run.loaded).world ∧
                entry.mem.readBytes (run.rootAddr windowsLink) run.rootBytes =
                  List.replicate run.rootBytes 0 ∧
                windowsLink.SpWithin (run.env windowsLink) (windowsLink.start run.loaded) steps
                  (run.rootAddr windowsLink - 8) run.config.stackTop
  stepEnters :
    ∀ {run : Link.HeadlineRun},
      run.Assumptions X64.windows →
        (code : Link.ReactorCode windowsLink run) →
          code.CallReaches code.step →
            {state : MachState} →
              code.InFrame state →
                windowsLink.pc state = loopAddr code →
                ∃ (steps : Nat) (entry : MachState),
                  0 < steps ∧
                    steps + 1 ≤ tailSteps run.rootBytes ∧
                    windowsLink.stepN (run.env windowsLink) steps state = some entry ∧
                    code.Entered code.step (stepRet code) entry ∧
                    entry.world = state.world ∧
                    (∀ a, run.rootAddr windowsLink ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
                    windowsLink.SpWithin (run.env windowsLink) state steps
                      (run.rootAddr windowsLink - 8) (run.rootAddr windowsLink)
  stepReturns :
    ∀ {run : Link.HeadlineRun},
      run.Assumptions X64.windows →
        (code : Link.ReactorCode windowsLink run) →
          (state : MachState) →
          code.InFrame state →
            windowsLink.pc state = stepRet code →
            ∃ (steps : Nat) (next : MachState),
              steps ≤ 1 ∧
                windowsLink.stepN (run.env windowsLink) steps state = some next ∧
                code.InFrame next ∧
                windowsLink.pc next = loopAddr code ∧
                next.world = state.world ∧
                (∀ a, run.rootAddr windowsLink ≤ a → next.mem.bytes a = state.mem.bytes a) ∧
                windowsLink.SpWithin (run.env windowsLink) state steps (run.rootAddr windowsLink)
                  (run.rootAddr windowsLink)

private def initAfterSub (run : Link.HeadlineRun) (code : Link.ReactorCode windowsLink run) :
    MachState :=
  { (startState run.loaded).setReg .rsp (BitVec.ofNat 64 (run.config.stackTop - 8)) with
    rip := Backend.SelTarget.codeAddr code.placement code.asm 1,
    flags := (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags }

private theorem windows_initPrologue {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) :
    ∃ (subSteps steps1 : Nat) (final : MachState),
      subSteps ≤ 1 ∧
        steps1 ≤ (prologue run.rootBytes).length ∧
        windowsTarget.stepN (run.env windowsLink) subSteps (startState run.loaded) =
          some (initAfterSub run code) ∧
        windowsTarget.stepN (run.env windowsLink) steps1 (initAfterSub run code) =
          some
            (windowsTarget.withPc final
              (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) ∧
        final.exitStatus = none ∧
        final.regs .rsp =
          some (BitVec.ofNat 64 (run.config.stackTop - 8 - reactorStack run.rootBytes)) ∧
        (∀ r ∈ X64.target.keptRegs, (final.regs r).isSome = true) ∧
        final.mem.regions = (startState run.loaded).mem.regions ∧
        (∀ a, final.undef a = false) ∧
        final.world = (startState run.loaded).world ∧
        final.mem.readBytes (run.config.stackTop - 8 - reactorStack run.rootBytes) run.rootBytes =
          List.replicate run.rootBytes 0 ∧
        windowsTarget.SpWithin (run.env windowsLink) (startState run.loaded) subSteps
          (run.config.stackTop - 8 - reactorStack run.rootBytes) run.config.stackTop ∧
        windowsTarget.SpWithin (run.env windowsLink) (initAfterSub run code) steps1
          (run.config.stackTop - 8 - reactorStack run.rootBytes) (run.config.stackTop - 8) := by
  have fits := windows_stackFits assumptions code
  obtain ⟨-, sized, -, pointer, writable⟩ := Pe.load_stackPlaced assumptions.loads
  obtain ⟨sized, above, below, frameFits, root⟩ := fits
  have stackStart :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    show
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
    exact writable
  have top8Lt : run.config.stackTop - 8 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt below (by decide))
  have topNat : (BitVec.ofNat 64 run.config.stackTop).toNat = run.config.stackTop := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt below (by decide))]
  have top8Nat : (BitVec.ofNat 64 (run.config.stackTop - 8)).toNat = run.config.stackTop - 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans top8Lt (by decide))]
  let afterSub0 : MachState :=
    { (startState run.loaded).setReg .rsp (BitVec.ofNat 64 (run.config.stackTop - 8)) with
      flags := (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).flags }
  let afterSub : MachState := initAfterSub run code
  have sp0 : (startState run.loaded).regs .rsp = some (BitVec.ofNat 64 run.config.stackTop) := by
    simp [startState, pointer]
  have subExec :
    windowsTarget.exec (startState run.loaded) (.aluRI .sub .rsp 8) = some afterSub0 := by
    change execPlain (startState run.loaded) (startState run.loaded).rip (.aluRI .sub .rsp 8) = _
    have hSub :
      (AluOp.sub.eval (BitVec.ofNat 64 run.config.stackTop) (BitVec.ofInt 64 8)).value =
        some (BitVec.ofNat 64 (run.config.stackTop - 8)) := by
      simp only [AluOp.eval]; congr 1; apply BitVec.eq_of_toNat_eq
      have h8 : (BitVec.ofInt 64 8).toNat = 8 := rfl
      rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr
            (by
              rw [topNat, h8]; omega)),
        topNat, top8Nat, h8]
    simp only [execPlain, sp0, bind, Option.bind]; rw [hSub]; rfl
  obtain ⟨subSteps, hsubLe, ranSub, withinSub⟩ :=
    (windows_oneStep (run.env windowsLink) code.placement _ code.asm (startState run.loaded) 0
          (.aluRI .sub .rsp 8) _ (windows_reactor_placed code code.codeIn) rfl code.start.symm rfl
          rfl subExec).within
      (low := run.config.stackTop - 8 - reactorStack run.rootBytes) (high := run.config.stackTop)
      ⟨_, sp0, by
        erw [topNat]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _), by
        erw [topNat]; exact Nat.le_refl _⟩
      ⟨BitVec.ofNat 64 (run.config.stackTop - 8), by
        show afterSub.regs .rsp = _; simp [afterSub, initAfterSub, MachState.setReg]; rfl, by
        erw [top8Nat]; exact Nat.sub_le _ _, by
        erw [top8Nat]; omega⟩
  have stackAfterSub :
    afterSub.mem.writable run.stackLow ((run.config.stackTop - 8) - run.stackLow) = true :=
    Backend.SelTarget.writable_sub stackStart (by omega) (by omega)
  have rootIs :
    run.rootAddr windowsLink = run.config.stackTop - 8 - reactorStack run.rootBytes := by
    have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
    simp only [Link.HeadlineRun.rootAddr, windowsLink, hrb]; omega
  obtain ⟨final, run1, rsp1, kept1, regions1, undef1, world1, exit1, root1⟩ :=
    prologue_state (start := afterSub) (top := run.config.stackTop - 8) (low := run.stackLow)
      (rootBytes := run.rootBytes)
      (by
        show afterSub.regs .rsp = _; simp [afterSub, initAfterSub, MachState.setReg])
      top8Lt
      (by
        simp only [Link.HeadlineRun.stackLow] at *; omega)
      stackAfterSub (fun _ => rfl)
  obtain ⟨steps1, fewer1, ran1, within1⟩ :=
    Backend.SelTarget.RunsIn.machine_le windows_laws windows_oneStep (env := run.env windowsLink)
      (placement := code.placement) (instrs := .aluRI .sub .rsp 8 :: reactorInstrs run.stub) (asm :=
      code.asm) (lift_runsIn run1) (start := 1)
      (fun i hi => by
        change
          (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[1 + i]? =
            some ((prologue run.rootBytes)[i]'hi)
        rw [Nat.add_comm 1 i, List.getElem?_cons_succ]
        have hp := reactorInstrs_pieceAt run.stub i hi; rw [Nat.zero_add] at hp; exact hp)
      (windows_reactor_placed code
        (code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ ranSub)))
      rfl
  exact
    ⟨subSteps, steps1, final, hsubLe, fewer1, ranSub, Nat.add_comm 1 _ ▸ ran1, exit1, rsp1, kept1,
      regions1, undef1, world1, root1, withinSub, within1⟩

private theorem windows_initEnters {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) (reaches : code.CallReaches code.init) :
    ∃ (steps : Nat) (entry : MachState),
      0 < steps ∧
        steps ≤ (windowsLink.stubSteps run.rootBytes).1 ∧
        windowsLink.stepN (run.env windowsLink) steps (windowsLink.start run.loaded) = some entry ∧
        code.Entered code.init
          (Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 1)) entry ∧
        windowsLink.world entry = (windowsLink.start run.loaded).world ∧
        (windowsLink.mem entry).readBytes (run.rootAddr windowsLink) run.rootBytes =
          List.replicate run.rootBytes 0 ∧
        windowsLink.SpWithin (run.env windowsLink) (windowsLink.start run.loaded) steps
          (run.rootAddr windowsLink - 8) run.config.stackTop := by
  have fits := windows_stackFits assumptions code
  obtain ⟨-, sized, -, pointer, writable⟩ := Pe.load_stackPlaced assumptions.loads
  obtain ⟨sized, above, below, frameFits, root⟩ := fits
  have initFits := code.initCode.fits
  have rootIs :
    run.rootAddr windowsLink = run.config.stackTop - 8 - reactorStack run.rootBytes := by
    have hrb : run.rootBytes windowsLink.width = run.rootBytes := rfl
    simp only [Link.HeadlineRun.rootAddr, windowsLink, hrb]; omega
  have stackStart :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    show
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
    exact writable
  obtain
    ⟨subSteps, steps1, final, hsubLe, fewer1, ranSub', ran1', exit1, rsp1, kept1, regions1, undef1,
      world1, root1, withinSub, within1⟩ :=
    windows_initPrologue assumptions code
  have ran01 :
    windowsTarget.stepN (run.env windowsLink) (subSteps + steps1) (startState run.loaded) =
      some
        (windowsTarget.withPc final
          (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) :=
    (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) subSteps steps1
          (startState run.loaded)).trans
      (by
        rw [ranSub']; dsimp only [Option.bind]; exact ran1')
  have frame1 :
    code.InFrame
      (windowsTarget.withPc final
        (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes + 1))) :=
    ⟨exit1, by
      rw [← rootIs] at rsp1; exact rsp1, kept1, by
      show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
      simpa [Memory.writable, regions1, MachState.setReg] using stackStart, undef1,
      code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ ran01)⟩
  obtain ⟨steps2, entry, positive, fewer2, ran2, entered, world2, bytes2, within2⟩ :=
    windows_reactor_enter assumptions code reaches frame1 rfl (reactorInstrs_tail run.stub 0)
      (by
        rw [code.initSym]; exact reactorInstrs_tail run.stub 1)
  refine ⟨subSteps + steps1 + steps2, entry, by omega, ?_, ?_, entered, world2.trans world1, ?_, ?_⟩
  · show subSteps + steps1 + steps2 ≤ (windowsLink.stubSteps run.rootBytes).1
    have := Nat.le_trans fewer1 (Nat.le_of_eq (prologue_length run.rootBytes))
    change subSteps + steps1 + steps2 ≤ (12 + run.rootBytes / 8 + run.rootBytes % 8) + 1; omega
  · exact
      (Backend.SelTarget.stepN_add windowsTarget (run.env windowsLink) (subSteps + steps1) steps2
            (startState run.loaded)).trans
        (by
          rw [ran01]; dsimp only [Option.bind]; exact ran2)
  · exact
      (Link.Memory.readBytes_congr fun i _ => bytes2 _ (Nat.le_add_right _ _)).trans
        (by
          rw [← rootIs] at root1; exact root1)
  · rw [← rootIs] at within1 withinSub
    exact
      Backend.SelTarget.SpWithin.append
        (Backend.SelTarget.SpWithin.append (withinSub.widen (Nat.sub_le _ _) (Nat.le_refl _))
          ranSub' (within1.widen (Nat.sub_le _ _) (by omega)))
        ran01
        (within2.widen (Nat.le_refl _)
          (by
            rw [rootIs]; omega))

private theorem windows_stepReturns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) (state : MachState) (frame : code.InFrame state)
    (atRet :
      windowsLink.pc state =
        Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 4)) :
    ∃ (steps : Nat) (next : MachState),
      steps ≤ 1 ∧
        windowsLink.stepN (run.env windowsLink) steps state = some next ∧
        code.InFrame next ∧
        windowsLink.pc next =
          Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) ∧
        next.world = state.world ∧
        (∀ a, run.rootAddr windowsLink ≤ a → next.mem.bytes a = state.mem.bytes a) ∧
        windowsLink.SpWithin (run.env windowsLink) state steps (run.rootAddr windowsLink)
          (run.rootAddr windowsLink) := by
  obtain ⟨sized, above, below, frameFits, root⟩ := windows_stackFits assumptions code
  have jumpAt :
    (.aluRI .sub .rsp 8 :: reactorInstrs run.stub :
          List windowsTarget.Instr)[loopIndex run.rootBytes + 4]? =
      some (.jmp 0) := by
    change
      (.aluRI .sub .rsp 8 :: reactorInstrs run.stub : List Instr)[loopIndex run.rootBytes + 4]? = _
    rw [List.getElem?_cons_succ]; exact reactorInstrs_tail run.stub 5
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
    rw [h']; rfl
  have stepped :
    windowsTarget.stepCode (.aluRI .sub .rsp 8 :: reactorInstrs run.stub)
        (loopIndex run.rootBytes + 4) state =
      some { pc := loopIndex run.rootBytes + 1, state } := by
    have hstep :
      windowsTarget.stepCode (.aluRI .sub .rsp 8 :: reactorInstrs run.stub)
          (loopIndex run.rootBytes + 4) state =
        Option.map (fun target => { pc := target, state := state })
          (windowsTarget.labelIndex (.aluRI .sub .rsp 8 :: reactorInstrs run.stub) 0) := by
      unfold Backend.SelTarget.stepCode; rw [jumpAt]; rfl
    rw [hstep, hlab]; rfl
  have rootNat : (BitVec.ofNat 64 (run.rootAddr windowsLink)).toNat = run.rootAddr windowsLink := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have spAt : windowsLink.SpIn (run.rootAddr windowsLink) (run.rootAddr windowsLink) state :=
    ⟨_, frame.sp, by
      erw [rootNat]; exact Nat.le_refl _, by
      erw [rootNat]; exact Nat.le_refl _⟩
  obtain ⟨steps, fewer, ran, within⟩ :=
    (windows_codeStep (windows_reactor_placed code frame.code) frame.running atRet stepped).within
      spAt spAt
  exact
    ⟨steps, _, fewer, ran,
      ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl,
      fun _ _ => rfl, within⟩

/-- **x86-64 Windows runs its own reactor.** -/
private def windowsReactorRun : WindowsReactorRun where
  loopAddr {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 1)
  stepRet {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 4)
  tailSteps rootBytes := (reactorSteps rootBytes).2
  frameHoldsRoot rootBytes := by
    change rootBytes ≤ reactorStack rootBytes + 8
    simp [reactorStack, rootReserve, Backend.roundUp16]; omega
  start {run} assumptions := by
    obtain ⟨-, -, -, pointer, -⟩ := Pe.load_stackPlaced assumptions.loads
    exact
      ⟨rfl, rfl, by
        show (startState run.loaded).regs .rsp = _; simp [startState, pointer]⟩
  initEnters := windows_initEnters
  stepEnters {run} assumptions code reaches {state} frame atLoop := by
    obtain ⟨steps, entry, positive, fewer, ran, entered, world, bytes, within⟩ :=
      windows_reactor_enter assumptions code reaches frame
        (atLoop.trans (windows_reactor_addr_loop code)) (reactorInstrs_tail run.stub 3)
        (by
          rw [code.stepSym]; exact reactorInstrs_tail run.stub 4)
    exact
      ⟨steps, entry, positive, by
        show steps + 1 ≤ 3; omega, ran, entered, world, bytes, within⟩
  stepReturns := windows_stepReturns

/-- `windowsLink` semantics are deterministic once the environment `(machEnv, loaded)` is fixed. -/
private theorem windows_deterministic (env : windowsLink.Env) :
    (windowsLink.semanticsOn env).Deterministic
    where
  step h1 h2 := by
    obtain rfl : _ = _ := Option.some.inj (h1.1.symm.trans h2.1)
    exact ⟨List.append_cancel_left (h1.2.symm.trans h2.2), rfl⟩
  haltedNoStep halted step := by
    have hNone : windowsStep env.1 env.2 _ = none := windowsStep_ended halted
    have hSome : windowsStep env.1 env.2 _ = some _ := step.1
    rw [hNone] at hSome; cases hSome

private theorem windows_stepN_events {env : windowsTarget.Env}
    (adds : windowsLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state next : windowsTarget.State},
      state.exitStatus = none →
        windowsLink.stepN env steps state = some next →
        ∃ events, next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome
  | 0, _, _, hrun, h => by
    cases h
    exact ⟨[], by simp, by simp [Link.StepEvents, Link.Reactor.cutAtExit, hrun]⟩
  | n + 1, state, next, hrun, h => by
    simp only [Backend.SelTarget.stepN, Option.bind] at h
    cases hs : windowsTarget.step env state with
    | none =>
      rw [hs] at h; cases h
    | some mid =>
      rw [hs] at h
      obtain ⟨_, ev1, hw1, hse1⟩ := adds state mid hs
      by_cases hex : mid.exitStatus.isSome = true
      · cases n with
        | zero =>
          change mid.world = state.world ++ ev1 at hw1
          cases h; exact ⟨ev1, hw1, hse1⟩
        | succ m =>
          have hnone : windowsTarget.step env mid = none := windowsStep_ended hex
          simp [Backend.SelTarget.stepN, hnone] at h
      · have hrun' : mid.exitStatus = none := by cases hm : mid.exitStatus <;> simp_all
        obtain ⟨ev2, hw2, hse2⟩ := windows_stepN_events adds hrun' h
        change mid.world = state.world ++ ev1 at hw1
        have hfalse : (windowsLink.exitStatus mid).isSome = false := by
          change mid.exitStatus.isSome = false; simp [hrun']
        rw [hfalse] at hse1
        exact
          ⟨ev1 ++ ev2, by rw [hw2, hw1, List.append_assoc], by
            simp only [Link.StepEvents] at hse1 hse2 ⊢
            rw [Link.cutAtExit_append ev2 hse1, hse2]⟩

private theorem windows_starN_of_stepN {env : windowsTarget.Env}
    (adds : windowsLink.StepsAddEvent env) :
    ∀ {steps : Nat} {state next : windowsTarget.State},
      windowsLink.stepN env steps state = some next →
        ∃ events,
          next.world = state.world ++ events ∧
            (windowsLink.semanticsOn env).StarN steps state events next
  | 0, state, next, h => by
    cases h; exact ⟨[], by simp, .refl _⟩
  | n + 1, state, next, h => by
    simp only [Backend.SelTarget.stepN, Option.bind] at h
    cases hs : windowsTarget.step env state with
    | none =>
      rw [hs] at h; cases h
    | some mid =>
      rw [hs] at h
      obtain ⟨_, ev1, hw1, -⟩ := adds state mid hs
      obtain ⟨ev2, hw2, star⟩ := windows_starN_of_stepN adds h
      change mid.world = state.world ++ ev1 at hw1
      exact ⟨ev1 ++ ev2, by rw [hw2, hw1, List.append_assoc], .step ⟨hs, hw1⟩ star⟩

private theorem windows_rootMemView {run : Link.HeadlineRun}
    {code : Link.ReactorCode windowsLink run} {callee : Link.Callee} {entry : MachState}
    {ret : BitVec 64} (fits : WindowsStackFits run) (ok : Link.ReactorCode.Callee.Ok code callee)
    (entered : code.Entered callee ret entry) :
    (run.entrySp windowsLink).toNat = run.rootAddr windowsLink - 8 ∧
      MemView (Link.rootView (windowsLink.mem entry) (run.rootAddr windowsLink) run.rootBytes)
        (windowsLink.mem entry)
        (fun a => false || Link.callStack windowsLink (run.entrySp windowsLink) callee.need a) := by
  have hlo : 8 ≤ run.stackLow := ok.reaches.above
  have hfits : run.stackLow + callee.need ≤ run.rootAddr windowsLink := ok.reaches.fits
  have hroom : 8 ≤ callee.need := ok.reaches.room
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
  let linMem := Link.rootView (windowsLink.mem entry) (run.rootAddr windowsLink) run.rootBytes
  have memOk :
    ∀ {a},
      linMem.readable a 1 = true →
        (run.rootAddr windowsLink ≤ a ∧ a < run.rootAddr windowsLink + run.rootBytes) ∧
          (windowsLink.mem entry).writable a 1 = true :=
    fun {a} hr =>
    let ⟨lo, hi⟩ : run.rootAddr windowsLink ≤ a ∧ a < run.rootAddr windowsLink + run.rootBytes := by
      simpa [linMem, Link.rootView, Memory.readable, Region.contains] using hr
    ⟨⟨lo, hi⟩, Backend.SelTarget.writable_sub entered.stack (by omega) (by omega)⟩
  refine
    ⟨spNat, fun _ _ => rfl, fun a hr => ?_, fun a hw => (memOk (Memory.readable_of_writable hw)).2⟩
  obtain ⟨⟨_, _⟩, w⟩ := memOk hr
  refine ⟨Memory.readable_of_writable w, ?_⟩
  simp only [Link.callStack, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, spNat]
  rw [show windowsLink.retBytes = 8 from rfl]; omega

private theorem windows_callRuns {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) {callee : Link.Callee} {entry : MachState}
    {ret : BitVec 64} {root : Core.Val} {bytes : List UInt8} {world : World} {r : Core.CallResult}
    (ok : Link.ReactorCode.Callee.Ok code callee) (entered : code.Entered callee ret entry)
    (hworld : windowsLink.world entry = world)
    (encoded : run.entry.root.encode .w64 root = some bytes)
    (held : (windowsLink.mem entry).readBytes (run.rootAddr windowsLink) bytes.length = bytes)
    (called : callee.meaning [root] world = some r) :
    ∃ (steps : Nat) (final : MachState),
      windowsLink.stepN (run.env windowsLink) steps entry = some final ∧
        (∀ bound, callee.cost = some bound → steps ≤ bound) ∧
        windowsLink.SpWithin (run.env windowsLink) entry steps
          (run.rootAddr windowsLink - callee.need) (run.rootAddr windowsLink) ∧
        ((code.InFrame final ∧
            windowsLink.pc final = ret ∧
            windowsLink.world final = r.world ∧
            ∀ root',
              r.finals = [root'] →
                ∃ bytes',
                  run.entry.root.encode .w64 root' = some bytes' ∧
                    (windowsLink.mem final).readBytes (run.rootAddr windowsLink) bytes'.length =
                      bytes') ∨
          ((windowsLink.exitStatus final).isSome = true ∧
            windowsLink.world final <+: r.world)) := by
  have fits := windows_stackFits assumptions code
  have hlo : 8 ≤ run.stackLow := ok.reaches.above
  have hfits : run.stackLow + callee.need ≤ run.rootAddr windowsLink := ok.reaches.fits
  have hroom : 8 ≤ callee.need := ok.reaches.room
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := fits.below
  have hroot : run.rootAddr windowsLink + run.rootBytes ≤ run.config.stackTop := fits.root
  obtain ⟨spNat, view⟩ := windows_rootMemView fits ok entered
  have length : bytes.length = run.rootBytes :=
    (Core.Layout.roundTrip .w64 run.entry.root root bytes encoded).1
  let linMem := Link.rootView (windowsLink.mem entry) (run.rootAddr windowsLink) run.rootBytes
  have argsNat :
    [BitVec.ofNat 64 (run.rootAddr windowsLink)].map BitVec.toNat = [run.rootAddr windowsLink] := by
    simp [Nat.mod_eq_of_lt (show run.rootAddr windowsLink < 2 ^ 64 by omega)]
  have viewIs :
    Lower.callView .w64 run.entry.reactorSig Link.reactorConvention [root]
        [run.rootAddr windowsLink] linMem =
      ⟨true, [⟨run.rootAddr windowsLink, bytes.length, true⟩]⟩ :=
    Link.callView_root encoded ((Link.Memory.readBytes_congr fun _ _ => rfl).trans held)
      (by simp [linMem, Link.rootView, Memory.writable, Region.contains, length])
      (by
        rw [length]; have hwb : Core.Width.w64.bits = 64 := rfl; rw [hwb]; omega)
  have notHidden : Lower.Convention.hiddenOf windowsLink.width run.entry.reactorSig = false := by
    erw [Lower.Convention.hiddenOf, ok.conv]; rfl
  obtain ⟨outcome, steps, final, represents, ran, exit, within, cost⟩ :=
    ok.realises entry (run.entrySp windowsLink) ret [BitVec.ofNat 64 (run.rootAddr windowsLink)]
      linMem (fun _ => false) Link.reactorConvention [root] r entered.code
      (notHidden ▸ entered.entryOk) view entered.defined ok.conv (by erw [argsNat, viewIs])
      (hworld ▸ called)
  erw [argsNat, viewIs] at represents
  rw [spNat,
    show
      run.rootAddr windowsLink - 8 + windowsLink.retBytes - callee.need =
        run.rootAddr windowsLink - callee.need
      by
      change _ + 8 - _ = _; omega,
    show run.rootAddr windowsLink - 8 + windowsLink.retBytes = run.rootAddr windowsLink by
      change _ + 8 = _; omega] at within
  rcases exit with returned | ended
  · exact
      ⟨steps, final, ran, cost, within,
        .inl
          ⟨⟨returned.running, by
              have hsp : windowsLink.regs final windowsLink.sp = _ := returned.spKept
              rw [hsp, Link.HeadlineRun.entrySp]; exact congrArg some (BitVec.sub_add_cancel _ _),
              fun reg m => returned.kept reg m ▸ entered.entryOk.keptDefined reg m, by
              have hreg := returned.regions
              change final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
              simp only [Memory.writable]; change final.mem.regions = entry.mem.regions at hreg
              rw [hreg]; exact entered.stack, returned.defined,
              entered.code.of_kept (Backend.SelTarget.MemKept.of_stepN windows_laws _ ran)⟩,
            returned.pc, by
            change windowsTarget.world final = r.world; exact returned.world.trans represents.world,
            fun root' finals =>
            let ⟨bytes', encoded', held'⟩ := Link.finalsRepresent_root (finals ▸ represents.finals)
            ⟨bytes', encoded',
              (Link.Memory.readBytes_congr fun i hi =>
                    returned.mem (run.rootAddr windowsLink + i)
                      (by
                        simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                          spNat]
                        rw [show windowsLink.retBytes = 8 from rfl]; omega)).trans
                held'⟩⟩⟩
  · exact
      ⟨steps, final, ran, cost, within,
        .inr
          ⟨ended.ended, by
            have hp := ended.eventsPrefix; rw [represents.world] at hp; exact hp⟩⟩

private theorem windows_afterCall {run : Link.HeadlineRun}
    (adds : windowsLink.StepsAddEvent (run.env windowsLink))
    (code : Link.ReactorCode windowsLink run) {steps : Nat} {state final : MachState}
    {world : World} {r : Core.CallResult} {root' : Core.Val} (hrun : state.exitStatus = none)
    (hworld : windowsLink.world state = world)
    (ran : windowsLink.stepN (run.env windowsLink) steps state = some final)
    (ends :
      (code.InFrame final ∧
          windowsLink.pc final = windowsReactorRun.loopAddr code ∧
          windowsLink.world final = r.world ∧
          ∃ bytes',
            run.entry.root.encode .w64 root' = some bytes' ∧
              (windowsLink.mem final).readBytes (run.rootAddr windowsLink) bytes'.length = bytes') ∨
        ((windowsLink.exitStatus final).isSome = true ∧ windowsLink.world final <+: r.world))
    (hspIn : windowsLink.SpIn code.lowest run.config.stackTop final) :
    (run.machine windowsLink).StarN steps state
        (Link.Reactor.cutAtExit Backend.linuxExits (r.world.drop world.length)).1 final ∧
      code.Match (windowsReactorRun.loopAddr code)
        (if (Link.Reactor.cutAtExit Backend.linuxExits (r.world.drop world.length)).2 then
          .ended
            (world ++ (Link.Reactor.cutAtExit Backend.linuxExits (r.world.drop world.length)).1)
        else .running root' r.world)
        final := by
  obtain ⟨ev, grown, cut⟩ := windows_stepN_events adds hrun ran
  obtain ⟨ev', grown', star⟩ := windows_starN_of_stepN adds ran
  change final.world = state.world ++ ev at grown
  change final.world = state.world ++ ev' at grown'
  obtain rfl : ev' = ev := List.append_cancel_left (grown'.symm.trans grown)
  change state.world = world at hworld
  rw [hworld] at grown
  rcases ends with ⟨frame, atLoop, lastWorld, held⟩ | ⟨ended, othersIs⟩
  · change final.world = r.world at lastWorld
    have hdrop : List.drop world.length r.world = ev' := by
      have h1 := congrArg (List.drop world.length) (lastWorld.symm.trans grown)
      simpa [List.drop_left] using h1
    have hrun' : final.exitStatus = none := frame.running
    have hcut :
      Link.Reactor.cutAtExit Backend.linuxExits (r.world.drop world.length) = (ev', false) := by
      change
        Link.Reactor.cutAtExit Backend.linuxExits (List.drop world.length r.world) = (ev', false)
      rw [hdrop, cut, hrun']; rfl
    rw [hcut]; exact ⟨star, frame, atLoop, lastWorld, held⟩
  · obtain ⟨others, othersIs'⟩ := othersIs
    have hcut :
      Link.Reactor.cutAtExit Backend.linuxExits (r.world.drop world.length) = (ev', true) := by
      change final.world ++ others = r.world at othersIs'
      rw [← othersIs', grown, List.append_assoc, List.drop_left]
      have hended : final.exitStatus.isSome = true := ended
      exact Link.cutAtExit_ended_append others (by rw [cut, hended])
    rw [hcut]
    exact ⟨star, ended, grown, hspIn⟩

private theorem windows_stepN_add {env : windowsTarget.Env} {a b : Nat}
    {s m t : windowsTarget.State} (h1 : windowsLink.stepN env a s = some m)
    (h2 : windowsLink.stepN env b m = some t) : windowsLink.stepN env (a + b) s = some t := by
  change windowsTarget.stepN env (a + b) s = some t
  rw [Backend.SelTarget.stepN_add, show windowsTarget.stepN env a s = some m from h1,
    Option.bind_some]
  exact h2

private theorem windows_answers_init {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (adds : windowsLink.StepsAddEvent (run.env windowsLink))
    (code : Link.ReactorCode windowsLink run) {root : Core.Val} {world : World}
    {next : Link.Reactor.State} {state : MachState} {events : List Event}
    (matched : code.Match (windowsReactorRun.loopAddr code) (.beforeInit root world) state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.beforeInit root world) =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine windowsLink).StarN steps state events state' ∧
        code.Match (windowsReactorRun.loopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        windowsLink.SpWithin (run.env windowsLink) state steps code.lowest run.config.stackTop := by
  have fits := windows_stackFits assumptions code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have initLow : code.lowest ≤ run.rootAddr windowsLink - code.init.need :=
    Nat.sub_le_sub_left (Nat.le_max_left _ _) _
  obtain ⟨rfl, rfl, zero⟩ := matched
  obtain ⟨root', world', called, tr⟩ := Link.Reactor.call_some stepped; cases tr
  have started := windowsReactorRun.start assumptions
  have initOk := windows_callee_ok assumptions code code.initCode
  obtain ⟨steps1, entry, pos, fewer1, ran1, entered, world1, zeroBytes, within1⟩ :=
    windowsReactorRun.initEnters assumptions code initOk.reaches
  obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
    windows_callRuns assumptions code initOk entered
      (by
        change entry.world = _; rw [world1, started.world])
      zero
      (by
        rw [List.length_replicate]; exact zeroBytes)
      (by
        rw [code.initCode.meaning, code.initSym]; exact called)
  have ran12 := windows_stepN_add ran1 ran2
  obtain ⟨star, matched'⟩ :=
    windows_afterCall adds code started.running started.world ran12
      (ends.imp (fun ⟨f, l, w, fn⟩ => ⟨f, l, w, fn root' (by rfl)⟩) id)
      ((within2 steps2 final (Nat.le_refl _) ran2).widen initLow rootBelow)
  dsimp only at matched'
  exact
    ⟨steps1 + steps2, final, by omega, star, matched', fun bound hb =>
      let ⟨c, costIs, hfits⟩ := code.initCode.steps bound hb
      Nat.le_trans (Nat.add_le_add fewer1 (cost2 c costIs)) hfits,
      Backend.SelTarget.SpWithin.append
        (within1.widen (Nat.le_trans initLow (Nat.sub_le_sub_left initOk.reaches.room _))
          (Nat.le_refl _))
        ran1 (within2.widen initLow rootBelow)⟩

private theorem windows_answers_running {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (adds : windowsLink.StepsAddEvent (run.env windowsLink))
    (code : Link.ReactorCode windowsLink run) {root : Core.Val} {world : World}
    {next : Link.Reactor.State} {state : MachState} {events : List Event}
    (matched : code.Match (windowsReactorRun.loopAddr code) (.running root world) state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry
          (.running root world) =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine windowsLink).StarN steps state events state' ∧
        code.Match (windowsReactorRun.loopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        windowsLink.SpWithin (run.env windowsLink) state steps code.lowest run.config.stackTop := by
  have fits := windows_stackFits assumptions code
  have rootBelow : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  have stepLow : code.lowest ≤ run.rootAddr windowsLink - code.step.need :=
    Nat.sub_le_sub_left (Nat.le_max_right _ _) _
  obtain ⟨frame, atLoop, atWorld, bytes, encoded, held⟩ := matched
  obtain ⟨root', world', called, tr⟩ := Link.Reactor.call_some stepped; cases tr
  have stepOk := windows_callee_ok assumptions code code.stepCode
  obtain ⟨steps1, entry, pos, fewer1, ran1, entered, world1, bytesKept, within1⟩ :=
    windowsReactorRun.stepEnters assumptions code stepOk.reaches frame atLoop
  obtain ⟨steps2, final, ran2, cost2, within2, ends⟩ :=
    windows_callRuns assumptions code stepOk entered
      (by
        change entry.world = world; change entry.world = state.world at world1
        change state.world = world at atWorld; exact world1.trans atWorld)
      encoded
      ((Link.Memory.readBytes_congr fun i _ =>
            bytesKept (run.rootAddr windowsLink + i) (Nat.le_add_right _ _)).trans
        held)
      (by
        rw [code.stepCode.meaning, code.stepSym]; exact called)
  have ran12 := windows_stepN_add ran1 ran2
  have within12 :=
    Backend.SelTarget.SpWithin.append
      (within1.widen (Nat.le_trans stepLow (Nat.sub_le_sub_left stepOk.reaches.room _)) rootBelow)
      ran1 (within2.widen stepLow rootBelow)
  rcases ends with ⟨frame2, rip2, world2, finals2⟩ | ended
  · obtain ⟨steps3, next, fewer3, ran3, frame3, atLoop3, world3, mem3, within3⟩ :=
      windowsReactorRun.stepReturns assumptions code final frame2 rip2
    have ran123 := windows_stepN_add ran12 ran3
    obtain ⟨star, matched'⟩ :=
      windows_afterCall adds code frame.running atWorld ran123
        (.inl
          ⟨frame3, atLoop3, world3.trans world2,
            (finals2 root' rfl).imp fun _ ⟨e, h'⟩ =>
              ⟨e,
                (Link.Memory.readBytes_congr fun i _ =>
                      mem3 (run.rootAddr windowsLink + i) (Nat.le_add_right _ _)).trans
                  h'⟩⟩)
        ⟨_, frame3.sp, by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt
              (Nat.lt_of_le_of_lt rootBelow (Nat.lt_of_le_of_lt fits.below (by decide)))]
          exact Nat.le_trans stepLow (Nat.sub_le _ _), by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt
              (Nat.lt_of_le_of_lt rootBelow (Nat.lt_of_le_of_lt fits.below (by decide)))]
          exact rootBelow⟩
    dsimp only at matched'
    have htail : windowsReactorRun.tailSteps run.rootBytes = 3 := by
      simp [windowsReactorRun, reactorSteps]
    rw [htail] at fewer1
    exact
      ⟨steps1 + steps2 + steps3, next, by omega, star, matched', fun bound hb =>
        let ⟨c, costIs, hfits⟩ := code.stepCode.steps bound hb
        Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_sub_of_add_le fewer1) (cost2 c costIs)) fewer3)
          (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm 2 c 1)) hfits),
        Backend.SelTarget.SpWithin.append within12 ran12
          (within3.widen (Nat.le_trans stepLow (Nat.sub_le _ _)) rootBelow)⟩
  · rw [show windowsReactorRun.tailSteps run.rootBytes = 3 by
        simp [windowsReactorRun, reactorSteps]] at fewer1
    obtain ⟨star, matched'⟩ :=
      windows_afterCall adds code frame.running atWorld ran12 (.inr ended)
        ((within2 steps2 final (Nat.le_refl _) ran2).widen stepLow rootBelow)
    dsimp only at matched'
    exact
      ⟨steps1 + steps2, final, by omega, star, matched', fun bound hb =>
        let ⟨c, costIs, hfits⟩ := code.stepCode.steps bound hb
        Nat.le_trans (Nat.add_le_add (Nat.le_sub_of_add_le fewer1) (cost2 c costIs))
          (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ 2) c) hfits),
        within12⟩

private theorem windows_answers {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (adds : windowsLink.StepsAddEvent (run.env windowsLink))
    (code : Link.ReactorCode windowsLink run) {source next : Link.Reactor.State} {state : MachState}
    {events : List Event} (matched : code.Match (windowsReactorRun.loopAddr code) source state)
    (stepped :
      Link.Reactor.transition Backend.linuxExits (run.meaning run.oracle) run.entry source =
        some { events, next }) :
    ∃ (steps : Nat) (state' : MachState),
      0 < steps ∧
        (run.machine windowsLink).StarN steps state events state' ∧
        code.Match (windowsReactorRun.loopAddr code) next state' ∧
        (∀ bound, run.built.stepBound = some bound → steps ≤ bound) ∧
        windowsLink.SpWithin (run.env windowsLink) state steps code.lowest run.config.stackTop := by
  cases source with
  | ended => simp [Link.Reactor.transition] at stepped
  | beforeInit root world => exact windows_answers_init assumptions adds code matched stepped
  | running root world => exact windows_answers_running assumptions adds code matched stepped

private theorem windows_spIn_ofNat {state : MachState} {low high n : Nat}
    (sp : state.regs .rsp = some (BitVec.ofNat 64 n)) (lt : n < 2 ^ 64) (lo : low ≤ n)
    (hi : n ≤ high) : windowsLink.SpIn low high state :=
  ⟨_, sp, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact lo, by
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact hi⟩

private theorem windows_match_spIn {run : Link.HeadlineRun}
    (assumptions : Link.HeadlineRun.Assumptions X64.windows run)
    (code : Link.ReactorCode windowsLink run) {source : Link.Reactor.State} {state : MachState}
    (matched : code.Match (windowsReactorRun.loopAddr code) source state) :
    windowsLink.SpIn code.lowest run.config.stackTop state :=
  have fits := windows_stackFits assumptions code
  have hi : run.rootAddr windowsLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) fits.root
  match source with
  | .beforeInit _ _ =>
    windows_spIn_ofNat (matched.1 ▸ (windowsReactorRun.start assumptions).sp)
      (by
        have := fits.below; omega)
      (Nat.le_trans (Nat.sub_le _ _) hi) (Nat.le_refl _)
  | .running _ _ =>
    windows_spIn_ofNat matched.1.sp
      (by
        have := fits.below; omega)
      (Nat.sub_le _ _) hi
  | .ended _ => matched.2.2

/-- The x86-64 Windows machine semantics with C function entries: runs
`windowsStep ((machEnv oracle loaded).withC entries) loaded` with events from `SyscallSpec.linux`
and `cCallMeaning`, matching `windowsLink.semanticsOn`. -/
@[expose]
public def windowsSemanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  windowsLink.semanticsOn (X64.withC (X64.machEnv oracle loaded) entries, loaded)

/-- **The headline theorem statement for `x86_64-windows` programs that call C**: an exact
mirror of `Headline.CStatement` for `X64.windows`, `X64.windowsToolchain`, and
`X64.windowsSemanticsC`, under `X64.WindowsIO` and disjointness of C entries from kernel32 import
thunks. -/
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
        (X64.windows.machine.start oracle loaded)
        (X64.windows.machine.stackPointer oracle loaded) config.stackTop built.stackBound
        built.stepBound

end Millipede.X64

namespace Millipede.Link.Compose

private theorem x64_windows_holds (run : HeadlineRun)
    (assumptions : HeadlineRun.Assumptions X64.windows run)
    (code : ReactorCode X64.windowsLink run) :
    Headline.Holds (sourceReactor X64.windows run.meaning run.entry run.oracle)
      (run.machine X64.windowsLink) run.sourceStart (X64.windowsLink.start run.loaded)
      (fun state => ((X64.windowsLink.regs state X64.windowsLink.sp).map BitVec.toNat).getD 0)
      run.config.stackTop run.built.stackBound run.built.stepBound := by
  have adds : X64.windowsLink.StepsAddEvent (run.env X64.windowsLink) := fun _ _ h =>
    X64.windowsStep_events rfl h
  let sim :
    Sim.ForwardSim (sourceReactor X64.windows run.meaning run.entry run.oracle)
      (run.machine X64.windowsLink) :=
    { Index := Unit, order := fun _ _ => False,
      wf := ⟨fun index => ⟨index, fun _ smaller => smaller.elim⟩⟩,
      Match := fun _ => code.Match (X64.windowsReactorRun.loopAddr code),
      halted := by
        intro _ _ _ matched halted; obtain ⟨_, rfl⟩ := halted; exact matched.1,
      step := by
        intro _ _ _ _ _ matched stepped
        obtain ⟨steps, state', pos, ran, matched', -, -⟩ :=
          X64.windows_answers assumptions adds code matched stepped
        exact ⟨(), steps, state', ran, matched', Or.inl pos⟩ }
  refine
    Compose.holds (⟨sim, (), ?_, fun bound hasBound => ?_, fun bound hasBound => ⟨?_, ?_⟩⟩)
      (X64.windows_deterministic (run.env X64.windowsLink)) assumptions.safe
  · obtain ⟨_, found, zero, -⟩ := linkUnits_root assumptions.links
    have starts := assumptions.starts
    simp only [Reactor.start, found, Option.map_some, Option.some.injEq] at starts
    rw [← starts]
    exact ⟨rfl, rfl, zero⟩
  · intro _ _ _ _ _ matched stepped
    obtain ⟨steps, state', pos, ran, matched', fewer, -⟩ :=
      X64.windows_answers assumptions adds code matched stepped
    exact ⟨(), steps, state', ran, matched', Or.inl pos, fewer bound hasBound⟩
  · intro _ _ _ matched
    exact code.stackWithin_of_spIn hasBound (X64.windows_match_spIn assumptions code matched)
  · intro _ _ _ _ _ matched stepped
    obtain ⟨steps, state', pos, ran, matched', -, within⟩ :=
      X64.windows_answers assumptions adds code matched stepped
    exact
      ⟨(), steps, state', ran, matched', Or.inl pos, fun k _ reached le star =>
        code.stackWithin_of_spIn hasBound (within k reached le (stepN_of_starN star))⟩

/-- **The headline theorem for `x86_64-windows` (`X64.windows`)**: every program compiled one
module at a time and linked into a PE executable, loaded by `ObjectFormat.pe.load`, safely
simulates the source reactor with matching trace prefixes, stack bound, and step bound on
`X64.windowsStep`, under the honest `X64.WindowsIO` platform assumptions. -/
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
  obtain ⟨code⟩ := X64.windows_reactorCode_of hAssump wio rfl rfl rfl
  exact x64_windows_holds run hAssump code

/-- **The headline theorem for `x86_64-windows` (`X64.windows`) programs that call C**: every
program compiled one module at a time and linked with C units or C symbols into a PE executable,
loaded by `ObjectFormat.pe.load`, safely simulates the source reactor on `X64.windowsSemanticsC`,
under `X64.WindowsIO` and disjointness of C entries from kernel32 import thunks. -/
public theorem x64_windows_cheadline : X64.windowsCStatement := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions wio sites table hImpNoC
  let run : HeadlineRun :=
    ⟨meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols, entries⟩
  have hAssump : HeadlineRun.Assumptions X64.windows run := assumptions
  obtain ⟨code⟩ := X64.windows_reactorCode_of_table hAssump wio sites table hImpNoC
  exact x64_windows_holds run hAssump code

end Millipede.Link.Compose

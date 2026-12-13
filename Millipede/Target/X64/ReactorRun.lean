module

public import Millipede.Link.Stub
public import Millipede.Link.Reactor
public import Millipede.Link.Built
public import Millipede.Target.X64.LinkFacts

/-!
# The x86-64 reactor's run

`X64.reactorRun` proves `ReactorRun X64.link` from the theorems of `Millipede.Link.Stub`, which run
the reactor's own instructions on the x86-64 machine: `prologue_runs` from the state Linux starts
the program in to the move before the call of `init`, and `call_enters` into each callee. It
translates their statements, which are in `X64`'s own terms, into the target's, and runs the loop's
jump back to its label after the return of `step`. `Compose.x64_headline` is the headline theorem
of x86-64 Linux, `Compose.link_headline` for `X64.link` with the simulation `reactorSim` builds from
`reactorRun`.
-/

@[expose] public section

namespace Millipede.Link

open X64
open Millipede.Backend (Placement CodePiece roundUp16)
open Millipede.Backend.SelTarget (SpWithin)

namespace ReactorCode

variable {run : HeadlineRun}

/-- The reactor's layout. -/
def layout (code : ReactorCode X64.link run) : ReactorLayout :=
  { env := run.env X64.link, stub := run.stub, asm := code.asm, bytes := code.bytes,
    placement := code.placement, stackTop := run.config.stackTop,
    stackLow := run.config.stackTop - run.config.stackSize }

/-- The reactor's layout is placed. -/
theorem layout_placed (code : ReactorCode X64.link run) (assumptions : run.Assumptions X64.linux) :
    code.layout.Placed := by
  obtain ⟨aligned, sized, placed, -, -⟩ := load_stack (L := X64.link) assumptions.loads
  have fits := code.initCode.fits
  have assembled : assemble (reactorInstrs run.stub) = .ok code.asm := by
    simpa only [X64.target_assemble, X64.link_reactorInstrs] using code.assembled
  have patched : patchedBytes code.placement code.asm = some code.bytes := by
    simpa only [X64.target_patch] using code.patched
  refine ⟨assembled, patched, code.piece, aligned, ?_, ?_⟩
  · show run.config.stackTop < 2 ^ 63
    omega
  · show run.config.stackTop - run.config.stackSize + reactorStack run.rootBytes ≤
      run.config.stackTop
    simp only at fits
    omega

/-- The loop's label takes no bytes, so it sits where the move after it does. -/
theorem _root_.Millipede.Link.ReactorLayout.addr_loop {layout : ReactorLayout} (placed : layout.Placed) :
    layout.addr layout.loopIndex = layout.addr (layout.loopIndex + 1) := by
  have asmLayout := layout.asm.layout_of_holds layout.instrs
    (assemble_holds layout.instrs layout.asm placed.assembled)
  have ok := asmLayout.instrOk layout.loopIndex (.label 0) (layout.instrs_tail 2)
  simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [ReactorLayout.addr, codeAddr, ok.1]

/-- A state in the reactor's frame, as the target's `InFrame` says it, is one as the layout says. -/
theorem inFrame_iff (code : ReactorCode X64.link run) {state : MachState} :
    code.InFrame state ↔ code.layout.InFrame state :=
  ⟨fun frame => ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined,
    codeIn_iff.mpr frame.code⟩, fun frame => ⟨frame.running, frame.rsp, frame.saved, frame.stack,
    frame.defined, codeIn_iff.mp frame.code⟩⟩

/-- The call of a callee the reactor needs is the layout's. -/
theorem callOk (code : ReactorCode X64.link run) {callee : Callee} (reaches : code.CallReaches callee) :
    code.layout.CallOk callee.sym callee.addr callee.need :=
  ⟨reaches.placed, by simpa [X64.target, cEntryAt, layout] using reaches.noC, reaches.room, reaches.fits,
    reaches.above⟩

/-- The machine at a callee's entry, reached by `steps` of the reactor's from `state` in the frame,
is what the target's `Entered` says. -/
theorem entered (code : ReactorCode X64.link run) {callee : Callee} {state entry : MachState}
    {steps : Nat} {ret : BitVec 64} (frame : code.layout.InFrame state)
    (ran : stepN code.layout.env steps state = some entry)
    (entryOk : EntryOk callee.addr [BitVec.ofNat 64 code.layout.rootAddr] ret callee.need entry
      (BitVec.ofNat 64 code.layout.rootAddr - 8))
    (defined : ∀ a, entry.undef a = false) (regions : entry.mem.regions = state.mem.regions) :
    code.Entered callee ret entry :=
  ⟨entryOk_iff.mp entryOk, defined, by
    have written : entry.mem.writable code.layout.stackLow
        (code.layout.stackTop - code.layout.stackLow) = true := by
      simpa [Memory.writable, regions] using frame.stack
    exact written, codeIn_iff.mp (CodeIn.of_kept frame.code (MemKept.of_stepN _ ran))⟩

end ReactorCode

/-- **x86-64 runs its own reactor.** The prologue and the call of `init` are `prologue_runs` and
`call_enters`, the call of `step` is `call_enters`, and the jump back to the loop's label is one
step of `stepCode`. -/
def X64.reactorRun : ReactorRun X64.link where
  loopAddr code := code.layout.addr code.layout.loopIndex
  stepRet code := code.layout.addr (code.layout.loopIndex + 3)
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by simp only [reactorStack, rootReserve, roundUp16]; omega
  start {run} assumptions := by
    obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := X64.link) assumptions.loads
    exact ⟨rfl, rfl, by show (startState run.loaded).regs .rsp = _; simp [startState, pointer]⟩
  initEnters {run} assumptions code reaches := by
    have placed := code.layout_placed assumptions
    obtain ⟨-, sized, -, pointer, writable⟩ := load_stack (L := X64.link) assumptions.loads
    have atStart : (startState run.loaded).rip = code.layout.addr 0 := code.start.symm
    have rspStart : (startState run.loaded).regs .rsp = some (BitVec.ofNat 64 code.layout.stackTop) := by
      simp [startState, pointer, ReactorCode.layout]
    have stackStart : (startState run.loaded).mem.writable code.layout.stackLow
        (code.layout.stackTop - code.layout.stackLow) = true := by
      show run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
        (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true
      rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
        run.config.stackSize by omega]
      exact writable
    obtain ⟨steps1, s1, fewer1, ran1, rip1, frame1, world1, zeroBytes, within1⟩ :=
      prologue_runs placed atStart rfl rspStart stackStart (fun _ => rfl)
        (codeIn_iff.mpr code.codeIn)
    have moveAt : code.layout.instrs[code.layout.initIndex]? = some (.movRR .rdi .rsp) := by
      simpa using code.layout.instrs_tail 0
    have callAt : code.layout.instrs[code.layout.initIndex + 1]? = some (.call code.init.sym) := by
      rw [code.initSym]; exact code.layout.instrs_tail 1
    obtain ⟨steps2, entry, positive, fewer2, ran2, entryOk, world2, defined, regions, -, bytesKept,
      within2⟩ := call_enters placed frame1 rip1 moveAt callAt (code.callOk reaches)
    have ran : stepN code.layout.env (steps1 + steps2) (startState run.loaded) = some entry := by
      rw [stepN_add, ran1, Option.bind_some]; exact ran2
    have rootIs : code.layout.rootAddr = run.rootAddr X64.link := rfl
    have topIs : code.layout.stackTop = run.config.stackTop := rfl
    have retIs : X64.link.retBytes = 8 := rfl
    refine ⟨steps1 + steps2, entry, by omega, ?_, (Sel.stepN_eq _ _ _).symm.trans ran,
      code.entered frame1 ran2 entryOk defined regions, ?_, ?_, ?_⟩
    · show steps1 + steps2 ≤ 12 + run.rootBytes / 8 + run.rootBytes % 8
      have : (zeroRoot code.layout.stub.rootBytes).length = run.rootBytes / 8 + run.rootBytes % 8 :=
        zeroRoot_length run.rootBytes
      omega
    · exact world2.trans world1
    · refine Eq.trans (Memory.readBytes_congr (mem := s1.mem) fun i _ => ?_) zeroBytes
      exact bytesKept _ (Nat.le_add_right _ _)
    · have rootBelow : code.layout.rootAddr ≤ run.config.stackTop := by
        have := placed.frame
        simp only [ReactorLayout.rootAddr] at *
        omega
      exact SpWithin.append (SpWithin.widen (rspWithin_iff.mp within1) (by omega) (Nat.le_refl _))
        ((Sel.stepN_eq _ _ _).symm.trans ran1)
        (SpWithin.widen (rspWithin_iff.mp within2) (by omega) rootBelow)
  stepEnters {run} assumptions code reaches state frame atLoop := by
    have placed := code.layout_placed assumptions
    have frame' := code.inFrame_iff.mp frame
    have moveAt : code.layout.instrs[code.layout.loopIndex + 1]? = some (.movRR .rdi .rsp) :=
      code.layout.instrs_tail 3
    have callAt : code.layout.instrs[code.layout.loopIndex + 1 + 1]? =
        some (.call code.step.sym) := by
      rw [code.stepSym]; exact code.layout.instrs_tail 4
    obtain ⟨steps, entry, positive, fewer, ran, entryOk, world, defined, regions, -, bytesKept,
      within⟩ := call_enters placed frame' (atLoop.trans (ReactorLayout.addr_loop placed)) moveAt
        callAt (code.callOk reaches)
    refine ⟨steps, entry, positive, by simp only [reactorSteps]; omega,
      (Sel.stepN_eq _ _ _).symm.trans ran, code.entered frame' ran entryOk defined regions, world,
      bytesKept, rspWithin_iff.mp within⟩
  stepReturns {run} assumptions code state frame rip := by
    have placed := code.layout_placed assumptions
    have frame' := code.inFrame_iff.mp frame
    have jumpAt : code.layout.instrs[code.layout.loopIndex + 3]? = some (.jmp 0) :=
      code.layout.instrs_tail 5
    have stepped : X64.stepCode code.layout.instrs (code.layout.loopIndex + 3) state =
        some { pc := code.layout.loopIndex, state := state } := by
      simp [X64.stepCode, jumpAt, ReactorLayout.labelIndex_loop]
    have rootNat : (BitVec.ofNat 64 code.layout.rootAddr).toNat = code.layout.rootAddr := by
      have := placed.below
      simp only [BitVec.toNat_ofNat, ReactorLayout.rootAddr]
      rw [Nat.mod_eq_of_lt (by omega)]
    have inBounds : RspIn code.layout.rootAddr code.layout.rootAddr state :=
      ⟨_, frame'.rsp, by omega, by omega⟩
    obtain ⟨steps, fewer, ran, within⟩ := CodeRun.machine (env := run.env X64.link)
      placed.assembled placed.patched placed.piece (CodeRun.single inBounds stepped)
      frame'.code frame'.running inBounds
    have rip' : state.rip = code.layout.addr (code.layout.loopIndex + 3) := rip
    have same : { state with rip := code.layout.addr (code.layout.loopIndex + 3) } = state := by
      rw [← rip']; rfl
    rw [same] at ran within
    refine ⟨steps, { state with rip := code.layout.addr code.layout.loopIndex }, fewer,
      (Sel.stepN_eq _ _ _).symm.trans ran, code.inFrame_iff.mpr ⟨frame'.running, frame'.rsp, frame'.saved,
      frame'.stack, frame'.defined, frame'.code⟩, rfl, rfl, rfl, rspWithin_iff.mp within⟩

/-- **The machine's call of C on x86-64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Lower.Sim.cCallMeaning_realises` gives the claim. -/
theorem Compose.x64_ccall : Pending.CCall.Statement X64.link :=
  Pending.CCall.of_ofSig fun env addr sym sig meaning made called => by
    obtain ⟨entry, found, ofSig⟩ := made
    obtain ⟨entry', found', rfl⟩ := Option.map_eq_some_iff.mp called
    rw [found] at found'
    cases found'
    exact ⟨entry, ofSig, rfl⟩

/-- **The headline theorem of x86-64 Linux**, from the claims of the passes: it is
`Compose.link_headline` for `X64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
theorem Compose.x64_headline (claims : PassClaims X64.link) : Headline.Statement X64.linux :=
  Compose.link_headline X64.link_facts claims (reactorSim X64.link_facts X64.reactorRun)

end Millipede.Link

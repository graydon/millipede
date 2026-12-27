module

public import Millipede.Backend.SelEntry

/-!
# The return pattern

`selectReturn` proves that at a `ret` the machine moves the results to the result registers,
runs the epilogue as `Patterns.leave_runs` says, and returns with `Patterns.ret_step`.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Lin returns only at a `ret`, with the words of its operands, its memory without the data
block's region, and its events. -/
public theorem step_returned {L : Type} [DecidableEq L] {wordBits : Nat} {setting : Lin.Setting L wordBits}
    {code : List (Lin.Instr L)} {state : Lin.State L wordBits} {dataAddr dataBytes : Nat}
    {out : Lin.Returned wordBits}
    (h :
      (Lin.step setting code state).map (Lin.Config.leave dataAddr dataBytes) =
        some (.returned out)) :
    ∃ vals,
      code[state.pc]? = some (.ret vals) ∧
        out.outcome.results = Lin.Operand.evalList state.vals vals ∧
        out.outcome.mem = leaveFrame state.mem dataAddr dataBytes ∧
        out.outcome.world = state.world := by
  obtain ⟨c, hstep, hleave⟩ := Option.map_eq_some_iff.mp h
  cases c with
  | running _ => cases hleave
  | returned _ =>
    cases hget : code[state.pc]? with
    | none =>
      rw [Backend.step_none _ hget] at hstep; cases hstep
    | some instr =>
      cases instr
      case ret vals =>
        rw [Backend.step_ret _ hget] at hstep
        simp only [Lin.Config.leave, Option.some.injEq, Lin.Config.returned.injEq] at hstep hleave
        subst hstep
        exact ⟨vals, rfl, by rw [← hleave], by rw [← hleave], by rw [← hleave]⟩
      case mov | bin | frameAddr | label | tick =>
        simp only [Lin.step, hget, Lin.State.next] at hstep; cases hstep
      case load | store | loadIdx | storeIdx |
        jmp =>
        simp only [Lin.step, hget, Lin.State.next, Lin.State.jump, Option.map_eq_some_iff] at hstep
        cases hstep.choose_spec.2
      case jnz | jcmp =>
        simp only [Lin.step, hget, Lin.State.next, Lin.State.jump] at hstep
        split at hstep
        · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp hstep; cases e
        · cases hstep
      case call | syscall =>
        simp only [Lin.step, hget] at hstep
        split at hstep
        · cases hstep
        · simp only [Option.map_eq_some_iff] at hstep; cases hstep.choose_spec.2

/-- What the pattern of a return is: the results, as many as the result registers take, moved
at once, then the epilogue and the return. -/
private theorem selectRet_ok {t : SelTarget} {ctx : SelCtx t.Reg} {srcs : List (Src (Spot t.Reg))}
    {pat : List t.Instr} (h : t.kit.selectRet ctx srcs = .ok pat) :
    srcs.length ≤ t.kit.conv.results.length ∧
      ∃ code,
        t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results srcs) = .ok code ∧
          pat = code ++ t.kit.leave ctx.frame ++ [t.kit.ret] := by
  unfold SelKit.selectRet at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h; · cases h
  rename_i notGt
  split at h; · cases h
  rename_i code hcode
  cases h
  exact ⟨Nat.not_lt.mp notGt, code, hcode, rfl⟩

/-- **The result moves run.** At a `ret`, from a state that agrees with Lin, the parallel move of
the result words leaves each in its result register, writing no memory and nothing but the
result registers and scratch registers. -/
private theorem return_moves {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {vals : List (Lin.Operand (Loc t.Reg))}
    (hget : fn.code[lin.pc]? = some (.ret vals)) {code : List t.Instr}
    (hcode :
      t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results (vals.map (t.kit.ctxOf fn).src)) =
        .ok code) :
    ∃ moved,
      t.Straight code mach moved ∧
        (∀ i (h : i < vals.length) (h' : i < t.kit.conv.results.length),
          t.regs moved t.kit.conv.results[i] = some (vals[i].eval lin.vals)) ∧
        ∃ regs,
          t.Writes regs [] mach moved ∧
            ∀ r ∈ regs, r ∈ t.kit.conv.results ∨ r ∈ t.kit.conv.scratch := by
  have live := (liveAt laws ok hget).reads
  have useIn : ∀ v ∈ vals, ∀ l, v = .loc l → l ∈ usesOf (Lin.Instr.ret vals) := fun v hv l e =>
    List.mem_flatMap.mpr ⟨v, hv, by simp [e, operandLocs]⟩
  have argsOk : ∀ arg ∈ vals, t.OperandOk (t.kit.ctxOf fn).frame arg := fun arg harg => by
    cases arg with
    | imm _ => trivial
    | loc l =>
      have hok := live_locOk laws ok (live l (useIn _ harg l rfl))
      cases l <;>
        simpa [OperandOk, LocOk, SelKit.locOk, ctxOf_frame, frameOf, Frame.layout] using hok
  obtain ⟨moved, run, dsts, writes⟩ :=
    regMoves_run (laws.moveLaws patterns) (fun r hr => (laws.allocatable_ok r hr).2)
      (t.kit.ctxOf fn) laws.frameConv_wordBytes agrees.inBody laws.results_nodup
      (fun r hr => (laws.results_ok r hr).1) argsOk (vals := vals.map (·.eval lin.vals)) (by simp)
      (fun i hi _ => by
        simp only [List.getElem_map]
        cases hv : vals[i] with
        | imm _ => rfl
        | loc l => exact agrees.live l (live l (useIn _ (List.getElem_mem hi) l hv)))
      hcode
  exact
    ⟨moved, run, fun i hi hi' => by
      have := dsts i hi' (by simpa using hi)
      simpa [List.getElem_map] using this, writes⟩

/-- An address is outside a range exactly when it is below it or past it. -/
public theorem inRange_false_iff {low count a : Nat} :
    inRange low count a = false ↔ a < low ∨ low + count ≤ a := by
  simp [inRange]; omega

/-- Leaving the frame only drops a region, so what may be read or written after is so before. -/
private theorem leaveFrame_access {mem : Memory} {addr bytes a : Nat} :
    ((leaveFrame mem addr bytes).readable a 1 = true → mem.readable a 1 = true) ∧
      ((leaveFrame mem addr bytes).writable a 1 = true → mem.writable a 1 = true) := by
  constructor <;>
    simp only [leaveFrame, Memory.readable, Memory.writable, List.all_eq_true, List.any_eq_true] <;>
    exact fun h i hi =>
      let ⟨r, hr, c⟩ := h i hi;
      ⟨r, List.mem_of_mem_erase hr, c⟩

/-- A run of one step whose two states have the stack pointer in bounds keeps it in bounds. -/
public theorem SpWithin.one {t : SelTarget} {env : t.Env} {state next : t.State} {low high : Nat}
    (start : t.SpIn low high state) (step : t.step env state = some next)
    (bound : t.SpIn low high next) : t.SpWithin env state 1 low high := by
  intro k reached hk hreached
  cases k with
  | zero =>
    simp only [stepN, Option.some.injEq] at hreached; exact hreached ▸ start
  | succ k =>
    obtain rfl : k = 0 := by omega
    simp only [stepN, step, Option.bind_some, Option.some.injEq] at hreached
    exact hreached ▸ bound

/-- A machine state at the start of the pattern of Lin's next instruction: the code is placed,
the machine agrees with Lin, and the next address is the pattern's. This is proof-only
evidence. -/
public structure AtPattern (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) : Prop where
  /-- the code is in executable memory -/
  codeIn : t.CodeIn image.env (t.mem mach) image.placement.code
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin mach
  /-- the next address is the start of the pattern of Lin's next instruction -/
  pc : t.pc mach = t.patternAddr image.placement image.asm image.fn lin.pc

/-- **A return gives back what Lin returns.** From a machine state at the pattern of a `ret`
that agrees with Lin, the machine moves the results, runs the epilogue and returns as `ExitOk`
says, with the outcome Lin's return leaves, keeping the stack pointer within the call's stack, in
at most twice the longest pattern of any Lin instruction of the function. -/
public theorem selectReturn {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (placed : t.SelPlaced image) (run : t.EntryRun) (need : Nat) (headed : t.State)
    {lin : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State} {out : Lin.Returned t.wordBits}
    (at_ : t.AtPattern image (run.frameAt (t.frameOf image.fn) need headed) lin mach)
    (step :
      (Lin.step (run.setting image) image.fn.code lin).map
          (Lin.Config.leave (t.dataAddrAt (t.frameOf image.fn) run.sp)
            (t.frameOf image.fn).dataBytes) =
        some (.returned out)) :
    ∃ steps final,
      steps ≤ 2 * t.kit.maxInstrLen image.fn ∧
        t.stepN image.env steps mach = some final ∧
        t.SpWithin image.env mach steps (run.sp.toNat + t.retBytes - need)
          (run.sp.toNat + t.retBytes) ∧
        t.ExitOk run.entry run.sp run.retAddr need run.callerHidden out.outcome final := by
  have agrees := at_.agrees; have entered := agrees.entered
  have frameTop := agrees.frameTop; have noWrap := agrees.noWrap
  have stackLe := agrees.stackWritable.1; have dl := dataOffset_le (t.frameOf image.fn)
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n :=
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes) (by omega)
  rw [spNat] at frameTop stackLe
  obtain ⟨vals, hget, outResults, outMem, outWorld⟩ := step_returned step
  obtain ⟨pat, hpat, -, hat, -⟩ := pattern_at placed.selected hget
  obtain ⟨few, code, hmoves, rfl⟩ := selectRet_ok (ctx := t.kit.ctxOf image.fn) hpat
  obtain ⟨moved, runMoves, results, regs, writes, which⟩ :=
    return_moves laws patterns (select_ok placed.selected) agrees hget hmoves
  have movedMem := writes.mem_eq
  -- the epilogue but its return
  obtain
    ⟨left, runLeave, spLeft, retLeft, savedLeft, otherLeft, memLeft, undefLeft, worldLeft,
      exitLeft⟩ :=
    patterns.leave_runs (t.frameOf image.fn) run.entry headed moved (run.sp.toNat + t.retBytes)
      run.retAddr laws.frameConv_wordBytes entered.sp noWrap (by omega) agrees.aligned
      entered.writable entered.defined entered.keptDefined entered.savedCallee entered.retAt
      entered.ran (runMoves.sp.trans agrees.sp)
      (fun a h =>
        movedMem ▸
          agrees.savedKept a
            (by
              simp only [FrameAt.savedArea, EntryRun.frameAt, ctxOf_frame, spNat, inRange,
                Bool.and_eq_true, decide_eq_true_eq] at h ⊢;
              omega))
      (by
        rw [movedMem]; exact agrees.regions)
      (writes.defined agrees.defined)
  -- the moves and the epilogue run in `stepCode`, and so on the machine
  have parts := PieceAt.append hat; have parts' := PieceAt.append parts.1
  have leftIn :=
    runLeave.last.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)
  have codeRun :=
    (runMoves.codeSteps parts'.1 agrees.spIn).trans
      ((runLeave.widen (low' := run.sp.toNat + t.retBytes - need) (by omega)
            (Nat.le_refl _)).codeSteps
        parts'.2)
  obtain ⟨count, countLe, machine, within⟩ :=
    codeRun.machine laws (placed.placedIn at_.codeIn) agrees.running leftIn
  have patLength := t.kit.maxInstrLen_ge image.fn hget hpat
  have self :
    t.withPc mach (codeAddr image.placement image.asm (t.patternStart image.fn lin.pc) t.wordBits) =
      mach := by
    rw [← laws.withPc_pc mach, at_.pc, laws.withPc_withPc]; rfl
  rw [self] at machine within
  -- the return, to the return address
  have leftMem : t.mem left = t.mem mach := memLeft.trans movedMem
  have retAt :
    image.instrs[t.patternStart image.fn lin.pc + code.length +
          (t.kit.leave (t.frameOf image.fn)).length]? =
      some t.kit.ret := by
    simpa [Nat.add_assoc, ctxOf_frame] using parts.2 0 (by simp)
  obtain
    ⟨final, stepRet, pcFinal, spFinal, regsFinal, memFinal, undefFinal, worldFinal, exitFinal⟩ :=
    patterns.ret_step image.env image.placement image.instrs image.asm _ _ run.retAddr _
      (by
        rw [laws.mem_withPc, leftMem]; exact placed.placedIn at_.codeIn)
      retAt (laws.pc_withPc _ _)
      (by rw [laws.exitStatus_withPc, exitLeft, writes.exitStatus, agrees.running])
      ((laws.retAt_withPc _ _ _).mpr retLeft)
      (by
        rw [laws.regs_withPc]; exact spLeft)
  simp only [laws.regs_withPc, laws.mem_withPc, laws.undef_withPc,
    laws.world_withPc] at regsFinal memFinal undefFinal worldFinal
  have spTop :
    BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - t.retBytes) +
        BitVec.ofNat t.wordBits t.retBytes =
      run.sp + BitVec.ofNat t.wordBits t.retBytes := by
    simp
  have spTopNat :
    (run.sp + BitVec.ofNat t.wordBits t.retBytes).toNat = run.sp.toNat + t.retBytes := by
    rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt noWrap]
  refine
    ⟨count + 1, final, by
      simp [ctxOf_frame] at patLength countLe ⊢; omega, by
      rw [stepN_add, machine, Option.bind_some]; simp [stepN, stepRet],
      within.append machine
        (SpWithin.one (leftIn.of_sp (by rw [laws.regs_withPc])) stepRet
          ⟨_, spFinal, by
            simp only [EntryRun.frameAt]; rw [spTop, spTopNat]; omega, by
            simp only [EntryRun.frameAt]; rw [spTop, spTopNat]; omega⟩),
      ?_⟩
  have exclusive :
    ∀ r ∈ t.kit.conv.allocatable, ¬(r ∈ t.kit.conv.callerSaved ∧ r ∈ t.kit.conv.calleeSaved) :=
    fun r h => (laws.saved_ok r (laws.allocatable_ne h).2.2.2 (laws.allocatable_ne h).2.2.1).2
  have notSaved : ∀ r ∈ t.kit.conv.results, r ∉ t.fp :: (t.frameOf image.fn).savedRegs :=
    fun r hr hs =>
    let alloc := (laws.results_ok r hr).1
    (List.mem_cons.mp hs).elim (laws.allocatable_ne alloc).2.1 fun hs =>
      exclusive r alloc ⟨(laws.results_ok r hr).2, savedRegs_callee laws image.fn r hs⟩
  exact
    { pc := pcFinal, running := exitFinal, spKept := by rw [spFinal, spTop]
      kept := fun r hr => by
        rw [regsFinal r
            ((List.mem_cons.mp hr).elim (· ▸ laws.fp_ne_sp) fun c =>
              (laws.allocatable_ne (laws.calleeSaved_ok r c)).1)]
        rcases List.mem_cons.mp hr with rfl | callee
        · exact savedLeft _ (List.mem_cons_self ..)
        by_cases saved : r ∈ (t.frameOf image.fn).savedRegs
        · exact savedLeft r (List.mem_cons_of_mem _ saved)
        have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
        rw [otherLeft r alloc.1 (by simp [alloc.2.1, saved]) alloc.2.2.1 alloc.2.2.2,
          writes.regs r fun hr =>
            (which r hr).elim
              (fun res =>
                exclusive r (laws.calleeSaved_ok r callee) ⟨(laws.results_ok r res).2, callee⟩)
              alloc.2.2.1]
        exact agrees.unsavedKept r callee saved
      results := fun i h h' => by
        have hr := List.getElem_mem h'
        have alloc := laws.allocatable_ne (laws.results_ok _ hr).1
        have hv : i < vals.length := by
          rw [outResults] at h; simpa [Lin.Operand.evalList] using h
        rw [regsFinal _ alloc.1, otherLeft _ alloc.1 (notSaved _ hr) alloc.2.2.1 alloc.2.2.2,
          results i hv h']
        simp [outResults, Lin.Operand.evalList]
      world := by rw [worldFinal, worldLeft, writes.world, agrees.world, outWorld]
      mem := fun a outside => by
        rw [memFinal, leftMem]
        have inStack : (run.frameAt (t.frameOf image.fn) need headed).inStack a = false := by
          simp only [FrameAt.inStack, EntryRun.frameAt]; rw [inRange_false_iff] at outside ⊢; omega
        split
        · exact agrees.callerKept a ‹_› inStack
        · rename_i notCaller
          rw [agrees.mem.agree a
              (by
                simp only [FrameAt.hidden, inStack]; simpa [EntryRun.frameAt] using notCaller),
            outMem]
          rfl
      regions := by
        rw [memFinal, leftMem]; exact agrees.regions
      defined := by
        rw [undefFinal]; exact undefLeft
      readable := fun a h => by
        rw [outMem] at h
        have outStack :=
          agrees.leaveView a
            (by simpa only [dataAddrAt, EntryRun.frameAt, ctxOf_frame, spNat] using h)
        obtain ⟨readable, notHidden⟩ := agrees.mem.readable a (leaveFrame_access.1 h)
        rw [memFinal, leftMem]; simp only [FrameAt.hidden, outStack] at notHidden;
        exact ⟨readable, notHidden⟩
      writable := fun a h => by
        rw [outMem] at h; rw [memFinal, leftMem];
        exact agrees.mem.writable a (leaveFrame_access.2 h) }

end SelTarget

end Millipede.Backend

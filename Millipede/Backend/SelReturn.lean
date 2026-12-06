module

public import Millipede.Backend.SelEntry

/-!
# The return pattern

`selectReturn` proves that from a state that agrees with Lin at a `ret`, the machine moves the
result words to the result registers with `parallelMove_runs`, runs the epilogue but its return
as the target's `Patterns.leave_runs` says, which gives the kept registers their values at entry
back from the saved area that `Agrees.savedKept` keeps, and returns with `Patterns.ret_step`.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Lin returns only at a `ret`, with the words of its operands, its memory without the data
block's region, and its events. -/
theorem step_returned {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {state : Lin.State L 64} {dataAddr dataBytes : Nat}
    {out : Lin.Returned 64}
    (h : (Lin.step setting code state).map (Lin.Config.leave dataAddr dataBytes) =
      some (.returned out)) :
    ∃ vals, code[state.pc]? = some (.ret vals) ∧
      out.outcome.results = Lin.Operand.evalList state.vals vals ∧
      out.outcome.mem = leaveFrame state.mem dataAddr dataBytes ∧
      out.outcome.world = state.world := by
  simp only [Lin.step] at h
  split at h
  · simp at h
  rename_i instr hget
  cases instr
  case ret vals =>
    simp only [Option.map_some, Lin.Config.leave, Option.some.injEq, Lin.Config.returned.injEq] at h
    exact ⟨vals, hget, by rw [← h], by rw [← h], by rw [← h]⟩
  all_goals
    simp only [Lin.State.next, Lin.State.jump, Option.map_eq_some_iff] at h
    obtain ⟨config, hconfig, hleave⟩ := h
    cases config
    · simp [Lin.Config.leave] at hleave
    first
    | (simp at hconfig; done)
    | (simp only [Lin.State.jump] at hconfig; simp at hconfig; done)
    | (split at hconfig <;> simp at hconfig <;> done)
    | (split at hconfig <;> simp only [Lin.State.jump] at hconfig <;> simp at hconfig <;> done)

/-- What the pattern of a return is: the results, as many as the result registers take, moved
at once, then the epilogue and the return. -/
theorem selectRet_ok {t : SelTarget} {ctx : SelCtx t.Reg} {srcs : List (Src (Spot t.Reg))}
    {pat : List t.Instr} (h : t.kit.selectRet ctx srcs = .ok pat) :
    srcs.length ≤ t.kit.conv.results.length ∧ ∃ code,
      t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results srcs) = .ok code ∧
      pat = code ++ t.kit.leave ctx.frame ++ [t.kit.ret] := by
  simp only [SelKit.selectRet, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i few
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨by simp at few; omega, code, hcode, rfl⟩

/-- The first components of a zip with a list without repeats have no repeats. -/
theorem nodup_zip_fst {α β : Type} : ∀ {l₁ : List α}, l₁.Nodup → ∀ (l₂ : List β),
    ((l₁.zip l₂).map Prod.fst).Nodup
  | [], _, _ => by simp
  | a :: rest, h, l₂ => by
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => (List.nodup_cons.mp h).1 ?_, nodup_zip_fst (List.nodup_cons.mp h).2 l₂⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact e ▸ (List.of_mem_zip hp).1

/-- **The result moves run.** At a `ret`, from a state that agrees with Lin, the parallel move of
the result words leaves each in its result register, writing no memory and nothing but the
result registers and scratch registers. -/
theorem return_moves {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {vals : List (Lin.Operand (Loc t.Reg))}
    (hget : fn.code[lin.pc]? = some (.ret vals)) {code : List t.Instr}
    (hcode : t.kit.parallelMove t.kit.temp
      (regMoves t.kit.conv.results (vals.map (t.kit.ctxOf fn).src)) = .ok code) :
    ∃ moved, t.Straight code mach moved ∧
      (∀ i (h : i < vals.length) (h' : i < t.kit.conv.results.length),
        t.regs moved t.kit.conv.results[i] = some (vals[i].eval lin.vals)) ∧
      ∃ regs, t.Writes regs [] mach moved ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.results ∨ r ∈ t.kit.conv.scratch := by
  let srcs := vals.map (t.kit.ctxOf fn).src
  let moves := regMoves t.kit.conv.results srcs
  let known := (usesOf (Lin.Instr.ret vals)).map (t.kit.ctxOf fn).spot
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (t.kit.conv.results.map Spot.reg ++ known)
      known := known }
  have live := (liveAt laws ok hget).reads
  have fw := frame_words (t.frameOf fn)
  have inBody := agrees.inBody
  have useIn : ∀ v ∈ vals, ∀ l, v = .loc l → l ∈ usesOf (Lin.Instr.ret vals) :=
    fun v hv l e => List.mem_flatMap.mpr ⟨v, hv, by simp [e, operandLocs]⟩
  have moveOf : ∀ m ∈ moves, ∃ i, ∃ (h : i < vals.length) (h' : i < t.kit.conv.results.length),
      m = { dst := .reg t.kit.conv.results[i], src := (t.kit.ctxOf fn).src vals[i] } := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    simp only [List.length_zip, Nat.lt_min] at hi
    exact ⟨i, by simpa [srcs] using hi.2, hi.1, by rw [← e.1, ← e.2]; simp [srcs]⟩
  have resultOk := fun r (h : r ∈ t.kit.conv.results) =>
    laws.allocatable_ok r (laws.results_ok r h).1
  have knownLoc : ∀ s ∈ known, ∃ loc ∈ usesOf (Lin.Instr.ret vals), s = (t.kit.ctxOf fn).spot loc ∧
      t.kit.locOk fn loc = true := fun s hs =>
    let ⟨loc, hloc, e⟩ := List.mem_map.mp hs
    ⟨loc, hloc, e.symm, live_locOk laws ok (live loc hloc)⟩
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue mach s).getD 0
  have srcEval : ∀ i (h : i < vals.length), ((t.kit.ctxOf fn).src vals[i]).eval store =
      vals[i].eval lin.vals := by
    intro i h
    cases hv : vals[i] with
    | loc l =>
      simp [store, Src.eval, SelCtx.src, Lin.Operand.eval,
        agrees.live l (live l (useIn _ (List.getElem_mem h) l hv))]
    | imm value => rfl
  obtain ⟨moved, run, done⟩ := parallelMove_runs (patterns.moveLaws laws) place moves
    { tempIn := List.mem_cons_self ..
      distinct := by
        have : moves.map (·.dst) = ((t.kit.conv.results.zip srcs).map Prod.fst).map Spot.reg := by
          simp [moves, regMoves]
        rw [this]
        exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e))
          (nodup_zip_fst laws.results_nodup srcs)
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact (resultOk _ (List.getElem_mem h')).2 (by rw [Spot.reg.inj e]; exact laws.temp_scratch)
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        cases hv : vals[i] with
        | loc l =>
          simp only [hv, SelCtx.src] at hs; cases hs
          exact List.mem_map_of_mem (useIn _ (List.getElem_mem h) l hv)
        | imm _ => simp [hv, SelCtx.src] at hs }
    (store := store)
    { apart :=
        { regs := fun r hr => by
            rcases List.mem_cons.mp hr with e | hr
            · cases e; exact .inr rfl
            rcases List.mem_append.mp hr with hr | hr
            · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (resultOk r hr').2
            · obtain ⟨loc, -, e, locOk⟩ := knownLoc _ hr
              cases loc with
              | reg _ => cases e; exact .inl ((locOk_spot laws locOk).2.1 _ rfl).1
              | stack _ => cases e
          apart := fun o o' ho ho' ne _ => by
            have spill : ∀ o, Spot.slot o ∈ place.spots → ∃ n, n < (t.frameOf fn).spillSlots ∧
                o = (t.frameOf fn).spillOffset n := fun o h => by
              rcases List.mem_cons.mp h with e | h
              · cases e
              rcases List.mem_append.mp h with h | h
              · obtain ⟨_, -, e⟩ := List.mem_map.mp h; cases e
              · obtain ⟨loc, -, e, locOk⟩ := knownLoc _ h
                cases loc with
                | reg _ => cases e
                | stack n => cases e; exact ⟨n, ((locOk_spot laws locOk).2.2 n rfl).1, rfl⟩
            obtain ⟨n, hn, rfl⟩ := spill o ho
            obtain ⟨n', hn', rfl⟩ := spill o' ho'
            have := (t.frameOf fn).spill_below_data n hn
            have := fw.2.2.2
            have noWrap : frameAt.sp.toNat + (t.frameOf fn).stackBytes < 2 ^ 64 := inBody.noWrap
            show (frameAt.sp + _).toNat + 8 ≤ frameAt.sp.toNat + _ ∨
              frameAt.sp.toNat + _ + 8 ≤ (frameAt.sp + _).toNat
            rw [wordAt_addr _ (by omega)]
            have := fw.2.1 n n' (fun e => ne (by rw [e])); omega }
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem h')))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact .inl (laws.results_ok _ (List.getElem_mem h')).1
      holds := fun s hs => by
        obtain ⟨loc, hloc, rfl, -⟩ := knownLoc s hs
        simp [store, agrees.live loc (live loc hloc)]
      body := inBody }
    hcode
  obtain ⟨regs, writes, which⟩ := done.writes
  refine ⟨moved, run, fun i h h' => ?_, regs, ?_, fun r hr => ?_⟩
  · have := done.dsts _ (show { dst := .reg t.kit.conv.results[i], src := (t.kit.ctxOf fn).src vals[i] }
      ∈ moves from List.mem_map.mpr ⟨(t.kit.conv.results[i], srcs[i]'(by simpa [srcs] using h)),
        List.mem_iff_getElem.mpr ⟨i, by simp [srcs]; omega, by simp⟩, by simp [srcs]⟩)
    rw [srcEval i h] at this
    exact this
  · refine writes.mono (fun r h => h) fun w hw => ?_
    obtain ⟨d, hd, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, h, h', rfl⟩ := moveOf m hm
    simp [spotWords] at hw
  · rcases which r hr with hr | hr
    · obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
      obtain ⟨i, h, h', rfl⟩ := moveOf m hm
      simp only [spotRegs, List.mem_singleton] at hr; subst hr
      exact .inl (List.getElem_mem h')
    · exact .inr hr

theorem inRange_false_iff {low count a : Nat} :
    inRange low count a = false ↔ a < low ∨ low + count ≤ a := by
  simp [inRange]; omega

/-- Leaving the frame only drops a region, so what may be read or written after is so before. -/
theorem leaveFrame_access {mem : Memory} {addr bytes a : Nat} :
    ((leaveFrame mem addr bytes).readable a 1 = true → mem.readable a 1 = true) ∧
      ((leaveFrame mem addr bytes).writable a 1 = true → mem.writable a 1 = true) := by
  constructor <;>
    simp only [leaveFrame, Memory.readable, Memory.writable, List.all_eq_true, List.any_eq_true] <;>
    exact fun h i hi => let ⟨r, hr, c⟩ := h i hi; ⟨r, List.mem_of_mem_erase hr, c⟩

/-- A run of one step whose two states have the stack pointer in bounds keeps it in bounds. -/
theorem SpWithin.one {t : SelTarget} {env : t.Env} {state next : t.State} {low high : Nat}
    (start : t.SpIn low high state) (step : t.step env state = some next)
    (bound : t.SpIn low high next) : t.SpWithin env state 1 low high := by
  intro k reached hk hreached
  cases k with
  | zero => simp only [stepN, Option.some.injEq] at hreached; exact hreached ▸ start
  | succ k =>
    obtain rfl : k = 0 := by omega
    simp only [stepN, step, Option.bind_some, Option.some.injEq] at hreached
    exact hreached ▸ bound

/-- A machine state at the start of the pattern of Lin's next instruction: the code is placed,
the machine agrees with Lin, and the next address is the pattern's. This is proof-only
evidence. -/
structure AtPattern (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (mach : t.State) : Prop where
  /-- the code is in executable memory -/
  codeIn : t.CodeIn image.env (t.mem mach) image.placement.code
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin mach
  /-- the next address is the start of the pattern of Lin's next instruction -/
  pc : t.pc mach = t.patternAddr image.placement image.asm image.fn lin.pc

/-- **A return gives back what Lin returns.** From a machine state at the pattern of a `ret`
that agrees with Lin, the machine moves the results, runs the epilogue and returns as `ExitOk`
says, with the outcome Lin's return leaves, keeping the stack pointer within the call's stack. -/
theorem selectReturn {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (placed : t.SelPlaced image) (run : t.EntryRun) (need : Nat) (headed : t.State)
    {lin : Lin.State (Loc t.Reg) 64} {mach : t.State} {out : Lin.Returned 64}
    (at_ : t.AtPattern image (run.frameAt (t.frameOf image.fn) need headed) lin mach)
    (step : (Lin.step (run.setting image) image.fn.code lin).map
      (Lin.Config.leave (t.dataAddrAt (t.frameOf image.fn) run.sp) (t.frameOf image.fn).dataBytes) =
        some (.returned out)) :
    ∃ steps final, t.stepN image.env steps mach = some final ∧
      t.SpWithin image.env mach steps (run.sp.toNat + t.retBytes - need) (run.sp.toNat + t.retBytes) ∧
      t.ExitOk run.entry run.sp run.retAddr need run.callerHidden out.outcome final := by
  have agrees := at_.agrees
  have ok := select_ok placed.selected
  have entered := agrees.entered
  have frameTop := agrees.frameTop
  have noWrap := agrees.noWrap
  have stackLe := agrees.stackWritable.1
  have dl := dataOffset_le (t.frameOf image.fn)
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  have spNat : (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes)).toNat =
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes := by simp; omega
  rw [spNat] at frameTop stackLe
  have dataEq : t.dataAddrAt (t.frameOf image.fn) run.sp =
      (run.frameAt (t.frameOf image.fn) need headed).sp.toNat +
        (t.kit.ctxOf image.fn).frame.dataOffset := by
    simp only [dataAddrAt, EntryRun.frameAt, ctxOf_frame, spNat]
  -- Lin returns at a `ret`, whose pattern is the result moves, the epilogue and the return
  obtain ⟨vals, hget, outResults, outMem, outWorld⟩ := step_returned step
  obtain ⟨pat, hpat, -, hat, -⟩ := pattern_at placed.selected hget
  obtain ⟨few, code, hmoves, rfl⟩ := selectRet_ok (ctx := t.kit.ctxOf image.fn) hpat
  obtain ⟨moved, runMoves, results, regs, writes, which⟩ :=
    return_moves laws patterns ok agrees hget hmoves
  have movedMem := writes.mem_eq
  -- the epilogue but its return
  obtain ⟨left, runLeave, spLeft, retLeft, savedLeft, otherLeft, memLeft, undefLeft, worldLeft,
      exitLeft⟩ := patterns.leave_runs (t.frameOf image.fn) run.entry headed moved
    (run.sp.toNat + t.retBytes) run.retAddr entered.sp noWrap (by omega) agrees.aligned
    entered.writable entered.defined entered.keptDefined entered.savedCallee entered.retAt entered.ran
    (runMoves.sp.trans agrees.sp)
    (fun a h => by
      rw [movedMem]; exact agrees.savedKept a (by
        simp only [FrameAt.savedArea, EntryRun.frameAt, ctxOf_frame, spNat, inRange,
          Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        omega))
    (by rw [movedMem]; exact agrees.regions) (writes.defined agrees.defined)
  -- the moves and the epilogue run in `stepCode`, and so on the machine
  have parts := PieceAt.append hat
  have parts' := PieceAt.append parts.1
  have spBody : t.SpIn (run.sp.toNat + t.retBytes - need) (run.sp.toNat + t.retBytes) mach :=
    agrees.spIn
  have leftIn := runLeave.last.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)
  have codeRun := (runMoves.codeSteps parts'.1 spBody).trans
    ((runLeave.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)).codeSteps parts'.2)
  obtain ⟨count, machine, within⟩ := codeRun.machine laws (placed.placedIn at_.codeIn) agrees.running
    leftIn
  have self : t.withPc mach (codeAddr image.placement image.asm (t.patternStart image.fn lin.pc)) =
      mach := by rw [← laws.withPc_pc mach, at_.pc, laws.withPc_withPc]; rfl
  rw [self] at machine within
  -- the return, to the return address
  have leftMem : t.mem left = t.mem mach := memLeft.trans movedMem
  have retAt : image.instrs[t.patternStart image.fn lin.pc + code.length +
      (t.kit.leave (t.frameOf image.fn)).length]? = some t.kit.ret := by
    have := parts.2 0 (by simp)
    rw [ctxOf_frame] at this
    simpa [Nat.add_assoc] using this
  obtain ⟨final, stepRet, pcFinal, spFinal, regsFinal, memFinal, undefFinal, worldFinal, exitFinal⟩ :=
    patterns.ret_step image.env image.placement image.instrs image.asm _ _ run.retAddr _
      (by rw [laws.mem_withPc, leftMem]; exact placed.placedIn at_.codeIn) retAt (laws.pc_withPc _ _)
      (by rw [laws.exitStatus_withPc, exitLeft, writes.exitStatus, agrees.running])
      ((laws.retAt_withPc _ _ _).mpr retLeft) (by rw [laws.regs_withPc]; exact spLeft)
  simp only [laws.regs_withPc, laws.mem_withPc, laws.undef_withPc,
    laws.world_withPc] at regsFinal memFinal undefFinal worldFinal
  have spTop : BitVec.ofNat 64 (run.sp.toNat + t.retBytes - t.retBytes) + BitVec.ofNat 64 t.retBytes =
      run.sp + BitVec.ofNat 64 t.retBytes := by simp
  refine ⟨count + 1, final, by rw [stepN_add, machine, Option.bind_some]; simp [stepN, stepRet],
    within.append machine (SpWithin.one (leftIn.of_sp (by rw [laws.regs_withPc])) stepRet
      ⟨_, spFinal, ?_, ?_⟩), ?_⟩
  · rw [spTop]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [spTop]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- registers: a register other than the stack pointer is as the epilogue left it
  have regAlloc : ∀ r ∈ t.kit.conv.allocatable, r ≠ t.sp ∧ r ≠ t.fp ∧ r ∉ t.kit.conv.scratch ∧
      r ∉ t.kit.conv.reserved := fun r h =>
    have ok := laws.allocatable_ok r h
    ⟨fun e => ok.1 (by rw [e]; exact laws.sp_reserved),
      fun e => ok.1 (by rw [e]; exact laws.fp_reserved), ok.2, ok.1⟩
  have exclusive : ∀ r ∈ t.kit.conv.allocatable, ¬ (r ∈ t.kit.conv.callerSaved ∧
      r ∈ t.kit.conv.calleeSaved) := fun r h =>
    (laws.saved_ok r (regAlloc r h).2.2.2 (regAlloc r h).2.2.1).2
  have notSaved : ∀ r ∈ t.kit.conv.results, r ∉ t.fp :: (t.frameOf image.fn).savedRegs := by
    intro r hr hs
    have alloc := (laws.results_ok r hr).1
    rcases List.mem_cons.mp hs with e | hs
    · exact (regAlloc r alloc).2.1 e
    · exact exclusive r alloc ⟨(laws.results_ok r hr).2, savedRegs_callee laws image.fn r hs⟩
  exact
    { pc := pcFinal
      running := exitFinal
      spKept := by rw [spFinal, spTop]
      kept := fun r hr => by
        rw [regsFinal r ?_]
        · rcases List.mem_cons.mp hr with rfl | callee
          · exact savedLeft _ (List.mem_cons_self ..)
          by_cases saved : r ∈ (t.frameOf image.fn).savedRegs
          · exact savedLeft r (List.mem_cons_of_mem _ saved)
          have alloc := regAlloc r (laws.calleeSaved_ok r callee)
          rw [otherLeft r alloc.1 (by simp [alloc.2.1, saved]) alloc.2.2.1 alloc.2.2.2,
            writes.regs r fun hr => (which r hr).elim
              (fun res => exclusive r (laws.calleeSaved_ok r callee) ⟨(laws.results_ok r res).2, callee⟩)
              alloc.2.2.1]
          exact agrees.unsavedKept r callee saved
        · rcases List.mem_cons.mp hr with rfl | callee
          · exact laws.fp_ne_sp
          · exact (regAlloc r (laws.calleeSaved_ok r callee)).1
      results := fun i h h' => by
        have hr := List.getElem_mem h'
        have alloc := regAlloc _ (laws.results_ok _ hr).1
        have hv : i < vals.length := by rw [outResults] at h; simpa [Lin.Operand.evalList] using h
        rw [regsFinal _ alloc.1, otherLeft _ alloc.1 (notSaved _ hr) alloc.2.2.1 alloc.2.2.2,
          results i hv h']
        simp [outResults, Lin.Operand.evalList]
      world := by rw [worldFinal, worldLeft, writes.world, agrees.world, outWorld]
      mem := fun a outside => by
        rw [memFinal, leftMem]
        have inStack : (run.frameAt (t.frameOf image.fn) need headed).inStack a = false := by
          simp only [FrameAt.inStack, EntryRun.frameAt]
          rw [inRange_false_iff] at outside ⊢
          omega
        split
        · exact agrees.callerKept a ‹_› inStack
        · rename_i notCaller
          rw [agrees.mem.agree a (by
            simp only [FrameAt.hidden, inStack]; simpa [EntryRun.frameAt] using notCaller), outMem]
          rfl
      regions := by rw [memFinal, leftMem]; exact agrees.regions
      defined := by rw [undefFinal]; exact undefLeft
      readable := fun a h => by
        rw [outMem, dataEq] at h
        have outStack := agrees.leaveView a h
        obtain ⟨readable, notHidden⟩ := agrees.mem.readable a (leaveFrame_access.1 h)
        rw [memFinal, leftMem]
        simp only [FrameAt.hidden, outStack] at notHidden
        exact ⟨readable, notHidden⟩
      writable := fun a h => by
        rw [outMem] at h
        rw [memFinal, leftMem]; exact agrees.mem.writable a (leaveFrame_access.2 h) }

end SelTarget

end Millipede.Backend

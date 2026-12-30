module

public import Millipede.Backend.SelEntry

/-!
# The return pattern

`selectReturn` proves that at a `ret` the machine moves the results to the result registers via
`SpotTransfer.run`, runs the epilogue as `Patterns.leave_runs` says, and returns with
`Patterns.ret_step`.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Parameters of a Lin return step. This is data. -/
public structure ReturnedCtx (L : Type) (wordBits : Nat) where
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the return step -/
  state : Lin.State L wordBits
  /-- start byte address of the frame data block -/
  dataAddr : Nat
  /-- byte length of the frame data block -/
  dataBytes : Nat
  /-- returned outcome produced by Lin -/
  out : Lin.Returned wordBits

/-- Evidence describing a Lin return step at `ret vals`, where the returned outcome carries the
evaluated words, frame-left memory, and events. This is proof-only evidence. -/
public structure ReturnedStep {L : Type} [DecidableEq L] {wordBits : Nat}
    (c : ReturnedCtx L wordBits) (vals : List (Lin.Operand L)) : Prop where
  /-- the instruction at `c.state.pc` is `ret vals` -/
  atRet : c.code[c.state.pc]? = some (.ret vals)
  /-- the returned result words are the evaluated operands -/
  resultsEq : c.out.outcome.results = Lin.Operand.evalList c.state.vals vals
  /-- the returned memory drops the function's data block -/
  memEq : c.out.outcome.mem = leaveFrame c.state.mem c.dataAddr c.dataBytes
  /-- the returned event log matches `c.state.world` -/
  worldEq : c.out.outcome.world = c.state.world

/-- Lin returns only at a `ret`, with the words of its operands, its memory without the data
block's region, and its events. -/
public theorem step_returned {L : Type} [DecidableEq L] {wordBits : Nat}
    {setting : Lin.Setting L wordBits} {c : ReturnedCtx L wordBits}
    (h :
      (Lin.step setting c.code c.state).map (Lin.Config.leave c.dataAddr c.dataBytes) =
        some (.returned c.out)) :
    ∃ vals, ReturnedStep c vals := by
  obtain ⟨cfg, hstep, hleave⟩ := Option.map_eq_some_iff.mp h
  cases cfg with
  | running _ => cases hleave
  | returned _ =>
    cases hget : c.code[c.state.pc]? with
    | none =>
      rw [Backend.step_none _ hget] at hstep
      cases hstep
    | some instr =>
      cases instr <;> simp only [Lin.step, hget, Lin.State.next, Lin.State.jump] at hstep <;>
        (repeat' split at hstep) <;>
        simp only [Lin.Config.leave, Option.map_eq_some_iff, Option.some.injEq,
          Lin.Config.returned.injEq, reduceCtorEq] at hstep hleave <;>
        first
        | ( obtain ⟨_, _, hstep⟩ := hstep
            cases hstep)
        | ( subst hstep
            exact ⟨_, hget, by rw [← hleave], by rw [← hleave], by rw [← hleave]⟩)

/-- An address is outside a range exactly when it is below it or past it. -/
public theorem inRange_false_iff {low count a : Nat} :
    inRange low count a = false ↔ a < low ∨ low + count ≤ a := by
  simp [inRange]
  omega

/-- Leaving the frame only drops a region, so what may be read or written after is so before. -/
private theorem leaveFrame_access {mem : Memory} {addr bytes a : Nat} :
    ((leaveFrame mem addr bytes).readable a 1 = true → mem.readable a 1 = true) ∧
      ((leaveFrame mem addr bytes).writable a 1 = true → mem.writable a 1 = true) := by
  constructor <;>
    simp only [leaveFrame, Memory.readable, Memory.writable, List.all_eq_true, List.any_eq_true] <;>
    exact fun h i hi =>
      let ⟨r, hr, c⟩ := h i hi
      ⟨r, List.mem_of_mem_erase hr, c⟩

/-- A single machine step from `state` to `next` whose starting and ending stack pointers lie in
`[low, high]`. This is a mix: `next` is data, and `start`, `step`, and `bound` are proof-only
evidence. -/
public structure SpStepIn (t : SelTarget) (env : t.Env) (state : t.State) (low high : Nat) where
  /-- machine state after the single step -/
  next : t.State
  /-- the stack pointer lies in `[low, high]` before the step -/
  start : t.SpIn low high state
  /-- the machine takes one step from `state` to `next` -/
  step : t.step env state = some next
  /-- the stack pointer lies in `[low, high]` after the step -/
  bound : t.SpIn low high next

/-- A run of one step whose two states have the stack pointer in bounds keeps it in bounds. -/
public theorem SpWithin.one {t : SelTarget} {env : t.Env} {state : t.State} {low high : Nat}
    (one : t.SpStepIn env state low high) : t.SpWithin env state 1 low high := by
  intro k reached hk hreached
  cases k with
  | zero =>
    simp only [stepN, Option.some.injEq] at hreached
    rw [← hreached]
    exact one.start
  | succ k =>
    obtain rfl : k = 0 := by omega
    simp only [stepN, one.step, Option.bind_some, Option.some.injEq] at hreached
    rw [← hreached]
    exact one.bound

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

/-- Outcome of running a `ret` pattern to completion. This is proof-only evidence. -/
public structure ReturnOut (t : SelTarget) (image : t.SelImage) (run : t.EntryRun) (need : Nat)
    (mach : t.State) (out : Lin.Returned t.wordBits) (steps : Nat) (final : t.State) : Prop where
  /-- the step count is at most twice the function's longest pattern -/
  stepsLe : steps ≤ 2 * t.kit.maxInstrLen image.fn
  /-- the machine reaches `final` in `steps` steps -/
  ran : t.stepN image.env steps mach = some final
  /-- the stack pointer stays within the call's stack -/
  within :
    t.SpWithin image.env mach steps (run.sp.toNat + t.retBytes - need) (run.sp.toNat + t.retBytes)
  /-- `final` satisfies the caller's `ExitOk` contract -/
  exitOk : t.ExitOk run.entry run.sp run.retAddr need run.callerHidden out.outcome final

/-- Parameters for `selectReturn`. This is data. -/
public structure SelectReturnCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- entry run context -/
  run : t.EntryRun
  /-- stack budget reserved for the call -/
  need : Nat
  /-- machine state after the prologue head -/
  headed : t.State
  /-- Lin state at the `ret` instruction -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the return pattern -/
  mach : t.State
  /-- returned outcome produced by Lin -/
  out : Lin.Returned t.wordBits

/-- Preconditions for `selectReturn`. This is proof-only evidence. -/
public structure SelectReturnReq (t : SelTarget) (c : t.SelectReturnCtx) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.image
  /-- the machine is at the start of the `ret` pattern -/
  at_ : t.AtPattern c.image (c.run.frameAt (t.frameOf c.image.fn) c.need c.headed) c.lin c.mach
  /-- Lin's step returns `c.out` after leaving the frame -/
  step :
    (Lin.step (c.run.setting c.image) c.image.fn.code c.lin).map
        (Lin.Config.leave (t.dataAddrAt (t.frameOf c.image.fn) c.run.sp)
          (t.frameOf c.image.fn).dataBytes) =
      some (.returned c.out)

/-! ## Return pattern decomposition, result `SpotTransfer`, epilogue, and `ret` -/

/-- Active frame placement of a `SelectReturnCtx`. -/
private abbrev SelectReturnCtx.frameAt {t : SelTarget} (c : t.SelectReturnCtx) : t.FrameAt :=
  c.run.frameAt (t.frameOf c.image.fn) c.need c.headed

/-- What the pattern of a return is: the results moved at once, then the epilogue and `ret`. -/
private theorem selectRet_ok {t : SelTarget} {ctx : SelCtx t.Reg} {srcs : List (Src (Spot t.Reg))}
    {pat : List t.Instr} (h : t.kit.selectRet ctx srcs = .ok pat) :
    ∃ code,
      t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results srcs) = .ok code ∧
        pat = code ++ t.kit.leave ctx.frame ++ [t.kit.ret] := by
  unfold SelKit.selectRet at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨code, hcode, rfl⟩

/-- Parameters for running the result moves and epilogue before `ret`. This is data. -/
private structure ReturnPrefixCtx (t : SelTarget) where
  /-- enclosing return context -/
  base : t.SelectReturnCtx
  /-- return value operands -/
  vals : List (Lin.Operand (Loc t.Reg))
  /-- instructions emitted by `parallelMove` for the results -/
  code : List t.Instr

/-- The `SpotTransfer` moving return operands `p.vals` into the target's result registers. -/
private abbrev ReturnPrefixCtx.transfer {t : SelTarget} (p : ReturnPrefixCtx t) : t.SpotTransfer :=
  ⟨p.base.frameAt.sp, (t.kit.ctxOf p.base.image.fn).frame.stackBytes, p.base.mach,
    t.kit.conv.results.map Spot.reg, p.vals.map (t.kit.ctxOf p.base.image.fn).src, fun i =>
    (p.vals.map (·.eval p.base.lin.vals)).getD i 0, p.code⟩

/-- Register, memory, and world postconditions of running the epilogue. This is proof-only
evidence. -/
private structure EpilogueOut (t : SelTarget) (fn : Lin.Fn (Loc t.Reg))
    (entry moved left : t.State) : Prop where
  /-- frame pointer and saved registers are restored to their entry values -/
  saved : ∀ r ∈ t.fp :: (t.frameOf fn).savedRegs, t.regs left r = t.regs entry r
  /-- non-scratch, non-reserved registers not restored by the epilogue keep their values -/
  other :
    ∀ r,
      r ≠ t.sp →
        r ∉ t.fp :: (t.frameOf fn).savedRegs →
        r ∉ t.kit.conv.scratch → r ∉ t.kit.conv.reserved → t.regs left r = t.regs moved r
  /-- memory is unchanged by the epilogue -/
  mem : t.mem left = t.mem moved
  /-- no byte is undefined after the epilogue -/
  defined : ∀ a, t.undef left a = false
  /-- events are unchanged by the epilogue -/
  world : t.world left = t.world moved

/-- Witness states and step count produced by running the result moves and epilogue before `ret`.
This is data. -/
private structure ReturnPrefixData (t : SelTarget) where
  /-- machine state after the result moves -/
  moved : t.State
  /-- machine state after the epilogue -/
  left : t.State
  /-- number of machine steps taken by moves and epilogue -/
  count : Nat

/-- Intermediate post-epilogue and post-`ret` evidence gathered before building `ExitOk`. This is
proof-only evidence. -/
private structure ReturnPost (t : SelTarget) (p : ReturnPrefixCtx t) (d : ReturnPrefixData t)
    (final : t.State) : Prop where
  /-- the pre-return state agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf p.base.image.fn) p.base.frameAt p.base.lin p.base.mach
  /-- Lin's return step matches `p.vals` and `p.base.out` -/
  retStep :
    ReturnedStep
      ⟨p.base.image.fn.code, p.base.lin, t.dataAddrAt (t.frameOf p.base.image.fn) p.base.run.sp,
        (t.frameOf p.base.image.fn).dataBytes, p.base.out⟩
      p.vals
  /-- the result transfer placed the return words and wrote only result and scratch registers -/
  moves : p.transfer.Out d.moved
  /-- the epilogue restored `fp` and saved registers, kept other registers, and kept memory -/
  epilogue : EpilogueOut t p.base.image.fn p.base.run.entry d.moved d.left
  /-- control transfers to `p.base.run.retAddr` -/
  pc : t.pc final = p.base.run.retAddr
  /-- stack pointer pops `retBytes` back to the caller's stack -/
  sp :
    t.regs final t.sp =
      some
        (BitVec.ofNat t.wordBits (p.base.run.sp.toNat + t.retBytes - t.retBytes) +
          BitVec.ofNat t.wordBits t.retBytes)
  /-- all registers other than `sp` are unchanged by `ret` -/
  regs : ∀ r, r ≠ t.sp → t.regs final r = t.regs d.left r
  /-- memory is unchanged by `ret` -/
  mem : t.mem final = t.mem d.left
  /-- definedness map is unchanged by `ret` -/
  defined : t.undef final = t.undef d.left
  /-- events are unchanged by `ret` -/
  world : t.world final = t.world d.left
  /-- execution continues without halting -/
  exitStatus : t.exitStatus final = none

/-- Kept registers retain their entry values and result registers hold the returned words after
the return sequence. -/
private theorem return_regs_ok {t : SelTarget} (laws : t.Laws) {p : ReturnPrefixCtx t}
    {d : ReturnPrefixData t} {final : t.State} (rp : ReturnPost t p d final) :
    (∀ r ∈ t.keptRegs, t.regs final r = t.regs p.base.run.entry r) ∧
      ∀ i (hi : i < p.base.out.outcome.results.length) (hi' : i < t.kit.conv.results.length),
        t.regs final t.kit.conv.results[i] = some p.base.out.outcome.results[i] := by
  obtain ⟨_, writes, which⟩ := rp.moves.writes.of_regs
  refine ⟨fun r hr => ?_, fun i hi hi' => ?_⟩
  · have notSp : r ≠ t.sp :=
      (List.mem_cons.mp hr).elim
        (fun e => by
          rw [e]
          exact laws.fp_ne_sp)
        fun cal => (laws.allocatable_ne (laws.calleeSaved_ok r cal)).1
    rw [rp.regs r notSp]
    rcases List.mem_cons.mp hr with rfl | callee
    · exact rp.epilogue.saved _ (List.mem_cons_self ..)
    by_cases saved : r ∈ (t.frameOf p.base.image.fn).savedRegs
    · exact rp.epilogue.saved r (List.mem_cons_of_mem _ saved)
    have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
    rw [rp.epilogue.other r alloc.1 (by simp [alloc.2.1, saved]) alloc.2.2.1 alloc.2.2.2,
      writes.regs r fun hr =>
        not_callee laws ((which r hr).imp_left fun res => (laws.results_ok r res).2) callee]
    exact rp.agrees.unsavedKept r callee saved
  · have hr := List.getElem_mem hi'
    have alloc := laws.allocatable_ne (laws.results_ok _ hr).1
    have notSaved : t.kit.conv.results[i] ∉ t.fp :: (t.frameOf p.base.image.fn).savedRegs :=
      fun hs =>
      (List.mem_cons.mp hs).elim alloc.2.1 fun hs =>
        not_callee laws (.inl (laws.results_ok _ hr).2) (savedRegs_callee laws p.base.image.fn _ hs)
    have hv : i < p.vals.length := by
      have hlt := hi
      rw [rp.retStep.resultsEq] at hlt
      simpa [Lin.Operand.evalList] using hlt
    have hheld := rp.moves.held i (by simpa using hi') (by simpa using hv)
    simp only [List.getElem_map, spotValue] at hheld
    rw [rp.regs _ alloc.1, rp.epilogue.other _ alloc.1 notSaved alloc.2.2.1 alloc.2.2.2, hheld]
    have hget := List.getElem_of_eq rp.retStep.resultsEq hi
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem
          (show i < (p.vals.map (·.eval p.base.lin.vals)).length by simpa using hv),
      Option.getD_some, List.getElem_map]
    simpa only [Lin.Operand.evalList, List.getElem_map] using congrArg some hget.symm

/-- Post-move, post-epilogue, and post-return evidence yields `ExitOk`. -/
private theorem return_exitOk {t : SelTarget} (laws : t.Laws) {p : ReturnPrefixCtx t}
    {d : ReturnPrefixData t} {final : t.State} (rp : ReturnPost t p d final) :
    t.ExitOk p.base.run.entry p.base.run.sp p.base.run.retAddr p.base.need p.base.run.callerHidden
      p.base.out.outcome final := by
  have agrees := rp.agrees
  have noWrap := agrees.noWrap
  have frameTop := agrees.frameTop
  simp only [ctxOf_frame, SelectReturnCtx.frameAt, EntryRun.frameAt] at frameTop noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n :=
      p.base.run.sp.toNat + t.retBytes - (t.frameOf p.base.image.fn).stackBytes) (by omega)
  obtain ⟨_, writes, -⟩ := rp.moves.writes.of_regs
  have leftMem : t.mem d.left = t.mem p.base.mach := rp.epilogue.mem.trans writes.mem_eq
  have regsOk := return_regs_ok laws rp
  exact
    { pc := rp.pc, running := rp.exitStatus
      spKept := by simpa using rp.sp
      kept := regsOk.1, results := regsOk.2
      world := by rw [rp.world, rp.epilogue.world, writes.world, agrees.world, rp.retStep.worldEq]
      mem := fun a outside => by
        rw [rp.mem, leftMem]
        have inStack : p.base.frameAt.inStack a = false := by
          simp only [FrameAt.inStack, SelectReturnCtx.frameAt, EntryRun.frameAt]
          rw [inRange_false_iff] at outside ⊢
          omega
        split
        · exact agrees.callerKept a ‹_› inStack
        · rename_i notCaller
          rw [agrees.mem.agree a
              (by
                simp only [FrameAt.hidden, inStack]
                simpa [SelectReturnCtx.frameAt, EntryRun.frameAt] using notCaller),
            rp.retStep.memEq]
          rfl
      regions := by
        rw [rp.mem, leftMem]
        exact agrees.regions
      defined := by simpa [rp.defined] using rp.epilogue.defined
      readable := fun a h => by
        rw [rp.retStep.memEq] at h
        have outStack :=
          agrees.leaveView a
            (by
              simpa only [dataAddrAt, SelectReturnCtx.frameAt, EntryRun.frameAt, ctxOf_frame,
                spNat] using h)
        obtain ⟨readable, notHidden⟩ := agrees.mem.readable a (leaveFrame_access.1 h)
        rw [rp.mem, leftMem]
        simp only [FrameAt.hidden, outStack] at notHidden
        exact ⟨readable, notHidden⟩
      writable := fun a h => by
        rw [rp.retStep.memEq] at h
        rw [rp.mem, leftMem]
        exact agrees.mem.writable a (leaveFrame_access.2 h) }

/-- Preconditions for running the result moves and epilogue before `ret`. This is proof-only
evidence. -/
private structure ReturnPrefixReq (t : SelTarget) (p : ReturnPrefixCtx t) : Prop where
  /-- top-level `selectReturn` preconditions hold -/
  baseReq : t.SelectReturnReq p.base
  /-- the current instruction is `ret p.vals` -/
  hget : p.base.image.fn.code[p.base.lin.pc]? = some (.ret p.vals)
  /-- `parallelMove` emits `p.code` -/
  hmoves :
    t.kit.parallelMove t.kit.temp
        (regMoves t.kit.conv.results (p.vals.map (t.kit.ctxOf p.base.image.fn).src)) =
      .ok p.code
  /-- `p.code ++ leave` sits at the start of the `ret` pattern -/
  hpiece :
    PieceAt p.base.image.instrs (p.code ++ t.kit.leave (t.frameOf p.base.image.fn))
      (t.patternStart p.base.image.fn p.base.lin.pc)

/-- Evidence that the result moves and epilogue before `ret` ran on the machine to `d.left`.
This is proof-only evidence. -/
private structure ReturnPrefixOut (t : SelTarget) (p : ReturnPrefixCtx t) (d : ReturnPrefixData t) :
    Prop where
  /-- step count for moves and epilogue -/
  countLe : d.count ≤ 2 * (p.code.length + (t.kit.leave (t.frameOf p.base.image.fn)).length)
  /-- machine execution from `p.base.mach` to `d.left` at the `ret` instruction -/
  ran :
    t.stepN p.base.image.env d.count p.base.mach =
      some
        (t.withPc d.left
          (codeAddr p.base.image.placement p.base.image.asm
            (t.patternStart p.base.image.fn p.base.lin.pc + p.code.length +
              (t.kit.leave (t.frameOf p.base.image.fn)).length)
            t.wordBits))
  /-- stack pointer stays within the call's stack during moves and epilogue -/
  within :
    t.SpWithin p.base.image.env p.base.mach d.count (p.base.run.sp.toNat + t.retBytes - p.base.need)
      (p.base.run.sp.toNat + t.retBytes)
  /-- stack pointer at `d.left` is ready for `ret` -/
  spLeft :
    t.regs d.left t.sp =
      some (BitVec.ofNat t.wordBits (p.base.run.sp.toNat + t.retBytes - t.retBytes))
  /-- stack pointer at `d.left` lies inside the call's stack -/
  leftIn :
    t.SpIn (p.base.run.sp.toNat + t.retBytes - p.base.need) (p.base.run.sp.toNat + t.retBytes)
      d.left
  /-- return address at `d.left` matches `p.base.run.retAddr` -/
  retLeft : t.retAt d.left p.base.run.retAddr
  /-- process is still running at `d.left` -/
  exitLeft : t.exitStatus d.left = none
  /-- result `SpotTransfer` postcondition -/
  moves : p.transfer.Out d.moved
  /-- epilogue postcondition -/
  epilogue : EpilogueOut t p.base.image.fn p.base.run.entry d.moved d.left

/-- The result moves lift onto `SpotTransfer.run`, placing each return word in its result register. -/
private theorem return_moves {t : SelTarget} (tp : t.TargetProof) {p : ReturnPrefixCtx t}
    (req : ReturnPrefixReq t p) : ∃ moved, p.transfer.Out moved := by
  have ok := select_ok req.baseReq.placed.selected
  have live :=
    (liveAt tp.laws (ps := ⟨p.base.image.fn, p.base.image.instrs, p.base.lin.pc⟩) ok req.hget).reads
  have useIn : ∀ v ∈ p.vals, ∀ l, v = .loc l → l ∈ usesOf (Lin.Instr.ret p.vals) := fun v hv l e =>
    List.mem_flatMap.mpr ⟨v, hv, by simp [e, operandLocs]⟩
  have noScratch : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch := fun _ h =>
    (tp.laws.allocatable_ok _ h).2
  refine
    SpotTransfer.run (tp.laws.moveLaws tp.patterns) (tr := p.transfer)
      { body := req.baseReq.at_.agrees.inBody
        nodup := nodup_regSpots tp.laws.results_nodup
        dstOk := DstSpotOk.of_allocs noScratch fun r hr => (tp.laws.results_ok r hr).1
        srcOk := fun i _ hs =>
          SrcSpotOk.of_operands tp.laws.frameConv_wordBytes noScratch
            (fun v hv =>
              operandOk_of_live tp.laws (ps :=
                ⟨p.base.image.fn, p.base.image.instrs, p.base.lin.pc⟩) ok fun l e =>
                live l (useIn v hv l e))
            i hs
        held := fun i _ hs => by
          simp only [List.length_map, List.getElem_map] at hs ⊢
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem
                (show i < (p.vals.map (·.eval p.base.lin.vals)).length by simpa using hs),
            Option.getD_some, List.getElem_map]
          cases hv : p.vals[i] with
          | imm _ => rfl
          | loc l =>
            exact req.baseReq.at_.agrees.live l (live l (useIn _ (List.getElem_mem hs) l hv))
        hcode := by
          rw [← regMoves_eq_zipMoves]
          exact req.hmoves }

/-- The result moves and epilogue before `ret` run on the machine to a state ready for `ret`. -/
private theorem return_prefix_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {p : ReturnPrefixCtx t} (req : ReturnPrefixReq t p) :
    ∃ d : ReturnPrefixData t, ReturnPrefixOut t p d := by
  let top := p.base.run.sp.toNat + t.retBytes
  let low := top - p.base.need
  have agrees := req.baseReq.at_.agrees
  have entered := agrees.entered
  have frameTop := agrees.frameTop
  have noWrap := agrees.noWrap
  have stackLe := agrees.stackWritable.1
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - (t.frameOf p.base.image.fn).stackBytes)
      (by omega)
  rw [spNat] at frameTop stackLe
  obtain ⟨moved, movesOut⟩ := return_moves ⟨laws, patterns⟩ req
  obtain ⟨_, writes, -⟩ := movesOut.writes.of_regs
  have movedMem := writes.mem_eq
  have hleave :=
    patterns.leave_runs (t.frameOf p.base.image.fn) p.base.run.entry p.base.headed moved top
      p.base.run.retAddr laws.frameConv_wordBytes entered.sp noWrap (by omega) agrees.aligned
      entered.writable entered.defined entered.keptDefined entered.savedCallee entered.retAt
      entered.ran (movesOut.straight.sp.trans agrees.sp)
      (fun a h => by
        rw [movedMem]
        exact
          agrees.savedKept a
            (by
              simp only [FrameAt.savedArea, inRange, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              simp only [EntryRun.frameAt, ctxOf_frame]
              rw [spNat]
              omega))
      (by simpa [movedMem, EntryRun.frameAt] using agrees.regions) (writes.defined agrees.defined)
  match hleave with
  |
  ⟨left, runLeave, spLeft, retLeft, saved, other, mem, defRegs, regions,
      exitEq⟩ =>
    have parts := PieceAt.append req.hpiece
    have leftIn := runLeave.last.widen (low' := low) (by omega) (Nat.le_refl _)
    have codeRun :=
      (movesOut.straight.codeSteps ⟨parts.1, agrees.spIn⟩).trans
        ((runLeave.widen (low' := low) (by omega) (Nat.le_refl _)).codeSteps parts.2)
    let site : t.MachineSite :=
      ⟨p.base.image.env, p.base.image.placement, p.base.image.instrs, p.base.image.asm, low, top⟩
    obtain ⟨count, machRun⟩ :=
      CodeStepsIn.machine laws (site := site)
        ⟨codeRun, req.baseReq.placed.placedIn req.baseReq.at_.codeIn, agrees.running, leftIn⟩
    have self :
      t.withPc p.base.mach
          (codeAddr p.base.image.placement p.base.image.asm
            (t.patternStart p.base.image.fn p.base.lin.pc) t.wordBits) =
        p.base.mach :=
      (congrArg (t.withPc p.base.mach) req.baseReq.at_.pc.symm).trans (laws.withPc_pc p.base.mach)
    exact
      ⟨⟨moved, left, count⟩, by
        simpa [ReturnPrefixCtx.transfer, Nat.add_comm] using machRun.stepsLe, by
        simpa [site, self] using machRun.ran, by simpa [site, self] using machRun.within, spLeft,
        leftIn, retLeft, exitEq.trans (writes.exitStatus.trans agrees.running), movesOut,
        ⟨saved, other, mem, defRegs, regions⟩⟩

/-- Preconditions for completing the return sequence with the final `ret` instruction. This is
proof-only evidence. -/
private structure ReturnFinishReq (t : SelTarget) (p : ReturnPrefixCtx t) (d : ReturnPrefixData t) :
    Prop where
  /-- top-level `selectReturn` preconditions hold -/
  baseReq : t.SelectReturnReq p.base
  /-- Lin's return step matches `p.vals` and `p.base.out` -/
  retStep :
    ReturnedStep
      ⟨p.base.image.fn.code, p.base.lin, t.dataAddrAt (t.frameOf p.base.image.fn) p.base.run.sp,
        (t.frameOf p.base.image.fn).dataBytes, p.base.out⟩
      p.vals
  /-- the full return pattern length is within `maxInstrLen` -/
  patLength :
    (p.code ++ t.kit.leave (t.frameOf p.base.image.fn) ++ [t.kit.ret]).length ≤
      t.kit.maxInstrLen p.base.image.fn
  /-- `t.kit.ret` sits immediately after the result moves and epilogue -/
  retAt :
    p.base.image.instrs[t.patternStart p.base.image.fn p.base.lin.pc + p.code.length +
          (t.kit.leave (t.frameOf p.base.image.fn)).length]? =
      some t.kit.ret
  /-- the result moves and epilogue ran to `d.left` -/
  pre : ReturnPrefixOut t p d

/-- The `ret` instruction completes the return sequence from `d.left`. -/
private theorem return_finish_step {t : SelTarget} (tp : t.TargetProof) {p : ReturnPrefixCtx t}
    {d : ReturnPrefixData t} (fin : ReturnFinishReq t p d) :
    ∃ steps final,
      t.ReturnOut p.base.image p.base.run p.base.need p.base.mach p.base.out steps final := by
  have req := fin.baseReq
  have pre := fin.pre
  have noWrap := req.at_.agrees.noWrap
  simp only [EntryRun.frameAt] at noWrap
  have leftMem : t.mem d.left = t.mem p.base.mach :=
    pre.epilogue.mem.trans pre.moves.writes.of_regs.choose_spec.1.mem_eq
  have hret :=
    tp.patterns.ret_step p.base.image.env p.base.image.placement p.base.image.instrs
      p.base.image.asm _ _ p.base.run.retAddr _
      (by
        rw [tp.laws.mem_withPc, leftMem]
        exact req.placed.placedIn req.at_.codeIn)
      fin.retAt (tp.laws.pc_withPc _ _) (by rw [tp.laws.exitStatus_withPc, pre.exitLeft])
      ((tp.laws.retAt_withPc _ _ _).mpr pre.retLeft)
      (by
        rw [tp.laws.regs_withPc]
        exact pre.spLeft)
  match hret with
  |
  ⟨final, stepRet, pcFinal, spFinal, regsFinal, memFinal, undefFinal, worldFinal,
      exitFinal⟩ =>
    simp only [tp.laws.regs_withPc, tp.laws.mem_withPc, tp.laws.undef_withPc,
      tp.laws.world_withPc] at regsFinal memFinal undefFinal worldFinal
    have spTopNat :
      (BitVec.ofNat t.wordBits (p.base.run.sp.toNat + t.retBytes - t.retBytes) +
            BitVec.ofNat t.wordBits t.retBytes).toNat =
        p.base.run.sp.toNat + t.retBytes := by
      simp only [Nat.add_sub_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt noWrap]
    have hcountLe := pre.countLe
    have patLength := fin.patLength
    refine ⟨d.count + 1, final, ?_, ?_, ?_, ?_⟩
    · simp at patLength hcountLe ⊢
      omega
    · rw [stepN_add, pre.ran, Option.bind_some]
      simp [stepN, stepRet]
    · exact
        pre.within.append
          ⟨_, pre.ran,
            SpWithin.one
              ⟨final, pre.leftIn.of_sp (by rw [tp.laws.regs_withPc]), stepRet,
                ⟨_, spFinal, by omega, by omega⟩⟩⟩
    · exact
        return_exitOk tp.laws
          ⟨req.at_.agrees, fin.retStep, pre.moves, pre.epilogue, pcFinal, spFinal, regsFinal,
            memFinal, undefFinal, worldFinal, exitFinal⟩

/-- A return gives back what Lin returns. From a machine state at the pattern of a `ret` that
agrees with Lin, the machine moves the results, runs the epilogue and returns as `ExitOk` says,
with the outcome Lin's return leaves, keeping the stack pointer within the call's stack, in at
most twice the longest pattern of any Lin instruction of the function. -/
public theorem selectReturn {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.SelectReturnCtx} (req : t.SelectReturnReq c) :
    ∃ steps final, t.ReturnOut c.image c.run c.need c.mach c.out steps final := by
  obtain ⟨vals, retStep⟩ :=
    step_returned (c :=
      ⟨c.image.fn.code, c.lin, t.dataAddrAt (t.frameOf c.image.fn) c.run.sp,
        (t.frameOf c.image.fn).dataBytes, c.out⟩)
      req.step
  obtain ⟨pat, pAt⟩ :=
    pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.placed.selected retStep.atRet
  obtain ⟨code, hmoves, patEq⟩ := selectRet_ok (ctx := t.kit.ctxOf c.image.fn) pAt.selected
  have parts :=
    PieceAt.append
      (by
        rw [← patEq]
        exact pAt.at_)
  let p : ReturnPrefixCtx t := ⟨c, vals, code⟩
  obtain ⟨prefData, pre⟩ :=
    return_prefix_run laws patterns (p := p)
      ⟨req, retStep.atRet, hmoves, by simpa [ctxOf_frame] using parts.1⟩
  have patLength :
    (code ++ t.kit.leave (t.frameOf c.image.fn) ++ [t.kit.ret]).length ≤
      t.kit.maxInstrLen c.image.fn := by
    simpa [ctxOf_frame, patEq] using t.kit.maxInstrLen_ge c.image.fn retStep.atRet pAt.selected
  have retAt :
    c.image.instrs[t.patternStart c.image.fn c.lin.pc + code.length +
          (t.kit.leave (t.frameOf c.image.fn)).length]? =
      some t.kit.ret := by
    simpa [Nat.add_assoc, ctxOf_frame] using parts.2 0 (by simp)
  exact return_finish_step ⟨laws, patterns⟩ ⟨req, retStep, patLength, retAt, pre⟩

end SelTarget

end Millipede.Backend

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

/-- Decomposition of a return pattern emitted by `SelKit.selectRet`. This is proof-only
evidence. -/
private structure SelectRetSpec (t : SelTarget) (ctx : SelCtx t.Reg)
    (srcs : List (Src (Spot t.Reg))) (pat code : List t.Instr) : Prop where
  /-- the number of return values fits in the result registers -/
  few : srcs.length ≤ t.kit.conv.results.length
  /-- `parallelMove` emits `code` for moving return values into result registers -/
  hmoves : t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results srcs) = .ok code
  /-- the return pattern consists of `code`, the epilogue, and the return instruction -/
  patEq : pat = code ++ t.kit.leave ctx.frame ++ [t.kit.ret]

/-- What the pattern of a return is: the results, as many as the result registers take, moved
at once, then the epilogue and the return. -/
private theorem selectRet_ok {t : SelTarget} {ctx : SelCtx t.Reg} {srcs : List (Src (Spot t.Reg))}
    {pat : List t.Instr} (h : t.kit.selectRet ctx srcs = .ok pat) :
    ∃ code, SelectRetSpec t ctx srcs pat code := by
  unfold SelKit.selectRet at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i notGt
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨code, Nat.not_lt.mp notGt, hcode, rfl⟩

/-- Parameters for moving return values into the result registers. This is data. -/
private structure ReturnMovesCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected instructions for `fn` -/
  instrs : List t.Instr
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state at the `ret` instruction -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the result moves -/
  mach : t.State
  /-- return value operands -/
  vals : List (Lin.Operand (Loc t.Reg))
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

/-- Preconditions for moving return values into the result registers. This is proof-only
evidence. -/
private structure ReturnMovesReq (t : SelTarget) (c : ReturnMovesCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.fn c.instrs
  /-- the machine agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf c.fn) c.frameAt c.lin c.mach
  /-- the current instruction is `ret c.vals` -/
  hget : c.fn.code[c.lin.pc]? = some (.ret c.vals)
  /-- `parallelMove` emits `c.code` -/
  hcode :
    t.kit.parallelMove t.kit.temp
        (regMoves t.kit.conv.results (c.vals.map (t.kit.ctxOf c.fn).src)) =
      .ok c.code

/-- Result-register and write postconditions of moving return values. This is proof-only
evidence. -/
private structure ReturnMovesDone (t : SelTarget) (lin : Lin.State (Loc t.Reg) t.wordBits)
    (vals : List (Lin.Operand (Loc t.Reg))) (mach moved : t.State) : Prop where
  /-- each result register holds its evaluated return word -/
  results :
    ∀ i (h : i < vals.length) (h' : i < t.kit.conv.results.length),
      t.regs moved t.kit.conv.results[i] = some (vals[i].eval lin.vals)
  /-- only result and scratch registers were written, and no memory -/
  writes :
    ∃ regs,
      t.Writes regs [] mach moved ∧ ∀ r ∈ regs, r ∈ t.kit.conv.results ∨ r ∈ t.kit.conv.scratch

/-- Outcome of moving return values into the result registers. This is proof-only evidence. -/
private structure ReturnMovesOut (t : SelTarget) (c : ReturnMovesCtx t) (moved : t.State) :
    Prop where
  /-- the move code runs straight from `c.mach` to `moved` -/
  straight : t.Straight c.code c.mach moved
  /-- result registers hold the return words and only result or scratch registers were written -/
  done : ReturnMovesDone t c.lin c.vals c.mach moved

/-- **The result moves run.** At a `ret`, from a state that agrees with Lin, the parallel move of
the result words leaves each in its result register, writing no memory and nothing but the
result registers and scratch registers. -/
private theorem return_moves {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : ReturnMovesCtx t} (req : ReturnMovesReq t c) : ∃ moved, ReturnMovesOut t c moved := by
  have live := (liveAt laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) req.ok req.hget).reads
  have useIn : ∀ v ∈ c.vals, ∀ l, v = .loc l → l ∈ usesOf (Lin.Instr.ret c.vals) := fun v hv l e =>
    List.mem_flatMap.mpr ⟨v, hv, by simp [e, operandLocs]⟩
  have argsOk : ∀ arg ∈ c.vals, t.OperandOk (t.kit.ctxOf c.fn).frame arg := fun arg harg =>
    operandOk_of_live laws (ps := ⟨c.fn, c.instrs, c.lin.pc⟩) (op := arg) req.ok
      (fun l e => live l (useIn _ harg l e))
  let rc : t.RegMovesCtx :=
    { ctx := t.kit.ctxOf c.fn
      base := c.frameAt.sp
      state := c.mach
      dstRegs := t.kit.conv.results
      args := c.vals
      vals := c.vals.map (·.eval c.lin.vals)
      code := c.code }
  have regReq : t.RegMovesReq rc :=
    { alloc := fun r hr => (laws.allocatable_ok r hr).2
      hwb := laws.frameConv_wordBytes
      body := req.agrees.inBody
      nodup := laws.results_nodup
      dstAlloc := fun r hr => (laws.results_ok r hr).1
      argsOk
      len := by simp [rc]
      held := fun i hi _ => by
        simp only [rc, List.getElem_map]
        cases hv : c.vals[i] with
        | imm _ => rfl
        | loc l => exact req.agrees.live l (live l (useIn _ (List.getElem_mem hi) l hv))
      hcode := req.hcode }
  obtain ⟨moved, out⟩ := regMoves_run (laws.moveLaws patterns) regReq
  refine ⟨moved, out.straight, ⟨fun i hi hi' => ?_, out.writes⟩⟩
  have hres := out.regsHeld i hi' (by simpa [rc] using hi)
  simpa [rc, List.getElem_map] using hres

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

/-- Postconditions of executing the final return instruction from `left` to `final`. This is
proof-only evidence. -/
private structure RetStepOut (t : SelTarget) (run : t.EntryRun) (left final : t.State) : Prop where
  /-- control transfers to `run.retAddr` -/
  pc : t.pc final = run.retAddr
  /-- stack pointer pops `retBytes` back to the caller's stack -/
  sp :
    t.regs final t.sp =
      some
        (BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - t.retBytes) +
          BitVec.ofNat t.wordBits t.retBytes)
  /-- all registers other than `sp` are unchanged -/
  regs : ∀ r, r ≠ t.sp → t.regs final r = t.regs left r
  /-- memory is unchanged -/
  mem : t.mem final = t.mem left
  /-- definedness map is unchanged -/
  defined : t.undef final = t.undef left
  /-- events are unchanged -/
  world : t.world final = t.world left
  /-- execution continues without halting -/
  exitStatus : t.exitStatus final = none

/-- Parameters for assembling `ExitOk` after the return sequence. This is data. -/
private structure ReturnPostCtx (t : SelTarget) where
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
  /-- machine state after the result moves -/
  moved : t.State
  /-- machine state after the epilogue -/
  left : t.State
  /-- final machine state after `ret` -/
  final : t.State
  /-- return value operands -/
  vals : List (Lin.Operand (Loc t.Reg))
  /-- returned outcome produced by Lin -/
  out : Lin.Returned t.wordBits

/-- Intermediate post-epilogue evidence gathered before building `ExitOk`. This is proof-only
evidence. -/
private structure ReturnPost (t : SelTarget) (c : ReturnPostCtx t) : Prop where
  /-- the pre-return state agrees with Lin -/
  agrees :
    t.Agrees (t.kit.ctxOf c.image.fn) (c.run.frameAt (t.frameOf c.image.fn) c.need c.headed) c.lin
      c.mach
  /-- Lin's return step matches `c.vals` and `c.out` -/
  retStep :
    ReturnedStep
      ⟨c.image.fn.code, c.lin, t.dataAddrAt (t.frameOf c.image.fn) c.run.sp,
        (t.frameOf c.image.fn).dataBytes, c.out⟩
      c.vals
  /-- the result moves placed the return words and wrote only result and scratch registers -/
  moves : ReturnMovesDone t c.lin c.vals c.mach c.moved
  /-- the epilogue restored `fp` and saved registers, kept other registers, and kept memory -/
  epilogue : EpilogueOut t c.image.fn c.run.entry c.moved c.left
  /-- the final return instruction transferred control to `c.run.retAddr` and popped `retBytes` -/
  ret : RetStepOut t c.run c.left c.final

/-- Kept registers retain their entry values after the return sequence. -/
private theorem return_kept_regs {t : SelTarget} (laws : t.Laws) {c : ReturnPostCtx t}
    (rp : ReturnPost t c) {r : t.Reg} (hr : r ∈ t.keptRegs) :
    t.regs c.final r = t.regs c.run.entry r := by
  obtain ⟨regs, writes, which⟩ := rp.moves.writes
  have exclusive :
    ∀ r ∈ t.kit.conv.allocatable, ¬(r ∈ t.kit.conv.callerSaved ∧ r ∈ t.kit.conv.calleeSaved) :=
    fun r h => (laws.saved_ok r (laws.allocatable_ne h).2.2.2 (laws.allocatable_ne h).2.2.1).2
  have notSp : r ≠ t.sp :=
    (List.mem_cons.mp hr).elim
      (fun e => by
        rw [e]
        exact laws.fp_ne_sp)
      fun cal => (laws.allocatable_ne (laws.calleeSaved_ok r cal)).1
  rw [rp.ret.regs r notSp]
  rcases List.mem_cons.mp hr with rfl | callee
  · exact rp.epilogue.saved _ (List.mem_cons_self ..)
  by_cases saved : r ∈ (t.frameOf c.image.fn).savedRegs
  · exact rp.epilogue.saved r (List.mem_cons_of_mem _ saved)
  have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
  rw [rp.epilogue.other r alloc.1 (by simp [alloc.2.1, saved]) alloc.2.2.1 alloc.2.2.2,
    writes.regs r fun hr =>
      (which r hr).elim
        (fun res => exclusive r (laws.calleeSaved_ok r callee) ⟨(laws.results_ok r res).2, callee⟩)
        alloc.2.2.1]
  exact rp.agrees.unsavedKept r callee saved

/-- Bounds showing index `i` is in range of both the returned results and the convention's result
registers. This is proof-only evidence. -/
private structure ResultIndex {t : SelTarget} (out : Lin.Returned t.wordBits) (i : Nat) : Prop where
  /-- `i` is within the returned result list -/
  inResults : i < out.outcome.results.length
  /-- `i` is within the target convention's result registers -/
  inRegs : i < t.kit.conv.results.length

/-- Result registers hold the returned words after the return sequence. -/
private theorem return_result_regs {t : SelTarget} (laws : t.Laws) {c : ReturnPostCtx t}
    (rp : ReturnPost t c) {i : Nat} (hi : ResultIndex c.out i) :
    t.regs c.final (t.kit.conv.results[i]'hi.inRegs) =
      some (c.out.outcome.results[i]'hi.inResults) := by
  have exclusive :
    ∀ r ∈ t.kit.conv.allocatable, ¬(r ∈ t.kit.conv.callerSaved ∧ r ∈ t.kit.conv.calleeSaved) :=
    fun r hr => (laws.saved_ok r (laws.allocatable_ne hr).2.2.2 (laws.allocatable_ne hr).2.2.1).2
  have notSaved : ∀ r ∈ t.kit.conv.results, r ∉ t.fp :: (t.frameOf c.image.fn).savedRegs :=
    fun r hr hs =>
      let alloc := (laws.results_ok r hr).1
      (List.mem_cons.mp hs).elim (laws.allocatable_ne alloc).2.1 fun hs =>
      exclusive r alloc ⟨(laws.results_ok r hr).2, savedRegs_callee laws c.image.fn r hs⟩
  have hr := List.getElem_mem hi.inRegs
  have alloc := laws.allocatable_ne (laws.results_ok _ hr).1
  have hv : i < c.vals.length := by
    have hlt := hi.inResults
    rw [rp.retStep.resultsEq] at hlt
    simpa [Lin.Operand.evalList] using hlt
  rw [rp.ret.regs _ alloc.1, rp.epilogue.other _ alloc.1 (notSaved _ hr) alloc.2.2.1 alloc.2.2.2,
    rp.moves.results i hv hi.inRegs]
  congr 1
  have hres := rp.retStep.resultsEq
  symm
  simpa only [Lin.Operand.evalList, List.getElem_map] using List.getElem_of_eq hres hi.inResults

/-- Post-move, post-epilogue, and post-return evidence yields `ExitOk`. -/
private theorem return_exitOk {t : SelTarget} (laws : t.Laws) {c : ReturnPostCtx t}
    (rp : ReturnPost t c) :
    t.ExitOk c.run.entry c.run.sp c.run.retAddr c.need c.run.callerHidden c.out.outcome
      c.final := by
  have agrees := rp.agrees
  have noWrap := agrees.noWrap
  have frameTop := agrees.frameTop
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n :=
      c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes) (by omega)
  obtain ⟨_, writes, -⟩ := rp.moves.writes
  have leftMem : t.mem c.left = t.mem c.mach := rp.epilogue.mem.trans writes.mem_eq
  exact
    { pc := rp.ret.pc
      running := rp.ret.exitStatus
      spKept := by
        rw [rp.ret.sp]
        simp
      kept := fun _ hr => return_kept_regs laws rp hr
      results := fun _ h h' => return_result_regs laws rp ⟨h, h'⟩
      world := by
        rw [rp.ret.world, rp.epilogue.world, writes.world, agrees.world, rp.retStep.worldEq]
      mem := fun a outside => by
        rw [rp.ret.mem, leftMem]
        have inStack :
          (c.run.frameAt (t.frameOf c.image.fn) c.need c.headed).inStack a = false := by
          simp only [FrameAt.inStack, EntryRun.frameAt]
          rw [inRange_false_iff] at outside ⊢
          omega
        split
        · exact agrees.callerKept a ‹_› inStack
        · rename_i notCaller
          rw [agrees.mem.agree a
              (by
                simp only [FrameAt.hidden, inStack]
                simpa [EntryRun.frameAt] using notCaller),
            rp.retStep.memEq]
          rfl
      regions := by
        rw [rp.ret.mem, leftMem]
        exact agrees.regions
      defined := by
        rw [rp.ret.defined]
        exact rp.epilogue.defined
      readable := fun a h => by
        rw [rp.retStep.memEq] at h
        have outStack :=
          agrees.leaveView a
            (by simpa only [dataAddrAt, EntryRun.frameAt, ctxOf_frame, spNat] using h)
        obtain ⟨readable, notHidden⟩ := agrees.mem.readable a (leaveFrame_access.1 h)
        rw [rp.ret.mem, leftMem]
        simp only [FrameAt.hidden, outStack] at notHidden
        exact ⟨readable, notHidden⟩
      writable := fun a h => by
        rw [rp.retStep.memEq] at h
        rw [rp.ret.mem, leftMem]
        exact agrees.mem.writable a (leaveFrame_access.2 h) }

/-- Parameters for running the result moves and epilogue before `ret`. This is data. -/
private structure ReturnPrefixCtx (t : SelTarget) where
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
  /-- return value operands -/
  vals : List (Lin.Operand (Loc t.Reg))
  /-- instructions emitted by `parallelMove` for the results -/
  code : List t.Instr

/-- Preconditions for running the result moves and epilogue before `ret`. This is proof-only
evidence. -/
private structure ReturnPrefixReq (t : SelTarget) (c : ReturnPrefixCtx t) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.image
  /-- the machine is at the start of the `ret` pattern -/
  at_ : t.AtPattern c.image (c.run.frameAt (t.frameOf c.image.fn) c.need c.headed) c.lin c.mach
  /-- the current instruction is `ret c.vals` -/
  hget : c.image.fn.code[c.lin.pc]? = some (.ret c.vals)
  /-- `parallelMove` emits `c.code` -/
  hmoves :
    t.kit.parallelMove t.kit.temp
        (regMoves t.kit.conv.results (c.vals.map (t.kit.ctxOf c.image.fn).src)) =
      .ok c.code
  /-- `c.code ++ leave` sits at the start of the `ret` pattern -/
  hpiece :
    PieceAt c.image.instrs (c.code ++ t.kit.leave (t.frameOf c.image.fn))
      (t.patternStart c.image.fn c.lin.pc)

/-- Witness states and step count produced by running the result moves and epilogue before `ret`.
This is data. -/
private structure ReturnPrefixData (t : SelTarget) where
  /-- machine state after the result moves -/
  moved : t.State
  /-- machine state after the epilogue -/
  left : t.State
  /-- number of machine steps taken by moves and epilogue -/
  count : Nat

/-- Evidence that the result moves and epilogue before `ret` ran on the machine to `d.left`.
This is proof-only evidence. -/
private structure ReturnPrefixOut (t : SelTarget) (c : ReturnPrefixCtx t) (d : ReturnPrefixData t) :
    Prop where
  /-- step count for moves and epilogue -/
  countLe : d.count ≤ 2 * (c.code.length + (t.kit.leave (t.frameOf c.image.fn)).length)
  /-- machine execution from `c.mach` to `d.left` at the `ret` instruction -/
  ran :
    t.stepN c.image.env d.count c.mach =
      some
        (t.withPc d.left
          (codeAddr c.image.placement c.image.asm
            (t.patternStart c.image.fn c.lin.pc + c.code.length +
              (t.kit.leave (t.frameOf c.image.fn)).length)
            t.wordBits))
  /-- stack pointer stays within the call's stack during moves and epilogue -/
  within :
    t.SpWithin c.image.env c.mach d.count (c.run.sp.toNat + t.retBytes - c.need)
      (c.run.sp.toNat + t.retBytes)
  /-- stack pointer at `d.left` is ready for `ret` -/
  spLeft :
    t.regs d.left t.sp = some (BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes - t.retBytes))
  /-- stack pointer at `d.left` lies inside the call's stack -/
  leftIn : t.SpIn (c.run.sp.toNat + t.retBytes - c.need) (c.run.sp.toNat + t.retBytes) d.left
  /-- return address at `d.left` matches `c.run.retAddr` -/
  retLeft : t.retAt d.left c.run.retAddr
  /-- process is still running at `d.left` -/
  exitLeft : t.exitStatus d.left = none
  /-- moves postcondition -/
  moves : ReturnMovesDone t c.lin c.vals c.mach d.moved
  /-- epilogue postcondition -/
  epilogue : EpilogueOut t c.image.fn c.run.entry d.moved d.left

/-- Outcome of running the epilogue alone after the result moves reach `moved`. This is proof-only
evidence. -/
private structure LeaveRunOut (t : SelTarget) (c : ReturnPrefixCtx t) (moved left : t.State) :
    Prop where
  /-- the epilogue runs within the frame stack range -/
  runLeave :
    t.RunsIn (c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes)
      (c.run.sp.toNat + t.retBytes) (t.kit.leave (t.frameOf c.image.fn)) moved left
  /-- stack pointer at `left` is ready for `ret` -/
  spLeft :
    t.regs left t.sp = some (BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes - t.retBytes))
  /-- return address at `left` matches `c.run.retAddr` -/
  retLeft : t.retAt left c.run.retAddr
  /-- process exit status is unchanged across the epilogue -/
  exitEq : t.exitStatus left = t.exitStatus moved
  /-- epilogue register, memory, and world postconditions hold -/
  epilogue : EpilogueOut t c.image.fn c.run.entry moved left

/-- The epilogue runs from the post-moves state `moved` to a state ready for `ret`. -/
private theorem return_leave_run {t : SelTarget} (rp : t.TargetProof) {c : ReturnPrefixCtx t}
    (req : ReturnPrefixReq t c) {moved : t.State}
    (movesOut :
      ReturnMovesOut t
        ⟨c.image.fn, c.image.instrs, c.run.frameAt (t.frameOf c.image.fn) c.need c.headed, c.lin,
          c.mach, c.vals, c.code⟩
        moved) :
    ∃ left, LeaveRunOut t c moved left := by
  have agrees := req.at_.agrees
  have entered := agrees.entered
  have frameTop := agrees.frameTop
  have noWrap := agrees.noWrap
  have stackLe := agrees.stackWritable.1
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n :=
      c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes) (by omega)
  rw [spNat] at frameTop stackLe
  obtain ⟨_, writes, -⟩ := movesOut.done.writes
  have movedMem := writes.mem_eq
  have hleave :=
    rp.patterns.leave_runs (t.frameOf c.image.fn) c.run.entry c.headed moved
      (c.run.sp.toNat + t.retBytes) c.run.retAddr rp.laws.frameConv_wordBytes entered.sp noWrap
      (by omega) agrees.aligned entered.writable entered.defined entered.keptDefined
      entered.savedCallee entered.retAt entered.ran (movesOut.straight.sp.trans agrees.sp)
      (fun a h => by
        rw [movedMem]
        exact
          agrees.savedKept a
            (by
              simp only [FrameAt.savedArea, EntryRun.frameAt, ctxOf_frame, spNat, inRange,
                Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              omega))
      (by
        rw [movedMem]
        exact agrees.regions)
      (writes.defined agrees.defined)
  match hleave with
  | ⟨left, runLeave, spLeft, retLeft, saved, other, mem, defRegs, regions, exitEq⟩ =>
    exact ⟨left, runLeave, spLeft, retLeft, exitEq, ⟨saved, other, mem, defRegs, regions⟩⟩

/-- The result moves and epilogue before `ret` run on the machine to a state ready for `ret`. -/
private theorem return_prefix_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : ReturnPrefixCtx t} (req : ReturnPrefixReq t c) :
    ∃ d : ReturnPrefixData t, ReturnPrefixOut t c d := by
  have agrees := req.at_.agrees
  have frameTop := agrees.frameTop
  have noWrap := agrees.noWrap
  have stackLe := agrees.stackWritable.1
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  have spNat :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n :=
      c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes) (by omega)
  rw [spNat] at frameTop stackLe
  let mc : ReturnMovesCtx t :=
    ⟨c.image.fn, c.image.instrs, c.run.frameAt (t.frameOf c.image.fn) c.need c.headed, c.lin,
      c.mach, c.vals, c.code⟩
  obtain ⟨moved, movesOut⟩ :=
    return_moves laws patterns (c := mc)
      ⟨select_ok req.placed.selected, agrees, req.hget, req.hmoves⟩
  obtain ⟨_, writes, -⟩ := movesOut.done.writes
  obtain ⟨left, lo⟩ := return_leave_run ⟨laws, patterns⟩ req movesOut
  have parts := PieceAt.append req.hpiece
  have leftIn :=
    lo.runLeave.last.widen (low' := c.run.sp.toNat + t.retBytes - c.need) (by omega) (Nat.le_refl _)
  have codeRun :=
    (movesOut.straight.codeSteps ⟨parts.1, agrees.spIn⟩).trans
      ((lo.runLeave.widen (low' := c.run.sp.toNat + t.retBytes - c.need) (by omega)
            (Nat.le_refl _)).codeSteps
        parts.2)
  let site : t.MachineSite :=
    ⟨c.image.env, c.image.placement, c.image.instrs, c.image.asm,
      c.run.sp.toNat + t.retBytes - c.need, c.run.sp.toNat + t.retBytes⟩
  obtain ⟨count, machRun⟩ :=
    CodeStepsIn.machine laws (site := site)
      ⟨codeRun, req.placed.placedIn req.at_.codeIn, agrees.running, leftIn⟩
  have self :
    t.withPc c.mach
        (codeAddr c.image.placement c.image.asm (t.patternStart c.image.fn c.lin.pc) t.wordBits) =
      c.mach := by
    rw [← laws.withPc_pc c.mach, req.at_.pc, laws.withPc_withPc]
    rfl
  have ran := machRun.ran
  have within := machRun.within
  have countLe := machRun.stepsLe
  dsimp only [mc] at countLe
  rw [self] at ran within
  exact
    ⟨⟨moved, left, count⟩, by
      dsimp only
      omega, ran, within, lo.spLeft, leftIn, lo.retLeft,
      lo.exitEq.trans (writes.exitStatus.trans agrees.running), movesOut.done, lo.epilogue⟩

/-- Parameters for completing the `ret` step after the moves and epilogue reach `left`. This is
data. -/
private structure ReturnFinishCtx (t : SelTarget) where
  /-- prefix context for the return sequence -/
  pre : ReturnPrefixCtx t
  /-- witness states and step count from the prefix -/
  prefData : ReturnPrefixData t
  /-- returned outcome produced by Lin -/
  out : Lin.Returned t.wordBits

/-- Preconditions for completing the `ret` step from `c.prefData.left`. This is proof-only
evidence. -/
private structure ReturnFinishReq (t : SelTarget) (c : ReturnFinishCtx t) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.pre.image
  /-- the machine starts at the `ret` pattern -/
  at_ :
    t.AtPattern c.pre.image (c.pre.run.frameAt (t.frameOf c.pre.image.fn) c.pre.need c.pre.headed)
      c.pre.lin c.pre.mach
  /-- Lin's return step matches `c.pre.vals` and `c.out` -/
  retStep :
    ReturnedStep
      ⟨c.pre.image.fn.code, c.pre.lin, t.dataAddrAt (t.frameOf c.pre.image.fn) c.pre.run.sp,
        (t.frameOf c.pre.image.fn).dataBytes, c.out⟩
      c.pre.vals
  /-- the return pattern fits within `maxInstrLen` -/
  patLength :
    (c.pre.code ++ t.kit.leave (t.frameOf c.pre.image.fn) ++ [t.kit.ret]).length ≤
      t.kit.maxInstrLen c.pre.image.fn
  /-- the `ret` instruction sits right after the moves and epilogue -/
  retAt :
    c.pre.image.instrs[t.patternStart c.pre.image.fn c.pre.lin.pc + c.pre.code.length +
          (t.kit.leave (t.frameOf c.pre.image.fn)).length]? =
      some t.kit.ret
  /-- the moves and epilogue ran to `c.prefData.left` -/
  prefixOut : ReturnPrefixOut t c.pre c.prefData

/-- One machine `ret` step from `c.prefData.left` unpacks into a `RetStepOut` bundle. -/
private theorem return_ret_step {t : SelTarget} (tp : t.TargetProof) {c : ReturnFinishCtx t}
    (req : ReturnFinishReq t c) :
    ∃ final,
      t.step c.pre.image.env
            (t.withPc c.prefData.left
              (codeAddr c.pre.image.placement c.pre.image.asm
                (t.patternStart c.pre.image.fn c.pre.lin.pc + c.pre.code.length +
                  (t.kit.leave (t.frameOf c.pre.image.fn)).length)
                t.wordBits)) =
          some final ∧
        RetStepOut t c.pre.run c.prefData.left final := by
  have leftMem : t.mem c.prefData.left = t.mem c.pre.mach :=
    req.prefixOut.epilogue.mem.trans req.prefixOut.moves.writes.choose_spec.1.mem_eq
  have hret :=
    tp.patterns.ret_step c.pre.image.env c.pre.image.placement c.pre.image.instrs c.pre.image.asm _
      _ c.pre.run.retAddr _
      (by
        rw [tp.laws.mem_withPc, leftMem]
        exact req.placed.placedIn req.at_.codeIn)
      req.retAt (tp.laws.pc_withPc _ _) (by rw [tp.laws.exitStatus_withPc, req.prefixOut.exitLeft])
      ((tp.laws.retAt_withPc _ _ _).mpr req.prefixOut.retLeft)
      (by
        rw [tp.laws.regs_withPc]
        exact req.prefixOut.spLeft)
  match hret with
  |
  ⟨final, stepRet, pcFinal, spFinal, regsFinal, memFinal, undefFinal, worldFinal,
      exitFinal⟩ =>
    simp only [tp.laws.regs_withPc, tp.laws.mem_withPc, tp.laws.undef_withPc,
      tp.laws.world_withPc] at regsFinal memFinal undefFinal worldFinal
    exact
      ⟨final, stepRet, ⟨pcFinal, spFinal, regsFinal, memFinal, undefFinal, worldFinal, exitFinal⟩⟩

/-- The `ret` instruction completes the return sequence from `c.prefData.left`. -/
private theorem return_finish_step {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : ReturnFinishCtx t} (req : ReturnFinishReq t c) :
    ∃ steps final, t.ReturnOut c.pre.image c.pre.run c.pre.need c.pre.mach c.out steps final := by
  have noWrap := req.at_.agrees.noWrap
  have stackLe := req.at_.agrees.stackWritable.1
  have frameTop := req.at_.agrees.frameTop
  simp only [ctxOf_frame, EntryRun.frameAt] at frameTop stackLe noWrap
  obtain ⟨final, stepRet, retOut⟩ := return_ret_step ⟨laws, patterns⟩ req
  have spTopNat :
    (c.pre.run.sp + BitVec.ofNat t.wordBits t.retBytes).toNat =
      c.pre.run.sp.toNat + t.retBytes := by
    rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt noWrap]
  have hcountLe := req.prefixOut.countLe
  have patLength := req.patLength
  refine ⟨c.prefData.count + 1, final, ?_, ?_, ?_, ?_⟩
  · simp at patLength hcountLe ⊢
    omega
  · rw [stepN_add, req.prefixOut.ran, Option.bind_some]
    simp [stepN, stepRet]
  · refine
      req.prefixOut.within.append
        ⟨_, req.prefixOut.ran,
          SpWithin.one
            ⟨final, req.prefixOut.leftIn.of_sp (by rw [laws.regs_withPc]), stepRet,
              ⟨_, retOut.sp, ?_, ?_⟩⟩⟩
    · simp only [Nat.add_sub_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [spTopNat]
      omega
    · simp only [Nat.add_sub_cancel, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [spTopNat]
      omega
  · exact
      return_exitOk laws (c :=
        ⟨c.pre.image, c.pre.run, c.pre.need, c.pre.headed, c.pre.lin, c.pre.mach, c.prefData.moved,
          c.prefData.left, final, c.pre.vals, c.out⟩)
        { agrees := req.at_.agrees
          retStep := req.retStep
          moves := req.prefixOut.moves
          epilogue := req.prefixOut.epilogue
          ret := retOut }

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
  obtain ⟨code, hret⟩ := selectRet_ok (ctx := t.kit.ctxOf c.image.fn) pAt.selected
  have parts :=
    PieceAt.append
      (by
        rw [← hret.patEq]
        exact pAt.at_)
  let pc : ReturnPrefixCtx t := ⟨c.image, c.run, c.need, c.headed, c.lin, c.mach, vals, code⟩
  obtain ⟨prefData, pre⟩ :=
    return_prefix_run laws patterns (c := pc)
      ⟨req.placed, req.at_, retStep.atRet, hret.hmoves, by simpa [ctxOf_frame] using parts.1⟩
  have patLength :
    (code ++ t.kit.leave (t.frameOf c.image.fn) ++ [t.kit.ret]).length ≤
      t.kit.maxInstrLen c.image.fn := by
    simpa [ctxOf_frame, hret.patEq] using t.kit.maxInstrLen_ge c.image.fn retStep.atRet pAt.selected
  have retAt :
    c.image.instrs[t.patternStart c.image.fn c.lin.pc + code.length +
          (t.kit.leave (t.frameOf c.image.fn)).length]? =
      some t.kit.ret := by
    simpa [Nat.add_assoc, ctxOf_frame] using parts.2 0 (by simp)
  exact
    return_finish_step laws patterns (c := ⟨pc, prefData, c.out⟩)
      ⟨req.placed, req.at_, retStep, patLength, retAt, pre⟩

end SelTarget

end Millipede.Backend

module

public import Millipede.Target.A64.SelLaws
public import Millipede.Target.A64.SelPatternsIdx
public import Millipede.Backend.SelCompose

/-!
# AArch64 selection is correct

`select_correct` proves `A64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the AArch64 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`
(bundled together in `targetProof`), which gather the proofs of each piece of the selector on the
model.
-/

namespace Millipede.A64

open Millipede.Backend.SelTarget (BinDoneSite)

/-- Each piece of AArch64 selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy _ _ _ :=
    (bin_runs ⟨ctx, pc, base, ctx.spot dst, state⟩ ⟨lhs, rhs, x, y⟩ op
        ⟨hin, ⟨dst, rfl, hdst⟩, ⟨hlhs, hrhs, hx, hy⟩⟩).toBinRuns
  bin_labels := bin_labels
  frameAddr_runs ctx pc base state dst total code selected body ok := by
    obtain ⟨next, ev⟩ :=
      frameAddr_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) ⟨selected, body, ⟨dst, rfl, ok⟩⟩
    exact ⟨next, ev.run, ev.valueHeld, ev.patDone⟩
  load_runs ctx pc base state dst width addr offset code a value selected body ok addrOk held
    loaded := by
    obtain ⟨next, ev⟩ :=
      load_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (s :=
        ⟨⟨width, offset⟩, addr, code, a, value⟩)
        ⟨selected, body, ⟨dst, rfl, ok⟩, addrOk, held, loaded⟩
    exact ⟨next, ev.run, ev.valueHeld, ev.patDone⟩
  store_runs ctx base state width addr offset src code a value mem selected body addrOk srcOk held
    srcHeld
    stored := by
    obtain ⟨next, out⟩ :=
      store_runs (s :=
        ⟨ctx, ⟨base, ctx.frame.stackBytes, state⟩, ⟨width, offset⟩, addr, src, code, a, value, mem⟩)
        ⟨selected, body, rfl, addrOk, srcOk, held, srcHeld, stored⟩
    exact ⟨next, out.ran, out.memEq, out.defined, out.regWrites⟩
  loadIdx_runs ctx pc base state dst width b i scale offset code x y value selected body ok bOk iOk
    bHeld iHeld
    loaded := by
    obtain ⟨next, ev⟩ :=
      loadIdx_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (inputs := ⟨b, i, x, y⟩) (s :=
        ⟨⟨width, offset⟩, scale, code, value⟩)
        ⟨selected, body, ⟨dst, rfl, ok⟩, ⟨bOk, iOk, bHeld, iHeld⟩, loaded⟩
    exact ⟨next, ev.run, ev.valueHeld, ev.patDone⟩
  storeIdx_runs ctx base state width b i scale offset src code x y value mem selected body bOk iOk
    srcOk bHeld iHeld srcHeld
    stored := by
    obtain ⟨next, out⟩ :=
      storeIdx_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs := ⟨b, i, x, y⟩) (s :=
        ⟨⟨width, offset⟩, scale, src, code, value, mem⟩)
        ⟨selected, body, ⟨bOk, iOk, bHeld, iHeld⟩, srcOk, srcHeld, stored⟩
    exact ⟨next, out.ran, out.memEq, out.defined, out.regWrites⟩
  idx_noLabels := idx_noLabels
  jnz_runs ctx base state loc l value body _ held := by
    obtain ⟨out, ev⟩ := jnz_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (label := l) body held
    exact
      ⟨out.pre, out.branch, out.holds, out.next, ev.codeEq, ev.branchCtl, ev.ran, ev.holdsEq,
        ev.writes⟩
  jcmp_runs ctx base state cmp lhs rhs l x y body lhsOk rhsOk xHeld yHeld := by
    obtain ⟨out, ev⟩ :=
      jcmp_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs := ⟨lhs, rhs, x, y⟩) cmp l body
        ⟨lhsOk, rhsOk, xHeld, yHeld⟩
    exact
      ⟨out.pre, out.branch, out.holds, out.next, ev.codeEq, ev.branchCtl, ev.ran, ev.holdsEq,
        ev.writes⟩
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp := by
    obtain ⟨next, out⟩ :=
      ret_step (code := ⟨env, placement, instrs, asm⟩) ⟨placed, hrun, hpc⟩ ⟨hget, hret, hsp⟩
    exact ⟨next, out.stepped, out.pc, out.sp, out.regs, out.mem, out.undef, out.world, out.running⟩
  call_step env placement instrs asm state i sym targetAddr sp placed hget hpc hrun hsym hc hsp
    _aligned _room _writable
    _defined := by
    obtain ⟨next, out⟩ :=
      call_step (code := ⟨env, placement, instrs, asm⟩) (site := ⟨i, sym, targetAddr, hget, hsym⟩)
        ⟨placed, hrun, hpc⟩ ⟨hc, hsp⟩
    exact
      ⟨next, out.stepped, out.pc, out.sp, out.retAt, out.regs, out.bytes, out.regions, out.defined,
        out.world, out.running⟩
  ccall_step env placement instrs asm state i sym targetAddr sp meaning args linMem hidden outcome
    placed hget hpc hrun hsym hc hnot hsp aligned _room _writable _defined _kept argsAt view
    hmeaning :=
    ccall_step_for false (c :=
      ⟨⟨env, placement, instrs, asm⟩, state, sp, meaning, args, linMem, hidden, outcome⟩) (site :=
      ⟨i, sym, targetAddr, hget, hsym⟩)
      ⟨⟨placed, hrun, hpc⟩, hc, hnot rfl, hsp, aligned, argsAt, view, hmeaning⟩
  hccall_step env placement instrs asm state i sym targetAddr sp meaning args linMem hidden outcome
    _hiddenSome placed hget hpc hrun hsym hc isHidden hsp aligned _room _writable _defined _kept
    argsAt view
    hmeaning :=
    ccall_step_for true (c :=
      ⟨⟨env, placement, instrs, asm⟩, state, sp, meaning, args, linMem, hidden, outcome⟩) (site :=
      ⟨i, sym, targetAddr, hget, hsym⟩)
      ⟨⟨placed, hrun, hpc⟩, hc, isHidden, hsp, aligned, argsAt, view, hmeaning⟩
  setup_runs := setup_runs
  trap_step env placement instrs asm state i vals outcome placed hget hpc hrun hready _defined
    hperform := by
    obtain ⟨next, out⟩ :=
      trap_step (code := ⟨env, placement, instrs, asm⟩)
        ⟨⟨placed, hrun, hpc⟩, hget, hready, hperform⟩
    refine ⟨next, out.stepped, out.spKept, out.world, out.exits, fun hno => ?_⟩
    obtain ⟨hrun', hpc', hpost⟩ := out.continues hno
    obtain ⟨final, post⟩ := hpost
    exact
      ⟨hrun', hpc', final, post.ran, post.result, post.regsKept, post.defRegs, post.mem,
        post.defined, post.world, post.running⟩

/-- Combined AArch64 target laws and pattern soundness. -/
public theorem targetProof : target.TargetProof :=
  ⟨laws, patterns⟩

/-- AArch64 selection is correct: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target targetProof.laws targetProof.patterns

end Millipede.A64

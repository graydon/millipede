module

public import Millipede.Target.A64.SelLaws
public import Millipede.Target.A64.SelPatternsIdx
public import Millipede.Backend.SelCompose

/-!
# AArch64 selection is correct

`select_correct` proves `A64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the AArch64 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, assembled directly from `laws`,
the `RiscSel`-backed pattern theorems, and `fixedSteps`.
-/

namespace Millipede.A64

open Millipede.Backend.SelTarget (StraightBin StoreOut BranchOut)

/-- Each piece of AArch64 selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y inBody dstOk lhsOk rhsOk xHeld yHeld _ _ _ :=
    (bin_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (inputs := ⟨lhs, rhs, x, y⟩) op
        ⟨rfl, inBody, dstOk⟩ ⟨lhsOk, rhsOk, xHeld, yHeld⟩).toBinRuns
  bin_labels ctx pc _dst _op _lhs _rhs _instr mem _l isLabel := bin_labels ctx pc mem isLabel
  frameAddr_runs ctx pc base state dst total _code selected body dstOk :=
    Exists.imp (fun _ => StraightBin.toPost)
      (frameAddr_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) total ⟨rfl, body, dstOk⟩
        selected)
  load_runs ctx pc base state dst w addr off code addrVal val selected body dstOk addrOk addrHeld
    loaded :=
    Exists.imp (fun _ => StraightBin.toPost)
      (load_runs (task := ⟨⟨ctx, pc, base, ctx.spot dst, state⟩, w, off, addr, code, addrVal, val⟩)
        ⟨rfl, body, dstOk⟩ selected ⟨addrOk, addrHeld, loaded⟩)
  store_runs ctx base state w addr off src code addrVal val mem selected body addrOk srcOk addrHeld
    srcHeld
    stored :=
    Exists.imp (fun _ => StoreOut.toPost)
      (store_runs (task :=
        ⟨⟨ctx, 0, base, .reg .x0, state⟩, w, off, addr, src, code, addrVal, val, mem⟩) selected
        ⟨body, addrOk, srcOk, addrHeld, srcHeld, stored⟩)
  loadIdx_runs ctx pc base state dst w baseOp idxOp sc off code baseVal idxVal val selected body
    dstOk baseOk idxOk baseHeld idxHeld
    loaded :=
    Exists.imp (fun _ => StraightBin.toPost)
      (loadIdx_runs (b :=
        ⟨⟨ctx, pc, base, ctx.spot dst, state⟩, ⟨baseOp, idxOp, baseVal, idxVal⟩, dst⟩) (task :=
        ⟨w, sc, off, code, val⟩) ⟨rfl, body, dstOk⟩ selected ⟨baseOk, idxOk, baseHeld, idxHeld⟩
        loaded)
  storeIdx_runs ctx base state w baseOp idxOp sc off src code baseVal idxVal val mem selected body
    baseOk idxOk srcOk baseHeld idxHeld srcHeld
    stored :=
    Exists.imp (fun _ => StoreOut.toPost)
      (storeIdx_runs (task :=
        ⟨⟨ctx, 0, base, .reg .x0, state⟩, ⟨baseOp, idxOp, baseVal, idxVal⟩, w, sc, off, src, code,
          val, mem⟩)
        body ⟨baseOk, idxOk, baseHeld, idxHeld⟩ selected ⟨srcOk, srcHeld, stored⟩)
  idx_noLabels := idx_noLabels
  jnz_runs ctx base state _ label _ body _ held :=
    BranchOut.toPost (jnz_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (label := label) body held)
  jcmp_runs ctx base state cmp lhs rhs label x y body lhsOk rhsOk xHeld yHeld :=
    BranchOut.toPost
      (jcmp_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs := ⟨lhs, rhs, x, y⟩) cmp label
        body ⟨lhsOk, rhsOk, xHeld, yHeld⟩)
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step := fixedSteps.ret_step
  call_step := fixedSteps.call_step
  ccall_step := fixedSteps.ccall_step
  hccall_step := fixedSteps.hccall_step
  setup_runs := setup_runs
  trap_step := fixedSteps.trap_step

/-- AArch64 selection is correct: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target laws patterns

end Millipede.A64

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
  bin_runs ctx pc base state dst op lhs rhs x y inBody dstOk lhsOk rhsOk xHeld yHeld _kept _needs
    _wb :=
    (bin_runs ⟨ctx, pc, base, ctx.spot dst, state⟩ ⟨lhs, rhs, x, y⟩ op rfl inBody dstOk
        ⟨lhsOk, rhsOk, xHeld, yHeld⟩).toBinRuns
  bin_labels ctx pc dst op lhs rhs instr mem l isLabel :=
    bin_labels ctx pc dst op lhs rhs instr mem l isLabel
  frameAddr_runs ctx pc base state dst total _code selected body dstOk :=
    Exists.imp (fun _ => StraightBin.toPost)
      (frameAddr_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) total rfl selected body dstOk)
  load_runs ctx pc base state dst width _addr offset _code _addrVal _value selected body dstOk
    addrOk addrHeld
    loaded :=
    Exists.imp (fun _ => StraightBin.toPost)
      (load_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) width offset rfl selected body dstOk
        addrOk addrHeld loaded)
  store_runs _ctx _base _state width _addr offset _src _code _addrVal _value _mem selected body
    addrOk srcOk addrHeld srcHeld
    stored :=
    Exists.imp (fun _ => StoreOut.toPost)
      (store_runs width offset body selected addrOk srcOk addrHeld srcHeld stored)
  loadIdx_runs ctx pc base state dst _width baseOp idxOp _scale _offset _code baseVal idxVal _value
    selected body dstOk baseOk idxOk baseHeld idxHeld
    loaded :=
    Exists.imp (fun _ => StraightBin.toPost)
      (loadIdx_runs (site := ⟨ctx, pc, base, ctx.spot dst, state⟩) (inputs :=
        ⟨baseOp, idxOp, baseVal, idxVal⟩) rfl selected body dstOk ⟨baseOk, idxOk, baseHeld, idxHeld⟩
        loaded)
  storeIdx_runs ctx base state _width baseOp idxOp _scale _offset _src _code baseVal idxVal _value
    _mem selected body baseOk idxOk srcOk baseHeld idxHeld srcHeld
    stored :=
    Exists.imp (fun _ => StoreOut.toPost)
      (storeIdx_runs (site := ⟨ctx, 0, base, .reg .x0, state⟩) (inputs :=
        ⟨baseOp, idxOp, baseVal, idxVal⟩) body ⟨baseOk, idxOk, baseHeld, idxHeld⟩ selected srcOk
        srcHeld stored)
  idx_noLabels := idx_noLabels
  jnz_runs ctx base state _loc label _value body _locOk held :=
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
  ccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    placed hget hpc hrun hsym hisC hnotHid hsp halign _room _wr _undef _kept hargs hview
    hmeaning :=
    fixedSteps.ccall_step_for false env placement instrs asm state idx sym callee sp meaning args
      linMem hidden outcome placed hget hpc hrun hsym hisC (hnotHid rfl) hsp halign hargs hview
      hmeaning
  hccall_step env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome
    _hid placed hget hpc hrun hsym hisC hhid hsp halign _room _wr _undef _kept hargs hview
    hmeaning :=
    fixedSteps.ccall_step_for true env placement instrs asm state idx sym callee sp meaning args
      linMem hidden outcome placed hget hpc hrun hsym hisC hhid hsp halign hargs hview hmeaning
  setup_runs := setup_runs
  trap_step := fixedSteps.trap_step

/-- AArch64 selection is correct: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target laws patterns

end Millipede.A64

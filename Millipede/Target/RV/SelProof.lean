module

public import Millipede.Target.RV.SelLaws
public import Millipede.Target.RV.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# Shared RISC-V selection correctness

This module assembles `SelTarget.Patterns` (`patternsOf`) and `SelTarget.SelectCorrect`
(`select_correct_of`) once for any RISC-V `LawsSpec`, combining the `RiscSel`-backed body pattern
theorems with `fixedSteps` from `SelLaws`.
-/

namespace Millipede.RV

open Millipede.Backend.SelTarget (StraightBin StoreOut BranchOut TargetProof)

/-- Each piece of RISC-V selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patternsOf {spec : TargetSpec} (ls : LawsSpec spec) (hrol32 : Rol32Runs spec)
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    spec.target.Patterns :=
  { moveTo_runs := moveTo_runs spec
    moveTo_noLabels := moveTo_noLabels spec
    bin_runs :=
      fun ctx pc base state dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _kept _needs _wb =>
      (bin_runs_site hrol32 ⟨ctx, pc, base, ctx.spot dst, state⟩ op (inputs := ⟨lhs, rhs, x, y⟩) rfl
          body dstOk ⟨lhsOk, rhsOk, hx, hy⟩).toBinRuns
    bin_labels := bin_labels spec hrol32NoLabel
    frameAddr_runs := fun ctx pc base state dst total _code hcode body dstOk => by
      cases hcode
      exact
        Exists.imp (fun _ => StraightBin.toPost)
          (frameAddr_runs_site ⟨ctx, pc, base, ctx.spot dst, state⟩ total rfl body dstOk)
    load_runs :=
      fun ctx pc base state dst width _addr offset _code _addrVal _val hcode body dstOk addrOk ha
        loaded =>
      Exists.imp (fun _ => StraightBin.toPost)
        (load_runs_site ⟨ctx, pc, base, ctx.spot dst, state⟩ width offset rfl hcode body dstOk
          addrOk ha loaded)
    store_runs :=
      fun ctx base state width _addr offset _src _code _addrVal _val _mem hcode body addrOk srcOk ha
        hv stored =>
      Exists.imp (fun _ => StoreOut.toPost)
        (store_runs_site ⟨ctx, 0, base, .reg .a0, state⟩ width offset body hcode addrOk srcOk ha hv
          stored)
    loadIdx_runs :=
      fun _ctx _pc _base _state _dst _width _baseLoc _idx _scale _off _code _baseVal _idxVal _val
        h =>
      nomatch h
    storeIdx_runs :=
      fun _ctx _base _state _width _baseLoc _idx _scale _off _src _code _baseVal _idxVal _val _mem
        h =>
      nomatch h
    idx_noLabels := fun _ctx =>
      ⟨fun _dst _width _baseLoc _idx _scale _off _code h => (nomatch h),
        fun _width _baseLoc _idx _scale _off _src _code h => (nomatch h)⟩
    jnz_runs := fun ctx base state loc label _body _locOk _defined holds =>
      BranchOut.toPost (jnz_runs_site ⟨ctx, 0, base, ctx.spot loc, state⟩ label holds)
    jcmp_runs := fun ctx base state cmp lhs rhs label x y body lhsOk rhsOk hx hy =>
      BranchOut.toPost
        (jcmp_runs_site ⟨ctx, 0, base, .reg .a0, state⟩ cmp label (inputs := ⟨lhs, rhs, x, y⟩) body
          ⟨lhsOk, rhsOk, hx, hy⟩)
    pieces_noLabels := pieces_noLabels spec
    enter_runs := enter_runs spec
    leave_runs := leave_runs spec
    ret_step := (fixedSteps ls).ret_step
    call_step := (fixedSteps ls).call_step
    ccall_step :=
      fun env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome placed
        hget hpc hrun hsym hisC hnotHid hsp halign _room _wr _undef _kept hargs hview hmeaning =>
      (fixedSteps ls).ccall_step_for false env placement instrs asm state idx sym callee sp meaning
        args linMem hidden outcome placed hget hpc hrun hsym hisC (hnotHid rfl) hsp halign hargs
        hview hmeaning
    hccall_step :=
      fun env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome _hid
        placed hget hpc hrun hsym hisC hhid hsp halign _room _wr _undef _kept hargs hview
        hmeaning =>
      (fixedSteps ls).ccall_step_for true env placement instrs asm state idx sym callee sp meaning
        args linMem hidden outcome placed hget hpc hrun hsym hisC hhid hsp halign hargs hview
        hmeaning
    setup_runs := setup_runs spec
    trap_step := (fixedSteps ls).trap_step }

/-- The patched bytes of a selected and assembled Lin function on RISC-V realise its Lin meaning
whenever the symbols it calls realise theirs. -/
public theorem select_correct_of {spec : TargetSpec} (ls : LawsSpec spec)
    (pat : spec.target.Patterns) : spec.target.SelectCorrect :=
  let pf : spec.target.TargetProof := ⟨laws ls, pat⟩
  Backend.select_correct spec.target pf.laws pf.patterns

end Millipede.RV

module

public import Millipede.Target.RV.SelLaws
public import Millipede.Target.RV.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# Shared RISC-V selection correctness

This module assembles `SelTarget.Patterns`, `SelTarget.TargetProof`, and `SelTarget.SelectCorrect`
once for any RISC-V `LawsSpec`, bridging the structured pattern lemmas in `SelPatternsBody`,
`SelPatternsFrame`, `SelPatternsEnter`, and `SelLaws` into `Backend.select_correct`.

## Theorem map

- `patternsOf` builds `spec.target.Patterns` using `BinDoneSite.toBinRuns` and the site-level
  pattern theorems.
- `targetProof_of` packages `laws` and `patternsOf` into `spec.target.TargetProof`.
- `select_correct_of` applies `Backend.select_correct` to derive `spec.target.SelectCorrect`.
-/

namespace Millipede.RV

open Millipede.Backend.SelTarget (PatSite BinInputs BinDoneSite TargetProof)

/-- Each piece of RISC-V selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patternsOf {spec : TargetSpec} (ls : LawsSpec spec) (hrol32 : Rol32Runs spec)
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    spec.target.Patterns :=
  { moveTo_runs := moveTo_runs spec
    moveTo_noLabels := moveTo_noLabels spec
    bin_runs := fun ctx pc base state dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _ _ _ =>
      (bin_runs_site hrol32 ⟨ctx, pc, base, ctx.spot dst, state⟩ ⟨op, dst, ⟨lhs, rhs, x, y⟩⟩
          ⟨rfl, body, dstOk, ⟨lhsOk, rhsOk, hx, hy⟩⟩).toBinRuns
    bin_labels := bin_labels spec hrol32NoLabel
    frameAddr_runs := fun ctx pc base state dst total code hcode body dstOk => by
      cases hcode
      obtain ⟨next, sb⟩ :=
        frameAddr_runs_site (spec := spec) ⟨ctx, pc, base, ctx.spot dst, state⟩ total
          ⟨rfl, body, dstOk⟩
      exact ⟨next, sb.run, sb.valueHeld, sb.patDone⟩
    load_runs :=
      fun ctx pc base state dst width addr offset code a value hcode body dstOk addrOk ha loaded =>
      by
      obtain ⟨next, sb⟩ :=
        load_runs_site (spec := spec) ⟨ctx, pc, base, ctx.spot dst, state⟩
          ⟨dst, width, addr, offset, code, a, value⟩ ⟨rfl, hcode, body, dstOk, addrOk, ha, loaded⟩
      exact ⟨next, sb.run, sb.valueHeld, sb.patDone⟩
    store_runs :=
      fun ctx base state width addr offset src code a value mem hcode body addrOk srcOk ha hv
        stored =>
      by
      obtain ⟨next, out⟩ :=
        store_runs_site (spec := spec)
          ⟨ctx, base, state, width, addr, offset, src, code, a, value, mem⟩
          ⟨hcode, body, addrOk, srcOk, ha, hv, stored⟩
      exact ⟨next, out.straight, out.memEq, out.defined, out.regWrites⟩
    loadIdx_runs := fun ctx pc base state dst width b idx scale offset code x y val h => by cases h
    storeIdx_runs := fun ctx base state width b idx scale offset src code x y val mem h => by
      cases h
    idx_noLabels := fun ctx =>
      ⟨fun dst width b idx scale offset code h => (by cases h),
        fun width b idx scale offset src code h => (by cases h)⟩
    jnz_runs := fun ctx base state loc label value _ _ holds => by
      obtain ⟨res, out⟩ :=
        jnz_runs_site (spec := spec) ⟨ctx, 0, base, ctx.spot loc, state⟩ label holds
      exact
        ⟨res.pre, res.branch, res.holds, res.next, out.codeEq, out.branchCtl, out.straight,
          out.evals, out.writes⟩
    jcmp_runs := fun ctx base state cmp lhs rhs label x y _ lhsOk rhsOk hx hy => by
      obtain ⟨res, out⟩ :=
        jcmp_runs_site (spec := spec) ⟨ctx, 0, base, .reg .a0, state⟩ cmp label (inputs :=
          ⟨lhs, rhs, x, y⟩) ⟨lhsOk, rhsOk, hx, hy⟩
      exact
        ⟨res.pre, res.branch, res.holds, res.next, out.codeEq, out.branchCtl, out.straight,
          out.evals, out.writes⟩
    pieces_noLabels := pieces_noLabels spec
    enter_runs := enter_runs spec
    leave_runs := leave_runs spec
    ret_step := fun env placement instrs asm state pc retAddr sp placed hget hpc hrun hret hsp => by
      obtain ⟨next, out⟩ :=
        ret_step ls (site := ⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .ret⟩)
          ⟨placed, hget, hpc, hrun, hret, hsp⟩
      exact
        ⟨next, out.stepped, out.pc, out.sp, out.otherRegs, out.mem, out.undef, out.world,
          out.running⟩
    call_step :=
      fun env placement instrs asm state pc sym callee sp placed hget hpc hrun hsym hc hsp aligned
        room writable undef =>
      by
      obtain ⟨next, out⟩ :=
        call_step ls (ct :=
          ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp⟩)
          ⟨placed, hget, hpc, hrun, hsym, hc, hsp⟩
      exact
        ⟨next, out.stepped, out.pc, out.sp, out.retAt, out.keptRegs, out.memBytes, out.regions,
          out.defined, out.world, out.running⟩
    ccall_step :=
      fun env placement instrs asm state pc sym callee sp meaning args linMem hidden outcome placed
        hget hpc hrun hsym hc hnot hsp aligned room writable undef kept argsAt view hmeaning =>
      ccall_step_aux ls (d :=
        ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp, false, meaning,
          args, linMem, hidden, outcome⟩)
        ⟨placed, hget, hpc, hrun, hsym, hc, hnot rfl, hsp, aligned, argsAt, view, hmeaning⟩
    hccall_step :=
      fun env placement instrs asm state pc sym callee sp meaning args linMem hidden outcome
        hasHidden placed hget hpc hrun hsym hc isHidden hsp aligned room writable undef kept argsAt
        view hmeaning =>
      ccall_step_aux ls (d :=
        ⟨⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .call sym⟩, sym, callee, sp, true, meaning,
          args, linMem, hidden, outcome⟩)
        ⟨placed, hget, hpc, hrun, hsym, hc, isHidden, hsp, aligned, argsAt, view, hmeaning⟩
    setup_runs := setup_runs spec
    trap_step :=
      fun env placement instrs asm state pc vals outcome placed hget hpc hrun hready undef
        hperform =>
      by
      obtain ⟨next, out⟩ :=
        trap_step ls (site := ⟨⟨env, placement, instrs, asm⟩, state, pc, 0, .ecall⟩)
          ⟨placed, hget, hpc, hrun, hready, hperform⟩
      refine ⟨next, out.stepped, out.sp, out.world, out.exits, fun hne => ?_⟩
      have hcont := out.continues hne
      obtain ⟨final, cont⟩ := hcont.2.2
      exact
        ⟨hcont.1, hcont.2.1, final, cont.straight, cont.result, cont.kept, cont.defRegs, cont.mem,
          cont.defined, cont.world, cont.running⟩ }

/-- Combined target laws and pattern soundness for a RISC-V `LawsSpec`. -/
public theorem targetProof_of {spec : TargetSpec} (ls : LawsSpec spec) (hrol32 : Rol32Runs spec)
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    spec.target.TargetProof :=
  ⟨laws ls, patternsOf ls hrol32 hrol32NoLabel⟩

/-- The patched bytes of a selected and assembled Lin function on RISC-V realise its Lin meaning
whenever the symbols it calls realise theirs. -/
public theorem select_correct_of {spec : TargetSpec} (ls : LawsSpec spec)
    (pat : spec.target.Patterns) : spec.target.SelectCorrect :=
  Backend.select_correct spec.target (laws ls) pat

end Millipede.RV

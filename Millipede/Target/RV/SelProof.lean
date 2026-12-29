module

public import Millipede.Target.RV.SelLaws
public import Millipede.Target.RV.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# Shared RISC-V selection correctness

This module assembles `SelTarget.Patterns` and `SelTarget.SelectCorrect` once for any RISC-V
`LawsSpec`, bridging the structured pattern lemmas in `SelPatternsBody`, `SelPatternsFrame`,
`SelPatternsEnter`, and `SelLaws` into `Backend.select_correct`.

## Theorem map

- `patternsOf` builds `spec.target.Patterns` using `BinDoneSite.toBinRuns` and the site-level
  pattern and machine-step theorems.
- `select_correct_of` packages `laws` and `patterns` into `spec.target.TargetProof` and applies
  `Backend.select_correct` to derive `spec.target.SelectCorrect`.
-/

namespace Millipede.RV

open Millipede.Backend.SelTarget (PatSite BinInputs BinDoneSite TargetProof)

/-- `StraightBin` unpacks into the conjunction required by `frameAddr_runs` and `load_runs`. -/
private theorem straightBin_post {spec : TargetSpec} {site : spec.target.PatSite}
    {code : List (Instr spec.W)} {val : BitVec spec.xlen} {next : MachState spec.xlen}
    (sb : spec.target.StraightBin site code val next) :
    spec.target.Straight code site.state next ∧
      spec.target.spotValue next site.dst = some val ∧
      spec.target.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨sb.run, sb.valueHeld, sb.patDone⟩

/-- Each piece of RISC-V selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patternsOf {spec : TargetSpec} (ls : LawsSpec spec) (hrol32 : Rol32Runs spec)
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    spec.target.Patterns :=
  { moveTo_runs := moveTo_runs spec
    moveTo_noLabels := moveTo_noLabels spec
    bin_runs := fun c p b s d o l r x y hb hd hl hr hx hy _ _ _ =>
      (bin_runs_site hrol32 ⟨c, p, b, c.spot d, s⟩ ⟨o, d, ⟨l, r, x, y⟩⟩
          ⟨rfl, hb, hd, ⟨hl, hr, hx, hy⟩⟩).toBinRuns
    bin_labels := bin_labels spec hrol32NoLabel
    frameAddr_runs := fun c p b s d t _ hc hb hd => by
      cases hc
      exact
        Exists.imp (fun _ => straightBin_post)
          (frameAddr_runs_site ⟨c, p, b, c.spot d, s⟩ t ⟨rfl, hb, hd⟩)
    load_runs := fun c p b s d w a off cd av v hc hb hd ha hav hv =>
      Exists.imp (fun _ => straightBin_post)
        (load_runs_site ⟨c, p, b, c.spot d, s⟩ ⟨d, w, a, off, cd, av, v⟩
          ⟨rfl, hc, hb, hd, ha, hav, hv⟩)
    store_runs := fun c b s w a off src cd av v m hc hb ha hs hav hv hm =>
      Exists.imp (fun _ => StorePatOut.toPost)
        (store_runs_site ⟨c, 0, b, .reg .a0, s⟩ ⟨w, a, off, src, cd, av, v, m⟩
          ⟨hc, hb, ha, hs, hav, hv, hm⟩)
    loadIdx_runs := fun _c _p _b _s _d _w _ba _i _sc _o _cd _x _y _v h => nomatch h
    storeIdx_runs := fun _c _b _s _w _ba _i _sc _o _sr _cd _x _y _v _m h => nomatch h
    idx_noLabels := fun _c =>
      ⟨fun _d _w _ba _i _sc _o _cd h => (nomatch h), fun _w _ba _i _sc _o _sr _cd h => (nomatch h)⟩
    jnz_runs := fun c b s l lbl _ _ _ h =>
      let ⟨r, o⟩ := jnz_runs_site ⟨c, 0, b, c.spot l, s⟩ lbl h
      ⟨r.pre, r.branch, r.holds, r.next, o.codeEq, o.branchCtl, o.straight, o.evals, o.writes⟩
    jcmp_runs := fun c b s cmp l r lbl x y _ hl hr hx hy =>
      let ⟨q, o⟩ :=
        jcmp_runs_site ⟨c, 0, b, .reg .a0, s⟩ cmp lbl (inputs := ⟨l, r, x, y⟩) ⟨hl, hr, hx, hy⟩
      ⟨q.pre, q.branch, q.holds, q.next, o.codeEq, o.branchCtl, o.straight, o.evals, o.writes⟩
    pieces_noLabels := pieces_noLabels spec
    enter_runs := enter_runs spec
    leave_runs := leave_runs spec
    ret_step := fun e p i a s pc ra sp pl g hp hr hra hsp =>
      Exists.imp (fun _ => RetStepOut.toPost)
        (ret_step ls (site := ⟨⟨e, p, i, a⟩, s, pc, 0, .ret⟩) ⟨pl, g, hp, hr, hra, hsp⟩)
    call_step := fun e p i a s pc sym ce sp pl g hp hr hsy hc hsp _al _rm _wr _un =>
      Exists.imp (fun _ => CallStepOut.toPost)
        (call_step ls (ct := ⟨⟨⟨e, p, i, a⟩, s, pc, 0, .call sym⟩, sym, ce, sp⟩)
          ⟨pl, g, hp, hr, hsy, hc, hsp⟩)
    ccall_step :=
      fun e p i a s pc sy ce sp mn ag lm hd o pl g hp hr hsy hc hn hsp al _r _w _u _k ha hv hm =>
      ccall_step_aux ls (d :=
        ⟨⟨⟨e, p, i, a⟩, s, pc, 0, .call sy⟩, sy, ce, sp, false, mn, ag, lm, hd, o⟩)
        ⟨pl, g, hp, hr, hsy, hc, hn rfl, hsp, al, ha, hv, hm⟩
    hccall_step :=
      fun e p i a s pc sy ce sp mn ag lm hd o _h pl g hp hr hsy hc ih hsp al _r _w _u _k ha hv hm =>
      ccall_step_aux ls (d :=
        ⟨⟨⟨e, p, i, a⟩, s, pc, 0, .call sy⟩, sy, ce, sp, true, mn, ag, lm, hd, o⟩)
        ⟨pl, g, hp, hr, hsy, hc, ih, hsp, al, ha, hv, hm⟩
    setup_runs := setup_runs spec
    trap_step := fun e p i a s pc v o pl g hp hr hre _ hpf =>
      Exists.imp
        (fun _ out =>
          ⟨out.stepped, out.sp, out.world, out.exits, fun hne =>
            let ⟨f, c⟩ := out.continues hne
            ⟨c.nextRunning, c.nextPc, f, c.toPost⟩⟩)
        (trap_step ls (site := ⟨⟨e, p, i, a⟩, s, pc, 0, .ecall⟩) ⟨pl, g, hp, hr, hre, hpf⟩) }

/-- The patched bytes of a selected and assembled Lin function on RISC-V realise its Lin meaning
whenever the symbols it calls realise theirs. -/
public theorem select_correct_of {spec : TargetSpec} (ls : LawsSpec spec)
    (pat : spec.target.Patterns) : spec.target.SelectCorrect :=
  let pf : spec.target.TargetProof := ⟨laws ls, pat⟩
  Backend.select_correct spec.target pf.laws pf.patterns

end Millipede.RV

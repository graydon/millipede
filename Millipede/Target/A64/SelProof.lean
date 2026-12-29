module

public import Millipede.Target.A64.SelLaws
public import Millipede.Target.A64.SelPatternsIdx
public import Millipede.Backend.SelCompose

/-!
# AArch64 selection is correct

`select_correct` proves `A64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the AArch64 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`, which
gather the proofs of each piece of the selector on the model.
-/

namespace Millipede.A64

open Millipede.Backend.SelTarget (BinDoneSite StraightBin)

/-- A `StraightBin` witness unpacks into the three postconditions expected by
`SelTarget.Patterns`. -/
private theorem StraightBin.toPost {site : target.PatSite} {code : List Instr} {value : BitVec 64}
    (next : MachState) (ev : StraightBin site code value next) :
    target.Straight code site.state next ∧
      target.spotValue next site.dst = some value ∧
      target.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨ev.run, ev.valueHeld, ev.patDone⟩

/-- A `StoreOut` witness unpacks into the store postconditions expected by `SelTarget.Patterns`. -/
private theorem StoreOut.toPost {code : List Instr} {state : MachState} {mem : Memory}
    (next : MachState) (out : StoreOut code state mem next) :
    target.Straight code state next ∧
      target.mem next = mem ∧
      (∀ a, target.undef next a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch :=
  ⟨out.ran, out.memEq, out.defined, out.regWrites⟩

/-- A `RetOut` witness unpacks into the return postconditions expected by
`SelTarget.Patterns.ret_step`. -/
private theorem RetOut.toPost {env : MachEnv} {state : MachState} {retAddr sp : BitVec 64}
    (next : MachState) (out : RetOut env state retAddr sp next) :
    target.step env state = some next ∧
      target.pc next = retAddr ∧
      target.regs next target.sp = some (sp + BitVec.ofNat target.wordBits target.retBytes) ∧
      (∀ r, r ≠ target.sp → target.regs next r = target.regs state r) ∧
      target.mem next = target.mem state ∧
      target.undef next = target.undef state ∧
      target.world next = target.world state ∧ target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.regs, out.mem, out.undef, out.world, out.running⟩

/-- A `CallOut` witness unpacks into the call postconditions expected by
`SelTarget.Patterns.call_step`. -/
private theorem CallOut.toPost {code : PlacedCode} {state : MachState} {site : CallSite code}
    {sp : BitVec 64} (next : MachState) (out : CallOut code state site sp next) :
    target.step code.env state = some next ∧
      target.pc next = BitVec.ofNat target.wordBits site.callee ∧
      target.regs next target.sp = some (sp - BitVec.ofNat target.wordBits target.retBytes) ∧
      target.retAt next (Backend.SelTarget.codeAddr code.placement code.asm (site.pc + 1)) ∧
      (∀ hiddenResult r,
        r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ target.keptRegs →
          target.regs next r = target.regs state r) ∧
      (∀ a,
        Backend.inRange (sp.toNat - target.retBytes) target.retBytes a = false →
          (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧
      (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.retAt, out.regs, out.bytes, out.regions, out.defined, out.world,
    out.running⟩

/-- A `TrapPostOut` witness unpacks into the post-trap postconditions expected by
`SelTarget.Patterns.trap_step`. -/
private theorem TrapPostOut.toPost {state : MachState} {outcome : CallOutcome 64}
    {next final : MachState} (post : TrapPostOut state outcome next final) :
    target.Straight target.kit.trapPost next final ∧
      target.regs final target.kit.resultScratch = outcome.results.head? ∧
      (∀ r,
        r ∉ target.kit.saveOrder →
          r ∉ target.kit.conv.scratch → target.regs final r = target.regs state r) ∧
      (∀ r, (target.regs state r).isSome → (target.regs final r).isSome) ∧
      target.mem final = outcome.mem ∧
      (∀ a, target.undef final a = false) ∧
      target.world final = outcome.world ∧ target.exitStatus final = none :=
  ⟨post.ran, post.result, post.regsKept, post.defRegs, post.mem, post.defined, post.world,
    post.running⟩

/-- Each piece of AArch64 selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs ctx pc b s d op l r x y hin hd hl hr hx hy _ _ _ :=
    (bin_runs ⟨ctx, pc, b, ctx.spot d, s⟩ ⟨l, r, x, y⟩ op
        ⟨hin, ⟨d, rfl, hd⟩, ⟨hl, hr, hx, hy⟩⟩).toBinRuns
  bin_labels ctx pc d op l r _ mem _ isL := bin_labels ⟨ctx, pc, d, op, l, r⟩ mem isL
  frameAddr_runs ctx pc b s d _t _c hc hin hd :=
    Exists.imp StraightBin.toPost
      (frameAddr_runs (site := ⟨ctx, pc, b, ctx.spot d, s⟩) ⟨hc, hin, ⟨d, rfl, hd⟩⟩)
  load_runs ctx pc b s d w a o c av v hc hin hd ha hav hv :=
    Exists.imp StraightBin.toPost
      (load_runs (site := ⟨ctx, pc, b, ctx.spot d, s⟩) (s := ⟨⟨w, o⟩, a, c, av, v⟩)
        ⟨hc, hin, ⟨d, rfl, hd⟩, ha, hav, hv⟩)
  store_runs ctx b s w a o src c av v m hc hin ha hs hav hv hst :=
    Exists.imp StoreOut.toPost
      (store_runs (s := ⟨ctx, ⟨b, ctx.frame.stackBytes, s⟩, ⟨w, o⟩, a, src, c, av, v, m⟩)
        ⟨hc, hin, rfl, ha, hs, hav, hv, hst⟩)
  loadIdx_runs ctx pc b s d w ba i sc o c x y v hc hin hd hb hi hx hy hv :=
    Exists.imp StraightBin.toPost
      (loadIdx_runs (site := ⟨ctx, pc, b, ctx.spot d, s⟩) (inputs := ⟨ba, i, x, y⟩) (s :=
        ⟨⟨w, o⟩, sc, c, v⟩) ⟨hc, hin, ⟨d, rfl, hd⟩, ⟨hb, hi, hx, hy⟩, hv⟩)
  storeIdx_runs ctx b s w ba i sc o src c x y v m hc hin hb hi hs hx hy hv hst :=
    Exists.imp StoreOut.toPost
      (storeIdx_runs (site := ⟨ctx, 0, b, .reg .x0, s⟩) (inputs := ⟨ba, i, x, y⟩) (s :=
        ⟨⟨w, o⟩, sc, src, c, v, m⟩) ⟨hc, hin, ⟨hb, hi, hx, hy⟩, hs, hv, hst⟩)
  idx_noLabels := idx_noLabels
  jnz_runs ctx b s _loc l _val hin _ hv :=
    let ⟨o, e⟩ := jnz_runs (site := ⟨ctx, 0, b, .reg .x0, s⟩) (label := l) hin hv
    ⟨o.pre, o.branch, o.holds, o.next, e.codeEq, e.branchCtl, e.ran, e.holdsEq, e.writes⟩
  jcmp_runs ctx b s cmp l r lbl x y hin hl hr hx hy :=
    let ⟨o, e⟩ :=
      jcmp_runs (site := ⟨ctx, 0, b, .reg .x0, s⟩) (inputs := ⟨l, r, x, y⟩) cmp lbl hin
        ⟨hl, hr, hx, hy⟩
    ⟨o.pre, o.branch, o.holds, o.next, e.codeEq, e.branchCtl, e.ran, e.holdsEq, e.writes⟩
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step env pl is asm _s _i _r _sp hpl hi hpc hrun hr hsp :=
    Exists.imp RetOut.toPost (ret_step (code := ⟨env, pl, is, asm⟩) ⟨hpl, hrun, hpc⟩ ⟨hi, hr, hsp⟩)
  call_step env pl is asm _s i sym t _sp hpl hi hpc hrun hs hc hsp _al _rm _wr _df :=
    Exists.imp CallOut.toPost
      (call_step (code := ⟨env, pl, is, asm⟩) (site := ⟨i, sym, t, hi, hs⟩) ⟨hpl, hrun, hpc⟩
        ⟨hc, hsp⟩)
  ccall_step env pl is asm s i sym t sp m args lm hid out hpl hi hpc hrun hs hc hn hsp hal _rm _wr
    _df _kp hargs hview
    hm :=
    ccall_step_for false (c := ⟨⟨env, pl, is, asm⟩, s, sp, m, args, lm, hid, out⟩) (site :=
      ⟨i, sym, t, hi, hs⟩) ⟨⟨hpl, hrun, hpc⟩, hc, hn rfl, hsp, hal, hargs, hview, hm⟩
  hccall_step env pl is asm s i sym t sp m args lm hid out _h hpl hi hpc hrun hs hc hh hsp hal _rm
    _wr _df _kp hargs hview
    hm :=
    ccall_step_for true (c := ⟨⟨env, pl, is, asm⟩, s, sp, m, args, lm, hid, out⟩) (site :=
      ⟨i, sym, t, hi, hs⟩) ⟨⟨hpl, hrun, hpc⟩, hc, hh, hsp, hal, hargs, hview, hm⟩
  setup_runs := setup_runs
  trap_step env pl is asm _s _i _vs _o hpl hi hpc hrun hready _df hperf :=
    let ⟨n, o⟩ := trap_step (code := ⟨env, pl, is, asm⟩) ⟨⟨hpl, hrun, hpc⟩, hi, hready, hperf⟩
    ⟨n, o.stepped, o.spKept, o.world, o.exits, fun h =>
      let ⟨hr, hp, f, p⟩ := o.continues h
      ⟨hr, hp, f, p.toPost⟩⟩

/-- AArch64 selection is correct: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target laws patterns

end Millipede.A64

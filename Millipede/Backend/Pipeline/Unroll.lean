module

public import Millipede.Backend.Pipeline.UnrollStep

/-!
# Loop unrolling: simulation and pass interface

`unrollCode` unrolls small loops with constant bounds in a Lin function after constant folding,
and `checkUnroll` validates the rewritten code one loop at a time.

This module instantiates `Opt.CodeSlice.RegionLayout` with `pre`, `lp.toInstrs`, `unrolled`, and
`post`, drives the whole-loop simulation via `Opt.LoopSimCtx.run_strong` and `Opt.StrongAt.step_cfg`
with `Opt.LiveRelCtx.step_id` and `Opt.LiveKeptOut.toStepOne`, and derives `checkUnroll_sound`.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin Millipede.Backend.Opt.CodeSlice

/-! ## Loop simulation -/

/-- Validated replacement of one loop slice `slice` by its unrolled expansion `unrolled`. This is a
mix: `slice` and `unrolled` are data, while `valid`, `nodupU`, and `fresh` are proofs. -/
private structure UnrollPlan (width : Nat) where
  /-- original loop slice embedded between `pre` and `post` -/
  slice : LoopSlice
  /-- unrolled replacement instructions for `slice.lp` -/
  unrolled : List (Instr Nat)
  /-- static validity and isolation facts for `slice` -/
  valid : LoopValid width slice
  /-- labels defined inside `unrolled` are unique -/
  nodupU : (labelsOf unrolled).Nodup
  /-- labels defined inside `unrolled` do not collide with any old label or jump target -/
  fresh : ∀ l' ∈ labelsOf unrolled, l' ∉ labelsOf slice.code ∧ l' ∉ jumpTargets slice.code

private abbrev UnrollPlan.layout {width : Nat} (plan : UnrollPlan width) : RegionLayout :=
  ⟨plan.slice.pre, plan.slice.lp.toInstrs, plan.unrolled, plan.slice.post⟩

private abbrev UnrollPlan.newCode {width : Nat} (plan : UnrollPlan width) : List (Instr Nat) :=
  plan.layout.newCode

/-- State of an active unrolled loop iteration `k` at body offset `innerPc`. This is a mix:
`oldSt`, `newSt`, `k`, `before`, `body`, `rest`, `f`, and `innerPc` are data, while the remaining
fields are proofs. -/
private structure IterState {width : Nat} (plan : UnrollPlan width) where
  /-- current state in the original loop body -/
  oldSt : State Nat width
  /-- current state in the unrolled copy of iteration `k` -/
  newSt : State Nat width
  /-- zero-based iteration index -/
  k : Nat
  /-- unrolled instructions emitted for iterations before `k` -/
  before : List (Instr Nat)
  /-- unrolled instructions for iteration `k` -/
  body : List (Instr Nat)
  /-- unrolled instructions for iterations after `k` -/
  rest : List (Instr Nat)
  /-- internal label renaming used for iteration `k` -/
  f : Nat → Nat
  /-- current offset inside `plan.slice.lp.body` -/
  innerPc : Nat
  /-- `k` is strictly below the trip count -/
  kLt : k < plan.slice.lp.hi - plan.slice.lp.lo
  /-- `plan.unrolled` splits as `before ++ body ++ rest` -/
  unrolledEq : plan.unrolled = before ++ body ++ rest
  /-- `body` matches iteration `k` renamed by `f` -/
  bodyOk : UnrollBody plan.slice.lp k f body
  /-- `rest` holds the remaining iterations `k + 1 .. count - 1` -/
  restTail : UnrollTail plan.slice.lp (k + 1) (plan.slice.lp.hi - plan.slice.lp.lo) rest
  /-- `innerPc` does not exceed `plan.slice.lp.body.length` -/
  innerLe : innerPc ≤ plan.slice.lp.body.length
  /-- `oldSt.pc` points to `innerPc` inside the original loop body -/
  oldPc : oldSt.pc = plan.slice.bodyPc + innerPc
  /-- `newSt.pc` points to `innerPc` inside iteration `k`'s unrolled copy -/
  newPc : newSt.pc = plan.slice.pre.length + before.length + 1 + innerPc
  /-- `oldSt` and `newSt` agree outside `guardRegs plan.slice.lp` -/
  agree : Agree width (guardRegs plan.slice.lp) oldSt newSt
  /-- counter and bound registers hold `lp.lo + k` and `lp.hi` -/
  regs : LoopRegs plan.slice width (plan.slice.lp.lo + k) oldSt

/-- Whole-loop simulation relation pairing states of `plan.slice.code` and `plan.newCode`. -/
private inductive Rel {width : Nat} (plan : UnrollPlan width) :
    State Nat width → State Nat width → Prop where
  /-- both states execute matching instructions in `plan.slice.pre` -/
  |
  pre (oldSt newSt : State Nat width) :
    oldSt.pc < plan.slice.pre.length →
      newSt.pc = oldSt.pc → Agree width (scratch plan.slice.lp) oldSt newSt → Rel plan oldSt newSt
  /-- both states execute matching instructions at offset `d` in `plan.slice.post` -/
  |
  post (oldSt newSt : State Nat width) (d : Nat) :
    oldSt.pc = plan.slice.pre.length + plan.slice.lp.toInstrs.length + d →
      newSt.pc = plan.slice.pre.length + plan.unrolled.length + d →
      Agree width (scratch plan.slice.lp) oldSt newSt → Rel plan oldSt newSt
  /-- both states are about to enter the loop slice at `plan.slice.pre.length` -/
  |
  enter (oldSt newSt : State Nat width) :
    oldSt.pc = plan.slice.pre.length →
      newSt.pc = plan.slice.pre.length →
      Agree width (scratch plan.slice.lp) oldSt newSt → Rel plan oldSt newSt
  /-- both states execute inside iteration `st.k` at body offset `st.innerPc` -/
  | iter (st : IterState plan) : Rel plan st.oldSt st.newSt

/-- `Opt.LoopSimCtx` for one unrolled loop plan `plan`. -/
private abbrev UnrollPlan.simCtx {width : Nat} (plan : UnrollPlan width)
    (setting : Setting Nat width) (out : Returned width) : Opt.LoopSimCtx width :=
  ⟨setting, plan.slice.code, plan.newCode, Rel plan, out⟩

/-- Classify an outer label in `plan.slice.code` and `plan.newCode` via `RegionLayout`. -/
private theorem UnrollPlan.findLabel_outer {width : Nat} (plan : UnrollPlan width) {l oldPc : Nat}
    (hOld : findLabel plan.slice.code l = some oldPc)
    (hNotLoop : l ∉ labelsOf plan.slice.lp.toInstrs) : OuterLabelLoc plan.layout l oldPc :=
  plan.layout.findLabel_outer hOld hNotLoop fun hm =>
    (plan.fresh l hm).1 (findLabel_mem_labelsOf hOld).1

/-- An outer jump classified by `OuterLabelLoc` re-establishes `Rel`. -/
private theorem outer_jump_rel {width l : Nat} (plan : UnrollPlan width)
    {oldSt' newSt' : State Nat width} (loc : OuterLabelLoc plan.layout l oldSt'.pc)
    (hNew : findLabel plan.newCode l = some newSt'.pc)
    (hAgree : Agree width (scratch plan.slice.lp) oldSt' newSt') : Rel plan oldSt' newSt' := by
  cases loc with
  | inPre hlt hfn => exact Rel.pre oldSt' newSt' hlt (Option.some.inj (hNew.symm.trans hfn)) hAgree
  | inPost d hOldEq hfn =>
    exact Rel.post oldSt' newSt' d hOldEq (Option.some.inj (hNew.symm.trans hfn)) hAgree

/-- Updating the counter slot in `newSt` to match `st2.vals lp.counter` establishes `guardRegs`
agreement between `st2` and the updated `newSt`. -/
private theorem agree_after_mov_counter {width : Nat} {lp : Loop} {st1 st2 newSt : State Nat width}
    (hs1 : Agree width (scratch lp) st1 newSt) (hs2 : Agree width (guardRegs lp) st1 st2) :
    Agree width (guardRegs lp) st2
      { newSt with
        pc := newSt.pc + 1, vals := setVal newSt.vals lp.counter (st2.vals lp.counter) } := by
  refine
    ⟨fun x hx => ?_, hs2.mem.symm.trans hs1.mem, hs2.world.symm.trans hs1.world,
      hs2.cost.symm.trans hs1.cost, hs2.calls.symm.trans hs1.calls⟩
  by_cases hxc : x = lp.counter
  · subst hxc
    simp [setVal]
  · simp [setVal, hxc, ← hs2.vals x hx, hs1.vals x (by simp [scratch, hxc, hx])]

section Sim

-- word width in bits
variable {width : Nat}

/-- Matched instruction outside the unrolled loop slice, either in `pre` or `post`. This is a
mix: `oldSt`, `newSt`, and `oi` are data, while the remaining fields are proofs. -/
private structure OuterMatch (plan : UnrollPlan width) where
  /-- state in the original code -/
  oldSt : State Nat width
  /-- state in the unrolled code -/
  newSt : State Nat width
  /-- matched instruction outside the loop -/
  oi : Instr Nat
  /-- `oi` comes from `pre ++ post` -/
  mem : oi ∈ plan.slice.pre ++ plan.slice.post
  /-- `oi` sits at `oldSt.pc` in `plan.slice.code` -/
  atOld : plan.slice.code[oldSt.pc]? = some oi
  /-- `oi` sits at `newSt.pc` in `plan.newCode` -/
  atNew : plan.newCode[newSt.pc]? = some oi
  /-- `oldSt` and `newSt` agree outside `scratch plan.slice.lp` -/
  agree : Agree width (scratch plan.slice.lp) oldSt newSt

/-- Build `Opt.LiveIdPre` for a matched outer instruction in `pre ++ post`. -/
private theorem outer_liveIdPre {plan : UnrollPlan width} (setting : Setting Nat width)
    (m : OuterMatch plan) :
    Opt.LiveIdPre
      (Opt.LiveRelCtx.ofId id setting plan.slice.code plan.newCode m.oldSt m.newSt m.oi
        (fun x => x ∉ scratch plan.slice.lp)) :=
  { mem := m.agree.mem.symm, world := m.agree.world.symm, cost := m.agree.cost.symm
    calls := m.agree.calls.symm, atOld := m.atOld, atNew := by simpa using m.atNew
    reads := fun x hx => (m.agree.vals x (plan.valid.safe.outerUses m.oi m.mem x hx)).symm
    labels := fun l _ hl hq => by
      have hnot : l ∉ labelsOf plan.slice.lp.toInstrs := by
        rw [labelsOf_toInstrs, List.mem_append]
        have ho := plan.valid.safe.outerJumps m.oi m.mem l (mem_jumpTargetsInstr_of_jumpTarget hl)
        exact fun h => h.elim ho.1 ho.2
      cases plan.findLabel_outer hq hnot with
      | inPre _ hfn
      | inPost _ _ hfn => exact ⟨_, hfn⟩
    closed := fun x hx => .inr (m.agree.vals x hx).symm }

/-- Close a matched outer step in `pre` or `post` via `Opt.StrongAt.step_cfg`. -/
private theorem step_outer_run {plan : UnrollPlan width} {setting : Setting Nat width}
    {out : Returned width} (m : OuterMatch plan)
    (at_ : Opt.StrongAt (plan.simCtx setting out) m.oldSt)
    (fallRel :
      ∀ a b,
        a.pc = m.oldSt.pc + 1 →
          b.pc = m.newSt.pc + 1 → Agree width (scratch plan.slice.lp) a b → Rel plan a b) :
    ∃ nf, runSteps setting plan.newCode nf (.running m.newSt) = some (.returned out) :=
  at_.step_cfg fun _ hstep => by
    let lc :=
      Opt.LiveRelCtx.ofId id setting plan.slice.code plan.newCode m.oldSt m.newSt m.oi
        (fun x => x ∉ scratch plan.slice.lp)
    refine
      (lc.step_id ⟨rfl, rfl⟩ (outer_liveIdPre setting m) hstep).toStepOne fun old1 new1 _ out1 => ?_
    have hAg' : Agree width (scratch plan.slice.lp) old1 new1 :=
      ⟨fun x hx => (out1.vals x hx).symm, out1.mem.symm, out1.world.symm, out1.cost.symm,
        out1.calls.symm⟩
    cases out1.pcMode with
    | fallthrough h1 h2 _ => exact fallRel old1 new1 h1 h2 hAg'
    | jumped l hl hq
      hq' =>
      have hnot : l ∉ labelsOf plan.slice.lp.toInstrs := by
        rw [labelsOf_toInstrs, List.mem_append]
        have ho := plan.valid.safe.outerJumps m.oi m.mem l (mem_jumpTargetsInstr_of_jumpTarget hl)
        exact fun h => h.elim ho.1 ho.2
      exact outer_jump_rel plan (plan.findLabel_outer hq hnot) hq' hAg'

/-- State at the loop header ready to enter iteration `k` or exit the loop. This is a mix: `k`,
`tr`, `newSt`, `before`, and `rest` carry data, while the remaining fields are proofs. -/
private structure HeadState {plan : UnrollPlan width} {setting : Setting Nat width}
    {out : Returned width} {oldSt : State Nat width}
    (at_ : Opt.StrongAt (plan.simCtx setting out) oldSt) where
  /-- current iteration index -/
  k : Nat
  /-- returning trace in the original code at the loop header -/
  tr : TraceAt plan.slice width
  /-- `tr` runs under `setting` -/
  trSetting : tr.setting = setting
  /-- `tr` returns `out` -/
  trOut : tr.out = out
  /-- unrolled state at the start of `rest` -/
  newSt : State Nat width
  /-- unrolled instructions already executed before iteration `k` -/
  before : List (Instr Nat)
  /-- unrolled instructions for iterations `k .. count - 1` -/
  rest : List (Instr Nat)
  /-- `plan.unrolled` splits as `before ++ rest` -/
  unrolledEq : plan.unrolled = before ++ rest
  /-- `rest` is the validated tail starting at iteration `k` -/
  tail : UnrollTail plan.slice.lp k (plan.slice.lp.hi - plan.slice.lp.lo) rest
  /-- `tr.st` sits at the loop header with counter `lp.lo + k` and bound `lp.hi` -/
  atHead : GuardAt plan.slice width (plan.slice.lp.lo + k) tr.st
  /-- `newSt` sits at the start of `rest` -/
  pc2 : newSt.pc = plan.slice.pre.length + before.length
  /-- `tr.st` and `newSt` agree outside `scratch` -/
  agree : Agree width (scratch plan.slice.lp) tr.st newSt
  /-- remaining fuel `tr.fuel` is strictly below `at_.fuel` -/
  fuelLt : tr.fuel < at_.fuel

/-- Simulating the loop guard at the header either enters iteration `hs.k` or exits to `post`. -/
private theorem rel_sim_head {plan : UnrollPlan width} {setting : Setting Nat width}
    {out : Returned width} {oldSt : State Nat width}
    {at_ : Opt.StrongAt (plan.simCtx setting out) oldSt} (hs : HeadState at_) :
    ∃ nf, runSteps setting plan.newCode nf (.running hs.newSt) = some (.returned out) := by
  have hUnr := hs.unrolledEq
  have hTail := hs.tail
  generalize hs.rest = r at hUnr hTail
  by_cases hk : hs.k < plan.slice.lp.hi - plan.slice.lp.lo
  · cases hTail with
    | done _ _ h => exact False.elim (Nat.not_le_of_gt hk h)
    | more _hlt hBody hRest =>
      rename_i f' body' rest'
      obtain ⟨f2, st2, hEnter⟩ :=
        runGuard_enter plan.valid hs.tr hs.atHead
          (by omega : plan.slice.lp.lo + hs.k < plan.slice.lp.hi)
      have hmov :
        plan.newCode[hs.newSt.pc]? =
          some (.mov plan.slice.lp.counter (.imm (plan.slice.lp.lo + hs.k))) := by
        rw [hs.pc2, plan.layout.get_mid' (by simp [hUnr, hBody.1])]
        dsimp only [UnrollPlan.layout]
        rw [hUnr, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_append_left (by simp [hBody.1]), hBody.1]
        rfl
      have hsn := Backend.step_mov setting hmov
      dsimp only [State.next, Operand.eval] at hsn
      have hAgree := agree_after_mov_counter hs.agree hEnter.1.agree
      rw [hEnter.2.counter] at hAgree
      exact
        runSteps_cons hsn
          (at_.ih f2 (Nat.lt_trans hEnter.1.fuelLt hs.fuelLt) st2 _
            (Rel.iter
              ⟨st2, _, hs.k, hs.before, body', rest', f', 0, hk, by rw [hUnr, List.append_assoc],
                hBody, hRest, Nat.zero_le _, hEnter.1.pc, by simp [hs.pc2], hAgree, hEnter.2⟩)
            (by simpa [hs.trSetting, hs.trOut] using hEnter.1.ran))
  · cases hTail with
    | done =>
      obtain ⟨f2, st2, exitOut⟩ :=
        runGuard_exit plan.valid hs.tr hs.atHead
          (by omega : ¬plan.slice.lp.lo + hs.k < plan.slice.lp.hi)
      exact
        at_.ih f2 (Nat.lt_trans exitOut.fuelLt hs.fuelLt) st2 hs.newSt
          (Rel.post st2 hs.newSt 0 exitOut.pc (by simp [hUnr, hs.pc2])
            (exitOut.agree.symm.trans hs.agree))
          (by simpa [hs.trSetting, hs.trOut] using exitOut.ran)
    | more h => exact False.elim (hk h)

/-- Resolution of an internal loop-body jump target `target` in both `plan.slice.code` and
`plan.newCode` at iteration `st.k`. This is proof-only evidence. -/
private structure InnerJumpOut (plan : UnrollPlan width) (st : IterState plan)
    (target oldPc tPc : Nat) : Prop where
  /-- `tPc` is a valid offset inside `plan.slice.lp.body` -/
  lt : tPc < plan.slice.lp.body.length
  /-- `oldPc` sits at offset `tPc` in the original loop body -/
  oldPc : oldPc = plan.slice.bodyPc + tPc
  /-- `st.f target` resolves to offset `tPc` in iteration `st.k`'s unrolled copy -/
  newFind :
    findLabel plan.newCode (st.f target) = some (plan.slice.pre.length + st.before.length + 1 + tPc)

/-- Resolving an internal loop-body jump target `target` in both `plan.slice.code` and
`plan.newCode` at iteration `st.k`. -/
private theorem iter_inner_jump (plan : UnrollPlan width) (st : IterState plan) {target oldPc : Nat}
    (htmem : target ∈ labelsOf plan.slice.lp.body)
    (hfind : findLabel plan.slice.code target = some oldPc) :
    ∃ tPc, InnerJumpOut plan st target oldPc tPc := by
  have hnotpfx :
    target ∉
      labelsOf (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) := by
    have hnd := plan.valid.nodupOld
    rw [show
        labelsOf plan.slice.code =
          labelsOf (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) ++
            labelsOf plan.slice.lp.body ++
            labelsOf (plan.slice.lp.stepInstrs ++ plan.slice.post)
        by simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]] at hnd
    exact not_mem_prefix_of_nodup hnd htmem
  rw [LoopSlice.code,
    show
      plan.slice.pre ++ plan.slice.lp.toInstrs ++ plan.slice.post =
        (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) ++
          (plan.slice.lp.body ++ (plan.slice.lp.stepInstrs ++ plan.slice.post))
      by simp [Loop.toInstrs, List.append_assoc],
    findLabel_append_notin hnotpfx, findLabel_append_mem htmem] at hfind
  obtain ⟨tPc, htPc, hpcOld⟩ := Option.map_eq_some_iff.mp hfind
  have hftmem : st.f target ∈ labelsOf st.body := by
    rw [st.bodyOk.1, labelsOf, labelsOf_cons]
    simpa [Backend.labelOf, labelsOf_map_rename] using ⟨target, htmem, rfl⟩
  have hfnot : st.f target ∉ labelsOf (plan.slice.pre ++ st.before) := by
    rw [labelsOf, labelsOf_append, List.mem_append]
    rintro (hm | hm)
    · exact
        (plan.fresh (st.f target) (by simp [st.unrolledEq, labelsOf, labelsOf_append, hftmem])).1
          (by simp [LoopSlice.code, labelsOf, labelsOf_append, hm])
    · have hu := plan.nodupU
      rw [st.unrolledEq, labelsOf, labelsOf_append, labelsOf_append] at hu
      exact not_mem_prefix_of_nodup hu hftmem hm
  refine
    ⟨tPc, (findLabel_mem_labelsOf htPc).2, by
      rw [← hpcOld]
      simp [List.length_append, Nat.add_assoc], ?_⟩
  rw [UnrollPlan.newCode, RegionLayout.newCode,
    show
      plan.slice.pre ++ plan.unrolled ++ plan.slice.post =
        (plan.slice.pre ++ st.before) ++ (st.body ++ (st.rest ++ plan.slice.post))
      by
      rw [st.unrolledEq]
      simp [List.append_assoc],
    findLabel_append_notin hfnot, findLabel_append_mem (xs := st.body) hftmem, st.bodyOk.1,
    Backend.findLabel_cons]
  simp [Backend.labelOf, findLabel_rename_mem st.bodyOk.2.2 htmem, htPc, List.length_append,
    Nat.add_assoc, Nat.add_comm tPc 1]

/-- Fetch the current loop-body instruction at `st.oldSt.pc` and its renamed copy at
`st.newSt.pc`. -/
private theorem iter_fetch (plan : UnrollPlan width) (st : IterState plan)
    (hlt : st.innerPc < plan.slice.lp.body.length) :
    plan.slice.code[st.oldSt.pc]? = some (plan.slice.lp.body[st.innerPc]'hlt) ∧
      plan.newCode[st.newSt.pc]? =
        some (renameInstrLabels st.f (plan.slice.lp.body[st.innerPc]'hlt)) := by
  refine ⟨?_, ?_⟩
  · let pfx := plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs
    rw [show
        plan.slice.code = pfx ++ plan.slice.lp.body ++ (plan.slice.lp.stepInstrs ++ plan.slice.post)
        by simp [LoopSlice.code, Loop.toInstrs, pfx, List.append_assoc],
      show st.oldSt.pc = pfx.length + st.innerPc by
        simp [st.oldPc, pfx, List.length_append, Nat.add_assoc],
      getElem?_mid pfx plan.slice.lp.body _ hlt, List.getElem?_eq_getElem hlt]
  · let pfx := plan.slice.pre ++ st.before
    rw [show plan.newCode = pfx ++ st.body ++ (st.rest ++ plan.slice.post) by
        simp [UnrollPlan.newCode, RegionLayout.newCode, st.unrolledEq, pfx, List.append_assoc],
      show st.newSt.pc = pfx.length + (st.innerPc + 1)
        by
        simp only [st.newPc, pfx, List.length_append]
        omega,
      getElem?_mid pfx st.body _ (by simp [st.bodyOk.1, hlt]), st.bodyOk.1, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl

/-- Build `Opt.LiveIdPre` for a loop-body instruction at iteration `st.k`. -/
private theorem iter_liveIdPre {plan : UnrollPlan width} (setting : Setting Nat width)
    (st : IterState plan) (innerLt : st.innerPc < plan.slice.lp.body.length) :
    Opt.LiveIdPre
      (Opt.LiveRelCtx.ofId st.f setting plan.slice.code plan.newCode st.oldSt st.newSt
        (plan.slice.lp.body[st.innerPc]'innerLt) (fun x => x ∉ guardRegs plan.slice.lp)) := by
  let oi := plan.slice.lp.body[st.innerPc]'innerLt
  have hoimem : oi ∈ plan.slice.lp.body := List.getElem_mem innerLt
  obtain ⟨hold, hnew⟩ := iter_fetch plan st innerLt
  exact
    { mem := st.agree.mem.symm, world := st.agree.world.symm, cost := st.agree.cost.symm
      calls := st.agree.calls.symm, atOld := hold, atNew := hnew
      reads := fun x hx => (st.agree.vals x (plan.valid.safe.bodyUses oi hoimem x hx)).symm
      labels := fun l _ hl hq => by
        by_cases ht : l ∈ labelsOf plan.slice.lp.body
        · exact ⟨_, (iter_inner_jump plan st ht hq).choose_spec.newFind⟩
        · have hnot : l ∉ labelsOf plan.slice.lp.toInstrs := by
            rw [labelsOf_toInstrs, List.mem_append]
            exact fun hm =>
              hm.elim
                (plan.valid.safe.bodyJumps oi hoimem l (mem_jumpTargetsInstr_of_jumpTarget hl)) ht
          dsimp only
          rw [st.bodyOk.2.1 l ht]
          cases plan.findLabel_outer hq hnot with
          | inPre _ hfn
          | inPost _ _ hfn => exact ⟨_, hfn⟩
      closed := fun x hx => .inr (st.agree.vals x hx).symm }

/-- Simulating one instruction inside an unrolled loop body via `Opt.StrongAt.step_cfg` and
`Opt.LiveKeptOut.toStepOne`. -/
private theorem rel_sim_iter_step {plan : UnrollPlan width} {setting : Setting Nat width}
    {out : Returned width} (st : IterState plan)
    (at_ : Opt.StrongAt (plan.simCtx setting out) st.oldSt)
    (innerLt : st.innerPc < plan.slice.lp.body.length) :
    ∃ nf, runSteps setting plan.newCode nf (.running st.newSt) = some (.returned out) := by
  let oi := plan.slice.lp.body[st.innerPc]'innerLt
  have hoimem : oi ∈ plan.slice.lp.body := List.getElem_mem innerLt
  have hold := (iter_fetch plan st innerLt).1
  refine at_.step_cfg fun _ hstep => ?_
  let lc :=
    Opt.LiveRelCtx.ofId st.f setting plan.slice.code plan.newCode st.oldSt st.newSt oi
      (fun x => x ∉ guardRegs plan.slice.lp)
  refine
    (lc.step_id ⟨rfl, rfl⟩ (iter_liveIdPre setting st innerLt) hstep).toStepOne
      fun oldSt' newSt' hEq out1 => ?_
  subst hEq
  have hpres : ∀ x ∈ scratch plan.slice.lp, oldSt'.vals x = st.oldSt.vals x := fun x hx =>
    step_preserves_vals ⟨setting, plan.slice.code, st.oldSt, oldSt', oi, hold, hstep⟩
      (plan.valid.safe.bodyNoCall oi hoimem) fun r hr eq =>
      plan.valid.safe.bodyDefs oi hoimem r hr (by rwa [eq])
  have hRegs : LoopRegs plan.slice width (plan.slice.lp.lo + st.k) oldSt' :=
    ⟨(hpres _ (by simp [scratch])).trans st.regs.counter, fun b hbeq =>
      (hpres b (by simp [scratch, guardRegs, hbeq])).trans (st.regs.bound b hbeq)⟩
  have hAg : Agree width (guardRegs plan.slice.lp) oldSt' newSt' :=
    ⟨fun x hx => (out1.vals x hx).symm, out1.mem.symm, out1.world.symm, out1.cost.symm,
      out1.calls.symm⟩
  cases out1.pcMode with
  | fallthrough h1 h2 _ =>
    dsimp only [lc] at h1 h2
    exact
      Rel.iter
        ⟨oldSt', newSt', st.k, st.before, st.body, st.rest, st.f, st.innerPc + 1, st.kLt,
          st.unrolledEq, st.bodyOk, st.restTail, Nat.succ_le_of_lt innerLt, by
          rw [h1, st.oldPc, Nat.add_assoc], by rw [h2, st.newPc, Nat.add_assoc], hAg, hRegs⟩
  | jumped l hl hq hq' =>
    dsimp only [lc, Opt.LiveRelCtx.ofId] at hq hq'
    by_cases ht : l ∈ labelsOf plan.slice.lp.body
    · obtain ⟨tPc, jOut⟩ := iter_inner_jump plan st ht hq
      exact
        Rel.iter
          ⟨oldSt', newSt', st.k, st.before, st.body, st.rest, st.f, tPc, st.kLt, st.unrolledEq,
            st.bodyOk, st.restTail, Nat.le_of_lt jOut.lt, jOut.oldPc,
            Option.some.inj (hq'.symm.trans jOut.newFind), hAg, hRegs⟩
    · rw [st.bodyOk.2.1 l ht] at hq'
      have hnot : l ∉ labelsOf plan.slice.lp.toInstrs := by
        rw [labelsOf_toInstrs, List.mem_append]
        exact fun hm =>
          hm.elim (plan.valid.safe.bodyJumps oi hoimem l (mem_jumpTargetsInstr_of_jumpTarget hl)) ht
      exact
        outer_jump_rel plan (plan.findLabel_outer hq hnot) hq'
          (hAg.mono fun _ => List.mem_cons_of_mem _)

/-- Simulate the end of an unrolled loop body by stepping to the next iteration's header. -/
private theorem rel_sim_iter_end {plan : UnrollPlan width} {setting : Setting Nat width}
    {out : Returned width} (st : IterState plan)
    (at_ : Opt.StrongAt (plan.simCtx setting out) st.oldSt)
    (hlen : st.innerPc = plan.slice.lp.body.length) :
    ∃ nf, runSteps setting plan.newCode nf (.running st.newSt) = some (.returned out) := by
  obtain ⟨f1, st1, hStep⟩ :=
    runStepToHead plan.valid ⟨setting, at_.fuel, st.oldSt, out, at_.ran⟩ (by rw [st.oldPc, hlen])
      st.regs
  exact
    rel_sim_head (at_ := at_)
      ⟨st.k + 1, ⟨setting, f1, st1, out, hStep.1.ran⟩, rfl, rfl, st.newSt, st.before ++ st.body,
        st.rest, by rw [st.unrolledEq, List.append_assoc], st.restTail,
        ⟨hStep.1.pc, by
          have := plan.valid.safe.hiLt
          have := st.kLt
          omega, hStep.2⟩,
        by
        rw [st.newPc, hlen, st.bodyOk.1]
        simp [List.length_append]
        omega, hStep.1.agree.symm.trans (st.agree.mono fun _ => List.mem_cons_of_mem _),
        hStep.1.fuelLt⟩

/-- Replacing one safe loop slice by its validated unrolling keeps every return and cost, via
`Opt.LoopSimCtx.run_strong`. -/
private theorem replaceLoop_keeps (plan : UnrollPlan width) (fn : Fn Nat)
    (hTail : UnrollTail plan.slice.lp 0 (plan.slice.lp.hi - plan.slice.lp.lo) plan.unrolled) :
    Opt.Keeps width (Opt.withCode fn plan.slice.code) (Opt.withCode fn plan.newCode) := by
  refine Opt.keeps_of_runSteps fun setting st0 steps out hpc0 hrun => ?_
  have hrefl := MaskAgree.refl width (scratch plan.slice.lp) st0
  have hrel0 : Rel plan st0 st0 := by
    cases hpre : plan.slice.pre with
    | nil => exact Rel.enter st0 st0 (by simp [hpre, hpc0]) (by simp [hpre, hpc0]) hrefl
    | cons _ _ => exact Rel.pre st0 st0 (by simp [hpre, hpc0]) rfl hrefl
  refine (plan.simCtx setting out).run_strong (fun oldSt newSt at_ hrel => ?_) hrel0 hrun
  cases hrel with
  | pre _ _ hlt hpc
    ha =>
    have hoi : plan.slice.pre[oldSt.pc]? = some plan.slice.pre[oldSt.pc] :=
      List.getElem?_eq_getElem hlt
    have hmem := List.mem_append_left plan.slice.post (List.mem_of_getElem? hoi)
    refine
      step_outer_run
        ⟨oldSt, newSt, _, hmem, (plan.layout.get_pre_old hlt).trans hoi, by
          simpa only [hpc] using (plan.layout.get_pre_new hlt).trans hoi, ha⟩
        at_ fun a b ha1 hb1 ha' => ?_
    dsimp only at ha1 hb1
    by_cases hlt' : a.pc < plan.slice.pre.length
    · exact Rel.pre a b hlt' (by omega) ha'
    · exact Rel.enter a b (by omega) (by omega) ha'
  | post _ _ d hpc1 hpc2 ha =>
    by_cases hd : d < plan.slice.post.length
    · have hoi : plan.slice.post[d]? = some plan.slice.post[d] := List.getElem?_eq_getElem hd
      have hmem := List.mem_append_right plan.slice.pre (List.mem_of_getElem? hoi)
      exact
        step_outer_run
          ⟨oldSt, newSt, _, hmem, by
            rw [hpc1]
            exact (plan.layout.get_post_old d).trans hoi, by
            rw [hpc2]
            exact (plan.layout.get_post_new d).trans hoi, ha⟩
          at_ fun a b ha1 hb1 ha' => by
          dsimp only at ha1 hb1
          exact Rel.post a b (d + 1) (by omega) (by omega) ha'
    · have hnone : plan.slice.code[oldSt.pc]? = none := by
        rw [hpc1]
        exact (plan.layout.get_post_old d).trans (List.getElem?_eq_none (Nat.le_of_not_lt hd))
      have hrun := at_.ran
      cases hf : at_.fuel with
      | zero => simp [hf, runSteps] at hrun
      | succ _ => simp [hf, runSteps, Backend.step_none setting hnone] at hrun
  | enter _ _ hpc1 hpc2
    ha =>
    obtain ⟨f1, st1, hInit⟩ := runInit plan.valid.safe ⟨setting, at_.fuel, oldSt, out, at_.ran⟩ hpc1
    exact
      rel_sim_head (at_ := at_)
        ⟨0, ⟨setting, f1, st1, out, hInit.1.ran⟩, rfl, rfl, newSt, [], plan.unrolled, rfl, hTail,
          ⟨hInit.1.pc, by simpa using plan.valid.safe.loLt, hInit.2⟩, by simpa using hpc2,
          hInit.1.agree.symm.trans ha, hInit.1.fuelLt⟩
  | iter st =>
    by_cases hlt : st.innerPc < plan.slice.lp.body.length
    · exact rel_sim_iter_step st at_ hlt
    · exact rel_sim_iter_end st at_ (Nat.le_antisymm st.innerLe (Nat.le_of_not_lt hlt))

/-- Accepting one loop replacement via `checkLoopStep` preserves returns and label uniqueness. -/
private theorem checkLoopStep_sound {fn : Fn Nat} {s : LoopSlice} {unrolled : List (Instr Nat)}
    (hPost : ∃ tail, s.post = .label s.lp.lExit :: tail) (hNodup : (labelsOf s.code).Nodup)
    (h : checkLoopStep width s.pre s.lp s.post unrolled = .ok ()) :
    Opt.Keeps width (Opt.withCode fn s.code) (Opt.withCode fn (s.pre ++ unrolled ++ s.post)) ∧
      (labelsOf (s.pre ++ unrolled ++ s.post)).Nodup := by
  unfold checkLoopStep at h
  dsimp only at h
  iterate 3 (split at h <;> try contradiction)
  rename_i hsafe hnodupU hfresh
  let plan : UnrollPlan width :=
    ⟨s, unrolled, ⟨hNodup, loopSafeOk_sound hsafe, hPost⟩, hnodupU, hfresh⟩
  refine ⟨replaceLoop_keeps plan fn (checkUnrollTail_sound h), ?_⟩
  simp only [LoopSlice.code, labelsOf_append] at hNodup ⊢
  exact
    nodup_splice hNodup hnodupU fun x hx hm =>
      (hfresh x hx).1 (by simpa [LoopSlice.code, labelsOf_append] using hm)

/-- Inductive soundness of `checkFrom` scanning `oldRest` against `newRest` after prefix `done`. -/
private theorem checkFrom_keeps {fn : Fn Nat} (done : List (Instr Nat)) :
    ∀ (oldRest newRest : List (Instr Nat)),
      (labelsOf (done ++ oldRest)).Nodup →
        checkFrom width done oldRest newRest = .ok () →
        Opt.Keeps width (Opt.withCode fn (done ++ oldRest)) (Opt.withCode fn (done ++ newRest))
  | [], [], _, _ => Opt.Keeps.refl _ _
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    unfold checkFrom at h
    contradiction
  | oi :: oldTail, ni :: newTail, hNodup, h => by
    unfold checkFrom at h
    dsimp only at h
    have stepHeadKeeps :
      (if oi == ni then checkFrom width (done ++ [oi]) oldTail newTail
          else .error "instruction mismatch during unrolling validation") =
          .ok () →
        Opt.Keeps width (Opt.withCode fn (done ++ (oi :: oldTail)))
          (Opt.withCode fn (done ++ (ni :: newTail))) :=
      fun hs => by
      split at hs <;> try contradiction
      obtain rfl := beq_iff_eq.mp ‹_›
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        checkFrom_keeps (fn := fn) (done ++ [oi]) oldTail newTail
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hNodup) hs
    cases hParse : parseLoop (oi :: oldTail) with
    | none =>
      rw [hParse] at h
      exact stepHeadKeeps h
    | some pair =>
      obtain ⟨lp, post⟩ := pair
      rw [hParse] at h
      dsimp only at h
      split at h <;> try exact stepHeadKeeps h
      split at h <;> try exact stepHeadKeeps h
      rename_i ok
      obtain ⟨hEqLoop, hPost⟩ := parseLoop_eq hParse
      have hSub := List.take_append_drop ((lp.hi - lp.lo) * (lp.body.length + 1)) (ni :: newTail)
      have hNodup' : (labelsOf (done ++ lp.toInstrs ++ post)).Nodup := by
        rw [hEqLoop] at hNodup
        simpa only [List.append_assoc] using hNodup
      have ⟨hk1, hNodupMid⟩ :=
        checkLoopStep_sound (fn := fn) (s := ⟨done, lp, post⟩) hPost hNodup' ok
      have hk2 :=
        checkFrom_keeps (fn := fn) (done ++ (ni :: newTail).take _) post ((ni :: newTail).drop _)
          hNodupMid h
      have hk12 := hk1.trans hk2
      rw [LoopSlice.code, List.append_assoc done lp.toInstrs post, ← hEqLoop] at hk12
      simpa only [List.append_assoc, hSub] using hk12
termination_by oldRest _ _ _ => oldRest.length
decreasing_by
  · simp_all
  · exact parseLoop_length_lt hParse

end Sim

/-- Every code accepted by `checkUnroll` keeps what `fn` returns (`Opt.Keeps`). -/
public theorem checkUnroll_sound {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (h : checkUnroll width fn code' = .ok ()) : Opt.Keeps width fn (Opt.withCode fn code') := by
  unfold checkUnroll at h
  split at h
  · rename_i heq
    rw [beq_iff_eq.mp heq]
    exact Opt.Keeps.refl _ _
  · split at h <;> try contradiction
    rename_i hnodup
    exact checkFrom_keeps [] fn.code code' (by simpa using hnodup) h

/-- Unrolling small loops with constant bounds as a validated optimiser pass. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width where
  name := "unroll"
  run fn := unrollCode width fn.code
  trust := .validated (checkUnroll width) fun _ _ h => checkUnroll_sound h
  grows := true
  keepsTicks := false
  maxGrowth := some maxTotalGrowth

end Millipede.Backend.Unroll

module

import Millipede.Backend.Pipeline.Pad
public import Millipede.Backend.Pipeline.UnrollStep

/-!
# Loop unrolling: simulation and pass interface

`unrollCode` unrolls small loops with constant bounds in a Lin function after constant folding,
and `checkUnroll` validates the rewritten code one loop at a time.

This module proves the whole-loop simulation invariant `Rel` and derives `checkUnroll_sound`,
showing that every accepted rewriting keeps what `fn` returns (`Opt.Keeps`) together with its exact
charged `tick` cost. `pass` exposes the validated optimiser pass with its growth cap.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin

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

/-- The rewritten code obtained by replacing `plan.slice.lp` with `plan.unrolled`. -/
private def UnrollPlan.newCode {width : Nat} (plan : UnrollPlan width) : List (Instr Nat) :=
  plan.slice.pre ++ plan.unrolled ++ plan.slice.post

/-- Runtime simulation environment bundling `plan`, execution `setting`, and expected return `out`.
All fields are data. -/
private structure SimEnv (width : Nat) where
  /-- validated single-loop replacement plan -/
  plan : UnrollPlan width
  /-- execution setting shared by original and unrolled code -/
  setting : Setting Nat width
  /-- expected return value and cost -/
  out : Returned width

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
  oldPc :
    oldSt.pc =
      plan.slice.pre.length + plan.slice.lp.initInstrs.length + plan.slice.lp.guardInstrs.length +
        innerPc
  /-- `newSt.pc` points to `innerPc` inside iteration `k`'s unrolled copy -/
  newPc : newSt.pc = plan.slice.pre.length + before.length + 1 + innerPc
  /-- `oldSt` and `newSt` agree outside `guardRegs plan.slice.lp` -/
  agree : Agree width (guardRegs plan.slice.lp) oldSt newSt
  /-- the original loop counter holds `plan.slice.lp.lo + k` -/
  counter : oldSt.vals plan.slice.lp.counter = BitVec.ofNat width (plan.slice.lp.lo + k)
  /-- any bound slot holds `plan.slice.lp.hi` -/
  bound : ∀ b, plan.slice.lp.bound = some b → oldSt.vals b = BitVec.ofNat width plan.slice.lp.hi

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

/-- Strong induction hypothesis on `fuel` for the whole-loop simulation. -/
private abbrev RunIH {width : Nat} (env : SimEnv width) (fuel : Nat) : Prop :=
  ∀ f',
    f' < fuel →
      ∀ a b,
        Rel env.plan a b →
          runSteps env.setting env.plan.slice.code f' (.running a) = some (.returned env.out) →
          ∃ nf, runSteps env.setting env.plan.newCode nf (.running b) = some (.returned env.out)

/-- Evidence for an external jump targeting label `target` outside the loop. All fields are
proofs. -/
private structure OuterJump {width : Nat} (env : SimEnv width) (oldSt' newSt : State Nat width)
    (target : Nat) : Prop where
  /-- `target` is neither a guard label nor a loop-body label -/
  notLoop : target ∉ loopLabels env.plan.slice.lp ∧ target ∉ labelsOf env.plan.slice.lp.body
  /-- `target` resolves to `oldSt'.pc` in the original code -/
  oldTarget : findLabel env.plan.slice.code target = some oldSt'.pc
  /-- `oldSt'` agrees with `newSt` outside `scratch env.plan.slice.lp` -/
  agree : Agree width (scratch env.plan.slice.lp) oldSt' newSt
  /-- resolving `target` in `env.plan.newCode` produces the matching jump step -/
  stepTarget :
    ∀ npc,
      findLabel env.plan.newCode target = some npc →
        step env.setting env.plan.newCode newSt = some (.running { newSt with pc := npc })

/-- Jumping to an external label outside the loop preserves `Rel`. -/
private theorem outer_jump_rel {width : Nat} (env : SimEnv width) {target : Nat}
    {oldSt' newSt : State Nat width} (oj : OuterJump env oldSt' newSt target) :
    ∃ npc,
      step env.setting env.plan.newCode newSt = some (.running { newSt with pc := npc }) ∧
        Rel env.plan oldSt' { newSt with pc := npc } := by
  have hmem := (findLabel_mem_labelsOf oj.oldTarget).1
  by_cases hpre : target ∈ labelsOf env.plan.slice.pre
  · have hfind := oj.oldTarget
    rw [LoopSlice.code, List.append_assoc, findLabel_append_mem hpre] at hfind
    have hfn : findLabel env.plan.newCode target = some oldSt'.pc := by
      rw [UnrollPlan.newCode, List.append_assoc, findLabel_append_mem hpre, hfind]
    exact
      ⟨_, oj.stepTarget _ hfn,
        Rel.pre oldSt' _ (findLabel_mem_labelsOf hfind).2 rfl
          ⟨oj.agree.vals, oj.agree.mem, oj.agree.world, oj.agree.cost, oj.agree.calls⟩⟩
  · have hnotin1 : target ∉ labelsOf (env.plan.slice.pre ++ env.plan.slice.lp.toInstrs) := by
      rw [labelsOf_append, labelsOf_toInstrs]
      simp [hpre, oj.notLoop.1, oj.notLoop.2]
    have hfind := oj.oldTarget
    rw [LoopSlice.code, findLabel_append_notin hnotin1] at hfind
    obtain ⟨d, hd, hpc1⟩ := Option.map_eq_some_iff.mp hfind
    have hnotin2 : target ∉ labelsOf (env.plan.slice.pre ++ env.plan.unrolled) := by
      rw [labelsOf_append, List.mem_append]
      rintro (h | hm)
      · exact hpre h
      · exact (env.plan.fresh target hm).1 hmem
    have hfn :
      findLabel env.plan.newCode target =
        some (env.plan.slice.pre.length + env.plan.unrolled.length + d) := by
      rw [UnrollPlan.newCode, findLabel_append_notin hnotin2, hd]
      simp [List.length_append]
    exact
      ⟨_, oj.stepTarget _ hfn,
        Rel.post oldSt' _ d (by simpa [List.length_append] using hpc1.symm) rfl
          ⟨oj.agree.vals, oj.agree.mem, oj.agree.world, oj.agree.cost, oj.agree.calls⟩⟩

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

/-- Data and hypotheses for simulating one instruction outside the loop (`pre` or `post`). This is a
mix: `oi`, `oldSt`, and `newSt` are data, while the remaining fields are proofs. -/
private structure OuterStep {width : Nat} (env : SimEnv width) (fuel : Nat) where
  /-- instruction executed in both codes -/
  oi : Instr Nat
  /-- original state before the step -/
  oldSt : State Nat width
  /-- unrolled state before the step -/
  newSt : State Nat width
  /-- `oi` belongs to `pre ++ post` -/
  memOuter : oi ∈ env.plan.slice.pre ++ env.plan.slice.post
  /-- `oi` sits at `oldSt.pc` in the original code -/
  atOld : env.plan.slice.code[oldSt.pc]? = some oi
  /-- `oi` sits at `newSt.pc` in the unrolled code -/
  atNew : env.plan.newCode[newSt.pc]? = some oi
  /-- `oldSt` and `newSt` agree outside `scratch` -/
  agree : Agree width (scratch env.plan.slice.lp) oldSt newSt
  /-- the original code terminates with `env.out` within `fuel` steps -/
  ran : runSteps env.setting env.plan.slice.code fuel (.running oldSt) = some (.returned env.out)
  /-- fallthrough states remain related by `Rel` -/
  nextRel :
    ∀ a b,
      a.pc = oldSt.pc + 1 →
        b.pc = newSt.pc + 1 → Agree width (scratch env.plan.slice.lp) a b → Rel env.plan a b

/-- Simulating one outer instruction (`pre` or `post`) preserves returning `env.out`. -/
private theorem step_outer {width : Nat} (env : SimEnv width) {fuel : Nat} (s : OuterStep env fuel)
    (ih : RunIH env fuel) :
    ∃ nf,
      runSteps env.setting env.plan.newCode nf (.running s.newSt) = some (.returned env.out) := by
  have hrun := s.ran
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f =>
    simp only [runSteps] at hrun
    cases hstep : step env.setting env.plan.slice.code s.oldSt with
    | none =>
      rw [hstep] at hrun
      cases hrun
    | some cfg =>
      rw [hstep] at hrun
      have hnew' : env.plan.newCode[s.newSt.pc]? = some (renameInstrLabels id s.oi) := by
        cases hI : s.oi <;> simpa [hI, renameInstrLabels, Backend.mapInstrLabels] using s.atNew
      let ctx : LockstepCtx width :=
        ⟨env.setting, env.plan.slice.code, env.plan.newCode, id, s.oi, s.oldSt, s.newSt,
          scratch env.plan.slice.lp, cfg⟩
      have hls :=
        step_lockstep ctx
          ⟨s.atOld, hnew', hstep, env.plan.valid.safe.outerUses s.oi s.memOuter, s.agree⟩
      let goal : RunGoal width := ⟨env.setting, env.plan.newCode, env.out⟩
      cases hls with
      | returned
        hret =>
        simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at hrun
        subst hrun
        exact
          ⟨1, by
            rw [runSteps, hret]
            rfl⟩
      | fall hf =>
        exact
          runSteps_cons (goal := goal) hf.stepped
            (ih f (Nat.lt_succ_self f) _ _ (s.nextRel _ _ hf.oldPc hf.newPc hf.agree) hrun)
      | jumped
        hj =>
        obtain ⟨_, hsn, hrel⟩ :=
          outer_jump_rel env
            ⟨env.plan.valid.safe.outerJumps s.oi s.memOuter _ hj.memTarget, hj.oldTarget, hj.agree,
              hj.stepTarget⟩
        exact runSteps_cons (goal := goal) hsn (ih f (Nat.lt_succ_self f) _ _ hrel hrun)

/-- State at the loop header ready to enter iteration `k` or exit the loop. This is a mix: `f1`,
`k`, `st1`, `newSt`, `before`, and `rest` are data, while the remaining fields are proofs. -/
private structure HeadState {width : Nat} (env : SimEnv width) (fuel : Nat) where
  /-- remaining original fuel strictly below `fuel` -/
  f1 : Nat
  /-- current iteration index -/
  k : Nat
  /-- original state at the loop header -/
  st1 : State Nat width
  /-- unrolled state at the start of `rest` -/
  newSt : State Nat width
  /-- unrolled instructions already executed before iteration `k` -/
  before : List (Instr Nat)
  /-- unrolled instructions for iterations `k .. count - 1` -/
  rest : List (Instr Nat)
  /-- `env.plan.unrolled` splits as `before ++ rest` -/
  unrolledEq : env.plan.unrolled = before ++ rest
  /-- `rest` is the validated tail starting at iteration `k` -/
  tail : UnrollTail env.plan.slice.lp k (env.plan.slice.lp.hi - env.plan.slice.lp.lo) rest
  /-- `st1` sits at the loop header -/
  pc1 : st1.pc = env.plan.slice.pre.length + env.plan.slice.lp.initInstrs.length
  /-- `newSt` sits at the start of `rest` -/
  pc2 : newSt.pc = env.plan.slice.pre.length + before.length
  /-- `st1` and `newSt` agree outside `scratch` -/
  agree : Agree width (scratch env.plan.slice.lp) st1 newSt
  /-- `lp.lo + k` fits in `width` bits -/
  nLt : env.plan.slice.lp.lo + k < 2 ^ width
  /-- the loop counter in `st1` holds `lp.lo + k` -/
  counter : st1.vals env.plan.slice.lp.counter = BitVec.ofNat width (env.plan.slice.lp.lo + k)
  /-- any bound slot in `st1` holds `lp.hi` -/
  bound :
    ∀ b, env.plan.slice.lp.bound = some b → st1.vals b = BitVec.ofNat width env.plan.slice.lp.hi
  /-- remaining fuel `f1` is strictly below `fuel` -/
  fuelLt : f1 < fuel
  /-- the original code returns `env.out` from `st1` in `f1` steps -/
  ran : runSteps env.setting env.plan.slice.code f1 (.running st1) = some (.returned env.out)

/-- The unrolled copy of iteration `k` starts with `.mov lp.counter (.imm (lp.lo + k))` at
`newSt.pc`. -/
private theorem head_mov_at {width : Nat} (plan : UnrollPlan width)
    {before body' rest' : List (Instr Nat)} {k : Nat}
    (hunr : plan.unrolled = before ++ (body' ++ rest'))
    (hBody : ∃ f', UnrollBody plan.slice.lp k f' body') :
    plan.newCode[plan.slice.pre.length + before.length]? =
      some (.mov plan.slice.lp.counter (.imm (plan.slice.lp.lo + k))) := by
  obtain ⟨_, hBody⟩ := hBody
  have hmid :=
    getElem?_mid (plan.slice.pre ++ before) (body' ++ rest') plan.slice.post (i := 0)
      (by
        rw [hBody.1]
        simp)
  rw [UnrollPlan.newCode,
    show
      plan.slice.pre ++ plan.unrolled ++ plan.slice.post =
        (plan.slice.pre ++ before) ++ (body' ++ rest') ++ plan.slice.post
      by
      rw [hunr]
      simp [List.append_assoc],
    show plan.slice.pre.length + before.length = (plan.slice.pre ++ before).length + 0 by simp,
    hmid,
    List.getElem?_append_left
      (by
        rw [hBody.1]
        simp),
    hBody.1]
  rfl

/-- Simulating the loop guard at the header either enters iteration `hs.k` or exits to `post`. -/
private theorem rel_sim_head {width : Nat} (env : SimEnv width) {fuel : Nat}
    (hs : HeadState env fuel) (ih : RunIH env fuel) :
    ∃ nf,
      runSteps env.setting env.plan.newCode nf (.running hs.newSt) = some (.returned env.out) := by
  let req : GuardReq env.plan.slice width :=
    ⟨env.setting, env.plan.slice.lp.lo + hs.k, hs.f1, hs.st1, env.out, hs.pc1, hs.nLt, hs.counter,
      hs.bound, hs.ran⟩
  have hUnr := hs.unrolledEq
  have hTail := hs.tail
  generalize hs.rest = r at hUnr hTail
  by_cases hk : hs.k < env.plan.slice.lp.hi - env.plan.slice.lp.lo
  · cases hTail with
    | done _ _ h => exact False.elim (Nat.not_le_of_gt hk h)
    | more _hlt hBody hRest =>
      rename_i f' body' rest'
      obtain ⟨f2, st2, enterOut⟩ :=
        runGuard_enter env.plan.slice env.plan.valid req
          (show env.plan.slice.lp.lo + hs.k < env.plan.slice.lp.hi by omega)
      have hmov :
        env.plan.newCode[hs.newSt.pc]? =
          some (.mov env.plan.slice.lp.counter (.imm (env.plan.slice.lp.lo + hs.k))) := by
        rw [hs.pc2]
        exact head_mov_at env.plan hUnr ⟨f', hBody⟩
      have hsn := Backend.step_mov env.setting hmov
      dsimp only [State.next, Operand.eval] at hsn
      have hAgree := agree_after_mov_counter hs.agree enterOut.agree
      rw [enterOut.counter] at hAgree
      let goal : RunGoal width := ⟨env.setting, env.plan.newCode, env.out⟩
      have hf2Lt : f2 < fuel := Nat.lt_trans enterOut.fuelLt hs.fuelLt
      exact
        runSteps_cons (goal := goal) hsn
          (ih f2 hf2Lt st2 _
            (Rel.iter
              ⟨st2, _, hs.k, hs.before, body', rest', f', 0, hk, by rw [hUnr, List.append_assoc],
                hBody, hRest, Nat.zero_le _, enterOut.pc, by simp [hs.pc2], hAgree,
                enterOut.counter, enterOut.bound⟩)
            enterOut.ran)
  · cases hTail with
    | done =>
      obtain ⟨f2, st2, exitOut⟩ :=
        runGuard_exit env.plan.slice env.plan.valid req
          (show ¬env.plan.slice.lp.lo + hs.k < env.plan.slice.lp.hi by omega)
      have hf2Lt : f2 < fuel := Nat.lt_trans exitOut.fuelLt hs.fuelLt
      exact
        ih f2 hf2Lt st2 hs.newSt
          (Rel.post st2 hs.newSt 0 exitOut.pc
            (by
              rw [hUnr]
              simp [hs.pc2])
            (agree_trans (agree_symm exitOut.agree) hs.agree))
          exitOut.ran
    | more h => exact False.elim (hk h)

/-- Outcome of resolving an internal loop-body jump target in both `plan.slice.code` and
`plan.newCode`. All fields are proofs. -/
private structure InnerJumpOut {width : Nat} (plan : UnrollPlan width) (st : IterState plan)
    (target oldPc tPc : Nat) : Prop where
  /-- `tPc` lies strictly inside `plan.slice.lp.body` -/
  ltBody : tPc < plan.slice.lp.body.length
  /-- `oldPc` equals the loop-body offset of `tPc` -/
  oldPcEq :
    oldPc =
      plan.slice.pre.length + plan.slice.lp.initInstrs.length + plan.slice.lp.guardInstrs.length +
        tPc
  /-- `st.f target` resolves to iteration `st.k`'s copy of `tPc` in `plan.newCode` -/
  newTarget :
    findLabel plan.newCode (st.f target) = some (plan.slice.pre.length + st.before.length + 1 + tPc)

/-- Resolving an internal loop-body jump target `target` in both `plan.slice.code` and
`plan.newCode` at iteration `st.k`. -/
private theorem iter_inner_jump {width : Nat} (plan : UnrollPlan width) (st : IterState plan)
    {target oldPc : Nat} (htmem : target ∈ labelsOf plan.slice.lp.body)
    (hfind : findLabel plan.slice.code target = some oldPc) :
    ∃ tPc, InnerJumpOut plan st target oldPc tPc := by
  have hnotpfx :
    target ∉
      labelsOf (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) := by
    have hsub :
      labelsOf plan.slice.code =
        labelsOf (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) ++
          labelsOf plan.slice.lp.body ++
          labelsOf (plan.slice.lp.stepInstrs ++ plan.slice.post) := by
      simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]
    have hnd := plan.valid.nodupOld
    rw [hsub, List.nodup_append] at hnd
    intro hm
    exact (List.nodup_append.mp hnd.1).2.2 _ hm _ htmem rfl
  have hfold := hfind
  rw [LoopSlice.code,
    show
      plan.slice.pre ++ plan.slice.lp.toInstrs ++ plan.slice.post =
        (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) ++
          (plan.slice.lp.body ++ (plan.slice.lp.stepInstrs ++ plan.slice.post))
      by simp [Loop.toInstrs, List.append_assoc],
    findLabel_append_notin hnotpfx, findLabel_append_mem htmem] at hfold
  obtain ⟨tPc, htPc, hpcOld⟩ := Option.map_eq_some_iff.mp hfold
  have htlt := (findLabel_mem_labelsOf htPc).2
  have hftmem : st.f target ∈ labelsOf st.body := by
    rw [st.bodyOk.1, labelsOf_cons]
    simp [Backend.labelOf, labelsOf_map_rename]
    exact ⟨target, htmem, rfl⟩
  have hfnot : st.f target ∉ labelsOf (plan.slice.pre ++ st.before) := by
    rw [labelsOf_append, List.mem_append]
    rintro (hm | hm)
    · exact
        (plan.fresh (st.f target)
              (by
                rw [st.unrolledEq]
                simp [labelsOf_append, hftmem])).1
          (by simp [LoopSlice.code, labelsOf_append, hm])
    · have hu := plan.nodupU
      rw [st.unrolledEq, labelsOf_append, labelsOf_append, List.nodup_append] at hu
      exact (List.nodup_append.mp hu.1).2.2 _ hm _ hftmem rfl
  have hfnew :
    findLabel plan.newCode (st.f target) =
      some (plan.slice.pre.length + st.before.length + 1 + tPc) := by
    rw [UnrollPlan.newCode,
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
  exact
    ⟨tPc, htlt, by
      rw [← hpcOld]
      simp [List.length_append, Nat.add_assoc], hfnew⟩

/-- Active iteration state strictly inside `plan.slice.lp.body` together with its returning trace.
This is a mix: `st` is data (with proofs inside), while `innerLt` and `ran` are proofs. -/
private structure IterStep {width : Nat} (env : SimEnv width) (fuel : Nat) where
  /-- current iteration state -/
  st : IterState env.plan
  /-- `st.innerPc` is strictly before the end of `lp.body` -/
  innerLt : st.innerPc < env.plan.slice.lp.body.length
  /-- the original code returns `env.out` from `st.oldSt` in `fuel` steps -/
  ran : runSteps env.setting env.plan.slice.code fuel (.running st.oldSt) = some (.returned env.out)

/-- Fetch the current loop-body instruction at `s.st.oldSt.pc` and its renamed copy at
`s.st.newSt.pc`. -/
private theorem iter_fetch {width : Nat} (plan : UnrollPlan width) (st : IterState plan)
    (hlt : st.innerPc < plan.slice.lp.body.length) :
    let oi := plan.slice.lp.body[st.innerPc]
    plan.slice.code[st.oldSt.pc]? = some oi ∧
      plan.newCode[st.newSt.pc]? = some (renameInstrLabels st.f oi) := by
  dsimp only
  constructor
  · have hmid :=
      getElem?_mid (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs)
        plan.slice.lp.body (plan.slice.lp.stepInstrs ++ plan.slice.post) hlt
    rw [LoopSlice.code,
      show
        plan.slice.pre ++ plan.slice.lp.toInstrs ++ plan.slice.post =
          (plan.slice.pre ++ plan.slice.lp.initInstrs ++ plan.slice.lp.guardInstrs) ++
            plan.slice.lp.body ++
            (plan.slice.lp.stepInstrs ++ plan.slice.post)
        by simp [Loop.toInstrs, List.append_assoc],
      st.oldPc]
    simpa [List.length_append, Nat.add_assoc, List.getElem?_eq_getElem hlt] using hmid
  · have hmid :=
      getElem?_mid (plan.slice.pre ++ st.before) st.body (st.rest ++ plan.slice.post) (i :=
        st.innerPc + 1)
        (by
          rw [st.bodyOk.1]
          simp
          omega)
    rw [st.bodyOk.1, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem hlt] at hmid
    rw [UnrollPlan.newCode,
      show
        plan.slice.pre ++ plan.unrolled ++ plan.slice.post =
          (plan.slice.pre ++ st.before) ++ st.body ++ (st.rest ++ plan.slice.post)
        by
        rw [st.unrolledEq]
        simp [List.append_assoc],
      st.newPc, st.bodyOk.1,
      show
        plan.slice.pre.length + st.before.length + 1 + st.innerPc =
          (plan.slice.pre ++ st.before).length + (st.innerPc + 1)
        by
        simp
        omega]
    exact hmid

/-- Stepping one instruction inside the loop body preserves the loop counter and bound register. -/
private theorem iter_step_preserves {width : Nat} (env : SimEnv width) {fuel : Nat}
    (s : IterStep env fuel) {oldSt' : State Nat width}
    (hstep : step env.setting env.plan.slice.code s.st.oldSt = some (.running oldSt')) :
    oldSt'.vals env.plan.slice.lp.counter = BitVec.ofNat width (env.plan.slice.lp.lo + s.st.k) ∧
      ∀ b,
        env.plan.slice.lp.bound = some b →
          oldSt'.vals b = BitVec.ofNat width env.plan.slice.lp.hi := by
  let oi := env.plan.slice.lp.body[s.st.innerPc]'(s.innerLt)
  have hoimem : oi ∈ env.plan.slice.lp.body := List.getElem_mem s.innerLt
  have hold := (iter_fetch env.plan s.st s.innerLt).1
  have hpres : ∀ x, x ∈ scratch env.plan.slice.lp → oldSt'.vals x = s.st.oldSt.vals x := fun x hx =>
    step_preserves_vals ⟨env.setting, env.plan.slice.code, s.st.oldSt, oldSt', oi, hold, hstep⟩
      (env.plan.valid.safe.bodyNoCall oi hoimem) fun r hr eq =>
      env.plan.valid.safe.bodyDefs oi hoimem r hr
        (by
          rw [eq]
          exact hx)
  exact
    ⟨(hpres env.plan.slice.lp.counter (by simp [scratch])).trans s.st.counter, fun b hbeq =>
      (hpres b (by simp [scratch, guardRegs, hbeq])).trans (s.st.bound b hbeq)⟩

/-- Data and evidence for a taken branch inside an unrolled loop body. This is a mix: `iter`,
`oldSt'`, and `target` are data, while `jump`, `stepped`, and `ran` are proofs. -/
private structure IterJump {width : Nat} (env : SimEnv width) (f0 : Nat) where
  /-- active iteration step before the branch -/
  iter : IterStep env (f0 + 1)
  /-- original state after taking the branch -/
  oldSt' : State Nat width
  /-- target label jumped to by the body instruction -/
  target : Nat
  /-- lockstep jump witness produced by `step_lockstep` -/
  jump :
    LockstepJump
      ⟨env.setting, env.plan.slice.code, env.plan.newCode, iter.st.f,
        env.plan.slice.lp.body[iter.st.innerPc]'(iter.innerLt), iter.st.oldSt, iter.st.newSt,
        guardRegs env.plan.slice.lp, .running oldSt'⟩
      oldSt' target
  /-- the original code stepped from `iter.st.oldSt` to `oldSt'` -/
  stepped : step env.setting env.plan.slice.code iter.st.oldSt = some (.running oldSt')
  /-- the remaining original execution from `oldSt'` returns `env.out` in `f0` steps -/
  ran : runSteps env.setting env.plan.slice.code f0 (.running oldSt') = some (.returned env.out)

/-- Taken-jump continuation for `rel_sim_iter_step`, handling both internal loop-body targets and
exits to surrounding code. -/
private theorem rel_sim_iter_jump {width : Nat} (env : SimEnv width) {f0 : Nat}
    (ij : IterJump env f0) (ih : RunIH env (f0 + 1)) :
    ∃ nf,
      runSteps env.setting env.plan.newCode nf (.running ij.iter.st.newSt) =
        some (.returned env.out) := by
  let oi := env.plan.slice.lp.body[ij.iter.st.innerPc]'(ij.iter.innerLt)
  have hoimem : oi ∈ env.plan.slice.lp.body := List.getElem_mem ij.iter.innerLt
  let goal : RunGoal width := ⟨env.setting, env.plan.newCode, env.out⟩
  obtain ⟨hc', hb'⟩ := iter_step_preserves env ij.iter ij.stepped
  by_cases htmem : ij.target ∈ labelsOf env.plan.slice.lp.body
  · obtain ⟨tPc, jOut⟩ := iter_inner_jump env.plan ij.iter.st htmem ij.jump.oldTarget
    let nextNew : State Nat width :=
      { ij.iter.st.newSt with pc := env.plan.slice.pre.length + ij.iter.st.before.length + 1 + tPc }
    exact
      runSteps_cons (goal := goal) (ij.jump.stepTarget _ jOut.newTarget)
        (ih f0 (Nat.lt_succ_self f0) ij.oldSt' nextNew
          (Rel.iter
            ⟨ij.oldSt', nextNew, ij.iter.st.k, ij.iter.st.before, ij.iter.st.body, ij.iter.st.rest,
              ij.iter.st.f, tPc, ij.iter.st.kLt, ij.iter.st.unrolledEq, ij.iter.st.bodyOk,
              ij.iter.st.restTail, Nat.le_of_lt jOut.ltBody, jOut.oldPcEq, rfl,
              ⟨ij.jump.agree.vals, ij.jump.agree.mem, ij.jump.agree.world, ij.jump.agree.cost,
                ij.jump.agree.calls⟩,
              hc', hb'⟩)
          ij.ran)
  · have hstepT := ij.jump.stepTarget
    dsimp only at hstepT
    rw [ij.iter.st.bodyOk.2.1 ij.target htmem] at hstepT
    obtain ⟨_, hsn, hrel⟩ :=
      outer_jump_rel env
        ⟨⟨env.plan.valid.safe.bodyJumps oi hoimem ij.target ij.jump.memTarget, htmem⟩,
          ij.jump.oldTarget, agree_mono (fun _ => List.mem_cons_of_mem _) ij.jump.agree, hstepT⟩
    exact runSteps_cons (goal := goal) hsn (ih f0 (Nat.lt_succ_self f0) ij.oldSt' _ hrel ij.ran)

/-- Simulating one instruction inside an unrolled loop body preserves returning `env.out`. -/
private theorem rel_sim_iter_step {width : Nat} (env : SimEnv width) {fuel : Nat}
    (s : IterStep env fuel) (ih : RunIH env fuel) :
    ∃ nf,
      runSteps env.setting env.plan.newCode nf (.running s.st.newSt) =
        some (.returned env.out) := by
  have hrun := s.ran
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f0 =>
    simp only [runSteps] at hrun
    let oi := env.plan.slice.lp.body[s.st.innerPc]'(s.innerLt)
    have hoimem : oi ∈ env.plan.slice.lp.body := List.getElem_mem s.innerLt
    obtain ⟨hold, hnew⟩ := iter_fetch env.plan s.st s.innerLt
    cases hstep : step env.setting env.plan.slice.code s.st.oldSt with
    | none =>
      rw [hstep] at hrun
      cases hrun
    | some cfg =>
      rw [hstep] at hrun
      let ctx : LockstepCtx width :=
        ⟨env.setting, env.plan.slice.code, env.plan.newCode, s.st.f, oi, s.st.oldSt, s.st.newSt,
          guardRegs env.plan.slice.lp, cfg⟩
      have hls :=
        step_lockstep ctx ⟨hold, hnew, hstep, env.plan.valid.safe.bodyUses oi hoimem, s.st.agree⟩
      let goal : RunGoal width := ⟨env.setting, env.plan.newCode, env.out⟩
      cases hls with
      | returned
        hret =>
        simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at hrun
        subst hrun
        exact
          ⟨1, by
            rw [runSteps, hret]
            rfl⟩
      | fall hf =>
        rename_i oldSt' newSt'
        obtain ⟨hc', hb'⟩ := iter_step_preserves env s hstep
        have hpc1' :
          oldSt'.pc =
            env.plan.slice.pre.length + env.plan.slice.lp.initInstrs.length +
              env.plan.slice.lp.guardInstrs.length +
              (s.st.innerPc + 1) := by
          rw [hf.oldPc, s.st.oldPc]
          omega
        have hpc2' :
          newSt'.pc = env.plan.slice.pre.length + s.st.before.length + 1 + (s.st.innerPc + 1) := by
          rw [hf.newPc, s.st.newPc]
          omega
        exact
          runSteps_cons (goal := goal) hf.stepped
            (ih f0 (Nat.lt_succ_self f0) oldSt' newSt'
              (Rel.iter
                ⟨oldSt', newSt', s.st.k, s.st.before, s.st.body, s.st.rest, s.st.f,
                  s.st.innerPc + 1, s.st.kLt, s.st.unrolledEq, s.st.bodyOk, s.st.restTail,
                  Nat.succ_le_of_lt s.innerLt, hpc1', hpc2', hf.agree, hc', hb'⟩)
              hrun)
      | jumped hj => exact rel_sim_iter_jump env ⟨s, _, _, hj, hstep, hrun⟩ ih

/-- State pair positioned at offset `d` in `env.plan.slice.post` together with its returning trace.
This is a mix: `d`, `oldSt`, and `newSt` are data, while the remaining fields are proofs. -/
private structure PostStep {width : Nat} (env : SimEnv width) (fuel : Nat) where
  /-- offset inside `env.plan.slice.post` -/
  d : Nat
  /-- original state positioned in `post` -/
  oldSt : State Nat width
  /-- unrolled state positioned in `post` -/
  newSt : State Nat width
  /-- `oldSt.pc` equals the `post` offset in the original code -/
  pc1 : oldSt.pc = env.plan.slice.pre.length + env.plan.slice.lp.toInstrs.length + d
  /-- `newSt.pc` equals the `post` offset in the unrolled code -/
  pc2 : newSt.pc = env.plan.slice.pre.length + env.plan.unrolled.length + d
  /-- `oldSt` and `newSt` agree outside `scratch` -/
  agree : Agree width (scratch env.plan.slice.lp) oldSt newSt
  /-- the original code returns `env.out` from `oldSt` in `fuel` steps -/
  ran : runSteps env.setting env.plan.slice.code fuel (.running oldSt) = some (.returned env.out)

/-- Stepping from a `Rel.post` state either executes a matching suffix instruction or fails cleanly
past the end of `post`. -/
private theorem rel_sim_post {width : Nat} (env : SimEnv width) {fuel : Nat}
    (ps : PostStep env fuel) (ih : RunIH env fuel) :
    ∃ nf,
      runSteps env.setting env.plan.newCode nf (.running ps.newSt) = some (.returned env.out) := by
  by_cases hd : ps.d < env.plan.slice.post.length
  · obtain ⟨oi, hoi⟩ : ∃ oi, env.plan.slice.post[ps.d]? = some oi :=
      ⟨env.plan.slice.post[ps.d], List.getElem?_eq_getElem hd⟩
    exact
      step_outer env
        ⟨oi, ps.oldSt, ps.newSt,
          List.mem_append_right env.plan.slice.pre (List.mem_of_getElem? hoi), by
          rw [LoopSlice.code, ps.pc1, List.getElem?_append_right (by simp [List.length_append])]
          simpa [List.length_append] using hoi, by
          rw [UnrollPlan.newCode, ps.pc2, List.getElem?_append_right (by simp [List.length_append])]
          simpa [List.length_append] using hoi, ps.agree, ps.ran, fun a b haPc hbPc ha' =>
          Rel.post a b (ps.d + 1)
            (by
              have := ps.pc1
              omega)
            (by
              have := ps.pc2
              omega)
            ha'⟩
        ih
  · have hnone : env.plan.slice.code[ps.oldSt.pc]? = none := by
      rw [LoopSlice.code, ps.pc1, List.getElem?_append_right (by simp [List.length_append])]
      exact
        List.getElem?_eq_none
          (by
            simp [List.length_append]
            omega)
    have hrun := ps.ran
    cases fuel with
    | zero => simp [runSteps] at hrun
    | succ f => simp [runSteps, Backend.step_none env.setting hnone] at hrun

/-- Whole-loop forward simulation: every returning run from `Rel`-related states returns the same
value and cost in `env.plan.newCode`. -/
private theorem rel_sim {width : Nat} (env : SimEnv width)
    (hTail :
      UnrollTail env.plan.slice.lp 0 (env.plan.slice.lp.hi - env.plan.slice.lp.lo)
        env.plan.unrolled)
    (fuel : Nat) :
    ∀ oldSt newSt,
      Rel env.plan oldSt newSt →
        runSteps env.setting env.plan.slice.code fuel (.running oldSt) = some (.returned env.out) →
        ∃ nf,
          runSteps env.setting env.plan.newCode nf (.running newSt) = some (.returned env.out) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro oldSt newSt hrel hrun
    have ih' : RunIH env fuel := fun f' hf' a b hr => ih f' hf' a b hr
    cases hrel with
    | pre _ _ hlt hpc
      ha =>
      obtain ⟨oi, hoi⟩ : ∃ oi, env.plan.slice.pre[oldSt.pc]? = some oi :=
        ⟨env.plan.slice.pre[oldSt.pc], List.getElem?_eq_getElem hlt⟩
      refine
        step_outer env
          ⟨oi, oldSt, newSt, List.mem_append_left env.plan.slice.post (List.mem_of_getElem? hoi), by
            rw [LoopSlice.code, List.append_assoc, List.getElem?_append_left hlt, hoi], by
            rw [UnrollPlan.newCode, hpc, List.append_assoc, List.getElem?_append_left hlt, hoi], ha,
            hrun, fun a b _ _ ha' => ?_⟩
          ih'
      by_cases hlt' : a.pc < env.plan.slice.pre.length
      · exact Rel.pre a b hlt' (by omega) ha'
      · exact Rel.enter a b (by omega) (by omega) ha'
    | post _ _ d hpc1 hpc2 ha => exact rel_sim_post env ⟨d, oldSt, newSt, hpc1, hpc2, ha, hrun⟩ ih'
    | enter _ _ hpc1 hpc2
      ha =>
      obtain ⟨f1, st1, initOut⟩ :=
        runInit env.plan.slice env.plan.valid.safe ⟨env.setting, fuel, oldSt, env.out, hpc1, hrun⟩
      exact
        rel_sim_head env
          ⟨f1, 0, st1, newSt, [], env.plan.unrolled, rfl, hTail, initOut.pc, by simpa using hpc2,
            agree_trans (agree_symm initOut.agree) ha, by simpa using env.plan.valid.safe.loLt,
            initOut.counter, initOut.bound, initOut.fuelLt, initOut.ran⟩
          ih'
    | iter st =>
      by_cases hlt : st.innerPc < env.plan.slice.lp.body.length
      · exact rel_sim_iter_step env ⟨st, hlt, hrun⟩ ih'
      · have hlen : st.innerPc = env.plan.slice.lp.body.length := by
          have := st.innerLe
          omega
        obtain ⟨f1, st1, stepOut⟩ :=
          runStepToHead env.plan.slice env.plan.valid
            ⟨env.setting, st.k, fuel, st.oldSt, env.out, by rw [st.oldPc, hlen], st.counter, hrun⟩
        exact
          rel_sim_head env
            ⟨f1, st.k + 1, st1, st.newSt, st.before ++ st.body, st.rest, by
              rw [st.unrolledEq, List.append_assoc], st.restTail, stepOut.pc, by
              rw [st.newPc, hlen, st.bodyOk.1]
              simp [List.length_append]
              omega,
              agree_trans (agree_symm stepOut.agree)
                (agree_mono (fun _ => List.mem_cons_of_mem _) st.agree),
              by
              have := env.plan.valid.safe.hiLt
              have := st.kLt
              omega, stepOut.counter, fun b hbeq => (stepOut.bound b hbeq).trans (st.bound b hbeq),
              stepOut.fuelLt, stepOut.ran⟩
            ih'

/-- Replacing one safe loop slice by its validated unrolling keeps every return and cost. -/
private theorem replaceLoop_keeps {width : Nat} (plan : UnrollPlan width) (fn : Fn Nat)
    (hTail : UnrollTail plan.slice.lp 0 (plan.slice.lp.hi - plan.slice.lp.lo) plan.unrolled) :
    Opt.Keeps width (Opt.withCode fn plan.slice.code) (Opt.withCode fn plan.newCode) := by
  refine Backend.keeps_of_runSteps fun setting st0 steps out hpc0 hrun => ?_
  have hrefl : Agree width (scratch plan.slice.lp) st0 st0 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hrel0 : Rel plan st0 st0 := by
    cases hpre : plan.slice.pre with
    | nil => exact Rel.enter st0 st0 (by simp [hpre, hpc0]) (by simp [hpre, hpc0]) hrefl
    | cons _ _ => exact Rel.pre st0 st0 (by simp [hpre, hpc0]) rfl hrefl
  exact rel_sim ⟨plan, setting, out⟩ hTail steps st0 st0 hrel0 hrun

/-- Splicing a duplicate-free fresh list `d` in place of `b` preserves `Nodup`. -/
private theorem nodup_splice {α : Type} {a b c d : List α} (hOld : (a ++ b ++ c).Nodup)
    (hD : d.Nodup) (hFresh : ∀ x ∈ d, x ∉ a ++ b ++ c) : (a ++ d ++ c).Nodup := by
  simp only [List.nodup_append] at hOld ⊢
  refine ⟨⟨hOld.1.1, hD, fun x hxa y hxd heq => hFresh y hxd (by simp [← heq, hxa])⟩, hOld.2.1, ?_⟩
  intro x hxad y hxc heq
  subst heq
  rcases List.mem_append.mp hxad with hxa | hxd
  · exact hOld.2.2 x (List.mem_append_left b hxa) x hxc rfl
  · exact hFresh x hxd (by simp [hxc])

/-- Static preconditions on a loop slice `s` before calling `checkLoopStep_sound`. All fields are
proofs. -/
private structure SliceCheckOk (s : LoopSlice) : Prop where
  /-- `s.post` begins with `.label s.lp.lExit` -/
  hasExit : ∃ tail, s.post = .label s.lp.lExit :: tail
  /-- labels in `s.code` are unique -/
  nodupOld : (labelsOf s.code).Nodup

/-- Accepting one loop replacement via `checkLoopStep` preserves returns and label uniqueness. -/
private theorem checkLoopStep_sound {width : Nat} {fn : Fn Nat} {s : LoopSlice}
    {unrolled : List (Instr Nat)} (hok : SliceCheckOk s)
    (h : checkLoopStep width s.pre s.lp s.post unrolled = .ok ()) :
    Opt.Keeps width (Opt.withCode fn s.code) (Opt.withCode fn (s.pre ++ unrolled ++ s.post)) ∧
      (labelsOf (s.pre ++ unrolled ++ s.post)).Nodup := by
  unfold checkLoopStep at h
  dsimp only at h
  iterate 3 (split at h <;> try contradiction)
  rename_i hsafe hnodupU hfresh
  let plan : UnrollPlan width :=
    ⟨s, unrolled, ⟨hok.nodupOld, loopSafeOk_sound hsafe, hok.hasExit⟩, hnodupU, hfresh⟩
  refine ⟨replaceLoop_keeps plan fn (checkUnrollTail_sound h), ?_⟩
  have hNodupOld := hok.nodupOld
  simp only [LoopSlice.code, labelsOf_append] at hNodupOld ⊢
  exact
    nodup_splice hNodupOld hnodupU fun x hx hm =>
      (hfresh x hx).1 (by simpa [LoopSlice.code, labelsOf_append] using hm)

/-- Inductive soundness of `checkFrom` scanning `oldRest` against `newRest` after prefix `done`. -/
private theorem checkFrom_keeps {width : Nat} {fn : Fn Nat} (done : List (Instr Nat)) :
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
        checkLoopStep_sound (fn := fn) (s := ⟨done, lp, post⟩) ⟨hPost, hNodup'⟩ ok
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

module

import Millipede.Backend.Pipeline.Pad
public import Millipede.Backend.Pipeline.UnrollCore

/-!
# Loop unrolling: lockstep execution and guard traces

`UnrollStep` provides label-renaming and `findLabel` lemmas, the state-agreement invariant
`Agree`, single-step lockstep simulation `step_lockstep`, and bounded trace lemmas (`runInit`,
`runStepToHead`, `runGuard_enter`, `runGuard_exit`) for a constant-bound loop.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin

/-! ## Labels and lookup lemmas -/

/-- The empty instruction list defines no labels. -/
public theorem labelsOf_nil : labelsOf [] = [] :=
  rfl

/-- Prepending an instruction adds its label, if any, to `labelsOf`. -/
public theorem labelsOf_cons (i : Instr Nat) (xs : List (Instr Nat)) :
    labelsOf (i :: xs) =
      match Backend.labelOf i with
      | some l => l :: labelsOf xs
      | none => labelsOf xs := by
  cases h : Backend.labelOf i <;> simp [labelsOf, h]

/-- `labelsOf` distributes over list concatenation. -/
public theorem labelsOf_append (xs ys : List (Instr Nat)) :
    labelsOf (xs ++ ys) = labelsOf xs ++ labelsOf ys :=
  List.filterMap_append

/-- Label renaming commutes with `Backend.labelOf`. -/
private theorem labelOf_rename (f : Nat → Nat) (i : Instr Nat) :
    Backend.labelOf (renameInstrLabels f i) = (Backend.labelOf i).map f := by cases i <;> rfl

/-- Renaming every instruction maps `f` across `labelsOf`. -/
public theorem labelsOf_map_rename (f : Nat → Nat) (xs : List (Instr Nat)) :
    labelsOf (xs.map (renameInstrLabels f)) = (labelsOf xs).map f := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, labelsOf_cons, labelsOf_cons, labelOf_rename]
    cases Backend.labelOf i <;> simp [ih]

/-- Loop initialization instructions define no labels. -/
private theorem labelsOf_init (lp : Loop) : labelsOf lp.initInstrs = [] := by
  cases h : lp.bound <;> simp [Loop.initInstrs, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

/-- Loop guard instructions define exactly `loopLabels lp`. -/
private theorem labelsOf_guard (lp : Loop) : labelsOf lp.guardInstrs = loopLabels lp := by
  cases h : lp.lAfter <;>
    simp [Loop.guardInstrs, loopLabels, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

/-- Loop step instructions define no labels. -/
private theorem labelsOf_step (lp : Loop) : labelsOf lp.stepInstrs = [] :=
  rfl

/-- The labels defined in `lp.toInstrs` are the guard labels followed by the body labels. -/
public theorem labelsOf_toInstrs (lp : Loop) :
    labelsOf lp.toInstrs = loopLabels lp ++ labelsOf lp.body := by
  simp [Loop.toInstrs, labelsOf_append, labelsOf_init, labelsOf_guard, labelsOf_step]

/-- Indexing into the middle segment of a three-part concatenation reads directly from `ys`. -/
public theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

/-- Every label appearing in `labelsOf xs` is found by `findLabel xs`. -/
private theorem findLabel_isSome_of_mem {xs : List (Instr Nat)} {l : Nat} (h : l ∈ labelsOf xs) :
    (findLabel xs l).isSome := by
  induction xs with
  | nil => simp [labelsOf] at h
  | cons i rest ih =>
    rw [labelsOf_cons] at h
    rw [Backend.findLabel_cons]
    cases hi : Backend.labelOf i <;> rw [hi] at h
    · simp [ih h]
    · rcases List.mem_cons.mp h with rfl | hr
      · simp
      · split <;> simp [ih hr]

/-- Label lookup across an appended instruction list checks the prefix first and offsets the
suffix. -/
private theorem findLabel_append (xs ys : List (Instr Nat)) (l : Nat) :
    findLabel (xs ++ ys) l = (findLabel xs l).or ((findLabel ys l).map (xs.length + ·)) := by
  induction xs with
  | nil => simp [findLabel]
  | cons i rest
    ih =>
    rw [List.cons_append, Backend.findLabel_cons, Backend.findLabel_cons]
    split
    · rfl
    · rw [ih]
      cases findLabel rest l <;> cases findLabel ys l <;> simp [Nat.add_assoc, Nat.add_comm 1]

/-- Any label found by `findLabel xs` appears in `labelsOf xs` at a valid index. -/
public theorem findLabel_mem_labelsOf {xs : List (Instr Nat)} {l pc : Nat}
    (h : findLabel xs l = some pc) : l ∈ labelsOf xs ∧ pc < xs.length :=
  let hg := Backend.findLabel_get h
  ⟨List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hg, rfl⟩,
    (List.getElem?_eq_some_iff.mp hg).1⟩

/-- Looking up a label present in `xs` within `xs ++ ys` returns the result from `xs`. -/
public theorem findLabel_append_mem {xs ys : List (Instr Nat)} {l : Nat} (h : l ∈ labelsOf xs) :
    findLabel (xs ++ ys) l = findLabel xs l := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (findLabel_isSome_of_mem h)
  rw [findLabel_append, hp]
  rfl

/-- Looking up a label absent from `xs` within `xs ++ ys` offsets the result from `ys`. -/
public theorem findLabel_append_notin {xs ys : List (Instr Nat)} {l : Nat} (h : l ∉ labelsOf xs) :
    findLabel (xs ++ ys) l = (findLabel ys l).map (xs.length + ·) := by
  have hn : findLabel xs l = none := by
    cases hf : findLabel xs l with
    | none => rfl
    | some _ => exact False.elim (h (findLabel_mem_labelsOf hf).1)
  rw [findLabel_append, hn]
  rfl

/-- An injective label renaming preserves the position of every label in `body`. -/
public theorem findLabel_rename_mem {f : Nat → Nat} {body : List (Instr Nat)}
    (hInj : ((labelsOf body).map f).Nodup) {l : Nat} (hl : l ∈ labelsOf body) :
    findLabel (body.map (renameInstrLabels f)) (f l) = findLabel body l := by
  induction body with
  | nil => simp [labelsOf] at hl
  | cons i rest
    ih =>
    rw [List.map_cons, Backend.findLabel_cons, Backend.findLabel_cons, labelOf_rename]
    cases hi : Backend.labelOf i with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      rw [ih (by simpa [labelsOf_cons, hi] using hInj) (by simpa [labelsOf_cons, hi] using hl)]
    | some
      a =>
      simp only [labelsOf_cons, hi, List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons,
        Option.map_some, Option.some.injEq] at hInj hl ⊢
      rcases hl with rfl | hl
      · simp
      · have hne1 : f a ≠ f l := fun eq => hInj.1 ⟨l, hl, eq.symm⟩
        have hne2 : a ≠ l := fun eq => hne1 (congrArg f eq)
        simp [hne1, hne2, ih hInj.2 hl]

/-! ## State agreement and lockstep execution -/

/-- Two states agree on memory, world, cost, call count, and all locations outside `mask`. All
fields are proofs. -/
public structure Agree (width : Nat) (mask : List Nat) (s₁ s₂ : State Nat width) : Prop where
  /-- valuations match on every slot outside `mask` -/
  vals : ∀ x, x ∉ mask → s₁.vals x = s₂.vals x
  /-- memory contents match -/
  mem : s₁.mem = s₂.mem
  /-- external world state matches -/
  world : s₁.world = s₂.world
  /-- accumulated tick cost matches -/
  cost : s₁.cost = s₂.cost
  /-- recorded call count matches -/
  calls : s₁.calls = s₂.calls

/-- Enlarging the ignored slot mask preserves `Agree`. -/
public theorem agree_mono {width : Nat} {m₁ m₂ : List Nat} {s₁ s₂ : State Nat width}
    (sub : ∀ x, x ∈ m₁ → x ∈ m₂) (h : Agree width m₁ s₁ s₂) : Agree width m₂ s₁ s₂ :=
  ⟨fun x hx => h.vals x fun hx1 => hx (sub x hx1), h.mem, h.world, h.cost, h.calls⟩

/-- `Agree` is transitive for a fixed mask. -/
public theorem agree_trans {width : Nat} {mask : List Nat} {a b c : State Nat width}
    (h1 : Agree width mask a b) (h2 : Agree width mask b c) : Agree width mask a c :=
  ⟨fun x hx => (h1.vals x hx).trans (h2.vals x hx), h1.mem.trans h2.mem, h1.world.trans h2.world,
    h1.cost.trans h2.cost, h1.calls.trans h2.calls⟩

/-- `Agree` is symmetric for a fixed mask. -/
public theorem agree_symm {width : Nat} {mask : List Nat} {a b : State Nat width}
    (h : Agree width mask a b) : Agree width mask b a :=
  ⟨fun x hx => (h.vals x hx).symm, h.mem.symm, h.world.symm, h.cost.symm, h.calls.symm⟩

/-- Stepping a non-call instruction preserves every slot not defined by that instruction. -/
public theorem step_preserves_vals {width : Nat} (run : Opt.StepRun width) {x : Nat}
    (hnocall :
      match run.instr with
      | .call _ _ _ _ => False
      | _ => True)
    (hndef : ∀ r ∈ Backend.defsOf run.instr, r ≠ x) : run.next.vals x = run.state.vals x :=
  Opt.step_noncall_vals run
    (fun sym args dsts cCall eq => by
      rw [eq] at hnocall
      exact hnocall)
    fun hx => hndef x hx rfl

/-- Data describing one instruction executed in lockstep across `oldCode` and `newCode`. All
fields are data. -/
public structure LockstepCtx (width : Nat) where
  /-- execution setting shared by both runs -/
  setting : Setting Nat width
  /-- original instruction list -/
  oldCode : List (Instr Nat)
  /-- unrolled instruction list -/
  newCode : List (Instr Nat)
  /-- label renaming applied to `oi` in `newCode` -/
  f : Nat → Nat
  /-- source instruction at `oldSt.pc` -/
  oi : Instr Nat
  /-- original state before the step -/
  oldSt : State Nat width
  /-- unrolled state before the step -/
  newSt : State Nat width
  /-- slots excluded from state agreement -/
  mask : List Nat
  /-- result of stepping `oldCode` from `oldSt` -/
  cfg : Config Nat width

/-- Preconditions for single-step lockstep execution on `c`. All fields are proofs. -/
public structure LockstepPre {width : Nat} (c : LockstepCtx width) : Prop where
  /-- `c.oi` sits at `c.oldSt.pc` in `c.oldCode` -/
  atOld : c.oldCode[c.oldSt.pc]? = some c.oi
  /-- the renamed instruction sits at `c.newSt.pc` in `c.newCode` -/
  atNew : c.newCode[c.newSt.pc]? = some (renameInstrLabels c.f c.oi)
  /-- stepping `c.oldCode` from `c.oldSt` yields `c.cfg` -/
  stepped : step c.setting c.oldCode c.oldSt = some c.cfg
  /-- `c.oi` reads no slot in `c.mask` -/
  uses : ∀ r ∈ Backend.usesOf c.oi, r ∉ c.mask
  /-- `c.oldSt` and `c.newSt` agree outside `c.mask` -/
  agree : Agree width c.mask c.oldSt c.newSt

/-- Fallthrough outcome of a lockstep instruction step. All fields are proofs. -/
public structure LockstepFall {width : Nat} (c : LockstepCtx width)
    (oldSt' newSt' : State Nat width) : Prop where
  /-- the original program counter advances by one -/
  oldPc : oldSt'.pc = c.oldSt.pc + 1
  /-- the unrolled code steps to `newSt'` -/
  stepped : step c.setting c.newCode c.newSt = some (.running newSt')
  /-- the unrolled program counter advances by one -/
  newPc : newSt'.pc = c.newSt.pc + 1
  /-- the resulting states still agree outside `c.mask` -/
  agree : Agree width c.mask oldSt' newSt'

/-- Taken-branch outcome of a lockstep instruction step. All fields are proofs. -/
public structure LockstepJump {width : Nat} (c : LockstepCtx width) (oldSt' : State Nat width)
    (target : Nat) : Prop where
  /-- `target` is a jump target of `c.oi` -/
  memTarget : target ∈ jumpTargetsInstr c.oi
  /-- `target` resolves to `oldSt'.pc` in `c.oldCode` -/
  oldTarget : findLabel c.oldCode target = some oldSt'.pc
  /-- `oldSt'` agrees with `c.newSt` outside `c.mask` -/
  agree : Agree width c.mask oldSt' c.newSt
  /-- resolving `c.f target` in `c.newCode` gives the matching jump step -/
  stepTarget :
    ∀ npc,
      findLabel c.newCode (c.f target) = some npc →
        step c.setting c.newCode c.newSt = some (.running { c.newSt with pc := npc })

/-- Outcome of one lockstep instruction step for `c`. -/
public inductive LockstepOut {width : Nat} (c : LockstepCtx width) : Config Nat width → Prop where
  /-- both codes return the same result -/
  |
  returned {out : Returned width} :
    step c.setting c.newCode c.newSt = some (.returned out) → LockstepOut c (.returned out)
  /-- both codes fall through by one instruction -/
  |
  fall {oldSt' newSt' : State Nat width} :
    LockstepFall c oldSt' newSt' → LockstepOut c (.running oldSt')
  /-- both codes take the matching branch target -/
  |
  jumped {oldSt' : State Nat width} {target : Nat} :
    LockstepJump c oldSt' target → LockstepOut c (.running oldSt')

/-- Hypotheses for a branch instruction handled by `step_lockstep_branch`. This is a mix: `target`
is data, while the remaining fields are proofs. -/
private structure LockstepBranch {width : Nat} (c : LockstepCtx width) (P : Prop)
    [Decidable P] where
  /-- branch target label -/
  target : Nat
  /-- `target` belongs to `jumpTargetsInstr c.oi` -/
  memTarget : target ∈ jumpTargetsInstr c.oi
  /-- the original step branches on `P` to `target` -/
  oldBranch :
    (if P then c.oldSt.jump c.oldCode target else some (c.oldSt.next c.oldSt.vals)) = some c.cfg
  /-- the unrolled step branches on the same `P` to `c.f target` -/
  newBranch :
    step c.setting c.newCode c.newSt =
      (if P then c.newSt.jump c.newCode (c.f target) else some (c.newSt.next c.newSt.vals))

/-- Shared branch-step helper for `step_lockstep`. -/
private theorem step_lockstep_branch {width : Nat} {c : LockstepCtx width} (pre : LockstepPre c)
    {P : Prop} [Decidable P] (br : LockstepBranch c P) : LockstepOut c c.cfg := by
  have ho := br.oldBranch
  have hn := br.newBranch
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at ho hn
    obtain ⟨_, hfind, hcfg⟩ := Option.map_eq_some_iff.mp ho
    rw [← hcfg]
    exact
      .jumped
        ⟨br.memTarget, hfind,
          ⟨pre.agree.vals, pre.agree.mem, pre.agree.world, pre.agree.cost, pre.agree.calls⟩,
          fun _ hfn => by
          rw [hn]
          simp [State.jump, hfn]⟩
  · simp only [hP, ↓reduceIte] at ho hn
    rw [← Option.some.inj ho]
    exact
      .fall
        ⟨rfl, hn, rfl,
          ⟨pre.agree.vals, pre.agree.mem, pre.agree.world, pre.agree.cost, pre.agree.calls⟩⟩

/-- Stepping any non-jump instruction advances `pc` by one. -/
private theorem step_nonJump_of {width : Nat} (run : Opt.StepRun width)
    (hnotJmp :
      match run.instr with
      | .jmp _ | .jnz _ _ | .jcmp .. => False
      | _ => True) :
    run.next.pc = run.state.pc + 1 := by
  have hi := run.atPc
  cases hI : run.instr <;> rw [hI] at hi hnotJmp <;>
    first
    | exact False.elim hnotJmp
    | exact Backend.step_nonJump_pc run.setting hi trivial run.stepped

/-- Non-branch step helper for `step_lockstep`, delegating to `Backend.step_renamed`. -/
private theorem step_lockstep_nonBranch {width : Nat} (c : LockstepCtx width) (pre : LockstepPre c)
    (hnotJmp :
      match c.oi with
      | .jmp _ | .jnz _ _ | .jcmp .. => False
      | _ => True) :
    LockstepOut c c.cfg := by
  let newSt' : State Nat width :=
    ⟨c.newSt.pc, c.newSt.vals, c.oldSt.mem, c.oldSt.world, c.oldSt.cost, c.oldSt.calls⟩
  have hnewSt' : newSt' = c.newSt := by
    cases hS : c.newSt
    have hm := pre.agree.mem
    have hw := pre.agree.world
    have hc := pre.agree.cost
    have hca := pre.agree.calls
    rw [hS] at hm hw hc hca
    simp only [newSt', hS, State.mk.injEq, true_and]
    exact ⟨hm, hw, hc, hca⟩
  have hrenamed : Backend.RenamedInstr c.f c.oldCode c.newCode c.oldSt newSt' c.oi :=
    ⟨pre.atOld, by simpa [hnewSt', renameInstrLabels] using pre.atNew, rfl, fun x hx =>
      (pre.agree.vals x (pre.uses x hx)).symm, fun _ _ h => by
      cases hI : c.oi <;> rw [hI] at hnotJmp h <;> cases hnotJmp <;> cases h⟩
  obtain ⟨cfg', hstep', alike⟩ :=
    Backend.step_renamed c.f ⟨c.setting, c.oldCode, c.newCode, c.oldSt, newSt', c.oi⟩ hrenamed
      pre.stepped
  rw [hnewSt'] at hstep'
  cases hC : c.cfg with
  | returned out =>
    rw [hC] at alike
    cases cfg' <;> cases alike <;> exact .returned hstep'
  | running s' =>
    rw [hC] at alike
    cases cfg' with
    | returned _ => cases alike
    | running n' =>
      obtain ⟨hrest, hagree', _⟩ := alike
      have hStepRun : step c.setting c.oldCode c.oldSt = some (.running s') := by
        rw [← hC]
        exact pre.stepped
      have hs : s'.pc = c.oldSt.pc + 1 :=
        step_nonJump_of ⟨c.setting, c.oldCode, c.oldSt, s', c.oi, pre.atOld, hStepRun⟩ hnotJmp
      have hn : n'.pc = c.newSt.pc + 1 :=
        step_nonJump_of
          ⟨c.setting, c.newCode, c.newSt, n', renameInstrLabels c.f c.oi, pre.atNew, hstep'⟩
          (by
            dsimp only
            cases hI : c.oi <;> rw [hI] at hnotJmp <;>
              first
              | exact False.elim hnotJmp
              | exact trivial)
      exact
        .fall
          ⟨hs, hstep', hn, fun x hx => (hagree' x (.inl (pre.agree.vals x hx).symm)).symm, by
            rw [hrest], by rw [hrest], by rw [hrest], by rw [hrest]⟩

/-- Lockstep execution of one instruction `c.oi` in `c.oldCode` and `renameInstrLabels c.f c.oi` in
`c.newCode` under `Agree width c.mask`. -/
public theorem step_lockstep {width : Nat} (c : LockstepCtx width) (pre : LockstepPre c) :
    LockstepOut c c.cfg := by
  have ev :
    ∀ op,
      (∀ r ∈ Backend.operandLocs op, r ∉ c.mask) →
        Operand.eval c.oldSt.vals op = Operand.eval c.newSt.vals op :=
    fun _ hsub => Backend.Operand.eval_agree fun x hx => pre.agree.vals x (hsub x hx)
  cases hI : c.oi with
  | jmp l =>
    have hstep := pre.stepped
    have hat : c.oldCode[c.oldSt.pc]? = some (.jmp l) := by
      rw [← hI]
      exact pre.atOld
    rw [Backend.step_jmp c.setting hat] at hstep
    exact
      step_lockstep_branch pre (P := True)
        ⟨l, by simp [hI, jumpTargetsInstr], by simpa using hstep, by
          simp [Backend.step_jmp c.setting
                (by simpa [hI, renameInstrLabels, Backend.mapInstrLabels] using pre.atNew)]⟩
  | jnz cond l =>
    have hstep := pre.stepped
    have hat : c.oldCode[c.oldSt.pc]? = some (.jnz cond l) := by
      rw [← hI]
      exact pre.atOld
    rw [Backend.step_jnz c.setting hat] at hstep
    exact
      step_lockstep_branch pre
        ⟨l, by simp [hI, jumpTargetsInstr], hstep, by
          rw [Backend.step_jnz c.setting
              (by simpa [hI, renameInstrLabels, Backend.mapInstrLabels] using pre.atNew),
            ev cond (by simpa [hI, Backend.usesOf] using pre.uses)]⟩
  | jcmp cmp lhs rhs l =>
    have hstep := pre.stepped
    have hat : c.oldCode[c.oldSt.pc]? = some (.jcmp cmp lhs rhs l) := by
      rw [← hI]
      exact pre.atOld
    rw [Backend.step_jcmp c.setting hat] at hstep
    have huses := pre.uses
    simp only [hI, Backend.usesOf, List.mem_append] at huses
    exact
      step_lockstep_branch pre
        ⟨l, by simp [hI, jumpTargetsInstr], hstep, by
          rw [Backend.step_jcmp c.setting
              (by simpa [hI, renameInstrLabels, Backend.mapInstrLabels] using pre.atNew),
            ev lhs fun _ h => huses _ (.inl h), ev rhs fun _ h => huses _ (.inr h)]⟩
  | _ =>
    refine step_lockstep_nonBranch c pre ?_
    rw [hI]
    exact trivial

/-! ## Loop execution lemmas -/

/-- Execution target shared across bounded `runSteps` helpers. All fields are data. -/
public structure RunGoal (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- instruction list being executed -/
  code : List (Instr Nat)
  /-- expected returned value and cost -/
  out : Returned width

/-- Peeling one running step off a returning `runSteps` trace strictly reduces fuel. -/
private theorem runSteps_step {width : Nat} {goal : RunGoal width} {fuel : Nat}
    {st st' : State Nat width} (hstep : step goal.setting goal.code st = some (.running st'))
    (hrun : runSteps goal.setting goal.code fuel (.running st) = some (.returned goal.out)) :
    ∃ fuel',
      fuel' < fuel ∧
        runSteps goal.setting goal.code fuel' (.running st') = some (.returned goal.out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f =>
    simp only [runSteps, hstep] at hrun
    exact ⟨f, Nat.lt_succ_self f, hrun⟩

/-- Prepending one step to a returning `runSteps` trace produces a returning trace from `st`. -/
public theorem runSteps_cons {width : Nat} {goal : RunGoal width} {st : State Nat width}
    {cfg : Config Nat width} (hstep : step goal.setting goal.code st = some cfg)
    (hrest : ∃ fuel, runSteps goal.setting goal.code fuel cfg = some (.returned goal.out)) :
    ∃ fuel', runSteps goal.setting goal.code fuel' (.running st) = some (.returned goal.out) := by
  obtain ⟨fuel, h⟩ := hrest
  exact ⟨fuel + 1, by simp [runSteps, hstep, h]⟩

/-- In a duplicate-free concatenation `a ++ b ++ c`, no element of `b` occurs in `a`. -/
private theorem not_mem_prefix_of_nodup {α : Type} {a b c : List α} {x : α}
    (hnd : (a ++ b ++ c).Nodup) (hx : x ∈ b) : x ∉ a := by
  simp only [List.nodup_append] at hnd
  exact fun ha => hnd.1.2.2 _ ha _ hx rfl

/-- A loop `lp` embedded between surrounding slices `pre` and `post`. All fields are data. -/
public structure LoopSlice where
  /-- instructions preceding the loop -/
  pre : List (Instr Nat)
  /-- constant-bound loop being unrolled -/
  lp : Loop
  /-- instructions following the loop, starting at `lp.lExit` -/
  post : List (Instr Nat)

/-- The full original code obtained by splicing `s.lp` between `s.pre` and `s.post`. -/
@[expose]
public def LoopSlice.code (s : LoopSlice) : List (Instr Nat) :=
  s.pre ++ s.lp.toInstrs ++ s.post

/-- Static well-formedness and isolation facts for a loop slice `s`. All fields are proofs. -/
public structure LoopValid (width : Nat) (s : LoopSlice) : Prop where
  /-- labels in the original code are unique -/
  nodupOld : (labelsOf s.code).Nodup
  /-- `s.lp` is isolated from `s.pre`, `s.post`, and its own body -/
  safe : LoopSafe width s.pre s.lp s.post
  /-- `s.post` begins with `.label s.lp.lExit` -/
  hasExit : ∃ tail, s.post = .label s.lp.lExit :: tail

/-- Guard labels of `s.lp` do not appear before the guard in `s.pre ++ s.lp.initInstrs`. -/
private theorem guard_label_notin_init (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) {l : Nat}
    (hl : l ∈ loopLabels s.lp) : l ∉ labelsOf (s.pre ++ s.lp.initInstrs) := by
  have hsub :
    labelsOf s.code =
      labelsOf (s.pre ++ s.lp.initInstrs) ++ labelsOf s.lp.guardInstrs ++
        labelsOf (s.lp.body ++ s.lp.stepInstrs ++ s.post) := by
    simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]
  rw [hsub] at hNodup
  exact
    not_mem_prefix_of_nodup hNodup
      (by
        rw [labelsOf_guard]
        exact hl)

/-- The header label `s.lp.lHead` resolves to `s.pre.length + s.lp.initInstrs.length` in `s.code`. -/
private theorem findLabel_old_head (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lHead = some (s.pre.length + s.lp.initInstrs.length) := by
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lHead) (by simp [loopLabels])
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ s.lp.body ++ s.lp.stepInstrs ++ s.post)
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1]
  simp [Loop.guardInstrs, Backend.findLabel_cons, Backend.labelOf, List.length_append]

/-- The body-entry label `s.lp.lThen` resolves to its guard offset in `s.code`. -/
private theorem findLabel_old_then (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lThen =
      some
        (s.pre.length + s.lp.initInstrs.length +
          (match s.lp.lAfter with
          | some _ => 5
          | none => 4)) := by
  have hmem : s.lp.lThen ∈ labelsOf s.lp.guardInstrs := by
    rw [labelsOf_guard]
    simp [loopLabels]
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lThen) (by simp [loopLabels])
  have hne : s.lp.lHead ≠ s.lp.lThen := by
    have hsub :
      labelsOf s.code =
        labelsOf (s.pre ++ s.lp.initInstrs) ++ labelsOf s.lp.guardInstrs ++
          labelsOf (s.lp.body ++ s.lp.stepInstrs ++ s.post) := by
      simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]
    have hnd := hNodup
    rw [hsub] at hnd
    have hg := ((List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1)
    cases ha : s.lp.lAfter <;> simp [Loop.guardInstrs, ha, labelsOf, Backend.labelOf] at hg
    · exact Ne.symm hg.1
    · exact Ne.symm hg.1.1
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post))
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1, findLabel_append_mem hmem]
  cases ha : s.lp.lAfter <;>
    simp [Loop.guardInstrs, findLabel, ha, hne, List.length_append, Nat.add_assoc]

/-- The exit label `s.lp.lExit` resolves to `s.pre.length + s.lp.toInstrs.length` in `s.code`. -/
private theorem findLabel_old_exit (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup)
    (hPost : ∃ tail, s.post = .label s.lp.lExit :: tail) :
    findLabel s.code s.lp.lExit = some (s.pre.length + s.lp.toInstrs.length) := by
  cases s with
  | mk pre lp post =>
    dsimp only at hPost
    obtain ⟨tail, rfl⟩ := hPost
    have h1 : lp.lExit ∉ labelsOf (pre ++ lp.toInstrs) := by
      simp only [LoopSlice.code, labelsOf_append, labelsOf_cons, Backend.labelOf, List.nodup_append,
        List.nodup_cons] at hNodup
      exact fun hm => hNodup.2.2 _ (by simpa [labelsOf_append] using hm) _ List.mem_cons_self rfl
    rw [LoopSlice.code, findLabel_append_notin h1]
    simp [findLabel, List.length_append]

/-- Input state and trace for executing `s.lp.initInstrs`. This is a mix: `setting`, `fuel`, `st`,
and `out` are data, while `pc` and `ran` are proofs. -/
public structure InitReq (s : LoopSlice) (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- remaining step budget -/
  fuel : Nat
  /-- state positioned at the start of `s.lp.initInstrs` -/
  st : State Nat width
  /-- expected return value and cost -/
  out : Returned width
  /-- `st` sits at the entry of `s.lp` -/
  pc : st.pc = s.pre.length
  /-- `s.code` terminates with `out` within `fuel` steps -/
  ran : runSteps setting s.code fuel (.running st) = some (.returned out)

/-- Outcome of running `s.lp.initInstrs` from `req`. All fields are proofs. -/
public structure InitOut {width : Nat} {s : LoopSlice} (req : InitReq s width) (fuel₁ : Nat)
    (st₁ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₁ < req.fuel
  /-- `s.code` still returns `req.out` from `st₁` -/
  ran : runSteps req.setting s.code fuel₁ (.running st₁) = some (.returned req.out)
  /-- `st₁` sits at the loop header -/
  pc : st₁.pc = s.pre.length + s.lp.initInstrs.length
  /-- `st₁` agrees with `req.st` outside `scratch s.lp` -/
  agree : Agree width (scratch s.lp) req.st st₁
  /-- the loop counter is initialized to `s.lp.lo` -/
  counter : st₁.vals s.lp.counter = BitVec.ofNat width s.lp.lo
  /-- any bound register is initialized to `s.lp.hi` -/
  bound : ∀ b, s.lp.bound = some b → st₁.vals b = BitVec.ofNat width s.lp.hi

/-- Running `s.lp.initInstrs` advances `pc` to the loop header and initializes counter and bound. -/
public theorem runInit {width : Nat} (s : LoopSlice) (hSafe : LoopSafe width s.pre s.lp s.post)
    (req : InitReq s width) : ∃ fuel₁ st₁, InitOut req fuel₁ st₁ := by
  let goal : RunGoal width := ⟨req.setting, s.code, req.out⟩
  cases hb : s.lp.bound with
  | none =>
    have hat : s.code[req.st.pc]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      rw [req.pc]
      simp [LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ :=
      runSteps_step (goal := goal) (Backend.step_mov req.setting hat) req.ran
    exact
      ⟨f1, _, hlt1, hr1, by simp [req.pc, Loop.initInstrs, hb],
        ⟨fun x hx => by
          simp [setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e])], rfl, rfl,
          rfl, rfl⟩,
        by simp [setVal, Operand.eval], fun _ h => by
        rw [hb] at h
        cases h⟩
  | some b =>
    have hbne := hSafe.boundNe b hb
    have hat0 : s.code[req.st.pc]? = some (.mov b (.imm s.lp.hi)) := by
      rw [req.pc]
      simp [LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ :=
      runSteps_step (goal := goal) (Backend.step_mov req.setting hat0) req.ran
    have hat1 : s.code[req.st.pc + 1]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      rw [req.pc]
      simp [LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f2, hlt2, hr2⟩ := runSteps_step (goal := goal) (Backend.step_mov req.setting hat1) hr1
    exact
      ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, by simp [req.pc, Loop.initInstrs, hb],
        ⟨fun x hx => by
          simp [setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e]),
            show x ≠ b from fun e => hx (by simp [scratch, guardRegs, hb, e])],
          rfl, rfl, rfl, rfl⟩,
        by simp [setVal, Operand.eval], fun _ h => by
        rw [hb] at h
        cases Option.some.inj h
        simp [setVal, hbne.1, Operand.eval]⟩

/-- Input state and trace for executing `s.lp.stepInstrs` at the end of iteration `k`. This is a
mix: `setting`, `k`, `fuel`, `st`, and `out` are data, while `pc`, `counter`, and `ran` are
proofs. -/
public structure StepHeadReq (s : LoopSlice) (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- completed iteration index -/
  k : Nat
  /-- remaining step budget -/
  fuel : Nat
  /-- state positioned at `s.lp.stepInstrs` -/
  st : State Nat width
  /-- expected return value and cost -/
  out : Returned width
  /-- `st` sits right after `s.lp.body` -/
  pc : st.pc = s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length + s.lp.body.length
  /-- the loop counter holds `s.lp.lo + k` -/
  counter : st.vals s.lp.counter = BitVec.ofNat width (s.lp.lo + k)
  /-- `s.code` terminates with `out` within `fuel` steps -/
  ran : runSteps setting s.code fuel (.running st) = some (.returned out)

/-- Outcome of running `s.lp.stepInstrs` back to the loop header. All fields are proofs. -/
public structure StepHeadOut {width : Nat} {s : LoopSlice} (req : StepHeadReq s width) (fuel₁ : Nat)
    (st₁ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₁ < req.fuel
  /-- `s.code` still returns `req.out` from `st₁` -/
  ran : runSteps req.setting s.code fuel₁ (.running st₁) = some (.returned req.out)
  /-- `st₁` sits back at the loop header -/
  pc : st₁.pc = s.pre.length + s.lp.initInstrs.length
  /-- `st₁` agrees with `req.st` outside `scratch s.lp` -/
  agree : Agree width (scratch s.lp) req.st st₁
  /-- the loop counter has incremented to `s.lp.lo + (req.k + 1)` -/
  counter : st₁.vals s.lp.counter = BitVec.ofNat width (s.lp.lo + (req.k + 1))
  /-- any bound register keeps its previous value -/
  bound : ∀ b, s.lp.bound = some b → st₁.vals b = req.st.vals b

/-- Running `s.lp.stepInstrs` increments the counter and jumps back to `s.lp.lHead`. -/
public theorem runStepToHead {width : Nat} (s : LoopSlice) (valid : LoopValid width s)
    (req : StepHeadReq s width) : ∃ fuel₁ st₁, StepHeadOut req fuel₁ st₁ := by
  let goal : RunGoal width := ⟨req.setting, s.code, req.out⟩
  let pfx := s.pre ++ s.lp.initInstrs ++ s.lp.guardInstrs ++ s.lp.body
  have hpfx : req.st.pc = pfx.length := by
    simpa [pfx, List.length_append, Nat.add_assoc] using req.pc
  have hcode : s.code = pfx ++ s.lp.stepInstrs ++ s.post := by
    simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]
  have hat0 : s.code[req.st.pc]? = some (.bin s.lp.counter .add (.loc s.lp.counter) (.imm 1)) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 0) (by simp [Loop.stepInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (goal := goal) (Backend.step_bin req.setting hat0) req.ran
  have hat1 : s.code[req.st.pc + 1]? = some (.jmp s.lp.lHead) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 1) (by simp [Loop.stepInstrs])
  let nextVal :=
    Flat.BinOp.add.eval (Operand.eval req.st.vals (.loc s.lp.counter))
      (Operand.eval req.st.vals (.imm 1))
  let stMid : State Nat width :=
    { req.st with
      pc := req.st.pc + 1, vals := setVal req.st.vals s.lp.counter nextVal }
  have hst1 := Backend.step_jmp req.setting (state := stMid) hat1
  rw [State.jump, findLabel_old_head s valid.nodupOld] at hst1
  obtain ⟨f2, hlt2, hr2⟩ :=
    runSteps_step (goal := goal) hst1 (by simpa [stMid, State.next] using hr1)
  exact
    ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, rfl,
      ⟨fun x hx => by
        simp [stMid, setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e])], rfl,
        rfl, rfl, rfl⟩,
      by
      simp [stMid, nextVal, setVal, Flat.BinOp.eval, Operand.eval, req.counter, ← BitVec.ofNat_add,
        Nat.add_assoc],
      fun b hb => by simp [stMid, setVal, (valid.safe.boundNe b hb).1]⟩

/-- Input state and trace for executing `s.lp.guardInstrs` at the loop header. This is a mix:
`setting`, `n`, `fuel`, `st`, and `out` are data, while the remaining fields are proofs. -/
public structure GuardReq (s : LoopSlice) (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- current counter value as a natural number -/
  n : Nat
  /-- remaining step budget -/
  fuel : Nat
  /-- state positioned at the loop header -/
  st : State Nat width
  /-- expected return value and cost -/
  out : Returned width
  /-- `st` sits at the start of `s.lp.guardInstrs` -/
  pc : st.pc = s.pre.length + s.lp.initInstrs.length
  /-- `n` fits in `width` bits -/
  nLt : n < 2 ^ width
  /-- the loop counter holds `n` -/
  counter : st.vals s.lp.counter = BitVec.ofNat width n
  /-- any bound register holds `s.lp.hi` -/
  bound : ∀ b, s.lp.bound = some b → st.vals b = BitVec.ofNat width s.lp.hi
  /-- `s.code` terminates with `out` within `fuel` steps -/
  ran : runSteps setting s.code fuel (.running st) = some (.returned out)

/-- Intermediate outcome after stepping the header label and guard comparison. All fields are
proofs. -/
private structure GuardTestOut {width : Nat} {s : LoopSlice} (req : GuardReq s width) (fuel₂ : Nat)
    (st₂ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₂ < req.fuel
  /-- `s.code` still returns `req.out` from `st₂` -/
  ran : runSteps req.setting s.code fuel₂ (.running st₂) = some (.returned req.out)
  /-- `st₂` sits at the conditional jump instruction of the guard -/
  pc : st₂.pc = s.pre.length + s.lp.initInstrs.length + 2
  /-- `st₂` agrees with `req.st` outside `guardRegs s.lp` -/
  agree : Agree width (guardRegs s.lp) req.st st₂
  /-- the loop counter still holds `req.n` -/
  counter : st₂.vals s.lp.counter = BitVec.ofNat width req.n
  /-- any bound register still holds `s.lp.hi` -/
  bound : ∀ b, s.lp.bound = some b → st₂.vals b = BitVec.ofNat width s.lp.hi
  /-- the unsigned comparison matches `decide (req.n < s.lp.hi)` -/
  cmpEval :
    Cmp.eval .ult (Operand.eval st₂.vals (.loc s.lp.counter)) (Operand.eval st₂.vals s.lp.boundOp) =
      decide (req.n < s.lp.hi)

/-- Outcome of taking the guard into the loop body when `req.n < s.lp.hi`. All fields are proofs. -/
public structure GuardEnterOut {width : Nat} {s : LoopSlice} (req : GuardReq s width) (fuel₁ : Nat)
    (st₁ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₁ < req.fuel
  /-- `s.code` still returns `req.out` from `st₁` -/
  ran : runSteps req.setting s.code fuel₁ (.running st₁) = some (.returned req.out)
  /-- `st₁` sits at the first instruction of `s.lp.body` -/
  pc : st₁.pc = s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length
  /-- `st₁` agrees with `req.st` outside `guardRegs s.lp` -/
  agree : Agree width (guardRegs s.lp) req.st st₁
  /-- the loop counter still holds `req.n` -/
  counter : st₁.vals s.lp.counter = BitVec.ofNat width req.n
  /-- any bound register still holds `s.lp.hi` -/
  bound : ∀ b, s.lp.bound = some b → st₁.vals b = BitVec.ofNat width s.lp.hi

/-- Outcome of exiting the loop through the guard when `¬ req.n < s.lp.hi`. All fields are
proofs. -/
public structure GuardExitOut {width : Nat} {s : LoopSlice} (req : GuardReq s width) (fuel₁ : Nat)
    (st₁ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₁ < req.fuel
  /-- `s.code` still returns `req.out` from `st₁` -/
  ran : runSteps req.setting s.code fuel₁ (.running st₁) = some (.returned req.out)
  /-- `st₁` sits at the exit label after `s.lp.toInstrs` -/
  pc : st₁.pc = s.pre.length + s.lp.toInstrs.length
  /-- `st₁` agrees with `req.st` outside `scratch s.lp` -/
  agree : Agree width (scratch s.lp) req.st st₁

/-- Fetch instruction `k` of `s.lp.guardInstrs` from `s.code`. -/
private theorem code_get_guard (s : LoopSlice) {k : Nat} {instr : Instr Nat}
    (hk : k < s.lp.guardInstrs.length) (hi : s.lp.guardInstrs[k]? = some instr) :
    s.code[s.pre.length + s.lp.initInstrs.length + k]? = some instr := by
  let pfx := s.pre ++ s.lp.initInstrs
  have hpfx : pfx.length = s.pre.length + s.lp.initInstrs.length := by
    simp [pfx, List.length_append]
  rw [← hpfx,
    show s.code = pfx ++ s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post) by
      simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]]
  exact (getElem?_mid pfx s.lp.guardInstrs _ hk).trans hi

/-- Execute the `label` and `ult` test instructions that begin `s.lp.guardInstrs`. -/
private theorem runGuard_test {width : Nat} (s : LoopSlice)
    (hSafe : LoopSafe width s.pre s.lp s.post) (req : GuardReq s width) :
    ∃ f2 st2, GuardTestOut req f2 st2 := by
  let goal : RunGoal width := ⟨req.setting, s.code, req.out⟩
  have hat0 : s.code[req.st.pc]? = some (.label s.lp.lHead) := by
    rw [req.pc]
    simpa using code_get_guard s (k := 0) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  obtain ⟨f1, hlt1, hr1⟩ :=
    runSteps_step (goal := goal) (Backend.step_label req.setting hat0) req.ran
  let st1 : State Nat width := { req.st with pc := req.st.pc + 1 }
  have hat1 : s.code[st1.pc]? = some (.bin s.lp.test .ult (.loc s.lp.counter) s.lp.boundOp) := by
    rw [show st1.pc = s.pre.length + s.lp.initInstrs.length + 1 by simp [st1, req.pc]]
    exact code_get_guard s (k := 1) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  obtain ⟨f2, hlt2, hr2⟩ :=
    runSteps_step (goal := goal) (Backend.step_bin req.setting hat1)
      (by simpa [st1, State.next] using hr1)
  let testVal :=
    Flat.BinOp.ult.eval (Operand.eval st1.vals (.loc s.lp.counter))
      (Operand.eval st1.vals s.lp.boundOp)
  let st2 : State Nat width :=
    { st1 with
      pc := st1.pc + 1, vals := setVal st1.vals s.lp.test testVal }
  have hc2 : st2.vals s.lp.counter = BitVec.ofNat width req.n := by
    simp [st2, st1, setVal, hSafe.counterNeTest, req.counter]
  have hb2 : ∀ b, s.lp.bound = some b → st2.vals b = BitVec.ofNat width s.lp.hi := fun b hbeq => by
    simp [st2, st1, setVal, (hSafe.boundNe b hbeq).2, req.bound b hbeq]
  have hbo : Operand.eval st2.vals s.lp.boundOp = BitVec.ofNat width s.lp.hi := by
    cases hlp : s.lp.bound <;> simp [Loop.boundOp, hlp, Operand.eval, hb2]
  exact
    ⟨f2, st2, Nat.lt_trans hlt2 hlt1, by simpa [st2, State.next] using hr2, by
      simp [st2, st1, req.pc],
      ⟨fun x hx => by
        simp [st2, st1, setVal, show x ≠ s.lp.test from fun e => hx (by simp [guardRegs, e])], rfl,
        rfl, rfl, rfl⟩,
      hc2, hb2, by
      rw [hbo]
      simp [Operand.eval, hc2, Cmp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.nLt,
        Nat.mod_eq_of_lt hSafe.hiLt]⟩

/-- When `req.n < s.lp.hi`, running the guard enters the start of `s.lp.body`. -/
public theorem runGuard_enter {width : Nat} (s : LoopSlice) (valid : LoopValid width s)
    (req : GuardReq s width) (hlt : req.n < s.lp.hi) :
    ∃ fuel₁ st₁, GuardEnterOut req fuel₁ st₁ := by
  let goal : RunGoal width := ⟨req.setting, s.code, req.out⟩
  obtain ⟨f2, st2, testOut⟩ := runGuard_test s valid.safe req
  have hat2 : s.code[st2.pc]? = some (.jcmp .ult (.loc s.lp.counter) s.lp.boundOp s.lp.lThen) := by
    rw [testOut.pc]
    exact code_get_guard s (k := 2) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  have hjcmp := Backend.step_jcmp req.setting hat2
  rw [testOut.cmpEval] at hjcmp
  simp only [decide_eq_true hlt, ↓reduceIte, State.jump,
    findLabel_old_then s valid.nodupOld] at hjcmp
  obtain ⟨f3, hlt3, hr3⟩ := runSteps_step (goal := goal) hjcmp testOut.ran
  let off :=
    match s.lp.lAfter with
    | none => 4
    | some _ => 5
  let st3 : State Nat width := { st2 with pc := s.pre.length + s.lp.initInstrs.length + off }
  have hatThen : s.code[st3.pc]? = some (.label s.lp.lThen) :=
    code_get_guard s (k := off) (by cases hla : s.lp.lAfter <;> simp [off, Loop.guardInstrs, hla])
      (by cases hla : s.lp.lAfter <;> simp [off, Loop.guardInstrs, hla])
  obtain ⟨f4, hlt4, hr4⟩ :=
    runSteps_step (goal := goal) (Backend.step_label req.setting hatThen)
      (by cases hla : s.lp.lAfter <;> simpa [st3, off, hla] using hr3)
  cases hla : s.lp.lAfter with
  | none =>
    exact
      ⟨f4, _, by
        have := testOut.fuelLt
        omega, hr4, by simp [st3, off, Loop.guardInstrs, hla],
        ⟨testOut.agree.vals, testOut.agree.mem, testOut.agree.world, testOut.agree.cost,
          testOut.agree.calls⟩,
        testOut.counter, testOut.bound⟩
  | some la =>
    let st4 : State Nat width := { st3 with pc := st3.pc + 1 }
    have hatAfter : s.code[st4.pc]? = some (.label la) := by
      rw [show st4.pc = s.pre.length + s.lp.initInstrs.length + 6 by simp [st4, st3, off, hla]]
      exact
        code_get_guard s (k := 6) (by simp [Loop.guardInstrs, hla])
          (by simp [Loop.guardInstrs, hla])
    obtain ⟨f5, hlt5, hr5⟩ :=
      runSteps_step (goal := goal) (Backend.step_label req.setting hatAfter)
        (by simpa [st4, State.next] using hr4)
    exact
      ⟨f5, _, by
        have := testOut.fuelLt
        omega, hr5, by simp [st4, st3, off, Loop.guardInstrs, hla],
        ⟨testOut.agree.vals, testOut.agree.mem, testOut.agree.world, testOut.agree.cost,
          testOut.agree.calls⟩,
        testOut.counter, testOut.bound⟩

/-- When `¬ req.n < s.lp.hi`, running the guard jumps directly to `s.lp.lExit`. -/
public theorem runGuard_exit {width : Nat} (s : LoopSlice) (valid : LoopValid width s)
    (req : GuardReq s width) (hnlt : ¬req.n < s.lp.hi) :
    ∃ fuel₁ st₁, GuardExitOut req fuel₁ st₁ := by
  let goal : RunGoal width := ⟨req.setting, s.code, req.out⟩
  obtain ⟨f2, st2, testOut⟩ := runGuard_test s valid.safe req
  have hat2 : s.code[st2.pc]? = some (.jcmp .ult (.loc s.lp.counter) s.lp.boundOp s.lp.lThen) := by
    rw [testOut.pc]
    exact code_get_guard s (k := 2) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  have hjcmp := Backend.step_jcmp req.setting hat2
  rw [testOut.cmpEval] at hjcmp
  simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte] at hjcmp
  obtain ⟨f3, hlt3, hr3⟩ := runSteps_step (goal := goal) hjcmp testOut.ran
  let st3 : State Nat width := { st2 with pc := st2.pc + 1 }
  have hat3 : s.code[st3.pc]? = some (.jmp s.lp.lExit) := by
    rw [show st3.pc = s.pre.length + s.lp.initInstrs.length + 3 by simp [st3, testOut.pc]]
    exact code_get_guard s (k := 3) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  have hjmp := Backend.step_jmp req.setting hat3
  rw [State.jump, findLabel_old_exit s valid.nodupOld valid.hasExit] at hjmp
  obtain ⟨f4, hlt4, hr4⟩ := runSteps_step (goal := goal) hjmp (by simpa [st3, State.next] using hr3)
  exact
    ⟨f4, _, by
      have := testOut.fuelLt
      omega, hr4, rfl,
      agree_mono (fun _ hx => List.mem_cons_of_mem _ hx)
        ⟨testOut.agree.vals, testOut.agree.mem, testOut.agree.world, testOut.agree.cost,
          testOut.agree.calls⟩⟩

end Millipede.Backend.Unroll

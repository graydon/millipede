module

import Millipede.Backend.Pipeline.Pad
public import Millipede.Backend.Pipeline.UnrollCore

/-!
# Loop unrolling: lockstep execution and guard traces

`UnrollStep` provides label-renaming and `findLabel` lemmas, the state-agreement invariant
`Agree`, single-step lockstep simulation `step_lockstep`, and bounded trace lemmas (`runInit`,
`runStepToHead`, `runGuard_exec`) for a constant-bound loop.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin

/-! ## Labels and lookup lemmas -/

public theorem labelsOf_nil : labelsOf [] = [] :=
  rfl

public theorem labelsOf_cons (i : Instr Nat) (xs : List (Instr Nat)) :
    labelsOf (i :: xs) =
      match Backend.labelOf i with
      | some l => l :: labelsOf xs
      | none => labelsOf xs := by
  cases h : Backend.labelOf i <;> simp [labelsOf, h]

public theorem labelsOf_append (xs ys : List (Instr Nat)) :
    labelsOf (xs ++ ys) = labelsOf xs ++ labelsOf ys :=
  List.filterMap_append

private theorem labelOf_rename (f : Nat → Nat) (i : Instr Nat) :
    Backend.labelOf (renameInstrLabels f i) = (Backend.labelOf i).map f := by cases i <;> rfl

public theorem labelsOf_map_rename (f : Nat → Nat) (xs : List (Instr Nat)) :
    labelsOf (xs.map (renameInstrLabels f)) = (labelsOf xs).map f := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, labelsOf_cons, labelsOf_cons, labelOf_rename];
    cases Backend.labelOf i <;> simp [ih]

private theorem labelsOf_init (lp : Loop) : labelsOf lp.initInstrs = [] := by
  cases h : lp.bound <;> simp [Loop.initInstrs, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

private theorem labelsOf_guard (lp : Loop) : labelsOf lp.guardInstrs = loopLabels lp := by
  cases h : lp.lAfter <;>
    simp [Loop.guardInstrs, loopLabels, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

private theorem labelsOf_step (lp : Loop) : labelsOf lp.stepInstrs = [] :=
  rfl

public theorem labelsOf_toInstrs (lp : Loop) :
    labelsOf lp.toInstrs = loopLabels lp ++ labelsOf lp.body := by
  simp [Loop.toInstrs, labelsOf_append, labelsOf_init, labelsOf_guard, labelsOf_step]

public theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

private theorem findLabel_isSome_of_mem {xs : List (Instr Nat)} {l : Nat} (h : l ∈ labelsOf xs) :
    (findLabel xs l).isSome := by
  induction xs with
  | nil => simp [labelsOf] at h
  | cons i rest ih =>
    rw [labelsOf_cons] at h; rw [Backend.findLabel_cons]
    cases hi : Backend.labelOf i <;> rw [hi] at h
    · simp [ih h]
    · rcases List.mem_cons.mp h with rfl | hr; simp; split <;> simp [ih hr]

private theorem findLabel_append (xs ys : List (Instr Nat)) (l : Nat) :
    findLabel (xs ++ ys) l = (findLabel xs l).or ((findLabel ys l).map (xs.length + ·)) := by
  induction xs with
  | nil => simp [findLabel]
  | cons i rest
    ih =>
    rw [List.cons_append, Backend.findLabel_cons, Backend.findLabel_cons]; split
    · rfl
    · rw [ih];
      cases findLabel rest l <;> cases findLabel ys l <;> simp [Nat.add_assoc, Nat.add_comm 1]

public theorem findLabel_mem_labelsOf {xs : List (Instr Nat)} {l pc : Nat} (h : findLabel xs l = some pc) :
    l ∈ labelsOf xs ∧ pc < xs.length :=
  let hg := Backend.findLabel_get h
  ⟨List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hg, rfl⟩,
    (List.getElem?_eq_some_iff.mp hg).1⟩

public theorem findLabel_append_mem {xs ys : List (Instr Nat)} {l : Nat} (h : l ∈ labelsOf xs) :
    findLabel (xs ++ ys) l = findLabel xs l := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (findLabel_isSome_of_mem h);
  rw [findLabel_append, hp]; rfl

public theorem findLabel_append_notin {xs ys : List (Instr Nat)} {l : Nat} (h : l ∉ labelsOf xs) :
    findLabel (xs ++ ys) l = (findLabel ys l).map (xs.length + ·) := by
  have hn : findLabel xs l = none := by
    cases hf : findLabel xs l with
    | none => rfl
    | some _ => exact False.elim (h (findLabel_mem_labelsOf hf).1)
  rw [findLabel_append, hn]; rfl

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
        have hne2 : a ≠ l := fun eq => hne1 (congrArg f eq); simp [hne1, hne2, ih hInj.2 hl]

/-! ## State agreement and lockstep execution -/

/-- Two states agree on memory, world, cost, call count, and all locations outside `mask`. All
fields are proofs. -/
public structure Agree (width : Nat) (mask : List Nat) (s₁ s₂ : State Nat width) : Prop where
  vals : ∀ x, x ∉ mask → s₁.vals x = s₂.vals x
  mem : s₁.mem = s₂.mem
  world : s₁.world = s₂.world
  cost : s₁.cost = s₂.cost
  calls : s₁.calls = s₂.calls

public theorem agree_mono {width : Nat} {m₁ m₂ : List Nat} {s₁ s₂ : State Nat width}
    (sub : ∀ x, x ∈ m₁ → x ∈ m₂) (h : Agree width m₁ s₁ s₂) : Agree width m₂ s₁ s₂ :=
  ⟨fun x hx => h.vals x fun hx1 => hx (sub x hx1), h.mem, h.world, h.cost, h.calls⟩

public theorem agree_trans {width : Nat} {mask : List Nat} {a b c : State Nat width}
    (h1 : Agree width mask a b) (h2 : Agree width mask b c) : Agree width mask a c :=
  ⟨fun x hx => (h1.vals x hx).trans (h2.vals x hx), h1.mem.trans h2.mem, h1.world.trans h2.world,
    h1.cost.trans h2.cost, h1.calls.trans h2.calls⟩

public theorem agree_symm {width : Nat} {mask : List Nat} {a b : State Nat width}
    (h : Agree width mask a b) : Agree width mask b a :=
  ⟨fun x hx => (h.vals x hx).symm, h.mem.symm, h.world.symm, h.cost.symm, h.calls.symm⟩

private theorem setVal_agree {width : Nat} {mask : List Nat} {v₁ v₂ : Nat → Word width} (dst : Nat)
    (val : Word width) (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) :
    ∀ x, x ∉ mask → setVal v₁ dst val x = setVal v₂ dst val x := fun x hx => by
  by_cases hxd : x = dst <;> simp [setVal, hxd, hvals x hx]

private theorem setVals_agree {width : Nat} {mask : List Nat} {v₁ v₂ v₁' : Nat → Word width}
    {dsts : List Nat} {values : List (Word width)} (h₁ : setVals v₁ dsts values = some v₁')
    (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) :
    ∃ v₂', setVals v₂ dsts values = some v₂' ∧ ∀ x, x ∉ mask → v₁' x = v₂' x := by
  obtain ⟨v₂', h₂⟩ := Backend.setVals_isSome v₂ dsts values (Backend.setVals_lengths h₁)
  exact ⟨v₂', h₂, fun x hx => Backend.setVals_agree h₂ h₁ x (.inl (hvals x hx))⟩

public theorem step_preserves_vals {width : Nat} {setting : Setting Nat width} {code : List (Instr Nat)}
    {st st' : State Nat width} {oi : Instr Nat} {x : Nat}
    (hnocall :
      match oi with
      | .call _ _ _ _ => False
      | _ => True)
    (hat : code[st.pc]? = some oi) (hstep : step setting code st = some (.running st'))
    (hndef : ∀ r ∈ Backend.defsOf oi, r ≠ x) : st'.vals x = st.vals x := by
  have hne : ∀ {d}, Backend.defsOf oi = [d] → x ≠ d := fun hd eq => hndef _ (hd ▸ .head _) eq.symm
  cases oi with
  | call => exact False.elim hnocall
  | mov =>
    rw [Backend.step_mov setting hat] at hstep; cases hstep; simp [setVal, hne rfl]
  | bin =>
    rw [Backend.step_bin setting hat] at hstep; cases hstep; simp [setVal, hne rfl]
  | frameAddr =>
    rw [Backend.step_frameAddr setting hat] at hstep; cases hstep; simp [setVal, hne rfl]
  | load =>
    rw [Backend.step_load setting hat] at hstep;
    obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; simp [setVal, hne rfl]
  | loadIdx =>
    rw [Backend.step_loadIdx setting hat] at hstep;
    obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; simp [setVal, hne rfl]
  | store =>
    rw [Backend.step_store setting hat] at hstep;
    obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl
  | storeIdx =>
    rw [Backend.step_storeIdx setting hat] at hstep;
    obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl
  | syscall =>
    rw [Backend.step_syscall setting hat] at hstep;
    obtain ⟨_, -, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨_, hset, hEq⟩ := Option.map_eq_some_iff.mp hbind; cases hEq;
    exact Backend.setVals_other hset fun hm => hndef _ hm rfl
  | label =>
    rw [Backend.step_label setting hat] at hstep; cases hstep; rfl
  | tick =>
    rw [Backend.step_tick setting hat] at hstep; cases hstep; rfl
  | jmp =>
    rw [Backend.step_jmp setting hat] at hstep;
    obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl
  | jnz =>
    rw [Backend.step_jnz setting hat] at hstep;
    split at hstep <;>
      first
      | (obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl)
      | (cases hstep; rfl)
  | jcmp =>
    rw [Backend.step_jcmp setting hat] at hstep;
    split at hstep <;>
      first
      | (obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl)
      | (cases hstep; rfl)
  | ret =>
    rw [Backend.step_ret setting hat] at hstep; cases hstep

/-- Lockstep execution of one instruction `oi` in `oldCode` and `renameInstrLabels f oi` in
`newCode` under `Agree width mask`. -/
public theorem step_lockstep {width : Nat} {setting : Setting Nat width}
    {oldCode newCode : List (Instr Nat)} {f : Nat → Nat} {oi : Instr Nat}
    {oldSt newSt : State Nat width} {mask : List Nat} {cfg : Config Nat width}
    (hold : oldCode[oldSt.pc]? = some oi)
    (hnew : newCode[newSt.pc]? = some (renameInstrLabels f oi))
    (hstep : step setting oldCode oldSt = some cfg) (huses : ∀ r ∈ Backend.usesOf oi, r ∉ mask)
    (hagree : Agree width mask oldSt newSt) :
    (∀ out, cfg = .returned out → step setting newCode newSt = some (.returned out)) ∧
      (∀ oldSt',
        cfg = .running oldSt' →
          (oldSt'.pc = oldSt.pc + 1 ∧
              ∃ newSt',
                step setting newCode newSt = some (.running newSt') ∧
                  newSt'.pc = newSt.pc + 1 ∧ Agree width mask oldSt' newSt') ∨
            (∃ t ∈ jumpTargetsInstr oi,
              findLabel oldCode t = some oldSt'.pc ∧
                Agree width mask oldSt' newSt ∧
                ∀ npc,
                  findLabel newCode (f t) = some npc →
                    step setting newCode newSt = some (.running { newSt with pc := npc }))) := by
  have ⟨hvals, hmem, hworld, hcost, hcalls⟩ := hagree
  have ev :
    ∀ op,
      (∀ r ∈ Backend.operandLocs op, r ∉ mask) →
        Operand.eval oldSt.vals op = Operand.eval newSt.vals op :=
    fun _ hsub => Backend.Operand.eval_agree fun x hx => hvals x (hsub x hx)
  have evs :
    ∀ ops,
      (∀ r ∈ ops.flatMap Backend.operandLocs, r ∉ mask) →
        Operand.evalList oldSt.vals ops = Operand.evalList newSt.vals ops :=
    fun _ hsub => Backend.Operand.evalList_agree fun x hx => hvals x (hsub x hx)
  let StepGoal (cfg' : Config Nat width) : Prop :=
    (∀ out, cfg' = .returned out → step setting newCode newSt = some (.returned out)) ∧
      (∀ s',
        cfg' = .running s' →
          (s'.pc = oldSt.pc + 1 ∧
              ∃ n',
                step setting newCode newSt = some (.running n') ∧
                  n'.pc = newSt.pc + 1 ∧ Agree width mask s' n') ∨
            (∃ t ∈ jumpTargetsInstr oi,
              findLabel oldCode t = some s'.pc ∧
                Agree width mask s' newSt ∧
                ∀ npc,
                  findLabel newCode (f t) = some npc →
                    step setting newCode newSt = some (.running { newSt with pc := npc })))
  have finish :
    ∀ {vals₁ vals₂ : Nat → Word width} {mem₁ mem₂ world₁ world₂ cost₁ cost₂ calls₁ calls₂},
      step setting newCode newSt =
          some (.running ⟨newSt.pc + 1, vals₂, mem₂, world₂, cost₂, calls₂⟩) →
        (∀ x, x ∉ mask → vals₁ x = vals₂ x) →
        mem₁ = mem₂ →
        world₁ = world₂ →
        cost₁ = cost₂ →
        calls₁ = calls₂ → StepGoal (.running ⟨oldSt.pc + 1, vals₁, mem₁, world₁, cost₁, calls₁⟩) :=
    fun hns hv hm hw hc hcl =>
    ⟨fun _ h => (by cases h), fun _ h => by
      cases h; exact .inl ⟨rfl, _, hns, rfl, ⟨hv, hm, hw, hc, hcl⟩⟩⟩
  have finishSet :
    ∀ d (v : Word width),
      step setting newCode newSt = some (newSt.next (setVal newSt.vals d v)) →
        StepGoal (oldSt.next (setVal oldSt.vals d v)) :=
    fun d v hns => finish hns (setVal_agree d v hvals) hmem hworld hcost hcalls
  have branch :
    ∀ (P : Prop) [Decidable P] {t : Nat},
      t ∈ jumpTargetsInstr oi →
        (if P then oldSt.jump oldCode t else some (oldSt.next oldSt.vals)) = some cfg →
        step setting newCode newSt =
          (if P then newSt.jump newCode (f t) else some (newSt.next newSt.vals)) →
        StepGoal cfg := by
    intro P _ t ht ho hn; by_cases hP : P
    · simp only [hP, ↓reduceIte] at ho hn; obtain ⟨_, hfind, rfl⟩ := Option.map_eq_some_iff.mp ho
      refine ⟨fun _ h => (by cases h), fun _ h => ?_⟩
      cases h;
      exact
        .inr
          ⟨_, ht, hfind, ⟨hvals, hmem, hworld, hcost, hcalls⟩, fun _ hfn => by
            rw [hn]; simp [State.jump, hfn]⟩
    · simp only [hP, ↓reduceIte] at ho hn; cases ho; exact finish hn hvals hmem hworld hcost hcalls
  cases oi with
  | mov d src =>
    rw [Backend.step_mov setting hold] at hstep; cases hstep
    exact finishSet d _ (by rw [Backend.step_mov setting hnew, ← ev src huses])
  | bin d op lhs rhs =>
    rw [Backend.step_bin setting hold] at hstep; cases hstep;
    simp only [Backend.usesOf, List.mem_append] at huses
    exact
      finishSet d _
        (by
          rw [Backend.step_bin setting hnew, ← ev lhs fun _ h => huses _ (.inl h), ←
            ev rhs fun _ h => huses _ (.inr h)])
  | frameAddr d off =>
    rw [Backend.step_frameAddr setting hold] at hstep; cases hstep;
    exact finishSet d _ (Backend.step_frameAddr setting hnew)
  | load d w addr off =>
    rw [Backend.step_load setting hold] at hstep;
    obtain ⟨_, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact
      finishSet d _
        (by
          rw [Backend.step_load setting hnew, ← hmem, ← ev addr huses, hload]; rfl)
  | store w addr off src =>
    rw [Backend.step_store setting hold] at hstep;
    obtain ⟨_, hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    simp only [Backend.usesOf, List.mem_append] at huses
    exact
      finish
        (by
          rw [Backend.step_store setting hnew, ← hmem, ← ev addr fun _ h => huses _ (.inl h), ←
            ev src fun _ h => huses _ (.inr h), hst];
          simp)
        hvals rfl hworld hcost hcalls
  | loadIdx d w base idx scale
    off =>
    rw [Backend.step_loadIdx setting hold] at hstep;
    obtain ⟨_, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep
    simp only [Backend.usesOf, List.mem_append] at huses
    exact
      finishSet d _
        (by
          rw [Backend.step_loadIdx setting hnew, ← hmem, ← ev base fun _ h => huses _ (.inl h), ←
            ev idx fun _ h => huses _ (.inr h), hload];
          rfl)
  | storeIdx w base idx scale off
    src =>
    rw [Backend.step_storeIdx setting hold] at hstep;
    obtain ⟨_, hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    simp only [Backend.usesOf, List.mem_append] at huses
    exact
      finish
        (by
          rw [Backend.step_storeIdx setting hnew, ← hmem, ←
            ev base fun _ h => huses _ (.inl (.inl h)), ← ev idx fun _ h => huses _ (.inl (.inr h)),
            ← ev src fun _ h => huses _ (.inr h), hst];
          simp)
        hvals rfl hworld hcost hcalls
  | call sym args dsts =>
    rw [Backend.step_call setting hold] at hstep
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hstep;
    obtain ⟨outcome, hcall, _, hset, rfl⟩ := hstep
    have hsurv :
      ∀ x,
        x ∉ mask →
          (if setting.clobbered x then setting.junk (oldSt.calls + 1) x else oldSt.vals x) =
            (if setting.clobbered x then setting.junk (newSt.calls + 1) x else newSt.vals x) :=
      fun x hx => by
      rw [hcalls];
      split <;>
        first
        | rfl
        | exact hvals x hx
    obtain ⟨vals₂', hset', hvals'⟩ := setVals_agree hset hsurv
    have hns :
      step setting newCode newSt =
        some
          (.running
            ⟨newSt.pc + 1, vals₂', outcome.mem, outcome.world, newSt.cost, newSt.calls + 1⟩) := by
      rw [Backend.step_call setting hnew, ← hworld, ← hmem, ← evs args huses, hcall]; simp [hset']
    exact finish hns hvals' rfl rfl hcost (by simp [hcalls])
  | syscall args dst =>
    rw [Backend.step_syscall setting hold] at hstep
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hstep;
    obtain ⟨outcome, hcall, _, hset, rfl⟩ := hstep
    obtain ⟨vals₂', hset', hvals'⟩ := setVals_agree hset hvals
    have hns :
      step setting newCode newSt =
        some
          (.running
            ⟨newSt.pc + 1, vals₂', outcome.mem, outcome.world, newSt.cost, newSt.calls + 1⟩) := by
      rw [Backend.step_syscall setting hnew, ← hworld, ← hmem, ← evs args huses, hcall];
      simp [hset']
    exact finish hns hvals' rfl rfl hcost (by simp [hcalls])
  | label _ =>
    rw [Backend.step_label setting hold] at hstep; cases hstep;
    exact finish (Backend.step_label setting hnew) hvals hmem hworld hcost hcalls
  | tick _ =>
    rw [Backend.step_tick setting hold] at hstep; cases hstep;
    exact finish (Backend.step_tick setting hnew) hvals hmem hworld (by simp [hcost]) hcalls
  | jmp l =>
    rw [Backend.step_jmp setting hold] at hstep
    exact
      branch True (t := l) (by simp [jumpTargetsInstr]) (by simpa using hstep)
        (by simp [Backend.step_jmp setting hnew])
  | jnz c l =>
    rw [Backend.step_jnz setting hold] at hstep
    exact
      branch (Operand.eval oldSt.vals c ≠ 0) (by simp [jumpTargetsInstr]) hstep
        (by rw [Backend.step_jnz setting hnew, ev c huses])
  | jcmp cmp lhs rhs l =>
    rw [Backend.step_jcmp setting hold] at hstep;
    simp only [Backend.usesOf, List.mem_append] at huses
    exact
      branch (cmp.eval (Operand.eval oldSt.vals lhs) (Operand.eval oldSt.vals rhs) = true)
        (by simp [jumpTargetsInstr]) hstep
        (by
          rw [Backend.step_jcmp setting hnew, ev lhs fun _ h => huses _ (.inl h),
            ev rhs fun _ h => huses _ (.inr h)])
  | ret vals =>
    rw [Backend.step_ret setting hold] at hstep; cases hstep
    exact
      ⟨fun _ h => by
        cases h; rw [Backend.step_ret setting hnew, ← evs vals huses, ← hmem, ← hworld, ← hcost],
        fun _ h => by cases h⟩

/-! ## Loop execution lemmas -/

private theorem runSteps_step {width : Nat} {setting : Setting Nat width} {code : List (Instr Nat)}
    {fuel : Nat} {st st' : State Nat width} {out : Returned width}
    (hstep : step setting code st = some (.running st'))
    (hrun : runSteps setting code fuel (.running st) = some (.returned out)) :
    ∃ fuel', fuel' < fuel ∧ runSteps setting code fuel' (.running st') = some (.returned out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f =>
    simp only [runSteps, hstep] at hrun; exact ⟨f, Nat.lt_succ_self f, hrun⟩

public theorem runSteps_cons {width : Nat} {setting : Setting Nat width} {code : List (Instr Nat)}
    {st : State Nat width} {cfg : Config Nat width} {out : Returned width}
    (hstep : step setting code st = some cfg)
    (hrest : ∃ fuel, runSteps setting code fuel cfg = some (.returned out)) :
    ∃ fuel', runSteps setting code fuel' (.running st) = some (.returned out) := by
  obtain ⟨fuel, h⟩ := hrest; exact ⟨fuel + 1, by simp [runSteps, hstep, h]⟩

private theorem not_mem_prefix_of_nodup {α : Type} {a b c : List α} {x : α}
    (hnd : (a ++ b ++ c).Nodup) (hx : x ∈ b) : x ∉ a := by
  simp only [List.nodup_append] at hnd; exact fun ha => hnd.1.2.2 _ ha _ hx rfl

section LoopExec

variable (width : Nat) (setting : Setting Nat width) (pre : List (Instr Nat)) (lp : Loop)
  (post : List (Instr Nat))

omit width setting in
private theorem guard_label_notin_init (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    {l : Nat} (hl : l ∈ loopLabels lp) : l ∉ labelsOf (pre ++ lp.initInstrs) := by
  have hsub :
    labelsOf (pre ++ lp.toInstrs ++ post) =
      labelsOf (pre ++ lp.initInstrs) ++ labelsOf lp.guardInstrs ++
        labelsOf (lp.body ++ lp.stepInstrs ++ post) := by
    simp [Loop.toInstrs, labelsOf_append, List.append_assoc]
  exact
    not_mem_prefix_of_nodup (hsub ▸ hNodup)
      (by
        rw [labelsOf_guard]; exact hl)

private theorem findLabel_old_head (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lHead = some (pre.length + lp.initInstrs.length) := by
  have h1 := guard_label_notin_init pre lp post hNodup (l := lp.lHead) (by simp [loopLabels])
  rw [show
      pre ++ lp.toInstrs ++ post =
        (pre ++ lp.initInstrs) ++ (lp.guardInstrs ++ lp.body ++ lp.stepInstrs ++ post)
      by simp [Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1]
  simp [Loop.guardInstrs, Backend.findLabel_cons, Backend.labelOf, List.length_append]

private theorem findLabel_old_then (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lThen =
      some
        (pre.length + lp.initInstrs.length +
          (match lp.lAfter with
          | some _ => 5
          | none => 4)) := by
  have hmem : lp.lThen ∈ labelsOf lp.guardInstrs := by
    rw [labelsOf_guard]; simp [loopLabels]
  have h1 := guard_label_notin_init pre lp post hNodup (l := lp.lThen) (by simp [loopLabels])
  have hne : lp.lHead ≠ lp.lThen := by
    have hsub :
      labelsOf (pre ++ lp.toInstrs ++ post) =
        labelsOf (pre ++ lp.initInstrs) ++ labelsOf lp.guardInstrs ++
          labelsOf (lp.body ++ lp.stepInstrs ++ post) := by
      simp [Loop.toInstrs, labelsOf_append, List.append_assoc]
    have hg := ((List.nodup_append.mp (List.nodup_append.mp (hsub ▸ hNodup)).1).2.1)
    cases ha : lp.lAfter <;> simp [Loop.guardInstrs, ha, labelsOf, Backend.labelOf] at hg
    · exact Ne.symm hg.1
    · exact Ne.symm hg.1.1
  rw [show
      pre ++ lp.toInstrs ++ post =
        (pre ++ lp.initInstrs) ++ (lp.guardInstrs ++ (lp.body ++ lp.stepInstrs ++ post))
      by simp [Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1, findLabel_append_mem hmem]
  cases ha : lp.lAfter <;>
    simp [Loop.guardInstrs, findLabel, ha, hne, List.length_append, Nat.add_assoc]

private theorem findLabel_old_exit (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hPost : ∃ tail, post = .label lp.lExit :: tail) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lExit = some (pre.length + lp.toInstrs.length) := by
  obtain ⟨tail, rfl⟩ := hPost
  have h1 : lp.lExit ∉ labelsOf (pre ++ lp.toInstrs) := by
    simp only [labelsOf_append, labelsOf_cons, Backend.labelOf, List.nodup_append,
      List.nodup_cons] at hNodup
    exact fun hm => hNodup.2.2 _ (by simpa [labelsOf_append] using hm) _ List.mem_cons_self rfl
  rw [findLabel_append_notin h1]; simp [findLabel, List.length_append]

public theorem runInit (hSafe : LoopSafe width pre lp post) {fuel : Nat} {st : State Nat width}
    {out : Returned width} (hpc : st.pc = pre.length)
    (hrun :
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) = some (.returned out)) :
    ∃ fuel₁ st₁,
      fuel₁ < fuel ∧
        runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
        st₁.pc = pre.length + lp.initInstrs.length ∧
        Agree width (scratch lp) st st₁ ∧
        st₁.vals lp.counter = BitVec.ofNat width lp.lo ∧
        (∀ b, lp.bound = some b → st₁.vals b = BitVec.ofNat width lp.hi) := by
  cases hb : lp.bound with
  | none =>
    have hat : (pre ++ lp.toInstrs ++ post)[st.pc]? = some (.mov lp.counter (.imm lp.lo)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov setting hat) hrun
    exact
      ⟨f1, _, hlt1, hr1, by simp [hpc, Loop.initInstrs, hb],
        ⟨fun x hx => by simp [setVal, show x ≠ lp.counter from fun e => hx (by simp [scratch, e])],
          rfl, rfl, rfl, rfl⟩,
        by simp [setVal, Operand.eval], fun _ h => by cases h⟩
  | some b =>
    have hbne := hSafe.boundNe b hb
    have hat0 : (pre ++ lp.toInstrs ++ post)[st.pc]? = some (.mov b (.imm lp.hi)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov setting hat0) hrun
    have hat1 : (pre ++ lp.toInstrs ++ post)[st.pc + 1]? = some (.mov lp.counter (.imm lp.lo)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f2, hlt2, hr2⟩ := runSteps_step (Backend.step_mov setting hat1) hr1
    exact
      ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, by simp [hpc, Loop.initInstrs, hb],
        ⟨fun x hx => by
          simp [setVal, show x ≠ lp.counter from fun e => hx (by simp [scratch, e]),
            show x ≠ b from fun e => hx (by simp [scratch, guardRegs, hb, e])],
          rfl, rfl, rfl, rfl⟩,
        by simp [setVal, Operand.eval], fun _ h => by
        cases Option.some.inj h; simp [setVal, hbne.1, Operand.eval]⟩

public theorem runStepToHead (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hSafe : LoopSafe width pre lp post) {k fuel : Nat} {st : State Nat width}
    {out : Returned width}
    (hpc : st.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length + lp.body.length)
    (hc : st.vals lp.counter = BitVec.ofNat width (lp.lo + k))
    (hrun :
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) = some (.returned out)) :
    ∃ fuel₁ st₁,
      fuel₁ < fuel ∧
        runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
        st₁.pc = pre.length + lp.initInstrs.length ∧
        Agree width (scratch lp) st st₁ ∧
        st₁.vals lp.counter = BitVec.ofNat width (lp.lo + (k + 1)) ∧
        (∀ b, lp.bound = some b → st₁.vals b = st.vals b) := by
  let pfx := pre ++ lp.initInstrs ++ lp.guardInstrs ++ lp.body
  have hpfx : st.pc = pfx.length := by simpa [pfx, List.length_append, Nat.add_assoc] using hpc
  have hcode : pre ++ lp.toInstrs ++ post = pfx ++ lp.stepInstrs ++ post := by
    simp [pfx, Loop.toInstrs, List.append_assoc]
  have hat0 :
    (pre ++ lp.toInstrs ++ post)[st.pc]? =
      some (.bin lp.counter .add (.loc lp.counter) (.imm 1)) := by
    rw [hcode, hpfx]; exact getElem?_mid pfx lp.stepInstrs post (i := 0) (by simp [Loop.stepInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_bin setting hat0) hrun
  have hat1 : (pre ++ lp.toInstrs ++ post)[st.pc + 1]? = some (.jmp lp.lHead) := by
    rw [hcode, hpfx]; exact getElem?_mid pfx lp.stepInstrs post (i := 1) (by simp [Loop.stepInstrs])
  let nextVal :=
    Flat.BinOp.add.eval (Operand.eval st.vals (.loc lp.counter)) (Operand.eval st.vals (.imm 1))
  let stMid : State Nat width :=
    { st with
      pc := st.pc + 1, vals := setVal st.vals lp.counter nextVal }
  have hst1 := Backend.step_jmp setting (state := stMid) hat1;
  rw [State.jump, findLabel_old_head pre lp post hNodup] at hst1
  obtain ⟨f2, hlt2, hr2⟩ := runSteps_step hst1 (by simpa [stMid, State.next] using hr1)
  exact
    ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, rfl,
      ⟨fun x hx => by
        simp [stMid, setVal, show x ≠ lp.counter from fun e => hx (by simp [scratch, e])], rfl, rfl,
        rfl, rfl⟩,
      by
      simp [stMid, nextVal, setVal, Flat.BinOp.eval, Operand.eval, hc, ← BitVec.ofNat_add,
        Nat.add_assoc],
      fun b hb => by simp [stMid, setVal, (hSafe.boundNe b hb).1]⟩

public theorem runGuard_exec (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hSafe : LoopSafe width pre lp post) (hPost : ∃ tail, post = .label lp.lExit :: tail)
    {n fuel : Nat} {st : State Nat width} {out : Returned width}
    (hpc : st.pc = pre.length + lp.initInstrs.length) (hn : n < 2 ^ width)
    (hc : st.vals lp.counter = BitVec.ofNat width n)
    (hb : ∀ b, lp.bound = some b → st.vals b = BitVec.ofNat width lp.hi)
    (hrun :
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) = some (.returned out)) :
    (n < lp.hi →
        ∃ fuel₁ st₁,
          fuel₁ < fuel ∧
            runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) =
              some (.returned out) ∧
            st₁.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length ∧
            Agree width (guardRegs lp) st st₁ ∧
            st₁.vals lp.counter = BitVec.ofNat width n ∧
            (∀ b, lp.bound = some b → st₁.vals b = BitVec.ofNat width lp.hi)) ∧
      (¬n < lp.hi →
        ∃ fuel₁ st₁,
          fuel₁ < fuel ∧
            runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) =
              some (.returned out) ∧
            st₁.pc = pre.length + lp.toInstrs.length ∧ Agree width (scratch lp) st st₁) := by
  let pfx := pre ++ lp.initInstrs
  have hpfx : pfx.length = pre.length + lp.initInstrs.length := by simp [pfx, List.length_append]
  have hat :
    ∀ k (s : State Nat width) (instr : Instr Nat),
      k < lp.guardInstrs.length →
        s.pc = pfx.length + k →
        lp.guardInstrs[k]? = some instr → (pre ++ lp.toInstrs ++ post)[s.pc]? = some instr :=
    fun k s instr hk hpc' hi => by
    rw [hpc',
      show pre ++ lp.toInstrs ++ post = pfx ++ lp.guardInstrs ++ (lp.body ++ lp.stepInstrs ++ post)
        by simp [pfx, Loop.toInstrs, List.append_assoc]];
    exact (getElem?_mid pfx lp.guardInstrs _ hk).trans hi
  obtain ⟨f1, hlt1, hr1⟩ :=
    runSteps_step
      (Backend.step_label setting
        (hat 0 st (.label lp.lHead) (by simp [Loop.guardInstrs]) (by simp [hpc, hpfx])
          (by simp [Loop.guardInstrs])))
      hrun
  let st1 : State Nat width := { st with pc := st.pc + 1 }
  obtain ⟨f2, hlt2, hr2⟩ :=
    runSteps_step
      (Backend.step_bin setting
        (hat 1 st1 (.bin lp.test .ult (.loc lp.counter) lp.boundOp) (by simp [Loop.guardInstrs])
          (by simp [st1, hpc, hpfx]) (by simp [Loop.guardInstrs])))
      (by simpa [st1, State.next] using hr1)
  let testVal :=
    Flat.BinOp.ult.eval (Operand.eval st1.vals (.loc lp.counter)) (Operand.eval st1.vals lp.boundOp)
  let st2 : State Nat width :=
    { st1 with
      pc := st1.pc + 1, vals := setVal st1.vals lp.test testVal }
  have hpc2 : st2.pc = pre.length + lp.initInstrs.length + 2 := by simp [st2, st1, hpc]
  have hc2 : st2.vals lp.counter = BitVec.ofNat width n := by
    simp [st2, st1, setVal, hSafe.counterNeTest, hc]
  have hb2 : ∀ b, lp.bound = some b → st2.vals b = BitVec.ofNat width lp.hi := fun b hbeq => by
    simp [st2, st1, setVal, (hSafe.boundNe b hbeq).2, hb b hbeq]
  have hbo : Operand.eval st2.vals lp.boundOp = BitVec.ofNat width lp.hi := by
    cases hlp : lp.bound <;> simp [Loop.boundOp, hlp, Operand.eval, hb2]
  have heval :
    Cmp.eval .ult (Operand.eval st2.vals (.loc lp.counter)) (Operand.eval st2.vals lp.boundOp) =
      decide (n < lp.hi) := by
    rw [hbo];
    simp [Operand.eval, hc2, Cmp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt hSafe.hiLt]
  have hjcmp :=
    Backend.step_jcmp setting
      (hat 2 st2 (.jcmp .ult (.loc lp.counter) lp.boundOp lp.lThen) (by simp [Loop.guardInstrs])
        (by simp [hpc2, hpfx]) (by simp [Loop.guardInstrs]))
  rw [heval] at hjcmp
  have hgr : Agree width (guardRegs lp) st st2 :=
    ⟨fun x hx => by
      simp [st2, st1, setVal, show x ≠ lp.test from fun e => hx (by simp [guardRegs, e])], rfl, rfl,
      rfl, rfl⟩
  have hr2' :
    runSteps setting (pre ++ lp.toInstrs ++ post) f2 (.running st2) = some (.returned out) := by
    simpa [st2, State.next] using hr2
  constructor
  · intro hlt
    simp only [decide_eq_true hlt, ↓reduceIte, State.jump,
      findLabel_old_then pre lp post hNodup] at hjcmp
    obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp hr2'
    let off :=
      match lp.lAfter with
      | none => 4
      | some _ => 5
    let st3 : State Nat width := { st2 with pc := pre.length + lp.initInstrs.length + off }
    obtain ⟨f4, hlt4, hr4⟩ :=
      runSteps_step
        (Backend.step_label setting
          (hat off st3 (.label lp.lThen)
            (by cases hla : lp.lAfter <;> simp [off, Loop.guardInstrs, hla]) (by simp [st3, hpfx])
            (by cases hla : lp.lAfter <;> simp [off, Loop.guardInstrs, hla])))
        (by cases hla : lp.lAfter <;> simpa [st3, off, hla] using hr3)
    cases hla : lp.lAfter with
    | none =>
      exact
        ⟨f4, _, by omega, hr4, by simp [st3, off, Loop.guardInstrs, hla],
          ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩, hc2, hb2⟩
    | some la =>
      let st4 : State Nat width := { st3 with pc := st3.pc + 1 }
      obtain ⟨f5, hlt5, hr5⟩ :=
        runSteps_step
          (Backend.step_label setting
            (hat 6 st4 (.label la) (by simp [Loop.guardInstrs, hla])
              (by simp [st4, st3, off, hpfx, hla]) (by simp [Loop.guardInstrs, hla])))
          (by simpa [st4, State.next] using hr4)
      exact
        ⟨f5, _, by omega, hr5, by simp [st4, st3, off, Loop.guardInstrs, hla],
          ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩, hc2, hb2⟩
  · intro hnlt
    simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte] at hjcmp
    obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp hr2'
    let st3 : State Nat width := { st2 with pc := st2.pc + 1 }
    have hjmp :=
      Backend.step_jmp setting
        (hat 3 st3 (.jmp lp.lExit) (by simp [Loop.guardInstrs]) (by simp [st3, hpc2, hpfx])
          (by simp [Loop.guardInstrs]))
    rw [State.jump, findLabel_old_exit pre lp post hNodup hPost] at hjmp
    obtain ⟨f4, hlt4, hr4⟩ := runSteps_step hjmp (by simpa [st3, State.next] using hr3)
    exact
      ⟨f4, _, by omega, hr4, rfl,
        agree_mono (fun _ hx => List.mem_cons_of_mem _ hx)
          ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩⟩

end LoopExec

end Millipede.Backend.Unroll

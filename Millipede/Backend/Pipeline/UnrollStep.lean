module

public import Millipede.Backend.Pipeline.UnrollCore

/-!
# Loop unrolling: lockstep execution and guard traces

`UnrollStep` provides label-renaming and `findLabel` lemmas, the state-agreement invariant
`Agree`, single-step lockstep simulation `step_lockstep`, and bounded trace lemmas (`runInit`,
`runStepToHead`, `runGuard_exec`) for a constant-bound loop.
-/

@[expose] public section

namespace Millipede.Backend.Unroll

open Millipede.Lin

/-! ## Labels and lookup lemmas -/

theorem labelsOf_nil : labelsOf [] = [] := rfl

theorem labelsOf_cons (i : Instr Nat) (xs : List (Instr Nat)) :
    labelsOf (i :: xs) = match Backend.labelOf i with
      | some l => l :: labelsOf xs | none => labelsOf xs := by
  cases h : Backend.labelOf i <;> simp [labelsOf, h]

theorem labelsOf_append (xs ys : List (Instr Nat)) :
    labelsOf (xs ++ ys) = labelsOf xs ++ labelsOf ys := List.filterMap_append

theorem labelOf_rename (f : Nat → Nat) (i : Instr Nat) :
    Backend.labelOf (renameInstrLabels f i) = (Backend.labelOf i).map f := by
  cases i <;> rfl

theorem labelsOf_map_rename (f : Nat → Nat) (xs : List (Instr Nat)) :
    labelsOf (xs.map (renameInstrLabels f)) = (labelsOf xs).map f := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, labelsOf_cons, labelsOf_cons, labelOf_rename]
    cases Backend.labelOf i <;> simp [ih]

theorem labelsOf_init (lp : Loop) : labelsOf lp.initInstrs = [] := by
  cases h : lp.bound <;> simp [Loop.initInstrs, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

theorem labelsOf_guard (lp : Loop) : labelsOf lp.guardInstrs = loopLabels lp := by
  cases h : lp.lAfter <;>
    simp [Loop.guardInstrs, loopLabels, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

theorem labelsOf_step (lp : Loop) : labelsOf lp.stepInstrs = [] := rfl

theorem labelsOf_toInstrs (lp : Loop) :
    labelsOf lp.toInstrs = loopLabels lp ++ labelsOf lp.body := by
  rw [Loop.toInstrs, labelsOf_append, labelsOf_append, labelsOf_append,
    labelsOf_init, labelsOf_guard, labelsOf_step]
  simp

theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left h]

theorem findLabel_mem_labelsOf {xs : List (Instr Nat)} {l pc : Nat}
    (h : findLabel xs l = some pc) : l ∈ labelsOf xs ∧ pc < xs.length := by
  induction xs generalizing pc with
  | nil => simp [findLabel] at h
  | cons i rest ih =>
    rw [Backend.findLabel_cons] at h
    split at h
    · rename_i hl
      rw [labelsOf_cons, hl]; cases hpc : pc <;> simp_all
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hmem, hlt⟩ := ih hq
      refine ⟨?_, by simp; omega⟩
      rw [labelsOf_cons]; cases Backend.labelOf i <;> simp [hmem]

theorem findLabel_append_mem {xs ys : List (Instr Nat)} {l : Nat} (h : l ∈ labelsOf xs) :
    findLabel (xs ++ ys) l = findLabel xs l := by
  induction xs with
  | nil => simp [labelsOf] at h
  | cons i rest ih =>
    rw [List.cons_append, Backend.findLabel_cons, Backend.findLabel_cons]
    split
    · rfl
    · rename_i hne; rw [labelsOf_cons] at h
      have h' : l ∈ labelsOf rest := by
        cases hi : Backend.labelOf i with
        | none => simpa [hi] using h
        | some a =>
          rw [hi] at h hne
          rcases List.mem_cons.mp h with rfl | hr
          · exact False.elim (hne rfl)
          · exact hr
      rw [ih h']

theorem findLabel_append_notin {xs ys : List (Instr Nat)} {l : Nat} (h : l ∉ labelsOf xs) :
    findLabel (xs ++ ys) l = (findLabel ys l).map (xs.length + ·) := by
  induction xs with
  | nil => simp
  | cons i rest ih =>
    rw [labelsOf_cons] at h
    have hne : Backend.labelOf i ≠ some l := fun hr => h (by simp [hr])
    have hrest : l ∉ labelsOf rest := fun hr => h (by cases _hi : Backend.labelOf i <;> simp_all)
    rw [List.cons_append, Backend.findLabel_cons, ite_eq_right_iff.mpr fun e => absurd e hne, ih hrest]
    cases findLabel ys l <;> simp; omega

theorem findLabel_rename_mem {f : Nat → Nat} {body : List (Instr Nat)}
    (hInj : ((labelsOf body).map f).Nodup) {l : Nat} (hl : l ∈ labelsOf body) :
    findLabel (body.map (renameInstrLabels f)) (f l) = findLabel body l := by
  induction body with
  | nil => simp [labelsOf] at hl
  | cons i rest ih =>
    rw [List.map_cons, Backend.findLabel_cons, Backend.findLabel_cons, labelOf_rename]
    cases hi : Backend.labelOf i with
    | none =>
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      rw [ih (by simpa [labelsOf_cons, hi] using hInj) (by simpa [labelsOf_cons, hi] using hl)]
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      simp only [labelsOf_cons, hi, List.map_cons, List.nodup_cons, List.mem_map,
        List.mem_cons] at hInj hl
      rcases hl with rfl | hl
      · simp
      · have hne1 : f a ≠ f l := fun eq => hInj.1 ⟨l, hl, eq.symm⟩
        have hne2 : a ≠ l := fun eq => hne1 (congrArg f eq)
        simp [hne1, hne2, ih hInj.2 hl]

/-! ## State agreement and lockstep execution -/

/-- Two states agree on memory, world, cost, call count, and all locations outside `mask`. All
fields are proofs. -/
structure Agree (width : Nat) (mask : List Nat) (s₁ s₂ : State Nat width) : Prop where
  vals : ∀ x, x ∉ mask → s₁.vals x = s₂.vals x
  mem : s₁.mem = s₂.mem
  world : s₁.world = s₂.world
  cost : s₁.cost = s₂.cost
  calls : s₁.calls = s₂.calls

theorem agree_mono {width : Nat} {m₁ m₂ : List Nat} {s₁ s₂ : State Nat width}
    (sub : ∀ x, x ∈ m₁ → x ∈ m₂) (h : Agree width m₁ s₁ s₂) : Agree width m₂ s₁ s₂ :=
  ⟨fun x hx => h.vals x fun hx1 => hx (sub x hx1), h.mem, h.world, h.cost, h.calls⟩

theorem agree_trans {width : Nat} {mask : List Nat} {a b c : State Nat width}
    (h1 : Agree width mask a b) (h2 : Agree width mask b c) : Agree width mask a c :=
  ⟨fun x hx => (h1.vals x hx).trans (h2.vals x hx), h1.mem.trans h2.mem, h1.world.trans h2.world,
    h1.cost.trans h2.cost, h1.calls.trans h2.calls⟩

theorem agree_symm {width : Nat} {mask : List Nat} {a b : State Nat width}
    (h : Agree width mask a b) : Agree width mask b a :=
  ⟨fun x hx => (h.vals x hx).symm, h.mem.symm, h.world.symm, h.cost.symm, h.calls.symm⟩

theorem eval_agree {width : Nat} {mask : List Nat} {v₁ v₂ : Nat → Word width}
    {op : Operand Nat} (huses : ∀ r ∈ Backend.operandLocs op, r ∉ mask)
    (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) : Operand.eval v₁ op = Operand.eval v₂ op := by
  cases op with
  | loc l => exact hvals l (huses l (by simp [Backend.operandLocs]))
  | imm _ => rfl

theorem evalList_agree {width : Nat} {mask : List Nat} {v₁ v₂ : Nat → Word width}
    {ops : List (Operand Nat)} (huses : ∀ r ∈ ops.flatMap Backend.operandLocs, r ∉ mask)
    (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) : Operand.evalList v₁ ops = Operand.evalList v₂ ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [Operand.evalList, List.map_cons, List.cons.injEq]
    exact ⟨eval_agree (fun r hr => huses r (by simp [hr])) hvals,
      ih (fun r hr => huses r (by simp [hr]))⟩

theorem setVal_agree {width : Nat} {mask : List Nat} {v₁ v₂ : Nat → Word width}
    (dst : Nat) (val : Word width) (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) :
    ∀ x, x ∉ mask → setVal v₁ dst val x = setVal v₂ dst val x := by
  intro x hx; simp only [setVal]; split
  · rfl
  · exact hvals x hx

theorem setVals_agree {width : Nat} {mask : List Nat} {v₁ v₂ v₁' : Nat → Word width}
    {dsts : List Nat} {values : List (Word width)}
    (h₁ : setVals v₁ dsts values = some v₁') (hvals : ∀ x, x ∉ mask → v₁ x = v₂ x) :
    ∃ v₂', setVals v₂ dsts values = some v₂' ∧ ∀ x, x ∉ mask → v₁' x = v₂' x := by
  induction dsts generalizing v₁ v₂ values with
  | nil => cases values with
    | nil => simp [setVals] at h₁; subst h₁; exact ⟨v₂, rfl, hvals⟩
    | cons _ _ => simp [setVals] at h₁
  | cons d ds ih => cases values with
    | nil => simp [setVals] at h₁
    | cons w ws => exact ih h₁ (setVal_agree d w hvals)

theorem step_preserves_vals {width : Nat} {setting : Setting Nat width}
    {code : List (Instr Nat)} {st st' : State Nat width} {oi : Instr Nat} {x : Nat}
    (hnocall : match oi with | .call _ _ _ _ => False | _ => True)
    (hat : code[st.pc]? = some oi)
    (hstep : step setting code st = some (.running st'))
    (hndef : ∀ r ∈ Backend.defsOf oi, r ≠ x) :
    st'.vals x = st.vals x := by
  cases oi
  case call => exact False.elim hnocall
  all_goals
    unfold step at hstep; rw [hat] at hstep; dsimp only at hstep
    simp only [Backend.defsOf, List.mem_singleton, forall_eq] at hndef
    repeat' split at hstep
    all_goals simp only [State.next, State.jump, Option.map_eq_some_iff, Option.some.injEq,
      Config.running.injEq, reduceCtorEq] at hstep
    all_goals try obtain ⟨_, hset, rfl⟩ := hstep
    all_goals try obtain rfl := hstep
    all_goals try exact Backend.setVals_other hset (by simp [Ne.symm hndef])
    all_goals try simp [setVal, Ne.symm hndef]
    all_goals rfl

private theorem step_lockstep_mem {width : Nat} {setting : Setting Nat width}
    {oldCode newCode : List (Instr Nat)} {f : Nat → Nat}
    {oi : Instr Nat} {oldSt newSt : State Nat width} {mask : List Nat} {cfg : Config Nat width}
    (hmemInstr : match oi with
      | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. =>
        True
      | _ => False)
    (hold : oldCode[oldSt.pc]? = some oi)
    (hnew : newCode[newSt.pc]? = some (renameInstrLabels f oi))
    (hstep : step setting oldCode oldSt = some cfg)
    (huses : ∀ r ∈ Backend.usesOf oi, r ∉ mask)
    (hagree : Agree width mask oldSt newSt) :
    (∀ out, cfg = .returned out → step setting newCode newSt = some (.returned out)) ∧
    (∀ oldSt', cfg = .running oldSt' →
      oldSt'.pc = oldSt.pc + 1 ∧ ∃ newSt',
        step setting newCode newSt = some (.running newSt') ∧
        newSt'.pc = newSt.pc + 1 ∧ Agree width mask oldSt' newSt') := by
  have ⟨hvals, hmem, hworld, hcost, hcalls⟩ := hagree
  cases oi with
  | mov d src =>
    rw [Backend.step_mov setting hold] at hstep; cases hstep
    have hev := eval_agree huses hvals
    have hns : step setting newCode newSt = some (newSt.next (setVal newSt.vals d (Operand.eval oldSt.vals src))) := by
      rw [Backend.step_mov setting hnew, hev]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨setVal_agree d _ hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | bin d op lhs rhs =>
    rw [Backend.step_bin setting hold] at hstep; cases hstep
    have hl := eval_agree (op := lhs) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hr := eval_agree (op := rhs) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hns : step setting newCode newSt = some (newSt.next (setVal newSt.vals d
        (op.eval (Operand.eval oldSt.vals lhs) (Operand.eval oldSt.vals rhs)))) := by
      rw [Backend.step_bin setting hnew, hl, hr]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨setVal_agree d _ hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | frameAddr d off =>
    rw [Backend.step_frameAddr setting hold] at hstep; cases hstep
    have hns : step setting newCode newSt = some (newSt.next (setVal newSt.vals d
        (BitVec.ofNat width (setting.dataAddr + off)))) := by
      rw [Backend.step_frameAddr setting hnew]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨setVal_agree d _ hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | load d w addr off =>
    rw [Backend.step_load setting hold] at hstep
    have ha := eval_agree huses hvals
    obtain ⟨val, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hns : step setting newCode newSt = some (newSt.next (setVal newSt.vals d val)) := by
      rw [Backend.step_load setting hnew, ← hmem, ← ha, hload]; rfl
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨setVal_agree d _ hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | store w addr off src =>
    rw [Backend.step_store setting hold] at hstep
    have ha := eval_agree (op := addr) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hs := eval_agree (op := src) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    obtain ⟨m', hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hns : step setting newCode newSt = some (.running { newSt with pc := newSt.pc + 1, mem := m' }) := by
      rw [Backend.step_store setting hnew, ← hmem, ← ha, ← hs, hst]; rfl
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨hvals, rfl, hworld, hcost, hcalls⟩⟩)⟩
  | loadIdx d w base idx scale off =>
    rw [Backend.step_loadIdx setting hold] at hstep
    have hb := eval_agree (op := base) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hi := eval_agree (op := idx) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    obtain ⟨val, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hns : step setting newCode newSt = some (newSt.next (setVal newSt.vals d val)) := by
      rw [Backend.step_loadIdx setting hnew, ← hmem, ← hb, ← hi, hload]; rfl
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨setVal_agree d _ hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | storeIdx w base idx scale off src =>
    rw [Backend.step_storeIdx setting hold] at hstep
    have hb := eval_agree (op := base) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hi := eval_agree (op := idx) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hs := eval_agree (op := src) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    obtain ⟨m', hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hns : step setting newCode newSt = some (.running { newSt with pc := newSt.pc + 1, mem := m' }) := by
      rw [Backend.step_storeIdx setting hnew, ← hmem, ← hb, ← hi, ← hs, hst]; rfl
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨hvals, rfl, hworld, hcost, hcalls⟩⟩)⟩
  | call _ _ _ | syscall _ _ | label _ | tick _ | jmp _ | jnz _ _ | jcmp _ _ _ _ | ret _ =>
    exact False.elim hmemInstr

private theorem step_lockstep_call {width : Nat} {setting : Setting Nat width}
    {oldCode newCode : List (Instr Nat)} {f : Nat → Nat}
    {oi : Instr Nat} {oldSt newSt : State Nat width} {mask : List Nat} {cfg : Config Nat width}
    (hcallInstr : match oi with | .call .. | .syscall .. | .label _ | .tick _ => True | _ => False)
    (hold : oldCode[oldSt.pc]? = some oi)
    (hnew : newCode[newSt.pc]? = some (renameInstrLabels f oi))
    (hstep : step setting oldCode oldSt = some cfg)
    (huses : ∀ r ∈ Backend.usesOf oi, r ∉ mask)
    (hagree : Agree width mask oldSt newSt) :
    (∀ out, cfg = .returned out → step setting newCode newSt = some (.returned out)) ∧
    (∀ oldSt', cfg = .running oldSt' →
      oldSt'.pc = oldSt.pc + 1 ∧ ∃ newSt',
        step setting newCode newSt = some (.running newSt') ∧
        newSt'.pc = newSt.pc + 1 ∧ Agree width mask oldSt' newSt') := by
  have ⟨hvals, hmem, hworld, hcost, hcalls⟩ := hagree
  cases oi with
  | call sym args dsts =>
    rw [Backend.step_call setting hold] at hstep
    have ha := evalList_agree huses hvals
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hstep
    obtain ⟨outcome, hcall, vals₁', hset, rfl⟩ := hstep
    have hsurv : ∀ x, x ∉ mask →
        (if setting.clobbered x then setting.junk (oldSt.calls + 1) x else oldSt.vals x) =
        (if setting.clobbered x then setting.junk (newSt.calls + 1) x else newSt.vals x) := by
      intro x hx; rw [hcalls]; split
      · rfl
      · exact hvals x hx
    obtain ⟨vals₂', hset', hvals'⟩ := setVals_agree hset hsurv
    have hns : step setting newCode newSt = some (.running
        { pc := newSt.pc + 1, vals := vals₂', mem := outcome.mem, world := outcome.world,
          cost := newSt.cost, calls := newSt.calls + 1 }) := by
      rw [Backend.step_call setting hnew, ← hworld, ← hmem, ← ha, hcall]; simp [hset']
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨hvals', rfl, rfl, hcost, by simp [hcalls]⟩⟩)⟩
  | syscall args dst =>
    rw [Backend.step_syscall setting hold] at hstep
    have ha := evalList_agree huses hvals
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hstep
    obtain ⟨outcome, hcall, vals₁', hset, rfl⟩ := hstep
    obtain ⟨vals₂', hset', hvals'⟩ := setVals_agree hset hvals
    have hns : step setting newCode newSt = some (.running
        { pc := newSt.pc + 1, vals := vals₂', mem := outcome.mem, world := outcome.world,
          cost := newSt.cost, calls := newSt.calls + 1 }) := by
      rw [Backend.step_syscall setting hnew, ← hworld, ← hmem, ← ha, hcall]; simp [hset']
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, hns, rfl, ⟨hvals', rfl, rfl, hcost, by simp [hcalls]⟩⟩)⟩
  | label _ =>
    rw [Backend.step_label setting hold] at hstep; cases hstep
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, Backend.step_label setting hnew, rfl, ⟨hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | tick _ =>
    rw [Backend.step_tick setting hold] at hstep; cases hstep
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact ⟨rfl, _, Backend.step_tick setting hnew, rfl, ⟨hvals, hmem, hworld, by simp [hcost], hcalls⟩⟩)⟩
  | mov _ _ | bin _ _ _ _ | frameAddr _ _ | load _ _ _ _ | store _ _ _ _
  | loadIdx _ _ _ _ _ _ | storeIdx _ _ _ _ _ _ | jmp _ | jnz _ _ | jcmp _ _ _ _ | ret _ =>
    exact False.elim hcallInstr

/-- Lockstep execution of one instruction `oi` in `oldCode` and `renameInstrLabels f oi` in
`newCode` under `Agree width mask`. -/
theorem step_lockstep {width : Nat} {setting : Setting Nat width}
    {oldCode newCode : List (Instr Nat)} {f : Nat → Nat}
    {oi : Instr Nat} {oldSt newSt : State Nat width} {mask : List Nat} {cfg : Config Nat width}
    (hold : oldCode[oldSt.pc]? = some oi)
    (hnew : newCode[newSt.pc]? = some (renameInstrLabels f oi))
    (hstep : step setting oldCode oldSt = some cfg)
    (huses : ∀ r ∈ Backend.usesOf oi, r ∉ mask)
    (hagree : Agree width mask oldSt newSt) :
    (∀ out, cfg = .returned out → step setting newCode newSt = some (.returned out)) ∧
    (∀ oldSt', cfg = .running oldSt' →
      (oldSt'.pc = oldSt.pc + 1 ∧
       ∃ newSt', step setting newCode newSt = some (.running newSt') ∧
         newSt'.pc = newSt.pc + 1 ∧ Agree width mask oldSt' newSt') ∨
      (∃ t ∈ jumpTargetsInstr oi, findLabel oldCode t = some oldSt'.pc ∧
         Agree width mask oldSt' newSt ∧
         ∀ npc, findLabel newCode (f t) = some npc →
           step setting newCode newSt = some (.running { newSt with pc := npc }))) := by
  have ⟨hvals, hmem, hworld, hcost, hcalls⟩ := hagree
  cases oi with
  | jmp l =>
    rw [Backend.step_jmp setting hold] at hstep
    obtain ⟨pc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact ⟨(fun _ h => by cases h), fun _ h => .inr (by
      cases h; exact ⟨l, by simp [jumpTargetsInstr], hfind, ⟨hvals, hmem, hworld, hcost, hcalls⟩,
        fun npc hfn => by rw [Backend.step_jmp setting hnew]; simp [State.jump, hfn]⟩)⟩
  | jnz c l =>
    rw [Backend.step_jnz setting hold] at hstep
    have hc := eval_agree huses hvals
    split at hstep
    · rename_i hnz
      obtain ⟨pc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hstep
      exact ⟨(fun _ h => by cases h), fun _ h => .inr (by
        cases h; exact ⟨l, by simp [jumpTargetsInstr], hfind, ⟨hvals, hmem, hworld, hcost, hcalls⟩,
          fun npc hfn => by
            rw [Backend.step_jnz setting hnew, ← hc]
            split
            · simp [State.jump, hfn]
            · contradiction⟩)⟩
    · rename_i hnz
      cases hstep
      have hns : step setting newCode newSt = some (newSt.next newSt.vals) := by
        rw [Backend.step_jnz setting hnew, ← hc]
        split
        · contradiction
        · rfl
      exact ⟨(fun _ h => by cases h), fun _ h => .inl (by cases h; exact ⟨rfl, _, hns, rfl,
        ⟨hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | jcmp cmp lhs rhs l =>
    rw [Backend.step_jcmp setting hold] at hstep
    have hl := eval_agree (op := lhs) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    have hr := eval_agree (op := rhs) (fun r hr => huses r (by simp [Backend.usesOf, hr])) hvals
    split at hstep
    · rename_i hcmp
      obtain ⟨pc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hstep
      exact ⟨(fun _ h => by cases h), fun _ h => .inr (by
        cases h; exact ⟨l, by simp [jumpTargetsInstr], hfind, ⟨hvals, hmem, hworld, hcost, hcalls⟩,
          fun npc hfn => by rw [Backend.step_jcmp setting hnew, ← hl, ← hr]; simp [hcmp, State.jump, hfn]⟩)⟩
    · rename_i hcmp
      cases hstep
      have hns : step setting newCode newSt = some (newSt.next newSt.vals) := by
        rw [Backend.step_jcmp setting hnew, ← hl, ← hr]; simp [hcmp]
      exact ⟨(fun _ h => by cases h), fun _ h => .inl (by cases h; exact ⟨rfl, _, hns, rfl,
        ⟨hvals, hmem, hworld, hcost, hcalls⟩⟩)⟩
  | ret vals =>
    rw [Backend.step_ret setting hold] at hstep; cases hstep
    have hv := evalList_agree huses hvals
    exact ⟨fun out h => by cases h; rw [Backend.step_ret setting hnew, ← hv, ← hmem, ← hworld, ← hcost],
      fun _ h => by cases h⟩
  | call _ _ _ | syscall _ _ | label _ | tick _ =>
    have h := step_lockstep_call trivial hold hnew hstep huses hagree
    exact ⟨h.1, fun _ h' => .inl (h.2 _ h')⟩
  | mov _ _ | bin _ _ _ _ | frameAddr _ _ | load _ _ _ _ | store _ _ _ _
  | loadIdx _ _ _ _ _ _ | storeIdx _ _ _ _ _ _ =>
    have h := step_lockstep_mem trivial hold hnew hstep huses hagree
    exact ⟨h.1, fun _ h' => .inl (h.2 _ h')⟩

/-! ## Loop execution lemmas -/

theorem runSteps_step {width : Nat} {setting : Setting Nat width} {code : List (Instr Nat)}
    {fuel : Nat} {st st' : State Nat width} {out : Returned width}
    (hstep : step setting code st = some (.running st'))
    (hrun : runSteps setting code fuel (.running st) = some (.returned out)) :
    ∃ fuel', fuel' < fuel ∧ runSteps setting code fuel' (.running st') = some (.returned out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f => simp only [runSteps, hstep] at hrun; exact ⟨f, Nat.lt_succ_self f, hrun⟩

theorem runSteps_cons {width : Nat} {setting : Setting Nat width} {code : List (Instr Nat)}
    {st : State Nat width} {cfg : Config Nat width} {out : Returned width}
    (hstep : step setting code st = some cfg)
    (hrest : ∃ fuel, runSteps setting code fuel cfg = some (.returned out)) :
    ∃ fuel', runSteps setting code fuel' (.running st) = some (.returned out) := by
  obtain ⟨fuel, h⟩ := hrest; exact ⟨fuel + 1, by simp [runSteps, hstep, h]⟩

section LoopExec

variable (width : Nat) (setting : Setting Nat width) (pre : List (Instr Nat))
  (lp : Loop) (post : List (Instr Nat))

theorem findLabel_old_head
    (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lHead =
      some (pre.length + lp.initInstrs.length) := by
  have hmem : lp.lHead ∈ loopLabels lp := by simp [loopLabels]
  have h1 : lp.lHead ∉ labelsOf (pre ++ lp.initInstrs) := by
    rw [labelsOf_append, labelsOf_init, List.append_nil]
    have hsub : labelsOf (pre ++ lp.toInstrs ++ post) =
        labelsOf pre ++ loopLabels lp ++ labelsOf lp.body ++ labelsOf post := by
      simp [labelsOf_append, labelsOf_toInstrs, List.append_assoc]
    rw [hsub] at hNodup
    simp only [List.nodup_append] at hNodup
    intro hm; exact hNodup.1.1.2.2 _ hm _ hmem rfl
  rw [show pre ++ lp.toInstrs ++ post =
      (pre ++ lp.initInstrs) ++ (lp.guardInstrs ++ lp.body ++ lp.stepInstrs ++ post) by
        simp [Loop.toInstrs, List.append_assoc]]
  rw [findLabel_append_notin h1]
  simp [Loop.guardInstrs, Backend.findLabel_cons, Backend.labelOf, List.length_append]

theorem findLabel_old_then
    (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lThen =
      some (pre.length + lp.initInstrs.length + (match lp.lAfter with | some _ => 5 | none => 4)) := by
  have hmem : lp.lThen ∈ labelsOf lp.guardInstrs := by
    rw [labelsOf_guard]; simp [loopLabels]
  have hnd : (labelsOf (pre ++ lp.initInstrs) ++ labelsOf lp.guardInstrs).Nodup := by
    have hsub : labelsOf (pre ++ lp.toInstrs ++ post) =
        (labelsOf (pre ++ lp.initInstrs) ++ labelsOf lp.guardInstrs) ++
          labelsOf (lp.body ++ lp.stepInstrs ++ post) := by
      simp [Loop.toInstrs, labelsOf_append, List.append_assoc]
    rw [hsub, List.nodup_append] at hNodup; exact hNodup.1
  have h1 : lp.lThen ∉ labelsOf (pre ++ lp.initInstrs) := by
    rw [List.nodup_append] at hnd; intro hm; exact hnd.2.2 _ hm _ hmem rfl
  have hne : lp.lHead ≠ lp.lThen := by
    have hg := (List.nodup_append.mp hnd).2.1
    cases ha : lp.lAfter with
    | none => simp [Loop.guardInstrs, ha, labelsOf, Backend.labelOf] at hg; exact Ne.symm hg.1
    | some la => simp [Loop.guardInstrs, ha, labelsOf, Backend.labelOf] at hg; exact Ne.symm hg.1.1
  rw [show pre ++ lp.toInstrs ++ post =
      (pre ++ lp.initInstrs) ++ (lp.guardInstrs ++ (lp.body ++ lp.stepInstrs ++ post)) by
        simp [Loop.toInstrs, List.append_assoc]]
  rw [findLabel_append_notin h1, findLabel_append_mem hmem]
  cases ha : lp.lAfter <;>
    simp [Loop.guardInstrs, findLabel, ha, hne, List.length_append, Nat.add_assoc]

theorem findLabel_old_exit
    (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hPost : ∃ tail, post = .label lp.lExit :: tail) :
    findLabel (pre ++ lp.toInstrs ++ post) lp.lExit = some (pre.length + lp.toInstrs.length) := by
  obtain ⟨tail, rfl⟩ := hPost
  have h1 : lp.lExit ∉ labelsOf (pre ++ lp.toInstrs) := by
    simp only [labelsOf_append, labelsOf_cons, Backend.labelOf, List.nodup_append,
      List.nodup_cons] at hNodup
    intro hm
    exact hNodup.2.2 _ (by simpa [labelsOf_append] using hm) _ List.mem_cons_self rfl
  rw [findLabel_append_notin h1]
  simp [findLabel, List.length_append]

theorem runInit (hSafe : LoopSafe width pre lp post)
    {fuel : Nat} {st : State Nat width} {out : Returned width} (hpc : st.pc = pre.length)
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) =
      some (.returned out)) :
    ∃ fuel₁ st₁, fuel₁ < fuel ∧
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
      st₁.pc = pre.length + lp.initInstrs.length ∧ Agree width (scratch lp) st st₁ ∧
      st₁.vals lp.counter = BitVec.ofNat width lp.lo ∧
      (∀ b, lp.bound = some b → st₁.vals b = BitVec.ofNat width lp.hi) := by
  cases hb : lp.bound with
  | none =>
    have hat : (pre ++ lp.toInstrs ++ post)[st.pc]? = some (.mov lp.counter (.imm lp.lo)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov setting hat) hrun
    refine ⟨f1, _, hlt1, hr1, by simp [hpc, Loop.initInstrs, hb],
      ⟨fun x hx => by simp [setVal, show x ≠ lp.counter from fun e => hx (by simp [scratch, e])],
        rfl, rfl, rfl, rfl⟩, by simp [setVal, Operand.eval], fun _ h => by cases h⟩
  | some b =>
    have hbne := hSafe.boundNe b hb
    have hat0 : (pre ++ lp.toInstrs ++ post)[st.pc]? = some (.mov b (.imm lp.hi)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov setting hat0) hrun
    have hat1 : (pre ++ lp.toInstrs ++ post)[st.pc + 1]? = some (.mov lp.counter (.imm lp.lo)) := by
      rw [hpc]; simp [Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f2, hlt2, hr2⟩ := runSteps_step (Backend.step_mov setting hat1) hr1
    refine ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, by simp [hpc, Loop.initInstrs, hb],
      ⟨fun x hx => by
        simp only [setVal]
        split
        · exact False.elim (hx (by simp [scratch, *]))
        · split
          · exact False.elim (hx (by simp [scratch, guardRegs, *]))
          · rfl,
        rfl, rfl, rfl, rfl⟩,
      by simp [setVal, Operand.eval],
      fun b' hb' => by
        cases Option.some.inj hb'
        simp [setVal, hbne.1, Operand.eval]⟩

theorem runStepToHead
    (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hSafe : LoopSafe width pre lp post)
    {k fuel : Nat} {st : State Nat width} {out : Returned width}
    (hpc : st.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length + lp.body.length)
    (hc : st.vals lp.counter = BitVec.ofNat width (lp.lo + k))
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) =
      some (.returned out)) :
    ∃ fuel₁ st₁, fuel₁ < fuel ∧
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
      st₁.pc = pre.length + lp.initInstrs.length ∧ Agree width (scratch lp) st st₁ ∧
      st₁.vals lp.counter = BitVec.ofNat width (lp.lo + (k + 1)) ∧
      (∀ b, lp.bound = some b → st₁.vals b = st.vals b) := by
  let pfx := pre ++ lp.initInstrs ++ lp.guardInstrs ++ lp.body
  have hpfx : pfx.length =
      pre.length + lp.initInstrs.length + lp.guardInstrs.length + lp.body.length := by
    simp [pfx, List.length_append, Nat.add_assoc]
  have hcode : pre ++ lp.toInstrs ++ post = pfx ++ lp.stepInstrs ++ post := by
    simp [pfx, Loop.toInstrs, List.append_assoc]
  have hat0 : (pre ++ lp.toInstrs ++ post)[st.pc]? =
      some (.bin lp.counter .add (.loc lp.counter) (.imm 1)) := by
    rw [hcode, hpc, ← hpfx]
    exact getElem?_mid pfx lp.stepInstrs post (i := 0) (by simp [Loop.stepInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_bin setting hat0) hrun
  have hat1 : (pre ++ lp.toInstrs ++ post)[st.pc + 1]? = some (.jmp lp.lHead) := by
    rw [hcode, hpc, ← hpfx]
    exact getElem?_mid pfx lp.stepInstrs post (i := 1) (by simp [Loop.stepInstrs])
  let nextVal := Flat.BinOp.add.eval (Operand.eval st.vals (.loc lp.counter))
    (Operand.eval st.vals (.imm 1))
  let stMid : State Nat width :=
    { st with pc := st.pc + 1, vals := setVal st.vals lp.counter nextVal }
  have hat1' : (pre ++ lp.toInstrs ++ post)[stMid.pc]? = some (.jmp lp.lHead) := hat1
  have hst1 := Backend.step_jmp setting hat1'
  rw [State.jump, findLabel_old_head pre lp post hNodup] at hst1
  obtain ⟨f2, hlt2, hr2⟩ := runSteps_step hst1 (by simpa [stMid, State.next] using hr1)
  refine ⟨f2, _, Nat.lt_trans hlt2 hlt1, hr2, rfl,
    ⟨fun x hx => by simp [stMid, setVal, show x ≠ lp.counter from fun e => hx (by simp [scratch, e])],
      rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [stMid, nextVal, setVal, Flat.BinOp.eval, Operand.eval, hc, ← BitVec.ofNat_add, Nat.add_assoc]
  · intro b hb; simp [stMid, setVal, (hSafe.boundNe b hb).1]

private theorem runGuard_to_jcmp
    (hSafe : LoopSafe width pre lp post)
    {n fuel : Nat} {st : State Nat width} {out : Returned width}
    (hpc : st.pc = pre.length + lp.initInstrs.length)
    (hn : n < 2 ^ width) (hc : st.vals lp.counter = BitVec.ofNat width n)
    (hb : ∀ b, lp.bound = some b → st.vals b = BitVec.ofNat width lp.hi)
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) =
      some (.returned out)) :
    ∃ f2 st2, f2 < fuel ∧
      runSteps setting (pre ++ lp.toInstrs ++ post) f2 (.running st2) = some (.returned out) ∧
      st2.pc = pre.length + lp.initInstrs.length + 2 ∧
      Agree width (guardRegs lp) st st2 ∧
      st2.vals lp.counter = BitVec.ofNat width n ∧
      (∀ b, lp.bound = some b → st2.vals b = BitVec.ofNat width lp.hi) ∧
      step setting (pre ++ lp.toInstrs ++ post) st2 =
        if decide (n < lp.hi) then State.jump (pre ++ lp.toInstrs ++ post) st2 lp.lThen
        else some (st2.next st2.vals) := by
  let pfx := pre ++ lp.initInstrs
  let sfx := lp.body ++ lp.stepInstrs ++ post
  have hpfx : pfx.length = pre.length + lp.initInstrs.length := by simp [pfx, List.length_append]
  have hcode : pre ++ lp.toInstrs ++ post = pfx ++ lp.guardInstrs ++ sfx := by
    simp [pfx, sfx, Loop.toInstrs, List.append_assoc]
  have hat0 : (pre ++ lp.toInstrs ++ post)[st.pc]? = some (.label lp.lHead) := by
    rw [hcode, hpc, ← hpfx]
    exact getElem?_mid pfx lp.guardInstrs sfx (i := 0) (by simp [Loop.guardInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_label setting hat0) hrun
  let st1 : State Nat width := { st with pc := st.pc + 1 }
  have hat1 : (pre ++ lp.toInstrs ++ post)[st1.pc]? =
      some (.bin lp.test .ult (.loc lp.counter) lp.boundOp) := by
    rw [hcode, show st1.pc = st.pc + 1 from rfl, hpc, ← hpfx]
    exact getElem?_mid pfx lp.guardInstrs sfx (i := 1) (by simp [Loop.guardInstrs])
  obtain ⟨f2, hlt2, hr2⟩ := runSteps_step (Backend.step_bin setting hat1)
    (by simpa [st1, State.next] using hr1)
  let valTest := Flat.BinOp.ult.eval (Operand.eval st1.vals (.loc lp.counter))
    (Operand.eval st1.vals lp.boundOp)
  let st2 : State Nat width := { st1 with pc := st1.pc + 1, vals := setVal st1.vals lp.test valTest }
  have hat2 : (pre ++ lp.toInstrs ++ post)[st2.pc]? =
      some (.jcmp .ult (.loc lp.counter) lp.boundOp lp.lThen) := by
    rw [hcode, show st2.pc = st.pc + 2 from by simp [st2, st1], hpc, ← hpfx]
    exact getElem?_mid pfx lp.guardInstrs sfx (i := 2) (by simp [Loop.guardInstrs])
  have hc2 : st2.vals lp.counter = BitVec.ofNat width n := by
    simp [st2, st1, setVal, hSafe.counterNeTest, hc]
  have hb2 : ∀ b, lp.bound = some b → st2.vals b = BitVec.ofNat width lp.hi := by
    intro b hbeq; simp [st2, st1, setVal, (hSafe.boundNe b hbeq).2, hb b hbeq]
  have hbo : Operand.eval st2.vals lp.boundOp = BitVec.ofNat width lp.hi := by
    cases hlp : lp.bound <;> simp [Loop.boundOp, hlp, Operand.eval, hb2]
  have heval : Cmp.eval .ult (Operand.eval st2.vals (.loc lp.counter))
      (Operand.eval st2.vals lp.boundOp) = decide (n < lp.hi) := by
    rw [hbo]; simp [Operand.eval, hc2, Cmp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hSafe.hiLt]
  have hjcmp := Backend.step_jcmp setting hat2
  rw [heval] at hjcmp
  exact ⟨f2, st2, Nat.lt_trans hlt2 hlt1, by simpa [st2, State.next] using hr2,
    by simp [st2, st1, hpc],
    ⟨fun x hx => by simp [st2, st1, setVal, show x ≠ lp.test from fun e => hx (by simp [guardRegs, e])],
      rfl, rfl, rfl, rfl⟩, hc2, hb2, hjcmp⟩

theorem runGuard_exec
    (hNodup : (labelsOf (pre ++ lp.toInstrs ++ post)).Nodup)
    (hSafe : LoopSafe width pre lp post)
    (hPost : ∃ tail, post = .label lp.lExit :: tail)
    {n fuel : Nat} {st : State Nat width} {out : Returned width}
    (hpc : st.pc = pre.length + lp.initInstrs.length)
    (hn : n < 2 ^ width) (hc : st.vals lp.counter = BitVec.ofNat width n)
    (hb : ∀ b, lp.bound = some b → st.vals b = BitVec.ofNat width lp.hi)
    (hrun : runSteps setting (pre ++ lp.toInstrs ++ post) fuel (.running st) =
      some (.returned out)) :
    (n < lp.hi → ∃ fuel₁ st₁, fuel₁ < fuel ∧
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
      st₁.pc = pre.length + lp.initInstrs.length + lp.guardInstrs.length ∧
      Agree width (guardRegs lp) st st₁ ∧
      st₁.vals lp.counter = BitVec.ofNat width n ∧
      (∀ b, lp.bound = some b → st₁.vals b = BitVec.ofNat width lp.hi)) ∧
    (¬ n < lp.hi → ∃ fuel₁ st₁, fuel₁ < fuel ∧
      runSteps setting (pre ++ lp.toInstrs ++ post) fuel₁ (.running st₁) = some (.returned out) ∧
      st₁.pc = pre.length + lp.toInstrs.length ∧ Agree width (scratch lp) st st₁) := by
  obtain ⟨f2, st2, hlt2, hr2, hpc2, hgr, hc2, hb2, hjcmp⟩ :=
    runGuard_to_jcmp width setting pre lp post hSafe hpc hn hc hb hrun
  let pfx := pre ++ lp.initInstrs
  let sfx := lp.body ++ lp.stepInstrs ++ post
  have hpfx : pfx.length = pre.length + lp.initInstrs.length := by simp [pfx, List.length_append]
  have hcode : pre ++ lp.toInstrs ++ post = pfx ++ lp.guardInstrs ++ sfx := by
    simp [pfx, sfx, Loop.toInstrs, List.append_assoc]
  constructor
  · intro hlt
    simp only [decide_eq_true hlt, ↓reduceIte, State.jump, findLabel_old_then pre lp post hNodup] at hjcmp
    obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp hr2
    cases hla : lp.lAfter with
    | none =>
      let st3 : State Nat width := { st2 with pc := pre.length + lp.initInstrs.length + 4 }
      have hat4 : (pre ++ lp.toInstrs ++ post)[st3.pc]? = some (.label lp.lThen) := by
        rw [hcode, show st3.pc = pfx.length + 4 from by simp [st3, hpfx]]
        exact (getElem?_mid pfx lp.guardInstrs sfx (i := 4) (by simp [Loop.guardInstrs, hla])).trans
          (by simp [Loop.guardInstrs, hla])
      rw [hla] at hr3
      obtain ⟨f4, hlt4, hr4⟩ := runSteps_step (Backend.step_label setting hat4) hr3
      exact ⟨f4, _, by omega, hr4, by simp [st3, Loop.guardInstrs, hla],
        ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩, hc2, hb2⟩
    | some la =>
      let st3 : State Nat width := { st2 with pc := pre.length + lp.initInstrs.length + 5 }
      have hat5 : (pre ++ lp.toInstrs ++ post)[st3.pc]? = some (.label lp.lThen) := by
        rw [hcode, show st3.pc = pfx.length + 5 from by simp [st3, hpfx]]
        exact (getElem?_mid pfx lp.guardInstrs sfx (i := 5) (by simp [Loop.guardInstrs, hla])).trans
          (by simp [Loop.guardInstrs, hla])
      rw [hla] at hr3
      obtain ⟨f4, hlt4, hr4⟩ := runSteps_step (Backend.step_label setting hat5) hr3
      let st4 : State Nat width := { st3 with pc := st3.pc + 1 }
      have hat6 : (pre ++ lp.toInstrs ++ post)[st4.pc]? = some (.label la) := by
        rw [hcode, show st4.pc = pfx.length + 6 from by simp [st4, st3, hpfx]]
        exact (getElem?_mid pfx lp.guardInstrs sfx (i := 6) (by simp [Loop.guardInstrs, hla])).trans
          (by simp [Loop.guardInstrs, hla])
      obtain ⟨f5, hlt5, hr5⟩ := runSteps_step (Backend.step_label setting hat6)
        (by simpa [st4, State.next] using hr4)
      exact ⟨f5, _, by omega, hr5, by simp [st4, st3, Loop.guardInstrs, hla],
        ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩, hc2, hb2⟩
  · intro hnlt
    simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte] at hjcmp
    obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp hr2
    let st3 : State Nat width := { st2 with pc := st2.pc + 1 }
    have hat3 : (pre ++ lp.toInstrs ++ post)[st3.pc]? = some (.jmp lp.lExit) := by
      rw [hcode, show st3.pc = pfx.length + 3 from by simp [st3, hpc2, hpfx]]
      exact (getElem?_mid pfx lp.guardInstrs sfx (i := 3) (by simp [Loop.guardInstrs])).trans
        (by simp [Loop.guardInstrs])
    have hjmp := Backend.step_jmp setting hat3
    rw [State.jump, findLabel_old_exit pre lp post hNodup hPost] at hjmp
    obtain ⟨f4, hlt4, hr4⟩ := runSteps_step hjmp (by simpa [st3, State.next] using hr3)
    exact ⟨f4, _, by omega, hr4, rfl,
      agree_mono (fun _ hx => List.mem_cons_of_mem _ hx)
        ⟨hgr.vals, hgr.mem, hgr.world, hgr.cost, hgr.calls⟩⟩

end LoopExec

end Millipede.Backend.Unroll

module

public import Millipede.Backend.Pipeline.LicmCheck
public import Millipede.Backend.Pipeline.Opt

/-!
# Soundness of loop-invariant code motion

`checkStep_keeps` proves that any single-loop hoisting step accepted by `LicmCheck.checkStep`
preserves every outcome a function returns (`Opt.Keeps`), and `checkStep_ranked` proves that it
preserves `Lin.Ranked`. It also preserves the code's length (`checkStep_length`) and every nonzero
`tick` in order (`checkStep_ticks`).

The simulation `SimState` tracks states of the original and hoisted code: outside the loop the two
codes run in lockstep at equal indices, entering the loop runs the hoisted prefix to establish
`HoistedHolds` while keeping all slots live at the header unchanged, and inside the loop kept
instructions run in lockstep while deleted pure instructions correspond to zero steps because their
results already hold in the target state.
-/

@[expose] public section

namespace Millipede.Backend.LicmSound

open Millipede.Lin
open Millipede.Backend
open Millipede.Backend.LicmCheck

private theorem isSome_getElem?_iff {α : Type} {xs : List α} {i : Nat} :
    (xs[i]?).isSome = true ↔ i < xs.length :=
  ⟨fun h => by obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp h; exact (List.getElem?_eq_some_iff.mp hx).1,
   fun h => by simp [List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩]⟩

/-! ## Length and ticks -/

private theorem code_len_parts {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') :
    (hoistedOf code plan).length + (loop'Of code plan).length = (loopOf code plan).length :=
  filterMask_length (loopOf code plan) plan.mask chk.maskLen

theorem checkStep_length {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') : code'.length = code.length := by
  have chk := checkStep_ok ok
  have h1 := congrArg List.length chk.codeEq
  have h2 := congrArg List.length chk.code'Eq
  simp only [List.length_append] at h1 h2
  have := code_len_parts chk
  omega

private theorem ticksOf_append (xs ys : List (Instr Nat)) :
    Opt.ticksOf (xs ++ ys) = Opt.ticksOf xs ++ Opt.ticksOf ys := by
  simp [Opt.ticksOf, List.filterMap_append]

private theorem ticksOf_cons (x : Instr Nat) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf [x] ++ Opt.ticksOf xs := by
  simpa using ticksOf_append [x] xs

private theorem ticksOf_none_of_pure {xs : List (Instr Nat)}
    (h : ∀ instr ∈ xs, (dstOf instr).isSome) : Opt.ticksOf xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    have hxs := ih fun y hy => h y (.tail _ hy)
    cases x <;> simp_all [dstOf, Opt.ticksOf]

private theorem ticksOf_filterMask_true {xs : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = xs.length)
    (hPure : ∀ instr ∈ filterMask false xs mask, (dstOf instr).isSome) :
    Opt.ticksOf (filterMask true xs mask) = Opt.ticksOf xs := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp_all [filterMask, Opt.ticksOf]
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons k ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      cases k
      · simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at hPure ⊢
        have hx := hPure x (.head _)
        have hxs := ih hk' fun y hy => hPure y (.tail _ hy)
        rw [ticksOf_cons (x := x), hxs]
        cases x <;> simp_all [dstOf, Opt.ticksOf]
      · simp only [filterMask, ↓reduceIte] at hPure ⊢
        rw [ticksOf_cons (x := x) (xs := filterMask true xs ks), ticksOf_cons (x := x) (xs := xs),
          ih hk' hPure]

theorem checkStep_ticks {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') : Opt.ticksOf code' = Opt.ticksOf code := by
  have chk := checkStep_ok ok
  have h1 := congrArg Opt.ticksOf chk.codeEq
  have h2 := congrArg Opt.ticksOf chk.code'Eq
  simp only [ticksOf_append] at h1 h2
  have hpure := checkHoistedSeq_dsts chk.hoistedOk
  rw [h2, h1, ticksOf_none_of_pure hpure]
  simp only [loop'Of, ticksOf_filterMask_true chk.maskLen hpure, List.append_nil]

/-! ## Indexing and labels -/

private theorem code_get_pre {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {pc : Nat} (hpc : pc < (preOf code plan).length) :
    code'[pc]? = code[pc]? := by
  have h1 := congrArg (·[pc]?) chk.codeEq
  have h2 := congrArg (·[pc]?) chk.code'Eq
  rw [List.append_assoc, List.getElem?_append_left hpc] at h1
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hpc] at h2
  rw [h2, h1]

private theorem code_get_post {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {pc : Nat}
    (hpc : (preOf code plan).length + (loopOf code plan).length ≤ pc) :
    code'[pc]? = code[pc]? := by
  have hsum := code_len_parts chk
  have h1 := congrArg (·[pc]?) chk.codeEq
  have h2 := congrArg (·[pc]?) chk.code'Eq
  rw [List.getElem?_append_right (by simp [List.length_append]; omega)] at h1
  rw [List.getElem?_append_right (by simp [List.length_append]; omega)] at h2
  simp only [List.length_append] at h1 h2
  rw [h2, h1, show pc - ((preOf code plan).length + (hoistedOf code plan).length +
    (loop'Of code plan).length) = pc - ((preOf code plan).length + (loopOf code plan).length) by omega]

private theorem code'_get_hoisted {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {k : Nat} (hk : k < (hoistedOf code plan).length) :
    code'[(preOf code plan).length + k]? = (hoistedOf code plan)[k]? := by
  have h2 := congrArg (·[(preOf code plan).length + k]?) chk.code'Eq
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk] at h2
  exact h2

private theorem code_get_loop {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {i : Nat} (hi : i < (loopOf code plan).length) :
    code[(preOf code plan).length + i]? = (loopOf code plan)[i]? := by
  have h1 := congrArg (·[(preOf code plan).length + i]?) chk.codeEq
  rw [List.getElem?_append_left (by simp [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h1
  exact h1

private theorem code'_get_loop' {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {j : Nat} (hj : j < (loop'Of code plan).length) :
    code'[(preOf code plan).length + (hoistedOf code plan).length + j]? =
      (loop'Of code plan)[j]? := by
  have h2 := congrArg (·[(preOf code plan).length + (hoistedOf code plan).length + j]?) chk.code'Eq
  rw [List.append_assoc, List.getElem?_append_right (by simp [List.length_append]),
    List.length_append,
    show (preOf code plan).length + (hoistedOf code plan).length + j -
      ((preOf code plan).length + (hoistedOf code plan).length) = j by omega,
    List.getElem?_append_left hj] at h2
  exact h2

private theorem findLabel_eq_pre {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {l : Nat} (hl : (findLabel (preOf code plan) l).isSome) :
    findLabel code' l = findLabel code l := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hl
  have h1 := congrArg (fun c => findLabel c l) chk.codeEq
  have h2 := congrArg (fun c => findLabel c l) chk.code'Eq
  rw [List.append_assoc, findLabel_append, hp] at h1
  rw [List.append_assoc, List.append_assoc, findLabel_append, hp] at h2
  rw [h2, h1]

private theorem findLabel_eq_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l j : Nat}
    (hl : findLabel (loopOf code plan) l = some j) :
    findLabel code l = some ((preOf code plan).length + j) ∧
      findLabel code' l =
        some ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j) := by
  have hmem : l ∈ (loopOf code plan).filterMap labelOf :=
    (findLabel_isSome_iff _ _).mp (by simp [hl])
  have hPreNone : findLabel (preOf code plan) l = none := by
    have hnot : ¬ (findLabel (preOf code plan) l).isSome := by
      rw [findLabel_isSome_iff]; exact chk.disjointLabels l hmem
    cases h : findLabel (preOf code plan) l
    · rfl
    · simp [h] at hnot
  have noLab := fun i hi => (filterMask_pure_false_none (checkHoistedSeq_dsts chk.hoistedOk) i hi).1
  have hHoistNone : findLabel (hoistedOf code plan) l = none := findLabel_none_of_noLabel noLab l
  have hLoop' : findLabel (loop'Of code plan) l = some (keptBefore plan.mask j) :=
    findLabel_filterMask_true chk.maskLen noLab hl
  have h1 := congrArg (fun c => findLabel c l) chk.codeEq
  have h2 := congrArg (fun c => findLabel c l) chk.code'Eq
  rw [List.append_assoc, findLabel_append, hPreNone, findLabel_append, hl] at h1
  rw [List.append_assoc, List.append_assoc, findLabel_append, hPreNone,
    findLabel_append, hHoistNone, findLabel_append, hLoop'] at h2
  exact ⟨by simpa using h1, by simpa [Nat.add_assoc] using h2⟩

private theorem findLabel_eq_post {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l : Nat}
    (hPre : findLabel (preOf code plan) l = none)
    (hLoop : findLabel (loopOf code plan) l = none) :
    findLabel code' l = findLabel code l := by
  have noLab := fun i hi => (filterMask_pure_false_none (checkHoistedSeq_dsts chk.hoistedOk) i hi).1
  have hHoistNone : findLabel (hoistedOf code plan) l = none := findLabel_none_of_noLabel noLab l
  have hLoop'None : findLabel (loop'Of code plan) l = none :=
    findLabel_none_filterMask_true chk.maskLen noLab hLoop
  have hsum := code_len_parts chk
  have h1 := congrArg (fun c => findLabel c l) chk.codeEq
  have h2 := congrArg (fun c => findLabel c l) chk.code'Eq
  rw [List.append_assoc, findLabel_append, hPre, findLabel_append, hLoop] at h1
  rw [List.append_assoc, List.append_assoc, findLabel_append, hPre,
    findLabel_append, hHoistNone, findLabel_append, hLoop'None] at h2
  rw [h2, h1]
  cases findLabel (postOf code plan) l
  · rfl
  · simp only [Option.map_some]; congr 1; omega

private theorem findLabel_split {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') (l : Nat) :
    ((preOf code plan).length ≤ (findLabel code l).getD 0 ∧
      (findLabel code l).getD 0 < (preOf code plan).length + (loopOf code plan).length ∧
      (findLabel code l).isSome →
        ∃ j, findLabel code l = some ((preOf code plan).length + j) ∧
          j < (loopOf code plan).length ∧
          findLabel code' l =
            some ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j)) ∧
    (¬ ((preOf code plan).length ≤ (findLabel code l).getD 0 ∧
      (findLabel code l).getD 0 < (preOf code plan).length + (loopOf code plan).length ∧
      (findLabel code l).isSome) → findLabel code' l = findLabel code l) := by
  cases hPre : findLabel (preOf code plan) l with
  | some p =>
    have hCode : findLabel code l = some p := by
      have h1 := congrArg (fun c => findLabel c l) chk.codeEq
      rw [List.append_assoc, findLabel_append, hPre] at h1; exact h1
    have hlt : p < (preOf code plan).length := (List.getElem?_eq_some_iff.mp (findLabel_get hPre)).1
    have heq := findLabel_eq_pre chk (by rw [hPre]; rfl)
    refine ⟨fun h => False.elim (by rw [hCode] at h; simp at h; omega), fun _ => heq⟩
  | none =>
    cases hLoop : findLabel (loopOf code plan) l with
    | some j =>
      obtain ⟨hc, hc'⟩ := findLabel_eq_loop chk hLoop
      have hj : j < (loopOf code plan).length := (List.getElem?_eq_some_iff.mp (findLabel_get hLoop)).1
      exact ⟨fun _ => ⟨j, hc, hj, hc'⟩, fun h => False.elim (by apply h; rw [hc]; simp; omega)⟩
    | none =>
      have hCode : findLabel code l = (findLabel (postOf code plan) l).map
          ((preOf code plan).length + (loopOf code plan).length + ·) := by
        have h1 := congrArg (fun c => findLabel c l) chk.codeEq
        rw [List.append_assoc, findLabel_append, hPre, findLabel_append, hLoop] at h1
        simpa [Option.map_map, Function.comp_def, List.length_append, Nat.add_assoc] using h1
      have heq := findLabel_eq_post chk hPre hLoop
      refine ⟨fun h => False.elim ?_, fun _ => heq⟩
      cases hpost : findLabel (postOf code plan) l with
      | none => rw [hCode, hpost] at h; simp at h
      | some k => rw [hCode, hpost] at h; simp at h; omega

private theorem mem_outside_of_not_in_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) : instr ∈ preOf code plan ++ postOf code plan := by
  have h1 := congrArg (·[pc]?) chk.codeEq
  rw [hi] at h1
  rcases Nat.lt_or_ge pc (preOf code plan).length with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left hlt] at h1
    exact List.mem_append_left _ (List.mem_of_getElem? h1.symm)
  · have hge2 : (preOf code plan).length + (loopOf code plan).length ≤ pc := by omega
    rw [List.getElem?_append_right (by simp [List.length_append]; omega)] at h1
    exact List.mem_append_right _ (List.mem_of_getElem? h1.symm)

private theorem noEntryJump_label_not_in_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {l : Nat} (hl : jumpTarget instr = some l) :
    findLabel (loopOf code plan) l = none := by
  have hmem := mem_outside_of_not_in_loop chk hOut hi
  have hno := chk.noEntryJump instr hmem
  simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotMem : l ∉ (loopOf code plan).filterMap labelOf := by
    intro hm; have hcon := List.contains_iff_mem.mpr hm; rw [hno] at hcon; cases hcon
  have hnotSome : ¬ (findLabel (loopOf code plan) l).isSome := by
    rw [findLabel_isSome_iff]; exact hnotMem
  cases h : findLabel (loopOf code plan) l
  · rfl
  · simp [h] at hnotSome

private theorem outside_noEntryJump_target {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {l : Nat} (hl : jumpTarget instr = some l) :
    findLabel code' l = findLabel code l ∧
      ∀ q, findLabel code l = some q →
        ¬ ((preOf code plan).length ≤ q ∧
          q < (preOf code plan).length + (loopOf code plan).length) := by
  have hLoopNone := noEntryJump_label_not_in_loop chk hOut hi hl
  have hnotIn : ¬ ((preOf code plan).length ≤ (findLabel code l).getD 0 ∧
      (findLabel code l).getD 0 < (preOf code plan).length + (loopOf code plan).length ∧
      (findLabel code l).isSome) := by
    intro hc
    obtain ⟨j, hcode, hj, _⟩ := (findLabel_split chk l).1 hc
    have hlab : (loopOf code plan)[j]? = some (.label l) := by
      rw [← code_get_loop chk hj]; exact findLabel_get hcode
    have hsome : (findLabel (loopOf code plan) l).isSome :=
      (findLabel_isSome_iff _ _).mpr (List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hlab, rfl⟩)
    rw [hLoopNone] at hsome; cases hsome
  refine ⟨(findLabel_split chk l).2 hnotIn, fun q hq => ?_⟩
  intro hInq; apply hnotIn; rw [hq]; simp; exact hInq

/-! ## Soundness of `hoisted` execution -/

section Soundness

variable {width : Nat}

/-- What a pure instruction establishes in a valuation. -/
def HoistedHolds (setting : Setting Nat width) (vals : Nat → Word width) : Instr Nat → Prop
  | .mov dst src => vals dst = Operand.eval vals src
  | .bin dst op lhs rhs => vals dst = op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | .frameAddr dst offset => vals dst = BitVec.ofNat width (setting.dataAddr + offset)
  | _ => False

private theorem eval_eq_of_agree {vals vals' : Nat → Word width} {xs : List Nat}
    (agree : ∀ x ∈ xs, vals' x = vals x) {op : Operand Nat}
    (hmem : ∀ x ∈ operandLocs op, x ∈ xs) :
    Operand.eval vals' op = Operand.eval vals op := by
  cases op with
  | imm _ => rfl
  | loc x => exact agree x (hmem x (by simp [operandLocs]))

private theorem evalList_eq_of_agree {vals vals' : Nat → Word width} {xs : List Nat}
    (agree : ∀ x ∈ xs, vals' x = vals x) {ops : List (Operand Nat)}
    (hmem : ∀ x ∈ ops.flatMap operandLocs, x ∈ xs) :
    Operand.evalList vals' ops = Operand.evalList vals ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [Operand.evalList, List.map_cons, List.cons.injEq]
    refine ⟨eval_eq_of_agree agree fun x hx => hmem x (by simp [hx]),
      ih fun x hx => hmem x (by simp [hx])⟩

private theorem hoistedHolds_setVal {setting : Setting Nat width} {vals : Nat → Word width}
    {h : Instr Nat} (holds : HoistedHolds setting vals h) {dst : Nat} (val : Word width)
    (hneDst : ∀ d, dstOf h = some d → dst ≠ d) (hneUse : dst ∉ usesOf h) :
    HoistedHolds setting (setVal vals dst val) h := by
  have agree : ∀ x ∈ usesOf h, setVal vals dst val x = vals x := by
    intro x hx; have : x ≠ dst := fun e => hneUse (e ▸ hx); simp [setVal, this]
  cases h with
  | mov d src =>
    have hne := hneDst d rfl
    simp only [HoistedHolds, setVal, Ne.symm hne, ↓reduceIte] at holds ⊢
    rw [eval_eq_of_agree agree (by simp [usesOf]), holds]
  | bin d op lhs rhs =>
    have hne := hneDst d rfl
    simp only [HoistedHolds, setVal, Ne.symm hne, ↓reduceIte] at holds ⊢
    rw [eval_eq_of_agree agree (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree agree (fun x hx => by simp [usesOf, hx]), holds]
  | frameAddr d offset =>
    have hne := hneDst d rfl
    simp only [HoistedHolds, setVal, Ne.symm hne, ↓reduceIte] at holds ⊢
    exact holds
  | _ => cases holds

private abbrev nextState (state : State Nat width) (vals : Nat → Word width) : State Nat width :=
  { state with pc := state.pc + 1, vals := vals }

private theorem hoistedHolds_step_pure {setting : Setting Nat width} {code' : List (Instr Nat)}
    {state : State Nat width} {h : Instr Nat} {dst : Nat} (hi : code'[state.pc]? = some h)
    (hdst : dstOf h = some dst) (hnotself : dst ∉ usesOf h) :
    ∃ val : Word width,
      step setting code' state = some (.running (nextState state (setVal state.vals dst val))) ∧
      HoistedHolds setting (setVal state.vals dst val) h := by
  have agree' : ∀ (val : Word width) (x : Nat), x ∈ usesOf h → setVal state.vals dst val x = state.vals x := by
    intro val x hx; have : x ≠ dst := fun e => hnotself (e ▸ hx); simp [setVal, this]
  cases h with
  | mov d src =>
    cases hdst
    let val := Operand.eval state.vals src
    refine ⟨val, step_mov setting hi, ?_⟩
    simp only [HoistedHolds, setVal, ↓reduceIte, val]
    exact (eval_eq_of_agree (op := src) (agree' val) (by simp [usesOf])).symm
  | bin d op lhs rhs =>
    cases hdst
    let val := op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)
    refine ⟨val, step_bin setting hi, ?_⟩
    simp only [HoistedHolds, setVal, ↓reduceIte, val]
    rw [eval_eq_of_agree (op := lhs) (agree' val) (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree (op := rhs) (agree' val) (fun x hx => by simp [usesOf, hx])]
  | frameAddr d offset =>
    cases hdst
    exact ⟨BitVec.ofNat width (setting.dataAddr + offset), step_frameAddr setting hi, by
      simp [HoistedHolds, setVal]⟩
  | _ => simp [dstOf] at hdst

private def PrefOk (liveHeader defined : List Nat) (pref : List (Instr Nat)) : Prop :=
  ∀ h ∈ pref, ∃ dst, dstOf h = some dst ∧ dst ∈ defined ∧ !liveHeader.contains dst = true ∧
    ∀ u ∈ usesOf h, u ∈ defined ∨ liveHeader.contains u = true

private theorem runHoisted_aux {setting : Setting Nat width} {code' : List (Instr Nat)}
    {remDefs liveHeader : List Nat} (rest : List (Instr Nat)) :
    ∀ (defined : List Nat) (pref : List (Instr Nat)) (state : State Nat width),
      checkHoistedSeq remDefs liveHeader defined rest = true →
      PrefOk liveHeader defined pref →
      (∀ h ∈ pref, HoistedHolds setting state.vals h) →
      (∀ k < rest.length, code'[state.pc + k]? = rest[k]?) →
      ∃ state1 : State Nat width,
        runSteps setting code' rest.length (.running state) = some (.running state1) ∧
        state1.pc = state.pc + rest.length ∧
        state1.mem = state.mem ∧ state1.world = state.world ∧
        state1.cost = state.cost ∧ state1.calls = state.calls ∧
        (∀ x ∈ liveHeader, state1.vals x = state.vals x) ∧
        (∀ h ∈ pref ++ rest, HoistedHolds setting state1.vals h) := by
  induction rest with
  | nil =>
    intro defined pref state _ _ hpref _
    exact ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simpa using hpref⟩
  | cons h rest ih =>
    intro defined pref state hok hprefOk hpref hcode
    simp only [checkHoistedSeq] at hok
    cases hdst : dstOf h with
    | none => rw [hdst] at hok; cases hok
    | some dst =>
      rw [hdst] at hok
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hok
      obtain ⟨⟨⟨⟨hndef, hnrem⟩, hnLive⟩, huses⟩, hrest⟩ := hok
      have hnotself : dst ∉ usesOf h := by
        intro hu; rcases (huses dst hu).2 with hd' | hl' <;> simp_all
      have hi : code'[state.pc]? = some h := by simpa using hcode 0 (by simp)
      obtain ⟨val, hstep, hHolds⟩ := hoistedHolds_step_pure hi hdst hnotself
      let state' := nextState state (setVal state.vals dst val)
      have hpref' : ∀ h0 ∈ pref ++ [h], HoistedHolds setting state'.vals h0 := by
        intro h0 hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨d0, hd0, hmemd, _, huses0⟩ := hprefOk h0 hm
          refine hoistedHolds_setVal (hpref h0 hm) val (fun d hd => ?_) (fun hu => ?_)
          · rw [hd0] at hd; cases hd; intro eq; subst eq; simp_all
          · rcases huses0 dst hu with hd' | hlive' <;> simp_all
        · simp only [List.mem_singleton] at hm; subst hm; exact hHolds
      have hprefOk' : PrefOk liveHeader (dst :: defined) (pref ++ [h]) := by
        intro h0 hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨d0, hd0, hmemd, hnl, huses0⟩ := hprefOk h0 hm
          exact ⟨d0, hd0, .tail _ hmemd, hnl, fun u hu => (huses0 u hu).imp (.tail _) id⟩
        · simp only [List.mem_singleton] at hm; subst hm
          refine ⟨dst, hdst, .head _, hnLive, fun u hu => ?_⟩
          rcases (huses u hu).2 with hd' | hl'
          · exact .inl (.tail _ (List.contains_iff_mem.mp hd'))
          · exact .inr hl'
      have hcode' : ∀ k < rest.length, code'[state'.pc + k]? = rest[k]? := fun k hk => by
        have := hcode (k + 1) (by simp; omega)
        simpa [state', nextState, Nat.add_assoc, Nat.add_comm 1] using this
      obtain ⟨state1, hrun, hpc, hmem, hworld, hcost, hcalls, hlive, hall⟩ :=
        ih (dst :: defined) (pref ++ [h]) state' hrest hprefOk' hpref' hcode'
      refine ⟨state1, ?_, by rw [List.length_cons]; simp only [state'] at hpc; omega,
        hmem, hworld, hcost, hcalls, fun x hx => ?_, ?_⟩
      · rw [List.length_cons, runSteps, hstep]; exact hrun
      · rw [hlive x hx]
        have hne : x ≠ dst := fun eq => by subst eq; simp_all
        simp [state', setVal, hne]
      · simpa [List.append_assoc] using hall

private theorem runHoisted {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') (setting : Setting Nat width) (state : State Nat width)
    (hpc : state.pc = (preOf code plan).length) :
    ∃ state1 : State Nat width,
      runSteps setting code' (hoistedOf code plan).length (.running state) = some (.running state1) ∧
      state1.pc = (preOf code plan).length + (hoistedOf code plan).length ∧
      state1.mem = state.mem ∧ state1.world = state.world ∧
      state1.cost = state.cost ∧ state1.calls = state.calls ∧
      (∀ x ∈ liveAt plan.live (preOf code plan).length, state1.vals x = state.vals x) ∧
      (∀ h ∈ hoistedOf code plan, HoistedHolds setting state1.vals h) := by
  have hok : checkHoistedSeq ((loop'Of code plan).flatMap defsOf)
      (liveAt plan.live (preOf code plan).length) [] (hoistedOf code plan) = true := by
    simpa [chk.preLen] using chk.hoistedOk
  have hcode : ∀ k < (hoistedOf code plan).length,
      code'[state.pc + k]? = (hoistedOf code plan)[k]? := fun k hk => by
    rw [hpc]; exact code'_get_hoisted chk hk
  simpa [hpc] using
    runHoisted_aux (hoistedOf code plan) [] [] state hok (fun _ h => by cases h)
      (fun _ h => by cases h) hcode

/-! ## Forward simulation -/

/-- Simulation relation between states of the original code and the hoisted code. This is
proof-only evidence. -/
structure SimState (code : List (Instr Nat)) (plan : LoopPlan) (code' : List (Instr Nat))
    (setting : Setting Nat width) (state state' : State Nat width) : Prop where
  /-- memory agrees -/
  mem : state'.mem = state.mem
  /-- world agrees -/
  world : state'.world = state.world
  /-- cost agrees -/
  cost : state'.cost = state.cost
  /-- call count agrees -/
  calls : state'.calls = state.calls
  /-- every slot live at `state.pc` agrees -/
  live : ∀ x ∈ liveAt plan.live state.pc, state'.vals x = state.vals x
  /-- position matches outside the loop or via `keptBefore` inside it, where `HoistedHolds` holds -/
  pos :
    if (preOf code plan).length ≤ state.pc ∧
        state.pc < (preOf code plan).length + (loopOf code plan).length then
      state'.pc = (preOf code plan).length + (hoistedOf code plan).length +
        keptBefore plan.mask (state.pc - (preOf code plan).length) ∧
      (∀ h ∈ hoistedOf code plan, HoistedHolds setting state'.vals h)
    else
      state'.pc = state.pc

private theorem step_successor {L : Type} {setting : Setting L width} [DecidableEq L]
    {code : List (Instr L)} {state state' : State L width}
    (h : step setting code state = some (.running state')) :
    ∃ instr, code[state.pc]? = some instr ∧ state'.pc ∈ successors code state.pc instr := by
  obtain ⟨instr, hi, mem, -⟩ := step_running h
  refine ⟨instr, hi, ?_⟩
  cases instr <;> exact mem

private theorem hoisted_preserves_of_remDefs {setting : Setting Nat width}
    {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {vals vals' : Nat → Word width}
    (holds : ∀ h ∈ hoistedOf code plan, HoistedHolds setting vals h)
    (agree : ∀ x, x ∉ (loop'Of code plan).flatMap defsOf → vals' x = vals x) :
    ∀ h ∈ hoistedOf code plan, HoistedHolds setting vals' h := by
  intro h hm
  have walk : ∀ defined (xs : List (Instr Nat)),
      checkHoistedSeq ((loop'Of code plan).flatMap defsOf)
        (liveAt plan.live plan.headerPc) defined xs = true →
      h ∈ xs → ∃ dst, dstOf h = some dst ∧ dst ∉ (loop'Of code plan).flatMap defsOf ∧
        ∀ u ∈ usesOf h, u ∉ (loop'Of code plan).flatMap defsOf := by
    intro defined xs hok hmem
    induction xs generalizing defined with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [checkHoistedSeq] at hok
      cases hxd : dstOf x with
      | none => rw [hxd] at hok; cases hok
      | some d =>
        rw [hxd] at hok
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨⟨_, hnrem⟩, _⟩, huses⟩, hrest⟩ := hok
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨d, hxd, by simpa using hnrem, fun u hu => by simpa using (huses u hu).1⟩
        · exact ih (d :: defined) hrest hmem
  obtain ⟨dst, hdst, hnotd, hnotu⟩ := walk [] (hoistedOf code plan) chk.hoistedOk hm
  have hagreeUses : ∀ u ∈ usesOf h, vals' u = vals u := fun u hu => agree u (hnotu u hu)
  have hagreeDst : vals' dst = vals dst := agree dst hnotd
  have hhold := holds h hm
  cases h with
  | mov d src =>
    cases hdst; simp only [HoistedHolds] at hhold ⊢
    rw [hagreeDst, eval_eq_of_agree hagreeUses (by simp [usesOf]), hhold]
  | bin d op lhs rhs =>
    cases hdst; simp only [HoistedHolds] at hhold ⊢
    rw [hagreeDst, eval_eq_of_agree hagreeUses (fun u hu => by simp [usesOf, hu]),
      eval_eq_of_agree hagreeUses (fun u hu => by simp [usesOf, hu]), hhold]
  | frameAddr d offset =>
    cases hdst; simp only [HoistedHolds] at hhold ⊢; rw [hagreeDst, hhold]
  | _ => cases hhold

private theorem noEntryJump_succ {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {q : Nat} (hq : q ∈ successors code pc instr)
    (hIn : (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) :
    q = (preOf code plan).length := by
  have jumpAbsurd : ∀ l, jumpTarget instr = some l → findLabel code l = some q → False := by
    intro l hl hfind
    exact (outside_noEntryJump_target chk hOut hi hl).2 q hfind hIn
  cases instr with
  | jmp l =>
    simp only [successors, Option.mem_toList] at hq
    exact absurd hq (fun h => jumpAbsurd l rfl h)
  | jnz cond l =>
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · omega
    · exact absurd hq (fun h => jumpAbsurd l rfl h)
  | jcmp cmp lhs rhs l =>
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · omega
    · exact absurd hq (fun h => jumpAbsurd l rfl h)
  | ret _ => simp [successors] at hq
  | _ => simp only [successors, List.mem_singleton] at hq; omega

private theorem setVals_agree {vals vals' vals1 vals1' : Nat → Word width}
    {xs : List Nat} (agree : ∀ x ∈ xs, vals' x = vals x)
    {dsts : List Nat} {values : List (Word width)}
    (h1 : setVals vals dsts values = some vals1)
    (h2 : setVals vals' dsts values = some vals1') :
    ∀ x, (x ∈ dsts ∨ x ∈ xs) → vals1' x = vals1 x := by
  induction dsts generalizing vals vals' xs values with
  | nil =>
    cases values with
    | nil =>
      simp only [setVals, Option.some.injEq] at h1 h2
      subst h1; subst h2
      intro x hx
      rcases hx with h | h
      · cases h
      · exact agree x h
    | cons _ _ => simp [setVals] at h1
  | cons d ds ih =>
    cases values with
    | nil => simp [setVals] at h1
    | cons v vs =>
      simp only [setVals] at h1 h2
      have agree' : ∀ x ∈ d :: xs, setVal vals' d v x = setVal vals d v x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [setVal]
        · by_cases hxd : x = d
          · subst hxd; simp [setVal]
          · simp [setVal, hxd, agree x hx]
      intro x hx
      refine ih agree' h1 h2 x ?_
      rcases hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.head _)
        · exact .inl h
      · exact .inr (.tail _ h)

private theorem setVals_len {vals : Nat → Word width} {dsts : List Nat}
    {values : List (Word width)} {vals1 : Nat → Word width}
    (h : setVals vals dsts values = some vals1) : dsts.length = values.length := by
  induction dsts generalizing vals values with
  | nil => cases values <;> simp_all [setVals]
  | cons d ds ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons v vs => simp only [setVals] at h; simp [ih h]

private theorem live_setVal {vals vals' : Nat → Word width} {inn out : List Nat} {dst : Nat}
    {val : Word width} (hagree : ∀ x ∈ inn, vals' x = vals x)
    (hsucc : ∀ x ∈ out, x ∈ [dst] ∨ x ∈ inn) :
    ∀ x ∈ out, setVal vals' dst val x = setVal vals dst val x := by
  intro x hx
  rcases hsucc x hx with hd | hp
  · simp only [List.mem_singleton] at hd; subst hd; simp [setVal]
  · by_cases hxd : x = dst
    · subst hxd; simp [setVal]
    · simp [setVal, hxd, hagree x hp]

private theorem live_keep {vals vals' : Nat → Word width} {inn out : List Nat}
    (hagree : ∀ x ∈ inn, vals' x = vals x) (hsucc : ∀ x ∈ out, x ∈ ([] : List Nat) ∨ x ∈ inn) :
    ∀ x ∈ out, vals' x = vals x :=
  fun x hx => hagree x (by simpa using hsucc x hx)

/-- Execute one matching instruction `instr` in both `code` and `code'`, preserving agreement on
live slots and tracking the successor mode (fall-through or label jump). -/
private theorem step_match {setting : Setting Nat width} {code code' : List (Instr Nat)}
    {live : List (List Nat)} (hlive : checkLiveValid code live = true)
    {state state' : State Nat width}
    (hmem : state'.mem = state.mem) (hworld : state'.world = state.world)
    (hcost : state'.cost = state.cost) (hcalls : state'.calls = state.calls)
    (hagree : ∀ x ∈ liveAt live state.pc, state'.vals x = state.vals x)
    {instr : Instr Nat} (hi : code[state.pc]? = some instr) (hj : code'[state'.pc]? = some instr)
    {config : Config Nat width} (hstep : step setting code state = some config)
    (hjump : ∀ l, jumpTarget instr = some l →
      ∀ q, findLabel code l = some q → ∃ q', findLabel code' l = some q') :
    match config with
    | .returned out => step setting code' state' = some (.returned out)
    | .running state1 =>
      ∃ state1', step setting code' state' = some (.running state1') ∧
        state1'.mem = state1.mem ∧ state1'.world = state1.world ∧
        state1'.cost = state1.cost ∧ state1'.calls = state1.calls ∧
        (∀ x ∈ liveAt live state1.pc, state1'.vals x = state1.vals x) ∧
        (∀ x, x ∉ defsOf instr → noCall instr = true →
          state1'.vals x = state'.vals x ∧ state1.vals x = state.vals x) ∧
        ((state1.pc = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
          (∃ l, jumpTarget instr = some l ∧ findLabel code l = some state1.pc ∧
            findLabel code' l = some state1'.pc)) := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at hlive hi
  have hus : ∀ x ∈ usesOf instr, state'.vals x = state.vals x := fun x hx => hagree x (huses x hx)
  cases instr with
  | mov dst src =>
    rw [step_mov setting hi] at hstep; cases hstep
    rw [step_mov setting hj, eval_eq_of_agree hus (by simp [usesOf])]
    refine ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_setVal hagree (hsucc _ (by simp [successors])),
      fun x hnd _ => by simp_all [defsOf, State.next, setVal], .inl ⟨rfl, rfl⟩⟩
  | bin dst op lhs rhs =>
    rw [step_bin setting hi] at hstep; cases hstep
    rw [step_bin setting hj,
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx])]
    refine ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_setVal hagree (hsucc _ (by simp [successors])),
      fun x hnd _ => by simp_all [defsOf, State.next, setVal], .inl ⟨rfl, rfl⟩⟩
  | frameAddr dst offset =>
    rw [step_frameAddr setting hi] at hstep; cases hstep
    rw [step_frameAddr setting hj]
    refine ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_setVal hagree (hsucc _ (by simp [successors])),
      fun x hnd _ => by simp_all [defsOf, State.next, setVal], .inl ⟨rfl, rfl⟩⟩
  | load dst w addr offset =>
    rw [step_load setting hi] at hstep
    obtain ⟨val, hload, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
    rw [step_load setting hj, hmem, eval_eq_of_agree hus (by simp [usesOf]), hload]
    refine ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_setVal hagree (hsucc _ (by simp [successors])),
      fun x hnd _ => by simp_all [defsOf, State.next, setVal], .inl ⟨rfl, rfl⟩⟩
  | store w addr offset src =>
    rw [step_store setting hi] at hstep
    obtain ⟨mem1, hst, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
    rw [step_store setting hj, hmem,
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]), hst]
    exact ⟨_, rfl, rfl, hworld, hcost, hcalls,
      live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | loadIdx dst w base index scale offset =>
    rw [step_loadIdx setting hi] at hstep
    obtain ⟨val, hload, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
    rw [step_loadIdx setting hj, hmem,
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]), hload]
    refine ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_setVal hagree (hsucc _ (by simp [successors])),
      fun x hnd _ => by simp_all [defsOf, State.next, setVal], .inl ⟨rfl, rfl⟩⟩
  | storeIdx w base index scale offset src =>
    rw [step_storeIdx setting hi] at hstep
    obtain ⟨mem1, hst, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
    rw [step_storeIdx setting hj, hmem,
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]), hst]
    exact ⟨_, rfl, rfl, hworld, hcost, hcalls,
      live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | call sym args dsts =>
    rw [step_call setting hi] at hstep
    obtain ⟨out, hout, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨vals1, hset, eq⟩ := Option.map_eq_some_iff.mp hbind; cases eq
    rw [step_call setting hj, hworld, evalList_eq_of_agree hus (by simp [usesOf]), hmem, hout,
      Option.bind_some]
    obtain ⟨vals1', hset'⟩ := setVals_isSome _ dsts out.results (setVals_len hset)
    rw [hset', Option.map_some]
    refine ⟨_, rfl, rfl, rfl, hcost, by simp [hcalls], fun x hx => ?_,
      fun _ _ hnc => by simp [noCall] at hnc, .inl ⟨rfl, rfl⟩⟩
    refine setVals_agree (fun y hy => ?_) hset hset' x (hsucc _ (by simp [successors]) x hx)
    by_cases hcl : setting.clobbered y
    · simp [hcl, hcalls]
    · simp [hcl, hagree y hy]
  | syscall args dst =>
    rw [step_syscall setting hi] at hstep
    obtain ⟨out, hout, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨vals1, hset, eq⟩ := Option.map_eq_some_iff.mp hbind; cases eq
    rw [step_syscall setting hj, hworld, hmem, evalList_eq_of_agree hus (by simp [usesOf]), hout,
      Option.bind_some]
    obtain ⟨vals1', hset'⟩ := setVals_isSome state'.vals [dst] out.results (setVals_len hset)
    rw [hset', Option.map_some]
    refine ⟨_, rfl, rfl, rfl, hcost, by simp [hcalls], fun x hx => ?_,
      fun x hnd _ => ⟨setVals_other hset' (by simpa [defsOf] using hnd),
        setVals_other hset (by simpa [defsOf] using hnd)⟩, .inl ⟨rfl, rfl⟩⟩
    exact setVals_agree hagree hset hset' x (hsucc _ (by simp [successors]) x hx)
  | label l =>
    rw [step_label setting hi] at hstep; cases hstep
    rw [step_label setting hj]
    exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | tick n =>
    rw [step_tick setting hi] at hstep; cases hstep
    rw [step_tick setting hj]
    exact ⟨_, rfl, hmem, hworld, by simp [hcost], hcalls,
      live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  | jmp l =>
    rw [step_jmp setting hi] at hstep
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
    obtain ⟨q', hq'⟩ := hjump l rfl q hq
    rw [step_jmp setting hj, State.jump, hq', Option.map_some]
    exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
      live_keep hagree (hsucc _ (by simp [successors, hq])), fun _ _ _ => ⟨rfl, rfl⟩,
      .inr ⟨l, rfl, hq, hq'⟩⟩
  | jnz cond l =>
    rw [step_jnz setting hi] at hstep
    rw [step_jnz setting hj, eval_eq_of_agree hus (by simp [usesOf])]
    split at hstep <;> rename_i hc
    · obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
      obtain ⟨q', hq'⟩ := hjump l rfl q hq
      dsimp only; split
      · rw [State.jump, hq', Option.map_some]
        exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
          live_keep hagree (hsucc _ (by simp [successors, hq])), fun _ _ _ => ⟨rfl, rfl⟩,
          .inr ⟨l, rfl, hq, hq'⟩⟩
      · contradiction
    · cases hstep
      dsimp only [State.next]
      split
      · contradiction
      · exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
          live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩,
          .inl ⟨rfl, rfl⟩⟩
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hi] at hstep
    rw [step_jcmp setting hj,
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx]),
      eval_eq_of_agree hus (fun x hx => by simp [usesOf, hx])]
    split at hstep <;> rename_i hc
    · obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp hstep; cases eq
      obtain ⟨q', hq'⟩ := hjump l rfl q hq
      dsimp only; split
      · rw [State.jump, hq', Option.map_some]
        exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
          live_keep hagree (hsucc _ (by simp [successors, hq])), fun _ _ _ => ⟨rfl, rfl⟩,
          .inr ⟨l, rfl, hq, hq'⟩⟩
      · contradiction
    · cases hstep
      dsimp only [State.next]
      split
      · contradiction
      · exact ⟨_, rfl, hmem, hworld, hcost, hcalls,
          live_keep hagree (hsucc _ (by simp [successors])), fun _ _ _ => ⟨rfl, rfl⟩,
          .inl ⟨rfl, rfl⟩⟩
  | ret vals =>
    rw [step_ret setting hi] at hstep; cases hstep
    rw [step_ret setting hj, evalList_eq_of_agree hus (by simp [usesOf]), hmem, hworld, hcost]

private theorem step_sim {setting : Setting Nat width} {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code')
    {state state' : State Nat width} (sim : SimState code plan code' setting state state')
    {config : Config Nat width} (hstep : step setting code state = some config) :
    ∃ (steps0 : Nat) (config' : Config Nat width),
      runSteps setting code' steps0 (.running state') = some config' ∧
      match config, config' with
      | .returned out, .returned out' => out' = out
      | .running state1, .running state1' => SimState code plan code' setting state1 state1'
      | _, _ => False := by
  have ⟨instr, hi⟩ : ∃ instr, code[state.pc]? = some instr := by
    cases hget : code[state.pc]? with
    | none => rw [step_none setting hget] at hstep; cases hstep
    | some instr => exact ⟨instr, rfl⟩
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at chk.liveValid hi
  have hagreeUses : ∀ x ∈ usesOf instr, state'.vals x = state.vals x :=
    fun x hx => sim.live x (huses x hx)
  by_cases hIn : (preOf code plan).length ≤ state.pc ∧
      state.pc < (preOf code plan).length + (loopOf code plan).length
  · have hpos := sim.pos
    simp only [hIn] at hpos
    obtain ⟨hpc', hHoist⟩ := hpos
    let i : Nat := state.pc - (preOf code plan).length
    have hiLen : i < (loopOf code plan).length := by omega
    have hiLoop : (loopOf code plan)[i]? = some instr := by
      rw [← code_get_loop chk hiLen, show (preOf code plan).length + i = state.pc by omega, hi]
    have ⟨b, hb⟩ : ∃ b, plan.mask[i]? = some b :=
      Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr (by rw [chk.maskLen]; exact hiLen))
    cases b
    · have hmemHoist : instr ∈ hoistedOf code plan := filterMask_get_false chk.maskLen hiLoop hb
      have hdstSome : (dstOf instr).isSome := checkHoistedSeq_dsts chk.hoistedOk instr hmemHoist
      obtain ⟨dst, hdst⟩ := Option.isSome_iff_exists.mp hdstSome
      have hHoldInstr := hHoist instr hmemHoist
      have hLastNe : i + 1 < (loopOf code plan).length :=
        Classical.byContradiction fun hge => by
          have heqi : i = (loopOf code plan).length - 1 := by omega
          have hlast := chk.lastKept
          rw [List.getLast?_eq_getElem?, chk.maskLen, ← heqi, hb] at hlast
          cases hlast
      have hstepPure : ∃ val : Word width,
          config = .running (nextState state (setVal state.vals dst val)) ∧
          state'.vals dst = val ∧ defsOf instr = [dst] ∧
          state.pc + 1 ∈ successors code state.pc instr := by
        cases instr with
        | mov d src =>
          cases hdst; rw [step_mov setting hi] at hstep; cases hstep
          have he := eval_eq_of_agree (op := src) hagreeUses (by simp [usesOf])
          simp only [HoistedHolds] at hHoldInstr
          exact ⟨Operand.eval state.vals src, rfl, by rw [hHoldInstr, he], rfl, by simp [successors]⟩
        | bin d op lhs rhs =>
          cases hdst; rw [step_bin setting hi] at hstep; cases hstep
          have he1 := eval_eq_of_agree (op := lhs) hagreeUses (fun x hx => by simp [usesOf, hx])
          have he2 := eval_eq_of_agree (op := rhs) hagreeUses (fun x hx => by simp [usesOf, hx])
          simp only [HoistedHolds] at hHoldInstr
          exact ⟨op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs), rfl,
            by rw [hHoldInstr, he1, he2], rfl, by simp [successors]⟩
        | frameAddr d offset =>
          cases hdst; rw [step_frameAddr setting hi] at hstep; cases hstep
          simp only [HoistedHolds] at hHoldInstr
          exact ⟨BitVec.ofNat width (setting.dataAddr + offset), rfl, hHoldInstr, rfl,
            by simp [successors]⟩
        | _ => simp [dstOf] at hdst
      obtain ⟨val, rfl, hvalEq, hdefs, hsuccMem⟩ := hstepPure
      refine ⟨0, .running state', rfl, sim.mem, sim.world, sim.cost, sim.calls, ?_, ?_⟩
      · intro x hx
        rcases hsuccLive _ hsuccMem x hx with hd | hp
        · rw [hdefs] at hd; simp only [List.mem_singleton] at hd; subst hd
          simp [setVal, hvalEq]
        · by_cases hxd : x = dst
          · subst hxd; simp [setVal, hvalEq]
          · simp [setVal, hxd, sim.live x hp]
      · have hNextIn : (preOf code plan).length ≤ state.pc + 1 ∧
            state.pc + 1 < (preOf code plan).length + (loopOf code plan).length := by omega
        dsimp only [nextState]
        split
        · rw [hpc', show state.pc + 1 - (preOf code plan).length = i + 1 by omega,
            keptBefore_succ_false hb]
          exact ⟨rfl, hHoist⟩
        · contradiction
    · have hjLoop' : (loop'Of code plan)[keptBefore plan.mask i]? = some instr :=
        filterMask_get_keptBefore chk.maskLen hiLoop hb
      have hj : code'[state'.pc]? = some instr := by
        rw [hpc', code'_get_loop' chk (List.getElem?_eq_some_iff.mp hjLoop').1]
        exact hjLoop'
      have hjump : ∀ l, jumpTarget instr = some l →
          ∀ q, findLabel code l = some q → ∃ q', findLabel code' l = some q' := by
        intro l _ q hq
        obtain ⟨hL, hO⟩ := findLabel_split chk l
        by_cases hc : (preOf code plan).length ≤ (findLabel code l).getD 0 ∧
            (findLabel code l).getD 0 < (preOf code plan).length + (loopOf code plan).length ∧
            (findLabel code l).isSome
        · obtain ⟨j, _, _, hq'⟩ := hL hc; exact ⟨_, hq'⟩
        · exact ⟨q, by rw [hO hc, hq]⟩
      have hm := step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep hjump
      cases config with
      | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
      | running state1 =>
        obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, hother1, hpcMode⟩ := hm
        have hnocall : noCall instr = true :=
          chk.noCallInLoop instr (List.mem_of_getElem? hjLoop')
        refine ⟨1, .running state1', by simp [runSteps, hstep'],
          ⟨hmem1, hworld1, hcost1, hcalls1, hlive1, ?_⟩⟩
        split
        · rename_i hIn1
          have hHoist1 : ∀ h ∈ hoistedOf code plan, HoistedHolds setting state1'.vals h := by
            refine hoisted_preserves_of_remDefs chk hHoist fun x hnx => ?_
            have hndef : x ∉ defsOf instr := fun hxd =>
              hnx (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? hjLoop', hxd⟩)
            exact (hother1 x hndef hnocall).1
          refine ⟨?_, hHoist1⟩
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · rw [hpc1', hpc', hpc1]
            have hkb := keptBefore_succ_true hb
            rw [show state.pc + 1 - (preOf code plan).length = i + 1 by omega, hkb]
            dsimp only [i]; omega
          · obtain ⟨hL, _⟩ := findLabel_split chk l
            obtain ⟨j, hcodeL, _, hcode'L⟩ := hL (by rw [hq]; simp; omega)
            rw [hq] at hcodeL; have hpc1Eq := (Option.some.inj hcodeL).symm
            rw [hq'] at hcode'L; have hpc1'Eq := (Option.some.inj hcode'L).symm
            rw [← hpc1Eq, ← hpc1'Eq, Nat.add_sub_cancel_left]
        · rename_i hOut1
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · have hiEnd : i + 1 = (loopOf code plan).length := by omega
            have hkb := keptBefore_succ_true hb
            rw [hiEnd, keptBefore_len chk.maskLen] at hkb
            have hsum := code_len_parts chk
            rw [hpc1', hpc', hpc1]
            dsimp only [i] at hkb; unfold loop'Of at hsum; omega
          · obtain ⟨_, hO⟩ := findLabel_split chk l
            have heql : findLabel code' l = findLabel code l :=
              hO (by rw [hq]; simp; exact fun h1 => Nat.le_of_not_lt fun h2 => hOut1 ⟨h1, h2⟩)
            rw [heql, hq] at hq'; exact (Option.some.inj hq').symm
  · have hpos := sim.pos
    simp only [hIn] at hpos
    have hj : code'[state'.pc]? = some instr := by
      rw [hpos]
      rcases Nat.lt_or_ge state.pc (preOf code plan).length with hlt | hge
      · rw [code_get_pre chk hlt, hi]
      · rw [code_get_post chk (by omega), hi]
    have hjump : ∀ l, jumpTarget instr = some l →
        ∀ q, findLabel code l = some q → ∃ q', findLabel code' l = some q' := by
      intro l hl q hq
      have hOut := outside_noEntryJump_target chk hIn hi hl
      rw [hOut.1, hq]; exact ⟨q, rfl⟩
    have hm := step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep hjump
    cases config with
    | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
    | running state1 =>
      obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, _, hpcMode⟩ := hm
      have hpcEq : state1'.pc = state1.pc := by
        rcases hpcMode with ⟨h1, h2⟩ | ⟨l, hl, hq, hq'⟩
        · rw [h2, hpos, h1]
        · rw [(outside_noEntryJump_target chk hIn hi hl).1, hq] at hq'
          exact (Option.some.inj hq').symm
      by_cases hIn1 : (preOf code plan).length ≤ state1.pc ∧
          state1.pc < (preOf code plan).length + (loopOf code plan).length
      · obtain ⟨instr0, hi0, hsucc1⟩ := step_successor hstep
        rw [hi] at hi0; cases hi0
        have hpre := noEntryJump_succ chk hIn hi hsucc1 hIn1
        have hpc1' : state1'.pc = (preOf code plan).length := by rw [hpcEq, hpre]
        obtain ⟨state1'', hrunH, hpc'', hmem'', hworld'', hcost'', hcalls'', hliveH, hHoist1''⟩ :=
          runHoisted chk setting state1' hpc1'
        refine ⟨1 + (hoistedOf code plan).length, .running state1'', ?_, ?_⟩
        · rw [runSteps_add]; simp [runSteps, hstep', hrunH]
        · refine ⟨by rw [hmem'', hmem1], by rw [hworld'', hworld1], by rw [hcost'', hcost1],
            by rw [hcalls'', hcalls1], fun x hx => ?_, ?_⟩
          · rw [hliveH x (by rw [← hpre]; exact hx), hlive1 x hx]
          · simp only [hIn1]
            rw [hpre, Nat.sub_self, keptBefore_zero, Nat.add_zero]
            exact ⟨hpc'', hHoist1''⟩
      · refine ⟨1, .running state1', by simp [runSteps, hstep'],
          ⟨hmem1, hworld1, hcost1, hcalls1, hlive1, ?_⟩⟩
        simp only [hIn1]; exact hpcEq

private theorem runSteps_sim {setting : Setting Nat width} {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') (out : Returned width) :
    ∀ (steps : Nat) (state state' : State Nat width),
      SimState code plan code' setting state state' →
      runSteps setting code steps (.running state) = some (.returned out) →
      ∃ steps', runSteps setting code' steps' (.running state') = some (.returned out) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ h; cases h
  | succ steps ih =>
    intro state state' sim hrun
    simp only [runSteps] at hrun
    cases hstep : step setting code state with
    | none => rw [hstep] at hrun; cases hrun
    | some config =>
      rw [hstep] at hrun
      obtain ⟨steps0, config', hrun', hmatch⟩ := step_sim chk sim hstep
      cases config with
      | returned out' =>
        simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at hrun
        subst hrun
        cases config' with
        | running _ => cases hmatch
        | returned out'' => simp only at hmatch; subst hmatch; exact ⟨steps0, hrun'⟩
      | running state1 =>
        cases config' with
        | returned _ => cases hmatch
        | running state1' =>
          obtain ⟨steps1, hrun1⟩ := ih state1 state1' hmatch hrun
          refine ⟨steps0 + steps1, ?_⟩
          rw [runSteps_add, hrun', Option.bind_some, hrun1]

/-- **A step accepted by `LicmCheck.checkStep` preserves what a function returns.** -/
theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') :
    Opt.Keeps width fn (Opt.withCode fn code') := by
  have chk := checkStep_ok ok
  intro setting call out runs
  obtain ⟨⟨steps, ran⟩, results⟩ := runs
  refine ⟨?_, results⟩
  simp only [Fn.run, Fn.entry] at ran ⊢
  cases hentry : enterFrame call.mem setting.dataAddr fn.dataBytes with
  | none => simp [hentry] at ran
  | some mem0 =>
    simp only [hentry, Option.bind_some] at ran ⊢
    cases hvals : setVals (setting.junk 0) fn.params call.args with
    | none => simp [hvals] at ran
    | some vals0 =>
      simp only [hvals, Option.map_some, Option.bind_some] at ran ⊢
      obtain ⟨config, hconfig, hleave⟩ := Option.map_eq_some_iff.mp ran
      cases config with
      | running _ => simp [Config.leave] at hleave
      | returned out' =>
        let entryState : State Nat width :=
          { pc := 0, vals := vals0, mem := mem0, world := call.world, cost := 0, calls := 0 }
        by_cases hZero : (preOf fn.code plan).length = 0
        · obtain ⟨state1, hrunH, hpc1, hmem1, hworld1, hcost1, hcalls1, hlive1, hHoist1⟩ :=
            runHoisted chk setting entryState hZero.symm
          have hneZero : 0 < (loopOf fn.code plan).length := by
            obtain ⟨_, h⟩ := chk.headerLabel; exact (List.getElem?_eq_some_iff.mp h).1
          have hsim : SimState fn.code plan code' setting entryState state1 :=
            ⟨hmem1, hworld1, hcost1, hcalls1, by simpa [hZero] using hlive1, by
              have hcond : (preOf fn.code plan).length ≤ entryState.pc ∧
                  entryState.pc < (preOf fn.code plan).length + (loopOf fn.code plan).length := by
                simp [entryState, hZero, hneZero]
              split
              · simp only [entryState, hZero, Nat.sub_self, keptBefore_zero, Nat.add_zero]
                rw [hZero] at hpc1; exact ⟨hpc1, hHoist1⟩
              · contradiction⟩
          obtain ⟨steps1, hrun1⟩ := runSteps_sim chk out' steps entryState state1 hsim hconfig
          refine ⟨(hoistedOf fn.code plan).length + steps1, ?_⟩
          rw [runSteps_add, hrunH, Option.bind_some, hrun1, Option.map_some, hleave]
        · have hsim : SimState fn.code plan code' setting entryState entryState :=
            ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by
              have hcond : ¬ ((preOf fn.code plan).length ≤ entryState.pc ∧
                  entryState.pc < (preOf fn.code plan).length + (loopOf fn.code plan).length) := by
                simp [entryState, hZero]
              split
              · contradiction
              · rfl⟩
          obtain ⟨steps1, hrun1⟩ := runSteps_sim chk out' steps entryState entryState hsim hconfig
          exact ⟨steps1, by rw [hrun1, Option.map_some, hleave]⟩

end Soundness

/-! ## Preservation of `Ranked` -/

section Ranked

private def scaledRank (P H L' : Nat) (mask : List Bool) (rank : Nat → Nat)
    (pc' : Nat) : Nat :=
  let S := H + 2
  if pc' < P then rank pc' * S + (H + 1)
  else if pc' < P + H then rank P * S + (H - (pc' - P))
  else if pc' < P + H + L' then rank (P + origIndex mask (pc' - (P + H))) * S
  else rank pc' * S

private theorem mask_zero_true {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') : plan.mask[0]? = some true ∧ origIndex plan.mask 0 = 0 := by
  obtain ⟨l, hlab⟩ := chk.headerLabel
  have hne : 0 < plan.mask.length := by
    rw [chk.maskLen]; exact (List.getElem?_eq_some_iff.mp hlab).1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hne)
  cases b
  · have hmem : Instr.label l ∈ hoistedOf code plan := filterMask_get_false chk.maskLen hlab hb
    have hdst := checkHoistedSeq_dsts chk.hoistedOk _ hmem
    simp [dstOf] at hdst
  · cases hmask : plan.mask with
    | nil => simp [hmask] at hne
    | cons b ks =>
      rw [hmask] at hb; simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb; exact ⟨rfl, rfl⟩

private theorem rank_drop_chain {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) {P : Nat} {loop : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = loop.length)
    (hcode : ∀ k < loop.length, code[P + k]? = loop[k]?)
    (hpure : ∀ instr ∈ filterMask false loop mask, (dstOf instr).isSome) :
    ∀ a b, a ≤ b → b < loop.length →
      (∀ k, a ≤ k → k < b → mask[k]? = some false) →
      rank (P + b) ≤ rank (P + a) := by
  intro a b hab hblt hgap
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hd1 : a + d < loop.length := by omega
    have hmf : mask[a + d]? = some false := hgap (a + d) (by omega) (by omega)
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hdst := hpure ik (filterMask_get_false hlen hik hmf)
    have hik' : code[P + (a + d)]? = some ik := by rw [hcode (a + d) hd1, hik]
    have hch0 : ik.charge = 0 := by cases ik <;> simp_all [dstOf, Instr.charge]
    have hsucc : P + (a + d) + 1 ∈ ik.succs code (P + (a + d)) := by
      cases ik <;> simp_all [dstOf, Instr.succs]
    have hval : (code[P + (a + d) + 1]?).isSome := by
      rw [show P + (a + d) + 1 = P + (a + d + 1) by omega, hcode (a + d + 1) hblt]
      exact isSome_getElem?_iff.mpr hblt
    have hlt := ranked.falls (P + (a + d)) ik hik' hch0 (P + (a + d) + 1) hsucc hval
    have hle := ih (by omega) (fun k hk1 hk2 => hgap k hk1 (by omega))
    rw [show P + (a + (d + 1)) = P + (a + d) + 1 by omega]
    exact Nat.le_trans (Nat.le_of_lt hlt) hle

private theorem succ_in_jump_of_eq {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {q : Nat} (hq : q ∈ instr.succs code pc) (hne : q ≠ pc + 1) :
    ∃ l, jumpTarget instr = some l ∧ findLabel code l = some q := by
  cases instr with
  | jmp l => simp only [Instr.succs, Option.mem_toList] at hq; exact ⟨l, rfl, hq⟩
  | jnz _ l =>
    simp only [Instr.succs, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · exact absurd rfl hne
    · exact ⟨l, rfl, hq⟩
  | jcmp _ _ _ l =>
    simp only [Instr.succs, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · exact absurd rfl hne
    · exact ⟨l, rfl, hq⟩
  | ret _ => simp [Instr.succs] at hq
  | _ => simp only [Instr.succs, List.mem_singleton] at hq; exact absurd hq hne

private theorem succ_fall_through {code code' : List (Instr Nat)} {pc pc' : Nat}
    {instr : Instr Nat} (h : pc' + 1 ∈ instr.succs code' pc')
    (hnotJmp : ∀ l, instr ≠ .jmp l) :
    pc + 1 ∈ instr.succs code pc := by
  cases instr with
  | jmp l => exact absurd rfl (hnotJmp l)
  | jnz _ _ => simp [Instr.succs]
  | jcmp _ _ _ _ => simp [Instr.succs]
  | ret _ => simp [Instr.succs] at h
  | _ => simp [Instr.succs]

private theorem scaledRank_le_outside {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    (hzero : origIndex mask 0 = 0) (hneL' : 0 < L') {q origQ : Nat}
    (hmap : (q < P ∧ origQ = q) ∨ (P + H + L' ≤ q ∧ origQ = q) ∨ (q = P ∧ origQ = P)) :
    scaledRank P H L' mask rank q ≤ rank origQ * (H + 2) + (H + 1) := by
  unfold scaledRank
  rcases hmap with ⟨h1, hq⟩ | ⟨h1, hq⟩ | ⟨hq, horig⟩
  · subst hq; simp [h1]
  · subst hq
    simp [show ¬ origQ < P by omega, show ¬ origQ < P + H by omega,
      show ¬ origQ < P + H + L' by omega]
  · rw [hq, horig]
    by_cases hH : P < P + H
    · simp [show ¬ P < P by omega, hH]
    · simp [show ¬ P < P by omega, hH, show P < P + H + L' by omega, hzero]

private theorem scaledRank_p_bounds {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    {p origP : Nat} (hmap : (p < P ∧ origP = p) ∨ (P + H + L' ≤ p ∧ origP = p)) :
    rank origP * (H + 2) ≤ scaledRank P H L' mask rank p := by
  unfold scaledRank
  rcases hmap with ⟨h1, hp⟩ | ⟨h1, hp⟩
  · subst hp; simp [h1]
  · subst hp
    simp [show ¬ origP < P by omega, show ¬ origP < P + H by omega,
      show ¬ origP < P + H + L' by omega]

private theorem scaledRank_lt_of_rank_lt {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    (hzero : origIndex mask 0 = 0) (hneL' : 0 < L') {q p origQ origP : Nat}
    (hq : (q < P ∧ origQ = q) ∨ (P + H + L' ≤ q ∧ origQ = q) ∨ (q = P ∧ origQ = P))
    (hp : (p < P ∧ origP = p) ∨ (P + H + L' ≤ p ∧ origP = p))
    (hlt : rank origQ < rank origP) :
    scaledRank P H L' mask rank q < scaledRank P H L' mask rank p := by
  have hmul : (rank origQ + 1) * (H + 2) ≤ rank origP * (H + 2) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hqB := scaledRank_le_outside (mask := mask) (rank := rank) hzero hneL' hq
  have hpB := scaledRank_p_bounds (P := P) (H := H) (L' := L') (mask := mask) (rank := rank) hp
  omega

/-- **A step accepted by `LicmCheck.checkStep` preserves `Lin.Ranked`.** -/
theorem checkStep_ranked {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) :
    ∃ rank' span', Ranked code' rank' span' := by
  have chk := checkStep_ok ok
  let P := (preOf code plan).length
  let H := (hoistedOf code plan).length
  let L := (loopOf code plan).length
  let L' := (loop'Of code plan).length
  have hsum : H + L' = L := code_len_parts chk
  have hneL : 0 < L := by
    obtain ⟨_, h⟩ := chk.headerLabel; exact (List.getElem?_eq_some_iff.mp h).1
  have hcodeP : (code[P]?).isSome := by
    rw [show P = (preOf code plan).length + 0 by simp [P], code_get_loop chk hneL]
    exact isSome_getElem?_iff.mpr hneL
  obtain ⟨hneL', hlastOrig⟩ := origIndex_last chk.maskLen chk.lastKept
  have hneL'_def : 0 < L' := hneL'
  obtain ⟨_, hzeroOrig⟩ := mask_zero_true chk
  refine ⟨scaledRank P H L' plan.mask rank, span * (H + 2), ?below, ?falls⟩
  case below =>
    intro pc' instr' hpc'
    simp only [scaledRank]
    split
    · have hc : code[pc']? = some instr' := by rw [← code_get_pre chk ‹_›, hpc']
      have hmul : (rank pc' + 1) * (H + 2) ≤ span * (H + 2) :=
        Nat.mul_le_mul_right _ (ranked.below pc' instr' hc)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · split
      · obtain ⟨iP, hiP⟩ := Option.isSome_iff_exists.mp hcodeP
        have hmul : (rank P + 1) * (H + 2) ≤ span * (H + 2) :=
          Nat.mul_le_mul_right _ (ranked.below P iP hiP)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · split
        · rename_i h1 h2 h3
          let j := pc' - (P + H)
          have hj : j < L' := by omega
          have hlt := origIndex_lt chk.maskLen hj
          obtain ⟨_, heq, _⟩ := origIndex_spec chk.maskLen hj
          have hc : code[P + origIndex plan.mask j]? = some instr' := by
            rw [show P = (preOf code plan).length by rfl, code_get_loop chk hlt, ← heq]
            change (loop'Of code plan)[j]? = some instr'
            rw [← code'_get_loop' chk hj, show P + H + j = pc' by omega, hpc']
          exact Nat.mul_lt_mul_of_pos_right (ranked.below _ _ hc) (by omega)
        · have hge : P + L ≤ pc' := by omega
          have hc : code[pc']? = some instr' := by rw [← code_get_post chk hge, hpc']
          exact Nat.mul_lt_mul_of_pos_right (ranked.below _ _ hc) (by omega)
  case falls =>
    intro pc' instr' hpc' hch0 q' hq' hval'
    have stepOutside :
        (pc' < P ∨ P + H + L' ≤ pc') →
        code[pc']? = some instr' →
        (pc' + 1 ≤ P ∨ P + H + L' ≤ pc' + 1) →
        scaledRank P H L' plan.mask rank q' < scaledRank P H L' plan.mask rank pc' := by
      intro hpSide hpc hNextOutside
      have hpBound : (pc' < P ∧ pc' = pc') ∨ (P + H + L' ≤ pc' ∧ pc' = pc') :=
        hpSide.imp (fun h => ⟨h, rfl⟩) (fun h => ⟨h, rfl⟩)
      by_cases hqeq : q' = pc' + 1
      · by_cases hjmp' : ∃ l, instr' = .jmp l
        · obtain ⟨l, rfl⟩ := hjmp'
          simp only [Instr.succs, Option.mem_toList] at hq'
          have hOut : ¬ (P ≤ pc' ∧ pc' < P + L) := by rcases hpSide with h | h <;> omega
          have htarget := outside_noEntryJump_target chk hOut hpc rfl
          have hfl : findLabel code l = some q' := htarget.1 ▸ hq'
          have hnotIn := htarget.2 q' hfl
          have hval : (code[q']?).isSome := by have := findLabel_get hfl; simp [this]
          have hlt := ranked.falls pc' (.jmp l) hpc hch0 q' (by simp [Instr.succs, hfl]) hval
          have hqDom : (q' < P ∧ q' = q') ∨ (P + H + L' ≤ q' ∧ q' = q') ∨ (q' = P ∧ q' = P) := by
            rcases Nat.lt_or_ge q' P with hltP | hgeP
            · exact .inl ⟨hltP, rfl⟩
            · exact .inr (.inl ⟨by omega, rfl⟩)
          exact scaledRank_lt_of_rank_lt hzeroOrig hneL'_def hqDom hpBound hlt
        · have hnj : ∀ l, instr' ≠ .jmp l := fun l h => hjmp' ⟨l, h⟩
          have hsucc : pc' + 1 ∈ instr'.succs code pc' := succ_fall_through (hqeq ▸ hq') hnj
          have hval : (code[pc' + 1]?).isSome := by
            rcases hNextOutside with hle | hge
            · rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · rw [← code_get_pre chk hlt]; exact hqeq ▸ hval'
              · rw [heq]; exact hcodeP
            · rw [← code_get_post chk (by omega)]; exact hqeq ▸ hval'
          have hlt := ranked.falls pc' instr' hpc hch0 (pc' + 1) hsucc hval
          have hqDom : (q' < P ∧ q' = q') ∨ (P + H + L' ≤ q' ∧ q' = q') ∨ (q' = P ∧ q' = P) := by
            rcases hNextOutside with hle | hge
            · rcases Nat.lt_or_eq_of_le hle with hltP | heqP
              · exact .inl ⟨hqeq ▸ hltP, rfl⟩
              · exact .inr (.inr ⟨hqeq.trans heqP, hqeq.trans heqP⟩)
            · exact .inr (.inl ⟨hqeq ▸ hge, rfl⟩)
          rw [← hqeq] at hlt
          exact scaledRank_lt_of_rank_lt hzeroOrig hneL'_def hqDom hpBound hlt
      · obtain ⟨l, hl, hfl'⟩ := succ_in_jump_of_eq hq' hqeq
        have hOut : ¬ (P ≤ pc' ∧ pc' < P + L) := by rcases hpSide with h | h <;> omega
        have htarget := outside_noEntryJump_target chk hOut hpc hl
        have hfl : findLabel code l = some q' := htarget.1 ▸ hfl'
        have hnotIn := htarget.2 q' hfl
        have hsucc : q' ∈ instr'.succs code pc' := by cases instr' <;> simp_all [jumpTarget, Instr.succs]
        have hval : (code[q']?).isSome := by have := findLabel_get hfl; simp [this]
        have hlt := ranked.falls pc' instr' hpc hch0 q' hsucc hval
        have hqDom : (q' < P ∧ q' = q') ∨ (P + H + L' ≤ q' ∧ q' = q') ∨ (q' = P ∧ q' = P) := by
          rcases Nat.lt_or_ge q' P with hltP | hgeP
          · exact .inl ⟨hltP, rfl⟩
          · exact .inr (.inl ⟨by omega, rfl⟩)
        exact scaledRank_lt_of_rank_lt hzeroOrig hneL'_def hqDom hpBound hlt
    by_cases hp1 : pc' < P
    · have hpc : code[pc']? = some instr' := by rw [← code_get_pre chk hp1, hpc']
      exact stepOutside (.inl hp1) hpc (.inl (by omega))
    · by_cases hp2 : pc' < P + H
      · have hmem : instr' ∈ hoistedOf code plan := by
          have := code'_get_hoisted chk (show pc' - P < H by omega)
          rw [show P + (pc' - P) = pc' by omega, hpc'] at this
          exact List.mem_of_getElem? this.symm
        have hdst := checkHoistedSeq_dsts chk.hoistedOk instr' hmem
        have hsucc : instr'.succs code' pc' = [pc' + 1] := by
          cases instr' <;> simp_all [dstOf, Instr.succs]
        rw [hsucc, List.mem_singleton] at hq'
        subst hq'
        simp only [scaledRank, hp1, ↓reduceIte, hp2]
        by_cases hp2' : pc' + 1 < P + H
        · simp [show ¬ pc' + 1 < P by omega, hp2']; omega
        · have hq0 : pc' + 1 - (P + H) = 0 := by omega
          simp [show ¬ pc' + 1 < P by omega, hp2', show pc' + 1 < P + H + L' by omega, hq0, hzeroOrig]
          omega
      · by_cases hp3 : pc' < P + H + L'
        · let j := pc' - (P + H)
          have hj : j < L' := by omega
          have hlt := origIndex_lt chk.maskLen hj
          obtain ⟨_, heq, _⟩ := origIndex_spec chk.maskLen hj
          let i := origIndex plan.mask j
          have hpc : code[P + i]? = some instr' := by
            rw [show P = (preOf code plan).length by rfl, code_get_loop chk hlt, ← heq]
            change (loop'Of code plan)[j]? = some instr'
            rw [← code'_get_loop' chk hj, show P + H + j = pc' by omega, hpc']
          have hrankPc' : scaledRank P H L' plan.mask rank pc' = rank (P + i) * (H + 2) := by
            simp [scaledRank, hp1, hp2, hp3]; rfl
          rw [hrankPc']
          by_cases hfall : q' = pc' + 1 ∧ ∀ l, instr' ≠ .jmp l
          · obtain ⟨rfl, hnj⟩ := hfall
            rcases Nat.lt_or_ge (j + 1) L' with hj1 | hj1
            · have hsucc : P + i + 1 ∈ instr'.succs code (P + i) := succ_fall_through hq' hnj
              have hlt1 := origIndex_lt chk.maskLen hj1
              have hval1 : (code[P + i + 1]?).isSome := by
                have := origIndex_lt_succ (mask := plan.mask) j
                rw [show P + i + 1 = P + (i + 1) by omega,
                  show P = (preOf code plan).length by rfl, code_get_loop chk (by omega)]
                exact isSome_getElem?_iff.mpr (by omega)
              have hltR1 := ranked.falls (P + i) instr' hpc hch0 (P + i + 1) hsucc hval1
              have hchain := rank_drop_chain ranked chk.maskLen
                (fun k hk => code_get_loop chk hk)
                (checkHoistedSeq_dsts chk.hoistedOk) (i + 1) (origIndex plan.mask (j + 1))
                (by have := origIndex_lt_succ (mask := plan.mask) j; omega) hlt1
                (fun k hk1 hk2 => origIndex_gap_false (by omega) hk2)
              have hltR : rank (P + origIndex plan.mask (j + 1)) < rank (P + i) := by
                rw [show P + (i + 1) = P + i + 1 by omega] at hchain
                exact Nat.lt_of_le_of_lt hchain hltR1
              simp only [scaledRank, show ¬ pc' + 1 < P by omega, ↓reduceIte,
                show ¬ pc' + 1 < P + H by omega, show pc' + 1 < P + H + L' by omega,
                show pc' + 1 - (P + H) = j + 1 by omega]
              exact Nat.mul_lt_mul_of_pos_right hltR (by omega)
            · have hjLast : j = L' - 1 := by omega
              have hiEnd : i + 1 = L := by
                rw [show i = origIndex plan.mask j from rfl, hjLast]; exact hlastOrig
              have hsucc : P + i + 1 ∈ instr'.succs code (P + i) := succ_fall_through hq' hnj
              have hqEq : pc' + 1 = P + L := by omega
              have hvalPost : (code[P + L]?).isSome := by
                rw [← code_get_post chk (by omega), ← hqEq]; exact hval'
              rw [show P + i + 1 = P + L by omega] at hsucc
              have hltR := ranked.falls (P + i) instr' hpc hch0 (P + L) hsucc hvalPost
              rw [hqEq]
              simp only [scaledRank, show ¬ P + L < P by omega, ↓reduceIte,
                show ¬ P + L < P + H by omega, show ¬ P + L < P + H + L' by omega]
              exact Nat.mul_lt_mul_of_pos_right hltR (by omega : 0 < H + 2)
          · have hjmp : ∃ l, jumpTarget instr' = some l ∧ findLabel code' l = some q' := by
              by_cases hqeq : q' = pc' + 1
              · have : ∃ l, instr' = .jmp l :=
                  Classical.byContradiction fun hnj => hfall ⟨hqeq, fun l hl => hnj ⟨l, hl⟩⟩
                obtain ⟨l, rfl⟩ := this
                simp only [Instr.succs, Option.mem_toList] at hq'
                exact ⟨l, rfl, hq'⟩
              · exact succ_in_jump_of_eq hq' hqeq
            obtain ⟨l, hl, hfl'⟩ := hjmp
            obtain ⟨hL, hO⟩ := findLabel_split chk l
            by_cases hc : P ≤ (findLabel code l).getD 0 ∧
                (findLabel code l).getD 0 < P + L ∧ (findLabel code l).isSome
            · obtain ⟨jt, hcEq, hjtLt, hc'Eq⟩ := hL hc
              rw [show (preOf code plan).length = P by rfl] at hcEq hc'Eq
              rw [hfl'] at hc'Eq; have hqEq := Option.some.inj hc'Eq
              have hsucc : P + jt ∈ instr'.succs code (P + i) := by
                cases instr' <;> simp_all [jumpTarget, Instr.succs]
              have hval : (code[P + jt]?).isSome := by
                have := findLabel_get hcEq; exact isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp this).1
              have hltR := ranked.falls (P + i) instr' hpc hch0 (P + jt) hsucc hval
              have hlabT : (loopOf code plan)[jt]? = some (.label l) := by
                rw [← code_get_loop chk hjtLt]; exact findLabel_get hcEq
              have hmT : plan.mask[jt]? = some true := by
                obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp
                  (isSome_getElem?_iff.mpr (by rw [chk.maskLen]; exact hjtLt))
                cases bt
                · have := checkHoistedSeq_dsts chk.hoistedOk _
                    (filterMask_get_false chk.maskLen hlabT hbt)
                  simp [dstOf] at this
                · exact hbt
              have hkbLt : keptBefore plan.mask jt < L' := by
                have := filterMask_get_keptBefore chk.maskLen hlabT hmT
                exact (List.getElem?_eq_some_iff.mp this).1
              have horig : origIndex plan.mask (keptBefore plan.mask jt) = jt := origIndex_keptBefore hmT
              rw [hqEq]
              change scaledRank P H L' plan.mask rank (P + H + keptBefore plan.mask jt) <
                rank (P + i) * (H + 2)
              simp only [scaledRank,
                show ¬ (P + H + keptBefore plan.mask jt) < P by omega, ↓reduceIte,
                show ¬ (P + H + keptBefore plan.mask jt) < P + H by omega,
                show P + H + keptBefore plan.mask jt < P + H + L' by omega]
              rw [Nat.add_sub_cancel_left, horig]
              exact Nat.mul_lt_mul_of_pos_right hltR (by omega : 0 < H + 2)
            · have hfl : findLabel code l = some q' := (hO hc).symm.trans hfl'
              have hsucc : q' ∈ instr'.succs code (P + i) := by
                cases instr' <;> simp_all [jumpTarget, Instr.succs]
              have hval : (code[q']?).isSome := by
                have := findLabel_get hfl; exact isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp this).1
              have hltR := ranked.falls (P + i) instr' hpc hch0 q' hsucc hval
              have hnotIn : ¬ (P ≤ q' ∧ q' < P + L) := by
                intro hInq; apply hc; rw [hfl]; simp; exact hInq
              have hqDom : (q' < P ∧ q' = q') ∨ (P + H + L' ≤ q' ∧ q' = q') ∨ (q' = P ∧ q' = P) := by
                rcases Nat.lt_or_ge q' P with hltP | hgeP
                · exact .inl ⟨hltP, rfl⟩
                · exact .inr (.inl ⟨by omega, rfl⟩)
              have hqB := scaledRank_le_outside (mask := plan.mask) (rank := rank) hzeroOrig hneL'_def hqDom
              have hmul : (rank q' + 1) * (H + 2) ≤ rank (P + i) * (H + 2) :=
                Nat.mul_le_mul_right _ hltR
              rw [Nat.add_mul, Nat.one_mul] at hmul
              omega
        · have hge : P + L ≤ pc' := by omega
          have hpc : code[pc']? = some instr' := by rw [← code_get_post chk hge, hpc']
          exact stepOutside (.inr (by omega)) hpc (.inr (by omega))

end Ranked

end Millipede.Backend.LicmSound

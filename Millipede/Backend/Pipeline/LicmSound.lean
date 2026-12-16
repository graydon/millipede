module

public import Millipede.Backend.Pipeline.LicmCheck
public import Millipede.Backend.Pipeline.Pad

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

private theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

/-! ## Length and ticks -/

private theorem code_len_parts {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') :
    (hoistedOf code plan).length + (loop'Of code plan).length = (loopOf code plan).length :=
  filterMask_length (loopOf code plan) plan.mask chk.maskLen

/-- A step accepted by `LicmCheck.checkStep` preserves code length. -/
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

private theorem ticksOf_pure {x : Instr Nat} (h : (dstOf x).isSome) : Opt.ticksOf [x] = [] := by
  cases x <;> (simp only [dstOf, Option.isSome] at h; try contradiction) <;> rfl

private theorem ticksOf_none_of_pure {xs : List (Instr Nat)}
    (h : ∀ instr ∈ xs, (dstOf instr).isSome) : Opt.ticksOf xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [← List.singleton_append, ticksOf_append, ticksOf_pure (h x (.head _)),
      ih fun y hy => h y (.tail _ hy)]
    rfl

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
        rw [← List.singleton_append, ticksOf_append, ticksOf_pure (hPure x (.head _)),
          List.nil_append, ih hk' fun y hy => hPure y (.tail _ hy)]
      · simp only [filterMask, ↓reduceIte] at hPure ⊢
        rw [← List.singleton_append, ticksOf_append,
          ← List.singleton_append (l := xs), ticksOf_append, ih hk' hPure]

/-- A step accepted by `LicmCheck.checkStep` preserves every nonzero `tick` in order. -/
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
  have h := congrArg (·[(preOf code plan).length + k]?) chk.code'Eq
  rw [List.append_assoc _ _ (postOf code plan)] at h
  exact h.trans (getElem?_mid _ _ _ hk)

private theorem code_get_loop {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {i : Nat} (hi : i < (loopOf code plan).length) :
    code[(preOf code plan).length + i]? = (loopOf code plan)[i]? :=
  (congrArg (·[(preOf code plan).length + i]?) chk.codeEq).trans (getElem?_mid _ _ _ hi)

private theorem code'_get_loop' {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {j : Nat} (hj : j < (loop'Of code plan).length) :
    code'[(preOf code plan).length + (hoistedOf code plan).length + j]? =
      (loop'Of code plan)[j]? := by
  have h := congrArg (·[(preOf code plan ++ hoistedOf code plan).length + j]?) chk.code'Eq
  simpa [List.length_append] using
    h.trans (getElem?_mid (preOf code plan ++ hoistedOf code plan) (loop'Of code plan) _ hj)

private theorem hoisted_noLabel {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') : ∀ i ∈ hoistedOf code plan, labelOf i = none :=
  fun i hi => (filterMask_pure_false_none (checkHoistedSeq_dsts chk.hoistedOk) i hi).1

private theorem findLabel_cases {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') (l : Nat) :
    (∃ p < (preOf code plan).length, findLabel code l = some p ∧ findLabel code' l = some p) ∨
    (∃ j < (loopOf code plan).length, findLabel code l = some ((preOf code plan).length + j) ∧
      findLabel code' l =
        some ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j)) ∨
    (∃ q, (preOf code plan).length + (loopOf code plan).length ≤ q ∧
      findLabel code l = some q ∧ findLabel code' l = some q) ∨
    (findLabel code l = none ∧ findLabel code' l = none) := by
  have h1 := congrArg (fun c => findLabel c l) chk.codeEq
  have h2 := congrArg (fun c => findLabel c l) chk.code'Eq
  rw [List.append_assoc, findLabel_append] at h1
  rw [List.append_assoc, List.append_assoc, findLabel_append] at h2
  cases hPre : findLabel (preOf code plan) l with
  | some p =>
    rw [hPre] at h1 h2
    exact .inl ⟨p, (List.getElem?_eq_some_iff.mp (findLabel_get hPre)).1, h1, h2⟩
  | none =>
    have hHoist := findLabel_none_of_noLabel (hoisted_noLabel chk) l
    rw [hPre, findLabel_append] at h1
    rw [hPre, findLabel_append, hHoist, findLabel_append] at h2
    cases hLoop : findLabel (loopOf code plan) l with
    | some j =>
      rw [hLoop] at h1
      rw [show loop'Of code plan = filterMask true (loopOf code plan) plan.mask from rfl,
        findLabel_filterMask_true chk.maskLen (hoisted_noLabel chk) hLoop] at h2
      exact .inr (.inl ⟨j, (List.getElem?_eq_some_iff.mp (findLabel_get hLoop)).1,
        by simpa [Nat.add_assoc] using h1, by simpa [Nat.add_assoc] using h2⟩)
    | none =>
      have hLoop' := findLabel_none_filterMask_true chk.maskLen (hoisted_noLabel chk) hLoop
      rw [hLoop] at h1
      rw [show findLabel (loop'Of code plan) l = none from hLoop'] at h2
      cases hPost : findLabel (postOf code plan) l with
      | none => simp [hPost] at h1 h2; exact .inr (.inr (.inr ⟨h1, h2⟩))
      | some k =>
        have hsum := code_len_parts chk
        simp only [hPost, Option.map_some] at h1 h2
        exact .inr (.inr (.inl ⟨(preOf code plan).length + (loopOf code plan).length + k,
          by omega, by rw [h1]; congr 1; omega, by rw [h2]; congr 1; omega⟩))

private theorem findLabel_in_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q : Nat}
    (hq : findLabel code l = some q)
    (hIn : (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) :
    ∃ j, q = (preOf code plan).length + j ∧ j < (loopOf code plan).length ∧
      findLabel code' l =
        some ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j) := by
  rcases findLabel_cases chk l with
    ⟨p, _, h1, _⟩ | ⟨j, hj, h1, h2⟩ | ⟨q', _, h1, _⟩ | ⟨h1, _⟩ <;>
    rw [hq] at h1 <;> (try cases h1) <;> first | exact ⟨j, rfl, hj, h2⟩ | omega

private theorem findLabel_out_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q : Nat}
    (hq : findLabel code l = some q)
    (hOut : ¬ ((preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length)) :
    findLabel code' l = some q := by
  rcases findLabel_cases chk l with
    ⟨p, _, h1, h2⟩ | ⟨j, hj, h1, _⟩ | ⟨q', _, h1, h2⟩ | ⟨h1, _⟩ <;>
    rw [hq] at h1 <;> (try cases h1) <;> first | exact h2 | omega

private theorem findLabel_code'_split {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q' : Nat}
    (hq' : findLabel code' l = some q') :
    (∃ j, j < (loopOf code plan).length ∧
        q' = (preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j ∧
        findLabel code l = some ((preOf code plan).length + j)) ∨
      ((q' < (preOf code plan).length ∨
        (preOf code plan).length + (loopOf code plan).length ≤ q') ∧
        findLabel code l = some q') := by
  rcases findLabel_cases chk l with
    ⟨p, hp, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨q, hq, h1, h2⟩ | ⟨_, h2⟩ <;>
    rw [hq'] at h2 <;> (try cases h2)
  · exact .inr ⟨.inl hp, h1⟩
  · exact .inl ⟨j, hj, rfl, h1⟩
  · exact .inr ⟨.inr hq, h1⟩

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
  · rw [List.getElem?_append_right (by simp [List.length_append]; omega)] at h1
    exact List.mem_append_right _ (List.mem_of_getElem? h1.symm)

private theorem outside_noEntryJump_target {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {l : Nat} (hl : jumpTarget instr = some l)
    {q : Nat} (hq : findLabel code l = some q) :
    ¬ ((preOf code plan).length ≤ q ∧
      q < (preOf code plan).length + (loopOf code plan).length) ∧
    findLabel code' l = some q := by
  have hno := chk.noEntryJump instr (mem_outside_of_not_in_loop chk hOut hi)
  simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotIn : ¬ ((preOf code plan).length ≤ q ∧
      q < (preOf code plan).length + (loopOf code plan).length) := by
    intro hInq
    obtain ⟨j, rfl, hj, _⟩ := findLabel_in_loop chk hq hInq
    have hlab : (loopOf code plan)[j]? = some (.label l) := by
      rw [← code_get_loop chk hj]; exact findLabel_get hq
    have hmem : l ∈ (loopOf code plan).filterMap labelOf :=
      List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hlab, rfl⟩
    have := List.contains_iff_mem.mpr hmem
    simp_all
  exact ⟨hnotIn, findLabel_out_loop chk hq hnotIn⟩

/-! ## Soundness of `hoisted` execution -/

section Soundness

variable {width : Nat}

private def pureVal (setting : Setting Nat width) (vals : Nat → Word width) : Instr Nat → Word width
  | .mov _ src => Operand.eval vals src
  | .bin _ op lhs rhs => op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | .frameAddr _ offset => BitVec.ofNat width (setting.dataAddr + offset)
  | _ => 0

private def HoistedHolds (setting : Setting Nat width) (vals : Nat → Word width)
    (h : Instr Nat) : Prop :=
  ∃ dst, dstOf h = some dst ∧ vals dst = pureVal setting vals h

private abbrev nextState (state : State Nat width) (vals : Nat → Word width) : State Nat width :=
  { state with pc := state.pc + 1, vals := vals }

private theorem dstOf_defs {h : Instr Nat} {d : Nat} (hd : dstOf h = some d) : defsOf h = [d] := by
  cases h <;> (simp only [dstOf] at hd; try contradiction) <;> cases hd <;> rfl

private theorem pureVal_congr {setting : Setting Nat width} {vals vals' : Nat → Word width}
    {h : Instr Nat} (agree : ∀ x ∈ usesOf h, vals' x = vals x) :
    pureVal setting vals' h = pureVal setting vals h := by
  cases h with
  | mov _ src => exact Operand.eval_agree agree
  | bin _ op lhs rhs =>
    simp only [pureVal]
    rw [Operand.eval_agree fun x hx => agree x (by simp [usesOf, hx]),
      Operand.eval_agree fun x hx => agree x (by simp [usesOf, hx])]
  | _ => rfl

private theorem step_pureVal {setting : Setting Nat width} {code : List (Instr Nat)}
    {state : State Nat width} {h : Instr Nat} {dst : Nat}
    (hi : code[state.pc]? = some h) (hd : dstOf h = some dst) :
    step setting code state =
      some (.running (nextState state (setVal state.vals dst (pureVal setting state.vals h)))) := by
  cases h <;> (simp only [dstOf] at hd; try contradiction) <;> cases hd
  · exact step_mov setting hi
  · exact step_bin setting hi
  · exact step_frameAddr setting hi

private theorem hoistedHolds_congr {setting : Setting Nat width} {vals vals' : Nat → Word width}
    {h : Instr Nat} (agree : ∀ x ∈ defsOf h ++ usesOf h, vals' x = vals x)
    (holds : HoistedHolds setting vals h) : HoistedHolds setting vals' h := by
  obtain ⟨dst, hd, heq⟩ := holds
  have hmem : dst ∈ defsOf h := by rw [dstOf_defs hd]; simp
  exact ⟨dst, hd, by
    rw [agree dst (by simp [hmem]), heq, pureVal_congr fun x hx => agree x (by simp [hx])]⟩

private theorem hoistedHolds_step_pure {setting : Setting Nat width} {code' : List (Instr Nat)}
    {state : State Nat width} {h : Instr Nat} {dst : Nat} (hi : code'[state.pc]? = some h)
    (hdst : dstOf h = some dst) (hnotself : dst ∉ usesOf h) :
    let val := pureVal setting state.vals h
    step setting code' state = some (.running (nextState state (setVal state.vals dst val))) ∧
      HoistedHolds setting (setVal state.vals dst val) h := by
  refine ⟨step_pureVal hi hdst, dst, hdst, ?_⟩
  have hcongr := pureVal_congr (setting := setting) (vals := state.vals)
    (vals' := setVal state.vals dst (pureVal setting state.vals h)) fun x hx => by
      have hne : x ≠ dst := fun e => hnotself (e ▸ hx)
      simp [setVal, hne]
  simp [setVal, hcongr]

private theorem not_mem_of_contains_false {xs : List Nat} {x : Nat}
    (h : xs.contains x = false) : x ∉ xs :=
  fun hm => by have := List.contains_iff_mem.mpr hm; simp_all

private def PrefOk (liveHeader defined : List Nat) (pref : List (Instr Nat)) : Prop :=
  ∀ h ∈ pref, ∃ dst, dstOf h = some dst ∧ dst ∈ defined ∧ dst ∉ liveHeader ∧
    ∀ u ∈ usesOf h, u ∈ defined ∨ u ∈ liveHeader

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
    | none => simp [hdst] at hok
    | some dst =>
      rw [hdst] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true,
        List.contains_iff_mem] at hok
      obtain ⟨⟨⟨⟨hndef_, hnrem_⟩, hnLive_⟩, huses⟩, hrest⟩ := hok
      have hndef := not_mem_of_contains_false hndef_
      have hnLive := not_mem_of_contains_false hnLive_
      have hnotself : dst ∉ usesOf h := fun hu => by
        rcases (huses dst hu).2 with hd' | hl' <;> contradiction
      have hi : code'[state.pc]? = some h := by simpa using hcode 0 (by simp)
      obtain ⟨hstep, hHolds⟩ := hoistedHolds_step_pure (setting := setting) hi hdst hnotself
      let state' := nextState state (setVal state.vals dst (pureVal setting state.vals h))
      have hpref' : ∀ h0 ∈ pref ++ [h], HoistedHolds setting state'.vals h0 := by
        intro h0 hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨d0, hd0, hmemd, _, huses0⟩ := hprefOk h0 hm
          refine hoistedHolds_congr (fun x hx => ?_) (hpref h0 hm)
          have hne : x ≠ dst := fun eq => by
            subst eq
            simp only [List.mem_append, dstOf_defs hd0, List.mem_singleton] at hx
            rcases hx with rfl | hu
            · exact hndef hmemd
            · rcases huses0 x hu with hd' | hl' <;> contradiction
          simp [state', setVal, hne]
        · simp only [List.mem_singleton] at hm; subst hm; exact hHolds
      have hprefOk' : PrefOk liveHeader (dst :: defined) (pref ++ [h]) := by
        intro h0 hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨d0, hd0, hmemd, hnl, huses0⟩ := hprefOk h0 hm
          exact ⟨d0, hd0, .tail _ hmemd, hnl, fun u hu => (huses0 u hu).imp (.tail _) id⟩
        · simp only [List.mem_singleton] at hm; subst hm
          exact ⟨dst, hdst, .head _, hnLive, fun u hu => (huses u hu).2.imp (.tail _) id⟩
      have hcode' : ∀ k < rest.length, code'[state'.pc + k]? = rest[k]? := fun k hk => by
        have := hcode (k + 1) (by simp; omega)
        simpa [state', nextState, Nat.add_assoc, Nat.add_comm 1] using this
      obtain ⟨state1, hrun, hpc, hmem, hworld, hcost, hcalls, hlive, hall⟩ :=
        ih (dst :: defined) (pref ++ [h]) state' hrest hprefOk' hpref' hcode'
      refine ⟨state1, by rw [List.length_cons, runSteps, hstep]; exact hrun,
        by rw [List.length_cons]; simp only [state'] at hpc; omega,
        hmem, hworld, hcost, hcalls, fun x hx => ?_, by simpa [List.append_assoc] using hall⟩
      rw [hlive x hx]
      have hne : x ≠ dst := fun eq => hnLive (eq ▸ hx)
      simp [state', setVal, hne]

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

private structure SimState (code : List (Instr Nat)) (plan : LoopPlan) (code' : List (Instr Nat))
    (setting : Setting Nat width) (state state' : State Nat width) : Prop where
  mem : state'.mem = state.mem
  world : state'.world = state.world
  cost : state'.cost = state.cost
  calls : state'.calls = state.calls
  live : ∀ x ∈ liveAt plan.live state.pc, state'.vals x = state.vals x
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
  have walk : ∀ defined (xs : List (Instr Nat)),
      checkHoistedSeq ((loop'Of code plan).flatMap defsOf)
        (liveAt plan.live plan.headerPc) defined xs = true →
      ∀ h ∈ xs, ∀ x ∈ defsOf h ++ usesOf h, x ∉ (loop'Of code plan).flatMap defsOf := by
    intro defined xs hok h hm
    induction xs generalizing defined with
    | nil => cases hm
    | cons y ys ih =>
      simp only [checkHoistedSeq] at hok
      cases hyd : dstOf y with
      | none => simp [hyd] at hok
      | some d =>
        simp only [hyd, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
        rcases List.mem_cons.mp hm with rfl | hm
        · intro x hx
          simp only [List.mem_append, dstOf_defs hyd, List.mem_singleton] at hx
          rcases hx with rfl | hx
          · exact not_mem_of_contains_false hok.1.1.1.2
          · exact not_mem_of_contains_false (hok.1.2 x hx).1
        · exact ih (d :: defined) hok.2 hm
  exact fun h hm => hoistedHolds_congr
    (fun x hx => agree x (walk [] (hoistedOf code plan) chk.hoistedOk h hm x hx))
    (holds h hm)

private theorem noEntryJump_succ {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut : ¬ ((preOf code plan).length ≤ pc ∧
      pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {q : Nat} (hq : q ∈ successors code pc instr)
    (hIn : (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) :
    q = (preOf code plan).length := by
  have jumpAbsurd : ∀ l, jumpTarget instr = some l → findLabel code l = some q → False :=
    fun l hl hf => (outside_noEntryJump_target chk hOut hi hl hf).1 hIn
  cases instr with
  | jmp l => simp only [successors, Option.mem_toList] at hq; exact absurd hq (jumpAbsurd l rfl)
  | jnz _ l | jcmp _ _ _ l =>
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · omega
    · exact absurd hq (jumpAbsurd l rfl)
  | ret _ => simp [successors] at hq
  | _ => simp only [successors, List.mem_singleton] at hq; omega

private theorem step_preserves_nondef {setting : Setting Nat width} {code : List (Instr Nat)}
    {state state1 : State Nat width} {instr : Instr Nat}
    (hi : code[state.pc]? = some instr) (hnc : noCall instr = true)
    (hstep : step setting code state = some (.running state1))
    {x : Nat} (hx : x ∉ defsOf instr) : state1.vals x = state.vals x := by
  cases instr with
  | call => simp [noCall] at hnc
  | ret _ => rw [step_ret setting hi] at hstep; cases hstep
  | _ =>
    unfold step at hstep; rw [hi] at hstep; dsimp only at hstep
    simp only [defsOf, List.mem_singleton] at hx
    repeat' split at hstep
    all_goals simp only [State.next, State.jump, Option.map_eq_some_iff, Option.some.injEq,
      Config.running.injEq, reduceCtorEq] at hstep
    all_goals try obtain ⟨_, hset, rfl⟩ := hstep
    all_goals try obtain rfl := hstep
    all_goals try exact setVals_other hset (by simp [hx])
    all_goals try simp [setVal, hx]
    all_goals rfl

private theorem live_setVal {vals vals' : Nat → Word width} {inn out : List Nat} {dst : Nat}
    {val : Word width} (hagree : ∀ x ∈ inn, vals' x = vals x)
    (hsucc : ∀ x ∈ out, x ∈ [dst] ∨ x ∈ inn) :
    ∀ x ∈ out, setVal vals' dst val x = setVal vals dst val x := by
  intro x hx
  rcases hsucc x hx with hd | hp
  · simp only [List.mem_singleton] at hd; subst hd; simp [setVal]
  · by_cases hxd : x = dst <;> simp [setVal, hxd, hagree x hp]

private theorem jumpTarget_mem_successors {code : List (Instr Nat)} {pc : Nat}
    {instr : Instr Nat} {l q : Nat} (hl : jumpTarget instr = some l) (hf : findLabel code l = some q) :
    q ∈ successors code pc instr := by
  cases instr <;> (simp only [jumpTarget] at hl; try contradiction) <;>
    cases hl <;> simp [successors, hf]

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
        ((state1.pc = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
          (∃ l, jumpTarget instr = some l ∧ findLabel code l = some state1.pc ∧
            findLabel code' l = some state1'.pc)) := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at hlive hi
  have ev : ∀ op, (∀ x ∈ operandLocs op, x ∈ usesOf instr) →
      Operand.eval state'.vals op = Operand.eval state.vals op :=
    fun op sub => Operand.eval_agree fun x hx => hagree x (huses x (sub x hx))
  have evs : ∀ ops, (∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf instr) →
      Operand.evalList state'.vals ops = Operand.evalList state.vals ops :=
    fun ops sub => Operand.evalList_agree fun x hx => hagree x (huses x (sub x hx))
  have liveKeep : ∀ q ∈ successors code state.pc instr, defsOf instr = [] →
      ∀ x ∈ liveAt live q, state'.vals x = state.vals x :=
    fun q hq hnd x hx => hagree x (by simpa [hnd] using hsucc q hq x hx)
  have mkJump : ∀ l q (hl : jumpTarget instr = some l) (hd : defsOf instr = [])
      (hq : findLabel code l = some q) (hq' : ∃ q', findLabel code' l = some q'),
      ∃ state1', state'.jump code' l = some (.running state1') ∧
        state1'.mem = state.mem ∧ state1'.world = state.world ∧
        state1'.cost = state.cost ∧ state1'.calls = state.calls ∧
        (∀ x ∈ liveAt live q, state1'.vals x = state.vals x) ∧
        ((q = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
          (∃ l, jumpTarget instr = some l ∧ findLabel code l = some q ∧
            findLabel code' l = some state1'.pc)) := by
    intro l q hl hd hq ⟨q', hq'⟩
    exact ⟨{ state' with pc := q' }, by simp [State.jump, hq'], hmem, hworld, hcost, hcalls,
      liveKeep q (jumpTarget_mem_successors hl hq) hd, .inr ⟨l, hl, hq, hq'⟩⟩
  have finish : ∀ {vals₁ vals₂ : Nat → Word width} {mem₁ mem₂ world₁ world₂ cost₁ cost₂ calls₁ calls₂},
      step setting code' state' = some (.running ⟨state'.pc + 1, vals₂, mem₂, world₂, cost₂, calls₂⟩) →
      (∀ x ∈ liveAt live (state.pc + 1), vals₂ x = vals₁ x) →
      mem₂ = mem₁ → world₂ = world₁ → cost₂ = cost₁ → calls₂ = calls₁ →
      ∃ state1', step setting code' state' = some (.running state1') ∧
        state1'.mem = mem₁ ∧ state1'.world = world₁ ∧ state1'.cost = cost₁ ∧ state1'.calls = calls₁ ∧
        (∀ x ∈ liveAt live (state.pc + 1), state1'.vals x = vals₁ x) ∧
        ((state.pc + 1 = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
          (∃ l, jumpTarget instr = some l ∧ findLabel code l = some (state.pc + 1) ∧
            findLabel code' l = some state1'.pc)) :=
    fun hstep' hv hm hw hc hcl => ⟨_, hstep', hm, hw, hc, hcl, hv, .inl ⟨rfl, rfl⟩⟩
  cases instr with
  | mov dst src =>
    rw [step_mov setting hi] at hstep; cases hstep; dsimp only [State.next]
    exact finish (by rw [step_mov setting hj, ev src (by simp [usesOf])]; rfl)
      (live_setVal hagree (hsucc _ (by simp [successors]))) hmem hworld hcost hcalls
  | bin dst op lhs rhs =>
    rw [step_bin setting hi] at hstep; cases hstep; dsimp only [State.next]
    exact finish (by rw [step_bin setting hj, ev lhs fun _ hx => by simp [usesOf, hx],
      ev rhs fun _ hx => by simp [usesOf, hx]]; rfl)
      (live_setVal hagree (hsucc _ (by simp [successors]))) hmem hworld hcost hcalls
  | frameAddr dst offset =>
    rw [step_frameAddr setting hi] at hstep; cases hstep; dsimp only [State.next]
    exact finish (by rw [step_frameAddr setting hj]; rfl)
      (live_setVal hagree (hsucc _ (by simp [successors]))) hmem hworld hcost hcalls
  | load dst w addr offset =>
    rw [step_load setting hi] at hstep
    obtain ⟨val, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep; dsimp only [State.next]
    exact finish (by rw [step_load setting hj, hmem, ev addr (by simp [usesOf]), hload]; simp [State.next, hmem])
      (live_setVal hagree (hsucc _ (by simp [successors]))) hmem hworld hcost hcalls
  | store w addr offset src =>
    rw [step_store setting hi] at hstep
    obtain ⟨mem1, hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact finish (by rw [step_store setting hj, hmem, ev addr fun _ hx => by simp [usesOf, hx],
      ev src fun _ hx => by simp [usesOf, hx], hst]; simp)
      (liveKeep _ (by simp [successors]) rfl) rfl hworld hcost hcalls
  | loadIdx dst w base index scale offset =>
    rw [step_loadIdx setting hi] at hstep
    obtain ⟨val, hload, rfl⟩ := Option.map_eq_some_iff.mp hstep; dsimp only [State.next]
    exact finish (by rw [step_loadIdx setting hj, hmem, ev base fun _ hx => by simp [usesOf, hx],
      ev index fun _ hx => by simp [usesOf, hx], hload]; simp [State.next, hmem])
      (live_setVal hagree (hsucc _ (by simp [successors]))) hmem hworld hcost hcalls
  | storeIdx w base index scale offset src =>
    rw [step_storeIdx setting hi] at hstep
    obtain ⟨mem1, hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact finish (by rw [step_storeIdx setting hj, hmem, ev base fun _ hx => by simp [usesOf, hx],
      ev index fun _ hx => by simp [usesOf, hx], ev src fun _ hx => by simp [usesOf, hx], hst]; simp)
      (liveKeep _ (by simp [successors]) rfl) rfl hworld hcost hcalls
  | call sym args dsts =>
    rw [step_call setting hi] at hstep
    obtain ⟨out, hout, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨vals1, hset, rfl⟩ := Option.map_eq_some_iff.mp hbind; dsimp only [State.next]
    obtain ⟨vals1', hset'⟩ := setVals_isSome _ dsts out.results (setVals_lengths hset)
    have hstep' : step setting code' state' = some (.running
        ⟨state'.pc + 1, vals1', out.mem, out.world, state'.cost, state'.calls + 1⟩) := by
      rw [step_call setting hj, hworld, evs args (by simp [usesOf]), hmem, hout,
        Option.bind_some, hset', Option.map_some]
    refine finish hstep' (fun x hx => setVals_agree hset hset' x ?_) rfl rfl hcost (by simp [hcalls])
    rcases hsucc _ (by simp [successors]) x hx with hd | hl
    · exact .inr hd
    · left; by_cases hcl : setting.clobbered x <;> simp [hcl, hcalls, hagree x hl]
  | syscall args dst =>
    rw [step_syscall setting hi] at hstep
    obtain ⟨out, hout, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨vals1, hset, rfl⟩ := Option.map_eq_some_iff.mp hbind; dsimp only [State.next]
    obtain ⟨vals1', hset'⟩ := setVals_isSome state'.vals [dst] out.results (setVals_lengths hset)
    have hstep' : step setting code' state' = some (.running
        ⟨state'.pc + 1, vals1', out.mem, out.world, state'.cost, state'.calls + 1⟩) := by
      rw [step_syscall setting hj, hworld, hmem, evs args (by simp [usesOf]), hout,
        Option.bind_some, hset', Option.map_some]
    refine finish hstep' (fun x hx => setVals_agree hset hset' x ?_) rfl rfl hcost (by simp [hcalls])
    rcases hsucc _ (by simp [successors]) x hx with hd | hl
    · exact .inr hd
    · exact .inl (hagree x hl)
  | label l =>
    rw [step_label setting hi] at hstep; cases hstep; dsimp only [State.next]
    exact finish (step_label setting hj) (liveKeep _ (by simp [successors]) rfl) hmem hworld hcost hcalls
  | tick n =>
    rw [step_tick setting hi] at hstep; cases hstep; dsimp only [State.next]
    exact finish (step_tick setting hj) (liveKeep _ (by simp [successors]) rfl) hmem hworld (by simp [hcost]) hcalls
  | jmp l =>
    rw [step_jmp setting hi] at hstep
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rw [step_jmp setting hj]
    exact mkJump l q rfl rfl hq (hjump l rfl q hq)
  | jnz cond l =>
    rw [step_jnz setting hi] at hstep
    have hc := ev cond (by simp [usesOf])
    split at hstep
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hstep
      rw [step_jnz setting hj, hc, ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact mkJump l q rfl rfl hq (hjump l rfl q hq)
    · cases hstep; dsimp only [State.next]
      exact finish (by rw [step_jnz setting hj, hc]; split <;> first | contradiction | rfl)
        (liveKeep _ (by simp [successors]) rfl) hmem hworld hcost hcalls
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hi] at hstep
    have hl := ev lhs fun _ hx => by simp [usesOf, hx]
    have hr := ev rhs fun _ hx => by simp [usesOf, hx]
    split at hstep
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hstep
      rw [step_jcmp setting hj, hl, hr, ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact mkJump l q rfl rfl hq (hjump l rfl q hq)
    · cases hstep; dsimp only [State.next]
      exact finish (by rw [step_jcmp setting hj, hl, hr]; split <;> first | contradiction | rfl)
        (liveKeep _ (by simp [successors]) rfl) hmem hworld hcost hcalls
  | ret vals =>
    rw [step_ret setting hi] at hstep; cases hstep
    rw [step_ret setting hj, evs vals (by simp [usesOf]), hmem, hworld, hcost]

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
  obtain ⟨instr, hi⟩ : ∃ instr, code[state.pc]? = some instr := by
    cases hget : code[state.pc]? with
    | none => rw [step_none setting hget] at hstep; cases hstep
    | some instr => exact ⟨instr, rfl⟩
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at chk.liveValid hi
  by_cases hIn : (preOf code plan).length ≤ state.pc ∧
      state.pc < (preOf code plan).length + (loopOf code plan).length
  · have hpos := sim.pos
    simp only [hIn] at hpos
    obtain ⟨hpc', hHoist⟩ := hpos
    let i : Nat := state.pc - (preOf code plan).length
    have hiLen : i < (loopOf code plan).length := by omega
    have hiLoop : (loopOf code plan)[i]? = some instr := by
      rw [← code_get_loop chk hiLen, show (preOf code plan).length + i = state.pc by omega, hi]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (isSome_getElem?_iff.mpr (by rw [chk.maskLen]; exact hiLen))
    cases b
    · have hmemHoist : instr ∈ hoistedOf code plan := filterMask_get_false chk.maskLen hiLoop hb
      obtain ⟨dst, hdst⟩ := Option.isSome_iff_exists.mp (checkHoistedSeq_dsts chk.hoistedOk instr hmemHoist)
      obtain ⟨d', hd', hHoldVal⟩ := hHoist instr hmemHoist
      rw [hdst] at hd'; cases hd'
      have hLastNe : i + 1 < (loopOf code plan).length := Classical.byContradiction fun hge => by
        have hlast := chk.lastKept
        rw [List.getLast?_eq_getElem?, chk.maskLen, show (loopOf code plan).length - 1 = i by omega, hb] at hlast
        cases hlast
      have hpure := step_pureVal (setting := setting) hi hdst
      rw [hpure] at hstep; cases hstep
      have hvalEq : state'.vals dst = pureVal setting state.vals instr :=
        hHoldVal.trans (pureVal_congr fun x hx => sim.live x (huses x hx))
      have hsuccMem : state.pc + 1 ∈ successors code state.pc instr := by
        cases instr <;> (simp only [dstOf] at hdst; try contradiction) <;> simp [successors]
      refine ⟨0, .running state', rfl, sim.mem, sim.world, sim.cost, sim.calls, ?_, ?_⟩
      · intro x hx
        rcases hsuccLive _ hsuccMem x hx with hd | hp
        · rw [dstOf_defs hdst] at hd; simp only [List.mem_singleton] at hd; subst hd
          simp [setVal, hvalEq]
        · by_cases hxd : x = dst <;> simp [setVal, hxd, hvalEq, sim.live x hp]
      · have hNextIn : (preOf code plan).length ≤ state.pc + 1 ∧
            state.pc + 1 < (preOf code plan).length + (loopOf code plan).length := by omega
        dsimp only [nextState]; simp only [hNextIn]
        rw [hpc', show state.pc + 1 - (preOf code plan).length = i + 1 by omega,
          keptBefore_succ_false hb]
        exact ⟨rfl, hHoist⟩
    · have hjLoop' : (loop'Of code plan)[keptBefore plan.mask i]? = some instr :=
        filterMask_get_keptBefore chk.maskLen hiLoop hb
      have hj : code'[state'.pc]? = some instr := by
        rw [hpc', code'_get_loop' chk (List.getElem?_eq_some_iff.mp hjLoop').1]; exact hjLoop'
      have hjump : ∀ l, jumpTarget instr = some l →
          ∀ q, findLabel code l = some q → ∃ q', findLabel code' l = some q' := fun l _ q hq => by
        by_cases hc : (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length
        · obtain ⟨_, _, _, hq'⟩ := findLabel_in_loop chk hq hc; exact ⟨_, hq'⟩
        · exact ⟨q, findLabel_out_loop chk hq hc⟩
      have hm := step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep hjump
      cases config with
      | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
      | running state1 =>
        obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, hpcMode⟩ := hm
        have hnocall : noCall instr = true := chk.noCallInLoop instr (List.mem_of_getElem? hjLoop')
        refine ⟨1, .running state1', by simp [runSteps, hstep'],
          ⟨hmem1, hworld1, hcost1, hcalls1, hlive1, ?_⟩⟩
        split
        · rename_i hIn1
          have hHoist1 := hoisted_preserves_of_remDefs chk hHoist fun x hnx =>
            step_preserves_nondef hj hnocall hstep' fun hxd =>
              hnx (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? hjLoop', hxd⟩)
          refine ⟨?_, hHoist1⟩
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · rw [hpc1', hpc', hpc1, show state.pc + 1 - (preOf code plan).length = i + 1 by omega,
              keptBefore_succ_true hb]
            dsimp only [i]; omega
          · obtain ⟨j, hjEq, _, hcode'L⟩ := findLabel_in_loop chk hq hIn1
            rw [hq'] at hcode'L
            rw [Option.some.inj hcode'L, hjEq, Nat.add_sub_cancel_left]
        · rename_i hOut1
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · have hiEnd : i + 1 = (loopOf code plan).length := by omega
            have hkb := keptBefore_succ_true hb
            rw [hiEnd, keptBefore_len chk.maskLen] at hkb
            have hsum := code_len_parts chk
            rw [hpc1', hpc', hpc1]
            dsimp only [i] at hkb; unfold loop'Of at hsum; omega
          · rw [findLabel_out_loop chk hq hOut1] at hq'; exact (Option.some.inj hq').symm
  · have hpos := sim.pos
    simp only [hIn] at hpos
    have hj : code'[state'.pc]? = some instr := by
      rw [hpos]
      rcases Nat.lt_or_ge state.pc (preOf code plan).length with hlt | hge
      · rw [code_get_pre chk hlt, hi]
      · rw [code_get_post chk (by omega), hi]
    have hjump : ∀ l, jumpTarget instr = some l →
        ∀ q, findLabel code l = some q → ∃ q', findLabel code' l = some q' :=
      fun l hl q hq => ⟨q, (outside_noEntryJump_target chk hIn hi hl hq).2⟩
    have hm := step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep hjump
    cases config with
    | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
    | running state1 =>
      obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, hpcMode⟩ := hm
      have hpcEq : state1'.pc = state1.pc := by
        rcases hpcMode with ⟨h1, h2⟩ | ⟨l, hl, hq, hq'⟩
        · rw [h2, hpos, h1]
        · rw [(outside_noEntryJump_target chk hIn hi hl hq).2] at hq'; exact (Option.some.inj hq').symm
      by_cases hIn1 : (preOf code plan).length ≤ state1.pc ∧
          state1.pc < (preOf code plan).length + (loopOf code plan).length
      · obtain ⟨instr0, hi0, hsucc1⟩ := step_successor hstep
        rw [hi] at hi0; cases hi0
        have hpre := noEntryJump_succ chk hIn hi hsucc1 hIn1
        obtain ⟨state1'', hrunH, hpc'', hmem'', hworld'', hcost'', hcalls'', hliveH, hHoist1''⟩ :=
          runHoisted chk setting state1' (by rw [hpcEq, hpre])
        refine ⟨1 + (hoistedOf code plan).length, .running state1'',
          by rw [runSteps_add]; simp [runSteps, hstep', hrunH],
          ⟨by rw [hmem'', hmem1], by rw [hworld'', hworld1], by rw [hcost'', hcost1],
           by rw [hcalls'', hcalls1], fun x hx => ?_, ?_⟩⟩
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
          exact ⟨steps0 + steps1, by rw [runSteps_add, hrun', Option.bind_some, hrun1]⟩

/-- **A step accepted by `LicmCheck.checkStep` preserves what a function returns.** -/
theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') :
    Opt.Keeps width fn (Opt.withCode fn code') := by
  have chk := checkStep_ok ok
  refine keeps_of_runSteps fun setting state steps out hpc0 hconfig => ?_
  by_cases hZero : (preOf fn.code plan).length = 0
  · obtain ⟨state1, hrunH, hpc1, hmem1, hworld1, hcost1, hcalls1, hlive1, hHoist1⟩ :=
      runHoisted chk setting state (hpc0.trans hZero.symm)
    have hneZero : 0 < (loopOf fn.code plan).length := by
      obtain ⟨_, h⟩ := chk.headerLabel; exact (List.getElem?_eq_some_iff.mp h).1
    have hsim : SimState fn.code plan code' setting state state1 :=
      ⟨hmem1, hworld1, hcost1, hcalls1, by simpa [hpc0, hZero] using hlive1, by
        simp only [hpc0, hZero, Nat.le_refl, Nat.zero_add, hneZero, and_self, ↓reduceIte,
          Nat.sub_self, keptBefore_zero, Nat.add_zero]
        exact ⟨by simpa [hZero] using hpc1, hHoist1⟩⟩
    obtain ⟨steps1, hrun1⟩ := runSteps_sim chk out steps state state1 hsim hconfig
    exact ⟨(hoistedOf fn.code plan).length + steps1, by rw [runSteps_add, hrunH, Option.bind_some, hrun1]⟩
  · have hsim : SimState fn.code plan code' setting state state :=
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by
        simp only [show ¬ ((preOf fn.code plan).length ≤ state.pc ∧
          state.pc < (preOf fn.code plan).length + (loopOf fn.code plan).length) by omega,
          ↓reduceIte]⟩
    exact runSteps_sim chk out steps state state hsim hconfig

end Soundness

/-! ## Preservation of `Ranked` -/

section Ranked

private def scaledRank (P H L' : Nat) (mask : List Bool) (rank : Nat → Nat) (pc' : Nat) : Nat :=
  let S := H + 2
  if pc' < P then rank pc' * S + (H + 1)
  else if pc' < P + H then rank P * S + (H - (pc' - P))
  else if pc' < P + H + L' then rank (P + origIndex mask (pc' - (P + H))) * S
  else rank pc' * S

private theorem mask_zero_true {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') : plan.mask[0]? = some true ∧ origIndex plan.mask 0 = 0 := by
  obtain ⟨l, hlab⟩ := chk.headerLabel
  have hne : 0 < plan.mask.length := by rw [chk.maskLen]; exact (List.getElem?_eq_some_iff.mp hlab).1
  cases hmask : plan.mask with
  | nil => simp [hmask] at hne
  | cons b ks =>
    cases b
    · have hmem := filterMask_get_false chk.maskLen hlab (by simp [hmask])
      have hdst := checkHoistedSeq_dsts chk.hoistedOk _ hmem
      simp [dstOf] at hdst
    · exact ⟨rfl, rfl⟩

private theorem rank_drop_chain {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) {P : Nat} {loop : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = loop.length) (hcode : ∀ k < loop.length, code[P + k]? = loop[k]?)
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
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hprops := dstOf_isSome_props (hpure ik (filterMask_get_false hlen hik (hgap (a + d) (by omega) (by omega))))
    have hik' : code[P + (a + d)]? = some ik := by rw [hcode (a + d) hd1, hik]
    have hsucc : P + (a + d) + 1 ∈ ik.succs code (P + (a + d)) := by
      rw [hprops.2.2.2 code (P + (a + d))]; simp
    have hval : (code[P + (a + d) + 1]?).isSome := by
      rw [show P + (a + d) + 1 = P + (a + d + 1) by omega, hcode (a + d + 1) hblt]
      exact isSome_getElem?_iff.mpr hblt
    have hlt := ranked.falls (P + (a + d)) ik hik' hprops.2.1 (P + (a + d) + 1) hsucc hval
    have hle := ih (by omega) (fun k hk1 hk2 => hgap k hk1 (by omega))
    rw [show P + (a + (d + 1)) = P + (a + d) + 1 by omega]
    exact Nat.le_trans (Nat.le_of_lt hlt) hle

private theorem succ_in_jump_of_eq {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {q : Nat} (hq : q ∈ instr.succs code pc) (hne : q ≠ pc + 1) :
    ∃ l, jumpTarget instr = some l ∧ findLabel code l = some q := by
  cases instr with
  | jmp l => simp only [Instr.succs, Option.mem_toList] at hq; exact ⟨l, rfl, hq⟩
  | jnz _ l | jcmp _ _ _ l =>
    simp only [Instr.succs, List.mem_cons, Option.mem_toList] at hq
    rcases hq with rfl | hq
    · exact absurd rfl hne
    · exact ⟨l, rfl, hq⟩
  | ret _ => simp [Instr.succs] at hq
  | _ => simp only [Instr.succs, List.mem_singleton] at hq; exact absurd hq hne

private theorem succ_fall_through {code code' : List (Instr Nat)} {pc pc' : Nat}
    {instr : Instr Nat} (h : pc' + 1 ∈ instr.succs code' pc')
    (hnotJmp : ∀ l, instr ≠ .jmp l) : pc + 1 ∈ instr.succs code pc := by
  cases instr <;> (try exact absurd rfl (hnotJmp _)) <;> simp [Instr.succs] at h ⊢

private theorem succs_of_jumpTarget {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {l q : Nat} (hl : jumpTarget instr = some l) (hf : findLabel code l = some q) :
    q ∈ instr.succs code pc := by
  cases instr <;> (simp only [jumpTarget] at hl; try contradiction) <;>
    cases hl <;> simp [Instr.succs, hf]

private theorem scaledRank_le_outside {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    (hzero : origIndex mask 0 = 0) (hneL' : 0 < L') {q : Nat}
    (hq : q ≤ P ∨ P + H + L' ≤ q) :
    scaledRank P H L' mask rank q ≤ rank q * (H + 2) + (H + 1) := by
  unfold scaledRank
  rcases hq with hq | hq
  · by_cases hlt : q < P
    · simp [hlt]
    · have hEq : q = P := by omega
      subst hEq
      by_cases hH : q < q + H <;> simp [hlt, hH, show q < q + H + L' by omega, hzero]
  · simp [show ¬ q < P by omega, show ¬ q < P + H by omega, show ¬ q < P + H + L' by omega]

private theorem scaledRank_lt_outside {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    (hzero : origIndex mask 0 = 0) (hneL' : 0 < L') {q p origP : Nat}
    (hq : q ≤ P ∨ P + H + L' ≤ q)
    (hp : rank origP * (H + 2) ≤ scaledRank P H L' mask rank p)
    (hlt : rank q < rank origP) :
    scaledRank P H L' mask rank q < scaledRank P H L' mask rank p := by
  have hqB := scaledRank_le_outside (mask := mask) (rank := rank) hzero hneL' hq
  have hmul : (rank q + 1) * (H + 2) ≤ rank origP * (H + 2) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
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
  have hneL : 0 < L := by obtain ⟨_, h⟩ := chk.headerLabel; exact (List.getElem?_eq_some_iff.mp h).1
  have hcodeP : (code[P]?).isSome := by
    rw [show P = (preOf code plan).length + 0 by simp [P], code_get_loop chk hneL]
    exact isSome_getElem?_iff.mpr hneL
  obtain ⟨hneL'_raw, hlastOrig⟩ := origIndex_last chk.maskLen chk.lastKept
  have hneL' : 0 < L' := hneL'_raw
  obtain ⟨_, hzeroOrig⟩ := mask_zero_true chk
  refine ⟨scaledRank P H L' plan.mask rank, span * (H + 2), ?below, ?falls⟩
  case below =>
    intro pc' instr' hpc'
    simp only [scaledRank]
    split
    · have hc : code[pc']? = some instr' := by rw [← code_get_pre chk ‹_›, hpc']
      have hmul := Nat.mul_le_mul_right (H + 2) (ranked.below pc' instr' hc)
      rw [Nat.succ_mul] at hmul; omega
    · split
      · obtain ⟨iP, hiP⟩ := Option.isSome_iff_exists.mp hcodeP
        have hmul := Nat.mul_le_mul_right (H + 2) (ranked.below P iP hiP)
        rw [Nat.succ_mul] at hmul; omega
      · split
        · let j := pc' - (P + H)
          have hj : j < L' := by omega
          have hlt := origIndex_lt chk.maskLen hj
          obtain ⟨_, heq, _⟩ := origIndex_spec chk.maskLen hj
          have hc : code[P + origIndex plan.mask j]? = some instr' := by
            rw [show P = (preOf code plan).length by rfl, code_get_loop chk hlt, ← heq]
            change (loop'Of code plan)[j]? = some instr'
            rw [← code'_get_loop' chk hj, show P + H + j = pc' by omega, hpc']
          exact Nat.mul_lt_mul_of_pos_right (ranked.below _ _ hc) (by omega)
        · have hc : code[pc']? = some instr' := by rw [← code_get_post chk (by omega), hpc']
          exact Nat.mul_lt_mul_of_pos_right (ranked.below _ _ hc) (by omega)
  case falls =>
    intro pc' instr' hpc' hch0 q' hq' hval'
    have outside_lb : ∀ {p}, p < P ∨ P + H + L' ≤ p →
        rank p * (H + 2) ≤ scaledRank P H L' plan.mask rank p := fun {p} hp => by
      unfold scaledRank
      rcases hp with h | h
      · simp [h]
      · simp [show ¬ p < P by omega, show ¬ p < P + H by omega, show ¬ p < P + H + L' by omega]
    have jumpOf : (q' = pc' + 1 → ∃ l, instr' = .jmp l) →
        ∃ l, jumpTarget instr' = some l ∧ findLabel code' l = some q' := fun h => by
      by_cases hqeq : q' = pc' + 1
      · obtain ⟨l, rfl⟩ := h hqeq
        simp only [Instr.succs, Option.mem_toList] at hq'
        exact ⟨l, rfl, hq'⟩
      · exact succ_in_jump_of_eq hq' hqeq
    have stepOutside : (pc' < P ∨ P + H + L' ≤ pc') → code[pc']? = some instr' →
        (pc' + 1 ≤ P ∨ P + H + L' ≤ pc' + 1) →
        scaledRank P H L' plan.mask rank q' < scaledRank P H L' plan.mask rank pc' := by
      intro hpSide hpc hNextOutside
      have hOut : ¬ (P ≤ pc' ∧ pc' < P + L) := by rcases hpSide with h | h <;> omega
      by_cases hfall : q' = pc' + 1 ∧ ∀ l, instr' ≠ .jmp l
      · obtain ⟨rfl, hnj⟩ := hfall
        have hsucc : pc' + 1 ∈ instr'.succs code pc' := succ_fall_through hq' hnj
        have hval : (code[pc' + 1]?).isSome := by
          rcases hNextOutside with hle | hge
          · rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · rw [← code_get_pre chk hlt]; exact hval'
            · rw [heq]; exact hcodeP
          · rw [← code_get_post chk (by omega)]; exact hval'
        have hlt := ranked.falls pc' instr' hpc hch0 (pc' + 1) hsucc hval
        exact scaledRank_lt_outside hzeroOrig hneL' (by rcases hNextOutside with h | h <;> omega)
          (outside_lb hpSide) hlt
      · obtain ⟨l, hl, hfl'⟩ := jumpOf fun hqeq =>
          Classical.byContradiction fun hnj => hfall ⟨hqeq, fun l hl => hnj ⟨l, hl⟩⟩
        rcases findLabel_code'_split chk hfl' with ⟨j, hjLt, _, hfl⟩ | ⟨hqDom, hfl⟩
        · exact False.elim ((outside_noEntryJump_target chk hOut hpc hl hfl).1 ⟨by omega, by omega⟩)
        · have hsucc := succs_of_jumpTarget (pc := pc') hl hfl
          have hlt := ranked.falls pc' instr' hpc hch0 q' hsucc (by simp [findLabel_get hfl])
          exact scaledRank_lt_outside hzeroOrig hneL' (by omega) (outside_lb hpSide) hlt
    by_cases hp1 : pc' < P
    · exact stepOutside (.inl hp1) (by rw [← code_get_pre chk hp1, hpc']) (.inl (by omega))
    · by_cases hp2 : pc' < P + H
      · have hmem : instr' ∈ hoistedOf code plan := by
          have := code'_get_hoisted chk (show pc' - P < H by omega)
          rw [show P + (pc' - P) = pc' by omega, hpc'] at this
          exact List.mem_of_getElem? this.symm
        have hsucc := (dstOf_isSome_props (checkHoistedSeq_dsts chk.hoistedOk instr' hmem)).2.2.2 code' pc'
        rw [hsucc, List.mem_singleton] at hq'; subst hq'
        simp only [scaledRank, hp1, ↓reduceIte, hp2]
        by_cases hp2' : pc' + 1 < P + H
        · simp [show ¬ pc' + 1 < P by omega, hp2']; omega
        · have : pc' + 1 < P + H + L' := by omega
          simp [show ¬ pc' + 1 < P by omega, hp2', this,
            show pc' + 1 - (P + H) = 0 by omega, hzeroOrig]; omega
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
            have hsucc : P + i + 1 ∈ instr'.succs code (P + i) := succ_fall_through hq' hnj
            rcases Nat.lt_or_ge (j + 1) L' with hj1 | hj1
            · have hlt1 := origIndex_lt chk.maskLen hj1
              have hval1 : (code[P + i + 1]?).isSome := by
                have := origIndex_lt_succ (mask := plan.mask) j
                rw [show P + i + 1 = P + (i + 1) by omega,
                  show P = (preOf code plan).length by rfl, code_get_loop chk (by omega)]
                exact isSome_getElem?_iff.mpr (by omega)
              have hltR1 := ranked.falls (P + i) instr' hpc hch0 (P + i + 1) hsucc hval1
              have hchain := rank_drop_chain ranked chk.maskLen (fun k hk => code_get_loop chk hk)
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
            · have hiEnd : i + 1 = L := by
                rw [show i = origIndex plan.mask j from rfl, show j = L' - 1 by omega]; exact hlastOrig
              have hqEq : pc' + 1 = P + L := by omega
              have hvalPost : (code[P + L]?).isSome := by
                rw [← code_get_post chk (by omega), ← hqEq]; exact hval'
              rw [show P + i + 1 = P + L by omega] at hsucc
              have hltR := ranked.falls (P + i) instr' hpc hch0 (P + L) hsucc hvalPost
              rw [hqEq]
              simp only [scaledRank, show ¬ P + L < P by omega, ↓reduceIte,
                show ¬ P + L < P + H by omega, show ¬ P + L < P + H + L' by omega]
              exact Nat.mul_lt_mul_of_pos_right hltR (by omega : 0 < H + 2)
          · obtain ⟨l, hl, hfl'⟩ := jumpOf fun hqeq =>
              Classical.byContradiction fun hnj => hfall ⟨hqeq, fun l hl => hnj ⟨l, hl⟩⟩
            rcases findLabel_code'_split chk hfl' with ⟨jt, hjtLt, hqEq, hfl⟩ | ⟨hqDom, hfl⟩
            · have hsucc := succs_of_jumpTarget (pc := P + i) hl hfl
              have hltR := ranked.falls (P + i) instr' hpc hch0 (P + jt) hsucc
                (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
              have hlabT : (loopOf code plan)[jt]? = some (.label l) := by
                rw [← code_get_loop chk hjtLt]; exact findLabel_get hfl
              have hmT : plan.mask[jt]? = some true := by
                obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp
                  (isSome_getElem?_iff.mpr (by rw [chk.maskLen]; exact hjtLt))
                cases bt
                · have := checkHoistedSeq_dsts chk.hoistedOk _ (filterMask_get_false chk.maskLen hlabT hbt)
                  simp [dstOf] at this
                · exact hbt
              have hkbLt : keptBefore plan.mask jt < L' :=
                (List.getElem?_eq_some_iff.mp (filterMask_get_keptBefore chk.maskLen hlabT hmT)).1
              rw [hqEq]
              change scaledRank P H L' plan.mask rank (P + H + keptBefore plan.mask jt) <
                rank (P + i) * (H + 2)
              simp only [scaledRank,
                show ¬ (P + H + keptBefore plan.mask jt) < P by omega, ↓reduceIte,
                show ¬ (P + H + keptBefore plan.mask jt) < P + H by omega,
                show P + H + keptBefore plan.mask jt < P + H + L' by omega]
              rw [Nat.add_sub_cancel_left, origIndex_keptBefore hmT]
              exact Nat.mul_lt_mul_of_pos_right hltR (by omega : 0 < H + 2)
            · have hsucc := succs_of_jumpTarget (pc := P + i) hl hfl
              have hltR := ranked.falls (P + i) instr' hpc hch0 q' hsucc
                (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
              rw [← hrankPc']
              exact scaledRank_lt_outside hzeroOrig hneL'
                (by omega) (by rw [hrankPc']; exact Nat.le_refl _) hltR
        · exact stepOutside (.inr (by omega)) (by rw [← code_get_post chk (by omega), hpc'])
            (.inr (by omega))

end Ranked

end Millipede.Backend.LicmSound

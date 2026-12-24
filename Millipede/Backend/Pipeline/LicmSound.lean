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

namespace Millipede.Backend.LicmSound

open Millipede.Lin Millipede.Backend Millipede.Backend.LicmCheck

private theorem isSome_getElem?_iff {α : Type} {xs : List α} {i : Nat} :
    (xs[i]?).isSome = true ↔ i < xs.length :=
  ⟨fun h => by
    obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp h; exact (List.getElem?_eq_some_iff.mp hx).1,
    fun h => by simp [List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩]⟩

private theorem getElem?_mid {α : Type} (xs ys zs : List α) {i : Nat} (h : i < ys.length) :
    (xs ++ ys ++ zs)[xs.length + i]? = ys[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

/-! ## Length and ticks -/

private theorem code_len_parts {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') :
    (hoistedOf code plan).length + (loop'Of code plan).length = (loopOf code plan).length :=
  filterMask_length (loopOf code plan) plan.mask chk.maskLen

/-- A step accepted by `LicmCheck.checkStep` preserves code length. -/
public theorem checkStep_length {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') : code'.length = code.length := by
  have chk := checkStep_ok ok
  have h1 := congrArg List.length chk.codeEq; have h2 := congrArg List.length chk.code'Eq
  have := code_len_parts chk; simp only [List.length_append] at h1 h2; omega

private theorem ticksOf_cons_pure {x : Instr Nat} (h : (dstOf x).isSome) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf xs := by
  cases x <;> (simp only [dstOf, Option.isSome] at h; try contradiction) <;> rfl

private theorem ticksOf_cons (x : Instr Nat) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf [x] ++ Opt.ticksOf xs := by
  rw [← List.singleton_append, Opt.ticksOf, List.filterMap_append]; rfl

private theorem ticksOf_filterMask_true :
    ∀ (xs : List (Instr Nat)) (mask : List Bool),
      mask.length = xs.length →
        (∀ i ∈ filterMask false xs mask, (dstOf i).isSome) →
        Opt.ticksOf (filterMask true xs mask) = Opt.ticksOf xs
  | [], [], _, _ => rfl
  | x :: xs, false :: ks, hlen, hPure => by
    simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at hPure ⊢
    rw [ticksOf_cons_pure (hPure x (.head _)),
      ticksOf_filterMask_true xs ks (by simpa using hlen) fun y hy => hPure y (.tail _ hy)]
  | x :: xs, true :: ks, hlen, hPure => by
    simp only [filterMask, ↓reduceIte] at hPure ⊢
    rw [ticksOf_cons x _, ticksOf_cons x xs,
      ticksOf_filterMask_true xs ks (by simpa using hlen) hPure]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

/-- A step accepted by `LicmCheck.checkStep` preserves every nonzero `tick` in order. -/
public theorem checkStep_ticks {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') : Opt.ticksOf code' = Opt.ticksOf code := by
  have chk := checkStep_ok ok; have hpure := checkHoistedSeq_dsts chk.hoistedOk
  have h1 := congrArg Opt.ticksOf chk.codeEq; have h2 := congrArg Opt.ticksOf chk.code'Eq
  have hnil : ∀ xs, (∀ i ∈ xs, (dstOf i).isSome) → Opt.ticksOf xs = [] := fun xs h => by
    induction xs with
    | nil => rfl
    | cons x _ ih => rw [ticksOf_cons_pure (h x (.head _)), ih fun y hy => h y (.tail _ hy)]
  simp only [Opt.ticksOf, List.filterMap_append] at h1 h2
  change Opt.ticksOf code' = _ at h2; change Opt.ticksOf code = _ at h1
  rw [h2, h1, show (hoistedOf code plan).filterMap _ = [] from hnil _ hpure]
  simpa [Opt.ticksOf, loop'Of] using
    ticksOf_filterMask_true (loopOf code plan) plan.mask chk.maskLen hpure

/-! ## Indexing and labels -/

private theorem code_get_pre {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {pc : Nat} (hpc : pc < (preOf code plan).length) :
    code'[pc]? = code[pc]? := by
  have h1 := congrArg (·[pc]?) chk.codeEq; have h2 := congrArg (·[pc]?) chk.code'Eq
  rw [List.append_assoc, List.getElem?_append_left hpc] at h1
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hpc] at h2;
  exact h2.trans h1.symm

private theorem code_get_post {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {pc : Nat}
    (hpc : (preOf code plan).length + (loopOf code plan).length ≤ pc) : code'[pc]? = code[pc]? := by
  have hsum := code_len_parts chk; have h1 := congrArg (·[pc]?) chk.codeEq;
  have h2 := congrArg (·[pc]?) chk.code'Eq
  rw [List.getElem?_append_right
      (by
        simp only [List.length_append]; omega)] at h1
  rw [List.getElem?_append_right
      (by
        simp only [List.length_append]; omega)] at h2
  simp only [List.length_append] at h1 h2; rw [h2, h1]; congr 2; omega

private theorem code'_get_hoisted {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {k : Nat}
    (hk : k < (hoistedOf code plan).length) :
    code'[(preOf code plan).length + k]? = (hoistedOf code plan)[k]? :=
  (congrArg (·[(preOf code plan).length + k]?) chk.code'Eq).trans
    (by
      rw [List.append_assoc _ _ (postOf code plan)]; exact getElem?_mid _ _ _ hk)

private theorem code_get_loop {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {i : Nat} (hi : i < (loopOf code plan).length) :
    code[(preOf code plan).length + i]? = (loopOf code plan)[i]? :=
  (congrArg (·[(preOf code plan).length + i]?) chk.codeEq).trans (getElem?_mid _ _ _ hi)

private theorem code'_get_loop' {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {j : Nat}
    (hj : j < (loop'Of code plan).length) :
    code'[(preOf code plan).length + (hoistedOf code plan).length + j]? =
      (loop'Of code plan)[j]? := by
  simpa [List.length_append] using
    (congrArg (·[(preOf code plan ++ hoistedOf code plan).length + j]?) chk.code'Eq).trans
      (getElem?_mid _ (loop'Of code plan) _ hj)

private theorem hoisted_noLabel {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') :
    ∀ i ∈ hoistedOf code plan, labelOf i = none := fun i hi =>
  (filterMask_pure_false_none (checkHoistedSeq_dsts chk.hoistedOk) i hi).1

private theorem findLabel_cases {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') (l : Nat) :
    (∃ p < (preOf code plan).length, findLabel code l = some p ∧ findLabel code' l = some p) ∨
      (∃ j < (loopOf code plan).length,
        findLabel code l = some ((preOf code plan).length + j) ∧
          findLabel code' l =
            some
              ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j)) ∨
      (∃ q,
        (preOf code plan).length + (loopOf code plan).length ≤ q ∧
          findLabel code l = some q ∧ findLabel code' l = some q) ∨
      (findLabel code l = none ∧ findLabel code' l = none) := by
  have h1 := congrArg (findLabel · l) chk.codeEq; have h2 := congrArg (findLabel · l) chk.code'Eq
  rw [List.append_assoc, findLabel_append] at h1;
  rw [List.append_assoc, List.append_assoc, findLabel_append] at h2
  cases hPre : findLabel (preOf code plan) l with
  | some p =>
    rw [hPre] at h1 h2;
    exact .inl ⟨p, (List.getElem?_eq_some_iff.mp (findLabel_get hPre)).1, h1, h2⟩
  | none =>
    have hHoist := findLabel_none_of_noLabel (hoisted_noLabel chk) l
    rw [hPre, findLabel_append] at h1; rw [hPre, findLabel_append, hHoist, findLabel_append] at h2
    cases hLoop : findLabel (loopOf code plan) l with
    | some j =>
      rw [hLoop] at h1;
      rw [show loop'Of code plan = filterMask true (loopOf code plan) plan.mask from rfl,
        findLabel_filterMask_true chk.maskLen (hoisted_noLabel chk) hLoop] at h2
      simp only [Option.map_some] at h1 h2
      exact
        .inr
          (.inl
            ⟨j, (List.getElem?_eq_some_iff.mp (findLabel_get hLoop)).1, h1, by
              rw [h2, Nat.add_assoc]⟩)
    | none =>
      have hLoop' := findLabel_none_filterMask_true chk.maskLen (hoisted_noLabel chk) hLoop
      rw [hLoop] at h1; rw [show findLabel (loop'Of code plan) l = none from hLoop'] at h2
      cases hPost : findLabel (postOf code plan) l with
      | none =>
        simp [hPost] at h1 h2; exact .inr (.inr (.inr ⟨h1, h2⟩))
      | some k =>
        have hsum := code_len_parts chk; simp only [hPost, Option.map_some] at h1 h2
        exact
          .inr
            (.inr
              (.inl
                ⟨(preOf code plan).length + (loopOf code plan).length + k, by omega, by
                  rw [h1]; congr 1; omega, by
                  rw [h2]; congr 1; omega⟩))

private theorem findLabel_in_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q : Nat}
    (hq : findLabel code l = some q)
    (hIn :
      (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) :
    ∃ j,
      q = (preOf code plan).length + j ∧
        j < (loopOf code plan).length ∧
        findLabel code' l =
          some
            ((preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j) := by
  rcases findLabel_cases chk l with ⟨_, _, h1, _⟩ | ⟨j, hj, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩ <;>
    rw [hq] at h1 <;>
    (try cases h1) <;>
    first
    | exact ⟨j, rfl, hj, h2⟩
    | omega

private theorem findLabel_out_loop {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q : Nat}
    (hq : findLabel code l = some q)
    (hOut :
      ¬((preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length)) :
    findLabel code' l = some q := by
  rcases findLabel_cases chk l with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨h1, _⟩ <;>
    rw [hq] at h1 <;>
    (try cases h1) <;>
    first
    | exact h2
    | omega

private theorem findLabel_exists {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q : Nat}
    (hq : findLabel code l = some q) : ∃ q', findLabel code' l = some q' := by
  rcases findLabel_cases chk l with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨h1, _⟩ <;>
    rw [hq] at h1 <;>
    first
    | exact ⟨_, h2⟩
    | cases h1

private theorem findLabel_code'_split {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {l q' : Nat}
    (hq' : findLabel code' l = some q') :
    (∃ j,
        j < (loopOf code plan).length ∧
          q' = (preOf code plan).length + (hoistedOf code plan).length + keptBefore plan.mask j ∧
          findLabel code l = some ((preOf code plan).length + j)) ∨
      ((q' < (preOf code plan).length ∨ (preOf code plan).length + (loopOf code plan).length ≤ q') ∧
        findLabel code l = some q') := by
  rcases findLabel_cases chk l with ⟨_, hp, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨_, hq, h1, h2⟩ |
      ⟨_, h2⟩ <;>
    rw [hq'] at h2 <;>
    (try cases h2)
  · exact .inr ⟨.inl hp, h1⟩
  · exact .inl ⟨j, hj, rfl, h1⟩
  · exact .inr ⟨.inr hq, h1⟩

private theorem outside_noEntryJump_target {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut :
      ¬((preOf code plan).length ≤ pc ∧ pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {l : Nat} (hl : jumpTarget instr = some l) {q : Nat}
    (hq : findLabel code l = some q) :
    ¬((preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) ∧
      findLabel code' l = some q := by
  have hmem : instr ∈ preOf code plan ++ postOf code plan := by
    have h1 := congrArg (·[pc]?) chk.codeEq; rw [hi] at h1
    rcases Nat.lt_or_ge pc (preOf code plan).length with hlt | hge
    · rw [List.append_assoc, List.getElem?_append_left hlt] at h1;
      exact List.mem_append_left _ (List.mem_of_getElem? h1.symm)
    · rw [List.getElem?_append_right
          (by
            simp only [List.length_append]; omega)] at h1
      exact List.mem_append_right _ (List.mem_of_getElem? h1.symm)
  have hno := chk.noEntryJump instr hmem; simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotIn :
    ¬((preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) := by
    intro hInq; obtain ⟨j, rfl, hj, _⟩ := findLabel_in_loop chk hq hInq
    have hlab : (loopOf code plan)[j]? = some (Instr.label l) := by
      rw [← code_get_loop chk hj]; exact findLabel_get hq
    have hlm : l ∈ (loopOf code plan).filterMap labelOf :=
      List.mem_filterMap.mpr ⟨Instr.label l, List.mem_of_getElem? hlab, rfl⟩
    exact Bool.false_ne_true (hno.symm.trans (List.contains_iff_mem.mpr hlm))
  exact ⟨hnotIn, findLabel_out_loop chk hq hnotIn⟩

/-! ## Soundness of `hoisted` execution -/

section Soundness

variable {width : Nat}

private def pureVal (setting : Setting Nat width) (vals : Nat → Word width) : Instr Nat → Word width
  | .mov _ src => Operand.eval vals src
  | .bin _ op lhs rhs => op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | .frameAddr _ offset => BitVec.ofNat width (setting.dataAddr + offset)
  | _ => 0

private def HoistedHolds (setting : Setting Nat width) (vals : Nat → Word width) (h : Instr Nat) :
    Prop :=
  ∃ dst, dstOf h = some dst ∧ vals dst = pureVal setting vals h

private theorem dstOf_defs {h : Instr Nat} {d : Nat} (hd : dstOf h = some d) : defsOf h = [d] := by
  cases h <;> cases hd <;> rfl

private theorem pureVal_congr {setting : Setting Nat width} {vals vals' : Nat → Word width}
    {h : Instr Nat} (agree : ∀ x ∈ usesOf h, vals' x = vals x) :
    pureVal setting vals' h = pureVal setting vals h := by
  cases h with
  | mov _ src => exact Operand.eval_agree agree
  | bin _ op lhs rhs =>
    simp only [pureVal]
    rw [Operand.eval_agree fun x hx => agree x (List.mem_append_left _ hx),
      Operand.eval_agree fun x hx => agree x (List.mem_append_right _ hx)]
  | _ => rfl

private theorem step_pureVal {setting : Setting Nat width} {code : List (Instr Nat)}
    {state : State Nat width} {h : Instr Nat} {dst : Nat} (hi : code[state.pc]? = some h)
    (hd : dstOf h = some dst) :
    step setting code state =
      some (state.next (setVal state.vals dst (pureVal setting state.vals h))) := by
  cases h <;> cases hd; exact step_mov setting hi; exact step_bin setting hi;
  exact step_frameAddr setting hi

private theorem hoistedHolds_congr {setting : Setting Nat width} {vals vals' : Nat → Word width}
    {h : Instr Nat} (agree : ∀ x ∈ defsOf h ++ usesOf h, vals' x = vals x)
    (holds : HoistedHolds setting vals h) : HoistedHolds setting vals' h := by
  obtain ⟨dst, hd, heq⟩ := holds
  exact
    ⟨dst, hd, by
      rw [agree dst (by simp [dstOf_defs hd]), heq,
        pureVal_congr fun x hx => agree x (List.mem_append_right _ hx)]⟩

private theorem checkHoistedSeq_congr {rem : List Nat} :
    ∀ {l₁ d₁ l₂ d₂ : List Nat} {xs : List (Instr Nat)},
      (∀ u, (u ∈ d₁ ∨ u ∈ l₁) ↔ (u ∈ d₂ ∨ u ∈ l₂)) →
        checkHoistedSeq rem l₁ d₁ xs = checkHoistedSeq rem l₂ d₂ xs := by
  intro l₁ d₁ l₂ d₂ xs h;
  induction xs generalizing d₁ d₂ with
  | nil => rfl
  | cons instr rest ih =>
    cases hd : dstOf instr with
    | none => simp [checkHoistedSeq, hd]
    | some
      dst =>
      have hb : ∀ u, (d₁.contains u || l₁.contains u) = (d₂.contains u || l₂.contains u) := fun u =>
        Bool.eq_iff_iff.mpr (by simpa only [Bool.or_eq_true, List.contains_iff_mem] using h u)
      have heq1 :
        (!(d₁.contains dst) && !rem.contains dst && !(l₁.contains dst)) =
          (!(d₂.contains dst) && !rem.contains dst && !(l₂.contains dst)) := by
        have hnr : ∀ a b, (!a && !rem.contains dst && !b) = (!(a || b) && !rem.contains dst) :=
          fun a b => by cases a <;> cases b <;> cases rem.contains dst <;> rfl
        rw [hnr, hnr, hb dst]
      have heq2 :
        ((usesOf instr).all fun u => !rem.contains u && (d₁.contains u || l₁.contains u)) =
          ((usesOf instr).all fun u => !rem.contains u && (d₂.contains u || l₂.contains u)) := by
        congr 2; funext u; rw [hb u]
      have hsub : ∀ u, u ∈ dst :: d₁ ∨ u ∈ l₁ ↔ u ∈ dst :: d₂ ∨ u ∈ l₂ := fun u => by
        simp only [List.mem_cons, or_assoc];
        exact
          ⟨fun
            | .inl rfl => .inl rfl
            | .inr hu => .inr ((h u).mp hu), fun
            | .inl rfl => .inl rfl
            | .inr hu => .inr ((h u).mpr hu)⟩
      simp only [checkHoistedSeq, hd, heq1, heq2]; rw [ih hsub]

private theorem runHoisted_aux {setting : Setting Nat width} {code' : List (Instr Nat)}
    {remDefs : List Nat} :
    ∀ (rest : List (Instr Nat)) (liveHeader : List Nat) (state : State Nat width),
      checkHoistedSeq remDefs liveHeader [] rest = true →
        (∀ k < rest.length, code'[state.pc + k]? = rest[k]?) →
        ∃ state1 : State Nat width,
          runSteps setting code' rest.length (.running state) = some (.running state1) ∧
            state1.pc = state.pc + rest.length ∧
            state1.mem = state.mem ∧
            state1.world = state.world ∧
            state1.cost = state.cost ∧
            state1.calls = state.calls ∧
            (∀ x ∈ liveHeader, state1.vals x = state.vals x) ∧
            (∀ h ∈ rest, HoistedHolds setting state1.vals h) := by
  intro rest;
  induction rest with
  | nil =>
    intro _ state _ _;
    exact ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons h rest ih =>
    intro liveHeader state hok hcode; simp only [checkHoistedSeq] at hok
    cases hdst : dstOf h with
    | none =>
      rw [hdst] at hok; cases hok
    | some dst =>
      rw [hdst] at hok
      simp only [List.contains_nil, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true', Bool.false_or, List.all_eq_true, List.contains_iff_mem] at hok
      obtain ⟨⟨⟨_, hnLive⟩, huses⟩, hrest⟩ := hok
      have hnotLive : dst ∉ liveHeader := fun hm =>
        Bool.false_ne_true (hnLive.symm.trans (List.contains_iff_mem.mpr hm))
      have hi : code'[state.pc]? = some h := by simpa using hcode 0 (by simp)
      have hstep := step_pureVal (setting := setting) hi hdst
      let state' : State Nat width :=
        { state with
          pc := state.pc + 1, vals := setVal state.vals dst (pureVal setting state.vals h) }
      have hHolds : HoistedHolds setting state'.vals h :=
        ⟨dst, hdst, by
          have hc :=
            pureVal_congr (setting := setting) (vals := state.vals) (vals' := state'.vals)
              fun x hx => by
              have hne : x ≠ dst := fun e => hnotLive (e ▸ (huses dst (e ▸ hx)).2);
              simp [state', setVal, hne]
          simp [state', setVal, hc]⟩
      rw [checkHoistedSeq_congr (l₁ := liveHeader) (d₁ := [dst]) (l₂ := dst :: liveHeader) (d₂ :=
          []) fun u => by simp only [List.mem_nil_iff, false_or, List.mem_cons, or_comm]] at hrest
      obtain ⟨state1, hrun, hpc, hmem, hworld, hcost, hcalls, hlive, hall⟩ :=
        ih (dst :: liveHeader) state' hrest fun k hk => by
          simpa [state', Nat.add_assoc, Nat.add_comm 1] using
            hcode (k + 1)
              (by
                simp only [List.length_cons]; omega)
      refine
        ⟨state1, by
          rw [List.length_cons, runSteps, hstep]; exact hrun, by
          rw [List.length_cons]; simp only [state'] at hpc; omega, hmem, hworld, hcost, hcalls,
          fun x hx => ?_, fun h0 hm => ?_⟩
      · rw [hlive x (.tail _ hx)]; have hne : x ≠ dst := fun eq => hnotLive (eq ▸ hx);
        simp [state', setVal, hne]
      · rcases List.mem_cons.mp hm with rfl | hm
        · refine hoistedHolds_congr (fun x hx => hlive x ?_) hHolds
          simp only [List.mem_append, dstOf_defs hdst, List.mem_singleton] at hx
          rcases hx with rfl | hu; exact .head _; exact .tail _ (huses x hu).2
        · exact hall h0 hm

private theorem runHoisted {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') (setting : Setting Nat width) (state : State Nat width)
    (hpc : state.pc = (preOf code plan).length) :
    ∃ state1 : State Nat width,
      runSteps setting code' (hoistedOf code plan).length (.running state) =
          some (.running state1) ∧
        state1.pc = (preOf code plan).length + (hoistedOf code plan).length ∧
        state1.mem = state.mem ∧
        state1.world = state.world ∧
        state1.cost = state.cost ∧
        state1.calls = state.calls ∧
        (∀ x ∈ liveAt plan.live (preOf code plan).length, state1.vals x = state.vals x) ∧
        (∀ h ∈ hoistedOf code plan, HoistedHolds setting state1.vals h) := by
  have hok :
    checkHoistedSeq ((loop'Of code plan).flatMap defsOf) (liveAt plan.live (preOf code plan).length)
        [] (hoistedOf code plan) =
      true := by
    simpa [chk.preLen] using chk.hoistedOk
  simpa [hpc] using
    runHoisted_aux (hoistedOf code plan) (liveAt plan.live (preOf code plan).length) state hok
      (fun k hk => by
        rw [hpc]; exact code'_get_hoisted chk hk)

/-! ## Forward simulation -/

private structure SimState (code : List (Instr Nat)) (plan : LoopPlan) (code' : List (Instr Nat))
    (setting : Setting Nat width) (state state' : State Nat width) : Prop where
  mem : state'.mem = state.mem
  world : state'.world = state.world
  cost : state'.cost = state.cost
  calls : state'.calls = state.calls
  live : ∀ x ∈ liveAt plan.live state.pc, state'.vals x = state.vals x
  pos :
    if
        (preOf code plan).length ≤ state.pc ∧
          state.pc < (preOf code plan).length + (loopOf code plan).length then
      state'.pc =
          (preOf code plan).length + (hoistedOf code plan).length +
            keptBefore plan.mask (state.pc - (preOf code plan).length) ∧
        (∀ h ∈ hoistedOf code plan, HoistedHolds setting state'.vals h)
    else state'.pc = state.pc

private theorem step_successor {L : Type} {setting : Setting L width} [DecidableEq L]
    {code : List (Instr L)} {state state' : State L width}
    (h : step setting code state = some (.running state')) :
    ∃ instr, code[state.pc]? = some instr ∧ state'.pc ∈ successors code state.pc instr := by
  obtain ⟨instr, hi, mem, -⟩ := step_running h; exact ⟨instr, hi, by cases instr <;> exact mem⟩

private theorem hoisted_preserves_of_remDefs {setting : Setting Nat width} {code : List (Instr Nat)}
    {plan : LoopPlan} {code' : List (Instr Nat)} (chk : Checked code plan code')
    {vals vals' : Nat → Word width} (holds : ∀ h ∈ hoistedOf code plan, HoistedHolds setting vals h)
    (agree : ∀ x, x ∉ (loop'Of code plan).flatMap defsOf → vals' x = vals x) :
    ∀ h ∈ hoistedOf code plan, HoistedHolds setting vals' h := by
  have walk :
    ∀ defined xs,
      checkHoistedSeq ((loop'Of code plan).flatMap defsOf) (liveAt plan.live plan.headerPc) defined
            xs =
          true →
        ∀ h ∈ xs, ∀ x ∈ defsOf h ++ usesOf h, x ∉ (loop'Of code plan).flatMap defsOf := by
    intro defined xs hok h hm;
    induction xs generalizing defined with
    | nil => cases hm
    | cons y ys ih =>
      simp only [checkHoistedSeq] at hok;
      cases hyd : dstOf y with
      | none =>
        rw [hyd] at hok; cases hok
      | some d =>
        simp only [hyd, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
        rcases List.mem_cons.mp hm with rfl | hm
        · intro x hx; simp only [List.mem_append, dstOf_defs hyd, List.mem_singleton] at hx
          rcases hx with rfl | hx
          · exact fun hm =>
              Bool.false_ne_true (hok.1.1.1.2.symm.trans (List.contains_iff_mem.mpr hm))
          · exact fun hm =>
              Bool.false_ne_true ((hok.1.2 x hx).1.symm.trans (List.contains_iff_mem.mpr hm))
        · exact ih (d :: defined) hok.2 hm
  exact fun h hm =>
    hoistedHolds_congr (fun x hx => agree x (walk [] (hoistedOf code plan) chk.hoistedOk h hm x hx))
      (holds h hm)

private theorem noEntryJump_succ {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc : Nat} {instr : Instr Nat}
    (hOut :
      ¬((preOf code plan).length ≤ pc ∧ pc < (preOf code plan).length + (loopOf code plan).length))
    (hi : code[pc]? = some instr) {q : Nat} (hq : q ∈ successors code pc instr)
    (hIn :
      (preOf code plan).length ≤ q ∧ q < (preOf code plan).length + (loopOf code plan).length) :
    q = (preOf code plan).length := by
  have jumpAbsurd : ∀ l, jumpTarget instr = some l → findLabel code l = some q → False :=
    fun l hl hf => (outside_noEntryJump_target chk hOut hi hl hf).1 hIn
  have hNextEq : q = pc + 1 → q = (preOf code plan).length := fun _ => by omega
  cases instr with
  | jmp l =>
    simp only [successors, Option.mem_toList] at hq; exact absurd hq (jumpAbsurd l rfl)
  | jnz _ l
  | jcmp _ _ _ l =>
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    exact hq.elim hNextEq fun h => absurd h (jumpAbsurd l rfl)
  | ret _ => simp only [successors, List.not_mem_nil] at hq
  | _ =>
    simp only [successors, List.mem_singleton] at hq; exact hNextEq hq

private theorem step_preserves_nondef {setting : Setting Nat width} {code : List (Instr Nat)}
    {state state1 : State Nat width} {instr : Instr Nat} (hi : code[state.pc]? = some instr)
    (hnc : noCall instr = true) (hstep : step setting code state = some (.running state1)) {x : Nat}
    (hx : x ∉ defsOf instr) : state1.vals x = state.vals x := by
  have hne : ∀ {d}, defsOf instr = [d] → x ≠ d := fun hd => by
    rw [hd, List.mem_singleton] at hx; exact hx
  cases instr with
  | call => cases hnc
  | mov d _ =>
    rw [step_mov setting hi] at hstep; cases hstep; simp [setVal, hne rfl]
  | bin d _ _ _ =>
    rw [step_bin setting hi] at hstep; cases hstep; simp [setVal, hne rfl]
  | frameAddr d _ =>
    rw [step_frameAddr setting hi] at hstep; cases hstep; simp [setVal, hne rfl]
  | load d _ _ _ =>
    rw [step_load setting hi] at hstep; obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep;
    cases hEq; simp [setVal, hne rfl]
  | loadIdx d _ _ _ _ _ =>
    rw [step_loadIdx setting hi] at hstep; obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep;
    cases hEq; simp [setVal, hne rfl]
  | store =>
    rw [step_store setting hi] at hstep; obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep;
    cases hEq; rfl
  | storeIdx =>
    rw [step_storeIdx setting hi] at hstep; obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep;
    cases hEq; rfl
  | syscall =>
    rw [step_syscall setting hi] at hstep; obtain ⟨_, -, hbind⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨_, hset, hEq⟩ := Option.map_eq_some_iff.mp hbind; cases hEq; exact setVals_other hset hx
  | label =>
    rw [step_label setting hi] at hstep; cases hstep; rfl
  | tick =>
    rw [step_tick setting hi] at hstep; cases hstep; rfl
  | jmp =>
    rw [step_jmp setting hi] at hstep; obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep;
    cases hEq; rfl
  | jnz =>
    rw [step_jnz setting hi] at hstep;
    split at hstep <;>
      first
      | (obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl)
      | (cases hstep; rfl)
  | jcmp =>
    rw [step_jcmp setting hi] at hstep;
    split at hstep <;>
      first
      | (obtain ⟨_, -, hEq⟩ := Option.map_eq_some_iff.mp hstep; cases hEq; rfl)
      | (cases hstep; rfl)
  | ret =>
    rw [step_ret setting hi] at hstep; cases hstep

private theorem step_nonJump_pc {setting : Setting Nat width} {code : List (Instr Nat)}
    {state state1 : State Nat width} {instr : Instr Nat} (hi : code[state.pc]? = some instr)
    (hnj : jumpTarget instr = none) (hstep : step setting code state = some (.running state1)) :
    state1.pc = state.pc + 1 := by
  obtain ⟨i0, hi0, hmem, -⟩ := step_running hstep; rw [hi] at hi0; cases hi0
  cases instr <;>
    simp only [jumpTarget, reduceCtorEq, Instr.succs, List.mem_singleton,
      List.not_mem_nil] at hnj hmem
  all_goals exact hmem

private theorem step_match {setting : Setting Nat width} {code code' : List (Instr Nat)}
    {live : List (List Nat)} (hlive : checkLiveValid code live = true)
    {state state' : State Nat width} (hmem : state'.mem = state.mem)
    (hworld : state'.world = state.world) (hcost : state'.cost = state.cost)
    (hcalls : state'.calls = state.calls)
    (hagree : ∀ x ∈ liveAt live state.pc, state'.vals x = state.vals x) {instr : Instr Nat}
    (hi : code[state.pc]? = some instr) (hj : code'[state'.pc]? = some instr)
    {config : Config Nat width} (hstep : step setting code state = some config)
    (hlabels : ∀ l q, findLabel code l = some q → ∃ q', findLabel code' l = some q') :
    match config with
    | .returned out => step setting code' state' = some (.returned out)
    | .running state1 =>
      ∃ state1',
        step setting code' state' = some (.running state1') ∧
          state1'.mem = state1.mem ∧
          state1'.world = state1.world ∧
          state1'.cost = state1.cost ∧
          state1'.calls = state1.calls ∧
          (∀ x ∈ liveAt live state1.pc, state1'.vals x = state1.vals x) ∧
          ((state1.pc = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
            (∃ l,
              jumpTarget instr = some l ∧
                findLabel code l = some state1.pc ∧ findLabel code' l = some state1'.pc)) := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at hlive hi
  have same : SameInstr code code' state state' instr :=
    ⟨hi, hj, by
      cases state; cases state'; dsimp at hmem hworld hcost hcalls; subst hmem hworld hcost hcalls;
      rfl, fun x hx => hagree x (huses x hx), hlabels⟩
  obtain ⟨config', hstep', alike⟩ := step_same setting same hstep
  cases config with
  | returned out => cases config' <;> cases alike <;> exact hstep'
  | running state1 =>
    cases config' with
    | returned _ => cases alike
    | running state1' =>
      obtain ⟨hrest, hvals, _⟩ := alike
      obtain ⟨i0, hi0, hmemSucc⟩ := step_successor hstep; rw [hi] at hi0; cases hi0
      refine
        ⟨state1', hstep', by rw [hrest], by rw [hrest], by rw [hrest], by rw [hrest], fun x hx =>
          hvals x (Or.elim (hsucc state1.pc hmemSucc x hx) Or.inr (fun h => Or.inl (hagree x h))),
          ?_⟩
      cases hjt : jumpTarget instr with
      | none => exact .inl ⟨step_nonJump_pc hi hjt hstep, step_nonJump_pc hj hjt hstep'⟩
      | some
        l =>
        have jmpMode :
          ∀ {l0},
            state.jump code l0 = some (.running state1) →
              state'.jump code' l0 = some (.running state1') →
              findLabel code l0 = some state1.pc ∧ findLabel code' l0 = some state1'.pc := by
          intro l0 hjq hjq'; obtain ⟨q1, hq1, hEq1⟩ := Option.map_eq_some_iff.mp hjq
          obtain ⟨q2, hq2, hEq2⟩ := Option.map_eq_some_iff.mp hjq'
          simp only [Config.running.injEq] at hEq1 hEq2; rw [← hEq1, ← hEq2]; exact ⟨hq1, hq2⟩
        have jBranch :
          ∀ (P : Prop) [Decidable P],
            jumpTarget instr = some l →
              (if P then state.jump code l else some (state.next state.vals)) =
                some (.running state1) →
              (if P then state'.jump code' l else some (state'.next state'.vals)) =
                some (.running state1') →
              (state1.pc = state.pc + 1 ∧ state1'.pc = state'.pc + 1) ∨
                (∃ l0,
                  jumpTarget instr = some l0 ∧
                    findLabel code l0 = some state1.pc ∧ findLabel code' l0 = some state1'.pc) := by
          intro P _ htl h1 h2; by_cases hP : P
          · simp only [hP, ↓reduceIte] at h1 h2; exact .inr ⟨l, htl, jmpMode h1 h2⟩
          · simp only [hP, ↓reduceIte] at h1 h2; cases h1; cases h2; exact .inl ⟨rfl, rfl⟩
        cases instr <;> cases hjt
        · rw [step_jmp setting hi] at hstep; rw [step_jmp setting hj] at hstep';
          exact .inr ⟨_, rfl, jmpMode hstep hstep'⟩
        · rw [step_jnz setting hi] at hstep; rw [step_jnz setting hj] at hstep'
          rw [Operand.eval_agree fun x hx => hagree x (huses x hx)] at hstep';
          exact jBranch _ rfl hstep hstep'
        · rw [step_jcmp setting hi] at hstep; rw [step_jcmp setting hj] at hstep'
          rw [Operand.eval_agree fun x hx => hagree x (huses x (List.mem_append_left _ hx)),
            Operand.eval_agree fun x hx =>
              hagree x (huses x (List.mem_append_right _ hx))] at hstep'
          exact jBranch _ rfl hstep hstep'

private theorem step_sim {setting : Setting Nat width} {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {state state' : State Nat width}
    (sim : SimState code plan code' setting state state') {config : Config Nat width}
    (hstep : step setting code state = some config) :
    ∃ (steps0 : Nat) (config' : Config Nat width),
      runSteps setting code' steps0 (.running state') = some config' ∧
        match config, config' with
        | .returned out, .returned out' => out' = out
        | .running state1, .running state1' => SimState code plan code' setting state1 state1'
        | _, _ => False := by
  obtain ⟨instr, hi⟩ : ∃ instr, code[state.pc]? = some instr := by
    cases hget : code[state.pc]? with
    | none =>
      rw [step_none setting hget] at hstep; cases hstep
    | some instr => exact ⟨instr, rfl⟩
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at chk.liveValid hi
  by_cases hIn :
    (preOf code plan).length ≤ state.pc ∧
      state.pc < (preOf code plan).length + (loopOf code plan).length
  · have hpos := sim.pos; simp only [hIn] at hpos; obtain ⟨hpc', hHoist⟩ := hpos
    let i := state.pc - (preOf code plan).length;
    have hiLen : i < (loopOf code plan).length := by omega
    have hiLoop : (loopOf code plan)[i]? = some instr := by
      rw [← code_get_loop chk hiLen, show (preOf code plan).length + i = state.pc by omega, hi]
    obtain ⟨b, hb⟩ :=
      Option.isSome_iff_exists.mp
        (isSome_getElem?_iff.mpr
          (by
            rw [chk.maskLen]; exact hiLen))
    cases b
    · have hmemHoist : instr ∈ hoistedOf code plan := filterMask_get_false chk.maskLen hiLoop hb
      obtain ⟨dst, hdst⟩ :=
        Option.isSome_iff_exists.mp (checkHoistedSeq_dsts chk.hoistedOk instr hmemHoist)
      obtain ⟨d', hd', hHoldVal⟩ := hHoist instr hmemHoist; rw [hdst] at hd'; cases hd'
      have hLastNe : i + 1 < (loopOf code plan).length := by
        have hlast := chk.lastKept; rw [List.getLast?_eq_getElem?, chk.maskLen] at hlast
        have : i ≠ (loopOf code plan).length - 1 := fun e => by
          rw [← e, hb] at hlast; cases hlast
        omega
      rw [step_pureVal (setting := setting) hi hdst] at hstep; cases hstep
      have hvalEq : state'.vals dst = pureVal setting state.vals instr :=
        hHoldVal.trans (pureVal_congr fun x hx => sim.live x (huses x hx))
      have hsuccMem : state.pc + 1 ∈ successors code state.pc instr := by
        cases instr <;> cases hdst <;> simp [successors]
      refine ⟨0, .running state', rfl, sim.mem, sim.world, sim.cost, sim.calls, fun x hx => ?_, ?_⟩
      · rcases hsuccLive _ hsuccMem x hx with hd | hp
        · rw [dstOf_defs hdst, List.mem_singleton] at hd; subst hd; simp [setVal, hvalEq]
        · by_cases hxd : x = dst <;> simp [setVal, hxd, hvalEq, sim.live x hp]
      · have hNextIn :
          (preOf code plan).length ≤ state.pc + 1 ∧
            state.pc + 1 < (preOf code plan).length + (loopOf code plan).length := by
          omega
        dsimp only [State.next]; simp only [hNextIn]
        rw [hpc', show state.pc + 1 - (preOf code plan).length = i + 1 by omega,
          keptBefore_succ_false hb];
        exact ⟨rfl, hHoist⟩
    · have hjLoop' : (loop'Of code plan)[keptBefore plan.mask i]? = some instr :=
        filterMask_get_keptBefore chk.maskLen hiLoop hb
      have hj : code'[state'.pc]? = some instr := by
        rw [hpc', code'_get_loop' chk (List.getElem?_eq_some_iff.mp hjLoop').1]; exact hjLoop'
      have hm :=
        step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep
          fun _ _ => findLabel_exists chk
      cases config with
      | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
      | running
        state1 =>
        obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, hpcMode⟩ := hm
        refine
          ⟨1, .running state1', by simp [runSteps, hstep'],
            ⟨hmem1, hworld1, hcost1, hcalls1, hlive1, ?_⟩⟩
        split
        · rename_i hIn1
          refine
            ⟨?_,
              hoisted_preserves_of_remDefs chk hHoist fun x hnx =>
                step_preserves_nondef hj (chk.noCallInLoop instr (List.mem_of_getElem? hjLoop'))
                  hstep' fun hxd =>
                  hnx (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? hjLoop', hxd⟩)⟩
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · rw [hpc1', hpc', hpc1, show state.pc + 1 - (preOf code plan).length = i + 1 by omega,
              keptBefore_succ_true hb];
            dsimp only [i]; omega
          · obtain ⟨j, hjEq, _, hcode'L⟩ := findLabel_in_loop chk hq hIn1
            rw [hq'] at hcode'L; rw [Option.some.inj hcode'L, hjEq, Nat.add_sub_cancel_left]
        · rename_i hOut1
          rcases hpcMode with ⟨hpc1, hpc1'⟩ | ⟨l, _, hq, hq'⟩
          · have hiEnd : i + 1 = (loopOf code plan).length := by omega
            have hkb := keptBefore_succ_true hb; rw [hiEnd, keptBefore_len chk.maskLen] at hkb
            have hsum := code_len_parts chk; change (loop'Of code plan).length = _ at hkb;
            rw [hpc1', hpc', hpc1]; dsimp only [i] at hkb; omega
          · rw [findLabel_out_loop chk hq hOut1] at hq'; exact (Option.some.inj hq').symm
  · have hpos := sim.pos; simp only [hIn, ↓reduceIte] at hpos
    have hj : code'[state'.pc]? = some instr := by
      rw [hpos]; rcases Nat.lt_or_ge state.pc (preOf code plan).length with hlt | hge
      · rw [code_get_pre chk hlt, hi]
      · rw [code_get_post chk (by omega), hi]
    have hm :=
      step_match chk.liveValid sim.mem sim.world sim.cost sim.calls sim.live hi hj hstep fun _ _ =>
        findLabel_exists chk
    cases config with
    | returned out => exact ⟨1, .returned out, by simp [runSteps, hm], rfl⟩
    | running
      state1 =>
      obtain ⟨state1', hstep', hmem1, hworld1, hcost1, hcalls1, hlive1, hpcMode⟩ := hm
      have hpcEq : state1'.pc = state1.pc := by
        rcases hpcMode with ⟨h1, h2⟩ | ⟨l, hl, hq, hq'⟩
        · rw [h2, hpos, h1]
        · rw [(outside_noEntryJump_target chk hIn hi hl hq).2] at hq';
          exact (Option.some.inj hq').symm
      by_cases hIn1 :
        (preOf code plan).length ≤ state1.pc ∧
          state1.pc < (preOf code plan).length + (loopOf code plan).length
      · obtain ⟨instr0, hi0, hsucc1⟩ := step_successor hstep; rw [hi] at hi0; cases hi0
        have hpre := noEntryJump_succ chk hIn hi hsucc1 hIn1
        obtain ⟨state1'', hrunH, hpc'', hmem'', hworld'', hcost'', hcalls'', hliveH, hHoist1''⟩ :=
          runHoisted chk setting state1' (by rw [hpcEq, hpre])
        refine
          ⟨1 + (hoistedOf code plan).length, .running state1'', by
            rw [runSteps_add]; simp [runSteps, hstep', hrunH],
            ⟨hmem''.trans hmem1, hworld''.trans hworld1, hcost''.trans hcost1,
              hcalls''.trans hcalls1, fun x hx => (hliveH x (hpre ▸ hx)).trans (hlive1 x hx), ?_⟩⟩
        simp only [hIn1]; rw [hpre, Nat.sub_self, keptBefore_zero, Nat.add_zero];
        exact ⟨hpc'', hHoist1''⟩
      · refine
          ⟨1, .running state1', by simp [runSteps, hstep'],
            ⟨hmem1, hworld1, hcost1, hcalls1, hlive1, ?_⟩⟩
        simp only [hIn1, ↓reduceIte]; exact hpcEq

private theorem runSteps_sim {setting : Setting Nat width} {code : List (Instr Nat)}
    {plan : LoopPlan} {code' : List (Instr Nat)} (chk : Checked code plan code')
    (out : Returned width) :
    ∀ (steps : Nat) (state state' : State Nat width),
      SimState code plan code' setting state state' →
        runSteps setting code steps (.running state) = some (.returned out) →
        ∃ steps', runSteps setting code' steps' (.running state') = some (.returned out) := by
  intro steps;
  induction steps with
  | zero =>
    intro _ _ _ h; cases h
  | succ steps ih =>
    intro state state' sim hrun; simp only [runSteps] at hrun
    cases hstep : step setting code state with
    | none =>
      rw [hstep] at hrun; cases hrun
    | some config =>
      rw [hstep] at hrun; obtain ⟨steps0, config', hrun', hmatch⟩ := step_sim chk sim hstep
      cases config with
      | returned
        out' =>
        simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at hrun; subst hrun
        cases config' with
        | running _ => cases hmatch
        | returned _ =>
          simp only at hmatch; subst hmatch; exact ⟨steps0, hrun'⟩
      | running state1 =>
        cases config' with
        | returned _ => cases hmatch
        | running state1' =>
          obtain ⟨steps1, hrun1⟩ := ih state1 state1' hmatch hrun
          exact ⟨steps0 + steps1, by rw [runSteps_add, hrun', Option.bind_some, hrun1]⟩

/-- **A step accepted by `LicmCheck.checkStep` preserves what a function returns.** -/
public theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') : Opt.Keeps width fn (Opt.withCode fn code') := by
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
    exact
      ⟨(hoistedOf fn.code plan).length + steps1, by
        rw [runSteps_add, hrunH, Option.bind_some, hrun1]⟩
  · have hsim : SimState fn.code plan code' setting state state :=
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by
        simp only [show
              ¬((preOf fn.code plan).length ≤ state.pc ∧
                  state.pc < (preOf fn.code plan).length + (loopOf fn.code plan).length)
              by omega,
          ↓reduceIte]⟩
    exact runSteps_sim chk out steps state state hsim hconfig

end Soundness

/-! ## Preservation of `Ranked` -/

section Ranked

private def scaledRank (P H L' : Nat) (mask : List Bool) (rank : Nat → Nat) (pc' : Nat) : Nat :=
  let S := H + 2
  if pc' < P then rank pc' * S + (H + 1)
  else
    if pc' < P + H then rank P * S + (H - (pc' - P))
    else if pc' < P + H + L' then rank (P + origIndex mask (pc' - (P + H))) * S else rank pc' * S

private theorem scaledRank_pre {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h : pc' < P) : scaledRank P H L' mask rank pc' = rank pc' * (H + 2) + (H + 1) := by
  simp [scaledRank, h]

private theorem scaledRank_hoist {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h1 : P ≤ pc') (h2 : pc' < P + H) :
    scaledRank P H L' mask rank pc' = rank P * (H + 2) + (H - (pc' - P)) := by
  simp [scaledRank, show ¬pc' < P by omega, h2]

private theorem scaledRank_loop' {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h1 : P + H ≤ pc') (h2 : pc' < P + H + L') :
    scaledRank P H L' mask rank pc' = rank (P + origIndex mask (pc' - (P + H))) * (H + 2) := by
  simp [scaledRank, show ¬pc' < P by omega, show ¬pc' < P + H by omega, h2]

private theorem scaledRank_post {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h : P + H + L' ≤ pc') : scaledRank P H L' mask rank pc' = rank pc' * (H + 2) := by
  simp [scaledRank, show ¬pc' < P by omega, show ¬pc' < P + H by omega,
    show ¬pc' < P + H + L' by omega]

private theorem mask_true_of_label {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {j l : Nat}
    (hj : j < (loopOf code plan).length) (hlab : (loopOf code plan)[j]? = some (.label l)) :
    plan.mask[j]? = some true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr (chk.maskLen ▸ hj))
  cases b
  · exact
      absurd (checkHoistedSeq_dsts chk.hoistedOk _ (filterMask_get_false chk.maskLen hlab hb))
        (by simp [dstOf])
  · exact hb

private theorem mask_zero_true {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') :
    plan.mask[0]? = some true ∧ origIndex plan.mask 0 = 0 := by
  obtain ⟨l, hlab⟩ := chk.headerLabel;
  have hm := mask_true_of_label chk (List.getElem?_eq_some_iff.mp hlab).1 hlab
  cases hmask : plan.mask with
  | nil => simp [hmask] at hm
  | cons b ks =>
    rw [hmask] at hm; cases hm; exact ⟨rfl, rfl⟩

private theorem rank_drop_chain {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) {P : Nat} {loop : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = loop.length) (hcode : ∀ k < loop.length, code[P + k]? = loop[k]?)
    (hpure : ∀ instr ∈ filterMask false loop mask, (dstOf instr).isSome) :
    ∀ a b,
      a ≤ b →
        b < loop.length →
        (∀ k, a ≤ k → k < b → mask[k]? = some false) → rank (P + b) ≤ rank (P + a) := by
  intro a b hab hblt hgap; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hd1 : a + d < loop.length := by omega
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hprops :=
      dstOf_isSome_props
        (hpure ik (filterMask_get_false hlen hik (hgap (a + d) (by omega) (by omega))))
    have hsucc : P + (a + d) + 1 ∈ ik.succs code (P + (a + d)) := by
      rw [hprops.2.2.2 code (P + (a + d))]; simp
    have hval : (code[P + (a + d) + 1]?).isSome := by
      rw [show P + (a + d) + 1 = P + (a + d + 1) by omega, hcode (a + d + 1) hblt];
      exact isSome_getElem?_iff.mpr hblt
    have hlt :=
      ranked.falls (P + (a + d)) ik (by rw [hcode (a + d) hd1, hik]) hprops.2.1 _ hsucc hval
    have hle := ih (by omega) (fun k hk1 hk2 => hgap k hk1 (by omega))
    rw [show P + (a + (d + 1)) = P + (a + d) + 1 by omega];
    exact Nat.le_trans (Nat.le_of_lt hlt) hle

private theorem succ_jump_of_not_fall {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {q : Nat} (hq : q ∈ instr.succs code pc) (hnf : ¬(q = pc + 1 ∧ ∀ l, instr ≠ .jmp l)) :
    ∃ l, jumpTarget instr = some l ∧ findLabel code l = some q := by
  cases instr <;> simp only [Instr.succs, Option.mem_toList, List.mem_cons, List.not_mem_nil] at hq
  case jmp l => exact ⟨l, rfl, hq⟩
  case jnz _ l | jcmp _ _ _ l =>
    rcases hq with rfl | hq; exact absurd ⟨rfl, fun _ h => by cases h⟩ hnf; exact ⟨l, rfl, hq⟩
  all_goals rcases hq with rfl | hfalse; exact absurd ⟨rfl, fun _ h => by cases h⟩ hnf;
            exact False.elim hfalse

private theorem succ_fall_through {code code' : List (Instr Nat)} {pc pc' : Nat} {instr : Instr Nat}
    (h : pc' + 1 ∈ instr.succs code' pc') (hnotJmp : ∀ l, instr ≠ .jmp l) :
    pc + 1 ∈ instr.succs code pc := by
  cases instr with
  | jmp l => exact absurd rfl (hnotJmp l)
  | jnz
  | jcmp => simp [Instr.succs]
  | ret => simp [Instr.succs] at h
  | _ => simp [Instr.succs]

private theorem succs_of_jumpTarget {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {l q : Nat} (hl : jumpTarget instr = some l) (hf : findLabel code l = some q) :
    q ∈ instr.succs code pc := by cases instr <;> cases hl <;> simp [Instr.succs, hf]

private theorem code_orig_of_loop' {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {pc' : Nat} {instr' : Instr Nat}
    (hlo : (preOf code plan).length + (hoistedOf code plan).length ≤ pc')
    (hhi :
      pc' < (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length)
    (hpc' : code'[pc']? = some instr') :
    let j := pc' - ((preOf code plan).length + (hoistedOf code plan).length)
    j < (loop'Of code plan).length ∧
      origIndex plan.mask j < (loopOf code plan).length ∧
      code[(preOf code plan).length + origIndex plan.mask j]? = some instr' := by
  let j := pc' - ((preOf code plan).length + (hoistedOf code plan).length)
  have hj : j < (loop'Of code plan).length := by omega
  have hlt := origIndex_lt chk.maskLen hj; obtain ⟨_, heq, _⟩ := origIndex_spec chk.maskLen hj
  refine ⟨hj, hlt, ?_⟩; rw [code_get_loop chk hlt, ← heq];
  change (loop'Of code plan)[j]? = some instr'
  rw [← code'_get_loop' chk hj,
    show (preOf code plan).length + (hoistedOf code plan).length + j = pc' by omega, hpc']

private theorem scaledRank_lt_outside {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat}
    (hzero : origIndex mask 0 = 0) (hneL' : 0 < L') {q p origP : Nat} (hq : q ≤ P ∨ P + H + L' ≤ q)
    (hp : rank origP * (H + 2) ≤ scaledRank P H L' mask rank p) (hlt : rank q < rank origP) :
    scaledRank P H L' mask rank q < scaledRank P H L' mask rank p := by
  have hqB : scaledRank P H L' mask rank q ≤ rank q * (H + 2) + (H + 1) := by
    rcases hq with hq | hq
    · by_cases hlt' : q < P
      · rw [scaledRank_pre hlt']; exact Nat.le_refl _
      · obtain rfl : q = P := by omega
        by_cases hH : 0 < H; rw [scaledRank_hoist (Nat.le_refl _) (by omega)]; omega
        rw [scaledRank_loop' (by omega) (by omega), show q - (q + H) = 0 by omega, hzero,
          Nat.add_zero];
        omega
    · rw [scaledRank_post hq]; omega
  have hmul : (rank q + 1) * (H + 2) ≤ rank origP * (H + 2) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private theorem ranked_jump {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {rank : Nat → Nat} {span : Nat} (ranked : Ranked code rank span)
    (hzero : origIndex plan.mask 0 = 0) (hneL' : 0 < (loop'Of code plan).length) {pc' origPc : Nat}
    {instr' : Instr Nat} (hpcOrig : code[origPc]? = some instr') (hch0 : instr'.charge = 0)
    {q' : Nat} (hq' : q' ∈ instr'.succs code' pc') (hnf : ¬(q' = pc' + 1 ∧ ∀ l, instr' ≠ .jmp l))
    (hSrc :
      ¬((preOf code plan).length ≤ origPc ∧
            origPc < (preOf code plan).length + (loopOf code plan).length) ∨
        scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
            plan.mask rank pc' =
          rank origPc * ((hoistedOf code plan).length + 2))
    (hlb :
      rank origPc * ((hoistedOf code plan).length + 2) ≤
        scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
          plan.mask rank pc') :
    scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank q' <
      scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank pc' := by
  have hsum := code_len_parts chk; obtain ⟨l, hl, hfl'⟩ := succ_jump_of_not_fall hq' hnf
  rcases findLabel_code'_split chk hfl' with ⟨jt, hjtLt, hqEq, hfl⟩ | ⟨hqDom, hfl⟩
  · have hltR :=
      ranked.falls origPc instr' hpcOrig hch0 ((preOf code plan).length + jt)
        (succs_of_jumpTarget (pc := origPc) hl hfl)
        (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
    rcases hSrc with hOut | hSr
    · exact False.elim ((outside_noEntryJump_target chk hOut hpcOrig hl hfl).1 ⟨by omega, by omega⟩)
    · have hlabT : (loopOf code plan)[jt]? = some (.label l) := by
        rw [← code_get_loop chk hjtLt]; exact findLabel_get hfl
      have hmT := mask_true_of_label chk hjtLt hlabT
      have hkbLt : keptBefore plan.mask jt < (loop'Of code plan).length :=
        (List.getElem?_eq_some_iff.mp (filterMask_get_keptBefore chk.maskLen hlabT hmT)).1
      rw [hqEq, scaledRank_loop' (by omega) (by omega), Nat.add_sub_cancel_left,
        origIndex_keptBefore hmT, hSr]
      exact Nat.mul_lt_mul_of_pos_right hltR (by omega)
  · have hltR :=
      ranked.falls origPc instr' hpcOrig hch0 q' (succs_of_jumpTarget (pc := origPc) hl hfl)
        (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
    exact scaledRank_lt_outside hzero hneL' (by omega) hlb hltR

private theorem ranked_outside {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (chk : Checked code plan code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) (hcodeP : (code[(preOf code plan).length]?).isSome)
    (hzero : origIndex plan.mask 0 = 0) (hneL' : 0 < (loop'Of code plan).length) {pc' : Nat}
    {instr' : Instr Nat} (hpc' : code'[pc']? = some instr') (hch0 : instr'.charge = 0) {q' : Nat}
    (hq' : q' ∈ instr'.succs code' pc') (hval' : (code'[q']?).isSome)
    (hOut :
      pc' < (preOf code plan).length ∨
        (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length ≤
          pc') :
    scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank q' <
      scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank pc' := by
  have hsum := code_len_parts chk
  have hpc : code[pc']? = some instr' := by
    rcases hOut with h | h; rw [← code_get_pre chk h, hpc'];
    rw [← code_get_post chk (by omega), hpc']
  have hlb :
    rank pc' * ((hoistedOf code plan).length + 2) ≤
      scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank pc' := by
    rcases hOut with h | h; rw [scaledRank_pre h]; omega; rw [scaledRank_post h];
    exact Nat.le_refl _
  by_cases hfall : q' = pc' + 1 ∧ ∀ l, instr' ≠ .jmp l
  · obtain ⟨rfl, hnj⟩ := hfall
    have hNextOut :
      pc' + 1 ≤ (preOf code plan).length ∨
        (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length ≤
          pc' + 1 := by
      rcases hOut with h | h; exact .inl (by omega); exact .inr (by omega)
    have hval : (code[pc' + 1]?).isSome := by
      rcases hNextOut with hle | hge
      · rcases Nat.lt_or_eq_of_le hle with hlt | heq; rw [← code_get_pre chk hlt]; exact hval';
        rw [heq]; exact hcodeP
      · rw [← code_get_post chk (by omega)]; exact hval'
    exact
      scaledRank_lt_outside hzero hneL' hNextOut hlb
        (ranked.falls pc' instr' hpc hch0 (pc' + 1) (succ_fall_through hq' hnj) hval)
  · exact
      ranked_jump chk ranked hzero hneL' hpc hch0 hq' hfall
        (.inl (by rcases hOut with h | h <;> omega)) hlb

private theorem ranked_loop' {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (chk : Checked code plan code') {rank : Nat → Nat} {span : Nat} (ranked : Ranked code rank span)
    (hzero : origIndex plan.mask 0 = 0) (hneL' : 0 < (loop'Of code plan).length)
    (hlast : origIndex plan.mask ((loop'Of code plan).length - 1) + 1 = (loopOf code plan).length)
    {pc' : Nat} {instr' : Instr Nat} (hpc' : code'[pc']? = some instr') (hch0 : instr'.charge = 0)
    {q' : Nat} (hq' : q' ∈ instr'.succs code' pc') (hval' : (code'[q']?).isSome)
    (hlo : (preOf code plan).length + (hoistedOf code plan).length ≤ pc')
    (hhi :
      pc' < (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length) :
    scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank q' <
      scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank pc' := by
  have hsum := code_len_parts chk; let P := (preOf code plan).length;
  let H := (hoistedOf code plan).length
  let L := (loopOf code plan).length; let L' := (loop'Of code plan).length
  let j := pc' - (P + H); let i := origIndex plan.mask j
  obtain ⟨hj, _, hpc⟩ := code_orig_of_loop' chk hlo hhi hpc'
  have hsr :=
    scaledRank_loop' (P := P) (H := H) (L' := L') (mask := plan.mask) (rank := rank) hlo hhi
  by_cases hfall : q' = pc' + 1 ∧ ∀ l, instr' ≠ .jmp l
  · obtain ⟨rfl, hnj⟩ := hfall
    have hsucc : P + i + 1 ∈ instr'.succs code (P + i) := succ_fall_through hq' hnj; rw [hsr]
    rcases Nat.lt_or_ge (j + 1) L' with hj1 | hj1
    · have hlt1 := origIndex_lt chk.maskLen hj1
      have hval1 : (code[P + i + 1]?).isSome := by
        have := origIndex_lt_succ (mask := plan.mask) j
        rw [show P + i + 1 = P + (i + 1) by omega, code_get_loop chk (by omega)];
        exact isSome_getElem?_iff.mpr (by omega)
      have hltR1 := ranked.falls (P + i) instr' hpc hch0 (P + i + 1) hsucc hval1
      have hchain :=
        rank_drop_chain ranked chk.maskLen (fun k hk => code_get_loop chk hk)
          (checkHoistedSeq_dsts chk.hoistedOk) (i + 1) (origIndex plan.mask (j + 1))
          (by
            have := origIndex_lt_succ (mask := plan.mask) j; omega)
          hlt1 (fun k hk1 hk2 => origIndex_gap_false (by omega) hk2)
      rw [show P + (i + 1) = P + i + 1 by omega] at hchain
      rw [scaledRank_loop' (by omega) (by omega), show pc' + 1 - (P + H) = j + 1 by omega]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hchain hltR1) (by omega)
    · have hiEnd : i + 1 = L := by
        rw [show i = origIndex plan.mask j from rfl, show j = L' - 1 by omega]; exact hlast
      have hqEq : pc' + 1 = P + L := by omega
      have hvalPost : (code[P + L]?).isSome := by
        rw [← code_get_post chk (by omega), ← hqEq]; exact hval'
      rw [show P + i + 1 = P + L by omega] at hsucc; rw [hqEq, scaledRank_post (by omega)]
      exact
        Nat.mul_lt_mul_of_pos_right (ranked.falls (P + i) instr' hpc hch0 (P + L) hsucc hvalPost)
          (by omega)
  · exact
      ranked_jump chk ranked hzero hneL' hpc hch0 hq' hfall (.inr hsr)
        (by
          rw [hsr]; exact Nat.le_refl _)

/-- **A step accepted by `LicmCheck.checkStep` preserves `Lin.Ranked`.** -/
public theorem checkStep_ranked {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) : ∃ rank' span', Ranked code' rank' span' := by
  have chk := checkStep_ok ok;
  have hneL : 0 < (loopOf code plan).length := by
    obtain ⟨_, h⟩ := chk.headerLabel; exact (List.getElem?_eq_some_iff.mp h).1
  have hcodeP : (code[(preOf code plan).length]?).isSome := by
    rw [show (preOf code plan).length = (preOf code plan).length + 0 by simp,
      code_get_loop chk hneL]
    exact isSome_getElem?_iff.mpr hneL
  obtain ⟨hneL', hlastOrig⟩ := origIndex_last chk.maskLen chk.lastKept;
  change 0 < (loop'Of code plan).length at hneL'
  obtain ⟨_, hzeroOrig⟩ := mask_zero_true chk
  refine
    ⟨scaledRank (preOf code plan).length (hoistedOf code plan).length (loop'Of code plan).length
        plan.mask rank,
      span * ((hoistedOf code plan).length + 2), ?below, ?falls⟩
  case below =>
    intro pc' instr' hpc'
    have mulLt :
      ∀ r,
        r < span →
          r * ((hoistedOf code plan).length + 2) + ((hoistedOf code plan).length + 1) <
            span * ((hoistedOf code plan).length + 2) :=
      fun r hr => by
      have hm := Nat.mul_le_mul_right ((hoistedOf code plan).length + 2) hr;
      rw [Nat.succ_mul] at hm; omega
    by_cases hp1 : pc' < (preOf code plan).length
    · rw [scaledRank_pre hp1];
      exact mulLt _ (ranked.below pc' instr' (by rw [← code_get_pre chk hp1, hpc']))
    · by_cases hp2 : pc' < (preOf code plan).length + (hoistedOf code plan).length
      · rw [scaledRank_hoist (by omega) hp2]
        obtain ⟨iP, hiP⟩ := Option.isSome_iff_exists.mp hcodeP;
        have := mulLt _ (ranked.below _ iP hiP); omega
      · by_cases hp3 :
          pc' < (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length
        · rw [scaledRank_loop' (by omega) hp3]
          obtain ⟨_, _, hc⟩ := code_orig_of_loop' chk (by omega) hp3 hpc'
          exact Nat.mul_lt_mul_of_pos_right (ranked.below _ _ hc) (by omega)
        · rw [scaledRank_post (by omega)]; have hsum := code_len_parts chk
          exact
            Nat.mul_lt_mul_of_pos_right
              (ranked.below pc' instr' (by rw [← code_get_post chk (by omega), hpc'])) (by omega)
  case falls =>
    intro pc' instr' hpc' hch0 q' hq' hval'
    by_cases hp1 : pc' < (preOf code plan).length
    · exact ranked_outside chk ranked hcodeP hzeroOrig hneL' hpc' hch0 hq' hval' (.inl hp1)
    · by_cases hp2 : pc' < (preOf code plan).length + (hoistedOf code plan).length
      · have hmem : instr' ∈ hoistedOf code plan := by
          have :=
            code'_get_hoisted chk
              (show pc' - (preOf code plan).length < (hoistedOf code plan).length by omega)
          rw [show (preOf code plan).length + (pc' - (preOf code plan).length) = pc' by omega,
            hpc'] at this
          exact List.mem_of_getElem? this.symm
        rw [(dstOf_isSome_props (checkHoistedSeq_dsts chk.hoistedOk instr' hmem)).2.2.2 code' pc',
          List.mem_singleton] at hq';
        subst hq'; rw [scaledRank_hoist (by omega) hp2]
        by_cases hp2' : pc' + 1 < (preOf code plan).length + (hoistedOf code plan).length
        · rw [scaledRank_hoist (by omega) hp2']; omega
        · rw [scaledRank_loop' (by omega) (by omega),
            show pc' + 1 - ((preOf code plan).length + (hoistedOf code plan).length) = 0 by omega,
            hzeroOrig, Nat.add_zero];
          omega
      · by_cases hp3 :
          pc' < (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length
        · exact ranked_loop' chk ranked hzeroOrig hneL' hlastOrig hpc' hch0 hq' hval' (by omega) hp3
        · exact
            ranked_outside chk ranked hcodeP hzeroOrig hneL' hpc' hch0 hq' hval' (.inr (by omega))

end Ranked

end Millipede.Backend.LicmSound

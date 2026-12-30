module

public import Millipede.Backend.Pipeline.LicmCheck
public import Millipede.Backend.Pipeline.Opt
import Millipede.Backend.Pipeline.CodeSlice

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
open Millipede.Backend.Opt.CodeSlice (getElem?_mid isSome_getElem?_iff ticksOf_cons ticksOf_append
  ticksOf_cons_nonTick ticksOf_eq_nil_of_nonTick)

/-- A checked single-loop hoisting step bundling original code, plan, transformed code, and its
checker certificate. This is a mix: `code`, `plan`, and `code'` are data, and `chk` is a proof. -/
private structure HoistCtx where
  /-- original function code -/
  code : List (Instr Nat)
  /-- loop hoisting plan -/
  plan : LoopPlan
  /-- transformed code after hoisting -/
  code' : List (Instr Nat)
  /-- checker evidence linking `code`, `plan`, and `code'` -/
  chk : Checked code plan code'

/-! ## Length and ticks -/

/-- The lengths of the hoisted and kept slices sum to the loop slice length. -/
private theorem code_len_parts (hc : HoistCtx) :
    (hoistedOf hc.code hc.plan).length + (loop'Of hc.code hc.plan).length =
      (loopOf hc.code hc.plan).length :=
  filterMask_length (loopOf hc.code hc.plan) hc.plan.mask hc.chk.maskLen

/-- A step accepted by `LicmCheck.checkStep` preserves code length. -/
public theorem checkStep_length {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (ok : checkStep code plan = .ok code') :
    code'.length = code.length := by
  let hc : HoistCtx := ⟨code, plan, code', checkStep_ok ok⟩
  have h1 := congrArg List.length hc.chk.codeEq
  have h2 := congrArg List.length hc.chk.code'Eq
  have h3 := code_len_parts hc
  simp only [hc, List.length_append] at h1 h2 h3
  omega

/-- Prepending a pure hoistable instruction leaves `Opt.ticksOf` unchanged. -/
private theorem ticksOf_cons_pure {x : Instr Nat} (h : (dstOf x).isSome) (xs : List (Instr Nat)) :
    Opt.ticksOf (x :: xs) = Opt.ticksOf xs :=
  ticksOf_cons_nonTick (fun _ eq => by simp [eq, dstOf] at h) xs

/-- Dropping only pure hoistable instructions preserves `Opt.ticksOf`. -/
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
public theorem checkStep_ticks {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (ok : checkStep code plan = .ok code') :
    Opt.ticksOf code' = Opt.ticksOf code := by
  have chk := checkStep_ok ok
  have hpure := checkHoistedSeq_dsts chk.hoistedOk
  have h1 := congrArg Opt.ticksOf chk.codeEq
  have h2 := congrArg Opt.ticksOf chk.code'Eq
  have hnil : Opt.ticksOf (hoistedOf code plan) = [] :=
    ticksOf_eq_nil_of_nonTick fun i hi _ eq => by
      have h := hpure i hi
      simp [eq, dstOf] at h
  simp only [ticksOf_append] at h1 h2
  rw [h2, h1, hnil, List.append_nil]
  simpa [loop'Of] using ticksOf_filterMask_true (loopOf code plan) plan.mask chk.maskLen hpure

/-! ## Indexing and labels -/

/-- `code'` matches `code` at every index in `pre`. -/
private theorem code_get_pre (hc : HoistCtx) {pc : Nat}
    (hpc : pc < (preOf hc.code hc.plan).length) : hc.code'[pc]? = hc.code[pc]? := by
  have h1 := congrArg (·[pc]?) hc.chk.codeEq
  have h2 := congrArg (·[pc]?) hc.chk.code'Eq
  rw [List.append_assoc, List.getElem?_append_left hpc] at h1
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hpc] at h2
  exact h2.trans h1.symm

/-- `code'` matches `code` at every index in `post`. -/
private theorem code_get_post (hc : HoistCtx) {pc : Nat}
    (hpc : (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length ≤ pc) :
    hc.code'[pc]? = hc.code[pc]? := by
  have hsum := code_len_parts hc
  have h1 := congrArg (·[pc]?) hc.chk.codeEq
  have h2 := congrArg (·[pc]?) hc.chk.code'Eq
  rw [List.getElem?_append_right
      (by
        simp only [List.length_append]
        omega)] at h1
  rw [List.getElem?_append_right
      (by
        simp only [List.length_append]
        omega)] at h2
  simp only [List.length_append] at h1 h2
  rw [h2, h1]
  congr 2
  omega

/-- Indexing into the hoisted prefix of `code'` retrieves the `k`-th hoisted instruction. -/
private theorem code'_get_hoisted (hc : HoistCtx) {k : Nat}
    (hk : k < (hoistedOf hc.code hc.plan).length) :
    hc.code'[(preOf hc.code hc.plan).length + k]? = (hoistedOf hc.code hc.plan)[k]? :=
  (congrArg (·[(preOf hc.code hc.plan).length + k]?) hc.chk.code'Eq).trans
    (by
      rw [List.append_assoc _ _ (postOf hc.code hc.plan)]
      exact getElem?_mid _ _ _ hk)

/-- Indexing into the loop slice of `code` retrieves the `i`-th loop instruction. -/
private theorem code_get_loop (hc : HoistCtx) {i : Nat} (hi : i < (loopOf hc.code hc.plan).length) :
    hc.code[(preOf hc.code hc.plan).length + i]? = (loopOf hc.code hc.plan)[i]? :=
  (congrArg (·[(preOf hc.code hc.plan).length + i]?) hc.chk.codeEq).trans (getElem?_mid _ _ _ hi)

/-- Indexing into the kept loop body of `code'` retrieves the `j`-th kept instruction. -/
private theorem code'_get_loop' (hc : HoistCtx) {j : Nat}
    (hj : j < (loop'Of hc.code hc.plan).length) :
    hc.code'[(preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length + j]? =
      (loop'Of hc.code hc.plan)[j]? := by
  simpa [List.length_append] using
    (congrArg (·[(preOf hc.code hc.plan ++ hoistedOf hc.code hc.plan).length + j]?)
          hc.chk.code'Eq).trans
      (getElem?_mid _ (loop'Of hc.code hc.plan) _ hj)

/-- Every hoisted instruction defines no label. -/
private theorem hoisted_noLabel (hc : HoistCtx) :
    ∀ i ∈ hoistedOf hc.code hc.plan, labelOf i = none := fun i hi =>
  (filterMask_pure_false_none (checkHoistedSeq_dsts hc.chk.hoistedOk) i hi).1

/-- Classification of where label `l` appears in `hc.code` and `hc.code'`. This is proof-only
evidence. -/
private inductive LabelLoc (hc : HoistCtx) (l : Nat) : Prop where
  /-- `l` occurs in `pre` at index `p` in both codes -/
  |
  inPre (p : Nat) (lt : p < (preOf hc.code hc.plan).length) (old : findLabel hc.code l = some p)
    (new : findLabel hc.code' l = some p)
  /-- `l` occurs in `loop` at offset `j`, shifted to the kept loop body in `code'` -/
  |
  inLoop (j : Nat) (lt : j < (loopOf hc.code hc.plan).length)
    (old : findLabel hc.code l = some ((preOf hc.code hc.plan).length + j))
    (new :
      findLabel hc.code' l =
        some
          ((preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length +
            keptBefore hc.plan.mask j))
  /-- `l` occurs in `post` at index `q` in both codes -/
  |
  inPost (q : Nat) (ge : (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length ≤ q)
    (old : findLabel hc.code l = some q) (new : findLabel hc.code' l = some q)
  /-- `l` does not occur in either code -/
  | absent (old : findLabel hc.code l = none) (new : findLabel hc.code' l = none)

/-- Classify where label `l` sits in `hc.code` and `hc.code'`. -/
private theorem findLabel_cases (hc : HoistCtx) (l : Nat) : LabelLoc hc l := by
  have h1 := congrArg (findLabel · l) hc.chk.codeEq
  have h2 := congrArg (findLabel · l) hc.chk.code'Eq
  rw [List.append_assoc, findLabel_append] at h1
  rw [List.append_assoc, List.append_assoc, findLabel_append] at h2
  cases hPre : findLabel (preOf hc.code hc.plan) l with
  | some p =>
    rw [hPre] at h1 h2
    exact .inPre p (List.getElem?_eq_some_iff.mp (findLabel_get hPre)).1 h1 h2
  | none =>
    have hHoist := findLabel_none_of_noLabel (hoisted_noLabel hc) l
    rw [hPre, findLabel_append] at h1
    rw [hPre, findLabel_append, hHoist, findLabel_append] at h2
    cases hLoop : findLabel (loopOf hc.code hc.plan) l with
    | some j =>
      rw [hLoop] at h1
      rw [show loop'Of hc.code hc.plan = filterMask true (loopOf hc.code hc.plan) hc.plan.mask from
          rfl,
        findLabel_filterMask_true hc.chk.maskLen (hoisted_noLabel hc) hLoop] at h2
      simp only [Option.map_some] at h1 h2
      exact
        .inLoop j (List.getElem?_eq_some_iff.mp (findLabel_get hLoop)).1 h1
          (by rw [h2, Nat.add_assoc])
    | none =>
      have hLoop' := findLabel_none_filterMask_true hc.chk.maskLen (hoisted_noLabel hc) hLoop
      rw [hLoop] at h1
      rw [show findLabel (loop'Of hc.code hc.plan) l = none from hLoop'] at h2
      cases hPost : findLabel (postOf hc.code hc.plan) l with
      | none =>
        simp [hPost] at h1 h2
        exact .absent h1 h2
      | some k =>
        have hsum := code_len_parts hc
        simp only [hPost, Option.map_some] at h1 h2
        exact
          .inPost ((preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length + k) (by omega)
            (by
              rw [h1]
              congr 1
              omega)
            (by
              rw [h2]
              congr 1
              omega)

/-- Evidence that label `l` resolved to loop offset `j` and maps to its kept index in `code'`.
This is proof-only evidence. -/
private structure LoopLabelAt (hc : HoistCtx) (l q j : Nat) : Prop where
  /-- `q` equals `pre.length + j` -/
  qEq : q = (preOf hc.code hc.plan).length + j
  /-- `j` is within `loop` -/
  lt : j < (loopOf hc.code hc.plan).length
  /-- `code'` resolves `l` to the shifted kept loop index -/
  inCode' :
    findLabel hc.code' l =
      some
        ((preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length +
          keptBefore hc.plan.mask j)

/-- A label resolved inside the loop in `code` maps to its shifted kept index in `code'`. -/
private theorem findLabel_in_loop (hc : HoistCtx) {l q : Nat} (hq : findLabel hc.code l = some q)
    (hIn :
      (preOf hc.code hc.plan).length ≤ q ∧
        q < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length) :
    ∃ j, LoopLabelAt hc l q j := by
  cases findLabel_cases hc l with
  | inPre _ _ h1 _
  | inPost _ _ h1 _ =>
    rw [hq] at h1
    cases h1
    omega
  | absent h1 _ =>
    rw [hq] at h1
    cases h1
  | inLoop j hj h1 h2 =>
    rw [hq] at h1
    cases h1
    exact ⟨j, rfl, hj, h2⟩

/-- A label resolved outside the loop in `code` keeps the same index in `code'`. -/
private theorem findLabel_out_loop (hc : HoistCtx) {l q : Nat} (hq : findLabel hc.code l = some q)
    (hOut :
      ¬((preOf hc.code hc.plan).length ≤ q ∧
          q < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length)) :
    findLabel hc.code' l = some q := by
  cases findLabel_cases hc l with
  | inPre _ _ h1 h2
  | inPost _ _ h1 h2 =>
    rw [hq] at h1
    cases h1
    exact h2
  | inLoop _ _ h1 _ =>
    rw [hq] at h1
    cases h1
    omega
  | absent h1 _ =>
    rw [hq] at h1
    cases h1

/-- Every label found in `code` is also found in `code'`. -/
private theorem findLabel_exists (hc : HoistCtx) {l q : Nat} (hq : findLabel hc.code l = some q) :
    ∃ q', findLabel hc.code' l = some q' := by
  cases findLabel_cases hc l with
  | inPre _ _ h1 h2
  | inLoop _ _ h1 h2
  | inPost _ _ h1 h2 => exact ⟨_, h2⟩
  | absent h1 _ =>
    rw [hq] at h1
    cases h1

/-- Reverse split for a label resolved in `code'`: either inside the kept loop body or outside the
loop at the same index. This is proof-only evidence. -/
private inductive Code'LabelAt (hc : HoistCtx) (l q' : Nat) : Prop where
  /-- `l` resolves into the kept loop body from loop offset `j` -/
  |
  inLoop (j : Nat) (lt : j < (loopOf hc.code hc.plan).length)
    (q'Eq :
      q' =
        (preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length +
          keptBefore hc.plan.mask j)
    (old : findLabel hc.code l = some ((preOf hc.code hc.plan).length + j))
  /-- `l` resolves outside the loop at the same index `q'` in `code` -/
  |
  outside
    (out :
      q' < (preOf hc.code hc.plan).length ∨
        (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length ≤ q')
    (old : findLabel hc.code l = some q')

/-- Classify a label index resolved in `code'`. -/
private theorem findLabel_code'_split (hc : HoistCtx) {l q' : Nat}
    (hq' : findLabel hc.code' l = some q') : Code'LabelAt hc l q' := by
  cases findLabel_cases hc l with
  | inPre _ hp h1 h2 =>
    rw [hq'] at h2
    cases h2
    exact .outside (.inl hp) h1
  | inLoop j hj h1 h2 =>
    rw [hq'] at h2
    cases h2
    exact .inLoop j hj rfl h1
  | inPost _ hq h1 h2 =>
    rw [hq'] at h2
    cases h2
    exact .outside (.inr hq) h1
  | absent _ h2 =>
    rw [hq'] at h2
    cases h2

/-- A code position in `hc.code` lying outside the loop slice. This is a mix: `pos` is data, and
`codeEq` and `out` are proofs. -/
private structure OutsidePos (hc : HoistCtx) where
  /-- code position and instruction -/
  pos : Opt.CodeAt
  /-- `pos.code` is `hc.code` -/
  codeEq : pos.code = hc.code
  /-- `pos.pc` is outside `[pre.length, pre.length + loop.length)` -/
  out :
    ¬((preOf hc.code hc.plan).length ≤ pos.pc ∧
        pos.pc < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length)

/-- Any jump from outside the loop cannot target a label inside the loop and resolves identically
in `code'`. -/
private theorem outside_noEntryJump_target (hc : HoistCtx) (op : OutsidePos hc) {l q : Nat}
    (hl : jumpTarget op.pos.instr = some l) (hq : findLabel hc.code l = some q) :
    ¬((preOf hc.code hc.plan).length ≤ q ∧
          q < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length) ∧
      findLabel hc.code' l = some q := by
  have hi : hc.code[op.pos.pc]? = some op.pos.instr := by
    rw [← op.codeEq]
    exact op.pos.atPc
  have hmem : op.pos.instr ∈ preOf hc.code hc.plan ++ postOf hc.code hc.plan := by
    have h1 := congrArg (·[op.pos.pc]?) hc.chk.codeEq
    rw [hi] at h1
    have hOut := op.out
    rcases Nat.lt_or_ge op.pos.pc (preOf hc.code hc.plan).length with hlt | hge
    · rw [List.append_assoc, List.getElem?_append_left hlt] at h1
      exact List.mem_append_left _ (List.mem_of_getElem? h1.symm)
    · rw [List.getElem?_append_right
          (by
            simp only [List.length_append]
            omega)] at h1
      exact List.mem_append_right _ (List.mem_of_getElem? h1.symm)
  have hno := hc.chk.noEntryJump op.pos.instr hmem
  simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotIn :
    ¬((preOf hc.code hc.plan).length ≤ q ∧
        q < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length) := by
    intro hInq
    obtain ⟨j, lAt⟩ := findLabel_in_loop hc hq hInq
    have hqAt : findLabel hc.code l = some ((preOf hc.code hc.plan).length + j) := by
      rw [← lAt.qEq]
      exact hq
    have hlab : (loopOf hc.code hc.plan)[j]? = some (Instr.label l) := by
      rw [← code_get_loop hc lAt.lt]
      exact findLabel_get hqAt
    have hlm : l ∈ (loopOf hc.code hc.plan).filterMap labelOf :=
      List.mem_filterMap.mpr ⟨Instr.label l, List.mem_of_getElem? hlab, rfl⟩
    exact Bool.false_ne_true (hno.symm.trans (List.contains_iff_mem.mpr hlm))
  exact ⟨hnotIn, findLabel_out_loop hc hq hnotIn⟩

/-! ## Soundness of `hoisted` execution -/

section Soundness

variable {width : Nat}

/-- The destination of pure hoisted instruction `h` currently holds its computed value. -/
private def HoistedHolds (setting : Setting Nat width) (vals : Nat → Word width) (h : Instr Nat) :
    Prop :=
  ∃ dst, dstOf h = some dst ∧ vals dst = Opt.pureDefVal setting vals h

/-- Any instruction with `dstOf h = some d` has `defsOf h = [d]`. -/
private theorem dstOf_defs {h : Instr Nat} {d : Nat} (hd : dstOf h = some d) : defsOf h = [d] := by
  cases h <;> cases hd <;> rfl

/-- Any instruction with `dstOf h = some d` also satisfies `Opt.pureDefOf h = some d`. -/
private theorem dstOf_pureDef {h : Instr Nat} {d : Nat} (hd : dstOf h = some d) :
    Opt.pureDefOf h = some d := by cases h <;> cases hd <;> rfl

/-- `HoistedHolds` is preserved by any valuation agreeing on `defsOf h ++ usesOf h`. -/
private theorem hoistedHolds_congr {setting : Setting Nat width} {vals vals' : Nat → Word width}
    {h : Instr Nat} (agree : ∀ x ∈ defsOf h ++ usesOf h, vals' x = vals x)
    (holds : HoistedHolds setting vals h) : HoistedHolds setting vals' h := by
  obtain ⟨dst, hd, heq⟩ := holds
  exact
    ⟨dst, hd, by
      rw [agree dst (by simp [dstOf_defs hd]), heq,
        Opt.pureDefVal_congr fun x hx => agree x (List.mem_append_right _ hx)]⟩

/-- `checkHoistedSeq` depends only on the union of `defined` and `liveHeader`. -/
private theorem checkHoistedSeq_congr {rem : List Nat} :
    ∀ {l₁ d₁ l₂ d₂ : List Nat} {xs : List (Instr Nat)},
      (∀ u, (u ∈ d₁ ∨ u ∈ l₁) ↔ (u ∈ d₂ ∨ u ∈ l₂)) →
        checkHoistedSeq rem l₁ d₁ xs = checkHoistedSeq rem l₂ d₂ xs := by
  intro l₁ d₁ l₂ d₂ xs h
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
        congr 2
        funext u
        rw [hb u]
      have hsub : ∀ u, u ∈ dst :: d₁ ∨ u ∈ l₁ ↔ u ∈ dst :: d₂ ∨ u ∈ l₂ := fun u => by
        simp only [List.mem_cons, or_assoc]
        exact
          ⟨fun
            | .inl rfl => .inl rfl
            | .inr hu => .inr ((h u).mp hu), fun
            | .inl rfl => .inl rfl
            | .inr hu => .inr ((h u).mpr hu)⟩
      simp only [checkHoistedSeq, hd, heq1, heq2]
      rw [ih hsub]

/-- Outcome of executing a validated hoisted prefix `rest` starting from `state` to reach
`state1`. This is proof-only evidence. -/
private structure HoistedRunOut (setting : Setting Nat width) (code' : List (Instr Nat))
    (rest : List (Instr Nat)) (liveHeader : List Nat) (state state1 : State Nat width) : Prop where
  /-- executing `rest.length` steps reaches `state1` -/
  ran : runSteps setting code' rest.length (.running state) = some (.running state1)
  /-- `pc` advances by `rest.length` -/
  pc : state1.pc = state.pc + rest.length
  /-- memory is unchanged -/
  mem : state1.mem = state.mem
  /-- world state is unchanged -/
  world : state1.world = state.world
  /-- cost is unchanged -/
  cost : state1.cost = state.cost
  /-- call count is unchanged -/
  calls : state1.calls = state.calls
  /-- every slot live at the loop header keeps its original word -/
  live : ∀ x ∈ liveHeader, state1.vals x = state.vals x
  /-- every hoisted instruction in `rest` holds in `state1` -/
  hoisted : ∀ h ∈ rest, HoistedHolds setting state1.vals h

/-- Executing one pure hoisted instruction establishes `HoistedHolds` when its destination is not
among its inputs. -/
private theorem hoisted_step_holds {setting : Setting Nat width} (vals : Nat → Word width)
    {h : Instr Nat} {dst : Nat} (hdst : dstOf h = some dst) (hnotSelf : dst ∉ usesOf h) :
    HoistedHolds setting (setVal vals dst (Opt.pureDefVal setting vals h)) h :=
  ⟨dst, hdst, by
    have hc :=
      Opt.pureDefVal_congr (setting := setting) (vals := vals) (vals' :=
        setVal vals dst (Opt.pureDefVal setting vals h)) fun x hx => by
        have hne : x ≠ dst := fun e =>
          hnotSelf <| by
            rw [← e]
            exact hx
        simp [setVal, hne]
    simp [setVal, hc]⟩

/-- Running a validated sequence of hoisted instructions establishes `HoistedHolds` for every
instruction while preserving every slot in `liveHeader`. -/
private theorem runHoisted_aux {setting : Setting Nat width} {code' : List (Instr Nat)}
    {remDefs : List Nat} :
    ∀ (rest : List (Instr Nat)) (liveHeader : List Nat) (state : State Nat width),
      checkHoistedSeq remDefs liveHeader [] rest = true →
        (∀ k < rest.length, code'[state.pc + k]? = rest[k]?) →
        ∃ state1 : State Nat width, HoistedRunOut setting code' rest liveHeader state state1 := by
  intro rest
  induction rest with
  | nil =>
    intro _ state _ _
    exact ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons h rest ih =>
    intro liveHeader state hok hcode
    simp only [checkHoistedSeq] at hok
    cases hdst : dstOf h with
    | none =>
      rw [hdst] at hok
      cases hok
    | some dst =>
      rw [hdst] at hok
      simp only [List.contains_nil, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true', Bool.false_or, List.all_eq_true, List.contains_iff_mem] at hok
      have hnLive : liveHeader.contains dst = false := by grind
      have huses : ∀ x ∈ usesOf h, remDefs.contains x = false ∧ x ∈ liveHeader := by grind
      have hrest : checkHoistedSeq remDefs liveHeader [dst] rest = true := hok.2
      have hnotLive : dst ∉ liveHeader := fun hm =>
        Bool.false_ne_true (hnLive.symm.trans (List.contains_iff_mem.mpr hm))
      have hi : code'[state.pc]? = some h := by simpa using hcode 0 (by simp)
      have hstep := Opt.step_pureDef setting hi (dstOf_pureDef hdst)
      let state' : State Nat width :=
        { state with
          pc := state.pc + 1, vals := setVal state.vals dst (Opt.pureDefVal setting state.vals h) }
      have hHolds : HoistedHolds setting state'.vals h :=
        hoisted_step_holds state.vals hdst fun hmem => hnotLive (huses dst hmem).2
      rw [checkHoistedSeq_congr (l₁ := liveHeader) (d₁ := [dst]) (l₂ := dst :: liveHeader) (d₂ :=
          []) fun u => by simp only [List.mem_nil_iff, false_or, List.mem_cons, or_comm]] at hrest
      obtain ⟨state1, out⟩ :=
        ih (dst :: liveHeader) state' hrest fun k hk => by
          have hk' : k + 1 < (h :: rest).length := by
            simp only [List.length_cons]
            omega
          simpa [state', Nat.add_assoc, Nat.add_comm 1] using hcode (k + 1) hk'
      refine
        ⟨state1, by
          rw [List.length_cons, runSteps, hstep]
          exact out.ran, by
          have hpc := out.pc
          simp only [List.length_cons, state'] at hpc ⊢
          omega, out.mem, out.world, out.cost, out.calls, fun x hx => ?_, fun h0 hm => ?_⟩
      · rw [out.live x (.tail _ hx)]
        have hne : x ≠ dst := fun eq =>
          hnotLive <| by
            rw [← eq]
            exact hx
        simp [state', setVal, hne]
      · rcases List.mem_cons.mp hm with rfl | hm
        · refine hoistedHolds_congr (fun x hx => out.live x ?_) hHolds
          simp only [List.mem_append, dstOf_defs hdst, List.mem_singleton] at hx
          rcases hx with rfl | hu
          · exact .head _
          · exact .tail _ (huses x hu).2
        · exact out.hoisted h0 hm

/-- Entering the loop runs the hoisted prefix of `hc.code'` and establishes `HoistedRunOut`. -/
private theorem runHoisted (hc : HoistCtx) (setting : Setting Nat width) (state : State Nat width)
    (hpc : state.pc = (preOf hc.code hc.plan).length) :
    ∃ state1 : State Nat width,
      HoistedRunOut setting hc.code' (hoistedOf hc.code hc.plan)
        (liveAt hc.plan.live (preOf hc.code hc.plan).length) state state1 := by
  have hok :
    checkHoistedSeq ((loop'Of hc.code hc.plan).flatMap defsOf)
        (liveAt hc.plan.live (preOf hc.code hc.plan).length) [] (hoistedOf hc.code hc.plan) =
      true := by
    simpa [hc.chk.preLen] using hc.chk.hoistedOk
  exact
    runHoisted_aux (hoistedOf hc.code hc.plan) (liveAt hc.plan.live (preOf hc.code hc.plan).length)
      state hok fun k hk => by
      rw [hpc]
      exact code'_get_hoisted hc hk

/-! ## Forward simulation -/

/-- Simulation relation between original state `state` and hoisted state `state'`: outside the loop
indices match; inside the loop `state'.pc` sits at the shifted kept index and every hoisted
instruction holds in `state'`. This is proof-only evidence. -/
private structure SimState (hc : HoistCtx) (setting : Setting Nat width)
    (state state' : State Nat width) : Prop where
  /-- both states have identical memory -/
  mem : state'.mem = state.mem
  /-- both states have identical external world state -/
  world : state'.world = state.world
  /-- both states have identical accumulated cost -/
  cost : state'.cost = state.cost
  /-- both states have identical call counts -/
  calls : state'.calls = state.calls
  /-- both states agree on every slot live at `state.pc` -/
  live : ∀ x ∈ liveAt hc.plan.live state.pc, state'.vals x = state.vals x
  /-- position and hoisted-value invariant inside and outside the loop -/
  pos :
    if
        (preOf hc.code hc.plan).length ≤ state.pc ∧
          state.pc < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length then
      state'.pc =
          (preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length +
            keptBefore hc.plan.mask (state.pc - (preOf hc.code hc.plan).length) ∧
        (∀ h ∈ hoistedOf hc.code hc.plan, HoistedHolds setting state'.vals h)
    else state'.pc = state.pc

/-- Unpacked invariants for one accepted step of `checkHoistedSeq`. This is proof-only evidence. -/
private structure HoistedConsSpec (remDefs liveHeader defined : List Nat) (y : Instr Nat)
    (ys : List (Instr Nat)) (d : Nat) : Prop where
  /-- `d` is not written in the remaining loop body -/
  notRemDef : d ∉ remDefs
  /-- no operand slot of `y` is written in the remaining loop body -/
  usesNotRem : ∀ x ∈ usesOf y, x ∉ remDefs
  /-- the remaining hoisted sequence passes `checkHoistedSeq` with `d` recorded as defined -/
  restOk : checkHoistedSeq remDefs liveHeader (d :: defined) ys = true

/-- Unpack one accepted cons step of `checkHoistedSeq` into `HoistedConsSpec`. -/
private theorem checkHoistedSeq_cons_ok {remDefs liveHeader defined : List Nat} {y : Instr Nat}
    {ys : List (Instr Nat)} {d : Nat} (hyd : dstOf y = some d)
    (hok : checkHoistedSeq remDefs liveHeader defined (y :: ys) = true) :
    HoistedConsSpec remDefs liveHeader defined y ys d := by
  simp only [checkHoistedSeq, hyd, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  have hRem : remDefs.contains d = false := by grind
  have hUses : ∀ x ∈ usesOf y, remDefs.contains x = false := by grind
  exact
    ⟨fun hm => Bool.false_ne_true (hRem.symm.trans (List.contains_iff_mem.mpr hm)), fun x hx hm =>
      Bool.false_ne_true ((hUses x hx).symm.trans (List.contains_iff_mem.mpr hm)), hok.2⟩

/-- Any valuation update leaving all slots defined in `loop'` unchanged preserves `HoistedHolds` for
every hoisted instruction. -/
private theorem hoisted_preserves_of_remDefs {setting : Setting Nat width} (hc : HoistCtx)
    {vals vals' : Nat → Word width}
    (holds : ∀ h ∈ hoistedOf hc.code hc.plan, HoistedHolds setting vals h)
    (agree : ∀ x, x ∉ (loop'Of hc.code hc.plan).flatMap defsOf → vals' x = vals x) :
    ∀ h ∈ hoistedOf hc.code hc.plan, HoistedHolds setting vals' h := by
  have walk :
    ∀ defined xs,
      checkHoistedSeq ((loop'Of hc.code hc.plan).flatMap defsOf)
            (liveAt hc.plan.live hc.plan.headerPc) defined xs =
          true →
        ∀ h ∈ xs, ∀ x ∈ defsOf h ++ usesOf h, x ∉ (loop'Of hc.code hc.plan).flatMap defsOf := by
    intro defined xs hok h hm
    induction xs generalizing defined with
    | nil => cases hm
    | cons y ys ih =>
      cases hyd : dstOf y with
      | none => simp [checkHoistedSeq, hyd] at hok
      | some d =>
        have hSpec := checkHoistedSeq_cons_ok hyd hok
        rcases List.mem_cons.mp hm with rfl | hm
        · intro x hx
          simp only [List.mem_append, dstOf_defs hyd, List.mem_singleton] at hx
          rcases hx with rfl | hx
          · exact hSpec.notRemDef
          · exact hSpec.usesNotRem x hx
        · exact ih (d :: defined) hSpec.restOk hm
  exact fun h hm =>
    hoistedHolds_congr
      (fun x hx => agree x (walk [] (hoistedOf hc.code hc.plan) hc.chk.hoistedOk h hm x hx))
      (holds h hm)

/-- Any transition from outside the loop into the loop must enter at the loop header. -/
private theorem noEntryJump_succ (hc : HoistCtx) (op : OutsidePos hc) {q : Nat}
    (hq : q ∈ successors hc.code op.pos.pc op.pos.instr)
    (hIn :
      (preOf hc.code hc.plan).length ≤ q ∧
        q < (preOf hc.code hc.plan).length + (loopOf hc.code hc.plan).length) :
    q = (preOf hc.code hc.plan).length := by
  have jumpAbsurd : ∀ l, jumpTarget op.pos.instr = some l → findLabel hc.code l = some q → False :=
    fun l hl hf => (outside_noEntryJump_target hc op hl hf).1 hIn
  have hOut := op.out
  have hNextEq : q = op.pos.pc + 1 → q = (preOf hc.code hc.plan).length := fun _ => by omega
  cases hI : op.pos.instr with
  | jmp l =>
    rw [hI] at hq
    simp only [successors, Option.mem_toList] at hq
    exact absurd hq (jumpAbsurd l (by simp [hI, jumpTarget]))
  | jnz _ l
  | jcmp _ _ _ l =>
    rw [hI] at hq
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    exact hq.elim hNextEq fun h => absurd h (jumpAbsurd l (by simp [hI, jumpTarget]))
  | ret _ =>
    rw [hI] at hq
    simp only [successors, List.not_mem_nil] at hq
  | _ =>
    rw [hI] at hq
    simp only [successors, List.mem_singleton] at hq
    exact hNextEq hq

/-- A non-call step preserves every slot not defined by its instruction. -/
private theorem step_preserves_nondef (run : Opt.StepRun width) (hnc : noCall run.instr = true)
    {x : Nat} (hx : x ∉ defsOf run.instr) : run.next.vals x = run.state.vals x :=
  Opt.step_noncall_vals run
    (fun sym args dsts cCall h => by
      rw [h] at hnc
      cases hnc)
    hx

/-- `Opt.LiveIdCtx` for matching one identical instruction in `hc.code` and `hc.code'`. -/
private abbrev matchLiveCtx (hc : HoistCtx) (setting : Setting Nat width)
    (state state' : State Nat width) (instr : Instr Nat) : Opt.LiveIdCtx width :=
  { flab := id, setting, code := hc.code, code' := hc.code', old := state, new := state', instr,
    outVals := fun x => x ∈ Opt.liveAfter hc.code hc.plan.live state.pc instr }

/-- Context for one step of the LICM forward simulation. This is a mix: `hc`, `setting`, `state`,
`state'`, and `config` are data, while `sim` and `stepped` are proofs. -/
private structure SimStepCtx (width : Nat) where
  /-- checked hoisting context -/
  hc : HoistCtx
  /-- execution setting -/
  setting : Setting Nat width
  /-- state of the original code -/
  state : State Nat width
  /-- state of the transformed code -/
  state' : State Nat width
  /-- step result of the original code -/
  config : Config Nat width
  /-- simulation invariant before the step -/
  sim : SimState hc setting state state'
  /-- the original code steps to `config` -/
  stepped : step setting hc.code state = some config

/-- Executing the same instruction in `sc.hc.code` and `sc.hc.code'` from `SimState`-related
states yields `Opt.LiveKeptOut`. -/
private theorem step_match (sc : SimStepCtx width) {instr : Instr Nat}
    (atOld : sc.hc.code[sc.state.pc]? = some instr)
    (atNew : sc.hc.code'[sc.state'.pc]? = some instr) :
    Opt.LiveKeptOut (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr).toRel sc.config := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at sc.hc.chk.liveValid atOld
  refine (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr).step_kept ?_ sc.stepped
  exact
    { mem := sc.sim.mem
      world := sc.sim.world
      cost := sc.sim.cost
      calls := sc.sim.calls
      atOld := atOld
      atNew := by simpa [matchLiveCtx] using atNew
      reads := fun x hx => sc.sim.live x (huses x hx)
      labels := fun _ _ _ hp => findLabel_exists sc.hc hp
      closed := fun x hx => by
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
        exact (hsucc q hq x hxq).imp_right (sc.sim.live x) }

/-- Outcome of one simulation step from `sc.state` and `sc.state'`. This is proof-only
evidence. -/
private structure SimStepOut (sc : SimStepCtx width) (steps0 : Nat) (config' : Config Nat width) :
    Prop where
  /-- `code'` reaches `config'` from `sc.state'` in `steps0` steps -/
  ran : runSteps sc.setting sc.hc.code' steps0 (.running sc.state') = some config'
  /-- `config'` matches `sc.config` and preserves `SimState` when running -/
  matched :
    match sc.config, config' with
    | .returned out, .returned out' => out' = out
    | .running state1, .running state1' => SimState sc.hc sc.setting state1 state1'
    | _, _ => False

/-- Preconditions for a deleted hoisted instruction inside the loop taking zero steps in `code'`.
This is proof-only evidence. -/
private structure HoistedStepOk (sc : SimStepCtx width) (instr : Instr Nat) : Prop where
  /-- `instr` sits at `sc.state.pc` in `sc.hc.code` -/
  atOld : sc.hc.code[sc.state.pc]? = some instr
  /-- `sc.state.pc` lies inside the loop slice -/
  inLoop :
    (preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc ∧
      sc.state.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length
  /-- `sc.state'.pc` matches the shifted kept loop index -/
  pc'Eq :
    sc.state'.pc =
      (preOf sc.hc.code sc.hc.plan).length + (hoistedOf sc.hc.code sc.hc.plan).length +
        keptBefore sc.hc.plan.mask (sc.state.pc - (preOf sc.hc.code sc.hc.plan).length)
  /-- every hoisted instruction holds in `sc.state'` -/
  hoisted : ∀ h ∈ hoistedOf sc.hc.code sc.hc.plan, HoistedHolds sc.setting sc.state'.vals h
  /-- `instr` is marked `false` as hoisted in `plan.mask` -/
  isHoisted : sc.hc.plan.mask[sc.state.pc - (preOf sc.hc.code sc.hc.plan).length]? = some false

/-- A hoisted pure instruction inside the loop takes zero steps in `code'` while preserving
`SimState`. -/
private theorem step_sim_hoisted (sc : SimStepCtx width) {instr : Instr Nat}
    (ok : HoistedStepOk sc instr) : ∃ steps0 config', SimStepOut sc steps0 config' := by
  have hIn := ok.inLoop
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at sc.hc.chk.liveValid ok.atOld
  let i := sc.state.pc - (preOf sc.hc.code sc.hc.plan).length
  have hiLen : i < (loopOf sc.hc.code sc.hc.plan).length := by omega
  have hiLoop : (loopOf sc.hc.code sc.hc.plan)[i]? = some instr := by
    rw [← code_get_loop sc.hc hiLen,
      show (preOf sc.hc.code sc.hc.plan).length + i = sc.state.pc by omega, ok.atOld]
  have hmemHoist : instr ∈ hoistedOf sc.hc.code sc.hc.plan :=
    filterMask_get_false ⟨loopOf sc.hc.code sc.hc.plan, sc.hc.plan.mask, sc.hc.chk.maskLen⟩ hiLoop
      ok.isHoisted
  obtain ⟨dst, hdst⟩ :=
    Option.isSome_iff_exists.mp (checkHoistedSeq_dsts sc.hc.chk.hoistedOk instr hmemHoist)
  obtain ⟨d', hd', hHoldVal⟩ := ok.hoisted instr hmemHoist
  rw [hdst] at hd'
  cases hd'
  have hLastNe : i + 1 < (loopOf sc.hc.code sc.hc.plan).length := by
    have hlast := sc.hc.chk.lastKept
    rw [List.getLast?_eq_getElem?, sc.hc.chk.maskLen] at hlast
    have hne : i ≠ (loopOf sc.hc.code sc.hc.plan).length - 1 := fun e => by
      rw [← e, ok.isHoisted] at hlast
      cases hlast
    omega
  have hstep := sc.stepped
  rw [Opt.step_pureDef sc.setting ok.atOld (dstOf_pureDef hdst)] at hstep
  have hCfgEq := Option.some.inj hstep
  have hvalEq : sc.state'.vals dst = Opt.pureDefVal sc.setting sc.state.vals instr :=
    hHoldVal.trans (Opt.pureDefVal_congr fun x hx => sc.sim.live x (huses x hx))
  have hsuccMem : sc.state.pc + 1 ∈ successors sc.hc.code sc.state.pc instr := by
    cases instr <;> cases hdst <;> simp [successors]
  refine ⟨0, .running sc.state', rfl, ?_⟩
  rw [← hCfgEq]
  refine ⟨sc.sim.mem, sc.sim.world, sc.sim.cost, sc.sim.calls, fun x hx => ?_, ?_⟩
  · rcases hsuccLive _ hsuccMem x hx with hd | hp
    · rw [dstOf_defs hdst, List.mem_singleton] at hd
      subst hd
      simp [setVal, hvalEq]
    · by_cases hxd : x = dst <;> simp [setVal, hxd, hvalEq, sc.sim.live x hp]
  · have hNextIn :
      (preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc + 1 ∧
        sc.state.pc + 1 <
          (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length := by
      omega
    dsimp only [State.next]
    simp only [hNextIn, and_self, ↓reduceIte]
    rw [ok.pc'Eq, show sc.state.pc + 1 - (preOf sc.hc.code sc.hc.plan).length = i + 1 by omega,
      keptBefore_succ_false ok.isHoisted]
    exact ⟨rfl, ok.hoisted⟩

/-- Relating `state1.pc` and `state1'.pc` after a kept-instruction step from inside the loop. -/
private theorem step_sim_kept_pc (sc : SimStepCtx width) {instr : Instr Nat}
    {state1 state1' : State Nat width}
    (hIn :
      (preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc ∧
        sc.state.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length)
    (hb : sc.hc.plan.mask[sc.state.pc - (preOf sc.hc.code sc.hc.plan).length]? = some true)
    (pcMode :
      Opt.PcStepMode id sc.hc.code sc.hc.code' sc.state.pc sc.state'.pc instr state1.pc
        state1'.pc) :
    if
        (preOf sc.hc.code sc.hc.plan).length ≤ state1.pc ∧
          state1.pc <
            (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length then
      state1'.pc =
        (preOf sc.hc.code sc.hc.plan).length + (hoistedOf sc.hc.code sc.hc.plan).length +
          keptBefore sc.hc.plan.mask (state1.pc - (preOf sc.hc.code sc.hc.plan).length)
    else state1'.pc = state1.pc := by
  have hpos := sc.sim.pos
  simp only [hIn, and_self, ↓reduceIte] at hpos
  have hpc' := hpos.1
  let i := sc.state.pc - (preOf sc.hc.code sc.hc.plan).length
  split
  · rename_i hIn1
    cases pcMode with
    | fallthrough hpc1 hpc1'
      _ =>
      rw [hpc1', hpc', hpc1,
        show sc.state.pc + 1 - (preOf sc.hc.code sc.hc.plan).length = i + 1 by omega,
        keptBefore_succ_true hb]
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      obtain ⟨j, lAt⟩ := findLabel_in_loop sc.hc hq hIn1
      have hcode'L := lAt.inCode'
      rw [hq'] at hcode'L
      rw [Option.some.inj hcode'L, lAt.qEq, Nat.add_sub_cancel_left]
  · rename_i hOut1
    cases pcMode with
    | fallthrough hpc1 hpc1'
      _ =>
      have hiEnd : i + 1 = (loopOf sc.hc.code sc.hc.plan).length := by omega
      have hkb := keptBefore_succ_true hb
      rw [hiEnd, keptBefore_len sc.hc.chk.maskLen] at hkb
      have hsum := code_len_parts sc.hc
      change (loop'Of sc.hc.code sc.hc.plan).length = _ at hkb
      rw [hpc1', hpc', hpc1]
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      rw [findLabel_out_loop sc.hc hq hOut1] at hq'
      exact (Option.some.inj hq').symm

/-- Helper for `step_sim` when `sc.state.pc` is inside the loop on a kept instruction. -/
private theorem step_sim_kept (sc : SimStepCtx width) {instr : Instr Nat}
    (hi : sc.hc.code[sc.state.pc]? = some instr)
    (hIn :
      (preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc ∧
        sc.state.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length)
    (hb : sc.hc.plan.mask[sc.state.pc - (preOf sc.hc.code sc.hc.plan).length]? = some true) :
    ∃ steps0 config', SimStepOut sc steps0 config' := by
  have hpos := sc.sim.pos
  simp only [hIn, and_self, ↓reduceIte] at hpos
  obtain ⟨hpc', hHoist⟩ := hpos
  let i := sc.state.pc - (preOf sc.hc.code sc.hc.plan).length
  have hiLoop : (loopOf sc.hc.code sc.hc.plan)[i]? = some instr := by
    rw [← code_get_loop sc.hc (by omega : i < (loopOf sc.hc.code sc.hc.plan).length),
      show (preOf sc.hc.code sc.hc.plan).length + i = sc.state.pc by omega, hi]
  have hjLoop' : (loop'Of sc.hc.code sc.hc.plan)[keptBefore sc.hc.plan.mask i]? = some instr :=
    filterMask_get_keptBefore ⟨loopOf sc.hc.code sc.hc.plan, sc.hc.plan.mask, sc.hc.chk.maskLen⟩
      hiLoop hb
  have hj : sc.hc.code'[sc.state'.pc]? = some instr := by
    rw [hpc', code'_get_loop' sc.hc (List.getElem?_eq_some_iff.mp hjLoop').1]
    exact hjLoop'
  have hm := step_match sc hi hj
  cases hC : sc.config with
  | returned out =>
    rw [hC] at hm
    exact
      ⟨1, .returned out, by
        rw [Opt.runSteps_one]
        exact hm, by rw [hC]⟩
  | running state1 =>
    rw [hC] at hm
    obtain ⟨state1', out⟩ := hm
    refine
      ⟨1, .running state1', by
        rw [Opt.runSteps_one]
        exact out.stepped, ?_⟩
    rw [hC]
    refine ⟨out.mem, out.world, out.cost, out.calls, out.vals_liveAt rfl, ?_⟩
    have hpcStep := step_sim_kept_pc sc hIn hb out.pcMode
    split
    · rename_i hIn1
      simp only [hIn1, and_self, ↓reduceIte] at hpcStep
      refine
        ⟨hpcStep,
          hoisted_preserves_of_remDefs sc.hc hHoist fun x hnx =>
            step_preserves_nondef
              ⟨sc.setting, sc.hc.code', sc.state', state1', instr, hj, out.stepped⟩
              (sc.hc.chk.noCallInLoop instr (List.mem_of_getElem? hjLoop')) fun hxd =>
              hnx (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? hjLoop', hxd⟩)⟩
    · rename_i hOut1
      simp only [hOut1, ↓reduceIte] at hpcStep
      exact hpcStep

/-- Evidence for an outside step that lands at the loop header and must run the hoisted prefix. All
fields are proofs. -/
private structure OutsideEnterOk (sc : SimStepCtx width) (instr : Instr Nat)
    (state1 state1' : State Nat width) : Prop where
  /-- the original step lands at the loop header `pre.length` -/
  atHeader : state1.pc = (preOf sc.hc.code sc.hc.plan).length
  /-- the target index lies inside the loop slice -/
  inLoop :
    (preOf sc.hc.code sc.hc.plan).length ≤ state1.pc ∧
      state1.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length
  /-- `sc.config` is `Config.running state1` -/
  cfgEq : sc.config = .running state1
  /-- the matching step in `code'` yields `state1'` -/
  matched :
    Opt.LiveRunOut (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr).toRel state1 state1'
  /-- live slots at `state1.pc` agree -/
  liveAgree : ∀ x ∈ liveAt sc.hc.plan.live state1.pc, state1'.vals x = state1.vals x
  /-- `state1'.pc` equals `state1.pc` -/
  pcEq : state1'.pc = state1.pc

/-- Helper for `step_sim_outside` when the step enters the loop header and executes the hoisted
prefix. -/
private theorem step_sim_outside_enter (sc : SimStepCtx width) {instr : Instr Nat}
    {state1 state1' : State Nat width} (ok : OutsideEnterOk sc instr state1 state1') :
    ∃ steps0 config', SimStepOut sc steps0 config' := by
  obtain ⟨state1'', hout⟩ := runHoisted sc.hc sc.setting state1' (by rw [ok.pcEq, ok.atHeader])
  refine
    ⟨1 + (hoistedOf sc.hc.code sc.hc.plan).length, .running state1'', by
      rw [runSteps_add, Opt.runSteps_one]
      have h1 : step sc.setting sc.hc.code' sc.state' = some (.running state1') :=
        ok.matched.stepped
      rw [h1]
      exact hout.ran, ?_⟩
  rw [ok.cfgEq]
  refine
    ⟨hout.mem.trans ok.matched.mem, hout.world.trans ok.matched.world,
      hout.cost.trans ok.matched.cost, hout.calls.trans ok.matched.calls, fun x hx => ?_, ?_⟩
  · have hxPre : x ∈ liveAt sc.hc.plan.live (preOf sc.hc.code sc.hc.plan).length := by
      rw [← ok.atHeader]
      exact hx
    exact (hout.live x hxPre).trans (ok.liveAgree x hx)
  · simp only [ok.inLoop, and_self, ↓reduceIte]
    rw [ok.atHeader, Nat.sub_self, keptBefore_zero, Nat.add_zero]
    exact ⟨by simpa [ok.pcEq, ok.atHeader] using hout.pc, hout.hoisted⟩

/-- Helper for `step_sim` when `sc.state.pc` is outside the loop slice. -/
private theorem step_sim_outside (sc : SimStepCtx width) {instr : Instr Nat}
    (hi : sc.hc.code[sc.state.pc]? = some instr)
    (hOut :
      ¬((preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc ∧
          sc.state.pc <
            (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length)) :
    ∃ steps0 config', SimStepOut sc steps0 config' := by
  have hpos := sc.sim.pos
  simp only [hOut, ↓reduceIte] at hpos
  have hj : sc.hc.code'[sc.state'.pc]? = some instr := by
    rw [hpos]
    rcases Nat.lt_or_ge sc.state.pc (preOf sc.hc.code sc.hc.plan).length with hlt | hge
    · rw [code_get_pre sc.hc hlt, hi]
    · rw [code_get_post sc.hc (by omega), hi]
  have hm := step_match sc hi hj
  cases hC : sc.config with
  | returned out =>
    rw [hC] at hm
    exact
      ⟨1, .returned out, by
        rw [Opt.runSteps_one]
        exact hm, by rw [hC]⟩
  | running state1 =>
    rw [hC] at hm
    obtain ⟨state1', out⟩ := hm
    have hsucc1 : state1.pc ∈ successors sc.hc.code sc.state.pc instr := out.succ
    have hLive := out.vals_liveAt rfl
    have hpcEq : state1'.pc = state1.pc := by
      cases out.pcMode with
      | fallthrough h1 h2 _ =>
        dsimp only [Opt.LiveIdCtx.toRel] at h1 h2
        rw [h2, hpos, h1]
      | jumped l hl hq hq' =>
        dsimp only [Opt.LiveIdCtx.toRel, id_eq] at hl hq hq'
        have hl' : jumpTarget instr = some l := by cases instr <;> exact hl
        rw [(outside_noEntryJump_target sc.hc ⟨⟨sc.hc.code, sc.state.pc, instr, hi⟩, rfl, hOut⟩ hl'
              hq).2] at hq'
        exact (Option.some.inj hq').symm
    by_cases hIn1 :
      (preOf sc.hc.code sc.hc.plan).length ≤ state1.pc ∧
        state1.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length
    · have hpre :=
        noEntryJump_succ sc.hc ⟨⟨sc.hc.code, sc.state.pc, instr, hi⟩, rfl, hOut⟩ hsucc1 hIn1
      exact step_sim_outside_enter sc ⟨hpre, hIn1, hC, out, hLive, hpcEq⟩
    · refine
        ⟨1, .running state1', by
          rw [Opt.runSteps_one]
          exact out.stepped, ?_⟩
      rw [hC]
      refine ⟨out.mem, out.world, out.cost, out.calls, hLive, ?_⟩
      simp only [hIn1, ↓reduceIte]
      exact hpcEq

/-- One step of `sc.hc.code` is matched by zero or more steps of `sc.hc.code'` preserving
`SimState`. -/
private theorem step_sim (sc : SimStepCtx width) :
    ∃ steps0 config', SimStepOut sc steps0 config' := by
  obtain ⟨instr, hi⟩ : ∃ instr, sc.hc.code[sc.state.pc]? = some instr := by
    cases hget : sc.hc.code[sc.state.pc]? with
    | none =>
      have h := sc.stepped
      rw [step_none sc.setting hget] at h
      cases h
    | some instr => exact ⟨instr, rfl⟩
  by_cases hIn :
    (preOf sc.hc.code sc.hc.plan).length ≤ sc.state.pc ∧
      sc.state.pc < (preOf sc.hc.code sc.hc.plan).length + (loopOf sc.hc.code sc.hc.plan).length
  · have hpos := sc.sim.pos
    simp only [hIn, and_self, ↓reduceIte] at hpos
    obtain ⟨hpc', hHoist⟩ := hpos
    have hiLen :
      sc.state.pc - (preOf sc.hc.code sc.hc.plan).length <
        (loopOf sc.hc.code sc.hc.plan).length := by
      omega
    have hiMask : sc.state.pc - (preOf sc.hc.code sc.hc.plan).length < sc.hc.plan.mask.length := by
      rw [sc.hc.chk.maskLen]
      exact hiLen
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hiMask)
    cases b with
    | false => exact step_sim_hoisted sc ⟨hi, hIn, hpc', hHoist, hb⟩
    | true => exact step_sim_kept sc hi hIn hb
  · exact step_sim_outside sc hi hIn

/-- CFG simulation bundle for a checked hoisting step `hc`. -/
private def hoistCfgSim (hc : HoistCtx) (setting : Setting Nat width) :
    Opt.CfgSim Nat Nat width where
  srcSetting := setting
  dstSetting := setting
  srcCode := hc.code
  dstCode := hc.code'
  Inv := SimState hc setting
  stepSim := fun state state' config sim hstep => by
    obtain ⟨steps0, config', out⟩ := step_sim ⟨hc, setting, state, state', config, sim, hstep⟩
    refine ⟨steps0, config', out.ran, ?_⟩
    have hm := out.matched
    cases config <;> cases config' <;> exact hm

/-- A step accepted by `LicmCheck.checkStep` preserves what a function returns. -/
public theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') : Opt.Keeps width fn (Opt.withCode fn code') := by
  let hc : HoistCtx := ⟨fn.code, plan, code', checkStep_ok ok⟩
  refine Opt.keeps_of_runSteps fun setting state steps out hpc0 hconfig => ?_
  by_cases hZero : (preOf fn.code plan).length = 0
  · obtain ⟨state1, hout⟩ := runHoisted hc setting state (hpc0.trans hZero.symm)
    have hneZero : 0 < (loopOf fn.code plan).length := by
      obtain ⟨_, h⟩ := hc.chk.headerLabel
      exact (List.getElem?_eq_some_iff.mp h).1
    have hsim : SimState hc setting state state1 :=
      ⟨hout.mem, hout.world, hout.cost, hout.calls, by simpa [hc, hpc0, hZero] using hout.live, by
        simp only [hc, hpc0, hZero, Nat.le_refl, Nat.zero_add, hneZero, and_self, ↓reduceIte,
          Nat.sub_self, keptBefore_zero, Nat.add_zero]
        exact ⟨by simpa [hpc0, hZero] using hout.pc, hout.hoisted⟩⟩
    obtain ⟨steps1, hrun1⟩ := (hoistCfgSim hc setting).runSteps_returned hsim hconfig
    exact
      ⟨(hoistedOf fn.code plan).length + steps1, by
        rw [runSteps_add, hout.ran, Option.bind_some]
        exact hrun1⟩
  · have hsim : SimState hc setting state state :=
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by
        simp only [hc,
          show
              ¬((preOf fn.code plan).length ≤ state.pc ∧
                  state.pc < (preOf fn.code plan).length + (loopOf fn.code plan).length)
              by omega,
          ↓reduceIte]⟩
    exact (hoistCfgSim hc setting).runSteps_returned hsim hconfig

end Soundness

/-! ## Preservation of `Ranked` -/

section Ranked

/-- Scaled rank function for the transformed code `pre ++ hoisted ++ loop' ++ post`. -/
private def scaledRank (P H L' : Nat) (mask : List Bool) (rank : Nat → Nat) (pc' : Nat) : Nat :=
  let S := H + 2
  if pc' < P then rank pc' * S + (H + 1)
  else
    if pc' < P + H then rank P * S + (H - (pc' - P))
    else if pc' < P + H + L' then rank (P + origIndex mask (pc' - (P + H))) * S else rank pc' * S

/-- Scaled rank on an index inside the prefix before the loop. -/
private theorem scaledRank_pre {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h : pc' < P) : scaledRank P H L' mask rank pc' = rank pc' * (H + 2) + (H + 1) := by
  simp [scaledRank, h]

/-- Scaled rank on an index inside the hoisted instructions before the kept loop body. -/
private theorem scaledRank_hoist {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h1 : P ≤ pc') (h2 : pc' < P + H) :
    scaledRank P H L' mask rank pc' = rank P * (H + 2) + (H - (pc' - P)) := by
  simp [scaledRank, show ¬pc' < P by omega, h2]

/-- Scaled rank on an index inside the kept loop body. -/
private theorem scaledRank_loop' {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h1 : P + H ≤ pc') (h2 : pc' < P + H + L') :
    scaledRank P H L' mask rank pc' = rank (P + origIndex mask (pc' - (P + H))) * (H + 2) := by
  simp [scaledRank, show ¬pc' < P by omega, show ¬pc' < P + H by omega, h2]

/-- Scaled rank on an index inside the suffix after the loop. -/
private theorem scaledRank_post {P H L' : Nat} {mask : List Bool} {rank : Nat → Nat} {pc' : Nat}
    (h : P + H + L' ≤ pc') : scaledRank P H L' mask rank pc' = rank pc' * (H + 2) := by
  simp [scaledRank, show ¬pc' < P by omega, show ¬pc' < P + H by omega,
    show ¬pc' < P + H + L' by omega]

/-- Every label inside the loop is kept by `plan.mask`. -/
private theorem mask_true_of_label (hc : HoistCtx) {j l : Nat}
    (hj : j < (loopOf hc.code hc.plan).length)
    (hlab : (loopOf hc.code hc.plan)[j]? = some (.label l)) : hc.plan.mask[j]? = some true := by
  have hjMask : j < hc.plan.mask.length := by
    rw [hc.chk.maskLen]
    exact hj
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hjMask)
  cases b
  · exact
      absurd
        (checkHoistedSeq_dsts hc.chk.hoistedOk _
          (filterMask_get_false ⟨loopOf hc.code hc.plan, hc.plan.mask, hc.chk.maskLen⟩ hlab hb))
        (by simp [dstOf])
  · exact hb

/-- The loop header at offset 0 is kept, so `origIndex plan.mask 0 = 0`. -/
private theorem mask_zero_true (hc : HoistCtx) :
    hc.plan.mask[0]? = some true ∧ origIndex hc.plan.mask 0 = 0 := by
  obtain ⟨l, hlab⟩ := hc.chk.headerLabel
  have hm := mask_true_of_label hc (List.getElem?_eq_some_iff.mp hlab).1 hlab
  cases hmask : hc.plan.mask with
  | nil => simp [hmask] at hm
  | cons b ks =>
    rw [hmask] at hm
    cases hm
    exact ⟨rfl, rfl⟩

/-- Hoisting context enriched with a `Ranked` witness on `hc.code` and derived loop boundary facts.
This is a mix: `hc`, `rank`, and `span` are data, while the remaining fields are proofs. -/
private structure RankedHoist where
  /-- checked hoisting context -/
  hc : HoistCtx
  /-- original ranking function -/
  rank : Nat → Nat
  /-- original rank upper bound -/
  span : Nat
  /-- `hc.code` is ranked by `rank` and `span` -/
  ranked : Ranked hc.code rank span
  /-- index `pre.length` is valid in `hc.code` -/
  codeP : (hc.code[(preOf hc.code hc.plan).length]?).isSome
  /-- offset 0 of `loop'` maps to offset 0 of `loop` -/
  zeroOrig : origIndex hc.plan.mask 0 = 0
  /-- the kept loop body is nonempty -/
  neL' : 0 < (loop'Of hc.code hc.plan).length
  /-- the last kept instruction is the last instruction of `loop` -/
  lastOrig :
    origIndex hc.plan.mask ((loop'Of hc.code hc.plan).length - 1) + 1 =
      (loopOf hc.code hc.plan).length

/-- Convenience projection for the scaled rank associated with `rh`. -/
private abbrev RankedHoist.sr (rh : RankedHoist) : Nat → Nat :=
  scaledRank (preOf rh.hc.code rh.hc.plan).length (hoistedOf rh.hc.code rh.hc.plan).length
    (loop'Of rh.hc.code rh.hc.plan).length rh.hc.plan.mask rh.rank

/-- A zero-charge control-flow edge in `rh.hc.code'` from `pc'` to `q'`. This is a mix: `pc'`,
`instr'`, and `q'` are data, while the remaining fields are proofs. -/
private structure RankEdge (rh : RankedHoist) where
  /-- source index in `code'` -/
  pc' : Nat
  /-- instruction at `pc'` in `code'` -/
  instr' : Instr Nat
  /-- successor index in `code'` -/
  q' : Nat
  /-- `instr'` sits at `pc'` in `code'` -/
  atPc' : rh.hc.code'[pc']? = some instr'
  /-- `instr'` has zero tick charge -/
  ch0 : instr'.charge = 0
  /-- `q'` is a successor of `instr'` at `pc'` -/
  succ : q' ∈ instr'.succs rh.hc.code' pc'
  /-- `q'` is a valid index in `code'` -/
  val' : (rh.hc.code'[q']?).isSome

/-- A contiguous interval `[a, b)` of hoisted loop instructions in `rh`. This is a mix: `a` and `b`
are data, while the remaining fields are proofs. -/
private structure RankGap (rh : RankedHoist) where
  /-- start index inside `loop` -/
  a : Nat
  /-- end index inside `loop` -/
  b : Nat
  /-- the interval is well-ordered -/
  le : a ≤ b
  /-- `b` lies within `loop` -/
  lt : b < (loopOf rh.hc.code rh.hc.plan).length
  /-- every index in `[a, b)` is marked hoisted in `plan.mask` -/
  gap : ∀ k, a ≤ k → k < b → rh.hc.plan.mask[k]? = some false

/-- Stepping across a contiguous gap of hoisted pure instructions never increases `rh.rank`. -/
private theorem rank_drop_chain (rh : RankedHoist) (g : RankGap rh) :
    rh.rank ((preOf rh.hc.code rh.hc.plan).length + g.b) ≤
      rh.rank ((preOf rh.hc.code rh.hc.plan).length + g.a) := by
  have hlt := g.lt
  have hgap := g.gap
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le g.le
  rw [hd] at hlt hgap ⊢
  clear hd
  revert hlt hgap
  induction d with
  | zero =>
    intro _ _
    exact Nat.le_refl _
  | succ d ih =>
    intro hgap hlt
    let P := (preOf rh.hc.code rh.hc.plan).length
    have hd1 : g.a + d < (loopOf rh.hc.code rh.hc.plan).length := by omega
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hDst :=
      checkHoistedSeq_dsts rh.hc.chk.hoistedOk ik
        (filterMask_get_false ⟨loopOf rh.hc.code rh.hc.plan, rh.hc.plan.mask, rh.hc.chk.maskLen⟩ hik
          (hgap (g.a + d) (by omega) (by omega)))
    have hsucc : P + (g.a + d) + 1 ∈ ik.succs rh.hc.code (P + (g.a + d)) := by
      rw [dstOf_isSome_succs hDst rh.hc.code (P + (g.a + d))]
      simp
    have hval : (rh.hc.code[P + (g.a + d) + 1]?).isSome := by
      rw [show P + (g.a + d) + 1 = P + (g.a + (d + 1)) by omega, code_get_loop rh.hc hlt]
      exact isSome_getElem?_iff.mpr hlt
    have hltStep :=
      rh.ranked.falls (P + (g.a + d)) ik (by rw [code_get_loop rh.hc hd1, hik])
        (dstOf_isSome_charge hDst) _ hsucc hval
    have hle := ih (fun k hk1 hk2 => hgap k hk1 (by omega)) (by omega)
    rw [show P + (g.a + (d + 1)) = P + (g.a + d) + 1 by omega]
    exact Nat.le_trans (Nat.le_of_lt hltStep) hle

/-- A successor edge that is not a non-`jmp` fallthrough must be a jump to a label. -/
private theorem succ_jump_of_not_fall {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {q : Nat} (hq : q ∈ instr.succs code pc) (hnf : ¬(q = pc + 1 ∧ ∀ l, instr ≠ .jmp l)) :
    ∃ l, jumpTarget instr = some l ∧ findLabel code l = some q := by
  cases instr <;> simp only [Instr.succs, Option.mem_toList, List.mem_cons, List.not_mem_nil] at hq
  case jmp l => exact ⟨l, rfl, hq⟩
  case jnz _ l | jcmp _ _ _ l =>
    rcases hq with rfl | hq
    · exact absurd ⟨rfl, fun _ h => by cases h⟩ hnf
    · exact ⟨l, rfl, hq⟩
  all_goals
    rcases hq with rfl | hfalse
    · exact absurd ⟨rfl, fun _ h => by cases h⟩ hnf
    · exact False.elim hfalse

/-- Fallthrough succession does not depend on the code list or index when `instr` is not `jmp`. -/
private theorem succ_fall_through {code code' : List (Instr Nat)} {pc pc' : Nat} {instr : Instr Nat}
    (h : pc' + 1 ∈ instr.succs code' pc') (hnotJmp : ∀ l, instr ≠ .jmp l) :
    pc + 1 ∈ instr.succs code pc := by
  cases instr with
  | jmp l => exact absurd rfl (hnotJmp l)
  | jnz
  | jcmp => simp [Instr.succs]
  | ret => simp [Instr.succs] at h
  | _ => simp [Instr.succs]

/-- A resolved `jumpTarget` belongs to `instr.succs`. -/
private theorem succs_of_jumpTarget {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    {l q : Nat} (hl : jumpTarget instr = some l) (hf : findLabel code l = some q) :
    q ∈ instr.succs code pc := by cases instr <;> cases hl <;> simp [Instr.succs, hf]

/-- Mapping a kept loop index `pc'` in `code'` back to its original index in `code`. -/
private theorem code_orig_of_loop' (hc : HoistCtx) {pc' : Nat} {instr' : Instr Nat}
    (hlo : (preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length ≤ pc')
    (hhi :
      pc' <
        (preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length +
          (loop'Of hc.code hc.plan).length)
    (hpc' : hc.code'[pc']? = some instr') :
    let j := pc' - ((preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length)
    j < (loop'Of hc.code hc.plan).length ∧
      origIndex hc.plan.mask j < (loopOf hc.code hc.plan).length ∧
      hc.code[(preOf hc.code hc.plan).length + origIndex hc.plan.mask j]? = some instr' := by
  let j := pc' - ((preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length)
  have hj : j < (loop'Of hc.code hc.plan).length := by omega
  have hlt := origIndex_lt hc.chk.maskLen hj
  obtain ⟨_, heq, _⟩ := origIndex_spec hc.chk.maskLen hj
  refine ⟨hj, hlt, ?_⟩
  rw [code_get_loop hc hlt, ← heq]
  change (loop'Of hc.code hc.plan)[j]? = some instr'
  rw [← code'_get_loop' hc hj,
    show (preOf hc.code hc.plan).length + (hoistedOf hc.code hc.plan).length + j = pc' by omega,
    hpc']

/-- A strict drop in `rh.rank` to an outside index `q` yields a strict drop in `rh.sr`. -/
private theorem scaledRank_lt_outside (rh : RankedHoist) {q p origP : Nat}
    (hq :
      q ≤ (preOf rh.hc.code rh.hc.plan).length ∨
        (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length +
            (loop'Of rh.hc.code rh.hc.plan).length ≤
          q)
    (hp : rh.rank origP * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) ≤ rh.sr p)
    (hlt : rh.rank q < rh.rank origP) : rh.sr q < rh.sr p := by
  let P := (preOf rh.hc.code rh.hc.plan).length
  let H := (hoistedOf rh.hc.code rh.hc.plan).length
  let L' := (loop'Of rh.hc.code rh.hc.plan).length
  have hneL' := rh.neL'
  have hqB : rh.sr q ≤ rh.rank q * (H + 2) + (H + 1) := by
    rcases hq with hq | hq
    · by_cases hlt' : q < P
      · rw [RankedHoist.sr, scaledRank_pre hlt']
        exact Nat.le_refl _
      · obtain rfl : q = P := by omega
        by_cases hH : 0 < H
        · rw [RankedHoist.sr, scaledRank_hoist (Nat.le_refl _) (by omega)]
          dsimp only [P, H]
          omega
        · rw [RankedHoist.sr, scaledRank_loop' (by omega) (by omega), show P - (P + H) = 0 by omega,
            rh.zeroOrig, Nat.add_zero]
          dsimp only [P, H]
          omega
    · rw [RankedHoist.sr, scaledRank_post hq]
      dsimp only [H]
      omega
  have hmul : (rh.rank q + 1) * (H + 2) ≤ rh.rank origP * (H + 2) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [H] at hqB hmul
  omega

/-- Source-index correspondence for a jump edge in `ranked_jump`. This is a mix: `origPc` is data,
while the remaining fields are proofs. -/
private structure JumpEdgeOk (rh : RankedHoist) (e : RankEdge rh) where
  /-- corresponding index in `rh.hc.code` -/
  origPc : Nat
  /-- `e.instr'` sits at `origPc` in `rh.hc.code` -/
  atOrig : rh.hc.code[origPc]? = some e.instr'
  /-- the edge excludes non-`jmp` fallthrough -/
  notFall : ¬(e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l)
  /-- either `origPc` is outside the loop or `rh.sr e.pc'` is exact at `origPc` -/
  srcSpec :
    ¬((preOf rh.hc.code rh.hc.plan).length ≤ origPc ∧
          origPc < (preOf rh.hc.code rh.hc.plan).length + (loopOf rh.hc.code rh.hc.plan).length) ∨
      rh.sr e.pc' = rh.rank origPc * ((hoistedOf rh.hc.code rh.hc.plan).length + 2)
  /-- `rh.sr e.pc'` is at least the scaled original rank at `origPc` -/
  lb : rh.rank origPc * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) ≤ rh.sr e.pc'

/-- Any zero-charge jump edge strictly decreases `rh.sr`. -/
private theorem ranked_jump (rh : RankedHoist) (e : RankEdge rh) (jok : JumpEdgeOk rh e) :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := code_len_parts rh.hc
  obtain ⟨l, hl, hfl'⟩ := succ_jump_of_not_fall e.succ jok.notFall
  cases findLabel_code'_split rh.hc hfl' with
  | inLoop jt hjtLt hqEq
    hfl =>
    have hltR :=
      rh.ranked.falls jok.origPc e.instr' jok.atOrig e.ch0
        ((preOf rh.hc.code rh.hc.plan).length + jt) (succs_of_jumpTarget (pc := jok.origPc) hl hfl)
        (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
    rcases jok.srcSpec with hOut | hSr
    · exact
        False.elim
          ((outside_noEntryJump_target rh.hc
                ⟨⟨rh.hc.code, jok.origPc, e.instr', jok.atOrig⟩, rfl, hOut⟩ hl hfl).1
            ⟨by omega, by omega⟩)
    · have hlabT : (loopOf rh.hc.code rh.hc.plan)[jt]? = some (.label l) := by
        rw [← code_get_loop rh.hc hjtLt]
        exact findLabel_get hfl
      have hmT := mask_true_of_label rh.hc hjtLt hlabT
      have hkbLt : keptBefore rh.hc.plan.mask jt < (loop'Of rh.hc.code rh.hc.plan).length :=
        (List.getElem?_eq_some_iff.mp
            (filterMask_get_keptBefore
              ⟨loopOf rh.hc.code rh.hc.plan, rh.hc.plan.mask, rh.hc.chk.maskLen⟩ hlabT hmT)).1
      rw [hqEq, hSr, RankedHoist.sr, scaledRank_loop' (by omega) (by omega),
        Nat.add_sub_cancel_left, origIndex_keptBefore hmT]
      exact Nat.mul_lt_mul_of_pos_right hltR (by omega)
  | outside hqDom
    hfl =>
    have hltR :=
      rh.ranked.falls jok.origPc e.instr' jok.atOrig e.ch0 e.q'
        (succs_of_jumpTarget (pc := jok.origPc) hl hfl)
        (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
    exact scaledRank_lt_outside rh (by omega) jok.lb hltR

/-- Any zero-charge edge starting outside the hoisted and kept loop slices strictly decreases
`rh.sr`. -/
private theorem ranked_outside (rh : RankedHoist) (e : RankEdge rh)
    (hOut :
      e.pc' < (preOf rh.hc.code rh.hc.plan).length ∨
        (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length +
            (loop'Of rh.hc.code rh.hc.plan).length ≤
          e.pc') :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := code_len_parts rh.hc
  have hpc : rh.hc.code[e.pc']? = some e.instr' := by
    rcases hOut with h | h
    · rw [← code_get_pre rh.hc h, e.atPc']
    · rw [← code_get_post rh.hc (by omega), e.atPc']
  have hlb : rh.rank e.pc' * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) ≤ rh.sr e.pc' := by
    rcases hOut with h | h
    · rw [RankedHoist.sr, scaledRank_pre h]
      omega
    · rw [RankedHoist.sr, scaledRank_post h]
      exact Nat.le_refl _
  by_cases hfall : e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l
  · obtain ⟨hqEq, hnj⟩ := hfall
    rw [hqEq]
    have hNextOut :
      e.pc' + 1 ≤ (preOf rh.hc.code rh.hc.plan).length ∨
        (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length +
            (loop'Of rh.hc.code rh.hc.plan).length ≤
          e.pc' + 1 := by
      rcases hOut with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hval : (rh.hc.code[e.pc' + 1]?).isSome := by
      have hval' : (rh.hc.code'[e.pc' + 1]?).isSome := by
        rw [← hqEq]
        exact e.val'
      rcases hNextOut with hle | hge
      · rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · rw [← code_get_pre rh.hc hlt]
          exact hval'
        · rw [heq]
          exact rh.codeP
      · rw [← code_get_post rh.hc (by omega)]
        exact hval'
    have hSucc : e.pc' + 1 ∈ e.instr'.succs rh.hc.code' e.pc' := by
      rw [← hqEq]
      exact e.succ
    exact
      scaledRank_lt_outside rh hNextOut hlb
        (rh.ranked.falls e.pc' e.instr' hpc e.ch0 (e.pc' + 1) (succ_fall_through hSucc hnj) hval)
  · exact ranked_jump rh e ⟨e.pc', hpc, hfall, .inl (by rcases hOut with h | h <;> omega), hlb⟩

/-- Any zero-charge edge starting inside the kept loop body strictly decreases `rh.sr`. -/
private theorem ranked_loop' (rh : RankedHoist) (e : RankEdge rh)
    (hlo : (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length ≤ e.pc')
    (hhi :
      e.pc' <
        (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length +
          (loop'Of rh.hc.code rh.hc.plan).length) :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := code_len_parts rh.hc
  let P := (preOf rh.hc.code rh.hc.plan).length
  let H := (hoistedOf rh.hc.code rh.hc.plan).length
  let L := (loopOf rh.hc.code rh.hc.plan).length
  let L' := (loop'Of rh.hc.code rh.hc.plan).length
  let j := e.pc' - (P + H)
  let i := origIndex rh.hc.plan.mask j
  obtain ⟨hj, _, hpc⟩ := code_orig_of_loop' rh.hc hlo hhi e.atPc'
  have hsr : rh.sr e.pc' = rh.rank (P + i) * (H + 2) := scaledRank_loop' hlo hhi
  by_cases hfall : e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l
  · obtain ⟨hqEq, hnj⟩ := hfall
    have hSucc' : e.pc' + 1 ∈ e.instr'.succs rh.hc.code' e.pc' := by
      rw [← hqEq]
      exact e.succ
    have hsucc : P + i + 1 ∈ e.instr'.succs rh.hc.code (P + i) := succ_fall_through hSucc' hnj
    rw [hqEq, hsr]
    rcases Nat.lt_or_ge (j + 1) L' with hj1 | hj1
    · have hlt1 := origIndex_lt rh.hc.chk.maskLen hj1
      have hval1 : (rh.hc.code[P + i + 1]?).isSome := by
        have := origIndex_lt_succ (mask := rh.hc.plan.mask) j
        rw [show P + i + 1 = P + (i + 1) by omega, code_get_loop rh.hc (by omega)]
        exact isSome_getElem?_iff.mpr (by omega)
      have hltR1 := rh.ranked.falls (P + i) e.instr' hpc e.ch0 (P + i + 1) hsucc hval1
      have hchain :=
        rank_drop_chain rh
          ⟨i + 1, origIndex rh.hc.plan.mask (j + 1), by
            have := origIndex_lt_succ (mask := rh.hc.plan.mask) j
            omega, hlt1, fun k hk1 hk2 => origIndex_gap_false (by omega) hk2⟩
      rw [show P + (i + 1) = P + i + 1 by omega] at hchain
      rw [RankedHoist.sr, scaledRank_loop' (by omega) (by omega),
        show e.pc' + 1 - (P + H) = j + 1 by omega]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hchain hltR1) (by omega)
    · have hiEnd : i + 1 = L := by
        rw [show i = origIndex rh.hc.plan.mask j from rfl, show j = L' - 1 by omega]
        exact rh.lastOrig
      have hqPost : e.pc' + 1 = P + L := by omega
      have hvalPost : (rh.hc.code[P + L]?).isSome := by
        rw [← code_get_post rh.hc (by omega), ← hqPost, ← hqEq]
        exact e.val'
      rw [show P + i + 1 = P + L by omega] at hsucc
      rw [hqPost, RankedHoist.sr, scaledRank_post (by omega)]
      exact
        Nat.mul_lt_mul_of_pos_right
          (rh.ranked.falls (P + i) e.instr' hpc e.ch0 (P + L) hsucc hvalPost) (by omega)
  · exact
      ranked_jump rh e
        ⟨P + i, hpc, hfall, .inr hsr, by
          rw [hsr]
          exact Nat.le_refl _⟩

/-- Every valid instruction in `rh.hc.code'` has scaled rank strictly below
`rh.span * ((hoistedOf rh.hc.code rh.hc.plan).length + 2)`. -/
private theorem checkStep_ranked_below (rh : RankedHoist) (pc' : Nat) (instr' : Instr Nat)
    (hpc' : rh.hc.code'[pc']? = some instr') :
    rh.sr pc' < rh.span * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) := by
  have mulLt :
    ∀ r,
      r < rh.span →
        r * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) +
            ((hoistedOf rh.hc.code rh.hc.plan).length + 1) <
          rh.span * ((hoistedOf rh.hc.code rh.hc.plan).length + 2) :=
    fun r hr => by
    have hm := Nat.mul_le_mul_right ((hoistedOf rh.hc.code rh.hc.plan).length + 2) hr
    rw [Nat.succ_mul] at hm
    omega
  by_cases hp1 : pc' < (preOf rh.hc.code rh.hc.plan).length
  · rw [RankedHoist.sr, scaledRank_pre hp1]
    exact mulLt _ (rh.ranked.below pc' instr' (by rw [← code_get_pre rh.hc hp1, hpc']))
  · by_cases hp2 :
      pc' < (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length
    · rw [RankedHoist.sr, scaledRank_hoist (by omega) hp2]
      obtain ⟨iP, hiP⟩ := Option.isSome_iff_exists.mp rh.codeP
      have := mulLt _ (rh.ranked.below _ iP hiP)
      omega
    · by_cases hp3 :
        pc' <
          (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length +
            (loop'Of rh.hc.code rh.hc.plan).length
      · rw [RankedHoist.sr, scaledRank_loop' (by omega) hp3]
        obtain ⟨_, _, hcOrig⟩ := code_orig_of_loop' rh.hc (by omega) hp3 hpc'
        exact Nat.mul_lt_mul_of_pos_right (rh.ranked.below _ _ hcOrig) (by omega)
      · rw [RankedHoist.sr, scaledRank_post (by omega)]
        have hsum := code_len_parts rh.hc
        exact
          Nat.mul_lt_mul_of_pos_right
            (rh.ranked.below pc' instr' (by rw [← code_get_post rh.hc (by omega), hpc'])) (by omega)

/-- Any zero-charge edge starting inside the hoisted prefix strictly decreases `rh.sr`. -/
private theorem ranked_hoisted (rh : RankedHoist) (e : RankEdge rh)
    (hlo : (preOf rh.hc.code rh.hc.plan).length ≤ e.pc')
    (hhi :
      e.pc' < (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length) :
    rh.sr e.q' < rh.sr e.pc' := by
  have hmem : e.instr' ∈ hoistedOf rh.hc.code rh.hc.plan := by
    have hget :=
      code'_get_hoisted rh.hc
        (show
          e.pc' - (preOf rh.hc.code rh.hc.plan).length < (hoistedOf rh.hc.code rh.hc.plan).length by
          omega)
    rw [show
        (preOf rh.hc.code rh.hc.plan).length + (e.pc' - (preOf rh.hc.code rh.hc.plan).length) =
          e.pc'
        by omega,
      e.atPc'] at hget
    exact List.mem_of_getElem? hget.symm
  have hq' := e.succ
  rw [dstOf_isSome_succs (checkHoistedSeq_dsts rh.hc.chk.hoistedOk e.instr' hmem) rh.hc.code' e.pc',
    List.mem_singleton] at hq'
  rw [hq', RankedHoist.sr, scaledRank_hoist hlo hhi]
  by_cases hnext :
    e.pc' + 1 < (preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length
  · rw [scaledRank_hoist (by omega) hnext]
    omega
  · have hneL' := rh.neL'
    rw [scaledRank_loop' (by omega) (by omega),
      show
        e.pc' + 1 -
            ((preOf rh.hc.code rh.hc.plan).length + (hoistedOf rh.hc.code rh.hc.plan).length) =
          0
        by omega,
      rh.zeroOrig, Nat.add_zero]
    omega

/-- A step accepted by `LicmCheck.checkStep` preserves `Lin.Ranked`. -/
public theorem checkStep_ranked {code code' : List (Instr Nat)} {plan : LoopPlan}
    (ok : checkStep code plan = .ok code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) : ∃ rank' span', Ranked code' rank' span' := by
  let hc : HoistCtx := ⟨code, plan, code', checkStep_ok ok⟩
  have hneL : 0 < (loopOf code plan).length := by
    obtain ⟨_, h⟩ := hc.chk.headerLabel
    exact (List.getElem?_eq_some_iff.mp h).1
  have hcodeP : (code[(preOf code plan).length]?).isSome := by
    rw [show (preOf code plan).length = (preOf code plan).length + 0 by simp, code_get_loop hc hneL]
    exact isSome_getElem?_iff.mpr hneL
  obtain ⟨hneL', hlastOrig⟩ := origIndex_last hc.chk.maskLen hc.chk.lastKept
  change 0 < (loop'Of code plan).length at hneL'
  obtain ⟨_, hzeroOrig⟩ := mask_zero_true hc
  let rh : RankedHoist := ⟨hc, rank, span, ranked, hcodeP, hzeroOrig, hneL', hlastOrig⟩
  refine
    ⟨rh.sr, span * ((hoistedOf code plan).length + 2), checkStep_ranked_below rh,
      fun pc' instr' hpc' hch0 q' hq' hval' => ?_⟩
  let e : RankEdge rh := ⟨pc', instr', q', hpc', hch0, hq', hval'⟩
  by_cases hp1 : pc' < (preOf code plan).length
  · exact ranked_outside rh e (.inl hp1)
  · by_cases hp2 : pc' < (preOf code plan).length + (hoistedOf code plan).length
    · refine ranked_hoisted rh e ?_ hp2
      dsimp only [rh, hc, e]
      omega
    · by_cases hp3 :
        pc' < (preOf code plan).length + (hoistedOf code plan).length + (loop'Of code plan).length
      · refine ranked_loop' rh e ?_ hp3
        dsimp only [rh, hc, e]
        omega
      · refine ranked_outside rh e (.inr ?_)
        dsimp only [rh, hc, e]
        omega

end Ranked

end Millipede.Backend.LicmSound

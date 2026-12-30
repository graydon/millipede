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

The layout `HoistCtx.layout` instantiates `Opt.CodeSlice.RegionLayout` with `pre`, `loop`,
`hoisted ++ loop'`, and `post`, delegating slice indexing and three-region label relocation to
`CodeSlice`. The simulation `SimState` tracks states of the original and hoisted code: outside the
loop the two codes run in lockstep at equal indices, entering the loop runs the hoisted prefix to
establish `HoistedHolds` while keeping all slots live at the header unchanged, and inside the loop
kept instructions run in lockstep while deleted pure instructions correspond to zero steps because
their results already hold in the target state.
-/

namespace Millipede.Backend.LicmSound

open Millipede.Lin Millipede.Backend Millipede.Backend.LicmCheck
open Millipede.Backend.Opt.CodeSlice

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

/-- Prefix of `hc.code` before the loop. -/
private abbrev HoistCtx.pre (hc : HoistCtx) : List (Instr Nat) :=
  preOf hc.code hc.plan

/-- Original loop slice of `hc.code`. -/
private abbrev HoistCtx.loop (hc : HoistCtx) : List (Instr Nat) :=
  loopOf hc.code hc.plan

/-- Pure instructions hoisted before the loop header. -/
private abbrev HoistCtx.hoisted (hc : HoistCtx) : List (Instr Nat) :=
  hoistedOf hc.code hc.plan

/-- Instructions kept inside the loop body. -/
private abbrev HoistCtx.loop' (hc : HoistCtx) : List (Instr Nat) :=
  loop'Of hc.code hc.plan

/-- Suffix of `hc.code` after the loop. -/
private abbrev HoistCtx.post (hc : HoistCtx) : List (Instr Nat) :=
  postOf hc.code hc.plan

/-- Three-region code layout for `hc`, replacing `hc.loop` with `hc.hoisted ++ hc.loop'`. -/
private abbrev HoistCtx.layout (hc : HoistCtx) : RegionLayout :=
  ⟨hc.pre, hc.loop, hc.hoisted ++ hc.loop', hc.post⟩

/-- Whether index `pc` lies inside `[hc.pre.length, hc.pre.length + hc.loop.length)`. -/
private abbrev HoistCtx.inLoop (hc : HoistCtx) (pc : Nat) : Prop :=
  hc.pre.length ≤ pc ∧ pc < hc.pre.length + hc.loop.length

/-- Relocated loop offset inside `hc.hoisted ++ hc.loop'` corresponding to original offset `j`. -/
private abbrev HoistCtx.reloc (hc : HoistCtx) (j : Nat) : Nat :=
  hc.hoisted.length + keptBefore hc.plan.mask j

/-! ## Length, ticks, indexing, and three-region label relocation -/

/-- `hc.layout.oldCode` equals `hc.code`. -/
private theorem HoistCtx.oldCode_eq (hc : HoistCtx) : hc.layout.oldCode = hc.code :=
  hc.chk.codeEq.symm

/-- `hc.layout.newCode` equals `hc.code'`. -/
private theorem HoistCtx.newCode_eq (hc : HoistCtx) : hc.layout.newCode = hc.code' := by
  simpa [RegionLayout.newCode, List.append_assoc] using hc.chk.code'Eq.symm

/-- The lengths of the hoisted and kept slices sum to the loop slice length. -/
private theorem HoistCtx.midLen_eq (hc : HoistCtx) :
    hc.layout.mid'.length = hc.layout.mid.length := by
  simpa [hoistedOf, loop'Of, List.length_append] using
    filterMask_length hc.loop hc.plan.mask hc.chk.maskLen

/-- A step accepted by `LicmCheck.checkStep` preserves code length. -/
public theorem checkStep_length {code : List (Instr Nat)} {plan : LoopPlan}
    {code' : List (Instr Nat)} (ok : checkStep code plan = .ok code') :
    code'.length = code.length := by
  let hc : HoistCtx := ⟨code, plan, code', checkStep_ok ok⟩
  have h1 := congrArg List.length hc.oldCode_eq
  have h2 := congrArg List.length hc.newCode_eq
  have h3 := hc.midLen_eq
  simp only [RegionLayout.oldCode, RegionLayout.newCode, List.length_append, hc] at h1 h2 h3
  omega

/-- Dropping only pure hoistable instructions preserves `Opt.ticksOf`. -/
private theorem ticksOf_filterMask_true :
    ∀ (xs : List (Instr Nat)) (mask : List Bool),
      mask.length = xs.length →
        (∀ i ∈ filterMask false xs mask, (dstOf i).isSome) →
        Opt.ticksOf (filterMask true xs mask) = Opt.ticksOf xs
  | [], [], _, _ => rfl
  | x :: xs, false :: ks, hlen, hPure => by
    simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at hPure ⊢
    have hnon : ∀ n, x ≠ .tick n := fun _ eq => by
      have h := hPure x (.head _)
      simp [eq, Opt.pureDefOf] at h
    rw [ticksOf_cons_nonTick hnon,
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
      simp [eq, Opt.pureDefOf] at h
  simp only [ticksOf_append] at h1 h2
  rw [h2, h1, hnil, List.append_nil]
  simpa [loop'Of] using ticksOf_filterMask_true (loopOf code plan) plan.mask chk.maskLen hpure

/-- `code'` matches `code` at every index in `pre`. -/
private theorem HoistCtx.get_pre (hc : HoistCtx) {pc : Nat} (hpc : pc < hc.pre.length) :
    hc.code'[pc]? = hc.code[pc]? := by
  rw [← hc.oldCode_eq, ← hc.newCode_eq]
  exact hc.layout.get_pre_eq hpc

/-- `code'` matches `code` at every index in `post`. -/
private theorem HoistCtx.get_post (hc : HoistCtx) {pc : Nat}
    (hpc : hc.pre.length + hc.loop.length ≤ pc) : hc.code'[pc]? = hc.code[pc]? := by
  rw [← hc.oldCode_eq, ← hc.newCode_eq]
  exact hc.layout.get_post_sameLen hc.midLen_eq hpc

/-- Indexing into the hoisted prefix of `code'` retrieves the `k`-th hoisted instruction. -/
private theorem HoistCtx.get_hoisted (hc : HoistCtx) {k : Nat} (hk : k < hc.hoisted.length) :
    hc.code'[hc.pre.length + k]? = hc.hoisted[k]? := by
  have hlt : k < hc.layout.mid'.length := by
    simp only [List.length_append]
    omega
  rw [← hc.newCode_eq, hc.layout.get_mid' hlt]
  exact List.getElem?_append_left hk

/-- Indexing into the loop slice of `code` retrieves the `i`-th loop instruction. -/
private theorem HoistCtx.get_loop (hc : HoistCtx) {i : Nat} (hi : i < hc.loop.length) :
    hc.code[hc.pre.length + i]? = hc.loop[i]? := by
  rw [← hc.oldCode_eq]
  exact hc.layout.get_mid hi

/-- Indexing into the kept loop body of `code'` retrieves the `j`-th kept instruction. -/
private theorem HoistCtx.get_loop' (hc : HoistCtx) {j : Nat} (hj : j < hc.loop'.length) :
    hc.code'[hc.pre.length + hc.hoisted.length + j]? = hc.loop'[j]? := by
  have hlt : hc.hoisted.length + j < hc.layout.mid'.length := by
    simp only [List.length_append]
    omega
  rw [← hc.newCode_eq, Nat.add_assoc, hc.layout.get_mid' hlt]
  simpa using List.getElem?_append_right (Nat.le_add_right hc.hoisted.length j)

/-- Every hoisted instruction defines no label. -/
private theorem HoistCtx.hoisted_noLabel (hc : HoistCtx) : ∀ i ∈ hc.hoisted, labelOf i = none :=
  fun i hi => dstOf_isSome_labelOf (checkHoistedSeq_dsts hc.chk.hoistedOk i hi)

/-- Label lookup in `hc.hoisted ++ hc.loop'` shifts every loop label by `hc.reloc`. -/
private theorem HoistCtx.midLabel_reloc (hc : HoistCtx) (l : Nat) :
    findLabel hc.layout.mid' l = (findLabel hc.layout.mid l).map hc.reloc := by
  rw [findLabel_append, findLabel_none_of_noLabel hc.hoisted_noLabel l]
  cases hLoop : findLabel hc.loop l with
  | none => simp [loop'Of, findLabel_none_filterMask_true hc.chk.maskLen hc.hoisted_noLabel hLoop]
  | some j => simp [loop'Of, findLabel_filterMask_true hc.chk.maskLen hc.hoisted_noLabel hLoop]

/-- Three-region classification of label `l` in `hc.code` and `hc.code'`. -/
private theorem HoistCtx.findLabel_cases (hc : HoistCtx) (l : Nat) :
    RegionLabelLoc hc.layout hc.reloc l :=
  hc.layout.findLabel_cases hc.midLabel_reloc l

/-- A label resolved outside the loop in `code` keeps the same index in `code'`. -/
private theorem HoistCtx.findLabel_out_loop (hc : HoistCtx) {l q : Nat}
    (hq : findLabel hc.code l = some q) (hOut : ¬hc.inLoop q) : findLabel hc.code' l = some q := by
  have hlen := hc.midLen_eq
  rw [← hc.oldCode_eq] at hq
  rw [← hc.newCode_eq]
  cases hc.findLabel_cases l with
  | inPre _ _ h1 h2 => simpa [Option.some.inj (hq.symm.trans h1)] using h2
  | inPost _ h1 h2 => simpa [Option.some.inj (hq.symm.trans h1), hlen] using h2
  | inMid _ hj h1 _ =>
    cases hq.symm.trans h1
    exact absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩ hOut
  | absent h1 _ => exact nomatch hq.symm.trans h1

/-- Every label found in `code` is also found in `code'`. -/
private theorem HoistCtx.findLabel_exists (hc : HoistCtx) {l q : Nat}
    (hq : findLabel hc.code l = some q) : ∃ q', findLabel hc.code' l = some q' := by
  rw [← hc.oldCode_eq] at hq
  rw [← hc.newCode_eq]
  cases hc.findLabel_cases l with
  | inPre _ _ _ h2
  | inMid _ _ _ h2
  | inPost _ _ h2 => exact ⟨_, h2⟩
  | absent h1 _ => exact nomatch hq.symm.trans h1

/-- Any jump from outside the loop cannot target a label inside the loop and resolves identically
in `code'`. -/
private theorem HoistCtx.outside_noEntryJump_target (hc : HoistCtx) {pc l q : Nat}
    {instr : Instr Nat} (hOut : hc.code[pc]? = some instr ∧ ¬hc.inLoop pc)
    (hl : jumpTarget instr = some l) (hq : findLabel hc.code l = some q) :
    ¬hc.inLoop q ∧ findLabel hc.code' l = some q := by
  have hno :=
    hc.chk.noEntryJump instr
      (hc.layout.mem_outer_of_outside (by simpa [hc.oldCode_eq] using hOut.1) hOut.2)
  simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotIn : ¬hc.inLoop q := fun hInq => by
    have hq' : findLabel hc.layout.oldCode l = some q := by rwa [hc.oldCode_eq]
    cases hc.findLabel_cases l with
    | inPre _ hp h1 _ =>
      cases hq'.symm.trans h1
      dsimp only at hp
      omega
    | inPost _ h1 _ =>
      cases hq'.symm.trans h1
      dsimp only at hInq
      omega
    | absent h1 _ => exact nomatch hq'.symm.trans h1
    | inMid j hj h1
      _ =>
      have hlab : hc.loop[j]? = some (.label l) := by
        rw [← hc.get_loop hj, ← hc.oldCode_eq]
        exact findLabel_get h1
      exact
        Bool.false_ne_true
          (hno.symm.trans
            (List.contains_iff_mem.mpr
              (List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hlab, rfl⟩)))
  exact ⟨hnotIn, hc.findLabel_out_loop hq hnotIn⟩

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
        checkHoistedSeq rem l₁ d₁ xs = checkHoistedSeq rem l₂ d₂ xs
  | _, _, _, _, [], _ => rfl
  | l₁, d₁, l₂, d₂, instr :: rest, h => by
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
      simp only [checkHoistedSeq, hd, heq1, hb]
      congr 1
      exact
        checkHoistedSeq_congr fun u => by
          simp only [List.mem_cons, or_assoc]
          exact or_congr_right (h u)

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

/-- Running a validated sequence of hoisted instructions establishes `HoistedHolds` for every
instruction while preserving every slot in `liveHeader`. -/
private theorem runHoisted_aux {setting : Setting Nat width} {code' : List (Instr Nat)}
    {remDefs : List Nat} :
    ∀ (rest : List (Instr Nat)) (liveHeader : List Nat) (state : State Nat width),
      checkHoistedSeq remDefs liveHeader [] rest = true →
        (∀ k < rest.length, code'[state.pc + k]? = rest[k]?) →
        ∃ state1 : State Nat width, HoistedRunOut setting code' rest liveHeader state state1
  | [], _, state, _, _ =>
    ⟨state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | h :: rest, liveHeader, state, hok, hcode => by
    simp only [checkHoistedSeq] at hok
    cases hdst : dstOf h with
    | none => simp [hdst] at hok
    | some dst =>
      rw [hdst] at hok
      simp only [List.contains_nil, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true', Bool.false_or, List.all_eq_true, List.contains_iff_mem] at hok
      have hnotLive : dst ∉ liveHeader := by grind
      have huses : ∀ x ∈ usesOf h, x ∈ liveHeader := by grind
      have hrest : checkHoistedSeq remDefs (dst :: liveHeader) [] rest = true := by
        rw [←
          checkHoistedSeq_congr (l₁ := liveHeader) (d₁ := [dst]) (l₂ := dst :: liveHeader) (d₂ :=
            []) fun u => by simp only [List.mem_nil_iff, false_or, List.mem_cons, or_comm]]
        exact hok.2
      let state' : State Nat width :=
        { state with
          pc := state.pc + 1, vals := setVal state.vals dst (Opt.pureDefVal setting state.vals h) }
      have hstep : step setting code' state = some (.running state') :=
        Opt.step_pureDef setting (by simpa using hcode 0 (by simp)) hdst
      have hHolds : HoistedHolds setting state'.vals h :=
        ⟨dst, hdst, by
          have hc :=
            Opt.pureDefVal_congr (setting := setting) (instr := h) (vals := state.vals) (vals' :=
              state'.vals) fun x hx => by
              simp [state', setVal,
                show x ≠ dst from fun e => hnotLive (by simpa [e] using huses x hx)]
          simp [state', setVal, hc]⟩
      obtain ⟨state1, out⟩ :=
        runHoisted_aux rest (dst :: liveHeader) state' hrest fun k hk => by
          simpa [state', Nat.add_assoc, Nat.add_comm 1] using hcode (k + 1) (Nat.succ_lt_succ hk)
      refine
        ⟨state1, by simpa [List.length_cons, runSteps, hstep] using out.ran, by
          simpa [state', Nat.add_assoc, Nat.add_comm 1] using out.pc, out.mem, out.world, out.cost,
          out.calls, fun x hx => ?_, fun h0 hm => ?_⟩
      · rw [out.live x (.tail _ hx)]
        simp [state', setVal, show x ≠ dst from fun eq => hnotLive (by rwa [← eq])]
      · rcases List.mem_cons.mp hm with rfl | hm
        · refine hoistedHolds_congr (fun x hx => out.live x ?_) hHolds
          simp only [List.mem_append, dstOf_defs hdst, List.mem_singleton] at hx
          exact hx.elim (fun e => by simp [e]) fun hu => .tail _ (huses x hu)
        · exact out.hoisted h0 hm

/-- Entering the loop runs the hoisted prefix of `hc.code'` and establishes `HoistedRunOut`. -/
private theorem HoistCtx.runHoisted (hc : HoistCtx) (setting : Setting Nat width)
    (state : State Nat width) (hpc : state.pc = hc.pre.length) :
    ∃ state1 : State Nat width,
      HoistedRunOut setting hc.code' hc.hoisted (liveAt hc.plan.live hc.pre.length) state state1 :=
  runHoisted_aux hc.hoisted (liveAt hc.plan.live hc.pre.length) state
    (by simpa [hc.chk.preLen] using hc.chk.hoistedOk) fun k hk => by
    rw [hpc]
    exact hc.get_hoisted hk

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
    if hc.inLoop state.pc then
      state'.pc = hc.pre.length + hc.reloc (state.pc - hc.pre.length) ∧
        (∀ h ∈ hc.hoisted, HoistedHolds setting state'.vals h)
    else state'.pc = state.pc

/-- Any valuation update leaving all slots defined in `loop'` unchanged preserves `HoistedHolds` for
every hoisted instruction. -/
private theorem hoisted_preserves_of_remDefs {setting : Setting Nat width} (hc : HoistCtx)
    {vals vals' : Nat → Word width} (holds : ∀ h ∈ hc.hoisted, HoistedHolds setting vals h)
    (agree : ∀ x, x ∉ hc.loop'.flatMap defsOf → vals' x = vals x) :
    ∀ h ∈ hc.hoisted, HoistedHolds setting vals' h := by
  let rec walk :
    ∀ defined xs,
      checkHoistedSeq (hc.loop'.flatMap defsOf) (liveAt hc.plan.live hc.plan.headerPc) defined xs =
          true →
        ∀ h ∈ xs, ∀ x ∈ defsOf h ++ usesOf h, x ∉ hc.loop'.flatMap defsOf
    | _, [], _, _, hm => nomatch hm
    | defined, y :: ys, hok, h, hm => by
      cases hyd : dstOf y with
      | none => simp [checkHoistedSeq, hyd] at hok
      | some
        d =>
        simp only [checkHoistedSeq, hyd, Bool.and_eq_true, Bool.not_eq_true',
          List.all_eq_true] at hok
        rcases List.mem_cons.mp hm with rfl | hm
        · intro x hx hmem
          have hcm := List.contains_iff_mem.mpr hmem
          simp only [List.mem_append, dstOf_defs hyd, List.mem_singleton] at hx
          rcases hx with rfl | hx <;> grind
        · exact walk (d :: defined) ys hok.2 h hm
  exact fun h hm =>
    hoistedHolds_congr (fun x hx => agree x (walk [] hc.hoisted hc.chk.hoistedOk h hm x hx))
      (holds h hm)

/-- Any transition from outside the loop into the loop must enter at the loop header. -/
private theorem noEntryJump_succ (hc : HoistCtx) {pc q : Nat} {instr : Instr Nat}
    (hOut : hc.code[pc]? = some instr ∧ ¬hc.inLoop pc) (hq : q ∈ successors hc.code pc instr)
    (hIn : hc.inLoop q) : q = hc.pre.length := by
  have jumpAbsurd : ∀ l, jumpTarget instr = some l → findLabel hc.code l = some q → False :=
    fun l hl hf => (hc.outside_noEntryJump_target hOut hl hf).1 hIn
  have hNextEq : q = pc + 1 → q = hc.pre.length := fun _ => by
    have := hOut.2
    omega
  cases instr with
  | jmp l => exact absurd (by simpa [successors] using hq) (jumpAbsurd l rfl)
  | jnz _ l
  | jcmp _ _ _ l =>
    simp only [successors, List.mem_cons, Option.mem_toList] at hq
    exact hq.elim hNextEq fun h => absurd h (jumpAbsurd l rfl)
  | ret _ => simp [successors] at hq
  | _ => exact hNextEq (by simpa [successors] using hq)

/-- `Opt.LiveRelCtx` for matching one identical instruction in `hc.code` and `hc.code'`. -/
private abbrev matchLiveCtx (hc : HoistCtx) (setting : Setting Nat width)
    (state state' : State Nat width) (instr : Instr Nat) : Opt.LiveRelCtx Nat width :=
  Opt.LiveRelCtx.ofId id setting hc.code hc.code' state state' instr
    (fun x => x ∈ Opt.liveAfter hc.code hc.plan.live state.pc instr)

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

/-- Target-step match obligation matching `Opt.CfgSim.stepSim`. -/
private abbrev SimStepGoal {width : Nat} (sc : SimStepCtx width) : Prop :=
  ∃ steps0 config',
    runSteps sc.setting sc.hc.code' steps0 (.running sc.state') = some config' ∧
      Opt.ConfigRel (SimState sc.hc sc.setting) sc.config config'

/-- Executing the same instruction in `sc.hc.code` and `sc.hc.code'` from `SimState`-related
states yields `Opt.LiveKeptOut`. -/
private theorem SimStepCtx.step_match (sc : SimStepCtx width) {instr : Instr Nat}
    (atOld : sc.hc.code[sc.state.pc]? = some instr)
    (atNew : sc.hc.code'[sc.state'.pc]? = some instr) :
    Opt.LiveKeptOut (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr) sc.config := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at sc.hc.chk.liveValid atOld
  refine (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr).step_id ⟨rfl, rfl⟩ ?_ sc.stepped
  exact
    { mem := sc.sim.mem, world := sc.sim.world, cost := sc.sim.cost, calls := sc.sim.calls
      atOld := atOld, atNew := by simpa [matchLiveCtx] using atNew
      reads := fun x hx => sc.sim.live x (huses x hx)
      labels := fun _ _ _ hp => sc.hc.findLabel_exists hp
      closed := fun x hx => by
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
        exact (hsucc q hq x hxq).imp_right (sc.sim.live x) }

/-- A hoisted pure instruction inside the loop takes zero steps in `code'` while preserving
`SimState`. -/
private theorem step_sim_hoisted (sc : SimStepCtx width) {instr : Instr Nat}
    (atOld : sc.hc.code[sc.state.pc]? = some instr) (hIn : sc.hc.inLoop sc.state.pc)
    (isHoisted : sc.hc.plan.mask[sc.state.pc - sc.hc.pre.length]? = some false) :
    SimStepGoal sc := by
  have hpos := sc.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  obtain ⟨hpc', hHoist⟩ := hpos
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at sc.hc.chk.liveValid atOld
  let i := sc.state.pc - sc.hc.pre.length
  have hiLoop : sc.hc.loop[i]? = some instr := by
    rw [← sc.hc.get_loop (by omega), show sc.hc.pre.length + i = sc.state.pc by omega, atOld]
  have hmemHoist : instr ∈ sc.hc.hoisted := filterMask_get_false sc.hc.chk.maskLen hiLoop isHoisted
  obtain ⟨dst, hdst⟩ :=
    Option.isSome_iff_exists.mp (checkHoistedSeq_dsts sc.hc.chk.hoistedOk instr hmemHoist)
  obtain ⟨_, hd', hHoldVal⟩ := hHoist instr hmemHoist
  rw [hdst] at hd'
  cases hd'
  have hLastNe : i + 1 < sc.hc.loop.length := by
    have hlast := sc.hc.chk.lastKept
    rw [List.getLast?_eq_getElem?, sc.hc.chk.maskLen] at hlast
    have hne : i ≠ sc.hc.loop.length - 1 := fun e => by
      rw [← e, isHoisted] at hlast
      cases hlast
    omega
  have hstep := sc.stepped
  rw [Opt.step_pureDef sc.setting atOld hdst] at hstep
  have hvalEq : sc.state'.vals dst = Opt.pureDefVal sc.setting sc.state.vals instr :=
    hHoldVal.trans (Opt.pureDefVal_congr fun x hx => sc.sim.live x (huses x hx))
  have hsuccMem : sc.state.pc + 1 ∈ successors sc.hc.code sc.state.pc instr := by
    cases instr <;> cases hdst <;> simp [successors]
  refine ⟨0, .running sc.state', rfl, ?_⟩
  rw [← Option.some.inj hstep]
  refine ⟨sc.sim.mem, sc.sim.world, sc.sim.cost, sc.sim.calls, fun x hx => ?_, ?_⟩
  · rcases hsuccLive _ hsuccMem x hx with hd | hp
    · rw [dstOf_defs hdst, List.mem_singleton] at hd
      simp [hd, setVal, hvalEq]
    · by_cases hxd : x = dst <;> simp [setVal, hxd, hvalEq, sc.sim.live x hp]
  · have hNextIn : sc.hc.inLoop (sc.state.pc + 1) := by omega
    dsimp only [State.next]
    simp only [HoistCtx.inLoop, hNextIn.1, hNextIn.2, and_self, ↓reduceIte,
      HoistCtx.reloc] at hpc' ⊢
    rw [hpc', show sc.state.pc + 1 - sc.hc.pre.length = i + 1 by omega,
      keptBefore_succ_false isHoisted]
    exact ⟨rfl, hHoist⟩

/-- Relating `state1.pc` and `state1'.pc` after a kept-instruction step from inside the loop. -/
private theorem step_sim_kept_pc (sc : SimStepCtx width) {instr : Instr Nat}
    {state1 state1' : State Nat width} (hIn : sc.hc.inLoop sc.state.pc)
    (hb : sc.hc.plan.mask[sc.state.pc - sc.hc.pre.length]? = some true)
    (pcMode :
      Opt.PcStepMode id sc.hc.code sc.hc.code' sc.state.pc sc.state'.pc instr state1.pc
        state1'.pc) :
    if sc.hc.inLoop state1.pc then
      state1'.pc = sc.hc.pre.length + sc.hc.reloc (state1.pc - sc.hc.pre.length)
    else state1'.pc = state1.pc := by
  have hpos := sc.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  have hpc' := hpos.1
  let i := sc.state.pc - sc.hc.pre.length
  split
  · rename_i hIn1
    cases pcMode with
    | fallthrough hpc1 hpc1' _ =>
      dsimp only [HoistCtx.reloc] at hpc' ⊢
      rw [hpc1', hpc', hpc1, show sc.state.pc + 1 - sc.hc.pre.length = i + 1 by omega,
        keptBefore_succ_true hb]
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      rw [← sc.hc.oldCode_eq] at hq
      rw [← sc.hc.newCode_eq] at hq'
      cases sc.hc.findLabel_cases l with
      | inPre _ hp h1 _ =>
        have := Option.some.inj (hq.symm.trans h1)
        dsimp only at hp this
        omega
      | inPost _ h1 _ =>
        have := Option.some.inj (hq.symm.trans h1)
        dsimp only at this
        omega
      | absent h1 _ => exact nomatch hq.symm.trans h1
      | inMid j _ h1 h2 =>
        have hst1 := Option.some.inj (hq.symm.trans h1)
        have hst1' := Option.some.inj (hq'.symm.trans h2)
        dsimp only at hst1 hst1'
        rw [hst1, hst1', Nat.add_sub_cancel_left]
  · rename_i hOut1
    cases pcMode with
    | fallthrough hpc1 hpc1' _ =>
      have hkb := keptBefore_succ_true hb
      rw [show i + 1 = sc.hc.loop.length by omega, keptBefore_len sc.hc.chk.maskLen] at hkb
      have hsum := sc.hc.midLen_eq
      simp only [List.length_append, loop'Of] at hsum
      dsimp only [HoistCtx.reloc] at hpc'
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      rw [sc.hc.findLabel_out_loop hq hOut1] at hq'
      exact (Option.some.inj hq').symm

/-- Dispatch a matched instruction step (`sc.step_match`) on `sc.config`, handling `.returned`
directly and delegating `.running` to `hRun`. -/
private theorem SimStepCtx.match_dispatch (sc : SimStepCtx width) {instr : Instr Nat}
    (atOld : sc.hc.code[sc.state.pc]? = some instr)
    (atNew : sc.hc.code'[sc.state'.pc]? = some instr)
    (hRun :
      ∀ state1 state1',
        sc.config = .running state1 →
          Opt.LiveRunOut (matchLiveCtx sc.hc sc.setting sc.state sc.state' instr) state1 state1' →
          ∃ steps0 state1'',
            runSteps sc.setting sc.hc.code' steps0 (.running sc.state') = some (.running state1'') ∧
              SimState sc.hc sc.setting state1 state1'') :
    SimStepGoal sc := by
  have hm := sc.step_match atOld atNew
  cases hC : sc.config with
  | returned out =>
    rw [hC] at hm
    exact ⟨1, .returned out, (Opt.runSteps_one ..).trans hm, by simp [hC, Opt.ConfigRel]⟩
  | running state1 =>
    rw [hC] at hm
    obtain ⟨state1', out⟩ := hm
    obtain ⟨steps0, state1'', hOut⟩ := hRun state1 state1' hC out
    exact ⟨steps0, .running state1'', hOut.1, by simpa [hC, Opt.ConfigRel] using hOut.2⟩

/-- Helper for `step_sim` when `sc.state.pc` is inside the loop on a kept instruction. -/
private theorem step_sim_kept (sc : SimStepCtx width) {instr : Instr Nat}
    (hi : sc.hc.code[sc.state.pc]? = some instr) (hIn : sc.hc.inLoop sc.state.pc)
    (hb : sc.hc.plan.mask[sc.state.pc - sc.hc.pre.length]? = some true) : SimStepGoal sc := by
  have hpos := sc.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  obtain ⟨hpc', hHoist⟩ := hpos
  let i := sc.state.pc - sc.hc.pre.length
  have hiLoop : sc.hc.loop[i]? = some instr := by
    rw [← sc.hc.get_loop (by omega), show sc.hc.pre.length + i = sc.state.pc by omega, hi]
  have hjLoop' : sc.hc.loop'[keptBefore sc.hc.plan.mask i]? = some instr :=
    filterMask_get_keptBefore sc.hc.chk.maskLen hiLoop hb
  have hj : sc.hc.code'[sc.state'.pc]? = some instr := by
    rw [hpc', ← Nat.add_assoc, sc.hc.get_loop' (List.getElem?_eq_some_iff.mp hjLoop').1]
    exact hjLoop'
  refine
    sc.match_dispatch hi hj fun state1 state1' _ out =>
      ⟨1, state1', (Opt.runSteps_one ..).trans out.stepped,
        ⟨out.mem, out.world, out.cost, out.calls, out.vals_liveAt rfl, ?_⟩⟩
  have hpcStep := step_sim_kept_pc sc hIn hb out.pcMode
  split
  · rename_i hIn1
    simp only [HoistCtx.inLoop, hIn1.1, hIn1.2, and_self, ↓reduceIte] at hpcStep
    refine
      ⟨hpcStep,
        hoisted_preserves_of_remDefs sc.hc hHoist fun x hnx =>
          Opt.step_noncall_vals
            ⟨sc.setting, sc.hc.code', sc.state', state1', instr, hj, out.stepped⟩
            (fun sym args dsts cCall eq => by
              have hnc := sc.hc.chk.noCallInLoop instr (List.mem_of_getElem? hjLoop')
              dsimp only at eq
              rw [eq] at hnc
              cases hnc)
            fun hxd => hnx (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? hjLoop', hxd⟩)⟩
  · rename_i hOut1
    simp only [hOut1, ↓reduceIte] at hpcStep
    exact hpcStep

/-- Helper for `step_sim` when `sc.state.pc` is outside the loop slice. -/
private theorem step_sim_outside (sc : SimStepCtx width) {instr : Instr Nat}
    (hi : sc.hc.code[sc.state.pc]? = some instr) (hOut : ¬sc.hc.inLoop sc.state.pc) :
    SimStepGoal sc := by
  have hpos := sc.sim.pos
  simp only [hOut, ↓reduceIte] at hpos
  have hj : sc.hc.code'[sc.state'.pc]? = some instr := by
    rw [hpos]
    rcases Nat.lt_or_ge sc.state.pc sc.hc.pre.length with hlt | hge
    · rw [sc.hc.get_pre hlt, hi]
    · rw [sc.hc.get_post (by omega), hi]
  refine sc.match_dispatch hi hj fun state1 state1' _ out => ?_
  have hLive := out.vals_liveAt rfl
  have hpcEq : state1'.pc = state1.pc := by
    cases out.pcMode with
    | fallthrough h1 h2 _ => rw [h2, hpos, h1]
    | jumped l hl hq hq' =>
      dsimp only [id_eq] at hq'
      rw [(sc.hc.outside_noEntryJump_target ⟨hi, hOut⟩ hl hq).2] at hq'
      exact (Option.some.inj hq').symm
  by_cases hIn1 : sc.hc.inLoop state1.pc
  · have hpre := noEntryJump_succ sc.hc ⟨hi, hOut⟩ out.succ hIn1
    obtain ⟨state1'', hout⟩ := sc.hc.runHoisted sc.setting state1' (by rw [hpcEq, hpre])
    have hstep' : step sc.setting sc.hc.code' sc.state' = some (.running state1') := out.stepped
    refine
      ⟨1 + sc.hc.hoisted.length, state1'', by
        simpa [runSteps_add, Opt.runSteps_one, hstep'] using hout.ran,
        ⟨hout.mem.trans out.mem, hout.world.trans out.world, hout.cost.trans out.cost,
          hout.calls.trans out.calls, fun x hx =>
          (hout.live x (by rwa [← hpre])).trans (hLive x hx), ?_⟩⟩
    simp only [HoistCtx.inLoop, hIn1.1, hIn1.2, and_self, ↓reduceIte]
    simp only [HoistCtx.reloc, hpre, Nat.sub_self, keptBefore_zero, Nat.add_zero]
    exact ⟨by simpa [hpcEq, hpre] using hout.pc, hout.hoisted⟩
  · exact
      ⟨1, state1', (Opt.runSteps_one ..).trans out.stepped,
        ⟨out.mem, out.world, out.cost, out.calls, hLive, by simpa [hIn1] using hpcEq⟩⟩

/-- One step of `sc.hc.code` is matched by zero or more steps of `sc.hc.code'` preserving
`SimState`. -/
private theorem step_sim (sc : SimStepCtx width) : SimStepGoal sc := by
  obtain ⟨instr, hi⟩ : ∃ instr, sc.hc.code[sc.state.pc]? = some instr := by
    cases hget : sc.hc.code[sc.state.pc]? with
    | none =>
      have h := sc.stepped
      rw [step_none sc.setting hget] at h
      cases h
    | some instr => exact ⟨instr, rfl⟩
  by_cases hIn : sc.hc.inLoop sc.state.pc
  · have hiMask : sc.state.pc - sc.hc.pre.length < sc.hc.plan.mask.length := by
      have hlen : sc.hc.plan.mask.length = sc.hc.loop.length := sc.hc.chk.maskLen
      omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hiMask)
    cases b with
    | false => exact step_sim_hoisted sc hi hIn hb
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
  stepSim := fun state state' config sim hstep =>
    step_sim ⟨hc, setting, state, state', config, sim, hstep⟩

/-- A step accepted by `LicmCheck.checkStep` preserves what a function returns. -/
public theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') : Opt.Keeps width fn (Opt.withCode fn code') := by
  let hc : HoistCtx := ⟨fn.code, plan, code', checkStep_ok ok⟩
  refine Opt.keeps_of_runSteps fun setting state steps out hpc0 hconfig => ?_
  by_cases hZero : hc.pre.length = 0
  · obtain ⟨state1, hout⟩ := hc.runHoisted setting state (hpc0.trans hZero.symm)
    have hneZero : 0 < hc.loop.length := by
      obtain ⟨_, h⟩ := hc.chk.headerLabel
      exact (List.getElem?_eq_some_iff.mp h).1
    have hIn0 : hc.inLoop state.pc := by omega
    have hsim : SimState hc setting state state1 :=
      ⟨hout.mem, hout.world, hout.cost, hout.calls, by simpa [hpc0, hZero] using hout.live, by
        simp only [HoistCtx.inLoop, hIn0.1, hIn0.2, and_self, ↓reduceIte]
        simp only [HoistCtx.reloc, hpc0, hZero, Nat.sub_self, keptBefore_zero, Nat.add_zero]
        exact ⟨by simpa [hpc0, hZero] using hout.pc, hout.hoisted⟩⟩
    obtain ⟨steps1, hrun1⟩ := (hoistCfgSim hc setting).runSteps_returned hsim hconfig
    refine ⟨hc.hoisted.length + steps1, ?_⟩
    rw [runSteps_add, hout.ran]
    exact hrun1
  · exact
      (hoistCfgSim hc setting).runSteps_returned
        ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [show ¬hc.inLoop state.pc by omega]⟩ hconfig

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

/-- Every label inside the loop is kept by `plan.mask`. -/
private theorem HoistCtx.mask_true_of_label (hc : HoistCtx) {j l : Nat} (hj : j < hc.loop.length)
    (hlab : hc.loop[j]? = some (.label l)) : hc.plan.mask[j]? = some true := by
  have hjMask : j < hc.plan.mask.length := by
    rw [hc.chk.maskLen]
    exact hj
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hjMask)
  cases b
  · exact
      absurd (checkHoistedSeq_dsts hc.chk.hoistedOk _ (filterMask_get_false hc.chk.maskLen hlab hb))
        (by simp [Opt.pureDefOf])
  · exact hb

/-- The loop header at offset 0 is kept, so `origIndex plan.mask 0 = 0`. -/
private theorem HoistCtx.origIndex_zero (hc : HoistCtx) : origIndex hc.plan.mask 0 = 0 := by
  obtain ⟨_, hlab⟩ := hc.chk.headerLabel
  simpa [keptBefore] using
    origIndex_keptBefore (hc.mask_true_of_label (List.getElem?_eq_some_iff.mp hlab).1 hlab)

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
  codeP : (hc.code[hc.pre.length]?).isSome
  /-- offset 0 of `loop'` maps to offset 0 of `loop` -/
  zeroOrig : origIndex hc.plan.mask 0 = 0
  /-- the kept loop body is nonempty -/
  neL' : 0 < hc.loop'.length
  /-- the last kept instruction is the last instruction of `loop` -/
  lastOrig : origIndex hc.plan.mask (hc.loop'.length - 1) + 1 = hc.loop.length

/-- Convenience projection for the scaled rank associated with `rh`. -/
private abbrev RankedHoist.sr (rh : RankedHoist) : Nat → Nat :=
  scaledRank rh.hc.pre.length rh.hc.hoisted.length rh.hc.loop'.length rh.hc.plan.mask rh.rank

/-- `rh.sr` before the loop equals `rank pc' * (H + 2) + (H + 1)`. -/
private theorem RankedHoist.sr_pre (rh : RankedHoist) {pc' : Nat} (h : pc' < rh.hc.pre.length) :
    rh.sr pc' = rh.rank pc' * (rh.hc.hoisted.length + 2) + (rh.hc.hoisted.length + 1) := by
  simp [RankedHoist.sr, scaledRank, h]

/-- `rh.sr` in the hoisted prefix counts down from `rank P * (H + 2) + H`. -/
private theorem RankedHoist.sr_hoist (rh : RankedHoist) {pc' : Nat} (hlo : rh.hc.pre.length ≤ pc')
    (hhi : pc' < rh.hc.pre.length + rh.hc.hoisted.length) :
    rh.sr pc' =
      rh.rank rh.hc.pre.length * (rh.hc.hoisted.length + 2) +
        (rh.hc.hoisted.length - (pc' - rh.hc.pre.length)) := by
  simp [RankedHoist.sr, scaledRank, show ¬pc' < rh.hc.pre.length by omega, hhi]

/-- `rh.sr` inside the kept loop body equals the scaled original rank at `origIndex`. -/
private theorem RankedHoist.sr_loop' (rh : RankedHoist) {j : Nat} (hj : j < rh.hc.loop'.length) :
    rh.sr (rh.hc.pre.length + rh.hc.hoisted.length + j) =
      rh.rank (rh.hc.pre.length + origIndex rh.hc.plan.mask j) * (rh.hc.hoisted.length + 2) := by
  simp only [RankedHoist.sr, scaledRank, Nat.add_sub_cancel_left]
  repeat (split <;> try omega)

/-- `rh.sr` after the loop equals `rank pc' * (H + 2)`. -/
private theorem RankedHoist.sr_post (rh : RankedHoist) {pc' : Nat}
    (h : rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length ≤ pc') :
    rh.sr pc' = rh.rank pc' * (rh.hc.hoisted.length + 2) := by
  simp only [RankedHoist.sr, scaledRank]
  repeat (split <;> try omega)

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

/-- Stepping across a contiguous gap `[a, b)` of hoisted pure instructions never increases
`rh.rank`. -/
private theorem rank_drop_chain (rh : RankedHoist) {a b : Nat} (hle : a ≤ b)
    (hlt : b < rh.hc.loop.length) (hgap : ∀ k, a ≤ k → k < b → rh.hc.plan.mask[k]? = some false) :
    rh.rank (rh.hc.pre.length + b) ≤ rh.rank (rh.hc.pre.length + a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hd1 : a + d < rh.hc.loop.length := by omega
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hDst :=
      checkHoistedSeq_dsts rh.hc.chk.hoistedOk ik
        (filterMask_get_false rh.hc.chk.maskLen hik (hgap (a + d) (by omega) (by omega)))
    have hltStep :=
      rh.ranked.falls (rh.hc.pre.length + (a + d)) ik (by rw [rh.hc.get_loop hd1, hik])
        (dstOf_isSome_charge hDst) (rh.hc.pre.length + (a + d) + 1)
        (by simp [dstOf_isSome_succs hDst])
        (by
          rw [show rh.hc.pre.length + (a + d) + 1 = rh.hc.pre.length + (a + (d + 1)) by omega,
            rh.hc.get_loop hlt]
          exact isSome_getElem?_iff.mpr hlt)
    have hle' := ih (by omega) (by omega) fun k hk1 hk2 => hgap k hk1 (by omega)
    rw [show rh.hc.pre.length + (a + (d + 1)) = rh.hc.pre.length + (a + d) + 1 by omega]
    exact Nat.le_trans (Nat.le_of_lt hltStep) hle'

/-- Mapping a kept loop index `pc'` in `code'` back to its original index in `code`. -/
private theorem HoistCtx.code_orig_of_loop' (hc : HoistCtx) {pc' : Nat} {instr' : Instr Nat}
    (hlo : hc.pre.length + hc.hoisted.length ≤ pc')
    (hhi : pc' < hc.pre.length + hc.hoisted.length + hc.loop'.length)
    (hpc' : hc.code'[pc']? = some instr') :
    let j := pc' - (hc.pre.length + hc.hoisted.length)
    j < hc.loop'.length ∧
      origIndex hc.plan.mask j < hc.loop.length ∧
      hc.code[hc.pre.length + origIndex hc.plan.mask j]? = some instr' := by
  let j := pc' - (hc.pre.length + hc.hoisted.length)
  have hj : j < hc.loop'.length := by omega
  have hlt := origIndex_lt hc.chk.maskLen hj
  obtain ⟨_, heq, _⟩ := origIndex_spec hc.chk.maskLen hj
  refine ⟨hj, hlt, ?_⟩
  rw [hc.get_loop hlt, ← heq]
  change hc.loop'[j]? = some instr'
  rw [← hc.get_loop' hj, show hc.pre.length + hc.hoisted.length + j = pc' by omega, hpc']

/-- A strict drop in `rh.rank` to an outside index `q` yields a strict drop in `rh.sr`. -/
private theorem scaledRank_lt_outside (rh : RankedHoist) {q p origP : Nat}
    (hq : q ≤ rh.hc.pre.length ∨ rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length ≤ q)
    (hp : rh.rank origP * (rh.hc.hoisted.length + 2) ≤ rh.sr p) (hlt : rh.rank q < rh.rank origP) :
    rh.sr q < rh.sr p := by
  have hqB : rh.sr q ≤ rh.rank q * (rh.hc.hoisted.length + 2) + (rh.hc.hoisted.length + 1) := by
    rcases hq with hq | hq
    · rcases Nat.lt_or_eq_of_le hq with hlt' | rfl
      · rw [rh.sr_pre hlt']
        exact Nat.le_refl _
      · by_cases hH : 0 < rh.hc.hoisted.length
        · rw [rh.sr_hoist (Nat.le_refl _) (by omega)]
          omega
        · have := rh.sr_loop' rh.neL'
          simp only [rh.zeroOrig, Nat.add_zero] at this
          rw [show rh.hc.pre.length + rh.hc.hoisted.length = rh.hc.pre.length by omega] at this
          omega
    · rw [rh.sr_post hq]
      omega
  have hmul := Nat.mul_le_mul_right (rh.hc.hoisted.length + 2) hlt
  rw [Nat.succ_mul] at hmul
  omega

/-- Any zero-charge jump edge strictly decreases `rh.sr`. -/
private theorem ranked_jump (rh : RankedHoist) (e : RankEdge rh) {origPc : Nat}
    (hOrig : rh.hc.code[origPc]? = some e.instr' ∧ ¬(e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l))
    (srcSpec :
      (¬rh.hc.inLoop origPc ∧ rh.rank origPc * (rh.hc.hoisted.length + 2) ≤ rh.sr e.pc') ∨
        rh.sr e.pc' = rh.rank origPc * (rh.hc.hoisted.length + 2)) :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := rh.hc.midLen_eq
  simp only [List.length_append] at hsum
  obtain ⟨l, hl, hfl'⟩ := succ_jump_of_not_fall e.succ hOrig.2
  rw [← rh.hc.newCode_eq] at hfl'
  have hlb : rh.rank origPc * (rh.hc.hoisted.length + 2) ≤ rh.sr e.pc' :=
    srcSpec.elim (·.2) (by omega)
  have fallsLabel : ∀ {q}, findLabel rh.hc.code l = some q → rh.rank q < rh.rank origPc :=
    fun hfl =>
    rh.ranked.falls origPc e.instr' hOrig.1 e.ch0 _ (succs_of_jumpTarget (pc := origPc) hl hfl)
      (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
  cases rh.hc.findLabel_cases l with
  | inPre p hp h1 h2 =>
    rw [Option.some.inj (hfl'.symm.trans h2)]
    exact
      scaledRank_lt_outside rh
        (.inl
          (by
            dsimp only at hp
            omega))
        hlb (fallsLabel (by rwa [← rh.hc.oldCode_eq]))
  | inPost d h1 h2 =>
    have hqEq := Option.some.inj (hfl'.symm.trans h2)
    simp only [List.length_append] at hqEq
    rw [rh.hc.oldCode_eq, show rh.hc.pre.length + rh.hc.loop.length + d = e.q' by omega] at h1
    exact scaledRank_lt_outside rh (.inr (by omega)) hlb (fallsLabel h1)
  | inMid jt hjtLt h1 h2 =>
    have hqEq := Option.some.inj (hfl'.symm.trans h2)
    dsimp only at hjtLt hqEq
    rw [rh.hc.oldCode_eq] at h1
    rcases srcSpec with ⟨hOut, _⟩ | hSr
    · exact
        False.elim
          ((rh.hc.outside_noEntryJump_target ⟨hOrig.1, hOut⟩ hl h1).1
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hjtLt _⟩)
    · have hlabT : rh.hc.loop[jt]? = some (.label l) := by
        rw [← rh.hc.get_loop hjtLt]
        exact findLabel_get h1
      have hmT := rh.hc.mask_true_of_label hjtLt hlabT
      have hkbLt :=
        (List.getElem?_eq_some_iff.mp (filterMask_get_keptBefore rh.hc.chk.maskLen hlabT hmT)).1
      rw [hqEq, hSr, HoistCtx.reloc, ← Nat.add_assoc, rh.sr_loop' hkbLt, origIndex_keptBefore hmT]
      exact Nat.mul_lt_mul_of_pos_right (fallsLabel h1) (by omega)
  | absent _ h2 =>
    rw [hfl'] at h2
    cases h2

/-- Any zero-charge edge starting outside the hoisted and kept loop slices strictly decreases
`rh.sr`. -/
private theorem ranked_outside (rh : RankedHoist) (e : RankEdge rh)
    (hOut :
      e.pc' < rh.hc.pre.length ∨
        rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length ≤ e.pc') :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := rh.hc.midLen_eq
  simp only [List.length_append] at hsum
  have hpc : rh.hc.code[e.pc']? = some e.instr' :=
    hOut.elim (fun h => by rw [← rh.hc.get_pre h, e.atPc']) fun h => by
      rw [← rh.hc.get_post (by omega), e.atPc']
  have hlb : rh.rank e.pc' * (rh.hc.hoisted.length + 2) ≤ rh.sr e.pc' :=
    hOut.elim
      (fun h => by
        rw [rh.sr_pre h]
        omega)
      fun h => by
      rw [rh.sr_post h]
      exact Nat.le_refl _
  by_cases hfall : e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l
  · obtain ⟨hqEq, hnj⟩ := hfall
    rw [hqEq]
    have hNextOut :
      e.pc' + 1 ≤ rh.hc.pre.length ∨
        rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length ≤ e.pc' + 1 :=
      hOut.imp (by omega) (by omega)
    have hval : (rh.hc.code[e.pc' + 1]?).isSome := by
      have hval' : (rh.hc.code'[e.pc' + 1]?).isSome := by
        rw [← hqEq]
        exact e.val'
      rcases hNextOut with hle | hge
      · rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · rwa [← rh.hc.get_pre hlt]
        · rw [heq]
          exact rh.codeP
      · rwa [← rh.hc.get_post (by omega)]
    exact
      scaledRank_lt_outside rh hNextOut hlb
        (rh.ranked.falls e.pc' e.instr' hpc e.ch0 (e.pc' + 1)
          (succ_fall_through
            (by
              rw [← hqEq]
              exact e.succ)
            hnj)
          hval)
  · exact ranked_jump rh e ⟨hpc, hfall⟩ (.inl ⟨by rcases hOut with h | h <;> omega, hlb⟩)

/-- Any zero-charge edge starting inside the kept loop body strictly decreases `rh.sr`. -/
private theorem ranked_loop' (rh : RankedHoist) (e : RankEdge rh)
    (hlo : rh.hc.pre.length + rh.hc.hoisted.length ≤ e.pc')
    (hhi : e.pc' < rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length) :
    rh.sr e.q' < rh.sr e.pc' := by
  have hsum := rh.hc.midLen_eq
  simp only [List.length_append] at hsum
  let P := rh.hc.pre.length
  let H := rh.hc.hoisted.length
  let j := e.pc' - (P + H)
  let i := origIndex rh.hc.plan.mask j
  obtain ⟨hj, _, hpc⟩ := rh.hc.code_orig_of_loop' hlo hhi e.atPc'
  have hsr : rh.sr e.pc' = rh.rank (P + i) * (H + 2) := by
    rw [show e.pc' = P + H + j by omega]
    exact rh.sr_loop' hj
  by_cases hfall : e.q' = e.pc' + 1 ∧ ∀ l, e.instr' ≠ .jmp l
  · obtain ⟨hqEq, hnj⟩ := hfall
    have hsucc : P + i + 1 ∈ e.instr'.succs rh.hc.code (P + i) :=
      succ_fall_through
        (by
          rw [← hqEq]
          exact e.succ)
        hnj
    rw [hqEq, hsr]
    rcases Nat.lt_or_ge (j + 1) rh.hc.loop'.length with hj1 | hj1
    · have hlt1 : origIndex rh.hc.plan.mask (j + 1) < rh.hc.loop.length :=
        origIndex_lt rh.hc.chk.maskLen hj1
      have hStep := origIndex_lt_succ (mask := rh.hc.plan.mask) j
      have hi1Lt : i + 1 < rh.hc.loop.length := by
        dsimp only [i]
        omega
      have hltR1 :=
        rh.ranked.falls (P + i) e.instr' hpc e.ch0 (P + i + 1) hsucc
          (by
            rw [show P + i + 1 = P + (i + 1) by omega, rh.hc.get_loop hi1Lt]
            exact isSome_getElem?_iff.mpr hi1Lt)
      have hchain :=
        rank_drop_chain rh (a := i + 1) (b := origIndex rh.hc.plan.mask (j + 1)) (by omega) hlt1
          fun k hk1 hk2 => origIndex_gap_false (by omega) hk2
      rw [show P + (i + 1) = P + i + 1 by omega] at hchain
      rw [show e.pc' + 1 = P + H + (j + 1) by omega, rh.sr_loop' hj1]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hchain hltR1) (by omega)
    · have hiEnd : i + 1 = rh.hc.loop.length := by
        rw [show i = origIndex rh.hc.plan.mask j from rfl, show j = rh.hc.loop'.length - 1 by omega]
        exact rh.lastOrig
      have hqPost : e.pc' + 1 = P + rh.hc.loop.length := by omega
      rw [show P + i + 1 = P + rh.hc.loop.length by omega] at hsucc
      rw [hqPost, rh.sr_post (by omega)]
      exact
        Nat.mul_lt_mul_of_pos_right
          (rh.ranked.falls (P + i) e.instr' hpc e.ch0 (P + rh.hc.loop.length) hsucc
            (by
              rw [← rh.hc.get_post (by omega), ← hqPost, ← hqEq]
              exact e.val'))
          (by omega)
  · exact ranked_jump rh e ⟨hpc, hfall⟩ (.inr hsr)

/-- Every valid instruction in `rh.hc.code'` has scaled rank strictly below
`rh.span * (rh.hc.hoisted.length + 2)`. -/
private theorem checkStep_ranked_below (rh : RankedHoist) (pc' : Nat) (instr' : Instr Nat)
    (hpc' : rh.hc.code'[pc']? = some instr') :
    rh.sr pc' < rh.span * (rh.hc.hoisted.length + 2) := by
  have mulLt :
    ∀ r,
      r < rh.span →
        r * (rh.hc.hoisted.length + 2) + (rh.hc.hoisted.length + 1) <
          rh.span * (rh.hc.hoisted.length + 2) :=
    fun r hr => by
    have hm := Nat.mul_le_mul_right (rh.hc.hoisted.length + 2) hr
    rw [Nat.succ_mul] at hm
    omega
  by_cases hp1 : pc' < rh.hc.pre.length
  · rw [rh.sr_pre hp1]
    exact mulLt _ (rh.ranked.below pc' instr' (by rw [← rh.hc.get_pre hp1, hpc']))
  · by_cases hp2 : pc' < rh.hc.pre.length + rh.hc.hoisted.length
    · rw [rh.sr_hoist (by omega) hp2]
      obtain ⟨iP, hiP⟩ := Option.isSome_iff_exists.mp rh.codeP
      have := mulLt _ (rh.ranked.below _ iP hiP)
      omega
    · by_cases hp3 : pc' < rh.hc.pre.length + rh.hc.hoisted.length + rh.hc.loop'.length
      · obtain ⟨hj, _, hcOrig⟩ := rh.hc.code_orig_of_loop' (by omega) hp3 hpc'
        rw [show
            pc' =
              rh.hc.pre.length + rh.hc.hoisted.length +
                (pc' - (rh.hc.pre.length + rh.hc.hoisted.length))
            by omega,
          rh.sr_loop' hj]
        exact Nat.mul_lt_mul_of_pos_right (rh.ranked.below _ _ hcOrig) (by omega)
      · have hsum := rh.hc.midLen_eq
        simp only [List.length_append] at hsum
        rw [rh.sr_post (by omega)]
        exact
          Nat.mul_lt_mul_of_pos_right
            (rh.ranked.below pc' instr' (by rw [← rh.hc.get_post (by omega), hpc'])) (by omega)

/-- Any zero-charge edge starting inside the hoisted prefix strictly decreases `rh.sr`. -/
private theorem ranked_hoisted (rh : RankedHoist) (e : RankEdge rh) (hlo : rh.hc.pre.length ≤ e.pc')
    (hhi : e.pc' < rh.hc.pre.length + rh.hc.hoisted.length) : rh.sr e.q' < rh.sr e.pc' := by
  have hmem : e.instr' ∈ rh.hc.hoisted := by
    have hget := rh.hc.get_hoisted (show e.pc' - rh.hc.pre.length < rh.hc.hoisted.length by omega)
    rw [show rh.hc.pre.length + (e.pc' - rh.hc.pre.length) = e.pc' by omega, e.atPc'] at hget
    exact List.mem_of_getElem? hget.symm
  have hq' := e.succ
  rw [dstOf_isSome_succs (checkHoistedSeq_dsts rh.hc.chk.hoistedOk e.instr' hmem) rh.hc.code' e.pc',
    List.mem_singleton] at hq'
  rw [hq', rh.sr_hoist hlo hhi]
  by_cases hnext : e.pc' + 1 < rh.hc.pre.length + rh.hc.hoisted.length
  · rw [rh.sr_hoist (by omega) hnext]
    omega
  · rw [show e.pc' + 1 = rh.hc.pre.length + rh.hc.hoisted.length + 0 by omega, rh.sr_loop' rh.neL',
      rh.zeroOrig, Nat.add_zero]
    omega

/-- A step accepted by `LicmCheck.checkStep` preserves `Lin.Ranked`. -/
public theorem checkStep_ranked {code code' : List (Instr Nat)} {plan : LoopPlan}
    (ok : checkStep code plan = .ok code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) : ∃ rank' span', Ranked code' rank' span' := by
  let hc : HoistCtx := ⟨code, plan, code', checkStep_ok ok⟩
  have hneL : 0 < hc.loop.length := by
    obtain ⟨_, h⟩ := hc.chk.headerLabel
    exact (List.getElem?_eq_some_iff.mp h).1
  have hcodeP : (code[hc.pre.length]?).isSome := by
    rw [show hc.pre.length = hc.pre.length + 0 by simp, hc.get_loop hneL]
    exact isSome_getElem?_iff.mpr hneL
  obtain ⟨hneL', hlastOrig⟩ := origIndex_last hc.chk.maskLen hc.chk.lastKept
  let rh : RankedHoist := ⟨hc, rank, span, ranked, hcodeP, hc.origIndex_zero, hneL', hlastOrig⟩
  refine
    ⟨rh.sr, span * (hc.hoisted.length + 2), checkStep_ranked_below rh,
      fun pc' instr' hpc' hch0 q' hq' hval' => ?_⟩
  let e : RankEdge rh := ⟨pc', instr', q', hpc', hch0, hq', hval'⟩
  by_cases hp1 : pc' < hc.pre.length
  · exact ranked_outside rh e (.inl hp1)
  · by_cases hp2 : pc' < hc.pre.length + hc.hoisted.length
    · exact ranked_hoisted rh e (Nat.le_of_not_lt hp1) hp2
    · by_cases hp3 : pc' < hc.pre.length + hc.hoisted.length + hc.loop'.length
      · exact ranked_loop' rh e (Nat.le_of_not_lt hp2) hp3
      · exact ranked_outside rh e (.inr (Nat.le_of_not_lt hp3))

end Ranked

end Millipede.Backend.LicmSound

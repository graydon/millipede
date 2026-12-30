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
`CodeSlice`. The simulation instantiates `Opt.keeps_of_cfgFact` with `SimState` and delegates kept
and outer steps to `Opt.LiveRelCtx.step_id` with `Opt.LiveKeptOut.toStep` and
`Opt.LiveKeptOut.toStepOne`. `checkStep_ranked` delegates edge-wise rank verification to
`Opt.ranked_of_edges` and `Opt.ZeroChargeEdge`.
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

private abbrev HoistCtx.pre (hc : HoistCtx) : List (Instr Nat) :=
  preOf hc.code hc.plan

private abbrev HoistCtx.loop (hc : HoistCtx) : List (Instr Nat) :=
  loopOf hc.code hc.plan

private abbrev HoistCtx.hoisted (hc : HoistCtx) : List (Instr Nat) :=
  hoistedOf hc.code hc.plan

private abbrev HoistCtx.loop' (hc : HoistCtx) : List (Instr Nat) :=
  loop'Of hc.code hc.plan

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

private theorem HoistCtx.oldCode_eq (hc : HoistCtx) : hc.layout.oldCode = hc.code :=
  hc.chk.codeEq.symm

private theorem HoistCtx.newCode_eq (hc : HoistCtx) : hc.layout.newCode = hc.code' := by
  simpa [RegionLayout.newCode, List.append_assoc] using hc.chk.code'Eq.symm

private theorem HoistCtx.midLen_eq (hc : HoistCtx) :
    hc.layout.mid'.length = hc.layout.mid.length := by
  simpa [hoistedOf, loop'Of, List.length_append] using
    filterMask_length hc.loop hc.plan.mask hc.chk.maskLen

/-- `checkStep_length` says a step accepted by `LicmCheck.checkStep` preserves code length. -/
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
    rw [ticksOf_cons_nonTick fun _ eq => by simpa [eq, Opt.pureDefOf] using hPure x (.head _),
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
    ticksOf_eq_nil_of_nonTick fun i hi _ eq => by simpa [eq, Opt.pureDefOf] using hpure i hi
  simp only [ticksOf_append] at h1 h2
  rw [h2, h1, hnil, List.append_nil]
  simpa [loop'Of] using ticksOf_filterMask_true (loopOf code plan) plan.mask chk.maskLen hpure

private theorem HoistCtx.get_pre (hc : HoistCtx) {pc : Nat} (hpc : pc < hc.pre.length) :
    hc.code'[pc]? = hc.code[pc]? := by
  rw [← hc.oldCode_eq, ← hc.newCode_eq]
  exact hc.layout.get_pre_eq hpc

private theorem HoistCtx.get_post (hc : HoistCtx) {pc : Nat}
    (hpc : hc.pre.length + hc.loop.length ≤ pc) : hc.code'[pc]? = hc.code[pc]? := by
  rw [← hc.oldCode_eq, ← hc.newCode_eq]
  exact hc.layout.get_post_sameLen hc.midLen_eq hpc

private theorem HoistCtx.get_hoisted (hc : HoistCtx) {k : Nat} (hk : k < hc.hoisted.length) :
    hc.code'[hc.pre.length + k]? = hc.hoisted[k]? := by
  have hlt : k < hc.layout.mid'.length := by
    simp only [List.length_append]
    omega
  rw [← hc.newCode_eq, hc.layout.get_mid' hlt]
  exact List.getElem?_append_left hk

private theorem HoistCtx.get_loop (hc : HoistCtx) {i : Nat} (hi : i < hc.loop.length) :
    hc.code[hc.pre.length + i]? = hc.loop[i]? := by
  rw [← hc.oldCode_eq]
  exact hc.layout.get_mid hi

private theorem HoistCtx.get_loop' (hc : HoistCtx) {j : Nat} (hj : j < hc.loop'.length) :
    hc.code'[hc.pre.length + hc.hoisted.length + j]? = hc.loop'[j]? := by
  have hlt : hc.hoisted.length + j < hc.layout.mid'.length := by
    simp only [List.length_append]
    omega
  rw [← hc.newCode_eq, Nat.add_assoc, hc.layout.get_mid' hlt]
  simpa using List.getElem?_append_right (Nat.le_add_right hc.hoisted.length j)

private theorem HoistCtx.hoisted_noLabel (hc : HoistCtx) : ∀ i ∈ hc.hoisted, labelOf i = none :=
  fun i hi => dstOf_isSome_labelOf (checkHoistedSeq_dsts hc.chk.hoistedOk i hi)

private theorem HoistCtx.midLabel_reloc (hc : HoistCtx) (l : Nat) :
    findLabel hc.layout.mid' l = (findLabel hc.layout.mid l).map hc.reloc := by
  rw [findLabel_append, findLabel_none_of_noLabel hc.hoisted_noLabel l]
  cases hLoop : findLabel hc.loop l with
  | none => simp [loop'Of, findLabel_none_filterMask_true hc.chk.maskLen hc.hoisted_noLabel hLoop]
  | some j => simp [loop'Of, findLabel_filterMask_true hc.chk.maskLen hc.hoisted_noLabel hLoop]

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
private theorem HoistCtx.outside_noEntryJump_target (hc : HoistCtx) {l q : Nat} {instr : Instr Nat}
    (hMem : instr ∈ hc.pre ++ hc.post) (hl : jumpTarget instr = some l)
    (hq : findLabel hc.code l = some q) : ¬hc.inLoop q ∧ findLabel hc.code' l = some q := by
  have hno := hc.chk.noEntryJump instr hMem
  simp only [noJumpTo, hl, Bool.not_eq_true'] at hno
  have hnotIn : ¬hc.inLoop q := fun hInq => by
    have hq' : findLabel hc.layout.oldCode l = some q := by rwa [hc.oldCode_eq]
    cases hc.findLabel_cases l with
    | inPre _ hp h1 _
    | inPost _ h1 _ =>
      cases hq'.symm.trans h1
      dsimp only [HoistCtx.inLoop] at *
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
  | l₁, d₁, l₂, d₂, instr :: _, h => by
    cases hd : dstOf instr with
    | none => simp [checkHoistedSeq, hd]
    | some
      dst =>
      have hb : ∀ u, (d₁.contains u || l₁.contains u) = (d₂.contains u || l₂.contains u) := fun u =>
        Bool.eq_iff_iff.mpr (by simpa only [Bool.or_eq_true, List.contains_iff_mem] using h u)
      have heq1 :
        (!(d₁.contains dst) && !rem.contains dst && !(l₁.contains dst)) =
          (!(d₂.contains dst) && !rem.contains dst && !(l₂.contains dst)) := by
        have := hb dst
        grind
      simp only [checkHoistedSeq, hd, heq1, hb]
      exact congrArg _ (checkHoistedSeq_congr fun u => by grind)

/-- Outcome of executing a validated hoisted prefix `rest` from `state` to `state1`. This is
proof-only evidence. -/
private structure HoistedRunOut (setting : Setting Nat width) (code' : List (Instr Nat))
    (rest : List (Instr Nat)) (liveHeader : List Nat) (state state1 : State Nat width) : Prop where
  /-- executing `rest.length` steps reaches `state1` -/
  ran : runSteps setting code' rest.length (.running state) = some (.running state1)
  /-- `pc` advances by `rest.length` -/
  pc : state1.pc = state.pc + rest.length
  /-- all fields other than `pc` and `vals` are unchanged -/
  fields :
    state1 =
      { state with
        pc := state1.pc, vals := state1.vals }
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
  | [], _, state, _, _ => ⟨state, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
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
            []) (by grind)]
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
          simpa [state', Nat.add_assoc, Nat.add_comm 1] using out.pc, by
          simpa [state'] using out.fields, fun x hx => ?_, fun h0 hm => ?_⟩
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

/-! ## Forward simulation via `Opt.keeps_of_cfgFact` -/

/-- Simulation relation between original state `state` and hoisted state `state'`. This is
proof-only evidence. -/
private structure SimState (hc : HoistCtx) (setting : Setting Nat width)
    (state state' : State Nat width) : Prop where
  /-- both states agree on memory, world, cost, and calls -/
  fields :
    state' =
      { state with
        pc := state'.pc, vals := state'.vals }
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

/-- Single-step context for the LICM simulation. This is a mix: `hc`, `setting`, `state`,
`state'`, `instr`, and `cfg` are data, while `sim`, `atOld`, and `stepped` are proof-only
evidence. -/
private structure HoistStep (width : Nat) where
  /-- checked hoisting context -/
  hc : HoistCtx
  /-- execution setting -/
  setting : Setting Nat width
  /-- source state before the step -/
  state : State Nat width
  /-- target state before the step -/
  state' : State Nat width
  /-- instruction at `state.pc` -/
  instr : Instr Nat
  /-- configuration produced by stepping `state` -/
  cfg : Config Nat width
  /-- simulation relation before the step -/
  sim : SimState hc setting state state'
  /-- `instr` sits at `state.pc` in `hc.code` -/
  atOld : hc.code[state.pc]? = some instr
  /-- stepping `state` produces `cfg` -/
  stepped : step setting hc.code state = some cfg

/-- Build an `Opt.LiveIdPre` for a matched instruction in `hs.hc.code` and `hs.hc.code'`. -/
private theorem HoistStep.liveIdPre (hs : HoistStep width)
    (atNew : hs.hc.code'[hs.state'.pc]? = some hs.instr) :
    Opt.LiveIdPre
      (Opt.LiveRelCtx.ofId id hs.setting hs.hc.code hs.hc.code' hs.state hs.state' hs.instr
        (fun x => x ∈ Opt.liveAfter hs.hc.code hs.hc.plan.live hs.state.pc hs.instr)) := by
  obtain ⟨huses, hsucc⟩ := checkLiveValid_at hs.hc.chk.liveValid hs.atOld
  exact
    { mem := by rw [hs.sim.fields], world := by rw [hs.sim.fields]
      cost := by rw [hs.sim.fields], calls := by rw [hs.sim.fields]
      atOld := hs.atOld, atNew := by simpa using atNew
      reads := fun x hx => hs.sim.live x (huses x hx)
      labels := fun _ _ _ hp => hs.hc.findLabel_exists hp
      closed := fun x hx => by
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
        exact (hsucc q hq x hxq).imp_right (hs.sim.live x) }

/-- A hoisted pure instruction inside the loop takes zero steps in `code'`. -/
private theorem step_sim_hoisted (hs : HoistStep width) (hIn : hs.hc.inLoop hs.state.pc)
    (isHoisted : hs.hc.plan.mask[hs.state.pc - hs.hc.pre.length]? = some false) :
    ∃ steps0 cfg',
      runSteps hs.setting hs.hc.code' steps0 (.running hs.state') = some cfg' ∧
        Opt.ConfigRel (SimState hs.hc hs.setting) hs.cfg cfg' := by
  have hpos := hs.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  obtain ⟨hpc', hHoist⟩ := hpos
  obtain ⟨huses, hsuccLive⟩ := checkLiveValid_at hs.hc.chk.liveValid hs.atOld
  let i := hs.state.pc - hs.hc.pre.length
  have hiLoop : hs.hc.loop[i]? = some hs.instr := by
    rw [← hs.hc.get_loop (by omega), show hs.hc.pre.length + i = hs.state.pc by omega, hs.atOld]
  obtain ⟨dst, hdst, hHoldVal⟩ :=
    hHoist hs.instr (filterMask_get_false hs.hc.chk.maskLen hiLoop isHoisted)
  have hLastNe : i + 1 < hs.hc.loop.length := by
    have hlast := hs.hc.chk.lastKept
    rw [List.getLast?_eq_getElem?, hs.hc.chk.maskLen] at hlast
    have : i ≠ hs.hc.loop.length - 1 := fun e => by
      rw [← e, isHoisted] at hlast
      cases hlast
    omega
  have hstep := hs.stepped
  rw [Opt.step_pureDef hs.setting hs.atOld hdst] at hstep
  have hvalEq : hs.state'.vals dst = Opt.pureDefVal hs.setting hs.state.vals hs.instr :=
    hHoldVal.trans (Opt.pureDefVal_congr fun x hx => hs.sim.live x (huses x hx))
  have hsuccMem : hs.state.pc + 1 ∈ successors hs.hc.code hs.state.pc hs.instr := by
    cases hI : hs.instr <;> rw [hI] at hdst <;> cases hdst <;> simp [successors]
  refine ⟨0, .running hs.state', rfl, ?_⟩
  rw [← Option.some.inj hstep]
  refine ⟨by simpa [State.next] using hs.sim.fields, fun x hx => ?_, ?_⟩
  · rcases hsuccLive _ hsuccMem x hx with hd | hp
    · rw [dstOf_defs hdst, List.mem_singleton] at hd
      simp [hd, setVal, hvalEq]
    · by_cases hxd : x = dst <;> simp [setVal, hxd, hvalEq, hs.sim.live x hp]
  · have hNextIn : hs.hc.inLoop (hs.state.pc + 1) := by omega
    dsimp only [State.next]
    simp only [HoistCtx.inLoop, hNextIn.1, hNextIn.2, and_self, ↓reduceIte,
      HoistCtx.reloc] at hpc' ⊢
    rw [hpc', show hs.state.pc + 1 - hs.hc.pre.length = i + 1 by omega,
      keptBefore_succ_false isHoisted]
    exact ⟨rfl, hHoist⟩

/-- Relating `pc1` and `pc1'` after a kept-instruction step from inside the loop. -/
private theorem step_sim_kept_pc (hs : HoistStep width) {pc1 pc1' : Nat}
    (hIn : hs.hc.inLoop hs.state.pc)
    (hb : hs.hc.plan.mask[hs.state.pc - hs.hc.pre.length]? = some true)
    (pcMode : Opt.PcStepMode id hs.hc.code hs.hc.code' hs.state.pc hs.state'.pc hs.instr pc1 pc1') :
    if hs.hc.inLoop pc1 then pc1' = hs.hc.pre.length + hs.hc.reloc (pc1 - hs.hc.pre.length)
    else pc1' = pc1 := by
  have hpos := hs.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  have hpc' := hpos.1
  let i := hs.state.pc - hs.hc.pre.length
  split
  · rename_i hIn1
    cases pcMode with
    | fallthrough h1 h2 _ =>
      dsimp only [HoistCtx.reloc] at hpc' ⊢
      rw [h2, hpc', h1, show hs.state.pc + 1 - hs.hc.pre.length = i + 1 by omega,
        keptBefore_succ_true hb]
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      rw [← hs.hc.oldCode_eq] at hq
      rw [← hs.hc.newCode_eq] at hq'
      cases hs.hc.findLabel_cases l with
      | inPre _ hp h1 _
      | inPost _ h1 _ =>
        have := Option.some.inj (hq.symm.trans h1)
        dsimp only [HoistCtx.inLoop] at *
        omega
      | absent h1 _ => exact nomatch hq.symm.trans h1
      | inMid j _ h1 h2 =>
        rw [Option.some.inj (hq.symm.trans h1), Option.some.inj (hq'.symm.trans h2),
          Nat.add_sub_cancel_left]
  · rename_i hOut1
    cases pcMode with
    | fallthrough h1 h2 _ =>
      have hkb := keptBefore_succ_true hb
      rw [show i + 1 = hs.hc.loop.length by omega, keptBefore_len hs.hc.chk.maskLen] at hkb
      have hsum := hs.hc.midLen_eq
      simp only [List.length_append, loop'Of] at hsum
      dsimp only [HoistCtx.reloc] at hpc'
      omega
    | jumped l _ hq hq' =>
      dsimp only [id_eq] at hq'
      rw [hs.hc.findLabel_out_loop hq hOut1] at hq'
      exact (Option.some.inj hq').symm

/-- A kept instruction inside the loop steps in lockstep via `Opt.LiveKeptOut.toStepOne`. -/
private theorem step_sim_kept (hs : HoistStep width) (hIn : hs.hc.inLoop hs.state.pc)
    (hb : hs.hc.plan.mask[hs.state.pc - hs.hc.pre.length]? = some true) :
    ∃ steps0 cfg',
      runSteps hs.setting hs.hc.code' steps0 (.running hs.state') = some cfg' ∧
        Opt.ConfigRel (SimState hs.hc hs.setting) hs.cfg cfg' := by
  have hpos := hs.sim.pos
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte] at hpos
  obtain ⟨hpc', hHoist⟩ := hpos
  let i := hs.state.pc - hs.hc.pre.length
  have hiLoop : hs.hc.loop[i]? = some hs.instr := by
    rw [← hs.hc.get_loop (by omega), show hs.hc.pre.length + i = hs.state.pc by omega, hs.atOld]
  have hjLoop' : hs.hc.loop'[keptBefore hs.hc.plan.mask i]? = some hs.instr :=
    filterMask_get_keptBefore hs.hc.chk.maskLen hiLoop hb
  have hj : hs.hc.code'[hs.state'.pc]? = some hs.instr := by
    rw [hpc', ← Nat.add_assoc, hs.hc.get_loop' (List.getElem?_eq_some_iff.mp hjLoop').1]
    exact hjLoop'
  let lc :=
    Opt.LiveRelCtx.ofId id hs.setting hs.hc.code hs.hc.code' hs.state hs.state' hs.instr
      (fun x => x ∈ Opt.liveAfter hs.hc.code hs.hc.plan.live hs.state.pc hs.instr)
  refine
    (lc.step_id ⟨rfl, rfl⟩ (hs.liveIdPre hj) hs.stepped).toStepOne fun state1 state1' _ out =>
      ⟨out.eq_with_pc_vals, out.vals_liveAt rfl, ?_⟩
  have hpcStep := step_sim_kept_pc hs hIn hb out.pcMode
  split
  · rename_i hIn1
    simp only [HoistCtx.inLoop, hIn1.1, hIn1.2, and_self, ↓reduceIte] at hpcStep
    refine
      ⟨hpcStep,
        hoisted_preserves_of_remDefs hs.hc hHoist fun x hnx =>
          Opt.step_noncall_vals
            ⟨hs.setting, hs.hc.code', hs.state', state1', hs.instr, hj, out.stepped⟩
            (fun sym args dsts cCall eq => by
              have hnc := hs.hc.chk.noCallInLoop hs.instr (List.mem_of_getElem? hjLoop')
              dsimp only at eq
              rw [eq] at hnc
              cases hnc)
            fun hxd => hnx (List.mem_flatMap.mpr ⟨hs.instr, List.mem_of_getElem? hjLoop', hxd⟩)⟩
  · rename_i hOut1
    simpa [hOut1] using hpcStep

/-- Entering the loop header at `hc.pre.length` executes `hc.hoisted` and establishes `SimState`. -/
private theorem HoistCtx.enterLoop (hc : HoistCtx) {setting : Setting Nat width}
    {state state' : State Nat width} (hpc : state.pc = hc.pre.length)
    (hFields : state' = { state with vals := state'.vals })
    (hLive : ∀ x ∈ liveAt hc.plan.live state.pc, state'.vals x = state.vals x) :
    ∃ state1 : State Nat width,
      runSteps setting hc.code' hc.hoisted.length (.running state') = some (.running state1) ∧
        SimState hc setting state state1 := by
  have hpc' : state'.pc = hc.pre.length := by rw [hFields, hpc]
  obtain ⟨state1, hout⟩ := hc.runHoisted setting state' hpc'
  have hneZero : 0 < hc.loop.length := by
    obtain ⟨_, h⟩ := hc.chk.headerLabel
    exact (List.getElem?_eq_some_iff.mp h).1
  have hIn : hc.inLoop state.pc := by omega
  refine
    ⟨state1, hout.ran, by rw [hout.fields, hFields], fun x hx =>
      (hout.live x (by rwa [← hpc])).trans (hLive x hx), ?_⟩
  simp only [HoistCtx.inLoop, hIn.1, hIn.2, and_self, ↓reduceIte]
  simp only [HoistCtx.reloc, hpc, Nat.sub_self, keptBefore_zero, Nat.add_zero]
  exact ⟨by simpa [hpc'] using hout.pc, hout.hoisted⟩

/-- An instruction outside the loop steps via `Opt.LiveKeptOut.toStep`, running `hs.hc.hoisted` when
it enters the loop header. -/
private theorem step_sim_outside (hs : HoistStep width) (hOut : ¬hs.hc.inLoop hs.state.pc) :
    ∃ steps0 cfg',
      runSteps hs.setting hs.hc.code' steps0 (.running hs.state') = some cfg' ∧
        Opt.ConfigRel (SimState hs.hc hs.setting) hs.cfg cfg' := by
  have hpos := hs.sim.pos
  simp only [hOut, ↓reduceIte] at hpos
  have hMem : hs.instr ∈ hs.hc.pre ++ hs.hc.post :=
    hs.hc.layout.mem_outer_of_outside (by simpa [hs.hc.oldCode_eq] using hs.atOld) hOut
  have hj : hs.hc.code'[hs.state'.pc]? = some hs.instr := by
    rw [hpos]
    rcases Nat.lt_or_ge hs.state.pc hs.hc.pre.length with hlt | _
    · rw [hs.hc.get_pre hlt, hs.atOld]
    · rw [hs.hc.get_post (by omega), hs.atOld]
  let lc :=
    Opt.LiveRelCtx.ofId id hs.setting hs.hc.code hs.hc.code' hs.state hs.state' hs.instr
      (fun x => x ∈ Opt.liveAfter hs.hc.code hs.hc.plan.live hs.state.pc hs.instr)
  refine (lc.step_id ⟨rfl, rfl⟩ (hs.liveIdPre hj) hs.stepped).toStep fun state1 state1' _ out => ?_
  have hLive := out.vals_liveAt rfl
  have hpcEq : state1'.pc = state1.pc := by
    cases out.pcMode with
    | fallthrough h1 h2 _ => rw [h2, hpos, h1]
    | jumped l hl hq hq' =>
      dsimp only [lc, Opt.LiveRelCtx.ofId, id_eq] at hq'
      rw [(hs.hc.outside_noEntryJump_target hMem hl hq).2] at hq'
      exact (Option.some.inj hq').symm
  by_cases hIn1 : hs.hc.inLoop state1.pc
  · have hpre : state1.pc = hs.hc.pre.length := by
      cases out.pcMode with
      | fallthrough h1 _ _ =>
        dsimp only [lc, HoistCtx.inLoop] at h1 hOut hIn1
        omega
      | jumped l hl hq _ => exact absurd hIn1 (hs.hc.outside_noEntryJump_target hMem hl hq).1
    have hFields : state1' = { state1 with vals := state1'.vals } := by
      have heq := out.eq_with_pc_vals
      rwa [hpcEq] at heq
    obtain ⟨state1'', hran, hsim⟩ := hs.hc.enterLoop hpre hFields hLive
    have hstep' : step hs.setting hs.hc.code' hs.state' = some (.running state1') := out.stepped
    exact
      ⟨1 + hs.hc.hoisted.length, state1'', by
        simpa [lc, runSteps_add, Opt.runSteps_one, hstep'] using hran, hsim⟩
  · exact
      ⟨1, state1', (Opt.runSteps_one ..).trans out.stepped,
        ⟨out.eq_with_pc_vals, hLive, by simpa [hIn1] using hpcEq⟩⟩

/-- A step accepted by `LicmCheck.checkStep` preserves what a function returns, instantiating
`Opt.keeps_of_cfgFact`. -/
public theorem checkStep_keeps (fn : Fn Nat) (plan : LoopPlan) (code' : List (Instr Nat))
    (ok : checkStep fn.code plan = .ok code') : Opt.Keeps width fn (Opt.withCode fn code') :=
  let hc : HoistCtx := ⟨fn.code, plan, code', checkStep_ok ok⟩
  Opt.keeps_of_cfgFact
    { factAt := liveAt hc.plan.live
      Rel := fun setting _ state state' => SimState hc setting state state'
      entry := fun setting state hpc0 => by
        by_cases hZero : hc.pre.length = 0
        · obtain ⟨state1, hran, hsim⟩ :=
            hc.enterLoop (setting := setting) (hpc0.trans hZero.symm) rfl fun _ _ => rfl
          exact ⟨hc.hoisted.length, state1, hran, hsim⟩
        · exact ⟨0, state, rfl, rfl, fun _ _ => rfl, by simp [show ¬hc.inLoop state.pc by omega]⟩
      stepAt := fun setting state state' instr cfg sim hi hstep => by
        let hs : HoistStep width := ⟨hc, setting, state, state', instr, cfg, sim, hi, hstep⟩
        by_cases hIn : hc.inLoop state.pc
        · have hiMask : state.pc - hc.pre.length < hc.plan.mask.length := by
            have := hc.chk.maskLen
            dsimp only [HoistCtx.inLoop, HoistCtx.loop] at hIn
            omega
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hiMask)
          cases b with
          | false => exact step_sim_hoisted hs hIn hb
          | true => exact step_sim_kept hs hIn hb
        · exact step_sim_outside hs hIn }

end Soundness

/-! ## Preservation of `Ranked` via `Opt.ranked_of_edges` -/

section Ranked

/-- Original index in `hc.code` corresponding to transformed index `pc'`. -/
private def HoistCtx.origPc (hc : HoistCtx) (pc' : Nat) : Nat :=
  let P := hc.pre.length
  let H := hc.hoisted.length
  if pc' < P then pc'
  else
    if pc' < P + H then P
    else if pc' < P + H + hc.loop'.length then P + origIndex hc.plan.mask (pc' - (P + H)) else pc'

/-- Sub-step tie-breaker offset `≤ hc.hoisted.length + 1` in the scaled rank at `pc'`. -/
private def HoistCtx.srOff (hc : HoistCtx) (pc' : Nat) : Nat :=
  let P := hc.pre.length
  let H := hc.hoisted.length
  if pc' < P then H + 1 else if pc' < P + H then H - (pc' - P) else 0

/-- Scaled rank function for the transformed code `pre ++ hoisted ++ loop' ++ post`. -/
private def HoistCtx.sr (hc : HoistCtx) (rank : Nat → Nat) (pc' : Nat) : Nat :=
  rank (hc.origPc pc') * (hc.hoisted.length + 2) + hc.srOff pc'

private theorem HoistCtx.srOff_le (hc : HoistCtx) (pc' : Nat) :
    hc.srOff pc' ≤ hc.hoisted.length + 1 := by
  simp only [HoistCtx.srOff]
  repeat (split <;> try omega)

private theorem HoistCtx.sr_lt_of_rank_lt (hc : HoistCtx) {rank : Nat → Nat} {q p : Nat}
    (hlt : rank (hc.origPc q) < rank (hc.origPc p)) : hc.sr rank q < hc.sr rank p :=
  Nat.lt_of_lt_of_le (Opt.scaled_add_lt hlt (hc.srOff_le q)) (Nat.le_add_right _ _)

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

private theorem HoistCtx.origIndex_zero (hc : HoistCtx) : origIndex hc.plan.mask 0 = 0 := by
  obtain ⟨_, hlab⟩ := hc.chk.headerLabel
  simpa [keptBefore] using
    origIndex_keptBefore (hc.mask_true_of_label (List.getElem?_eq_some_iff.mp hlab).1 hlab)

private theorem HoistCtx.origPc_loop' (hc : HoistCtx) {j : Nat} (hj : j < hc.loop'.length) :
    hc.origPc (hc.pre.length + hc.hoisted.length + j) =
      hc.pre.length + origIndex hc.plan.mask j := by
  simp only [HoistCtx.origPc, Nat.add_sub_cancel_left]
  repeat (split <;> try omega)

private theorem HoistCtx.origPc_outside (hc : HoistCtx) {q : Nat}
    (hq : q ≤ hc.pre.length ∨ hc.pre.length + hc.hoisted.length + hc.loop'.length ≤ q) :
    hc.origPc q = q := by
  have hneL' : 0 < hc.loop'.length := (origIndex_last hc.chk.maskLen hc.chk.lastKept).1
  simp only [HoistCtx.origPc]
  rcases hq with hq | hq
  · rcases Nat.lt_or_eq_of_le hq with hlt | rfl
    · simp [hlt]
    · by_cases hH : 0 < hc.hoisted.length
      · simp [show ¬hc.pre.length < hc.pre.length by omega,
          show hc.pre.length < hc.pre.length + hc.hoisted.length by omega]
      · have h0 : hc.hoisted.length = 0 := by omega
        simp [h0, hneL', hc.origIndex_zero]
  · repeat (split <;> try omega)

/-- Hoisting context paired with a `Ranked` witness on `hc.code`. This is a mix: `hc`, `rank`,
and `span` are data, while `ranked` is proof-only evidence. -/
private structure RankedCtx where
  /-- checked hoisting context -/
  hc : HoistCtx
  /-- original ranking function -/
  rank : Nat → Nat
  /-- original rank upper bound -/
  span : Nat
  /-- `hc.code` is ranked by `rank` and `span` -/
  ranked : Ranked hc.code rank span

/-- Stepping across a contiguous gap `[a, b)` of hoisted pure instructions never increases
`rc.rank`. -/
private theorem rank_drop_chain (rc : RankedCtx) {a b : Nat} (hle : a ≤ b)
    (hlt : b < rc.hc.loop.length) (hgap : ∀ k, a ≤ k → k < b → rc.hc.plan.mask[k]? = some false) :
    rc.rank (rc.hc.pre.length + b) ≤ rc.rank (rc.hc.pre.length + a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hd1 : a + d < rc.hc.loop.length := by omega
    obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp (isSome_getElem?_iff.mpr hd1)
    have hDst :=
      checkHoistedSeq_dsts rc.hc.chk.hoistedOk ik
        (filterMask_get_false rc.hc.chk.maskLen hik (hgap (a + d) (by omega) (by omega)))
    have hltStep :=
      rc.ranked.falls (rc.hc.pre.length + (a + d)) ik (by rw [rc.hc.get_loop hd1, hik])
        (dstOf_isSome_charge hDst) (rc.hc.pre.length + (a + d) + 1)
        (by simp [dstOf_isSome_succs hDst])
        (by
          rw [show rc.hc.pre.length + (a + d) + 1 = rc.hc.pre.length + (a + (d + 1)) by omega,
            rc.hc.get_loop hlt]
          exact isSome_getElem?_iff.mpr hlt)
    have hle' := ih (by omega) (by omega) fun k hk1 hk2 => hgap k hk1 (by omega)
    rw [show rc.hc.pre.length + (a + (d + 1)) = rc.hc.pre.length + (a + d) + 1 by omega]
    exact Nat.le_trans (Nat.le_of_lt hltStep) hle'

/-- Any valid index outside the hoisted prefix maps via `origPc` to the identical instruction in
`hc.code`. -/
private theorem HoistCtx.code_at_origPc (hc : HoistCtx) {pc' : Nat} {instr' : Instr Nat}
    (hNotHoist : pc' < hc.pre.length ∨ hc.pre.length + hc.hoisted.length ≤ pc')
    (hpc' : hc.code'[pc']? = some instr') : hc.code[hc.origPc pc']? = some instr' := by
  have hsum := hc.midLen_eq
  simp only [List.length_append] at hsum
  rcases hNotHoist with hp1 | hge
  · rw [hc.origPc_outside (.inl (Nat.le_of_lt hp1)), ← hc.get_pre hp1, hpc']
  · by_cases hp3 : pc' < hc.pre.length + hc.hoisted.length + hc.loop'.length
    · let j := pc' - (hc.pre.length + hc.hoisted.length)
      have hj : j < hc.loop'.length := by omega
      have hlt := origIndex_lt hc.chk.maskLen hj
      obtain ⟨_, heq, _⟩ := origIndex_spec hc.chk.maskLen hj
      rw [show pc' = hc.pre.length + hc.hoisted.length + j by omega, hc.origPc_loop' hj,
        hc.get_loop hlt, ← heq]
      change hc.loop'[j]? = some instr'
      rw [← hc.get_loop' hj, show hc.pre.length + hc.hoisted.length + j = pc' by omega, hpc']
    · rw [hc.origPc_outside (.inr (Nat.le_of_not_lt hp3)), ← hc.get_post (by omega), hpc']

/-- Any valid index `pc'` in `hc.code'` has a valid original instruction at `hc.origPc pc'`. -/
private theorem HoistCtx.origPc_isSome (hc : HoistCtx) {pc' : Nat}
    (hval : (hc.code'[pc']?).isSome) : (hc.code[hc.origPc pc']?).isSome := by
  obtain ⟨instr', hpc'⟩ := Option.isSome_iff_exists.mp hval
  by_cases hH : hc.pre.length ≤ pc' ∧ pc' < hc.pre.length + hc.hoisted.length
  · have hEq : hc.origPc pc' = hc.pre.length := by
      simp [HoistCtx.origPc, show ¬pc' < hc.pre.length by omega, hH.2]
    obtain ⟨_, h⟩ := hc.chk.headerLabel
    have hne : 0 < hc.loop.length := (List.getElem?_eq_some_iff.mp h).1
    rw [hEq, show hc.pre.length = hc.pre.length + 0 by simp, hc.get_loop hne]
    exact isSome_getElem?_iff.mpr hne
  · rw [hc.code_at_origPc (by omega) hpc']
    rfl

/-- Any zero-charge jump edge from outside the hoisted prefix strictly decreases
`rc.hc.sr rc.rank`. -/
private theorem ranked_jump (rc : RankedCtx) (e : Opt.ZeroChargeEdge rc.hc.code')
    (hNotHoist : e.pc < rc.hc.pre.length ∨ rc.hc.pre.length + rc.hc.hoisted.length ≤ e.pc)
    (hNotFall : ¬(e.q = e.pc + 1 ∧ ∀ l, e.instr ≠ .jmp l)) :
    rc.hc.sr rc.rank e.q < rc.hc.sr rc.rank e.pc := by
  have hsum := rc.hc.midLen_eq
  simp only [List.length_append] at hsum
  have hOrig := rc.hc.code_at_origPc hNotHoist e.atPc
  obtain ⟨l, hl, hfl'⟩ := succ_jump_of_not_fall e.succ hNotFall
  have hfl'' : findLabel rc.hc.layout.newCode l = some e.q := by rwa [rc.hc.newCode_eq]
  have fallsLabel :
    ∀ {q}, findLabel rc.hc.code l = some q → rc.rank q < rc.rank (rc.hc.origPc e.pc) := fun hfl =>
    rc.ranked.falls _ e.instr hOrig e.ch0 _ (succs_of_jumpTarget (pc := rc.hc.origPc e.pc) hl hfl)
      (isSome_getElem?_iff.mpr (List.getElem?_eq_some_iff.mp (findLabel_get hfl)).1)
  refine rc.hc.sr_lt_of_rank_lt ?_
  cases rc.hc.findLabel_cases l with
  | inPre p hp h1
    h2 =>
    rw [Option.some.inj (hfl''.symm.trans h2), rc.hc.origPc_outside (.inl (Nat.le_of_lt hp))]
    exact fallsLabel (by rwa [← rc.hc.oldCode_eq])
  | inPost d h1 h2 =>
    have hqEq := Option.some.inj (hfl''.symm.trans h2)
    simp only [List.length_append] at hqEq
    rw [rc.hc.origPc_outside (.inr (by omega))]
    rw [rc.hc.oldCode_eq, show rc.hc.pre.length + rc.hc.loop.length + d = e.q by omega] at h1
    exact fallsLabel h1
  | inMid jt hjtLt h1 h2 =>
    rw [rc.hc.oldCode_eq] at h1
    have hlabT : rc.hc.loop[jt]? = some (.label l) := by
      rw [← rc.hc.get_loop hjtLt]
      exact findLabel_get h1
    have hmT := rc.hc.mask_true_of_label hjtLt hlabT
    rw [Option.some.inj (hfl''.symm.trans h2), HoistCtx.reloc, ← Nat.add_assoc,
      rc.hc.origPc_loop'
        (List.getElem?_eq_some_iff.mp (filterMask_get_keptBefore rc.hc.chk.maskLen hlabT hmT)).1,
      origIndex_keptBefore hmT]
    exact fallsLabel h1
  | absent _ h2 => exact nomatch hfl''.symm.trans h2

/-- Any zero-charge edge starting inside the hoisted prefix strictly decreases
`rc.hc.sr rc.rank`. -/
private theorem ranked_hoisted (rc : RankedCtx) (e : Opt.ZeroChargeEdge rc.hc.code')
    (hlo : rc.hc.pre.length ≤ e.pc) (hhi : e.pc < rc.hc.pre.length + rc.hc.hoisted.length) :
    rc.hc.sr rc.rank e.q < rc.hc.sr rc.rank e.pc := by
  have hmem : e.instr ∈ rc.hc.hoisted := by
    have hget := rc.hc.get_hoisted (show e.pc - rc.hc.pre.length < rc.hc.hoisted.length by omega)
    rw [show rc.hc.pre.length + (e.pc - rc.hc.pre.length) = e.pc by omega, e.atPc] at hget
    exact List.mem_of_getElem? hget.symm
  have hq' := e.succ
  rw [dstOf_isSome_succs (checkHoistedSeq_dsts rc.hc.chk.hoistedOk e.instr hmem) rc.hc.code' e.pc,
    List.mem_singleton] at hq'
  have hOrigEq : rc.hc.origPc (e.pc + 1) = rc.hc.origPc e.pc := by
    rw [show rc.hc.origPc e.pc = rc.hc.pre.length by
        simp [HoistCtx.origPc, show ¬e.pc < rc.hc.pre.length by omega, hhi]]
    by_cases hn : e.pc + 1 < rc.hc.pre.length + rc.hc.hoisted.length
    · simp [HoistCtx.origPc, show ¬e.pc + 1 < rc.hc.pre.length by omega, hn]
    · rw [show e.pc + 1 = rc.hc.pre.length + rc.hc.hoisted.length + 0 by omega,
        rc.hc.origPc_loop' (origIndex_last rc.hc.chk.maskLen rc.hc.chk.lastKept).1,
        rc.hc.origIndex_zero, Nat.add_zero]
  rw [hq', HoistCtx.sr, HoistCtx.sr, hOrigEq]
  simp only [HoistCtx.srOff]
  repeat (split <;> try omega)

/-- For any index `pc'` outside the hoisted prefix whose successor `pc' + 1` is valid, the
successor in `rc.hc.code` at `origPc pc' + 1` is valid and has rank at least
`rank (origPc (pc' + 1))`. -/
private theorem origPc_succ_rank_le (rc : RankedCtx) {pc' : Nat}
    (hNotHoist : pc' < rc.hc.pre.length ∨ rc.hc.pre.length + rc.hc.hoisted.length ≤ pc')
    (hval : (rc.hc.code'[pc' + 1]?).isSome) :
    (rc.hc.code[rc.hc.origPc pc' + 1]?).isSome ∧
      rc.rank (rc.hc.origPc (pc' + 1)) ≤ rc.rank (rc.hc.origPc pc' + 1) := by
  have hsum := rc.hc.midLen_eq
  simp only [List.length_append] at hsum
  by_cases hLoop :
    rc.hc.pre.length + rc.hc.hoisted.length ≤ pc' ∧
      pc' < rc.hc.pre.length + rc.hc.hoisted.length + rc.hc.loop'.length
  · let P := rc.hc.pre.length
    let j := pc' - (P + rc.hc.hoisted.length)
    let i := origIndex rc.hc.plan.mask j
    have hj : j < rc.hc.loop'.length := by omega
    rw [show rc.hc.origPc pc' = P + i
        by
        rw [show pc' = P + rc.hc.hoisted.length + j by omega]
        exact rc.hc.origPc_loop' hj]
    rcases Nat.lt_or_ge (j + 1) rc.hc.loop'.length with hj1 | hj1
    · have hlt1 : origIndex rc.hc.plan.mask (j + 1) < rc.hc.loop.length :=
        origIndex_lt rc.hc.chk.maskLen hj1
      have hStep := origIndex_lt_succ (mask := rc.hc.plan.mask) j
      have hi1Lt : i + 1 < rc.hc.loop.length := by
        dsimp only [i]
        omega
      refine
        ⟨by
          rw [show P + i + 1 = P + (i + 1) by omega, rc.hc.get_loop hi1Lt]
          exact isSome_getElem?_iff.mpr hi1Lt, ?_⟩
      rw [show pc' + 1 = P + rc.hc.hoisted.length + (j + 1) by omega, rc.hc.origPc_loop' hj1,
        show P + i + 1 = P + (i + 1) by omega]
      exact rank_drop_chain rc (by omega) hlt1 fun k hk1 hk2 => origIndex_gap_false (by omega) hk2
    · have hiEnd : i + 1 = rc.hc.loop.length := by
        rw [show i = origIndex rc.hc.plan.mask j from rfl, show j = rc.hc.loop'.length - 1 by omega]
        exact (origIndex_last rc.hc.chk.maskLen rc.hc.chk.lastKept).2
      rw [rc.hc.origPc_outside (.inr (by omega)), show pc' + 1 = P + i + 1 by omega]
      exact
        ⟨by
          rw [show P + i + 1 = pc' + 1 by omega, ← rc.hc.get_post (by omega)]
          exact hval, Nat.le_refl _⟩
  · have hOut :
      pc' < rc.hc.pre.length ∨
        rc.hc.pre.length + rc.hc.hoisted.length + rc.hc.loop'.length ≤ pc' := by
      omega
    have hNextOut :
      pc' + 1 ≤ rc.hc.pre.length ∨
        rc.hc.pre.length + rc.hc.hoisted.length + rc.hc.loop'.length ≤ pc' + 1 :=
      hOut.imp (by omega) (by omega)
    rw [rc.hc.origPc_outside (hOut.imp Nat.le_of_lt id), rc.hc.origPc_outside hNextOut]
    exact
      ⟨by
        rw [← rc.hc.origPc_outside hNextOut]
        exact rc.hc.origPc_isSome hval, Nat.le_refl _⟩

/-- Any zero-charge fallthrough edge from outside the hoisted prefix strictly decreases
`rc.hc.sr rc.rank`. -/
private theorem ranked_fall (rc : RankedCtx) (e : Opt.ZeroChargeEdge rc.hc.code')
    (hNotHoist : e.pc < rc.hc.pre.length ∨ rc.hc.pre.length + rc.hc.hoisted.length ≤ e.pc)
    (hqEq : e.q = e.pc + 1) : rc.hc.sr rc.rank e.q < rc.hc.sr rc.rank e.pc := by
  by_cases hnj : ∀ l, e.instr ≠ .jmp l
  · have hOrig := rc.hc.code_at_origPc hNotHoist e.atPc
    have hsucc : rc.hc.origPc e.pc + 1 ∈ e.instr.succs rc.hc.code (rc.hc.origPc e.pc) :=
      succ_fall_through
        (by
          rw [← hqEq]
          exact e.succ)
        hnj
    obtain ⟨hval, hle⟩ :=
      origPc_succ_rank_le rc hNotHoist
        (by
          rw [← hqEq]
          exact e.valid)
    rw [hqEq]
    exact
      rc.hc.sr_lt_of_rank_lt
        (Nat.lt_of_le_of_lt hle (rc.ranked.falls _ e.instr hOrig e.ch0 _ hsucc hval))
  · exact ranked_jump rc e hNotHoist fun h => hnj h.2

/-- A step accepted by `LicmCheck.checkStep` preserves `Lin.Ranked`. -/
public theorem checkStep_ranked {code code' : List (Instr Nat)} {plan : LoopPlan}
    (ok : checkStep code plan = .ok code') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) : ∃ rank' span', Ranked code' rank' span' := by
  let rc : RankedCtx := ⟨⟨code, plan, code', checkStep_ok ok⟩, rank, span, ranked⟩
  refine
    ⟨rc.hc.sr rank, span * (rc.hc.hoisted.length + 2),
      Opt.ranked_of_edges
        (fun pc' _ hpc' => by
          obtain ⟨i0, hi0⟩ :=
            Option.isSome_iff_exists.mp
              (rc.hc.origPc_isSome
                (by
                  rw [hpc']
                  rfl))
          exact Opt.scaled_add_lt (rc.ranked.below _ i0 hi0) (rc.hc.srOff_le pc'))
        fun e => ?_⟩
  by_cases hHoist : rc.hc.pre.length ≤ e.pc ∧ e.pc < rc.hc.pre.length + rc.hc.hoisted.length
  · exact ranked_hoisted rc e hHoist.1 hHoist.2
  · have hNotHoist : e.pc < rc.hc.pre.length ∨ rc.hc.pre.length + rc.hc.hoisted.length ≤ e.pc := by
      omega
    by_cases hq : e.q = e.pc + 1
    · exact ranked_fall rc e hNotHoist hq
    · exact ranked_jump rc e hNotHoist fun h => hq h.1

end Ranked

end Millipede.Backend.LicmSound

module

public import Millipede.Link.SrcOpenRef
public import Millipede.Link.SrcConv
public import Millipede.Link.ModuleOf
public import Millipede.Link.SrcConvHook

@[expose] public section

/-!
# The Core answer of a reference export from its end state

A run of a reference export's code ends in a state that holds the Core result (`RefEnd`): its
world, the declared result's words, each `&mut` referent's final value, and the lent bytes it does
not write. A caller observes the run through an outcome that keeps the run's bytes in the writable
lent ranges and its own bytes elsewhere (`endOf`). This file shows that this outcome is the answer
that the export's contract asks for (`CoreAnswersC`), for an export whose result comes back in
words and whose reference parameters lend the whole of their types.

Theorem map:
- `RModes.outsDenote_of_outsAt`: the `&mut` referents read in the frame hold the final values as the
  contract reads them from the parameter words (`OutsDenote` of `mutParams`), in every memory that
  agrees on the writable ranges.
- `refRanges_modes`, `argRanges_reverse_noSlice`: the ranges that a reference function's parameters lend,
  read in parameter order (`refRanges`) or from C's argument words as its signature reads them
  (`argRanges` of the reversed kinds), are the same ranges.
- `RefDef.lentKeep`: the writable ranges that the signature of a reference function reads off its C
  argument words (`SigConv.lent`) are exactly the writable lent ranges of its contract (`LentKeep`),
  from the two lemmas above and `cArgWords_ones`.
- `RefEnd.answersC`: the claim above, from `RefEnd`'s fields, `endOf`, `wordsRel_retSlots` and
  `RModes.outsDenote_of_outsAt`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The export source of the reference function `d` with precondition `req`: the function
`d.toFnDef` and the parameter kinds that its modes spell. This is data. -/
def _root_.Millipede.RefDef.src (d : RefDef) (req : Env d.params → Prop) : ExportSrc :=
  ⟨d.toFnDef, d.modes.paramKinds, req⟩

/-- The bytes of the whole referent of each parameter of modes `modes`, and 0 for an owned
parameter. This is data. -/
def _root_.Millipede.RModes.wholeSizes : {ps os : List Ty} → RModes ps os → List Nat
  | _, _, .nil => []
  | _, _, .own m => 0 :: m.wholeSizes
  | _, _, .shr (t := t) m => t.size :: m.wholeSizes
  | _, _, .mut (t := t) m => t.size :: m.wholeSizes

/-- The convention of reference function `d` when every owned parameter is a word and every
reference parameter lends its whole referent: the kinds `RModes.paramKinds`, the sizes
`RModes.wholeSizes`, and the declared result's way. This is data. -/
def _root_.Millipede.RefDef.wholeConv (d : RefDef) : SigConv :=
  ⟨d.modes.paramKinds, d.modes.wholeSizes, RetWay.ofRef d.ret, d.ret.size⟩

/-- The parameter kinds of modes `modes` hold no slice. -/
theorem _root_.Millipede.RModes.paramKinds_noSlice : ∀ {ps os : List Ty} (modes : RModes ps os),
    ∀ k ∈ modes.paramKinds, ∀ m, k ≠ .slice m
  | _, _, .nil => by simp [RModes.paramKinds]
  | _, _, .own m | _, _, .shr m | _, _, .mut m => by
    simpa [RModes.paramKinds] using m.paramKinds_noSlice

/-- The convention of the reference export `d` whose declared result comes back in words. This is
data. -/
abbrev _root_.Millipede.RefDef.wordConv (d : RefDef) (req : Env d.params → Prop) : ExportConv :=
  .ofRef (d.src req) rfl .words

/-- The `&mut` referents that a frame `G` addresses hold the final values `vs` when the referents
are whole (`RModes.OutsAt` with no extent), and then the contract's reading of them from the
parameter words in `G` (`OutsDenote` of `mutParams`) holds in every memory `m'` that agrees with
`m` on the writable lent ranges. -/
theorem _root_.Millipede.RModes.outsDenote_of_outsAt {G : Frame} {m m' : Heap} :
    ∀ {ps os : List Ty} (modes : RModes ps os) (j : Nat) (vs : (Ty.tup os).carrier),
      modes.OutsAt G m (fun _ => none) j vs →
      (∀ b n, (b, n, true) ∈ refRanges ps modes.paramKinds (slotArgs G ps.length) →
        ∀ i, i < n → m' (UInt64.ofNat (b + i)) = m (UInt64.ofNat (b + i))) →
      OutsDenote m' (mutParams ps modes.paramKinds (slotArgs G ps.length)) os vs
  | _, _, .nil, _, _, _, _ => by simp [OutsDenote, mutParams]
  | _, _, .own (ps := ts) md, j, vs, ho, hm => by
    simp only [RModes.paramKinds, slotArgs_succ, List.length_cons, mutParams, refRanges,
      ParamKind.isMut, ParamKind.words, ParamKind.range, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.drop_succ_cons, List.drop_zero,
      Option.map_none, Option.toList_none] at hm ⊢
    exact md.outsDenote_of_outsAt (j + 1) vs ho hm
  | _, _, .shr (ps := ts) md, j, vs, ho, hm => by
    simp only [RModes.paramKinds, slotArgs_succ, List.length_cons, mutParams, refRanges,
      ParamKind.isMut, ParamKind.words, ParamKind.range, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      Option.map_some, Option.toList_some, List.cons_append, List.mem_cons] at hm ⊢
    exact md.outsDenote_of_outsAt (j + 1) vs ho fun b n hb => hm b n (Or.inr hb)
  | _, _, .mut (t := t) (ps := ts) md, j, vs, ho, hm => by
    simp only [RModes.paramKinds, slotArgs_succ, List.length_cons, mutParams, refRanges,
      ParamKind.isMut, ParamKind.words, ParamKind.range, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
      RModes.OutsAt, OutsDenote] at hm ho ⊢
    obtain ⟨⟨B, hB, hrd⟩, ho⟩ := ho
    refine ⟨⟨B, hB, ?_⟩, md.outsDenote_of_outsAt (j + 1) vs.2 ho fun b n hb => hm b n (Or.inr hb)⟩
    -- the referent is whole, so its bytes are the whole representation, read alike in `m'`
    have hv : viewBytes t none = t.size := rfl
    rw [hv, List.take_of_length_le (by rw [Data.reprBytes_length hB]; exact Nat.le_refl _)] at hrd
    rw [← hrd]
    exact rd_congr fun i hi => hm _ _ (Or.inl rfl) i hi

/-- The address ranges `L`, as an outcome keeps them (`Outcome.keep`), are exactly the bytes of the
writable ranges among `ranges`, none of which wraps. This is proof-only evidence. -/
structure LentKeep (L : List (UInt64 × Nat)) (ranges : List (Nat × Nat × Bool)) : Prop where
  /-- every byte of a writable range is in `L` -/
  covers : ∀ b n, (b, n, true) ∈ ranges → ∀ i, i < n →
    (L.any fun r => (UInt64.ofNat (b + i) - r.1).toNat < r.2) = true
  /-- every byte in `L` is in a writable range -/
  within : ∀ a : UInt64, (L.any fun r => (a - r.1).toNat < r.2) = true →
    ∃ b n, (b, n, true) ∈ ranges ∧ InR b n a.toNat

/-- Ranges lent by parameters none of which is a slice split at a join of the parameters: those of
the first parameters are read off their own words, one word per parameter. -/
theorem argRanges_append_noSlice : ∀ {ks₁ : List ParamKind} {ns₁ : List Nat} {ws₁ : List UInt64}
    (ks₂ : List ParamKind) (ns₂ : List Nat) (ws₂ : List UInt64), (∀ k ∈ ks₁, ∀ m, k ≠ .slice m) →
    ns₁.length = ks₁.length → ws₁.length = ks₁.length →
    argRanges (ks₁ ++ ks₂) (ns₁ ++ ns₂) (ws₁ ++ ws₂) = argRanges ks₁ ns₁ ws₁ ++ argRanges ks₂ ns₂ ws₂
  | [], [], [], _, _, _, _, _, _ => by simp [argRanges]
  | k :: ks₁, n :: ns₁, w :: ws₁, ks₂, ns₂, ws₂, h, hn, hw => by
    have hk : k.words = 1 := by cases k <;> rfl
    have hs : ∀ m, k ≠ .slice m := h k List.mem_cons_self
    have ih := argRanges_append_noSlice (ks₁ := ks₁) (ns₁ := ns₁) (ws₁ := ws₁) ks₂ ns₂ ws₂
      (fun k hk => h k (List.mem_cons_of_mem _ hk)) (by simpa using hn) (by simpa using hw)
    simp only [List.cons_append, argRanges, hk, List.drop_one, List.tail_cons, ih, List.append_assoc]
    congr 1
    rcases k with _ | m | m
    · simp_all [ParamKind.words]
    · simp_all [ParamKind.words]
    · exact absurd rfl (hs m)
  | [], _ :: _, _, _, _, _, _, hn, _ | [], _, _ :: _, _, _, _, _, _, hw
  | _ :: _, [], _, _, _, _, _, hn, _ | _ :: _, _ :: _, [], _, _, _, _, _, hw => by simp_all

/-- Ranges lent by parameters none of which is a slice, read with the parameters and their words
reversed, are the same ranges in reverse order. -/
theorem argRanges_reverse_noSlice : ∀ {ks : List ParamKind} {ns : List Nat} {ws : List UInt64},
    (∀ k ∈ ks, ∀ m, k ≠ .slice m) → ns.length = ks.length → ws.length = ks.length →
    argRanges ks.reverse ns.reverse ws.reverse = (argRanges ks ns ws).reverse
  | [], _, _, _, _, _ => by simp [argRanges]
  | k :: ks, n :: ns, w :: ws, h, hn, hw => by
    have hk : k.words = 1 := by cases k <;> rfl
    have hs : ∀ m, k ≠ .slice m := h k List.mem_cons_self
    have h' : ∀ k ∈ ks, ∀ m, k ≠ .slice m := fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.reverse_cons]
    rw [argRanges_append_noSlice [k] [n] [w] (fun k hk => h' k (List.mem_reverse.1 hk)) (by simpa using hn)
      (by simpa using hw),
      argRanges_reverse_noSlice h' (by simpa using hn) (by simpa using hw)]
    simp only [argRanges, hk, List.drop_one, List.tail_cons, List.reverse_append, List.append_nil]
    rcases k with _ | m | m
    · simp_all [ParamKind.words]
    · simp_all [ParamKind.words]
    · exact absurd rfl (hs m)
  | _ :: _, [], _, _, hn, _ | _ :: _, _ :: _, [], _, _, hw => by simp_all

/-- The ranges that the parameters of modes `modes` lend, in parameter order, are those that the
kinds and referent sizes of the modes read off the same words, with each address as a number. -/
theorem refRanges_modes : ∀ {ps os : List Ty} (modes : RModes ps os) (ws : List UInt64),
    ws.length = ps.length →
    refRanges ps modes.paramKinds ws =
      (argRanges modes.paramKinds modes.wholeSizes ws).map fun r => (r.1.toNat, r.2.1, r.2.2)
  | _, _, .nil, _, _ => by simp [refRanges, argRanges, RModes.paramKinds]
  | _, _, .own m, w :: ws, h | _, _, .shr m, w :: ws, h | _, _, .mut m, w :: ws, h => by
    simp only [RModes.paramKinds, RModes.wholeSizes, refRanges, argRanges, ParamKind.words,
      List.drop_one, List.tail_cons, List.take_one, List.head?_cons, Option.toList_some,
      refRanges_modes m ws (by simpa using h), List.map_append]
    simp [ParamKind.range, ParamKind.isMut]
  | _, _, .own _, [], h | _, _, .shr _, [], h | _, _, .mut _, [], h => by simp at h

/-- The writable ranges that the signature of a reference function `d` whose result comes back in
words and whose signature lends whole referents (`RefDef.wholeConv`) reads off its C argument words (`SigConv.lent` of `RefDef.conv`) are exactly the writable
ranges that its contract lends from the parameter words `ws`, when no lent range wraps. Both read
the same ranges, in reverse order (`refRanges_modes`, `argRanges_reverse_noSlice`), and a byte of a
range that does not wrap is its address plus an offset below its size. -/
theorem RefDef.lentKeep {d : RefDef} {req : Env d.params → Prop} (hwr : Flat.refWordRet d.ret = true)
    (hwh : d.conv = d.wholeConv)
    {ws : List UInt64} (hws : ws.length = d.params.length) (rp : UInt64)
    (hnw : ∀ b n m, (b, n, m) ∈ (d.wordConv req).lent ws rp → b + n ≤ 2 ^ 64) :
    LentKeep (d.conv.lent ((d.wordConv req).cArgs ws rp)) ((d.wordConv req).lent ws rp) := by
  -- both sides list the ranges of `argRanges` over the parameter words
  have hk := d.modes.paramKinds_words
  have hkl := d.modes.paramKinds_length
  have hsl : d.modes.wholeSizes.length = d.params.length := by
    have : ∀ {ps os : List Ty} (m : RModes ps os), m.wholeSizes.length = ps.length := by
      intro ps os m; induction m <;> simp_all [RModes.wholeSizes]
    exact this _
  have hc : (d.wordConv req).cArgs ws rp = ws.reverse := by
    simp only [ExportConv.cArgs, RefDef.wordConv, ExportConv.ofRef, RefDef.src]
    rw [(cArgWords_ones _ ws hk).2, hkl, List.take_of_length_le (by omega)]
  have hl : (d.wordConv req).lent ws rp =
      (argRanges d.modes.paramKinds d.modes.wholeSizes ws).map fun r => (r.1.toNat, r.2.1, r.2.2) := by
    simp only [ExportConv.lent, ExportConv.resRange, RefDef.wordConv, ExportConv.ofRef, RefDef.src,
      RefDef.toFnDef, List.append_nil]
    exact refRanges_modes d.modes ws hws
  have hL : ∀ a n, (a, n) ∈ d.conv.lent ws.reverse ↔
      (a, n, true) ∈ argRanges d.modes.paramKinds d.modes.wholeSizes ws := by
    intro a n
    have hret : d.conv.ret = .words := by simp [RefDef.conv, RetWay.ofRef, hwr]
    simp only [SigConv.lent, SigConv.ranges, hret]
    rw [hwh]; simp only [RefDef.wholeConv]
    rw [argRanges_reverse_noSlice d.modes.paramKinds_noSlice (by omega) (by omega)]
    simp only [List.mem_filterMap, List.mem_reverse]
    constructor
    · rintro ⟨⟨a', n', m⟩, hr, he⟩
      cases m <;> simp_all
    · intro h; exact ⟨(a, n, true), h, by simp⟩
  rw [hc, hl]
  constructor
  · -- a byte of a writable range lies in its range of the signature
    intro b n hb i hi
    obtain ⟨⟨a, n', m⟩, hr, he⟩ := List.mem_map.1 hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hw := hnw _ _ _ (by rw [hl]; exact hb)
    refine List.any_eq_true.2 ⟨(a, _), (hL a _).2 hr, ?_⟩
    simp only [decide_eq_true_eq]
    have : (UInt64.ofNat (a.toNat + i) - a).toNat = i := by
      rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
    omega
  · -- a byte of a range of the signature lies in a writable range
    intro x hx
    obtain ⟨⟨a, n⟩, hr, hin⟩ := List.any_eq_true.1 hx
    simp only [decide_eq_true_eq] at hin
    have hr' := (hL a n).1 hr
    have hw := hnw a.toNat n true (by rw [hl]; exact List.mem_map.2 ⟨_, hr', rfl⟩)
    refine ⟨a.toNat, n, List.mem_map.2 ⟨_, hr', rfl⟩, ?_⟩
    simp only [InR]
    by_cases hle : a ≤ x
    · rw [UInt64.toNat_sub_of_le _ _ hle] at hin
      have := UInt64.le_iff_toNat_le.1 hle; omega
    · have hlt : x.toNat < a.toNat := by simpa [UInt64.le_iff_toNat_le] using hle
      have : (x - a).toNat = 2 ^ 64 - a.toNat + x.toNat := by
        rw [UInt64.toNat_sub]; omega
      omega

/-- The outcome that a caller observes of a run of a reference export `d` whose end holds the Core
result (`RefEnd`) is the answer of the export's contract (`CoreAnswersC`). The export returns its
declared result in words, its reference parameters lend the whole of their types, the parameter
words are those in the frame slots of the entry frame `G`, and the outcome keeps the run's bytes
exactly in the writable lent ranges (`LentKeep`).
The world is the Core world. In a running world the returned words hold the declared result
(`wordsRel_retSlots`, Millipede/Link/SrcRet.lean), the run's bytes in the `&mut` referents hold their final values
(`RModes.outsDenote_of_outsAt`), and every other byte is the caller's, by `Outcome.keep`. -/
theorem RefEnd.answersC {d : RefDef} {req : Env d.params → Prop} {start : Millipede.Start}
    {lent : List Block} {G : Frame} {s : Flat.State} {oracle : Oracle} {env : Env d.params} {w : World}
    (hwr : refWordRet d.ret = true)
    (E : RefEnd d start lent (fun _ => none) G
      (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w) s)
    {L : List (UInt64 × Nat)} {h : Heap} (n : Nat) (rp : UInt64)
    (hL : LentKeep L ((d.wordConv req).lent (slotArgs G d.params.length) rp)) :
    CoreAnswersC (d.wordConv req) oracle env (slotArgs G d.params.length) rp h w
      (endOf L h n ⟨(retSlots RX d.ret.slotN).map (·.eval s.frame), s.mem, s.world⟩) := by
  have hrp : resPtr d.ret = false := by simp [resPtr, hwr]
  have hA : d.argFrame G = G := by simp [RefDef.argFrame, hrp]
  have hlent : (d.wordConv req).lent (slotArgs G d.params.length) rp =
      refRanges d.params d.modes.paramKinds (slotArgs G d.params.length) := by
    simp [RefDef.wordConv, ExportConv.lent, ExportConv.resRange, ExportConv.ofRef, RefDef.src, RefDef.toFnDef]
  rw [hlent] at hL
  -- the outcome's world is the run's, which is the Core world
  have hworld : (endOf L h n ⟨(retSlots RX d.ret.slotN).map (·.eval s.frame), s.mem, s.world⟩).world =
      (d.body.denote oracle .nil env w).2 := by
    rw [endOf_world]; show s.world = _; rw [E.world, Exp.exec_world]
  refine ⟨hworld, fun hr => ?_, fun hr => ?_, fun hr a hno => ?_⟩
  all_goals
    have hrun : s.world.halted = false := by rw [endOf_world] at hr; exact hr
    have hrunR : (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env
      w).world.halted = false := by rw [← E.world]; exact hrun
  · -- the returned words hold the declared result
    have hW := wordsRel_retSlots (E.words hrunR hwr)
    rw [Exp.exec_val] at hW
    simp only [ExportConv.RetAt, endOf_rets_running (o' := ⟨_, s.mem, s.world⟩) hrun]
    exact ⟨(retSlots_eval s.frame RX d.ret.slotN).1, hW⟩
  · -- the `&mut` referents hold their final values in the kept bytes
    have hO := E.outs hrunR
    rw [hA, Exp.exec_val] at hO
    simp only [endOf, hrun, Bool.false_eq_true, ↓reduceIte, Outcome.keep]
    exact d.modes.outsDenote_of_outsAt 0 _ hO fun b m hb i hi => by
      simp only [hL.covers b m hb i hi, ite_true]
  · -- a byte outside the writable ranges is the caller's
    simp only [endOf, hrun, Bool.false_eq_true, ↓reduceIte, Outcome.keep]
    split
    · next hin =>
      obtain ⟨b, m, hb, hbr⟩ := hL.within a hin
      exact absurd hbr (hno b m (by rw [hlent]; exact hb))
    · rfl

end Millipede.Comp.X64

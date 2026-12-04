module

public import Millipede.Link.SrcOpenRef
public import Millipede.Link.SrcConv
public import Millipede.Link.ModuleOf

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
- `RefEnd.answersC`: the claim above, from `RefEnd`'s fields, `endOf`, `wordsRel_retSlots` and
  `RModes.outsDenote_of_outsAt`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The export source of the reference function `d` with precondition `req`: the function
`d.toFnDef` and the parameter kinds that its modes spell. This is data. -/
def _root_.Millipede.RefDef.src (d : RefDef) (req : Env d.params → Prop) : ExportSrc :=
  ⟨d.toFnDef, d.modes.paramKinds, req⟩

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

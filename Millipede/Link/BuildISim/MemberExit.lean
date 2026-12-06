module

public import Millipede.Link.BuildISim.MemberRunEnds

@[expose] public section

/-!
# The exit of a function that returns its result in words

A function compiled for a key of `fnKey` whose convention returns the result in registers ends its
lowered body with the result either already in the frame slots from the free slot (tail mode
`.word`) or as bytes at the destination in its frame (tail mode `.none`). In the second case the
rest of the key's code loads those bytes into the slots from `RX`. Either way the pending return
hands back words that hold the result.

## Theorem map

- `WordsRel.retSlots`: the operands `retSlots K n` read the slots from `K`.
- `fnKey_rest_words`: from the end of the lowered body of a key that returns in words, the rest of
  the key's code reaches the pending return with the result in the returned words, by
  `ldSlots_words` for tail mode `.none`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod Millipede.Flat

/-- The words of the operands `retSlots K t.slotN` in frame `f` hold a value that the slots from
`K` hold, from slot zero of the frame they form. -/
theorem WordsRel.retSlots {t : Ty} {v : t.carrier} {f : Frame} {K : Nat} (h : WordsRel t v f K) :
    ((retSlots K t.slotN).map (·.eval f)).length = t.slotN ∧
      WordsRel t v (Frame.ofList ((retSlots K t.slotN).map (·.eval f))) 0 := by
  refine ⟨by simp [Flat.retSlots], ?_⟩
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩
  rw [← wordsAt_iff.1 hW j hj]
  simp [Frame.ofList, Flat.retSlots, hj]

/-- From the end of the lowered body of a function whose key `fnKey tg none body` returns the
result in words, the rest of the key's code reaches the pending return, keeping memory, world,
clock and blocks, with the returned words holding the result `v` that the tail mode left
(`TQ`). In tail mode `.word` nothing runs; in tail mode `.none` the key loads the result's bytes
at the destination into the slots from `RX` (`ldSlots_words`). -/
theorem fnKey_rest_words {run : RunSetting} {tg : CallTarget} {fnSigs : List FSig} {s : FSig}
    {body : Exp fnSigs s.params s.ret} (hp : tg.conv.retPtr = false)
    {G : Frame} {st : State} {v : s.ret.carrier} {bp : Nat} {locs : List Loc} {S : List SI}
    (hcur : st.cur = .skip)
    (hkont : st.kont = memberRest (fnKey tg none body) ++ [.ret (fnKey tg none body).ret 0 G])
    (hw : st.world.halted = false) (hbp : st.frame BP = UInt64.ofNat bp)
    (hQ : TQ (fnKey tg none body).tm bp (fnKey tg none body).d locs S s.ret v st.frame st.mem)
    (hslot : s.ret.slotTy = true ∨ s.ret.slotN = 0)
    (hcov : st.blocks.Covers (bp + (fnKey tg none body).d) (bp + (fnKey tg none body).d + s.ret.size))
    (hU : bp + (fnKey tg none body).d + s.ret.size ≤ UInt64.size) :
    ReachLG run st (fun st' => st'.cur = .skip ∧ st'.kont = [.ret (fnKey tg none body).ret 0 G] ∧
      st'.mem = st.mem ∧ st'.world = st.world ∧ st'.clock = st.clock ∧ st'.blocks = st.blocks ∧
      ((fnKey tg none body).ret.map (·.eval st'.frame)).length = s.ret.slotN ∧
      WordsRel s.ret v (Frame.ofList ((fnKey tg none body).ret.map (·.eval st'.frame))) 0) := by
  obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := st
  simp only at hcur hkont hw hbp hQ hcov hU ⊢
  subst hcur hkont
  by_cases hc : body.Conf (.word FR) = true
  · -- tail mode `.word`: the result is in the slots the return reads, and nothing runs
    simp only [fnKey, memberRest, TQ, hp, hc, Bool.not_false, Bool.and_true, ite_true, Bool.false_or,
      Option.map_none, Option.getD_none, Bool.false_eq_true, ite_false, resultExit, List.append_nil,
      List.isEmpty_nil, List.nil_append, Bool.true_and, Bool.false_and] at hQ ⊢
    exact ReachLG.refl ⟨rfl, rfl, rfl, rfl, rfl, rfl, WordsRel.retSlots hQ⟩
  · -- tail mode `.none`: the key loads the result's bytes into the slots from `RX`
    simp only [fnKey, memberRest, TQ, hp, hc, Bool.not_false, Bool.and_false, ite_false, Bool.false_or,
      Option.map_none, Option.getD_none, Bool.false_eq_true, resultExit, List.append_nil,
      List.isEmpty_nil, List.nil_append, Bool.true_and, Bool.false_and, Nat.add_sub_cancel_left, Nat.add_zero, List.append_nil,
      List.singleton_append, List.cons_append] at hQ hcov hU ⊢
    obtain ⟨f', hr, -, hW⟩ : ∃ f', Reaches run blocks (ldSlots (scalarWidth s.ret.size) RX (.slot BP)
        (ptrFrame tg.conv.wordParam s.params 0) s.ret.slotN) frame mem f' mem ∧
        (∀ x, (x < RX ∨ RX + s.ret.slotN ≤ x) → f' x = frame x) ∧ WordsRel s.ret v f' RX := by
      rcases hslot with ht | h0
      · exact ldSlots_words ht hbp (by decide) hQ hcov hU
      · obtain ⟨f', hr, hout, -⟩ := ldSlots_reach (run := run) (bl := blocks) (scalarWidth s.ret.size) 0
          (K := RX) (o := ptrFrame tg.conv.wordParam s.params 0) hbp (by decide) (fun j hj => absurd hj (by omega))
        exact ⟨f', h0 ▸ hr, h0 ▸ hout, _, hQ, by rw [h0]; trivial⟩
    refine ReachLG.step' hw ?_
    simp only [exec1]
    exact (hr blocks rfl rfl rfl _ world clock hw).mono fun _ e => by
      subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, WordsRel.retSlots hW⟩

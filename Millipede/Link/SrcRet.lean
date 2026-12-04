module

public import Millipede.Link.SrcHoist
public import Millipede.Link.SrcLin

@[expose] public section

/-!
# The return convention of an export

An export returns its result in words, so it is lowered in the word tail mode `calleeTm` of its
body, and the function's `ret` reads the result's words from the slots from the callee's first
free slot. `ExportSrc.RetAt` states this convention of an outcome, and this module shows that it is
the lowering's postcondition read through the return operands, so `CoreAnswers.rets` asks only
what the lowering gives.

Theorem map:
- `wordsRel_retSlots`: a value in the scratch slots from `k` is the value of the returned words.
- `ExportSrc.retAt_of_tq`: the lowering's postcondition `TQ` for the body in mode `calleeTm`, read
  through the function's return operands `calleeRetOps`, is `ExportSrc.RetAt`.
- `retSlots_of_words`: words that hold a value are the scratch slots of some frame that holds it.
- `ExportSrc.tq_of_retAt`: the converse of `ExportSrc.retAt_of_tq`, which gives a final callee frame
  meeting `TQ` from an outcome meeting `ExportSrc.RetAt`, by `retSlots_of_words`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-- A value held in the scratch slots from `k` of a frame is held, from slot 0, by the frame of the
words that those slots return. -/
theorem wordsRel_retSlots {t : Ty} {v : t.carrier} {fr : Flat.Frame} {k : Nat} (h : WordsRel t v fr k) :
    WordsRel t v (Flat.Frame.ofList ((Flat.retSlots k t.slotN).map (Flat.Operand.eval fr))) 0 := by
  obtain ⟨B, hB, hW⟩ := h
  have hl := Flat.retSlots_eval fr k t.slotN
  refine ⟨B, hB, Flat.wordsAt_iff.2 fun j hj => ?_⟩
  rw [Nat.zero_add, ← Flat.wordsAt_iff.1 hW j hj, ← hl.2 j hj]
  rfl

/-- The lowering's postcondition for a word-returning export's body in its tail mode `calleeTm`
gives the return convention `ExportSrc.RetAt` of the outcome that reads the function's return
operands in the final frame. Slot `j` of the returned list is slot `firstFree + j` of the frame. -/
theorem ExportSrc.retAt_of_tq (src : ExportSrc) (hwr : src.fn.body.wordRet = true) {bp : Nat}
    {locs : List Flat.Loc} {S : List Flat.SI} {v : src.fn.ret.carrier} {fr : Flat.Frame}
    {bytes : Flat.Heap} (w : World)
    (hq : TQ (calleeTm src.fn.body) bp (callFrame src.fn.body).paramBytes locs S src.fn.ret v fr bytes) :
    src.RetAt v ⟨(calleeRetOps src.fn.body).map (·.eval fr), bytes, w⟩ := by
  unfold ExportSrc.RetAt calleeRetOps
  unfold calleeTm at hq
  simp only [hwr, ite_true, TQ] at hq ⊢
  exact ⟨(Flat.retSlots_eval fr _ _).1, wordsRel_retSlots hq⟩

/-- Words that hold a value as `RetAt` reads them are the scratch slots from `k` of some frame, which
holds the value there. -/
theorem retSlots_of_words {t : Ty} {v : t.carrier} {rets : List UInt64} (k : Nat)
    (hlen : rets.length = t.slotN) (hW : WordsRel t v (Flat.Frame.ofList rets) 0) :
    ∃ fr : Flat.Frame, (Flat.retSlots k t.slotN).map (Flat.Operand.eval fr) = rets ∧ WordsRel t v fr k := by
  obtain ⟨B, hB, hW⟩ := hW
  let fr : Flat.Frame := Flat.Frame.writes Flat.Frame.zero k rets
  have hl := Flat.retSlots_eval fr k t.slotN
  have hat : ∀ j, j < t.slotN → fr (k + j) = rets.getD j 0 :=
    fun j hj => Flat.Frame.writes_at _ _ _ _ (by omega)
  refine ⟨fr, ?_, B, hB, Flat.wordsAt_iff.2 fun j hj => ?_⟩
  · apply List.ext_getElem (by rw [hl.1, hlen])
    intro j h1 h2
    have := hl.2 j (by rw [← hl.1]; exact h1)
    rw [List.getElem_eq_getD 0, this, hat j (by rw [← hl.1]; exact h1), ← List.getElem_eq_getD 0]
  · rw [hat j hj, ← Flat.wordsAt_iff.1 hW j hj, Nat.zero_add]; rfl

/-- An outcome that holds the value `v` by the return convention `ExportSrc.RetAt` gives some final
callee frame that reads the outcome's words through the return operands `calleeRetOps` and, with the
outcome's memory, meets the lowering's postcondition for tail mode `calleeTm` of a word-returning
export. This is the converse of `ExportSrc.retAt_of_tq`. The frame holds the returned words from the
first free slot on. -/
theorem ExportSrc.tq_of_retAt (src : ExportSrc) (hwr : src.fn.body.wordRet = true) {bp : Nat}
    (locs : List Flat.Loc) (S : List Flat.SI) {v : src.fn.ret.carrier} {out : Outcome}
    (hr : src.RetAt v out) :
    ∃ fr : Flat.Frame, (calleeRetOps src.fn.body).map (·.eval fr) = out.rets ∧
      TQ (calleeTm src.fn.body) bp (callFrame src.fn.body).paramBytes locs S src.fn.ret v fr out.bytes := by
  unfold ExportSrc.RetAt at hr
  unfold calleeRetOps calleeTm
  simp only [hwr, ite_true, TQ]
  exact retSlots_of_words _ hr.1 hr.2

end Millipede.Comp.X64

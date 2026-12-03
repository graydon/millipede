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
- `ExportSrc.retAt_of_tq`: the lowering's postcondition `TQ` for the body in mode `calleeTm`, read
  through the function's return operands `calleeRetOps`, is `ExportSrc.RetAt`.
- `ExportSrc.tq_of_retAt`: the converse, which gives a final callee frame meeting `TQ` from an
  outcome meeting `ExportSrc.RetAt`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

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
  obtain ⟨B, hB, hW⟩ := hq
  have hl := Flat.retSlots_eval fr (callFrame src.fn.body).firstFree src.fn.ret.slotN
  refine ⟨hl.1, B, hB, Flat.wordsAt_iff.2 fun j hj => ?_⟩
  rw [Nat.zero_add, ← Flat.wordsAt_iff.1 hW j hj, ← hl.2 j hj]
  rfl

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
  obtain ⟨hlen, B, hB, hW⟩ := hr
  let fr : Flat.Frame := Flat.Frame.writes Flat.Frame.zero (callFrame src.fn.body).firstFree out.rets
  have hl := Flat.retSlots_eval fr (callFrame src.fn.body).firstFree src.fn.ret.slotN
  have hat : ∀ j, j < src.fn.ret.slotN → fr ((callFrame src.fn.body).firstFree + j) = out.rets.getD j 0 :=
    fun j hj => Flat.Frame.writes_at _ _ _ _ (by omega)
  refine ⟨fr, ?_, B, hB, Flat.wordsAt_iff.2 fun j hj => ?_⟩
  · apply List.ext_getElem (by rw [hl.1, hlen])
    intro j h1 h2
    have := hl.2 j (by rw [← hl.1]; exact h1)
    rw [List.getElem_eq_getD 0, this, hat j (by rw [← hl.1]; exact h1), ← List.getElem_eq_getD 0]
  · rw [hat j hj, ← Flat.wordsAt_iff.1 hW j hj, Nat.zero_add]; rfl

end Millipede.Comp.X64

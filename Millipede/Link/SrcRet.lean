module

public import Millipede.Link.SrcHoist
public import Millipede.Link.SrcLin

@[expose] public section

/-!
# The return convention of an export

An export is lowered in the tail mode `calleeTm` of its body. When the body can produce its result
in word mode, the function's `ret` reads the result's words from the slots from the callee's
first free slot, and otherwise it returns no words and leaves the result's bytes in its region just
above its parameters. `ExportSrc.RetAt` states this convention of an outcome, and this module shows
that a Lin call of the export meets it, so `CoreAnswers.rets` asks only what the lowering gives.

Theorem map:
- `ExportSrc.retAt_of_tq`: the lowering's postcondition `TQ` for the body in mode `calleeTm`, read
  through the function's return operands `calleeRetOps`, is `ExportSrc.RetAt`.
- `ExportSrc.tq_of_retAt`: the converse, which gives a final callee frame meeting `TQ` from an
  outcome meeting `ExportSrc.RetAt`.
- `MSim.retAt`: the lowering's simulation of the body gives a Lin call whose outcome, when the
  call's world is running, holds the result by `ExportSrc.RetAt`, from `MSim.linReturns` and
  `ExportSrc.retAt_of_tq`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-- The lowering's postcondition for an export's body in its tail mode `calleeTm`, with the result's
memory destination just above the parameters of the region at `bp`, gives the return convention
`ExportSrc.RetAt` of the outcome that reads the function's return operands in the final frame. -/
theorem ExportSrc.retAt_of_tq (src : ExportSrc) {bp : Nat} {locs : List Flat.Loc} {S : List Flat.SI}
    {v : src.fn.ret.carrier} {fr : Flat.Frame} {bytes : Flat.Heap} (w : World)
    (hq : TQ (calleeTm src.fn.body) bp (callFrame src.fn.body).paramBytes locs S src.fn.ret v fr bytes) :
    src.RetAt bp v ⟨(calleeRetOps src.fn.body).map (·.eval fr), bytes, w⟩ := by
  unfold ExportSrc.RetAt calleeRetOps
  unfold calleeTm at hq
  by_cases hc : src.retsWords = true
  · -- words: slot `j` of the returned list is slot `firstFree + j` of the final frame
    have hc' : src.fn.body.Conf (.word (callFrame src.fn.body).firstFree) = true := hc
    simp only [hc', ite_true, TQ] at hq
    simp only [hc, hc', ite_true]
    obtain ⟨B, hB, hW⟩ := hq
    have hl := Flat.retSlots_eval fr (callFrame src.fn.body).firstFree src.fn.ret.slotN
    refine ⟨hl.1, B, hB, Flat.wordsAt_iff.2 fun j hj => ?_⟩
    rw [Nat.zero_add, ← Flat.wordsAt_iff.1 hW j hj, ← hl.2 j hj]
    rfl
  · -- memory: no words, and the bytes at the destination
    have hc' : src.fn.body.Conf (.word (callFrame src.fn.body).firstFree) = false := by
      simpa [ExportSrc.retsWords] using hc
    simp only [hc', Bool.false_eq_true, ite_false, TQ] at hq
    simp only [hc, hc', Bool.false_eq_true, ite_false, List.map_nil]
    exact ⟨trivial, hq⟩

/-- An outcome that holds the value `v` by the return convention `ExportSrc.RetAt` gives some final
callee frame that reads the outcome's words through the return operands `calleeRetOps` and, with the
outcome's memory, meets the lowering's postcondition for tail mode `calleeTm`. This is the converse
of `ExportSrc.retAt_of_tq`. The frame holds the returned words from the first free slot on. -/
theorem ExportSrc.tq_of_retAt (src : ExportSrc) {bp : Nat} (locs : List Flat.Loc) (S : List Flat.SI)
    {v : src.fn.ret.carrier} {out : Outcome} (hr : src.RetAt bp v out) :
    ∃ fr : Flat.Frame, (calleeRetOps src.fn.body).map (·.eval fr) = out.rets ∧
      TQ (calleeTm src.fn.body) bp (callFrame src.fn.body).paramBytes locs S src.fn.ret v fr out.bytes := by
  unfold ExportSrc.RetAt at hr
  unfold calleeRetOps calleeTm
  by_cases hc : src.retsWords = true
  · -- words: the frame holds the returned words from the first free slot
    have hc' : src.fn.body.Conf (.word (callFrame src.fn.body).firstFree) = true := hc
    simp only [hc, ite_true] at hr
    simp only [hc', ite_true, TQ]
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
  · -- memory: no words, and the bytes at the destination
    have hc' : src.fn.body.Conf (.word (callFrame src.fn.body).firstFree) = false := by
      simpa [ExportSrc.retsWords] using hc
    simp only [hc, Bool.false_eq_true, ite_false] at hr
    simp only [hc', Bool.false_eq_true, ite_false, TQ, List.map_nil]
    exact ⟨Flat.Frame.zero, hr.1.symm, hr.2⟩

/-- A Lin function that runs an export's body lowered in mode `calleeTm` and returns its operands
`calleeRetOps`, whose body the lowering's simulation `MSim` relates to the Core result `r` over
the data region, makes a Lin call that ends in `r`'s world and, when that world is running,
returns after `r`'s ticks with the result held by the return convention `ExportSrc.RetAt`. -/
theorem MSim.retAt {run : Flat.RunSetting} {P : Lin.Prog} {g : Nat} {fn : Lin.Fn} {body : Flat.Stmt}
    (src : ExportSrc) (hret : fn.ret = calleeRetOps src.fn.body)
    (E : Lin.EntryCode P g fn body) {jf jpc : Nat} (hJ : Lin.CodeAt P jf jpc [.jmp jpc])
    (d : Nat) (saved f : Flat.Frame) (h : Flat.Heap) (w : World) {bp : Nat}
    {locs : List Flat.Loc} {S : List Flat.SI} {prot : Nat → Prop} {r : Out src.fn.ret.carrier}
    {pf : Nat → Prop} (hspan : run.span.hi = run.span.lo + P.mem) (hcl : run.hooks = none)
    (hsim : Flat.MSim run (Lin.callState body fn.ret d saved f h w) [.ret fn.ret d saved]
      (TQ (calleeTm src.fn.body) bp (callFrame src.fn.body).paramBytes locs S src.fn.ret) prot r pf) :
    ∃ o clk, LinReturns run.costModel run.span.base P run.oracle g f h w o clk ∧ o.world = r.world ∧
      (r.world.halted = true ∨ clk = r.steps ∧ src.RetAt bp r.val o) := by
  obtain ⟨o, clk, hL, hw, hend⟩ := Lin.MSim.linReturns E hJ d saved f h w hspan hcl hsim
  refine ⟨o, clk, hL, hw, hend.imp id fun ⟨hc, fr, hq, ho⟩ => ⟨hc, ?_⟩⟩
  have := src.retAt_of_tq o.world hq
  rw [← hret, ← ho] at this
  exact this

end Millipede.Comp.X64

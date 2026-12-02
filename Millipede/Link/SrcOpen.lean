module

public import Millipede.Link.SrcRet
public import Millipede.Link.FlatOpen
public import Millipede.Link.SrcDom

@[expose] public section

/-!
# One call of an import in the open semantics

A module's open Flat run executes a call of an import in one step through the import's hook, which
writes the meaning's result words to the caller's destination slots and takes the memory and the
world from the meaning's outcome. When the import is seen before allocation as `im.before E` of a
compiled export `im` of some source (`ImpSrc`), the callee frame of a call that the lowering's
hypotheses hold at has argument words that meet the safety precondition `SafePre`, so the hook
answers for the callee's Core body as the lowering's call case needs (`HookSound`), which means it meets the import's
precondition, leaves the Core result's world, keeps every byte below the callee's region, and
leaves the Core value where the callee's tail mode puts it.

Theorem map:
- `fenvRel_argsDenote` and `mhyp_importArgs`: the callee frame's parameter slots hold words that
  denote the callee's environment and meet `SafePre`, from the frame relation and safety in `MHyp`.
- `abiFrame_slotArgs`: those words in C's order sit in the C entry frame where the callee frame has them.
- `ImpSrc.hookSound`: the hook of `im.before E` answers for the source's body, from
  `mhyp_importArgs`, `agree_abiFrame` and `movedArgs_agree` for a register frame agreeing at `E`,
  `Imp.ReadsAt`, `ImpSrc.pre`, `ImpSrc.core`, `Exp.exec_world`/`Exp.exec_val` and
  `ExportSrc.tq_of_retAt` (SrcRet.lean).
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The words in the `n` frame slots of `f` from slot `FR` on, last slot first. A callee keeps
its word parameters in these slots, and this list holds their words in the order of the
parameters. This is data. -/
def slotArgs (f : Frame) (n : Nat) : List UInt64 := (List.range n).reverse.map fun i => f (FR + i)

theorem slotArgs_succ (f : Frame) (n : Nat) : slotArgs f (n + 1) = f (FR + n) :: slotArgs f n := by
  simp [slotArgs, List.range_succ]

theorem slotArgs_length (f : Frame) (n : Nat) : (slotArgs f n).length = n := by simp [slotArgs]

/-- A frame that represents the parameters `ps`, each a one-word scalar kept in a frame slot, holds
in its parameter slots words that denote them as parameters passed by value. Parameter `j` sits in
the slot after the later parameters' slots, which is the head of `slotArgs`. -/
theorem fenvRel_argsDenote {D : UInt64} {M : Nat} {h : Heap} {f : Frame} {wp : Nat → Bool} :
    ∀ {ps : List Ty} (env : Env ps) (o j : Nat) (S : List SI),
      (∀ i, i < ps.length → wp (j + i) = true ∧ (ps.getD i .unit).wordTy = true) →
      FEnvRel f env (paramLocs wp ps o j) S →
      ArgsDenote D M h env (wordKinds ps) (slotArgs f ps.length)
  | _, .nil, _, _, _, _, _ => by simp [ArgsDenote, wordKinds, slotArgs]
  | _, .cons (t := t) (varTypes := ts) v env, o, j, S, hw, hf => by
    have h0 := hw 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    have hn : slotsIn (paramLocs wp ts (o + t.size) (j + 1)) = ts.length := by
      rw [slotsIn_paramLocs, paramWords_length_all _ _ _ fun i hi => by
        have := (hw (i + 1) (by simp; omega)).1; rwa [show j + (i + 1) = j + 1 + i by omega] at this]
    simp only [paramLocs, h0.1, ite_true, FEnvRel, hn] at hf
    simp only [List.length_cons, slotArgs_succ]
    refine ⟨?_, fenvRel_argsDenote env _ _ _ (fun i hi => ?_) hf.2⟩
    · -- the head parameter's word is in its slot, as `SlotRel` reads it
      obtain ⟨-, -, -, hW⟩ := hf.1
      exact ⟨h0.2, (wordsRel_one (Ty.wordTy_slotN h0.2)).1 hW⟩
    · have := hw (i + 1) (by simp; omega)
      simpa [show j + (i + 1) = j + 1 + i by omega] using this

/-- An export whose parameters are words kept in frame slots takes one argument word per
parameter. -/
theorem ExportSrc.SlotWords.words {src : ExportSrc} (slots : src.SlotWords) :
    src.words = src.fn.params.length := by
  rw [ExportSrc.words, slots.byValue]
  generalize src.fn.params = ps
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    simp only [wordKinds, List.map_cons, List.sum_cons] at ih ⊢
    first | (rw [ih]; simp [ParamKind.words]; omega) | (rw [ih]; rfl) | (simp_all [ParamKind.words]; omega)

/-- The importer's side of a call of an import: at the entry of a call of the export with source
`src`, whose parameters are words kept in frame slots, where the callee has the lowering's
hypotheses, the callee frame's parameter slots hold words that denote the callee's environment, and
those words meet the safety precondition `SafePre`, because the lowering's hypotheses include the
body's safety from that environment. The frame relation of the callee's slot-resident parameters
gives the words (`fenvRel_argsDenote`). -/
theorem mhyp_importArgs {run : RunSetting} {src : ExportSrc} (slots : src.SlotWords) {D : UInt64}
    {M : Nat} {tm : Tl} {shape : FrameShape} {d : Nat} {penv : Env src.fn.params} {f : Frame}
    {h : Heap} {w : World} (H : MHyp run src.fn.body tm (shape.callee src.fn.body) d penv f h w) :
    ArgsDenote D M h penv src.kinds ((slotArgs f src.fn.params.length).take src.words) ∧
      SafePre src D M run.oracle (slotArgs f src.fn.params.length) h w := by
  have hd : ArgsDenote D M h penv src.kinds ((slotArgs f src.fn.params.length).take src.words) := by
    rw [slots.words, List.take_of_length_le (by simp [slotArgs_length]), slots.byValue]
    refine fenvRel_argsDenote penv 0 0 _ (fun i hi => ?_) H.sl.rel
    have hp := slots.inSlots i hi
    simp only [Exp.wordParam, Bool.and_eq_true] at hp
    exact ⟨by simpa using slots.inSlots i hi, hp.1.2⟩
  exact ⟨hd, ⟨⟨penv, hd, H.safe⟩⟩⟩

/-- The C argument words of a slot-word export, from the parameter words in a frame's slots and
followed by a base, sit in the C entry frame `abiFrame` at the slots they came from. -/
theorem abiFrame_slotArgs {src : ExportSrc} (slots : src.SlotWords) (f : Frame) (base : UInt64)
    {i : Nat} (hi : i < src.fn.params.length) :
    abiFrame (cArgWords src.kinds (slotArgs f src.fn.params.length) ++ [base]) (FR + i) = f (FR + i) := by
  have hc : cArgWords src.kinds (slotArgs f src.fn.params.length) =
      (slotArgs f src.fn.params.length).reverse := by
    rw [cArgWords_all _ _ (by rw [slots.byValue]; simp [wordKinds, ParamKind.words]), slots.byValue]
    simp [wordKinds, List.take_of_length_le, slotArgs_length]
  rw [hc, abiFrame_export]
  show Frame.ofList (base :: (List.replicate (FR - 1) 0 ++ _)) (FR + i) = _
  rw [entryFrame_slot]
  simp [slotArgs, List.getD_eq_getElem?_getD, hi]

/-- The hook of the import `im.before E` seen before allocation, where `im` is a compiled export
with source `src` (`ImpSrc`) that reads its argument words only at the locations of the entry map
`E`, every pair of which pins a C argument word or the region base, answers for a call of `src`'s
body (`HookSound`). At the call the callee frame's slots hold words that meet the safety
precondition (`mhyp_importArgs`). A frame `vs'` that holds their C words in the argument registers
agrees with the callee frame at `E`, so `im` gives the same outcome, cost and precondition on both,
and the import's contract gives the precondition, the cost and the outcome on `vs'`: a cost within
the Core body's steps under the x64 cost model, which `run` uses, the Core result's world, and in a
running world every byte below the callee's region kept and the value by the return convention,
which the converse `ExportSrc.tq_of_retAt` turns into the lowering's postcondition for the callee. -/
theorem ImpSrc.hookSound {k : Nat} {D : UInt64} {M : Nat} {src : ExportSrc} {need : Nat} {im : Imp}
    (hI : ImpSrc k D M src need im) {E : RegAlloc.LocMap} {n : Nat} (hr : im.ReadsAt E n)
    (hpin : ∀ p ∈ E, EntryPin k src.fn.params.length p) (hwords : src.fn.params.length ≤ 5)
    {run : RunSetting} (hspan : D.toNat ≤ run.span.lo ∧ run.span.hi ≤ D.toNat + M)
    (hcm : run.costModel = Millipede.X64.costModel) :
    HookSound run src.fn.body (calleeTm src.fn.body) (calleeRetOps src.fn.body)
      ((im.before E).hook D run.oracle) := by
  intro shape penv vs h w H
  have hhi := run.span.hi_lt
  have hroom := H.room
  simp only [FrameShape.callee] at hroom
  have hbase : (UInt64.ofNat (shape.frameBase + shape.frameBytes)).toNat = shape.frameBase + shape.frameBytes :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size] at hhi ⊢; omega)
  -- the callee frame's parameter words meet the safety precondition
  obtain ⟨hd, hpre⟩ := mhyp_importArgs (D := D) (M := M) hI.slot H
  let ws := slotArgs (Frame.ofList vs) src.fn.params.length
  let cargs := cArgWords src.kinds ws ++ [UInt64.ofNat (shape.frameBase + shape.frameBytes)]
  have hlen : cargs.length = src.fn.params.length + 1 := by
    have := SafePre.cArgWords_length hpre hI.slot
    simp only [cargs, ws, List.length_append, List.length_singleton, this]
  -- a frame `vs'` holding the C words in the argument registers
  obtain ⟨F, hF⟩ := argsAt_exists k cargs (by omega)
  let vs' := (List.range (k + 16)).map F
  have hA : ArgsAt k cargs (Frame.ofList vs') := fun j hj => by
    have h16 : Compile.x64Args.getD j 0 < 16 := by
      have : j < 6 := by omega
      revert this; generalize j = j; revert j; decide
    rw [← hF j hj]
    have hr : (List.range (k + 16))[k + Compile.x64Args.getD j 0]? = some (k + Compile.x64Args.getD j 0) :=
      List.getElem?_range (by omega)
    simp only [List.getD_eq_getElem?_getD] at hr
    simp [vs', Frame.ofList, List.getD_eq_getElem?_getD, hr]
  -- it agrees with the callee frame at the entry map's locations
  have hAg : RegAlloc.Agree E (Frame.ofList vs) (Frame.ofList vs') := fun p hp => by
    rw [agree_abiFrame hlen hpin hA p hp]
    rcases hpin p hp with ⟨h0, -⟩ | ⟨h1, h3, -⟩
    · rw [h0]
      have := H.bpOk
      simp only [FrameShape.callee, BP] at this
      rw [this]
      simp [abiFrame, cargs]
      first | rfl | simp [Frame.ofList]
    · obtain ⟨py, px⟩ := p
      simp only at h1 h3 ⊢
      rw [show py = FR + (py - FR) by omega]
      exact abiFrame_slotArgs hI.slot _ _ h3
  have hLA : LocsAgree E (movedArgs E vs) vs' := movedArgs_agree hAg
  have hmean : (im.before E).mean run.oracle D vs h w = im.mean run.oracle D vs' h w :=
    hr.mean _ _ _ _ _ _ hLA
  -- the callee's frame and memory lie in the run's span, which lies in the data region
  have hbr : BaseRoom src D M (UInt64.ofNat (shape.frameBase + shape.frameBytes)) := by
    have hlo := H.lo
    simp only [FrameShape.callee] at hlo
    unfold BaseRoom; rw [hbase]; omega
  have hc := hI.core run.oracle ws (UInt64.ofNat (shape.frameBase + shape.frameBytes)) h w vs' penv hA
    hbr hd H.safe H.notHalted
  rw [hbase, ← hmean] at hc
  have hworld : (src.fn.body.exec run.oracle .nil run.costModel .nil .copy penv w).world =
      (src.fn.body.denote run.oracle .nil penv w).2 := Exp.exec_world _ _ _ _ _
  have hval : (src.fn.body.exec run.oracle .nil run.costModel .nil .copy penv w).val =
      (src.fn.body.denote run.oracle .nil penv w).1 := Exp.exec_val _ _ _ _ _
  refine ⟨hr.pre _ _ _ _ _ _ (fun p hp => (hLA p hp).symm)
      (hI.pre run.oracle ws _ h w vs' hpre hbr hA),
    by show ((im.before E).mean _ _ _ _ _).world = _; rw [hc.world, hworld],
    by
      rw [hcm]
      exact le_of_eq_of_le (hr.cost _ _ _ _ _ _ hLA) (hI.cost run.oracle ws _ h w vs' penv hA hbr hd H.safe),
    fun hrun a ha => ?_, fun hrun => ?_⟩
  · -- a byte below the callee's region is outside its scratch memory
    have hat : (UInt64.ofNat a).toNat = a :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size] at hhi ⊢; omega)
    exact hc.keeps hrun _ (Or.inl (by rw [hat]; exact ha))
  · -- the value by the return convention gives the lowering's postcondition
    obtain ⟨fr, hret, hq⟩ := src.tq_of_retAt (paramLocs src.fn.body.wordParam src.fn.params 0 0)
      (ownS (shape.frameBase + shape.frameBytes) (paramOffs src.fn.params 0)) (hc.rets hrun)
    exact ⟨fr, hret, by rw [hval]; exact hq⟩

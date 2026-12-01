module

public import Millipede.Link.SrcPre
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# The entry of an export whose parameters are words

An export is entered with its argument words rather than from a caller's frame, so the lowering's
simulation of a call, which builds the callee's hypotheses `MHyp` from the caller's, does not apply
to it. This module builds those hypotheses directly from the source precondition `SrcPre` when
every parameter of the export is a word parameter. The entry frame holds the region base in slot
`BP`, zeros in the other fixed slots, and the argument words from slot `FR` on, last parameter
first, which is the frame that a call's `callOps` builds. The callee's frame shape is the one a
call gives it, placed at the region base.

Theorem map:
- `ArgsDenote.words_length` and `slotsIn_paramLocs_words`: with word parameters only, there is one
  argument word and one frame slot per parameter.
- `fenvRel_ofWords`: the entry frame represents every environment the argument words denote, from
  `ParamDenotes.slotRel`.
- `menvRel_ofWords`: memory represents the environment trivially, because every parameter lives in
  a slot.
- `SrcPre.entry_mhyp`: `SrcPre`, `ReqSafe` and the body's static facts `ExportStatic` give `MHyp` at
  the entry, for every denoted environment.
- `SrcPre.entry_msim`: with `lowerM_sound`, the lowered body run from the entry state simulates the
  body's Core execution in that environment.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The frame shape of an export with body `body` entered with region base `bp`: the frame a call
gives its callee, with the parameters' storage at the base and the result after it. This is data. -/
def exportShape {ps : List Ty} {r : Ty} (body : Exp [] ps r) (bp : Nat) : FrameShape :=
  { locations := paramLocs body.wordParam ps 0 0
    slotInfo := ownS bp (paramOffs ps 0)
    writable := allW ps
    frameBase := bp
    frameBytes := ctxSize ps + r.size }

/-- The entry frame of an export called with region base `base` and argument words `ws`: the base
in slot `BP`, zeros in the other fixed slots, and the argument words from slot `FR` on, last word
first, as a call's `callOps` lays them out. This is data. -/
def exportFrame (base : UInt64) (ws : List UInt64) : Frame :=
  Frame.ofList (base :: (List.replicate (FR - 1) 0 ++ ws.reverse))

/-- The static facts about an export's body that its lowering's hypotheses need, for the tail mode
`tmc` in which it is compiled. This is proof-only evidence. -/
structure ExportStatic {ps : List Ty} {r : Ty} (body : Exp [] ps r) (tmc : Tl) : Prop where
  /-- the body can produce its value in tail mode `tmc` -/
  conf : body.Conf tmc = true
  /-- the tail mode fits the parameters' locations, all of them writable -/
  tmOk : tmc.Ok (allW ps) (paramLocs body.wordParam ps 0 0)
  /-- the tail mode writes no variable in place -/
  vars : tmc.vars = []
  /-- the result's destination fits in the result's size -/
  dsz : tmc.dsz r ≤ r.size
  /-- the body writes only its parameters -/
  restr : body.Restr (allW ps)
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen
  /-- the memory lowering accepts the body -/
  memOk : body.memOk = true

/-- With word parameters only, each parameter takes one argument word. -/
theorem ArgsDenote.words_length {D : UInt64} {M : Nat} {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ws : List UInt64),
      ArgsDenote D M h env (List.replicate ps.length .word) ws → ws.length = ps.length
  | _, .nil, ws, hd => by simp only [List.length_nil, List.replicate_zero, ArgsDenote] at hd ⊢; simp [hd]
  | _, .cons _ env, ws, hd => by
    simp only [List.length_cons, List.replicate_succ, ArgsDenote, ParamKind.words] at hd ⊢
    have := ArgsDenote.words_length env _ hd.2
    cases ws with
    | nil => simp [ParamDenotes] at hd
    | cons w ws => simp only [List.drop_succ_cons, List.drop_zero] at this; simp [this]

/-- With word parameters only, the parameters take one frame slot each. -/
theorem slotsIn_paramLocs_words (wp : Nat → Bool) :
    ∀ (ps : List Ty) (o j : Nat), (∀ i, i < ps.length → wp (j + i) = true) →
      slotsIn (paramLocs wp ps o j) = ps.length
  | [], _, _, _ => rfl
  | t :: ts, o, j, hw => by
    have ih := slotsIn_paramLocs_words wp ts (o + t.size) (j + 1) fun i hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]; exact hw (i + 1) (by simp; omega)
    have h0 : wp j = true := by simpa using hw 0 (by simp)
    simp only [paramLocs, h0, ite_true, slotsIn_cons, ih, List.length_cons]
    simp [Loc.nw]; omega

/-- A frame that holds the argument words from slot `FR` on, last word first, represents every
environment of word parameters that they denote. -/
theorem fenvRel_ofWords {D : UInt64} {M : Nat} {h : Heap} (wp : Nat → Bool) (G : Frame) :
    ∀ {ps : List Ty} (env : Env ps) (ws : List UInt64) (o j : Nat) (S : List SI),
      (∀ i, i < ps.length → wp (j + i) = true) →
      ArgsDenote D M h env (List.replicate ps.length .word) ws →
      (∀ i (hi : i < ws.length), G (FR + i) = ws.reverse[i]'(by simpa using hi)) →
      FEnvRel G env (paramLocs wp ps o j) S
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | _, .cons (t := t) (varTypes := ts) v env, ws, o, j, S, hw, hd, hG => by
    simp only [List.length_cons, List.replicate_succ, ArgsDenote, ParamKind.words] at hd
    cases ws with
    | nil => simp [ParamDenotes] at hd
    | cons w ws =>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hd
      have hl := ArgsDenote.words_length env ws hd.2
      have hw' : ∀ i, i < ts.length → wp (j + 1 + i) = true := fun i hi => by
        rw [show j + 1 + i = j + (i + 1) by omega]; exact hw (i + 1) (by simp; omega)
      have h0 : wp j = true := by simpa using hw 0 (by simp)
      simp only [paramLocs, h0, ite_true]
      refine ⟨?_, fenvRel_ofWords wp G env ws (o + t.size) (j + 1) S.tail hw' hd.2 fun i hi => ?_⟩
      · -- the head parameter's slot is the one after the other parameters' slots
        refine hd.1.slotRel _ (Nat.le_add_right _ _) ?_
        rw [slotsIn_paramLocs_words wp ts _ _ hw', ← hl, hG ws.length (by simp)]
        simp
      · rw [hG i (by simp at hi ⊢; omega)]
        simp [List.getElem_append_left (by simpa using hi : i < ws.reverse.length)]

/-- Memory represents an environment of word parameters that live in slots, whatever it holds. -/
theorem menvRel_ofWords {h : Heap} {bp : Nat} (wp : Nat → Bool) :
    ∀ {ps : List Ty} (env : Env ps) (o j : Nat) (offs : List Nat),
      (∀ i, i < ps.length → wp (j + i) = true ∧ (ps.getD i .unit).slotTy = true) →
      offs.length = ps.length →
      MEnvRel h bp env (paramLocs wp ps o j) (ownS bp offs)
  | _, .nil, _, _, _, _, _ => trivial
  | _, .cons (t := t) (varTypes := ts) v env, o, j, off :: offs, hw, hl => by
    have h0 := hw 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    simp only [paramLocs, h0.1, ite_true, ownS, List.map_cons, MEnvRel]
    refine ⟨fun hc => by simp [Loc.isSlot, h0.2] at hc, trivial, ?_⟩
    exact menvRel_ofWords wp env (o + t.size) (j + 1) offs (fun i hi => by
      have := hw (i + 1) (by simp; omega)
      rw [show j + 1 + i = j + (i + 1) by omega]; simpa using this) (by simpa using hl)
  | _, .cons _ _, _, _, [], _, hl => by simp at hl

theorem paramOffs_length : ∀ (ps : List Ty) (o : Nat), (paramOffs ps o).length = ps.length
  | [], _ => rfl
  | _ :: ts, o => by simp [paramOffs, paramOffs_length ts]

/-- The place of an export's entry in its run: the region base `bp` lies in the span with room for
the frame and the memory the body needs above it, and the world has not halted. This is
proof-only evidence. -/
structure ExportRoom (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (bp : Nat)
    (w : World) : Prop where
  /-- the frame starts inside the span -/
  lo : run.span.lo ≤ bp
  /-- the frame and the memory the body needs above it end inside the span -/
  room : bp + (ctxSize ps + r.size) + body.memNeed ≤ run.span.hi
  /-- the program has not halted -/
  notHalted : w.halted = false

/-- An export whose parameters are all words that its body keeps in slots, entered with argument
words that meet its source precondition, has the lowering's hypotheses `MHyp` at the entry frame
for every environment the words denote. The frame relation comes from `fenvRel_ofWords`, the
memory relation is trivial because every parameter is in a slot, the layout is a call's, and the
safety of the body comes from `ReqSafe`. -/
theorem SrcPre.entry_mhyp (run : RunSetting) {src : ExportSrc} {D : UInt64} {M : Nat}
    {scratch : Nat × Nat} {vs : List UInt64} {h : Heap} {w : World} {tmc : Tl} {bp : Nat}
    (pre : SrcPre src D M scratch vs h) (hreq : src.ReqSafe)
    (hk : src.kinds = List.replicate src.fn.params.length .word)
    (hwp : ∀ i, i < src.fn.params.length → src.fn.body.wordParam i = true)
    (hst : ExportStatic src.fn.body tmc) (hroom : ExportRoom run src.fn.body bp w)
    (env : Env src.fn.params) (hd : ArgsDenote D M h env src.kinds (vs.take src.words)) :
    MHyp run src.fn.body tmc (exportShape src.fn.body bp) (ctxSize src.fn.params) env
      (exportFrame (UInt64.ofNat bp) (vs.take src.words)) h w := by
  have hlo := hroom.lo; have hrm := hroom.room; have hhi := run.span.hi_lt
  rw [hk] at hd
  -- the layout of the parameters is a call's
  have hlay0 : Lay bp (ctxSize src.fn.params) src.fn.params (paramLocs src.fn.body.wordParam src.fn.params 0 0)
      (ownS bp (paramOffs src.fn.params 0)) (allW src.fn.params) := by
    have := Lay.paramLocs src.fn.body.wordParam bp src.fn.params 0 0 (allW src.fn.params)
    simp only [Nat.zero_add] at this; exact this
  have hwp' : ∀ i, i < src.fn.params.length → src.fn.body.wordParam (0 + i) = true := fun i hi => by
    simpa using hwp i hi
  refine ⟨hst.conf, hst.tmOk, hst.restr, hst.lawful, hst.frozen, HoleAv.none_of (ownS_hole _ _),
    hlay0.mono (Nat.le_add_right _ _), ?_, hlay0.away (Nat.le_refl _), ?_, rfl,
    menvRel_ofWords _ env 0 0 _ (fun i hi => ⟨hwp' i hi, ?_⟩) (paramOffs_length _ _),
    hreq run.oracle env w (pre.requires env (hk ▸ hd)), hroom.notHalted, by
      simp only [exportShape]; omega, VS.of_none (ownS_ext _ _),
    ⟨SlotsOk.paramLocs _ _ _ _, fenvRel_ofWords _ _ env _ 0 0 _ hwp' hd fun i hi => ?_, fun i hi =>
      ⟨by have := paramLocs_slot _ _ _ _ i hi
          simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this; exact this.2,
        by rw [hst.vars]; exact List.not_mem_nil⟩⟩, hlo, Above.ownS hlo _⟩
  · have := hst.dsz; simp only [exportShape]; omega
  · simp only [exportShape]; unfold UInt64.size at hhi ⊢; omega
  · have := hwp i hi
    simp only [Exp.wordParam, Bool.and_eq_true] at this
    exact Ty.wordTy_slotTy this.1.2
  · -- the argument words sit from slot `FR` on
    simp only [exportFrame, Frame.ofList, List.getD_eq_getElem?_getD]
    rw [show FR + i = (FR - 1 + i) + 1 by simp [FR]; omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp [FR]), List.length_replicate, Nat.add_sub_cancel_left]
    simp [List.getElem?_eq_getElem (by simpa using hi : i < (vs.take src.words).reverse.length)]

/-- The lowered body of an export whose parameters are all words kept in slots, run from its entry
frame and memory on argument words that meet its source precondition, simulates the body's Core
execution in every environment the words denote: it returns, or halts, in the world of the Core
execution, with the result where the tail mode `tmc` puts it. This is `lowerM_sound` applied to
`SrcPre.entry_mhyp`. -/
theorem SrcPre.entry_msim (run : RunSetting) {src : ExportSrc} {D : UInt64} {M : Nat}
    {scratch : Nat × Nat} {vs : List UInt64} {h : Heap} {w : World} {tmc : Tl} {bp : Nat}
    (pre : SrcPre src D M scratch vs h) (hreq : src.ReqSafe)
    (hk : src.kinds = List.replicate src.fn.params.length .word)
    (hwp : ∀ i, i < src.fn.params.length → src.fn.body.wordParam i = true)
    (hst : ExportStatic src.fn.body tmc) (hroom : ExportRoom run src.fn.body bp w)
    (env : Env src.fn.params) (hd : ArgsDenote D M h env src.kinds (vs.take src.words))
    (k : List Kont) (c : Nat) :
    MSim run ⟨lowerM src.fn.body tmc ((exportShape src.fn.body bp).code (ctxSize src.fn.params)), k,
        exportFrame (UInt64.ofNat bp) (vs.take src.words), h, w, c⟩ k
      (TQ tmc bp (ctxSize src.fn.params) (paramLocs src.fn.body.wordParam src.fn.params 0 0)
        (ownS bp (paramOffs src.fn.params 0)) src.fn.ret)
      (Prot bp (ctxSize src.fn.params + src.fn.ret.size) (ctxSize src.fn.params)
        (tmc.dsz src.fn.ret) src.fn.params (ownS bp (paramOffs src.fn.params 0)) (allW src.fn.params))
      (src.fn.body.exec run.oracle .nil run.costModel .nil tmc.hb env w)
      (SProt (paramLocs src.fn.body.wordParam src.fn.params 0 0) (allW src.fn.params)) :=
  (lowerM_sound run src.fn.body hst.memOk).app
    (SrcPre.entry_mhyp run pre hreq hk hwp hst hroom env hd) k c

end Millipede.Comp.X64

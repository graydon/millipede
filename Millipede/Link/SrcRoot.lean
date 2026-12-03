module

public import Millipede.Link.Statements

@[expose] public section

/-!
# The lowering of a function run from its own block

A function that a C caller enters runs with no Flat `call` pushing its block, so the root block of
the start is the function's own block. The per-term refinement `lowerM_sound` holds for any block
state, and this module builds its hypotheses `MHyp` at the root block for a function whose
parameters and result are words, as `call_entry` builds them at a pushed block.

Theorem map:
- `rootLive`, `rootFEnv`, `rootMEnv`: the parameters' liveness and frame and memory relations at
  the root block, by induction over the parameters.
- `rootHyp`: `MHyp` at the root block from `RootEntry`, with `start_sep` for the start's blocks.
- `lowerEntry` proves `lowerEntry.Statement` from `rootHyp` and `lowerM_sound`, after the entry's
  `.block BP`.
-/

namespace Millipede.Flat


/-- The block state of a start keeps its one block apart when the block does not wrap. -/
theorem start_sep {st : Start} (h : st.root.base.toNat + st.root.size < 2 ^ 64) :
    (Blocks.start st).Sep :=
  ⟨by simp [Blocks.start, Blocks.reach, Blocks.live], by simp [Blocks.start, Blocks.reach, Blocks.live]; omega⟩

/-- Word parameters have no pointer bytes: `ptrFrame` is their sizes. -/
theorem rootLive {wp : Nat → Bool} {st : Start} :
    ∀ (ps : List Ty) (o j n : Nat), (∀ i, wp (j + i) = true ∨ ps.length ≤ i) →
      o + ptrFrame wp ps j ≤ n → n ≤ st.root.size →
      LiveS (Blocks.start st) (st.root.base.toNat + n) ps (paramS wp st.root.base.toNat ps o 0 j)
  | [], _, _, _, _, _, _ => trivial
  | t :: ts, o, j, n, hw, ho, hn => by
    have hj : wp j = true := by simpa using hw 0
    have hw' : ∀ i, wp (j + 1 + i) = true ∨ ts.length ≤ i := fun i => by
      rcases hw (i + 1) with h | h
      · exact Or.inl (by rw [show j + 1 + i = j + (i + 1) by omega]; exact h)
      · exact Or.inr (by simp at h; omega)
    simp only [ptrFrame, hj, ite_true] at ho
    simp only [Flat.paramS, hj, ite_true, Nat.add_zero]
    exact ⟨SI.Live.own rfl (by omega) (by simpa [Blocks.start] using hn),
      rootLive ts (o + t.size) (j + 1) n hw' (by omega) hn⟩

/-- The frame represents word parameters whose words it holds. -/
theorem rootFEnv {wp : Nat → Bool} {G : Frame} {bp : Nat} :
    ∀ {ps : List Ty} (env : Env ps) (o j : Nat), (∀ i, wp (j + i) = true ∨ ps.length ≤ i) →
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) → EnvWords G env →
      FEnvRel G env (paramLocs wp ps o j) (paramS wp bp ps o 0 j)
  | _, .nil, _, _, _, _, _ => rfl
  | _, .cons (t := t) (varTypes := ts) v env, o, j, hw, hts, hG => by
    have hj : wp j = true := by simpa using hw 0
    have hw' : ∀ i, wp (j + 1 + i) = true ∨ ts.length ≤ i := fun i => by
      rcases hw (i + 1) with h | h
      · exact Or.inl (by rw [show j + 1 + i = j + (i + 1) by omega]; exact h)
      · exact Or.inr (by simp at h; omega)
    have hts' : ∀ i, wp (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hts (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
      simpa using this
    have ht := hts 0 (by simpa using hj); simp only [List.getD_cons_zero] at ht
    simp only [Flat.paramLocs, paramS, FEnvRel, slotsIn_paramLocs, List.headD_cons, List.tail_cons,
      hj, ite_true, Nat.add_zero]
    exact ⟨⟨Nat.le_add_right _ _, Ty.wordTy_slotTy ht, (Ty.wordTy_slotN ht).symm,
      (wordsRel_one (Ty.wordTy_slotN ht)).2 hG.1⟩, rootFEnv env _ _ hw' hts' hG.2⟩

/-- Memory represents word parameters in frame slots, whatever it holds. -/
theorem rootMEnv {wp : Nat → Bool} {h : Heap} {bp : Nat} :
    ∀ {ps : List Ty} (env : Env ps) (o j : Nat), (∀ i, wp (j + i) = true ∨ ps.length ≤ i) →
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) →
      MEnvRel h bp env (paramLocs wp ps o j) (paramS wp bp ps o 0 j)
  | _, .nil, _, _, _, _ => trivial
  | _, .cons (t := t) (varTypes := ts) v env, o, j, hw, hts => by
    have hj : wp j = true := by simpa using hw 0
    have hw' : ∀ i, wp (j + 1 + i) = true ∨ ts.length ≤ i := fun i => by
      rcases hw (i + 1) with h | h
      · exact Or.inl (by rw [show j + 1 + i = j + (i + 1) by omega]; exact h)
      · exact Or.inr (by simp at h; omega)
    have hts' : ∀ i, wp (j + 1 + i) = true → (ts.getD i .unit).wordTy = true := fun i hi => by
      have := hts (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
      simpa using this
    have ht := hts 0 (by simpa using hj); simp only [List.getD_cons_zero] at ht
    simp only [Flat.paramLocs, paramS, MEnvRel, hj, ite_true]
    refine ⟨fun hc => ?_, trivial, rootMEnv env _ _ hw' hts'⟩
    rcases hc with hc | hc
    · simp [Loc.isSlot, Loc.slot?] at hc
    · rw [Ty.wordTy_slotTy ht] at hc; cases hc

/-- `MHyp` holds at the root block for a function whose parameters are all words, entered with
their words in its frame and the block's base in `BP`. The proof follows `call_entry`'s callee
half with no caller temporaries. -/
theorem rootHyp {run : RunSetting} {ps : List Ty} {r : Ty} {body : Exp [] ps r} {st : Start}
    {env : Env ps} {G : Frame} {w : World} (E : RootEntry run body st env G w) (h : Heap) :
    MHyp run (Blocks.start st) body (calleeTm body) (rootShape body st.root.base.toNat)
      (callFrame body).paramBytes env (G.set BP st.root.base) h w := by
  have hwr := E.wordRet
  have hw0 : ∀ i, body.wordParam (0 + i) = true ∨ ps.length ≤ i := fun i => by
    simpa using E.words i
  have hwp : ∀ i, body.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true := fun i hi => by
    simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at hi
    exact hi.1.2
  have hsz := E.size
  have hsep := start_sep E.noWrap
  have hbase : (Blocks.start st).cur.base.toNat = st.root.base.toNat := rfl
  have hcs : (Blocks.start st).cur.size = (callFrame body).data := hsz
  -- the tail mode: words into the first free slot
  have htm : calleeTm body = .word (callFrame body).firstFree := by simp [calleeTm, hwr]
  have hconf : body.Conf (calleeTm body) = true := by
    rw [htm]; simp only [Exp.wordRet, Bool.and_eq_true] at hwr
    rw [Exp.conf_word body _ FR]; exact hwr.1
  have hpb : (callFrame body).paramBytes = ptrFrame body.wordParam ps 0 := by simp [hwr]
  have hlay0 := Lay.paramLocs body.wordParam st.root.base.toNat ps 0 0 0 (allW ps)
    (by
      have : tempBytes body.wordParam ps 0 = 0 := by
        clear hwp hconf htm hsep
        suffices ∀ (qs : List Ty) (j : Nat), (∀ i, body.wordParam (j + i) = true ∨ qs.length ≤ i) →
            tempBytes body.wordParam qs j = 0 from this ps 0 hw0
        intro qs; induction qs with
        | nil => intro _ _; rfl
        | cons t ts ih =>
          intro j hj
          have h0 : body.wordParam j = true := by simpa using hj 0
          simp only [tempBytes, h0, ite_true, Nat.zero_add]
          exact ih (j + 1) fun i => by
            rcases hj (i + 1) with h | h
            · exact Or.inl (by rw [show j + 1 + i = j + (i + 1) by omega]; exact h)
            · exact Or.inr (by simp at h; omega)
      rw [this]; unfold Disj; omega)
  simp only [Nat.zero_add] at hlay0
  have hlive := rootLive (st := st) ps 0 0 (ptrFrame body.wordParam ps 0 + r.size) hw0
    (by omega) (by rw [hsz]; simp only; omega)
  exact { conf := hconf
          tmOk := by rw [htm]; exact word_ok_params _
          restr := E.restr, lawful := E.lawful, frozen := E.frozen
          hole := HoleAv.none_of (paramS_hole _ _ _ _ _ _)
          lay := hlay0.mono (by simp only [rootShape]; omega)
          dn := by simp only [rootShape, htm, Tl.dsz]; omega
          away := by
            simp only [rootShape, htm, Tl.dsz]
            exact Lay.away (bl := Blocks.start st) hbase (by omega) (by rw [hcs]; simp only; omega)
              hlay0 (rootLive (st := st) ps 0 0 (ptrFrame body.wordParam ps 0) hw0 (by omega)
                (by rw [hsz]; simp only; omega))
          base := hbase
          sep := hsep
          bpOk := by simp [rootShape]
          envRel := rootMEnv env 0 0 hw0 hwp
          safe := E.safe
          notHalted := E.notHalted
          room := by simp only [rootShape]; rw [hcs]; simp only; omega
          vs := VS.of_none (paramS_ext _ _ _ _ _ _)
          sl := ⟨SlotsOk.paramLocs _ _ _ _,
            rootFEnv env 0 0 hw0 hwp (by
              -- `BP` is below `FR`, so setting it keeps the parameters' slots
              have hk := E.frame
              clear hwp hconf hlay0 hlive
              suffices ∀ {qs : List Ty} (e : Env qs), EnvWords G e → EnvWords (G.set BP st.root.base) e from
                this env hk
              intro qs e; induction e with
              | nil => intro _; trivial
              | cons v e ih =>
                intro hh
                refine ⟨?_, ih hh.2⟩
                rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega)]; exact hh.1),
            fun i hi => ⟨by have := paramLocs_slot _ _ _ _ i hi
                            simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this
                            exact this.2,
              by rw [htm]; exact List.not_mem_nil⟩⟩
          live := by simpa [rootShape, hwr] using hlive }

/-- `lowerEntry.Statement` holds: the entry's `.block BP` puts the root block's base in `BP`, and
then `lowerM_sound` applies at the root block, whose hypotheses `rootHyp` gives. -/
theorem lowerEntry : lowerEntry.Statement := by
  intro run ps r body start env G w k c E
  have hw := E.notHalted
  -- the entry: `.seq`, then `.block BP`, then the `.skip` that resumes the body
  refine ReachLG.step' hw (by
    simp only [exec1]; exact ReachLG.step' hw (by
      simp only [exec1]; exact ReachLG.step' hw (by
        simp only [exec1]
        exact (lowerM_sound run body E.memOk E.hookOk (calleeTm body)
          (rootShape body start.root.base.toNat) (callFrame body).paramBytes env k
          (G.set BP start.root.base) start.heap w c (Blocks.start start) (rootHyp E start.heap))
          (Blocks.start start) rfl rfl rfl)))

end Millipede.Flat

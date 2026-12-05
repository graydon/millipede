module

public import Millipede.Link.RefAnswer
public import Millipede.Link.SrcAnswerRef

@[expose] public section

/-!
# The domain of a reference export

A module's reference export answers a C call when the call's words denote an environment from
which the Core body is safe. This file builds the entry facts of the reference function's run
(`RefRootEntry`) from the C caller's words and memory, and puts such an entry in the export's
domain (`Part.Dom`).

Theorem map:
- `RModes.refRanges_none`, `RefDef.ranges_slots`, `RefDef.lentRanges_words`: the ranges that whole
  referents lend, read off the frame of slots (`RefDef.lentRanges`), by the parameter words
  (`refRanges`) or by the signature off the C argument words (`SigConv.ranges`), are the same.
- `RModes.paramsAt_of_argsDenote`: parameter words in the slots that denote an environment hold it
  in the frame and memory (`RModes.ParamsAt`).
- `ExportOpenRef.entry`: a running C entry with a placement that meets the guard gives the entry
  facts of the run (`RefRootEntry`), from the two lemmas above, `RModes.paramsAt_congr` and
  `rootFill_apart`.
- `RModes.outsAt_det`, `retSlots_det`: memories and frames that hold the same final values of
  canonical types agree on the writable ranges and the result slots.
- `srcPreDomRef`: such an entry lies in the export's domain (`Part.Dom`), from
  `ExportOpenRef.entry`, `exportAnswerRef`, the two lemmas above, `RefDef.lentKeep` and
  `Part.dom_of_ends`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat
open Millipede.Mod (viewP ModRun x64Tgt)

/-- The ranges that the reference parameters of modes `modes` lend as whole referents, read off the
frame `G`, are those that the parameter words in `G`'s slots lend. -/
theorem _root_.Millipede.RModes.refRanges_none (G : Frame) :
    ∀ {ps os : List Ty} (modes : RModes ps os) (j : Nat),
      modes.refRanges G (fun _ => none) j = refRanges ps modes.paramKinds (slotArgs G ps.length)
  | _, _, .nil, _ => by simp [RModes.refRanges, refRanges]
  | _, _, .own m, j | _, _, .shr m, j | _, _, .mut m, j => by
    simp [RModes.refRanges, refRanges, RModes.paramKinds, slotArgs_succ, ParamKind.range,
      ParamKind.words, ParamKind.isMut, RModes.refRanges_none G m (j + 1), viewBytes]

/-- Parameter words in the slots of frame `G` that denote the environment `env` with the kinds of
modes `modes` hold it in `G` and memory `h` as whole referents. -/
theorem _root_.Millipede.RModes.paramsAt_of_argsDenote {G : Frame} {h : Heap} :
    ∀ {ps os : List Ty} (modes : RModes ps os) (j : Nat) (env : Env ps),
      ArgsDenote h env modes.paramKinds (slotArgs G ps.length) →
      modes.ParamsAt G h (fun _ => none) j env
  | _, _, .nil, _, .nil, _ => trivial
  | _, _, .own m, j, .cons v env, hd | _, _, .shr m, j, .cons v env, hd
  | _, _, .mut m, j, .cons v env, hd => by
    simp only [RModes.paramKinds, ArgsDenote, slotArgs_succ, ParamKind.words, List.length_cons,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, ParamDenotes] at hd
    exact ⟨by first | exact hd.1.2 | exact refDenotes_iff_varRel.1 hd.1,
      m.paramsAt_of_argsDenote (j + 1) env hd.2⟩

/-- Two memories `m` and `m'` that both hold the final values `vs` of the `&mut` parameters of
modes `modes` as whole referents agree on every byte of a writable range those parameters lend,
when the referent types are canonical: each referent's bytes are then the encoding of its value. -/
theorem _root_.Millipede.RModes.outsAt_det {G : Frame} {m m' : Heap} :
    ∀ {ps os : List Ty} (modes : RModes ps os) (j : Nat) (vs : (Ty.tup os).carrier),
      (∀ t ∈ os, Data.Canonical t.carrier) →
      modes.OutsAt G m (fun _ => none) j vs → modes.OutsAt G m' (fun _ => none) j vs →
      ∀ b n, (b, n, true) ∈ modes.refRanges G (fun _ => none) j → ∀ a, InR b n a →
        m (UInt64.ofNat a) = m' (UInt64.ofNat a)
  | _, _, .nil, _, _, _, _, _, _, _, hb, _, _ => by simp [RModes.refRanges] at hb
  | _, _, .own md, j, vs, hc, ho, ho', b, n, hb, a, ha
  | _, _, .shr md, j, vs, hc, ho, ho', b, n, hb, a, ha => by
    simp only [RModes.refRanges, RModes.OutsAt, List.mem_cons, Prod.mk.injEq,
      and_false, false_or, Bool.true_eq_false] at hb ho ho'
    exact md.outsAt_det (j + 1) vs hc ho ho' b n hb a ha
  | _, _, .mut (t := t) md, j, vs, hc, ho, ho', b, n, hb, a, ha => by
    simp only [RModes.refRanges, RModes.OutsAt, List.mem_cons, Prod.mk.injEq, and_true] at hb ho ho'
    rcases hb with ⟨rfl, rfl⟩ | hb
    · -- the referent's bytes are the encoding of its final value in both memories
      haveI := hc t List.mem_cons_self
      obtain ⟨⟨B, hB, hrd⟩, -⟩ := ho
      obtain ⟨⟨B', hB', hrd'⟩, -⟩ := ho'
      rw [Data.reprBytes_canon hB] at hrd
      rw [Data.reprBytes_canon hB', ← hrd] at hrd'
      generalize (G (FR + _)).toNat = A at ha hrd'
      simp only [InR] at ha
      have hi : a - A < viewBytes t none := by omega
      have e : a = A + (a - A) := by omega
      rw [e, ← rd_getD m _ _ _ hi, ← rd_getD m' _ _ _ hi, hrd']
    · exact md.outsAt_det (j + 1) vs.2 (fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')) ho.2 ho'.2
        b n hb a ha

/-- Two ranges with a byte each that share no byte are disjoint. -/
theorem disj_of_apart {a la b lb : Nat} (ha : 0 < la) (hb : 0 < lb)
    (h : ∀ z, InR a la z → ¬ InR b lb z) : Disj a la b lb := by
  simp only [Disj]
  by_cases h1 : a + la ≤ b
  · exact .inl h1
  by_cases h2 : b + lb ≤ a
  · exact .inr h2
  exact absurd (by simp only [InR]; omega) (h (max a b) (by simp only [InR]; omega))

/-- A byte outside the root block, below the top of the address space, keeps its value when the
root block is filled. -/
theorem rootFill_apart {h : Heap} {root : Millipede.Block} {bytes : Nat → UInt8} {a : Nat}
    (hr : root.base.toNat + root.size < 2 ^ 64) (ha : a < 2 ^ 64)
    (hout : ¬ InR root.base.toNat root.size a) :
    rootFill h root bytes (UInt64.ofNat a) = h (UInt64.ofNat a) := by
  apply Millipede.initBlock_outside
  simp only [InR] at hout
  by_cases hle : root.base ≤ UInt64.ofNat a
  · rw [UInt64.toNat_sub_of_le _ _ hle]
    have := UInt64.le_iff_toNat_le.1 hle
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at this ⊢; omega
  · have hlt : (UInt64.ofNat a).toNat < root.base.toNat := by simpa [UInt64.le_iff_toNat_le] using hle
    rw [UInt64.toNat_sub]
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at hlt ⊢
    omega

/-- A reference function whose result comes back in words returns the words of its result slots. -/
theorem refKey_ret {d : RefDef} (hwr : refWordRet d.ret = true) :
    (refKey d).ret = retSlots RX d.ret.slotN := by
  have hrp : resPtr d.ret = false := by simp [resPtr, hwr]
  simp [refKey, callRefKey, hrp, hwr]

/-- Two frames that hold the same value of a canonical type in their result slots hold the same
words there. -/
theorem retSlots_det {t : Ty} [Data.Canonical t.carrier] {v : t.carrier} {F F' : Frame}
    (h : WordsRel t v F RX) (h' : WordsRel t v F' RX) :
    (retSlots RX t.slotN).map (·.eval F) = (retSlots RX t.slotN).map (·.eval F') := by
  obtain ⟨B, hB, hW⟩ := h
  obtain ⟨B', hB', hW'⟩ := h'
  rw [Data.reprBytes_canon hB] at hW
  rw [Data.reprBytes_canon hB'] at hW'
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hn : i < t.slotN := by simpa [retSlots] using hi
  simp only [List.getElem_map, retSlots, List.getElem_range]
  show F (RX + i) = F' (RX + i)
  rw [Flat.wordsAt_iff.1 hW i hn, Flat.wordsAt_iff.1 hW' i hn]

/-- The C argument words of a reference export whose result comes back in words are its parameter
words in reverse, one word per parameter. -/
theorem RefDef.cArgs_words {d : RefDef} {req : Env d.params → Prop} (ws : List UInt64)
    (hws : ws.length = d.params.length) (rp : UInt64) : (d.wordConv req).cArgs ws rp = ws.reverse := by
  have hk := d.modes.paramKinds_words
  have hkl := d.modes.paramKinds_length
  simp only [ExportConv.cArgs, RefDef.wordConv, ExportConv.ofRef, RefDef.src]
  rw [(cArgWords_ones _ ws hk).2, hkl, List.take_of_length_le (by omega)]

/-- The ranges that a reference export whose result comes back in words lends, read by its
signature off the C argument words in reverse slot order, are the ranges its whole referents lend,
reversed. -/
theorem RefDef.ranges_slots {d : RefDef} (hwr : refWordRet d.ret = true) (hwh : d.conv = d.wholeConv)
    (G : Frame) :
    (d.conv.ranges (slotArgs G d.params.length).reverse).map (fun r => (r.1.toNat, r.2.1, r.2.2)) =
      (d.lentRanges G (fun _ => none)).reverse := by
  have hrp : resPtr d.ret = false := by simp [resPtr, hwr]
  have hk := d.modes.paramKinds_words
  have hkl := d.modes.paramKinds_length
  have hsl : d.modes.wholeSizes.length = d.params.length := by
    have : ∀ {ps os : List Ty} (m : RModes ps os), m.wholeSizes.length = ps.length := by
      intro ps os m; induction m <;> simp_all [RModes.wholeSizes]
    exact this _
  have hret : d.conv.ret = .words := by simp [RefDef.conv, RetWay.ofRef, hwr]
  simp only [SigConv.ranges, hret]
  rw [hwh]; simp only [RefDef.wholeConv]
  rw [argRanges_reverse_noSlice d.modes.paramKinds_noSlice (by omega) (by simp [slotArgs_length, hkl]), List.map_reverse,
    ← refRanges_modes d.modes _ (slotArgs_length G _)]
  simp [RefDef.lentRanges, RefDef.resRange, hrp, RefDef.argFrame, RModes.refRanges_none]

/-- The ranges that a reference function whose result comes back in words lends as whole
referents are those that its parameter words in the slots of `G` lend. -/
theorem RefDef.lentRanges_words {d : RefDef} (hwr : refWordRet d.ret = true) (G : Frame) :
    d.lentRanges G (fun _ => none) = refRanges d.params d.modes.paramKinds (slotArgs G d.params.length) := by
  have hrp : resPtr d.ret = false := by simp [resPtr, hwr]
  simp [RefDef.lentRanges, RefDef.resRange, hrp, RefDef.argFrame, RModes.refRanges_none]

/-- The ranges that the contract of a reference export whose result comes back in words lends are
those that its parameter words lend. -/
theorem RefDef.wordConv_lent (d : RefDef) (req : Env d.params → Prop) (ws : List UInt64) (rp : UInt64) :
    (d.wordConv req).lent ws rp = refRanges d.params d.modes.paramKinds ws := by
  simp [RefDef.wordConv, ExportConv.lent, ExportConv.resRange, ExportConv.ofRef, RefDef.src, RefDef.toFnDef]

/-- Parameters each of which is owned or writable lend only writable ranges. -/
theorem refRanges_allMut : ∀ {ts : List Ty} {ks : List ParamKind} {ws : List UInt64},
    (∀ k ∈ ks, k.isMut = false → k = .word) → ∀ r ∈ refRanges ts ks ws, r.2.2 = true
  | [], _, _, _, r, hr => by simp [refRanges] at hr
  | _ :: _, [], _, _, r, hr => by simp [refRanges] at hr
  | t :: ts, k :: ks, ws, hk, r, hr => by
    simp only [refRanges, List.mem_append] at hr
    rcases hr with hr | hr
    · cases hm : k.isMut
      · obtain rfl := hk k List.mem_cons_self hm
        simp [ParamKind.range] at hr
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hr
        obtain ⟨q, -, rfl⟩ := hr
        exact hm
    · exact refRanges_allMut (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) r hr

/-- The facts about a reference function `d` alone that its run from its own block needs, and the
shape of the exports this file covers (proof-only evidence): the result comes back in words of a
canonical type, the `&mut` referent types are canonical, no parameter is a shared reference,
every referent has a byte, and the exit stores can zero each referent's padding. -/
structure RefStatic (d : RefDef) : Prop where
  /-- every owned parameter is passed as a word in a frame slot -/
  ownWords : ∀ j, d.modes.kinds[j]? = some .own → d.body.wordParam j = true
  /-- the signature passes each owned parameter as a word and lends each reference parameter's whole
  referent, so no parameter is a slice -/
  whole : d.conv = d.wholeConv
  /-- the body can hand back its `&mut` parameters in place -/
  conf : d.body.Conf d.tl = true
  /-- the memory lowering accepts the body -/
  memOk : d.body.memOk = true
  /-- the body writes only its owned and `&mut` parameters -/
  restr : d.body.Restr d.selfArgs.modeW
  /-- the body's building blocks are lawful -/
  lawful : d.body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : d.body.Frozen
  /-- the result comes back in words -/
  wordRet : refWordRet d.ret = true
  /-- the result type is canonical -/
  canonRet : Data.Canonical d.ret.carrier
  /-- each `&mut` referent type is canonical -/
  canonOuts : ∀ t ∈ d.outs, Data.Canonical t.carrier
  /-- no parameter is a shared reference: every parameter that is not writable is owned -/
  noShared : ∀ k ∈ d.modes.paramKinds, k.isMut = false → k = .word
  /-- every referent has a byte -/
  pos : ∀ G r, r ∈ d.lentRanges G (fun _ => none) → 0 < r.2.1
  /-- each `&mut` referent with padding is of a built type with padding at fixed offsets, so the
  exit stores leave its encoding -/
  padOk : d.modes.PadOk (fun _ => none) 0

/-- The facts about the module's export `j` of reference function `d`, with added function `f`, in
the driver's split that `srcPreDomRef` takes (proof-only evidence). -/
structure ExportOpenRef (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (refs : List RefDef) (p : Program) (parts : List Part) (P : Part) (f : FnDef)
    (d : RefDef) (j : Nat) (I : List Imp) : Prop where
  /-- the module is a part of the driver's split -/
  split : Mod.driverSplitRef o modOf top extras refs p x64Linux = .ok (parts.map (·.s))
  /-- the part is one of the split's -/
  mem : P ∈ parts
  /-- the part's compile ran its passes and gave its exports -/
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes
  /-- the export's function is added with the reference view `d` -/
  added : RefExportAdded extras refs f d
  /-- export `j` has `d`'s name -/
  exp : ∃ sg, P.out.exports[j]? = some sg ∧ sg.name = d.name
  /-- one import per signature -/
  len : I.length = P.base
  /-- the imports read their signatures' argument words -/
  read : ImpsReadSig P.out.imports I
  /-- the driver's lowering succeeds -/
  lowered : ∃ l, Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l
  /-- each import's stack holds its function's data block in the open program -/
  data : ∀ l, Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l →
    ∀ g im gf, openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)) g = some im →
      (openProgRef modOf extras refs l).funs[g]? = some gf → gf.data ≤ im.stack
  /-- the open run's hooks fit the body's calls -/
  hooks : ∀ l, Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l →
    ∀ oracle, d.body.HookOkR (openRun Millipede.X64.costModel oracle
      (openCalleeImps (openFunsRef modOf extras refs l)
        (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
          (Imp.ofList (impsBefore P.passes.maps I)))))
  /-- the export's convention is `d`'s -/
  conv : P.conv j = d.conv
  /-- the export's function in the allocated view has `d`'s block size -/
  rootData : (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data = d.frame.data
  /-- the export's argument words are the fixed words and one per parameter -/
  argWords : Mod.argWordsAt P.s.words P.base (P.base + j) = FR + d.params.length
  /-- the facts about `d` alone -/
  static : RefStatic d

/-- The facts about a C caller's entry of a reference export `d` with frame of slots `G`, memory
`h` and world `w` (proof-only evidence): the parameter words in `G`'s slots denote `env`, from which
the body is safe, the writable ranges are apart, no range wraps, and `G` is zero outside its
parameter slots. -/
structure RefCEntry (d : RefDef) (oracle : Oracle) (env : Env d.params) (G : Frame) (h : Heap)
    (w : World) : Prop where
  /-- the body is safe from the environment -/
  safe : d.body.safe oracle .nil env w
  /-- the parameter words denote the environment -/
  args : ArgsDenote h env d.modes.paramKinds (slotArgs G d.params.length)
  /-- the writable ranges are apart from every other range -/
  disjoint : MutDisjoint (refRanges d.params d.modes.paramKinds (slotArgs G d.params.length))
  /-- no range wraps past the top of the address space -/
  noWrap : ∀ b n m, (b, n, m) ∈ refRanges d.params d.modes.paramKinds (slotArgs G d.params.length) →
    b + n ≤ 2 ^ 64
  /-- the frame is zero outside the parameter slots -/
  zero : ∀ y, y < FR ∨ FR + d.params.length ≤ y → G y = 0

/-- The open run that the module's view before the passes gives the export's code, with the
module's imports `I` moved before the passes. -/
noncomputable abbrev refOpenRun (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable)
    (refs : List RefDef) (l : Compile.Lowered) (P : Part) (I : List Imp) (oracle : Oracle) : RunSetting :=
  openRun Millipede.X64.costModel oracle
    (openCalleeImps (openFunsRef modOf extras refs l)
      (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I))))

/-- A running C entry of a reference export, placed with a root block of the export's size whose
first state meets the guard, gives the entry facts of the reference function's run from that root
block with the blocks the call lends (`RefRootEntry`). The guard keeps the root and lent blocks
apart; each lent range is a lent block, because every referent has a byte; the writable ranges
are apart because they share no byte; and the root block's fill leaves the referents' bytes, so
the parameters the C words denote are in place. -/
theorem ExportOpenRef.entry {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part} {f : FnDef}
    {d : RefDef} {j : Nat} {I : List Imp} (X : ExportOpenRef o modOf top extras refs p parts P f d j I)
    {l : Compile.Lowered} (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l)
    {oracle : Oracle} {env : Env d.params} {G : Frame} {h : Heap} {w : World}
    (E : RefCEntry d oracle env G h w) (hw : w.halted = false)
    {so : StackOracle} {root : Millipede.Block} {bytes : Nat → UInt8} {f' : Frame}
    (hsz : root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data)
    (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
      (linEntry (P.base + j) f' (rootFill h root bytes) w
        (P.blocksAt j (slotArgs G d.params.length).reverse h so root))) :
    RefRootEntry (refOpenRun o modOf top extras refs l P I oracle) d
      (rootStart (rootFill h root bytes) so root) (P.lentBlocks j (slotArgs G d.params.length).reverse)
      (fun _ => none) env G w := by
  have S := X.static
  have hrp : resPtr d.ret = false := by simp [resPtr, S.wordRet]
  have hAF : d.argFrame G = G := by simp [RefDef.argFrame, hrp]
  have hsep : (P.blocksAt j (slotArgs G d.params.length).reverse h so root).Sep :=
    (hA 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)).1
  have hreach : (P.blocksAt j (slotArgs G d.params.length).reverse h so root).reach =
      root :: P.lentBlocks j (slotArgs G d.params.length).reverse := rfl
  have hsep' := hsep
  unfold Blocks.Sep at hsep'
  rw [hreach] at hsep'
  -- each lent range is a lent block
  have hblk : ∀ r ∈ d.lentRanges G (fun _ => none), ∃ blk ∈ P.lentBlocks j (slotArgs G d.params.length).reverse,
      blk.base.toNat = r.1 ∧ blk.size = r.2.1 := by
    intro r hr
    have hr' : r ∈ (d.lentRanges G (fun _ => none)).reverse := List.mem_reverse.2 hr
    rw [← RefDef.ranges_slots S.wordRet S.whole G] at hr'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
    have hpos := S.pos G _ hr
    refine ⟨⟨q.1, q.2.1, q.1⟩, ?_, rfl, rfl⟩
    simp only [Part.lentBlocks, X.conv, List.mem_filterMap]
    exact ⟨q, hq, by simp only at hpos; simp [Nat.pos_iff_ne_zero.1 hpos]⟩
  have hLR := RefDef.lentRanges_words S.wordRet G
  refine
    { ownWords := S.ownWords, conf := S.conf, memOk := S.memOk, hookOk := X.hooks l hl oracle,
      restr := S.restr, lawful := S.lawful, frozen := S.frozen, safe := E.safe, notHalted := hw,
      size := (by rw [X.rootData] at hsz; exact hsz), sep := hsep,
      covers := ?_, mutApart := ?_, views := fun _ _ he => (by cases he), params := ?_ }
  · -- each range lies in its block
    intro a n m hr
    obtain ⟨blk, hb, h1, h2⟩ := hblk _ hr
    exact ⟨blk, hb, by simp only at h1; omega, by simp only at h1 h2; omega⟩
  · -- the writable ranges share no byte with the other ranges, and each has a byte
    have hd := E.disjoint
    rw [← hLR] at hd
    exact hd.imp_of_mem fun hx hy hxy hm => disj_of_apart (S.pos G _ hx) (S.pos G _ hy) (hxy hm)
  · -- the referents lie outside the root block, so its fill keeps their bytes
    rw [hAF]
    refine RModes.paramsAt_congr d.modes 0 env (fun b n mb hm x hx => ?_)
      (d.modes.paramsAt_of_argsDenote 0 env E.args)
    have hm' : (b, n, mb) ∈ d.lentRanges G (fun _ => none) := by
      simp [RefDef.lentRanges, RefDef.resRange, hrp, hAF, hm]
    obtain ⟨blk, hb, h1, h2⟩ := hblk _ hm'
    have hap := (List.pairwise_cons.1 hsep'.1).1 blk hb
    have hbw := hsep'.2 blk (List.mem_cons_of_mem _ hb)
    have hrw := hsep'.2 root List.mem_cons_self
    simp only at h1 h2
    simp only [InR, Block.Apart] at hx hap
    exact rootFill_apart hrw (by omega) (by simp only [InR]; omega)

/-- A reference export with no shared reference parameter lends no read-only range. -/
theorem ExportOpenRef.shared_nil {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part} {f : FnDef}
    {d : RefDef} {j : Nat} {I : List Imp} (X : ExportOpenRef o modOf top extras refs p parts P f d j I)
    (G : Frame) : P.shared j (slotArgs G d.params.length).reverse = [] := by
  have S := X.static
  have hall : ∀ r ∈ d.conv.ranges (slotArgs G d.params.length).reverse, r.2.2 = true := by
    intro r hr
    have hm : (r.1.toNat, r.2.1, r.2.2) ∈ (d.lentRanges G (fun _ => none)).reverse := by
      rw [← RefDef.ranges_slots S.wordRet S.whole G]; exact List.mem_map_of_mem hr
    rw [List.mem_reverse, RefDef.lentRanges_words S.wordRet G] at hm
    exact refRanges_allMut S.noShared _ hm
  simp only [Part.shared, X.conv, SigConv.shared]
  exact List.filterMap_eq_nil_iff.2 fun r hr => by simp [hall r hr]

/-- An entry of a module's reference export lies in the export's domain when the C caller's
parameter words, in the slots of the frame `G`, denote an environment from which the body is
safe, the writable ranges are apart and none wraps (`RefCEntry`), and some placement of the
export's blocks meets the guard. The export returns a canonical result in words and lends only
writable ranges of canonical types (`RefStatic`).
A halted world ends every placement's call at its entry. From a running world each placement's
call ends with the Core result (`exportAnswerRef` from `ExportOpenRef.entry`), so every end has
the Core world within the Core steps, the returned words of the canonical result, and in the
writable ranges the encodings of the `&mut` parameters' final values (`RModes.outsAt_det`), which
`Part.dom_of_ends` takes from one placement for all. -/
theorem srcPreDomRef {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part} {f : FnDef}
    {d : RefDef} {j : Nat} {I : List Imp} (X : ExportOpenRef o modOf top extras refs p parts P f d j I)
    (hpin : ∀ q ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k d.params.length q)
    (hI0 : ∀ g im, Imp.ofList I g = some im → im.LendsNone) {oracle : Oracle} {env : Env d.params} {G f' : Frame} {h : Heap} {w : World}
    (E : RefCEntry d oracle env G h w) (hf : ArgsAt P.k (slotArgs G d.params.length).reverse f')
    (hplace : ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f' (rootFill h root bytes) w
          (P.blocksAt j (slotArgs G d.params.length).reverse h so root))) :
    P.Dom I j oracle (slotArgs G d.params.length).reverse h w := by
  have S := X.static
  haveI := S.canonRet
  obtain ⟨l, hl⟩ := X.lowered
  obtain ⟨sg, hexp, hsrc⟩ := X.exp
  have hrp : resPtr d.ret = false := by simp [resPtr, S.wordRet]
  have hAF : d.argFrame G = G := by simp [RefDef.argFrame, hrp]
  -- the frame agrees with `G` at the entry map, and `G` is zero in the slots the entry zeroes
  have hAg := agree_slotArgs hpin hf
  have hz : ∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0 := fun y hy => E.zero y (by
    have := Part.zerosAt_outside X.run hy; rw [X.argWords] at this; exact this)
  cases hw : w.halted
  · -- a running world: each placement's call ends with the Core result
    have run := fun (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8)
        (hsz : root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data)
        (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
          (linEntry (P.base + j) f' (rootFill h root bytes) w
            (P.blocksAt j (slotArgs G d.params.length).reverse h so root))) =>
      exportAnswerRef (start := rootStart (rootFill h root bytes) so root) X.split X.mem X.run X.added
        hexp hsrc hl X.len X.read (X.data l hl) hAg hz (X.entry hl E hw hsz hA)
        ⟨S.padOk, fun h => absurd h (by simp [hrp])⟩ hA
    obtain ⟨so₀, root₀, bytes₀, hsz₀, hA₀⟩ := hplace
    obtain ⟨s₀, -, -, -, -, E₀⟩ := run so₀ root₀ bytes₀ hsz₀ hA₀
    refine Part.dom_of_ends s₀.mem (X.shared_nil G) hI0
      (clk := (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).steps)
      (w' := (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).world)
      (rets := (refKey d).ret.map (·.eval s₀.frame)) hf ⟨so₀, root₀, bytes₀, hsz₀, hA₀⟩
      fun so root bytes hsz hA => ?_
    obtain ⟨s, clk, ⟨n, sL, hn, hclk, hmem, hwo, hfin⟩, hM, hle, E'⟩ := run so root bytes hsz hA
    simp only at hmem hwo hfin
    refine ⟨n, sL, hn, hfin.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩, hclk ▸ hle,
      hwo.trans E'.world, fun hrun => ?_, hM, fun hrun y hy => ?_⟩
    all_goals have hrunR : (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty)
      env w).world.halted = false := by rw [← E'.world, ← hwo]; exact hrun
    · -- the returned words hold the canonical Core result, which fixes them
      obtain ⟨fn, -, hfn, -, hr⟩ := hfin.resolve_left (by rw [hrun]; decide)
      refine ⟨fn, hfn, hr.symm.trans ?_⟩
      rw [refKey_ret S.wordRet]
      exact retSlots_det (E'.words hrunR S.wordRet) (E₀.words hrunR S.wordRet)
    · -- a byte of a writable range holds the encoding of a `&mut` parameter's final value
      rw [hmem]
      have hws : (slotArgs G d.params.length).length = d.params.length := slotArgs_length _ _
      have K := RefDef.lentKeep (req := fun _ => True) S.wordRet S.whole hws 0 (by
        rw [RefDef.wordConv_lent]; exact E.noWrap)
      rw [RefDef.cArgs_words _ hws] at K
      simp only [Part.lent, X.conv] at hy
      obtain ⟨b, n, hb, hin⟩ := K.within y hy
      rw [RefDef.wordConv_lent, ← RefDef.lentRanges_words S.wordRet G] at hb
      simp only [RefDef.lentRanges, RefDef.resRange, hrp, hAF, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hb
      have e := d.modes.outsAt_det 0 _ S.canonOuts (hAF ▸ E'.outs hrunR) (hAF ▸ E₀.outs hrunR) b n hb
        y.toNat hin
      simpa using e
  · -- a halted world ends every placement's call at its entry
    refine Part.dom_of_ends h (X.shared_nil G) hI0 (clk := 0) (w' := w) (rets := []) hf hplace
      fun so root bytes hsz hA => ?_
    have hO : OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f'
        (rootFill h root bytes) w (P.blocksAt j (slotArgs G d.params.length).reverse h so root)
        ⟨[], rootFill h root bytes, w⟩ 0 := ⟨0, _, rfl, rfl, rfl, rfl, .inl (by exact hw)⟩
    obtain ⟨⟨n, sL, hn, hclk, -, hwo, hfin⟩, hM⟩ := oreturns_halted (P' := viewP P.out P.passes)
      (I' := I) (g' := P.base + j) (f' := f') hw hO
    simp only at hwo
    refine ⟨n, sL, hn, hfin.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩, by omega, hwo,
      fun hrun => ?_, hM, fun hrun => ?_⟩
    all_goals simp only [hwo, hw, Bool.true_eq_false] at hrun

end Millipede.Comp.X64

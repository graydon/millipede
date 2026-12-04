module

public import Millipede.Link.SrcConv
public import Millipede.Link.SrcImps
public import Millipede.Link.SrcOpen
public import Millipede.Compile.LowerCallRefHook

@[expose] public section

/-!
# The import side of a call with reference arguments

An importing module runs a call of an import in one step, by the hook of the import's meaning
(`Imp.hook`). A call with reference arguments passes each reference as an address, and the callee
leaves each `&mut` parameter's final value in place, so the hook's memory holds those values and the
caller's other live bytes keep theirs. `Flat.RefHookSoundAt` says that a hook answers in this way
for a callee whose result comes back in one or two words, at the call sites with given arguments,
and `Flat.callRefHook` proves that a call through such a hook simulates the Core call. An export
lends the whole type of each reference parameter, so the hook of an import answers only where the
arguments view their whole referents (`RefHookSoundW`), a property of a call site that
`RArgs.wholeViews` checks from the argument places alone.

Theorem map:
- `importRefHook` proves `RefHookSoundW` for the hook of an import that meets the contract `ImpSrcC`
  of a reference function, for the modes that the export's parameter kinds spell
  (`RModes.paramKinds`). It is the reference analogue of `ImpSrc.hookSound`. At a call site the
  callee frame's parameter words denote the callee's environment and the ranges they lend are the
  argument places' storage (`RArgs.hookArgs`, which needs each reference parameter's storage to
  hold all of its type's bytes, `RArgs.Full`, from `RArgs.full_of_whole`). The `&mut` ranges are
  apart by the callee's layout invariant (`RArgs.lentR_apart`, from `RArgs.lentR_compat`), so the
  words meet the contract's safety precondition. The contract's answer then keeps every byte
  outside the `&mut` places (`RArgs.inMut_of_lentR`), returns the result's words
  (`retSlots_of_words`), and holds each `&mut` parameter's final value at its place, from which
  `RArgs.outs_comps` (with `pair_bytes`, `comps_shift` and `RArgs.lim_comps`) builds the bytes of
  the handed-back tuple whose in-place components are those places.
- `callRefHookW` joins the two: a hooked call of an import whose arguments view their whole types
  (`RArgs.whole_of_views`, from `Place.sz_of_viewsAll`: a slice `a[0..n]` of an array of `n`
  elements has the extent of its whole type) simulates the Core call (`RefHookSoundW.at`,
  `Flat.callRefHook`).
-/

namespace Millipede

/-- Whether an argument place views the whole of its type: it is a slice `a[0..n]` of an array of
`n` elements, or it is not a slice and not a variable of a type laid out as cells. -/
def Place.viewsAll {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .range (n := n) _ (.lit lo) (.lit len) => lo.toNat == 0 && len.toNat == n
  | _, .range _ _ _ => false
  | _, .rangeS _ _ _ => false
  | t, .var _ => match t.data.shape with
    | .slots _ _ => false
    | _ => true
  | _, _ => true

/-- Whether every reference argument of `args` views the whole of its type (`Place.viewsAll`). -/
def RArgs.wholeViews {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.wholeViews
  | _, _, .shr p as | _, _, .mut p as => p.viewsAll && as.wholeViews

end Millipede

namespace Millipede.Comp.X64

open Millipede.Flat

/-! ## The callee frame's parameter words -/

/-- The `&mut` parameters of a call with arguments `args`, as `mutParams` reads them from the
callee's parameter words: the type, the kind and the address of each `&mut` argument place's
storage, in parameter order. This is data. -/
def _root_.Millipede.RArgs.mutR {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → List (Ty × ParamKind × List UInt64)
  | _, _, .nil => []
  | _, _, .own _ as => as.mutR S env
  | _, _, .shr _ as => as.mutR S env
  | _, _, .mut (t := t) p as => (t, .ref true, [UInt64.ofNat (p.argSI S env).A]) :: as.mutR S env

/-- The ranges that the reference arguments of `args` lend, as `refRanges` reads them from the
callee's parameter words: the address of each argument place's storage, its type's size and whether
it is `&mut`, in parameter order. This is data. -/
def _root_.Millipede.RArgs.lentR {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → List (Nat × Nat × Bool)
  | _, _, .nil => []
  | _, _, .own _ as => as.lentR S env
  | _, _, .shr (t := t) p as => ((p.argSI S env).A, t.size, false) :: as.lentR S env
  | _, _, .mut (t := t) p as => ((p.argSI S env).A, t.size, true) :: as.lentR S env

/-- Every parameter kind of modes `modes` takes one argument word. -/
theorem _root_.Millipede.RModes.paramKinds_words : ∀ {ps os : List Ty} (modes : RModes ps os),
    ∀ k ∈ modes.paramKinds, k.words = 1
  | _, _, .nil => by simp [RModes.paramKinds]
  | _, _, .own m | _, _, .shr m | _, _, .mut m => by
    simpa [RModes.paramKinds, ParamKind.words] using m.paramKinds_words

/-- Parameters that take one argument word each take as many words as there are parameters, and C
passes their words in reverse, because a Core function lists its parameters last first. -/
theorem cArgWords_ones : ∀ (ks : List ParamKind) (ws : List UInt64), (∀ k ∈ ks, k.words = 1) →
    (ks.map ParamKind.words).sum = ks.length ∧ cArgWords ks ws = (ws.take ks.length).reverse
  | [], _, _ => by simp [cArgWords]
  | k :: ks, ws, h => by
    have ih := cArgWords_ones ks (ws.drop 1) fun k hk => h k (List.mem_cons_of_mem _ hk)
    have hk : k.words = 1 := h k List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, cArgWords, hk, ih.1, List.length_cons, ih.2]
    refine ⟨by omega, ?_⟩
    cases ws <;> simp

/-- The parameter kinds of modes `modes` list the modes' parameters. -/
theorem _root_.Millipede.RModes.paramKinds_length : ∀ {ps os : List Ty} (modes : RModes ps os),
    modes.paramKinds.length = ps.length
  | _, _, .nil => rfl
  | _, _, .own m | _, _, .shr m | _, _, .mut m => by simp [RModes.paramKinds, m.paramKinds_length]

/-- Every reference argument of `args` whose type is laid out as cells views its whole referent:
the bytes of its storage are all of the type's, so the callee may read and write each of them. A
call that passes such a parameter a shorter slice view does not meet this. This is proof-only
evidence. -/
def _root_.Millipede.RArgs.Whole {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.Whole S env
  | _, _, .shr (t := t) p as | _, _, .mut (t := t) p as =>
    ((∃ cnt sh, t.data.shape = .slots cnt sh) → (p.argSI S env).sz t = t.size) ∧ as.Whole S env

/-- Every reference argument's storage holds all of its type's bytes, whatever the type. This is
proof-only evidence. -/
def _root_.Millipede.RArgs.Full {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.Full S env
  | _, _, .shr (t := t) p as | _, _, .mut (t := t) p as => (p.argSI S env).sz t = t.size ∧ as.Full S env

/-- Arguments whose parameters have no type laid out as cells view their whole referents. -/
theorem _root_.Millipede.RArgs.whole_of_noSlots {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os),
      (∀ t ∈ ps, ∀ cnt sh, t.data.shape ≠ .slots cnt sh) → args.Whole S env
  | _, _, .nil, _ => trivial
  | _, _, .own _ as, h => as.whole_of_noSlots S env fun t ht => h t (List.mem_cons_of_mem _ ht)
  | _, _, .shr _ as, h | _, _, .mut _ as, h =>
    ⟨fun ⟨cnt, sh, hs⟩ => absurd hs (h _ List.mem_cons_self cnt sh),
      as.whole_of_noSlots S env fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- An argument place that views the whole of its type (`Place.viewsAll`) has storage of all the
type's bytes when the type is laid out as cells: such a place is a slice `a[0..n]` of an array of
`n` elements, whose extent `n · size` is the view type's size, or a place with no extent. -/
theorem _root_.Millipede.Place.sz_of_viewsAll {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    ∀ {t : Ty} (p : Place varTypes t), p.viewsAll = true →
      (∃ cnt sh, t.data.shape = .slots cnt sh) → (p.argSI S env).sz t = t.size
  | _, .range (t := T) (n := n) q lo len, hv, _ => by
    cases lo <;> cases len <;> simp only [Place.viewsAll, Bool.false_eq_true] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Place.argSI, Atom.denote, hv.2]
    exact sz_view (Nat.le_refl n)
  | _, .rangeS _ _ _, hv, _ => by simp [Place.viewsAll] at hv
  | t, .var m, hv, ⟨cnt, sh, hs⟩ => by simp [Place.viewsAll, hs] at hv
  | _, .field _ _, _, _ => rfl
  | _, .index (dflt := _) _ _, _, _ => rfl
  | _, .slot (dflt := _) _ _, _, _ => rfl
  | _, .pair2 (dflt := _) _ _ _, _, _ => rfl
  | _, .pair2S (dflt := _) _ _ _, _, _ => rfl

/-- Arguments that view the whole of their types (`RArgs.wholeViews`) view their whole referents in every run. -/
theorem _root_.Millipede.RArgs.whole_of_views {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os), args.wholeViews = true → args.Whole S env
  | _, _, .nil, _ => trivial
  | _, _, .own _ as, h => as.whole_of_views S env h
  | _, _, .shr p as, h | _, _, .mut p as, h => by
    simp only [RArgs.wholeViews, Bool.and_eq_true] at h
    exact ⟨p.sz_of_viewsAll S env h.1, as.whole_of_views S env h.2⟩

/-- A representation whose storage holds all of the type's bytes is one with no extent. -/
theorem VarRel.dropExt {h : Heap} {t : Ty} {v : t.carrier} {s : SI} (hv : VarRel h t v s)
    (hs : s.sz t = t.size) : VarRel h t v ⟨s.A, s.hole, none⟩ := by
  obtain ⟨B, hB, hb, -⟩ := hv
  exact ⟨B, hB, fun i hi hh => hb i (by rw [hs]; exact hi) hh, by simp⟩

/-- Every reference parameter of the callee frame of a call holds all of its type's bytes when the
arguments view their whole referents (`RArgs.Whole`): a variable of a type other than `Slots` has no
extent (`VarRel.ext_none`), and a `Slots` argument holds them by `RArgs.Whole`. -/
theorem _root_.Millipede.RArgs.full_of_whole {varTypes : List Ty} {h : Heap} {B : Nat} (wq : Nat → Bool)
    {S : List SI} {env : Env varTypes} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (penv : Env ps) (o A j : Nat),
      args.Whole S env →
      MEnvRel h B penv (slotW (fun _ => true) (args.locs wq o j) j) (args.semS wq B S env o A j) →
      args.Full S env
  | _, _, .nil, _, _, _, _, _, _ => trivial
  | _, _, .own _ as, .cons _ penv, o, A, j, hs, he => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, MEnvRel] at he
    exact as.full_of_whole wq penv _ _ _ hs he.2.2
  | _, _, .shr (t := t) p as, .cons v penv, o, A, j, hs, he
  | _, _, .mut (t := t) p as, .cons v penv, o, A, j, hs, he => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, MEnvRel] at he
    refine ⟨?_, as.full_of_whole wq penv _ _ _ hs.2 he.2.2⟩
    by_cases hsl : ∃ cnt sh, t.data.shape = .slots cnt sh
    · exact hs.1 hsl
    · exact SI.sz_none (VarRel.ext_none (he.1 (Or.inl (by simp [Loc.toW, Loc.isSlot, Loc.slot?])))
        fun cnt sh h' => hsl ⟨cnt, sh, h'⟩) t

/-- What the parameter words of a reference callee's frame `G` and the memory `h` give: they denote
the callee's environment, the ranges they lend are the argument places' storage, as are the `&mut`
parameters, and no lent range runs past the top of the address space. This is proof-only evidence. -/
structure HookArgs (h : Heap) (G : Frame) {varTypes ps os : List Ty} (S : List SI) (env : Env varTypes)
    (args : RArgs varTypes ps os) (penv : Env ps) : Prop where
  /-- the parameter words denote the callee's environment -/
  denotes : ArgsDenote h penv args.rmodes.paramKinds (slotArgs G ps.length)
  /-- the lent ranges are the argument places' storage -/
  ranges : refRanges ps args.rmodes.paramKinds (slotArgs G ps.length) = args.lentR S env
  /-- the `&mut` parameters are the `&mut` argument places -/
  muts : mutParams ps args.rmodes.paramKinds (slotArgs G ps.length) = args.mutR S env
  /-- no lent range wraps -/
  noWrap : ∀ x ∈ args.lentR S env, x.1 + x.2.1 ≤ 2 ^ 64

/-- The callee frame of a reference call whose owned parameters are words kept in frame slots, and
whose reference parameters hold all of their types' bytes (`RArgs.Full`), gives `HookArgs`. An owned parameter's
word is its value (`SlotRel` of a slot), a reference parameter's word is its referent's address
(`SlotRel` of an address slot), and the referent is live, so its address does not wrap and the
memory relation `VarRel` at it is `RefDenotes` (`refDenotes_iff_varRel`). -/
theorem _root_.Millipede.RArgs.hookArgs {varTypes : List Ty} {h : Heap} {G : Frame} {B : Nat}
    {bl : Blocks} {free : Nat} (hsep : bl.Sep) (wq : Nat → Bool) {S : List SI} {env : Env varTypes} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (penv : Env ps) (o A j : Nat),
      (∀ i, args.rmodes.paramKinds[i]? = some .word → wq (j + i) = true ∧ (ps.getD i .unit).wordTy = true) →
      args.Full S env →
      MEnvRel h B penv (slotW (fun _ => true) (args.locs wq o j) j) (args.semS wq B S env o A j) →
      FEnvRel G penv (slotW (fun _ => true) (args.locs wq o j) j) (args.semS wq B S env o A j) →
      LiveS bl free ps (args.semS wq B S env o A j) →
      HookArgs h G S env args penv
  | _, _, .nil, .nil, _, _, _, _, _, _, _, _ => ⟨by simp [ArgsDenote, slotArgs, RArgs.rmodes, RModes.paramKinds],
      rfl, rfl, by simp [RArgs.lentR]⟩
  | _, _, .own (t := t) _ as, .cons v penv, o, A, j, hw, hx, he, hf, hl => by
    obtain ⟨h0, ht⟩ := hw 0 (by simp [RArgs.rmodes, RModes.paramKinds])
    simp only [Nat.add_zero, List.getD_cons_zero] at h0 ht
    simp only [RArgs.semS, RArgs.locs, slotW, h0, ite_true, MEnvRel, FEnvRel, LiveS,
      Loc.toW] at he hf hl
    rw [slotsIn_rlocs, paramWords_true_length] at hf
    have ih := as.hookArgs hsep wq penv _ _ _ (fun i hi => by
        have := hw (i + 1) (by simpa [RArgs.rmodes, RModes.paramKinds] using hi)
        rw [show j + (i + 1) = j + 1 + i by omega] at this; simpa using this)
      hx he.2.2 hf.2 hl.2
    obtain ⟨-, -, -, hW⟩ := hf.1
    refine ⟨?_, ?_, ?_, ih.noWrap⟩
    · simp only [RArgs.rmodes, RModes.paramKinds, ArgsDenote, List.length_cons, slotArgs_succ,
        ParamKind.words, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      exact ⟨⟨ht, (wordsRel_one (Ty.wordTy_slotN ht)).1 hW⟩, ih.denotes⟩
    · simpa [RArgs.rmodes, RModes.paramKinds, refRanges, ParamKind.range, ParamKind.words,
        slotArgs_succ, RArgs.lentR] using ih.ranges
    · simpa [RArgs.rmodes, RModes.paramKinds, mutParams, ParamKind.isMut, ParamKind.words,
        slotArgs_succ, RArgs.mutR] using ih.muts
  | _, _, .shr (t := t) (ps := ps) p as, .cons v penv, o, A, j, hw, hx, he, hf, hl
  | _, _, .mut (t := t) (ps := ps) p as, .cons v penv, o, A, j, hw, hx, he, hf, hl => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, MEnvRel, FEnvRel, LiveS,
      Loc.toW, List.headD_cons, List.tail_cons] at he hf hl
    rw [slotsIn_rlocs, paramWords_true_length] at hf
    have ih := as.hookArgs hsep wq penv _ _ _ (fun i hi => by
        have := hw (i + 1) (by simpa [RArgs.rmodes, RModes.paramKinds] using hi)
        rw [show j + (i + 1) = j + 1 + i by omega] at this; simpa using this)
      hx.2 he.2.2 hf.2 hl.2
    -- the referent is live, so its address does not wrap
    have hsz : (p.argSI S env).sz t = t.size := hx.1
    have hlt := hl.1.1.lt hsep
    have hle := hl.1.1.le hsep
    rw [hsz] at hlt hle
    have hG : (G (FR + ps.length)).toNat = (p.argSI S env).A := by
      rw [hf.1.2, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
    have hv : VarRel h t v ⟨(p.argSI S env).A, none, none⟩ := by
      have := VarRel.dropExt (he.1 (Or.inl (by simp [Loc.isSlot, Loc.slot?]))) hsz
      rwa [p.argSI_hole S env] at this
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    all_goals simp only [RArgs.rmodes, RModes.paramKinds, ArgsDenote, refRanges, mutParams,
      RArgs.lentR, RArgs.mutR, List.length_cons, slotArgs_succ, ParamKind.words, ParamKind.range,
      ParamKind.isMut, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      ParamDenotes, hG, List.mem_cons] at hx ⊢
    · exact ⟨refDenotes_iff_varRel.2 hv, ih.denotes⟩
    · simp [ih.ranges]
    · first | (simp [ih.muts]; done) | simp [ih.muts, hf.1.2]
    · rcases hx with rfl | hx
      · show _ + _ ≤ 2 ^ 64; omega
      · exact ih.noWrap x hx

/-- Storage `s` of all of type `t`'s bytes with no hole, that a later parameter's facts `CompatAll`
keep apart from each writable reference argument when `s` or the argument is writable, shares no
byte with any range that a later reference argument lends, when one of them is writable. -/
theorem _root_.Millipede.RArgs.lentR_compat {varTypes : List Ty} {bp B : Nat} (wq : Nat → Bool)
    {S : List SI} {env : Env varTypes} {t : Ty} {l : Loc} {s : SI} {w : Bool}
    (hs : s.sz t = t.size ∧ s.hole = none) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat),
      args.Full S env →
      CompatAll bp t l s w ps (slotW (fun _ => true) (args.locs wq o j) j) (args.semS wq B S env o A j)
        args.modeW →
      ∀ y ∈ args.lentR S env, (w || y.2.2) = true → ∀ z, InR s.A t.size z → ¬ InR y.1 y.2.1 z
  | _, _, .nil, _, _, _, _, _ => by simp [RArgs.lentR]
  | _, _, .own _ as, o, A, j, hx, hc => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, CompatAll, RArgs.modeW, RArgs.lentR] at hc ⊢
    exact as.lentR_compat wq hs _ _ _ hx hc.2
  | _, _, .shr (t := t') p as, o, A, j, hx, hc | _, _, .mut (t := t') p as, o, A, j, hx, hc => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, CompatAll, RArgs.modeW, RArgs.lentR,
      List.mem_cons, List.headD_cons, List.tail_cons] at hc ⊢
    have hxh := p.argSI_hole S env
    rintro y (rfl | hy)
    · -- the head argument: `Compat` keeps the two storages apart outside their holes, which are empty
      intro hwm z hz hz'
      have h1 : s.In t z := SI.In_iff.2 (by rwa [hs.1])
      have h2 : (p.argSI S env).In t' z := SI.In_iff.2 (by rwa [hx.1])
      rcases Bool.or_eq_true_iff.1 hwm with hw | hw
      · have := hc.1.2.2.2.1 hw z h1 h2; simp [SI.inHole, hxh] at this
      · have := hc.1.2.2.2.2 (by revert hw; simp) z h2 h1; simp [SI.inHole, hs.2] at this
    · exact as.lentR_compat wq hs _ _ _ hx.2 hc.2 y hy

/-- The ranges that the reference arguments of a callee frame obeying the layout invariant lend are
apart as `MutDisjoint` asks: each reference parameter is `Compat` with every later one
(`RArgs.lentR_compat`). -/
theorem _root_.Millipede.RArgs.lentR_apart {varTypes : List Ty} {bp n B : Nat} (wq : Nat → Bool)
    {S : List SI} {env : Env varTypes} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat),
      args.Full S env →
      Lay bp n ps (slotW (fun _ => true) (args.locs wq o j) j) (args.semS wq B S env o A j) args.modeW →
      MutDisjoint (args.lentR S env)
  | _, _, .nil, _, _, _, _, _ => by simp [RArgs.lentR, MutDisjoint]
  | _, _, .own _ as, o, A, j, hx, hl => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, Lay, RArgs.modeW, RArgs.lentR] at hl ⊢
    exact as.lentR_apart wq _ _ _ hx hl.2.2
  | _, _, .shr p as, o, A, j, hx, hl | _, _, .mut p as, o, A, j, hx, hl => by
    simp only [RArgs.semS, RArgs.locs, slotW, ite_true, Lay, RArgs.modeW, RArgs.lentR,
      List.headD_cons, List.tail_cons] at hl ⊢
    exact List.pairwise_cons.2 ⟨fun y hy => as.lentR_compat wq ⟨hx.1, p.argSI_hole S env⟩ _ _ _
      hx.2 hl.2.1 y hy, as.lentR_apart wq _ _ _ hx.2 hl.2.2⟩

/-- A byte of a writable range that the reference arguments lend is a byte of a `&mut` argument
place's storage, when the storage holds all of its type's bytes. -/
theorem _root_.Millipede.RArgs.inMut_of_lentR {varTypes : List Ty} {S : List SI} {env : Env varTypes}
    {x : Nat} : ∀ {ps os : List Ty} (args : RArgs varTypes ps os), args.Full S env →
      ∀ b n, (b, n, true) ∈ args.lentR S env → InR b n x → args.InMut S env x
  | _, _, .nil, _ => by simp [RArgs.lentR]
  | _, _, .own _ as, hx => fun b n hm hr => as.inMut_of_lentR hx b n hm hr
  | _, _, .shr _ as, hx => by
    simp only [RArgs.lentR, RArgs.InMut, List.mem_cons]
    rintro b n (hm | hm) hr
    · simp at hm
    · exact as.inMut_of_lentR hx.2 b n hm hr
  | _, _, .mut (t := t) p as, hx => by
    simp only [RArgs.lentR, RArgs.InMut, List.mem_cons]
    rintro b n (hm | hm) hr
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, -⟩ := hm
      exact Or.inl (SI.In_iff.2 (by rwa [hx.1]))
    · exact Or.inr (as.inMut_of_lentR hx.2 b n hm hr)

/-! ## The handed-back tuple from the referents' bytes -/

/-- Reading at an address taken modulo `2^64` reads the same bytes, because memory is addressed by
64-bit words. -/
theorem rd_toNat_ofNat (m : Heap) (A n : Nat) : rd m (UInt64.ofNat A).toNat n = rd m A n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have e1 := rd_getD m (UInt64.ofNat A).toNat n i (by simpa using h1)
  have e2 := rd_getD m A n i (by simpa using h1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e2
  rw [e1, e2]
  congr 1
  apply UInt64.toNat_inj.1
  simp [Nat.add_mod]

/-- A pair is represented by some bytes that hold given representations of its two components at
their offsets. -/
theorem pair_bytes {a b : Ty} (x : a.carrier) (y : b.carrier) {Bx By : List UInt8}
    (hx : Data.reprBytes x Bx) (hy : Data.reprBytes y By) :
    ∃ bs, @Data.reprBytes (Ty.pair a b).carrier _ (x, y) bs ∧ slice bs 0 a.size = Bx ∧
      slice bs (sndOff a b) b.size = By := by
  have hlx : Bx.length = a.size := Data.reprBytes_length hx
  have hly : By.length = b.size := Data.reprBytes_length hy
  have h1 : a.size ≤ sndOff a b := fst_le_sndOff a b
  have h2 : sndOff a b + b.size ≤ (Ty.pair a b).size := sndOff_add_le a b
  let E := @Data.encodeBytes (Ty.pair a b).carrier _ (x, y)
  have hE : E.length = (Ty.pair a b).size := Data.encodeBytes_length _
  have hl1 : (splice E 0 Bx).length = (Ty.pair a b).size := by rw [splice_length _ _ _ (by omega)]; exact hE
  have hl2 : (splice (splice E 0 Bx) (sndOff a b) By).length = (Ty.pair a b).size := by
    rw [splice_length _ _ _ (by omega)]; exact hl1
  have hs0 : slice (splice (splice E 0 Bx) (sndOff a b) By) 0 a.size = Bx := by
    rw [slice_splice_of_le _ _ _ _ _ (by omega) (by omega), ← hlx]
    exact slice_splice_same _ _ _ (by omega)
  have hs1 : slice (splice (splice E 0 Bx) (sndOff a b) By) (sndOff a b) b.size = By := by
    rw [← hly]; exact slice_splice_same _ _ _ (by omega)
  exact ⟨_, pair_of_slices x y _ hl2 (by rw [hs0]; exact hx) (by rw [hs1]; exact hy), hs0, hs1⟩

/-- A component of a tuple lies inside the tuple. -/
theorem tupComps_bound : ∀ (os : List Ty), ∀ q ∈ (tupOffs os 0).zip (os.map Ty.size),
    q.1 + q.2 ≤ (Ty.tup os).size
  | [], q, h => by simp at h
  | t :: os, q, h => by
    rw [tupOffs, tupOffs_add, List.map_cons, List.zip_cons_cons, List.mem_cons, List.zip_map_left,
      List.mem_map] at h
    have h1 := fst_le_sndOff t (Ty.tup os)
    have h2 := sndOff_add_le t (Ty.tup os)
    have e : (Ty.tup (t :: os)).size = (Ty.pair t (Ty.tup os)).size := rfl
    rcases h with rfl | ⟨q', hq', rfl⟩
    · simp only [Nat.zero_add]; omega
    · have := tupComps_bound os q' hq'
      simp only [Prod.map_fst, Prod.map_snd, id_eq, Nat.zero_add] at this ⊢
      omega

/-- In-place components that the bytes `T` of a tuple hold at the tuple's offsets, the bytes `bs`
hold at the same offsets moved by `base`, when `T` is the slice of `bs` at `base`. -/
theorem comps_shift {os : List Ty} {L : List Nat} {T bs : List UInt8} {base : Nat}
    {P : Nat → Nat → List UInt8} (hT : slice bs base (Ty.tup os).size = T)
    (h : ∀ c ∈ L.zip ((tupOffs os 0).zip (os.map Ty.size)), slice T c.2.1 c.2.2 = P c.1 c.2.2) :
    ∀ c ∈ L.zip ((tupOffs os base).zip (os.map Ty.size)), slice bs c.2.1 c.2.2 = P c.1 c.2.2 := by
  intro c hc
  rw [tupOffs_add, List.zip_map_left, List.zip_map_right, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  have hb := tupComps_bound os c'.2 (List.of_mem_zip hc').2
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  rw [Nat.add_comm, ← slice_slice bs base (Ty.tup os).size _ _ hb, hT]
  exact h c' hc'

/-- Memory that holds the final value of each `&mut` parameter at its argument place's storage, as
`OutsDenote` reads it, holds the components of some bytes that represent the tuple of those values:
each component's bytes are those at the storage of its parameter, numbered as the frame facts `SS`
number them. The bytes are built pair by pair (`pair_bytes`). -/
theorem _root_.Millipede.RArgs.outs_comps {varTypes : List Ty} {m : Heap} {S : List SI}
    {env : Env varTypes} (SS : List SI) (wq : Nat → Bool) (B : Nat) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat) (v : (Ty.tup os).carrier),
      (∀ i, SS.getD (j + i) default = (args.semS wq B S env o A j).getD i default) →
      OutsDenote m (args.mutR S env) os v →
      ∃ T, Data.reprBytes v T ∧ ∀ c ∈ (args.mutIdx j).zip ((tupOffs os 0).zip (os.map Ty.size)),
        slice T c.2.1 c.2.2 = rd m (SS.getD c.1 default).A c.2.2
  | _, _, .nil, _, _, _, v, _, _ => ⟨_, Data.reprBytes_encode v, by simp [RArgs.mutIdx]⟩
  | _, _, .own (t := t) _ as, o, A, j, v, hS, hv => by
    obtain ⟨T, hT, hc⟩ := as.outs_comps SS wq B (o + if wq j then t.size else 8)
      (A + if wq j then 0 else t.size) (j + 1) v (fun i => by
        rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS]) hv
    exact ⟨T, hT, by simpa [RArgs.mutIdx] using hc⟩
  | _, _, .shr _ as, o, A, j, v, hS, hv => by
    obtain ⟨T, hT, hc⟩ := as.outs_comps SS wq B (o + 8) A (j + 1) v (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS]) hv
    exact ⟨T, hT, by simpa [RArgs.mutIdx] using hc⟩
  | _, _, .mut (t := t) p as, o, A, j, v, hS, hv => by
    obtain ⟨⟨B0, hB0, hrd⟩, hv'⟩ := hv
    obtain ⟨T, hT, hc⟩ := as.outs_comps SS wq B (o + 8) A (j + 1) v.2 (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS]) hv'
    obtain ⟨bs, hbs, hs0, hs1⟩ := pair_bytes v.1 v.2 hB0 hT
    have h0 : SS.getD j default = p.argSI S env := by simpa [RArgs.semS] using hS 0
    refine ⟨bs, hbs, fun c hc' => ?_⟩
    simp only [RArgs.mutIdx, tupOffs, List.map_cons, List.zip_cons_cons, List.mem_cons,
      Nat.zero_add] at hc'
    rcases hc' with rfl | hc'
    · simp only [h0]; rw [hs0, ← hrd, rd_toNat_ofNat]
    · exact comps_shift (P := fun i n => rd m (SS.getD i default).A n) hs1 hc c hc'

/-- The storage of each in-place component of a call's handed-back tuple, which is a `&mut` argument
place's, holds all of the component's bytes when every reference argument's storage holds all of
its type's (`RArgs.Full`). -/
theorem _root_.Millipede.RArgs.lim_comps {varTypes : List Ty} {S : List SI} {env : Env varTypes}
    (SS : List SI) (wq : Nat → Bool) (B : Nat) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat) (offs : List Nat),
      (∀ i, SS.getD (j + i) default = (args.semS wq B S env o A j).getD i default) →
      args.Full S env →
      ∀ c ∈ (args.mutIdx j).zip (offs.zip (os.map Ty.size)), (SS.getD c.1 default).lim c.2.2 = c.2.2
  | _, _, .nil, _, _, _, _, _, _ => by simp [RArgs.mutIdx]
  | _, _, .own (t := t) _ as, o, A, j, offs, hS, hF =>
    as.lim_comps SS wq B (o + if wq j then t.size else 8) (A + if wq j then 0 else t.size) (j + 1) offs
      (fun i => by rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS]) hF
  | _, _, .shr _ as, o, A, j, offs, hS, hF =>
    as.lim_comps SS wq B (o + 8) A (j + 1) offs
      (fun i => by rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS]) hF.2
  | _, _, .mut (t := t) p as, o, A, j, offs, hS, hF => by
    have ih := as.lim_comps (S := S) (env := env) SS wq B (o + 8) A (j + 1)
    cases offs with
    | nil => simp
    | cons o' offs =>
      have h0 : SS.getD j default = p.argSI S env := by simpa [RArgs.semS] using hS 0
      simp only [RArgs.mutIdx, List.map_cons, List.zip_cons_cons, List.mem_cons]
      rintro c (rfl | hc)
      · rw [h0]; exact hF.1
      · exact ih offs (fun i => by rw [show j + 1 + i = j + (i + 1) by omega, hS (i + 1)]; simp [RArgs.semS])
          hF.2 c hc

/-- `RefHookSoundAt` at every call site with arguments of modes `modes` that view their whole
referents (`RArgs.Whole`): the hook of an export, which lends the whole type of each reference parameter,
answers only at those. This is proof-only evidence. -/
def RefHookSoundW (run : RunSetting) {ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (modes : RModes ps os) (hk : CallHook) : Prop :=
  ∀ {varTypes : List Ty} (args : RArgs varTypes ps os) (shape : FrameShape) (env : Env varTypes)
    (bl : Blocks) (vs : List UInt64) (h : Heap) (w : World),
    args.rmodes = modes → args.Whole shape.slotInfo env →
    MHyp run (bl.push (callRefFrame body args).data) body (callTl r args)
      (shape.refCallee args body.wordParam (fun _ => true) env
        (bl.push (callRefFrame body args).data).cur.base.toNat (shape.frameBase + shape.frameBytes)
        ((callRefFrame body args).paramBytes + r.size))
      (callRefFrame body args).paramBytes (args.denote env)
      ((Frame.ofList vs).set BP (bl.push (callRefFrame body args).data).cur.base) h w →
    RefHookAnswers run body hk
      (fun a => InLive bl a ∧ (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (fun v f m => (∃ fq : Frame,
        TQ (.split 0 (args.comps r)) (bl.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
        WordsRel r v.1 f RX)
      (args.denote env) vs h w

/-- A hook that answers at the call sites whose arguments view their whole referents answers for a
call with arguments `args` of its modes that view their whole referents in every run, which
`RArgs.whole_of_views` gives from `RArgs.wholeViews` and `RArgs.whole_of_noSlots` when no parameter
has a type laid out as cells. -/
theorem RefHookSoundW.at {run : RunSetting} {varTypes ps os : List Ty} {r : Ty}
    {body : Exp [] ps (.pair r (.tup os))} {modes : RModes ps os} {hk : CallHook}
    (h : RefHookSoundW run body modes hk) {args : RArgs varTypes ps os} (hm : args.rmodes = modes)
    (hw : ∀ S env, args.Whole S env) : RefHookSoundAt run body args hk :=
  fun shape env bl vs hp w => h args shape env bl vs hp w hm (hw _ _)

/-- A hooked reference call of an import whose arguments view the whole of their types
(`RArgs.wholeViews`) simulates the Core call, when the hook
answers at whole-view call sites (`RefHookSoundW`, which `importRefHook` gives). -/
theorem callRefHookW {run : RunSetting} {varTypes ps os : List Ty} {r u : Ty} {name : String}
    {req : Env ps → Prop} {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os}
    {k : Exp [] (r :: varTypes) u}
    (hm : args.memOk = true) (hmo : args.mutOk [] = true) (hvw : args.viewsOk body = true)
    (hCb : body.Conf (callTl r args) = true) (hwr : refWordRet r = true) (hw6 : ps.length ≤ ABIW)
    (hwv : args.wholeViews = true) (ihk : MSoundAt run k)
    (hcall : CalleeOk run (refCalleeOf name body args) (MSoundAt run body)
      (RefHookSoundW run body args.rmodes)) :
    MSoundAt run (.callRefB name req body args k) :=
  callRefHook run name req body args k hm hmo hvw hCb hwr hw6 ihk
    (hcall.mapH fun _ h => h.at rfl fun S env => args.whole_of_views S env hwv)

/-- The hook of an import that meets the contract of a reference function answers for the
function's body. The import is a compiled export of `src`, whose Core function `name` has parameters
`ps`, whose kinds are those of the modes `modes`, and the Core result of the declared result `r`
and the `&mut` values of types `os`; the declared result comes back in one or two words. The
import reads its words at the locations of the entry map `E`, which pins each parameter to its C
argument register. -/
def importRefHook.Statement : Prop :=
  ∀ (k : Nat) (src : ExportSrc) {ps os : List Ty} {r : Ty} (name : String)
    (body : Exp [] ps (.pair r (.tup os))) (hfn : src.fn = ⟨name, ps, .pair r (.tup os), body⟩)
    (modes : RModes ps os) (im : Imp) (E : RegAlloc.LocMap) (n : Nat) (run : RunSetting),
    modes.paramKinds = src.kinds →
    ImpSrcC k (.ofRef src (show src.fn.ret = .pair r (.tup os) by rw [hfn]) .words) im → im.ReadsAt E n →
    (∀ p ∈ E, EntryPin k ps.length p) → ps.length ≤ 6 → refWordRet r = true →
    run.costModel = Millipede.X64.costModel →
    RefHookSoundW run body modes ((im.before E).hook run.oracle)

/-- The hook of the import `im.before E` seen before allocation, where `im` meets the contract
`ImpSrcC` of a function with reference parameters, answers for the function's body at every call
site whose arguments view their whole referents (`RefHookSoundW`). The callee frame of the call holds the parameter words: an owned parameter's
value and each reference argument place's address (`RArgs.hookArgs`). They denote the callee's
environment, their `&mut` ranges are apart (`RArgs.lentR_apart`) and none wraps, so they meet the
safety precondition. A frame `vs'` that holds their C words in the argument registers agrees with
the callee frame at `E`, so the contract gives the precondition, the cost, the world and, in a
running world, the bytes kept outside the `&mut` places (`RArgs.inMut_of_lentR`), the result's words
and each `&mut` parameter's final value at its place, from which `RArgs.outs_comps` builds the
handed-back tuple's in-place components. -/
theorem importRefHook : importRefHook.Statement := by
  intro k src ps os r name body hfn modes im E n run hkinds hI hr hpin hwords hwr hcm
  obtain ⟨fn, kinds, req⟩ := src
  dsimp only at hfn hkinds
  subst hfn hkinds
  intro varTypes args shape env bl vs h w hmodes hwhole H
  subst hmodes
  have hown : ∀ j, args.rmodes.paramKinds[j]? = some .word → body.wordParam j = true := hI.fit.ownSlots
  -- the callee frame's reference parameters have neither extent nor hole
  have hx := args.full_of_whole body.wordParam (args.denote env) 0 _ 0 hwhole H.envRel
  -- the parameter words of the callee frame
  have HA := args.hookArgs H.sep body.wordParam (args.denote env) 0 _ 0 (fun i hi => by
      have := hown i hi
      simp only [Exp.wordParam, Bool.and_eq_true] at this
      exact ⟨by simpa using hown i hi, this.1.2⟩) hx H.envRel H.sl.rel H.live
  have hset : slotArgs ((Frame.ofList vs).set BP (bl.push (callRefFrame body args).data).cur.base)
      ps.length = slotArgs (Frame.ofList vs) ps.length := by
    simp only [slotArgs, List.map_inj_left]
    intro i _; exact Frame.set_ne _ _ (by simp [BP, FR])
  obtain ⟨hden0, hran0, hmut0, hnw0⟩ := HA
  rw [hset] at hden0 hran0 hmut0
  let ws := slotArgs (Frame.ofList vs) ps.length
  obtain ⟨hwsum, hc⟩ := cArgWords_ones args.rmodes.paramKinds ws args.rmodes.paramKinds_words
  have hlen : args.rmodes.paramKinds.length = ps.length := RModes.paramKinds_length _
  have hwl : ws.length = ps.length := slotArgs_length _ _
  have htake : ws.take (ExportSrc.words ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩) = ws := by
    rw [ExportSrc.words]; simp only; rw [hwsum, hlen, List.take_of_length_le (by omega)]
  -- a frame `vs'` holding the C words in the argument registers agrees with the callee frame
  obtain ⟨vs', hA⟩ := argsAt_list k ws.reverse (by simp only [List.length_reverse]; omega)
  have hA' : ArgsAt k (cArgWords args.rmodes.paramKinds ws) (Frame.ofList vs') := by
    rw [hc, hlen, List.take_of_length_le (by omega)]; exact hA
  have hLA : LocsAgree E (movedArgs E vs) vs' := movedArgs_agree (agree_slotArgs hpin hA)
  have hmean := hr.mean run.oracle _ _ h w hLA
  -- the entry meets the contract's safety precondition
  have hden : ArgsDenote h (args.denote env) args.rmodes.paramKinds
      (ws.take (ExportSrc.words ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩)) := by
    rw [htake]; exact hden0
  have hlent : refRanges ps args.rmodes.paramKinds
      (ws.take (ExportSrc.words ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩)) ++ [] =
      args.lentR shape.slotInfo env := by
    rw [htake, hran0, List.append_nil]
  have hdis : MutDisjoint (args.lentR shape.slotInfo env) :=
    args.lentR_apart body.wordParam 0 _ 0 hx H.lay
  have entry : ConvEntry k (.ofRef ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩ rfl .words)
      run.oracle ws 0 h w vs' (args.denote env) :=
    ⟨hA', hden, (show MutDisjoint (refRanges ps args.rmodes.paramKinds (ws.take (ExportSrc.words ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩)) ++ []) by
        rw [hlent]; exact hdis), fun b n m hm => hnw0 _ (by rw [← hlent]; exact hm),
      fun hp => (by cases hp), H.safe⟩
  have hcore := hI.core run.oracle ws 0 h w vs' _ entry H.notHalted
  rw [← hmean] at hcore
  refine ⟨hr.pre _ _ _ _ _ (fun p hp => (hLA p hp).symm)
      (hI.pre run.oracle ws 0 h w vs' ⟨⟨_, hden, H.safe⟩, entry.disjoint, entry.noWrap, entry.resAligned⟩ hA'),
    by show (im.mean _ _ _ _).world = _; rw [hcore.world, Exp.exec_world]; rfl,
    by rw [hcm]; exact le_of_eq_of_le (hr.cost _ _ _ _ _ hLA) (hI.cost run.oracle ws 0 h w vs' _ entry),
    fun hrun a hka => ?_, fun hrun => ?_⟩
  · -- a byte outside the `&mut` places lies in no writable lent range
    obtain ⟨hl, -, hnm⟩ := hka
    have ha : a < 2 ^ 64 := (hl.push _).lt H.sep
    refine hcore.keeps hrun _ fun b m hm hin => hnm (args.inMut_of_lentR hx b m
      (by rw [← hlent]; exact hm) ?_)
    rwa [UInt64.toNat_ofNat_of_lt' (by show a < 2 ^ 64; exact ha)] at hin
  · -- the result's words, and the tuple's in-place components from the `&mut` parameters' values
    have hR := hcore.rets hrun
    obtain ⟨f₁, hret, hW⟩ := retSlots_of_words RX hR.1 hR.2
    have hout : OutsDenote (im.mean run.oracle (movedArgs E vs) h w).bytes
        (mutParams ps args.rmodes.paramKinds (ws.take (ExportSrc.words ⟨⟨name, ps, _, body⟩, args.rmodes.paramKinds, req⟩))) os
        (body.denote run.oracle .nil (args.denote env) w).1.2 := hcore.writes hrun
    rw [htake, hmut0] at hout
    obtain ⟨T, hT, hcT⟩ := args.outs_comps (args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env 0
        (shape.frameBase + shape.frameBytes) 0) body.wordParam
      (bl.push (callRefFrame body args).data).cur.base.toNat 0 (shape.frameBase + shape.frameBytes) 0 _
      (fun i => by rw [Nat.zero_add]) hout
    obtain ⟨bs, hbs, -, hs1⟩ := pair_bytes _ _ (Data.reprBytes_encode _) hT
    rw [Exp.exec_val]
    refine ⟨f₁, hret, ⟨f₁, bs, hbs, by simp [slice, rd], fun c hcm' => ?_⟩, hW⟩
    have hns := args.mutIdx_notSlot (wq := body.wordParam) (wp := fun _ => true) 0 0 c.1
      (List.of_mem_zip hcm').1
    rw [CompAt.mem (by first
      | simpa [Loc.isSlot] using hns.2
      | simpa [Loc.isSlot, Option.isSome_eq_false_iff] using hns.2)]
    have hsx := args.lim_comps (args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat
        shape.slotInfo env 0 (shape.frameBase + shape.frameBytes) 0) body.wordParam _ 0 _ 0 _
      (fun i => by rw [Nat.zero_add]) hx c hcm'
    rw [hsx, rdS_eq_rd]
    exact comps_shift (P := fun i m' => rd (im.mean run.oracle (movedArgs E vs) h w).bytes
      ((args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env 0
        (shape.frameBase + shape.frameBytes) 0).getD i default).A m') hs1 hcT c hcm'

end Millipede.Comp.X64

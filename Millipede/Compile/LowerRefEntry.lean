module

public import Millipede.Compile.RefEntryStatement

@[expose] public section

/-!
# The code of a function with reference parameters, run from its own block

A function with reference parameters that a C caller or another module enters runs from the root
block of a start, and the referents of its reference parameters lie in blocks that the caller
lends. This module builds the lowering's hypotheses `MHyp` at that entry and proves
`lowerRefEntry.Statement` whether the result comes back in words, through the result pointer or not at all. The
callee's side of a reference call, `refCalleeHyp`, builds the hypotheses from
the facts `RefCalleeAt`; here the caller is the function's own parameter list, passed to itself by
`varRArgs`, whose run-time facts `RModes.rootS` put each referent at the address in its parameter's
frame slot, with the extent that the entry gives a slice.

Theorem map:
- `RModes.temps_root`, `RModes.refsOut_root` (with `RModes.refsApart_root`), `RModes.envRel_root`,
  `RModes.frameRel_root` and `RModes.ext_root` give the fields of `RefCalleeAt` at the root, by
  induction over the modes.
- `RefRootEntry.lentIn` puts every lent range in a lent block apart from the root block.
- `rootRefHyp`: `MHyp` at the root block from `RefRootEntry`, by `refCalleeHyp`, in any memory that
  holds the parameters, which `RModes.paramsAt_congr` gives for the memory with the saved result
  pointer.
- `refRoot_prot` turns the bytes the statement keeps, and the saved result pointer, into the bytes
  the body protects.
- `RModes.outs_root` reads the final values of the `&mut` parameters off the handed-back bytes,
  `RModes.outsAt_congr` carries them past the copy through the result pointer, and
  `RModes.inMut_root` puts every byte of a `&mut` argument in a `&mut` referent.
- `refEntry_post` reads the statement's end off a simulation's end.
- `lowerRefEntry` proves `lowerRefEntry.Statement` from `rootRefHyp`, `lowerM_soundR` and, for a
  word result, `refWord_load`, and for a result through the result pointer, `sretBody_sim`.
-/

namespace Millipede.Flat

/-- The run-time facts of the parameters of a function run from its own block, as variables of
the function passing them to itself, counted from parameter number `j`: a reference parameter's
value is at the address in its frame slot, with its extent from `ext`, and an owned parameter has
no storage that the facts describe. -/
def _root_.Millipede.RModes.rootS (G : Frame) (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → List SI
  | _, _, .nil => []
  | _, _, .own m => default :: m.rootS G ext (j + 1)
  | _, _, .shr (ps := ts) m => ⟨(G (FR + ts.length)).toNat, none, ext j⟩ :: m.rootS G ext (j + 1)
  | _, _, .mut (ps := ts) m => ⟨(G (FR + ts.length)).toNat, none, ext j⟩ :: m.rootS G ext (j + 1)

namespace RootS

variable {G : Frame} {ext : Nat → Option Nat} {varTypes : List Ty} {S : List SI} {env' : Env varTypes}

/-- The facts `S` of the scope `varTypes` hold `rootS` at the parameters that `emb` embeds. -/
abbrev Emb {ps os : List Ty} (G : Frame) (ext : Nat → Option Nat) (j : Nat) (S : List SI)
    (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) : Prop :=
  ∀ {t : Ty} (x : Mem t ps), S.getD (emb x).idx default = (m.rootS G ext j).getD x.idx default

theorem Emb.tail {t : Ty} {ps os os' : List Ty} {j : Nat} {m : RModes ps os} {m' : RModes (t :: ps) os'}
    {emb : {t' : Ty} → Mem t' (t :: ps) → Mem t' varTypes}
    (hm : (m'.rootS G ext j).tail = m.rootS G ext (j + 1)) (h : Emb G ext j S m' emb) :
    Emb G ext (j + 1) S m (fun x => emb (.there x)) :=
  fun x => by rw [h (.there x), Mem.idx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    ← hm, List.getElem?_tail]

/-- A reference parameter, passed to the function itself, has its referent's address in its frame
slot as its storage. -/
theorem argSI_ref {t : Ty} {ps os' : List Ty} {j : Nat} {m' : RModes (t :: ps) os'}
    {emb : {t' : Ty} → Mem t' (t :: ps) → Mem t' varTypes} (h : Emb G ext j S m' emb)
    (hm : (m'.rootS G ext j).getD 0 default = ⟨(G (FR + ps.length)).toNat, none, ext j⟩) :
    (Place.var (emb .here)).argSI S env' = ⟨(G (FR + ps.length)).toNat, none, ext j⟩ := by
  have e := h .here
  rw [Mem.idx, hm] at e
  simp only [Place.argSI, placeA, e]

/-- Every owned parameter, counting from parameter number `j`, is a word that `wq` marks. -/
abbrev OwnW (wq : Nat → Bool) (j : Nat) {ps os : List Ty} (m : RModes ps os) : Prop :=
  ∀ i, m.kinds[i]? = some .own → wq (j + i) = true ∧ (ps.getD i .unit).wordTy = true

theorem OwnW.tail {wq : Nat → Bool} {j : Nat} {t : Ty} {ps os os' : List Ty} {m : RModes ps os}
    {m' : RModes (t :: ps) os'} {k : Mode} (hk : m'.kinds = k :: m.kinds) (h : OwnW wq j m') :
    OwnW wq (j + 1) m := fun i hi => by
  have := h (i + 1) (by rw [hk]; simpa using hi)
  rw [show j + 1 + i = j + (i + 1) by omega]; simpa using this

end RootS

open RootS in
/-- A function run from its own block whose owned parameters are words passes no temporaries to
itself. -/
theorem _root_.Millipede.RModes.temps_root {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) (j : Nat),
      (∀ i, m.kinds[i]? = some .own → wq (j + i) = true) → (varRArgsF emb m).temps wq j = 0
  | _, _, .nil, _, _, _ => rfl
  | _, _, .own m, emb, j, h => by
    have h0 := h 0 rfl
    simp only [varRArgsF, RArgs.temps, Nat.add_zero] at h0 ⊢
    simp only [h0, ite_true, Nat.zero_add]
    exact RModes.temps_root wq m _ (j + 1) fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by simpa [RModes.kinds] using hi)
  | _, _, .shr m, emb, j, h | _, _, .mut m, emb, j, h => by
    simp only [varRArgsF, RArgs.temps]
    exact RModes.temps_root wq m _ (j + 1) fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by simpa [RModes.kinds] using hi)

section
open RootS
variable {G : Frame} {ext : Nat → Option Nat} {varTypes : List Ty} {S : List SI} {env' : Env varTypes}

/-- The storage of a reference parameter at `A` with extent `e` spans `viewBytes`. -/
@[simp] theorem sz_viewBytes (A : Nat) (e : Option Nat) (t : Ty) : (SI.mk A none e).sz t = viewBytes t e :=
  rfl

/-- Storage `s` that shares no byte with a referent, when either is writable, is apart from the
reference parameters as the function passes them to itself. -/
theorem _root_.Millipede.RModes.refsApart_root {s : SI} {t : Ty} {w : Bool} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (emb : {t : Ty} → Mem t ps → Mem t varTypes),
      Emb G ext j S m emb →
      (∀ b k mb, (b, k, mb) ∈ m.refRanges G ext j → (w || mb) = true → ∀ x, s.In t x → ¬ InR b k x) →
      (varRArgsF emb m).RefsApart S env' s t w
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own m, j, _, he, h => RModes.refsApart_root m (j + 1) _ (he.tail rfl) fun b k mb hm =>
      h b k mb (by simpa [RModes.refRanges] using hm)
  | _, _, .shr (t := t') (ps := ts) m, j, _, he, h => by
    simp only [varRArgsF, RArgs.RefsApart]
    rw [argSI_ref he rfl]
    exact ⟨fun hw x hx hx' => h (G (FR + ts.length)).toNat (viewBytes t' (ext j)) false
        (by simp [RModes.refRanges]) (by simp [hw]) x hx (by simpa using hx'),
      RModes.refsApart_root m (j + 1) _ (he.tail rfl) fun b k mb hm =>
        h b k mb (by simp [RModes.refRanges, hm])⟩
  | _, _, .mut (t := t') (ps := ts) m, j, _, he, h => by
    simp only [varRArgsF, RArgs.RefsApart]
    rw [argSI_ref he rfl]
    exact ⟨fun x hx hx' => h (G (FR + ts.length)).toNat (viewBytes t' (ext j)) true
        (by simp [RModes.refRanges]) (by simp) x hx (by simpa using hx'),
      RModes.refsApart_root m (j + 1) _ (he.tail rfl) fun b k mb hm =>
        h b k mb (by simp [RModes.refRanges, hm])⟩

/-- The reference parameters, as the function passes them to itself, lie outside its block
`[B, B + D)` and are apart as `RefsOut` says, with no temporaries, when every referent is covered
by a block of `bc` and apart from the function's block, and every `&mut` referent is apart from
every other referent. -/
theorem _root_.Millipede.RModes.refsOut_root {bc : Blocks} {B D : Nat} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (emb : {t : Ty} → Mem t ps → Mem t varTypes),
      Emb G ext j S m emb →
      (∀ a n mb, (a, n, mb) ∈ m.refRanges G ext j → bc.Covers a (a + n) ∧ Disj B D a n) →
      (m.refRanges G ext j).Pairwise (fun x y => (x.2.2 || y.2.2) = true → Disj x.1 x.2.1 y.1 y.2.1) →
      (varRArgsF emb m).RefsOut bc B D B 0 S env'
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .own m, j, _, he, hin, hp => RModes.refsOut_root m (j + 1) _ (he.tail rfl)
      (fun a n mb h => hin a n mb (by simpa [RModes.refRanges] using h)) (by simpa [RModes.refRanges] using hp)
  | _, _, .shr m, j, _, he, hin, hp | _, _, .mut m, j, _, he, hin, hp => by
    simp only [varRArgsF, RArgs.RefsOut]
    rw [argSI_ref he rfl]
    simp only [RModes.refRanges, List.pairwise_cons, List.mem_cons] at hin hp
    obtain ⟨hc, hd⟩ := hin _ _ _ (Or.inl rfl)
    refine ⟨by simpa using hc, by simpa using hd,
      by simp only [SI.Out_mk, sz_viewBytes]; unfold Disj at hd ⊢; omega,
      RModes.refsApart_root m (j + 1) _ (he.tail rfl) fun b k mb hm hw x hx hx' => ?_,
      RModes.refsOut_root m (j + 1) _ (he.tail rfl) (fun a n mb h => hin a n mb (Or.inr h)) hp.2⟩
    have := hp.1 _ hm hw
    simp only [SI.In_mk, sz_viewBytes, InR] at hx hx' this; unfold Disj at this; omega

/-- Memory represents the parameters of a function run from its own block, as it passes them to
itself, when each reference parameter's referent holds its value. An owned word parameter lives in
a frame slot, and a reference parameter is its referent. -/
theorem _root_.Millipede.RModes.envRel_root {h : Heap} {B : Nat} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) (env : Env ps)
      (o A j : Nat), Emb G ext j S m emb → OwnW wq j m → m.ParamsAt G h ext j env →
      MEnvRel h B env (slotW (fun _ => true) ((varRArgsF emb m).locs wq o j) j)
        ((varRArgsF emb m).semS wq B S env' o A j)
  | _, _, .nil, _, .nil, _, _, _, _, _, _ => trivial
  | _, _, .own m, _, .cons v env, o, A, j, he, hw, hpa => by
    obtain ⟨h0, ht⟩ := hw 0 rfl
    simp only [Nat.add_zero, List.getD_cons_zero] at h0 ht
    simp only [varRArgsF, RArgs.locs, RArgs.semS, slotW, h0, ite_true, MEnvRel]
    refine ⟨fun hc => ?_, by simp [Loc.toW, PtrOk],
      RModes.envRel_root wq m _ env _ _ (j + 1) (he.tail rfl) (hw.tail rfl) hpa.2⟩
    rcases hc with hc | hc
    · simp [Loc.toW, Loc.isSlot, Loc.slot?] at hc
    · rw [Ty.wordTy_slotTy ht] at hc; cases hc
  | _, _, .shr m, _, .cons v env, o, A, j, he, hw, hpa
  | _, _, .mut m, _, .cons v env, o, A, j, he, hw, hpa => by
    simp only [varRArgsF, RArgs.locs, RArgs.semS, slotW, ite_true, MEnvRel]
    rw [argSI_ref he rfl]
    exact ⟨fun _ => hpa.1, by simp [Loc.toW, PtrOk],
      RModes.envRel_root wq m _ env _ _ (j + 1) (he.tail rfl) (hw.tail rfl) hpa.2⟩

/-- The frame represents the parameters of a function run from its own block, as it passes them
to itself, when it holds them as `ParamsAt` says: an owned word parameter's value and a reference
parameter's address, each in the frame slot that `slotW` assigns. -/
theorem _root_.Millipede.RModes.frameRel_root {h : Heap} {B : Nat} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) (env : Env ps)
      (o A j : Nat), Emb G ext j S m emb → OwnW wq j m → m.ParamsAt G h ext j env →
      FEnvRel G env (slotW (fun _ => true) ((varRArgsF emb m).locs wq o j) j)
        ((varRArgsF emb m).semS wq B S env' o A j)
  | _, _, .nil, _, .nil, _, _, _, _, _, _ => rfl
  | _, _, .own m, _, .cons v env, o, A, j, he, hw, hpa => by
    obtain ⟨h0, ht⟩ := hw 0 rfl
    simp only [Nat.add_zero, List.getD_cons_zero] at h0 ht
    simp only [varRArgsF, RArgs.locs, RArgs.semS, slotW, h0, ite_true, FEnvRel,
      List.tail_cons, Loc.toW_own, SlotRel]
    rw [slotsIn_rlocs, paramWords_true_length]
    exact ⟨⟨Nat.le_add_right _ _, Ty.wordTy_slotTy ht, (Ty.wordTy_slotN ht).symm,
        (wordsRel_one (Ty.wordTy_slotN ht)).2 hpa.1⟩,
      RModes.frameRel_root wq m _ env _ _ (j + 1) (he.tail rfl) (hw.tail rfl) hpa.2⟩
  | _, _, .shr m, _, .cons v env, o, A, j, he, hw, hpa
  | _, _, .mut m, _, .cons v env, o, A, j, he, hw, hpa => by
    simp only [varRArgsF, RArgs.locs, RArgs.semS, slotW, ite_true, FEnvRel, List.headD_cons,
      List.tail_cons, Loc.toW_ref, SlotRel]
    rw [argSI_ref he rfl, slotsIn_rlocs, paramWords_true_length]
    exact ⟨⟨Nat.le_add_right _ _, by simp⟩,
      RModes.frameRel_root wq m _ env _ _ (j + 1) (he.tail rfl) (hw.tail rfl) hpa.2⟩

/-- Each slot of a referent's address lies in the slot of a reference parameter, which holds an
address: a slot from `FR` on that the body's code keeps (`SProt`). -/
theorem _root_.Millipede.RModes.mutSlots_aref {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) (o j x : Nat),
      x ∈ m.mutSlots → ∃ i, ((slotW (fun _ => true) ((varRArgsF emb m).locs wq o j) j).getD i default).holds x = true ∧
        ((slotW (fun _ => true) ((varRArgsF emb m).locs wq o j) j).getD i default).isAref = true
  | _, _, .nil, _, _, _, _, hx => by simp [RModes.mutSlots] at hx
  | _, _, .own m, _, o, j, x, hx | _, _, .shr m, _, o, j, x, hx => by
    obtain ⟨i, hh, ha⟩ := RModes.mutSlots_aref wq m _ _ (j + 1) x hx
    exact ⟨i + 1, by simpa [varRArgsF, RArgs.locs, slotW] using hh, by simpa [varRArgsF, RArgs.locs, slotW] using ha⟩
  | _, _, .mut (ps := ts) m, _, o, j, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨0, ?_, ?_⟩ <;> simp only [varRArgsF, RArgs.locs, slotW, ite_true, List.getD_cons_zero, Loc.toW_ref]
      · rw [slotsIn_rlocs, paramWords_true_length]; simp [Loc.holds]
      · rfl
    · obtain ⟨i, hh, ha⟩ := RModes.mutSlots_aref wq m _ _ (j + 1) x hx
      exact ⟨i + 1, by simpa [varRArgsF, RArgs.locs, slotW] using hh, by simpa [varRArgsF, RArgs.locs, slotW] using ha⟩

/-- The slots of the referents' addresses lie from `FR` on. -/
theorem _root_.Millipede.RModes.mutSlots_ge : ∀ {ps os : List Ty} (m : RModes ps os) (x : Nat),
    x ∈ m.mutSlots → FR ≤ x
  | _, _, .nil, _, hx => by simp [RModes.mutSlots] at hx
  | _, _, .own m, x, hx | _, _, .shr m, x, hx => RModes.mutSlots_ge m x hx
  | _, _, .mut m, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact RModes.mutSlots_ge m x hx

/-- A reference function's body keeps the slots of its referents' addresses. -/
theorem _root_.Millipede.RefDef.mutSlots_sprot (d : RefDef) (W : List Bool) {x : Nat} (hx : x ∈ d.modes.mutSlots) :
    FR ≤ x ∧ SProt d.frame.paramLocs W x := by
  obtain ⟨i, hh, ha⟩ := RModes.mutSlots_aref d.body.wordParam d.modes id 0 0 x hx
  exact ⟨RModes.mutSlots_ge d.modes x hx, i, hh, Or.inr ha⟩

/-- A parameter of a function run from its own block has an extent only when it is a reference
parameter whose extent `ext` gives one. -/
theorem _root_.Millipede.RModes.ext_root {B : Nat} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (m : RModes ps os) (emb : {t : Ty} → Mem t ps → Mem t varTypes) (o A j i : Nat),
      Emb G ext j S m emb → (((varRArgsF emb m).semS wq B S env' o A j).getD i default).ext ≠ none →
      ext (j + i) ≠ none
  | _, _, .nil, _, _, _, _, _, _, h => by simp only [varRArgsF, RArgs.semS, List.getD_nil] at h; exact absurd rfl h
  | _, _, .own m, _, o, A, j, i, he, h => by
    cases i with
    | zero => simp only [varRArgsF, RArgs.semS, List.getD_cons_zero] at h; split at h <;> exact absurd rfl h
    | succ i =>
      simp only [varRArgsF, RArgs.semS, List.getD_cons_succ] at h
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact RModes.ext_root wq m _ _ _ _ i (he.tail rfl) h
  | _, _, .shr m, _, o, A, j, i, he, h | _, _, .mut m, _, o, A, j, i, he, h => by
    cases i with
    | zero => simp only [varRArgsF, RArgs.semS, List.getD_cons_zero] at h; rw [argSI_ref he rfl] at h; exact h
    | succ i =>
      simp only [varRArgsF, RArgs.semS, List.getD_cons_succ] at h
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact RModes.ext_root wq m _ _ _ _ i (he.tail rfl) h

/-- A byte of a `&mut` parameter, as the function passes it to itself, is a byte of a `&mut`
referent. -/
theorem _root_.Millipede.RModes.inMut_root {x : Nat} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (emb : {t : Ty} → Mem t ps → Mem t varTypes),
      Emb G ext j S m emb →
      (varRArgsF emb m).InMut S env' x → ∃ b n, (b, n, true) ∈ m.refRanges G ext j ∧ InR b n x
  | _, _, .nil, _, _, _, h => h.elim
  | _, _, .own m, j, _, he, h | _, _, .shr m, j, _, he, h => by
    obtain ⟨b, n, hm, hx⟩ := RModes.inMut_root m (j + 1) _ (he.tail rfl) h
    exact ⟨b, n, by simp [RModes.refRanges, hm], hx⟩
  | _, _, .mut (t := t') (ps := ts) m, j, _, he, h => by
    simp only [varRArgsF, RArgs.InMut] at h
    rw [argSI_ref he rfl] at h
    rcases h with h | h
    · exact ⟨(G (FR + ts.length)).toNat, viewBytes t' (ext j), by simp [RModes.refRanges],
        by simpa using h⟩
    · obtain ⟨b, n, hm, hx⟩ := RModes.inMut_root m (j + 1) _ (he.tail rfl) h
      exact ⟨b, n, by simp [RModes.refRanges, hm], hx⟩

/-- The `&mut` referents hold the final values `vs` of the `&mut` parameters when bytes `TB`
represent `vs` and each referent holds its component of `TB` within its extent. -/
theorem _root_.Millipede.RModes.outs_root {mem : Heap} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (emb : {t : Ty} → Mem t ps → Mem t varTypes)
      (vs : (Ty.tup os).carrier) (TB : List UInt8), Emb G ext j S m emb → Data.reprBytes vs TB →
      (varRArgsF emb m).CompAt S env' mem TB → m.OutsAt G mem ext j vs
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own m, j, _, vs, TB, he, hr, hc | _, _, .shr m, j, _, vs, TB, he, hr, hc =>
    RModes.outs_root m (j + 1) _ vs TB (he.tail rfl) hr hc
  | _, _, .mut (t := t') m, j, _, vs, TB, he, hr, hc => by
    simp only [varRArgsF, RArgs.CompAt] at hc
    rw [argSI_ref he rfl] at hc
    obtain ⟨hv1, hv2⟩ := pair_repr vs TB hr
    simp only [sz_viewBytes, rdS_eq_rd] at hc
    have hle : viewBytes t' (ext j) ≤ t'.size := SI.sz_le _ _
    refine ⟨⟨_, hv1, ?_⟩, RModes.outs_root m (j + 1) _ vs.2 _ (he.tail rfl) hv2 hc.2⟩
    rw [← hc.1]; simp only [slice, List.take_take, Nat.min_eq_left hle]
/-- Memory `h'` holds the parameters as memory `h` does when the two agree on every referent. -/
theorem _root_.Millipede.RModes.paramsAt_congr {h h' : Heap} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (env : Env ps),
      (∀ b n mb, (b, n, mb) ∈ m.refRanges G ext j → ∀ x, InR b n x →
        h' (UInt64.ofNat x) = h (UInt64.ofNat x)) →
      m.ParamsAt G h ext j env → m.ParamsAt G h' ext j env
  | _, _, .nil, _, .nil, _, _ => trivial
  | _, _, .own m, j, .cons _ env, hh, hp =>
    ⟨hp.1, RModes.paramsAt_congr m (j + 1) env (fun b n mb hm => hh b n mb (by simp [RModes.refRanges, hm])) hp.2⟩
  | _, _, .shr m, j, .cons _ env, hh, hp | _, _, .mut m, j, .cons _ env, hh, hp =>
    ⟨hp.1.congr fun x hx _ => hh _ _ _ List.mem_cons_self x (SI.In_mk.1 hx),
      RModes.paramsAt_congr m (j + 1) env (fun b n mb hm => hh b n mb (List.mem_cons_of_mem _ hm)) hp.2⟩

/-- Memory `h'` holds the final values of the `&mut` parameters as memory `h` does when the two
agree on every `&mut` referent. -/
theorem _root_.Millipede.RModes.outsAt_congr {h h' : Heap} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (vs : (Ty.tup os).carrier),
      (∀ b n, (b, n, true) ∈ m.refRanges G ext j → ∀ x, InR b n x →
        h' (UInt64.ofNat x) = h (UInt64.ofNat x)) →
      m.OutsAt G h ext j vs → m.OutsAt G h' ext j vs
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own m, j, vs, hh, ho | _, _, .shr m, j, vs, hh, ho =>
    RModes.outsAt_congr m (j + 1) vs (fun b n hm => hh b n (by simp [RModes.refRanges, hm])) ho
  | _, _, .mut m, j, vs, hh, ho => by
    obtain ⟨⟨B, hB, hr⟩, ho⟩ := ho
    refine ⟨⟨B, hB, ?_⟩,
      RModes.outsAt_congr m (j + 1) vs.2 (fun b n hm => hh b n (List.mem_cons_of_mem _ hm)) ho⟩
    rw [rd_congr fun i hi => hh _ _ List.mem_cons_self _ (show InR _ _ _ by unfold InR; omega)]; exact hr
end

/-- Moving the parameters' words down does not touch slot `BP`. -/
theorem shiftFrame_set_BP (q : Nat) (G : Frame) (b : UInt64) :
    shiftFrame q (G.set BP b) = (shiftFrame q G).set BP b := by
  funext x; simp only [shiftFrame, Frame.set, BP, FR]; split <;> split <;> grind

open RootS

/-- Every range that a caller lends a reference function entered as `RefRootEntry` says lies in a
lent block, which the blocks' separation keeps apart from the function's own block. -/
theorem RefRootEntry.lentIn {run : RunSetting} {d : RefDef} {start : Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World}
    (E : RefRootEntry run d start lent ext env G w) {a n : Nat} {m : Bool} (hm : (a, n, m) ∈ d.lentRanges G ext) :
    (Blocks.lending start lent).Covers a (a + n) ∧ Disj start.root.base.toNat start.root.size a n := by
  obtain ⟨blk, hb, h1, h2⟩ := E.covers a n m hm
  have hap := (List.pairwise_cons.1 E.sep.1).1 blk (by simp [Blocks.lending, Blocks.start, hb])
  refine ⟨⟨blk, by simp [Blocks.reach, Blocks.live, Blocks.lending, Blocks.start, hb], h1, h2⟩, ?_⟩
  simp only [Block.Apart, Blocks.lending, Blocks.start] at hap; unfold Disj; omega

/-- `MHyp` holds at the root block for a function with reference parameters entered as
`RefRootEntry` says, once the entry has put the block's base in `BP` and, for a result pointer,
moved the parameters' words down, and with any memory `h'` that holds the parameters. The function
passes its parameters to itself with no temporaries, so `refCalleeHyp` applies with the run-time
facts `rootS`: each referent lies in a lent block, apart from the root block (`lentIn`). -/
theorem rootRefHyp {run : RunSetting} {d : RefDef} {start : Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World}
    (E : RefRootEntry run d start lent ext env G w) {h' : Heap}
    (hp : d.modes.ParamsAt (d.argFrame G) h' ext 0 env) :
    MHyp run (Blocks.lending start lent) d.body d.tl
      (refCalleeShape d.body d.selfArgs (d.modes.rootS (d.argFrame G) ext 0) env start.root.base.toNat
        start.root.base.toNat)
      d.frame.paramBytes env ((d.argFrame G).set BP start.root.base) h' w := by
  have he : Emb (d.argFrame G) ext 0 (d.modes.rootS (d.argFrame G) ext 0) d.modes (fun x => x) := fun _ => rfl
  have hw : OwnW d.body.wordParam 0 d.modes := fun i hi => by
    have := E.ownWords i hi
    refine ⟨by simpa using this, ?_⟩
    simp only [Exp.wordParam, Bool.and_eq_true] at this; exact this.1.2
  have ht0 : d.selfArgs.temps d.body.wordParam 0 = 0 :=
    RModes.temps_root _ d.modes _ 0 fun i hi => (hw i hi).1
  -- every referent lies in a lent block, which is apart from the root block
  have hs : (callRefFrame d.body d.selfArgs).data = start.root.size := E.size.symm
  have hin : ∀ a n mb, (a, n, mb) ∈ d.modes.refRanges (d.argFrame G) ext 0 →
      (Blocks.lending start lent).Covers a (a + n) ∧
      Disj (Blocks.lending start lent).cur.base.toNat (callRefFrame d.body d.selfArgs).data a n :=
    fun a n mb hm => by
      rw [hs]; exact E.lentIn (List.mem_append_left _ hm)
  exact refCalleeHyp
    { conf := E.conf, restr := E.restr, lawful := E.lawful, frozen := E.frozen
      safe := Exp.safeArgs_of_safe_nil _ _ _ _ E.safe
      notHalted := E.notHalted, size := E.size, sep := E.sep, bpOk := Frame.set_same _ _ _
      tempsCov := by rw [ht0]; exact Blocks.Covers.cur (Nat.le_refl _) (by simp [Blocks.lending, Blocks.start])
      tempsOut := by rw [ht0]; unfold Disj; simp only [Blocks.lending, Blocks.start]; omega
      refs := by
        rw [ht0]
        exact RModes.refsOut_root d.modes 0 _ he hin (List.pairwise_append.1 E.mutApart).1
      envRel := RModes.envRel_root _ d.modes _ env 0 _ 0 he hw hp
      frameRel := (RModes.frameRel_root (h := h') _ d.modes _ env 0 _ 0 he hw hp).keep
        fun x hx => Frame.set_ne _ _ (by simp only [BP, FR] at hx ⊢; omega)
      vs := fun i hi => by
        obtain ⟨e, he'⟩ := Option.ne_none_iff_exists'.1 (RModes.ext_root _ d.modes _ 0 _ 0 i he hi)
        exact E.views i e (by simpa using he') }

/-- The bytes that the body of a reference function run from its own block must keep: a byte
outside the root block, or one of the bytes between the parameters' words and the result, which
hold the saved result pointer, when no `&mut` referent holds it. -/
theorem refRoot_prot {run : RunSetting} {d : RefDef} {start : Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World}
    (E : RefRootEntry run d start lent ext env G w) {a : Nat}
    (ha : ¬ InR start.root.base.toNat start.root.size a ∨
      InR (start.root.base.toNat + d.selfArgs.frame d.body.wordParam 0)
        (d.frame.paramBytes - d.selfArgs.frame d.body.wordParam 0) a)
    (hm : ∀ b n, (b, n, true) ∈ d.modes.refRanges (d.argFrame G) ext 0 → ¬ InR b n a) :
    Prot start.root.base.toNat (d.frame.paramBytes + d.ret.size) start.root.size d.frame.paramBytes
      (d.tl.dsz (.pair d.ret (.tup d.outs))) d.params
      (d.selfArgs.semS d.body.wordParam start.root.base.toNat (d.modes.rootS (d.argFrame G) ext 0) env 0
        start.root.base.toNat 0) d.selfArgs.modeW a := by
  have hs : start.root.size = d.selfArgs.frame d.body.wordParam 0 + (if resPtr d.ret then 8 else 0) +
      d.ret.size + d.body.ownData := E.size
  have h0 : d.selfArgs.temps d.body.wordParam 0 = 0 :=
    RModes.temps_root _ d.modes _ 0 fun i hi => by have := E.ownWords i hi; simpa using this
  have he : Emb (d.argFrame G) ext 0 (d.modes.rootS (d.argFrame G) ext 0) d.modes (fun x => x) := fun _ => rfl
  have hpB : d.frame.paramBytes = d.selfArgs.frame d.body.wordParam 0 + (if resPtr d.ret then 8 else 0) := rfl
  simp only [InR] at ha
  refine ⟨?_, ?_, fun hW => ?_⟩
  · omega
  · simp only [InR, Tl.dsz]; omega
  rcases RArgs.inW_semS _ 0 _ 0 hW with h | h | h
  · simp only [InR] at h; omega
  · rw [h0] at h; simp only [InR] at h; omega
  · obtain ⟨b, n, hbn, hx⟩ := RModes.inMut_root d.modes 0 _ he h
    exact hm b n hbn hx

/-- The end of the run of a reference function from its own block, as `lowerRefEntry.Statement`
states it, follows from a simulation's end `MPost` whose result condition `Q` gives the in-place
bytes of the tail mode in a memory that agrees with the final one on the `&mut` referents, and the
result in words or at the result pointer, and whose protected bytes `prot` include every byte of a
lent block outside the writable lent ranges. The final values of the `&mut` parameters are read off
the handed-back bytes by `outs_root`. -/
theorem refEntry_post {run : RunSetting} {d : RefDef} {start : Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World} {k : List Kont} {c : Nat}
    {X : Stmt} {F : Frame}
    {Q : (Ty.pair d.ret (.tup d.outs)).carrier → Frame → Heap → Prop} {prot pf : Nat → Prop}
    (hQ : ∀ v f m, Q v f m →
      (∃ (fq : Frame) (mq : Heap), TQ d.tl start.root.base.toNat d.frame.paramBytes d.frame.paramLocs
        (d.selfArgs.semS d.body.wordParam start.root.base.toNat (d.modes.rootS (d.argFrame G) ext 0) env 0
          start.root.base.toNat 0) (.pair d.ret (.tup d.outs)) v fq mq ∧
        ∀ b n, (b, n, true) ∈ d.modes.refRanges (d.argFrame G) ext 0 → ∀ x, InR b n x →
          m (UInt64.ofNat x) = mq (UInt64.ofNat x)) ∧
      (refWordRet d.ret = true → WordsRel d.ret v.1 f RX) ∧
      (resPtr d.ret = true → f RA = G FR ∧ Data.reprBytes v.1 (rd m (G FR).toNat d.ret.size)))
    (hprot : ∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
      (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) → prot a)
    (hslot : ∀ x ∈ d.modes.mutSlots, ∀ v f m, Q v f m → (∀ y, FR ≤ y → pf y → f y = F y) →
      f x = d.argFrame G x)
    {s' : State}
    (hM : MPost ⟨X, k, F, start.heap, w, c, Blocks.any⟩ (Blocks.lending start lent) k Q prot
      (d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w) pf s') :
    let out := d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w
    s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧
          (refWordRet d.ret = true → WordsRel d.ret out.val.1 s'.frame RX) ∧
          (resPtr d.ret = true → s'.frame RA = G FR ∧
            Data.reprBytes out.val.1 (rd s'.mem (G FR).toNat d.ret.size)) ∧
          d.modes.OutsAt (d.argFrame G) s'.mem ext 0 out.val.2 ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent ∧
          ∀ x ∈ d.modes.mutSlots, s'.frame x = d.argFrame G x)) := by
  obtain ⟨hwd, hcl, hrest⟩ := hM
  refine ⟨hwd, hcl, hrest.imp_right fun ⟨hsk, hk, _, _, hq, hkeep, hpf, _, _, hln⟩ => ?_⟩
  have he : Emb (d.argFrame G) ext 0 (d.modes.rootS (d.argFrame G) ext 0) d.modes (fun x => x) := fun _ => rfl
  obtain ⟨⟨fq, mq, ⟨bs, hbr, -, hsc⟩, hmq⟩, hW, hP⟩ := hQ _ _ _ hq
  refine ⟨hsk, hk, hW, hP, ?_, fun a ha hr hm => hkeep a (hprot a ha hr hm) ha, hln,
    fun x hx => hslot x hx _ _ _ hq hpf⟩
  -- each `&mut` referent holds its component of the handed-back bytes
  have hcomp := d.selfArgs.compAt_of (m := mq) (wq := d.body.wordParam) (bp' := start.root.base.toNat)
    (SS := d.selfArgs.semS d.body.wordParam start.root.base.toNat (d.modes.rootS (d.argFrame G) ext 0) env 0
      start.root.base.toNat 0)
    bs 0 0 start.root.base.toNat (fieldOff (Data.shape (d.ret.carrier × (Ty.tup d.outs).carrier)) 1)
    (fun i => by rw [Nat.zero_add])
    fun c hc => (CompAt.mem (by
      have := d.selfArgs.mutIdx_notSlot (wq := d.body.wordParam) (wp := fun _ => true) 0 0
        c.1 (List.of_mem_zip hc).1
      first | simpa [Loc.isSlot] using this.2 | simpa [Loc.isSlot, Option.isSome_eq_false_iff] using this.2)).1
      (hsc c hc)
  exact RModes.outsAt_congr d.modes 0 _ hmq (RModes.outs_root d.modes 0 _ _ _ he (pair_repr _ bs hbr).2 hcomp)

/-- `lowerRefEntry.Statement` holds. The entry's `.block BP` puts the root block's base in `BP`,
and `lowerM_soundR` runs the body from the hypotheses `rootRefHyp`. A word result is then loaded
into the slots from `RX` by `refWord_load`. A result through the result pointer runs by
`sretBody_sim`, with the body run from the moved parameters' words and the memory with the saved
pointer, which still holds the parameters because the saved pointer is in the root block.
`refEntry_post` reads the statement's end off the simulation's. -/
theorem lowerRefEntry : lowerRefEntry.Statement := by
  intro run d start lent ext env G w k c E
  dsimp only
  have hw := E.notHalted
  have ihb := lowerM_soundR run d.body E.memOk E.hookOk
  have hs : start.root.size = d.selfArgs.frame d.body.wordParam 0 + (if resPtr d.ret then 8 else 0) +
      d.ret.size + d.body.ownData := E.size
  -- the three steps into the body: the `seq`, the `.block BP` and the next `seq`
  have hentry : ∀ (X : Stmt) (P : State → Prop),
      ReachLG run ⟨X, k, G.set BP start.root.base, start.heap, w, c, Blocks.lending start lent⟩ P →
      ReachLG run ⟨.seq (.block BP) X, k, G, start.heap, w, c, Blocks.lending start lent⟩ P :=
    fun X P h => ReachLG.step' hw (by
      simp only [exec1]; exact ReachLG.step' hw (by
        simp only [exec1]; exact ReachLG.step' hw (by simp only [exec1]; exact h)))
  by_cases hrp : resPtr d.ret = true
  · -- a result through the result pointer `P` in slot `FR`
    have hwr : refWordRet d.ret = false := by first | (revert hrp; unfold resPtr; cases refWordRet d.ret <;> simp) | (cases h : refWordRet d.ret <;> simp_all [resPtr])
    have hAF : d.argFrame G = shiftFrame ((callOpsR d.ret d.params).length - FR - 1) G := by
      simp [RefDef.argFrame, hrp]
    have hres : ((G FR).toNat, d.ret.size, true) ∈ d.lentRanges G ext := by
      simp [RefDef.lentRanges, RefDef.resRange, hrp]
    obtain ⟨hPcov, hPapart⟩ := E.lentIn hres
    let save := start.root.base.toNat + (d.frame.paramBytes - 8)
    let h₂ := wr start.heap save (natBytes 8 (UInt64.ofNat (G FR).toNat).toNat)
    have hsave : save + 8 ≤ start.root.base.toNat + start.root.size ∧
        start.root.base.toNat + d.selfArgs.frame d.body.wordParam 0 = save ∧
        d.frame.paramBytes - d.selfArgs.frame d.body.wordParam 0 = 8 := by
      simp only [save, hrp, ite_true] at hs ⊢; omega
    have hcb : start.root.base.toNat + start.root.size < 2 ^ 64 :=
      E.sep.2 _ (Blocks.lending start lent).cur_mem_reach
    -- the memory with the saved pointer still holds the parameters
    have hp₂ : d.modes.ParamsAt (d.argFrame G) h₂ ext 0 env :=
      RModes.paramsAt_congr d.modes 0 env (fun b n mb hm x hx => by
        obtain ⟨hc, hd⟩ := E.lentIn (List.mem_append_left _ hm)
        have hl : InLive (Blocks.lending start lent) x := hc.mono (by unfold InR at hx; omega)
          (by unfold InR at hx; omega)
        exact wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega) (hl.lt64 E.sep)
          (by rw [natBytes_length]; unfold InR at hx; unfold Disj at hd; omega)) E.params
    -- the body, which keeps the bytes outside the root block and the writable ranges, and the saved pointer
    let keep : Nat → Prop := fun a => ¬ InR start.root.base.toNat start.root.size a ∧
      ∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a
    have hbody := ((ihb.app (rootRefHyp E hp₂)
      (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat (d.frame.paramBytes - 8)))
        (copyB (.slot BP) d.frame.paramBytes (.slot RA) 0 d.ret.size)) :: k) c).weaken (prot' := fun a => keep a ∨
      InR (start.root.base.toNat + (d.frame.paramBytes - 8)) 8 a) fun a ha => by
        rcases ha with ⟨ha, hm⟩ | ha
        · exact refRoot_prot E (Or.inl ha) fun b n hbn => hm b n (List.mem_append_left _ hbn)
        · refine refRoot_prot E (Or.inr (by rw [hsave.2.1, hsave.2.2]; exact ha)) fun b n hbn hx => ?_
          have hd := (E.lentIn (List.mem_append_left _ hbn)).2
          unfold InR at ha hx; unfold Disj at hd; omega)
    simp only [FrameShape.code, RefDef.tl, callTl_hb, hAF, ← shiftFrame_set_BP] at hbody
    have hsim := sretBody_sim (cs := Callees.nil) (bc := Blocks.lending start lent) (F := G.set BP start.root.base)
      (K := k) hrp hw E.size E.sep (Frame.set_same _ _ _)
      (by rw [Frame.set_ne _ _ (by decide), UInt64.ofNat_toNat]) hPcov (by rw [E.size] at hPapart; exact hPapart)
      (fun a ha _ => ⟨ha.2 _ _ hres, fun hx => ha.1 (by
        have h1 : (Blocks.lending start lent).cur.base.toNat = start.root.base.toNat := rfl
        have h2 : (callRefFrame d.body d.selfArgs).paramBytes = d.frame.paramBytes := rfl
        obtain ⟨h3, h4, h5⟩ := hsave
        simp only [save] at h3 h4
        unfold InR at hx ⊢; omega)⟩) hbody
    simp only [refRootCode]; rw [ite_eq_left hrp]
    refine hentry _ _ ((hsim _ rfl rfl rfl).mono fun s' hs' => refEntry_post (fun v f m hq => ?_)
      (fun a _ hr hm => ⟨hr, hm⟩) (fun x hx v f m hq _ => by
        -- the slots of the referents' addresses, kept by the body, which runs from the moved words
        obtain ⟨hge, hsp⟩ := d.mutSlots_sprot (d.selfArgs.modeW) hx
        rw [hq.2.2.2 x hge hsp, shiftFrame_set_BP, Frame.set_ne _ _ (by simp only [BP, FR] at hge ⊢; omega), hAF])
      hs')
    obtain ⟨⟨fq, mq, hq, hmq⟩, hrep, hRA, -⟩ := hq
    refine ⟨⟨fq, mq, by rw [hAF]; exact hq, fun b n hbn x hx => hmq x ?_ fun hP => ?_⟩, fun h => absurd h (by simp [hwr]),
      fun _ => ⟨by rw [hRA, UInt64.ofNat_toNat], hrep⟩⟩
    · obtain ⟨hc, -⟩ := E.lentIn (List.mem_append_left _ hbn)
      exact (show InLive (Blocks.lending start lent) x from hc.mono (by unfold InR at hx; omega)
        (by unfold InR at hx; omega)).lt64 E.sep
    · have := (List.pairwise_append.1 E.mutApart).2.2 _ hbn _
        (show ((G FR).toNat, d.ret.size, true) ∈ d.resRange G by simp [RefDef.resRange, hrp]) (by simp)
      dsimp only at this; unfold InR at hx hP; unfold Disj at this; omega
  have hAF : d.argFrame G = G := by simp [RefDef.argFrame, hrp]
  have hLR : ∀ b n, (b, n, true) ∈ d.lentRanges G ext → (b, n, true) ∈ d.modes.refRanges G ext 0 := by
    simp [RefDef.lentRanges, RefDef.resRange, hrp, hAF]
  have hsim := ihb.app (rootRefHyp E E.params)
  simp only [FrameShape.code, RefDef.tl, callTl_hb, hAF] at hsim
  have hprot : ∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
      (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) → _ := fun a _ hr hm =>
    refRoot_prot E (Or.inl hr) fun b n hbn => hm b n (by rw [RefDef.lentRanges]; exact List.mem_append_left _ hbn)
  -- the body keeps the slots of the referents' addresses, which the entry frame holds
  have hslot_word : ∀ (Q : (Ty.pair d.ret (.tup d.outs)).carrier → Frame → Heap → Prop),
      ∀ x ∈ d.modes.mutSlots, ∀ v f m, Q v f m →
        (∀ y, FR ≤ y → SProt d.frame.paramLocs d.selfArgs.modeW y → f y = G.set BP start.root.base y) →
        f x = d.argFrame G x := fun _ x hx _ _ _ _ hk => by
    obtain ⟨hge, hsp⟩ := d.mutSlots_sprot (d.selfArgs.modeW) hx
    rw [hk x hge hsp, Frame.set_ne _ _ (by simp only [BP, FR] at hge ⊢; omega), hAF]
  by_cases hwr : refWordRet d.ret = true
  · -- a word result: the body, then the load into the slots from `RX`
    have hld := refWord_load (cs := Callees.nil) (run := run) (bc := Blocks.lending start lent) (K := k) hwr hw E.size E.sep
      (Frame.set_same _ _ _) (hsim _ c)
    simp only [refRootCode]; rw [ite_eq_right hrp, ite_eq_left hwr]
    refine hentry _ _ ((hld _ rfl rfl rfl).mono fun s' hs' => ?_)
    exact refEntry_post (fun _ _ m hq => ⟨⟨hq.1.choose, m, by rw [hAF]; exact hq.1.choose_spec,
      fun _ _ _ _ _ => rfl⟩, fun _ => hq.2, fun h => absurd h hrp⟩) (fun a ha hr hm => by
        have := hprot a ha hr hm; rw [hAF] at this; exact this) (hslot_word _) hs'
  · -- no result words: the body alone
    simp only [refRootCode]; rw [ite_eq_right hrp, ite_eq_right hwr]
    refine hentry _ _ ((hsim k c _ rfl rfl rfl).mono fun s' hs' => ?_)
    exact refEntry_post (fun _ f m hq => ⟨⟨f, m, by rw [hAF]; exact hq, fun _ _ _ _ _ => rfl⟩,
      fun h => absurd h hwr, fun h => absurd h hrp⟩) (fun a ha hr hm => by
        have := hprot a ha hr hm; rw [hAF] at this; exact this) (hslot_word _) hs'

end Millipede.Flat

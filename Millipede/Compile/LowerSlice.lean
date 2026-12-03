module

public import Millipede.Compile.LowerCallRef

@[expose] public section

/-!
# Slices as a pointer

A borrow of a slice, `&q[lo..lo+len]` or `&mut q[lo..lo+len]`, stores the address of element `lo`
in a slot at the watermark. The length is not stored, because the code reaches the slice only
through its elements, whose indices the obligations bound. The
view binder, of type `Ty.view T N`, is a reference binder whose storage is its extent: the first
`len · size` bytes from its address, which are the viewed run of the array. Nothing is copied when
the borrow begins or ends, and the proof rests on four facts:

* the binder's value `vview arr lo len` is represented by the array's bytes from element `lo` on,
  since its cells `0 … len-1` are the elements `lo … lo+len-1` and the others are empty;
* its elements are reached as cells `r[i]`, whose obligation that the cell is full puts them
  inside the extent;
* a `&mut` slice is a hole of its lender that covers exactly the viewed elements, with the path
  `q.path ++ [dyn]`, and a place of the lender whose path does not overlap it does not overlap the
  array place `q` either, so it lies outside the hole;
* when the borrow ends, the bytes of the viewed elements are the handed-back view's cells, all of
  which are full by the hand-back condition `Exp.HB`, so the memory represents the write-back
  `vunview arr lo len v`.

The design of slices is described in doc/design/memory.md.
-/

namespace Millipede.Flat

/-! ## A slice place

`SliceAt p … len A Hl` collects what a borrow of a slice place `p` needs in a given state. The place
is `q[lo..lo+len]` of an array or of a view variable. Its address code computes the address `A` of
its first element, and its `len` elements lie inside one piece of its root's storage and represent
its view while the live blocks outside the running block's free part are unchanged. `Hl` is the hole that a `&mut` borrow of the place makes in its
root, a region that contains the elements and that every place the body may use avoids. Writing
back a view whose first `len` cells are full gives the write-back. The proofs for borrows are stated
once over `SliceAt`. -/

/-- The facts about a slice place, described above. -/
structure SliceAt {varTypes : List Ty} {T : Ty} {N : Nat} (p : Place varTypes (.view T N)) (len : Atom varTypes .usize)
    (locs : List Loc) (S : List SI) (W : List Bool) (n bp : Nat) (env : Env varTypes) (h : Heap) (A : Nat)
    (Hl : Hole) : Prop where
  /-- the address code leaves the first element's address in `RA` -/
  code : ∀ (run : RunSetting) (bl : Blocks) (f : Frame), f BP = UInt64.ofNat bp →
    FEnvRel f env locs S → bl.Covers bp (bp + n) → bp + n ≤ UInt64.size → LiveS bl (bp + n) varTypes S →
    bl.Sep → ∃ f', Runs run bl (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧ f' RA = UInt64.ofNat A
  /-- the reference store writes `RA` to the binder's slot -/
  store : ∀ d, refStore p locs d = .store .w64 (.slot BP) (UInt64.ofNat d) (.slot RA)
  /-- the slice fits in its array -/
  hle : (len.denote env).toNat ≤ N
  /-- the elements lie inside one piece of the root's storage -/
  holds : (S.getD p.root default).Holds p.rootTy A ((len.denote env).toNat * T.size)
  /-- memory unchanged in the live blocks outside the free part represents the view -/
  rep : ∀ (bl : Blocks) (m : Heap), bl.cur.base.toNat = bp → n ≤ bl.cur.size →
    LiveS bl (bp + n) varTypes S →
    (∀ x, InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x → m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
    Data.reprBytes (α := Slots T.carrier N) (p.get env) (rd m A (N * T.size))
  /-- the view's occupancy matches its extent -/
  vok : ViewOK (.slots T N) (p.get env) ((len.denote env).toNat * T.size)
  /-- the view's cells below `len` are full -/
  full : ∀ k, k < (len.denote env).toNat → (p.get env : Slots T.carrier N).isFull k = true
  /-- the hole's path is the place's path -/
  holePath : Hl.path = p.path
  /-- the hole lies in the root's storage -/
  holeIn : ∀ x, InR Hl.a Hl.len x → (S.getD p.root default).In p.rootTy x
  /-- the hole is well formed for the root -/
  holeOK : HoleOK (S.getD p.root default) p.rootTy Hl
  /-- the elements lie in the hole -/
  elemsIn : ∀ x, InR A ((len.denote env).toNat * T.size) x → InR Hl.a Hl.len x
  /-- writing back a view whose first `len` cells are full gives the write-back -/
  back : W.getD p.root false = true → ∀ bl : Blocks, bl.cur.base.toNat = bp → n ≤ bl.cur.size →
    LiveS bl (bp + n) varTypes S → ∀ (m : Heap) (v : Slots T.carrier N),
    (∀ x, InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x → ¬ InR A ((len.denote env).toNat * T.size) x →
      m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
    (∀ k, k < (len.denote env).toNat → v.isFull k = true) → ∀ V : List UInt8,
    Data.reprBytes (α := Slots T.carrier N) v V →
    slice V 0 ((len.denote env).toNat * T.size) = rd m A ((len.denote env).toNat * T.size) →
    MEnvRel m bp (p.set env v) locs S

section
variable {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes}
  {h : Heap}

/-- The slice `q[lo..lo+len]` of an array place, whose hole is the viewed elements. -/
theorem range_at (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {T : Ty} {N : Nat}
    (q : Place varTypes (.arr T N)) (lo len : Atom varTypes .usize) (hc : q.contig = true) (hL : q.Lawful)
    (hok : (Place.range q lo len).ok env) (hnh : (Place.range q lo len).NH S)
    (hns : (locs.getD q.root default).isSlot = false) :
    SliceAt (.range q lo len) len locs S W n bp env h (placeA q S env + (lo.denote env).toNat * T.size)
      ⟨placeA q S env + (lo.denote env).toNat * T.size, (len.denote env).toNat * T.size,
        q.path ++ [.dyn]⟩ := by
  obtain ⟨hokq, hfit⟩ := hok
  have hnhq := hnh.range
  have hpv := extOk_parent_arr q henv hl
  have hsz : (Ty.arr T N).size = N * T.size := rfl
  have hg := place_get q hc hL hokq henv hl hnhq.2 hpv hns
  obtain ⟨-, hat, hhold⟩ := place_at q hc hL hokq henv hl hpv
  have hinq := fun x (hx : InR (placeA q S env) (Ty.arr T N).size x) =>
    place_in q hc hL hokq henv hl hpv hx
  rw [hsz] at hg hhold hinq
  have hfit' : (lo.denote env).toNat * T.size + (len.denote env).toNat * T.size ≤ N * T.size := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hfit
  refine ⟨fun run bl f hf hfe hnL hnU hab hsep => ?_, fun _ => rfl, by omega,
    hhold.sub (by omega) (by omega),
    fun bl m hb _ hab hm => vview_repr _ (by
      rw [rd_congr fun j hj => (fun ht => hm _ ht.1 ht.2)
        (LiveS.trackRoot hab hl hb q (hinq _ (by unfold InR; omega)))]; exact hg) hfit,
    viewOK_of_slots (by omega) (vview_cells _ _ _ hfit),
    fun k hk => by simp [Place.get, vview_isFull]; omega, rfl,
    fun x hx => hinq x (by simp only [InR] at hx ⊢; omega),
    holeOK_range q env _ _ _ _ hc hL hokq (hl.root q).ok hat hfit, fun _ h => h,
    fun hW bl hb hn hab m v hm hfull V hV hVm => ?_⟩
  · obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) q hc hf henv hfe hl
      hnhq.1 hL (q.notPair_of_ty hl (arr_not_prod T N)) hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := elemAddr_runs (run := run) (bl := bl) lo T.size _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.2.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂⟩
  · have hrep := vunview_repr (q.get env) v (h := h) (m := m) hfit hg hfull V hV hVm
      (fun i hi hn => (fun ht => hm _ ht.1 ht.2 (fun hin => hn (by unfold InR at hin ⊢; omega)))
        (LiveS.trackRoot hab hl hb q (hinq _ (by unfold InR; omega))))
    exact place_set q hc hL hokq henv hl hW hb hn hab hpv hns m _
      (fun x hlx hx hn => hm x hlx hx fun hin => hn (by rw [hsz]; unfold InR at hin ⊢; omega)) hrep

/-- The sub-slice `s[lo..lo+len]` of a view variable, whose hole is its elements. The hole's
guarantee holds trivially, because the path `[dyn]` overlaps every place of the variable. -/
theorem rangeS_at (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {T : Ty} {N : Nat}
    (m : Mem (.slots T N) varTypes) (lo len : Atom varTypes .usize)
    (hok : (Place.rangeS m lo len).ok env) (hnh : (Place.rangeS m lo len).NH S) :
    SliceAt (.rangeS m lo len) len locs S W n bp env h
      ((S.getD m.idx default).A + (lo.denote env).toNat * T.size)
      ⟨(S.getD m.idx default).A + (lo.denote env).toNat * T.size, (len.denote env).toNat * T.size,
        [.dyn]⟩ := by
  have hH := hole_none_of_dyn (p := Place.rangeS m lo len) rfl hnh.2
  obtain ⟨hle, hhold, -, hvok⟩ := rangeS_facts hl henv m lo len hok hH
  refine ⟨fun run bl f hf hfe hnL hnU hab hsep => ?_, fun _ => rfl, hle, hhold,
    fun bl m' hb hn hab hm => (rangeS_facts hl (henv.congr fun x hx =>
      (fun ht => hm x ht.1 ht.2) (Lay.vis_live hb hn hl hab hx)) m lo len hok hH).2.2.1, hvok,
    fun k hk => sview_full _ hok.1 hok.2 hk, rfl, fun x hx => hhold.In hx, ?_, fun _ h => h,
    fun hW bl hb hn hab m' v hm hfull V hV hVm => rangeS_set_rel hl henv hb hn hab m lo len hok hH hW m' v
      hfull V hV hVm hm⟩
  · obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) (.var m) rfl hf henv
      hfe hl trivial trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := elemAddr_runs (run := run) (bl := bl) lo T.size _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂⟩
  · intro _ _ q _ _ _ _ _ hov
    rw [Sel.overlap_dyn_left] at hov; cases hov

end

section
variable {run : RunSetting}

/-- The code of a slice reference computes the address of the first element and stores it in the
slot. No live byte outside the running block's free part changes, and the slot holds the address. -/
theorem slice_ref_runs {varTypes : List Ty} {t₀ : Ty} {e₀ : Exp [] varTypes t₀} {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {T : Ty} {N : Nat} {p : Place varTypes (.view T N)} {len : Atom varTypes .usize} {A : Nat} {Hl : Hole}
    (H : MHyp run bl e₀ tm shape d env f h w) (hP : SliceAt p len shape.locations shape.slotInfo shape.writable shape.frameBytes shape.frameBase env h A Hl)
    (hc8 : shape.frameBytes + 8 ≤ bl.cur.size) :
    ∃ f₁ f₂ H₂, Runs run bl (placeAddr p shape.locations) f h f₁ h ∧ f₁ BP = f BP ∧
      Runs run bl (refStore p shape.locations shape.frameBytes) f₁ h f₂ H₂ ∧ f₂ BP = f BP ∧
      (∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ x →
        H₂ (UInt64.ofNat x) = h (UInt64.ofNat x)) ∧
      decodeLE (rd H₂ (shape.frameBase + shape.frameBytes) 8) = UInt64.ofNat A := by
  have hcv := H.cov hc8
  obtain ⟨f₁, hr₁, hb₁, ha₁⟩ := hP.code run bl f H.bpOk H.sl.rel (hcv.1.mono (by omega) (by omega))
    (by omega) H.live H.sep
  have hfb₁ : f₁ BP = UInt64.ofNat shape.frameBase := hb₁.trans H.bpOk
  have hst := store_ptr (run := run) (bl := bl) (h := h) (n := shape.frameBytes) hfb₁ ha₁
    (hcv.1.mono (by omega) (by omega)) (by omega)
  have hbase := H.base
  refine ⟨f₁, _, _, hr₁, hb₁, by rw [hP.store shape.frameBytes]; exact hst, hfb₁.trans H.bpOk.symm,
    fun x hl hx => wr_out (by simp; omega) (hl.lt64 H.sep) (by simp; omega),
    ptr_bytes h shape.frameBase shape.frameBytes A (by omega)⟩

/-- `let x := { let r = &p; body }; k` for a slice place `p`. The binder's slot holds the address of
the first element, and its storage is the viewed run of elements. -/
theorem msound_borrowShr_slice {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (p : Place varTypes (.view T N)) (len : Atom varTypes .usize) (body : Exp [] (Ty.view T N :: varTypes) u)
    (k : Exp [] (u :: varTypes) v) (hW8 : p.slotW = 8) (hloc : ∀ o, p.refLoc o = .ref o)
    (hno : ∀ locs, p.alias? locs = none)
    (hVb : body.VSafe 0 .none = true)
    (hP : ∀ {W locs S n bp env h}, Lay bp n varTypes locs S W → MEnvRel h bp env locs S → p.ok env → p.NH S →
      p.Lawful → (locs.getD p.root default).isSlot = false → ∃ A Hl, SliceAt p len locs S W n bp env h A Hl)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowShr p body k) := by
  refine msound_borrowShr_of p body k hW8
    (fun {tm shape d env f h w bl} H => ?_) ihb ihk
  have hbL := H.room; have hbase := H.base; have hab := H.live; have hfit := H.layout.fits
  simp only [Exp.ownData] at hbL
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨A, Hl, hP⟩ := hP H.lay H.envRel H.safe.1
    (p.nh_of .read fun i H' h' => (H.hole i H' h').1) H.lawful.1 hns
  obtain ⟨f₁, f₂, H₂, hr₁, hb₁, hst, hb₂, hH₂o, hptr⟩ := slice_ref_runs (run := run)
    H hP (by omega)
  have hle := hP.hle; have hhold := hP.holds; have hvok := hP.vok
  generalize (len.denote env).toNat = len' at hle hhold hvok
  -- the binder's storage, the viewed elements, is live because it lies in the root's storage
  have hAl : (SI.mk A none (some (len' * T.size)) none).Live bl (shape.frameBase + shape.frameBytes)
      (Ty.view T N) := (hab.root H.lay p).part (by rw [sz_view hle]; exact hhold) rfl
  rw [p.bindLoc_none (hno shape.locations) shape.frameBytes, hloc shape.frameBytes]
  refine ⟨f₂, H₂, ⟨A, none, some (len' * T.size), none⟩, ⟨borrowSet_ref (hno shape.locations) hr₁ hb₁ hst hb₂, hH₂o,
    Lay.pushRefE (Ty.view T N) false (some (len' * T.size)) H.lay.noW (Nat.le_refl _) (Nat.le_refl _)
      hbase (by omega) hab hAl
      (by rw [sz_view hle]; exact H.lay.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hhold))
      (fun e => by cases e), rfl,
    ⟨fun _ => VarRel.of_exact' (hP.rep bl _ hbase hfit hab hH₂o) (fun e' he' => by cases he'; exact hvok) rfl, hptr,
      MEnvRel.above H.envRel H.layout hH₂o⟩,
    ⟨hAl.mono (by omega) (by omega), hab.mono (by omega) (by omega)⟩⟩, .inr hVb⟩

/-- `let x := { let r = &mut p; body }; k` for a slice place `p`. The binder holds the address of
the first element, and the body writes the viewed elements in place, as a hole of
the lender, and hands the view back in place. When the borrow ends, all the view's cells are full
by the hand-back condition, so the memory represents the write-back. -/
theorem msound_borrowMut_slice {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (p : Place varTypes (.view T N)) (len : Atom varTypes .usize)
    (body : Exp [] (Ty.view T N :: varTypes) (.pair u (Ty.view T N))) (k : Exp [] (u :: varTypes) v)
    (hW8 : p.slotW = 8) (hloc : ∀ o, p.refLoc o = .ref o) (hno : ∀ locs, p.alias? locs = none)
    (hCb : body.Conf (borrowTl u (Ty.view T N)) = true)
    (hVb : body.VSafe 0 (borrowTl u (Ty.view T N)) = true) (hHB : body.HB 0 = true)
    (hP : ∀ {W locs S n bp env h}, Lay bp n varTypes locs S W → MEnvRel h bp env locs S → p.ok env → p.NH S →
      p.Lawful → (locs.getD p.root default).isSlot = false → ∃ A Hl, SliceAt p len locs S W n bp env h A Hl)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowMut p body k) := by
  refine msound_borrowMut_of p body k hW8 hCb
    (fun {tm shape d env f h w bl} H => ?_) ihb ihk
  have hbL := H.room; have hbase := H.base; have hab := H.live; have hfit := H.layout.fits
  simp only [Exp.ownData] at hbL
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨A, Hl, hP⟩ := hP H.lay H.envRel H.safe.1
    (p.nh_of .write fun i H' h' => (H.hole i H' h').1) H.lawful.1 hns
  have hback : ∀ j, j < (len.denote env).toNat →
      (body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w).val.2.isFull j = true := by
    rw [Exp.exec_val]; exact hb_backOk run.oracle body hHB _ _ hP.full env w
  obtain ⟨f₁, f₂, H₂, hr₁, hb₁, hst, hb₂, hH₂o, hptr⟩ := slice_ref_runs (run := run)
    H hP (by omega)
  have hle := hP.hle; have hhold := hP.holds; have hvok := hP.vok
  have hel := hP.elemsIn; have hpb := hP.back
  generalize (len.denote env).toNat = len' at hle hhold hvok hel hpb hback
  have hAl : (SI.mk A none (some (len' * T.size)) none).Live bl (shape.frameBase + shape.frameBytes)
      (Ty.view T N) := (hab.root H.lay p).part (by rw [sz_view hle]; exact hhold) rfl
  have hrA : RefsAway shape.frameBase A (len' * T.size) varTypes shape.locations :=
    H.lay.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hhold)
  obtain ⟨hlh, hvis⟩ := H.lay.lend p Hl hP.holeIn hP.holeOK H.restr.1 _ (fun x hx => hhold.In hx)
    hel (fun x hx => hrA.not_refSlot hx)
  rw [p.bindLoc_none (hno shape.locations) shape.frameBytes, hloc shape.frameBytes]
  refine ⟨f₂, H₂, ⟨A, none, some (len' * T.size), none⟩, Hl, ⟨borrowSet_ref (hno shape.locations) hr₁ hb₁ hst hb₂, hH₂o,
    Lay.pushRefE (Ty.view T N) true (some (len' * T.size)) hlh (Nat.le_refl _) (Nat.le_refl _)
      hbase (by omega) (hab.setHoleAt _ _) hAl (by rw [sz_view hle]; exact hrA)
      (fun _ => by rw [sz_view hle]; exact hvis), rfl,
    ⟨fun _ => VarRel.of_exact' (hP.rep bl _ hbase hfit hab hH₂o) (fun e' he' => by cases he'; exact hvok) rfl, hptr,
      (MEnvRel.above H.envRel H.layout hH₂o).setHole _ _ ((H.lay.root p).2.2.1 H.restr.1)⟩,
    ⟨hAl.mono (by omega) (by omega), (hab.setHoleAt _ _).mono (by omega) (by omega)⟩⟩,
    hP.holePath, .inr hVb,
    fun x hx => InW.place p H.restr.1 (hhold.In (by rw [SI.In_mk, sz_view hle] at hx; exact hx))
      H.lay.length.2, fun m bs hm hv hsc => ?_⟩
  rw [rdS_none (s := ⟨A, none, some (len' * T.size), none⟩) rfl,
    show (SI.mk A none (some (len' * T.size)) none).lim (Ty.view T N).size = len' * T.size from
      sz_view hle] at hsc
  have hlN : 0 + len' * T.size ≤ (Ty.view T N).size := by
    rw [Nat.zero_add]; exact Nat.mul_le_mul_right T.size hle
  exact hpb H.restr.1 bl hbase hfit hab m _
    (fun x hlx hx hn => hm x hlx hx (by rw [SI.In_mk, sz_view hle]; exact hn))
    hback _ hv (by rw [slice_slice _ _ _ _ _ hlN, Nat.add_zero]; exact hsc)

/-- `let x := { let r = &q[lo..lo+len]; body }; k`. -/
theorem msound_borrowShr_range {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (q : Place varTypes (.arr T N)) (lo len : Atom varTypes .usize) (body : Exp [] (Ty.view T N :: varTypes) u)
    (k : Exp [] (u :: varTypes) v) (hc : q.contig = true) (hVb : body.VSafe 0 .none = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowShr (.range q lo len) body k) :=
  msound_borrowShr_slice _ len body k rfl (fun _ => rfl) (fun _ => rfl) hVb
    (fun hl henv hok hnh hL hns => ⟨_, _, range_at hl henv q lo len hc hL hok hnh hns⟩) ihb ihk

/-- `let x := { let r = &mut q[lo..lo+len]; body }; k`. The hole of the lender covers exactly the
viewed elements, and when the borrow ends the memory represents `vunview`. -/
theorem msound_borrowMut_range {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (q : Place varTypes (.arr T N)) (lo len : Atom varTypes .usize)
    (body : Exp [] (Ty.view T N :: varTypes) (.pair u (Ty.view T N)))
    (k : Exp [] (u :: varTypes) v) (hc : q.contig = true)
    (hCb : body.Conf (borrowTl u (Ty.view T N)) = true)
    (hVb : body.VSafe 0 (borrowTl u (Ty.view T N)) = true) (hHB : body.HB 0 = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowMut (.range q lo len) body k) :=
  msound_borrowMut_slice _ len body k rfl (fun _ => rfl) (fun _ => rfl) hCb hVb hHB
    (fun hl henv hok hnh hL hns => ⟨_, _, range_at hl henv q lo len hc hL hok hnh hns⟩) ihb ihk

/-- `let x := { let r = &s[lo..lo+len]; body }; k` for a view variable `s`. The binder holds `s`'s
address plus `lo · size`, and nothing is copied. -/
theorem msound_borrowShr_rangeS {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (m : Mem (.slots T N) varTypes) (lo len : Atom varTypes .usize) (body : Exp [] (Ty.view T N :: varTypes) u)
    (k : Exp [] (u :: varTypes) v) (hVb : body.VSafe 0 .none = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowShr (.rangeS m lo len) body k) :=
  msound_borrowShr_slice _ len body k rfl (fun _ => rfl) (fun _ => rfl) hVb
    (fun hl henv hok hnh _ _ => ⟨_, _, rangeS_at hl henv m lo len hok hnh⟩) ihb ihk

/-- `let x := { let r = &mut s[lo..lo+len]; body }; k` for a view variable `s`. The body writes the
sub-slice's elements in place, and when the borrow ends the memory represents `sunview`. -/
theorem msound_borrowMut_rangeS {varTypes : List Ty} {T : Ty} {N : Nat} {u v : Ty}
    (m : Mem (.slots T N) varTypes) (lo len : Atom varTypes .usize)
    (body : Exp [] (Ty.view T N :: varTypes) (.pair u (Ty.view T N))) (k : Exp [] (u :: varTypes) v)
    (hCb : body.Conf (borrowTl u (Ty.view T N)) = true)
    (hVb : body.VSafe 0 (borrowTl u (Ty.view T N)) = true) (hHB : body.HB 0 = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowMut (.rangeS m lo len) body k) :=
  msound_borrowMut_slice _ len body k rfl (fun _ => rfl) (fun _ => rfl) hCb hVb hHB
    (fun hl henv hok hnh _ _ => ⟨_, _, rangeS_at hl henv m lo len hok hnh⟩) ihb ihk

end

end Millipede.Flat

module

public import Millipede.Compile.LowerView

@[expose] public section

/-!
# Two elements `q[i], q[j]` of one array

A borrow of two places binds one reference to each of two elements of one array or view. This
module computes the two elements' addresses and proves the facts `PairAt` that such a borrow needs
about them: the two elements are disjoint, lie in the root's storage below the
watermark, and represent the pair, and writing the two elements back gives the write-back of the
pair. The lender lends the whole array, since the borrow checker freezes every element, so the
borrow's hole is all of the array's bytes.

`pairAddr_runs` runs the address code, `pairStore_runs` stores the two addresses in the binders'
slots, and `pair2_at` proves `PairAt` for two elements of an array place. The borrow itself is
proved in `LowerBorrow2`.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

theorem pair_ty_shape (T : Ty) : (Ty.pair T T).data.shape = .prod [T.data.shape, T.data.shape] :=
  rfl

theorem pair_ty_size (T : Ty) : (Ty.pair T T).size = 2 * T.size := by
  show (Ty.pair T T).data.shape.size = _; rw [pair_ty_shape]; exact (pairShape _).2

theorem sndOff_pair (T : Ty) : sndOff T T = T.size := by
  show Shape.fieldOffset [T.data.shape, T.data.shape] 1 = _; exact (pairShape _).1

/-! ## The two addresses -/

section
variable {run : RunSetting} {bl : Blocks}

/-- The address code of two elements `q[i], q[j]` of a contiguous place `q`, an array or a `Slots`
variable, puts element `i`'s address into `RA` and element `j`'s into `RB`. -/
theorem pairAddr_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t' : Ty} (T : Ty) (q : Place varTypes t') (i j : Atom varTypes .usize)
    (f : Frame) (h : Heap) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : FEnvRel f env locs S) (hc : q.contig = true) (hL : q.Lawful)
    (hnq : q.IdxNH S)
    (hni : ∀ m, i = .var m → (S.getD m.idx default).hole = none)
    (hnj : ∀ m, j = .var m → (S.getD m.idx default).hole = none) (hnL : bl.Covers bp (bp + n))
    (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f', Runs run bl (pairAddrCode (placeAddr q locs) i j locs T.size) f h f' h ∧ f' BP = f BP ∧
      f' RA = UInt64.ofNat (placeA q S env + (i.denote env).toNat * T.size) ∧
      f' RB = UInt64.ofNat (placeA q S env + (j.denote env).toNat * T.size) := by
  obtain ⟨f₁, hr₁, hb₁, ha₁, -⟩ := placeAddr_runs (run := run) (bl := bl) q hc hf henv hfe hl hnq
    hL hnL hnU hab hsep
  have hr₂ := Runs.mov (run := run) (bl := bl) RB (.slot RA) f₁ h
  let f₂ := f₁.set RB ((Operand.slot RA).eval f₁)
  have hb₂ : f₂ BP = UInt64.ofNat bp := by simp [f₂, Frame.set, hb₁, hf]
  have ha₂ : f₂ RA = UInt64.ofNat (placeA q S env) := by simp [f₂, Frame.set, ha₁]
  have hB₂ : f₂ RB = UInt64.ofNat (placeA q S env) := by simp [f₂, ha₁]
  obtain ⟨f₃, hr₃, hb₃, ha₃, hx₃⟩ := elemAddr_runs (run := run) (bl := bl) i T.size _ hb₂ ha₂
    henv (hfe.keep (Runs.seq hr₁ hr₂).keep) hl hni hnL hnU hab hsep
  have hB₃ : f₃ RB = UInt64.ofNat (placeA q S env) := (hx₃ RB (by decide) (by decide)).trans hB₂
  have hfb₃ : f₃ BP = UInt64.ofNat bp := hb₃.trans hb₂
  have hr₄ := atomWord_usize (run := run) (bl := bl) j RX hfb₃ henv
    (hfe.keep (Runs.seq hr₁ (Runs.seq hr₂ hr₃)).keep) hl hnj hnL hnU hab hsep
  let f₄ := f₃.set RX (j.denote env)
  have hr₅ := Runs.bin (run := run) (bl := bl) .mul RX (.slot RX) (.imm (UInt64.ofNat T.size)) f₄ h
  let f₅ := f₄.set RX (BinOp.mul.eval ((Operand.slot RX).eval f₄) ((Operand.imm (UInt64.ofNat T.size)).eval f₄))
  have hr₆ := Runs.bin (run := run) (bl := bl) .add RB (.slot RB) (.slot RX) f₅ h
  let f₆ := f₅.set RB (BinOp.add.eval ((Operand.slot RB).eval f₅) ((Operand.slot RX).eval f₅))
  refine ⟨f₆, Runs.seq hr₁ (Runs.seq hr₂ (Runs.seq hr₃ (Runs.seq hr₄ (Runs.seq hr₅ hr₆)))),
    by simp [f₆, f₅, f₄, Frame.set, hfb₃, hf], ?_, ?_⟩
  · simp only [f₆, f₅, f₄]
    rw [Frame.set_ne _ _ (by decide), Frame.set_ne _ _ (by decide), Frame.set_ne _ _ (by decide), ha₃]
  · simp only [f₆, f₅, f₄, Frame.set_same, eval_slot, eval_imm, BinOp.eval]
    rw [Frame.set_ne _ _ (by decide), Frame.set_ne _ _ (by decide), hB₃, ofNat_toNat_mul,
      ofNat_add_ofNat]

/-- Storing the two addresses from `RA` and `RB` at `bp + d` and `bp + d + 8`. -/
theorem pairStore_runs {d bp Ai Aj : Nat} {f : Frame} {h : Heap}
    (hf : f BP = UInt64.ofNat bp) (ha : f RA = UInt64.ofNat Ai) (hb : f RB = UInt64.ofNat Aj)
    (hU : bp + d + 16 ≤ UInt64.size) (hLd : bl.Covers (bp + d) (bp + d + 16)) :
    ∃ h', Runs run bl (pairStore d) f h f h' ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) 16 a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat Ai ∧ decodeLE (rd h' (bp + d + 8) 8) = UInt64.ofNat Aj := by
  have hst₁ := store_word (run := run) (bl := bl) (m := d) (h := h) RA _ hf ha
    (hLd.mono (by omega) (by omega)) (by omega)
  have hst₂ := store_word (run := run) (bl := bl) (m := d + 8)
    (h := wr h (bp + d) (natBytes 8 (UInt64.ofNat Ai).toNat)) RB _ hf hb
    (hLd.mono (by omega) (by omega)) (by omega)
  refine ⟨_, Runs.seq hst₁ hst₂, fun a ha hn => ?_, ?_, ?_⟩
  · unfold InR at hn
    rw [wr_out (by simp; omega) ha (by simp; omega), wr_out (by simp; omega) ha (by simp; omega)]
  · rw [rd_congr fun k hk => wr_out (by simp; omega) (by omega) (by simp; omega)]
    exact ptr_bytes h bp d _ (by omega)
  · rw [show bp + d + 8 = bp + (d + 8) by omega]
    exact ptr_bytes _ bp (d + 8) _ (by omega)

end

/-! ## A place of two elements

`PairAt p … Ai Aj H` collects what a reference to a two-element place `p` needs in a given state.
The place is `q[i], q[j]` of an array or of a view variable. Its address code computes the
addresses `Ai` and `Aj` of the two elements, which are disjoint, inside the root's
storage, below the watermark, and represent the pair. `H` is the hole that a `&mut` borrow of the
place makes in its root, a region that contains both elements and that every place the body may
use avoids. Writing the two elements back gives the write-back of the pair. The proofs for borrows
and arguments are stated once over `PairAt`. -/

/-- The facts about a two-element place, described above. -/
structure PairAt {varTypes : List Ty} {T : Ty} (p : Place varTypes (.pair T T)) (locs : List Loc) (S : List SI)
    (W : List Bool) (n bp : Nat) (env : Env varTypes) (h : Heap) (Ai Aj : Nat) (H : Hole) : Prop where
  code : ∀ (run : RunSetting) (bl : Blocks) (f : Frame), f BP = UInt64.ofNat bp →
    FEnvRel f env locs S → bl.Covers bp (bp + n) → bp + n ≤ UInt64.size → LiveS bl (bp + n) varTypes S →
    bl.Sep → ∃ f', Runs run bl (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧ f' RA = UInt64.ofNat Ai ∧
      f' RB = UInt64.ofNat Aj
  disj : Disj Ai T.size Aj T.size
  hi : (S.getD p.root default).Holds p.rootTy Ai T.size
  hj : (S.getD p.root default).Holds p.rootTy Aj T.size
  gi : Data.reprBytes (p.get env).1 (rd h Ai T.size)
  gj : Data.reprBytes (p.get env).2 (rd h Aj T.size)
  holePath : H.path = p.path
  holeIn : ∀ x, InR H.a H.len x → (S.getD p.root default).In p.rootTy x
  holeOK : HoleOK (S.getD p.root default) p.rootTy H
  elemsIn : ∀ x, (InR Ai T.size x ∨ InR Aj T.size x) → InR H.a H.len x
  back : W.getD p.root false = true → ∀ bl : Blocks, bl.cur.base.toNat = bp → n ≤ bl.cur.size →
    LiveS bl (bp + n) varTypes S → ∀ (m : Heap) (v : (Ty.pair T T).carrier),
    (∀ x, InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x → ¬ InR Ai T.size x → ¬ InR Aj T.size x →
      m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
    Data.reprBytes v.1 (rd m Ai T.size) → Data.reprBytes v.2 (rd m Aj T.size) →
    MEnvRel m bp (p.set env v) locs S

/-- The pair `q[i], q[j]` of an array place, whose hole is the whole array. -/
theorem pair2_at {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {h : Heap} (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {T : Ty}
    {N : Nat}
    [Inhabited T.carrier] (q : Place varTypes (.arr T N)) (i j : Atom varTypes .usize) (hc : q.contig = true)
    (hL : q.Lawful) (hok : (Place.pair2 q i j).ok env) (hnh : (Place.pair2 q i j).NH S)
    (hns : (locs.getD q.root default).isSlot = false) :
    PairAt (.pair2 q i j) locs S W n bp env h
      (placeA q S env + (i.denote env).toNat * T.size) (placeA q S env + (j.denote env).toNat * T.size)
      ⟨placeA q S env, N * T.size, q.path ++ [.dyn]⟩ := by
  have hok' := hok
  obtain ⟨hokq, hi, hj, hij⟩ := hok'
  have hpv := extOk_parent_arr q henv hl
  obtain ⟨-, hat, hhold⟩ := place_at q hc hL hokq henv hl hpv
  have hsz : (Ty.arr T N).size = N * T.size := rfl
  rw [hsz] at hhold
  have hbi := elem_bound (sz := T.size) hi
  have hbj := elem_bound (sz := T.size) hj
  have hgi := place_get (.index q i) hc hL ⟨hokq, hi⟩ henv hl hnh.2 (Or.inr rfl) hns
  have hgj := place_get (.index q j) hc hL ⟨hokq, hj⟩ henv hl hnh.2 (Or.inr rfl) hns
  refine ⟨fun run bl f hf hfe hnL hnU hab hsep => pairAddr_runs (run := run) (bl := bl) hl T q i j f h hf
      henv hfe hc hL hnh.1.1 hnh.1.2.1 hnh.1.2.2 hnL hnU hab hsep,
    ?_, hhold.sub (by omega) (by omega), hhold.sub (by omega) (by omega), hgi, hgj,
    rfl, fun x hx => place_in q hc hL hokq henv hl hpv (by rw [hsz]; exact hx), ?_, ?_,
    fun hW bl hb hn hab m v hm hv1 hv2 => place_set_pair2 q i j hc hL hok henv hl hW hns hb hn hab m v hm
      hv1 hv2⟩
  · exact elem_disj_of_ne hij
  · have h0 : HoleOK (S.getD q.root default) q.rootTy
        ⟨placeA q S env + 0 * T.size, N * T.size, q.path ++ [.dyn]⟩ :=
      holeOK_range q env _ (placeA q S env) 0 N hc hL hokq hat (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at h0; exact @h0
  · show ∀ x, _ → InR (placeA q S env) (N * T.size) x
    rintro x (h | h) <;> unfold InR at h ⊢ <;> omega


/-- Every pointer slot is away from the two elements. -/
theorem PairAt.refsAway {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {h : Heap} {T : Ty} {p : Place varTypes (.pair T T)} {Ai Aj : Nat} {Hl : Hole}
    (hP : PairAt p locs S W n bp env h Ai Aj Hl) (hl : Lay bp n varTypes locs S W) :
    RefsAway bp Ai T.size varTypes locs ∧ RefsAway bp Aj T.size varTypes locs :=
  ⟨hl.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hP.hi),
    hl.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hP.hj)⟩

/-- Each of the two elements is live wherever the root's storage is, since both lie in the root's
storage. -/
theorem PairAt.live {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {h : Heap} {T : Ty} {p : Place varTypes (.pair T T)} {Ai Aj : Nat} {Hl : Hole}
    (hP : PairAt p locs S W n bp env h Ai Aj Hl) (hl : Lay bp n varTypes locs S W)
    {bl : Blocks} {free : Nat} (hab : LiveS bl free varTypes S) :
    (SI.mk Ai none none).Live bl free T ∧ (SI.mk Aj none none).Live bl free T := by
  have hr := hab.root hl p
  have hs : ∀ A, (SI.mk A none none).sz T = T.size := fun _ => SI.sz_none rfl T
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show bl.Covers Ai (Ai + _); rw [hs]; exact hr.holds hP.hi
  · rw [SI.Out_mk, hs]; exact hr.2.holds hP.hi
  · show bl.Covers Aj (Aj + _); rw [hs]; exact hr.holds hP.hj
  · rw [SI.Out_mk, hs]; exact hr.2.holds hP.hj

end Millipede.Flat

module

public import Millipede.Compile.LowerSubView

@[expose] public section

/-!
# Borrows of two places

A borrow of two places binds one reference per element of the pair place `q[i], q[j]`, and its
body hands both references back in place. Its code puts element `i`'s address in `RA` and element
`j`'s in `RB` and stores them in two 8-byte slots at `n` and `n + 8`, so the body sees the first
element through an ordinary one-address reference at `n` and the second through one at `n + 8`.
The lender lends the whole array, and when the borrow ends the memory represents the write-back
of the pair.

`msound_borrowMut2` is this construct's case of the memory refinement theorem. It instantiates
`msound_borrowMut2G`, which is stated over the facts `PairAt` about a two-element place and uses
`PairAt.live` for each element's liveness and `Lay.pushRefPair` for the layout of the two binders.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

/-- Two reference binders for the disjoint elements at `Ai` and `Aj` below the watermark, the
first with its slot at `n` and the second at `n + 8`, both writable. The layout extends when every
pointer slot is away from both elements and neither element is any variable's visible storage.
Each binder alone extends the layout by `Lay.pushRef`, and the two are compatible because their
slots and their elements are apart. -/
theorem Lay.pushRefPair {bp n : Nat} (T : Ty) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {Ai Aj : Nat} (hl : Lay bp n varTypes locs S (Flat.noW W))
    (hd : Disj Ai T.size Aj T.size) {bl : Blocks} (hbase : bl.cur.base.toNat = bp)
    (hc : n + 16 ≤ bl.cur.size) (hv : LiveS bl (bp + n) varTypes S)
    (hAi : (SI.mk Ai none none).Live bl (bp + n) T) (hAj : (SI.mk Aj none none).Live bl (bp + n) T)
    (hri : RefsAway bp Ai T.size varTypes locs) (hrj : RefsAway bp Aj T.size varTypes locs)
    (hw : ∀ x, (InR Ai T.size x ∨ InR Aj T.size x) → ¬ Vis bp varTypes locs S x) :
    Lay bp (n + 16) (T :: T :: varTypes) (.ref (n + 8) :: .ref n :: locs)
      (⟨Aj, none, none⟩ :: ⟨Ai, none, none⟩ :: S) (true :: true :: Flat.noW W) := by
  have hx := Lay.pushRef T true hl (o := n) (m := n + 16) (Nat.le_refl _) (by omega) hbase (by omega)
    hv hAi hri (fun _ x hx => hw x (.inl hx))
  have hy := Lay.pushRef T true hl (o := n + 8) (m := n + 16) (by omega) (by omega) hbase (by omega)
    hv hAj hrj (fun _ x hx => hw x (.inr hx))
  refine ⟨hy.1, ⟨?_, hy.2.1⟩, hx⟩
  -- the slots are apart, each slot is away from the other binder's element, and the elements are
  -- disjoint
  have hs : ∀ A, (SI.mk A none none).sz T = T.size := fun _ => SI.sz_none rfl T
  refine ⟨.inl (by simp only [Loc.off, Loc.size]; unfold Disj; omega), fun o w e => ?_, fun o w e => ?_,
    fun _ x h1 h2 => ?_, fun _ x h1 h2 => ?_⟩
  · simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact hAi.out (by omega) (by omega)
  · simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact hAj.out (by omega) (by omega)
  all_goals rw [SI.In_mk, hs] at h1 h2; unfold InR at h1 h2; unfold Disj at hd; omega

section
variable {run : RunSetting} {bl : Blocks} {varTypes : List Ty} {T u v : Ty}
  {p : Place varTypes (.pair T T)} {body : Exp fnSigs (T :: T :: varTypes) (.pair u (.pair T T))}
  {k : Exp fnSigs (u :: varTypes) v} {tm : Tl} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
  {w : World}

theorem MHyp.borrowMut2K {shape : FrameShape} (H : MHyp run bl (.borrowMut2 p body k) tm shape d env f h w cs) :
    ArmOk (.borrowMut2 p body k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2,
    avoids := fun _ _ h => h.2.2 }

end

/-- `omega` on goals about the body's frame, whose fields it reads through the frame's structure. -/
local macro "omega_s" : tactic => `(tactic| first | omega | (dsimp only at *; omega))

/-- A borrow of two places `let x := { let (a, b) = &mut p; body }; k`, for a place `p` of two
elements described by `PairAt`, refines its Core meaning. The code stores the two elements'
addresses as two references, the body updates the elements in place and hands both references back
in place, and the lender's hole is the place's region. When the borrow ends, the memory represents
the write-back of the pair, and `k` runs with the body's first component. -/
theorem msound_borrowMut2G {run : RunSetting} {varTypes : List Ty} {T u v : Ty}
    (p : Place varTypes (.pair T T)) (body : Exp fnSigs (T :: T :: varTypes) (.pair u (.pair T T)))
    (k : Exp fnSigs (u :: varTypes) v) (hCb : body.Conf (borrowTl2 u T) = true)
    (hP : ∀ {W locs S n bp env h}, Lay bp n varTypes locs S W → MEnvRel h bp env locs S → p.ok env →
      p.NH S → p.Lawful → (locs.getD p.root default).isSlot = false →
      ∃ Ai Aj Hl, PairAt p locs S W n bp env h Ai Aj Hl)
    (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs) :
    MSoundAt run (.borrowMut2 p body k) cs := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hbL := H.room; have hbase := H.base; have hab := H.live; have hsep := H.sep
  simp only [Exp.ownData] at hbL
  have hmb := Nat.le_max_left body.ownData k.ownData
  have hmk := Nat.le_max_right body.ownData k.ownData
  have hns : (shape.locations.getD p.root default).isSlot = false :=
    H.sl.ns_of_addr (by simp [Exp.noAddr])
  have hlt : p.root < shape.slotInfo.length := by rw [H.lay.length.2]; exact p.root_lt
  -- the two elements: their addresses, stored at `n` and `n + 8`, and the lender's hole
  obtain ⟨Ai, Aj, Hl, hP⟩ := hP H.lay H.envRel H.safe.1
    (p.nh_of .write fun i H' h' => (H.hole i H' h').1) H.lawful.1 hns
  obtain ⟨hri, hrj⟩ := hP.refsAway H.lay
  obtain ⟨f₁, hr₁, hb₁, ha₁, hB₁⟩ := hP.code run bl f H.bpOk H.sl.rel (H.cov (by omega)).1
    (H.cov (by omega)).2 hab hsep
  obtain ⟨hAi, hAj⟩ := hP.live H.lay hab
  have hcv := H.cov (m := shape.frameBytes + 16) (by omega)
  obtain ⟨H₁, hst, hH₁out, hp1, hp2⟩ := pairStore_runs (run := run) (bl := bl) (d := shape.frameBytes)
    (hb₁.trans H.bpOk) ha₁ hB₁ (by omega) (hcv.1.mono (by omega) (by omega))
  have hH₁o : ∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + bl.cur.size ≤ x → H₁ (UInt64.ofNat x) = h (UInt64.ofNat x) := fun x hl hx =>
    hH₁out x (hl.lt64 hsep) (by unfold InR; omega)
  obtain ⟨hlh, hvis⟩ := H.lay.lend p Hl hP.holeIn hP.holeOK H.restr.1 _
    (fun x hx => hx.elim (fun h => hP.hi.In h) (fun h => hP.hj.In h)) hP.elemsIn
    (fun x hx => hx.elim (fun h => hri.not_refSlot h) (fun h => hrj.not_refSlot h))
  have hsW : ∀ x, InR Ai T.size x ∨ InR Aj T.size x → InW varTypes shape.slotInfo shape.writable x :=
    fun x hx => InW.place p H.restr.1 (hx.elim (fun h => hP.hi.In h) (fun h => hP.hj.In h))
      H.lay.length.2
  have hs : ∀ A, (SI.mk A none none).sz T = T.size := fun _ => SI.sz_none rfl T
  -- the body's frame: the references at `n + 8` and `n` on top of the lender with its hole
  have hlay := Lay.pushRefPair T hlh hP.disj hbase (by omega) (hab.setHoleAt _ _) hAi hAj hri hrj hvis
  have hlive : LiveS bl (shape.frameBase + (shape.frameBytes + 16)) (T :: T :: varTypes)
      (⟨Aj, none, none⟩ :: ⟨Ai, none, none⟩ :: setHoleAt shape.slotInfo p.root Hl) :=
    ⟨hAj.mono (by omega) (by omega), hAi.mono (by omega) (by omega),
      (hab.setHoleAt _ _).mono (by omega) (by omega)⟩
  have hfe₁ := H.sl.rel.keep hr₁.keep
  have hgi : Data.reprBytes (p.get env).1 (rd H₁ Ai T.size) := by
    rw [rd_congr fun j hj =>
      have hx := hab.trackRoot H.lay hbase p (hP.hi.In (by unfold InR; omega)); hH₁o _ hx.1 hx.2]
    exact hP.gi
  have hgj : Data.reprBytes (p.get env).2 (rd H₁ Aj T.size) := by
    rw [rd_congr fun j hj =>
      have hx := hab.trackRoot H.lay hbase p (hP.hj.In (by unfold InR; omega)); hH₁o _ hx.1 hx.2]
    exact hP.gj
  have hHb : HoleAv body (⟨Aj, none, none⟩ :: ⟨Ai, none, none⟩ ::
      setHoleAt shape.slotInfo p.root Hl) := by
    intro i H' hH'
    match i, hH' with
    | 0, hH' => simp at hH'
    | 1, hH' => simp at hH'
    | i + 2, hH' =>
      simp only [List.getD_cons_succ] at hH'
      by_cases he : i = p.root
      · subst he
        rw [setHoleAt_getD_same _ _ _ hlt] at hH'
        cases hH'; rw [hP.holePath]; exact H.frozen.1
      · rw [setHoleAt_getD_ne _ _ _ _ he] at hH'
        exact (H.hole i H' hH').2.1
  have hB := ihb.app (run := run) (bl := bl)
    (shape := ⟨.ref (shape.frameBytes + 8) :: .ref shape.frameBytes :: shape.locations,
      ⟨Aj, none, none⟩ :: ⟨Ai, none, none⟩ :: setHoleAt shape.slotInfo p.root Hl,
      true :: true :: noW shape.writable, shape.frameBase, shape.frameBytes + 16 + u.size⟩)
    (d := shape.frameBytes + 16) (env := .cons (p.get env).2 (.cons (p.get env).1 env)) (h := H₁)
    ⟨hCb, by simp [Tl.Ok], H.restr.2.1, H.lawful.2.1, H.frozen.2.1, hHb, hlay.mono (by omega_s),
      Nat.le_refl _, Lay.away (sz := u.size) hbase (Nat.le_refl _) (by omega) hlay hlive, hbase, hsep,
      hb₁.trans H.bpOk,
      ⟨fun _ => VarRel.of_exact hgj, by
        show decodeLE (rd H₁ (shape.frameBase + (shape.frameBytes + 8)) 8) = _
        rw [← Nat.add_assoc]; exact hp2, fun _ => VarRel.of_exact hgi, hp1,
        (MEnvRel.above H.envRel H.layout hH₁o).setHole _ _ ((H.lay.root p).2.2.1 H.restr.1)⟩,
      H.safe.2.1, H.notHalted, by show shape.frameBytes + 16 + u.size + body.ownData ≤ _; omega,
      VS.push2 _ _ rfl rfl (VS.setHole p.root Hl (H.vs.mono fun i h => by
        simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1.2)),
      ⟨⟨fun _ e => by simp at e, fun _ e => by simp at e, H.sl.ok⟩,
        ⟨trivial, trivial, hfe₁.si_congr fun i => setHoleAt_getD_A shape.slotInfo p.root i Hl⟩,
        fun i hi => by
          match i, hi with
          | 0, hi => simp at hi
          | 1, hi => simp at hi
          | i + 2, hi =>
            have := H.sl.na i (by simpa using hi)
            simp only [Exp.noAddr, Bool.and_eq_true] at this
            exact ⟨this.1.1.2, by simp [Tl.vars]⟩⟩,
      hlive.mono (by omega_s) (by omega_s)⟩
    (.seq (lowerM k tm.up ⟨.own (shape.frameBytes + 16) :: shape.locations,
      shape.frameBytes + 16 + u.size, d⟩ cs.targets) :: kk)
    (c + (Tick.ref p.depth).cost run.costModel)
  rw [show (borrowTl2 u T).hb = .split from rfl] at hB
  generalize hBV : body.exec run.oracle cs.sems run.costModel cs.costs .split
    (.cons (p.get env).2 (.cons (p.get env).1 env)) w = rb at hB
  -- after the body, the two elements hold the handed-back pair and `k` runs above the borrow
  have hbind := MSimAt.bindF (pf := SProt shape.locations shape.writable)
    (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo
      shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo
      shape.writable)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v)
    (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons rb.val.1 (p.set env rb.val.2))
      rb.world) hB
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh cs.halts)
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨⟨by omega_s, by simp only [Tl.dsz, InR]; omega, ?_⟩, ⟨h1, h2, h3⟩⟩
      rintro (⟨_, h5⟩ | ⟨_, h5⟩ | h5)
      · rw [SI.In_mk, hs] at h5; exact h3 (hsW a (.inr h5))
      · rw [SI.In_mk, hs] at h5; exact h3 (hsW a (.inl h5))
      · exact InW.noW h5)
    (fun x hx => ⟨(hx.noW.push _ _).push _ _, hx⟩)
    (fun f₃ m₂ hf₃ hfk hv hm hh => by
      obtain ⟨bs, hbs, hs0, hsc⟩ := hv
      have hcx := hsc _ (List.mem_cons_self ..)
      have hcy := hsc _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      simp only [List.getD_cons_zero, List.getD_cons_succ, CompAt, Loc.slot?_ref, SI.lim_mk_none,
        rdS_eq_rd (s := ⟨_, none, none⟩)] at hcx hcy
      obtain ⟨hv1, hv2⟩ := pair_repr rb.val bs hbs
      obtain ⟨hvx, hvy⟩ := pair_repr rb.val.2 _ hv2
      have hpt := pair_ty_size T
      have hso := sndOff_pair T
      rw [slice_slice _ _ _ _ _ (by omega_s), Nat.add_zero] at hvx
      rw [slice_slice _ _ _ _ _ (by omega_s)] at hvy
      rw [hs0] at hv1
      have henv₂ := hP.back H.restr.1 bl hbase (by omega_s) hab m₂ rb.val.2
        (fun x hl hx hn1 hn2 => by
          rw [hm x ⟨by omega_s, by simp only [Tl.dsz, InR]; omega, by
            rintro (⟨_, h5⟩ | ⟨_, h5⟩ | h5)
            · rw [SI.In_mk, hs] at h5; exact hn2 h5
            · rw [SI.In_mk, hs] at h5; exact hn1 h5
            · exact InW.noW h5⟩ hl]
          exact hH₁o x hl hx) (hcx ▸ hvx) (hcy ▸ hvy)
      have hsk := H.safe.2.2
      rw [← Exp.exec_val run.oracle run.costModel, ← Exp.exec_world run.oracle run.costModel, hBV] at hsk
      exact .unpush (by omega_s) (by omega_s) (ihk.app (H.push H.borrowMut2K _
        (offset := shape.frameBytes + 16) (by omega_s) (by omega_s) (hf₃.trans (hb₁.trans H.bpOk)) henv₂
        ((hfe₁.prot fun x hx hp => hfk x hx ((hp.push _ _).push _ _)).place_set p hns _) hv1 hsk hh)
        kk _))
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v)
    (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo
      shape.writable) H.notHalted
    (MSimAt.runs H.notHalted hr₁ hb₁ (fun _ _ _ => rfl)
      (MSimAt.runs H.notHalted hst rfl (fun x hx hl => hH₁o x hl hx.1)
        (MSimAt.seq_intro H.notHalted hbind)))).of_eq ?_ ?_ ?_
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, hBV, Tl.hb_up]; omega

/-! ## Places of two elements of any type

`PairAt` is stated for a place of type `Ty.pair T T`, and a place of that type cannot be split into
its constructors, because the type of a slice place does not unify with `Ty.pair T T`. `TwoAt`
states the same facts for a place of any type whose values are two elements of `sz` bytes, so they
are proved by cases on the place (`TwoAt.of_pairOk`) and then read back as `PairAt`
(`TwoAt.pairAt`). -/

/-- A pair of two values of type `T` is represented by the bytes of its first component followed by
those of its second. -/
theorem pair_repr_append {T : Ty} (v : (Ty.pair T T).carrier) {A B : List UInt8}
    (hA : A.length = T.size) (hB : B.length = T.size) :
    Data.reprBytes v (A ++ B) ↔ Data.reprBytes v.1 A ∧ Data.reprBytes v.2 B := by
  have h0 : slice (A ++ B) 0 T.size = A := by simp [slice, ← hA]
  have h1 : slice (A ++ B) (sndOff T T) T.size = B := by
    rw [sndOff_pair]; simp [slice, ← hA]; exact List.take_of_length_le (by omega)
  constructor
  · intro hv
    obtain ⟨hv1, hv2⟩ := pair_repr v _ hv
    rw [h0] at hv1; rw [h1] at hv2; exact ⟨hv1, hv2⟩
  · rintro ⟨hv1, hv2⟩
    exact pair_of_slices v.1 v.2 _ (by simp [pair_ty_size]; omega) (by rw [h0]; exact hv1)
      (by rw [h1]; exact hv2)

/-- The facts `PairAt` about a place `p` of any type `τ` whose values are two elements of `sz`
bytes: the address code reaches the disjoint elements at `Ai` and `Aj` inside the root's storage,
their bytes in order represent the place's value, the hole `H` contains both, and writing a value's bytes back to them represents the write-back. This is proof-only evidence. -/
structure TwoAt {varTypes : List Ty} {τ : Ty} (p : Place varTypes τ) (locs : List Loc) (S : List SI)
    (W : List Bool) (n bp : Nat) (env : Env varTypes) (h : Heap) (sz Ai Aj : Nat) (H : Hole) : Prop where
  /-- a value is two elements of `sz` bytes -/
  size : τ.size = 2 * sz
  /-- the address code puts the two elements' addresses in `RA` and `RB` -/
  code : ∀ (run : RunSetting) (bl : Blocks) (f : Frame), f BP = UInt64.ofNat bp →
    FEnvRel f env locs S → bl.Covers bp (bp + n) → bp + n ≤ UInt64.size → LiveS bl (bp + n) varTypes S →
    bl.Sep → ∃ f', Runs run bl (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧ f' RA = UInt64.ofNat Ai ∧
      f' RB = UInt64.ofNat Aj
  /-- the elements are disjoint -/
  disj : Disj Ai sz Aj sz
  /-- the first element lies in the root's storage -/
  hi : (S.getD p.root default).Holds p.rootTy Ai sz
  /-- the second element lies in the root's storage -/
  hj : (S.getD p.root default).Holds p.rootTy Aj sz
  /-- the two elements' bytes represent the place's value -/
  get : Data.reprBytes (p.get env) (rd h Ai sz ++ rd h Aj sz)
  /-- the hole is the place's -/
  holePath : H.path = p.path
  /-- the hole lies in the root's storage -/
  holeIn : ∀ x, InR H.a H.len x → (S.getD p.root default).In p.rootTy x
  /-- the hole fits the root's storage -/
  holeOK : HoleOK (S.getD p.root default) p.rootTy H
  /-- both elements are in the hole -/
  elemsIn : ∀ x, (InR Ai sz x ∨ InR Aj sz x) → InR H.a H.len x
  /-- writing a value's bytes to the two elements represents the write-back -/
  back : W.getD p.root false = true → ∀ bl : Blocks, bl.cur.base.toNat = bp → n ≤ bl.cur.size →
    LiveS bl (bp + n) varTypes S → ∀ (m : Heap) (v : τ.carrier),
    (∀ x, InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x → ¬ InR Ai sz x → ¬ InR Aj sz x →
      m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
    Data.reprBytes v (rd m Ai sz ++ rd m Aj sz) → MEnvRel m bp (p.set env v) locs S

section
variable {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
  {env : Env varTypes} {h : Heap} {Ai Aj : Nat} {Hl : Hole}

theorem PairAt.two {T : Ty} {p : Place varTypes (.pair T T)} (hP : PairAt p locs S W n bp env h Ai Aj Hl) :
    TwoAt p locs S W n bp env h T.size Ai Aj Hl :=
  ⟨pair_ty_size T, hP.code, hP.disj, hP.hi, hP.hj,
    (pair_repr_append _ (rd_length _ _ _) (rd_length _ _ _)).2 ⟨hP.gi, hP.gj⟩, hP.holePath, hP.holeIn,
    hP.holeOK, hP.elemsIn, fun hW bl hb hn hab m v hm hv =>
      have r := (pair_repr_append v (rd_length _ _ _) (rd_length _ _ _)).1 hv
      hP.back hW bl hb hn hab m v hm r.1 r.2⟩

theorem TwoAt.pairAt {T : Ty} {p : Place varTypes (.pair T T)} {sz : Nat}
    (hQ : TwoAt p locs S W n bp env h sz Ai Aj Hl) : PairAt p locs S W n bp env h Ai Aj Hl := by
  have hs : sz = T.size := by have := hQ.size; rw [pair_ty_size] at this; omega
  subst hs
  have hg := (pair_repr_append (p.get env) (rd_length _ _ _) (rd_length _ _ _)).1 hQ.get
  exact ⟨hQ.code, hQ.disj, hQ.hi, hQ.hj, hg.1, hg.2, hQ.holePath, hQ.holeIn, hQ.holeOK,
    hQ.elemsIn, fun hW bl hb hn hab m v hm h1 h2 =>
      hQ.back hW bl hb hn hab m v hm ((pair_repr_append v (rd_length _ _ _) (rd_length _ _ _)).2 ⟨h1, h2⟩)⟩

/-- A place that `Exp.memOk` accepts for a borrow of two places is two elements of a contiguous
array or of a view variable, so it has the facts `TwoAt`. -/
theorem TwoAt.of_pairOk (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) :
    ∀ {τ : Ty} (p : Place varTypes τ), p.pairOk = true → p.ok env → p.NH S → p.Lawful →
      (locs.getD p.root default).isSlot = false → ∃ sz Ai Aj Hl, TwoAt p locs S W n bp env h sz Ai Aj Hl := by
  intro τ p hp hok hnh hL hns
  cases p <;> simp only [Place.pairOk, Bool.false_eq_true] at hp
  case pair2 q i j => exact ⟨_, _, _, _, (pair2_at hl henv q i j hp hL hok hnh hns).two⟩
  case pair2S m i j => exact ⟨_, _, _, _, (pair2S_at hl henv m i j hok hnh).two⟩

end

/-- A borrow of two places that `Exp.memOk` accepts refines its Core meaning: its place is two
elements `q[i], q[j]` of a contiguous array or of a view variable, which `TwoAt.of_pairOk` gives
as `PairAt` for `msound_borrowMut2G`. -/
theorem msound_borrowMut2 {run : RunSetting} {varTypes : List Ty} {T u v : Ty}
    (p : Place varTypes (.pair T T)) (body : Exp fnSigs (T :: T :: varTypes) (.pair u (.pair T T)))
    (k : Exp fnSigs (u :: varTypes) v) (hp : p.pairOk = true)
    (hCb : body.Conf (borrowTl2 u T) = true) (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs) :
    MSoundAt run (.borrowMut2 p body k) cs :=
  msound_borrowMut2G p body k hCb (fun hl henv hok hnh hL hns =>
    have ⟨_, _, _, _, hQ⟩ := TwoAt.of_pairOk hl henv p hp hok hnh hL hns
    ⟨_, _, _, hQ.pairAt⟩) ihb ihk

end Millipede.Flat

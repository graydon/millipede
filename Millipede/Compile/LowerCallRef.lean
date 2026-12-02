module

public import Millipede.Compile.LowerSubView
public import Millipede.Compile.LowerOccs

@[expose] public section

/-!
# The memory refinement of reference calls

A call with reference parameters, `callRef name req body args k`, passes each owned argument by
copying it into the callee's region, and each `&p` or `&mut p` argument as the address of `p`, or
as the addresses of `p`'s two fields when the callee's convention takes a pair as two addresses. The
callee reads and writes its caller's storage directly and hands back its `&mut` parameters in
place, so nothing is copied back after the return. The caller's memory then already represents
the sequential write-backs that the value semantics performs through the arguments' lenses.

This is sound because the borrow checker separates the arguments. In the callee's layout, the
storage of a `&mut` parameter overlaps no other parameter's storage. Two places of one variable
with non-overlapping paths are disjoint, places of different variables are disjoint because the
root of the `&mut` place is writable, and the other place avoids its own root's hole. After the
call, the bytes of each `&mut` place represent the handed-back component. The later argument
places are evaluated at the call, because their index atoms read no earlier `&mut` argument's
root, and their obligations still hold after the earlier write-backs.

See doc/design/memory.md.
-/

namespace Millipede.Flat

/-! ## Environments that agree outside one variable -/

theorem _root_.Millipede.Place.get_eqExcept {varTypes : List Ty} {k : Nat} {path : List Sel} {t : Ty} (q : Place varTypes t)
    (hr : q.root ≠ k) (hq : q.IdxAvoids k ⟨true, path⟩) {env env' : Env varTypes} (he : EqExcept k env env') :
    q.get env = q.get env' := by
  induction q with
  | var m => exact he m hr
  | field q l ih => simp only [Place.get]; rw [ih hr hq]
  | index q i ih => simp only [Place.get]; rw [ih hr hq.1, i.denote_eqExcept hq.2 he]
  | slot q i ih => simp only [Place.get]; rw [ih hr hq.1, i.denote_eqExcept hq.2 he]
  | range q lo len ih =>
    simp only [Place.get]; rw [ih hr hq.1, lo.denote_eqExcept hq.2.1 he, len.denote_eqExcept hq.2.2 he]
  | pair2 q i j ih =>
    simp only [Place.get]; rw [ih hr hq.1, i.denote_eqExcept hq.2.1 he, j.denote_eqExcept hq.2.2 he]
  | rangeS m lo len =>
    simp only [Place.get]; rw [he m hr, lo.denote_eqExcept hq.1 he, len.denote_eqExcept hq.2 he]
  | pair2S m i j =>
    simp only [Place.get]; rw [he m hr, i.denote_eqExcept hq.1 he, j.denote_eqExcept hq.2 he]

/-- The obligations of a place survive a change of another variable, or of its own root when the
place has no `Slots` cell, because its obligations are then index bounds only. -/
theorem _root_.Millipede.Place.ok_eqExcept {varTypes : List Ty} {k : Nat} {path : List Sel} {t : Ty} (q : Place varTypes t)
    (hr : q.root ≠ k ∨ q.noSlot = true) (hq : q.IdxAvoids k ⟨true, path⟩) {env env' : Env varTypes}
    (he : EqExcept k env env') (hok : q.ok env) : q.ok env' := by
  induction q with
  | var m => trivial
  | field q l ih => exact ih hr hq hok
  | index q i ih =>
    exact ⟨ih hr hq.1 hok.1, by rw [← i.denote_eqExcept hq.2 he]; exact hok.2⟩
  | slot q i ih =>
    rcases hr with hr | hr
    · refine ⟨ih (Or.inl hr) hq.1 hok.1, ?_⟩
      rw [← i.denote_eqExcept hq.2 he, ← q.get_eqExcept hr hq.1 he]; exact hok.2
    · simp [Place.noSlot] at hr
  | range q lo len ih =>
    exact ⟨ih hr hq.1 hok.1, by
      rw [← lo.denote_eqExcept hq.2.1 he, ← len.denote_eqExcept hq.2.2 he]; exact hok.2⟩
  | pair2 q i j ih =>
    refine ⟨ih hr hq.1 hok.1, ?_⟩
    rw [← i.denote_eqExcept hq.2.1 he, ← j.denote_eqExcept hq.2.2 he]; exact hok.2
  | rangeS m lo len =>
    have hr : m.idx ≠ k := hr.resolve_right (by simp [Place.noSlot])
    simp only [Place.ok] at hok ⊢
    rw [← he m hr, ← lo.denote_eqExcept hq.1 he, ← len.denote_eqExcept hq.2 he]; exact hok
  | pair2S m i j =>
    have hr : m.idx ≠ k := hr.resolve_right (by simp [Place.noSlot])
    simp only [Place.ok] at hok ⊢
    rw [← he m hr, ← i.denote_eqExcept hq.1 he, ← j.denote_eqExcept hq.2 he]; exact hok

theorem _root_.Millipede.Place.set_eqExcept {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (env : Env varTypes) (v : t.carrier) :
    EqExcept p.root env (p.set env v) :=
  fun m hm => (Place.get_set_ne p env v m hm).symm

/-! ## Two argument places -/

theorem _root_.Millipede.Place.rootTy_eq {varTypes : List Ty} {t t' : Ty} (p : Place varTypes t) (q : Place varTypes t')
    (h : p.root = q.root) : p.rootTy = q.rootTy :=
  Mem.ty_eq p.rootMem q.rootMem (by simpa using h)

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}

/-- A place the borrow checker lets a term use avoids its root's hole. -/
theorem place_avoids_hole {t : Ty} (hl : Lay bp n varTypes locs S W) (q : Place varTypes t) {env : Env varTypes} {h : Heap}
    (henv : MEnvRel h bp env locs S) (hc : q.contig = true) (hL : q.Lawful) (hok : q.ok env)
    (hnh : q.NH S) (hpv : q.ExtOk S) {x : Nat}
    (hx : InR (placeA q S env) t.size x) : ¬ (S.getD q.root default).inHole x := by
  intro hh
  unfold SI.inHole at hh
  split at hh
  · exact hh
  · rename_i H hH
    obtain ⟨-, -, hat, -⟩ := place_at q hc hL hok henv hl hpv
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < t.size ∧ x = placeA q S env + k :=
      ⟨x - placeA q S env, by unfold InR at hx; omega, by unfold InR at hx; omega⟩
    rw [hat k hk] at hh
    exact ((hl.root q).2.2.2 H hH).2 q env rfl hc hL hok (hnh.2 H hH) k hk hh

/-- Two places that the borrow checker separates, one of whose roots is writable, have no byte in
common. Places with the same root are separated when their paths do not overlap. -/
theorem place_disj {t t' : Ty} (hl : Lay bp n varTypes locs S W) (p : Place varTypes t) (q : Place varTypes t')
    {env : Env varTypes} (hc : p.contig = true) (hc' : q.contig = true) (hL : p.Lawful) (hL' : q.Lawful)
    (hok : p.ok env) (hok' : q.ok env) (hnh : p.NH S) (hnh' : q.NH S) {h : Heap}
    (henv : MEnvRel h bp env locs S) (hpv : p.ExtOk S) (hpv' : q.ExtOk S)
    (hsame : p.root = q.root → Sel.overlap p.path q.path = false)
    (hw : p.root ≠ q.root → W.getD p.root false = true ∨ W.getD q.root false = true) :
    ∀ x, InR (placeA p S env) t.size x → ¬ InR (placeA q S env) t'.size x := by
  intro x hxp hxq
  by_cases hr : p.root = q.root
  · have := Place.disj_of_overlap p q env env (Place.rootTy_eq p q hr) hc hc' hL hL' hok hok'
      (hsame hr)
    obtain ⟨-, -, hat, -⟩ := place_at p hc hL hok henv hl hpv
    obtain ⟨-, -, hat', -⟩ := place_at q hc' hL' hok' henv hl hpv'
    have hpl := p.off_le env hc hL hok
    have hql := q.off_le env hc' hL' hok'
    rw [← Place.rootTy_eq p q hr] at hql
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < t.size ∧ x = placeA p S env + k :=
      ⟨x - placeA p S env, by unfold InR at hxp; omega, by unfold InR at hxp; omega⟩
    obtain ⟨k', hk', e⟩ : ∃ k', k' < t'.size ∧ placeA p S env + k = placeA q S env + k' :=
      ⟨placeA p S env + k - placeA q S env, by unfold InR at hxq; omega, by unfold InR at hxq; omega⟩
    rw [hat k hk, hat' k' hk', ← hr] at e
    have := SI.at_inj (hl.root p).ok (by omega) (by omega) e
    unfold Disj at *; omega
  · have hpr := hl.pair p.rootMem q.rootMem (by simpa using hr)
    simp only [Place.rootMem_idx] at hpr
    have hxp' := place_in p hc hL hok henv hl hpv hxp
    have hxq' := place_in q hc' hL' hok' henv hl hpv' hxq
    rcases hw hr with hw | hw
    · exact place_avoids_hole hl q henv hc' hL' hok' hnh' hpv' hxq (hpr.2.2.2.1 hw x hxp' hxq')
    · exact place_avoids_hole hl p henv hc hL hok hnh hpv hxp (hpr.2.2.2.2 hw x hxq' hxp')

end

/-! ## Argument places

A `&` or `&mut` argument is a contiguous place, passed as its address, or a slice
`q[lo..lo+len]` of a contiguous place, passed as the address of element `lo` and the length. The
callee's parameter for it is described by `Place.argSI`, which records the address and, for a
slice, the extent `len · size` of the viewed run of elements. Every fact the call needs about an
argument place is reduced to its base, a contiguous place whose storage contains the argument's,
which is the place itself or the sliced array. -/

/-- What is known at run time about the callee's parameter for a reference argument place. It is
the place's address, for a slice the address of element `lo` with the extent `len · size`, and for
the pair `q[i], q[j]` the two elements. -/
def _root_.Millipede.Place.argSI {varTypes : List Ty} (S : List SI) (env : Env varTypes) : {t : Ty} → Place varTypes t → SI
  | _, .range (t := T) q lo len =>
    ⟨placeA q S env + (lo.denote env).toNat * T.size, none, some ((len.denote env).toNat * T.size), none⟩
  | _, .pair2 (t := T) (dflt := _) q i j =>
    pairSI T (placeA q S env + (i.denote env).toNat * T.size) (placeA q S env + (j.denote env).toNat * T.size)
  | _, .rangeS (t := T) m lo len =>
    ⟨(S.getD m.idx default).A + (lo.denote env).toNat * T.size, none,
      some ((len.denote env).toNat * T.size), none⟩
  | _, .pair2S (t := T) (dflt := _) m i j =>
    pairSI T ((S.getD m.idx default).A + (i.denote env).toNat * T.size)
      ((S.getD m.idx default).A + (j.denote env).toNat * T.size)
  | _, .var m => ⟨placeA (.var m) S env, none, (S.getD m.idx default).ext, none⟩
  | _, p => ⟨placeA p S env, none, none, none⟩

/-- The place is a sub-slice or a pair of cells of a view or `Slots` variable, so its storage is
part of the variable's and is reached from the variable's address. -/
def _root_.Millipede.Place.onView {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .rangeS _ _ _ => true
  | _, .pair2S (dflt := _) _ _ _ => true
  | _, _ => false

theorem _root_.Millipede.Place.path_onView {varTypes : List Ty} {t : Ty} (p : Place varTypes t)
    (h : p.onView = true) : p.path = [.dyn] := by
  cases p <;> first | rfl | simp [Place.onView] at h

/-- A usable reference argument place is contiguous, a slice of a contiguous place, or the pair of
two elements of one. It is lawful, its obligations hold, the borrow checker lets the call use it,
and its root is in memory, because a reference argument takes the root's address. -/
def _root_.Millipede.Place.ArgGood {varTypes : List Ty} {t : Ty} (locs : List Loc) (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : Prop :=
  p.refOk = true ∧ p.Lawful ∧ p.ok env ∧ p.NH S ∧ (locs.getD p.root default).isSlot = false

theorem _root_.Millipede.Place.argSI_hole {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : (p.argSI S env).hole = none := by
  cases p <;> rfl

theorem _root_.Millipede.Place.argSI_snd {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) (hp : p.isPair2 = false) : (p.argSI S env).snd = none := by
  cases p <;> first | rfl | simp [Place.isPair2] at hp

theorem _root_.Millipede.Place.argSI_contig {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) (hc : p.contig = true) (hpv : p.ExtOk S) :
    p.argSI S env = ⟨placeA p S env, none, none, none⟩ := by
  cases p <;> first | rfl | simp [Place.contig] at hc
  rename_i m
  rcases hpv with h | h
  · simp only [Place.argSI]; rw [show (S.getD m.idx default).ext = none from h]
  · simp [Place.isVarAt, Place.root] at h

theorem _root_.Millipede.Place.argSI_A {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) (hc : p.contig = true) : (p.argSI S env).A = placeA p S env := by
  cases p <;> first | rfl | simp [Place.contig] at hc

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {env : Env varTypes}
  {h : Heap}

/-- The base of an argument place is a contiguous place with the same root, obligations and
borrow-checker facts, whose storage contains the argument's storage and whose path is separated
from every path that the argument's is separated from. -/
theorem _root_.Millipede.Place.arg_base (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false) :
    ∃ (t' : Ty) (b : Place varTypes t'), b.contig = true ∧ b.Lawful ∧ b.ok env ∧ b.NH S ∧ b.ExtOk S ∧
      b.root = p.root ∧
      (∀ π, Sel.overlap π p.path = false → Sel.overlap π b.path = false) ∧
      (∀ π, Sel.overlap p.path π = false → Sel.overlap b.path π = false) ∧
      (∀ x, (p.argSI S env).In t x → InR (placeA b S env) t'.size x) ∧
      (p.argSI S env).Below t (placeA b S env + t'.size) := by
  obtain ⟨hb, hL, hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    have h1 : ((lo.denote env).toNat + (len.denote env).toNat) * T.size ≤ N * T.size :=
      Nat.mul_le_mul_right _ hok.2
    have h2 : (Place.argSI S env (.range q lo len)).sz (Ty.view T N) ≤
        (len.denote env).toNat * T.size := Nat.min_le_left _ _
    have h3 : (Ty.arr T N).size = N * T.size := rfl
    rw [Nat.add_mul] at h1
    refine ⟨_, q, hb, hL, hok.1, hnh.range, extOk_parent_arr q henv hl, rfl,
      fun π h => Sel.overlap_append_dyn_right π q.path h, fun π h => Sel.overlap_append_dyn q.path π h,
      fun x hx => ?_, ?_⟩
    · rw [SI.In_none rfl] at hx
      rw [h3]; simp only [Place.argSI, InR] at h2 hx ⊢; omega
    · simp only [SI.Below, Place.argSI] at h2 ⊢; rw [h3]; omega
  | @pair2 T N _ q i j =>
    obtain ⟨hokq, hi, hj, -⟩ := hok
    have hbi := elem_bound (sz := T.size) hi
    have hbj := elem_bound (sz := T.size) hj
    have h3 : (Ty.arr T N).size = N * T.size := rfl
    refine ⟨_, q, hb, hL, hokq, ⟨hnh.1.1, fun H hH => Sel.overlap_append_dyn_right _ _ (hnh.2 H hH)⟩,
      extOk_parent_arr q henv hl, rfl,
      fun π h => Sel.overlap_append_dyn_right π q.path h, fun π h => Sel.overlap_append_dyn q.path π h,
      fun x hx => ?_, ?_⟩
    · rw [h3]; simp only [Place.argSI] at hx
      rcases pairSI_In.1 hx with hx | hx <;> unfold InR at hx ⊢ <;> omega
    · simp only [Place.argSI]; rw [h3]; exact pairSI_Below (by omega) (by omega)
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.onView] at hov
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    refine ⟨_, _, hb, hL, hok, hnh, hpv, rfl, fun _ h => h, fun _ h => h, fun x hx => ?_, ?_⟩
    · rw [Place.argSI_contig _ _ _ hb hpv, SI.In_mk, SI.sz_mk_none] at hx; exact hx
    · rw [Place.argSI_contig _ _ _ hb hpv]; simp [SI.Below]

/-- An argument's storage, read in memory, lies within the watermark and represents the argument's
value, which is the view for a slice and the two elements for a pair. -/
theorem _root_.Millipede.Place.arg_get (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false) :
    (p.argSI S env).Below t (bp + n) ∧ VarRel h t (p.get env) (p.argSI S env) := by
  obtain ⟨t', b, hc, hL, hok, hnh, hbv, hrb, -, -, -, hbel⟩ := p.arg_base henv hl hg hpv hov
  obtain ⟨hb, hL', hok', hnh', hns⟩ := hg
  have hgb := place_get b hc hL hok henv hl hnh.2 hbv (by rw [hrb]; exact hns)
  refine ⟨hbel.mono hgb.1, ?_⟩
  cases p with
  | range q lo len =>
    have hg' := place_get q hb hL' hok'.1 henv hl hnh'.range.2 (extOk_parent_arr q henv hl) hns
    have hfit := hok'.2
    refine VarRel.of_exact' ?_ ?_ rfl
    · exact vview_repr _ hg'.2 hfit
    · intro e he; cases he
      exact viewOK_of_slots (by omega) (vview_cells _ _ _ hfit)
  | pair2 q i j =>
    exact (pair2_at (W := W) hl henv q i j hb hL' hok' hnh' hns).varRel (fun _ _ => rfl)
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.onView] at hov
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_contig _ _ _ hb hpv]
    exact VarRel.of_exact (place_get _ hb hL' hok' henv hl hnh'.2 hpv hns).2

/-- An argument's storage lies inside its root's storage. -/
theorem _root_.Millipede.Place.arg_in (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false)
    {x : Nat} (hx : (p.argSI S env).In t x) : (S.getD p.root default).In p.rootTy x := by
  obtain ⟨t', b, hc, hL, hok, -, hbv, hr, -, -, hin, -⟩ := p.arg_base henv hl hg hpv hov
  have := place_in b hc hL hok henv hl hbv (hin x hx)
  rw [hr, Place.rootTy_eq b p hr] at this; exact this

/-- An argument's storage avoids its root's hole. -/
theorem _root_.Millipede.Place.arg_avoids_hole (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false)
    {x : Nat} (hx : (p.argSI S env).In t x) : ¬ (S.getD p.root default).inHole x := by
  obtain ⟨t', b, hc, hL, hok, hnh, hbv, hr, -, -, hin, -⟩ := p.arg_base henv hl hg hpv hov
  rw [← hr]
  exact place_avoids_hole hl b henv hc hL hok hnh hbv (hin x hx)

/-- Two argument places that the borrow checker separates, one of whose roots is writable, have no
byte in common. -/
theorem arg_disj (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t t' : Ty} (p : Place varTypes t)
    (q : Place varTypes t') (hg : p.ArgGood locs S env) (hg' : q.ArgGood locs S env) (hpv : p.ExtOk S)
    (hpv' : q.ExtOk S) (hov : p.onView = false) (hov' : q.onView = false)
    (hsame : p.root = q.root → Sel.overlap p.path q.path = false)
    (hw : p.root ≠ q.root → W.getD p.root false = true ∨ W.getD q.root false = true) :
    ∀ x, (p.argSI S env).In t x → ¬ (q.argSI S env).In t' x := by
  obtain ⟨_, b, hc, hL, hok, hnh, hbv, hr, -, hpr, hin, -⟩ := p.arg_base henv hl hg hpv hov
  obtain ⟨_, b', hc', hL', hok', hnh', hbv', hr', hpl', -, hin2, -⟩ := q.arg_base henv hl hg' hpv' hov'
  intro x hx hx'
  refine place_disj hl b b' hc hc' hL hL' hok hok' hnh hnh' henv hbv hbv'
    (fun e => hpl' _ (hpr _ (hsame (by rw [← hr, ← hr', e])))) (fun e => by
      rw [hr, hr']; exact hw fun e' => e (by rw [hr, hr', e'])) x (hin x hx) (hin2 x hx')

/-! ### A sub-slice or a pair of cells of a view variable as an argument

The storage of such an argument is part of the variable's, which has no hole. The variable's path
`[dyn]` overlaps every path, so the borrow checker lets the call use it only while nothing of the
variable is lent. -/

theorem _root_.Millipede.Place.onView_hole {t : Ty} (p : Place varTypes t) (hov : p.onView = true)
    (hg : p.ArgGood locs S env) : (S.getD p.root default).hole = none :=
  hole_none_of_dyn (p.path_onView hov) hg.2.2.2.1.2

/-- A view place argument's storage lies inside its root's storage and below the watermark, and
represents its value. -/
theorem _root_.Millipede.Place.view_arg (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hov : p.onView = true) (hg : p.ArgGood locs S env) :
    (∀ x, (p.argSI S env).In t x → (S.getD p.root default).In p.rootTy x) ∧
      (p.argSI S env).Below t (bp + n) ∧ VarRel h t (p.get env) (p.argSI S env) := by
  have hH := p.onView_hole hov hg
  obtain ⟨-, -, hok, -, -⟩ := hg
  cases p with
  | @rangeS T N m lo len =>
    obtain ⟨hle, hb, hhold, hrep, hvok⟩ := rangeS_facts hl henv m lo len hok hH
    have hsz := sz_view (A := (S.getD m.idx default).A + (lo.denote env).toNat * T.size) (T := T) hle
    refine ⟨fun x hx => hhold.In ?_, ?_, VarRel.of_exact' hrep (fun e he => by cases he; exact hvok) rfl⟩
    · simp only [Place.argSI] at hx; rw [SI.In_mk, hsz] at hx; exact hx
    · simp only [Place.argSI, SI.Below]; rw [hsz]; exact hb
  | @pair2S T N _ m i j =>
    obtain ⟨-, hbi, hbj, hhi, hhj, hgi, hgj⟩ := pair2S_facts hl henv m i j hok hH
    refine ⟨fun x hx => ?_, pairSI_Below hbi hbj, pair_varRel hgi hgj⟩
    simp only [Place.argSI] at hx
    rcases pairSI_In.1 hx with hx | hx
    · exact hhi.In hx
    · exact hhj.In hx
  | _ => simp [Place.onView] at hov

/-! ### A whole variable as an argument

A `&` argument may be a whole variable, including a slice view passed on whole as its address,
for which the callee's parameter has the same extent. Its storage is the variable's, which has no
hole because the borrow checker forbids it. The primed lemmas below hold for every usable argument
place that is either a whole variable other than a pair reference, or reaches no view as a
whole. -/

theorem _root_.Millipede.Place.var_hole {t : Ty} {m : Mem t varTypes} (hg : (Place.var m).ArgGood locs S env) :
    (S.getD m.idx default).hole = none := by
  cases hH : (S.getD m.idx default).hole with
  | none => rfl
  | some H =>
    have := hg.2.2.2.1.2 H hH
    simp [Place.path, Sel.overlap_nil_right] at this

theorem _root_.Millipede.Place.var_argSI {t : Ty} {m : Mem t varTypes} (hH : (S.getD m.idx default).hole = none)
    (hs : (S.getD m.idx default).snd = none) :
    (Place.var m).argSI S env = S.getD m.idx default := by
  cases e : S.getD m.idx default
  simp_all [Place.argSI, placeA]

theorem _root_.Millipede.Place.arg_get' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) :
    (p.argSI S env).Below t (bp + n) ∧ VarRel h t (p.get env) (p.argSI S env) := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have hs : (S.getD m.idx default).snd = none := hnp hv
    rw [Place.var_argSI (Place.var_hole hg) hs]
    exact ⟨(hl.var m).below, (henv.get m hg.2.2.2.2).1⟩
  · cases hov : p.onView
    · exact p.arg_get hl henv hg (Or.inr (by simpa using hv)) hov
    · exact (p.view_arg hl henv hov hg).2

theorem _root_.Millipede.Place.arg_in' (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) {x : Nat}
    (hx : (p.argSI S env).In t x) : (S.getD p.root default).In p.rootTy x := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have hs : (S.getD m.idx default).snd = none := hnp hv
    rw [Place.var_argSI (Place.var_hole hg) hs] at hx
    exact hx
  · cases hov : p.onView
    · exact p.arg_in henv hl hg (Or.inr (by simpa using hv)) hov hx
    · exact (p.view_arg hl henv hov hg).1 x hx

theorem _root_.Millipede.Place.arg_avoids_hole' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) {x : Nat}
    (hx : (p.argSI S env).In t x) : ¬ (S.getD p.root default).inHole x := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    intro hh
    have := Place.var_hole hg
    unfold SI.inHole at hh
    simp only [Place.root] at hh
    rw [this] at hh; exact hh
  · cases hov : p.onView
    · exact p.arg_avoids_hole hl henv hg (Or.inr (by simpa using hv)) hov hx
    · intro hh; unfold SI.inHole at hh; rw [p.onView_hole hov hg] at hh; exact hh

/-- `arg_disj` for every usable argument place except a pair reference passed whole. -/
theorem arg_disj' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t t' : Ty} (p : Place varTypes t)
    (q : Place varTypes t') (hg : p.ArgGood locs S env) (hg' : q.ArgGood locs S env) (hnp : p.NotPair S)
    (hnp' : q.NotPair S) (hsame : p.root = q.root → Sel.overlap p.path q.path = false)
    (hw : p.root ≠ q.root → W.getD p.root false = true ∨ W.getD q.root false = true) :
    ∀ x, (p.argSI S env).In t x → ¬ (q.argSI S env).In t' x := by
  intro x hx hx'
  by_cases hr : p.root = q.root
  · by_cases hv : p.isVarAt p.root = true
    · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
      simp [Place.path, Sel.overlap] at hsame; exact hsame hr
    by_cases hv' : q.isVarAt q.root = true
    · obtain ⟨m, rfl⟩ := q.eq_var_of_isVarAt hv'
      simp [Place.path, Sel.overlap_nil_right] at hsame; exact hsame hr
    cases hov : p.onView
    · cases hov' : q.onView
      · exact arg_disj hl henv p q hg hg' (Or.inr (by simpa using hv)) (Or.inr (by simpa using hv'))
          hov hov' hsame (fun e => absurd hr e) x hx hx'
      · have := hsame hr; rw [q.path_onView hov', Sel.overlap_dyn_right] at this; cases this
    · have := hsame hr; rw [p.path_onView hov, Sel.overlap_dyn_left] at this; cases this
  · have hpr := hl.pair p.rootMem q.rootMem (by simpa using hr)
    simp only [Place.rootMem_idx] at hpr
    have h1 := p.arg_in' henv hl hg hnp hx
    have h2 := q.arg_in' henv hl hg' hnp' hx'
    rcases hw hr with hw | hw
    · exact q.arg_avoids_hole' hl henv hg' hx' (hpr.2.2.2.1 hw x h1 h2)
    · exact p.arg_avoids_hole' hl henv hg hx (hpr.2.2.2.2 hw x h2 h1)

/-- The address of a place does not change when another variable does, or its own root along a
path its index atoms avoid. -/
theorem _root_.Millipede.Place.placeA_eqExcept {k : Nat} {path : List Sel} {t : Ty} (q : Place varTypes t)
    (hq : q.IdxAvoids k ⟨true, path⟩) {env' : Env varTypes} (he : EqExcept k env env') :
    placeA q S env = placeA q S env' := by
  induction q with
  | var m => rfl
  | field q l ih => simp only [placeA]; rw [ih hq]
  | index q i ih => simp only [placeA]; rw [ih hq.1, i.denote_eqExcept hq.2 he]
  | slot q i ih => simp only [placeA]; rw [ih hq.1, i.denote_eqExcept hq.2 he]
  | range q lo len ih => rfl
  | pair2 q i j ih => rfl
  | rangeS => rfl
  | pair2S => rfl

/-- The argument's knowledge does not change when another variable does, or its own root along a
path its index atoms avoid. -/
theorem _root_.Millipede.Place.argSI_eqExcept {k : Nat} {path : List Sel} {t : Ty} (p : Place varTypes t)
    (hq : p.IdxAvoids k ⟨true, path⟩) {env' : Env varTypes} (he : EqExcept k env env') :
    p.argSI S env = p.argSI S env' := by
  cases p with
  | range q lo len =>
    simp only [Place.argSI]
    rw [q.placeA_eqExcept hq.1 he, lo.denote_eqExcept hq.2.1 he, len.denote_eqExcept hq.2.2 he]
  | pair2 q i j =>
    simp only [Place.argSI]
    rw [q.placeA_eqExcept hq.1 he, i.denote_eqExcept hq.2.1 he, j.denote_eqExcept hq.2.2 he]
  | rangeS m lo len =>
    simp only [Place.argSI]; rw [lo.denote_eqExcept hq.1 he, len.denote_eqExcept hq.2 he]
  | pair2S m i j =>
    simp only [Place.argSI]; rw [i.denote_eqExcept hq.1 he, j.denote_eqExcept hq.2 he]
  | _ => simp only [Place.argSI]; rw [Place.placeA_eqExcept _ hq he]

/-- Writing an argument place back. When the argument's storage holds a prefix of bytes
representing `v` and the memory is unchanged elsewhere below the watermark, the memory represents
the environment in which the place holds `v`. For a slice, the cells `0 … len-1` of `v` must be
full, which is the write-back condition `Place.backOk`. -/
theorem _root_.Millipede.Place.arg_set (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    (hbn : bp + n ≤ UInt64.size) {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S)
    (hW : W.getD p.root false = true) (h' : Heap) (v : t.carrier) (hfull : p.backOk env v)
    (hout : ∀ a, a < bp + n → ¬ (p.argSI S env).In t a → h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (V : List UInt8) (hV : Data.reprBytes v V)
    (hVm : slice V 0 ((p.argSI S env).sz t) = rdS h' (p.argSI S env) ((p.argSI S env).sz t)) :
    MEnvRel h' bp (p.set env v) locs S := by
  obtain ⟨hb, hL, hok, hnh, hns⟩ := hg
  cases p with
  | @range T N q lo len =>
    rw [rdS_none rfl] at hVm
    simp only [SI.In_none (Place.argSI_snd S env (.range q lo len) rfl)] at hout
    have hpq := extOk_parent_arr q henv hl
    have hg' := place_get q hb hL hok.1 henv hl hnh.range.2 hpq hns
    have hfit := hok.2
    have h1 : ((lo.denote env).toNat + (len.denote env).toNat) * T.size ≤ N * T.size :=
      Nat.mul_le_mul_right _ hfit
    rw [Nat.add_mul] at h1
    have h3 : (Ty.arr T N).size = N * T.size := rfl
    rw [h3] at hg'
    have hle : (len.denote env).toNat ≤ N := Nat.le_trans (Nat.le_add_left _ _) hfit
    have hsz : (Place.argSI S env (.range q lo len)).sz (Ty.view T N) =
        (len.denote env).toNat * T.size := sz_view hle
    rw [hsz] at hout hVm
    have hA : (Place.argSI S env (.range q lo len)).A =
        placeA q S env + (lo.denote env).toNat * T.size := rfl
    rw [hA] at hout hVm
    have hrep := vunview_repr (q.get env) v (h := h) (m := h') hfit hg'.2 hfull V hV hVm
      (fun i hi hn => hout _ (by omega) (fun hin => hn (by unfold InR at hin ⊢; omega)))
    exact place_set q hb hL hok.1 henv hl hW hbn hpq hns h' _
      (fun a ha hn => hout a ha fun hin => hn (by rw [h3]; unfold InR at hin ⊢; omega)) hrep
  | @pair2 T N _ q i j =>
    simp only [Place.argSI] at hout hVm
    obtain ⟨hv1, hv2⟩ := pair_back_repr v V hV hVm
    exact place_set_pair2 q i j hb hL hok henv hl hW hns hbn h' v
      (fun a ha h1 h2 => hout a ha fun hin => by
        rcases pairSI_In.1 hin with h | h
        · exact h1 h
        · exact h2 h) hv1 hv2
  | @rangeS T N m lo len =>
    have hH := hole_none_of_dyn (p := Place.rangeS m lo len) rfl hnh.2
    have hle : (len.denote env).toNat ≤ N := by have := hok.1; omega
    have hsz : (Place.argSI S env (.rangeS m lo len)).sz (Ty.view T N) =
        (len.denote env).toNat * T.size := sz_view hle
    rw [rdS_none rfl, hsz] at hVm
    simp only [SI.In_none (Place.argSI_snd S env (.rangeS m lo len) rfl), hsz] at hout
    exact rangeS_set_rel hl henv hbn m lo len hok hH hW h' v hfull V hV hVm hout
  | @pair2S T N _ m i j =>
    have hH := hole_none_of_dyn (p := Place.pair2S m i j) rfl hnh.2
    simp only [Place.argSI] at hout hVm
    obtain ⟨hv1, hv2⟩ := pair_back_repr v V hV hVm
    exact pair2S_set_rel hl henv hbn m i j hok hH hW h' v
      (fun a ha h1 h2 => hout a ha fun hin => by
        rcases pairSI_In.1 hin with h | h
        · exact h1 h
        · exact h2 h) hv1 hv2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_contig _ _ _ hb hpv] at hout hVm
    simp only [SI.sz_mk_none, SI.In_mk] at hout hVm
    rw [rdS_none rfl, slice_full V _ (Data.reprBytes_length hV)] at hVm
    exact place_set _ hb hL hok henv hl hW hbn hpv hns h' v hout (hVm ▸ hV)

/-- `arg_set` for every usable argument place. A variable passed on whole, which is a view, gets the
handed-back value, which must be a view of the same extent. -/
theorem _root_.Millipede.Place.arg_set' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    (hbn : bp + n ≤ UInt64.size) {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env)
    (hnp : p.NotPair S)
    (hW : W.getD p.root false = true) (h' : Heap) (v : t.carrier) (hfull : p.backOk env v)
    (hview : p.isVarAt p.root = true → ∀ e, (p.argSI S env).ext = some e → ViewOK t v e)
    (hout : ∀ a, a < bp + n → ¬ (p.argSI S env).In t a → h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (V : List UInt8) (hV : Data.reprBytes v V)
    (hVm : slice V 0 ((p.argSI S env).sz t) = rdS h' (p.argSI S env) ((p.argSI S env).sz t)) :
    MEnvRel h' bp (p.set env v) locs S := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have hH : (S.getD m.idx default).hole = none := (hl.var m).2.2.1 hW
    have hs : (S.getD m.idx default).snd = none := hnp hv
    rw [Place.var_argSI hH hs] at hout hVm hview
    rw [rdS_none hs] at hVm
    refine henv.set_var' m v hl hW hbn hout fun _ => ⟨V, hV, fun i hi _ => ?_, fun e he _ => hview hv e he⟩
    rw [SI.at_none hs, ← rd_getD h' _ _ i hi, ← hVm]
    have hVl := Data.reprBytes_length hV
    have : t.size = (Data.shape t.carrier).size := rfl
    have : i < V.length := by have := (S.getD m.idx default).sz_le t; omega
    generalize (S.getD m.idx default).sz t = z at hi ⊢; simp [slice, List.getD_eq_getElem?_getD, hi]
  · exact p.arg_set hl henv hbn hg (Or.inr (by simpa using hv)) hW h' v hfull hout V hV hVm

end

section
variable {run : RunSetting}

/-- Passing a slice of a contiguous base place `q`, an array or a view variable, stores the
address of element `lo` at `bp + d`. Only the slot changes. -/
theorem slicePass_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t' : Ty} (T : Ty) (q : Place varTypes t') (lo : Atom varTypes .usize)
    (d : Nat) (f : Frame) (h : Heap) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S)
    (hfe : FEnvRel f env locs S)
    (hc : q.contig = true) (hL : q.Lawful) (hnp : q.NotPair S) (hnq : q.IdxNH S)
    (hnlo : ∀ m, lo = .var m → (S.getD m.idx default).hole = none)
    (hdn : n ≤ d) (hU : bp + d + 8 ≤ UInt64.size) (hL8 : run.span.Covers bp (bp + d + 8))
    (hab : Above run.span.lo S):
    ∃ f' h', Runs run (.seq (.seq (placeAddr q locs) (elemAddr lo locs T.size))
        (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RA))) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) 8 a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (placeA q S env + (lo.denote env).toNat * T.size) := by
  obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) q hc hf henv hfe hl
    hnq hL hnp (by omega) (by omega) hab
  obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := elemAddr_runs (run := run) lo _ _
    (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnlo (by omega) (by omega) hab
  have hfb₂ : f₂ BP = UInt64.ofNat bp := hb₂.trans (hb₁.trans hf)
  have hst := store_ptr (run := run) (h := h) (n := d) hfb₂ ha₂ (by omega) (by omega)
  refine ⟨_, _, Runs.seq (Runs.seq hr₁ hr₂) hst, by rw [hb₂, hb₁], fun a ha hn => ?_,
    ptr_bytes h bp d _ (by omega)⟩
  unfold InR at hn
  exact wr_out (by simp; omega) ha (by simp; omega)

/-- Passing one reference argument computes the place's address, which for a slice is element
`lo`'s, and stores it at `bp + d`, with the second address of the pair `p[i], p[j]` at
`bp + d + 8`. Only the slot changes. -/
theorem argPass_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (p : Place varTypes t) (d : Nat) (f : Frame) (h : Heap)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (hdn : n ≤ d) (hU : bp + d + p.slotW ≤ UInt64.size)
    (hL : run.span.Covers bp (bp + d + p.slotW))  (hab : Above run.span.lo S):
    ∃ f' h', Runs run (.seq (placeAddr p locs) (refStore p locs d)) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) p.slotW a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (p.argSI S env).A ∧
      ∀ f' A2, (p.argSI S env).snd = some (f', A2) →
        decodeLE (rd h' (bp + d + 8) 8) = UInt64.ofNat A2 := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) hl T q lo
      d f h hf henv hfe hb hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnh.range.1 hnh.1.2.1
      hdn hU hL hab
    exact ⟨f', h', hr, hb', hout, hp1, fun _ _ e => by cases e⟩
  | @rangeS T N m lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) hl T (.var m)
      lo d f h hf henv hfe rfl trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) trivial
      hnh.1.1 hdn hU hL hab
    exact ⟨f', h', hr, hb', hout, hp1, fun _ _ e => by cases e⟩
  | @pair2 T N _ q i j =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hB₁⟩ := pairAddr_runs (run := run) hl T q i j f h hf henv
      hfe hb hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnh.1.1 hnh.1.2.1 hnh.1.2.2 (by omega)
        (by omega) hab
    obtain ⟨h', hr₂, hout, hp1, hp2⟩ := pairStore_runs (run := run) (d := d)
      (hb₁.trans hf) ha₁ hB₁ hU hL
    refine ⟨f₁, h', Runs.seq hr₁ hr₂, hb₁, hout, hp1, fun f'' A2 e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact hp2
  | @pair2S T N _ m i j =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hB₁⟩ := pairAddr_runs (run := run) hl T (.var m) i j f h
      hf henv hfe rfl trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) trivial hnh.1.1
      hnh.1.2 (by omega) (by omega) hab
    obtain ⟨h', hr₂, hout, hp1, hp2⟩ := pairStore_runs (run := run) (d := d)
      (hb₁.trans hf) ha₁ hB₁ hU hL
    refine ⟨f₁, h', Runs.seq hr₁ hr₂, hb₁, hout, hp1, fun f'' A2 e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact hp2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    have hs8 := Place.slotW_contig _ hb
    rw [refStore_contig _ locs d hb, Place.argSI_A _ _ _ hb, hs8]
    rw [hs8] at hU hL
    obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) _ hb hf henv hfe hl
      hnh.1 hL' hnp (by omega) (by omega) hab
    have hst := store_ptr (run := run) (h := h) (n := d) (hb₁.trans hf) ha₁
      (by omega) (by omega)
    refine ⟨_, _, Runs.seq hr₁ hst, hb₁, fun a ha hn => ?_, ptr_bytes h bp d _ (by omega),
      fun _ _ e => by rw [Place.argSI_snd _ _ _ rfl] at e; cases e⟩
    exact wr_out (by simp; omega) ha (by simp; unfold InR at hn; omega)

/-- The address code of a reference argument's place that is one address, for a slice that of
element `lo`, puts that address in `RA` and changes only `RA` and `RX`. -/
theorem argAddr_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (p : Place varTypes t) (f : Frame) (h : Heap)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hp2 : p.isPair2 = false)
    (hnL : run.span.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : Above run.span.lo S) :
    ∃ f', Runs run (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧
      f' RA = UInt64.ofNat (p.argSI S env).A ∧ ∀ x, x ≠ RA → x ≠ RX → f' x = f x := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) q hb hf henv hfe hl
      hnh.range.1 hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnL hnU hab
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.2.1 hnL hnU hab
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | @rangeS T N m lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) (.var m) rfl hf
      henv hfe hl trivial trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) hnL hnU hab
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.1 hnL hnU hab
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | pair2 => simp [Place.isPair2] at hp2
  | pair2S => simp [Place.isPair2] at hp2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_A _ _ _ hb]
    exact placeAddr_runs (run := run) _ hb hf henv hfe hl hnh.1 hL' hnp hnL hnU hab

end

/-! ## The calling convention

A callee's reference parameter is one address, or two when its convention flag `c` is set, which
`callConv` sets for a parameter of a pair type that the callee uses only through its fields. The
pair `p[i], p[j]` is passed in the second form only. A contiguous place passed as two addresses
gives its own address and that of its second field, so its storage is the place's, seen as a pair
reference whose second piece follows the first. -/

/-- The run-time knowledge of a callee's reference parameter in convention `c` for the argument
place `p`: the place's, or for a contiguous place passed as two addresses, the same storage as a
pair reference. -/
def _root_.Millipede.Place.argSIc {varTypes : List Ty} {t : Ty} (c : Bool) (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : SI :=
  if c && !p.isPair2 then
    ⟨(p.argSI S env).A, none, some t.size, some (t.size / 2, (p.argSI S env).A + t.size / 2)⟩
  else p.argSI S env

/-- The argument place suits the convention `c`: the pair `p[i], p[j]` is passed as two
addresses, and a contiguous place passed as two addresses has a pair type and no extent. -/
def _root_.Millipede.Place.ConvOk {varTypes : List Ty} {t : Ty} (c : Bool) (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : Prop :=
  (p.isPair2 = true → c = true) ∧
    (c = true → p.isPair2 = false → t.pairTy = true ∧ (p.argSI S env).ext = none)

theorem _root_.Millipede.Ty.pairTy_shape {t : Ty} (h : t.pairTy = true) :
    ∃ sh, t.data.shape = .prod [sh, sh] ∧ t.size = 2 * sh.size ∧ t.size / 2 = sh.size := by
  unfold Ty.pairTy at h
  split at h
  · rename_i a b hs
    obtain rfl := Shape.eqb_spec a b h
    have hz : t.size = 2 * a.size := by show t.data.shape.size = _; rw [hs]; exact (pairShape a).2
    exact ⟨a, hs, hz, by omega⟩
  · cases h

section
variable {varTypes : List Ty} {t : Ty} {c : Bool} {S : List SI} {env : Env varTypes} {p : Place varTypes t}

theorem _root_.Millipede.Place.argSIc_of_not (h : (c && !p.isPair2) = false) :
    p.argSIc c S env = p.argSI S env := by
  simp [Place.argSIc, h]

@[simp] theorem _root_.Millipede.Place.argSIc_hole : (p.argSIc c S env).hole = none := by
  unfold Place.argSIc; split
  · rfl
  · exact Place.argSI_hole S env p

@[simp] theorem _root_.Millipede.Place.argSIc_A : (p.argSIc c S env).A = (p.argSI S env).A := by
  unfold Place.argSIc; split <;> rfl

theorem _root_.Millipede.Place.argSIc_at (k : Nat) : (p.argSIc c S env).at k = (p.argSI S env).at k := by
  unfold Place.argSIc; split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [SI.at_none (Place.argSI_snd S env p h.2)]
    simp only [SI.at]; split <;> omega
  · rfl

theorem _root_.Millipede.Place.argSIc_sz (hc : p.ConvOk c S env) :
    (p.argSIc c S env).sz t = (p.argSI S env).sz t := by
  unfold Place.argSIc; split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [SI.sz, SI.lim, (hc.2 h.1 h.2).2]
  · rfl

theorem _root_.Millipede.Place.argSIc_In (hc : p.ConvOk c S env) {x : Nat} :
    (p.argSIc c S env).In t x ↔ (p.argSI S env).In t x := by
  simp only [SI.In, Place.argSIc_at, Place.argSIc_sz hc]

theorem _root_.Millipede.Place.argSIc_rdS (hc : p.ConvOk c S env) (m : Heap) :
    rdS m (p.argSIc c S env) ((p.argSIc c S env).sz t) = rdS m (p.argSI S env) ((p.argSI S env).sz t) := by
  rw [Place.argSIc_sz hc]
  generalize (p.argSI S env).sz t = z
  induction z with
  | zero => rfl
  | succ z ih => simp only [rdS, ih, Place.argSIc_at]

theorem _root_.Millipede.Place.argSIc_below (hc : p.ConvOk c S env) {bound : Nat}
    (h : (p.argSI S env).Below t bound) : (p.argSIc c S env).Below t bound := by
  unfold Place.argSIc; split
  · rename_i hh
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
    have hs := Place.argSI_snd S env p hh.2
    have he := (hc.2 hh.1 hh.2).2
    simp only [SI.Below, hs, SI.sz, SI.lim, he] at h
    simp only [SI.Below, SI.sz, SI.lim, Nat.min_self]; omega
  · exact h

theorem _root_.Millipede.Place.argSIc_varRel (hc : p.ConvOk c S env) {h : Heap} {v : t.carrier}
    (hv : VarRel h t v (p.argSI S env)) : VarRel h t v (p.argSIc c S env) := by
  obtain ⟨B, hB, hb, hx⟩ := hv
  refine ⟨B, hB, fun i hi _ => ?_, fun e he hs => ?_⟩
  · rw [Place.argSIc_at]; rw [Place.argSIc_sz hc] at hi
    exact hb i hi (by simp [SI.inHole, Place.argSI_hole])
  · unfold Place.argSIc at he hs; split at hs
    · cases hs
    · rename_i hn; simp only [hn] at he; exact hx e he hs

/-- A contiguous place passed as two addresses is a pair reference. -/
theorem _root_.Millipede.Place.argSIc_pair (hc : p.ConvOk c S env)
    (h : (c && !p.isPair2) = true) : PairSI t (p.argSIc c S env) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨sh, hsh, hz, h2⟩ := Ty.pairTy_shape (hc.2 h.1 h.2).1
  simp only [Place.argSIc, h.1, h.2, Bool.not_false, Bool.and_self, ↓reduceIte, h2]
  exact ⟨sh, _, hsh, rfl, rfl, Or.inl (Nat.le_refl _)⟩

end

section
variable {run : RunSetting}

/-- Passing one reference argument in the convention `c` stores one address at `bp + d`, or two
at `bp + d` and `bp + d + 8`, those of the pieces of the parameter's storage. Only the slot
changes. -/
theorem refArg_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (c : Bool) (p : Place varTypes t) (d : Nat) (f : Frame)
    (h : Heap) (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hc : p.ConvOk c S env)
    (hdn : n ≤ d) (hU : bp + d + refW c ≤ UInt64.size) (hL : run.span.Covers bp (bp + d + refW c))
    (hab : Above run.span.lo S):
    ∃ f' h', Runs run (refArg c p locs d) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) (refW c) a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      PtrOk h' bp (refLocC c d) (p.argSIc c S env) := by
  cases hcp : (c && !p.isPair2)
  · -- the place's own reference: one address, or two for the pair `p[i], p[j]`
    rw [Place.argSIc_of_not hcp]
    have hw : p.slotW = refW c := by
      cases hp : p.isPair2
      · have : p.slotW = 8 := by cases p <;> simp_all [Place.isPair2, Place.slotW]
        cases c <;> simp_all [refW]
      · have : p.slotW = 16 := by cases p <;> simp_all [Place.isPair2, Place.slotW]
        rw [hc.1 hp]; simpa [refW] using this
    obtain ⟨f', h', hr, hb, hout, hp1, hp2⟩ := argPass_runs (run := run) hl p d f h hf
      henv hfe hg hnp hdn (by omega) (by omega) hab
    refine ⟨f', h', by simpa [refArg, hcp] using hr, hb, by rw [← hw]; exact hout, ?_⟩
    cases c
    · exact hp1
    · exact ⟨hp1, hp2⟩
  · -- a contiguous place as two addresses: its own and that of its second field
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcp
    obtain ⟨rfl, hp2⟩ := hcp
    obtain ⟨hpt, -⟩ := hc.2 rfl hp2
    obtain ⟨sh, hsh, -, h2⟩ := Ty.pairTy_shape hpt
    obtain ⟨hb, hL', hok, hnh, -⟩ := hg
    have hct : p.contig = true := by
      cases p with
      | range => exact absurd hsh (slots_not_prod _ _ _)
      | rangeS => exact absurd hsh (slots_not_prod _ _ _)
      | pair2 => simp [Place.isPair2] at hp2
      | pair2S => simp [Place.isPair2] at hp2
      | _ => simpa [Place.refOk, Place.borrowOk] using hb
    simp only [refW, ↓reduceIte] at hU hL
    obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) _ hct hf henv hfe hl
      hnh.1 hL' hnp (by omega) (by omega) hab
    have hrun₂ := Runs.bin (run := run) .add RB (.slot RA)
      (.imm (UInt64.ofNat (t.size / 2))) f₁ h (by decide)
    have hfb : (f₁.set RB (BinOp.eval .add ((Operand.slot RA).eval f₁)
        ((Operand.imm (UInt64.ofNat (t.size / 2))).eval f₁))) BP = UInt64.ofNat bp := by
      rw [Frame.set_ne _ _ (by decide)]; exact hb₁.trans hf
    have hfa : (f₁.set RB (BinOp.eval .add ((Operand.slot RA).eval f₁)
        ((Operand.imm (UInt64.ofNat (t.size / 2))).eval f₁))) RA = UInt64.ofNat (placeA p S env) := by
      rw [Frame.set_ne _ _ (by decide)]; exact ha₁
    have hfr : (f₁.set RB (BinOp.eval .add ((Operand.slot RA).eval f₁)
        ((Operand.imm (UInt64.ofNat (t.size / 2))).eval f₁))) RB =
          UInt64.ofNat (placeA p S env + t.size / 2) := by
      simp only [Frame.set, ite_true, eval_slot, eval_imm, BinOp.eval, ha₁]
      exact ofNat_add_ofNat _ _
    obtain ⟨h', hr₃, hout, hp1, hp2'⟩ := pairStore_runs (run := run) (d := d) hfb hfa hfr
      hU hL
    refine ⟨_, h', by simpa [refArg, hp2] using Runs.seq hr₁ (Runs.seq hrun₂ hr₃),
      hfb.trans hf.symm, hout, ?_⟩
    simp only [refLocC, ↓reduceIte, PtrOk, Place.argSIc_A, Place.argSI_A _ _ _ hct]
    refine ⟨hp1, fun f' A2 e => ?_⟩
    simp only [Place.argSIc, hp2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at e
    rw [← e.2, Place.argSI_A _ _ _ hct]; exact hp2'

end

/-! ## The callee's parameters -/

/-- What is known at run time about a callee's parameters in its region at `bp'`, in the
convention `cs`. An owned parameter is at its slot, and a reference parameter is at its argument
place's storage, with the extent for a slice. -/
def _root_.Millipede.RArgs.semS {varTypes : List Ty} (bp' : Nat) (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → List SI
  | _, _, .nil, _, _ => []
  | _, _, .own (t := t) _ as, cs, o =>
    ⟨bp' + o, none, none, none⟩ :: as.semS bp' S env cs.tail (o + t.size)
  | _, _, .shr p as, cs, o =>
    p.argSIc (cs.headD false) S env :: as.semS bp' S env cs.tail (o + refW (cs.headD false))
  | _, _, .mut p as, cs, o =>
    p.argSIc (cs.headD false) S env :: as.semS bp' S env cs.tail (o + refW (cs.headD false))

/-- Every reference argument suits its parameter's convention in `cs`. -/
def _root_.Millipede.RArgs.ConvOk {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Prop
  | _, _, .nil, _ => True
  | _, _, .own _ as, cs => as.ConvOk S env cs.tail
  | _, _, .shr p as, cs => p.ConvOk (cs.headD false) S env ∧ as.ConvOk S env cs.tail
  | _, _, .mut p as, cs => p.ConvOk (cs.headD false) S env ∧ as.ConvOk S env cs.tail

/-- The arguments are usable when owned atoms read no variable with a hole and argument places are
usable. -/
def _root_.Millipede.RArgs.Good {varTypes : List Ty} (locs : List Loc) (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own a as => (∀ m, a = .var m → (S.getD m.idx default).hole = none) ∧ as.Good locs S env
  | _, _, .shr p as => p.ArgGood locs S env ∧ as.Good locs S env
  | _, _, .mut p as => p.ArgGood locs S env ∧ as.Good locs S env

/-- The arguments touch no slice view as a whole when owned atoms read no view and `&mut` argument
places reach only inside views. A `&` argument may still be a view as a whole. -/
def _root_.Millipede.RArgs.ExtOk {varTypes : List Ty} (S : List SI) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own a as => (∀ m, a = .var m → (S.getD m.idx default).ext = none) ∧ as.ExtOk S
  | _, _, .shr p as => p.NotPair S ∧ as.ExtOk S
  | _, _, .mut p as => p.NotPair S ∧ as.ExtOk S

/-- A whole variable passed on by reference is not a pair reference, because only a view, which
has a `Slots` type, may be passed on whole. -/
theorem _root_.Millipede.Place.notPair_of_vsafe {varTypes : List Ty} {t : Ty} {S : List SI} {P : Nat → Bool}
    {bp n : Nat} {locs : List Loc} {W : List Bool} (hl : Lay bp n varTypes locs S W) (hV : VS S P)
    (p : Place varTypes t)
    {b : Bool} (h : ∀ i, P i = true → (p.VSafe i || p.isVarAt i && t.isViewTy && b) = true) :
    p.NotPair S := by
  intro hv
  cases hs : (S.getD p.root default).snd with
  | none => rfl
  | some q =>
    exfalso
    obtain ⟨o, -, hp⟩ := (hl.root p).snd_some hs
    obtain ⟨sh, A2, hsh, -, he, -⟩ := hp
    have := h _ (hV _ (by rw [he]; nofun))
    rw [Place.VSafe, hv] at this
    simp only [Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and,
      Bool.and_eq_true] at this
    rw [p.rootTy_of_isVarAt hv] at hsh
    simp [Ty.isViewTy, hsh] at this

theorem _root_.Millipede.RArgs.extOk_of {varTypes : List Ty} {S : List SI} {P : Nat → Bool}
    {bp n : Nat} {locs : List Loc} {W : List Bool} (hl : Lay bp n varTypes locs S W)
    (hV : VS S P) {vok mok : Nat → Bool} : {ps os : List Ty} → (as : RArgs varTypes ps os) → (j : Nat) →
    (∀ i, P i = true → as.VSafe i vok mok j = true) → as.ExtOk S
  | _, _, .nil, _, _ => trivial
  | _, _, .own a as, j, h => ⟨hV.atom a fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1, RArgs.extOk_of hl hV as (j + 1) fun i hi => by
        have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2⟩
  | _, _, .shr p as, j, h => ⟨p.notPair_of_vsafe hl hV fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.1,
    RArgs.extOk_of hl hV as (j + 1) fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2⟩
  | _, _, .mut p as, j, h => ⟨p.notPair_of_vsafe hl hV fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.1,
    RArgs.extOk_of hl hV as (j + 1) fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2⟩

/-- No reference argument is rooted at a slot-resident variable. -/
theorem _root_.Millipede.RArgs.noAddr_root {varTypes : List Ty} {locs : List Loc} {ps os : List Ty}
    {as : RArgs varTypes ps os} (hna : ∀ i, (locs.getD i default).isSlot = true → as.noAddr i = true)
    {t : Ty} (p : Place varTypes t) (hp : as.noAddr p.root = true → False) :
    (locs.getD p.root default).isSlot = false := by
  cases hs : (locs.getD p.root default).isSlot
  · rfl
  · exact (hp (hna _ hs)).elim

theorem _root_.Millipede.RArgs.good_of {varTypes : List Ty} {locs : List Loc} {S : List SI} {env : Env varTypes} :
    {ps os : List Ty} → (as : RArgs varTypes ps os) → as.memOk = true → as.Lawful → as.ok env →
    (∀ i H, (S.getD i default).hole = some H → as.Avoids i ⟨true, H.path⟩) →
    (∀ i, (locs.getD i default).isSlot = true → as.noAddr i = true) → as.Good locs S env
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .own a as, hm, hL, hok, hH, hna =>
    ⟨a.noHole fun i H h' => (hH i H h').1, RArgs.good_of as hm hL hok (fun i H h' => (hH i H h').2)
      fun i h => by have := hna i h; simpa [RArgs.noAddr] using this⟩
  | _, _, .shr p as, hm, hL, hok, hH, hna => by
    simp only [RArgs.memOk, Bool.and_eq_true] at hm
    exact ⟨⟨hm.1, hL.1, hok.1, p.nh_of .read fun i H h' => (hH i H h').1,
        RArgs.noAddr_root hna p fun h => by simp [RArgs.noAddr] at h⟩,
      RArgs.good_of as hm.2 hL.2 hok.2 (fun i H h' => (hH i H h').2) fun i h => by
        have := hna i h; simp only [RArgs.noAddr, Bool.and_eq_true] at this; exact this.2⟩
  | _, _, .mut p as, hm, hL, hok, hH, hna => by
    simp only [RArgs.memOk, Bool.and_eq_true] at hm
    exact ⟨⟨hm.1, hL.1, hok.1, p.nh_of .write fun i H h' => (hH i H h').1,
        RArgs.noAddr_root hna p fun h => by simp [RArgs.noAddr] at h⟩,
      RArgs.good_of as hm.2 hL.2 hok.2 (fun i H h' => (hH i H h').2) fun i h => by
        have := hna i h; simp only [RArgs.noAddr, Bool.and_eq_true] at this; exact this.2⟩

/-- The parameters that `wp` marks from number `j` are owned one-word scalars, or references that
the convention `cs` passes as one address. -/
def _root_.Millipede.RArgs.WordOk {varTypes : List Ty} (wp : Nat → Bool) {ps os : List Ty}
    (args : RArgs varTypes ps os) (cs : List Bool) (j : Nat) : Prop :=
  ∀ i, wp (j + i) = true →
    ((ps.getD i .unit).wordTy = true ∧ args.owns.getD i false = true) ∨
      (args.owns.getD i true = false ∧ cs.getD i false = false)

theorem _root_.Millipede.RArgs.WordOk.tail {varTypes : List Ty} {wp : Nat → Bool} {ps os : List Ty}
    {args : RArgs varTypes ps os} {cs : List Bool} {j : Nat} {t : Ty} {ps' os' : List Ty}
    {as : RArgs varTypes ps' os'} (hps : ps = t :: ps') (hown : args.owns.tail = as.owns)
    (h : args.WordOk wp cs j) :
    as.WordOk wp cs.tail (j + 1) := fun i hi => by
  have := h (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
  subst hps
  rw [← hown]
  cases e : args.owns <;> cases cs <;> simp_all

theorem _root_.Millipede.RArgs.WordOk.own {varTypes : List Ty} {wp : Nat → Bool} {ps os : List Ty}
    {args : RArgs varTypes ps os} {cs : List Bool} {j : Nat} (h : args.WordOk wp cs j)
    (hown : args.owns.head? = some true) (hj : wp j = true) : (ps.getD 0 .unit).wordTy = true := by
  rcases h 0 (by simpa using hj) with h | h
  · exact h.1
  · cases e' : args.owns <;> simp_all

theorem _root_.Millipede.RArgs.WordOk.ref {varTypes : List Ty} {wp : Nat → Bool} {ps os : List Ty}
    {args : RArgs varTypes ps os} {cs : List Bool} {j : Nat} (h : args.WordOk wp cs j)
    (hown : args.owns.head? = some false) (hj : wp j = true) : cs.headD false = false := by
  rcases h 0 (by simpa using hj) with h | h
  · cases e' : args.owns <;> simp_all
  · cases cs <;> simp_all

/-- The location that `slotW` gives a reference parameter at `o` in the convention `c`: at `aref`
when it is marked, which only a parameter of one address is. -/
theorem refLocW_off {b c : Bool} {o k : Nat} :
    (if b then (refLocC c o).toW k else refLocC c o).off = o := by
  unfold refLocC; split <;> split <;> rfl

theorem refLocW_size {b c : Bool} {o k : Nat} (t : Ty) (hb : b = true → c = false) :
    Loc.size t (if b then (refLocC c o).toW k else refLocC c o) = refW c := by
  unfold refLocC refW; cases b <;> cases c <;> simp_all <;> rfl

theorem refLocW_ptr {b c : Bool} {o k o' w : Nat}
    (e : (if b then (refLocC c o).toW k else refLocC c o).ptr = some (o', w)) :
    o' = o ∧ w = refW c := by
  unfold refLocC refW at *; cases b <;> cases c <;> simp_all [Loc.ptr, Loc.toW]

section
variable {run : RunSetting}

/-- Passing the arguments in the convention `cs` copies the owned ones into the callee's region
and stores the references as one or two addresses. Only the parameter slots change, and afterwards
the callee's parameters are represented. -/
theorem rargsCopy_runs {varTypes : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (wp : Nat → Bool) (hl : Lay bp n varTypes ρ S W) (hab : Above run.span.lo S) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o j : Nat) (f : Frame) (h : Heap),
      args.WordOk wp cs j →
      f BP = UInt64.ofNat bp → MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.Good ρ S env →
      args.ExtOk S → args.ConvOk S env cs →
      bp + n + o + args.frame cs ≤ UInt64.size → run.span.Covers bp (bp + n + o + args.frame cs) →
      ∃ f' h', Runs run (rargsCopy wp args cs ρ (n + o) j) f h f' h' ∧ f' BP = f BP ∧
        (∀ a, a < UInt64.size → ¬ InR (bp + n + o) (args.frame cs) a →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
        MEnvRel h' (bp + n) (args.denote env) (slotW wp (args.locs cs o) j)
          (args.semS (bp + n) S env cs o)
  | _, _, .nil, _, _, _, f, h, _, _, _, _, _, _, _, _, _ =>
    ⟨f, h, Runs.skip _ _, rfl, fun _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, cs, o, j, f, h, hwp, hf, henv, hfe, hg, hx, hcv, hb, hbL => by
    simp only [RArgs.frame] at hb hbL
    have hwp' := hwp.tail rfl rfl
    cases hj : wp j
    case true =>
      -- a word parameter: nothing is copied
      obtain ⟨f', h', hr, hb', hout, hrel⟩ := rargsCopy_runs wp hl hab as cs.tail (o + t.size) (j + 1)
        f h hwp' hf henv hfe hg.2 hx.2 hcv (by omega) (by omega)
      have hts := hwp.own rfl hj
      simp only [List.getD_cons_zero] at hts
      refine ⟨f', h', ?_, hb', fun x hx hn => hout x hx (by simp only [RArgs.frame, InR] at hn ⊢; omega),
        ⟨fun hs => ?_, ?_, hrel⟩⟩
      · simp only [rargsCopy, hj, ite_true]
        exact Runs.seq (Runs.skip _ _)
          (by rw [show n + o + t.size = n + (o + t.size) by omega]; exact hr)
      · simp [hj, Loc.isSlot, Ty.wordTy_slotTy hts] at hs
      · simp only [hj, ite_true]; trivial
    obtain ⟨f₁, B, hf₁, hBl, hBr, hr₁⟩ := atomTo_runs (run := run) a (d := n + o) hl
      (hl.away (by omega)) (by omega) (by omega) hf henv hfe hg.1 (by omega) (by omega) hx.1 hab
    have henv₁ : MEnvRel (wr h (bp + (n + o)) B) bp env ρ S :=
      henv.above hl fun x hx => wr_out (by omega) (by omega) (by omega)
    obtain ⟨f', h', hr, hb', hout, hrel⟩ := rargsCopy_runs wp hl hab as cs.tail (o + t.size) (j + 1) f₁
      (wr h (bp + (n + o)) B) hwp' ((hf₁ BP (by decide) (by decide)).trans hf) henv₁ (hfe.keep hr₁.keep)
      hg.2 hx.2 hcv (by omega) (by omega)
    refine ⟨f', h', ?_, hb'.trans (hf₁ BP (by decide) (by decide)), fun x hx hn => ?_,
      ⟨fun _ => ?_, by simp only [hj]; trivial, by simpa only [slotW, hj] using hrel⟩⟩
    · simp only [rargsCopy, hj]
      exact Runs.seq hr₁ (by rw [show n + o + t.size = n + (o + t.size) by omega]; exact hr)
    · simp only [RArgs.frame, InR] at hn
      rw [hout x hx (by unfold InR; omega)]; exact wr_out (by omega) hx (by omega)
    · have e : rd h' (bp + n + o) t.size = B := by
        rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega), ← hBl, ← Nat.add_assoc,
          rd_wr _ _ _ (by omega)]
      exact VarRel.of_exact (by show Data.reprBytes _ (rd h' (bp + n + o) t.size); rw [e]; exact hBr)
  | _, _, .shr (t := t) p as, cs, o, j, f, h, hwp, hf, henv, hfe, hg, hx, hcv, hb, hbL
  | _, _, .mut (t := t) p as, cs, o, j, f, h, hwp, hf, henv, hfe, hg, hx, hcv, hb, hbL => by
    simp only [RArgs.frame] at hb hbL
    have hwp' := hwp.tail rfl rfl
    have hsw : 8 ≤ refW (cs.headD false) := by unfold refW; split <;> omega
    cases hj : wp j
    case true =>
      -- a reference passed as a word: nothing is stored
      have hc := hwp.ref rfl hj
      obtain ⟨f', h', hr, hb', hout, hrel⟩ := rargsCopy_runs wp hl hab as cs.tail
        (o + refW (cs.headD false)) (j + 1) f h hwp' hf henv hfe hg.2 hx.2 hcv.2 (by omega) (by omega)
      have hout' : ∀ a, a < UInt64.size →
          ¬ InR (bp + n + o) (refW (cs.headD false) + as.frame cs.tail) a →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a) := fun x hx hn =>
        hout x hx (by unfold InR at hn ⊢; omega)
      have henv' : MEnvRel h' bp env ρ S :=
        henv.above hl fun x hx => hout' x (by omega) (by unfold InR; omega)
      have hlw : ∀ k, (refLocC (cs.headD false) o).toW k = .aref o k := fun k => by rw [hc]; rfl
      simp only [rargsCopy, RArgs.locs, slotW, hj, ite_true, hlw]
      exact ⟨f', h', Runs.seq (Runs.skip _ _) (by
          rw [show n + o + refW (cs.headD false) = n + (o + refW (cs.headD false)) by omega]; exact hr),
        hb', hout', ⟨fun _ => Place.argSIc_varRel hcv.1 (p.arg_get' hl henv' hg.1 hx.1).2, trivial,
          hrel⟩⟩
    obtain ⟨f₁, h₁, hr₁, hb₁, hout₁, hptr⟩ := refArg_runs (run := run) hl
      (cs.headD false) p (n + o) f h hf henv hfe hg.1 hx.1 hcv.1 (by omega) (by omega)
        (by omega) hab
    have henv₁ : MEnvRel h₁ bp env ρ S :=
      henv.above hl fun x hx => hout₁ x (by omega) (by unfold InR; omega)
    obtain ⟨f', h', hr, hb', hout, hrel⟩ := rargsCopy_runs wp hl hab as cs.tail
      (o + refW (cs.headD false)) (j + 1) f₁ h₁ hwp' (hb₁.trans hf) henv₁ (hfe.keep hr₁.keep) hg.2
      hx.2 hcv.2 (by omega) (by omega)
    have hout' : ∀ a, a < UInt64.size →
        ¬ InR (bp + n + o) (refW (cs.headD false) + as.frame cs.tail) a →
        h' (UInt64.ofNat a) = h (UInt64.ofNat a) := fun x hx hn => by
      unfold InR at hn
      rw [hout x hx (by unfold InR; omega)]; exact hout₁ x hx (by unfold InR; omega)
    have henv' : MEnvRel h' bp env ρ S :=
      henv.above hl fun x hx => hout' x (by omega) (by unfold InR; omega)
    simp only [rargsCopy, hj, Bool.false_eq_true, ite_false]
    refine ⟨f', h', Runs.seq hr₁ (by
        rw [show n + o + refW (cs.headD false) = n + (o + refW (cs.headD false)) by omega]; exact hr),
      hb'.trans hb₁, hout', ⟨fun _ => Place.argSIc_varRel hcv.1 (p.arg_get' hl henv' hg.1 hx.1).2,
        ?_, hrel⟩⟩
    have e1 : rd h' (bp + n + o) 8 = rd h₁ (bp + (n + o)) 8 := by
      rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega), Nat.add_assoc]
    unfold refLocC at hptr ⊢
    cases hc : cs.headD false <;> simp only [hc, hj, Bool.false_eq_true, ↓reduceIte] at hptr ⊢
    · show decodeLE (rd h' (bp + n + o) 8) = _
      rw [e1]; exact hptr
    · have h16 : refW (cs.headD false) = 16 := by rw [hc]; rfl
      have e2 : rd h' (bp + n + o + 8) 8 = rd h₁ (bp + (n + o) + 8) 8 := by
        rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega),
          show bp + n + o + 8 = bp + (n + o) + 8 by omega]
      refine ⟨by show decodeLE (rd h' (bp + n + o) 8) = _; rw [e1]; exact hptr.1, fun f'' A2 e => ?_⟩
      show decodeLE (rd h' (bp + n + o + 8) 8) = _
      rw [e2]; exact hptr.2 f'' A2 e

/-- Each argument that `wp` marks has its word in its scratch slot, counting from parameter number
`j`: an owned argument's value, or the address of a reference argument's place. -/
def _root_.Millipede.RArgs.Words {varTypes : List Ty} (wp : Nat → Bool) (env : Env varTypes) (S : List SI)
    (f : Frame) : {ps os : List Ty} → RArgs varTypes ps os → Nat → Prop
  | _, _, .nil, _ => True
  | _, _, .own (t := t) a as, j =>
    (wp j = true → WordRel t (a.denote env) (f (REXT + j))) ∧ RArgs.Words wp env S f as (j + 1)
  | _, _, .shr p as, j | _, _, .mut p as, j =>
    (wp j = true → f (REXT + j) = UInt64.ofNat (p.argSI S env).A) ∧ RArgs.Words wp env S f as (j + 1)

theorem _root_.Millipede.RArgs.Words.congr {varTypes : List Ty} {wp : Nat → Bool} {env : Env varTypes}
    {S : List SI} {f f' : Frame} : ∀ {ps os : List Ty} {args : RArgs varTypes ps os} {j : Nat},
      args.Words wp env S f j →
      (∀ j', j ≤ j' → f' (REXT + j') = f (REXT + j')) → args.Words wp env S f' j
  | _, _, .nil, _, _, _ => trivial
  | _, _, .own _ _, j, h, hf => ⟨fun hw => by rw [hf j (Nat.le_refl _)]; exact h.1 hw,
      RArgs.Words.congr h.2 fun j' hj' => hf j' (by omega)⟩
  | _, _, .shr _ _, j, h, hf | _, _, .mut _ _, j, h, hf =>
    ⟨fun hw => by rw [hf j (Nat.le_refl _)]; exact h.1 hw,
      RArgs.Words.congr h.2 fun j' hj' => hf j' (by omega)⟩

/-- Loading the marked arguments' words changes only `RA`, `RX` and the scratch slots `REXT + j'`
for `j' ≥ j`, and afterwards each marked argument's word is in its slot. -/
theorem rargsWords_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (wp : Nat → Bool) (hl : Lay bp n varTypes locs S W) (hab : Above run.span.lo S)
    (hnL : run.span.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (j : Nat) (f : Frame) (h : Heap),
      args.WordOk wp cs j → (∀ i, wp (j + i) = true → REXT + j + i < FR) →
      f BP = UInt64.ofNat bp → MEnvRel h bp env locs S → FEnvRel f env locs S → args.Good locs S env →
      args.ExtOk S → args.ConvOk S env cs →
      ∃ f', Runs run (rargsWords wp args locs j) f h f' h ∧ f' BP = f BP ∧
        (∀ x, x ≠ RA → x ≠ RX → (∀ j', j ≤ j' → x ≠ REXT + j') → f' x = f x) ∧
        args.Words wp env S f' j
  | _, _, .nil, _, _, f, h, _, _, _, _, _, _, _, _ => ⟨f, Runs.skip _ _, rfl, fun _ _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, cs, j, f, h, hwp, hlt, hf, henv, hfe, hg, hx, hcv => by
    have hlt' : ∀ i, wp (j + 1 + i) = true → REXT + (j + 1) + i < FR := fun i hi => by
      have := hlt (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi); omega
    obtain ⟨f₁, hr₁, hf₁, hk₁, hw₁⟩ : ∃ f₁, Runs run (if wp j then atomWord a locs (REXT + j) else .skip)
        f h f₁ h ∧ f₁ BP = f BP ∧ (∀ x, x ≠ REXT + j → f₁ x = f x) ∧
        (wp j = true → WordRel t (a.denote env) (f₁ (REXT + j))) := by
      cases hj : wp j
      · exact ⟨f, by simpa using Runs.skip _ _, rfl, fun _ _ => rfl, fun e => by cases e⟩
      · have hts := hwp.own rfl hj
        have hl0 := hlt 0 (by simpa using hj)
        obtain ⟨v, hv, hr⟩ := atomWord_word (run := run) a (REXT + j) hf henv hfe hl
          hg.1 hnL hnU (by simpa using hts) hab
        refine ⟨f.set (REXT + j) v, ⟨(fun k w c hw => by simpa using hr k w c hw), fun x hx => Frame.set_ne _ _ (by
          simp only [REXT, FR, Nat.add_zero] at hx hl0 ⊢; omega)⟩,
          Frame.set_ne _ _ (by simp only [REXT, BP]; omega), fun x h3 => Frame.set_ne _ _ h3,
          fun _ => by simpa using hv⟩
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wp hl hab hnL hnU as cs.tail (j + 1) f₁ h
      (hwp.tail rfl rfl) hlt' (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx.2 hcv
    refine ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans (hk₁ x (hx j (Nat.le_refl _))),
      fun hw => ?_, hws⟩
    rw [hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega)
      fun j' hj' => by omega]
    exact hw₁ hw
  | _, _, .shr p as, cs, j, f, h, hwp, hlt, hf, henv, hfe, hg, hx, hcv
  | _, _, .mut p as, cs, j, f, h, hwp, hlt, hf, henv, hfe, hg, hx, hcv => by
    have hlt' : ∀ i, wp (j + 1 + i) = true → REXT + (j + 1) + i < FR := fun i hi => by
      have := hlt (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi); omega
    obtain ⟨f₁, hr₁, hf₁, hk₁, hw₁⟩ : ∃ f₁, Runs run (if wp j then refWord p locs (REXT + j) else .skip)
        f h f₁ h ∧ f₁ BP = f BP ∧ (∀ x, x ≠ RA → x ≠ RX → x ≠ REXT + j → f₁ x = f x) ∧
        (wp j = true → f₁ (REXT + j) = UInt64.ofNat (p.argSI S env).A) := by
      cases hj : wp j
      · exact ⟨f, by simpa using Runs.skip _ _, rfl, fun _ _ _ _ => rfl, fun e => by cases e⟩
      · have hl0 := hlt 0 (by simpa using hj)
        have hp2 : p.isPair2 = false := by
          cases e : p.isPair2
          · rfl
          · have := hcv.1.1 e; rw [hwp.ref rfl hj] at this; cases this
        obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := argAddr_runs (run := run) hl p f h hf henv
          hfe hg.1 hx.1 hp2 hnL hnU hab
        have hx0 : REXT + j < FR := by simpa using hl0
        refine ⟨f₂.set (REXT + j) ((Operand.slot RA).eval f₂), ?_,
          (Frame.set_ne _ _ (by simp only [REXT, BP]; omega)).trans hb₂,
          fun x h1 h2 h3 => (Frame.set_ne _ _ h3).trans (hk₂ x h1 h2), fun _ => by simpa using ha₂⟩
        simp only [ite_true, refWord]
        exact Runs.seq hr₂ (Runs.mov _ _ _ _ hx0)
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wp hl hab hnL hnU as cs.tail (j + 1) f₁ h
      (hwp.tail rfl rfl) hlt' (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx.2 hcv.2
    refine ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans (hk₁ x h1 h2 (hx j (Nat.le_refl _))),
      fun hw => ?_, hws⟩
    rw [hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega)
      fun j' hj' => by omega]
    exact hw₁ hw

/-- The callee's frame represents a reference call's word parameters. The word of parameter number
`j`, held in the caller's scratch slot `REXT + j`, is in the callee's frame slot that `slotW`
assigns to it. -/
theorem FEnvRel.rparams {varTypes : List Ty} {env : Env varTypes} {S : List SI} (bp' : Nat) (wp : Nat → Bool)
    (f G : Frame) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o j : Nat),
      args.WordOk wp cs j → args.Words wp env S f j →
      (∀ i, i < (paramWords wp ps j).length →
        G (FR + i) = ((paramWords wp ps j).getD i (.imm 0)).eval f) →
      FEnvRel G (args.denote env) (slotW wp (args.locs cs o) j) (args.semS bp' S env cs o)
  | _, _, .nil, _, _, _, _, _, _ => rfl
  | _, _, .own (t := t) a as, cs, o, j, hwp, hw, hG => by
    simp only [RArgs.locs, slotW, RArgs.denote, RArgs.semS]
    refine ⟨?_, FEnvRel.rparams bp' wp f G as cs.tail (o + t.size) (j + 1) (hwp.tail rfl rfl) hw.2
      fun i hi => ?_⟩
    · split
      · rename_i hj
        have := hwp.own rfl hj
        simp only [List.getD_cons_zero] at this
        refine ⟨Nat.le_add_right _ _, Ty.wordTy_slotTy this, (Ty.wordTy_slotN this).symm,
          (wordsRel_one (Ty.wordTy_slotN this)).2 ?_⟩
        rw [slotsIn_rlocs, hG _ (by simp [paramWords, hj])]
        simpa [paramWords, hj, List.getD_eq_getElem?_getD, List.getElem?_append_right] using hw.1 hj
      · trivial
    · rw [hG i (by simp only [paramWords, List.length_append]; omega)]
      simp only [paramWords, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  | _, _, .shr p as, cs, o, j, hwp, hw, hG
  | _, _, .mut p as, cs, o, j, hwp, hw, hG => by
    simp only [RArgs.locs, slotW, RArgs.denote, RArgs.semS]
    refine ⟨?_, FEnvRel.rparams bp' wp f G as cs.tail _ (j + 1) (hwp.tail rfl rfl) hw.2
      fun i hi => ?_⟩
    · cases hj : wp j
      · simp only [Bool.false_eq_true, ite_false]; unfold refLocC; split <;> trivial
      · have hc := hwp.ref rfl hj
        simp only [ite_true, hc, refLocC, Bool.false_eq_true, ite_false, Loc.toW_ref, SlotRel,
          List.headD_cons]
        refine ⟨Nat.le_add_right _ _, ?_⟩
        rw [slotsIn_rlocs, hG _ (by simp [paramWords, hj]), Place.argSIc_A]
        simpa [paramWords, hj, List.getD_eq_getElem?_getD, List.getElem?_append_right] using hw.1 hj
    · rw [hG i (by simp only [paramWords, List.length_append]; omega)]
      simp only [paramWords, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end

/-! ## The callee's layout -/

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {env : Env varTypes}

theorem refLocC_off (c : Bool) (o : Nat) : (refLocC c o).off = o := by
  unfold refLocC; split <;> rfl

theorem refLocC_size (c : Bool) (o : Nat) (t : Ty) : Loc.size t (refLocC c o) = refW c := by
  unfold refLocC refW; split <;> rfl

theorem refLocC_ptr {c : Bool} {o o' w : Nat} (e : (refLocC c o).ptr = some (o', w)) :
    o' = o ∧ w = refW c := by
  unfold refLocC refW at *; split at e <;> simp_all [Loc.ptr]

theorem refW_ge (c : Bool) : 8 ≤ refW c := by unfold refW; split <;> omega

/-- The storage of a reference parameter is its argument place's storage, below the caller's
watermark. -/
theorem argSIc_lt {h : Heap} (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t : Ty}
    {c : Bool} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hc : p.ConvOk c S env)
    {x : Nat} (hx : (p.argSIc c S env).In t x) : x < bp + n :=
  (p.arg_get' hl henv hg hnp).1.lt ((Place.argSIc_In hc).1 hx)

theorem argSIc_below {h : Heap} (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t : Ty}
    {c : Bool} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (hc : p.ConvOk c S env) :
    (p.argSIc c S env).Below t (bp + n) :=
  Place.argSIc_below hc (p.arg_get' hl henv hg hnp).1

theorem compat_own_head {h : Heap} (hl : Lay bp n varTypes ρ S W) (henv : MEnvRel h bp env ρ S)
    {t : Ty} {oh : Nat} {w : Bool} {lh : Loc} (wp : Nat → Bool) (hlo : lh.off = oh)
    (hls : lh.size t = t.size) (hlp : lh.ptr = none) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o j : Nat), oh + t.size ≤ o →
      as.WordOk wp cs j → as.Good ρ S env → as.ExtOk S → as.ConvOk S env cs →
      CompatAll (bp + n) t lh ⟨bp + n + oh, none, none, none⟩ w ps (slotW wp (as.locs cs o) j)
        (as.semS (bp + n) S env cs o) as.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t') _ as, cs, o, j, ho, hwp, hg, hx, hcv =>
    ⟨⟨Or.inl <| Or.inl (by rw [hlo, hls]; split <;> simp only [Loc.toW_own, Loc.off] <;> omega),
      (fun _ _ e => by rw [hlp] at e; cases e),
      (fun _ _ e => by split at e <;> cases e),
      (fun _ x hx hx' => by simp only [SI.In_mk, InR, SI.sz_mk_none] at hx hx'; omega),
      (fun _ x hx hx' => by simp only [SI.In_mk, InR, SI.sz_mk_none] at hx hx'; omega)⟩,
     compat_own_head hl henv wp hlo hls hlp as cs.tail (o + t'.size) (j + 1) (by omega)
       (hwp.tail rfl rfl) hg.2 hx.2 hcv⟩
  | _, _, .shr (t := t') p as, cs, o, j, ho, hwp, hg, hx, hcv
  | _, _, .mut (t := t') p as, cs, o, j, ho, hwp, hg, hx, hcv => by
    have hsw := refW_ge (cs.headD false)
    simp only [RArgs.locs, slotW]
    exact ⟨⟨Or.inl <| Or.inl (by rw [refLocW_off, hlo, hls]; omega),
      (fun _ _ e => by rw [hlp] at e; cases e),
      (fun o' w' e => by
        obtain ⟨rfl, hw'⟩ := refLocW_ptr e
        rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; right; omega),
      (fun _ x hy hy' => by
        simp only [SI.In_mk, InR, SI.sz_mk_none] at hy
        have := argSIc_lt hl henv p hg.1 hx.1 hcv.1 hy'; omega),
      (fun _ x hy hy' => by
        simp only [SI.In_mk, InR, SI.sz_mk_none] at hy'
        have := argSIc_lt hl henv p hg.1 hx.1 hcv.1 hy; omega)⟩,
     compat_own_head hl henv wp hlo hls hlp as cs.tail (o + refW (cs.headD false)) (j + 1) (by omega)
       (hwp.tail rfl rfl) hg.2 hx.2 hcv.2⟩

theorem compat_ref_head {h : Heap} (hl : Lay bp n varTypes ρ S W) (henv : MEnvRel h bp env ρ S)
    {t : Ty} {oh : Nat} {wh ch : Bool} {lh : Loc} (wp : Nat → Bool) (hlo : lh.off = oh)
    (hls : lh.size t = refW ch) (hlp : ∀ o' w', lh.ptr = some (o', w') → o' = oh ∧ w' = refW ch)
    (ph : Place varTypes t) (hgh : ph.ArgGood ρ S env)
    (hnph : ph.NotPair S) (hch : ph.ConvOk ch S env)
    (hwh : wh = true → W.getD ph.root false = true) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o j : Nat), oh + refW ch ≤ o →
      as.WordOk wp cs j → as.Good ρ S env → as.ExtOk S → as.ConvOk S env cs →
      as.Avoids ph.root ⟨wh, ph.path⟩ → as.mutW W →
      CompatAll (bp + n) t lh (ph.argSIc ch S env) wh ps (slotW wp (as.locs cs o) j)
        (as.semS (bp + n) S env cs o) as.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t') _ as, cs, o, j, ho, hwp, hg, hxo, hcv, hav, hmw => by
    exact ⟨⟨Or.inl <| Or.inl (by
        rw [hlo, hls]; split <;> simp only [Loc.toW_own, Loc.off] <;> omega),
      (fun o' w' e => by
        obtain ⟨rfl, hw'⟩ := hlp _ _ e
        rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; left; omega),
      (fun _ _ e => by split at e <;> cases e),
      (fun _ x hx hx' => by
        have := argSIc_lt hl henv ph hgh hnph hch hx
        simp only [SI.In_mk, InR, SI.sz_mk_none] at hx'; omega),
      (fun _ x hx hx' => by
        have := argSIc_lt hl henv ph hgh hnph hch hx'
        simp only [SI.In_mk, InR, SI.sz_mk_none] at hx; omega)⟩,
     compat_ref_head hl henv wp hlo hls hlp ph hgh hnph hch hwh as cs.tail (o + t'.size) (j + 1) (by omega)
       (hwp.tail rfl rfl) hg.2 hxo.2 hcv hav.2 hmw⟩
  | _, _, .shr (t := t') q as, cs, o, j, ho, hwp, hg, hxo, hcv, hav, hmw => by
    simp only [RArgs.locs, slotW]
    have h1 := argSIc_below hl henv ph hgh hnph hch
    have h2 := argSIc_below hl henv q hg.1 hxo.1 hcv.1
    have hsw := refW_ge (cs.headD false)
    refine ⟨⟨Or.inl <| Or.inl (by rw [hlo, hls, refLocW_off]; omega),
      (fun o' w' e => by
        obtain ⟨rfl, -⟩ := hlp _ _ e; exact h2.out (by omega)),
      (fun o' w' e => by
        obtain ⟨rfl, -⟩ := refLocW_ptr e; exact h1.out (by omega)),
      (fun hw x hx hx' => ?_), (fun hw x hx hx' => by cases hw)⟩,
     compat_ref_head hl henv wp hlo hls hlp ph hgh hnph hch hwh as cs.tail (o + refW (cs.headD false)) (j + 1)
       (by omega) (hwp.tail rfl rfl) hg.2 hxo.2 hcv.2 hav.2 hmw⟩
    exfalso
    refine arg_disj' hl henv ph q hgh hg.1 hnph hxo.1 (fun hr => ?_)
      (fun _ => Or.inl (hwh hw)) x ((Place.argSIc_In hch).1 hx) ((Place.argSIc_In hcv.1).1 hx')
    have := hav.1.2 hr.symm
    simpa [Loan.blocks, hw] using this
  | _, _, .mut (t := t') q as, cs, o, j, ho, hwp, hg, hxo, hcv, hav, hmw => by
    simp only [RArgs.locs, slotW]
    have h1 := argSIc_below hl henv ph hgh hnph hch
    have h2 := argSIc_below hl henv q hg.1 hxo.1 hcv.1
    have hsw := refW_ge (cs.headD false)
    have hsame : ph.root = q.root → Sel.overlap ph.path q.path = false := fun hr => by
      have := hav.1.2 hr.symm
      simpa [Loan.blocks] using this
    refine ⟨⟨Or.inl <| Or.inl (by rw [hlo, hls, refLocW_off]; omega),
      (fun o' w' e => by
        obtain ⟨rfl, -⟩ := hlp _ _ e; exact h2.out (by omega)),
      (fun o' w' e => by
        obtain ⟨rfl, -⟩ := refLocW_ptr e; exact h1.out (by omega)),
      (fun hw x hx hx' => ?_), (fun _ x hx hx' => ?_)⟩,
     compat_ref_head hl henv wp hlo hls hlp ph hgh hnph hch hwh as cs.tail (o + refW (cs.headD false)) (j + 1)
       (by omega) (hwp.tail rfl rfl) hg.2 hxo.2 hcv.2 hav.2 hmw.2⟩
    · exact absurd ((Place.argSIc_In hcv.1).1 hx') (arg_disj' hl henv ph q hgh hg.1 hnph hxo.1 hsame
        (fun _ => Or.inl (hwh hw)) x ((Place.argSIc_In hch).1 hx))
    · exact absurd ((Place.argSIc_In hcv.1).1 hx) (arg_disj' hl henv ph q hgh hg.1 hnph hxo.1 hsame
        (fun _ => Or.inr hmw.1) x ((Place.argSIc_In hch).1 hx'))

/-- A reference parameter's slot, which holds one address or two, is below the callee's
watermark, and its storage, the argument place's, is below the caller's. -/
theorem arg_single {h : Heap} (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t : Ty}
    {c : Bool} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (hc : p.ConvOk c S env) (o m : Nat) (w : Bool) (hm : o + refW c ≤ m) :
    Single (bp + n) m t (refLocC c o) (p.argSIc c S env) w := by
  have hb := argSIc_below hl henv p hg hnp hc
  refine ⟨by rw [refLocC_off, refLocC_size]; omega, ?_, fun _ => Place.argSIc_hole,
    fun H e => by rw [Place.argSIc_hole] at e; cases e⟩
  cases hcp : (c && !p.isPair2)
  · have hb0 := (p.arg_get' hl henv hg hnp).1
    rw [Place.argSIc_of_not hcp]
    cases hp2 : p.isPair2
    · have hc0 : c = false := by simpa [hp2] using hcp
      subst hc0
      have hs := Place.argSI_snd S env p hp2
      simp only [SI.Below, hs] at hb0
      simp only [refLocC, Bool.false_eq_true, ↓reduceIte, refW] at hm ⊢
      exact ⟨hs, by omega, Or.inr (by omega)⟩
    · rw [hc.1 hp2] at hm ⊢
      simp only [refLocC, ↓reduceIte, refW] at hm ⊢
      cases p with
      | @pair2 T N _ q i j =>
        have hd := (pair2_at (W := W) hl henv q i j hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2).disj
        exact ⟨pairSI_pair hd, hb0.mono (by omega), hb0.out (by omega)⟩
      | @pair2S T N _ m' i j =>
        have hd := (pair2S_at (W := W) hl henv m' i j hg.2.2.1 hg.2.2.2.1).disj
        exact ⟨pairSI_pair hd, hb0.mono (by omega), hb0.out (by omega)⟩
      | _ => simp [Place.isPair2] at hp2
  · have hc1 : c = true := by simp_all
    subst hc1
    simp only [refLocC, ↓reduceIte, refW] at hm ⊢
    exact ⟨Place.argSIc_pair hc hcp, hb.mono (by omega), hb.out (by omega)⟩

/-- The slot that `slotW` gives a reference parameter: at `aref` when it is marked, which only a
parameter of one address is, and otherwise as `arg_single` says. -/
theorem arg_singleW {h : Heap} (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t : Ty}
    {c : Bool} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (hc : p.ConvOk c S env) (o m : Nat) (w : Bool) (hm : o + refW c ≤ m) (b : Bool)
    (hb : b = true → c = false) (k : Nat) :
    Single (bp + n) m t (if b then (refLocC c o).toW k else refLocC c o) (p.argSIc c S env) w := by
  have := arg_single hl henv p hg hnp hc o m w hm
  cases b
  · exact this
  · obtain rfl := hb rfl; exact this

/-- The callee's layout has its parameters' slots, its owned parameters in its region, and its
reference parameters at their argument places' storage, which the borrow checker separates. -/
theorem rargs_lay {h : Heap} (hl : Lay bp n varTypes ρ S W) (henv : MEnvRel h bp env ρ S) (wp : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o j : Nat), args.WordOk wp cs j →
      args.Good ρ S env → args.ExtOk S → args.ConvOk S env cs → args.Sep → args.mutW W →
      Lay (bp + n) (o + args.frame cs) ps (slotW wp (args.locs cs o) j)
        (args.semS (bp + n) S env cs o) args.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) a as, cs, o, j, hwp, hg, hx, hcv, hsep, hmw => by
    have ih := rargs_lay hl henv wp as cs.tail (o + t.size) (j + 1) (hwp.tail rfl rfl) hg.2 hx.2 hcv
      hsep hmw
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW, Loc.toW_own]
    refine ⟨?_, compat_own_head hl henv wp (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
      as cs.tail (o + t.size) (j + 1) (Nat.le_refl _) (hwp.tail rfl rfl) hg.2 hx.2 hcv, ih⟩
    split <;> exact ⟨by simp only [Loc.off, Loc.size]; omega, ⟨rfl, rfl, rfl⟩, (fun _ => rfl),
      (fun H e => by cases e)⟩
  | _, _, .shr (t := t) p as, cs, o, j, hwp, hg, hx, hcv, hsep, hmw => by
    have ih := rargs_lay hl henv wp as cs.tail (o + refW (cs.headD false)) (j + 1) (hwp.tail rfl rfl)
      hg.2 hx.2 hcv.2 hsep.2 hmw
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW]
    exact ⟨arg_singleW hl henv p hg.1 hx.1 hcv.1 o _ false (by omega) _ (hwp.ref rfl) _,
      compat_ref_head hl henv wp refLocW_off (refLocW_size _ (hwp.ref rfl))
        (fun _ _ e => refLocW_ptr e) p hg.1 hx.1 hcv.1 (fun e => by cases e) as cs.tail
        (o + refW (cs.headD false)) (j + 1) (by omega) (hwp.tail rfl rfl) hg.2 hx.2 hcv.2 hsep.1 hmw,
      ih⟩
  | _, _, .mut (t := t) p as, cs, o, j, hwp, hg, hx, hcv, hsep, hmw => by
    have ih := rargs_lay hl henv wp as cs.tail (o + refW (cs.headD false)) (j + 1) (hwp.tail rfl rfl)
      hg.2 hx.2 hcv.2 hsep.2 hmw.2
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW]
    exact ⟨arg_singleW hl henv p hg.1 hx.1 hcv.1 o _ true (by omega) _ (hwp.ref rfl) _,
      compat_ref_head hl henv wp refLocW_off (refLocW_size _ (hwp.ref rfl))
        (fun _ _ e => refLocW_ptr e) p hg.1 hx.1 hcv.1 (fun _ => hmw.1) as cs.tail
        (o + refW (cs.headD false)) (j + 1) (by omega) (hwp.tail rfl rfl) hg.2 hx.2 hcv.2 hsep.1
        hmw.2, ih⟩

end

/-! ## The `&mut` arguments -/

/-- `x` is in the storage of one of the `&mut` argument places. -/
def _root_.Millipede.RArgs.InMut {varTypes : List Ty} (S : List SI) (env : Env varTypes) (x : Nat) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => False
  | _, _, .own _ as => as.InMut S env x
  | _, _, .shr _ as => as.InMut S env x
  | _, _, .mut (t := t) p as => (p.argSI S env).In t x ∨ as.InMut S env x

/-- The `&mut` argument places are usable. -/
def _root_.Millipede.RArgs.MutGood {varTypes : List Ty} (locs : List Loc) (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.MutGood locs S env
  | _, _, .shr _ as => as.MutGood locs S env
  | _, _, .mut p as => p.ArgGood locs S env ∧ as.MutGood locs S env

theorem _root_.Millipede.RArgs.Good.mutGood {varTypes : List Ty} {S : List SI} {env : Env varTypes} :
    {ps os : List Ty} → {as : RArgs varTypes ps os} → as.Good locs S env → as.MutGood locs S env
  | _, _, .nil, _ => trivial
  | _, _, .own _ as, h => RArgs.Good.mutGood (as := as) h.2
  | _, _, .shr _ as, h => RArgs.Good.mutGood (as := as) h.2
  | _, _, .mut _ as, h => ⟨h.1, RArgs.Good.mutGood (as := as) h.2⟩

/-- The bytes of each `&mut` argument place's storage hold the matching component of the
handed-back tuple, whose bytes are `TB`. For a slice, the component is the first `len` elements of
the view. -/
def _root_.Millipede.RArgs.CompAt {varTypes : List Ty} (S : List SI) (env : Env varTypes) (m : Heap) :
    {ps os : List Ty} → RArgs varTypes ps os → List UInt8 → Prop
  | _, _, .nil, _ => True
  | _, _, .own _ as, TB => as.CompAt S env m TB
  | _, _, .shr _ as, TB => as.CompAt S env m TB
  | _, _, .mut (t := t) (os := os') p as, TB =>
    slice TB 0 ((p.argSI S env).sz t) = rdS m (p.argSI S env) ((p.argSI S env).sz t) ∧
      as.CompAt S env m (slice TB (fieldOff (Data.shape (t.carrier × (Ty.tup os').carrier)) 1)
        (Ty.tup os').size)

theorem _root_.Millipede.RArgs.inW_semS {varTypes : List Ty} {S : List SI} {env : Env varTypes} {bp' x : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o : Nat), as.ConvOk S env cs →
      InW ps (as.semS bp' S env cs o) as.modeW x → bp' + o ≤ x ∨ as.InMut S env x
  | _, _, .nil, _, _, _, h => (h : False).elim
  | _, _, .own (t := t) _ as, cs, o, hcv, h => by
    rcases h with ⟨_, h⟩ | h
    · left; simp only [SI.In_mk, InR] at h; omega
    · rcases RArgs.inW_semS as cs.tail (o + t.size) hcv h with h | h
      · left; omega
      · right; exact h
  | _, _, .shr p as, cs, o, hcv, h => by
    rcases h with ⟨e, _⟩ | h
    · cases e
    · rcases RArgs.inW_semS as cs.tail (o + refW (cs.headD false)) hcv.2 h with h | h
      · left; omega
      · right; exact h
  | _, _, .mut p as, cs, o, hcv, h => by
    rcases h with ⟨_, h⟩ | h
    · right; exact Or.inl ((Place.argSIc_In hcv.1).1 h)
    · rcases RArgs.inW_semS as cs.tail (o + refW (cs.headD false)) hcv.2 h with h | h
      · left; omega
      · right; exact Or.inr h

theorem _root_.Millipede.RArgs.inMut_inW {varTypes : List Ty} {S : List SI} {W : List Bool} {env : Env varTypes}
    {x : Nat} {h : Heap} {bp n : Nat} {locs : List Loc} {W' : List Bool} (henv : MEnvRel h bp env locs S)
    (hl : Lay bp n varTypes locs S W') :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.MutGood locs S env → as.ExtOk S → as.mutW W →
      as.InMut S env x → InW varTypes S W x
  | _, _, .nil, _, _, _, h => h.elim
  | _, _, .own _ as, hg, hx, hw, h => RArgs.inMut_inW henv hl as hg hx.2 hw h
  | _, _, .shr _ as, hg, hx, hw, h => RArgs.inMut_inW henv hl as hg hx.2 hw h
  | _, _, .mut p as, hg, hx, hw, h => by
    rcases h with h | h
    · exact InW.place p hw.1 (p.arg_in' henv hl hg.1 hx.1 h) hl.length.2
    · exact RArgs.inMut_inW henv hl as hg.2 hx.2 hw.2 h

/-- The in-place components of a callee are its `&mut` parameters, which are writable. -/
theorem _root_.Millipede.RArgs.mutIdx_modeW {varTypes : List Ty} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j x : Nat), x ∈ as.mutIdx j →
      j ≤ x ∧ as.modeW.getD (x - j) false = true
  | _, _, .nil, _, _, h => by simp [RArgs.mutIdx] at h
  | _, _, .own _ as, j, x, h => by
    have := RArgs.mutIdx_modeW as (j + 1) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.modeW] using this.2
  | _, _, .shr _ as, j, x, h => by
    have := RArgs.mutIdx_modeW as (j + 1) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.modeW] using this.2
  | _, _, .mut _ as, j, x, h => by
    simp only [RArgs.mutIdx, List.mem_cons] at h
    rcases h with rfl | h
    · simp [RArgs.modeW]
    · have := RArgs.mutIdx_modeW as (j + 1) x h
      refine ⟨by omega, ?_⟩
      rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.modeW] using this.2

/-- The in-place components of a callee are its `&mut` parameters, which are not owned. -/
theorem _root_.Millipede.RArgs.mutIdx_owns {varTypes : List Ty} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j x : Nat), x ∈ as.mutIdx j →
      j ≤ x ∧ as.owns.getD (x - j) false = false
  | _, _, .nil, _, _, h => by simp [RArgs.mutIdx] at h
  | _, _, .own _ as, j, x, h | _, _, .shr _ as, j, x, h => by
    have := RArgs.mutIdx_owns as (j + 1) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.owns] using this.2
  | _, _, .mut _ as, j, x, h => by
    simp only [RArgs.mutIdx, List.mem_cons] at h
    rcases h with rfl | h
    · simp [RArgs.owns]
    · have := RArgs.mutIdx_owns as (j + 1) x h
      refine ⟨by omega, ?_⟩
      rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.owns] using this.2

theorem callTl_ok {varTypes ps os : List Ty} (r : Ty) (as : RArgs varTypes ps os) (locs : List Loc) :
    (callTl r as).Ok as.modeW locs := by
  intro c hc
  have := RArgs.mutIdx_modeW as 0 c.1 (List.of_mem_zip hc).1
  simpa using this.2

/-- The components the callee's tail mode leaves in place are the `&mut` argument places. -/
theorem _root_.Millipede.RArgs.compAt_of {varTypes : List Ty} {S : List SI} {env : Env varTypes} {m : Heap}
    {bp' : Nat} {SS : List SI} (bs : List UInt8) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (j o b : Nat), as.ConvOk S env cs →
      (∀ i, SS.getD (j + i) default = (as.semS bp' S env cs o).getD i default) →
      (∀ c ∈ (as.mutIdx j).zip ((tupOffs os b).zip (os.map Ty.size)),
        slice bs c.2.1 ((SS.getD c.1 default).lim c.2.2) =
          rdS m (SS.getD c.1 default) ((SS.getD c.1 default).lim c.2.2)) →
      as.CompAt S env m (slice bs b (Ty.tup os).size)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, cs, j, o, b, hcv, hal, hc =>
    RArgs.compAt_of bs as cs.tail (j + 1) (o + t.size) b hcv (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .shr p as, cs, j, o, b, hcv, hal, hc =>
    RArgs.compAt_of bs as cs.tail (j + 1) (o + refW (cs.headD false)) b hcv.2 (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .mut (t := t) (os := os') p as, cs, j, o, b, hcv, hal, hc => by
    have hs := sndOff_add_le t (Ty.tup os')
    have hf := fst_le_sndOff t (Ty.tup os')
    simp only [RArgs.mutIdx, tupOffs, List.map_cons, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp] at hc
    obtain ⟨h0, hc⟩ := hc
    have e := hal 0
    rw [Nat.add_zero] at e
    simp only [e] at h0
    have e0 : (RArgs.semS bp' S env (RArgs.mut p as) cs o).getD 0 default =
        p.argSIc (cs.headD false) S env := rfl
    rw [e0] at h0
    have h0' : slice bs (tupOffs (t :: os') b).head! ((p.argSI S env).sz t) =
        rdS m (p.argSI S env) ((p.argSI S env).sz t) := by
      rw [← Place.argSIc_rdS hcv.1, ← Place.argSIc_sz hcv.1]; exact h0
    have hsz := (p.argSI S env).sz_le t
    refine ⟨?_, ?_⟩
    · rw [slice_slice bs b (Ty.tup (t :: os')).size 0 _
        (by simp only [Nat.zero_add]; show _ ≤ (Ty.pair t (Ty.tup os')).size; omega), Nat.add_zero]
      exact h0'
    · rw [slice_slice bs b (Ty.tup (t :: os')).size _ _ hs]
      exact RArgs.compAt_of bs as cs.tail (j + 1) (o + refW (cs.headD false)) _ hcv.2 (fun i => by
        rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc

/-! ## The sequential write-backs -/

theorem _root_.Millipede.Place.backOk_eqExcept {varTypes : List Ty} {k : Nat} {path : List Sel} {t : Ty}
    (q : Place varTypes t) (hq : q.IdxAvoids k ⟨true, path⟩) {env env' : Env varTypes} (he : EqExcept k env env')
    (v : t.carrier) (h : q.backOk env v) : q.backOk env' v := by
  cases q with
  | range q lo len => intro j hj; rw [← len.denote_eqExcept hq.2.2 he] at hj; exact h j hj
  | rangeS m lo len => intro j hj; rw [← len.denote_eqExcept hq.2 he] at hj; exact h j hj
  | _ => trivial

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}

/-- The handed-back values of the `&mut` arguments that are variables passed on whole are views of
those variables' extents. The callee's exact hand-back condition provides this. -/
def _root_.Millipede.RArgs.ViewBack {varTypes : List Ty} (S : List SI) (env : Env varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → (Ty.tup os).carrier → Prop
  | _, _, .nil, _ => True
  | _, _, .own _ as, vs => as.ViewBack S env vs
  | _, _, .shr _ as, vs => as.ViewBack S env vs
  | _, _, .mut (t := t) p as, vs =>
    (p.isVarAt p.root = true → ∀ e, (p.argSI S env).ext = some e → ViewOK t vs.1 e) ∧
      as.ViewBack S env vs.2

/-- After the call, the caller's memory represents the sequential lens write-backs. Each `&mut`
argument place's storage holds its handed-back component, which for a slice means its full cells,
and nothing else below the watermark changed. The later argument places are where they were at
the call, because the borrow checker separates them, and their obligations still hold. -/
theorem writeBack_rel (hl : Lay bp n varTypes locs S W) (hbn : bp + n ≤ UInt64.size) (m : Heap) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (env : Env varTypes) (m₀ : Heap)
      (vs : (Ty.tup os).carrier) (TB : List UInt8) (prev : List (Nat × (Nat × Nat))),
      MEnvRel m₀ bp env locs S → as.MutGood locs S env → as.ExtOk S → as.Sep → as.mutW W →
      as.mutOk prev = true → as.backOk env vs → as.ViewBack S env vs →
      Data.reprBytes vs TB → as.CompAt S env m TB →
      (∀ a, a < bp + n → ¬ as.InMut S env a → m (UInt64.ofNat a) = m₀ (UInt64.ofNat a)) →
      MEnvRel m bp (as.writeBack env vs) locs S
  | _, _, .nil, env, m₀, _, _, _, henv, _, _, _, _, _, _, _, _, _, hm =>
    henv.congr fun x hx => hm x (hl.vis_lt hx) id
  | _, _, .own _ as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo, hbk, hvb, hvs, hc, hm =>
    writeBack_rel hl hbn m as env m₀ vs TB prev henv hg hx.2 hsep hw hmo hbk hvb hvs hc hm
  | _, _, .shr _ as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo, hbk, hvb, hvs, hc, hm =>
    writeBack_rel hl hbn m as env m₀ vs TB prev henv hg hx.2 hsep.2 hw hmo hbk hvb hvs hc hm
  | _, _, .mut (t := t) (os := os') p as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo,
      hbk, hvb, hvs, hc, hm => by
    obtain ⟨hgp, hg⟩ := hg
    simp only [RArgs.mutOk, Bool.and_eq_true] at hmo
    have hpb := (p.arg_get' hl henv hgp hx.1).1
    obtain ⟨hv1, hv2⟩ := pair_repr vs TB hvs
    -- the memory with only this place updated
    let m₁ : Heap := fun x =>
      if (p.argSI S env).In t x.toNat then m x else m₀ x
    have hm₁ : ∀ a, a < UInt64.size → m₁ (UInt64.ofNat a) =
        if (p.argSI S env).In t a then m (UInt64.ofNat a)
        else m₀ (UInt64.ofNat a) :=
      fun a ha => by simp only [m₁, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]
    have henv₁ := p.arg_set' hl henv hbn hgp hx.1 hw.1 m₁ vs.1 hbk.1 hvb.1
      (fun a ha hn => by rw [hm₁ a (by omega), ite_eq_right hn]) _ hv1
      (by
        rw [rdS_congr (h' := m₁) (h := m) fun i hi => by
          have := hpb.lt (SI.In_at hi)
          rw [hm₁ _ (by omega), ite_eq_left (SI.In_at hi)]]
        rw [slice_slice TB 0 t.size 0 _ (by have := (p.argSI S env).sz_le t; omega), Nat.add_zero]
        exact hc.1)
    -- the later places are where they were
    have he : EqExcept p.root env (p.set env vs.1) := p.set_eqExcept env vs.1
    have hav := hsep.1
    have hmut : ∀ {ps₂ os₂ : List Ty} (bs : RArgs varTypes ps₂ os₂), bs.Avoids p.root ⟨true, p.path⟩ →
        (∀ a, bs.InMut S (p.set env vs.1) a ↔ bs.InMut S env a) ∧
        (∀ TB', bs.CompAt S env m TB' → bs.CompAt S (p.set env vs.1) m TB') := by
      intro ps₂ os₂ bs hbs
      induction bs with
      | nil => exact ⟨fun _ => Iff.rfl, fun _ h => h⟩
      | own _ _ ih => exact ih hbs.2
      | shr _ _ ih => exact ih hbs.2
      | «mut» q _ ih =>
        obtain ⟨ih1, ih2⟩ := ih hbs.2
        refine ⟨fun a => ?_, fun TB' h => ⟨by rw [← q.argSI_eqExcept hbs.1.1 he]; exact h.1, ih2 _ h.2⟩⟩
        simp only [RArgs.InMut]; rw [← q.argSI_eqExcept hbs.1.1 he, ih1]
    have hgood : ∀ {ps₂ os₂ : List Ty} (bs : RArgs varTypes ps₂ os₂) (rs : List (Nat × (Nat × Nat))),
        (p.root, p.setWin) ∈ rs →
        bs.Avoids p.root ⟨true, p.path⟩ → bs.MutGood locs S env → bs.mutOk rs = true →
        bs.MutGood locs S (p.set env vs.1) := by
      intro ps₂ os₂ bs rs hrs hbs hgb hmb
      induction bs generalizing rs with
      | nil => trivial
      | own _ _ ih => exact ih rs hrs hbs.2 hgb hmb
      | shr _ _ ih => exact ih rs hrs hbs.2 hgb hmb
      | «mut» q _ ih =>
        simp only [RArgs.mutOk, Bool.and_eq_true] at hmb
        obtain ⟨⟨hcq, hLq, hokq, hnhq, hnsq⟩, hgb⟩ := hgb
        refine ⟨⟨hcq, hLq, ?_, hnhq, hnsq⟩,
          ih ((q.root, q.setWin) :: rs) (List.mem_cons_of_mem _ hrs) hbs.2 hgb hmb.2⟩
        by_cases hr : q.root = p.root
        · -- an earlier write on the same root: the cells of `q` are apart from its window
          have h := List.all_eq_true.mp hmb.1 _ hrs
          simp only [hr, bne_self_eq_false, Bool.false_or] at h
          exact p.ok_of_slotsAway env vs.1 hgp.2.2.1 q hr h hbs.1.1 hokq
        · exact q.ok_eqExcept (Or.inl hr) hbs.1.1 he hokq
    have hback : ∀ {ps₂ os₂ : List Ty} (bs : RArgs varTypes ps₂ os₂) (ws : (Ty.tup os₂).carrier),
        bs.Avoids p.root ⟨true, p.path⟩ → bs.backOk env ws → bs.backOk (p.set env vs.1) ws := by
      intro ps₂ os₂ bs ws hbs hb
      induction bs with
      | nil => trivial
      | own _ _ ih => exact ih ws hbs.2 hb
      | shr _ _ ih => exact ih ws hbs.2 hb
      | «mut» q _ ih => exact ⟨q.backOk_eqExcept hbs.1.1 he _ hb.1, ih ws.2 hbs.2 hb.2⟩
    have hvback : ∀ {ps₂ os₂ : List Ty} (bs : RArgs varTypes ps₂ os₂) (ws : (Ty.tup os₂).carrier),
        bs.Avoids p.root ⟨true, p.path⟩ → bs.ViewBack S env ws → bs.ViewBack S (p.set env vs.1) ws := by
      intro ps₂ os₂ bs ws hbs hb
      induction bs with
      | nil => trivial
      | own _ _ ih => exact ih ws hbs.2 hb
      | shr _ _ ih => exact ih ws hbs.2 hb
      | «mut» q _ ih =>
        exact ⟨by rw [← q.argSI_eqExcept hbs.1.1 he]; exact hb.1, ih ws.2 hbs.2 hb.2⟩
    exact writeBack_rel hl hbn m as (p.set env vs.1) m₁ vs.2 _ ((p.root, p.setWin) :: prev) henv₁
      (hgood as ((p.root, p.setWin) :: prev) (List.mem_cons_self) hav hg hmo.2) hx.2 hsep.2 hw.2 hmo.2
      (hback as vs.2 hav hbk.2) (hvback as vs.2 hav hvb.2) hv2
      ((hmut as hav).2 _ hc.2)
      (fun a ha hn => by
        rw [(hmut as hav).1] at hn
        rw [hm₁ a (by omega)]
        split
        · rfl
        · rename_i hin
          exact hm a ha fun h => h.elim hin hn)

end

/-! ## The write-back condition of slice arguments, from the callee's hand-back condition -/

theorem _root_.Millipede.RArgs.views_succ {varTypes : List Ty} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j : Nat),
      as.views (j + 1) = (as.views j).map fun c => (c.1 + 1, c.2)
  | _, _, .nil, _ => rfl
  | _, _, .own _ as, j => RArgs.views_succ as (j + 1)
  | _, _, .shr p as, j => by
    simp only [RArgs.views, RArgs.views_succ as (j + 1), List.map_append]; split <;> simp
  | _, _, .mut p as, j => by
    simp only [RArgs.views, RArgs.views_succ as (j + 1), List.map_append]; split <;> simp

/-- The write-back conditions of the slice arguments follow from what the callee's hand-back
condition gives for each `&mut` slice parameter. -/
theorem _root_.Millipede.RArgs.backOk_of {varTypes : List Ty} (env : Env varTypes) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (vs : (Ty.tup os).carrier)
      (pre : List (Option (List Bool))), as.ok env →
      (∀ i, (i, true) ∈ as.views 0 → ∀ len, OccsFull len ((as.denote env).occsAt i) →
        CompFull len ((as.denote env).occsLen ((as.mutIdx 0).filter (i < ·))) (pre ++ Data.occs vs)) →
      as.backOk env vs
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own a as, vs, pre, hok, h => RArgs.backOk_of env as vs pre hok fun i hi len hF => by
      have hmem : (i + 1, true) ∈ (RArgs.own a as).views 0 := by
        simp only [RArgs.views, RArgs.views_succ]; exact List.mem_map.mpr ⟨_, hi, rfl⟩
      have := h (i + 1) hmem len hF
      simpa [RArgs.denote, RArgs.mutIdx, RArgs.mutIdx_succ, List.filter_map, Function.comp_def,
        Env.occsLen] using this
  | _, _, .shr q as, vs, pre, hok, h => RArgs.backOk_of env as vs pre hok.2 fun i hi len hF => by
      have hmem : (i + 1, true) ∈ (RArgs.shr q as).views 0 := by
        simp only [RArgs.views, RArgs.views_succ, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨_, hi, rfl⟩)
      have := h (i + 1) hmem len hF
      simpa [RArgs.denote, RArgs.mutIdx, RArgs.mutIdx_succ, List.filter_map, Function.comp_def,
        Env.occsLen] using this
  | _, _, .mut (t := t) (os := os') p as, vs, pre, hok, h => by
    obtain ⟨v, vs'⟩ := vs
    have e : Data.occs (α := (Ty.tup (t :: os')).carrier) (v, vs') = Data.occs v ++ Data.occs vs' :=
      Data.occs_pair v vs'
    refine ⟨?_, RArgs.backOk_of env as vs' (pre ++ Data.occs v) hok.2 fun i hi len hF => ?_⟩
    · -- the slice's handed-back view is the last component of a full one
      have hP : ((RArgs.mut p as).denote env).occsLen
          (((RArgs.mut p as).mutIdx 0).filter (0 < ·)) = (Data.occs vs').length := by
        have hfilt : ((as.mutIdx 0).map (· + 1)).filter (0 < ·) = (as.mutIdx 0).map (· + 1) := by
          rw [List.filter_eq_self]; intro x hx
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp
        simp only [RArgs.mutIdx, RArgs.mutIdx_succ, RArgs.denote, List.filter_cons,
          Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfilt, Env.occsLen_cons, RArgs.occs_length env as vs']
      have gen : ∀ {T : Ty} {N : Nat} (v' : Slots T.carrier N), Data.occs v' = Data.occs v →
          ∀ bound, OccsFull bound (((RArgs.mut p as).denote env).occsAt 0) → p.isRange = true →
          ∀ k, k < bound → v'.isFull k = true := by
        intro T N v' hv' bound hF hr k hk
        have := h 0 (by simp [RArgs.views, hr]) _ hF
        rw [hP, e, ← hv', Slots.occs_eq] at this
        simp only [List.singleton_append] at this
        obtain ⟨l, hl, hf⟩ := compFull_split this
        simp only [Option.some.injEq] at hl
        rw [← Slots.getD_occ, hl]; exact hf k hk
      cases p with
      | @range T N q lo len =>
        have hfit := hok.1.2
        exact gen v rfl _ ⟨_, Slots.occs_eq _, fun k hk => by
            rw [Slots.getD_occ]; simp only [Place.get, vview_isFull]; simp; omega⟩ rfl
      | @rangeS T N m lo len =>
        exact gen v rfl _ ⟨_, Slots.occs_eq _, fun k hk => by
            rw [Slots.getD_occ]; exact sview_full _ hok.1.1 hok.1.2 hk⟩ rfl
      | _ => trivial
    · have hmem : (i + 1, true) ∈ (RArgs.mut p as).views 0 := by
        simp only [RArgs.views, RArgs.views_succ, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨_, hi, rfl⟩)
      have := h (i + 1) hmem len hF
      rw [e, ← List.append_assoc] at this
      simpa [RArgs.denote, RArgs.mutIdx, RArgs.mutIdx_succ, List.filter_map, Function.comp_def,
        Env.occsLen] using this

/-! ## The case lemma -/

section
variable {run : RunSetting}

theorem MHyp.callRefK {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u} {tm : Tl}
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame}
    {h : Heap} {w : World} (H : MHyp run (.callRefB name req body args k) tm shape d env f h w) :
    ArmOk (.callRefB name req body args k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2, avoids := fun _ _ h => h.2 }

/-- An argument's run-time knowledge starts at or above `D` when its root's storage does. -/
theorem _root_.Millipede.Place.argSI_above {D : Nat} {varTypes : List Ty} {t : Ty} (p : Place varTypes t)
    (S : List SI) (env : Env varTypes) (hr : (S.getD p.root default).Above D) :
    (p.argSI S env).Above D := by
  have hA := placeA_above p S env hr
  cases p with
  | range q lo len =>
    have := placeA_above q S env hr
    exact ⟨by simp only [Place.argSI]; omega, fun _ _ e => by simp [Place.argSI] at e⟩
  | pair2 q i j =>
    have := placeA_above q S env hr
    refine ⟨by simp only [Place.argSI, pairSI]; omega, fun _ _ e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e; omega
  | rangeS m lo len =>
    have := hr.1
    exact ⟨by simp only [Place.argSI]; simp only [Place.root] at this; omega,
      fun _ _ e => by simp [Place.argSI] at e⟩
  | pair2S m i j =>
    have := hr.1
    refine ⟨by simp only [Place.argSI, pairSI]; simp only [Place.root] at this; omega, fun _ _ e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e
    simp only [Place.root] at this; omega
  | var m => exact ⟨hA, fun _ _ e => by simp [Place.argSI] at e⟩
  | field => exact ⟨hA, fun _ _ e => by simp [Place.argSI] at e⟩
  | index => exact ⟨hA, fun _ _ e => by simp [Place.argSI] at e⟩
  | slot => exact ⟨hA, fun _ _ e => by simp [Place.argSI] at e⟩

theorem _root_.Millipede.Place.argSIc_above {D : Nat} {varTypes : List Ty} {t : Ty} (c : Bool)
    (p : Place varTypes t) (S : List SI) (env : Env varTypes) (hr : (S.getD p.root default).Above D) :
    (p.argSIc c S env).Above D := by
  have h := p.argSI_above S env hr
  unfold Place.argSIc; split
  · exact ⟨h.1, fun _ _ e => by simp only [Option.some.injEq, Prod.mk.injEq] at e; have := h.1; omega⟩
  · exact h

/-- The callee's parameters start at or above `D` when the callee's base and every argument's root
do. -/
theorem _root_.Millipede.RArgs.semS_above {D bp' : Nat} {varTypes : List Ty} {S : List SI} {env : Env varTypes}
    (hS : ∀ {t : Ty} (p : Place varTypes t), (S.getD p.root default).Above D) (hb : D ≤ bp') :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o : Nat),
      Above D (as.semS bp' S env cs o)
  | _, _, .nil, _, _ => fun _ h => by cases h
  | _, _, .own _ as, cs, o => (RArgs.semS_above hS hb as _ _).cons (SI.Above.base hb o)
  | _, _, .shr p as, cs, o | _, _, .mut p as, cs, o =>
    (RArgs.semS_above hS hb as _ _).cons (p.argSIc_above _ S env (hS p))

theorem semS_hole {varTypes : List Ty} {S : List SI} {env : Env varTypes} {bp' : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o i : Nat),
      ((as.semS bp' S env cs o).getD i default).hole = none
  | _, _, .nil, _, _, _ => rfl
  | _, _, .own _ as, cs, o, i | _, _, .shr _ as, cs, o, i | _, _, .mut _ as, cs, o, i => by
    cases i with
    | zero => first | rfl | exact Place.argSIc_hole
    | succ i => simp only [RArgs.semS, List.getD_cons_succ]; exact semS_hole as _ _ i

/-- The view lists of the arguments after one more parameter. -/
theorem views_mem_succ {varTypes : List Ty} {ps os : List Ty} (as : RArgs varTypes ps os) {i : Nat} {m : Bool}
    (hm : (i, m) ∈ as.views 0) (l : List (Nat × Bool)) : (i + 1, m) ∈ l ++ as.views 1 := by
  rw [RArgs.views_succ]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

theorem getD_tail (cs : List Bool) (i : Nat) : cs.tail.getD i false = cs.getD (i + 1) false := by
  cases cs <;> simp

/-- A set flag of the convention `as.conv vs j` is a parameter that `vs` accepts. -/
theorem _root_.Millipede.RArgs.conv_getD {varTypes : List Ty} (vs : Nat → Bool) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j i : Nat), (as.conv vs j).getD i false = true →
      vs (j + i) = true
  | _, _, .nil, _, _, h => by simp [RArgs.conv] at h
  | _, _, .own _ as, j, i, h | _, _, .shr _ as, j, i, h | _, _, .mut _ as, j, i, h => by
    cases i with
    | zero =>
      simp only [RArgs.conv, List.getD_cons_zero, Bool.and_eq_true] at h
      simp_all
    | succ i =>
      simp only [RArgs.conv, List.getD_cons_succ] at h
      have := RArgs.conv_getD vs as (j + 1) i h
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-- A callee's parameter with an extent is a slice argument, a parameter that the convention
passes as two addresses, or a view passed on whole. For a view passed on whole, the caller's
`RArgs.VSafe` requires the callee to use the parameter through its elements, and for `&mut` also
to hand it back exactly. -/
theorem semS_ext {varTypes : List Ty} {S : List SI} {env : Env varTypes} {bp' : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o i : Nat), as.ConvOk S env cs →
      ((as.semS bp' S env cs o).getD i default).ext ≠ none →
      (∃ m, (i, m) ∈ as.views 0) ∨ cs.getD i false = true ∨
        ∃ x, (S.getD x default).ext ≠ none ∧
          ∀ vok mok j, as.VSafe x vok mok j = true → vok (j + i) = true ∨ mok (j + i) = true
  | _, _, .nil, _, _, _, _, h => absurd rfl h
  | _, _, .own (t := t) _ as, cs, o, i, hcv, h => by
    cases i with
    | zero => exact absurd rfl h
    | succ i =>
      simp only [RArgs.semS, List.getD_cons_succ] at h
      rcases semS_ext as cs.tail _ i hcv h with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
      · exact Or.inl ⟨m, by simpa [RArgs.views] using views_mem_succ as hm []⟩
      · exact Or.inr (Or.inl (by rwa [getD_tail] at hp))
      · refine Or.inr (Or.inr ⟨x, hxe, fun vok mok j h' => ?_⟩)
        simp only [RArgs.VSafe, Bool.and_eq_true] at h'
        have := hv vok mok (j + 1) h'.2; rwa [show j + 1 + i = j + (i + 1) by omega] at this
  | _, _, .shr p as, cs, o, i, hcv, h | _, _, .mut p as, cs, o, i, hcv, h => by
    cases i with
    | zero =>
      cases hc : cs.headD false
      · have hcs : (false && !p.isPair2) = false := rfl
        simp only [RArgs.semS, List.getD_cons_zero, hc, Place.argSIc_of_not hcs] at h
        cases p with
        | range =>
          simp only [RArgs.views, Place.isRange, ↓reduceIte]
          exact Or.inl ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
        | rangeS =>
          simp only [RArgs.views, Place.isRange, ↓reduceIte]
          exact Or.inl ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
        | pair2 => have := hcv.1.1 rfl; rw [hc] at this; cases this
        | pair2S => have := hcv.1.1 rfl; rw [hc] at this; cases this
        | var m =>
          refine Or.inr (Or.inr ⟨m.idx, by simpa [Place.argSI] using h,
            fun vok mok j h' => ?_⟩)
          simp only [RArgs.VSafe, Place.VSafe, Place.isVarAt, beq_self_eq_true, Bool.not_true,
            Bool.and_false, Bool.true_and, Bool.false_or, Bool.and_eq_true] at h'
          simp [h'.1]
        | _ => exact absurd rfl h
      · exact Or.inr (Or.inl (by cases cs <;> simp_all))
    | succ i =>
      simp only [RArgs.semS, List.getD_cons_succ] at h
      rcases semS_ext as cs.tail _ i hcv.2 h with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
      · exact Or.inl ⟨m, by simp only [RArgs.views]; exact views_mem_succ as hm _⟩
      · exact Or.inr (Or.inl (by rwa [getD_tail] at hp))
      · refine Or.inr (Or.inr ⟨x, hxe, fun vok mok j h' => ?_⟩)
        simp only [RArgs.VSafe, Bool.and_eq_true] at h'
        have := hv vok mok (j + 1) h'.2; rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-- A contiguous place of a pair type that is not a pair reference has no extent. -/
theorem _root_.Millipede.Place.argSI_ext_pair {varTypes : List Ty} {t : Ty} {locs : List Loc} {S : List SI}
    {env : Env varTypes} {h : Heap} {bp : Nat}
    (henv : MEnvRel h bp env locs S) (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (ht : t.pairTy = true) (hp2 : p.isPair2 = false) : (p.argSI S env).ext = none := by
  obtain ⟨sh, hsh, -⟩ := Ty.pairTy_shape ht
  cases p with
  | var m =>
    cases he : (S.getD m.idx default).ext with
    | none => simpa [Place.argSI] using he
    | some e =>
      exfalso
      have hs : (S.getD m.idx default).snd = none := hnp (by simp [Place.isVarAt, Place.root])
      obtain ⟨_, _, _, hvo⟩ := (henv.get m hg.2.2.2.2).1
      obtain ⟨cnt, len, sh', hsl, -⟩ := hvo e he hs
      rw [hsh] at hsl; cases hsl
  | range => exact absurd hsh (slots_not_prod _ _ _)
  | rangeS => exact absurd hsh (slots_not_prod _ _ _)
  | pair2 => simp [Place.isPair2] at hp2
  | pair2S => simp [Place.isPair2] at hp2
  | _ => rfl

/-- The arguments of an accepted call suit the callee's convention. -/
theorem _root_.Millipede.RArgs.convOk_of {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {env : Env varTypes} {h : Heap} {bp n : Nat} (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) (vs : Nat → Bool) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j : Nat), as.Good locs S env → as.ExtOk S →
      as.pairConv (as.conv vs j) = true → as.ConvOk S env (as.conv vs j)
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own _ as, j, hg, hx, hpc => RArgs.convOk_of hl henv vs as (j + 1) hg.2 hx.2 hpc
  | _, _, .shr p as, j, hg, hx, hpc | _, _, .mut p as, j, hg, hx, hpc => by
    simp only [RArgs.pairConv, RArgs.conv, List.headD_cons, List.tail_cons, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at hpc
    refine ⟨⟨fun hp => ?_, fun hc hp => ?_⟩, RArgs.convOk_of hl henv vs as (j + 1) hg.2 hx.2 hpc.2⟩
    · simpa [RArgs.conv, hp] using hpc.1
    · simp only [RArgs.conv, List.headD_cons, Bool.and_eq_true] at hc
      exact ⟨hc.1, p.argSI_ext_pair henv hg.1 hx.1 hc.1 hp⟩

/-- The handed-back values of the views passed on whole are views of the same extents, if they
have the views' occupancies. -/
theorem _root_.Millipede.RArgs.viewBack_of {varTypes : List Ty} {S : List SI} {env : Env varTypes} {h : Heap}
    {bp n : Nat} {locs : List Loc} {W : List Bool} (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (vs : (Ty.tup os).carrier), as.ExtOk S →
      (∀ x, (S.getD x default).ext ≠ none → as.WholeP x (· = env.occsAt x) vs) →
      as.ViewBack S env vs
  | _, _, .nil, _, _, _ => trivial
  | _, _, .own _ as, vs, hxo, hx => RArgs.viewBack_of hl henv as vs hxo.2 hx
  | _, _, .shr _ as, vs, hxo, hx => RArgs.viewBack_of hl henv as vs hxo.2 hx
  | _, _, .mut p as, vs, hxo, hx => by
    refine ⟨fun hv e he => ?_, RArgs.viewBack_of hl henv as vs.2 hxo.2 fun x h' => (hx x h').2⟩
    have hs := hxo.1 hv
    obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have he' : (S.getD m.idx default).ext = some e := by simpa [Place.argSI] using he
    have hW : Data.occs vs.1 = env.occsAt m.idx := (hx m.idx (by rw [he']; nofun)).1 (by simp [Place.isVarAt])
    rw [Env.occsAt_get] at hW
    obtain ⟨_, _, _, hvo⟩ := (henv.get m ((hl.var m).ns_of_ext (Or.inl (by rw [he']; nofun)))).1
    exact ViewOK.of_occs (hvo e he' hs) hW

/-- A `&mut` argument that is the view itself is allowed by `RArgs.VSafe` only with `mok`. -/
theorem _root_.Millipede.RArgs.vsafe_mok {varTypes : List Ty} {x : Nat} {vok mok : Nat → Bool} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j j' : Nat), as.VSafe x vok mok j = true →
      j' ∈ as.mutVarAt x 0 → mok (j + j') = true
  | _, _, .nil, _, _, _, h => by simp [RArgs.mutVarAt] at h
  | _, _, .own _ as, j, j', hk, h | _, _, .shr _ as, j, j', hk, h => by
    simp only [RArgs.VSafe, Bool.and_eq_true] at hk
    simp only [RArgs.mutVarAt, RArgs.mutVarAt_succ] at h
    obtain ⟨j'', hj'', rfl⟩ := List.mem_map.mp h
    have := RArgs.vsafe_mok as (j + 1) j'' hk.2 hj''
    rwa [show j + 1 + j'' = j + (j'' + 1) by omega] at this
  | _, _, .mut p as, j, j', hk, h => by
    simp only [RArgs.VSafe, Bool.and_eq_true, Bool.or_eq_true] at hk
    simp only [RArgs.mutVarAt, RArgs.mutVarAt_succ, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i hv
        simp only [List.mem_singleton] at h; subst h
        rcases hk.1 with hk1 | ⟨_, hb'⟩
        · simp [Place.VSafe, hv] at hk1
        · simpa using hb'
      · simp at h
    · obtain ⟨j'', hj'', rfl⟩ := List.mem_map.mp h
      have := RArgs.vsafe_mok as (j + 1) j'' hk.2 hj''
      rwa [show j + 1 + j'' = j + (j'' + 1) by omega] at this

/-- The write-backs of a call leave a variable no argument is rooted at unchanged. -/
theorem _root_.Millipede.RArgs.writeBack_get_ne {varTypes : List Ty} {s : Ty} (m : Mem s varTypes) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (env : Env varTypes) (vs : (Ty.tup os).carrier),
      as.noAddr m.idx = true → (as.writeBack env vs).get m = env.get m
  | _, _, .nil, _, _, _ => rfl
  | _, _, .own _ as, env, vs, h | _, _, .shr _ as, env, vs, h => by
    simp only [RArgs.noAddr, Bool.and_eq_true] at h
    first | exact RArgs.writeBack_get_ne m as env vs h | exact RArgs.writeBack_get_ne m as env vs h.2
  | _, _, .mut p as, env, vs, h => by
    simp only [RArgs.noAddr, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [RArgs.writeBack]
    rw [RArgs.writeBack_get_ne m as _ vs.2 h.2]
    exact Place.get_set_ne p env vs.1 m (Ne.symm h.1)

/-- A flag list's entry with default `true` is `false` only for an entry that is there, so its
entry with default `false` is `false` too. -/
theorem owns_getD_of {l : List Bool} {i : Nat} (h : l.getD i true = false) : l.getD i false = false := by
  simp only [List.getD_eq_getElem?_getD] at *
  cases e : l[i]? <;> simp_all

/-- A reference call's parameter that `slotW` puts in frame slots as its value is owned: a marked
reference parameter is one address, at `aref`. -/
theorem _root_.Millipede.RArgs.slotW_isSlot {varTypes : List Ty} {wp : Nat → Bool} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o j : Nat), as.WordOk wp cs j →
      ∀ i, ((slotW wp (as.locs cs o) j).getD i default).isSlot = true → as.owns.getD i false = true
  | _, _, .nil, _, _, _, _, i, h => by simp [RArgs.locs, slotW] at h; cases h
  | _, _, .own _ as, cs, o, j, hwp, 0, _ => rfl
  | _, _, .own _ as, cs, o, j, hwp, i + 1, h
  | _, _, .shr _ as, cs, o, j, hwp, i + 1, h
  | _, _, .mut _ as, cs, o, j, hwp, i + 1, h => by
    simp only [RArgs.locs, slotW, List.getD_cons_succ, RArgs.owns] at h ⊢
    exact as.slotW_isSlot cs.tail _ (j + 1) (hwp.tail rfl rfl) i h
  | _, _, .shr _ as, cs, o, j, hwp, 0, h
  | _, _, .mut _ as, cs, o, j, hwp, 0, h => by
    simp only [RArgs.locs, slotW, List.getD_cons_zero] at h
    cases hj : wp j
    · simp only [hj, Bool.false_eq_true, ite_false] at h; unfold refLocC at h; split at h <;> cases h
    · have hc := hwp.ref rfl hj
      simp only [hj, ite_true, hc, refLocC, Bool.false_eq_true, ite_false, Loc.toW_ref] at h
      cases h

/-- The frame of a callee that is passed the arguments `args` of a reference call from the caller's
frame `shape`: the callee's region starts at the caller's watermark, the parameters that fit a word
live in frame slots, and the others lie on top of the storage of the caller's variables they refer
to. -/
def FrameShape.refCallee (shape : FrameShape) {varTypes ps os : List Ty} (args : RArgs varTypes ps os)
    (wordParam : Nat → Bool) (conv : List Bool) (env : Env varTypes) (frameBytes : Nat) : FrameShape :=
  { locations := slotW wordParam (args.locs conv 0) 0
    slotInfo := args.semS (shape.frameBase + shape.frameBytes) shape.slotInfo env conv 0
    writable := args.modeW
    frameBase := shape.frameBase + shape.frameBytes
    frameBytes := frameBytes }

/-- `omega` on goals about a reference call's callee frame, whose fields it reads through
`FrameShape.refCallee`. -/
local macro "omega_callee" : tactic =>
  `(tactic| first | omega | (simp only [FrameShape.refCallee] at *; omega))

/-- Proof-only evidence: the static facts about a reference call's arguments that the soundness
case derives once from its hypotheses. Each argument is well formed for the caller's storage, its
slice views go only to a callee that uses them through their elements, and the arguments the callee
takes as words are words under the call's convention. -/
structure CallRefArgFacts {varTypes ps os : List Ty} {r : Ty} (shape : FrameShape) (env : Env varTypes)
    (body : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) : Prop where
  /-- every argument place is well formed for the caller's variables -/
  good : RArgs.Good shape.locations shape.slotInfo env args
  /-- every argument that views an extern-owned buffer can be passed -/
  extOk : RArgs.ExtOk shape.slotInfo args
  /-- the callee uses each view argument only through its elements, and hands a mutable one back
  with the occupancy it came with -/
  views : ∀ (i : Nat) (m : Bool), (i, m) ∈ args.views 0 → body.VSafe i (callTl r args) = true ∧
    (m = true → body.HBv i ((args.mutIdx 0).filter (i < ·)) = true)
  /-- the call's convention fits the arguments' storage -/
  conv : RArgs.ConvOk shape.slotInfo env args (callConv body args)
  /-- the parameters the callee takes as words are word arguments under the convention -/
  wordOk : RArgs.WordOk (RArgs.wp body args) args (callConv body args) 0

/-- A reference call whose arguments the checker accepted has the static facts `CallRefArgFacts`
in every state satisfying its hypotheses. -/
theorem CallRefArgFacts.of {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    (H : MHyp run (.callRefB name req body args k) tm shape d env f h w)
    (hm : args.memOk = true) (hvw : args.viewsOk body = true) : CallRefArgFacts shape env body args := by
  have hg := args.good_of (locs := shape.locations) hm H.lawful.1 H.safe.1 (fun i H' h' => (H.hole i H' h').1)
    fun i hs => by have := (H.sl.na i hs).1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1
  have hxo : args.ExtOk shape.slotInfo := RArgs.extOk_of H.lay H.vs args 0 fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1
  refine ⟨hg, hxo, ?_, args.convOk_of H.lay H.envRel _ 0 hg hxo (by
    simp only [RArgs.viewsOk, Bool.and_eq_true] at hvw; exact hvw.2), fun i hi => ?_⟩
  · intro i m hm
    simp only [RArgs.viewsOk, Bool.and_eq_true] at hvw
    have := List.all_eq_true.mp hvw.1 _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, fun e => this.2.resolve_left (by simp [e])⟩
  · simp only [RArgs.wp, Exp.wordParam, Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hi
    rcases hi with hi | hi
    · exact .inl ⟨hi.1.1.2, hi.2⟩
    · exact .inr ⟨hi.1.2, hi.2⟩

/-- Proof-only evidence: the state after a reference call's argument code, which copies the owned
arguments into the callee's region at the watermark and loads the word arguments into slots. The
frame base and the memory outside that region are unchanged, the caller's variables are still
represented, and the region with the slots represents the callee's parameters. -/
structure CallRefPassed (run : RunSetting) {varTypes ps os : List Ty} {r : Ty} (shape : FrameShape)
    (env : Env varTypes) (body : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (f : Frame) (h : Heap) (f₁ : Frame) (h₁ : Heap) : Prop where
  /-- the argument code runs from `f, h` to `f₁, h₁` -/
  runs : Runs run (rargsPass (args.wp body) args (callConv body args) shape.locations shape.frameBytes)
    f h f₁ h₁
  /-- the base pointer is unchanged -/
  basePtr : f₁ BP = f BP
  /-- memory outside the callee's argument region is unchanged -/
  outside : ∀ (a : Nat), a < UInt64.size →
    ¬InR (shape.frameBase + shape.frameBytes) (args.frame (callConv body args)) a →
    h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- memory still represents the caller's variables -/
  heapRep : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo
  /-- the argument region represents the callee's parameters that live in memory -/
  calleeRep : MEnvRel h₁ (shape.frameBase + shape.frameBytes) (args.denote env)
    (slotW (RArgs.wp body args) (args.locs (callConv body args) 0) 0)
    (RArgs.semS (shape.frameBase + shape.frameBytes) shape.slotInfo env args (callConv body args) 0)
  /-- the slots hold the word arguments -/
  words : RArgs.Words (RArgs.wp body args) env shape.slotInfo f₁ args 0

/-- A reference call's argument code runs to a state `CallRefPassed`. It copies the owned
arguments with `rargsCopy_runs` and then loads the words with `rargsWords_runs`. -/
theorem callRef_pass {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    (H : MHyp run (.callRefB name req body args k) tm shape d env f h w)
    (F : CallRefArgFacts shape env body args) :
    ∃ (f₁ : Frame) (h₁ : Heap), CallRefPassed run shape env body args f h f₁ h₁ := by
  have hb := H.size; have hbL := H.room; have hlo := H.lo; have hab := H.above
  simp only [Exp.memNeed] at hb hbL
  have hmb := Nat.le_max_left body.memNeed k.memNeed
  obtain ⟨f₀, h₁, hr₀, hb₀, hout₁, hrel⟩ := rargsCopy_runs (run := run) (args.wp body) H.lay H.above args (callConv body args) 0 0
    f h F.wordOk H.bpOk H.envRel H.sl.rel F.good F.extOk F.conv (by omega) (by omega)
  simp only [Nat.add_zero] at hr₀ hout₁
  have henv₁ : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo :=
    H.envRel.above H.lay fun x hx => hout₁ x (by omega) (by unfold InR; omega)
  obtain ⟨f₁, hr₁', hb₁', -, hws⟩ := rargsWords_runs (run := run) (args.wp body)
    H.lay hab ⟨hlo, by omega⟩ (by omega) args (callConv body args) 0 f₀ h₁ F.wordOk (fun i hi => by
      simp only [RArgs.wp, Exp.wordParam, Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hi
      simp only [REXT, FR] at hi ⊢
      rcases hi with ⟨⟨⟨h1, -⟩, -⟩, -⟩ | ⟨⟨h1, -⟩, -⟩ <;> omega)
      (hb₀.trans H.bpOk) henv₁ (H.sl.rel.keep hr₀.keep) F.good F.extOk F.conv
  exact ⟨f₁, h₁, Runs.seq hr₀ hr₁', hb₁'.trans hb₀, hout₁, henv₁, hrel, hws⟩

/-- After a reference call's argument code, the callee's body meets its hypotheses `MHyp` in its
frame at the watermark, entered with the arguments' words and with `RX` pointing at its region. -/
theorem callRef_calleeHyp {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run (.callRefB name req body args k) tm shape d env f h w)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run shape env body args f h f₁ h₁) :
    MHyp run body (callTl r args)
      (shape.refCallee args (args.wp body) (callConv body args) env (args.frame (callConv body args) + r.size))
      (args.frame (callConv body args)) (args.denote env)
      (Frame.ofList ((callOps (args.wp body) ps).map
        (Operand.eval (f₁.set RX (UInt64.ofNat (shape.frameBase + shape.frameBytes)))))) h₁ w := by
  have hb := H.size; have hbL := H.room; have hlo := H.lo; have hab := H.above
  simp only [Exp.memNeed] at hb hbL
  have hmb := Nat.le_max_left body.memNeed k.memNeed
  have hg := F.good; have hxo := F.extOk; have hvw' := F.views; have hcv := F.conv; have hwo := F.wordOk
  have hrel := pass.calleeRep
  let P := args.frame (callConv body args)
  let f₂ := f₁.set RX (UInt64.ofNat (shape.frameBase + shape.frameBytes))
  have hRX : f₂ RX = UInt64.ofNat (shape.frameBase + shape.frameBytes) := by simp [f₂]
  have hlay0 := rargs_lay H.lay H.envRel (args.wp body) args (callConv body args) 0 0 hwo hg hxo hcv
    H.frozen.1 H.restr.1
  simp only [Nat.zero_add] at hlay0
  -- the callee's frame: its base pointer and its word parameters' words
  have hws₂ : args.Words (args.wp body) env shape.slotInfo f₂ 0 := pass.words.congr fun j' _ => by
    simp only [f₂]; exact Frame.set_ne _ _ (by simp only [REXT, RX]; omega)
  have hfe := FEnvRel.rparams (shape.frameBase + shape.frameBytes) (args.wp body) f₂ (Frame.ofList ((callOps (args.wp body) ps).map
    (Operand.eval f₂))) args (callConv body args) 0 0 hwo hws₂ fun i _ => callOps_frame _ _ _ i
  exact
  ⟨hCb, callTl_ok r args _, H.restr.2.1, H.lawful.2.1, H.frozen.2.1,
    HoleAv.none_of (semS_hole args (callConv body args) 0), hlay0.mono (by omega_callee), by simp [Tl.dsz, FrameShape.refCallee],
    by simp only [Tl.dsz]; exact hlay0.away (Nat.le_refl _), by omega_callee,
    (by rw [callOps_BP]; exact hRX), hrel,
    H.safe.2.2.1 _ _ H.safe.2.1, H.notHalted, by omega_callee, fun i hi => by
      rcases semS_ext args (callConv body args) 0 i hcv hi with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
      · exact (hvw' _ _ hm).1
      · simpa using RArgs.conv_getD _ args 0 i hp
      · have := H.vs x hxe
        simp only [Exp.VSafe, Bool.and_eq_true] at this
        rcases hv _ _ 0 this.1 with h' | h'
        · simpa using h'
        · simp only [Nat.zero_add, Bool.and_eq_true] at h'; exact h'.1,
    ⟨SlotsOk.slotW _ _ 0 (args.locs_base? _ 0), hfe, fun i hi =>
      ⟨by have := slotW_slot _ _ 0 i (args.locs_base? _ 0) hi
          have ho := args.slotW_isSlot _ 0 0 hwo i hi
          simp only [RArgs.wp, Exp.wordParam, Nat.zero_add, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at this
          rcases this with h' | h'
          · exact h'.1.2
          · exact absurd ho (by rw [owns_getD_of h'.1.2]; decide),
        by simp [Tl.vars]⟩⟩,
    by omega_callee, RArgs.semS_above (fun p => hab.root H.lay p) (by omega_callee) args _ _⟩

/-- The case of a reference call. The owned arguments are passed by copy or as words and the
references as one or two addresses or as words, by the callee's convention. The callee runs in its
region at the watermark, updating the `&mut` argument places and handing them back in place, and the
continuation then runs with the result at the watermark. -/
theorem msound_callRef {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp [] (r :: varTypes) u)
    (hm : args.memOk = true) (hmo : args.mutOk [] = true) (hvw : args.viewsOk body = true)
    (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) (hun : ∀ c : Callee, c.name = name → run.callHook c = none) :
    MSoundAt run (.callRefB name req body args k) := by
  refine fun tm shape d env kk f h w c H => ?_
  have hb := H.size; have hbL := H.room; have hlo := H.lo; have hab := H.above
  simp only [Exp.memNeed] at hb hbL
  have hmb := Nat.le_max_left body.memNeed k.memNeed
  have hmk := Nat.le_max_right body.memNeed k.memNeed
  have hlen := H.lay.length
  -- the static facts, then the argument code
  have F := CallRefArgFacts.of H hm hvw
  have hg := F.good; have hxo := F.extOk; have hvw' := F.views; have hcv := F.conv; have hwo := F.wordOk
  let P := args.frame (callConv body args)
  obtain ⟨f₁, h₁, pass⟩ := callRef_pass H F
  have hr₁ := pass.runs; have hb₁ := pass.basePtr; have hout₁ := pass.outside
  have henv₁ := pass.heapRep
  let f₂ := f₁.set RX (UInt64.ofNat (shape.frameBase + shape.frameBytes))
  have hf₂ : f₂ BP = UInt64.ofNat shape.frameBase := by
    simp only [f₂, Frame.set, show (BP = RX) = False by decide, ite_false]; rw [hb₁, H.bpOk]
  have hrun₂ : Runs run (.bin .add RX (.slot BP) (.imm (UInt64.ofNat shape.frameBytes))) f₁ h₁ f₂ h₁ :=
    Runs.congr (Runs.bin _ _ _ _ _ _) (by
      simp only [f₂, eval_slot, eval_imm, BinOp.eval, hb₁, H.bpOk, ofNat_add_ofNat]) rfl
  -- the callee runs from its hypotheses
  have hcallee := ihb.app (callRef_calleeHyp H hCb F pass)
    (.ret [] 0 f₂ :: .seq (lowerM k tm.up ⟨.own (shape.frameBytes + P) :: shape.locations, shape.frameBytes + P + r.size, d⟩) :: kk)
    (c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
  -- the write-back conditions of the slice arguments
  have hbk : args.backOk env (body.denote run.oracle .nil (args.denote env) w).1.2 := by
    refine args.backOk_of env _ (Data.occs (body.denote run.oracle .nil (args.denote env) w).1.1) H.safe.1
      fun i hi len hF => ?_
    have := body.hbv_sound run.oracle len i _ ((hvw' _ _ hi).2 rfl) (args.denote env) w hF
    have e : Data.occs (body.denote run.oracle .nil (args.denote env) w).1 =
        Data.occs (body.denote run.oracle .nil (args.denote env) w).1.1 ++
          Data.occs (body.denote run.oracle .nil (args.denote env) w).1.2 := Data.occs_pair _ _
    rw [e] at this; exact this
  rw [callTl_hb] at hcallee
  generalize hBV : body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w = rb at hcallee
  have hbk' : args.backOk env rb.val.2 := by rw [← hBV, Exp.exec_val]; exact hbk
  -- the views passed on whole come back with their occupancies, by the callee's exact hand-back
  have hvb : args.ViewBack shape.slotInfo env rb.val.2 := by
    rw [← hBV, Exp.exec_val]
    refine args.viewBack_of H.lay H.envRel _ hxo fun x hx => ?_
    have hvs := H.vs x hx
    simp only [Exp.VSafe, Bool.and_eq_true] at hvs
    refine args.wholeEq_of run.oracle env x body w (fun j hj => ?_)
      (fun j hj => body.hbx_exact run.oracle j _ hj _ w (H.safe.2.2.1 _ _ H.safe.2.1))
    have := args.vsafe_mok 0 j hvs.1 hj
    simp only [Nat.zero_add, Bool.and_eq_true] at this; exact this.2
  have hstep := MSim.call_step (name := name) (fr := FR + slotsIn (rlocs body args) + body.slotNeed) (mem := P + r.size + body.memNeed) (k := kk) (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u)
    (ops := callOps (args.wp body) ps) (ret := []) (dst := 0)
    (pf := SProt shape.locations shape.writable)
    (prot := Prot shape.frameBase shape.frameBytes d (tm.dsz u) varTypes shape.slotInfo shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes d (tm.dsz u) varTypes shape.slotInfo shape.writable)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb (.cons rb.val.1 (args.writeBack env rb.val.2)) rb.world) H.notHalted (hun _ rfl) hcallee
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun a ha => by
      refine ⟨?_, ha⟩
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨by omega_callee, fun e => by simp only [Tl.dsz, InR] at e; omega_callee, fun e => ?_⟩
      rcases args.inW_semS (callConv body args) 0 hcv e with e | e
      · omega_callee
      · exact h3 (args.inMut_inW H.envRel H.lay hg.mutGood hxo H.restr.1 e))
    (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ m₁ hv hm hh => by
      obtain ⟨bs, hbs, hs0, hsc⟩ := hv
      obtain ⟨hv1, hv2⟩ := pair_repr rb.val bs hbs
      rw [hs0] at hv1
      have hcomp := args.compAt_of (m := m₁) (SS := args.semS (shape.frameBase + shape.frameBytes) shape.slotInfo env (callConv body args) 0) bs (callConv body args) 0 0
        (fieldOff (Data.shape (r.carrier × (Ty.tup os).carrier)) 1) hcv (fun i => by rw [Nat.zero_add])
        fun c hc => (CompAt.mem (by
          have := RArgs.mutIdx_owns args 0 c.1 (List.of_mem_zip hc).1
          simp only [Nat.sub_zero] at this
          cases e : ((rlocs body args).getD c.1 default).slot?
          · exact e
          · have ho := args.slotW_isSlot _ 0 0 hwo c.1 (by unfold Loc.isSlot; rw [e]; rfl)
            rw [this.2] at ho; cases ho)).1 (hsc c hc)
      have hwb := writeBack_rel H.lay (by omega_callee) m₁ args env h₁ rb.val.2 _ [] henv₁ hg.mutGood hxo
        H.frozen.1 H.restr.1 hmo hbk' hvb hv2 hcomp (fun a ha hn => hm a ⟨by omega_callee,
          by simp only [Tl.dsz, InR]; omega_callee,
          fun e => by
            rcases args.inW_semS (callConv body args) 0 hcv e with e | e
            · omega_callee
            · exact hn e⟩)
      have hsk := H.safe.2.2.2
      rw [← Exp.exec_val run.oracle run.costModel, ← Exp.exec_world run.oracle run.costModel, hBV] at hsk
      exact .unpush (by omega_callee) (ihk.app (H.push H.callRefK _ (offset := shape.frameBytes + P) (by omega_callee) (by omega_callee) (by omega_callee)
        hf₂ hwb
        ((H.sl.rel.keep (Runs.seq hr₁ hrun₂).keep).env_congr fun m hm =>
          RArgs.writeBack_get_ne m args env _ (by
            have := (H.sl.na _ hm).1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1))
        (by rw [← Nat.add_assoc]; exact hv1) hsk hh) kk _))
  refine (MSim.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u) (prot := Prot shape.frameBase shape.frameBytes d (tm.dsz u) varTypes shape.slotInfo shape.writable) H.notHalted
    (MSim.runs H.notHalted hr₁ hb₁
    (fun x hx => hout₁ x (by unfold Prot at hx; omega_callee) (by unfold Prot at hx; unfold InR; omega_callee))
    (MSim.runs H.notHalted hrun₂ (by rw [hf₂, hb₁, H.bpOk]) (fun _ _ => rfl) hstep))).of_eq ?_ ?_ ?_
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, hBV, Tl.hb_up]; omega_callee

end

end Millipede.Flat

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
    obtain ⟨-, hat, -⟩ := place_at q hc hL hok henv hl hpv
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
    obtain ⟨-, hat, -⟩ := place_at p hc hL hok henv hl hpv
    obtain ⟨-, hat', -⟩ := place_at q hc' hL' hok' henv hl hpv'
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
      (∀ x, (p.argSI S env).In t x → InR (placeA b S env) t'.size x) := by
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
      fun x hx => ?_⟩
    rw [SI.In_none rfl] at hx
    rw [h3]; simp only [Place.argSI, InR] at h2 hx ⊢; omega
  | @pair2 T N _ q i j =>
    obtain ⟨hokq, hi, hj, -⟩ := hok
    have hbi := elem_bound (sz := T.size) hi
    have hbj := elem_bound (sz := T.size) hj
    have h3 : (Ty.arr T N).size = N * T.size := rfl
    refine ⟨_, q, hb, hL, hokq, ⟨hnh.1.1, fun H hH => Sel.overlap_append_dyn_right _ _ (hnh.2 H hH)⟩,
      extOk_parent_arr q henv hl, rfl,
      fun π h => Sel.overlap_append_dyn_right π q.path h, fun π h => Sel.overlap_append_dyn q.path π h,
      fun x hx => ?_⟩
    rw [h3]; simp only [Place.argSI] at hx
    rcases pairSI_In.1 hx with hx | hx <;> unfold InR at hx ⊢ <;> omega
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.onView] at hov
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    refine ⟨_, _, hb, hL, hok, hnh, hpv, rfl, fun _ h => h, fun _ h => h, fun x hx => ?_⟩
    rw [Place.argSI_contig _ _ _ hb hpv, SI.In_mk, SI.sz_mk_none] at hx; exact hx

/-- An argument's storage, read in memory, represents the argument's value, which is the view for a
slice and the two elements for a pair. -/
theorem _root_.Millipede.Place.arg_get (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false) :
    VarRel h t (p.get env) (p.argSI S env) := by
  obtain ⟨hb, hL', hok', hnh', hns⟩ := hg
  cases p with
  | range q lo len =>
    have hg' := place_get q hb hL' hok'.1 henv hl hnh'.range.2 (extOk_parent_arr q henv hl) hns
    have hfit := hok'.2
    refine VarRel.of_exact' ?_ ?_ rfl
    · exact vview_repr _ hg' hfit
    · intro e he; cases he
      exact viewOK_of_slots (by omega) (vview_cells _ _ _ hfit)
  | pair2 q i j =>
    have hP := pair2_at (W := W) hl henv q i j hb hL' hok' hnh' hns
    exact pair_varRel hP.gi hP.gj
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.onView] at hov
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_contig _ _ _ hb hpv]
    exact VarRel.of_exact (place_get _ hb hL' hok' henv hl hnh'.2 hpv hns)

/-- An argument's storage lies inside its root's storage. -/
theorem _root_.Millipede.Place.arg_in (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false)
    {x : Nat} (hx : (p.argSI S env).In t x) : (S.getD p.root default).In p.rootTy x := by
  obtain ⟨t', b, hc, hL, hok, -, hbv, hr, -, -, hin⟩ := p.arg_base henv hl hg hpv hov
  have := place_in b hc hL hok henv hl hbv (hin x hx)
  rw [hr, Place.rootTy_eq b p hr] at this; exact this

/-- An argument's storage avoids its root's hole. -/
theorem _root_.Millipede.Place.arg_avoids_hole (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S) (hov : p.onView = false)
    {x : Nat} (hx : (p.argSI S env).In t x) : ¬ (S.getD p.root default).inHole x := by
  obtain ⟨t', b, hc, hL, hok, hnh, hbv, hr, -, -, hin⟩ := p.arg_base henv hl hg hpv hov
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
  obtain ⟨_, b, hc, hL, hok, hnh, hbv, hr, -, hpr, hin⟩ := p.arg_base henv hl hg hpv hov
  obtain ⟨_, b', hc', hL', hok', hnh', hbv', hr', hpl', -, hin2⟩ := q.arg_base henv hl hg' hpv' hov'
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

/-- A view place argument's storage lies inside its root's storage and represents its value. -/
theorem _root_.Millipede.Place.view_arg (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hov : p.onView = true) (hg : p.ArgGood locs S env) :
    (∀ x, (p.argSI S env).In t x → (S.getD p.root default).In p.rootTy x) ∧
      VarRel h t (p.get env) (p.argSI S env) := by
  have hH := p.onView_hole hov hg
  obtain ⟨-, -, hok, -, -⟩ := hg
  cases p with
  | @rangeS T N m lo len =>
    obtain ⟨hle, hhold, hrep, hvok⟩ := rangeS_facts hl henv m lo len hok hH
    have hsz := sz_view (A := (S.getD m.idx default).A + (lo.denote env).toNat * T.size) (T := T) hle
    refine ⟨fun x hx => hhold.In ?_, VarRel.of_exact' hrep (fun e he => by cases he; exact hvok) rfl⟩
    simp only [Place.argSI] at hx; rw [SI.In_mk, hsz] at hx; exact hx
  | @pair2S T N _ m i j =>
    obtain ⟨-, hhi, hhj, hgi, hgj⟩ := pair2S_facts hl henv m i j hok hH
    refine ⟨fun x hx => ?_, pair_varRel hgi hgj⟩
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
    VarRel h t (p.get env) (p.argSI S env) := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have hs : (S.getD m.idx default).snd = none := hnp hv
    rw [Place.var_argSI (Place.var_hole hg) hs]
    exact (henv.get m hg.2.2.2.2).1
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
representing `v` and the memory is unchanged elsewhere in the live blocks outside the running
block's free part, the memory represents
the environment in which the place holds `v`. For a slice, the cells `0 … len-1` of `v` must be
full, which is the write-back condition `Place.backOk`. -/
theorem _root_.Millipede.Place.arg_set (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {bl : Blocks} (hbase : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size) (hab : LiveS bl (bp + n) varTypes S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hpv : p.ExtOk S)
    (hW : W.getD p.root false = true) (h' : Heap) (v : t.carrier) (hfull : p.backOk env v)
    (hout : ∀ a, InLive bl a → a < bp + n ∨ bp + bl.cur.size ≤ a → ¬ (p.argSI S env).In t a →
      h' (UInt64.ofNat a) = h (UInt64.ofNat a))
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
    have hrep := vunview_repr (q.get env) v (h := h) (m := h') hfit hg' hfull V hV hVm
      (fun i hi hn => (fun ht => hout _ ht.1 ht.2 (fun hin => hn (by unfold InR at hin ⊢; omega)))
        (LiveS.trackRoot hab hl hbase q (place_in q hb hL hok.1 henv hl hpq (by rw [h3]; unfold InR; omega))))
    exact place_set q hb hL hok.1 henv hl hW hbase hn hab hpq hns h' _
      (fun a hla ha hn => hout a hla ha fun hin => hn (by rw [h3]; unfold InR at hin ⊢; omega)) hrep
  | @pair2 T N _ q i j =>
    simp only [Place.argSI] at hout hVm
    obtain ⟨hv1, hv2⟩ := pair_back_repr v V hV hVm
    exact place_set_pair2 q i j hb hL hok henv hl hW hns hbase hn hab h' v
      (fun a hla ha h1 h2 => hout a hla ha fun hin => by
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
    exact rangeS_set_rel hl henv hbase hn hab m lo len hok hH hW h' v hfull V hV hVm hout
  | @pair2S T N _ m i j =>
    have hH := hole_none_of_dyn (p := Place.pair2S m i j) rfl hnh.2
    simp only [Place.argSI] at hout hVm
    obtain ⟨hv1, hv2⟩ := pair_back_repr v V hV hVm
    exact pair2S_set_rel hl henv hbase hn hab m i j hok hH hW h' v
      (fun a hla ha h1 h2 => hout a hla ha fun hin => by
        rcases pairSI_In.1 hin with h | h
        · exact h1 h
        · exact h2 h) hv1 hv2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_contig _ _ _ hb hpv] at hout hVm
    simp only [SI.sz_mk_none, SI.In_mk] at hout hVm
    rw [rdS_none rfl, slice_full V _ (Data.reprBytes_length hV)] at hVm
    exact place_set _ hb hL hok henv hl hW hbase hn hab hpv hns h' v hout (hVm ▸ hV)

/-- `arg_set` for every usable argument place. A variable passed on whole, which is a view, gets the
handed-back value, which must be a view of the same extent. -/
theorem _root_.Millipede.Place.arg_set' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {bl : Blocks} (hbase : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size) (hab : LiveS bl (bp + n) varTypes S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env)
    (hnp : p.NotPair S)
    (hW : W.getD p.root false = true) (h' : Heap) (v : t.carrier) (hfull : p.backOk env v)
    (hview : p.isVarAt p.root = true → ∀ e, (p.argSI S env).ext = some e → ViewOK t v e)
    (hout : ∀ a, InLive bl a → a < bp + n ∨ bp + bl.cur.size ≤ a → ¬ (p.argSI S env).In t a →
      h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (V : List UInt8) (hV : Data.reprBytes v V)
    (hVm : slice V 0 ((p.argSI S env).sz t) = rdS h' (p.argSI S env) ((p.argSI S env).sz t)) :
    MEnvRel h' bp (p.set env v) locs S := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have hH : (S.getD m.idx default).hole = none := (hl.var m).2.2.1 hW
    have hs : (S.getD m.idx default).snd = none := hnp hv
    rw [Place.var_argSI hH hs] at hout hVm hview
    rw [rdS_none hs] at hVm
    refine henv.set_var' m v hl hW hbase hn hab hout fun _ => ⟨V, hV, fun i hi _ => ?_, fun e he _ => hview hv e he⟩
    rw [SI.at_none hs, ← rd_getD h' _ _ i hi, ← hVm]
    have hVl := Data.reprBytes_length hV
    have : t.size = (Data.shape t.carrier).size := rfl
    have : i < V.length := by have := (S.getD m.idx default).sz_le t; omega
    generalize (S.getD m.idx default).sz t = z at hi ⊢; simp [slice, List.getD_eq_getElem?_getD, hi]
  · exact p.arg_set hl henv hbase hn hab hg (Or.inr (by simpa using hv)) hW h' v hfull hout V hV hVm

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
    (hdn : n ≤ d) (hU : bp + d + 8 ≤ UInt64.size) (hL8 : bl.Covers bp (bp + d + 8))
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (.seq (.seq (placeAddr q locs) (elemAddr lo locs T.size))
        (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RA))) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) 8 a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (placeA q S env + (lo.denote env).toNat * T.size) := by
  obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) q hc hf henv hfe hl
    hnq hL hnp (hL8.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
  obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
    (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnlo (hL8.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
  have hfb₂ : f₂ BP = UInt64.ofNat bp := hb₂.trans (hb₁.trans hf)
  have hst := store_ptr (run := run) (bl := bl) (h := h) (n := d) hfb₂ ha₂ (hL8.mono (by omega) (by omega)) (by omega)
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
    (hL : bl.Covers bp (bp + d + p.slotW))  (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (.seq (placeAddr p locs) (refStore p locs d)) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) p.slotW a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (p.argSI S env).A ∧
      ∀ f' A2, (p.argSI S env).snd = some (f', A2) →
        decodeLE (rd h' (bp + d + 8) 8) = UInt64.ofNat A2 := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) (bl := bl) hl T q lo
      d f h hf henv hfe hb hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnh.range.1 hnh.1.2.1
      hdn hU hL hab hsep
    exact ⟨f', h', hr, hb', hout, hp1, fun _ _ e => by cases e⟩
  | @rangeS T N m lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) (bl := bl) hl T (.var m)
      lo d f h hf henv hfe rfl trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) trivial
      hnh.1.1 hdn hU hL hab hsep
    exact ⟨f', h', hr, hb', hout, hp1, fun _ _ e => by cases e⟩
  | @pair2 T N _ q i j =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hB₁⟩ := pairAddr_runs (run := run) (bl := bl) hl T q i j f h hf henv
      hfe hb hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnh.1.1 hnh.1.2.1 hnh.1.2.2 (hL.mono (Nat.le_refl _) (by omega))
        (by omega) hab hsep
    obtain ⟨h', hr₂, hout, hp1, hp2⟩ := pairStore_runs (run := run) (bl := bl) (d := d)
      (hb₁.trans hf) ha₁ hB₁ hU (hL.mono (by omega) (by simp [Place.slotW]))
    refine ⟨f₁, h', Runs.seq hr₁ hr₂, hb₁, hout, hp1, fun f'' A2 e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact hp2
  | @pair2S T N _ m i j =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hB₁⟩ := pairAddr_runs (run := run) (bl := bl) hl T (.var m) i j f h
      hf henv hfe rfl trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) trivial hnh.1.1
      hnh.1.2 (hL.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
    obtain ⟨h', hr₂, hout, hp1, hp2⟩ := pairStore_runs (run := run) (bl := bl) (d := d)
      (hb₁.trans hf) ha₁ hB₁ hU (hL.mono (by omega) (by simp [Place.slotW]))
    refine ⟨f₁, h', Runs.seq hr₁ hr₂, hb₁, hout, hp1, fun f'' A2 e => ?_⟩
    simp only [Place.argSI, pairSI, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact hp2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    have hs8 := Place.slotW_contig _ hb
    rw [refStore_contig _ locs d hb, Place.argSI_A _ _ _ hb, hs8]
    rw [hs8] at hU hL
    obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) _ hb hf henv hfe hl
      hnh.1 hL' hnp (hL.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
    have hst := store_ptr (run := run) (bl := bl) (h := h) (n := d) (hb₁.trans hf) ha₁
      (hL.mono (by omega) (by omega)) (by omega)
    refine ⟨_, _, Runs.seq hr₁ hst, hb₁, fun a ha hn => ?_, ptr_bytes h bp d _ (by omega),
      fun _ _ e => by rw [Place.argSI_snd _ _ _ rfl] at e; cases e⟩
    exact wr_out (by simp; omega) ha (by simp; unfold InR at hn; omega)

/-- The address code of a reference argument's place that is one address, for a slice that of
element `lo`, puts that address in `RA` and changes only `RA` and `RX`. -/
theorem argAddr_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (p : Place varTypes t) (f : Frame) (h : Heap)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hp2 : p.isPair2 = false)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f', Runs run bl (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧
      f' RA = UInt64.ofNat (p.argSI S env).A ∧ ∀ x, x ≠ RA → x ≠ RX → f' x = f x := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) (bl := bl) q hb hf henv hfe hl
      hnh.range.1 hL' (q.notPair_of_ty hl (arr_not_prod T N)) hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.2.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | @rangeS T N m lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) (bl := bl) (.var m) rfl hf
      henv hfe hl trivial trivial ((Place.var m).notPair_of_ty hl (slots_not_prod T N)) hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | pair2 => simp [Place.isPair2] at hp2
  | pair2S => simp [Place.isPair2] at hp2
  | _ =>
    simp only [Place.refOk, Place.borrowOk] at hb
    rw [Place.argSI_A _ _ _ hb]
    exact placeAddr_runs (run := run) (bl := bl) _ hb hf henv hfe hl hnh.1 hL' hnp hnL hnU hab hsep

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
    (hdn : n ≤ d) (hU : bp + d + refW c ≤ UInt64.size) (hL : bl.Covers bp (bp + d + refW c))
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (refArg c p locs d) f h f' h' ∧ f' BP = f BP ∧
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
    obtain ⟨f', h', hr, hb, hout, hp1, hp2⟩ := argPass_runs (run := run) (bl := bl) hl p d f h hf
      henv hfe hg hnp hdn (by omega) (by rw [hw]; exact hL) hab hsep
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
    obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) _ hct hf henv hfe hl
      hnh.1 hL' hnp (hL.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
    have hrun₂ := Runs.bin (run := run) (bl := bl) .add RB (.slot RA)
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
    obtain ⟨h', hr₃, hout, hp1, hp2'⟩ := pairStore_runs (run := run) (bl := bl) (d := d) hfb hfa hfr
      hU (hL.mono (by omega) (by omega))
    refine ⟨_, h', by simpa [refArg, hp2] using Runs.seq hr₁ (Runs.seq hrun₂ hr₃),
      hfb.trans hf.symm, hout, ?_⟩
    simp only [refLocC, ↓reduceIte, PtrOk, Place.argSIc_A, Place.argSI_A _ _ _ hct]
    refine ⟨hp1, fun f' A2 e => ?_⟩
    simp only [Place.argSIc, hp2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at e
    rw [← e.2, Place.argSI_A _ _ _ hct]; exact hp2'

end

/-! ## The callee's parameters -/

/-- What is known at run time about a reference callee's parameters in the convention `cs`, counting
parameters from `j`, with the parameters' bytes in the callee's block at `bp'` from offset `o` and
the caller's temporaries from address `A`. An owned word parameter, which `wq` marks, is at its
offset, any other owned parameter is its copy among the temporaries, and a reference parameter is
its argument place's storage, with the extent for a slice. -/
def _root_.Millipede.RArgs.semS {varTypes : List Ty} (wq : Nat → Bool) (bp' : Nat) (S : List SI)
    (env : Env varTypes) : {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat → Nat → List SI
  | _, _, .nil, _, _, _, _ => []
  | _, _, .own (t := t) _ as, cs, o, A, j =>
    (if wq j then ⟨bp' + o, none, none, none⟩ else ⟨A, none, none, none⟩) ::
      as.semS wq bp' S env cs.tail (o + if wq j then t.size else 8) (A + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr p as, cs, o, A, j | _, _, .mut p as, cs, o, A, j =>
    p.argSIc (cs.headD false) S env ::
      as.semS wq bp' S env cs.tail (o + refW (cs.headD false)) (A + if cs.headD false then 16 else 0) (j + 1)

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

/-- Proof-only evidence: memory holds a reference call's temporaries in the block at `bp` from
offset `d`, counting parameters from `j`, as `rargsCopy` writes them. An owned argument that `wq`
does not mark as a word is represented by its copy, and a reference that the convention `cs`
passes as two addresses has them stored there, those of its storage's two pieces. -/
def _root_.Millipede.RArgs.TempsOk {varTypes : List Ty} (wq : Nat → Bool) (h : Heap) (bp : Nat) (S : List SI)
    (env : Env varTypes) : {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat → Prop
  | _, _, .nil, _, _, _ => True
  | _, _, .own (t := t) a as, cs, d, j =>
    (wq j = false → Data.reprBytes (a.denote env) (rd h (bp + d) t.size)) ∧
      as.TempsOk wq h bp S env cs.tail (d + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr p as, cs, d, j =>
    (cs.headD false = true → PtrOk h bp (.ref2 d) (p.argSIc true S env)) ∧
      as.TempsOk wq h bp S env cs.tail (d + if cs.headD false then 16 else 0) (j + 1)
  | _, _, .mut p as, cs, d, j =>
    (cs.headD false = true → PtrOk h bp (.ref2 d) (p.argSIc true S env)) ∧
      as.TempsOk wq h bp S env cs.tail (d + if cs.headD false then 16 else 0) (j + 1)

/-- The temporaries survive a change of memory outside them. -/
theorem _root_.Millipede.RArgs.TempsOk.congr {varTypes : List Ty} {wq : Nat → Bool} {h h' : Heap} {bp : Nat}
    {S : List SI} {env : Env varTypes} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (d j : Nat),
      (∀ a, bp + d ≤ a → a < bp + d + args.temps wq cs j → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      args.TempsOk wq h bp S env cs d j → args.TempsOk wq h' bp S env cs d j
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .own (t := t) a as, cs, d, j, hm, hT => by
    simp only [RArgs.temps] at hm
    simp only [RArgs.TempsOk] at hT ⊢
    obtain ⟨h1, h2⟩ := hT
    refine ⟨fun hw => ?_, RArgs.TempsOk.congr as cs.tail _ (j + 1) (fun x h1 h2 => hm x (by omega) (by omega)) h2⟩
    simp only [hw, Bool.false_eq_true, ite_false] at hm
    rw [rd_congr fun i hi => hm _ (by omega) (by omega)]; exact h1 hw
  | _, _, .shr p as, cs, d, j, hm, hT
  | _, _, .mut p as, cs, d, j, hm, hT => by
    simp only [RArgs.temps] at hm
    simp only [RArgs.TempsOk] at hT ⊢
    obtain ⟨h1, h2⟩ := hT
    refine ⟨fun hc => ?_, RArgs.TempsOk.congr as cs.tail _ (j + 1) (fun x h1 h2 => hm x (by omega) (by omega)) h2⟩
    have h1 := h1 hc
    simp only [hc, ite_true] at hm
    refine ⟨by rw [rd_congr fun i hi => hm _ (by omega) (by omega)]; exact h1.1, fun f A2 e => ?_⟩
    rw [rd_congr fun i hi => hm _ (by omega) (by omega)]; exact h1.2 f A2 e

section
variable {run : RunSetting}

/-- Writing a reference call's temporaries at the caller's watermark `n` from offset `o`: the owned
arguments that `wq` does not mark as words are copied and the references that the convention `cs`
passes as two addresses have them stored. Only the temporaries' bytes change, and afterwards they
hold what `RArgs.TempsOk` says. -/
theorem rargsCopy_runs {varTypes : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {bl : Blocks} (wq : Nat → Bool) (hl : Lay bp n varTypes ρ S W)
    (hb : bl.cur.base.toNat = bp) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o j : Nat) (f : Frame) (h : Heap),
      f BP = UInt64.ofNat bp → MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.Good ρ S env →
      args.ExtOk S → args.ConvOk S env cs →
      n + o + args.temps wq cs j ≤ bl.cur.size →
      ∃ f' h', Runs run bl (rargsCopy wq args cs ρ (n + o) j) f h f' h' ∧ f' BP = f BP ∧
        (∀ a, a < UInt64.size → ¬ InR (bp + n + o) (args.temps wq cs j) a →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
        args.TempsOk wq h' bp S env cs (n + o) j
  | _, _, .nil, _, _, _, f, h, _, _, _, _, _, _, _ =>
    ⟨f, h, Runs.skip _ _, rfl, fun _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, cs, o, j, f, h, hf, henv, hfe, hg, hx, hcv, hroom => by
    simp only [RArgs.temps] at hroom
    have hfit := hsep.2 bl.cur List.mem_cons_self
    have hU : bp + bl.cur.size ≤ UInt64.size := by show _ ≤ 2 ^ 64; omega
    have hcov : ∀ x y, bp ≤ x → y ≤ bp + bl.cur.size → bl.Covers x y := fun x y h1 h2 =>
      Blocks.Covers.cur (by omega) (by omega)
    -- memory unchanged below the watermark keeps the caller's variables
    have hkeep : ∀ h' : Heap, (∀ a, a < UInt64.size → bp + n ≤ a → a < bp + bl.cur.size →
        True) → (∀ a, a < UInt64.size → ¬ (bp + n ≤ a ∧ a < bp + bl.cur.size) →
        h' (UInt64.ofNat a) = h (UInt64.ofNat a)) → MEnvRel h' bp env ρ S := fun h' _ hm =>
      henv.congr fun x hx => have hv := Lay.vis_live hb (by omega) hl hab hx
        hm x (hv.1.lt64 hsep) (by omega)
    cases hj : wq j
    case true =>
      -- a word argument: nothing is copied
      obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as cs.tail o (j + 1)
        f h hf henv hfe hg.2 hx.2 hcv (by simp only [hj] at hroom; omega)
      refine ⟨f', h', ?_, hb', fun x hx hn => hout x hx (by simp only [RArgs.temps, hj, ite_true] at hn ⊢; unfold InR at hn ⊢; omega), ?_⟩
      · simp only [rargsCopy, hj, ite_true, Nat.add_zero]
        exact Runs.seq (Runs.skip _ _) hr
      · simp only [RArgs.TempsOk, hj, ite_true, Nat.add_zero]
        first | exact hT | exact ⟨(fun e => by cases e), hT⟩
    simp only [hj, Bool.false_eq_true, ite_false] at hroom
    obtain ⟨f₁, B, hf₁, hBl, hBr, hr₁⟩ := atomTo_runs (run := run) (bl := bl) a (d := n + o) hl
      (Lay.away hb (by omega) (by omega) hl hab) (by omega) (by omega) hf henv hfe hg.1
      (hcov _ _ (by omega) (by omega)) (hcov _ _ (by omega) (by omega)) hx.1 hab hsep
    have hw₁ : ∀ x, x < UInt64.size → ¬ InR (bp + n + o) t.size x →
        wr h (bp + (n + o)) B (UInt64.ofNat x) = h (UInt64.ofNat x) := fun x hx hn =>
      wr_out (by omega) hx (by unfold InR at hn; omega)
    obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as cs.tail (o + t.size) (j + 1) f₁
      (wr h (bp + (n + o)) B) ((hf₁ BP (by decide) (by decide)).trans hf)
      (hkeep _ (fun _ _ _ _ => trivial) fun x hx hn => hw₁ x hx (by unfold InR; omega))
      (hfe.keep hr₁.keep) hg.2 hx.2 hcv (by omega)
    refine ⟨f', h', ?_, hb'.trans (hf₁ BP (by decide) (by decide)), fun x hx hn => ?_, ?_⟩
    · simp only [rargsCopy, hj, Bool.false_eq_true, ite_false]
      exact Runs.seq hr₁ (by rw [show n + o + t.size = n + (o + t.size) by omega]; exact hr)
    · simp only [RArgs.temps, hj, Bool.false_eq_true, ite_false, InR] at hn
      rw [hout x hx (by unfold InR; omega)]; exact hw₁ x hx (by unfold InR; omega)
    simp only [RArgs.TempsOk, hj, Bool.false_eq_true, ite_false]
    refine ⟨fun _ => ?_, by simpa only [Nat.add_assoc] using hT⟩
    have e : rd h' (bp + (n + o)) t.size = B := by
      rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega), ← hBl,
        rd_wr _ _ _ (by omega)]
    rw [e]; exact hBr
  | _, _, .shr (t := t) p as, cs, o, j, f, h, hf, henv, hfe, hg, hx, hcv, hroom
  | _, _, .mut (t := t) p as, cs, o, j, f, h, hf, henv, hfe, hg, hx, hcv, hroom => by
    simp only [RArgs.temps] at hroom
    have hfit := hsep.2 bl.cur List.mem_cons_self
    have hU : bp + bl.cur.size ≤ UInt64.size := by show _ ≤ 2 ^ 64; omega
    cases hc : cs.headD false
    case false =>
      -- a reference of one address: nothing is stored
      obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as cs.tail o (j + 1)
        f h hf henv hfe hg.2 hx.2 hcv.2 (by simp only [hc] at hroom; omega)
      refine ⟨f', h', ?_, hb', fun x hx hn => hout x hx (by simp only [RArgs.temps, hc, Bool.false_eq_true, ite_false] at hn ⊢; unfold InR at hn ⊢; omega), ?_⟩
      · simp only [rargsCopy, hc, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact Runs.seq (Runs.skip _ _) hr
      · simp only [RArgs.TempsOk, hc, Bool.false_eq_true, ite_false, Nat.add_zero]
        first | exact hT | exact ⟨(fun e => by cases e), hT⟩
    simp only [hc, ite_true] at hroom
    have hcv1 : p.ConvOk true S env := hc ▸ hcv.1
    obtain ⟨f₁, h₁, hr₁, hb₁, hout₁, hptr⟩ := refArg_runs (run := run) (bl := bl) hl true p (n + o) f h hf
      henv hfe hg.1 hx.1 hcv1 (by omega) (by simp only [refW, ↓reduceIte]; omega)
      (Blocks.Covers.cur (by omega) (by simp only [refW, ↓reduceIte]; omega)) hab hsep
    simp only [refW, ↓reduceIte] at hout₁
    have henv₁ : MEnvRel h₁ bp env ρ S := henv.congr fun x hx =>
      have hv := Lay.vis_live hb (by omega) hl hab hx
      hout₁ x (hv.1.lt64 hsep) (by unfold InR; omega)
    obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as cs.tail (o + 16) (j + 1)
      f₁ h₁ (hb₁.trans hf) henv₁ (hfe.keep hr₁.keep) hg.2 hx.2 hcv.2 (by omega)
    refine ⟨f', h', ?_, hb'.trans hb₁, fun x hx hn => ?_, ?_⟩
    · simp only [rargsCopy, hc, ite_true]
      exact Runs.seq hr₁ (by rw [show n + o + 16 = n + (o + 16) by omega]; exact hr)
    · simp only [RArgs.temps, hc, ite_true] at hn; unfold InR at hn
      rw [hout x hx (by unfold InR; omega)]; exact hout₁ x hx (by unfold InR; omega)
    simp only [RArgs.TempsOk, hc, ite_true]
    refine ⟨fun _ => ?_, by simpa only [Nat.add_assoc] using hT⟩
    · simp only [refLocC, ite_true] at hptr
      refine ⟨by rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega)]; exact hptr.1,
        fun f'' A2 e => ?_⟩
      rw [rd_congr fun i hi => hout _ (by omega) (by unfold InR; omega)]; exact hptr.2 f'' A2 e

/-- Each argument's word is in its scratch slot, counting from parameter number `j`: an owned word
argument's value, the address of an owned argument's copy or of a temporary of two addresses, the
temporaries following one another from `A`, or the address of a reference argument's place. -/
def _root_.Millipede.RArgs.Words {varTypes : List Ty} (wq : Nat → Bool) (env : Env varTypes) (S : List SI)
    (f : Frame) : {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat → Prop
  | _, _, .nil, _, _, _ => True
  | _, _, .own (t := t) a as, cs, A, j =>
    (wq j = true → WordRel t (a.denote env) (f (REXT + j))) ∧
      (wq j = false → f (REXT + j) = UInt64.ofNat A) ∧
      RArgs.Words wq env S f as cs.tail (A + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr p as, cs, A, j | _, _, .mut p as, cs, A, j =>
    (cs.headD false = true → f (REXT + j) = UInt64.ofNat A) ∧
      (cs.headD false = false → f (REXT + j) = UInt64.ofNat (p.argSI S env).A) ∧
      RArgs.Words wq env S f as cs.tail (A + if cs.headD false then 16 else 0) (j + 1)

theorem _root_.Millipede.RArgs.Words.congr {varTypes : List Ty} {wq : Nat → Bool} {env : Env varTypes}
    {S : List SI} {f f' : Frame} : ∀ {ps os : List Ty} {args : RArgs varTypes ps os} {cs : List Bool} {A j : Nat},
      args.Words wq env S f cs A j →
      (∀ j', j ≤ j' → f' (REXT + j') = f (REXT + j')) → args.Words wq env S f' cs A j
  | _, _, .nil, _, _, _, _, _ => trivial
  | _, _, .own _ _, _, _, j, h, hf | _, _, .shr _ _, _, _, j, h, hf | _, _, .mut _ _, _, _, j, h, hf =>
    ⟨fun hw => by rw [hf j (Nat.le_refl _)]; exact h.1 hw, fun hw => by rw [hf j (Nat.le_refl _)]; exact h.2.1 hw,
      RArgs.Words.congr h.2.2 fun j' hj' => hf j' (by omega)⟩

/-- Loading the arguments' words, counting from parameter number `j` with the temporaries from
offset `d`, changes only `RA`, `RX` and the scratch slots `REXT + j'` for `j' ≥ j`, and afterwards
each argument's word is in its slot as `RArgs.Words` says. -/
theorem rargsWords_runs {varTypes : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {bl : Blocks} (wq : Nat → Bool) (hl : Lay bp n varTypes ρ S W)
    (hb : bl.cur.base.toNat = bp) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hn : n ≤ bl.cur.size) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (d j : Nat) (f : Frame) (h : Heap),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) → REXT + j + ps.length ≤ FR →
      f BP = UInt64.ofNat bp → MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.Good ρ S env →
      args.ExtOk S → args.ConvOk S env cs →
      ∃ f', Runs run bl (rargsWords wq args cs ρ d j) f h f' h ∧ f' BP = f BP ∧
        (∀ x, x ≠ RA → x ≠ RX → (∀ j', j ≤ j' → x ≠ REXT + j') → f' x = f x) ∧
        args.Words wq env S f' cs (bp + d) j
  | _, _, .nil, _, _, _, f, h, _, _, _, _, _, _, _, _ => ⟨f, Runs.skip _ _, rfl, fun _ _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, cs, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx, hcv => by
    simp only [List.length_cons] at hjF
    obtain ⟨hnL, hnU⟩ := Blocks.cov_cur hb hsep hn
    -- the head: the value of a word argument, or the address of its copy
    obtain ⟨f₁, hr₁, hf₁, hk₁, hw₁, ha₁⟩ : ∃ f₁, Runs run bl (if wq j then atomWord a ρ (REXT + j)
        else .bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d))) f h f₁ h ∧ f₁ BP = f BP ∧
        (∀ x, x ≠ REXT + j → f₁ x = f x) ∧
        (wq j = true → WordRel t (a.denote env) (f₁ (REXT + j))) ∧
        (wq j = false → f₁ (REXT + j) = UInt64.ofNat (bp + d)) := by
      cases hj : wq j
      · refine ⟨_, Runs.bin _ _ _ _ _ _ (by omega), Frame.set_ne _ _ (by simp only [REXT, BP]; omega),
          fun x hx => Frame.set_ne _ _ hx, (fun e => by cases e), fun _ => ?_⟩
        simp only [Frame.set_same, eval_slot, eval_imm, BinOp.eval, hf, ofNat_add_ofNat]
      · have hts := hwq 0 (by simpa using hj)
        obtain ⟨v, hv, hr⟩ := atomWord_word (run := run) a (REXT + j) hf henv hfe hl
          hg.1 hnL hnU (by simpa using hts) hab hsep
        exact ⟨f.set (REXT + j) v, ⟨(fun k w c hw => by simpa using hr k w c hw),
          fun x hx => Frame.set_ne _ _ (by omega)⟩, Frame.set_ne _ _ (by simp only [REXT, BP]; omega),
          fun x h3 => Frame.set_ne _ _ h3, (fun _ => by simpa using hv), fun e => by cases e⟩
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wq hl hb hab hsep hn as cs.tail
      (d + if wq j then 0 else t.size) (j + 1) f₁ h
      (fun i hi => by simpa using hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi))
      (by omega) (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx.2 hcv
    have hkj : f' (REXT + j) = f₁ (REXT + j) :=
      hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega) fun j' hj' => by omega
    exact ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans (hk₁ x (hx j (Nat.le_refl _))),
      fun hw => hkj ▸ hw₁ hw, fun hw => hkj ▸ ha₁ hw, by simpa only [Nat.add_assoc] using hws⟩
  | _, _, .shr p as, cs, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx, hcv
  | _, _, .mut p as, cs, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx, hcv => by
    simp only [List.length_cons] at hjF
    obtain ⟨hnL, hnU⟩ := Blocks.cov_cur hb hsep hn
    -- the head: the address of the temporary of two addresses, or of the place
    obtain ⟨f₁, hr₁, hf₁, hk₁, hw₁, ha₁⟩ : ∃ f₁, Runs run bl (if cs.headD false then
        .bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d)) else refWord p ρ (REXT + j)) f h f₁ h ∧
        f₁ BP = f BP ∧ (∀ x, x ≠ RA → x ≠ RX → x ≠ REXT + j → f₁ x = f x) ∧
        (cs.headD false = true → f₁ (REXT + j) = UInt64.ofNat (bp + d)) ∧
        (cs.headD false = false → f₁ (REXT + j) = UInt64.ofNat (p.argSI S env).A) := by
      cases hc : cs.headD false
      · have hp2 : p.isPair2 = false := by
          cases e : p.isPair2
          · rfl
          · have := hcv.1.1 e; rw [hc] at this; cases this
        obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := argAddr_runs (run := run) hl p f h hf henv
          hfe hg.1 hx.1 hp2 hnL hnU hab hsep
        refine ⟨f₂.set (REXT + j) ((Operand.slot RA).eval f₂), ?_,
          (Frame.set_ne _ _ (by simp only [REXT, BP]; omega)).trans hb₂,
          fun x h1 h2 h3 => (Frame.set_ne _ _ h3).trans (hk₂ x h1 h2), (fun e => by cases e),
          fun _ => by simpa using ha₂⟩
        simp only [Bool.false_eq_true, ite_false, refWord]
        exact Runs.seq hr₂ (Runs.mov _ _ _ _ (by omega))
      · refine ⟨_, Runs.bin _ _ _ _ _ _ (by omega), Frame.set_ne _ _ (by simp only [REXT, BP]; omega),
          fun x _ _ hx => Frame.set_ne _ _ hx, (fun _ => ?_), fun e => by cases e⟩
        simp only [Frame.set_same, eval_slot, eval_imm, BinOp.eval, hf, ofNat_add_ofNat]
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wq hl hb hab hsep hn as cs.tail
      (d + if cs.headD false then 16 else 0) (j + 1) f₁ h
      (fun i hi => by simpa using hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi))
      (by omega) (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx.2 hcv.2
    have hkj : f' (REXT + j) = f₁ (REXT + j) :=
      hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega) fun j' hj' => by omega
    exact ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans (hk₁ x h1 h2 (hx j (Nat.le_refl _))),
      fun hw => hkj ▸ hw₁ hw, fun hw => hkj ▸ ha₁ hw, by simpa only [Nat.add_assoc] using hws⟩

/-- A parameter that `wp` puts in a frame slot has one address, so when `cs` marks no such parameter
from number `j` on as two addresses, it marks none from `j + 1` on. -/
theorem wpc_tail {wp : Nat → Bool} {cs : List Bool} {j : Nat}
    (h : ∀ i, wp (j + i) = true → cs.getD i false = false) :
    ∀ i, wp (j + 1 + i) = true → cs.tail.getD i false = false := fun i hi => by
  have := h (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
  cases cs with
  | nil => simp
  | cons => simpa using this

/-- The same for parameter `j` itself. -/
theorem wpc_head {wp : Nat → Bool} {cs : List Bool} {j : Nat}
    (h : ∀ i, wp (j + i) = true → cs.getD i false = false) : wp j = true → cs.headD false = false :=
  fun hj => by
    have := h 0 (by simpa using hj)
    cases cs with
    | nil => rfl
    | cons => simpa using this

/-- The callee's frame represents a reference call's parameters that `wp` puts in frame slots. The
word of parameter number `j`, held in the caller's scratch slot `REXT + j`, is in the callee's
frame slot that `slotW` assigns to it: an owned word parameter's value, or the address of an owned
parameter's copy or of a reference parameter's place, which is what the parameter's `SI` says. -/
theorem FEnvRel.rparams {varTypes : List Ty} {env : Env varTypes} {S : List SI} (wq wp : Nat → Bool)
    (bp' : Nat) (f G : Frame) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o A j : Nat),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) →
      (∀ i, wp (j + i) = true → cs.getD i false = false) → args.Words wq env S f cs A j →
      (∀ i, i < (paramWords wp ps j).length →
        G (FR + i) = ((paramWords wp ps j).getD i (.imm 0)).eval f) →
      FEnvRel G (args.denote env) (slotW wp (args.locs wq cs o j) j) (args.semS wq bp' S env cs o A j)
  | _, _, .nil, _, _, _, _, _, _, _, _ => rfl
  | _, _, .own (t := t) a as, cs, o, A, j, hwq, hwc, hw, hG
  | _, _, .shr (t := t) a as, cs, o, A, j, hwq, hwc, hw, hG
  | _, _, .mut (t := t) a as, cs, o, A, j, hwq, hwc, hw, hG => by
    have hwq' : ∀ i, wq (j + 1 + i) = true → _ := fun i hi =>
      hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
    simp only [RArgs.locs, slotW, RArgs.denote, RArgs.semS]
    refine ⟨?_, FEnvRel.rparams wq wp bp' f G as cs.tail _ _ (j + 1) (by simpa using hwq') (wpc_tail hwc) hw.2.2
      fun i hi => ?_⟩
    · cases hj : wp j
      · simp only [Bool.false_eq_true, ite_false]; (try unfold refLocC); (try split) <;> trivial
      · have hk : ∀ o', G (FR + slotsIn (slotW wp (as.locs wq cs.tail o' (j + 1)) (j + 1))) =
            f (REXT + j) := fun o' => by
          rw [slotsIn_rlocs, hG _ (by simp [paramWords, hj])]
          simp [paramWords, hj, List.getD_eq_getElem?_getD, List.getElem?_append_right]
        first
        | (cases hq : wq j
           · simp only [hq, Bool.false_eq_true, ite_false, Loc.toW_ref, SlotRel, List.headD_cons]
             exact ⟨Nat.le_add_right _ _, (hk _).trans (hw.2.1 hq)⟩
           · have := hwq 0 (by simpa using hq)
             simp only [List.getD_cons_zero] at this
             simp only [hq, ite_true, Loc.toW_own, SlotRel, List.headD_cons]
             exact ⟨Nat.le_add_right _ _, Ty.wordTy_slotTy this, (Ty.wordTy_slotN this).symm,
               (wordsRel_one (Ty.wordTy_slotN this)).2 (by rw [hk]; exact hw.1 hq)⟩)
        | (have hc : cs.headD false = false := wpc_head hwc hj
           simp only [ite_true, hc, refLocC, Bool.false_eq_true, ite_false, Loc.toW_ref, SlotRel,
             List.headD_cons, Place.argSIc_A]
           exact ⟨Nat.le_add_right _ _, (hk _).trans (hw.2.1 hc)⟩)
    · rw [hG i (by simp only [paramWords, List.length_append]; omega)]
      simp only [paramWords, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end

/-! ## The callee's layout -/

section
variable {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {env : Env varTypes}

/-- Live storage of the caller is apart from any range of a pushed callee block whose live blocks
are apart. -/
theorem SI.Live.out_callee {bl : Blocks} {free d o len : Nat} {t : Ty} {s : SI} (h : s.Live bl free t)
    (hs : (bl.push d).Sep) (ho : o + len ≤ d) : s.Out t ((bl.calleeBase d).toNat + o) len := by
  have h1 := h.1
  unfold SI.Out Disj
  cases hsnd : s.snd with
  | none => simp only [hsnd] at h1 ⊢; have := Blocks.Covers.out_callee hs h1; omega
  | some q =>
    obtain ⟨f, A2⟩ := q
    simp only [hsnd] at h1 ⊢
    have := Blocks.Covers.out_callee hs h1.1; have := Blocks.Covers.out_callee hs h1.2; omega

theorem refLocC_off (c : Bool) (o : Nat) : (refLocC c o).off = o := by
  unfold refLocC; split <;> rfl

theorem refLocC_size (c : Bool) (o : Nat) (t : Ty) : Loc.size t (refLocC c o) = refW c := by
  unfold refLocC refW; split <;> rfl

theorem refLocC_ptr {c : Bool} {o o' w : Nat} (e : (refLocC c o).ptr = some (o', w)) :
    o' = o ∧ w = refW c := by
  unfold refLocC refW at *; split at e <;> simp_all [Loc.ptr]

theorem refW_ge (c : Bool) : 8 ≤ refW c := by unfold refW; split <;> omega

/-- The location that `slotW` gives an owned word parameter at `o`: its bytes, at `o` and without
a pointer. -/
theorem locW_own {b : Bool} {o k : Nat} (t : Ty) :
    (if b then (Loc.own o).toW k else .own o).off = o ∧
      Loc.size t (if b then (Loc.own o).toW k else .own o) = t.size ∧
      (if b then (Loc.own o).toW k else .own o).ptr = none := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- The location that `slotW` gives an owned parameter passed as an address at `o`: one address,
with its pointer slot at `o` when it is not marked. -/
theorem locW_ref {b : Bool} {o k : Nat} (t : Ty) :
    (if b then (Loc.ref o).toW k else .ref o).off = o ∧
      Loc.size t (if b then (Loc.ref o).toW k else .ref o) = 8 ∧
      ∀ o' w, (if b then (Loc.ref o).toW k else .ref o).ptr = some (o', w) → o' = o ∧ w = 8 := by
  cases b
  · exact ⟨rfl, rfl, fun _ _ e => by simp only [ite_false, Bool.false_eq_true, Loc.ptr_ref,
      Option.some.injEq, Prod.mk.injEq] at e; omega⟩
  · exact ⟨rfl, rfl, fun _ _ e => by simp [Loc.toW] at e⟩

/-- Proof-only evidence about the caller at a reference call that pushes a callee block of `d`
bytes. -/
structure CallerAt (bl : Blocks) (bp n d : Nat) (varTypes : List Ty) (locs : List Loc) (S : List SI)
    (W : List Bool) (env : Env varTypes) (h : Heap) : Prop where
  /-- the caller's layout -/
  lay : Lay bp n varTypes locs S W
  /-- memory represents the caller's variables -/
  envRel : MEnvRel h bp env locs S
  /-- the caller's variables' storage is live and outside its free part from `bp + n` on -/
  live : LiveS bl (bp + n) varTypes S
  /-- the watermark is inside the caller's block -/
  top : bp + n ≤ bl.cur.base.toNat + bl.cur.size
  /-- the live blocks and the callee's block are apart -/
  sep : (bl.push d).Sep

/-- Proof-only evidence that `[A, A + len)`, where a reference call's temporaries are, lies in a
live block and in the running block's free part from `free` on. -/
structure TempsIn (bl : Blocks) (free A len : Nat) : Prop where
  /-- the range starts at or above the watermark -/
  lo : free ≤ A
  /-- the range ends inside the running block -/
  hi : A + len ≤ bl.cur.base.toNat + bl.cur.size
  /-- a live block covers the range -/
  covers : bl.Covers A (A + len)

theorem TempsIn.sub {bl : Blocks} {free A len A' len' : Nat} (h : TempsIn bl free A len) (h1 : A ≤ A')
    (h2 : A' + len' ≤ A + len) : TempsIn bl free A' len' :=
  ⟨by have := h.lo; omega, by have := h.hi; omega, h.covers.mono h1 h2⟩

/-- The caller's temporaries are apart from the callee's block. -/
theorem TempsIn.out_callee {bl : Blocks} {free A len d o w : Nat} (h : TempsIn bl free A len)
    (hs : (bl.push d).Sep) (ho : o + w ≤ d) : Disj ((bl.calleeBase d).toNat + o) w A len := by
  have := Blocks.Covers.out_callee hs h.covers; unfold Disj; omega

/-- Storage in one piece inside one piece of live storage is live. -/
theorem SI.Live.part {bl : Blocks} {free : Nat} {t t' : Ty} {r s : SI} (h : r.Live bl free t')
    (hh : r.Holds t' s.A (s.sz t)) (hs : s.snd = none) : s.Live bl free t := by
  refine ⟨?_, by rw [SI.Out_none hs]; exact h.2.holds hh⟩
  simp only [hs]; exact h.holds hh

section
variable {bl : Blocks} {d : Nat} {h : Heap}

/-- The storage of a usable argument place other than a whole pair reference is live in the
caller's blocks and outside its free part. A whole variable's storage is its own, a slice's and a
pair's lie inside their array's or view's storage, and any other place is contiguous. -/
theorem _root_.Millipede.Place.argSI_live (H : CallerAt bl bp n d varTypes locs S W env h) {t : Ty}
    (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) :
    (p.argSI S env).Live bl (bp + n) t := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    rw [Place.var_argSI (Place.var_hole hg) (hnp hv)]
    exact H.live.root H.lay (.var m)
  · cases p with
    | @range T N q lo len =>
      -- a slice lies inside its array, a contiguous place
      have h1 : ((lo.denote env).toNat + (len.denote env).toNat) * T.size ≤ N * T.size :=
        Nat.mul_le_mul_right _ hg.2.2.1.2
      have h2 : (Place.argSI S env (.range q lo len)).sz (Ty.view T N) ≤
          (len.denote env).toNat * T.size := Nat.min_le_left _ _
      have h3 : (Ty.arr T N).size = N * T.size := rfl
      rw [Nat.add_mul] at h1
      refine (place_live q hg.1 hg.2.1 hg.2.2.1.1 H.envRel H.lay (extOk_parent_arr q H.envRel H.lay) H.live
        (Nat.le_refl _) H.top).part ?_ rfl
      simp only [Place.argSI] at h2 ⊢
      simp only [SI.Holds, SI.sz_mk_none, h3]; omega
    | @rangeS T N m lo len =>
      -- a sub-slice of a view lies inside the view's storage
      obtain ⟨-, hhold, -, -⟩ := rangeS_facts H.lay H.envRel m lo len hg.2.2.1
        (Place.onView_hole (.rangeS m lo len) rfl hg)
      have h2 : (Place.argSI S env (.rangeS m lo len)).sz (Ty.view T N) ≤
          (len.denote env).toNat * T.size := Nat.min_le_left _ _
      exact (H.live.root H.lay (.rangeS m lo len)).part
        (hhold.sub (Nat.le_refl _) (by simp only [Place.argSI] at h2 ⊢; omega)) rfl
    | pair2 q i j =>
      exact (pair2_at (W := W) H.lay H.envRel q i j hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2).live H.lay H.live
    | pair2S m i j =>
      exact (pair2S_at (W := W) H.lay H.envRel m i j hg.2.2.1 hg.2.2.2.1).live H.lay H.live
    | var m => simp [Place.isVarAt, Place.root] at hv
    | _ =>
      -- any other usable place is contiguous
      have hc := hg.1
      simp only [Place.refOk, Place.borrowOk] at hc
      rw [Place.argSI_contig _ _ _ hc (Or.inr (by simpa using hv))]
      exact place_live _ hc hg.2.1 hg.2.2.1 H.envRel H.lay (Or.inr (by simpa using hv)) H.live
        (Nat.le_refl _) H.top

/-- The storage of a reference parameter, its argument place's in the convention `c`, is live in
the caller's blocks and outside its free part. -/
theorem _root_.Millipede.Place.argSIc_live (H : CallerAt bl bp n d varTypes locs S W env h) {t : Ty}
    {c : Bool} (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S)
    (hc : p.ConvOk c S env) : (p.argSIc c S env).Live bl (bp + n) t := by
  have hlive := p.argSI_live H hg hnp
  unfold Place.argSIc; split
  · -- a contiguous place seen as two pieces, which lie in its one covered piece
    rename_i hh
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
    have hs := Place.argSI_snd S env p hh.2
    have he := (hc.2 hh.1 hh.2).2
    have hcv := hlive.covers hs
    have ho := (SI.Out_none hs).1 hlive.2
    simp only [SI.sz, SI.lim, he] at hcv ho
    refine ⟨⟨hcv.mono (Nat.le_refl _) ?_, hcv.mono ?_ ?_⟩, ?_⟩ <;>
      (try simp only [SI.Out, SI.sz, SI.lim, Nat.min_self]) <;> (try unfold Disj at ho ⊢) <;> omega
  · exact hlive

/-- Storage `s` of a parameter of type `t`, writable when `w`, shares no byte with the storage of a
later reference argument when either of the two is writable. -/
def _root_.Millipede.RArgs.RefsApart {varTypes : List Ty} (S : List SI) (env : Env varTypes) (s : SI) (t : Ty)
    (w : Bool) : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.RefsApart S env s t w
  | _, _, .shr (t := t') q as =>
    (w = true → ∀ x, s.In t x → ¬ (q.argSI S env).In t' x) ∧ as.RefsApart S env s t w
  | _, _, .mut (t := t') q as => (∀ x, s.In t x → ¬ (q.argSI S env).In t' x) ∧ as.RefsApart S env s t w

/-- Storage apart from every usable argument place's is apart from the reference arguments. -/
theorem _root_.Millipede.RArgs.refsApart_of {s : SI} {t : Ty} {w : Bool}
    (hq : ∀ {t' : Ty} (q : Place varTypes t'), q.ArgGood locs S env → q.NotPair S →
      ∀ x, s.In t x → ¬ (q.argSI S env).In t' x) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.Good locs S env → as.ExtOk S →
      as.RefsApart S env s t w
  | _, _, .nil, _, _ => trivial
  | _, _, .own _ as, hg, hx => RArgs.refsApart_of hq as hg.2 hx.2
  | _, _, .shr q as, hg, hx => ⟨fun _ => hq q hg.1 hx.1, RArgs.refsApart_of hq as hg.2 hx.2⟩
  | _, _, .mut q as, hg, hx => ⟨hq q hg.1 hx.1, RArgs.refsApart_of hq as hg.2 hx.2⟩

/-- A reference argument's storage is apart from the later reference arguments that the borrow
checker separates from it. -/
theorem _root_.Millipede.RArgs.refsApart_ref (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) {t : Ty} {ch wh : Bool} (ph : Place varTypes t)
    (hgh : ph.ArgGood locs S env) (hnph : ph.NotPair S) (hch : ph.ConvOk ch S env)
    (hwh : wh = true → W.getD ph.root false = true) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.Good locs S env → as.ExtOk S →
      as.Avoids ph.root ⟨wh, ph.path⟩ → as.mutW W → as.RefsApart S env (ph.argSIc ch S env) t wh
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own _ as, hg, hx, hav, hmw =>
    RArgs.refsApart_ref hl henv ph hgh hnph hch hwh as hg.2 hx.2 hav.2 hmw
  | _, _, .shr q as, hg, hx, hav, hmw =>
    ⟨fun hw x h1 h2 => arg_disj' hl henv ph q hgh hg.1 hnph hx.1
        (fun hr => by have := hav.1.2 hr.symm; simp [Loan.blocks, hw] at this; exact this)
        (fun _ => Or.inl (hwh hw)) x ((Place.argSIc_In hch).1 h1) h2,
      RArgs.refsApart_ref hl henv ph hgh hnph hch hwh as hg.2 hx.2 hav.2 hmw⟩
  | _, _, .mut q as, hg, hx, hav, hmw =>
    ⟨fun x h1 h2 => arg_disj' hl henv ph q hgh hg.1 hnph hx.1
        (fun hr => by have := hav.1.2 hr.symm; simp [Loan.blocks] at this; exact this)
        (fun _ => Or.inr hmw.1) x ((Place.argSIc_In hch).1 h1) h2,
      RArgs.refsApart_ref hl henv ph hgh hnph hch hwh as hg.2 hx.2 hav.2 hmw.2⟩

/-- A parameter with slot `lh` and storage `s` is compatible with the later parameters of the
callee at `B`, when its slot ends by `o` and holds its pointer, and its storage is apart from the
callee's bytes from `o` on, from the later temporaries and, as `RefsApart` says, from the later
reference arguments. -/
theorem compat_tail (H : CallerAt bl bp n d varTypes locs S W env h) (wq wp : Nat → Bool) {t : Ty}
    {lh : Loc} {s : SI} {w : Bool} (hlp : ∀ o' w', lh.ptr = some (o', w') → o' + w' ≤ lh.off + lh.size t)
    (hB : ∀ o' len, lh.off + lh.size t ≤ o' → o' + len ≤ d → s.Out t ((bl.calleeBase d).toNat + o') len) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o A j : Nat), lh.off + lh.size t ≤ o →
      o + as.frame wq cs j ≤ d → TempsIn bl (bp + n) A (as.temps wq cs j) → s.Out t A (as.temps wq cs j) →
      (∀ i, wp (j + i) = true → cs.getD i false = false) →
      as.Good locs S env → as.ExtOk S → as.ConvOk S env cs → as.RefsApart S env s t w →
      CompatAll (bl.calleeBase d).toNat t lh s w ps (slotW wp (as.locs wq cs o j) j)
        (as.semS wq (bl.calleeBase d).toNat S env cs o A j) as.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t') _ as, cs, o, A, j, ho, hd, hT, hTo, hwc, hg, hx, hcv, hR => by
    simp only [RArgs.frame, RArgs.temps] at hd hT hTo
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hd hT hTo ⊢
    · -- a later owned parameter passed as the address of its temporary at `A`
      have hS : s.Out t A t'.size := hTo.sub (Nat.le_refl _) (by omega)
      obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq cs.tail (o + 8) (j + 1)) (j + 1))) t'
      refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => ?_,
        fun _ x hx hx' => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx')),
        fun _ x hx' hx => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx'))⟩,
        compat_tail H wq wp hlp hB as cs.tail _ _ (j + 1) (by omega) (by omega)
          (hT.sub (by omega) (by omega)) (hTo.sub (by omega) (by omega)) (wpc_tail hwc) hg.2 hx.2 hcv hR⟩
      · rw [hlo, hls]; unfold Disj; omega
      · have := hlp _ _ e1
        rw [SI.Out_mk, SI.sz_mk_none]
        exact (hT.sub (Nat.le_refl _) (by omega)).out_callee H.sep (by omega)
      · obtain ⟨rfl, rfl⟩ := hlq _ _ e1
        exact hB _ _ ho (by omega)
    · -- a later word parameter, whose bytes are in the callee's block from `o` on
      have hS : s.Out t ((bl.calleeBase d).toNat + o) t'.size := hB o _ ho (by omega)
      obtain ⟨hlo, hls, hlq⟩ := locW_own (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq cs.tail (o + t'.size) (j + 1)) (j + 1))) t'
      refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => (by rw [hlq] at e1; cases e1),
        fun _ x hx hx' => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx')),
        fun _ x hx' hx => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx'))⟩,
        compat_tail H wq wp hlp hB as cs.tail _ _ (j + 1) (by omega) (by omega)
          hT hTo (wpc_tail hwc) hg.2 hx.2 hcv hR⟩
      · rw [hlo, hls]; unfold Disj; omega
      · have := hlp _ _ e1
        rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega
  | _, _, .shr (t := t') q as, cs, o, A, j, ho, hd, hT, hTo, hwc, hg, hx, hcv, hR => by
    simp only [RArgs.frame, RArgs.temps] at hd hT hTo
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    have hsw := refW_ge (cs.headD false)
    refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => ?_,
      fun hw x hx hx' => absurd ((Place.argSIc_In hcv.1).1 hx') (hR.1 hw x hx), fun hw => by cases hw⟩,
      compat_tail H wq wp hlp hB as cs.tail _ _ (j + 1) (by omega) (by omega)
        (hT.sub (by omega) (by omega)) (hTo.sub (by omega) (by omega)) (wpc_tail hwc) hg.2 hx.2 hcv.2 hR.2⟩
    · rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; unfold Disj; left; omega
    · have := hlp _ _ e1
      exact (q.argSIc_live H hg.1 hx.1 hcv.1).out_callee H.sep (by omega)
    · obtain ⟨rfl, rfl⟩ := refLocW_ptr e1
      exact hB _ _ ho (by omega)
  | _, _, .mut (t := t') q as, cs, o, A, j, ho, hd, hT, hTo, hwc, hg, hx, hcv, hR => by
    simp only [RArgs.frame, RArgs.temps] at hd hT hTo
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    have hsw := refW_ge (cs.headD false)
    refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => ?_,
      fun _ x hx hx' => absurd ((Place.argSIc_In hcv.1).1 hx') (hR.1 x hx),
      fun _ x hx' hx => absurd ((Place.argSIc_In hcv.1).1 hx') (hR.1 x hx)⟩,
      compat_tail H wq wp hlp hB as cs.tail _ _ (j + 1) (by omega) (by omega)
        (hT.sub (by omega) (by omega)) (hTo.sub (by omega) (by omega)) (wpc_tail hwc) hg.2 hx.2 hcv.2 hR.2⟩
    · rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; unfold Disj; left; omega
    · have := hlp _ _ e1
      exact (q.argSIc_live H hg.1 hx.1 hcv.1).out_callee H.sep (by omega)
    · obtain ⟨rfl, rfl⟩ := refLocW_ptr e1
      exact hB _ _ ho (by omega)

/-- A reference parameter's slot, which holds one address or two, is apart from its storage, the
argument place's, which is live in the caller's blocks. -/
theorem arg_single (H : CallerAt bl bp n d varTypes locs S W env h) {t : Ty} {c : Bool}
    (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hc : p.ConvOk c S env)
    (o m : Nat) (w : Bool) (hm : o + refW c ≤ m) (hd : o + refW c ≤ d) :
    Single (bl.calleeBase d).toNat m t (refLocC c o) (p.argSIc c S env) w := by
  have hout := (p.argSIc_live H hg hnp hc).out_callee H.sep hd
  refine ⟨by rw [refLocC_off, refLocC_size]; omega, ?_, fun _ => Place.argSIc_hole,
    fun H e => by rw [Place.argSIc_hole] at e; cases e⟩
  cases hcp : (c && !p.isPair2)
  · rw [Place.argSIc_of_not hcp] at hout ⊢
    cases hp2 : p.isPair2
    · -- one address
      have hc0 : c = false := by simpa [hp2] using hcp
      subst hc0
      have hs := Place.argSI_snd S env p hp2
      simp only [refLocC, Bool.false_eq_true, ↓reduceIte, refW] at hout ⊢
      exact ⟨hs, (SI.Out_none hs).1 hout⟩
    · -- the pair `p[i], p[j]`: two addresses
      rw [hc.1 hp2] at hout ⊢
      simp only [refLocC, ↓reduceIte, refW] at hout ⊢
      refine ⟨?_, hout⟩
      cases p with
      | @pair2 T N _ q i j =>
        exact pairSI_pair (pair2_at (W := W) H.lay H.envRel q i j hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
          hg.2.2.2.2).disj
      | @pair2S T N _ m' i j =>
        exact pairSI_pair (pair2S_at (W := W) H.lay H.envRel m' i j hg.2.2.1 hg.2.2.2.1).disj
      | _ => simp [Place.isPair2] at hp2
  · -- a contiguous place as two addresses
    have hc1 : c = true := by simp_all
    subst hc1
    simp only [refLocC, ↓reduceIte, refW] at hout ⊢
    exact ⟨Place.argSIc_pair hc hcp, hout⟩

/-- The slot that `slotW` gives a reference parameter: at `aref` when it is marked, which only a
parameter of one address is, and otherwise as `arg_single` says. -/
theorem arg_singleW (H : CallerAt bl bp n d varTypes locs S W env h) {t : Ty} {c : Bool}
    (p : Place varTypes t) (hg : p.ArgGood locs S env) (hnp : p.NotPair S) (hc : p.ConvOk c S env)
    (o m : Nat) (w : Bool) (hm : o + refW c ≤ m) (hd : o + refW c ≤ d) (b : Bool)
    (hb : b = true → c = false) (k : Nat) :
    Single (bl.calleeBase d).toNat m t (if b then (refLocC c o).toW k else refLocC c o)
      (p.argSIc c S env) w := by
  have := arg_single H p hg hnp hc o m w hm hd
  cases b
  · exact this
  · obtain rfl := hb rfl; exact this

/-- Storage live in the caller's blocks stays live in the blocks once a call pushes the callee's
block, and outside the callee's free part from any watermark `n'` inside its block. -/
theorem SI.Live.push {free : Nat} {t : Ty} {s : SI} (hl : s.Live bl free t) {n' : Nat}
    (hs : (bl.push d).Sep) (hn' : n' ≤ d) : s.Live (bl.push d) ((bl.calleeBase d).toNat + n') t := by
  have hb : (bl.push d).cur.base.toNat = (bl.calleeBase d).toNat := by simp [Blocks.push]
  have hsz : (bl.push d).cur.size = d := by simp [Blocks.push]
  refine ⟨?_, ?_⟩
  · -- each covered piece stays covered
    have h1 := hl.1
    cases hsnd : s.snd with
    | none => simp only [hsnd] at h1 ⊢; exact h1.push d
    | some q => obtain ⟨f, A2⟩ := q; simp only [hsnd] at h1 ⊢; exact ⟨h1.1.push d, h1.2.push d⟩
  · -- the callee's free part is inside its block, which is apart from the caller's blocks
    rw [hb, hsz, show (bl.calleeBase d).toNat + d - ((bl.calleeBase d).toNat + n') = d - n' by omega]
    exact hl.out_callee hs (by omega)

/-- The callee's parameters are live in the blocks after the call pushes the callee's block, and
outside its free part from its watermark `n'` on. A word parameter's bytes lie in the callee's
block below `n'`, an owned parameter passed as an address is the caller's temporary, which a
caller's block covers, and a reference parameter is its argument place's live storage. -/
theorem LiveS.rparamS (H : CallerAt bl bp n d varTypes locs S W env h) (wq : Nat → Bool) {n' : Nat}
    (hn' : n' ≤ d) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o A j : Nat),
      o + args.frame wq cs j ≤ n' → bl.Covers A (A + args.temps wq cs j) →
      args.Good locs S env → args.ExtOk S → args.ConvOk S env cs →
      LiveS (bl.push d) ((bl.calleeBase d).toNat + n') ps
        (args.semS wq (bl.calleeBase d).toNat S env cs o A j)
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, cs, o, A, j, ho, hA, hg, hx, hcv => by
    have hb : (bl.push d).cur.base.toNat = (bl.calleeBase d).toNat := by simp [Blocks.push]
    have hsz : (bl.push d).cur.size = d := by simp [Blocks.push]
    simp only [RArgs.frame, RArgs.temps] at ho hA
    simp only [RArgs.semS]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero,
      Nat.zero_add] at ho hA ⊢
    · -- an owned parameter passed as an address: the caller's temporary, outside the callee's block
      refine ⟨⟨?_, ?_⟩, LiveS.rparamS H wq hn' as cs.tail (o + 8) (A + t.size) (j + 1) (by omega)
        (hA.mono (by omega) (by omega)) hg.2 hx.2 hcv⟩
      · show (bl.push d).Covers A (A + SI.sz _ t); rw [SI.sz_mk_none]
        exact (hA.mono (Nat.le_refl _) (by omega)).push d
      · have := Blocks.Covers.out_callee H.sep (hA.mono (Nat.le_refl _) (show A + t.size ≤ _ by omega))
        rw [SI.Out_mk, SI.sz_mk_none, hb, hsz]; unfold Disj; omega
    · -- a word parameter, in the callee's block below its watermark
      exact ⟨SI.Live.own hb (by omega) (by omega),
        LiveS.rparamS H wq hn' as cs.tail (o + t.size) A (j + 1) (by omega) hA hg.2 hx.2 hcv⟩
  | _, _, .shr p as, cs, o, A, j, ho, hA, hg, hx, hcv
  | _, _, .mut p as, cs, o, A, j, ho, hA, hg, hx, hcv => by
    simp only [RArgs.frame, RArgs.temps] at ho hA
    exact ⟨(p.argSIc_live H hg.1 hx.1 hcv.1).push H.sep hn',
      LiveS.rparamS H wq hn' as cs.tail _ _ (j + 1) (by omega) (hA.mono (by omega) (by omega))
        hg.2 hx.2 hcv.2⟩

/-- The callee's layout, with its block at `B`, the base of the block that the call pushes: a word
parameter's bytes are in the callee's block, any other owned parameter is the caller's temporary
from `A` on, and a reference parameter is its argument place's storage. The callee's bytes, the
temporaries in the caller's free part and the caller's live storage are apart, and the borrow
checker separates the reference arguments. -/
theorem rargs_lay (H : CallerAt bl bp n d varTypes locs S W env h) (wq wp : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o A j : Nat),
      o + args.frame wq cs j ≤ d → TempsIn bl (bp + n) A (args.temps wq cs j) →
      (∀ i, wp (j + i) = true → cs.getD i false = false) →
      args.Good locs S env → args.ExtOk S → args.ConvOk S env cs → args.Sep → args.mutW W →
      Lay (bl.calleeBase d).toNat (o + args.frame wq cs j) ps (slotW wp (args.locs wq cs o j) j)
        (args.semS wq (bl.calleeBase d).toNat S env cs o A j) args.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, cs, o, A, j, hd, hT, hwc, hg, hx, hcv, hsep, hmw => by
    simp only [RArgs.frame, RArgs.temps] at hd hT
    simp only [RArgs.frame, RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hd hT ⊢
    · -- an owned parameter passed as the address of its temporary at `A`, in the caller's free part
      have ih := rargs_lay H wq wp as cs.tail (o + 8) (A + t.size) (j + 1) (by omega)
        (hT.sub (by omega) (by omega)) (wpc_tail hwc) hg.2 hx.2 hcv hsep hmw
      rw [show o + (8 + as.frame wq cs.tail (j + 1)) = o + 8 + as.frame wq cs.tail (j + 1) by omega]
      obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq cs.tail (o + 8) (j + 1)) (j + 1))) t
      have hA := hT.sub (Nat.le_refl _) (len' := t.size) (by omega)
      refine ⟨⟨by rw [hlo, hls]; omega, ?_, fun _ => rfl, fun _ e => by cases e⟩,
        compat_tail H wq wp (fun o1 w1 e1 => by obtain ⟨rfl, rfl⟩ := hlq _ _ e1; omega)
          (fun o' len _ hd' => by rw [SI.Out_mk, SI.sz_mk_none]; exact hA.out_callee H.sep hd') as cs.tail _ _ (j + 1) (by omega) (by omega)
          (hT.sub (by omega) (by omega)) (by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega)
          (wpc_tail hwc) hg.2 hx.2 hcv
          (RArgs.refsApart_of (fun q hgq hnq x hx1 hx2 =>
            ((q.argSI_live H hgq hnq).out hA.lo hA.hi).not_In
              (by simpa only [SI.In_mk, SI.sz_mk_none] using hx1) hx2) as hg.2 hx.2), ih⟩
      cases wp j
      · exact ⟨rfl, hA.out_callee H.sep (by omega)⟩
      · exact ⟨rfl, hA.out_callee H.sep (by omega)⟩
    · -- a word parameter, whose bytes are in the callee's block at `o`
      have ih := rargs_lay H wq wp as cs.tail (o + t.size) A (j + 1) (by omega) hT (wpc_tail hwc)
        hg.2 hx.2 hcv hsep hmw
      rw [show o + (t.size + as.frame wq cs.tail (j + 1)) = o + t.size + as.frame wq cs.tail (j + 1) by omega]
      obtain ⟨hlo, hls, hlq⟩ := locW_own (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq cs.tail (o + t.size) (j + 1)) (j + 1))) t
      refine ⟨⟨by rw [hlo, hls]; omega, ?_, fun _ => rfl, fun _ e => by cases e⟩,
        compat_tail H wq wp (fun o1 w1 e1 => by rw [hlq] at e1; cases e1)
          (fun o' len ho' _ => by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega)
          as cs.tail _ _ (j + 1) (by omega) (by omega) hT
          (by have := hT.out_callee H.sep (o := o) (w := t.size) (by omega)
              rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj at this ⊢; omega)
          (wpc_tail hwc) hg.2 hx.2 hcv
          (RArgs.refsApart_of (fun q hgq hnq x hx1 hx2 =>
            ((q.argSI_live H hgq hnq).out_callee H.sep (o := o) (len := t.size) (by omega)).not_In
              (by simpa only [SI.In_mk, SI.sz_mk_none] using hx1) hx2) as hg.2 hx.2), ih⟩
      cases wp j
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  | _, _, .shr (t := t) p as, cs, o, A, j, hd, hT, hwc, hg, hx, hcv, hsep, hmw => by
    simp only [RArgs.frame, RArgs.temps] at hd hT
    have ih := rargs_lay H wq wp as cs.tail (o + refW (cs.headD false))
      (A + if cs.headD false then 16 else 0) (j + 1) (by omega) (hT.sub (by omega) (by omega)) (wpc_tail hwc)
      hg.2 hx.2 hcv.2 hsep.2 hmw
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    have hlive := p.argSIc_live H hg.1 hx.1 hcv.1
    exact ⟨arg_singleW H p hg.1 hx.1 hcv.1 o _ false (by omega) (by omega) _ (wpc_head hwc) _,
      compat_tail H wq wp (fun o1 w1 e1 => by
          obtain ⟨rfl, rfl⟩ := refLocW_ptr e1; rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; omega)
        (fun o' len _ hd' => hlive.out_callee H.sep hd') as cs.tail _ _ (j + 1)
        (by rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; omega) (by omega) (hT.sub (by omega) (by omega))
        (hlive.out (by have := hT.lo; omega) (by have := hT.hi; omega)) (wpc_tail hwc) hg.2 hx.2 hcv.2
        (RArgs.refsApart_ref H.lay H.envRel p hg.1 hx.1 hcv.1 (fun e => by cases e) as hg.2 hx.2 hsep.1 hmw),
      ih⟩
  | _, _, .mut (t := t) p as, cs, o, A, j, hd, hT, hwc, hg, hx, hcv, hsep, hmw => by
    simp only [RArgs.frame, RArgs.temps] at hd hT
    have ih := rargs_lay H wq wp as cs.tail (o + refW (cs.headD false))
      (A + if cs.headD false then 16 else 0) (j + 1) (by omega) (hT.sub (by omega) (by omega)) (wpc_tail hwc)
      hg.2 hx.2 hcv.2 hsep.2 hmw.2
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    have hlive := p.argSIc_live H hg.1 hx.1 hcv.1
    exact ⟨arg_singleW H p hg.1 hx.1 hcv.1 o _ true (by omega) (by omega) _ (wpc_head hwc) _,
      compat_tail H wq wp (fun o1 w1 e1 => by
          obtain ⟨rfl, rfl⟩ := refLocW_ptr e1; rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; omega)
        (fun o' len _ hd' => hlive.out_callee H.sep hd') as cs.tail _ _ (j + 1)
        (by rw [refLocW_off, refLocW_size _ (wpc_head hwc)]; omega) (by omega) (hT.sub (by omega) (by omega))
        (hlive.out (by have := hT.lo; omega) (by have := hT.hi; omega)) (wpc_tail hwc) hg.2 hx.2 hcv.2
        (RArgs.refsApart_ref H.lay H.envRel p hg.1 hx.1 hcv.1 (fun _ => hmw.1) as hg.2 hx.2 hsep.1 hmw.2),
      ih⟩

end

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

/-- A writable byte of a reference callee's parameters is in the callee's parameter bytes from
`bp' + o` on, in the caller's temporaries from `A` on, or in the storage of a `&mut` argument
place. An owned word parameter is in the callee's block, any other owned parameter is its copy
among the temporaries, and a `&mut` parameter is its argument place's storage. -/
theorem _root_.Millipede.RArgs.inW_semS {varTypes : List Ty} {S : List SI} {env : Env varTypes}
    {wq : Nat → Bool} {bp' x : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o A j : Nat), as.ConvOk S env cs →
      InW ps (as.semS wq bp' S env cs o A j) as.modeW x →
      InR (bp' + o) (as.frame wq cs j) x ∨ InR A (as.temps wq cs j) x ∨ as.InMut S env x
  | _, _, .nil, _, _, _, _, _, h => (h : False).elim
  | _, _, .own (t := t) _ as, cs, o, A, j, hcv, h => by
    -- the parameter itself, by `wq j`, or a later one
    rcases h with ⟨_, h⟩ | h
    · by_cases hw : wq j <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, SI.In_mk, SI.sz_mk_none,
        InR] at h ⊢ <;> simp only [RArgs.frame, RArgs.temps, hw, ite_true, ite_false,
        Bool.false_eq_true, InR] <;> omega
    · rcases RArgs.inW_semS as cs.tail _ _ (j + 1) hcv h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simp only [RArgs.temps, InR] at h ⊢; omega
      · right; right; exact h
  | _, _, .shr p as, cs, o, A, j, hcv, h => by
    rcases h with ⟨e, _⟩ | h
    · cases e
    · rcases RArgs.inW_semS as cs.tail _ _ (j + 1) hcv.2 h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simp only [RArgs.temps, InR] at h ⊢; omega
      · right; right; exact h
  | _, _, .mut p as, cs, o, A, j, hcv, h => by
    rcases h with ⟨_, h⟩ | h
    · right; right; exact Or.inl ((Place.argSIc_In hcv.1).1 h)
    · rcases RArgs.inW_semS as cs.tail _ _ (j + 1) hcv.2 h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simp only [RArgs.temps, InR] at h ⊢; omega
      · right; right; exact Or.inr h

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

/-- The in-place components of a callee are its `&mut` parameters, which `slotW` leaves outside
the frame slots when no parameter it marks is passed as two addresses: a marked `&mut` parameter is
one address, at `aref`. -/
theorem _root_.Millipede.RArgs.mutIdx_notSlot {varTypes : List Ty} {wq wp : Nat → Bool} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o j : Nat),
      (∀ i, wp (j + i) = true → cs.getD i false = false) → ∀ x ∈ as.mutIdx j,
      j ≤ x ∧ ((slotW wp (as.locs wq cs o j) j).getD (x - j) default).isSlot = false
  | _, _, .nil, _, _, _, _, x, h => by simp [RArgs.mutIdx] at h
  | _, _, .own (t := t) _ as, cs, o, j, hwp, x, h => by
    have := RArgs.mutIdx_notSlot (wq := wq) as cs.tail (o + if wq j then t.size else 8) (j + 1)
      (fun i hi => by
      have := hwp (i + 1) (by rw [← hi]; congr 1; omega)
      cases cs <;> simp at this ⊢ <;> exact this) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.locs, slotW] using this.2
  | _, _, .shr _ as, cs, o, j, hwp, x, h => by
    have := RArgs.mutIdx_notSlot (wq := wq) as cs.tail (o + refW (cs.headD false)) (j + 1) (fun i hi => by
      have := hwp (i + 1) (by rw [← hi]; congr 1; omega)
      cases cs <;> simp at this ⊢ <;> exact this) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.locs, slotW] using this.2
  | _, _, .mut _ as, cs, o, j, hwp, x, h => by
    simp only [RArgs.mutIdx, List.mem_cons] at h
    rcases h with rfl | h
    · -- the parameter itself: one address, kept as `aref` when marked
      refine ⟨Nat.le_refl _, ?_⟩
      simp only [Nat.sub_self, RArgs.locs, slotW, List.getD_cons_zero]
      cases hx : wp x
      · simp only [Bool.false_eq_true, ite_false, refLocC]; split <;> rfl
      · have hc : cs.headD false = false := by
          have h0 := hwp 0 (by simpa using hx)
          cases cs <;> simp at h0 ⊢ <;> exact h0
        simp only [ite_true, hc, refLocC, Bool.false_eq_true, ite_false, Loc.toW_ref, Loc.isSlot_aref]
    · have := RArgs.mutIdx_notSlot (wq := wq) as cs.tail (o + refW (cs.headD false)) (j + 1) (fun i hi => by
        have := hwp (i + 1) (by rw [← hi]; congr 1; omega)
        cases cs <;> simp at this ⊢ <;> exact this) x h
      refine ⟨by omega, ?_⟩
      rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.locs, slotW] using this.2

theorem callTl_ok {varTypes ps os : List Ty} (r : Ty) (as : RArgs varTypes ps os) (locs : List Loc) :
    (callTl r as).Ok as.modeW locs := by
  intro c hc
  have := RArgs.mutIdx_modeW as 0 c.1 (List.of_mem_zip hc).1
  simpa using this.2

/-- The components the callee's tail mode leaves in place are the `&mut` argument places. -/
theorem _root_.Millipede.RArgs.compAt_of {varTypes : List Ty} {S : List SI} {env : Env varTypes} {m : Heap}
    {wq : Nat → Bool} {bp' : Nat} {SS : List SI} (bs : List UInt8) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (j o A b : Nat), as.ConvOk S env cs →
      (∀ i, SS.getD (j + i) default = (as.semS wq bp' S env cs o A j).getD i default) →
      (∀ c ∈ (as.mutIdx j).zip ((tupOffs os b).zip (os.map Ty.size)),
        slice bs c.2.1 ((SS.getD c.1 default).lim c.2.2) =
          rdS m (SS.getD c.1 default) ((SS.getD c.1 default).lim c.2.2)) →
      as.CompAt S env m (slice bs b (Ty.tup os).size)
  | _, _, .nil, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, cs, j, o, A, b, hcv, hal, hc =>
    RArgs.compAt_of bs as cs.tail (j + 1) _ _ b hcv (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .shr p as, cs, j, o, A, b, hcv, hal, hc =>
    RArgs.compAt_of bs as cs.tail (j + 1) _ _ b hcv.2 (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .mut (t := t) (os := os') p as, cs, j, o, A, b, hcv, hal, hc => by
    have hs := sndOff_add_le t (Ty.tup os')
    have hf := fst_le_sndOff t (Ty.tup os')
    simp only [RArgs.mutIdx, tupOffs, List.map_cons, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp] at hc
    obtain ⟨h0, hc⟩ := hc
    have e := hal 0
    rw [Nat.add_zero] at e
    simp only [e] at h0
    have e0 : (RArgs.semS wq bp' S env (RArgs.mut p as) cs o A j).getD 0 default =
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
      exact RArgs.compAt_of bs as cs.tail (j + 1) _ _ _ hcv.2 (fun i => by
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
and no other live byte below the watermark or above the running block changed. The later argument
places are where they were at the call, because the borrow checker separates them, and their
obligations still hold. -/
theorem writeBack_rel {bl : Blocks} {d : Nat} {env₀ : Env varTypes} {h₀ : Heap}
    (H : CallerAt bl bp n d varTypes locs S W env₀ h₀) (hbase : bl.cur.base.toNat = bp) (m : Heap) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (env : Env varTypes) (m₀ : Heap)
      (vs : (Ty.tup os).carrier) (TB : List UInt8) (prev : List (Nat × (Nat × Nat))),
      MEnvRel m₀ bp env locs S → as.MutGood locs S env → as.ExtOk S → as.Sep → as.mutW W →
      as.mutOk prev = true → as.backOk env vs → as.ViewBack S env vs →
      Data.reprBytes vs TB → as.CompAt S env m TB →
      (∀ a, InLive bl a → a < bp + n ∨ bp + bl.cur.size ≤ a → ¬ as.InMut S env a →
        m (UInt64.ofNat a) = m₀ (UInt64.ofNat a)) →
      MEnvRel m bp (as.writeBack env vs) locs S
  | _, _, .nil, env, m₀, _, _, _, henv, _, _, _, _, _, _, _, _, _, hm =>
    henv.congr fun x hx =>
      have hv := Lay.vis_live hbase (by have := H.top; omega) H.lay H.live hx
      hm x hv.1 hv.2 id
  | _, _, .own _ as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo, hbk, hvb, hvs, hc, hm =>
    writeBack_rel H hbase m as env m₀ vs TB prev henv hg hx.2 hsep hw hmo hbk hvb hvs hc hm
  | _, _, .shr _ as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo, hbk, hvb, hvs, hc, hm =>
    writeBack_rel H hbase m as env m₀ vs TB prev henv hg hx.2 hsep.2 hw hmo hbk hvb hvs hc hm
  | _, _, .mut (t := t) (os := os') p as, env, m₀, vs, TB, prev, henv, hg, hx, hsep, hw, hmo,
      hbk, hvb, hvs, hc, hm => by
    obtain ⟨hgp, hg⟩ := hg
    simp only [RArgs.mutOk, Bool.and_eq_true] at hmo
    obtain ⟨hv1, hv2⟩ := pair_repr vs TB hvs
    -- the memory with only this place updated
    let m₁ : Heap := fun x =>
      if (p.argSI S env).In t x.toNat then m x else m₀ x
    have hm₁ : ∀ a, InLive bl a → m₁ (UInt64.ofNat a) =
        if (p.argSI S env).In t a then m (UInt64.ofNat a)
        else m₀ (UInt64.ofNat a) :=
      fun a ha => by
        simp only [m₁, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (ha.lt H.sep.of_push)]
    have hn : n ≤ bl.cur.size := by have := H.top; omega
    have henv₁ := p.arg_set' H.lay henv hbase hn H.live hgp hx.1 hw.1 m₁ vs.1 hbk.1 hvb.1
      (fun a ha _ hn => by rw [hm₁ a ha, ite_eq_right hn]) _ hv1
      (by
        -- the place's storage is live, so `m₁` reads `m` there
        rw [rdS_congr (h' := m₁) (h := m) fun i hi => by
          have hlv := (p.argSI_live { H with envRel := henv } hgp hx.1).in (SI.In_at hi)
          rw [hm₁ _ hlv.1, ite_eq_left (SI.In_at hi)]]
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
    exact writeBack_rel H hbase m as (p.set env vs.1) m₁ vs.2 _ ((p.root, p.setWin) :: prev) henv₁
      (hgood as ((p.root, p.setWin) :: prev) (List.mem_cons_self) hav hg hmo.2) hx.2 hsep.2 hw.2 hmo.2
      (hback as vs.2 hav hbk.2) (hvback as vs.2 hav hvb.2) hv2
      ((hmut as hav).2 _ hc.2)
      (fun a ha hr hn => by
        rw [(hmut as hav).1] at hn
        rw [hm₁ a ha]
        split
        · rfl
        · rename_i hin
          exact hm a ha hr fun h => h.elim hin hn)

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
    {h : Heap} {w : World} {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w) :
    ArmOk (.callRefB name req body args k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2, avoids := fun _ _ h => h.2 }

/-- No parameter of a reference callee has a hole. -/
theorem semS_hole {varTypes : List Ty} {S : List SI} {env : Env varTypes} {wq : Nat → Bool} {bp' : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o A k i : Nat),
      ((as.semS wq bp' S env cs o A k).getD i default).hole = none
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .own _ as, cs, o, A, k, i | _, _, .shr _ as, cs, o, A, k, i
  | _, _, .mut _ as, cs, o, A, k, i => by
    cases i with
    | zero =>
      simp only [RArgs.semS, List.getD_cons_zero]
      first | exact Place.argSIc_hole | split <;> rfl
    | succ i => simp only [RArgs.semS, List.getD_cons_succ]; exact semS_hole as _ _ _ _ i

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
theorem semS_ext {varTypes : List Ty} {S : List SI} {env : Env varTypes} {wq : Nat → Bool} {bp' : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o A k i : Nat), as.ConvOk S env cs →
      ((as.semS wq bp' S env cs o A k).getD i default).ext ≠ none →
      (∃ m, (i, m) ∈ as.views 0) ∨ cs.getD i false = true ∨
        ∃ x, (S.getD x default).ext ≠ none ∧
          ∀ vok mok j, as.VSafe x vok mok j = true → vok (j + i) = true ∨ mok (j + i) = true
  | _, _, .nil, _, _, _, _, _, _, h => absurd rfl h
  | _, _, .own (t := t) _ as, cs, o, A, k, i, hcv, h => by
    cases i with
    | zero => simp only [RArgs.semS, List.getD_cons_zero] at h; split at h <;> exact absurd rfl h
    | succ i =>
      simp only [RArgs.semS, List.getD_cons_succ] at h
      rcases semS_ext as cs.tail _ _ _ i hcv h with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
      · exact Or.inl ⟨m, by simpa [RArgs.views] using views_mem_succ as hm []⟩
      · exact Or.inr (Or.inl (by rwa [getD_tail] at hp))
      · refine Or.inr (Or.inr ⟨x, hxe, fun vok mok j h' => ?_⟩)
        simp only [RArgs.VSafe, Bool.and_eq_true] at h'
        have := hv vok mok (j + 1) h'.2; rwa [show j + 1 + i = j + (i + 1) by omega] at this
  | _, _, .shr p as, cs, o, A, k, i, hcv, h | _, _, .mut p as, cs, o, A, k, i, hcv, h => by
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
      rcases semS_ext as cs.tail _ _ _ i hcv.2 h with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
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

/-- The frame of a callee that is passed the arguments `args` of a reference call from the caller's
frame `shape`, with its block at `calleeBase` and the caller's temporaries from `temps` on. The
parameters that `inSlot` marks arrive in frame slots, an owned word parameter that `wordParam`
marks is in the callee's block, any other owned parameter is its copy among the temporaries, and a
reference parameter lies on the storage of the caller's place it refers to. -/
def FrameShape.refCallee (shape : FrameShape) {varTypes ps os : List Ty} (args : RArgs varTypes ps os)
    (wordParam inSlot : Nat → Bool) (conv : List Bool) (env : Env varTypes) (calleeBase temps : Nat)
    (frameBytes : Nat) : FrameShape :=
  { locations := slotW inSlot (args.locs wordParam conv 0 0) 0
    slotInfo := args.semS wordParam calleeBase shape.slotInfo env conv 0 temps 0
    writable := args.modeW
    frameBase := calleeBase
    frameBytes := frameBytes }

/-- `omega` on goals about a reference call's callee frame, whose fields it reads through
`FrameShape.refCallee`. -/
local macro "omega_callee" : tactic =>
  `(tactic| first | omega | (simp only [FrameShape.refCallee] at *; omega))

/-- Proof-only evidence: the static facts about a reference call's arguments that the soundness
case derives once from its hypotheses. Each argument is well formed for the caller's storage, its
slice views go only to a callee that uses them through their elements, and the call's convention
fits the arguments' storage. -/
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

/-- A reference call whose arguments the checker accepted has the static facts `CallRefArgFacts`
in every state satisfying its hypotheses. -/
theorem CallRefArgFacts.of {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hm : args.memOk = true) (hvw : args.viewsOk body = true) : CallRefArgFacts shape env body args := by
  have hg := args.good_of (locs := shape.locations) hm H.lawful.1 H.safe.1 (fun i H' h' => (H.hole i H' h').1)
    fun i hs => by have := (H.sl.na i hs).1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1
  have hxo : args.ExtOk shape.slotInfo := RArgs.extOk_of H.lay H.vs args 0 fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1
  refine ⟨hg, hxo, ?_, args.convOk_of H.lay H.envRel _ 0 hg hxo (by
    simp only [RArgs.viewsOk, Bool.and_eq_true] at hvw; exact hvw.2)⟩
  intro i m hm
  simp only [RArgs.viewsOk, Bool.and_eq_true] at hvw
  have := List.all_eq_true.mp hvw.1 _ hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1, fun e => this.2.resolve_left (by simp [e])⟩

/-- Proof-only evidence: the state after a reference call's argument code, which writes the
temporaries at the caller's watermark and loads every argument word into the scratch slots. The
frame base and the memory outside the temporaries are unchanged, the caller's variables are still
represented, the temporaries hold the owned copies and the pairs' addresses, and the scratch slots
hold the argument words. -/
structure CallRefPassed (run : RunSetting) (bl : Blocks) {varTypes ps os : List Ty} {r : Ty}
    (shape : FrameShape) (env : Env varTypes) (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (f : Frame) (h : Heap) (f₁ : Frame) (h₁ : Heap) : Prop where
  /-- the argument code runs from `f, h` to `f₁, h₁` -/
  runs : Runs run bl (rargsPass body.wordParam args (callConv body args) shape.locations
    shape.frameBytes) f h f₁ h₁
  /-- the base pointer is unchanged -/
  basePtr : f₁ BP = f BP
  /-- memory outside the temporaries is unchanged -/
  outside : ∀ (a : Nat), a < UInt64.size →
    ¬InR (shape.frameBase + shape.frameBytes) (args.temps body.wordParam (callConv body args) 0) a →
    h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- memory still represents the caller's variables -/
  heapRep : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo
  /-- the temporaries hold the owned copies and the pairs' addresses -/
  temps : args.TempsOk body.wordParam h₁ shape.frameBase shape.slotInfo env (callConv body args)
    shape.frameBytes 0
  /-- the scratch slots hold the argument words -/
  words : args.Words body.wordParam env shape.slotInfo f₁ (callConv body args)
    (shape.frameBase + shape.frameBytes) 0

/-- A reference call's temporaries fit in the bytes its arguments reserve. -/
theorem _root_.Millipede.RArgs.temps_le_bytes {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (j : Nat),
      args.temps wq cs j ≤ args.bytes
  | _, _, .nil, _, _ => Nat.le_refl _
  | _, _, .own _ as, cs, j | _, _, .shr _ as, cs, j | _, _, .mut _ as, cs, j => by
    have := RArgs.temps_le_bytes wq as cs.tail (j + 1)
    simp only [RArgs.temps, RArgs.bytes, Mode.bytes]; split <;> omega

/-- A reference call's argument code runs to a state `CallRefPassed`. It copies the owned
arguments with `rargsCopy_runs` and then loads the words with `rargsWords_runs`. -/
theorem callRef_pass {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (F : CallRefArgFacts shape env body args) (hq : REXT + ps.length ≤ FR) :
    ∃ (f₁ : Frame) (h₁ : Heap), CallRefPassed run bl shape env body args f h f₁ h₁ := by
  -- the temporaries fit in the caller's room
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hwp : ∀ i, body.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true := fun i hi => by
    simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at hi
    exact hi.1.2
  -- the copies, which change only the temporaries
  obtain ⟨f₀, h₁, hr₀, hb₀, hout₁, htemps⟩ := rargsCopy_runs (run := run) body.wordParam H.lay H.base
    H.live H.sep args (callConv body args) 0 0 f h H.bpOk H.envRel H.sl.rel F.good F.extOk F.conv
    (by omega)
  simp only [Nat.add_zero] at hr₀ hout₁ htemps
  have henv₁ : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo :=
    H.envRel.congr fun x hx => by
      have hv := Lay.vis_live H.base (by omega) H.lay H.live hx
      exact hout₁ x (hv.1.lt64 H.sep) (by unfold InR; omega)
  -- the words, which change only scratch slots below `FR`
  obtain ⟨f₁, hr₁, hb₁, -, hws⟩ := rargsWords_runs (run := run) body.wordParam H.lay H.base H.live
    H.sep (by omega) args (callConv body args) shape.frameBytes 0 f₀ h₁ hwp (by simpa using hq)
    (hb₀.trans H.bpOk) henv₁ (H.sl.rel.keep hr₀.keep) F.good F.extOk F.conv
  exact ⟨f₁, h₁, Runs.seq hr₀ hr₁, hb₁.trans hb₀, hout₁, henv₁, htemps, hws⟩

/-- The callee's two-address parameters hold, in memory `h`, the bytes of their temporaries in
memory `hsrc`: a parameter that the convention `cs` passes as two addresses, at offset `o` of the
callee's block at `B`, holds the 16 bytes of its temporary at `bp + D`. -/
def _root_.Millipede.RArgs.PairsAt {varTypes : List Ty} (wq : Nat → Bool) (h hsrc : Heap) (B bp : Nat) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat → Nat → Prop
  | _, _, .nil, _, _, _, _ => True
  | _, _, .own (t := t) _ as, cs, o, D, j =>
    as.PairsAt wq h hsrc B bp cs.tail (o + if wq j then t.size else 8) (D + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr _ as, cs, o, D, j | _, _, .mut _ as, cs, o, D, j =>
    (cs.headD false = true → rd h (B + o) 16 = rd hsrc (bp + D) 16) ∧
      as.PairsAt wq h hsrc B bp cs.tail (o + refW (cs.headD false)) (D + if cs.headD false then 16 else 0) (j + 1)

/-- Memory `h` represents a reference callee's parameters in the callee's block at `B` when it
represents the caller's variables, holds the temporaries from `bp + D` on and holds the copies of
the two-address temporaries in the callee's block. A word parameter is in a frame slot, an owned
parameter passed by address is its temporary, a reference parameter is its argument place, and a
two-address parameter's slot holds its temporary's two addresses. -/
theorem MEnvRel.rparams {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    {env : Env varTypes} {h : Heap} {bp n : Nat} (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) (wq wp vs : Nat → Bool) (B : Nat) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o D j : Nat),
      (∀ i, wp (j + i) = !((args.conv vs j).getD i false)) →
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) →
      args.Good locs S env → args.ExtOk S → args.ConvOk S env (args.conv vs j) →
      args.TempsOk wq h bp S env (args.conv vs j) D j →
      args.PairsAt wq h h B bp (args.conv vs j) o D j →
      MEnvRel h B (args.denote env) (slotW wp (args.locs wq (args.conv vs j) o j) j)
        (args.semS wq B S env (args.conv vs j) o (bp + D) j)
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, o, D, j, hwp, hwq, hg, hx, hcv, hT, hP => by
    have hwj : wp j = true := by simpa [RArgs.conv] using hwp 0
    have ih := MEnvRel.rparams hl henv wq wp vs B as (o + if wq j then t.size else 8)
      (D + if wq j then 0 else t.size) (j + 1) (fun i => by
        rw [show j + 1 + i = j + (i + 1) by omega, hwp (i + 1)]; rfl)
      (fun i hi => hwq (i + 1) (by rw [← hi]; congr 1; omega)) hg.2 hx.2 hcv hT.2 hP
    simp only [RArgs.denote, RArgs.locs, RArgs.semS, RArgs.conv, slotW, hwj, ite_true, MEnvRel]
    refine ⟨?_, ?_, by first | exact ih | (rw [Nat.add_assoc bp D]; exact ih) | simpa only [Nat.add_assoc] using ih⟩
    · -- a word parameter is in a slot, an owned one passed by address is its temporary
      cases hq : wq j
      · intro _
        exact VarRel.of_exact (by simpa [hq] using hT.1 hq)
      · have hts := Ty.wordTy_slotTy (hwq 0 (by simpa using hq))
        simp only [List.getD_cons_zero] at hts
        simp [hq, Loc.toW, Loc.isSlot, hts]
    · cases wq j <;> simp [Loc.toW, PtrOk]
  | _, _, .shr (t := t) p as, o, D, j, hwp, hwq, hg, hx, hcv, hT, hP
  | _, _, .mut (t := t) p as, o, D, j, hwp, hwq, hg, hx, hcv, hT, hP => by
    have ih := MEnvRel.rparams hl henv wq wp vs B as (o + refW (t.pairTy && vs j))
      (D + if (t.pairTy && vs j) then 16 else 0) (j + 1) (fun i => by
        rw [show j + 1 + i = j + (i + 1) by omega, hwp (i + 1)]; rfl)
      (fun i hi => hwq (i + 1) (by rw [← hi]; congr 1; omega)) hg.2 hx.2 hcv.2 hT.2 hP.2
    simp only [RArgs.denote, RArgs.locs, RArgs.semS, RArgs.conv, slotW, List.headD_cons, MEnvRel]
    refine ⟨fun _ => Place.argSIc_varRel hcv.1 (p.arg_get' hl henv hg.1 hx.1), ?_,
      by first | exact ih | (rw [Nat.add_assoc bp D]; exact ih) | simpa only [Nat.add_assoc] using ih⟩
    -- one address is a slot; two addresses are the copy of the temporary's
    have hwj : wp j = !(t.pairTy && vs j) := by simpa [RArgs.conv] using hwp 0
    rcases Bool.eq_false_or_eq_true (t.pairTy && vs j) with hc | hc <;>
      simp only [hc, hwj, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true,
        refLocC, Loc.toW] at hT hP ⊢
    · have hptr := hT.1 (by simp [RArgs.conv, hc])
      have e := hP.1 (by simp [RArgs.conv, hc])
      rw [show (16 : Nat) = 8 + 8 from rfl, rd_add, rd_add] at e
      have e1 := List.append_inj_left e (by simp)
      have e2 := List.append_inj_right e (by simp)
      exact ⟨by rw [e1]; exact hptr.1, fun f' A2 h2 => by rw [e2]; exact hptr.2 f' A2 h2⟩
    · trivial

/-- `pairsIn` skips a parameter that is not passed as two addresses. -/
theorem pairsIn_skip {l : Loc} (hl : ∀ o, l ≠ .ref2 o) (ls : List Loc) (k : Nat) :
    pairsIn (l :: ls) k = pairsIn ls k := by
  cases l <;> first | rfl | exact absurd rfl (hl _)

/-- The callee's copy of its two-address parameters: from the frame slots from `k` on, which hold
the addresses of the caller's temporaries of two addresses, `pairsIn` copies each temporary's 16
bytes to its parameter's offset in the callee's block at `B`. Only `RT` and the callee's parameter
bytes change. Each copy is one `copyB_runs`, and the temporaries, apart from the callee's block,
keep their bytes for the later copies. -/
theorem pairsIn_runs {varTypes : List Ty} {env : Env varTypes} {S : List SI} {bl : Blocks}
    (wq wp vs : Nat → Bool) (B bp : Nat) (f : Frame) (hsrc : Heap) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o D j k : Nat) (G : Frame) (h : Heap),
      (∀ i, wp (j + i) = true → (args.conv vs j).getD i false = false) →
      args.Words wq env S f (args.conv vs j) (bp + D) j →
      (∀ i, i < (pairWords (args.conv vs j) j).length →
        G (k + i) = ((pairWords (args.conv vs j) j).getD i (.imm 0)).eval f) →
      G BP = UInt64.ofNat B → FR ≤ k →
      B + o + args.frame wq (args.conv vs j) j ≤ UInt64.size →
      bp + D + args.temps wq (args.conv vs j) j ≤ UInt64.size →
      (B + o + args.frame wq (args.conv vs j) j ≤ bp + D ∨
        bp + D + args.temps wq (args.conv vs j) j ≤ B + o) →
      bl.Covers (B + o) (B + o + args.frame wq (args.conv vs j) j) →
      bl.Covers (bp + D) (bp + D + args.temps wq (args.conv vs j) j) →
      (∀ i, i < args.temps wq (args.conv vs j) j →
        h (UInt64.ofNat (bp + D + i)) = hsrc (UInt64.ofNat (bp + D + i))) →
      ∃ G' h', Runs run bl (pairsIn (slotW wp (args.locs wq (args.conv vs j) o j) j) k) G h G' h' ∧
        (∀ x, x ≠ RT → G' x = G x) ∧
        (∀ a, a < UInt64.size → ¬ InR (B + o) (args.frame wq (args.conv vs j) j) a →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
        args.PairsAt wq h' hsrc B bp (args.conv vs j) o D j
  | _, _, .nil, _, _, _, _, G, h, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨G, h, Runs.skip _ _, fun _ _ => rfl, fun _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) _ as, o, D, j, k, G, h, hwp, hw, hG, hB, hk, hs1, hs2, hdj, hc1, hc2, hsrc' => by
    -- an owned parameter is never two addresses: `pairsIn` skips it
    simp only [RArgs.conv, RArgs.frame, RArgs.temps, RArgs.Words, RArgs.PairsAt, RArgs.locs, slotW,
      pairWords, List.tail_cons, Bool.false_eq_true, ite_false, List.nil_append] at hw hG hs1 hs2 hdj hc1 hc2 hsrc' ⊢
    rw [pairsIn_skip (by intro o' e; revert e; cases wp j <;> cases wq j <;> simp [Loc.toW])]
    obtain ⟨G', h', hr, hk', hout, hp⟩ := pairsIn_runs wq wp vs B bp f hsrc as
      (o + if wq j then t.size else 8) (D + if wq j then 0 else t.size) (j + 1) k G h
      (wpc_tail hwp) (by rw [← Nat.add_assoc]; exact hw.2.2) hG hB hk (by omega) (by omega) (by omega)
      (hc1.mono (by omega) (by omega)) (hc2.mono (by omega) (by omega))
      fun i hi => by rw [← Nat.add_assoc bp, Nat.add_assoc (bp + D)]; exact hsrc' _ (by omega)
    exact ⟨G', h', hr, hk', fun a ha hn => hout a ha (by unfold InR at hn ⊢; omega), hp⟩
  | _, _, .shr (t := t) _ as, o, D, j, k, G, h, hwp, hw, hG, hB, hk, hs1, hs2, hdj, hc1, hc2, hsrc'
  | _, _, .mut (t := t) _ as, o, D, j, k, G, h, hwp, hw, hG, hB, hk, hs1, hs2, hdj, hc1, hc2, hsrc' => by
    simp only [RArgs.conv, RArgs.frame, RArgs.temps, RArgs.Words, RArgs.PairsAt, RArgs.locs, slotW,
      pairWords, List.tail_cons, List.headD_cons] at hw hG hs1 hs2 hdj hc1 hc2 hsrc' ⊢
    rcases Bool.eq_false_or_eq_true (t.pairTy && vs j) with hc | hc
    case inr =>
      -- one address: `pairsIn` skips it
      simp only [hc, Bool.false_eq_true, ite_false, List.nil_append, Nat.add_zero, Nat.zero_add, refW, refLocC] at hw hG hs1 hs2 hdj hc1 hc2 hsrc' ⊢
      rw [pairsIn_skip (by intro o' e; split at e <;> simp [Loc.toW] at e)]
      obtain ⟨G', h', hr, hk', hout, hp⟩ := pairsIn_runs wq wp vs B bp f hsrc as (o + 8) D (j + 1) k G h
        (wpc_tail hwp) hw.2.2 hG hB hk (by omega) (by omega) (by omega)
        (hc1.mono (by omega) (by omega)) (hc2.mono (by omega) (by omega)) fun i hi => hsrc' i (by omega)
      exact ⟨G', h', hr, hk', fun a ha hn => hout a ha (by unfold InR at hn ⊢; omega),
        fun e => absurd e (by decide), hp⟩
    case inl =>
      -- two addresses: the parameter stays in the callee's block and its temporary is copied there
      have hwj : wp j = false := by
        cases e : wp j
        · rfl
        · have := hwp 0 (by simpa using e); simp [RArgs.conv, hc] at this
      simp only [hc, ite_true, refW, refLocC, hwj, Bool.false_eq_true, ite_false, pairsIn,
        List.length_cons, List.length_append] at hw hG hs1 hs2 hdj hc1 hc2 hsrc' ⊢
      have hGk : G k = UInt64.ofNat (bp + D) := by
        have := hG 0 (by omega); simp only [Nat.add_zero, List.getD_cons_zero, List.singleton_append,
          eval_slot] at this
        rw [this]; exact hw.1 trivial
      obtain ⟨G₁, hG₁, hr₁⟩ := copyB_runs (run := run) (bl := bl) (.slot k) (.slot BP)
        (by intro e; cases e; simp [RT, FR] at hk) (by decide) 16 0 o (bp + D) B G h
        (by simpa using hGk) (by simpa using hB) (by omega) (by omega) (by omega)
        (hc2.mono (by omega) (by omega)) (hc1.mono (by omega) (by omega))
      simp only [Nat.add_zero] at hr₁
      have hsrc₁ : ∀ i, i < as.temps wq (as.conv vs (j + 1)) (j + 1) →
          wr h (B + o) (rd h (bp + D) 16) (UInt64.ofNat (bp + (D + 16) + i)) =
            hsrc (UInt64.ofNat (bp + (D + 16) + i)) := fun i hi => by
        rw [wr_out (by simp; omega) (by omega) (by simp; omega), show bp + (D + 16) + i = bp + D + (16 + i) by omega]
        exact hsrc' _ (by omega)
      obtain ⟨G', h', hr, hk', hout, hp⟩ := pairsIn_runs wq wp vs B bp f hsrc as (o + 16) (D + 16) (j + 1) (k + 1)
        G₁ _ (wpc_tail hwp) (by rw [← Nat.add_assoc]; exact hw.2.2)
        (fun i hi => by
          rw [hG₁ _ (by simp only [RT, FR] at hk ⊢; omega), show k + 1 + i = k + (i + 1) by omega,
            hG (i + 1) (by omega)]
          simp [List.getD_eq_getElem?_getD])
        (by rw [hG₁ _ (by decide)]; exact hB) (by omega) (by omega) (by omega) (by omega)
        (hc1.mono (by omega) (by omega)) (hc2.mono (by omega) (by omega)) hsrc₁
      refine ⟨G', h', Runs.seq hr₁ hr, fun x hx => (hk' x hx).trans (hG₁ x hx), fun a ha hn => ?_,
        fun _ => ?_, hp⟩
      · rw [hout a ha (by unfold InR at hn ⊢; omega)]
        exact wr_out (by simp; omega) ha (by unfold InR at hn; simp; omega)
      · -- the parameter's bytes: later copies leave them, and they are the temporary's
        rw [rd_congr (h := wr h (B + o) (rd h (bp + D) 16)) fun i hi => hout _ (by omega)
          (by unfold InR; omega)]
        have := rd_wr h (B + o) (rd h (bp + D) 16) (by simp; omega)
        rw [rd_length] at this
        rw [this]; exact rd_congr fun i hi => hsrc' i (by omega)


/-- A reference callee's parameter in a frame slot is an owned word parameter: a reference
parameter is passed as an address in a slot or as two addresses in the callee's block, and an owned
parameter that is not a word as the address of its temporary. -/
theorem _root_.Millipede.RArgs.slotW_wq {varTypes : List Ty} (wq wp : Nat → Bool) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (cs : List Bool) (o j i : Nat),
      (∀ i, wp (j + i) = true → cs.getD i false = false) →
      ((slotW wp (as.locs wq cs o j) j).getD i default).isSlot = true → wq (j + i) = true
  | _, _, .nil, _, _, _, _, _, h => by simp [slotW, RArgs.locs] at h; exact absurd h (by decide)
  | _, _, .own _ as, cs, o, j, i, hwc, h | _, _, .shr _ as, cs, o, j, i, hwc, h
  | _, _, .mut _ as, cs, o, j, i, hwc, h => by
    cases i with
    | zero =>
      have hc := hwc 0
      simp only [slotW, RArgs.locs, List.getD_cons_zero, Nat.add_zero] at h hc ⊢
      revert h hc
      cases wp j <;> cases wq j <;> cases cs <;> simp [Loc.toW, refLocC] <;>
        rename_i c _ <;> cases c <;> simp [Loc.toW]
    | succ i =>
      simp only [slotW, RArgs.locs, List.getD_cons_succ] at h
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact RArgs.slotW_wq wq wp as _ _ (j + 1) i (wpc_tail hwc) h

/-- After a reference call's argument code, the callee's body meets its hypotheses `MHyp` in the
block that the call pushes at `B`, in every block state with the caller's running and suspended
blocks whose live blocks are apart. The callee's frame `G` has `B` in `BP` and the argument words in
its parameter slots, and its memory `h'` agrees with the caller's on the caller's live blocks and
holds the copies of the two-address temporaries. The callee's layout is `rargs_lay`'s, its
parameters are represented by `MEnvRel.rparams` and `FEnvRel.rparams`, and its storage is live by
`LiveS.rparamS`. -/
theorem callRef_calleeHyp {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁)
    (bl' : Blocks) (G : Frame) (h' : Heap) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep)
    (hG : G BP = (bl'.push (callRefFrame body args).data).cur.base)
    (hGp : ∀ i, i < (paramWords (args.wp body) ps 0).length →
      G (FR + i) = ((paramWords (args.wp body) ps 0).getD i (.imm 0)).eval f₁)
    (hh' : ∀ a, InLive bl' a → h' (UInt64.ofNat a) = h₁ (UInt64.ofNat a))
    (hpairs : args.PairsAt body.wordParam h' h' (bl'.push (callRefFrame body args).data).cur.base.toNat
      shape.frameBase (callConv body args) 0 shape.frameBytes 0) :
    MHyp run (bl'.push (callRefFrame body args).data) body (callTl r args)
      (shape.refCallee args body.wordParam (args.wp body) (callConv body args) env
        (bl'.push (callRefFrame body args).data).cur.base.toNat (shape.frameBase + shape.frameBytes)
        ((callRefFrame body args).paramBytes + r.size))
      (callRefFrame body args).paramBytes (args.denote env) G h' w := by
  -- the callee's block, and the caller's temporaries in the caller's running block
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hsz : (bl'.push (callRefFrame body args).data).cur.size = (callRefFrame body args).data := by
    simp [Blocks.push]
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hbase' : bl'.cur.base.toNat = shape.frameBase := hbc ▸ H.base
  have hroom' : shape.frameBytes + args.temps body.wordParam (callConv body args) 0 ≤ bl'.cur.size := by
    rw [hbc]; omega
  have htemp : bl'.Covers (shape.frameBase + shape.frameBytes)
      (shape.frameBase + shape.frameBytes + args.temps body.wordParam (callConv body args) 0) :=
    ((Blocks.cov_cur hbase' hsep.of_push hroom').1).mono (by omega) (by omega)
  have HC : CallerAt bl' shape.frameBase shape.frameBytes (callRefFrame body args).data varTypes
      shape.locations shape.slotInfo shape.writable env h₁ :=
    ⟨H.lay, pass.heapRep, H.live.congr hbc hbs hbln, by rw [hbase']; rw [hbc]; omega, hsep⟩
  have hT : TempsIn bl' (shape.frameBase + shape.frameBytes) (shape.frameBase + shape.frameBytes)
      (args.temps body.wordParam (callConv body args) 0) := ⟨Nat.le_refl _, by rw [hbase']; omega, htemp⟩
  have hwc : ∀ i, args.wp body (0 + i) = true → (callConv body args).getD i false = false := fun i hi => by
    simpa [RArgs.wp] using hi
  have hwq : ∀ i, body.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true := fun i hi => by
    simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at hi
    exact hi.1.2
  have hfr : 0 + args.frame body.wordParam (callConv body args) 0 ≤ (callRefFrame body args).data := by
    first | omega | (simp only [callRefFrame]; omega)
  have hlay0 := rargs_lay HC body.wordParam (args.wp body) args (callConv body args) 0
    (shape.frameBase + shape.frameBytes) 0 hfr hT hwc F.good F.extOk F.conv H.frozen.1 H.restr.1
  have hlive : ∀ n', n' ≤ (callRefFrame body args).data →
      args.frame body.wordParam (callConv body args) 0 ≤ n' →
      LiveS (bl'.push (callRefFrame body args).data) ((bl'.calleeBase (callRefFrame body args).data).toNat + n') ps
        (args.semS body.wordParam (bl'.calleeBase (callRefFrame body args).data).toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) := fun n' h1 h2 =>
    LiveS.rparamS HC body.wordParam h1 args (callConv body args) 0 _ 0 (by omega) htemp F.good F.extOk F.conv
  -- the caller's variables and the temporaries keep their bytes in `h'`
  have henv' : MEnvRel h' shape.frameBase env shape.locations shape.slotInfo :=
    pass.heapRep.congr fun x hx => hh' x ((Lay.vis_live H.base (by omega) H.lay H.live hx).1.congr hbc hbs hbln)
  have hT' := pass.temps.congr args (callConv body args) shape.frameBytes 0 fun a h1 h2 =>
    hh' a (htemp.mono (show _ ≤ a by omega) (show a + 1 ≤ _ by omega))
  have hrel := MEnvRel.rparams H.lay henv' body.wordParam (args.wp body)
    (fun j => body.VSafe j (callTl r args)) (bl'.push (callRefFrame body args).data).cur.base.toNat
    args 0 shape.frameBytes 0 (fun i => by simp [RArgs.wp, callConv]) hwq F.good F.extOk F.conv hT' hpairs
  have hfe := FEnvRel.rparams body.wordParam (args.wp body) (bl'.push (callRefFrame body args).data).cur.base.toNat
    f₁ G args (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0 hwq hwc pass.words hGp
  rw [hB] at hrel hfe ⊢
  exact { conf := hCb, tmOk := callTl_ok r args _, restr := H.restr.2.1, lawful := H.lawful.2.1,
          frozen := H.frozen.2.1, hole := HoleAv.none_of (semS_hole args (callConv body args) 0 _ 0)
          lay := hlay0.mono (by simp only [FrameShape.refCallee, callRefFrame]; omega)
          dn := by simp [Tl.dsz, FrameShape.refCallee]
          away := by
            simp only [FrameShape.refCallee, Tl.dsz]
            exact Lay.away (bl := bl'.push (callRefFrame body args).data) hB (by first | omega | (simp only [callRefFrame]; omega))
              (by rw [hsz]; first | omega | (simp only [callRefFrame]; omega)) hlay0 (hlive _ hfr (by omega))
          base := hB, sep := hsep
          bpOk := by rw [hG, ← hB]; simp only [FrameShape.refCallee, UInt64.ofNat_toNat]
          envRel := hrel
          safe := H.safe.2.2.1 _ _ H.safe.2.1
          notHalted := H.notHalted
          room := by simp only [FrameShape.refCallee, hsz, callRefFrame]; omega
          vs := fun i hi => by
            rcases semS_ext args (callConv body args) _ _ 0 i F.conv hi with ⟨m, hm⟩ | hp | ⟨x, hxe, hv⟩
            · exact (F.views _ _ hm).1
            · simpa using RArgs.conv_getD _ args 0 i hp
            · have := H.vs x hxe
              simp only [Exp.VSafe, Bool.and_eq_true] at this
              rcases hv _ _ 0 this.1 with h' | h'
              · simpa using h'
              · simp only [Nat.zero_add, Bool.and_eq_true] at h'; exact h'.1
          sl := ⟨SlotsOk.slotW _ _ 0 (args.locs_base? _ _ 0 0), hfe, fun i hi =>
            ⟨by have := RArgs.slotW_wq _ _ args _ 0 0 i hwc hi
                simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this; exact this.2,
              by simp [Tl.vars]⟩⟩
          live := by
            simp only [FrameShape.refCallee]
            exact hlive _ (by first | omega | (simp only [callRefFrame]; omega)) (by first | omega | (simp only [callRefFrame]; omega)) }


/-- `RArgs.PairsAt` reads its source memory only at the temporaries. -/
theorem _root_.Millipede.RArgs.PairsAt.congr {varTypes : List Ty} {wq : Nat → Bool} {h hsrc hsrc' : Heap}
    {B bp : Nat} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (o D j : Nat),
      (∀ i, i < args.temps wq cs j →
        hsrc' (UInt64.ofNat (bp + D + i)) = hsrc (UInt64.ofNat (bp + D + i))) →
      args.PairsAt wq h hsrc B bp cs o D j → args.PairsAt wq h hsrc' B bp cs o D j
  | _, _, .nil, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, cs, o, D, j, hm, hP => by
    simp only [RArgs.temps, RArgs.PairsAt] at hm hP ⊢
    refine RArgs.PairsAt.congr as _ _ _ _ (fun i hi => ?_) hP
    have := hm ((if wq j then 0 else t.size) + i) (by omega)
    rwa [show bp + D + ((if wq j then 0 else t.size) + i) = bp + (D + if wq j then 0 else t.size) + i by
      omega] at this
  | _, _, .shr _ as, cs, o, D, j, hm, hP | _, _, .mut _ as, cs, o, D, j, hm, hP => by
    simp only [RArgs.temps, RArgs.PairsAt] at hm hP ⊢
    refine ⟨fun hc => (hP.1 hc).trans (rd_congr fun i hi => (hm i (by rw [if_pos hc]; omega)).symm),
      RArgs.PairsAt.congr as _ _ _ _ (fun i hi => ?_) hP.2⟩
    have := hm ((if cs.headD false then 16 else 0) + i) (by omega)
    rwa [show bp + D + ((if cs.headD false then 16 else 0) + i) =
      bp + (D + if cs.headD false then 16 else 0) + i by omega] at this

/-- A reference callee's code from its entry, in the block that the call pushes at `B`: it copies its
two-address temporaries into its block with `pairsIn` and runs its body, which meets its hypotheses
by `callRef_calleeHyp`. The entry frame `G` has `B` in `BP`, the argument words in the parameter
slots and the temporaries' addresses after them, and the entry memory agrees with the caller's on
the caller's live blocks. The bytes that `keep` marks are protected in the callee and outside its
parameters' bytes, so the copies keep them too. -/
theorem callRef_body_sim {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w) (ihb : MSoundAt run body)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁)
    (bl' : Blocks) (G : Frame) (h₀ : Heap) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep)
    (hG : G BP = (bl'.push (callRefFrame body args).data).cur.base)
    (hGp : ∀ i, i < (paramWords (args.wp body) ps 0).length →
      G (FR + i) = ((paramWords (args.wp body) ps 0).getD i (.imm 0)).eval f₁)
    (hGq : ∀ i, i < (pairWords (callConv body args) 0).length →
      G (FR + (paramWords (args.wp body) ps 0).length + i) =
        ((pairWords (callConv body args) 0).getD i (.imm 0)).eval f₁)
    (hh₀ : ∀ a, InLive bl' a → h₀ (UInt64.ofNat a) = h₁ (UInt64.ofNat a))
    (keep : Nat → Prop)
    (hkeep : ∀ a, keep a →
      Prot (bl'.push (callRefFrame body args).data).cur.base.toNat
        ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).data
        (callRefFrame body args).paramBytes ((callTl r args).dsz (.pair r (.tup os))) ps
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) args.modeW a ∧
      (a < (bl'.push (callRefFrame body args).data).cur.base.toNat ∨
        (bl'.push (callRefFrame body args).data).cur.base.toNat +
          args.frame body.wordParam (callConv body args) 0 ≤ a))
    (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
        (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
          (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩),
        K, G, h₀, w, cl, Blocks.any⟩ K
      (TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)))
      keep (body.exec run.oracle .nil run.costModel .nil (callTl r args).hb (args.denote env) w)
      (SProt (callRefFrame body args).paramLocs args.modeW) := by
  -- the callee's block and the caller's temporaries, apart
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hsz : (bl'.push (callRefFrame body args).data).cur.size = (callRefFrame body args).data := by
    simp [Blocks.push]
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hbase' : bl'.cur.base.toNat = shape.frameBase := hbc ▸ H.base
  have hcov := Blocks.cov_cur hbase' hsep.of_push
    (show shape.frameBytes + args.temps body.wordParam (callConv body args) 0 ≤ bl'.cur.size by rw [hbc]; omega)
  have htemp : bl'.Covers (shape.frameBase + shape.frameBytes)
      (shape.frameBase + shape.frameBytes + args.temps body.wordParam (callConv body args) 0) :=
    hcov.1.mono (by omega) (by omega)
  have hdisj := Blocks.Covers.out_callee hsep htemp
  have hcb : (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data < 2 ^ 64 :=
    hsep.2 _ List.mem_cons_self
  have hfr : args.frame body.wordParam (callConv body args) 0 ≤ (callRefFrame body args).data := by
    simp only [callRefFrame]; omega
  have hoc : ∀ a, InLive bl' a → a < (bl'.calleeBase (callRefFrame body args).data).toNat ∨
      (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data ≤ a :=
    fun a ha => outside_callee hsep ha
  rw [hB] at hkeep ⊢
  generalize (bl'.calleeBase (callRefFrame body args).data).toNat = Bn at hB hkeep hdisj hcb hoc ⊢
  -- the same facts with the convention unfolded, as `pairsIn_runs` states them
  have hT2 : shape.frameBase + shape.frameBytes +
      args.temps body.wordParam (args.conv (fun j => body.VSafe j (callTl r args)) 0) 0 ≤ UInt64.size := by
    have := hcov.2; rw [← Nat.add_assoc] at this; exact this
  have hdisj' : shape.frameBase + shape.frameBytes +
        args.temps body.wordParam (args.conv (fun j => body.VSafe j (callTl r args)) 0) 0 ≤ Bn ∨
      Bn + (callRefFrame body args).data ≤ shape.frameBase + shape.frameBytes := hdisj
  have hfr' : args.frame body.wordParam (args.conv (fun j => body.VSafe j (callTl r args)) 0) 0 ≤
      (callRefFrame body args).data := hfr
  -- the copies of the two-address temporaries
  obtain ⟨G', h', hr, hG', hout, hP⟩ := pairsIn_runs (bl := bl'.push (callRefFrame body args).data)
    body.wordParam (args.wp body) (fun j => body.VSafe j (callTl r args)) Bn shape.frameBase f₁ h₀ args 0
    shape.frameBytes 0 (FR + (paramWords (args.wp body) ps 0).length) G h₀
    (fun i hi => by simpa [RArgs.wp] using hi) pass.words hGq (by rw [hG, ← hB]; simp) (by omega)
    (by simp only [UInt64.size]; omega) hT2 (by omega)
    (Blocks.Covers.cur (by rw [hB]; omega) (by rw [hB, hsz]; omega)) (htemp.push _) fun _ _ => rfl
  have hP' := hP.congr (hsrc' := h') args _ _ _ _ fun i hi => hout _ (by omega)
    (by unfold InR; omega)
  have Hc := callRef_calleeHyp H hCb F pass bl' G' h' hbc hbs hbln hsep
    (by rw [hG' BP (by decide)]; exact hG) (fun i hi => (hG' _ (by simp only [FR, RT]; omega)).trans (hGp i hi))
    (fun a ha => by
      have := hoc a ha
      rw [hout a (ha.lt64 hsep.of_push) (by unfold InR; omega)]; exact hh₀ a ha)
    (by rw [hB]; exact hP')
  rw [hB] at Hc
  refine MSimAt.runs H.notHalted hr (hG' BP (by decide))
    (fun a ha hl => hout a (hl.lt64 hsep) (by
      have : a < Bn ∨ Bn + args.frame body.wordParam (args.conv (fun j => body.VSafe j (callTl r args)) 0) 0 ≤ a :=
        (hkeep a ha).2
      unfold InR; omega)) ?_
  exact (ihb.app Hc K cl).weaken fun a ha => by
    rw [hsz]; exact (hkeep a ha).1


/-- A reference call's callee starts with the call's operands in its frame slots from `FR` on: the
result pointer when the result has bytes, then the parameters' words and the pairs' words. -/
theorem callOpsR_frame {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (f : Frame) (i : Nat) :
    Frame.ofList ((callOpsR body args).map (Operand.eval f)) (FR + i) =
      (((if resPtr r then [Operand.slot RRES] else ([] : List Operand)) ++
        (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0)).getD i (.imm 0)).eval f := by
  simp only [Frame.ofList, callOpsR, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  cases (((if resPtr r then [Operand.slot RRES] else []) ++
    (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0)))[i]? <;> rfl

/-- The lowering of a reference call: the call's tick, the argument code, then the call and the
continuation, with the result pointer set up first when the result goes through it, and the
returned words stored at the watermark when the result is returned as words. -/
theorem lowerM_callRefB {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp [] (r :: varTypes) u)
    (tm : Tl) (ρ : List Loc) (n d : Nat) :
    lowerM (.callRefB name req body args k) tm ⟨ρ, n, d⟩ =
      .seq (.tick (.callR args.depth args.refs args.ownWords))
        (.seq (rargsPass body.wordParam args (callConv body args) ρ n)
        (if resPtr r then
          .seq (.bin .add RRES (.slot BP)
              (.imm (UInt64.ofNat (n + args.temps body.wordParam (callConv body args) 0))))
            (.seq (.call name (max (callOpsR body args).length
                  ((callRefFrame body args).firstFree + body.slotNeed)) (callRefFrame body args).data
                (.seq (.block BP) (sretBody ((callOpsR body args).length - FR - 1)
                  ((callRefFrame body args).paramBytes - 8) (callRefFrame body args).paramBytes r.size
                  (.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
                    (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                      (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩))))
                [.slot RA] (callOpsR body args) REXT (callRefFrame body args).data)
              (lowerM k tm.up ⟨.own (n + args.temps body.wordParam (callConv body args) 0) :: ρ,
                n + args.temps body.wordParam (callConv body args) 0 + r.size, d⟩))
        else if refWordRet r then
          .seq (.call name (max (callOpsR body args).length
                ((callRefFrame body args).firstFree + body.slotNeed)) (callRefFrame body args).data
              (.seq (.block BP)
                (.seq (.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
                  (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                    (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩))
                  (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN)))
              (retSlots RX r.slotN) (callOpsR body args) REXT (callRefFrame body args).data)
            (.seq (stSlots (scalarWidth r.size) (.slot BP) (n + args.temps body.wordParam (callConv body args) 0)
                REXT r.slotN)
              (lowerM k tm.up ⟨.own (n + args.temps body.wordParam (callConv body args) 0) :: ρ,
                n + args.temps body.wordParam (callConv body args) 0 + r.size, d⟩))
        else
          .seq (.call name (max (callOpsR body args).length
                ((callRefFrame body args).firstFree + body.slotNeed)) (callRefFrame body args).data
              (.seq (.block BP)
                (.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
                  (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                    (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩)))
              [] (callOpsR body args) 0 (callRefFrame body args).data)
            (lowerM k tm.up ⟨.own (n + args.temps body.wordParam (callConv body args) 0) :: ρ,
              n + args.temps body.wordParam (callConv body args) 0, d⟩))) := (rfl)

/-- A byte that a reference call's caller keeps across the call, which is live, outside the caller's
free part and in the storage of no `&mut` argument, is protected in the callee and lies outside the
callee's parameter bytes. The callee writes only its block, the caller's temporaries and the `&mut`
argument places (`RArgs.inW_semS`). -/
theorem callRef_keep {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (F : CallRefArgFacts shape env body args) (bl' : Blocks)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (a : Nat) (hl : InLive bl' a)
    (ha : a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a)
    (hn : ¬ args.InMut shape.slotInfo env a) :
    Prot (bl'.push (callRefFrame body args).data).cur.base.toNat
        ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).data
        (callRefFrame body args).paramBytes ((callTl r args).dsz (.pair r (.tup os))) ps
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) args.modeW a ∧
      (a < (bl'.push (callRefFrame body args).data).cur.base.toNat ∨
        (bl'.push (callRefFrame body args).data).cur.base.toNat +
          args.frame body.wordParam (callConv body args) 0 ≤ a) := by
  have ho : a < (bl'.calleeBase (callRefFrame body args).data).toNat ∨
      (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data ≤ a :=
    outside_callee hsep hl
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hfr : args.frame body.wordParam (callConv body args) 0 + r.size ≤ (callRefFrame body args).data := by
    dsimp only; split <;> omega
  have hpb : (callRefFrame body args).paramBytes + r.size ≤ (callRefFrame body args).data := by
    dsimp only; omega
  have hdz : (callTl r args).dsz (.pair r (.tup os)) = r.size := rfl
  rw [hB, hdz]
  generalize (bl'.calleeBase (callRefFrame body args).data).toNat = Bn at ho ⊢
  refine ⟨⟨by omega, fun e => by unfold InR at e; omega, fun e => ?_⟩, by omega⟩
  rcases args.inW_semS (callConv body args) 0 _ 0 F.conv e with e | e | e
  · unfold InR at e; omega
  · unfold InR at e; omega
  · exact hn e


/-- After a reference call's callee returns, the caller's memory represents the write-backs of the
`&mut` arguments and the callee's destination holds the result, provided the callee left the
handed-back tuple in tail mode `callTl` and kept every byte the caller keeps. Each in-place
component is the storage of its argument place (`RArgs.compAt_of`), so `writeBack_rel` applies. -/
theorem callRef_back {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hmo : args.mutOk [] = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (Bn : Nat) {f₂ : Frame} {m₁ : Heap}
    (hv : TQ (callTl r args) Bn (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
      (args.semS body.wordParam Bn shape.slotInfo env (callConv body args) 0
        (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os))
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val f₂ m₁)
    (hm : ∀ a, InLive bl' a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
      ¬ args.InMut shape.slotInfo env a → m₁ (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) :
    MEnvRel m₁ shape.frameBase
        (args.writeBack env (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.2)
        shape.locations shape.slotInfo ∧
      Data.reprBytes (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (rd m₁ (Bn + (callRefFrame body args).paramBytes) r.size) := by
  have hroom := H.room
  simp only [Exp.ownData] at hroom
  -- the write-back conditions of the slice arguments, from the callee's hand-back condition
  have hbk : args.backOk env (body.denote run.oracle .nil (args.denote env) w).1.2 := by
    refine args.backOk_of env _ (Data.occs (body.denote run.oracle .nil (args.denote env) w).1.1) H.safe.1
      fun i hi len hF => ?_
    have := body.hbv_sound run.oracle len i _ ((F.views _ _ hi).2 rfl) (args.denote env) w hF
    have e : Data.occs (body.denote run.oracle .nil (args.denote env) w).1 =
        Data.occs (body.denote run.oracle .nil (args.denote env) w).1.1 ++
          Data.occs (body.denote run.oracle .nil (args.denote env) w).1.2 := Data.occs_pair _ _
    rw [e] at this; exact this
  -- the views passed on whole come back with their occupancies, by the callee's exact hand-back
  have hvb : args.ViewBack shape.slotInfo env (body.denote run.oracle .nil (args.denote env) w).1.2 := by
    refine args.viewBack_of H.lay H.envRel _ F.extOk fun x hx => ?_
    have hvs := H.vs x hx
    simp only [Exp.VSafe, Bool.and_eq_true] at hvs
    refine args.wholeEq_of run.oracle env x body w (fun j hj => ?_)
      (fun j hj => body.hbx_exact run.oracle j _ hj _ w (H.safe.2.2.1 _ _ H.safe.2.1))
    have := args.vsafe_mok 0 j hvs.1 hj
    simp only [Nat.zero_add, Bool.and_eq_true] at this; exact this.2
  rw [Exp.exec_val] at hv ⊢
  -- the tuple's bytes: the result first, then each in-place component at its argument place
  obtain ⟨bs, hbr, hs0, hsc⟩ := hv
  obtain ⟨hv1, hv2⟩ := pair_repr _ bs hbr
  have hwc : ∀ i, args.wp body (0 + i) = true → (callConv body args).getD i false = false := fun i hi => by
    simpa [RArgs.wp] using hi
  have hcomp := args.compAt_of (m := m₁) (wq := body.wordParam) (bp' := Bn)
    (SS := args.semS body.wordParam Bn shape.slotInfo env (callConv body args) 0
      (shape.frameBase + shape.frameBytes) 0)
    bs (callConv body args) 0 0 (shape.frameBase + shape.frameBytes)
    (fieldOff (Data.shape (r.carrier × (Ty.tup os).carrier)) 1) F.conv (fun i => by rw [Nat.zero_add])
    fun c hc => (CompAt.mem (by
      have := args.mutIdx_notSlot (wq := body.wordParam) (wp := args.wp body) (callConv body args) 0 0
        hwc c.1 (List.of_mem_zip hc).1
      first | simpa [Loc.isSlot] using this.2 | simpa [Loc.isSlot, Option.isSome_eq_false_iff] using this.2)).1
      (hsc c hc)
  have HC : CallerAt bl' shape.frameBase shape.frameBytes (callRefFrame body args).data varTypes
      shape.locations shape.slotInfo shape.writable env h₁ :=
    ⟨H.lay, pass.heapRep, H.live.congr hbc hbs hbln, by rw [hbc, H.base]; omega, hsep⟩
  refine ⟨writeBack_rel HC (by rw [hbc]; exact H.base) m₁ args env h₁ _ _ [] pass.heapRep
    F.good.mutGood F.extOk H.frozen.1 H.restr.1 hmo hbk hvb hv2 hcomp
    (fun a hl ha hn => hm a hl (by rw [hbc] at ha; exact ha) hn), ?_⟩
  rw [← hs0]; exact hv1

/-- A reference call whose result has no bytes simulates `exec`. The argument code passes the
arguments, the callee runs in its own pushed block (`callRef_body_sim`) and keeps every byte the
caller keeps (`callRef_keep`), the caller's memory then represents the write-backs
(`callRef_back`), and the continuation runs with the result's empty variable at the watermark. -/
theorem callRef_sim_val {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁) (hrp : resPtr r = false)
    (hwr : refWordRet r = false) (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c := by
  have hr0 : r.size = 0 := by
    simp only [resPtr, hwr, Bool.not_false, Bool.and_true, decide_eq_false_iff_not] at hrp; omega
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  -- the bytes the caller keeps across the call are in no `&mut` argument's place
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  generalize hBV : body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w = rb
  -- the call: the callee's body in its pushed block, then the continuation
  have hcall := MSimAt.call_step_sep (run := run) (bl := bl) (k := kk) (f := f₁) (h := h₁) (w := w)
    (cl := c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u)
    (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (pf := SProt shape.locations shape.writable)
    (Q₁ := fun bl' => TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
      (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
      (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
        (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)))
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := SProt (callRefFrame body args).paramLocs args.modeW) (r₁ := rb)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb (.cons rb.val.1 (args.writeBack env rb.val.2))
      rb.world)
    (c₂ := lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam (callConv body args) 0) ::
      shape.locations, shape.frameBytes + args.temps body.wordParam (callConv body args) 0, d⟩)
    (ret := []) (dst := 0) (mem := (callRefFrame body args).data)
    (fr := max (callOpsR body args).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted (hun _ rfl)
    (fun bl' hbc hbs hbln hsep => by
      -- the callee's body, from the operands in its entry frame
      have hb := callRef_body_sim H ihb hCb F pass bl'
        ((Frame.ofList ((callOpsR body args).map (Operand.eval f₁))).set BP
          (bl'.push (callRefFrame body args).data).cur.base)
        (bl'.enterHeap h₁ (callRefFrame body args).data) hbc hbs hbln hsep (Frame.set_same _ _ _)
        (fun i hi => by
          rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), callOpsR_frame]
          simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hi])
        (fun i hi => by
          rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), Nat.add_assoc, callOpsR_frame]
          simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right _ i), Nat.add_sub_cancel_left])
        (fun a ha => enterHeap_live h₁ hsep ha)
        (fun a => InLive bl' a ∧
          (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
          ¬ args.InMut shape.slotInfo env a)
        (fun a ha => callRef_keep H F bl' hsep a ha.1 ha.2.1 ha.2.2)
        (.ret [] 0 f₁ :: .seq (lowerM k tm.up ⟨.own (shape.frameBytes +
          args.temps body.wordParam (callConv body args) 0) :: shape.locations,
          shape.frameBytes + args.temps body.wordParam (callConv body args) 0, d⟩) :: kk)
        (c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
      rw [callTl_hb, hBV] at hb; exact hb)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun bl' a _ _ _ _ hpa hl => ⟨⟨hl, (hprot a hpa).1, (hprot a hpa).2⟩, hpa⟩)
    (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun bl' f₂ m₁ hbc hbs hbln hsep hv hm hh => by
      -- the caller's memory after the call, then the continuation under the result's binder
      subst hBV
      obtain ⟨hwb, hv1⟩ := callRef_back H hmo F pass bl' hbc hbs hbln hsep _ hv
        fun a hl ha hn => hm a ⟨hl, ha, hn⟩ hl
      have hsk := H.safe.2.2.2
      rw [← Exp.exec_val run.oracle run.costModel (hb := Hb.of !os.isEmpty),
        ← Exp.exec_world run.oracle run.costModel (hb := Hb.of !os.isEmpty)] at hsk
      have hk' := ihk.app (H.push H.callRefK _
        (offset := shape.frameBytes + args.temps body.wordParam (callConv body args) 0)
        (by omega) (by omega) (pass.basePtr.trans H.bpOk) hwb
        ((H.sl.rel.keep pass.runs.keep).env_congr fun m hm' => RArgs.writeBack_get_ne m args env _ (by
          have := (H.sl.na _ hm').1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1))
        (by
          have e : rd m₁ (shape.frameBase + (shape.frameBytes +
              args.temps body.wordParam (callConv body args) 0)) r.size =
              rd m₁ ((bl'.push (callRefFrame body args).data).cur.base.toNat +
                (callRefFrame body args).paramBytes) r.size := by
            first | (rw [hr0]; rfl) | simp [hr0, rd]
          rw [e]; exact hv1) hsk hh) kk
        (c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel +
          (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).steps)
      have e : lowerM k tm.up ((shape.pushOwn r (shape.frameBytes +
            args.temps body.wordParam (callConv body args) 0)).code d) =
          lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam (callConv body args) 0) ::
            shape.locations, shape.frameBytes + args.temps body.wordParam (callConv body args) 0, d⟩ := by
        simp only [FrameShape.code, FrameShape.pushOwn, hr0, Nat.add_zero]
      rw [e] at hk'
      exact .unpush (by omega) (by omega) hk')
  unfold MSimFrom
  rw [FrameShape.code, lowerM_callRefB, ite_eq_right_of_eq_false _ _ (by simp [hrp]),
    ite_eq_right_of_eq_false _ _ (by simp [hwr])]
  refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr
    (fun x hx hl => pass.outside x (hl.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
    hcall)).of_eq ?_ ?_ ?_
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, hBV, Tl.hb_up]; omega


/-- A writable byte of the caller's variables is live, and outside the caller's free part. -/
theorem InW.live {bl : Blocks} {free x : Nat} : ∀ {varTypes : List Ty} {S : List SI} {W : List Bool},
    LiveS bl free varTypes S → InW varTypes S W x →
      InLive bl x ∧ (x < free ∨ bl.cur.base.toNat + bl.cur.size ≤ x)
  | _ :: _, _ :: _, _, hL, h => h.elim (fun h => hL.1.in h.2) (InW.live hL.2)
  | [], _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

/-- Every word of `pairWords` is a scratch slot from `REXT`. -/
theorem pairWords_slot : ∀ (cs : List Bool) (j : Nat) (o : Operand), o ∈ pairWords cs j →
    ∃ j', o = .slot (REXT + j')
  | [], _, _, h => by simp [pairWords] at h
  | c :: cs, j, o, h => by
    simp only [pairWords, List.mem_append] at h
    rcases h with h | h
    · split at h <;> simp at h; exact ⟨j, h⟩
    · exact pairWords_slot cs (j + 1) o h

/-- A reference call's parameter words, which are scratch slots from `REXT`, do not read the
result pointer's slot `RRES`. -/
theorem rparamOps_eval {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (f : Frame) (v : UInt64) (i : Nat) :
    ((paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).getD i (.imm 0)).eval
        (f.set RRES v) =
      ((paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).getD i (.imm 0)).eval f := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0)[i]? with
  | none => rfl
  | some o =>
    rcases List.mem_append.1 (List.mem_of_getElem? hx) with hm | hm
    · obtain ⟨j', -, rfl⟩ := paramWords_slot _ _ _ o hm
      simp only [Option.getD_some, eval_slot]; exact Frame.set_ne _ _ (by simp only [REXT, RRES, RY]; omega)
    · obtain ⟨j', rfl⟩ := pairWords_slot _ _ o hm
      simp only [Option.getD_some, eval_slot]; exact Frame.set_ne _ _ (by simp only [REXT, RRES, RY]; omega)

/-- The callee of a reference call whose result has bytes, which receives the result pointer `P` in
slot `FR`, simulates its body and copies the result through the pointer. It saves the pointer after
its parameters, moves the parameters' words down to `FR`, runs `callRef_body_sim`, then loads the
pointer back and copies the result to `P`. At the end some memory `mq`, which differs from the final
memory only at `P`, holds the handed-back tuple in tail mode `callTl`, and the bytes at `P`
represent the result. Every byte the caller keeps is unchanged. -/
theorem callRef_sret_code {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w) (ihb : MSoundAt run body)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁) (hrp : resPtr r = true)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (P : Nat)
    (hP : P = shape.frameBase + (shape.frameBytes + args.temps body.wordParam (callConv body args) 0))
    (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨sretBody ((callOpsR body args).length - FR - 1) ((callRefFrame body args).paramBytes - 8)
          (callRefFrame body args).paramBytes r.size
          (.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
            (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
              (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩)),
        K, (Frame.ofList ((callOpsR body args).map (Operand.eval (f₁.set RRES (UInt64.ofNat P))))).set BP
          (bl'.push (callRefFrame body args).data).cur.base,
        bl'.enterHeap h₁ (callRefFrame body args).data, w, cl, Blocks.any⟩ K
      (fun v _ m => ∃ (fq : Frame) (mq : Heap),
        TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq mq ∧
        (∀ a, a < UInt64.size → ¬ InR P r.size a → m (UInt64.ofNat a) = mq (UInt64.ofNat a)) ∧
        Data.reprBytes v.1 (rd m P r.size))
      (fun a => InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w)
      (fun _ => False) := by
  -- the callee's block at `Bn`, apart from the caller's temporaries and result
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hbase' : bl'.cur.base.toNat = shape.frameBase := hbc ▸ H.base
  have hcov := Blocks.cov_cur hbase' hsep.of_push
    (show shape.frameBytes + (args.bytes + r.size) ≤ bl'.cur.size by rw [hbc]; omega)
  have htemp : bl'.Covers (shape.frameBase + shape.frameBytes)
      (shape.frameBase + shape.frameBytes + args.temps body.wordParam (callConv body args) 0) :=
    hcov.1.mono (by omega) (by omega)
  have hPcov : bl'.Covers (P + 0) (P + 0 + r.size) := hcov.1.mono (by omega) (by omega)
  have hcov2 := hcov.2
  simp only [UInt64.size] at hcov2
  have hTemp := Blocks.Covers.out_callee hsep htemp
  have hPapart := Blocks.Covers.out_callee hsep hPcov
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hsz : (bl'.push (callRefFrame body args).data).cur.size = (callRefFrame body args).data := by
    simp [Blocks.push]
  have hcb : (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data < 2 ^ 64 :=
    hsep.2 _ List.mem_cons_self
  have hcovB : ∀ x y, (bl'.calleeBase (callRefFrame body args).data).toNat ≤ x →
      y ≤ (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data →
      (bl'.push (callRefFrame body args).data).Covers x y := fun x y h1 h2 =>
    Blocks.Covers.cur (by rw [hB]; omega) (by rw [hB, hsz]; omega)
  have hout' : ∀ a, InLive bl' a → a < (bl'.calleeBase (callRefFrame body args).data).toNat ∨
      (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data ≤ a :=
    fun a hl => outside_callee hsep hl
  have hpB : (callRefFrame body args).paramBytes = args.frame body.wordParam (callConv body args) 0 + 8 := by
    simp [hrp]
  have hdata : (callRefFrame body args).data = (callRefFrame body args).paramBytes + r.size + body.ownData := rfl
  generalize (bl'.calleeBase (callRefFrame body args).data).toNat = Bn at hB hcb hTemp hPapart hcovB hout'
  -- the entry frame, with the result pointer in slot `FR`
  let f₃ := f₁.set RRES (UInt64.ofNat P)
  let F0 := Frame.ofList ((callOpsR body args).map (Operand.eval f₃))
  let F0' := F0.set BP (bl'.push (callRefFrame body args).data).cur.base
  have hF0'B : F0' BP = UInt64.ofNat Bn := by
    simp only [F0']; rw [Frame.set_same, ← hB, UInt64.ofNat_toNat]
  have hF0'P : F0' FR = UInt64.ofNat P := by
    simp only [F0']; rw [Frame.set_ne _ _ (by decide)]
    have := callOpsR_frame body args f₃ 0; simp only [Nat.add_zero] at this
    simp only [F0]; rw [this]; simp [f₃, hrp]
  -- the saved pointer
  let h₀ := bl'.enterHeap h₁ (callRefFrame body args).data
  let h₂' := wr h₀ (Bn + ((callRefFrame body args).paramBytes - 8)) (natBytes 8 (UInt64.ofNat P).toNat)
  have hst : Runs run (bl'.push (callRefFrame body args).data)
      (.store .w64 (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)) (.slot FR)) F0' h₀ F0' h₂' :=
    Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
      (o := (callRefFrame body args).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
      (by show _ < 2 ^ 64; omega) hF0'B))
      rfl (by simp only [eval_slot, hF0'B, hF0'P, ofNat_add_ofNat]; rw [store64_eq])
  have h₂'_out : ∀ a, InLive bl' a → h₂' (UInt64.ofNat a) = h₀ (UInt64.ofNat a) := fun a hl => by
    have := hout' a hl
    exact wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega) (hl.lt64 hsep.of_push)
      (by rw [natBytes_length]; omega)
  -- the parameters' words after the callee moves them down
  have hshB : ∀ (n : Nat) (G : Frame), shiftFrame n G BP = G BP := fun n G => by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  have hlen : (callOpsR body args).length - FR - 1 =
      (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).length := by
    simp [callOpsR, hrp]
  have hGall : ∀ i, i < (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).length →
      shiftFrame ((callOpsR body args).length - FR - 1) F0' (FR + i) =
        ((paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).getD i (.imm 0)).eval f₁ := by
    intro i hi
    simp only [shiftFrame, hlen,
      show FR ≤ FR + i ∧ FR + i < FR + (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0).length
        by omega, and_self, ite_true]
    simp only [F0']; rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), show FR + i + 1 = FR + (i + 1) by omega]
    simp only [F0]; rw [callOpsR_frame]
    simp only [hrp, ite_true, List.singleton_append, List.getD_cons_succ]
    exact rparamOps_eval body args f₁ _ i
  -- the callee's body, protecting what the caller keeps and the saved pointer
  have hbody := callRef_body_sim H ihb hCb F pass bl' (shiftFrame ((callOpsR body args).length - FR - 1) F0') h₂'
    hbc hbs hbln hsep (by rw [hshB]; exact Frame.set_same _ _ _)
    (fun i hi => (hGall i (by simp only [List.length_append]; omega)).trans (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]))
    (fun i hi => by
      rw [Nat.add_assoc]
      refine (hGall _ (by simp only [List.length_append]; omega)).trans ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD])
    (fun a ha => (h₂'_out a ha).trans (enterHeap_live h₁ hsep ha))
    (fun a => (InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a) ∨
      InR (Bn + args.frame body.wordParam (callConv body args) 0) 8 a)
    (fun a ha => by
      rcases ha with ha | ha
      · exact callRef_keep H F bl' hsep a ha.1 ha.2.1 ha.2.2
      have hdz : (callTl r args).dsz (.pair r (.tup os)) = r.size := rfl
      rw [hB, hdz]
      unfold InR at ha
      refine ⟨⟨by omega, fun e => by unfold InR at e; omega, fun e => ?_⟩, by omega⟩
      rcases args.inW_semS (callConv body args) 0 _ 0 F.conv e with e | e | e
      · unfold InR at e; omega
      · unfold InR at e; omega
      · have hl := (InW.live (H.live.congr hbc hbs hbln)
          (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)).1
        have := hout' a hl; omega)
    (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))
      (copyB (.slot BP) (callRefFrame body args).paramBytes (.slot RA) 0 r.size)) :: K) cl
  rw [callTl_hb] at hbody
  refine MSimAt.runs H.notHalted hst rfl (fun a ha _ => h₂'_out a ha.1) ?_
  refine MSimAt.reach H.notHalted (shiftDown_reaches FR _ F0' h₂') (hshB _ _) (fun _ _ _ => rfl)
    (fun _ _ h => h.elim) ?_
  refine MSimAt.seq_intro H.notHalted ((MSimAt.bindK hbody (fun _ => rfl) (fun a ha => ⟨Or.inl ha, ha⟩) ?_
    (pf₂ := fun _ => False)
    (r₂ := (⟨(body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val,
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).world, 0⟩ :
        Out (Ty.pair r (.tup os)).carrier))).of_eq rfl rfl (by simp))
  intro fb mb hfb hv hm hh
  -- the epilogue: load the saved pointer, copy the result through it
  have hfbB : fb BP = UInt64.ofNat Bn := hfb.trans ((hshB ((callOpsR body args).length - FR - 1) F0').trans hF0'B)
  have hsaveL : ∀ i, i < 8 → InLive (bl'.push (callRefFrame body args).data)
      (Bn + ((callRefFrame body args).paramBytes - 8) + i) :=
    fun i hi => hcovB _ _ (by omega) (by omega)
  have hptr : mb.load .w64 (fb BP + UInt64.ofNat ((callRefFrame body args).paramBytes - 8)) = UInt64.ofNat P := by
    rw [hfbB, ofNat_add_ofNat, load64_eq, rd_congr (h := h₂') fun i hi =>
      hm _ (Or.inr (by unfold InR; omega)) (hsaveL i hi)]
    have := rd_wr h₀ (Bn + ((callRefFrame body args).paramBytes - 8))
      (natBytes 8 (UInt64.ofNat P).toNat)
      (by rw [natBytes_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [natBytes_length] at this
    rw [this, decodeLE_natBytes8]
  obtain ⟨fe, hfe, hre⟩ := copyB_runs (run := run) (bl := bl'.push (callRefFrame body args).data)
    (.slot BP) (.slot RA) (by decide) (by decide) r.size (callRefFrame body args).paramBytes 0 Bn P
    (fb.set RA (mb.load .w64 (fb BP + UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))) mb
    (by simp only [eval_slot]; rw [Frame.set_ne _ _ (by decide)]; exact hfbB)
    (by simp only [eval_slot, Frame.set_same]; exact hptr)
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) (by omega)
    (hcovB _ _ (by omega) (by omega)) (hPcov.push _)
  refine MSimAt.done hh (Runs.seq (Runs.load _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
    (o := (callRefFrame body args).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) hfbB)) hre) rfl rfl ?_ ?_ ?_
  · rw [hfe BP (by decide), Frame.set_ne _ _ (by decide)]
  · refine ⟨fb, mb, hv, fun a ha hn => wr_out (by rw [rd_length]; first | (show _ ≤ 2 ^ 64; omega) |
      (show _ < 2 ^ 64; omega)) ha (by rw [rd_length]; unfold InR at hn; omega), ?_⟩
    obtain ⟨bs, hbr, hs0, -⟩ := hv
    rw [hB] at hs0
    have := rd_wr mb (P + 0) (rd mb (Bn + (callRefFrame body args).paramBytes) r.size)
      (by simp only [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [rd_length] at this
    simp only [Nat.add_zero] at this ⊢; rw [this, ← hs0]
    exact (pair_repr _ bs hbr).1
  · intro a ha hl
    have h2 := ha.2.1
    exact wr_out (by rw [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
      (hl.lt64 hsep) (by rw [rd_length]; omega)

/-- A reference call whose result has bytes simulates `exec`. The caller passes the arguments and the
address of the result's bytes at its watermark above the temporaries, the callee copies the result
there through the pointer (`callRef_sret_code`), the caller's memory represents the write-backs
(`callRef_back`), and the continuation runs with the result's variable at those bytes. -/
theorem callRef_sim_sret {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁) (hrp : resPtr r = true)
    (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c := by
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  -- the result pointer, to the bytes above the temporaries
  let P := shape.frameBase + (shape.frameBytes + args.temps body.wordParam (callConv body args) 0)
  let f₃ := f₁.set RRES (UInt64.ofNat P)
  have hrun₃ : Runs run bl (.bin .add RRES (.slot BP)
      (.imm (UInt64.ofNat (shape.frameBytes + args.temps body.wordParam (callConv body args) 0)))) f₁ h₁ f₃ h₁ :=
    Runs.congr (Runs.bin _ _ _ _ _ _) (by
      simp only [f₃, P, eval_slot, eval_imm, BinOp.eval, pass.basePtr, H.bpOk, ofNat_add_ofNat]) rfl
  have hf₃ : ∀ x, x ≠ RRES → f₃ x = f₁ x := fun x hx => Frame.set_ne _ _ hx
  have hk₃ : ∀ x, FR ≤ x → f₃ x = f x := fun x hx =>
    (hf₃ x (by simp only [RRES, RY, FR] at hx ⊢; omega)).trans (pass.runs.keep x hx)
  have hf₃B : f₃ BP = f BP := (hf₃ _ (by decide)).trans pass.basePtr
  -- the caller's frame after the return: only the scratch slot `REXT` is written
  have hwB : ∀ vs : List UInt64, vs.length ≤ 1 → (f₃.writes REXT vs) BP = f BP := fun vs hv =>
    (Frame.writes_out _ _ _ _ (by simp only [REXT, BP]; omega)).trans hf₃B
  have hwF : ∀ vs : List UInt64, vs.length ≤ 1 → ∀ x, FR ≤ x → (f₃.writes REXT vs) x = f x :=
    fun vs hv x hx => (Frame.writes_out _ _ _ _ (by simp only [REXT, FR] at hx ⊢; omega)).trans (hk₃ x hx)
  have hcall := MSimAt.call_step_sep (run := run) (bl := bl) (k := kk) (f := f₃) (h := h₁) (w := w)
    (cl := c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u)
    (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (pf := SProt shape.locations shape.writable)
    (Q₁ := fun bl' v _ m => ∃ (fq : Frame) (mq : Heap),
      TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq mq ∧
      (∀ a, a < UInt64.size → ¬ InR P r.size a → m (UInt64.ofNat a) = mq (UInt64.ofNat a)) ∧
      Data.reprBytes v.1 (rd m P r.size))
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := fun _ => False)
    (r₁ := body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb
      (.cons (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env
          (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).world)
    (c₂ := lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam (callConv body args) 0) ::
      shape.locations, shape.frameBytes + args.temps body.wordParam (callConv body args) 0 + r.size, d⟩)
    (ret := [.slot RA]) (dst := REXT) (mem := (callRefFrame body args).data)
    (fr := max (callOpsR body args).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted (hun _ rfl)
    (fun bl' hbc hbs hbln hsep => callRef_sret_code H ihb hCb F pass hrp bl' hbc hbs hbln hsep P rfl _ _)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun bl' a _ _ _ _ hpa hl => ⟨⟨hl, (hprot a hpa).1, (hprot a hpa).2⟩, hpa⟩)
    (fun _ => (hwB _ (by simp)).trans hf₃B.symm)
    (fun _ x hx _ => (hwF _ (by simp) x hx).trans (hk₃ x hx).symm)
    (fun bl' f' m₁ hbc hbs hbln hsep hv hm hh => by
      -- the caller's memory after the call, then the continuation under the result's binder
      obtain ⟨fq, mq, hq', hmq, hres⟩ := hv
      have hP : ∀ a, (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
          ¬ InR P r.size a := fun a ha e => by unfold InR at e; simp only [P] at e; omega
      obtain ⟨hwb, -⟩ := callRef_back H hmo F pass bl' hbc hbs hbln hsep _ hq' fun a hl ha hn =>
        (hmq a (hl.lt64 hsep.of_push) (hP a ha)).symm.trans (hm a ⟨hl, ha, hn⟩ hl)
      have hwb' := hwb.congr fun x hx => by
        have hv := Lay.vis_live H.base (by omega) H.lay H.live hx
        exact hmq x (hv.1.lt64 H.sep) (hP x hv.2)
      have hsk := H.safe.2.2.2
      rw [← Exp.exec_val run.oracle run.costModel (hb := Hb.of !os.isEmpty),
        ← Exp.exec_world run.oracle run.costModel (hb := Hb.of !os.isEmpty)] at hsk
      have hlen : ([Operand.slot RA].map (Operand.eval f')).length ≤ 1 := by simp
      exact .unpush (by omega) (by omega) (ihk.app (H.push H.callRefK _
        (offset := shape.frameBytes + args.temps body.wordParam (callConv body args) 0)
        (by omega) (by omega) ((hwB _ hlen).trans H.bpOk) hwb'
        ((H.sl.rel.keep (hwF _ hlen)).env_congr fun m hm' => RArgs.writeBack_get_ne m args env _ (by
          have := (H.sl.na _ hm').1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1))
        hres hsk hh) kk _))
  unfold MSimFrom
  rw [FrameShape.code, lowerM_callRefB, ite_eq_left_of_eq_true _ _ (by simp [hrp])]
  refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr
    (fun x hx hl => pass.outside x (hl.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
    (MSimAt.runs H.notHalted hrun₃ (by rw [hf₃ _ (by decide)]) (fun _ _ _ => rfl) hcall))).of_eq ?_ ?_ ?_
  · simp [Exp.exec, Tl.hb_up]
  · simp [Exp.exec, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up]; omega

/-- The callee of a reference call whose result is returned as words runs its body and then holds
the result in the scratch slots from `RX`. It starts with the parameters' words in its slots from
`FR`, runs `callRef_body_sim`, which leaves the result at `paramBytes` in its block, and loads the
result's words from there. At the end the memory holds the handed-back tuple in tail mode
`callTl`, and every byte the caller keeps is unchanged. -/
theorem callRef_word_code {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w) (ihb : MSoundAt run body)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁) (hwr : refWordRet r = true)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨.seq (.seq (pairsIn (callRefFrame body args).paramLocs (FR + (paramWords (args.wp body) ps 0).length))
          (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
            (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩))
          (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN),
        K, (Frame.ofList ((callOpsR body args).map (Operand.eval f₁))).set BP
          (bl'.push (callRefFrame body args).data).cur.base,
        bl'.enterHeap h₁ (callRefFrame body args).data, w, cl, Blocks.any⟩ K
      (fun v f' m => (∃ fq : Frame,
        TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
        WordsRel r v.1 f' RX)
      (fun a => InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w)
      (fun _ => False) := by
  have hrp : resPtr r = false := by simp [resPtr, hwr]
  have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1
  have hroom := H.room
  simp only [Exp.ownData] at hroom
  -- the callee's block at `Bn`, which holds the result at `paramBytes`
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hsz : (bl'.push (callRefFrame body args).data).cur.size = (callRefFrame body args).data := by
    simp [Blocks.push]
  have hcb : (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data < 2 ^ 64 :=
    hsep.2 _ List.mem_cons_self
  have hdata : (callRefFrame body args).data = (callRefFrame body args).paramBytes + r.size + body.ownData := rfl
  -- the callee's body, from the operands in its entry frame
  have hbody := callRef_body_sim H ihb hCb F pass bl'
    ((Frame.ofList ((callOpsR body args).map (Operand.eval f₁))).set BP
      (bl'.push (callRefFrame body args).data).cur.base)
    (bl'.enterHeap h₁ (callRefFrame body args).data) hbc hbs hbln hsep (Frame.set_same _ _ _)
    (fun i hi => by
      rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), callOpsR_frame]
      simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi])
    (fun i hi => by
      rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), Nat.add_assoc, callOpsR_frame]
      simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ i), Nat.add_sub_cancel_left])
    (fun a ha => enterHeap_live h₁ hsep ha)
    (fun a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (fun a ha => callRef_keep H F bl' hsep a ha.1 ha.2.1 ha.2.2)
    (.seq (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN) :: K) cl
  rw [callTl_hb] at hbody
  refine MSimAt.seq_intro H.notHalted ((MSimAt.bindK hbody (fun _ => rfl) (fun a ha => ⟨ha, ha⟩) ?_
    (pf₂ := fun _ => False)
    (r₂ := (⟨(body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val,
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).world, 0⟩ :
        Out (Ty.pair r (.tup os)).carrier)) (fun _ h => h.elim)).of_eq rfl rfl (by simp))
  intro fb mb hfb hv _ hh
  -- the result's bytes, loaded into the slots from `RX`
  have hfbB : fb BP = UInt64.ofNat (bl'.calleeBase (callRefFrame body args).data).toNat := by
    rw [hfb, ← hB, UInt64.ofNat_toNat]
    exact Frame.set_same (Frame.ofList ((callOpsR body args).map (Operand.eval f₁))) BP _
  have hres : Data.reprBytes
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
      (rd mb ((bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).paramBytes)
        r.size) := by
    obtain ⟨bs, hbr, hs0, -⟩ := hv
    rw [hB] at hs0
    exact hs0 ▸ (pair_repr _ bs hbr).1
  obtain ⟨f', hld, hout, hW⟩ := ldSlots_words (run := run) (bl := bl'.push (callRefFrame body args).data)
    (K := RX) hts hfbB (by decide) hres
    (Blocks.Covers.cur (by rw [hB]; omega) (by rw [hB, hsz]; omega))
    (by show _ ≤ 2 ^ 64; omega)
  exact MSimAt.reaches_done hh hld rfl rfl (hout BP (Or.inl (by decide))) ⟨⟨fb, hv⟩, hW⟩
    (fun _ _ _ => rfl) fun _ _ e => e.elim

/-- A reference call whose result is returned as words simulates `exec`. The callee returns the
result's words from its scratch slots (`callRef_word_code`) into the caller's scratch slots from
`REXT`, the caller's memory represents the write-backs (`callRef_back`), the caller stores the
words at its watermark above the temporaries, and the continuation runs with the result's
variable at those bytes. -/
theorem callRef_sim_word {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body args f h f₁ h₁) (hwr : refWordRet r = true)
    (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c := by
  have hrp : resPtr r = false := by simp [resPtr, hwr]
  have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1
  have hw2 : r.slotN ≤ 2 := by
    simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.2
  have hroom := H.room
  have hfit := H.sep.2 bl.cur List.mem_cons_self
  have hbase := H.base
  have htb := args.temps_le_bytes body.wordParam (callConv body args) 0
  simp only [Exp.ownData] at hroom
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  -- the caller's frame after the return: only the scratch slots from `REXT` are written
  have hlen : ∀ f' : Frame, ((retSlots RX r.slotN).map (Operand.eval f')).length ≤ 2 := fun f' => by
    rw [(retSlots_eval f' _ _).1]; exact hw2
  have hwB : ∀ vs : List UInt64, vs.length ≤ 2 → (f₁.writes REXT vs) BP = f BP := fun vs hv =>
    (Frame.writes_out _ _ _ _ (by simp only [REXT, BP]; omega)).trans pass.basePtr
  have hwF : ∀ vs : List UInt64, vs.length ≤ 2 → ∀ x, FR ≤ x → (f₁.writes REXT vs) x = f x :=
    fun vs hv x hx => (Frame.writes_out _ _ _ _ (by simp only [REXT, FR] at hx ⊢; omega)).trans
      (pass.runs.keep x hx)
  -- the result's bytes at the watermark above the temporaries
  let P := shape.frameBase + (shape.frameBytes + args.temps body.wordParam (callConv body args) 0)
  have hcall := MSimAt.call_step_sep (run := run) (bl := bl) (k := kk) (f := f₁) (h := h₁) (w := w)
    (cl := c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo u)
    (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable)
    (pf := SProt shape.locations shape.writable)
    (Q₁ := fun bl' v f' m => (∃ fq : Frame,
      TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          (callConv body args) 0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
      WordsRel r v.1 f' RX)
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := fun _ => False)
    (r₁ := body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb
      (.cons (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env
          (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).world)
    (c₂ := .seq (stSlots (scalarWidth r.size) (.slot BP)
        (shape.frameBytes + args.temps body.wordParam (callConv body args) 0) REXT r.slotN)
      (lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam (callConv body args) 0) ::
        shape.locations, shape.frameBytes + args.temps body.wordParam (callConv body args) 0 + r.size, d⟩))
    (ret := retSlots RX r.slotN) (dst := REXT) (mem := (callRefFrame body args).data)
    (fr := max (callOpsR body args).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted (hun _ rfl)
    (fun bl' hbc hbs hbln hsep => callRef_word_code H ihb hCb F pass hwr bl' hbc hbs hbln hsep _ _)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun bl' a _ _ _ _ hpa hl => ⟨⟨hl, (hprot a hpa).1, (hprot a hpa).2⟩, hpa⟩)
    (fun f' => (hwB _ (hlen f')).trans pass.basePtr.symm)
    (fun f' x hx _ => (hwF _ (hlen f') x hx).trans (pass.runs.keep x hx).symm)
    (fun bl' f' m₁ hbc hbs hbln hsep hv hm hh => by
      -- the caller's memory after the call, which represents the write-backs
      obtain ⟨⟨fq, hq'⟩, hW⟩ := hv
      obtain ⟨hwb, -⟩ := callRef_back H hmo F pass bl' hbc hbs hbln hsep _ hq'
        fun a hl ha hn => hm a ⟨hl, ha, hn⟩ hl
      -- the returned words in the caller's slots from `REXT`, stored at `P`
      have hWR : WordsRel r
          (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (f₁.writes REXT ((retSlots RX r.slotN).map (Operand.eval f'))) REXT := by
        obtain ⟨B, hB, hWd⟩ := hW
        refine ⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩
        rw [Frame.writes_at _ _ _ _ (by rw [(retSlots_eval f' _ _).1]; exact hj),
          (retSlots_eval f' _ _).2 j hj]
        exact wordsAt_iff.1 hWd j hj
      obtain ⟨B, hBl, hBr, hrun⟩ := stSlots_words (run := run) (bl := bl)
        (o := shape.frameBytes + args.temps body.wordParam (callConv body args) 0) hts
        ((hwB _ (hlen f')).trans H.bpOk) hWR (Blocks.Covers.cur (by omega) (by omega))
        (by show _ ≤ 2 ^ 64; omega)
      have hP : ∀ a, (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
          a < UInt64.size → wr m₁ P B (UInt64.ofNat a) = m₁ (UInt64.ofNat a) := fun a ha hl =>
        wr_out (by rw [hBl]; show _ ≤ 2 ^ 64; omega) hl (by rw [hBl]; simp only [P]; omega)
      have hwb' := hwb.congr fun x hx => by
        have hv := Lay.vis_live H.base (by omega) H.lay H.live hx
        exact hP x hv.2 (hv.1.lt64 H.sep)
      have hres : Data.reprBytes
          (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (rd (wr m₁ P B) (shape.frameBase +
            (shape.frameBytes + args.temps body.wordParam (callConv body args) 0)) r.size) := by
        rw [← hBl, rd_wr _ _ _ (by rw [hBl]; show _ ≤ 2 ^ 64; omega)]; exact hBr
      have hsk := H.safe.2.2.2
      rw [← Exp.exec_val run.oracle run.costModel (hb := Hb.of !os.isEmpty),
        ← Exp.exec_world run.oracle run.costModel (hb := Hb.of !os.isEmpty)] at hsk
      refine MSimAt.runs hh hrun rfl
        (fun x hx hl => hP x (hprot x hx).1 (hl.lt64 H.sep)) ?_
      -- the continuation under the result's binder
      exact .unpush (by omega) (by omega) (ihk.app (H.push H.callRefK _
        (offset := shape.frameBytes + args.temps body.wordParam (callConv body args) 0)
        (by omega) (by omega) ((hwB _ (hlen f')).trans H.bpOk) hwb'
        ((H.sl.rel.keep (hwF _ (hlen f'))).env_congr fun m hm' => RArgs.writeBack_get_ne m args env _ (by
          have := (H.sl.na _ hm').1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1))
        hres hsk hh) kk _))
  unfold MSimFrom
  rw [FrameShape.code, lowerM_callRefB, ite_eq_right_of_eq_false _ _ (by simp [hrp]),
    ite_eq_left_of_eq_true _ _ (by simp [hwr])]
  refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr
    (fun x hx hl => pass.outside x (hl.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
    hcall)).of_eq ?_ ?_ ?_
  · simp [Exp.exec, Tl.hb_up]
  · simp [Exp.exec, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up]; omega

/-- The case of a reference call. The arguments are passed in the caller's scratch slots and
temporaries (`callRef_pass`), and the call simulates `exec` whether its result has no bytes
(`callRef_sim_val`), is returned as words (`callRef_sim_word`) or goes through the result pointer
(`callRef_sim_sret`). The parameter words and the result pointer fit in the scratch slots by
`hw6`. -/
theorem msound_callRef {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp [] (r :: varTypes) u)
    (hm : args.memOk = true) (hmo : args.mutOk [] = true) (hvw : args.viewsOk body = true)
    (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (hw6 : ps.length + (if resPtr r then 1 else 0) ≤ ABIW) :
    MSoundAt run (.callRefB name req body args k) := by
  intro tm shape d env kk f h w c bl H
  have hq : REXT + ps.length ≤ FR := by simp only [REXT, FR, ABIW] at hw6 ⊢; split at hw6 <;> omega
  have F := CallRefArgFacts.of H hm hvw
  obtain ⟨f₁, h₁, pass⟩ := callRef_pass H F hq
  cases hrp : resPtr r
  · cases hwr : refWordRet r
    · exact callRef_sim_val H hmo hCb ihb ihk hun F pass hrp hwr kk c
    · exact callRef_sim_word H hmo hCb ihb ihk hun F pass hwr kk c
  · exact callRef_sim_sret H hmo hCb ihb ihk hun F pass hrp kk c

end

end Millipede.Flat

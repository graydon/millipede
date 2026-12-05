module

public import Millipede.Compile.LowerSubView
public import Millipede.Compile.LowerOccs

@[expose] public section

/-!
# The memory refinement of reference calls

A call with reference parameters, `callRef name req body args k`, passes each owned argument by
copying it into the callee's region, and each `&p` or `&mut p` argument as the address of `p`. The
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

variable {fnSigs : List FSig} {cs : Callees fnSigs}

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
    have := SI.at_inj e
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
the place's address, and for a slice the address of element `lo` with the extent `len · size`. -/
def _root_.Millipede.Place.argSI {varTypes : List Ty} (S : List SI) (env : Env varTypes) : {t : Ty} → Place varTypes t → SI
  | _, .range (t := T) q lo len =>
    ⟨placeA q S env + (lo.denote env).toNat * T.size, none, some ((len.denote env).toNat * T.size)⟩
  | _, .rangeS (t := T) m lo len =>
    ⟨(S.getD m.idx default).A + (lo.denote env).toNat * T.size, none,
      some ((len.denote env).toNat * T.size)⟩
  | _, .var m => ⟨placeA (.var m) S env, none, (S.getD m.idx default).ext⟩
  | _, p => ⟨placeA p S env, none, none⟩

/-- The place is a sub-slice of a view or `Slots` variable, so its storage is
part of the variable's and is reached from the variable's address. -/
def _root_.Millipede.Place.onView {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .rangeS _ _ _ => true
  | _, _ => false

theorem _root_.Millipede.Place.path_onView {varTypes : List Ty} {t : Ty} (p : Place varTypes t)
    (h : p.onView = true) : p.path = [.dyn] := by
  cases p <;> first | rfl | simp [Place.onView] at h

/-- A usable reference argument place is contiguous or a slice of a contiguous place. It is lawful, its obligations hold, the borrow checker lets the call use it,
and its root is in memory, because a reference argument takes the root's address. -/
def _root_.Millipede.Place.ArgGood {varTypes : List Ty} {t : Ty} (locs : List Loc) (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : Prop :=
  p.borrowOk = true ∧ p.Lawful ∧ p.ok env ∧ p.NH S ∧ (locs.getD p.root default).isSlot = false

theorem _root_.Millipede.Place.argSI_hole {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) : (p.argSI S env).hole = none := by
  cases p <;> rfl

theorem _root_.Millipede.Place.argSI_contig {varTypes : List Ty} {t : Ty} (S : List SI) (env : Env varTypes)
    (p : Place varTypes t) (hc : p.contig = true) (hpv : p.ExtOk S) :
    p.argSI S env = ⟨placeA p S env, none, none⟩ := by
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
    rw [SI.In_iff] at hx
    rw [h3]; simp only [Place.argSI, InR] at h2 hx ⊢; omega
  | pair2 => simp [Place.borrowOk, Place.contig] at hb
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.borrowOk, Place.contig] at hb
  | _ =>
    simp only [Place.borrowOk] at hb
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
    refine VarRel.of_exact' ?_ ?_
    · exact vview_repr _ hg' hfit
    · intro e he; cases he
      exact viewOK_of_slots (by omega) (vview_cells _ _ _ hfit)
  | pair2 => simp [Place.borrowOk, Place.contig] at hb
  | rangeS => simp [Place.onView] at hov
  | pair2S => simp [Place.borrowOk, Place.contig] at hb
  | _ =>
    simp only [Place.borrowOk] at hb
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

/-! ### A sub-slice of a view variable as an argument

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
    obtain ⟨hle, hhold, hrep, hvok⟩ := rangeS_facts henv m lo len hok hH
    have hsz := sz_view (A := (S.getD m.idx default).A + (lo.denote env).toNat * T.size) (T := T) hle
    refine ⟨fun x hx => hhold.In ?_, VarRel.of_exact' hrep (fun e he => by cases he; exact hvok)⟩
    simp only [Place.argSI] at hx; rw [SI.In_mk, hsz] at hx; exact hx
  | _ => simp [Place.onView] at hov

/-! ### A whole variable as an argument

A `&` argument may be a whole variable, including a slice view passed on whole as its address,
for which the callee's parameter has the same extent. Its storage is the variable's, which has no
hole because the borrow checker forbids it. The primed lemmas below hold for every usable argument
place that is either a whole variable or reaches no view as a whole. -/

theorem _root_.Millipede.Place.var_hole {t : Ty} {m : Mem t varTypes} (hg : (Place.var m).ArgGood locs S env) :
    (S.getD m.idx default).hole = none := by
  cases hH : (S.getD m.idx default).hole with
  | none => rfl
  | some H =>
    have := hg.2.2.2.1.2 H hH
    simp [Place.path, Sel.overlap_nil_right] at this

theorem _root_.Millipede.Place.var_argSI {t : Ty} {m : Mem t varTypes} (hH : (S.getD m.idx default).hole = none) :
    (Place.var m).argSI S env = S.getD m.idx default := by
  cases e : S.getD m.idx default
  simp_all [Place.argSI, placeA]

theorem _root_.Millipede.Place.arg_get' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) :
    VarRel h t (p.get env) (p.argSI S env) := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    rw [Place.var_argSI (Place.var_hole hg)]
    exact (henv.get m hg.2.2.2.2).1
  · cases hov : p.onView
    · exact p.arg_get hl henv hg (Or.inr (by simpa using hv)) hov
    · exact (p.view_arg hl henv hov hg).2

theorem _root_.Millipede.Place.arg_in' (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env) {x : Nat}
    (hx : (p.argSI S env).In t x) : (S.getD p.root default).In p.rootTy x := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    rw [Place.var_argSI (Place.var_hole hg)] at hx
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

/-- `arg_disj` for every usable argument place. -/
theorem arg_disj' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S) {t t' : Ty} (p : Place varTypes t)
    (q : Place varTypes t') (hg : p.ArgGood locs S env) (hg' : q.ArgGood locs S env) (hsame : p.root = q.root → Sel.overlap p.path q.path = false)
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
    have h1 := p.arg_in' henv hl hg hx
    have h2 := q.arg_in' henv hl hg' hx'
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
  | rangeS m lo len =>
    simp only [Place.argSI]; rw [lo.denote_eqExcept hq.1 he, len.denote_eqExcept hq.2 he]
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
    rw [rdS_eq_rd] at hVm
    simp only [SI.In_iff] at hout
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
  | pair2 => simp [Place.borrowOk, Place.contig] at hb
  | @rangeS T N m lo len =>
    have hH := hole_none_of_dyn (p := Place.rangeS m lo len) rfl hnh.2
    have hle : (len.denote env).toNat ≤ N := by have := hok.1; omega
    have hsz : (Place.argSI S env (.rangeS m lo len)).sz (Ty.view T N) =
        (len.denote env).toNat * T.size := sz_view hle
    rw [rdS_eq_rd, hsz] at hVm
    simp only [SI.In_iff, hsz] at hout
    exact rangeS_set_rel hl henv hbase hn hab m lo len hok hH hW h' v hfull V hV hVm hout
  | pair2S => simp [Place.borrowOk, Place.contig] at hb
  | _ =>
    simp only [Place.borrowOk] at hb
    rw [Place.argSI_contig _ _ _ hb hpv] at hout hVm
    simp only [SI.sz_mk_none, SI.In_mk] at hout hVm
    rw [rdS_eq_rd, slice_full V _ (Data.reprBytes_length hV)] at hVm
    exact place_set _ hb hL hok henv hl hW hbase hn hab hpv hns h' v hout (hVm ▸ hV)

/-- `arg_set` for every usable argument place. A variable passed on whole, which is a view, gets the
handed-back value, which must be a view of the same extent. -/
theorem _root_.Millipede.Place.arg_set' (hl : Lay bp n varTypes locs S W) (henv : MEnvRel h bp env locs S)
    {bl : Blocks} (hbase : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size) (hab : LiveS bl (bp + n) varTypes S)
    {t : Ty} (p : Place varTypes t) (hg : p.ArgGood locs S env)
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
    rw [Place.var_argSI hH] at hout hVm hview
    rw [rdS_eq_rd] at hVm
    refine henv.set_var' m v hl hW hbase hn hab hout fun _ => ⟨V, hV, fun i hi _ => ?_, fun e he => hview hv e he⟩
    rw [SI.at_eq, ← rd_getD h' _ _ i hi, ← hVm]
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
    (hc : q.contig = true) (hL : q.Lawful) (hnq : q.IdxNH S)
    (hnlo : ∀ m, lo = .var m → (S.getD m.idx default).hole = none)
    (hdn : n ≤ d) (hU : bp + d + 8 ≤ UInt64.size) (hL8 : bl.Covers bp (bp + d + 8))
    (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (.seq (.seq (placeAddr q locs) (elemAddr lo locs T.size))
        (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RA))) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) 8 a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (placeA q S env + (lo.denote env).toNat * T.size) := by
  obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) q hc hf henv hfe hl
    hnq hL (hL8.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
  obtain ⟨f₂, hr₂, hb₂, ha₂, _⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
    (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnlo (hL8.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
  have hfb₂ : f₂ BP = UInt64.ofNat bp := hb₂.trans (hb₁.trans hf)
  have hst := store_ptr (run := run) (bl := bl) (h := h) (n := d) hfb₂ ha₂ (hL8.mono (by omega) (by omega)) (by omega)
  refine ⟨_, _, Runs.seq (Runs.seq hr₁ hr₂) hst, by rw [hb₂, hb₁], fun a ha hn => ?_,
    ptr_bytes h bp d _ (by omega)⟩
  unfold InR at hn
  exact wr_out (by simp; omega) ha (by simp; omega)

/-- Passing one reference argument computes the place's address, which for a slice is element
`lo`'s, and stores it at `bp + d`. Only the slot changes. -/
theorem argPass_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (p : Place varTypes t) (d : Nat) (f : Frame) (h : Heap)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env)     (hdn : n ≤ d) (hU : bp + d + 8 ≤ UInt64.size)
    (hL : bl.Covers bp (bp + d + 8))  (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f' h', Runs run bl (.seq (placeAddr p locs) (refStore d)) f h f' h' ∧ f' BP = f BP ∧
      (∀ a, a < UInt64.size → ¬ InR (bp + d) 8 a → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
      decodeLE (rd h' (bp + d) 8) = UInt64.ofNat (p.argSI S env).A := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) (bl := bl) hl T q lo
      d f h hf henv hfe hb hL' hnh.range.1 hnh.1.2.1
      hdn hU hL hab hsep
    exact ⟨f', h', hr, hb', hout, hp1⟩
  | @rangeS T N m lo len =>
    obtain ⟨f', h', hr, hb', hout, hp1⟩ := slicePass_runs (run := run) (bl := bl) hl T (.var m)
      lo d f h hf henv hfe rfl trivial trivial
      hnh.1.1 hdn hU hL hab hsep
    exact ⟨f', h', hr, hb', hout, hp1⟩
  | pair2 => simp [Place.borrowOk, Place.contig] at hb
  | pair2S => simp [Place.borrowOk, Place.contig] at hb
  | _ =>
    simp only [Place.borrowOk] at hb
    rw [Place.argSI_A _ _ _ hb]
    obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) _ hb hf henv hfe hl
      hnh.1 hL' (hL.mono (Nat.le_refl _) (by omega)) (by omega) hab hsep
    have hst := store_ptr (run := run) (bl := bl) (h := h) (n := d) (hb₁.trans hf) ha₁
      (hL.mono (by omega) (by omega)) (by omega)
    refine ⟨_, _, Runs.seq hr₁ hst, hb₁, fun a ha hn => ?_, ptr_bytes h bp d _ (by omega)⟩
    exact wr_out (by simp; omega) ha (by simp; unfold InR at hn; omega)

/-- The address code of a reference argument's place that is one address, for a slice that of
element `lo`, puts that address in `RA` and changes only `RA` and `RX`. -/
theorem argAddr_runs {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} (hl : Lay bp n varTypes locs S W) {t : Ty} (p : Place varTypes t) (f : Frame) (h : Heap)
    (hf : f BP = UInt64.ofNat bp) (henv : MEnvRel h bp env locs S) (hfe : FEnvRel f env locs S)
    (hg : p.ArgGood locs S env)
    (hnL : bl.Covers bp (bp + n)) (hnU : bp + n ≤ UInt64.size) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∃ f', Runs run bl (placeAddr p locs) f h f' h ∧ f' BP = f BP ∧
      f' RA = UInt64.ofNat (p.argSI S env).A ∧ ∀ x, x ≠ RA → x ≠ RX → f' x = f x := by
  obtain ⟨hb, hL', hok, hnh, -⟩ := hg
  cases p with
  | @range T N q lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) (bl := bl) q hb hf henv hfe hl
      hnh.range.1 hL' hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.2.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | @rangeS T N m lo len =>
    obtain ⟨f₁, hr₁, hb₁, ha₁, hk₁⟩ := placeAddr_runs (run := run) (bl := bl) (.var m) rfl hf
      henv hfe hl trivial trivial hnL hnU hab hsep
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := elemAddr_runs (run := run) (bl := bl) lo _ _
      (hb₁.trans hf) ha₁ henv (hfe.keep hr₁.keep) hl hnh.1.1 hnL hnU hab hsep
    exact ⟨f₂, Runs.seq hr₁ hr₂, hb₂.trans hb₁, ha₂, fun x h1 h2 => (hk₂ x h1 h2).trans (hk₁ x h1 h2)⟩
  | pair2 | pair2S => simp [Place.borrowOk, Place.contig] at hb
  | _ =>
    simp only [Place.borrowOk] at hb
    rw [Place.argSI_A _ _ _ hb]
    exact placeAddr_runs (run := run) (bl := bl) _ hb hf henv hfe hl hnh.1 hL' hnL hnU hab hsep

end

/-! ## The callee's parameters -/

/-- What is known at run time about a reference callee's parameters, counting
parameters from `j`, with the parameters' bytes in the callee's block at `bp'` from offset `o` and
the caller's temporaries from address `A`. An owned word parameter, which `wq` marks, is at its
offset, any other owned parameter is its copy among the temporaries, and a reference parameter is
its argument place's storage, with the extent for a slice. -/
def _root_.Millipede.RArgs.semS {varTypes : List Ty} (wq : Nat → Bool) (bp' : Nat) (S : List SI)
    (env : Env varTypes) : {ps os : List Ty} → RArgs varTypes ps os → Nat → Nat → Nat → List SI
  | _, _, .nil, _, _, _ => []
  | _, _, .own (t := t) _ as, o, A, j =>
    (if wq j then ⟨bp' + o, none, none⟩ else ⟨A, none, none⟩) ::
      as.semS wq bp' S env (o + if wq j then t.size else 8) (A + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr p as, o, A, j | _, _, .mut p as, o, A, j =>
    p.argSI S env :: as.semS wq bp' S env (o + 8) A (j + 1)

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
  | _, _, .shr _ as => as.ExtOk S
  | _, _, .mut _ as => as.ExtOk S

theorem _root_.Millipede.RArgs.extOk_of {varTypes : List Ty} {S : List SI} {P : Nat → Bool}
    {bp n : Nat} {locs : List Loc} {W : List Bool} (hl : Lay bp n varTypes locs S W)
    (hV : VS S P) {vok mok : Nat → Bool} : {ps os : List Ty} → (as : RArgs varTypes ps os) → (j : Nat) →
    (∀ i, P i = true → as.VSafe i vok mok j = true) → as.ExtOk S
  | _, _, .nil, _, _ => trivial
  | _, _, .own a as, j, h => ⟨hV.atom a fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1, RArgs.extOk_of hl hV as (j + 1) fun i hi => by
        have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2⟩
  | _, _, .shr _ as, j, h => RArgs.extOk_of hl hV as (j + 1) fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2
  | _, _, .mut _ as, j, h => RArgs.extOk_of hl hV as (j + 1) fun i hi => by
      have := h i hi; simp only [RArgs.VSafe, Bool.and_eq_true] at this; exact this.2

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

/-- Proof-only evidence: memory holds a reference call's temporaries in the block at `bp` from
offset `d`, counting parameters from `j`, as `rargsCopy` writes them. An owned argument that `wq`
does not mark as a word is represented by its copy. -/
def _root_.Millipede.RArgs.TempsOk {varTypes : List Ty} (wq : Nat → Bool) (h : Heap) (bp : Nat) (S : List SI)
    (env : Env varTypes) : {ps os : List Ty} → RArgs varTypes ps os → Nat → Nat → Prop
  | _, _, .nil, _, _ => True
  | _, _, .own (t := t) a as, d, j =>
    (wq j = false → Data.reprBytes (a.denote env) (rd h (bp + d) t.size)) ∧
      as.TempsOk wq h bp S env (d + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr _ as, d, j | _, _, .mut _ as, d, j => as.TempsOk wq h bp S env d (j + 1)

/-- The temporaries survive a change of memory outside them. -/
theorem _root_.Millipede.RArgs.TempsOk.congr {varTypes : List Ty} {wq : Nat → Bool} {h h' : Heap} {bp : Nat}
    {S : List SI} {env : Env varTypes} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (d j : Nat),
      (∀ a, bp + d ≤ a → a < bp + d + args.temps wq j → h' (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      args.TempsOk wq h bp S env d j → args.TempsOk wq h' bp S env d j
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own (t := t) a as, d, j, hm, hT => by
    simp only [RArgs.temps] at hm
    simp only [RArgs.TempsOk] at hT ⊢
    obtain ⟨h1, h2⟩ := hT
    refine ⟨fun hw => ?_, RArgs.TempsOk.congr as _ (j + 1) (fun x h1 h2 => hm x (by omega) (by omega)) h2⟩
    simp only [hw, Bool.false_eq_true, ite_false] at hm
    rw [rd_congr fun i hi => hm _ (by omega) (by omega)]; exact h1 hw
  | _, _, .shr _ as, d, j, hm, hT | _, _, .mut _ as, d, j, hm, hT =>
    RArgs.TempsOk.congr as d (j + 1) hm hT

section
variable {run : RunSetting}

/-- Writing a reference call's temporaries at the caller's watermark `n` from offset `o`: the owned
arguments that `wq` does not mark as words are copied. Only the temporaries' bytes change, and
afterwards they hold what `RArgs.TempsOk` says. -/
theorem rargsCopy_runs {varTypes : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {bl : Blocks} (wq : Nat → Bool) (hl : Lay bp n varTypes ρ S W)
    (hb : bl.cur.base.toNat = bp) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o j : Nat) (f : Frame) (h : Heap),
      f BP = UInt64.ofNat bp → MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.Good ρ S env →
      args.ExtOk S → n + o + args.temps wq j ≤ bl.cur.size →
      ∃ f' h', Runs run bl (rargsCopy wq args ρ (n + o) j) f h f' h' ∧ f' BP = f BP ∧
        (∀ a, a < UInt64.size → ¬ InR (bp + n + o) (args.temps wq j) a →
          h' (UInt64.ofNat a) = h (UInt64.ofNat a)) ∧
        args.TempsOk wq h' bp S env (n + o) j
  | _, _, .nil, _, _, f, h, _, _, _, _, _, _ =>
    ⟨f, h, Runs.skip _ _, rfl, fun _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, o, j, f, h, hf, henv, hfe, hg, hx, hroom => by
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
      obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as o (j + 1)
        f h hf henv hfe hg.2 hx.2 (by simp only [hj] at hroom; omega)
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
    obtain ⟨f', h', hr, hb', hout, hT⟩ := rargsCopy_runs wq hl hb hab hsep as (o + t.size) (j + 1) f₁
      (wr h (bp + (n + o)) B) ((hf₁ BP (by decide) (by decide)).trans hf)
      (hkeep _ (fun _ _ _ _ => trivial) fun x hx hn => hw₁ x hx (by unfold InR; omega))
      (hfe.keep hr₁.keep) hg.2 hx.2 (by omega)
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
  | _, _, .shr p as, o, j, f, h, hf, henv, hfe, hg, hx, hroom
  | _, _, .mut p as, o, j, f, h, hf, henv, hfe, hg, hx, hroom =>
    -- a reference argument has no temporary
    rargsCopy_runs wq hl hb hab hsep as o (j + 1) f h hf henv hfe hg.2 hx hroom

/-- Each argument's word is in its scratch slot, counting from parameter number `j`: an owned word
argument's value, the address of an owned argument's copy, the copies following one another from
`A`, or the address of a reference argument's place. -/
def _root_.Millipede.RArgs.Words {varTypes : List Ty} (wq : Nat → Bool) (env : Env varTypes) (S : List SI)
    (f : Frame) : {ps os : List Ty} → RArgs varTypes ps os → Nat → Nat → Prop
  | _, _, .nil, _, _ => True
  | _, _, .own (t := t) a as, A, j =>
    (wq j = true → WordRel t (a.denote env) (f (REXT + j))) ∧
      (wq j = false → f (REXT + j) = UInt64.ofNat A) ∧
      RArgs.Words wq env S f as (A + if wq j then 0 else t.size) (j + 1)
  | _, _, .shr p as, A, j | _, _, .mut p as, A, j =>
    f (REXT + j) = UInt64.ofNat (p.argSI S env).A ∧ RArgs.Words wq env S f as A (j + 1)

theorem _root_.Millipede.RArgs.Words.congr {varTypes : List Ty} {wq : Nat → Bool} {env : Env varTypes}
    {S : List SI} {f f' : Frame} : ∀ {ps os : List Ty} {args : RArgs varTypes ps os} {A j : Nat},
      args.Words wq env S f A j →
      (∀ j', j ≤ j' → f' (REXT + j') = f (REXT + j')) → args.Words wq env S f' A j
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own _ _, _, j, h, hf =>
    ⟨fun hw => by rw [hf j (Nat.le_refl _)]; exact h.1 hw, fun hw => by rw [hf j (Nat.le_refl _)]; exact h.2.1 hw,
      RArgs.Words.congr h.2.2 fun j' hj' => hf j' (by omega)⟩
  | _, _, .shr _ _, _, j, h, hf | _, _, .mut _ _, _, j, h, hf =>
    ⟨by rw [hf j (Nat.le_refl _)]; exact h.1, RArgs.Words.congr h.2 fun j' hj' => hf j' (by omega)⟩

/-- Loading the arguments' words, counting from parameter number `j` with the temporaries from
offset `d`, changes only `RA`, `RX` and the scratch slots `REXT + j'` for `j' ≥ j`, and afterwards
each argument's word is in its slot as `RArgs.Words` says. -/
theorem rargsWords_runs {varTypes : List Ty} {ρ : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {bl : Blocks} (wq : Nat → Bool) (hl : Lay bp n varTypes ρ S W)
    (hb : bl.cur.base.toNat = bp) (hab : LiveS bl (bp + n) varTypes S) (hsep : bl.Sep) (hn : n ≤ bl.cur.size) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (d j : Nat) (f : Frame) (h : Heap),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) → REXT + j + ps.length ≤ FR →
      f BP = UInt64.ofNat bp → MEnvRel h bp env ρ S → FEnvRel f env ρ S → args.Good ρ S env →
      args.ExtOk S →
      ∃ f', Runs run bl (rargsWords wq args ρ d j) f h f' h ∧ f' BP = f BP ∧
        (∀ x, x ≠ RA → x ≠ RX → (∀ j', j ≤ j' → x ≠ REXT + j') → f' x = f x) ∧
        args.Words wq env S f' (bp + d) j
  | _, _, .nil, _, _, f, h, _, _, _, _, _, _, _ => ⟨f, Runs.skip _ _, rfl, fun _ _ _ _ => rfl, trivial⟩
  | _, _, .own (t := t) a as, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx => by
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
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wq hl hb hab hsep hn as
      (d + if wq j then 0 else t.size) (j + 1) f₁ h
      (fun i hi => by simpa using hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi))
      (by omega) (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx.2
    have hkj : f' (REXT + j) = f₁ (REXT + j) :=
      hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega) fun j' hj' => by omega
    exact ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans (hk₁ x (hx j (Nat.le_refl _))),
      fun hw => hkj ▸ hw₁ hw, fun hw => hkj ▸ ha₁ hw, by simpa only [Nat.add_assoc] using hws⟩
  | _, _, .shr p as, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx
  | _, _, .mut p as, d, j, f, h, hwq, hjF, hf, henv, hfe, hg, hx => by
    simp only [List.length_cons] at hjF
    obtain ⟨hnL, hnU⟩ := Blocks.cov_cur hb hsep hn
    -- the head: the address of the place
    obtain ⟨f₂, hr₂, hb₂, ha₂, hk₂⟩ := argAddr_runs (run := run) hl p f h hf henv
      hfe hg.1 hnL hnU hab hsep
    let f₁ := f₂.set (REXT + j) ((Operand.slot RA).eval f₂)
    have hr₁ : Runs run bl (refWord p ρ (REXT + j)) f h f₁ h :=
      Runs.seq hr₂ (Runs.mov _ _ _ _ (by omega))
    have hf₁ : f₁ BP = f BP := (Frame.set_ne _ _ (by simp only [REXT, BP]; omega)).trans hb₂
    obtain ⟨f', hr, hb', hk', hws⟩ := rargsWords_runs wq hl hb hab hsep hn as d (j + 1) f₁ h
      (fun i hi => by simpa using hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi))
      (by omega) (hf₁.trans hf) henv (hfe.keep hr₁.keep) hg.2 hx
    have hkj : f' (REXT + j) = f₁ (REXT + j) :=
      hk' _ (by simp only [REXT, RA]; omega) (by simp only [REXT, RX]; omega) fun j' hj' => by omega
    exact ⟨f', Runs.seq hr₁ hr, hb'.trans hf₁, fun x h1 h2 hx =>
      (hk' x h1 h2 fun j' hj' => hx j' (by omega)).trans
        ((Frame.set_ne _ _ (hx j (Nat.le_refl _))).trans (hk₂ x h1 h2)),
      by rw [hkj]; simpa [f₁] using ha₂, hws⟩

/-- The callee's frame represents a reference call's parameters that `wp` puts in frame slots. The
word of parameter number `j`, held in the caller's scratch slot `REXT + j`, is in the callee's
frame slot that `slotW` assigns to it: an owned word parameter's value, or the address of an owned
parameter's copy or of a reference parameter's place, which is what the parameter's `SI` says. -/
theorem FEnvRel.rparams {varTypes : List Ty} {env : Env varTypes} {S : List SI} (wq wp : Nat → Bool)
    (bp' : Nat) (f G : Frame) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) → args.Words wq env S f A j →
      (∀ i, i < (paramWords wp ps j).length →
        G (FR + i) = ((paramWords wp ps j).getD i (.imm 0)).eval f) →
      FEnvRel G (args.denote env) (slotW wp (args.locs wq o j) j) (args.semS wq bp' S env o A j)
  | _, _, .nil, _, _, _, _, _, _ => rfl
  | _, _, .own (t := t) a as, o, A, j, hwq, hw, hG
  | _, _, .shr (t := t) a as, o, A, j, hwq, hw, hG
  | _, _, .mut (t := t) a as, o, A, j, hwq, hw, hG => by
    have hwq' : ∀ i, wq (j + 1 + i) = true → _ := fun i hi =>
      hwq (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
    simp only [RArgs.locs, slotW, RArgs.denote, RArgs.semS]
    refine ⟨?_, FEnvRel.rparams wq wp bp' f G as _ _ (j + 1) (by simpa using hwq')
      (by first | exact hw.2.2 | exact hw.2) fun i hi => ?_⟩
    · cases hj : wp j
      · simp only [Bool.false_eq_true, ite_false]; (try split) <;> trivial
      · have hk : ∀ o', G (FR + slotsIn (slotW wp (as.locs wq o' (j + 1)) (j + 1))) =
            f (REXT + j) := fun o' => by
          rw [slotsIn_rlocs, hG _ (by simp [paramWords, hj])]
          simp [paramWords, hj, List.getD_eq_getElem?_getD]
        first
        | (cases hq : wq j
           · simp only [hq, Bool.false_eq_true, ite_false, Loc.toW_ref, SlotRel, List.headD_cons]
             exact ⟨Nat.le_add_right _ _, (hk _).trans (hw.2.1 hq)⟩
           · have := hwq 0 (by simpa using hq)
             simp only [List.getD_cons_zero] at this
             simp only [hq, ite_true, Loc.toW_own, SlotRel, List.headD_cons]
             exact ⟨Nat.le_add_right _ _, Ty.wordTy_slotTy this, (Ty.wordTy_slotN this).symm,
               (wordsRel_one (Ty.wordTy_slotN this)).2 (by rw [hk]; exact hw.1 hq)⟩)
        | (simp only [ite_true, Loc.toW_ref, SlotRel, List.headD_cons]
           exact ⟨Nat.le_add_right _ _, (hk _).trans hw.1⟩)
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
  have := Blocks.Covers.out_callee hs h.1
  unfold SI.Out Disj; omega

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

/-- Proof-only evidence about the caller at a reference call. -/
structure CallerAt (bl : Blocks) (bp n : Nat) (varTypes : List Ty) (locs : List Loc) (S : List SI)
    (W : List Bool) (env : Env varTypes) (h : Heap) : Prop where
  /-- the caller's layout -/
  lay : Lay bp n varTypes locs S W
  /-- memory represents the caller's variables -/
  envRel : MEnvRel h bp env locs S
  /-- the caller's variables' storage is live and outside its free part from `bp + n` on -/
  live : LiveS bl (bp + n) varTypes S
  /-- the watermark is inside the caller's block -/
  top : bp + n ≤ bl.cur.base.toNat + bl.cur.size
  /-- the live blocks are apart -/
  sep : bl.Sep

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

/-- Storage inside live storage is live. -/
theorem SI.Live.part {bl : Blocks} {free : Nat} {t t' : Ty} {r s : SI} (h : r.Live bl free t')
    (hh : r.Holds t' s.A (s.sz t)) : s.Live bl free t :=
  ⟨h.holds hh, h.2.holds hh⟩

section
variable {bl : Blocks} {d : Nat} {h : Heap}

/-- The storage of a usable argument place is live in the caller's blocks and outside its free
part. A whole variable's storage is its own, a slice's lies inside its array's or view's storage,
and any other place is contiguous. -/
theorem _root_.Millipede.Place.argSI_live (H : CallerAt bl bp n varTypes locs S W env h) {t : Ty}
    (p : Place varTypes t) (hg : p.ArgGood locs S env) :
    (p.argSI S env).Live bl (bp + n) t := by
  by_cases hv : p.isVarAt p.root = true
  · obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    rw [Place.var_argSI (Place.var_hole hg)]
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
        (Nat.le_refl _) H.top).part ?_
      simp only [Place.argSI] at h2 ⊢
      simp only [SI.Holds, SI.sz_mk_none, h3]; omega
    | @rangeS T N m lo len =>
      -- a sub-slice of a view lies inside the view's storage
      obtain ⟨-, hhold, -, -⟩ := rangeS_facts H.envRel m lo len hg.2.2.1
        (Place.onView_hole (.rangeS m lo len) rfl hg)
      have h2 : (Place.argSI S env (.rangeS m lo len)).sz (Ty.view T N) ≤
          (len.denote env).toNat * T.size := Nat.min_le_left _ _
      exact (H.live.root H.lay (.rangeS m lo len)).part
        (hhold.sub (Nat.le_refl _) (by simp only [Place.argSI] at h2 ⊢; omega))
    | pair2 | pair2S => exact absurd hg.1 (by simp [Place.borrowOk, Place.contig])
    | var m => simp [Place.isVarAt, Place.root] at hv
    | _ =>
      -- any other usable place is contiguous
      have hc := hg.1
      simp only [Place.borrowOk] at hc
      rw [Place.argSI_contig _ _ _ hc (Or.inr (by simpa using hv))]
      exact place_live _ hc hg.2.1 hg.2.2.1 H.envRel H.lay (Or.inr (by simpa using hv)) H.live
        (Nat.le_refl _) H.top

/-- Storage `s` of a parameter of type `t`, writable when `w`, shares no byte with the storage of a
later reference argument when either of the two is writable. -/
def _root_.Millipede.RArgs.RefsApart {varTypes : List Ty} (S : List SI) (env : Env varTypes) (s : SI) (t : Ty)
    (w : Bool) : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.RefsApart S env s t w
  | _, _, .shr (t := t') q as =>
    (w = true → ∀ x, s.In t x → ¬ (q.argSI S env).In t' x) ∧ as.RefsApart S env s t w
  | _, _, .mut (t := t') q as => (∀ x, s.In t x → ¬ (q.argSI S env).In t' x) ∧ as.RefsApart S env s t w

/-- A reference argument's storage is apart from the later reference arguments that the borrow
checker separates from it. -/
theorem _root_.Millipede.RArgs.refsApart_ref (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) {t : Ty} {wh : Bool} (ph : Place varTypes t)
    (hgh : ph.ArgGood locs S env)
    (hwh : wh = true → W.getD ph.root false = true) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.Good locs S env → as.ExtOk S →
      as.Avoids ph.root ⟨wh, ph.path⟩ → as.mutW W → as.RefsApart S env (ph.argSI S env) t wh
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own _ as, hg, hx, hav, hmw =>
    RArgs.refsApart_ref hl henv ph hgh hwh as hg.2 hx.2 hav.2 hmw
  | _, _, .shr q as, hg, hx, hav, hmw =>
    ⟨fun hw x h1 h2 => arg_disj' hl henv ph q hgh hg.1
        (fun hr => by have := hav.1.2 hr.symm; simp [Loan.blocks, hw] at this; exact this)
        (fun _ => Or.inl (hwh hw)) x h1 h2,
      RArgs.refsApart_ref hl henv ph hgh hwh as hg.2 hx hav.2 hmw⟩
  | _, _, .mut q as, hg, hx, hav, hmw =>
    ⟨fun x h1 h2 => arg_disj' hl henv ph q hgh hg.1
        (fun hr => by have := hav.1.2 hr.symm; simp [Loan.blocks] at this; exact this)
        (fun _ => Or.inr hmw.1) x h1 h2,
      RArgs.refsApart_ref hl henv ph hgh hwh as hg.2 hx hav.2 hmw.2⟩

/-- Proof-only evidence about the storage of a reference call's argument places, as seen from a
callee whose block is `[B, B + D)` and whose caller's temporaries are `[A, A + L)`. Each argument
place's storage is covered by a block of `bc`, lies outside the callee's block and the
temporaries, and shares no byte with a later reference argument's storage when either of the two
is `&mut`. -/
def _root_.Millipede.RArgs.RefsOut {varTypes : List Ty} (bc : Blocks) (B D A L : Nat) (S : List SI)
    (env : Env varTypes) : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.RefsOut bc B D A L S env
  | _, _, .shr (t := t) q as =>
    bc.Covers (q.argSI S env).A ((q.argSI S env).A + (q.argSI S env).sz t) ∧
      (q.argSI S env).Out t B D ∧ (q.argSI S env).Out t A L ∧
      as.RefsApart S env (q.argSI S env) t false ∧ as.RefsOut bc B D A L S env
  | _, _, .mut (t := t) q as =>
    bc.Covers (q.argSI S env).A ((q.argSI S env).A + (q.argSI S env).sz t) ∧
      (q.argSI S env).Out t B D ∧ (q.argSI S env).Out t A L ∧
      as.RefsApart S env (q.argSI S env) t true ∧ as.RefsOut bc B D A L S env

/-- Storage inside the callee's block or the temporaries is apart from the later reference
arguments, whose storage lies outside both. -/
theorem _root_.Millipede.RArgs.refsApart_out {bc : Blocks} {B D A L : Nat} {s : SI} {t : Ty} {w : Bool}
    (hs : ∀ x, s.In t x → InR B D x ∨ InR A L x) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.RefsOut bc B D A L S env →
      as.RefsApart S env s t w
  | _, _, .nil, _ => trivial
  | _, _, .own _ as, h => RArgs.refsApart_out hs as h
  | _, _, .shr _ as, h | _, _, .mut _ as, h => by
    refine ⟨?_, RArgs.refsApart_out hs as h.2.2.2.2⟩
    first
      | exact fun _ x h1 h2 => (hs x h1).elim (fun e => h.2.1.not_In e h2) (fun e => h.2.2.1.not_In e h2)
      | exact fun x h1 h2 => (hs x h1).elim (fun e => h.2.1.not_In e h2) (fun e => h.2.2.1.not_In e h2)

/-- The argument places of a reference call are outside the callee's block and the temporaries, as
`RefsOut` says, when the caller's facts hold: each place's storage is live in the caller's blocks,
the temporaries are in the caller's free part, and the borrow checker separates the arguments. -/
theorem _root_.Millipede.RArgs.refsOut_of (H : CallerAt bl bp n varTypes locs S W env h) {A L : Nat}
    (hT : TempsIn bl (bp + n) A L) (hsep : (bl.push d).Sep) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.Good locs S env → as.ExtOk S → as.Sep →
      as.mutW W → as.RefsOut (bl.push d) (bl.calleeBase d).toNat d A L S env
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .own _ as, hg, hx, hs, hm => RArgs.refsOut_of H hT hsep as hg.2 hx.2 hs hm
  | _, _, .shr q as, hg, hx, hs, hm =>
    have hlive := q.argSI_live H hg.1
    ⟨hlive.1.push d, by simpa using hlive.out_callee hsep (o := 0) (len := d) (by omega),
      hlive.out hT.lo hT.hi, RArgs.refsApart_ref H.lay H.envRel q hg.1 (fun e => by cases e) as hg.2 hx hs.1 hm,
      RArgs.refsOut_of H hT hsep as hg.2 hx hs.2 hm⟩
  | _, _, .mut q as, hg, hx, hs, hm =>
    have hlive := q.argSI_live H hg.1
    ⟨hlive.1.push d, by simpa using hlive.out_callee hsep (o := 0) (len := d) (by omega),
      hlive.out hT.lo hT.hi, RArgs.refsApart_ref H.lay H.envRel q hg.1 (fun _ => hm.1) as hg.2 hx hs.1 hm.2,
      RArgs.refsOut_of H hT hsep as hg.2 hx hs.2 hm.2⟩

end

end

section
variable {bc : Blocks} {B D A₀ L₀ : Nat} {varTypes : List Ty} {S : List SI} {env : Env varTypes}

/-- A parameter with slot `lh` and storage `s` is compatible with the later parameters of the
callee at `B`, when its slot ends by `o` and holds its pointer, and its storage is apart from the
callee's bytes from `o` on, from the later temporaries and, as `RefsApart` says, from the later
reference arguments. The later arguments' storage lies outside the callee's block and the
temporaries `[A₀, A₀ + L₀)` lie outside the callee's block. -/
theorem compat_tail (hTo : Disj B D A₀ L₀) (wq wp : Nat → Bool) {t : Ty}
    {lh : Loc} {s : SI} {w : Bool} (hlp : ∀ o' w', lh.ptr = some (o', w') → o' + w' ≤ lh.off + lh.size t)
    (hB : ∀ o' len, lh.off + lh.size t ≤ o' → o' + len ≤ D → s.Out t (B + o') len) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o A j : Nat), lh.off + lh.size t ≤ o →
      o + as.frame wq j ≤ D → A₀ ≤ A → A + as.temps wq j ≤ A₀ + L₀ → s.Out t A (as.temps wq j) →
      as.RefsOut bc B D A₀ L₀ S env → as.RefsApart S env s t w →
      CompatAll B t lh s w ps (slotW wp (as.locs wq o j) j) (as.semS wq B S env o A j) as.modeW
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t') _ as, o, A, j, ho, hd, hA, hAL, hTo', hO, hR => by
    simp only [RArgs.frame, RArgs.temps] at hd hAL hTo'
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hd hAL hTo' ⊢
    · -- a later owned parameter passed as the address of its temporary at `A`
      have hS : s.Out t A t'.size := hTo'.sub (Nat.le_refl _) (by omega)
      obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq (o + 8) (j + 1)) (j + 1))) t'
      refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => ?_,
        fun _ x hx hx' => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx')),
        fun _ x hx' hx => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx'))⟩,
        compat_tail hTo wq wp hlp hB as _ _ (j + 1) (by omega) (by omega) (by omega) (by omega)
          (hTo'.sub (by omega) (by omega)) hO hR⟩
      · rw [hlo, hls]; unfold Disj; omega
      · have := hlp _ _ e1
        rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj at hTo ⊢; omega
      · obtain ⟨rfl, rfl⟩ := hlq _ _ e1
        exact hB _ _ ho (by omega)
    · -- a later word parameter, whose bytes are in the callee's block from `o` on
      have hS : s.Out t (B + o) t'.size := hB o _ ho (by omega)
      obtain ⟨hlo, hls, hlq⟩ := locW_own (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq (o + t'.size) (j + 1)) (j + 1))) t'
      refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => (by rw [hlq] at e1; cases e1),
        fun _ x hx hx' => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx')),
        fun _ x hx' hx => absurd hx (hS.not_In (by simpa only [SI.In_mk, SI.sz_mk_none] using hx'))⟩,
        compat_tail hTo wq wp hlp hB as _ _ (j + 1) (by omega) (by omega) hA hAL hTo' hO hR⟩
      · rw [hlo, hls]; unfold Disj; omega
      · have := hlp _ _ e1
        rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega
  | _, _, .shr (t := t') q as, o, A, j, ho, hd, hA, hAL, hTo', hO, hR
  | _, _, .mut (t := t') q as, o, A, j, ho, hd, hA, hAL, hTo', hO, hR => by
    -- a later reference parameter, one address whose referent is its argument place's storage
    simp only [RArgs.frame, RArgs.temps] at hd hAL hTo'
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
      (k := FR + slotsIn (slotW wp (as.locs wq (o + 8) (j + 1)) (j + 1))) t'
    refine ⟨⟨Or.inl ?_, fun o1 w1 e1 => ?_, fun o1 w1 e1 => ?_,
      fun hw x hx hx' => ?_, fun hw x hx' hx => ?_⟩,
      compat_tail hTo wq wp hlp hB as _ _ (j + 1) (by omega) (by omega) hA hAL hTo' hO.2.2.2.2 hR.2⟩
    · rw [hlo, hls]; unfold Disj; first | omega | (left; omega)
    · have := hlp _ _ e1
      exact hO.2.1.sub (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := hlq _ _ e1
      exact hB _ _ ho (by omega)
    · simp only [RArgs.RefsApart] at hR
      first | exact absurd hx' (hR.1 hw x hx) | exact absurd hx' (hR.1 x hx)
    · simp only [RArgs.RefsApart] at hR
      first | exact absurd hx' (hR.1 x hx) | cases hw

/-- A reference parameter's slot, which holds one address, plain or moved to a frame slot by
`slotW`, is apart from its storage `s` when the storage lies outside the callee's block. -/
theorem arg_single {t : Ty} {s : SI} (hs : s.Out t B D) (hh : s.hole = none) (o m : Nat) (w : Bool)
    (hm : o + 8 ≤ m) (hd : o + 8 ≤ D) (b : Bool) (k : Nat) :
    Single B m t (if b then (Loc.ref o).toW k else .ref o) s w := by
  have : Single B m t (.ref o) s w :=
    ⟨hm, hs.sub (Nat.le_add_right _ _) (by omega), fun _ => hh, fun H e => by rw [hh] at e; cases e⟩
  cases b <;> exact this

/-- The callee's parameters are live in the callee's block state `bc`, whose running block is
`[B, B + D)`, and outside its free part from its watermark `n'` on. A word parameter's bytes lie
in the callee's block below `n'`, an owned parameter passed as an address is the caller's
temporary, and a reference parameter is its argument place's storage, which `RefsOut` puts outside
the callee's block. -/
theorem LiveS.rparamS (hb : bc.cur.base.toNat = B) (hsz : bc.cur.size = D)
    (hTc : bc.Covers A₀ (A₀ + L₀)) (hTo : Disj B D A₀ L₀) (wq : Nat → Bool) {n' : Nat} (hn' : n' ≤ D) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat),
      o + args.frame wq j ≤ n' → A₀ ≤ A → A + args.temps wq j ≤ A₀ + L₀ →
      args.RefsOut bc B D A₀ L₀ S env → LiveS bc (B + n') ps (args.semS wq B S env o A j)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, o, A, j, ho, hA, hAL, hO => by
    simp only [RArgs.frame, RArgs.temps] at ho hAL
    simp only [RArgs.semS]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero,
      Nat.zero_add] at ho hAL ⊢
    · -- an owned parameter passed as an address: the caller's temporary, outside the callee's block
      refine ⟨⟨?_, ?_⟩, LiveS.rparamS hb hsz hTc hTo wq hn' as (o + 8) (A + t.size) (j + 1) (by omega)
        (by omega) (by omega) hO⟩
      · show bc.Covers A (A + SI.sz _ t); rw [SI.sz_mk_none]
        exact hTc.mono (by omega) (by omega)
      · rw [SI.Out_mk, SI.sz_mk_none, hb, hsz]; unfold Disj at hTo ⊢; omega
    · -- a word parameter, in the callee's block below its watermark
      exact ⟨SI.Live.own hb (by omega) (by omega),
        LiveS.rparamS hb hsz hTc hTo wq hn' as (o + t.size) A (j + 1) (by omega) hA hAL hO⟩
  | _, _, .shr p as, o, A, j, ho, hA, hAL, hO
  | _, _, .mut p as, o, A, j, ho, hA, hAL, hO => by
    simp only [RArgs.frame, RArgs.temps] at ho hAL
    exact ⟨⟨hO.1, by rw [hb, hsz]; exact hO.2.1.sub (by omega) (by omega)⟩,
      LiveS.rparamS hb hsz hTc hTo wq hn' as _ _ (j + 1) (by omega) hA hAL hO.2.2.2.2⟩

/-- The callee's layout, with its block `[B, B + D)`: a word parameter's bytes are in the callee's
block, any other owned parameter is the caller's temporary in `[A₀, A₀ + L₀)`, and a reference
parameter is its argument place's storage. The callee's bytes and the temporaries are apart, and
the argument places lie outside both and are apart as `RefsOut` says. -/
theorem rargs_lay (hTo : Disj B D A₀ L₀) (wq wp : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o A j : Nat),
      o + args.frame wq j ≤ D → A₀ ≤ A → A + args.temps wq j ≤ A₀ + L₀ →
      args.RefsOut bc B D A₀ L₀ S env →
      Lay B (o + args.frame wq j) ps (slotW wp (args.locs wq o j) j)
        (args.semS wq B S env o A j) args.modeW
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, o, A, j, hd, hA, hAL, hO => by
    simp only [RArgs.frame, RArgs.temps] at hd hAL
    simp only [RArgs.frame, RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    cases hq : wq j <;> simp only [hq, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hd hAL ⊢
    · -- an owned parameter passed as the address of its temporary at `A`, outside the callee's block
      have ih := rargs_lay hTo wq wp as (o + 8) (A + t.size) (j + 1) (by omega) (by omega) (by omega) hO
      rw [show o + (8 + as.frame wq (j + 1)) = o + 8 + as.frame wq (j + 1) by omega]
      obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq (o + 8) (j + 1)) (j + 1))) t
      refine ⟨⟨by rw [hlo, hls]; omega, ?_, fun _ => rfl, fun _ e => by cases e⟩,
        compat_tail hTo wq wp (fun o1 w1 e1 => by obtain ⟨rfl, rfl⟩ := hlq _ _ e1; omega)
          (fun o' len _ hd' => by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj at hTo ⊢; omega)
          as _ _ (j + 1) (by omega) (by omega) (by omega) (by omega)
          (by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega) hO
          (RArgs.refsApart_out (fun x hx => Or.inr (by
            simp only [SI.In_mk, SI.sz_mk_none, InR] at hx ⊢; omega)) as hO), ih⟩
      cases wp j <;> (show Disj _ _ _ _; simp only [SI.sz_mk_none]; unfold Disj at hTo ⊢; omega)
    · -- a word parameter, whose bytes are in the callee's block at `o`
      have ih := rargs_lay hTo wq wp as (o + t.size) A (j + 1) (by omega) hA hAL hO
      rw [show o + (t.size + as.frame wq (j + 1)) = o + t.size + as.frame wq (j + 1) by omega]
      obtain ⟨hlo, hls, hlq⟩ := locW_own (b := wp j) (o := o)
        (k := FR + slotsIn (slotW wp (as.locs wq (o + t.size) (j + 1)) (j + 1))) t
      refine ⟨⟨by rw [hlo, hls]; omega, ?_, fun _ => rfl, fun _ e => by cases e⟩,
        compat_tail hTo wq wp (fun o1 w1 e1 => by rw [hlq] at e1; cases e1)
          (fun o' len ho' _ => by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj; omega)
          as _ _ (j + 1) (by omega) (by omega) hA hAL
          (by rw [SI.Out_mk, SI.sz_mk_none]; unfold Disj at hTo ⊢; omega) hO
          (RArgs.refsApart_out (fun x hx => Or.inl (by
            simp only [SI.In_mk, SI.sz_mk_none, InR] at hx ⊢; omega)) as hO), ih⟩
      cases wp j
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | _, _, .shr (t := t) p as, o, A, j, hd, hA, hAL, hO
  | _, _, .mut (t := t) p as, o, A, j, hd, hA, hAL, hO => by
    -- a reference parameter: one address in the callee's block, whose referent is the argument place
    simp only [RArgs.frame, RArgs.temps] at hd hAL
    have ih := rargs_lay hTo wq wp as (o + 8) A (j + 1) (by omega) hA hAL hO.2.2.2.2
    simp only [RArgs.frame, ← Nat.add_assoc] at ih ⊢
    simp only [RArgs.locs, slotW, RArgs.semS, RArgs.modeW]
    obtain ⟨hlo, hls, hlq⟩ := locW_ref (b := wp j) (o := o)
      (k := FR + slotsIn (slotW wp (as.locs wq (o + 8) (j + 1)) (j + 1))) t
    refine ⟨arg_single hO.2.1 (Place.argSI_hole S env p) o _ _ (by omega) (by omega) _ _,
      compat_tail hTo wq wp (fun o1 w1 e1 => by obtain ⟨rfl, rfl⟩ := hlq _ _ e1; rw [hlo, hls]; omega)
        (fun o' len _ hd' => hO.2.1.sub (by omega) (by omega)) as _ _ (j + 1)
        (by rw [hlo, hls]; omega) (by omega) hA hAL (hO.2.2.1.sub (by omega) (by omega))
        hO.2.2.2.2 hO.2.2.2.1, ih⟩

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
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o A j : Nat),
      InW ps (as.semS wq bp' S env o A j) as.modeW x →
      InR (bp' + o) (as.frame wq j) x ∨ InR A (as.temps wq j) x ∨ as.InMut S env x
  | _, _, .nil, _, _, _, h => (h : False).elim
  | _, _, .own (t := t) _ as, o, A, j, h => by
    -- the parameter itself, by `wq j`, or a later one
    rcases h with ⟨_, h⟩ | h
    · by_cases hw : wq j <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, SI.In_mk, SI.sz_mk_none,
        InR] at h ⊢ <;> simp only [RArgs.frame, RArgs.temps, hw, ite_true, ite_false,
        Bool.false_eq_true, InR] <;> omega
    · rcases RArgs.inW_semS as _ _ (j + 1) h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simp only [RArgs.temps, InR] at h ⊢; omega
      · right; right; exact h
  | _, _, .shr p as, o, A, j, h => by
    rcases h with ⟨e, _⟩ | h
    · cases e
    · rcases RArgs.inW_semS as _ _ (j + 1) h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simpa only [RArgs.temps] using h
      · right; right; exact h
  | _, _, .mut p as, o, A, j, h => by
    rcases h with ⟨_, h⟩ | h
    · right; right; exact Or.inl h
    · rcases RArgs.inW_semS as _ _ (j + 1) h with h | h | h
      · left; simp only [RArgs.frame, InR] at h ⊢; omega
      · right; left; simpa only [RArgs.temps] using h
      · right; right; exact Or.inr h

theorem _root_.Millipede.RArgs.inMut_inW {varTypes : List Ty} {S : List SI} {W : List Bool} {env : Env varTypes}
    {x : Nat} {h : Heap} {bp n : Nat} {locs : List Loc} {W' : List Bool} (henv : MEnvRel h bp env locs S)
    (hl : Lay bp n varTypes locs S W') :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os), as.MutGood locs S env → as.ExtOk S → as.mutW W →
      as.InMut S env x → InW varTypes S W x
  | _, _, .nil, _, _, _, h => h.elim
  | _, _, .own _ as, hg, hx, hw, h => RArgs.inMut_inW henv hl as hg hx.2 hw h
  | _, _, .shr _ as, hg, hx, hw, h => RArgs.inMut_inW henv hl as hg hx hw h
  | _, _, .mut p as, hg, hx, hw, h => by
    rcases h with h | h
    · exact InW.place p hw.1 (p.arg_in' henv hl hg.1 h) hl.length.2
    · exact RArgs.inMut_inW henv hl as hg.2 hx hw.2 h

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
the frame slots: a marked `&mut` parameter is one address, at `aref`. -/
theorem _root_.Millipede.RArgs.mutIdx_notSlot {varTypes : List Ty} {wq wp : Nat → Bool} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o j : Nat), ∀ x ∈ as.mutIdx j,
      j ≤ x ∧ ((slotW wp (as.locs wq o j) j).getD (x - j) default).isSlot = false
  | _, _, .nil, _, _, x, h => by simp [RArgs.mutIdx] at h
  | _, _, .own (t := t) _ as, o, j, x, h => by
    have := RArgs.mutIdx_notSlot (wq := wq) (wp := wp) as (o + if wq j then t.size else 8) (j + 1) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.locs, slotW] using this.2
  | _, _, .shr _ as, o, j, x, h => by
    have := RArgs.mutIdx_notSlot (wq := wq) (wp := wp) as (o + 8) (j + 1) x h
    refine ⟨by omega, ?_⟩
    rw [show x - j = (x - (j + 1)) + 1 by omega]; simpa [RArgs.locs, slotW] using this.2
  | _, _, .mut _ as, o, j, x, h => by
    simp only [RArgs.mutIdx, List.mem_cons] at h
    rcases h with rfl | h
    · -- the parameter itself: one address, kept as `aref` when marked
      refine ⟨Nat.le_refl _, ?_⟩
      simp only [Nat.sub_self, RArgs.locs, slotW, List.getD_cons_zero]
      cases wp x
      · rfl
      · simp only [ite_true, Loc.toW_ref, Loc.isSlot_aref]
    · have := RArgs.mutIdx_notSlot (wq := wq) (wp := wp) as (o + 8) (j + 1) x h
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
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (j o A b : Nat),
      (∀ i, SS.getD (j + i) default = (as.semS wq bp' S env o A j).getD i default) →
      (∀ c ∈ (as.mutIdx j).zip ((tupOffs os b).zip (os.map Ty.size)),
        slice bs c.2.1 ((SS.getD c.1 default).lim c.2.2) =
          rdS m (SS.getD c.1 default) ((SS.getD c.1 default).lim c.2.2)) →
      as.CompAt S env m (slice bs b (Ty.tup os).size)
  | _, _, .nil, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, j, o, A, b, hal, hc =>
    RArgs.compAt_of bs as (j + 1) _ _ b (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .shr p as, j, o, A, b, hal, hc =>
    RArgs.compAt_of bs as (j + 1) _ _ b (fun i => by
      rw [show j + 1 + i = j + (i + 1) by omega, hal (i + 1)]; rfl) hc
  | _, _, .mut (t := t) (os := os') p as, j, o, A, b, hal, hc => by
    have hs := sndOff_add_le t (Ty.tup os')
    have hf := fst_le_sndOff t (Ty.tup os')
    simp only [RArgs.mutIdx, tupOffs, List.map_cons, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp] at hc
    obtain ⟨h0, hc⟩ := hc
    have e := hal 0
    rw [Nat.add_zero] at e
    simp only [e] at h0
    have e0 : (RArgs.semS wq bp' S env (RArgs.mut p as) o A j).getD 0 default = p.argSI S env := rfl
    rw [e0] at h0
    have hsz := (p.argSI S env).sz_le t
    refine ⟨?_, ?_⟩
    · rw [slice_slice bs b (Ty.tup (t :: os')).size 0 _
        (by simp only [Nat.zero_add]; show _ ≤ (Ty.pair t (Ty.tup os')).size; omega), Nat.add_zero]
      exact h0
    · rw [slice_slice bs b (Ty.tup (t :: os')).size _ _ hs]
      exact RArgs.compAt_of bs as (j + 1) _ _ _ (fun i => by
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
theorem writeBack_rel {bl : Blocks} {env₀ : Env varTypes} {h₀ : Heap}
    (H : CallerAt bl bp n varTypes locs S W env₀ h₀) (hbase : bl.cur.base.toNat = bp) (m : Heap) :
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
    writeBack_rel H hbase m as env m₀ vs TB prev henv hg hx hsep.2 hw hmo hbk hvb hvs hc hm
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
        simp only [m₁, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (ha.lt H.sep)]
    have hn : n ≤ bl.cur.size := by have := H.top; omega
    have henv₁ := p.arg_set' H.lay henv hbase hn H.live hgp hw.1 m₁ vs.1 hbk.1 hvb.1
      (fun a ha _ hn => by rw [hm₁ a ha, ite_eq_right hn]) _ hv1
      (by
        -- the place's storage is live, so `m₁` reads `m` there
        rw [rdS_congr (h' := m₁) (h := m) fun i hi => by
          have hlv := (p.argSI_live { H with envRel := henv } hgp).in (SI.In_at hi)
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
      (hgood as ((p.root, p.setWin) :: prev) (List.mem_cons_self) hav hg hmo.2) hx hsep.2 hw.2 hmo.2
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
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u} {tm : Tl}
    {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame}
    {h : Heap} {w : World} {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs) :
    ArmOk (.callRefB name req body args k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2, avoids := fun _ _ h => h.2 }

/-- No parameter of a reference callee has a hole. -/
theorem semS_hole {varTypes : List Ty} {S : List SI} {env : Env varTypes} {wq : Nat → Bool} {bp' : Nat} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o A k i : Nat),
      ((as.semS wq bp' S env o A k).getD i default).hole = none
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .own _ as, o, A, k, i | _, _, .shr _ as, o, A, k, i
  | _, _, .mut _ as, o, A, k, i => by
    cases i with
    | zero =>
      simp only [RArgs.semS, List.getD_cons_zero]
      first | exact Place.argSI_hole _ _ _ | split <;> rfl
    | succ i => simp only [RArgs.semS, List.getD_cons_succ]; exact semS_hole as _ _ _ i

/-- The view lists of the arguments after one more parameter. -/
theorem views_mem_succ {varTypes : List Ty} {ps os : List Ty} (as : RArgs varTypes ps os) {i : Nat} {m : Bool}
    (hm : (i, m) ∈ as.views 0) (l : List (Nat × Bool)) : (i + 1, m) ∈ l ++ as.views 1 := by
  rw [RArgs.views_succ]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

/-- A callee's parameter with an extent is a slice argument or a view passed on whole. For a view
passed on whole, the caller's `RArgs.VSafe` requires the callee to use the parameter through its
elements, and for `&mut` also to hand it back exactly. -/
theorem semS_ext {varTypes : List Ty} {S : List SI} {env : Env varTypes} {wq : Nat → Bool} {bp' : Nat}
    {locs : List Loc} :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o A k i : Nat), as.Good locs S env →
      ((as.semS wq bp' S env o A k).getD i default).ext ≠ none →
      (∃ m, (i, m) ∈ as.views 0) ∨
        ∃ x, (S.getD x default).ext ≠ none ∧
          ∀ vok mok j, as.VSafe x vok mok j = true → vok (j + i) = true ∨ mok (j + i) = true
  | _, _, .nil, _, _, _, _, _, h => absurd rfl h
  | _, _, .own (t := t) _ as, o, A, k, i, hg, h => by
    cases i with
    | zero => simp only [RArgs.semS, List.getD_cons_zero] at h; split at h <;> exact absurd rfl h
    | succ i =>
      simp only [RArgs.semS, List.getD_cons_succ] at h
      rcases semS_ext as _ _ _ i hg.2 h with ⟨m, hm⟩ | ⟨x, hxe, hv⟩
      · exact Or.inl ⟨m, by simpa [RArgs.views] using views_mem_succ as hm []⟩
      · refine Or.inr ⟨x, hxe, fun vok mok j h' => ?_⟩
        simp only [RArgs.VSafe, Bool.and_eq_true] at h'
        have := hv vok mok (j + 1) h'.2; rwa [show j + 1 + i = j + (i + 1) by omega] at this
  | _, _, .shr p as, o, A, k, i, hg, h | _, _, .mut p as, o, A, k, i, hg, h => by
    cases i with
    | zero =>
      simp only [RArgs.semS, List.getD_cons_zero] at h
      cases p with
      | range =>
        simp only [RArgs.views, Place.isRange, ↓reduceIte]
        exact Or.inl ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
      | rangeS =>
        simp only [RArgs.views, Place.isRange, ↓reduceIte]
        exact Or.inl ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
      | var m =>
        refine Or.inr ⟨m.idx, by simpa [Place.argSI] using h, fun vok mok j h' => ?_⟩
        simp only [RArgs.VSafe, Place.VSafe, Place.isVarAt, beq_self_eq_true, Bool.not_true,
          Bool.and_false, Bool.true_and, Bool.false_or, Bool.and_eq_true] at h'
        simp [h'.1]
      | _ => exact absurd rfl h
    | succ i =>
      simp only [RArgs.semS, List.getD_cons_succ] at h
      rcases semS_ext as _ _ _ i hg.2 h with ⟨m, hm⟩ | ⟨x, hxe, hv⟩
      · exact Or.inl ⟨m, by simp only [RArgs.views]; exact views_mem_succ as hm _⟩
      · refine Or.inr ⟨x, hxe, fun vok mok j h' => ?_⟩
        simp only [RArgs.VSafe, Bool.and_eq_true] at h'
        have := hv vok mok (j + 1) h'.2; rwa [show j + 1 + i = j + (i + 1) by omega] at this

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
  | _, _, .shr _ as, vs, hxo, hx => RArgs.viewBack_of hl henv as vs hxo hx
  | _, _, .mut p as, vs, hxo, hx => by
    refine ⟨fun hv e he => ?_, RArgs.viewBack_of hl henv as vs.2 hxo fun x h' => (hx x h').2⟩
    obtain ⟨m, rfl⟩ := p.eq_var_of_isVarAt hv
    have he' : (S.getD m.idx default).ext = some e := by simpa [Place.argSI] using he
    have hW : Data.occs vs.1 = env.occsAt m.idx := (hx m.idx (by rw [he']; nofun)).1 (by simp [Place.isVarAt])
    rw [Env.occsAt_get] at hW
    obtain ⟨_, _, _, hvo⟩ := (henv.get m ((hl.var m).ns_of_ext (by rw [he']; nofun))).1
    exact ViewOK.of_occs (hvo e he') hW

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
    (wordParam inSlot : Nat → Bool) (env : Env varTypes) (calleeBase temps : Nat)
    (frameBytes : Nat) : FrameShape :=
  { locations := slotW inSlot (args.locs wordParam 0 0) 0
    slotInfo := args.semS wordParam calleeBase shape.slotInfo env 0 temps 0
    writable := args.modeW
    frameBase := calleeBase
    frameBytes := frameBytes }

/-- `omega` on goals about a reference call's callee frame, whose fields it reads through
`FrameShape.refCallee`. -/
local macro "omega_callee" : tactic =>
  `(tactic| first | omega | (simp only [FrameShape.refCallee] at *; omega))

/-- Proof-only evidence: the facts about a reference call's arguments that hold of the caller alone.
Each argument is well formed for the caller's storage, and no owned argument reads a view. -/
structure CallRefArgsOk {varTypes ps os : List Ty} (shape : FrameShape) (env : Env varTypes)
    (args : RArgs varTypes ps os) : Prop where
  /-- every argument place is well formed for the caller's variables -/
  good : RArgs.Good shape.locations shape.slotInfo env args
  /-- every argument that views an extern-owned buffer can be passed -/
  extOk : RArgs.ExtOk shape.slotInfo args

/-- Proof-only evidence: the static facts about a reference call's arguments that the soundness
case derives once from its hypotheses, those of the caller (`CallRefArgsOk`) and that its slice
views go only to a callee that uses them through their elements. -/
structure CallRefArgFacts {varTypes ps os : List Ty} {r : Ty} (shape : FrameShape) (env : Env varTypes)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) : Prop
    extends CallRefArgsOk shape env args where
  /-- the callee uses each view argument only through its elements, and hands a mutable one back
  with the occupancy it came with -/
  views : ∀ (i : Nat) (m : Bool), (i, m) ∈ args.views 0 → body.VSafe i (callTl r args) = true ∧
    (m = true → body.HBv i ((args.mutIdx 0).filter (i < ·)) = true)

/-- The arguments of a reference call in a term `e` that meets the lowering's hypotheses are well
formed (`CallRefArgsOk`) when the checker accepted them and `e`'s facts about its variables hold of
the arguments: their loans avoid what `e`'s avoid, they address what `e` addresses, and they use
each view only as `e` does. -/
theorem CallRefArgsOk.of {varTypes ps os : List Ty} {t : Ty} {e : Exp fnSigs varTypes t}
    {args : RArgs varTypes ps os} {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes}
    {f : Frame} {h : Heap} {w : World} {bl : Blocks} {vok mok : Nat → Bool}
    (H : MHyp run bl e tm shape d env f h w cs) (hm : args.memOk = true) (hL : args.Lawful)
    (hok : args.ok env) (hav : ∀ i l, e.Avoids i l → args.Avoids i l)
    (hna : ∀ i, e.noAddr i = true → args.noAddr i = true)
    (hvs : ∀ i, e.VSafe i tm = true → args.VSafe i vok mok 0 = true) : CallRefArgsOk shape env args :=
  ⟨args.good_of (locs := shape.locations) hm hL hok (fun i H' h' => hav _ _ (H.hole i H' h'))
    fun i hs => hna i (H.sl.na i hs).1, RArgs.extOk_of H.lay H.vs args 0 fun i h => hvs i h⟩

/-- A reference call whose arguments the checker accepted has the static facts `CallRefArgFacts`
in every state satisfying its hypotheses. -/
theorem CallRefArgFacts.of {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hm : args.memOk = true) (hvw : args.viewsOk body = true) : CallRefArgFacts shape env body args := by
  refine ⟨CallRefArgsOk.of H hm H.lawful.1 H.safe.1 (fun _ _ h => h.1)
    (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1)
    (fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1), ?_⟩
  intro i m hm
  have := List.all_eq_true.mp hvw _ hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1, fun e => this.2.resolve_left (by simp [e])⟩

/-- Proof-only evidence: the state after a reference call's argument code, which writes the
temporaries at the caller's watermark and loads every argument word into the scratch slots, when
`wp` marks the parameters passed as words. The frame base and the memory outside the temporaries
are unchanged, the caller's variables are still represented, the temporaries hold the owned
copies, and the scratch slots hold the argument words. -/
structure CallRefPassed (run : RunSetting) (bl : Blocks) {varTypes ps os : List Ty}
    (shape : FrameShape) (env : Env varTypes) (wp : Nat → Bool)
    (args : RArgs varTypes ps os) (f : Frame) (h : Heap) (f₁ : Frame) (h₁ : Heap) : Prop where
  /-- the argument code runs from `f, h` to `f₁, h₁` -/
  runs : Runs run bl (rargsPass wp args shape.locations shape.frameBytes) f h f₁ h₁
  /-- the base pointer is unchanged -/
  basePtr : f₁ BP = f BP
  /-- memory outside the temporaries is unchanged -/
  outside : ∀ (a : Nat), a < UInt64.size →
    ¬InR (shape.frameBase + shape.frameBytes) (args.temps wp 0) a →
    h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- memory still represents the caller's variables -/
  heapRep : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo
  /-- the temporaries hold the owned copies -/
  temps : args.TempsOk wp h₁ shape.frameBase shape.slotInfo env shape.frameBytes 0
  /-- the scratch slots hold the argument words -/
  words : args.Words wp env shape.slotInfo f₁ (shape.frameBase + shape.frameBytes) 0

/-- A reference call's temporaries fit in the bytes its arguments reserve. -/
theorem _root_.Millipede.RArgs.temps_le_bytes {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (j : Nat),
      args.temps wq j ≤ args.bytes
  | _, _, .nil, _ => Nat.le_refl _
  | _, _, .own _ as, j | _, _, .shr _ as, j | _, _, .mut _ as, j => by
    have := RArgs.temps_le_bytes wq as (j + 1)
    simp only [RArgs.temps, RArgs.bytes, Mode.bytes]; first | omega | (split <;> omega)

/-- The argument code of a reference call in a term `e` that meets the lowering's hypotheses, with
the parameters that `wp` marks passed as words, runs to a state `CallRefPassed` when the
temporaries fit in the running block. It copies the owned arguments with `rargsCopy_runs` and then
loads the words with `rargsWords_runs`. -/
theorem callRefArgs_pass {varTypes ps os : List Ty} {t : Ty} {e : Exp fnSigs varTypes t}
    {args : RArgs varTypes ps os} {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes}
    {f : Frame} {h : Heap} {w : World} {bl : Blocks}
    (H : MHyp run bl e tm shape d env f h w cs) (F : CallRefArgsOk shape env args) (wp : Nat → Bool)
    (hwp : ∀ i, wp i = true → (ps.getD i .unit).wordTy = true) (hq : REXT + ps.length ≤ FR)
    (hroom : shape.frameBytes + args.temps wp 0 ≤ bl.cur.size) :
    ∃ (f₁ : Frame) (h₁ : Heap), CallRefPassed run bl shape env wp args f h f₁ h₁ := by
  -- the copies, which change only the temporaries
  obtain ⟨f₀, h₁, hr₀, hb₀, hout₁, htemps⟩ := rargsCopy_runs (run := run) wp H.lay H.base
    H.live H.sep args 0 0 f h H.bpOk H.envRel H.sl.rel F.good F.extOk
    (by omega)
  simp only [Nat.add_zero] at hr₀ hout₁ htemps
  have henv₁ : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo :=
    H.envRel.congr fun x hx => by
      have hv := Lay.vis_live H.base (by have := H.room; omega) H.lay H.live hx
      exact hout₁ x (hv.1.lt64 H.sep) (by unfold InR; omega)
  -- the words, which change only scratch slots below `FR`
  obtain ⟨f₁, hr₁, hb₁, -, hws⟩ := rargsWords_runs (run := run) wp H.lay H.base H.live
    H.sep (by have := H.room; omega) args shape.frameBytes 0 f₀ h₁ (fun i hi => hwp i (by simpa using hi))
    (by simpa using hq) (hb₀.trans H.bpOk) henv₁ (H.sl.rel.keep hr₀.keep) F.good F.extOk
  exact ⟨f₁, h₁, Runs.seq hr₀ hr₁, hb₁.trans hb₀, hout₁, henv₁, htemps, hws⟩

/-- `callRefArgs_pass` for a reference call of a callee `body`, whose word parameters are those
that `body.wordParam` marks. -/
theorem callRef_pass {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (F : CallRefArgFacts shape env body args) (hq : REXT + ps.length ≤ FR) :
    ∃ (f₁ : Frame) (h₁ : Heap), CallRefPassed run bl shape env body.wordParam args f h f₁ h₁ := by
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  exact callRefArgs_pass H F.toCallRefArgsOk body.wordParam (fun i hi => by
    simp only [Exp.wordParam, Bool.and_eq_true] at hi; exact hi.1.2) hq (by omega)

/-- Memory `h` represents a reference callee's parameters in the callee's block at `B` when it
represents the caller's variables and holds the temporaries from `bp + D` on. A word parameter is in
a frame slot, an owned parameter passed by address is its temporary, and a reference parameter is
its argument place. -/
theorem MEnvRel.rparams {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    {env : Env varTypes} {h : Heap} {bp n : Nat} (hl : Lay bp n varTypes locs S W)
    (henv : MEnvRel h bp env locs S) (wq : Nat → Bool) (B : Nat) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (o D j : Nat),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).wordTy = true) →
      args.Good locs S env → args.ExtOk S → args.TempsOk wq h bp S env D j →
      MEnvRel h B (args.denote env) (slotW (fun _ => true) (args.locs wq o j) j)
        (args.semS wq B S env o (bp + D) j)
  | _, _, .nil, _, _, _, _, _, _, _ => trivial
  | _, _, .own (t := t) _ as, o, D, j, hwq, hg, hx, hT => by
    have ih := MEnvRel.rparams hl henv wq B as (o + if wq j then t.size else 8)
      (D + if wq j then 0 else t.size) (j + 1)
      (fun i hi => hwq (i + 1) (by rw [← hi]; congr 1; omega)) hg.2 hx.2 hT.2
    simp only [RArgs.denote, RArgs.locs, RArgs.semS, slotW, ite_true, MEnvRel]
    refine ⟨?_, ?_, by first | exact ih | (rw [Nat.add_assoc bp D]; exact ih) | simpa only [Nat.add_assoc] using ih⟩
    · -- a word parameter is in a slot, an owned one passed by address is its temporary
      cases hq : wq j
      · intro _
        exact VarRel.of_exact (by simpa [hq] using hT.1 hq)
      · have hts := Ty.wordTy_slotTy (hwq 0 (by simpa using hq))
        simp only [List.getD_cons_zero] at hts
        simp [hq, Loc.toW, Loc.isSlot, hts]
    · cases wq j <;> simp [Loc.toW, PtrOk]
  | _, _, .shr (t := t) p as, o, D, j, hwq, hg, hx, hT
  | _, _, .mut (t := t) p as, o, D, j, hwq, hg, hx, hT => by
    -- a reference parameter is its argument place, and its address is in a slot
    have ih := MEnvRel.rparams hl henv wq B as (o + 8) D (j + 1)
      (fun i hi => hwq (i + 1) (by rw [← hi]; congr 1; omega)) hg.2 hx hT
    simp only [RArgs.denote, RArgs.locs, RArgs.semS, slotW, ite_true, MEnvRel]
    exact ⟨fun _ => p.arg_get' hl henv hg.1, by simp [Loc.toW, PtrOk], ih⟩

/-- A reference callee's parameter in a frame slot is an owned word parameter: a reference
parameter is passed as an address in a slot, and an owned parameter that is not a word as the
address of its temporary. -/
theorem _root_.Millipede.RArgs.slotW_wq {varTypes : List Ty} (wq wp : Nat → Bool) :
    ∀ {ps os : List Ty} (as : RArgs varTypes ps os) (o j i : Nat),
      ((slotW wp (as.locs wq o j) j).getD i default).isSlot = true → wq (j + i) = true
  | _, _, .nil, _, _, _, h => by simp [slotW, RArgs.locs] at h; exact absurd h (by decide)
  | _, _, .own _ as, o, j, i, h | _, _, .shr _ as, o, j, i, h
  | _, _, .mut _ as, o, j, i, h => by
    cases i with
    | zero =>
      simp only [slotW, RArgs.locs, List.getD_cons_zero, Nat.add_zero] at h ⊢
      revert h
      cases wp j <;> cases wq j <;> simp [Loc.toW]
    | succ i =>
      simp only [slotW, RArgs.locs, List.getD_cons_succ] at h
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact RArgs.slotW_wq wq wp as _ (j + 1) i h

/-- Proof-only evidence that a reference callee's body can start in the block state `bc`, whose
running block is the callee's own block. The callee is passed the arguments `args` of a caller
whose variables have the run-time facts `S` and the values `env`, the callee's parameters have the
values `env'`, and the caller's temporaries start at address `A`. A call site and the entry of a
function run from its own block both provide it. -/
structure RefCalleeAt (run : RunSetting) (bc : Blocks) {varTypes ps os : List Ty} {r : Ty}
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (S : List SI)
    (env : Env varTypes) (A : Nat) (env' : Env ps) (G : Frame) (h : Heap) (w : World)
    (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) : Prop where
  /-- the body can hand back its `&mut` parameters in place -/
  conf : body.Conf (callTl r args) = true
  /-- the body writes only its owned and `&mut` parameters -/
  restr : body.Restr args.modeW
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen
  /-- the body is safe from the parameters' values and this world -/
  safe : body.safeArgs run.oracle cs.sems env' w
  /-- the program has not halted -/
  notHalted : w.halted = false
  /-- the running block is the callee's own block -/
  size : bc.cur.size = (callRefFrame body args).data
  /-- the reachable blocks are apart and none wraps -/
  sep : bc.Sep
  /-- slot `BP` holds the callee's block's base -/
  bpOk : G BP = bc.cur.base
  /-- a reachable block covers the caller's temporaries -/
  tempsCov : bc.Covers A (A + args.temps body.wordParam 0)
  /-- the caller's temporaries are apart from the callee's block -/
  tempsOut : Disj bc.cur.base.toNat (callRefFrame body args).data A (args.temps body.wordParam 0)
  /-- the argument places lie outside the callee's block and the temporaries, and are apart -/
  refs : args.RefsOut bc bc.cur.base.toNat (callRefFrame body args).data A
    (args.temps body.wordParam 0) S env
  /-- memory represents the parameters -/
  envRel : MEnvRel h bc.cur.base.toNat env' (callRefFrame body args).paramLocs
    (args.semS body.wordParam bc.cur.base.toNat S env 0 A 0)
  /-- the frame slots represent the parameters -/
  frameRel : FEnvRel G env' (callRefFrame body args).paramLocs
    (args.semS body.wordParam bc.cur.base.toNat S env 0 A 0)
  /-- the body uses every slice view only through its elements -/
  vs : VS (args.semS body.wordParam bc.cur.base.toNat S env 0 A 0) (body.VSafe · (callTl r args))

/-- The frame of a reference callee whose block starts at `B`, passed the arguments `args` of a
caller whose variables have the run-time facts `S` and the values `env`, with the caller's
temporaries from `A` on. -/
abbrev refCalleeShape {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (S : List SI) (env : Env varTypes) (B A : Nat) : FrameShape :=
  { locations := (callRefFrame body args).paramLocs
    slotInfo := args.semS body.wordParam B S env 0 A 0
    writable := args.modeW
    frameBase := B
    frameBytes := (callRefFrame body args).paramBytes + r.size }

/-- A reference callee's body meets its hypotheses `MHyp` in its own block, with the result at
`paramBytes`, whenever the entry facts `RefCalleeAt` hold. The layout is `rargs_lay`'s and the
parameters' storage is live by `LiveS.rparamS`. -/
theorem refCalleeHyp {varTypes ps os : List Ty} {r : Ty} {body : Exp fnSigs ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {S : List SI} {env : Env varTypes} {A : Nat} {env' : Env ps}
    {G : Frame} {h : Heap} {w : World} {bc : Blocks} (E : RefCalleeAt run bc body args S env A env' G h w cs) :
    MHyp run bc body (callTl r args) (refCalleeShape body args S env bc.cur.base.toNat A)
      (callRefFrame body args).paramBytes env' G h w cs := by
  have hfr : 0 + args.frame body.wordParam 0 ≤ (callRefFrame body args).data := by
    first | omega | (simp only; omega)
  have hlay0 := rargs_lay E.tempsOut body.wordParam (fun _ => true) args 0 A 0 hfr (Nat.le_refl _)
    (by omega) E.refs
  have hlive : ∀ n', n' ≤ (callRefFrame body args).data → args.frame body.wordParam 0 ≤ n' →
      LiveS bc (bc.cur.base.toNat + n') ps (args.semS body.wordParam bc.cur.base.toNat S env 0 A 0) :=
    fun n' h1 _ => LiveS.rparamS rfl E.size E.tempsCov E.tempsOut body.wordParam h1 args 0 A 0
      (by omega) (Nat.le_refl _) (by omega) E.refs
  exact { conf := E.conf, tmOk := callTl_ok r args _, restr := E.restr, lawful := E.lawful,
          frozen := E.frozen, hole := HoleAv.none_of (semS_hole args 0 _ 0)
          lay := hlay0.mono (by simp only; omega)
          dn := by simp [Tl.dsz]
          away := by
            simp only [Tl.dsz]
            exact Lay.away (bl := bc) rfl (by first | omega | (simp only; omega))
              (by rw [E.size]; first | omega | (simp only; omega)) hlay0 (hlive _ hfr (by omega))
          base := rfl, sep := E.sep
          bpOk := by rw [E.bpOk]; simp only [UInt64.ofNat_toNat]
          envRel := E.envRel
          safe := E.safe
          notHalted := E.notHalted
          room := by simp only [E.size]; omega
          vs := E.vs
          sl := ⟨SlotsOk.slotW _ _ 0 (args.locs_base? _ 0 0), E.frameRel, fun i hi =>
            ⟨by have := RArgs.slotW_wq _ _ args 0 0 i hi
                simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this; exact this.2,
              by simp [Tl.vars]⟩⟩
          live := hlive _ (by first | omega | (simp only; omega))
            (by first | omega | (simp only; omega)) }

/-- After a reference call's argument code, the callee's body meets its hypotheses `MHyp` in the
block that the call pushes, in every block state with the caller's running and suspended blocks
whose live blocks are apart. The callee's frame `G` has the block's base in `BP` and the argument
words in its parameter slots, and its memory `h'` agrees with the caller's on the caller's live
blocks. The entry facts `RefCalleeAt` come from the caller's: the argument places by
`RArgs.refsOut_of`, the parameters' representation by `MEnvRel.rparams` and `FEnvRel.rparams`. -/
theorem callRef_calleeHyp {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁)
    (bl' : Blocks) (G : Frame) (h' : Heap) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep)
    (hG : G BP = (bl'.push (callRefFrame body args).data).cur.base)
    (hGp : ∀ i, i < (paramWords (fun _ => true) ps 0).length →
      G (FR + i) = ((paramWords (fun _ => true) ps 0).getD i (.imm 0)).eval f₁)
    (hh' : ∀ a, InLive bl' a → h' (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) :
    MHyp run (bl'.push (callRefFrame body args).data) body (callTl r args)
      (shape.refCallee args body.wordParam (fun _ => true) env
        (bl'.push (callRefFrame body args).data).cur.base.toNat (shape.frameBase + shape.frameBytes)
        ((callRefFrame body args).paramBytes + r.size))
      (callRefFrame body args).paramBytes (args.denote env) G h' w cs := by
  -- the caller's temporaries, in the caller's running block
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  have hbase' : bl'.cur.base.toNat = shape.frameBase := hbc ▸ H.base
  have hroom' : shape.frameBytes + args.temps body.wordParam 0 ≤ bl'.cur.size := by
    rw [hbc]; omega
  have htemp : bl'.Covers (shape.frameBase + shape.frameBytes)
      (shape.frameBase + shape.frameBytes + args.temps body.wordParam 0) :=
    ((Blocks.cov_cur hbase' hsep.of_push hroom').1).mono (by omega) (by omega)
  have HC : CallerAt bl' shape.frameBase shape.frameBytes varTypes
      shape.locations shape.slotInfo shape.writable env h₁ :=
    ⟨H.lay, pass.heapRep, H.live.congr hbc hbs hbln, by rw [hbase']; rw [hbc]; omega, hsep.of_push⟩
  have hT : TempsIn bl' (shape.frameBase + shape.frameBytes) (shape.frameBase + shape.frameBytes)
      (args.temps body.wordParam 0) := ⟨Nat.le_refl _, by rw [hbase']; omega, htemp⟩
  have hwq : ∀ i, body.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true := fun i hi => by
    simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at hi
    exact hi.1.2
  -- the caller's variables and the temporaries keep their bytes in `h'`
  have henv' : MEnvRel h' shape.frameBase env shape.locations shape.slotInfo :=
    pass.heapRep.congr fun x hx => hh' x ((Lay.vis_live H.base (by omega) H.lay H.live hx).1.congr hbc hbs hbln)
  have hT' := pass.temps.congr args shape.frameBytes 0 fun a h1 h2 =>
    hh' a (htemp.mono (show _ ≤ a by omega) (show a + 1 ≤ _ by omega))
  exact refCalleeHyp
    { conf := hCb, restr := H.restr.2.1, lawful := H.lawful.2.1, frozen := H.frozen.2.1
      safe := H.safe.2.2.1 _ _ H.safe.2.1, notHalted := H.notHalted
      size := by simp [Blocks.push], sep := hsep, bpOk := hG
      tempsCov := htemp.push _
      tempsOut := by
        have := Blocks.Covers.out_callee hsep htemp
        show Disj (bl'.calleeBase _).toNat _ _ _; unfold Disj; omega
      refs := RArgs.refsOut_of HC hT hsep args F.good F.extOk H.frozen.1 H.restr.1
      envRel := MEnvRel.rparams H.lay henv' body.wordParam _ args 0 shape.frameBytes 0 hwq F.good
        F.extOk hT'
      frameRel := FEnvRel.rparams body.wordParam (fun _ => true) _ f₁ G args 0
        (shape.frameBase + shape.frameBytes) 0 hwq pass.words hGp
      vs := fun i hi => by
        rcases semS_ext args _ _ 0 i F.good hi with ⟨m, hm⟩ | ⟨x, hxe, hv⟩
        · exact (F.views _ _ hm).1
        · have := H.vs x hxe
          simp only [Exp.VSafe, Bool.and_eq_true] at this
          rcases hv _ _ 0 this.1 with h' | h'
          · simpa using h'
          · simp only [Nat.zero_add, Bool.and_eq_true] at h'; exact h'.1 }


/-- A reference callee's code from its entry, in the block that the call pushes at `B`, runs its
body, which meets its hypotheses by `callRef_calleeHyp`. The entry frame `G` has `B` in `BP` and the
argument words in the parameter slots, and the entry memory agrees with the caller's on the
caller's live blocks. -/
theorem callRef_body_sim {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs) (ihb : MSoundAt run body cs)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁)
    (bl' : Blocks) (G : Frame) (h₀ : Heap) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep)
    (hG : G BP = (bl'.push (callRefFrame body args).data).cur.base)
    (hGp : ∀ i, i < (paramWords (fun _ => true) ps 0).length →
      G (FR + i) = ((paramWords (fun _ => true) ps 0).getD i (.imm 0)).eval f₁)
    (hh₀ : ∀ a, InLive bl' a → h₀ (UInt64.ofNat a) = h₁ (UInt64.ofNat a))
    (keep : Nat → Prop)
    (hkeep : ∀ a, keep a →
      Prot (bl'.push (callRefFrame body args).data).cur.base.toNat
        ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).data
        (callRefFrame body args).paramBytes ((callTl r args).dsz (.pair r (.tup os))) ps
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          0 (shape.frameBase + shape.frameBytes) 0) args.modeW a)
    (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
          (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets,
        K, G, h₀, w, cl, Blocks.any⟩ K
      (TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)))
      keep (body.exec run.oracle cs.sems run.costModel cs.costs (callTl r args).hb (args.denote env) w)
      (SProt (callRefFrame body args).paramLocs args.modeW) := by
  have hsz : (bl'.push (callRefFrame body args).data).cur.size = (callRefFrame body args).data := by
    simp [Blocks.push]
  have Hc := callRef_calleeHyp H hCb F pass bl' G h₀ hbc hbs hbln hsep hG hGp hh₀
  exact (ihb.app Hc K cl).weaken fun a ha => by rw [hsz]; exact hkeep a ha


/-- A reference call's callee starts with the call's operands in its frame slots from `FR` on: the
result pointer when the result has bytes, then the parameters' words and the pairs' words. -/
theorem callOpsR_frame (r : Ty) (ps : List Ty) (f : Frame) (i : Nat) :
    Frame.ofList ((callOpsR r ps).map (Operand.eval f)) (FR + i) =
      (((if resPtr r then [Operand.slot RRES] else ([] : List Operand)) ++
        (paramWords (fun _ => true) ps 0)).getD i (.imm 0)).eval f := by
  simp only [Frame.ofList, callOpsR, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  cases (((if resPtr r then [Operand.slot RRES] else []) ++
    (paramWords (fun _ => true) ps 0)))[i]? <;> rfl

/-- The lowering of a reference call: the call's tick, the argument code, then the call and the
continuation, with the result pointer set up first when the result goes through it, and the
returned words stored at the watermark when the result is returned as words. -/
theorem lowerM_callRefB {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (tm : Tl) (ρ : List Loc) (n d : Nat) :
    lowerM (fnSigs := fnSigs) (.callRefB name req body args k) tm ⟨ρ, n, d⟩ cs.targets =
      .seq (.tick (.callR args.depth args.refs args.ownWords))
        (.seq (rargsPass body.wordParam args ρ n)
        (if resPtr r then
          .seq (.bin .add RRES (.slot BP)
              (.imm (UInt64.ofNat (n + args.temps body.wordParam 0))))
            (.seq (.call name (max (callOpsR r ps).length
                  ((callRefFrame body args).firstFree + body.slotNeed))
                (.seq (.block BP) (sretBody ((callOpsR r ps).length - FR - 1)
                  ((callRefFrame body args).paramBytes - 8) (callRefFrame body args).paramBytes r.size
                  (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                      (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets)))
                [.slot RA] (callOpsR r ps) REXT (callRefFrame body args).data)
              (lowerM k tm.up ⟨.own (n + args.temps body.wordParam 0) :: ρ,
                n + args.temps body.wordParam 0 + r.size, d⟩ cs.targets))
        else if refWordRet r then
          .seq (.call name (max (callOpsR r ps).length
                ((callRefFrame body args).firstFree + body.slotNeed))
              (.seq (.block BP)
                (.seq (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                    (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets)
                  (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN)))
              (retSlots RX r.slotN) (callOpsR r ps) REXT (callRefFrame body args).data)
            (.seq (stSlots (scalarWidth r.size) (.slot BP) (n + args.temps body.wordParam 0)
                REXT r.slotN)
              (lowerM k tm.up ⟨.own (n + args.temps body.wordParam 0) :: ρ,
                n + args.temps body.wordParam 0 + r.size, d⟩ cs.targets))
        else
          .seq (.call name (max (callOpsR r ps).length
                ((callRefFrame body args).firstFree + body.slotNeed))
              (.seq (.block BP)
                (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
                    (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets))
              [] (callOpsR r ps) 0 (callRefFrame body args).data)
            (lowerM k tm.up ⟨.own (n + args.temps body.wordParam 0) :: ρ,
              n + args.temps body.wordParam 0, d⟩ cs.targets))) := (rfl)

/-- A byte that a reference call's caller keeps across the call, which is live, outside the caller's
free part and in the storage of no `&mut` argument, is protected in the callee. The callee writes only its block, the caller's temporaries and the `&mut`
argument places (`RArgs.inW_semS`). -/
theorem callRef_keep {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs) (bl' : Blocks)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (a : Nat) (hl : InLive bl' a)
    (ha : a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a)
    (hn : ¬ args.InMut shape.slotInfo env a) :
    Prot (bl'.push (callRefFrame body args).data).cur.base.toNat
        ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).data
        (callRefFrame body args).paramBytes ((callTl r args).dsz (.pair r (.tup os))) ps
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          0 (shape.frameBase + shape.frameBytes) 0) args.modeW a := by
  have ho : a < (bl'.calleeBase (callRefFrame body args).data).toNat ∨
      (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data ≤ a :=
    outside_callee hsep hl
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  have hfr : args.frame body.wordParam 0 + r.size ≤ (callRefFrame body args).data := by
    dsimp only; split <;> omega
  have hpb : (callRefFrame body args).paramBytes + r.size ≤ (callRefFrame body args).data := by
    dsimp only; omega
  have hdz : (callTl r args).dsz (.pair r (.tup os)) = r.size := rfl
  rw [hB, hdz]
  generalize (bl'.calleeBase (callRefFrame body args).data).toNat = Bn at ho ⊢
  refine ⟨by omega, fun e => by unfold InR at e; omega, fun e => ?_⟩
  rcases args.inW_semS 0 _ 0 e with e | e | e
  · unfold InR at e; omega
  · unfold InR at e; omega
  · exact hn e


/-- A tail mode that splits its value keeps its in-place components when it drops the bytes it
holds at the destination. -/
theorem TQ.split_zero {f0 : Nat} {cs : List (Nat × Nat × Nat)} {bp d : Nat} {locs : List Loc}
    {S : List SI} {t : Ty} {v : t.carrier} {f : Frame} {h : Heap}
    (hv : TQ (.split f0 cs) bp d locs S t v f h) : TQ (.split 0 cs) bp d locs S t v f h := by
  obtain ⟨bs, hr, -, hc⟩ := hv
  exact ⟨bs, hr, by simp [slice, rd], hc⟩

/-- After a reference call in a term `e` returns with memory `m₁`, the caller's memory represents
the write-backs of the handed-back values `outs` of the `&mut` arguments, when the bytes `TB` of
`outs` have each in-place component at its argument place (`RArgs.CompAt`), the write-back
conditions of slices and views hold, and `m₁` keeps every live byte of the caller outside its free
part and the `&mut` places. Each block state `bl'` that agrees with `bl` on its live blocks will
do. `writeBack_rel` applies. -/
theorem callRef_writeBack {varTypes ps os : List Ty} {t : Ty} {e : Exp fnSigs varTypes t}
    {args : RArgs varTypes ps os} {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes}
    {f : Frame} {h : Heap} {w : World} {bl : Blocks} {h₁ m₁ : Heap}
    (H : MHyp run bl e tm shape d env f h w cs) (hsepA : args.Sep) (hmw : args.mutW shape.writable)
    (hmo : args.mutOk [] = true) (F : CallRefArgsOk shape env args)
    (henv₁ : MEnvRel h₁ shape.frameBase env shape.locations shape.slotInfo)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : bl'.Sep) {outs : (Ty.tup os).carrier} (hbk : args.backOk env outs)
    (hvb : args.ViewBack shape.slotInfo env outs) {TB : List UInt8} (hTB : Data.reprBytes outs TB)
    (hcomp : args.CompAt shape.slotInfo env m₁ TB)
    (hm : ∀ a, InLive bl' a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
      ¬ args.InMut shape.slotInfo env a → m₁ (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) :
    MEnvRel m₁ shape.frameBase (args.writeBack env outs) shape.locations shape.slotInfo := by
  have HC : CallerAt bl' shape.frameBase shape.frameBytes varTypes shape.locations shape.slotInfo
      shape.writable env h₁ :=
    ⟨H.lay, henv₁, H.live.congr hbc hbs hbln, by rw [hbc, H.base]; have := H.room; omega, hsep⟩
  exact writeBack_rel HC (by rw [hbc]; exact H.base) m₁ args env h₁ _ _ [] henv₁
    F.good.mutGood F.extOk hsepA hmw hmo hbk hvb hTB hcomp
    (fun a hl ha hn => hm a hl (by rw [hbc] at ha; exact ha) hn)

/-- After a reference call's callee returns, the caller's memory represents the write-backs of the
`&mut` arguments, provided the callee left each in-place component of the handed-back tuple at its
argument place and kept every byte the caller keeps; the result's bytes may be anywhere. Each
in-place component is the storage of its argument place (`RArgs.compAt_of`), so `writeBack_rel`
applies. -/
theorem callRef_backM {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (Bn : Nat) {f₂ : Frame} {m₁ : Heap}
    (hv : TQ (.split 0 (args.comps r)) Bn (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
      (args.semS body.wordParam Bn shape.slotInfo env 0
        (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os))
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val f₂ m₁)
    (hm : ∀ a, InLive bl' a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
      ¬ args.InMut shape.slotInfo env a → m₁ (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) :
    MEnvRel m₁ shape.frameBase
        (args.writeBack env (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2)
        shape.locations shape.slotInfo := by
  have hroom := H.room
  simp only [Exp.ownData] at hroom
  -- the write-back conditions of the slice arguments, from the callee's hand-back condition
  have hbk : args.backOk env (body.denote run.oracle cs.sems (args.denote env) w).1.2 := by
    refine args.backOk_of env _ (Data.occs (body.denote run.oracle cs.sems (args.denote env) w).1.1) H.safe.1
      fun i hi len hF => ?_
    have := body.hbv_sound run.oracle cs.sems len i _ ((F.views _ _ hi).2 rfl) (args.denote env) w hF
    have e : Data.occs (body.denote run.oracle cs.sems (args.denote env) w).1 =
        Data.occs (body.denote run.oracle cs.sems (args.denote env) w).1.1 ++
          Data.occs (body.denote run.oracle cs.sems (args.denote env) w).1.2 := Data.occs_pair _ _
    rw [e] at this; exact this
  -- the views passed on whole come back with their occupancies, by the callee's exact hand-back
  have hvb : args.ViewBack shape.slotInfo env (body.denote run.oracle cs.sems (args.denote env) w).1.2 := by
    refine args.viewBack_of H.lay H.envRel _ F.extOk fun x hx => ?_
    have hvs := H.vs x hx
    simp only [Exp.VSafe, Bool.and_eq_true] at hvs
    refine args.wholeEq_of run.oracle cs.sems env x body w (fun j hj => ?_)
      (fun j hj => body.hbx_exact run.oracle cs.sems j _ hj _ w
        (body.safe_of_safeArgs run.oracle _ _ (H.safe.2.2.1 _ _ H.safe.2.1)))
    have := args.vsafe_mok 0 j hvs.1 hj
    simp only [Nat.zero_add, Bool.and_eq_true] at this; exact this.2
  rw [Exp.exec_val] at hv ⊢
  -- the tuple's bytes: each in-place component lies at its argument place
  obtain ⟨bs, hbr, -, hsc⟩ := hv
  obtain ⟨-, hv2⟩ := pair_repr _ bs hbr
  have hcomp := args.compAt_of (m := m₁) (wq := body.wordParam) (bp' := Bn)
    (SS := args.semS body.wordParam Bn shape.slotInfo env 0
      (shape.frameBase + shape.frameBytes) 0)
    bs 0 0 (shape.frameBase + shape.frameBytes)
    (fieldOff (Data.shape (r.carrier × (Ty.tup os).carrier)) 1) (fun i => by rw [Nat.zero_add])
    fun c hc => (CompAt.mem (by
      have := args.mutIdx_notSlot (wq := body.wordParam) (wp := fun _ => true) 0 0
        c.1 (List.of_mem_zip hc).1
      first | simpa [Loc.isSlot] using this.2 | simpa [Loc.isSlot, Option.isSome_eq_false_iff] using this.2)).1
      (hsc c hc)
  exact callRef_writeBack H H.frozen.1 H.restr.1 hmo F.toCallRefArgsOk pass.heapRep bl' hbc hbs hbln
    hsep.of_push hbk hvb hv2 hcomp hm

/-- After a reference call's callee returns, the caller's memory represents the write-backs of the
`&mut` arguments (`callRef_backM`) and the callee's destination holds the result, provided the
callee left the handed-back tuple in tail mode `callTl` and kept every byte the caller keeps. -/
theorem callRef_back {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (Bn : Nat) {f₂ : Frame} {m₁ : Heap}
    (hv : TQ (callTl r args) Bn (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
      (args.semS body.wordParam Bn shape.slotInfo env 0
        (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os))
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val f₂ m₁)
    (hm : ∀ a, InLive bl' a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
      ¬ args.InMut shape.slotInfo env a → m₁ (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) :
    MEnvRel m₁ shape.frameBase
        (args.writeBack env (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2)
        shape.locations shape.slotInfo ∧
      Data.reprBytes (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (rd m₁ (Bn + (callRefFrame body args).paramBytes) r.size) := by
  refine ⟨callRef_backM H hmo F pass bl' hbc hbs hbln hsep Bn hv.split_zero hm, ?_⟩
  rw [Exp.exec_val] at hv
  obtain ⟨bs, hbr, hs0, -⟩ := hv
  rw [Exp.exec_val, ← hs0]; exact (pair_repr _ bs hbr).1

/-- A reference call whose result has no bytes simulates `exec`. The argument code passes the
arguments, the callee runs in its own pushed block (`callRef_body_sim`) and keeps every byte the
caller keeps (`callRef_keep`), the caller's memory then represents the write-backs
(`callRef_back`), and the continuation runs with the result's empty variable at the watermark. -/
theorem callRef_sim_val {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hrp : resPtr r = false)
    (hwr : refWordRet r = false) (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c cs := by
  have hr0 : r.size = 0 := by
    simp only [resPtr, hwr, Bool.not_false, Bool.and_true, decide_eq_false_iff_not] at hrp; omega
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  -- the bytes the caller keeps across the call are in no `&mut` argument's place
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  generalize hBV : body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w = rb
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
        0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)))
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := SProt (callRefFrame body args).paramLocs args.modeW) (r₁ := rb)
    (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons rb.val.1 (args.writeBack env rb.val.2))
      rb.world)
    (c₂ := lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
      shape.locations, shape.frameBytes + args.temps body.wordParam 0, d⟩ cs.targets)
    (ret := []) (dst := 0)
    (fr := max (callOpsR r ps).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted (hun _ rfl)
    (fun bl' hbc hbs hbln hsep => by
      -- the callee's body, from the operands in its entry frame
      have hb := callRef_body_sim H ihb hCb F pass bl'
        ((Frame.ofList ((callOpsR r ps).map (Operand.eval f₁))).set BP
          (bl'.push (callRefFrame body args).data).cur.base)
        (bl'.enterHeap h₁ (callRefFrame body args).data) hbc hbs hbln hsep (Frame.set_same _ _ _)
        (fun i hi => by
          rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), callOpsR_frame]
          simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD])
        (fun a ha => enterHeap_live h₁ hsep ha)
        (fun a => InLive bl' a ∧
          (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
          ¬ args.InMut shape.slotInfo env a)
        (fun a ha => callRef_keep H bl' hsep a ha.1 ha.2.1 ha.2.2)
        (.ret [] 0 f₁ :: .seq (lowerM k tm.up ⟨.own (shape.frameBytes +
          args.temps body.wordParam 0) :: shape.locations,
          shape.frameBytes + args.temps body.wordParam 0, d⟩ cs.targets) :: kk)
        (c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel)
      rw [callTl_hb, hBV] at hb; exact hb)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh cs.halts)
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
        (offset := shape.frameBytes + args.temps body.wordParam 0)
        (by omega) (by omega) (pass.basePtr.trans H.bpOk) hwb
        ((H.sl.rel.keep pass.runs.keep).env_congr fun m hm' => RArgs.writeBack_get_ne m args env _ (by
          have := (H.sl.na _ hm').1; simp only [Exp.noAddr, Bool.and_eq_true] at this; exact this.1))
        (by
          have e : rd m₁ (shape.frameBase + (shape.frameBytes +
              args.temps body.wordParam 0)) r.size =
              rd m₁ ((bl'.push (callRefFrame body args).data).cur.base.toNat +
                (callRefFrame body args).paramBytes) r.size := by
            first | (rw [hr0]; rfl) | simp [hr0, rd]
          rw [e]; exact hv1) hsk hh) kk
        (c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel +
          (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).steps)
      have e : lowerM k tm.up ((shape.pushOwn r (shape.frameBytes +
            args.temps body.wordParam 0)).code d) cs.targets =
          lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
            shape.locations, shape.frameBytes + args.temps body.wordParam 0, d⟩ cs.targets := by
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

/-- A reference call's parameter words, which are scratch slots from `REXT`, do not read the
result pointer's slot `RRES`. -/
theorem rparamOps_eval (ps : List Ty) (f : Frame) (v : UInt64) (i : Nat) :
    ((paramWords (fun _ => true) ps 0).getD i (.imm 0)).eval (f.set RRES v) =
      ((paramWords (fun _ => true) ps 0).getD i (.imm 0)).eval f := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (paramWords (fun _ => true) ps 0)[i]? with
  | none => rfl
  | some o =>
    obtain ⟨j', -, rfl⟩ := paramWords_slot _ _ _ o (List.mem_of_getElem? hx)
    simp only [Option.getD_some, eval_slot]; exact Frame.set_ne _ _ (by simp only [REXT, RRES, RY]; omega)

/-- The code `sretBody` of a reference callee whose result goes through a result pointer, run in its
own block `bc` from a frame `F` with the pointer `P` in slot `FR`, ends with `P` in `RA` and the
result's bytes at `P`, and it keeps every byte `keep` marks. Its final memory differs from a memory
where the body's end condition holds only at `P`. The code saves `P` after the parameters, moves the
parameters' words down to `FR`, runs the body (`hbody`, which must keep the saved pointer as well),
then loads `P` back into `RA` and copies the result's bytes through it. The result range lies in a
reachable block apart from `bc`'s running block, and `keep` marks no byte of it or of the saved
pointer. -/
theorem sretBody_sim {varTypes ps os : List Ty} {r : Ty} {body : Exp fnSigs ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {S' : List SI} {keep pf : Nat → Prop} {bc : Blocks} {F : Frame}
    {h : Heap} {w : World} {K : List Kont} {cl P : Nat} {R : Out (Ty.pair r (.tup os)).carrier}
    (hrp : resPtr r = true) (hnh : w.halted = false)
    (hsz : bc.cur.size = (callRefFrame body args).data) (hsep : bc.Sep)
    (hFB : F BP = bc.cur.base) (hFP : F FR = UInt64.ofNat P)
    (hPcov : bc.Covers P (P + r.size))
    (hPapart : Disj bc.cur.base.toNat (callRefFrame body args).data P r.size)
    (hkeep : ∀ a, keep a → InLive bc a → ¬ InR P r.size a ∧
      ¬ InR (bc.cur.base.toNat + ((callRefFrame body args).paramBytes - 8)) 8 a)
    (hbody : MSimAt run bc
      ⟨lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
          (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets,
        .seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))
          (copyB (.slot BP) (callRefFrame body args).paramBytes (.slot RA) 0 r.size)) :: K,
        shiftFrame ((callOpsR r ps).length - FR - 1) F,
        wr h (bc.cur.base.toNat + ((callRefFrame body args).paramBytes - 8)) (natBytes 8 (UInt64.ofNat P).toNat),
        w, cl, Blocks.any⟩
      (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))
          (copyB (.slot BP) (callRefFrame body args).paramBytes (.slot RA) 0 r.size)) :: K)
      (TQ (callTl r args) bc.cur.base.toNat (callRefFrame body args).paramBytes
        (callRefFrame body args).paramLocs S' (.pair r (.tup os)))
      (fun a => keep a ∨ InR (bc.cur.base.toNat + ((callRefFrame body args).paramBytes - 8)) 8 a) R pf) :
    MSimAt run bc
      ⟨sretBody ((callOpsR r ps).length - FR - 1) ((callRefFrame body args).paramBytes - 8)
          (callRefFrame body args).paramBytes r.size
          (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
              (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets),
        K, F, h, w, cl, Blocks.any⟩ K
      (fun v f' m => (∃ (fq : Frame) (mq : Heap),
        TQ (callTl r args) bc.cur.base.toNat (callRefFrame body args).paramBytes
          (callRefFrame body args).paramLocs S' (.pair r (.tup os)) v fq mq ∧
        (∀ a, a < UInt64.size → ¬ InR P r.size a → m (UInt64.ofNat a) = mq (UInt64.ofNat a))) ∧
        Data.reprBytes v.1 (rd m P r.size) ∧ f' RA = UInt64.ofNat P ∧
        ∀ x, FR ≤ x → pf x → f' x = shiftFrame ((callOpsR r ps).length - FR - 1) F x)
      keep R (fun _ => False) := by
  -- the block's bounds, the result range's, and the saved pointer's place
  have hcb : bc.cur.base.toNat + bc.cur.size < 2 ^ 64 := hsep.2 _ bc.cur_mem_reach
  have hP64 : P + r.size < 2 ^ 64 := by
    obtain ⟨blk, hb, -, h2⟩ := hPcov; have := hsep.2 _ hb; omega
  have hpB : (callRefFrame body args).paramBytes = args.frame body.wordParam 0 + 8 := by simp [hrp]
  have hdata : (callRefFrame body args).data = (callRefFrame body args).paramBytes + r.size + body.ownData := rfl
  have hcovB : ∀ x y, bc.cur.base.toNat ≤ x → y ≤ bc.cur.base.toNat + (callRefFrame body args).data →
      bc.Covers x y := fun x y h1 h2 => Blocks.Covers.cur h1 (by rw [hsz]; omega)
  have hFB' : F BP = UInt64.ofNat bc.cur.base.toNat := by rw [hFB, UInt64.ofNat_toNat]
  generalize bc.cur.base.toNat = Bn at hcb hPapart hkeep hbody hcovB hFB' ⊢
  -- the saved pointer
  let h₂ := wr h (Bn + ((callRefFrame body args).paramBytes - 8)) (natBytes 8 (UInt64.ofNat P).toNat)
  have hst : Runs run bc
      (.store .w64 (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)) (.slot FR)) F h F h₂ :=
    Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
      (o := (callRefFrame body args).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
      (by show _ < 2 ^ 64; omega) hFB'))
      rfl (by simp only [eval_slot, hFB', hFP, ofNat_add_ofNat]; rw [store64_eq])
  have hshB : ∀ (n : Nat) (G : Frame), shiftFrame n G BP = G BP := fun n G => by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  refine MSimAt.runs hnh hst rfl (fun a ha hl => wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega)
    (hl.lt64 hsep) (by rw [natBytes_length]; have := (hkeep a ha hl).2; unfold InR at this; omega)) ?_
  refine MSimAt.reach hnh (shiftDown_reaches FR _ F h₂) (hshB _ _) (fun _ _ _ => rfl)
    (fun _ _ h => h.elim) ?_
  -- the body, then the epilogue
  refine MSimAt.seq_intro hnh ((MSimAt.bindKF hbody (fun _ => rfl) (fun a ha => ⟨Or.inl ha, ha⟩)
    (fun _ h => h.elim) ?_ (pf₂ := fun _ => False)
    (r₂ := (⟨R.val, R.world, 0⟩ : Out (Ty.pair r (.tup os)).carrier))).of_eq rfl rfl (by simp))
  intro fb mb hfb hpf hv hm hh
  -- the epilogue: load the saved pointer, copy the result through it
  have hfbB : fb BP = UInt64.ofNat Bn := hfb.trans ((hshB ((callOpsR r ps).length - FR - 1) F).trans hFB')
  have hptr : mb.load .w64 (fb BP + UInt64.ofNat ((callRefFrame body args).paramBytes - 8)) = UInt64.ofNat P := by
    rw [hfbB, ofNat_add_ofNat, load64_eq, rd_congr (h := h₂) fun i hi =>
      hm _ (Or.inr (by unfold InR; omega)) (hcovB _ _ (by omega) (by omega))]
    have := rd_wr h (Bn + ((callRefFrame body args).paramBytes - 8))
      (natBytes 8 (UInt64.ofNat P).toNat)
      (by rw [natBytes_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [natBytes_length] at this
    rw [this, decodeLE_natBytes8]
  obtain ⟨fe, hfe, hre⟩ := copyB_runs (run := run) (bl := bc)
    (.slot BP) (.slot RA) (by decide) (by decide) r.size (callRefFrame body args).paramBytes 0 Bn P
    (fb.set RA (mb.load .w64 (fb BP + UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))) mb
    (by simp only [eval_slot]; rw [Frame.set_ne _ _ (by decide)]; exact hfbB)
    (by simp only [eval_slot, Frame.set_same]; exact hptr)
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) (by unfold Disj at hPapart; omega)
    (hcovB _ _ (by omega) (by omega)) (by simpa using hPcov)
  refine MSimAt.done hh (Runs.seq (Runs.load _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
    (o := (callRefFrame body args).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) hfbB)) hre) rfl rfl ?_ ?_ ?_
  · rw [hfe BP (by decide), Frame.set_ne _ _ (by decide)]
  · refine ⟨⟨fb, mb, hv, fun a ha hn => wr_out (by rw [rd_length]; first | (show _ ≤ 2 ^ 64; omega) |
      (show _ < 2 ^ 64; omega)) ha (by rw [rd_length]; unfold InR at hn; omega)⟩, ?_,
      by rw [hfe RA (by decide), Frame.set_same, hptr], fun x hx hp => by
        rw [hfe x (by simp only [RT, FR] at hx ⊢; omega), Frame.set_ne _ _ (by simp only [RA, FR] at hx ⊢; omega)]
        exact hpf x hx hp⟩
    obtain ⟨bs, hbr, hs0, -⟩ := hv
    have := rd_wr mb (P + 0) (rd mb (Bn + (callRefFrame body args).paramBytes) r.size)
      (by simp only [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [rd_length] at this
    simp only [Nat.add_zero] at this ⊢; rw [this, ← hs0]
    exact (pair_repr _ bs hbr).1
  · intro a ha hl
    have := (hkeep a ha hl).1
    unfold InR at this
    exact wr_out (by rw [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
      (hl.lt64 hsep) (by rw [rd_length]; omega)

/-- The callee of a reference call whose result has bytes, which receives the result pointer `P` in
slot `FR`, simulates its body and copies the result through the pointer. Its body runs by
`callRef_body_sim` and the rest by `sretBody_sim`. At the end some memory `mq`, which differs from
the final memory only at `P`, holds the handed-back tuple in tail mode `callTl`, and the bytes at `P`
represent the result. Every byte the caller keeps is unchanged. -/
theorem callRef_sret_code {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs) (ihb : MSoundAt run body cs)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hrp : resPtr r = true)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (P : Nat)
    (hP : P = shape.frameBase + (shape.frameBytes + args.temps body.wordParam 0))
    (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨sretBody ((callOpsR r ps).length - FR - 1) ((callRefFrame body args).paramBytes - 8)
          (callRefFrame body args).paramBytes r.size
          (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
              (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets),
        K, (Frame.ofList ((callOpsR r ps).map (Operand.eval (f₁.set RRES (UInt64.ofNat P))))).set BP
          (bl'.push (callRefFrame body args).data).cur.base,
        bl'.enterHeap h₁ (callRefFrame body args).data, w, cl, Blocks.any⟩ K
      (fun v f' m => (∃ (fq : Frame) (mq : Heap),
        TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq mq ∧
        (∀ a, a < UInt64.size → ¬ InR P r.size a → m (UInt64.ofNat a) = mq (UInt64.ofNat a))) ∧
        Data.reprBytes v.1 (rd m P r.size) ∧ f' RA = UInt64.ofNat P)
      (fun a => InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w)
      (fun _ => False) := by
  -- the callee's block at `Bn`, apart from the caller's temporaries and result
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  have hbase' : bl'.cur.base.toNat = shape.frameBase := hbc ▸ H.base
  have hcov := Blocks.cov_cur hbase' hsep.of_push
    (show shape.frameBytes + (args.bytes + r.size) ≤ bl'.cur.size by rw [hbc]; omega)
  have hPcov : bl'.Covers P (P + r.size) := hcov.1.mono (by omega) (by omega)
  have hPapart := Blocks.Covers.out_callee hsep hPcov
  have hTemp := Blocks.Covers.out_callee hsep (show bl'.Covers (shape.frameBase + shape.frameBytes)
      (shape.frameBase + shape.frameBytes + args.temps body.wordParam 0) from hcov.1.mono (by omega) (by omega))
  have hB : (bl'.push (callRefFrame body args).data).cur.base.toNat =
      (bl'.calleeBase (callRefFrame body args).data).toNat := by simp [Blocks.push]
  have hcb : (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data < 2 ^ 64 :=
    hsep.2 _ List.mem_cons_self
  have hout' : ∀ a, InLive bl' a → a < (bl'.calleeBase (callRefFrame body args).data).toNat ∨
      (bl'.calleeBase (callRefFrame body args).data).toNat + (callRefFrame body args).data ≤ a :=
    fun a hl => outside_callee hsep hl
  have hpB : (callRefFrame body args).paramBytes = args.frame body.wordParam 0 + 8 := by
    simp [hrp]
  have hdata : (callRefFrame body args).data = (callRefFrame body args).paramBytes + r.size + body.ownData := rfl
  -- the entry frame, with the result pointer in slot `FR`
  let F0 := Frame.ofList ((callOpsR r ps).map (Operand.eval (f₁.set RRES (UInt64.ofNat P))))
  let F0' := F0.set BP (bl'.push (callRefFrame body args).data).cur.base
  have hF0'P : F0' FR = UInt64.ofNat P := by
    simp only [F0']; rw [Frame.set_ne _ _ (by decide)]
    have := callOpsR_frame r ps (f₁.set RRES (UInt64.ofNat P)) 0; simp only [Nat.add_zero] at this
    simp only [F0]; rw [this]; simp [hrp]
  -- the parameters' words after the callee moves them down
  have hlen : (callOpsR r ps).length - FR - 1 = (paramWords (fun _ => true) ps 0).length := by
    simp [callOpsR, hrp]
  have hGall : ∀ i, i < (paramWords (fun _ => true) ps 0).length →
      shiftFrame ((callOpsR r ps).length - FR - 1) F0' (FR + i) =
        ((paramWords (fun _ => true) ps 0).getD i (.imm 0)).eval f₁ := by
    intro i hi
    simp only [shiftFrame, hlen,
      show FR ≤ FR + i ∧ FR + i < FR + (paramWords (fun _ => true) ps 0).length
        by omega, and_self, ite_true]
    simp only [F0']; rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), show FR + i + 1 = FR + (i + 1) by omega]
    simp only [F0]; rw [callOpsR_frame]
    simp only [hrp, ite_true, List.singleton_append, List.getD_cons_succ]
    exact rparamOps_eval ps f₁ _ i
  have hshB : shiftFrame ((callOpsR r ps).length - FR - 1) F0' BP = F0' BP := by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  -- the callee's body, protecting what the caller keeps and the saved pointer
  have hbody := callRef_body_sim H ihb hCb F pass bl' (shiftFrame ((callOpsR r ps).length - FR - 1) F0')
    (wr (bl'.enterHeap h₁ (callRefFrame body args).data)
      ((bl'.push (callRefFrame body args).data).cur.base.toNat + ((callRefFrame body args).paramBytes - 8))
      (natBytes 8 (UInt64.ofNat P).toNat))
    hbc hbs hbln hsep (by rw [hshB]; exact Frame.set_same _ _ _) hGall
    (fun a ha => by
      have := hout' a ha
      rw [wr_out (by rw [natBytes_length, hB]; show _ ≤ 2 ^ 64; omega) (ha.lt64 hsep.of_push)
        (by rw [natBytes_length, hB]; omega)]
      exact enterHeap_live h₁ hsep ha)
    (fun a => (InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a) ∨
      InR ((bl'.push (callRefFrame body args).data).cur.base.toNat + ((callRefFrame body args).paramBytes - 8)) 8 a)
    (fun a ha => by
      rcases ha with ha | ha
      · exact callRef_keep H bl' hsep a ha.1 ha.2.1 ha.2.2
      have hdz : (callTl r args).dsz (.pair r (.tup os)) = r.size := rfl
      rw [hB] at ha ⊢; rw [hdz]
      unfold InR at ha
      refine ⟨by omega, fun e => by unfold InR at e; omega, fun e => ?_⟩
      rcases args.inW_semS 0 _ 0 e with e | e | e
      · unfold InR at e; omega
      · unfold InR at e; omega
      · have hl := (InW.live (H.live.congr hbc hbs hbln)
          (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)).1
        have := hout' a hl; omega)
    (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((callRefFrame body args).paramBytes - 8)))
      (copyB (.slot BP) (callRefFrame body args).paramBytes (.slot RA) 0 r.size)) :: K) cl
  rw [callTl_hb] at hbody
  refine MSimAt.post (sretBody_sim hrp H.notHalted (by simp [Blocks.push]) hsep (Frame.set_same _ _ _) hF0'P
    (hPcov.push _) (by rw [hB]; unfold Disj; omega) (fun a ha _ => ?_) hbody)
    fun _ _ hq _ => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have := hout' a ha.1
  have h2 := ha.2.1
  rw [hB]; unfold InR; omega

/-- The continuation of a reference call in a term `e`, under the binder of the call's result `v`
at the caller's watermark above `T` bytes of temporaries, simulates `exec` as `e`'s hypotheses ask.
It needs memory that represents the write-backs of the handed-back values `outs` and holds `v`
there, and a frame that keeps the caller's base and slots. -/
theorem callRef_cont {varTypes ps os : List Ty} {r u : Ty} {e : Exp fnSigs varTypes u}
    {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u} {tm : Tl} {shape : FrameShape}
    {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World} {bl : Blocks}
    (H : MHyp run bl e tm shape d env f h w cs) (A : ArmOk e k tm shape.writable)
    (ihk : MSoundAt run k cs) (hna : ∀ i, e.noAddr i = true → args.noAddr i = true) {T : Nat}
    (hroom : shape.frameBytes + T + r.size + k.ownData ≤ bl.cur.size)
    {outs : (Ty.tup os).carrier} {v : r.carrier} {F : Frame} {m : Heap} {w' : World}
    (hB : F BP = f BP) (hF : ∀ x, FR ≤ x → F x = f x)
    (hwb : MEnvRel m shape.frameBase (args.writeBack env outs) shape.locations shape.slotInfo)
    (hres : Data.reprBytes v (rd m (shape.frameBase + (shape.frameBytes + T)) r.size))
    (hsk : k.safeArgs run.oracle cs.sems (.cons v (args.writeBack env outs)) w') (hh : w'.halted = false)
    (kk : List Kont) (cl : Nat) :
    MSimAt run bl ⟨lowerM k tm.up ⟨.own (shape.frameBytes + T) :: shape.locations,
        shape.frameBytes + T + r.size, d⟩ cs.targets, kk, F, m, w', cl, Blocks.any⟩ kk
      (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
      (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v (args.writeBack env outs)) w')
      (SProt shape.locations shape.writable) :=
  .unpush (by omega) (by omega) (ihk.app (H.push A v (offset := shape.frameBytes + T)
    (by omega) hroom (hB.trans H.bpOk) hwb
    ((H.sl.rel.keep hF).env_congr fun m hm' => RArgs.writeBack_get_ne m args env _
      (hna _ (H.sl.na _ hm').1))
    hres hsk hh) kk cl)

/-- A reference call whose result has bytes simulates `exec`. The caller passes the arguments and the
address of the result's bytes at its watermark above the temporaries, the callee copies the result
there through the pointer (`callRef_sret_code`), the caller's memory represents the write-backs
(`callRef_backM`), and the continuation runs with the result's variable at those bytes. -/
theorem callRef_sim_sret {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hrp : resPtr r = true)
    (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c cs := by
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  -- the result pointer, to the bytes above the temporaries
  let P := shape.frameBase + (shape.frameBytes + args.temps body.wordParam 0)
  let f₃ := f₁.set RRES (UInt64.ofNat P)
  have hrun₃ : Runs run bl (.bin .add RRES (.slot BP)
      (.imm (UInt64.ofNat (shape.frameBytes + args.temps body.wordParam 0)))) f₁ h₁ f₃ h₁ :=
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
    (Q₁ := fun bl' v f' m => (∃ (fq : Frame) (mq : Heap),
      TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq mq ∧
      (∀ a, a < UInt64.size → ¬ InR P r.size a → m (UInt64.ofNat a) = mq (UInt64.ofNat a))) ∧
      Data.reprBytes v.1 (rd m P r.size) ∧ f' RA = UInt64.ofNat P)
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := fun _ => False)
    (r₁ := body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w)
    (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
      (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env
          (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world)
    (c₂ := lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
      shape.locations, shape.frameBytes + args.temps body.wordParam 0 + r.size, d⟩ cs.targets)
    (ret := [.slot RA]) (dst := REXT)
    (fr := max (callOpsR r ps).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted (hun _ rfl)
    (fun bl' hbc hbs hbln hsep => callRef_sret_code H ihb hCb F pass hrp bl' hbc hbs hbln hsep P rfl _ _)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh cs.halts)
    (fun bl' a _ _ _ _ hpa hl => ⟨⟨hl, (hprot a hpa).1, (hprot a hpa).2⟩, hpa⟩)
    (fun _ => (hwB _ (by simp)).trans hf₃B.symm)
    (fun _ x hx _ => (hwF _ (by simp) x hx).trans (hk₃ x hx).symm)
    (fun bl' f' m₁ hbc hbs hbln hsep hv hm hh => by
      -- the caller's memory after the call, then the continuation under the result's binder
      obtain ⟨⟨fq, mq, hq', hmq⟩, hres, -⟩ := hv
      have hP : ∀ a, (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
          ¬ InR P r.size a := fun a ha e => by unfold InR at e; simp only [P] at e; omega
      have hwb := callRef_backM H hmo F pass bl' hbc hbs hbln hsep _ hq'.split_zero fun a hl ha hn =>
        (hmq a (hl.lt64 hsep.of_push) (hP a ha)).symm.trans (hm a ⟨hl, ha, hn⟩ hl)
      have hwb' := hwb.congr fun x hx => by
        have hv := Lay.vis_live H.base (by omega) H.lay H.live hx
        exact hmq x (hv.1.lt64 H.sep) (hP x hv.2)
      have hsk := H.safe.2.2.2
      rw [← Exp.exec_val run.oracle run.costModel (hb := Hb.of !os.isEmpty),
        ← Exp.exec_world run.oracle run.costModel (hb := Hb.of !os.isEmpty)] at hsk
      have hlen : ([Operand.slot RA].map (Operand.eval f')).length ≤ 1 := by simp
      exact callRef_cont H H.callRefK ihk
        (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1) (by omega)
        (hwB _ hlen) (hwF _ hlen) hwb' hres hsk hh kk _)
  unfold MSimFrom
  rw [FrameShape.code, lowerM_callRefB, ite_eq_left_of_eq_true _ _ (by simp [hrp])]
  refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr
    (fun x hx hl => pass.outside x (hl.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
    (MSimAt.runs H.notHalted hrun₃ (by rw [hf₃ _ (by decide)]) (fun _ _ _ => rfl) hcall))).of_eq ?_ ?_ ?_
  · simp [Exp.exec, Tl.hb_up]
  · simp [Exp.exec, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up]; omega

/-- A reference callee whose result is one or two words returns the result's words in the scratch
slots from `RX`. Its body, run in its own block `bc` in the tail mode `callTl`, leaves the result's
bytes at `paramBytes`, and the load that follows puts their words in the slots. The memory and the
protected bytes are as the body leaves them. -/
theorem refWord_load {varTypes ps os : List Ty} {r : Ty} {body : Exp fnSigs ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {S' : List SI} {keep pf : Nat → Prop} {bc : Blocks} {G : Frame}
    {h : Heap} {w : World} {K : List Kont} {cl : Nat} {R : Out (Ty.pair r (.tup os)).carrier}
    (hwr : refWordRet r = true) (hnh : w.halted = false)
    (hsz : bc.cur.size = (callRefFrame body args).data) (hsep : bc.Sep) (hG : G BP = bc.cur.base)
    (hbody : MSimAt run bc
      ⟨lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
          (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets,
        .seq (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN) :: K,
        G, h, w, cl, Blocks.any⟩
      (.seq (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN) :: K)
      (TQ (callTl r args) bc.cur.base.toNat (callRefFrame body args).paramBytes
        (callRefFrame body args).paramLocs S' (.pair r (.tup os))) keep R pf) :
    MSimAt run bc
      ⟨.seq (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
            (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets)
          (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN),
        K, G, h, w, cl, Blocks.any⟩ K
      (fun v f' m => (∃ fq : Frame,
        TQ (callTl r args) bc.cur.base.toNat (callRefFrame body args).paramBytes
          (callRefFrame body args).paramLocs S' (.pair r (.tup os)) v fq m) ∧ WordsRel r v.1 f' RX)
      keep R pf := by
  have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1
  have hcb : bc.cur.base.toNat + bc.cur.size < 2 ^ 64 := hsep.2 _ bc.cur_mem_reach
  have hdata : (callRefFrame body args).data = (callRefFrame body args).paramBytes + r.size + body.ownData := rfl
  -- the body, then the load
  refine MSimAt.seq_intro hnh ((MSimAt.bindK hbody (fun _ => rfl) (fun a ha => ⟨ha, ha⟩) ?_
    (pf₂ := pf)
    (r₂ := (⟨R.val, R.world, 0⟩ : Out (Ty.pair r (.tup os)).carrier)) (fun _ h => ⟨h, h⟩)).of_eq rfl rfl
      (by simp))
  intro fb mb hfb hv _ hh
  -- the result's bytes, loaded into the slots from `RX`
  have hfbB : fb BP = UInt64.ofNat bc.cur.base.toNat := by rw [hfb, UInt64.ofNat_toNat]; exact hG
  have hres : Data.reprBytes R.val.1 (rd mb (bc.cur.base.toNat + (callRefFrame body args).paramBytes) r.size) := by
    obtain ⟨bs, hbr, hs0, -⟩ := hv
    exact hs0 ▸ (pair_repr _ bs hbr).1
  obtain ⟨f', hld, hout, hW⟩ := ldSlots_words (run := run) (bl := bc) (K := RX) hts hfbB (by decide) hres
    (Blocks.Covers.cur (by omega) (by rw [hsz]; omega)) (by show _ ≤ 2 ^ 64; omega)
  exact MSimAt.reaches_done hh hld rfl rfl (hout BP (Or.inl (by decide))) ⟨⟨fb, hv⟩, hW⟩
    (fun _ _ _ => rfl) fun x hx _ => hout x (Or.inr (by
      have := hwr; simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [RX, FR] at hx ⊢; omega))

/-- The callee of a reference call whose result is returned as words runs its body and then holds
the result in the scratch slots from `RX`. It starts with the parameters' words in its slots from
`FR`, runs `callRef_body_sim`, which leaves the result at `paramBytes` in its block, and loads the
result's words from there. At the end the memory holds the handed-back tuple in tail mode
`callTl`, and every byte the caller keeps is unchanged. -/
theorem callRef_word_code {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs) (ihb : MSoundAt run body cs)
    (hCb : body.Conf (callTl r args) = true) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hwr : refWordRet r = true)
    (bl' : Blocks) (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep) (K : List Kont) (cl : Nat) :
    MSimAt run (bl'.push (callRefFrame body args).data)
      ⟨.seq (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
            (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets)
          (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN),
        K, (Frame.ofList ((callOpsR r ps).map (Operand.eval f₁))).set BP
          (bl'.push (callRefFrame body args).data).cur.base,
        bl'.enterHeap h₁ (callRefFrame body args).data, w, cl, Blocks.any⟩ K
      (fun v f' m => (∃ fq : Frame,
        TQ (callTl r args) (bl'.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
        WordsRel r v.1 f' RX)
      (fun a => InLive bl' a ∧
        (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w)
      (fun _ => False) := by
  have hrp : resPtr r = false := by simp [resPtr, hwr]
  -- the callee's body, from the operands in its entry frame
  have hbody := callRef_body_sim H ihb hCb F pass bl'
    ((Frame.ofList ((callOpsR r ps).map (Operand.eval f₁))).set BP
      (bl'.push (callRefFrame body args).data).cur.base)
    (bl'.enterHeap h₁ (callRefFrame body args).data) hbc hbs hbln hsep (Frame.set_same _ _ _)
    (fun i hi => by
      rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), callOpsR_frame]
      simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD])
    (fun a ha => enterHeap_live h₁ hsep ha)
    (fun a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (fun a ha => callRef_keep H bl' hsep a ha.1 ha.2.1 ha.2.2)
    (.seq (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN) :: K) cl
  rw [callTl_hb] at hbody
  exact (refWord_load hwr H.notHalted (by simp [Blocks.push]) hsep (Frame.set_same _ _ _) hbody).weaken
    fun _ h => h

/-- The Flat callee of a reference call whose result is one or two words: its name, the frame
slots it needs, its code, which runs its body and loads the result into the scratch slots from
`RX`, and its return operands. A call site's `call` statement carries it. -/
def refCalleeOf {varTypes ps os : List Ty} {r : Ty} (name : String) (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) : Callee :=
  ⟨name, max (callOpsR r ps).length ((callRefFrame body args).firstFree + body.slotNeed),
    .seq (.block BP) (.seq (lowerM body (callTl r args) ⟨(callRefFrame body args).paramLocs,
        (callRefFrame body args).paramBytes + r.size, (callRefFrame body args).paramBytes⟩ cs.targets)
      (ldSlots (scalarWidth r.size) RX (.slot BP) (callRefFrame body args).paramBytes r.slotN)),
    retSlots RX r.slotN⟩

/-- The caller's half of a reference call in a term `e` whose result `v` comes back as words in the
scratch slots from `REXT`: the caller stores the words at its watermark above `T` bytes of
temporaries, and the continuation runs with the result's variable at those bytes
(`callRef_cont`). Memory must represent the write-backs of the handed-back values `outs`, and the
frame must keep the caller's base and slots. -/
theorem callRef_word_cont {varTypes ps os : List Ty} {r u : Ty} {e : Exp fnSigs varTypes u}
    {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u} {tm : Tl} {shape : FrameShape}
    {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World} {bl : Blocks}
    (H : MHyp run bl e tm shape d env f h w cs) (A : ArmOk e k tm shape.writable)
    (ihk : MSoundAt run k cs) (hna : ∀ i, e.noAddr i = true → args.noAddr i = true)
    (hts : r.slotTy = true) {T : Nat} (hroom : shape.frameBytes + T + r.size + k.ownData ≤ bl.cur.size)
    {outs : (Ty.tup os).carrier} {v : r.carrier} {F : Frame} {m₁ : Heap} {w' : World}
    (hB : F BP = f BP) (hF : ∀ x, FR ≤ x → F x = f x)
    (hwb : MEnvRel m₁ shape.frameBase (args.writeBack env outs) shape.locations shape.slotInfo)
    (hWR : WordsRel r v F REXT)
    (hsk : k.safeArgs run.oracle cs.sems (.cons v (args.writeBack env outs)) w') (hh : w'.halted = false)
    (kk : List Kont) (cl : Nat) :
    MSimAt run bl ⟨.seq (stSlots (scalarWidth r.size) (.slot BP) (shape.frameBytes + T) REXT r.slotN)
        (lowerM k tm.up ⟨.own (shape.frameBytes + T) :: shape.locations,
          shape.frameBytes + T + r.size, d⟩ cs.targets), kk, F, m₁, w', cl, Blocks.any⟩ kk
      (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
      (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons v (args.writeBack env outs)) w')
      (SProt shape.locations shape.writable) := by
  have hfit := H.sep.2 bl.cur List.mem_cons_self
  have hbase := H.base
  -- the store of the words at `P`, above the caller's frame
  let P := shape.frameBase + (shape.frameBytes + T)
  obtain ⟨B, hBl, hBr, hrun⟩ := stSlots_words (run := run) (bl := bl) (o := shape.frameBytes + T) hts
    (hB.trans H.bpOk) hWR (Blocks.Covers.cur (by omega) (by omega)) (by show _ ≤ 2 ^ 64; omega)
  have hP : ∀ a, (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) →
      a < UInt64.size → wr m₁ P B (UInt64.ofNat a) = m₁ (UInt64.ofNat a) := fun a ha hl =>
    wr_out (by rw [hBl]; show _ ≤ 2 ^ 64; omega) hl (by rw [hBl]; simp only [P]; omega)
  have hwb' := hwb.congr fun x hx => by
    have hv := Lay.vis_live H.base (by have := H.room; omega) H.lay H.live hx
    exact hP x hv.2 (hv.1.lt64 H.sep)
  have hres : Data.reprBytes v (rd (wr m₁ P B) P r.size) := by
    rw [← hBl, rd_wr _ _ _ (by rw [hBl]; show _ ≤ 2 ^ 64; omega)]; exact hBr
  exact MSimAt.runs hh hrun rfl (fun x hx hl => hP x hx.1 (hl.lt64 H.sep))
    (callRef_cont H A ihk hna hroom hB hF hwb' hres hsk hh kk cl)

/-- The caller's half of a reference call of a callee `body` whose result is returned as words:
after the callee returns the result's words from its scratch slots from `RX`, with memory `m₁`
that keeps the caller's live bytes outside the `&mut` arguments' places and holds the handed-back
components in place, the caller's memory represents the write-backs (`callRef_backM`) and
`callRef_word_cont` runs the continuation. The callee may have run as code (`callRef_sim_word`) or
by a hook. -/
theorem callRef_word_contB {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (ihk : MSoundAt run k cs) (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hwr : refWordRet r = true)
    (kk : List Kont) (cl : Nat) (bl' : Blocks) (f' : Frame) (m₁ : Heap)
    (hbc : bl'.cur = bl.cur) (hbs : bl'.saved = bl.saved) (hbln : bl'.lent = bl.lent)
    (hsep : (bl'.push (callRefFrame body args).data).Sep)
    (hv : (∃ fq : Frame,
      TQ (.split 0 (args.comps r)) (bl'.push (callRefFrame body args).data).cur.base.toNat
        (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
        (args.semS body.wordParam (bl'.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
          0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os))
        (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val fq m₁) ∧
      WordsRel r (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1 f' RX)
    (hm : ∀ a, (InLive bl' a ∧ (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a) → InLive bl' a → m₁ (UInt64.ofNat a) = h₁ (UInt64.ofNat a))
    (hh : (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world.halted = false) :
    MSimAt run bl ⟨.seq (stSlots (scalarWidth r.size) (.slot BP)
        (shape.frameBytes + args.temps body.wordParam 0) REXT r.slotN)
      (lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
        shape.locations, shape.frameBytes + args.temps body.wordParam 0 + r.size, d⟩ cs.targets), kk,
      f₁.writes REXT ((retSlots RX r.slotN).map (Operand.eval f')), m₁,
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world, cl,
      Blocks.any⟩ kk
      (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
      (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (args.writeBack env
            (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
        (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world)
      (SProt shape.locations shape.writable) := by
  have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1
  have hw2 : r.slotN ≤ 2 := by
    simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.2
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  -- the caller's frame after the return: only the scratch slots from `REXT` are written
  have hlen : ((retSlots RX r.slotN).map (Operand.eval f')).length ≤ 2 := by
    rw [(retSlots_eval f' _ _).1]; exact hw2
  -- the caller's memory after the call, which represents the write-backs
  obtain ⟨⟨fq, hq'⟩, hW⟩ := hv
  have hwb := callRef_backM H hmo F pass bl' hbc hbs hbln hsep _ hq'
    fun a hl ha hn => hm a ⟨hl, ha, hn⟩ hl
  -- the returned words, in the caller's slots from `REXT`
  have hWR : WordsRel r
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
      (f₁.writes REXT ((retSlots RX r.slotN).map (Operand.eval f'))) REXT := by
    obtain ⟨B, hB, hWd⟩ := hW
    refine ⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩
    rw [Frame.writes_at _ _ _ _ (by rw [(retSlots_eval f' _ _).1]; exact hj),
      (retSlots_eval f' _ _).2 j hj]
    exact wordsAt_iff.1 hWd j hj
  have hsk := H.safe.2.2.2
  rw [← Exp.exec_val run.oracle run.costModel (hb := Hb.of !os.isEmpty),
    ← Exp.exec_world run.oracle run.costModel (hb := Hb.of !os.isEmpty)] at hsk
  exact callRef_word_cont H H.callRefK ihk
    (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1) hts (by omega)
    ((Frame.writes_out _ _ _ _ (by simp only [REXT, BP]; omega)).trans pass.basePtr)
    (fun x hx => (Frame.writes_out _ _ _ _ (by simp only [REXT, FR] at hx ⊢; omega)).trans
      (pass.runs.keep x hx)) hwb hWR hsk hh kk cl

/-- A reference call whose result is returned as words simulates `exec`. The callee returns the
result's words from its scratch slots (`callRef_word_code`) into the caller's scratch slots from
`REXT`, the caller's memory represents the write-backs (`callRef_backM`), the caller stores the
words at its watermark above the temporaries, and the continuation runs with the result's
variable at those bytes. -/
theorem callRef_sim_word {varTypes ps os : List Ty} {r u : Ty} {name : String} {req : Env ps → Prop}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {k : Exp fnSigs (r :: varTypes) u}
    {tm : Tl} {shape : FrameShape} {d : Nat} {env : Env varTypes} {f : Frame} {h : Heap} {w : World}
    {bl : Blocks} {f₁ : Frame} {h₁ : Heap}
    (H : MHyp run bl (.callRefB name req body args k) tm shape d env f h w cs)
    (hmo : args.mutOk [] = true) (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs)
    (hnh : run.callHook (refCalleeOf name body args cs) = none)
    (F : CallRefArgFacts shape env body args)
    (pass : CallRefPassed run bl shape env body.wordParam args f h f₁ h₁) (hwr : refWordRet r = true)
    (kk : List Kont) (c : Nat) :
    MSimFrom run bl (.callRefB name req body args k) tm shape d env kk f h w c cs := by
  have hrp : resPtr r = false := by simp [resPtr, hwr]
  have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hwr; exact hwr.1
  have hw2 : r.slotN ≤ 2 := by
    simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.2
  have hroom := H.room
  have hfit := H.sep.2 bl.cur List.mem_cons_self
  have hbase := H.base
  have htb := args.temps_le_bytes body.wordParam 0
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
  let P := shape.frameBase + (shape.frameBytes + args.temps body.wordParam 0)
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
          0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
      WordsRel r v.1 f' RX)
    (prot₁ := fun bl' a => InLive bl' a ∧
      (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a)
    (pf₁ := fun _ => False)
    (r₁ := body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w)
    (r₂ := k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
      (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
        (args.writeBack env
          (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
      (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world)
    (c₂ := .seq (stSlots (scalarWidth r.size) (.slot BP)
        (shape.frameBytes + args.temps body.wordParam 0) REXT r.slotN)
      (lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
        shape.locations, shape.frameBytes + args.temps body.wordParam 0 + r.size, d⟩ cs.targets))
    (ret := retSlots RX r.slotN) (dst := REXT)
    (fr := max (callOpsR r ps).length ((callRefFrame body args).firstFree + body.slotNeed))
    H.notHalted hnh
    (fun bl' hbc hbs hbln hsep => callRef_word_code H ihb hCb F pass hwr bl' hbc hbs hbln hsep _ _)
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh cs.halts)
    (fun bl' a _ _ _ _ hpa hl => ⟨⟨hl, (hprot a hpa).1, (hprot a hpa).2⟩, hpa⟩)
    (fun f' => (hwB _ (hlen f')).trans pass.basePtr.symm)
    (fun f' x hx _ => (hwF _ (hlen f') x hx).trans (pass.runs.keep x hx).symm)
    (fun bl' f' m₁ hbc hbs hbln hsep hv hm hh =>
      callRef_word_contB H hmo ihk F pass hwr kk _ bl' f' m₁ hbc hbs hbln hsep
        ⟨let ⟨fq, hq⟩ := hv.1; ⟨fq, hq.split_zero⟩, hv.2⟩ hm hh)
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
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (hm : args.memOk = true) (hmo : args.mutOk [] = true) (hvw : args.viewsOk body = true)
    (hCb : body.Conf (callTl r args) = true)
    (ihb : MSoundAt run body cs) (ihk : MSoundAt run k cs)
    (hun : ∀ c : Callee, c.name = name → run.callHook c = none)
    (hw6 : ps.length + (if resPtr r then 1 else 0) ≤ ABIW) :
    MSoundAt run (.callRefB name req body args k) cs := by
  intro tm shape d env kk f h w c bl H
  have hq : REXT + ps.length ≤ FR := by simp only [REXT, FR, ABIW] at hw6 ⊢; split at hw6 <;> omega
  have F := CallRefArgFacts.of H hm hvw
  obtain ⟨f₁, h₁, pass⟩ := callRef_pass H F hq
  cases hrp : resPtr r
  · cases hwr : refWordRet r
    · exact callRef_sim_val H hmo hCb ihb ihk hun F pass hrp hwr kk c
    · exact callRef_sim_word H hmo hCb ihb ihk (hun _ rfl) F pass hwr kk c
  · exact callRef_sim_sret H hmo hCb ihb ihk hun F pass hrp kk c

end

end Millipede.Flat

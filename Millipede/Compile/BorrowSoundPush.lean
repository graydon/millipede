module

public import Millipede.Compile.BorrowSoundSteps

/-!
# Reference-free operations and constructions keep the invariant

Operations that produce values without references keep the invariant via `Ghost.Inv.pushRefFree`:
`keeps_bin`, `keeps_checked`, `keeps_un`, and `keeps_len` cover scalar operations and length
queries, and `keeps_mk` and `keeps_ctor` cover aggregate and enum constructions, using
`shapeOk_atom` to establish that every component atom of a reference-free type holds no reference.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Operations on scalars -/

/-- A term whose run is its own visit, that finishes with a value without references in the
ticked state, whose borrow check gives no places and whose type check gives a type without
references, keeps the invariant. -/
public theorem keeps_of_refFree_value {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval :
      ∀ g st out,
        CVisit.good ⟨⟨e, st⟩, g⟩ = true →
          e.eval ctx st = some out →
          out.state = st.tick ∧ ∃ v, out.signal = .normal v ∧ refFree v = true)
    (hborrow : ∀ c loans live t, borrowExp c loans live e = .ok t → t = [])
    (htype : ∀ c t, Check.typeOf c e = .ok t → ∃ ty, t = some ty ∧ Lower.Ty.holdsRef ty = false) :
    Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], fun out hout => ?_⟩
  obtain ⟨hst, hnorm⟩ := heval g st out hgood hout
  obtain ⟨v, hsig, hv⟩ := hnorm
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  obtain ⟨t, ht⟩ := isSome_toOption hgood.1.2
  obtain ⟨_, hbt⟩ := isSome_toOption hgood.2
  cases hborrow g.borrowCtx g.loans g.liveAfter _ hbt
  obtain ⟨ty, rfl, hfree⟩ := htype _ _ ht
  have hpush :=
    (Ghost.inv_iff.mp hgood.1.1 : g.Inv _ st.tick).pushRefFree (p := ⟨ty, .local, [], v⟩) (live' :=
      g.liveAfter ++ [g.ctx.vars.length])
      ⟨hv, hfree, fun x hx hlt =>
        List.mem_append_left _ ((List.mem_append.mp hx).resolve_right (by grind))⟩
  simpa [Ghost.post, hsig, ht, hbt, hst, Ghost.pushVar] using Ghost.inv_iff.mpr hpush

/-- A monadic bind ending in `pure []` succeeds only with the empty target list. -/
private theorem bind_nil {α : Type} {x : Except String α} {t : List Target}
    (h : (x >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;> cases h
  rfl

/-- Two monadic binds ending in `pure []` succeed only with the empty target list. -/
private theorem bind2_nil {α β : Type} {x : Except String α} {y : Except String β} {t : List Target}
    (h : (x >>= fun _ => y >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;>
    first
    | cases h
    | exact bind_nil h

/-- Binary, checked and unary operations give values without references. -/
public theorem refFree_of_apply {v : Val} :
    (∀ w op ty a b, BinOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a b, CheckedOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a, UnOp.apply w op ty a = some v → refFree v = true) := by
  refine ⟨fun w op ty a b h => ?_, fun w op ty a b h => ?_, fun w op ty a h => ?_⟩
  · have hr : ∀ {c n} {ty : Scalar}, ty.result c n = some v → refFree v = true := by
      intro c n ty h'
      unfold Scalar.result at h'
      split at h' <;> cases h'
      rfl
    simp only [BinOp.apply] at h
    split at h <;> cases op <;>
      first
      | exact hr h
      | cases h <;> rfl
  · simp only [CheckedOp.apply] at h
    split at h <;>
      first
      | cases h
      | (cases op <;> cases h <;> split <;> rfl)
  · cases op <;> simp only [UnOp.apply] at h <;> (try cases ty) <;> (try split at h) <;> cases h <;>
      rfl

/-- `pure a = .ok b` forces `b = a`. -/
public theorem pure_eq_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : b = a :=
  (Except.ok.inj h).symm

/-- Binary scalar operations keep the invariant. -/
public theorem keeps_bin (ctx : Ctx) (op : BinOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.bin op ty l r) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun _g _st _out _good h => by
      simp only [Exp.eval] at h
      split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.1 ctx.width op ty _ _ hv⟩)
    (fun _c _loans _live _t => bind2_nil)
    (fun _c _t h => by
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨t, ht, hp⟩ := bind_eq_ok h
      cases hp
      exact
        ⟨t, rfl, by
          cases op <;> simp only [Check.binTy] at ht <;> (try split at ht) <;> cases ht <;> rfl⟩)

/-- Checked arithmetic operations keep the invariant. -/
public theorem keeps_checked (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.checked op ty l r) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun _g _st _out _good h => by
      simp only [Exp.eval] at h
      split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.2.1 ctx.width op ty _ _ hv⟩)
    (fun _c _loans _live _t => bind2_nil)
    (fun _c _t h => by
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> cases h
      exact ⟨_, rfl, rfl⟩)

/-- Unary scalar operations keep the invariant. -/
public theorem keeps_un (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) :
    Keeps ctx (.un op ty a) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun _g _st _out _good h => by
      simp only [Exp.eval] at h
      split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.2.2 ctx.width op ty _ hv⟩)
    (fun _c _loans _live _t => bind_nil)
    (fun _c _t h => by
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨t, ht, hp⟩ := bind_eq_ok h
      cases hp
      refine ⟨t, rfl, ?_⟩
      simp only [Check.unTy] at ht
      (repeat' split at ht) <;> cases ht <;> rfl)

/-- Length queries keep the invariant. -/
public theorem keeps_len (ctx : Ctx) (p : Place) : Keeps ctx (.len p) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun _g _st _out _good h => by
      simp only [Exp.eval] at h
      (repeat' split at h) <;> cases h <;> exact ⟨rfl, _, rfl, rfl⟩)
    (fun _c _loans _live _t => bind_nil)
    (fun _c _t h => by
      obtain ⟨ty, _, h⟩ := bind_eq_ok h
      cases ty <;>
        simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h <;>
        (try split at h) <;>
        cases h <;>
        exact ⟨_, rfl, rfl⟩)

/-! ## Constructions -/

/-- Every element in the output of `args.mapM f` comes from some atom in `args`. -/
public theorem mem_of_mapM {f : Atom → Option Val} :
    ∀ {args : List Atom} {vs : List Val}, args.mapM f = some vs → ∀ v ∈ vs, ∃ a ∈ args, f a = some v
  | args, vs, h, v, hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨a, ha, hfa⟩ := mapM_option_getElem? h (List.getElem?_eq_getElem hi)
    exact ⟨a, List.mem_of_getElem? ha, hfa⟩

/-- A list whose elements each point below `lvl` satisfies `allPointBelow lvl`. -/
private theorem allPointBelow_of_forall {lvl : Nat} :
    ∀ {vs : List Val}, (∀ v ∈ vs, pointsBelow lvl v = true) → allPointBelow lvl vs = true
  | [], _ => rfl
  | _ :: _, h => by simp_all [allPointBelow, allPointBelow_of_forall]

/-- Inputs for proving an evaluated atom has the shape of its static type. This is data. -/
public structure AtomShapeSite where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- live variable levels -/
  live : List Nat
  /-- runtime evaluation state -/
  state : State
  /-- target word width -/
  width : Width
  /-- atom being evaluated -/
  atom : Atom
  /-- static type of the atom -/
  ty : Ty
  /-- evaluated value of the atom -/
  val : Val

/-- An atom's value has the shape of its type. -/
public theorem shapeOk_atom (site : AtomShapeSite) (hinv : site.ghost.Inv site.live site.state)
    (hty : Check.atomTy site.ghost.ctx site.atom = .ok site.ty)
    (hv : site.atom.eval site.width site.state.cells = some site.val) :
    shapeOk site.ty site.val = true := by
  cases ha : site.atom with
  | var _ =>
    rw [ha] at hty hv
    obtain ⟨w, hvar, htyEq⟩ := atomTy_var hty
    rw [← htyEq]
    exact
      hinv.shapes _ _ site.val (Ghost.varTy_level hvar)
        (by rwa [cellAt_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1])
  | _ =>
    rw [ha] at hty hv
    simp only [Check.atomTy, Atom.eval] at hty hv
    (try split at hty) <;> (try split at hv) <;>
      simp only [Except.ok.injEq, Option.some.injEq, reduceCtorEq] at hty hv
    rw [← hty, ← hv]
    rfl

/-- Every field type in a reference-free `TyList` holds no reference. -/
public theorem holdsRef_fields_false :
    ∀ {fields : TyList},
      Lower.Ty.holdsRef.TyList.holdsRef fields = false →
        ∀ t ∈ fields.toList, Lower.Ty.holdsRef t = false
  | .nil, _, _, ht => by cases ht
  | .cons _ _, h, _, ht =>
    (List.mem_cons.mp ht).elim (fun h' => by simpa [h'] using (Bool.or_eq_false_iff.mp h).1)
      (holdsRef_fields_false (Bool.or_eq_false_iff.mp h).2 _)

/-- Any payload type retrieved from a reference-free `TyList` holds no reference. -/
public theorem holdsRef_get_false :
    ∀ {payloads : TyList} {k : Nat} {t : Ty},
      Lower.Ty.holdsRef.TyList.holdsRef payloads = false →
        payloads.get? k = some t → Lower.Ty.holdsRef t = false
  | .nil, _, _, _, hk => by cases hk
  | .cons _ _, 0, _, h, hk => by simpa [Option.some.inj hk] using (Bool.or_eq_false_iff.mp h).1
  | .cons _ _, _ + 1, _, h, hk => holdsRef_get_false (Bool.or_eq_false_iff.mp h).2 hk

/-- A `throw` error is never equal to `.ok`. -/
public theorem throw_ne_ok {α : Type} {msg : String} {a : α} :
    (throw msg : Except String α) ≠ .ok a :=
  nofun

/-- Proof-only evidence extracted from a well-typed aggregate construction. -/
private structure MkTyOk (ctx : Check.Ctx) (ty : Ty) (args : List Atom) (t : Option Ty) : Prop where
  /-- the expression has type `some ty` -/
  tyEq : t = some ty
  /-- the aggregate type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the argument atoms match reference-free field types -/
  argTys : ∃ tys, Check.checkArgs ctx tys args = .ok () ∧ ∀ t' ∈ tys, Lower.Ty.holdsRef t' = false

/-- A construction the types accept has a type without references, built from such atoms. -/
private theorem typeOf_mk_ok {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) : MkTyOk ctx ty args t := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  · exact ⟨rfl, ‹_›, _, ‹_›, fun _ ht' => by simp_all [List.eq_of_mem_replicate ht']⟩
  · exact ⟨rfl, ‹_›, _, ‹_›, holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using ‹_›)⟩

/-- Aggregate constructions keep the invariant. -/
public theorem keeps_mk (ctx : Ctx) (ty : Ty) (args : List Atom) : Keeps ctx (.mk ty args) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun g st _out hg h => by
      simp only [CVisit.good, Bool.and_eq_true] at hg
      obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
      obtain ⟨tys, hargs, hfree⟩ := (typeOf_mk_ok ht).argTys
      obtain ⟨hlen, htys⟩ := checkArgs_ok hargs
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, _, rfl, allPointBelow_of_forall fun v hv => ?_⟩
      obtain ⟨a, ha, hav⟩ := mem_of_mapM hvs v hv
      rw [← List.map_snd_zip (l₁ := tys) (l₂ := args) (by omega)] at ha
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp ha
      exact
        refFree_of_shapeOk (hfree pair.1 (List.of_mem_zip hpair).1)
          (shapeOk_atom ⟨g, _, st, ctx.width, pair.2, pair.1, v⟩ (Ghost.inv_iff.mp hg.1.1)
            (htys _ hpair) hav))
    (fun _c _loans _live _t => bind_nil) fun _c _t h =>
    ⟨ty, (typeOf_mk_ok h).tyEq, (typeOf_mk_ok h).noRef⟩

/-- Proof-only evidence extracted from a well-typed enum constructor. -/
private structure CtorTyOk (ctx : Check.Ctx) (ty : Ty) (payload : Atom) (t : Option Ty) : Prop where
  /-- the expression has type `some ty` -/
  tyEq : t = some ty
  /-- the enum type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the payload atom has a reference-free type -/
  payloadTy : ∃ t', Check.atomTy ctx payload = .ok t' ∧ Lower.Ty.holdsRef t' = false

/-- An enum constructor the types accept has a type and a payload without references. -/
private theorem typeOf_ctor_ok {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    CtorTyOk ctx ty payload t := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  exact ⟨rfl, ‹_›, _, expectAtom_ok ‹_›, holdsRef_get_false ‹_› ‹_›⟩

/-- Enum constructors keep the invariant. -/
public theorem keeps_ctor (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    Keeps ctx (.ctor ty tag payload) :=
  keeps_of_refFree_value (fun _ _ => rfl)
    (fun g st _out hg h => by
      simp only [CVisit.good, Bool.and_eq_true] at hg
      obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
      obtain ⟨t', hty, hfree⟩ := (typeOf_ctor_ok ht).payloadTy
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      have hrf : refFree v = true :=
        refFree_of_shapeOk hfree
          (shapeOk_atom ⟨g, _, st, ctx.width, payload, t', v⟩ (Ghost.inv_iff.mp hg.1.1) hty hv)
      exact ⟨rfl, .enum tag v, rfl, hrf⟩)
    (fun _c _loans _live _t => bind_nil) fun _c _t h =>
    ⟨ty, (typeOf_ctor_ok h).tyEq, (typeOf_ctor_ok h).noRef⟩

end Millipede.Borrow.NoAlias

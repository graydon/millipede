module

public import Millipede.Compile.BorrowSoundCopy

/-!
# What a place holds

A place resolves to a path into the store, and the invariant says what is found there.
`resolve_placeAt` proves that the value at the path has the shape of the place's type, which
the type check computes, and that the path lies in a cell without references when the type
holds none. The proof follows the place's steps: a variable's cell has the shape of its type, a
field of a pair of references is a reference, a part of a value without references holds none,
and a dereference or an index into a slice lands in the cell a reference points at, which holds
no reference.

Reads and assignments use it: a read of a place whose type holds no reference gives a value
without references, and an assignment writes into a cell without references.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Parts of values -/

public theorem allPointBelow_iff {lvl : Nat} :
    ∀ {vs : List Val}, allPointBelow lvl vs = true ↔ ∀ v ∈ vs, pointsBelow lvl v = true
  | [] => by simp [allPointBelow]
  | _ :: vs => by simp [allPointBelow, allPointBelow_iff (vs := vs)]

mutual
/-- A reference that a part of a value holds is one the value holds. -/
private theorem held_get :
    ∀ {v : Val} {sel : List Nat} {w : Val},
      v.get sel = some w → ∀ x ∈ held w, ∃ y ∈ held v, y.span = x.span
  | _, [], _, h, x, hx => by
    simp [Val.get] at h; subst h; exact ⟨x, hx, rfl⟩
  | v, k :: _, _, h, x, hx => by
    cases v <;> simp only [Val.get, reduceCtorEq] at h
    split at h <;> try cases h
    obtain ⟨y, hy, hspan⟩ := held_get h x hx
    obtain ⟨z, hz, hzspan⟩ := heldElems_get 0 _ k ‹_› y hy
    exact ⟨z, by simpa [held] using hz, hzspan.trans hspan⟩
/-- A reference that an element of a list of values holds is one the list holds. -/
private theorem heldElems_get :
    ∀ (j : Nat) (elems : List Val) (k : Nat) {elem : Val},
      elems[k]? = some elem → ∀ y ∈ held elem, ∃ z ∈ heldElems j elems, z.span = y.span
  | _, [], _, _, h, _, _ => by cases h
  | j, _ :: _, 0, _, h, _, hy => by
    cases Option.some.inj h; exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), rfl⟩
  | j, _ :: es, k + 1, _, h, y, hy => by
    obtain ⟨z, hz, hspan⟩ := heldElems_get (j + 1) es k (by simpa using h) y hy
    exact ⟨z, by simp [heldElems, hz], hspan⟩
end

/-- A value whose references point below a level points below it. -/
public theorem pointsBelow_of_held {lvl : Nat} {v : Val} (h : ∀ x ∈ held v, x.span.path.root < lvl) :
    pointsBelow lvl v = true :=
  (pointsBelow_held v).mpr h

private theorem allPointBelow_of_heldElems {lvl : Nat} (k : Nat) {vs : List Val}
    (h : ∀ x ∈ heldElems k vs, x.span.path.root < lvl) : allPointBelow lvl vs = true :=
  (allPointBelow_held vs k).mpr h

/-- A part of a value without references holds none. -/
public theorem get_refFree {cell : Val} {sel : List Nat} {w : Val} (hc : refFree cell = true)
    (h : cell.get sel = some w) : refFree w = true :=
  pointsBelow_of_held fun x hx => by
    simpa [held_of_refFree _ hc] using (held_get h x hx).choose_spec.1

/-- The value at a path is selected from its root's cell. -/
public theorem State.get_eq (st : State) (path : Path) :
    st.get path = (st.cellAt path.root).bind (·.get path.sel) := by
  unfold State.get; cases st.cellAt path.root <;> rfl

/-- A cell of the store is one of its cells. -/
public theorem State.cellAt_mem {st : State} {lvl : Nat} {cell : Val} (h : st.cellAt lvl = some cell) :
    cell ∈ st.cells := by
  unfold State.cellAt at h; split at h; exact List.mem_of_getElem? h; cases h

/-- The value at a path in a cell without references holds none. -/
public theorem State.get_refFree {st : State} {path : Path} {w : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (h : st.get path = some w) :
    refFree w = true := by
  unfold State.get at h; split at h
  · exact NoAlias.get_refFree (by simpa [*] using hcell) h
  · cases h

/-- Selecting one more field or element of a path selects it in the value at the path. -/
private theorem State.get_snoc {st : State} {path : Path} {k : Nat} {w : Val}
    (h : st.get { path with sel := path.sel ++ [k] } = some w) :
    ∃ wb, st.get path = some wb ∧ wb.get [k] = some w := by
  simp only [State.get_eq, Val.get_append, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨c, hc, wb, hwb, hw⟩ := h; exact ⟨wb, ⟨c, hc, hwb⟩, hw⟩

/-- A reference held by a value in the store points at a cell without references. -/
private theorem Ghost.Inv.get_pointsAt {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {path : Path} {w : Val} (hw : st.get path = some w) :
    ∀ x ∈ held w, (st.cellAt x.span.path.root).all refFree = true := by
  intro x hx; unfold State.get at hw; split at hw
  · obtain ⟨y, hy, hspan⟩ := held_get hw x hx;
    exact hspan ▸ (h.cells _ (State.cellAt_mem ‹_›)).2 y hy
  · cases hw

/-! ## Types of places -/

/-- A value with the shape of a reference type is a reference to values without references. -/
public theorem shapeOk_ref {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.ref ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ p, v = .ref p := by cases v <;> simp_all [shapeOk]

/-- A value with the shape of a slice type is a slice of values without references. -/
public theorem shapeOk_slice {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.slice ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ arr start len, v = .slice arr start len := by
  cases v <;> simp_all [shapeOk]

/-- A value with the shape of a pair of exclusive references is a pair of references. -/
public theorem shapeOk_pair {a b : Ty} {v : Val}
    (h : shapeOk (.struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false) v = true) :
    Lower.Ty.holdsRef a = false ∧
      Lower.Ty.holdsRef b = false ∧ ∃ p q, v = .agg [.ref p, .ref q] := by
  simp only [shapeOk, refPair, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  split at h <;> simp_all

/-- A field of a pair of exclusive references is one of the two references. -/
public theorem pair_get {a b t : Ty} {k : Nat}
    (hk : (TyList.cons (.ref true a) (.cons (.ref true b) .nil)).get? k = some t) :
    (k = 0 ∧ t = .ref true a) ∨ (k = 1 ∧ t = .ref true b) := by
  rcases k with _ | _ | k <;> simp [TyList.get?] at hk <;> simp [hk]

/-- Whether a type is one that a variable or a place may have: some value has its shape. -/
@[expose] public def TyOk (t : Ty) : Prop :=
  ∃ v, shapeOk t v = true

private theorem TyOk.of_shapeOk {t : Ty} {v : Val} (h : shapeOk t v = true) : TyOk t :=
  ⟨v, h⟩

/-- The target of a reference a place may have holds no reference. -/
public theorem TyOk.ref {ex : Bool} {t : Ty} (h : TyOk (.ref ex t)) : Lower.Ty.holdsRef t = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- The elements of a slice a place may have hold no reference. -/
public theorem TyOk.slice {ex : Bool} {t : Ty} (h : TyOk (.slice ex t)) : Lower.Ty.holdsRef t = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- An array a place may have holds no reference. -/
public theorem TyOk.arr {e : Ty} {n : Nat} (h : TyOk (.arr e n)) : Lower.Ty.holdsRef (.arr e n) = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- An enum a place may have holds no reference. -/
public theorem TyOk.enum {ps : TyList} {l : Bool} (h : TyOk (.enum ps l)) :
    Lower.Ty.holdsRef (.enum ps l) = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- A structure a place may have is a pair of exclusive references to values without
references, or holds no reference. -/
public theorem TyOk.struct {fs : TyList} {l : Bool} (h : TyOk (.struct fs l)) :
    (∃ a b,
        refPair fs l = some (a, b) ∧ Lower.Ty.holdsRef a = false ∧ Lower.Ty.holdsRef b = false) ∨
      Lower.Ty.holdsRef (.struct fs l) = false := by
  obtain ⟨_, hv⟩ := h; simp only [shapeOk] at hv
  split at hv <;> simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv <;>
    first
    | exact .inl ⟨_, _, ‹_›, hv.1.1, hv.1.2⟩
    | exact .inr hv.1

/-- A value with the shape of a type and without references is of a type without
references. -/
public theorem holdsRef_of_shapeOk {t : Ty} {v : Val} (h : shapeOk t v = true) (hv : refFree v = true) :
    Lower.Ty.holdsRef t = false := by
  cases t with
  | ref _ _
  | slice _ _ => cases v <;> simp_all [shapeOk, refFree, pointsBelow]
  | struct fs l =>
    cases hp : refPair fs l; · simp_all [shapeOk]
    obtain ⟨rfl, rfl⟩ := refPair_eq hp; obtain ⟨_, _, _, _, rfl⟩ := shapeOk_pair h
    simp [refFree, pointsBelow, allPointBelow] at hv
  | _ => simp_all [shapeOk]

/-- The type of a place depends only on the variables and the word's width. -/
public theorem placeTy_congr {c c' : Check.Ctx} (hv : c.vars = c'.vars) (hw : c.width = c'.width) :
    ∀ p, Check.placeTy c p = Check.placeTy c' p
  | .var _ => by simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv]
  | .field base _ | .deref base | .index base _ => by
    have ih := placeTy_congr hv hw base; simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih, Check.expectAtom, Check.atomTy, Check.Ctx.var, hv,
      hw]

/-! ## The place at a path -/

/-- What the store holds at the path a place resolves to, given the place's type. This is
proof-only evidence. -/
public structure PlaceAt (st : State) (t : Ty) (path : Path) : Prop where
  /-- some value has the shape of the type -/
  ty : TyOk t
  /-- the value at the path has the shape of the type -/
  shape : ∀ w, st.get path = some w → shapeOk t w = true
  /-- the path lies in a cell without references when the type holds none -/
  cell : Lower.Ty.holdsRef t = false → (st.cellAt path.root).all refFree = true

public theorem holdsRef_fieldTy {fs : TyList} {l : Bool} {k : Nat} {t : Ty}
    (hs : Lower.Ty.holdsRef (.struct fs l) = false) (hk : fs.get? k = some t) :
    Lower.Ty.holdsRef t = false :=
  holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hs) hk

/-- A place of a type without references in a cell without references holds what its type
says. -/
private theorem PlaceAt.of_cell {st : State} {t : Ty} {path : Path} (ht : Lower.Ty.holdsRef t = false)
    (hcell : (st.cellAt path.root).all refFree = true) : PlaceAt st t path :=
  ⟨⟨.unit, shapeOk_of_refFree ht rfl⟩, fun _ hw =>
    shapeOk_of_refFree ht (State.get_refFree hcell hw), fun _ => hcell⟩

/-- The value at the path a place resolves to has the shape of the place's type, and lies in a
cell without references when the type holds none. -/
public theorem resolve_placeAt {g : Ghost} {live : List Nat} {st : State} {width : Width}
    (hinv : g.Inv live st) :
    ∀ {p : Place} {t : Ty} {path : Path},
      Check.placeTy g.ctx p = .ok t → p.resolve width st = some path → PlaceAt st t path
  | .var idx, _, _, ht, hp => by
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at ht
    rcases hvar : g.ctx.vars[idx]? with _ | _ <;>
      simp [hvar, bind, Except.bind, pure, Except.pure] at ht
    subst ht; have hidx := (List.getElem?_eq_some_iff.mp hvar).1
    simp only [Place.resolve] at hp; split at hp <;> cases hp
    rw [show st.cells.length - 1 - idx = g.base + level g.ctx idx by
        rw [hinv.len]; unfold level; omega]
    have hv : st.cellAt (g.base + level g.ctx idx) = some st.cells[idx] := by
      rw [cellAt_var hinv.len hidx];
      exact
        List.getElem?_eq_getElem
          (by
            rw [hinv.len]; omega)
    have hs := hinv.shapes _ _ _ (Ghost.varTy_level hvar) hv
    exact
      ⟨.of_shapeOk hs, fun _ hw => by simp_all [State.get_eq, Val.get], fun hr => by
        simp [hv, refFree_of_shapeOk hr hs]⟩
  | .field base _, _, _, ht, hp => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht;
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    cases hbp : base.resolve width st <;>
      simp only [Place.resolve, hbp, reduceCtorEq, Option.some.injEq] at hp
    subst hp; have ih := resolve_placeAt hinv htb hbp
    split at ht <;> try exact absurd ht throw_ne_ok
    split at ht <;> try exact absurd ht throw_ne_ok
    next t' hk =>
      rw [pure_eq_ok ht]; rcases ih.ty.struct with ⟨a, b, hpair, ha, hb⟩ | hfree
      · obtain ⟨rfl, rfl⟩ := refPair_eq hpair
        rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨⟨.ref ⟨0, []⟩, by simp [shapeOk, *]⟩, fun _ hw => ?_, fun hr => by cases hr⟩ <;>
          obtain ⟨_, hwb, hw⟩ := State.get_snoc hw <;>
          obtain ⟨_, _, _, _, rfl⟩ := shapeOk_pair (ih.shape _ hwb) <;>
          simp only [Val.get, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.some.injEq] at hw <;>
          subst hw <;>
          simp [shapeOk, *]
      · exact .of_cell (holdsRef_fieldTy hfree hk) (ih.cell hfree)
  | .index base _, _, _, ht, hp => by
    obtain ⟨tb, htb, ht⟩ :=
      bind_eq_ok
        (expectAtom_bind (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using ht))
    simp only [Place.resolve] at hp; split at hp <;> try cases hp
    next _ _ hbp _ =>
      have ih := resolve_placeAt hinv htb hbp; split at ht <;> try exact absurd ht throw_ne_ok
      all_goals rw [pure_eq_ok ht]; split at hp <;> try cases hp
      · split at hp <;> cases hp
        exact .of_cell (by simpa [Lower.Ty.holdsRef] using ih.ty.arr) (ih.cell ih.ty.arr)
      · exact absurd (refFree_of_shapeOk ih.ty.arr (ih.shape _ ‹_›)) (by simp [pointsBelow])
      · obtain ⟨_, _, _, _, h⟩ := shapeOk_slice (ih.shape _ ‹_›); cases h
      · split at hp <;> cases hp; rename_i array start len hsl _
        exact
          .of_cell (shapeOk_slice (ih.shape _ hsl)).1
            (hinv.get_pointsAt hsl ⟨[], ⟨array, some (start, len)⟩⟩ (by simp [held]))
  | .deref base, _, _, ht, hp => by
    obtain ⟨tb, htb, ht⟩ :=
      bind_eq_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using ht)
    simp only [Place.resolve] at hp; split at hp <;> try cases hp
    have ih := resolve_placeAt hinv htb ‹_›; split at ht <;> try exact absurd ht throw_ne_ok
    rw [pure_eq_ok ht]; split at hp <;> cases hp
    exact
      .of_cell (shapeOk_ref (ih.shape _ ‹_›)).1
        (hinv.get_pointsAt ‹_› ⟨[], ⟨_, none⟩⟩ (by simp [held]))

end Millipede.Borrow.NoAlias

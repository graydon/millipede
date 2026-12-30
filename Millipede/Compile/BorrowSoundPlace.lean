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

/-- `allPointBelow lvl vs` holds iff every value in `vs` points below `lvl`. -/
public theorem allPointBelow_iff {lvl : Nat} :
    ∀ {vs : List Val}, allPointBelow lvl vs = true ↔ ∀ v ∈ vs, pointsBelow lvl v = true
  | [] => by simp [allPointBelow]
  | _ :: vs => by simp [allPointBelow, allPointBelow_iff (vs := vs)]

mutual
/-- A reference that a part of a value holds is one the value holds. -/
private theorem held_get :
    ∀ {v : Val} {sel : List Nat} {w : Val},
      v.get sel = some w → ∀ x ∈ held w, ∃ y ∈ held v, y.span = x.span
  | _, [], _, h, x, hx => ⟨x, by simpa [Option.some.inj h] using hx, rfl⟩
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
    cases Option.some.inj h
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), rfl⟩
  | j, _ :: es, k + 1, _, h, y, hy => by
    obtain ⟨z, hz, hspan⟩ := heldElems_get (j + 1) es k (by simpa using h) y hy
    exact ⟨z, by simp [heldElems, hz], hspan⟩
end

/-- A part of a value without references holds none. -/
public theorem get_refFree {cell : Val} {sel : List Nat} {w : Val} (hc : refFree cell = true)
    (h : cell.get sel = some w) : refFree w = true :=
  pointsBelow_of_held fun x hx => by
    simpa [held_of_refFree _ hc] using (held_get h x hx).choose_spec.1

/-- The value at a path is selected from its root's cell. -/
public theorem State.get_eq (st : State) (path : Path) :
    st.get path = (st.cellAt path.root).bind (·.get path.sel) := by
  unfold State.get
  cases st.cellAt path.root <;> rfl

/-- The value at a path in a cell without references holds none. -/
public theorem State.get_refFree {st : State} {path : Path} {w : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (h : st.get path = some w) :
    refFree w = true := by
  unfold State.get at h
  split at h
  · exact NoAlias.get_refFree (by simpa [*] using hcell) h
  · cases h

/-- Selecting one more field or element of a path selects it in the value at the path. -/
private theorem State.get_snoc {st : State} {path : Path} {k : Nat} {w : Val}
    (h : st.get { path with sel := path.sel ++ [k] } = some w) :
    ∃ wb, st.get path = some wb ∧ wb.get [k] = some w := by
  simp only [State.get_eq, Val.get_append, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨c, hc, hget⟩ := h
  obtain ⟨wb, hwb, hw⟩ := hget
  exact ⟨wb, ⟨c, hc, hwb⟩, hw⟩

/-- A reference held by a value in the store points at a cell without references. -/
private theorem get_pointsAt {st : State} {path : Path} {w : Val}
    (hcells :
      ∀ v ∈ st.cells,
        heldApart (held v) = true ∧ ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true)
    (hw : st.get path = some w) :
    ∀ x ∈ held w, (st.cellAt x.span.path.root).all refFree = true := by
  intro x hx
  unfold State.get at hw
  split at hw
  · obtain ⟨y, hy, hspan⟩ := held_get hw x hx
    rw [← hspan]
    exact (hcells _ (State.cellAt_mem ‹_›)).2 y hy
  · cases hw

/-! ## Types of places -/

/-- A value with the shape of a reference type is a reference to values without references. -/
public theorem shapeOk_ref {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.ref ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ p, v = .ref p := by cases v <;> simp_all [shapeOk]

/-- A value with the shape of a slice type is a slice of values without references. -/
public theorem shapeOk_slice {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.slice ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ arr start len, v = .slice arr start len := by
  cases v <;> simp_all [shapeOk]

/-- A field of a pair of exclusive references is one of the two references. -/
public theorem pair_get {a b t : Ty} {k : Nat}
    (hk : (TyList.cons (.ref true a) (.cons (.ref true b) .nil)).get? k = some t) :
    (k = 0 ∧ t = .ref true a) ∨ (k = 1 ∧ t = .ref true b) := by
  rcases k with _ | _ | k <;> simp [TyList.get?] at hk <;> simp [hk]

/-- Whether a type is one that a variable or a place may have: some value has its shape. -/
@[expose]
public def TyOk (t : Ty) : Prop :=
  ∃ v, shapeOk t v = true

/-- The target of a reference a place may have holds no reference. -/
public theorem TyOk.ref {ex : Bool} {t : Ty} (h : TyOk (.ref ex t)) : Lower.Ty.holdsRef t = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- The elements of a slice a place may have hold no reference. -/
public theorem TyOk.slice {ex : Bool} {t : Ty} (h : TyOk (.slice ex t)) :
    Lower.Ty.holdsRef t = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- An array a place may have holds no reference. -/
public theorem TyOk.arr {e : Ty} {n : Nat} (h : TyOk (.arr e n)) :
    Lower.Ty.holdsRef (.arr e n) = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- An enum a place may have holds no reference. -/
public theorem TyOk.enum {ps : TyList} {l : Bool} (h : TyOk (.enum ps l)) :
    Lower.Ty.holdsRef (.enum ps l) = false :=
  h.elim fun _ hv => by simp_all [shapeOk]

/-- Proof-only evidence that a structure type is a double-borrow pair of exclusive references to
reference-free target types `a` and `b`. -/
public structure RefPairTy (fs : TyList) (l : Bool) (a b : Ty) : Prop where
  /-- `refPair` recognizes the field list as a pair of exclusive references -/
  isPair : refPair fs l = some (a, b)
  /-- the first reference's target holds no reference -/
  firstNoRef : Lower.Ty.holdsRef a = false
  /-- the second reference's target holds no reference -/
  secondNoRef : Lower.Ty.holdsRef b = false

/-- A structure a place may have is a pair of exclusive references to values without
references, or holds no reference. -/
public theorem TyOk.struct {fs : TyList} {l : Bool} (h : TyOk (.struct fs l)) :
    (∃ a b, RefPairTy fs l a b) ∨ Lower.Ty.holdsRef (.struct fs l) = false := by
  obtain ⟨_, hv⟩ := h
  simp only [shapeOk] at hv
  split at hv <;> simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv <;>
    first
    | exact .inl ⟨_, _, ⟨‹_›, hv.1.1, hv.1.2⟩⟩
    | exact .inr hv.1

/-- The type of a place depends only on the variables and the word's width. -/
public theorem placeTy_congr {c c' : Check.Ctx} (hv : c.vars = c'.vars) (hw : c.width = c'.width) :
    ∀ p, Check.placeTy c p = Check.placeTy c' p
  | .var _ => by simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv]
  | .field base _ | .deref base | .index base _ => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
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

/-- A field of a reference-free structure holds no reference. -/
public theorem holdsRef_fieldTy {fs : TyList} {l : Bool} {k : Nat} {t : Ty}
    (hs : Lower.Ty.holdsRef (.struct fs l) = false) (hk : fs.get? k = some t) :
    Lower.Ty.holdsRef t = false :=
  holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hs) hk

/-- A place of a type without references in a cell without references holds what its type
says. -/
private theorem PlaceAt.of_cell {st : State} {t : Ty} {path : Path}
    (ht : Lower.Ty.holdsRef t = false) (hcell : (st.cellAt path.root).all refFree = true) :
    PlaceAt st t path :=
  ⟨⟨.unit, shapeOk_of_refFree ht rfl⟩, fun _ hw =>
    shapeOk_of_refFree ht (State.get_refFree hcell hw), fun _ => hcell⟩

/-- A field projected from a place satisfying `PlaceAt` also satisfies `PlaceAt`. -/
private theorem PlaceAt.field_step {st : State} {bp : Path} {fs : TyList} {l : Bool}
    (ih : PlaceAt st (.struct fs l) bp) :
    ∀ {k : Nat} {ft : Ty}, fs.get? k = some ft → PlaceAt st ft ⟨bp.root, bp.sel ++ [k]⟩ := by
  intro k ft hk
  rcases ih.ty.struct with ⟨a, b, rpt⟩ | hfree
  · obtain ⟨rfl, rfl⟩ := refPair_eq rpt.isPair
    rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine
        ⟨⟨.ref ⟨0, []⟩, by simp [shapeOk, rpt.firstNoRef, rpt.secondNoRef]⟩, fun _ hw => ?_, by
          simp [Lower.Ty.holdsRef]⟩
    all_goals
      obtain ⟨_, hwb, hw⟩ := State.get_snoc hw
      obtain ⟨_, _, rfl⟩ := (shapeOk_pair (ih.shape _ hwb)).2.2
      simp [Val.get] at hw
      subst hw
      simp [shapeOk, rpt.firstNoRef, rpt.secondNoRef]
  · exact .of_cell (holdsRef_fieldTy hfree hk) (ih.cell hfree)

/-- A ghost state, live variable set, and runtime state carrying `Ghost.Inv`. This is a mix of
data and proof evidence. -/
public structure LiveInv where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- live variable levels -/
  live : List Nat
  /-- runtime evaluation state -/
  state : State
  /-- the ghost invariant holds for `(ghost, live, state)` -/
  inv : ghost.Inv live state

/-- A ghost state, live variable set, runtime state, and target word width carrying `Ghost.Inv`.
This is a mix of data and proof evidence. -/
public structure InvState where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- live variable levels -/
  live : List Nat
  /-- runtime evaluation state -/
  state : State
  /-- target word width -/
  width : Width
  /-- the ghost invariant holds for `(ghost, live, state)` -/
  inv : ghost.Inv live state

/-- A variable place satisfies `PlaceAt` at its resolved path. -/
private theorem resolve_placeAt_var (s : InvState) {idx : Nat} {t : Ty} {path : Path}
    (ht : Check.placeTy s.ghost.ctx (.var idx) = .ok t)
    (hp : (Place.var idx).resolve s.width s.state = some path) : PlaceAt s.state t path := by
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at ht
  rcases hvar : s.ghost.ctx.vars[idx]? with _ | var <;>
    simp [hvar, bind, Except.bind, pure, Except.pure] at ht
  simp only [Place.resolve] at hp
  split at hp <;> cases hp
  rw [← ht,
    show s.state.cells.length - 1 - idx = s.ghost.base + level s.ghost.ctx idx by
      grind [s.inv.len, level]]
  have hv : s.state.cellAt (s.ghost.base + level s.ghost.ctx idx) = some s.state.cells[idx] := by
    rw [cellAt_var s.inv.len (List.getElem?_eq_some_iff.mp hvar).1]
    exact List.getElem?_eq_getElem (by grind [s.inv.len])
  have hs := s.inv.shapes _ _ _ (Ghost.varTy_level hvar) hv
  exact
    ⟨⟨_, hs⟩, fun _ hw => by simp_all [State.get_eq, Val.get], fun hr => by
      simp [hv, refFree_of_shapeOk hr hs]⟩

/-- The value at the path a place resolves to has the shape of the place's type, and lies in a
cell without references when the type holds none. -/
public theorem resolve_placeAt (s : InvState) :
    ∀ {p : Place} {t : Ty} {path : Path},
      Check.placeTy s.ghost.ctx p = .ok t →
        p.resolve s.width s.state = some path → PlaceAt s.state t path
  | .var _, _, _, ht, hp => resolve_placeAt_var s ht hp
  | .field base k, _, _, ht, hp => by
    obtain ⟨_, htb, ht⟩ :=
      bind_eq_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using ht)
    cases hbp : base.resolve s.width s.state <;>
      simp only [Place.resolve, hbp, reduceCtorEq, Option.some.injEq] at hp
    subst hp
    have ih := resolve_placeAt s htb hbp
    split at ht <;> (try split at ht) <;> try exact absurd ht throw_ne_ok
    rw [pure_eq_ok ht]
    exact ih.field_step ‹_›
  | .index base _, _, _, ht, hp => by
    obtain ⟨_, htb, ht⟩ :=
      bind_eq_ok
        (bind_unit_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using ht))
    simp only [Place.resolve] at hp
    split at hp <;> try cases hp
    next _ _ hbp _ =>
      have ih := resolve_placeAt s htb hbp
      split at ht <;> try exact absurd ht throw_ne_ok
      all_goals
        rw [pure_eq_ok ht]
        split at hp <;> try cases hp
      · split at hp <;> cases hp
        exact .of_cell (by simpa [Lower.Ty.holdsRef] using ih.ty.arr) (ih.cell ih.ty.arr)
      · exact absurd (refFree_of_shapeOk ih.ty.arr (ih.shape _ ‹_›)) (by simp [pointsBelow])
      · have hsh := ih.shape _ ‹_›
        simp [shapeOk] at hsh
      · split at hp <;> cases hp
        rename_i array start len hsl _
        exact
          .of_cell (shapeOk_slice (ih.shape _ hsl)).1
            (get_pointsAt s.inv.cells hsl ⟨[], ⟨array, some (start, len)⟩⟩ (by simp [held]))
  | .deref base, _, _, ht, hp => by
    obtain ⟨_, htb, ht⟩ :=
      bind_eq_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using ht)
    simp only [Place.resolve] at hp
    split at hp <;> try cases hp
    have ih := resolve_placeAt s htb ‹_›
    split at ht <;> try exact absurd ht throw_ne_ok
    rw [pure_eq_ok ht]
    split at hp <;> cases hp
    exact
      .of_cell (shapeOk_ref (ih.shape _ ‹_›)).1
        (get_pointsAt s.inv.cells ‹_› ⟨[], ⟨_, none⟩⟩ (by simp [held]))

end Millipede.Borrow.NoAlias

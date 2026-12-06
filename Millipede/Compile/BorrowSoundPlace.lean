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

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Parts of values -/

theorem allPointBelow_iff {lvl : Nat} :
    ∀ {vs : List Val}, allPointBelow lvl vs = true ↔ ∀ v ∈ vs, pointsBelow lvl v = true
  | [] => by simp [allPointBelow]
  | v :: vs => by simp [allPointBelow, allPointBelow_iff (vs := vs)]

/-- A part of a value without references holds none. -/
theorem get_refFree : ∀ {cell : Val} {sel : List Nat} {w : Val}, refFree cell = true →
    cell.get sel = some w → refFree w = true
  | _, [], _, hc, h => by simp [Val.get] at h; subst h; exact hc
  | .agg elems, k :: rest, w, hc, h => by
    simp only [Val.get] at h
    split at h
    · rename_i elem helem
      have : refFree elem = true :=
        (allPointBelow_iff.mp hc) elem (List.mem_of_getElem? helem)
      exact get_refFree this h
    · cases h
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h
  | .ref _, _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by simp [Val.get] at h

/-- Selecting a path in two parts selects the second part in the value the first selects. -/
theorem Val.get_append : ∀ (v : Val) (a b : List Nat), v.get (a ++ b) = (v.get a).bind (·.get b)
  | v, [], b => by simp [Val.get]
  | .agg elems, k :: rest, b => by
    simp only [List.cons_append, Val.get]
    cases elems[k]? with
    | none => rfl
    | some elem => exact Val.get_append elem rest b
  | .unit, _ :: _, _ | .scalar .., _ :: _, _ | .enum .., _ :: _, _ | .ref _, _ :: _, _
  | .slice .., _ :: _, _ => by simp [Val.get]

mutual
/-- A reference that a part of a value holds is one the value holds. -/
theorem held_get : ∀ {v : Val} {sel : List Nat} {w : Val}, v.get sel = some w →
    ∀ x ∈ held w, ∃ y ∈ held v, y.span = x.span
  | _, [], _, h, x, hx => by simp [Val.get] at h; subst h; exact ⟨x, hx, rfl⟩
  | .agg elems, k :: rest, w, h, x, hx => by
    simp only [Val.get] at h
    split at h
    · rename_i elem helem
      obtain ⟨y, hy, hspan⟩ := held_get h x hx
      obtain ⟨z, hz, hzspan⟩ := heldElems_get 0 elems k helem y hy
      exact ⟨z, by simpa [held] using hz, hzspan.trans hspan⟩
    · cases h
  | .unit, _ :: _, _, h, _, _ | .scalar .., _ :: _, _, h, _, _ | .enum .., _ :: _, _, h, _, _
  | .ref _, _ :: _, _, h, _, _ | .slice .., _ :: _, _, h, _, _ => by simp [Val.get] at h
/-- A reference that an element of a list of values holds is one the list holds. -/
theorem heldElems_get : ∀ (j : Nat) (elems : List Val) (k : Nat) {elem : Val},
    elems[k]? = some elem → ∀ y ∈ held elem, ∃ z ∈ heldElems j elems, z.span = y.span
  | _, [], _, _, h, _, _ => by simp at h
  | j, e :: es, 0, elem, h, y, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨{ y with sel := j :: y.sel }, ?_, rfl⟩
    simp only [heldElems]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  | j, e :: es, k + 1, elem, h, y, hy => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨z, hz, hspan⟩ := heldElems_get (j + 1) es k h y hy
    refine ⟨z, ?_, hspan⟩
    simp only [heldElems]
    exact List.mem_append_right _ hz
end

/-- The value at a path is selected from its root's cell. -/
theorem State.get_eq (st : State) (path : Path) :
    st.get path = (st.cellAt path.root).bind (·.get path.sel) := by
  unfold State.get
  cases st.cellAt path.root <;> rfl

/-- A reference held by a value in the store points at a cell without references. -/
theorem Ghost.Inv.get_pointsAt {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {path : Path} {w : Val} (hw : st.get path = some w) :
    ∀ x ∈ held w, (st.cellAt x.span.path.root).all refFree = true := by
  intro x hx
  rw [State.get_eq] at hw
  cases hc : st.cellAt path.root with
  | none => simp [hc] at hw
  | some cell =>
    simp only [hc, Option.bind_some] at hw
    obtain ⟨y, hy, hspan⟩ := held_get hw x hx
    have hmem : cell ∈ st.cells := by
      unfold State.cellAt at hc
      split at hc
      · exact List.mem_of_getElem? hc
      · cases hc
    rw [← hspan]
    exact (h.cells cell hmem).2 y hy

/-! ## Types of places -/

/-- A value with the shape of a reference type is a reference to values without references. -/
theorem shapeOk_ref {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.ref ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ p, v = .ref p := by
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · exact ⟨_, rfl⟩
  · cases h2

/-- A value with the shape of a slice type is a slice of values without references. -/
theorem shapeOk_slice {ex : Bool} {t : Ty} {v : Val} (h : shapeOk (.slice ex t) v = true) :
    Lower.Ty.holdsRef t = false ∧ ∃ arr start len, v = .slice arr start len := by
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · exact ⟨_, _, _, rfl⟩
  · cases h2

/-- A value with the shape of a pair of exclusive references is a pair of references. -/
theorem shapeOk_pair {a b : Ty} {v : Val}
    (h : shapeOk (.struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false) v = true) :
    Lower.Ty.holdsRef a = false ∧ Lower.Ty.holdsRef b = false ∧ ∃ p q, v = .agg [.ref p, .ref q] := by
  simp only [shapeOk, refPair, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have h2 := h.2
  split at h2
  · exact ⟨_, _, rfl⟩
  · cases h2

/-- A field of a pair of exclusive references is one of the two references. -/
theorem pair_get {a b t : Ty} {k : Nat}
    (hk : (TyList.cons (.ref true a) (.cons (.ref true b) .nil)).get? k = some t) :
    (k = 0 ∧ t = .ref true a) ∨ (k = 1 ∧ t = .ref true b) := by
  match k, hk with
  | 0, hk => simp [TyList.get?] at hk; exact .inl ⟨rfl, hk.symm⟩
  | 1, hk => simp [TyList.get?] at hk; exact .inr ⟨rfl, hk.symm⟩
  | n + 2, hk => simp [TyList.get?] at hk


/-- Whether a type is one that a variable or a place may have: some value has its shape. -/
def TyOk (t : Ty) : Prop := ∃ v, shapeOk t v = true

theorem TyOk.of_shapeOk {t : Ty} {v : Val} (h : shapeOk t v = true) : TyOk t := ⟨v, h⟩

/-- The target of a reference a place may have holds no reference. -/
theorem TyOk.ref {ex : Bool} {t : Ty} (h : TyOk (.ref ex t)) : Lower.Ty.holdsRef t = false := by
  obtain ⟨v, hv⟩ := h
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
  exact hv.1

/-- The elements of a slice a place may have hold no reference. -/
theorem TyOk.slice {ex : Bool} {t : Ty} (h : TyOk (.slice ex t)) :
    Lower.Ty.holdsRef t = false := by
  obtain ⟨v, hv⟩ := h
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
  exact hv.1

/-- An array a place may have holds no reference. -/
theorem TyOk.arr {e : Ty} {n : Nat} (h : TyOk (.arr e n)) : Lower.Ty.holdsRef (.arr e n) = false := by
  obtain ⟨v, hv⟩ := h
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
  exact hv.1

/-- An enum a place may have holds no reference. -/
theorem TyOk.enum {ps : TyList} {l : Bool} (h : TyOk (.enum ps l)) :
    Lower.Ty.holdsRef (.enum ps l) = false := by
  obtain ⟨v, hv⟩ := h
  simp only [shapeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
  exact hv.1

/-- A structure a place may have is a pair of exclusive references to values without
references, or holds no reference. -/
theorem TyOk.struct {fs : TyList} {l : Bool} (h : TyOk (.struct fs l)) :
    (∃ a b, refPair fs l = some (a, b) ∧ Lower.Ty.holdsRef a = false ∧
      Lower.Ty.holdsRef b = false) ∨ Lower.Ty.holdsRef (.struct fs l) = false := by
  obtain ⟨v, hv⟩ := h
  simp only [shapeOk] at hv
  split at hv
  · rename_i a b hp
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
    exact .inl ⟨a, b, hp, hv.1.1, hv.1.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
    exact .inr hv.1

/-- A value with the shape of a type and without references is of a type without
references. -/
theorem holdsRef_of_shapeOk {t : Ty} {v : Val} (h : shapeOk t v = true) (hv : refFree v = true) :
    Lower.Ty.holdsRef t = false := by
  cases t with
  | ref _ _ | slice _ _ =>
    cases v <;> simp_all [shapeOk, refFree, pointsBelow]
  | struct fs l =>
    cases hp : refPair fs l with
    | some ab =>
      obtain ⟨rfl, rfl⟩ := refPair_eq hp
      obtain ⟨_, _, p, q, rfl⟩ := shapeOk_pair h
      simp [refFree, pointsBelow, allPointBelow] at hv
    | none =>
      simp only [shapeOk, hp, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact h.1
  | _ => simp_all [shapeOk]

/-- The type of a place depends only on the variables and the word's width. -/
theorem placeTy_congr {c c' : Check.Ctx} (hv : c.vars = c'.vars) (hw : c.width = c'.width) :
    ∀ p, Check.placeTy c p = Check.placeTy c' p
  | .var idx => by simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv]
  | .field base k => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih]
  | .index base a => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih, Check.expectAtom, Check.atomTy, Check.Ctx.var, hv,
      hw]
  | .deref base => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih]

/-! ## The place at a path -/

/-- What the store holds at the path a place resolves to, given the place's type. This is
proof-only evidence. -/
structure PlaceAt (st : State) (t : Ty) (path : Path) : Prop where
  /-- some value has the shape of the type -/
  ty : TyOk t
  /-- the value at the path has the shape of the type -/
  shape : ∀ w, st.get path = some w → shapeOk t w = true
  /-- the path lies in a cell without references when the type holds none -/
  cell : Lower.Ty.holdsRef t = false → (st.cellAt path.root).all refFree = true

theorem holdsRef_fieldTy {fs : TyList} {l : Bool} {k : Nat} {t : Ty}
    (hs : Lower.Ty.holdsRef (.struct fs l) = false) (hk : fs.get? k = some t) :
    Lower.Ty.holdsRef t = false :=
  holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hs) hk

/-- Selecting one more field or element of a path selects it in the value at the path. -/
theorem State.get_snoc (st : State) (path : Path) (k : Nat) :
    st.get { path with sel := path.sel ++ [k] } = (st.get path).bind (·.get [k]) := by
  simp only [State.get_eq, Val.get_append]
  cases st.cellAt path.root <;> rfl

/-- The value at the path a place resolves to has the shape of the place's type, and lies in a
cell without references when the type holds none. -/
theorem resolve_placeAt {g : Ghost} {live : List Nat} {st : State} {width : Width}
    (hinv : g.Inv live st) :
    ∀ {p : Place} {t : Ty} {path : Path}, Check.placeTy g.ctx p = .ok t →
      p.resolve width st = some path → PlaceAt st t path
  | .var idx, t, path, ht, hp => by
    -- a variable's cell has the shape of its type
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at ht
    cases hvar : g.ctx.vars[idx]? with
    | none => simp [hvar, bind, Except.bind] at ht
    | some var =>
      simp only [hvar, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
      subst ht
      have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
      simp only [Place.resolve] at hp
      split at hp
      · cases hp
        rename_i hlt
        have hroot : st.cells.length - 1 - idx = g.base + level g.ctx idx := by
          rw [hinv.len]; unfold level; omega
        have hcell : st.cellAt (g.base + level g.ctx idx) = st.cells[idx]? :=
          cellAt_var hinv.len hidx
        cases hv : st.cells[idx]? with
        | none => simp at hv; omega
        | some v =>
          have hshape := hinv.shapes _ _ v (Ghost.varTy_level hvar) (by rw [hcell, hv])
          refine ⟨.of_shapeOk hshape, fun w hw => ?_, fun hr => ?_⟩
          · simp only [State.get_eq, hroot, hcell, hv, Option.bind_some, Val.get,
              Option.some.injEq] at hw
            subst hw
            exact hshape
          · simp [hroot, hcell, hv, refFree_of_shapeOk hr hshape]
      · cases hp
  | .field base k, t, path, ht, hp => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    simp only [Place.resolve] at hp
    split at hp
    · rename_i bp hbp
      cases hp
      have ih := resolve_placeAt hinv htb hbp
      split at ht
      · rename_i fs l
        split at ht
        · rename_i t' hk
          rw [pure_eq_ok ht]
          have hget := State.get_snoc st bp k
          rcases ih.ty.struct with ⟨a, b, hpair, ha, hb⟩ | hfree
          · -- a field of a pair of references is a reference
            obtain ⟨rfl, rfl⟩ := refPair_eq hpair
            have hfield : ∀ p q : Path, ((Val.agg [.ref p, .ref q]).get [k]).all (shapeOk t') :=
              by
                intro p q
                rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.get, shapeOk, ha, hb]
            refine ⟨?_, fun w hw => ?_, fun hr => ?_⟩
            · rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, ha]⟩
              · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, hb]⟩
            · rw [hget] at hw
              cases hwb : st.get bp with
              | none => simp [hwb] at hw
              | some wb =>
                rw [hwb, Option.bind_some] at hw
                obtain ⟨_, _, p, q, rfl⟩ := shapeOk_pair (ih.shape wb hwb)
                have := hfield p q
                rw [hw] at this
                simpa using this
            · rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hr
          · -- a part of a value without references holds none
            have ht' := holdsRef_fieldTy hfree hk
            refine ⟨⟨.unit, shapeOk_of_refFree ht' rfl⟩, fun w hw => ?_, fun _ => ih.cell hfree⟩
            rw [hget] at hw
            cases hwb : st.get bp with
            | none => simp [hwb] at hw
            | some wb =>
              rw [hwb, Option.bind_some] at hw
              exact shapeOk_of_refFree ht' (get_refFree (refFree_of_shapeOk hfree
                (ih.shape wb hwb)) hw)
        · exact absurd ht throw_ne_ok
      · exact absurd ht throw_ne_ok
    · cases hp
  | .index base a, t, path, ht, hp => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    have ht := expectAtom_bind ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    simp only [Place.resolve] at hp
    split at hp
    · rename_i bp i hbp hi
      have ih := resolve_placeAt hinv htb hbp
      split at ht
      next elem n =>
        -- an element of an array without references holds none
        rw [pure_eq_ok ht]
        have hfree := ih.ty.arr
        have he : Lower.Ty.holdsRef elem = false := by simpa [Lower.Ty.holdsRef] using hfree
        split at hp
        next elems helems =>
          split at hp
          · cases hp
            refine ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun w hw => ?_, fun _ => ih.cell hfree⟩
            have hwb := refFree_of_shapeOk hfree (ih.shape _ helems)
            rw [State.get_snoc, helems, Option.bind_some] at hw
            exact shapeOk_of_refFree he (get_refFree hwb hw)
          · cases hp
        next array start len hsl =>
          have := refFree_of_shapeOk hfree (ih.shape _ hsl)
          simp [refFree, pointsBelow] at this
        next => cases hp
      next ex elem =>
        -- an element of a slice lies in the cell the slice points at
        rw [pure_eq_ok ht]
        split at hp
        next elems helems =>
          obtain ⟨_, _, _, _, h⟩ := shapeOk_slice (ih.shape _ helems)
          cases h
        next array start len hsl =>
          have he := (shapeOk_slice (ih.shape _ hsl)).1
          split at hp
          · cases hp
            have hcell : (st.cellAt array.root).all refFree = true :=
              hinv.get_pointsAt hsl ⟨[], ⟨array, some (start, len)⟩⟩ (by simp [held])
            refine ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun w hw => ?_, fun _ => hcell⟩
            rw [State.get_eq] at hw
            cases hc : st.cellAt array.root with
            | none => simp [hc] at hw
            | some cell =>
              simp only [hc, Option.bind_some] at hw
              rw [hc] at hcell
              exact shapeOk_of_refFree he (get_refFree (by simpa using hcell) hw)
          · cases hp
        next => cases hp
      next => exact absurd ht throw_ne_ok
    · cases hp
  | .deref base, t, path, ht, hp => by
    -- a dereference lands in the cell the reference points at
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    simp only [Place.resolve] at hp
    split at hp
    · rename_i bp hbp
      have ih := resolve_placeAt hinv htb hbp
      split at ht
      · rename_i ex target
        rw [pure_eq_ok ht]
        split at hp
        · rename_i tp htp
          have he := (shapeOk_ref (ih.shape _ htp)).1
          simp only [Option.some.injEq] at hp
          rw [← hp]
          have hcell : (st.cellAt tp.root).all refFree = true :=
            hinv.get_pointsAt htp ⟨[], ⟨tp, none⟩⟩ (by simp [held])
          refine ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun w hw => ?_, fun _ => hcell⟩
          rw [State.get_eq] at hw
          cases hc : st.cellAt tp.root with
          | none => simp [hc] at hw
          | some cell =>
            simp only [hc, Option.bind_some] at hw
            rw [hc] at hcell
            exact shapeOk_of_refFree he (get_refFree (by simpa using hcell) hw)
        · cases hp
      · exact absurd ht throw_ne_ok
    · cases hp

end Millipede.Borrow.NoAlias

module

public import Millipede.Compile.BorrowSoundParts

/-!
# The types of values and stores

`Millipede.Compile.TypeSoundExp` proves that evaluation keeps the types the checks give a body.
This file says what it is for a value and a store to be of their types on x86-64.

A value without references fits its type, `Fits`, when it has an encoding: it is of the type, and
each of its numbers and enum tags fits its word. A reference or a slice is a path into the store,
and it is of its type, `RefOk`, when the type of the cell it names selects the target's type along
the path, `Ty.select`. Whether a reference is of its type is so a fact about the types of the
cells and not about their values, which every write keeps. A store is of the types `tys`, one per
cell from the oldest, when each cell is of its type and a reference it holds names an older cell,
`StoreOk`; `StoreOk.get` and `StoreOk.set` read and write a place a path of a type names.

What a function is given and gives back fits its signature, `ArgsFit` and `FinalsFit`, and a
meaning that gives back what fits its signature whenever it is given what does, `MeaningFits`, is
what the theorem of a function assumes of its callees and proves of itself.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (refFree pointsBelow allPointBelow)

/-! ## Values that fit a type -/

/-- A value fits a type when it has an encoding at `width`: it is of the type, it holds no
reference, and each of its numbers and enum tags fits its word. This is a `Prop`. -/
public abbrev Fits (ty : Ty) (v : Val) (width : Width := .w64) : Prop :=
  (ty.encode width v).isSome = true

/-- Values fit a list of types, one each. This is a `Prop`. -/
@[expose] public def FieldsFit : TyList → List Val → (width : Width := .w64) → Prop
  | .nil, vs, _ => vs = []
  | .cons t ts, v :: vs, width => Fits t v width ∧ FieldsFit ts vs width
  | .cons _ _, [], _ => False

private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome = true ↔ ∀ x ∈ l, (f x).isSome = true
  | [] => by simp
  | x :: xs => by
    have rest := mapM_isSome (f := f) (l := xs)
    rcases fx : f x with _ | y <;> rcases mapped : List.mapM f xs with _ | ys <;>
      simp_all [List.mapM_cons]

private theorem encodeFields_isSome (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat),
      (fields.encodeFields width vs offset).isSome = true ↔ FieldsFit fields vs width
  | .nil, [], _ | .nil, _ :: _, _ | .cons _ _, [], _ => by simp [TyList.encodeFields, FieldsFit]
  | .cons t ts, v :: vs, offset => by
    have rest := encodeFields_isSome width ts vs (Layout.roundUp offset (t.align width) + t.size width)
    simp only [TyList.encodeFields, FieldsFit, Fits, ← rest]
    cases t.encode width v <;> cases ts.encodeFields width vs _ <;> simp

private theorem encodeAt_isSome (width : Width) :
    ∀ (payloads : TyList) (tag : Nat) (v : Val),
      (payloads.encodeAt width tag v).isSome = true ↔
        ∃ t, payloads.get? tag = some t ∧ Fits t v width
  | .nil, _, _ => by simp [TyList.encodeAt, TyList.get?]
  | .cons _ _, 0, _ => by simp [TyList.encodeAt, TyList.get?]
  | .cons _ ts, k + 1, v => by simp [TyList.encodeAt, TyList.get?, encodeAt_isSome width ts k v]

public theorem fits_unit {width : Width} {v : Val} : Fits .unit v width ↔ v = .unit := by
  cases v <;> simp [Fits, Ty.encode]

public theorem fits_scalar {width : Width} {s : Scalar} {v : Val} :
    Fits (.scalar s) v width ↔ ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v with
  | scalar s' n =>
    by_cases h : s = s' ∧ n < s.size width
    · rcases h with ⟨rfl, lt⟩; simp [Fits, Ty.encode, lt]
    · simp only [Fits, Ty.encode, h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff,
        not_exists, not_and]
      rintro m h'; cases h'; exact fun lt => h ⟨rfl, lt⟩
  | _ => simp [Fits, Ty.encode]

public theorem fits_arr {width : Width} {elem : Ty} {len : Nat} {v : Val} :
    Fits (.arr elem len) v width ↔
      ∃ vs, v = .agg vs ∧ vs.length = len ∧ ∀ x ∈ vs, Fits elem x width := by
  cases v <;> simp only [Fits, Ty.encode] <;> try split
  all_goals simp_all [Option.isSome_map, mapM_isSome]

public theorem fits_struct {width : Width} {fields : TyList} {linear : Bool} {v : Val} :
    Fits (.struct fields linear) v width ↔ ∃ vs, v = .agg vs ∧ FieldsFit fields vs width := by
  cases v <;> simp [Fits, Ty.encode, Option.isSome_map, encodeFields_isSome]

public theorem fits_enum {width : Width} {payloads : TyList} {linear : Bool} {v : Val} :
    Fits (.enum payloads linear) v width ↔
      ∃ tag p t,
        v = .enum tag p ∧ tag < 2 ^ width.bits ∧ payloads.get? tag = some t ∧ Fits t p width := by
  cases v with
  | enum tag p =>
    by_cases ht : tag < 2 ^ width.bits
    · simp only [Fits, Ty.encode, ht, ↓reduceIte, Option.isSome_map, encodeAt_isSome]
      exact
        ⟨fun ⟨t, h⟩ => ⟨tag, p, t, rfl, ht, h⟩, fun ⟨_, _, t, h, _, h'⟩ => by
          cases h; exact ⟨t, h'⟩⟩
    · simp only [Fits, Ty.encode, ht, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists, not_and]
      rintro _ _ _ h'; cases h'; exact fun h => absurd h ht
  | _ => simp [Fits, Ty.encode]

public theorem Fits.refFree {width : Width} {ty : Ty} {v : Val} (fits : Fits ty v width) :
    refFree v = true := by
  obtain ⟨bytes, encoded⟩ := Option.isSome_iff_exists.mp fits
  exact Borrow.NoAlias.encode_refFree _ ty v bytes encoded

public theorem FieldsFit.get {width : Width} :
    ∀ {fields : TyList} {vs : List Val} {k : Nat} {t : Ty},
      FieldsFit fields vs width → fields.get? k = some t → ∃ x, vs[k]? = some x ∧ Fits t x width
  | .nil, _, _, _, _, found => by simp [TyList.get?] at found
  | .cons _ _, [], _, _, fit, _ => fit.elim
  | .cons _ _, _ :: _, 0, _, fit, found => by
    simp only [TyList.get?, Option.some.injEq] at found; subst found; exact ⟨_, rfl, fit.1⟩
  | .cons _ ts, _ :: _, k + 1, _, fit, found => by
    simpa using FieldsFit.get (fields := ts) fit.2 found

public theorem FieldsFit.set {width : Width} :
    ∀ {fields : TyList} {vs : List Val} {k : Nat} {t : Ty} {x : Val},
      FieldsFit fields vs width → fields.get? k = some t → Fits t x width →
        FieldsFit fields (vs.set k x) width
  | .nil, _, _, _, _, _, found, _ => by simp [TyList.get?] at found
  | .cons _ _, [], _, _, _, fit, _, _ => fit.elim
  | .cons _ _, _ :: _, 0, _, _, fit, found, fits => by
    simp only [TyList.get?, Option.some.injEq] at found; subst found; exact ⟨fits, fit.2⟩
  | .cons _ ts, _ :: _, k + 1, _, _, fit, found, fits =>
    ⟨fit.1, FieldsFit.set (fields := ts) fit.2 found fits⟩

/-! ## Selecting a part of a type -/

/-- The type of the part that the selectors `sel` select in a value of type `ty`: a field of a
public structure or an element of an array within its length, and none past any other type. -/
@[expose] public def _root_.Millipede.Core.Ty.select : Ty → List Nat → Option Ty
  | ty, [] => some ty
  | .struct fields _, k :: rest =>
    match fields.get? k with
    | some field => field.select rest
    | none => none
  | .arr elem len, k :: rest => if k < len then elem.select rest else none
  | _, _ :: _ => none
termination_by _ sel => sel.length

private theorem select_append :
    ∀ (ty : Ty) (a b : List Nat), ty.select (a ++ b) = (ty.select a).bind (·.select b)
  | ty, [], b => by simp [Ty.select]
  | ty, k :: a, b => by
    cases ty <;> simp only [List.cons_append, Ty.select, Option.bind_none]
    · split <;> simp [select_append _ a b]
    · split <;> simp [select_append _ a b]

/-- A part of a type without references holds none. -/
private theorem select_noRef :
    ∀ {ty : Ty} {sel : List Nat} {part : Ty},
      Lower.Ty.holdsRef ty = false → ty.select sel = some part → Lower.Ty.holdsRef part = false
  | ty, [], part, noRef, found => by
    simp only [Ty.select, Option.some.injEq] at found; subst found; exact noRef
  | ty, k :: rest, part, noRef, found => by
    cases ty <;> simp only [Ty.select] at found <;> try cases found
    · split at found
      · exact select_noRef (by simpa [Lower.Ty.holdsRef] using noRef) found
      · cases found
    · split at found
      · exact select_noRef (Borrow.NoAlias.holdsRef_fieldTy noRef ‹_›) found
      · cases found

/-- The part of a value that fits a type, that the type selects, fits the part's type. -/
public theorem Fits.get {width : Width} :
    ∀ {sel : List Nat} {ty part : Ty} {v : Val},
      ty.select sel = some part → Fits ty v width → ∃ w, v.get sel = some w ∧ Fits part w width
  | [], ty, part, v, found, fits => by
    simp only [Ty.select, Option.some.injEq] at found; subst found; exact ⟨v, rfl, fits⟩
  | k :: rest, ty, part, v, found, fits => by
    cases ty <;> simp only [Ty.select] at found <;> try cases found
    · split at found
      · obtain ⟨vs, rfl, length, fit⟩ := fits_arr.mp fits
        have lt : k < vs.length := by omega
        simpa [Val.get, List.getElem?_eq_getElem lt] using
          Fits.get found (fit _ (List.getElem_mem lt))
      · cases found
    · split at found
      · obtain ⟨vs, rfl, fit⟩ := fits_struct.mp fits
        obtain ⟨x, hx, fx⟩ := fit.get ‹_›
        simpa [Val.get, hx] using Fits.get found fx
      · cases found

/-- Writing a part of a value that fits a type with a value that fits the part's type keeps the
value fitting its type. -/
public theorem Fits.set {width : Width} :
    ∀ {sel : List Nat} {ty part : Ty} {v w : Val},
      ty.select sel = some part → Fits ty v width → Fits part w width →
        ∃ v', v.set sel w = some v' ∧ Fits ty v' width
  | [], ty, part, v, w, found, _, fits => by
    simp only [Ty.select, Option.some.injEq] at found; subst found; exact ⟨w, rfl, fits⟩
  | k :: rest, ty, part, v, w, found, fitsV, fitsW => by
    cases ty <;> simp only [Ty.select] at found <;> try cases found
    · split at found
      · obtain ⟨vs, rfl, length, fit⟩ := fits_arr.mp fitsV
        have lt : k < vs.length := by omega
        obtain ⟨x', hx', fx'⟩ := Fits.set found (fit _ (List.getElem_mem lt)) fitsW
        refine
          ⟨.agg (vs.set k x'), by simp [Val.set, List.getElem?_eq_getElem lt, hx'],
            fits_arr.mpr ⟨_, rfl, by simpa using length, fun y member => ?_⟩⟩
        rcases List.mem_or_eq_of_mem_set member with member | rfl
        · exact fit y member
        · exact fx'
      · cases found
    · split at found
      · obtain ⟨vs, rfl, fit⟩ := fits_struct.mp fitsV
        obtain ⟨x, hx, fx⟩ := fit.get ‹_›
        obtain ⟨x', hx', fx'⟩ := Fits.set found fx fitsW
        exact
          ⟨.agg (vs.set k x'), by simp [Val.set, hx, hx'],
            fits_struct.mpr ⟨_, rfl, fit.set ‹_› fx'⟩⟩
      · cases found

/-! ## References and slices -/

/-- A path names a place of type `ty` in a store whose cells have the types `tys`, oldest first:
its cell is below level `bound`, and the cell's type selects `ty` along the path. This is a
`Prop`. -/
@[expose] public def PathTo (tys : List Ty) (bound : Nat) (path : Path) (ty : Ty) : Prop :=
  path.root < bound ∧ ∃ root, tys[path.root]? = some root ∧ root.select path.sel = some ty

/-- A reference or a slice is of its type in a store of the types `tys`, from a cell above level
`bound`: it names a place of its target's type, or a run inside an array of its element type,
whose types hold no reference, and a slice's length fits a word. This is a `Prop`. -/
@[expose] public def RefOk (tys : List Ty) (bound : Nat) :
    Ty → Val → (width : Width := .w64) → Prop
  | .ref _ target, .ref path, _ =>
    Lower.Ty.holdsRef target = false ∧ PathTo tys bound path target
  | .slice _ elem, .slice array start len, width =>
    Lower.Ty.holdsRef elem = false ∧
      len < 2 ^ width.bits ∧ ∃ n, start + len ≤ n ∧ PathTo tys bound array (.arr elem n)
  | _, _, _ => False

/-- A value is of its type in a store of the types `tys`, from a cell above level `bound`: a value
of a type without references fits it, and one of a type that holds references is a reference or a
slice of its type, or a pair of them from a double borrow. This is a `Prop`. -/
public def ValOk (tys : List Ty) (bound : Nat) (ty : Ty) (v : Val) (width : Width := .w64) :
    Prop :=
  if Lower.Ty.holdsRef ty then
    RefOk tys bound ty v width ∨
      ∃ a b x y,
        ty = .struct (.cons a (.cons b .nil)) false ∧
          v = .agg [x, y] ∧ RefOk tys bound a x width ∧ RefOk tys bound b y width
  else Fits ty v width

public theorem valOk_ref {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (holds : Lower.Ty.holdsRef ty = true) :
    ValOk tys bound ty v width ↔
      RefOk tys bound ty v width ∨
        ∃ a b x y,
          ty = .struct (.cons a (.cons b .nil)) false ∧
            v = .agg [x, y] ∧ RefOk tys bound a x width ∧ RefOk tys bound b y width := by
  simp only [ValOk, holds, ↓reduceIte]

private theorem valOk_fits {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) : ValOk tys bound ty v width ↔ Fits ty v width := by
  simp only [ValOk, noRef, Bool.false_eq_true, ↓reduceIte]

public theorem ValOk.of_fits {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) (fits : Fits ty v width) :
    ValOk tys bound ty v width :=
  (valOk_fits noRef).mpr fits

public theorem ValOk.fits {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) (ok : ValOk tys bound ty v width) :
    Fits ty v width :=
  (valOk_fits noRef).mp ok

public theorem RefOk.holdsRef {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : RefOk tys bound ty v width) : Lower.Ty.holdsRef ty = true := by
  cases ty <;>
    first
    | rfl
    | cases v <;> cases ok

public theorem RefOk.select {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : RefOk tys bound ty v width) (k : Nat) (rest : List Nat) :
    ty.select (k :: rest) = none := by
  cases ty <;>
    first
    | (unfold Ty.select; rfl)
    | cases v <;> cases ok

public theorem ValOk.of_refOk {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : RefOk tys bound ty v width) : ValOk tys bound ty v width :=
  (valOk_ref ok.holdsRef).mpr (.inl ok)

/-- A path that names a cell below `bound'` names the same place in types that agree below it. -/
public theorem PathTo.move {tys tys' : List Ty} {bound bound' : Nat} {path : Path} {ty : Ty}
    (to : PathTo tys bound path ty) (below : path.root < bound')
    (same : ∀ i < bound', tys[i]? = tys'[i]?) : PathTo tys' bound' path ty := by
  obtain ⟨-, root, found, sel⟩ := to
  exact ⟨below, root, (same _ below) ▸ found, sel⟩

public theorem RefOk.move {width : Width} {tys tys' : List Ty} {bound bound' : Nat} {ty : Ty}
    {v : Val} (ok : RefOk tys bound ty v width)
    (below : bound ≤ bound' ∨ pointsBelow bound' v = true)
    (same : ∀ i < bound', tys[i]? = tys'[i]?) : RefOk tys' bound' ty v width := by
  cases ty <;>
    first
    | (cases v <;> cases ok; done)
    | cases v <;> simp only [RefOk] at ok ⊢
  · exact
      ⟨ok.1,
        ok.2.move
          (by
            have := ok.2.1; simp [pointsBelow] at below; omega)
          same⟩
  · obtain ⟨noRef, short, n, fits, to⟩ := ok
    exact
      ⟨noRef, short, n, fits,
        to.move
          (by
            have := to.1; simp [pointsBelow] at below; omega)
          same⟩

/-- A value of its type stays of its type in types that agree below a level `bound'`, when it
holds only references below that level. -/
public theorem ValOk.move {width : Width} {tys tys' : List Ty} {bound bound' : Nat} {ty : Ty}
    {v : Val} (ok : ValOk tys bound ty v width)
    (below : bound ≤ bound' ∨ pointsBelow bound' v = true)
    (same : ∀ i < bound', tys[i]? = tys'[i]?) : ValOk tys' bound' ty v width := by
  cases holds : Lower.Ty.holdsRef ty
  · exact .of_fits holds (ok.fits holds)
  rw [valOk_ref holds] at ok ⊢
  rcases ok with ok | ⟨a, b, x, y, rfl, rfl, okA, okB⟩
  · exact .inl (ok.move below same)
  · simp only [pointsBelow, allPointBelow, Bool.and_eq_true] at below
    exact
      .inr
        ⟨a, b, x, y, rfl, rfl, okA.move (below.imp id (·.1)) same,
          okB.move (below.imp id (·.2.1)) same⟩

private theorem RefOk.select_eq {width : Width} {tys : List Ty} {bound : Nat} {t ty : Ty}
    {z : Val} {sel : List Nat} (ok : RefOk tys bound t z width) (found : t.select sel = some ty) :
    sel = [] ∧ t = ty := by
  rcases sel with _ | ⟨j, r⟩
  · simp only [Ty.select, Option.some.injEq] at found; exact ⟨rfl, found⟩
  · simp [ok.select] at found

private theorem ValOk.select_ref {width : Width} {tys : List Ty} {bound : Nat} {root ty : Ty}
    {v : Val} {k : Nat} {rest : List Nat} (ok : ValOk tys bound root v width)
    (holds : Lower.Ty.holdsRef root = true) (found : root.select (k :: rest) = some ty) :
    ∃ x, v.get (k :: rest) = some x ∧ RefOk tys bound ty x width := by
  rw [valOk_ref holds] at ok
  rcases ok with ok | ⟨a, c, x, y, rfl, rfl, okA, okC⟩
  · simp [ok.select] at found
  · rcases k with _ | _ | k <;> simp [Ty.select, TyList.get?, Val.get] at found ⊢
    · obtain ⟨rfl, rfl⟩ := okA.select_eq found; exact ⟨x, rfl, okA⟩
    · obtain ⟨rfl, rfl⟩ := okC.select_eq found; exact ⟨y, rfl, okC⟩

/-- The part of a value of its type that the type selects is of the part's type. -/
public theorem ValOk.get {width : Width} {tys : List Ty} {bound : Nat} {root ty : Ty} {v : Val}
    {sel : List Nat} (ok : ValOk tys bound root v width) (found : root.select sel = some ty) :
    ∃ w, v.get sel = some w ∧ ValOk tys bound ty w width := by
  cases holds : Lower.Ty.holdsRef root
  · obtain ⟨w, got, fits⟩ := Fits.get found (ok.fits holds)
    exact ⟨w, got, .of_fits (select_noRef holds found) fits⟩
  rcases sel with _ | ⟨k, rest⟩
  · simp only [Ty.select, Option.some.injEq] at found; subst found; exact ⟨v, rfl, ok⟩
  · obtain ⟨w, got, ref⟩ := ok.select_ref holds found
    exact ⟨w, got, .of_refOk ref⟩

/-- A place without references lies in a cell whose type holds none. -/
private theorem ValOk.root_noRef {width : Width} {tys : List Ty} {bound : Nat} {root ty : Ty}
    {v : Val} {sel : List Nat} (ok : ValOk tys bound root v width)
    (found : root.select sel = some ty) (noRef : Lower.Ty.holdsRef ty = false) :
    Lower.Ty.holdsRef root = false := by
  cases holds : Lower.Ty.holdsRef root
  · rfl
  rcases sel with _ | ⟨k, rest⟩
  · simp only [Ty.select, Option.some.injEq] at found; subst found; simp_all
  · obtain ⟨_, -, ref⟩ := ok.select_ref holds found
    exact absurd ref.holdsRef (by simp [noRef])

/-! ## Stores -/

/-- A store is of the types `tys`, one per cell from the oldest: each cell's value is of its type,
and a reference it holds names an older cell. This is proof-only evidence. -/
public structure StoreOk (tys : List Ty) (st : State) (width : Width := .w64) : Prop where
  /-- one type per cell -/
  length : st.cells.length = tys.length
  /-- each cell is of its type, its references naming older cells -/
  cells : ∀ level ty v, tys[level]? = some ty → st.cellAt level = some v → ValOk tys level ty v width

private theorem cellAt_some {st : State} {level : Nat} (lt : level < st.cells.length) :
    ∃ v, st.cellAt level = some v := by
  simp only [State.cellAt, lt, ↓reduceIte]
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- The value at a path of a type is of that type. -/
public theorem StoreOk.get {width : Width} {tys : List Ty} {st : State} {bound : Nat} {path : Path}
    {ty : Ty} (store : StoreOk tys st width) (to : PathTo tys bound path ty)
    (le : bound ≤ tys.length) : ∃ w, st.get path = some w ∧ ValOk tys tys.length ty w width := by
  obtain ⟨lt, root, found, selected⟩ := to
  obtain ⟨cell, cellIs⟩ :=
    cellAt_some (st := st) (level := path.root)
      (by
        rw [store.length]; omega)
  obtain ⟨w, got, ok⟩ := (store.cells _ _ _ found cellIs).get selected
  exact ⟨w, by simp [State.get, cellIs, got], ok.move (.inl (by omega)) (fun _ _ => rfl)⟩

/-- Writing a value that fits at a path of a type without references keeps the store's types. -/
public theorem StoreOk.set {width : Width} {tys : List Ty} {st st' : State} {bound : Nat}
    {path : Path} {ty : Ty} {w : Val} (store : StoreOk tys st width)
    (to : PathTo tys bound path ty) (noRef : Lower.Ty.holdsRef ty = false)
    (fits : Fits ty w width) (written : st.set path w = some st') : StoreOk tys st' width := by
  obtain ⟨-, root, found, selected⟩ := to
  unfold State.set at written
  split at written <;> (try split at written) <;> cases written
  rename_i cell cellIs _ cell' setIs
  have ok := store.cells _ _ _ found cellIs
  have rootNoRef := ok.root_noRef selected noRef
  obtain ⟨cell'', setIs', fits'⟩ := Fits.set selected (ok.fits rootNoRef) fits
  rw [setIs] at setIs'; cases setIs'
  have lt : path.root < st.cells.length := by
    unfold State.cellAt at cellIs; split at cellIs <;> simp_all
  refine ⟨by simp [store.length], fun level t v ty' got => ?_⟩
  by_cases same : level = path.root
  · subst same
    simp only [State.cellAt, List.length_set, lt, ↓reduceIte,
      List.getElem?_set_self (by omega : st.cells.length - 1 - path.root < st.cells.length),
      Option.some.injEq] at got
    rw [found] at ty'; cases ty'; subst got
    exact .of_fits rootNoRef fits'
  · refine store.cells level t v ty' ?_
    simp only [State.cellAt, List.length_set] at got ⊢
    split at got <;> try cases got
    rename_i hlt; rw [ite_eq_left hlt, List.getElem?_set_ne (by omega)] at *; exact got

public theorem StoreOk.push {width : Width} {tys : List Ty} {st : State} {ty : Ty} {v : Val}
    (store : StoreOk tys st width) (ok : ValOk tys tys.length ty v width) :
    StoreOk (tys ++ [ty]) (st.push v) width := by
  have same : ∀ b ≤ tys.length, ∀ i < b, tys[i]? = (tys ++ [ty])[i]? := fun b le i lt => by
    rw [List.getElem?_append_left (by omega)]
  refine ⟨by simp [State.push, store.length], fun level t w found got => ?_⟩
  rw [Borrow.NoAlias.cellAt_push, store.length] at got
  split at got
  · cases got; subst_vars; simp at found; subst found
    exact ok.move (.inl (Nat.le_refl _)) (same _ (Nat.le_refl _))
  · have lt : level < tys.length := by
      have := (List.getElem?_eq_some_iff.mp found).1; simp at this; omega
    rw [List.getElem?_append_left lt] at found
    exact (store.cells _ _ _ found got).move (.inl (Nat.le_refl _)) (same _ (Nat.le_of_lt lt))

public theorem StoreOk.pop {width : Width} {tys : List Ty} {st : State} {ty : Ty}
    (store : StoreOk (tys ++ [ty]) st width) : StoreOk tys st.pop width := by
  have length := store.length
  simp only [List.length_append, List.length_singleton] at length
  refine ⟨by simp [State.pop, length], fun level t w found got => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have below : st.cellAt level = some w := by
    simp only [State.cellAt, State.pop, List.length_tail] at got ⊢
    have short : level < st.cells.length - 1 := by omega
    have short' : level < st.cells.length := by omega
    simp only [short, short', ↓reduceIte] at got ⊢
    rw [← got, List.getElem?_tail]; congr 1; omega
  exact
    (store.cells level t w
          (by
            rw [List.getElem?_append_left lt]; exact found)
          below).move
      (.inl (Nat.le_refl _)) (fun i lt' => by rw [List.getElem?_append_left (by omega)])

/-- What a value of its type is, by the form of its type. -/
public theorem ValOk.cases {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : ValOk tys bound ty v width) :
    Lower.Ty.holdsRef ty = false ∧ Fits ty v width ∨
      RefOk tys bound ty v width ∨
      ∃ a b x y,
        ty = .struct (.cons a (.cons b .nil)) false ∧
          v = .agg [x, y] ∧ RefOk tys bound a x width ∧ RefOk tys bound b y width := by
  cases holds : Lower.Ty.holdsRef ty
  · exact .inl ⟨rfl, ok.fits holds⟩
  · exact .inr ((valOk_ref holds).mp ok)

private theorem ValOk.asRefOk {width : Width} {tys : List Ty} {bound : Nat} {ty : Ty} {v : Val}
    (ok : ValOk tys bound ty v width) (holds : Lower.Ty.holdsRef ty = true)
    (single : ∀ a b, ty ≠ .pair a b) : RefOk tys bound ty v width := by
  rcases ok.cases with ⟨noRef, -⟩ | ref | ⟨a, b, _, _, h, -⟩
  · simp [holds] at noRef
  · exact ref
  · exact (single a b h).elim

private theorem ValOk.asRef {width : Width} {tys : List Ty} {bound : Nat} {ex : Bool} {target : Ty}
    {v : Val} (ok : ValOk tys bound (.ref ex target) v width) :
    RefOk tys bound (.ref ex target) v width :=
  ok.asRefOk rfl nofun

public theorem ValOk.asSlice {width : Width} {tys : List Ty} {bound : Nat} {ex : Bool} {elem : Ty}
    {v : Val} (ok : ValOk tys bound (.slice ex elem) v width) :
    RefOk tys bound (.slice ex elem) v width :=
  ok.asRefOk rfl nofun

/-! ## Scopes -/

/-- What a term is checked and run in: the checker's context and the types of the store's cells,
oldest first. This is data. -/
public structure Scope where
  /-- the checker's context -/
  check : Check.Ctx
  /-- the types of the store's cells, oldest first -/
  tys : List Ty

/-- A scope agrees with a store: the checker's variables are the youngest cells, and the store is
of the scope's types at the checker's width. This is proof-only evidence. -/
public structure Scope.Ok (scope : Scope) (st : State) : Prop where
  /-- the variables are the youngest cells -/
  vars : ∃ base, scope.tys = base ++ (scope.check.vars.map (·.ty)).reverse
  /-- the store is of the scope's types -/
  store : StoreOk scope.tys st scope.check.width

/-- A scope agrees with a store whose cells are the same. -/
public theorem Scope.Ok.cells {scope : Scope} {st st' : State} (ok : scope.Ok st)
    (same : st'.cells = st.cells) : scope.Ok st' :=
  ⟨ok.vars,
    ⟨same ▸ ok.store.length, fun level ty v found got =>
      ok.store.cells level ty v found (by simpa [State.cellAt, same] using got)⟩⟩

/-- A scope with one more variable, of type `ty`, agrees with the store with its value pushed. -/
public theorem Scope.Ok.push {scope : Scope} {st : State} {ty : Ty} {v : Val} (ok : scope.Ok st)
    (valOk : ValOk scope.tys scope.tys.length ty v scope.check.width) {check : Check.Ctx}
    (width : check.width = scope.check.width) {binder : Check.Binder}
    (vars : check.vars = ⟨ty, binder⟩ :: scope.check.vars) :
    Scope.Ok ⟨check, scope.tys ++ [ty]⟩ (st.push v) := by
  obtain ⟨base, tysIs⟩ := ok.vars
  exact ⟨⟨base, by simp [tysIs, vars]⟩, width ▸ ok.store.push valOk⟩

/-- A variable the checker knows is a cell of its type. -/
public theorem Scope.Ok.var {scope : Scope} {st : State} (ok : scope.Ok st) {idx : Nat} {var : Check.Var}
    (found : scope.check.var idx = .ok var) :
    idx < st.cells.length ∧ scope.tys[st.cells.length - 1 - idx]? = some var.ty := by
  obtain ⟨base, tysIs⟩ := ok.vars
  simp only [Check.Ctx.var] at found
  split at found <;> cases found
  rename_i found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  rw [ok.store.length, tysIs]
  simp only [List.length_append, List.length_reverse, List.length_map]
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_append_right (by omega),
    List.getElem?_reverse
      (by
        simp; omega)]
  simp [found,
    show
        scope.check.vars.length - 1 -
            (base.length + scope.check.vars.length - 1 - idx - base.length) =
          idx
        by omega]

/-- An atom of a type evaluates to a value of the type. -/
public theorem Scope.Ok.atom {scope : Scope} {st : State} (ok : scope.Ok st) {a : Atom} {ty : Ty} {v : Val}
    (typed : Check.atomTy scope.check a = .ok ty)
    (got : a.eval scope.check.width st.cells = some v) :
    ValOk scope.tys scope.tys.length ty v scope.check.width := by
  cases a with
  | var idx =>
    obtain ⟨var, found, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases Borrow.NoAlias.pure_eq_ok typed
    obtain ⟨lt, tyIs⟩ := ok.var found
    have cell : st.cellAt (st.cells.length - 1 - idx) = some v := by
      simp only [Atom.eval] at got
      simp [State.cellAt, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
        got, show st.cells.length - 1 - idx < st.cells.length by omega]
    exact
      (ok.store.cells _ _ _ tyIs cell).move
        (.inl
          (by
            rw [← ok.store.length]; omega))
        (fun _ _ => rfl)
  | lit s n =>
    simp only [Check.atomTy] at typed
    split at typed <;> cases typed
    simp only [Atom.eval] at got
    split at got
    · cases got; exact .of_fits rfl (fits_scalar.mpr ⟨n, rfl, ‹_›⟩)
    · contradiction
  | unit =>
    cases typed; cases got; exact .of_fits rfl (fits_unit.mpr rfl)

/-- The number of a scalar atom fits its type. -/
public theorem Scope.Ok.scalar {scope : Scope} {st : State} (ok : scope.Ok st) {a : Atom} {s : Scalar}
    {n : Nat} (typed : Check.atomTy scope.check a = .ok (.scalar s))
    (got : a.evalScalar scope.check.width st.cells s = some n) : n < s.size scope.check.width := by
  simp only [Atom.evalScalar] at got
  split at got <;> try cases got
  rename_i s' n' evaluated
  split at got <;> cases got; subst_vars
  obtain ⟨m, same, lt⟩ := fits_scalar.mp ((ok.atom typed evaluated).fits rfl)
  cases same; exact lt

/-- A place of a type resolves to a path that names a place of the type. -/
public theorem Scope.Ok.place {scope : Scope} {st : State} (ok : scope.Ok st) :
    ∀ (p : Place) {ty : Ty} {path : Path},
      Check.placeTy scope.check p = .ok ty →
        p.resolve scope.check.width st = some path → PathTo scope.tys scope.tys.length path ty
  | .var idx, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨var, found, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases Borrow.NoAlias.pure_eq_ok typed
    obtain ⟨lt, tyIs⟩ := ok.var found
    simp only [Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved; subst resolved
    exact
      ⟨by
        simp only; rw [← ok.store.length]; omega, var.ty, tyIs, by simp [Ty.select]⟩
  | .field base k, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨baseTy, baseTyped, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases baseResolved : base.resolve scope.check.width st <;>
      simp only [Place.resolve, baseResolved, reduceCtorEq, Option.some.injEq] at resolved
    subst resolved
    obtain ⟨lt, root, found, selected⟩ := ok.place base baseTyped baseResolved
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    cases Borrow.NoAlias.pure_eq_ok typed
    exact ⟨lt, root, found, by simp [select_append, Ty.select, *]⟩
  | .index base a, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨baseTy, baseTyped, typed⟩ :=
      Borrow.NoAlias.bind_eq_ok (Borrow.NoAlias.expectAtom_bind typed)
    simp only [Place.resolve] at resolved; split at resolved <;> try cases resolved
    rename_i basePath i baseResolved _
    have to := ok.place base baseTyped baseResolved
    obtain ⟨w, got, okW⟩ := ok.store.get to (Nat.le_refl _)
    obtain ⟨lt, root, found, selected⟩ := to
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    all_goals cases Borrow.NoAlias.pure_eq_ok typed
    all_goals rw [got] at resolved
    · rcases okW.cases with ⟨-, fits⟩ | ref | ⟨_, _, _, _, isPair, -⟩
      · obtain ⟨es, rfl, length, -⟩ := fits_arr.mp fits; simp only at resolved
        split at resolved <;> cases resolved
        exact
          ⟨lt, root, found, by simp [select_append, selected, Ty.select, length ▸ ‹i < es.length›]⟩
      · simp [RefOk] at ref
      · cases isPair
    · have ref := okW.asSlice; cases w <;> simp only [RefOk] at ref; simp only at resolved
      rename_i array start len
      obtain ⟨-, -, n, fits, arrLt, arrRoot, arrFound, arrSelected⟩ := ref
      split at resolved <;> cases resolved
      exact
        ⟨arrLt, arrRoot, arrFound, by
          simp only [select_append, arrSelected, Option.bind_some, Ty.select,
            show start + i < n by omega, ↓reduceIte]⟩
  | .deref base, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨baseTy, baseTyped, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    simp only [Place.resolve] at resolved; split at resolved <;> try cases resolved
    rename_i basePath baseResolved
    obtain ⟨w, got, okW⟩ := ok.store.get (ok.place base baseTyped baseResolved) (Nat.le_refl _)
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    cases Borrow.NoAlias.pure_eq_ok typed; rw [got] at resolved
    have ref := okW.asRef; cases w <;> simp only [RefOk] at ref; simp only at resolved;
    cases resolved
    exact ref.2

end Millipede.TypeSound

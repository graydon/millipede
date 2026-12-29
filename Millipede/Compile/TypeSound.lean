module

public import Millipede.Compile.BorrowSoundParts

/-!
# The types of values and stores

`Millipede.Compile.TypeSoundExp` proves that evaluation keeps the types the checks give a body.
This file says what it is for a value and a store to be of their types.

A value without references fits its type, `Fits`, when it has an encoding: it is of the type, and
each of its numbers and enum tags fits its word. A reference or a slice is a path into the store,
and it is of its type, `RefOk`, when the type of the cell it names selects the target's type along
the path, `Ty.select`. Whether a reference is of its type is a fact about the types of the cells
and not about their values, which every write keeps. A store is of the types `env.tys`, one per
cell from the oldest, when each cell is of its type and a reference it holds names an older cell,
`StoreOk`; `StoreOk.get` and `StoreOk.set` read and write a place a path of a type names.

`TyEnv` and `TyFrame` bundle the cell types, cell-index bound, and target word width that travel
together through `PathTo`, `RefOk`, `ValOk`, `StoreOk`, and `Scope`.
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
@[expose]
public def FieldsFit : TyList → List Val → (width : Width := .w64) → Prop
  | .nil, vs, _ => vs = []
  | .cons t ts, v :: vs, width => Fits t v width ∧ FieldsFit ts vs width
  | .cons _ _, [], _ => False

/-- Evidence that a value `v` is an array aggregate of `vs` fitting `.arr elem len` at `width`.
This is proof-only evidence. -/
public structure ArrFits (elem : Ty) (len : Nat) (v : Val) (vs : List Val) (width : Width := .w64) :
    Prop where
  /-- the value is the aggregate of `vs` -/
  valEq : v = .agg vs
  /-- the element list has length `len` -/
  lengthEq : vs.length = len
  /-- every element in `vs` fits `elem` -/
  elemsFit : ∀ x ∈ vs, Fits elem x width

/-- Evidence that a value `v` is an enum variant `(tag, payload)` fitting `.enum payloads linear`
at `width`. This is proof-only evidence. -/
public structure EnumFits (payloads : TyList) (v : Val) (tag : Nat) (payload : Val) (payloadTy : Ty)
    (width : Width := .w64) : Prop where
  /-- the value is the enum variant with `tag` and `payload` -/
  valEq : v = .enum tag payload
  /-- the tag fits in a target word -/
  tagLt : tag < 2 ^ width.bits
  /-- the payload type at `tag` is `payloadTy` -/
  payloadAt : payloads.get? tag = some payloadTy
  /-- the payload value fits `payloadTy` -/
  payloadFits : Fits payloadTy payload width

/-- A `mapM` succeeds exactly when every element maps to `some`. -/
private theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome = true ↔ ∀ x ∈ l, (f x).isSome = true
  | [] => by simp
  | x :: xs => by
    have rest := mapM_isSome (f := f) (l := xs)
    rcases fx : f x with _ | y <;> rcases mapped : List.mapM f xs with _ | ys <;>
      simp_all [List.mapM_cons]

/-- Encoding struct fields succeeds exactly when `FieldsFit` holds. -/
private theorem encodeFields_isSome (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat),
      (fields.encodeFields width vs offset).isSome = true ↔ FieldsFit fields vs width
  | .nil, [], _ | .nil, _ :: _, _ | .cons _ _, [], _ => by simp [TyList.encodeFields, FieldsFit]
  | .cons t ts, v :: vs, offset => by
    have rest :=
      encodeFields_isSome width ts vs (Layout.roundUp offset (t.align width) + t.size width)
    simp only [TyList.encodeFields, FieldsFit, Fits, ← rest]
    cases t.encode width v <;> cases ts.encodeFields width vs _ <;> simp

/-- Encoding an enum payload at `tag` succeeds exactly when the payload fits that tag's type. -/
private theorem encodeAt_isSome (width : Width) :
    ∀ (payloads : TyList) (tag : Nat) (v : Val),
      (payloads.encodeAt width tag v).isSome = true ↔
        ∃ t, payloads.get? tag = some t ∧ Fits t v width
  | .nil, _, _ => by simp [TyList.encodeAt, TyList.get?]
  | .cons _ _, 0, _ => by simp [TyList.encodeAt, TyList.get?]
  | .cons _ ts, k + 1, v => by simp [TyList.encodeAt, TyList.get?, encodeAt_isSome width ts k v]

/-- A value fits `.unit` exactly when it is `.unit`. -/
public theorem fits_unit {width : Width} {v : Val} : Fits .unit v width ↔ v = .unit := by
  cases v <;> simp [Fits, Ty.encode]

/-- A value fits `.scalar s` exactly when it is a scalar `s` whose numeral is below `s.size`. -/
public theorem fits_scalar {width : Width} {s : Scalar} {v : Val} :
    Fits (.scalar s) v width ↔ ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v with
  | scalar s' n =>
    by_cases h : s = s' ∧ n < s.size width
    · rcases h with ⟨rfl, lt⟩
      simp [Fits, Ty.encode, lt]
    · simp only [Fits, Ty.encode, h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨m, h', lt⟩
      cases h'
      exact h ⟨rfl, lt⟩
  | _ => simp [Fits, Ty.encode]

/-- A value fits `.arr elem len` exactly when `ArrFits` holds for some element list. -/
public theorem fits_arr {width : Width} {elem : Ty} {len : Nat} {v : Val} :
    Fits (.arr elem len) v width ↔ ∃ vs, ArrFits elem len v vs width := by
  constructor
  · intro h
    cases v with
    | agg vs =>
      simp only [Fits, Ty.encode] at h
      split at h
      · simp only [Option.isSome_map, mapM_isSome] at h
        exact ⟨vs, ⟨rfl, ‹_›, h⟩⟩
      · simp at h
    | _ => simp [Fits, Ty.encode] at h
  · rintro ⟨vs, arr⟩
    rw [arr.valEq]
    simp only [Fits, Ty.encode, arr.lengthEq, ↓reduceIte, Option.isSome_map, mapM_isSome]
    exact arr.elemsFit

/-- A value fits `.struct fields linear` exactly when it is an aggregate satisfying `FieldsFit`. -/
public theorem fits_struct {width : Width} {fields : TyList} {linear : Bool} {v : Val} :
    Fits (.struct fields linear) v width ↔ ∃ vs, v = .agg vs ∧ FieldsFit fields vs width := by
  cases v <;> simp [Fits, Ty.encode, Option.isSome_map, encodeFields_isSome]

/-- A value fits `.enum payloads linear` exactly when `EnumFits` holds for some variant. -/
public theorem fits_enum {width : Width} {payloads : TyList} {linear : Bool} {v : Val} :
    Fits (.enum payloads linear) v width ↔ ∃ tag p t, EnumFits payloads v tag p t width := by
  cases v with
  | enum tag p =>
    by_cases ht : tag < 2 ^ width.bits
    · simp only [Fits, Ty.encode, ht, ↓reduceIte, Option.isSome_map, encodeAt_isSome]
      constructor
      · rintro ⟨t, hat, hfit⟩
        exact ⟨tag, p, t, ⟨rfl, ht, hat, hfit⟩⟩
      · rintro ⟨_, _, t, ef⟩
        have eq := ef.valEq
        cases eq
        exact ⟨t, ef.payloadAt, ef.payloadFits⟩
    · simp only [Fits, Ty.encode, ht, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, ef⟩
      have eq := ef.valEq
      cases eq
      exact ht ef.tagLt
  | _ =>
    simp only [Fits, Ty.encode, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, ef⟩
    cases ef.valEq

/-- A value that fits a type holds no reference. -/
public theorem Fits.refFree {width : Width} {ty : Ty} {v : Val} (fits : Fits ty v width) :
    refFree v = true := by
  obtain ⟨bytes, encoded⟩ := Option.isSome_iff_exists.mp fits
  exact Borrow.NoAlias.encode_refFree _ ty v bytes encoded

/-- Reading field `k` from a struct value that satisfies `FieldsFit` yields a fitting value. -/
public theorem FieldsFit.get {width : Width} :
    ∀ {fields : TyList} {vs : List Val} {k : Nat} {t : Ty},
      FieldsFit fields vs width → fields.get? k = some t → ∃ x, vs[k]? = some x ∧ Fits t x width
  | .nil, _, _, _, _, found => by simp [TyList.get?] at found
  | .cons _ _, [], _, _, fit, _ => fit.elim
  | .cons _ _, _ :: _, 0, _, fit, found => by
    simp only [TyList.get?, Option.some.injEq] at found
    subst found
    exact ⟨_, rfl, fit.1⟩
  | .cons _ ts, _ :: _, k + 1, _, fit, found => by
    simpa using FieldsFit.get (fields := ts) fit.2 found

/-- Updating field `k` of a struct value with a fitting value preserves `FieldsFit`. -/
public theorem FieldsFit.set {width : Width} :
    ∀ {fields : TyList} {vs : List Val} {k : Nat} {t : Ty} {x : Val},
      FieldsFit fields vs width →
        fields.get? k = some t → Fits t x width → FieldsFit fields (vs.set k x) width
  | .nil, _, _, _, _, _, found, _ => by simp [TyList.get?] at found
  | .cons _ _, [], _, _, _, fit, _, _ => fit.elim
  | .cons _ _, _ :: _, 0, _, _, fit, found, fits => by
    simp only [TyList.get?, Option.some.injEq] at found
    subst found
    exact ⟨fits, fit.2⟩
  | .cons _ ts, _ :: _, k + 1, _, _, fit, found, fits =>
    ⟨fit.1, FieldsFit.set (fields := ts) fit.2 found fits⟩

/-! ## Selecting a part of a type -/

/-- The type of the part that the selectors `sel` select in a value of type `ty`: a field of a
structure or an element of an array within its length, and none past any other type. -/
@[expose]
public def _root_.Millipede.Core.Ty.select : Ty → List Nat → Option Ty
  | ty, [] => some ty
  | .struct fields _, k :: rest =>
    match fields.get? k with
    | some field => field.select rest
    | none => none
  | .arr elem len, k :: rest => if k < len then elem.select rest else none
  | _, _ :: _ => none
termination_by _ sel => sel.length

/-- Selecting along a concatenated selector list composes selection. -/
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
    simp only [Ty.select, Option.some.injEq] at found
    subst found
    exact noRef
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
    simp only [Ty.select, Option.some.injEq] at found
    subst found
    exact ⟨v, rfl, fits⟩
  | k :: rest, ty, part, v, found, fits => by
    cases ty <;> simp only [Ty.select] at found <;> try cases found
    · split at found
      · obtain ⟨vs, arr⟩ := fits_arr.mp fits
        rw [arr.valEq]
        have lt : k < vs.length := by
          have := arr.lengthEq
          omega
        simpa [Val.get, List.getElem?_eq_getElem lt] using
          Fits.get found (arr.elemsFit _ (List.getElem_mem lt))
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
      ty.select sel = some part →
        Fits ty v width → Fits part w width → ∃ v', v.set sel w = some v' ∧ Fits ty v' width
  | [], ty, part, v, w, found, _, fits => by
    simp only [Ty.select, Option.some.injEq] at found
    subst found
    exact ⟨w, rfl, fits⟩
  | k :: rest, ty, part, v, w, found, fitsV, fitsW => by
    cases ty <;> simp only [Ty.select] at found <;> try cases found
    · split at found
      · obtain ⟨vs, arr⟩ := fits_arr.mp fitsV
        rw [arr.valEq]
        have lt : k < vs.length := by
          have := arr.lengthEq
          omega
        obtain ⟨x', hx', fx'⟩ := Fits.set found (arr.elemsFit _ (List.getElem_mem lt)) fitsW
        refine
          ⟨.agg (vs.set k x'), by simp [Val.set, List.getElem?_eq_getElem lt, hx'],
            fits_arr.mpr ⟨_, ⟨rfl, by simpa using arr.lengthEq, fun y member => ?_⟩⟩⟩
        rcases List.mem_or_eq_of_mem_set member with member | rfl
        · exact arr.elemsFit y member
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

/-! ## Typing environments, frames, references, and slices -/

/-- The types of all cells in a store, oldest first, together with the target word width. This is
data. -/
public structure TyEnv where
  /-- the types of the store's cells, oldest first -/
  tys : List Ty
  /-- the target word width -/
  width : Width := .w64

/-- A typing environment together with the cell-index bound below which references must point.
This is data. -/
public structure TyFrame where
  /-- the types of the store's cells, oldest first -/
  tys : List Ty
  /-- the upper bound on cell indices referenced from this frame -/
  bound : Nat
  /-- the target word width -/
  width : Width := .w64

/-- The frame at the top of a store, where references may name any cell in `env.tys`. -/
public abbrev TyEnv.top (env : TyEnv) : TyFrame :=
  ⟨env.tys, env.tys.length, env.width⟩

/-- The frame at cell level `bound` inside `env`, where references must name older cells. -/
public abbrev TyEnv.at (env : TyEnv) (bound : Nat) : TyFrame :=
  ⟨env.tys, bound, env.width⟩

/-- A path names a place of type `ty` in `frame`: its cell is below `frame.bound`, and the cell's
type selects `ty` along the path. This is proof-only evidence. -/
public structure PathTo (frame : TyFrame) (path : Path) (ty : Ty) : Prop where
  /-- the path's root cell index is below `frame.bound` -/
  rootLt : path.root < frame.bound
  /-- the root cell exists in `frame.tys` and selects `ty` along `path.sel` -/
  selected : ∃ root, frame.tys[path.root]? = some root ∧ root.select path.sel = some ty

/-- Evidence that a slice value `(array, start, len)` is valid in `frame` for element type `elem`.
This is proof-only evidence. -/
public structure SliceRefOk (frame : TyFrame) (elem : Ty) (array : Path) (start len : Nat) :
    Prop where
  /-- the element type holds no reference -/
  noRef : Lower.Ty.holdsRef elem = false
  /-- the slice length fits in a target word -/
  lenLt : len < 2 ^ frame.width.bits
  /-- the slice lies inside an array cell of element type `elem` -/
  inArray : ∃ n, start + len ≤ n ∧ PathTo frame array (.arr elem n)

/-- A reference or a slice is of its type in `frame`: it names a place of its target's type, or a
run inside an array of its element type, whose types hold no reference, and a slice's length fits
a word. This is a `Prop`. -/
@[expose]
public def RefOk (frame : TyFrame) : Ty → Val → Prop
  | .ref _ target, .ref path => Lower.Ty.holdsRef target = false ∧ PathTo frame path target
  | .slice _ elem, .slice array start len => SliceRefOk frame elem array start len
  | _, _ => False

/-- The two reference types and values carried by a double-borrow pair. This is data. -/
public structure RefPair where
  /-- the first reference type -/
  tyA : Ty
  /-- the second reference type -/
  tyB : Ty
  /-- the first reference value -/
  valA : Val
  /-- the second reference value -/
  valB : Val

/-- Evidence that `ty` and `v` form a well-typed double-borrow pair `pair` in `frame`. This is
proof-only evidence. -/
public structure RefPairOk (frame : TyFrame) (ty : Ty) (v : Val) (pair : RefPair) : Prop where
  /-- the type is the non-linear pair struct of `pair.tyA` and `pair.tyB` -/
  tyEq : ty = .struct (.cons pair.tyA (.cons pair.tyB .nil)) false
  /-- the value is the two-element aggregate of `pair.valA` and `pair.valB` -/
  valEq : v = .agg [pair.valA, pair.valB]
  /-- the first component is a well-typed reference or slice -/
  firstOk : RefOk frame pair.tyA pair.valA
  /-- the second component is a well-typed reference or slice -/
  secondOk : RefOk frame pair.tyB pair.valB

/-- A value of a reference-free type fits its type in `frame`, while a value of a reference-bearing
type is a reference, a slice, or a pair of them from a double borrow. This is a `Prop`. -/
public def ValOk (frame : TyFrame) (ty : Ty) (v : Val) : Prop :=
  if Lower.Ty.holdsRef ty then RefOk frame ty v ∨ ∃ pair : RefPair, RefPairOk frame ty v pair
  else Fits ty v frame.width

/-- `ValOk` on a reference-bearing type reduces to `RefOk` or a `RefPairOk` witness. -/
public theorem valOk_ref {frame : TyFrame} {ty : Ty} {v : Val}
    (holds : Lower.Ty.holdsRef ty = true) :
    ValOk frame ty v ↔ RefOk frame ty v ∨ ∃ pair : RefPair, RefPairOk frame ty v pair := by
  simp only [ValOk, holds, ↓reduceIte]

/-- `ValOk` on a reference-free type reduces to `Fits`. -/
private theorem valOk_fits {frame : TyFrame} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) : ValOk frame ty v ↔ Fits ty v frame.width := by
  simp only [ValOk, noRef, Bool.false_eq_true, ↓reduceIte]

/-- A value fitting a reference-free type satisfies `ValOk`. -/
public theorem ValOk.of_fits {frame : TyFrame} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) (fits : Fits ty v frame.width) : ValOk frame ty v :=
  (valOk_fits noRef).mpr fits

/-- A value satisfying `ValOk` at a reference-free type fits that type. -/
public theorem ValOk.fits {frame : TyFrame} {ty : Ty} {v : Val}
    (noRef : Lower.Ty.holdsRef ty = false) (ok : ValOk frame ty v) : Fits ty v frame.width :=
  (valOk_fits noRef).mp ok

/-- Any type accepted by `RefOk` holds references. -/
public theorem RefOk.holdsRef {frame : TyFrame} {ty : Ty} {v : Val} (ok : RefOk frame ty v) :
    Lower.Ty.holdsRef ty = true := by
  cases ty <;>
    first
    | rfl
    | cases v <;> cases ok

/-- Selecting a non-empty path into a reference or slice type fails. -/
public theorem RefOk.select {frame : TyFrame} {ty : Ty} {v : Val} (ok : RefOk frame ty v) (k : Nat)
    (rest : List Nat) : ty.select (k :: rest) = none := by
  cases ty with
  | ref _ _
  | slice _ _ =>
    unfold Ty.select
    rfl
  | _ => cases v <;> cases ok

/-- A well-typed reference or slice satisfies `ValOk`. -/
public theorem ValOk.of_refOk {frame : TyFrame} {ty : Ty} {v : Val} (ok : RefOk frame ty v) :
    ValOk frame ty v :=
  (valOk_ref ok.holdsRef).mpr (.inl ok)

/-- A path that names a cell below `frame'.bound` names the same place in frames whose cell types
agree below `frame'.bound`. -/
public theorem PathTo.move {frame frame' : TyFrame} {path : Path} {ty : Ty}
    (to : PathTo frame path ty) (below : path.root < frame'.bound)
    (same : ∀ i < frame'.bound, frame.tys[i]? = frame'.tys[i]?) : PathTo frame' path ty := by
  obtain ⟨root, found, sel⟩ := to.selected
  refine ⟨below, root, ?_, sel⟩
  rw [← same path.root below]
  exact found

/-- Evidence for transporting `RefOk` or `ValOk` from `frame` to `frame'` for value `v`. This is
proof-only evidence. -/
public structure FrameMove (frame frame' : TyFrame) (v : Val) : Prop where
  /-- the target word width is unchanged -/
  widthEq : frame.width = frame'.width
  /-- either the bound only grows or `v` points strictly below the new bound -/
  below : frame.bound ≤ frame'.bound ∨ pointsBelow frame'.bound v = true
  /-- cell types agree below `frame'.bound` -/
  same : ∀ i < frame'.bound, frame.tys[i]? = frame'.tys[i]?

/-- A reference or slice stays well-typed across frames satisfying `FrameMove`. -/
public theorem RefOk.move {frame frame' : TyFrame} {ty : Ty} {v : Val} (ok : RefOk frame ty v)
    (mv : FrameMove frame frame' v) : RefOk frame' ty v := by
  cases ty with
  | ref _ target =>
    cases v with
    | ref path =>
      simp only [RefOk] at ok ⊢
      have lt : path.root < frame'.bound := by
        have hlt := ok.2.rootLt
        have hbelow := mv.below
        simp [pointsBelow] at hbelow
        omega
      exact ⟨ok.1, ok.2.move lt mv.same⟩
    | _ => simp only [RefOk] at ok
  | slice _ elem =>
    cases v with
    | slice array start len =>
      simp only [RefOk] at ok ⊢
      obtain ⟨n, within, to⟩ := ok.inArray
      have lt : array.root < frame'.bound := by
        have hlt := to.rootLt
        have hbelow := mv.below
        simp [pointsBelow] at hbelow
        omega
      refine ⟨ok.noRef, ?_, n, within, to.move lt mv.same⟩
      rw [← mv.widthEq]
      exact ok.lenLt
    | _ => simp only [RefOk] at ok
  | _ => cases v <;> cases ok

/-- A value of its type stays of its type across frames satisfying `FrameMove`. -/
public theorem ValOk.move {frame frame' : TyFrame} {ty : Ty} {v : Val} (ok : ValOk frame ty v)
    (mv : FrameMove frame frame' v) : ValOk frame' ty v := by
  cases holds : Lower.Ty.holdsRef ty
  · have fits : Fits ty v frame'.width := by
      rw [← mv.widthEq]
      exact ok.fits holds
    exact .of_fits holds fits
  rw [valOk_ref holds] at ok ⊢
  rcases ok with ok | ⟨pair, pairOk⟩
  · exact .inl (ok.move mv)
  · have hbelow := mv.below
    rw [pairOk.valEq] at hbelow
    simp only [pointsBelow, allPointBelow, Bool.and_eq_true] at hbelow
    exact
      .inr
        ⟨pair,
          ⟨pairOk.tyEq, pairOk.valEq,
            pairOk.firstOk.move ⟨mv.widthEq, hbelow.imp id (·.1), mv.same⟩,
            pairOk.secondOk.move ⟨mv.widthEq, hbelow.imp id (·.2.1), mv.same⟩⟩⟩

/-- Selecting along `sel` from a `RefOk` type succeeds only when `sel` is empty. -/
private theorem RefOk.select_eq {frame : TyFrame} {t ty : Ty} {z : Val} {sel : List Nat}
    (ok : RefOk frame t z) (found : t.select sel = some ty) : sel = [] ∧ t = ty := by
  rcases sel with _ | ⟨j, r⟩
  · simp only [Ty.select, Option.some.injEq] at found
    exact ⟨rfl, found⟩
  · simp [ok.select] at found

/-- Evidence for selecting a non-empty path from a reference-bearing value. This is proof-only
evidence. -/
private structure RefSelectStep (frame : TyFrame) (root ty : Ty) (v : Val) (k : Nat)
    (rest : List Nat) : Prop where
  /-- the root value is well-typed in `frame` -/
  ok : ValOk frame root v
  /-- the root type holds references -/
  holds : Lower.Ty.holdsRef root = true
  /-- selecting `k :: rest` from `root` yields `ty` -/
  found : root.select (k :: rest) = some ty

/-- Selecting a non-empty path from a reference-bearing `ValOk` value yields a `RefOk` component. -/
private theorem ValOk.select_ref {frame : TyFrame} {root ty : Ty} {v : Val} {k : Nat}
    {rest : List Nat} (step : RefSelectStep frame root ty v k rest) :
    ∃ x, v.get (k :: rest) = some x ∧ RefOk frame ty x := by
  have ok := (valOk_ref step.holds).mp step.ok
  have found := step.found
  rcases ok with ref | ⟨pair, pairOk⟩
  · simp [ref.select] at found
  · rw [pairOk.tyEq] at found
    rw [pairOk.valEq]
    rcases k with _ | _ | k <;> simp [Ty.select, TyList.get?, Val.get] at found ⊢
    · obtain ⟨rfl, rfl⟩ := pairOk.firstOk.select_eq found
      exact ⟨pair.valA, rfl, pairOk.firstOk⟩
    · obtain ⟨rfl, rfl⟩ := pairOk.secondOk.select_eq found
      exact ⟨pair.valB, rfl, pairOk.secondOk⟩

/-- The part of a value of its type that the type selects is of the part's type. -/
public theorem ValOk.get {frame : TyFrame} {root ty : Ty} {v : Val} {sel : List Nat}
    (ok : ValOk frame root v) (found : root.select sel = some ty) :
    ∃ w, v.get sel = some w ∧ ValOk frame ty w := by
  cases holds : Lower.Ty.holdsRef root
  · obtain ⟨w, got, fits⟩ := Fits.get found (ok.fits holds)
    exact ⟨w, got, .of_fits (select_noRef holds found) fits⟩
  rcases sel with _ | ⟨k, rest⟩
  · simp only [Ty.select, Option.some.injEq] at found
    subst found
    exact ⟨v, rfl, ok⟩
  · obtain ⟨w, got, ref⟩ := ValOk.select_ref ⟨ok, holds, found⟩
    exact ⟨w, got, .of_refOk ref⟩

/-- Evidence that `sel` selects a reference-free type `ty` from `root`. This is proof-only
evidence. -/
private structure PlainSelect (root ty : Ty) (sel : List Nat) : Prop where
  /-- selecting `sel` from `root` yields `ty` -/
  selected : root.select sel = some ty
  /-- the selected type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false

/-- A place without references lies in a cell whose type holds none. -/
private theorem ValOk.root_noRef {frame : TyFrame} {root ty : Ty} {v : Val} {sel : List Nat}
    (ok : ValOk frame root v) (plain : PlainSelect root ty sel) :
    Lower.Ty.holdsRef root = false := by
  cases holds : Lower.Ty.holdsRef root
  · rfl
  rcases sel with _ | ⟨k, rest⟩
  · have found := plain.selected
    simp only [Ty.select, Option.some.injEq] at found
    subst found
    have hno := plain.noRef
    rw [holds] at hno
    cases hno
  · obtain ⟨_, -, ref⟩ := ValOk.select_ref ⟨ok, holds, plain.selected⟩
    exact absurd ref.holdsRef (by simp [plain.noRef])

/-! ## Stores -/

/-- A store is of the types `env.tys`, one per cell from the oldest: each cell's value is of its
type, and a reference it holds names an older cell. This is proof-only evidence. -/
public structure StoreOk (env : TyEnv) (st : State) : Prop where
  /-- one type per cell -/
  length : st.cells.length = env.tys.length
  /-- each cell is of its type, its references naming older cells -/
  cells :
    ∀ level ty v, env.tys[level]? = some ty → st.cellAt level = some v → ValOk (env.at level) ty v

/-- Any cell level below the store's length reads `some` value. -/
private theorem cellAt_some {st : State} {level : Nat} (lt : level < st.cells.length) :
    ∃ v, st.cellAt level = some v := by
  simp only [State.cellAt, lt, ↓reduceIte]
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- The value at a path of a type is of that type. -/
public theorem StoreOk.get {env : TyEnv} {st : State} {path : Path} {ty : Ty}
    (store : StoreOk env st) (to : PathTo env.top path ty) :
    ∃ w, st.get path = some w ∧ ValOk env.top ty w := by
  have lt : path.root < env.tys.length := to.rootLt
  obtain ⟨root, found, selected⟩ := to.selected
  have ltCells : path.root < st.cells.length := by
    rw [store.length]
    exact lt
  obtain ⟨cell, cellIs⟩ := cellAt_some (st := st) (level := path.root) ltCells
  obtain ⟨w, got, ok⟩ := (store.cells _ _ _ found cellIs).get selected
  have hle : (env.at path.root).bound ≤ env.top.bound := by
    change path.root ≤ env.tys.length
    omega
  exact ⟨w, by simp [State.get, cellIs, got], ok.move ⟨rfl, .inl hle, fun _ _ => rfl⟩⟩

/-- A store write target holding the destination path, its target type, and the new value. This is
data. -/
public structure StoreWrite where
  /-- the path being written -/
  path : Path
  /-- the target type at `path` -/
  ty : Ty
  /-- the new value written to `path` -/
  val : Val

/-- Evidence that writing `w` into a store of environment `env` preserves typing. This is
proof-only evidence. -/
public structure StoreWriteOk (env : TyEnv) (w : StoreWrite) : Prop where
  /-- the path resolves to `w.ty` in `env.top` -/
  pathTo : PathTo env.top w.path w.ty
  /-- the target type holds no reference -/
  noRef : Lower.Ty.holdsRef w.ty = false
  /-- the new value fits `w.ty` at `env.width` -/
  fits : Fits w.ty w.val env.width

/-- Writing a value that fits at a path of a type without references keeps the store's types. -/
public theorem StoreOk.set {env : TyEnv} {st st' : State} {w : StoreWrite} (store : StoreOk env st)
    (writeOk : StoreWriteOk env w) (written : st.set w.path w.val = some st') :
    StoreOk env st' := by
  obtain ⟨root, found, selected⟩ := writeOk.pathTo.selected
  dsimp only [TyEnv.top] at found
  unfold State.set at written
  split at written <;> (try split at written) <;> cases written
  rename_i cell cellIs _ cell' setIs
  have ok := store.cells _ _ _ found cellIs
  have rootNoRef := ok.root_noRef ⟨selected, writeOk.noRef⟩
  obtain ⟨cell'', setIs', fits'⟩ := Fits.set selected (ok.fits rootNoRef) writeOk.fits
  rw [setIs] at setIs'
  cases setIs'
  have lt : w.path.root < st.cells.length := by
    unfold State.cellAt at cellIs
    split at cellIs <;> simp_all
  refine ⟨by simp [store.length], fun level t v ty' got => ?_⟩
  by_cases same : level = w.path.root
  · subst same
    simp only [State.cellAt, List.length_set, lt, ↓reduceIte,
      List.getElem?_set_self (by omega : st.cells.length - 1 - w.path.root < st.cells.length),
      Option.some.injEq] at got
    rw [found] at ty'
    cases ty'
    subst got
    exact .of_fits rootNoRef fits'
  · refine store.cells level t v ty' ?_
    simp only [State.cellAt, List.length_set] at got ⊢
    split at got <;> try cases got
    rename_i hlt
    rw [ite_eq_left hlt, List.getElem?_set_ne (by omega)] at *
    exact got

/-- Pushing a well-typed value extends `StoreOk` with its type. -/
public theorem StoreOk.push {env : TyEnv} {st : State} {ty : Ty} {v : Val} (store : StoreOk env st)
    (ok : ValOk env.top ty v) : StoreOk ⟨env.tys ++ [ty], env.width⟩ (st.push v) := by
  have same : ∀ b ≤ env.tys.length, ∀ i < b, env.tys[i]? = (env.tys ++ [ty])[i]? := fun b le i lt =>
    by rw [List.getElem?_append_left (by omega)]
  refine ⟨by simp [State.push, store.length], fun level t w found got => ?_⟩
  rw [Borrow.NoAlias.cellAt_push, store.length] at got
  split at got
  · cases got
    subst_vars
    simp at found
    subst found
    exact ok.move ⟨rfl, .inl (Nat.le_refl _), same _ (Nat.le_refl _)⟩
  · have lt : level < env.tys.length := by
      have h := (List.getElem?_eq_some_iff.mp found).1
      simp at h
      omega
    rw [List.getElem?_append_left lt] at found
    exact (store.cells _ _ _ found got).move ⟨rfl, .inl (Nat.le_refl _), same _ (Nat.le_of_lt lt)⟩

/-- Popping the youngest cell restricts `StoreOk` to the remaining types. -/
public theorem StoreOk.pop {env : TyEnv} {st : State} {ty : Ty}
    (store : StoreOk ⟨env.tys ++ [ty], env.width⟩ st) : StoreOk env st.pop := by
  have length := store.length
  simp only [List.length_append, List.length_singleton] at length
  refine ⟨by simp [State.pop, length], fun level t w found got => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have below : st.cellAt level = some w := by
    simp only [State.cellAt, State.pop, List.length_tail] at got ⊢
    have short : level < st.cells.length - 1 := by omega
    have short' : level < st.cells.length := by omega
    simp only [short, short', ↓reduceIte] at got ⊢
    rw [← got, List.getElem?_tail]
    congr 1
    omega
  have foundApp : (env.tys ++ [ty])[level]? = some t := by
    rw [List.getElem?_append_left lt]
    exact found
  refine (store.cells level t w foundApp below).move ⟨rfl, .inl (Nat.le_refl _), fun i lt' => ?_⟩
  dsimp only [TyEnv.at] at lt' ⊢
  rw [List.getElem?_append_left (by omega)]

/-- What a value of its type is, by the form of its type. -/
public theorem ValOk.cases {frame : TyFrame} {ty : Ty} {v : Val} (ok : ValOk frame ty v) :
    Lower.Ty.holdsRef ty = false ∧ Fits ty v frame.width ∨
      RefOk frame ty v ∨ ∃ pair : RefPair, RefPairOk frame ty v pair := by
  cases holds : Lower.Ty.holdsRef ty
  · exact .inl ⟨rfl, ok.fits holds⟩
  · exact .inr ((valOk_ref holds).mp ok)

/-- A `ValOk` value at a non-pair reference-bearing type satisfies `RefOk`. -/
private theorem ValOk.asRefOk {frame : TyFrame} {ty : Ty} {v : Val} (ok : ValOk frame ty v)
    (holds : Lower.Ty.holdsRef ty = true) (single : ∀ a b, ty ≠ .pair a b) : RefOk frame ty v := by
  rcases ok.cases with ⟨noRef, -⟩ | ref | ⟨pair, pairOk⟩
  · simp [holds] at noRef
  · exact ref
  · exact (single pair.tyA pair.tyB pairOk.tyEq).elim

/-- A `ValOk` value at a reference type satisfies `RefOk`. -/
private theorem ValOk.asRef {frame : TyFrame} {ex : Bool} {target : Ty} {v : Val}
    (ok : ValOk frame (.ref ex target) v) : RefOk frame (.ref ex target) v :=
  ok.asRefOk rfl nofun

/-- A `ValOk` value at a slice type satisfies `RefOk`. -/
public theorem ValOk.asSlice {frame : TyFrame} {ex : Bool} {elem : Ty} {v : Val}
    (ok : ValOk frame (.slice ex elem) v) : RefOk frame (.slice ex elem) v :=
  ok.asRefOk rfl nofun

/-! ## Scopes -/

/-- What a term is checked and run in: the checker's context and the types of the store's cells,
oldest first. This is data. -/
public structure Scope where
  /-- the checker's context -/
  check : Check.Ctx
  /-- the types of the store's cells, oldest first -/
  tys : List Ty

/-- The `TyEnv` of a scope. -/
public abbrev Scope.env (scope : Scope) : TyEnv :=
  ⟨scope.tys, scope.check.width⟩

/-- The top `TyFrame` of a scope. -/
public abbrev Scope.top (scope : Scope) : TyFrame :=
  scope.env.top

/-- `Scope.push` adds one variable onto both the checker context and the cell types of `scope`. -/
public abbrev Scope.push (scope : Scope) (var : Check.Var) : Scope :=
  ⟨scope.check.push var.ty var.binder, scope.tys ++ [var.ty]⟩

/-- `Scope.withLoop` sets the `inLoop` flag on `scope`'s checker context. -/
public abbrev Scope.withLoop (scope : Scope) (flag : Bool) : Scope :=
  ⟨{ scope.check with inLoop := flag }, scope.tys⟩

/-- A scope agrees with a store: the checker's variables are the youngest cells, and the store is
of the scope's types at the checker's width. This is proof-only evidence. -/
public structure Scope.Ok (scope : Scope) (st : State) : Prop where
  /-- the variables are the youngest cells -/
  vars : ∃ base, scope.tys = base ++ (scope.check.vars.map (·.ty)).reverse
  /-- the store is of the scope's types -/
  store : StoreOk scope.env st

/-- A scope agrees with a store whose cells are the same. -/
public theorem Scope.Ok.cells {scope : Scope} {st st' : State} (ok : scope.Ok st)
    (same : st'.cells = st.cells) : scope.Ok st' := by
  refine
    ⟨ok.vars,
      ⟨?_, fun level ty v found got =>
        ok.store.cells level ty v found (by simpa [State.cellAt, same] using got)⟩⟩
  rw [same]
  exact ok.store.length

/-- Changing the `inLoop` flag of a scope keeps `Scope.Ok`. -/
public theorem Scope.Ok.withLoop {scope : Scope} {st : State} (ok : scope.Ok st) (flag : Bool) :
    (scope.withLoop flag).Ok st :=
  ⟨ok.vars, ok.store⟩

/-- A scope with one more variable agrees with the store with its value pushed. -/
public theorem Scope.Ok.push {scope : Scope} {st : State} {var : Check.Var} {v : Val}
    (ok : scope.Ok st) (valOk : ValOk scope.top var.ty v) : (scope.push var).Ok (st.push v) := by
  obtain ⟨base, tysIs⟩ := ok.vars
  exact ⟨⟨base, by simp [Check.Ctx.push, tysIs]⟩, ok.store.push valOk⟩

/-- A variable the checker knows is a cell of its type. -/
public theorem Scope.Ok.var {scope : Scope} {st : State} (ok : scope.Ok st) {idx : Nat}
    {var : Check.Var} (found : scope.check.var idx = .ok var) :
    idx < st.cells.length ∧ scope.tys[st.cells.length - 1 - idx]? = some var.ty := by
  obtain ⟨base, tysIs⟩ := ok.vars
  simp only [Check.Ctx.var] at found
  split at found <;> cases found
  rename_i found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have hlen := ok.store.length
  dsimp only [Scope.env] at hlen
  rw [hlen, tysIs]
  simp only [List.length_append, List.length_reverse, List.length_map]
  refine ⟨by omega, ?_⟩
  have revIdx :
    base.length + scope.check.vars.length - 1 - idx - base.length <
      (scope.check.vars.map (·.ty)).length := by
    simp
    omega
  rw [List.getElem?_append_right (by omega), List.getElem?_reverse revIdx]
  simp [found,
    show
        scope.check.vars.length - 1 -
            (base.length + scope.check.vars.length - 1 - idx - base.length) =
          idx
        by omega]

/-- An atom together with its checked type and evaluated value. This is data. -/
public structure AtomAt where
  /-- the atom being evaluated -/
  atom : Atom
  /-- the checked type of the atom -/
  ty : Ty
  /-- the evaluated value of the atom -/
  val : Val

/-- An atom of a type evaluates to a value of the type. -/
public theorem Scope.Ok.atom {scope : Scope} {st : State} (ok : scope.Ok st) (ev : AtomAt)
    (typed : Check.atomTy scope.check ev.atom = .ok ev.ty)
    (got : ev.atom.eval scope.check.width st.cells = some ev.val) :
    ValOk scope.top ev.ty ev.val := by
  rcases ev with ⟨a, ty, v⟩
  dsimp only at typed got ⊢
  cases a with
  | var idx =>
    obtain ⟨var, found, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases Borrow.NoAlias.pure_eq_ok typed
    obtain ⟨lt, tyIs⟩ := ok.var found
    have cell : st.cellAt (st.cells.length - 1 - idx) = some v := by
      simp only [Atom.eval] at got
      simp [State.cellAt, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
        got, show st.cells.length - 1 - idx < st.cells.length by omega]
    have hlen : st.cells.length - 1 - idx ≤ scope.tys.length := by
      have h := ok.store.length
      dsimp only [Scope.env] at h
      omega
    exact (ok.store.cells _ _ _ tyIs cell).move ⟨rfl, .inl hlen, fun _ _ => rfl⟩
  | lit s n =>
    simp only [Check.atomTy] at typed
    split at typed <;> cases typed
    simp only [Atom.eval] at got
    split at got
    · cases got
      exact .of_fits rfl (fits_scalar.mpr ⟨n, rfl, ‹_›⟩)
    · contradiction
  | unit =>
    cases typed
    cases got
    exact .of_fits rfl (fits_unit.mpr rfl)

/-- A scalar atom together with its scalar type and evaluated numeral. This is data. -/
public structure ScalarAt where
  /-- the atom being evaluated -/
  atom : Atom
  /-- the scalar type of the atom -/
  scalar : Scalar
  /-- the evaluated numeral -/
  num : Nat

/-- The number of a scalar atom fits its type. -/
public theorem Scope.Ok.scalar {scope : Scope} {st : State} (ok : scope.Ok st) (ev : ScalarAt)
    (typed : Check.atomTy scope.check ev.atom = .ok (.scalar ev.scalar))
    (got : ev.atom.evalScalar scope.check.width st.cells ev.scalar = some ev.num) :
    ev.num < ev.scalar.size scope.check.width := by
  rcases ev with ⟨a, s, n⟩
  dsimp only at typed got ⊢
  simp only [Atom.evalScalar] at got
  split at got <;> try cases got
  rename_i s' n' evaluated
  split at got <;> cases got
  rename_i hs
  cases hs
  obtain ⟨m, same, lt⟩ :=
    fits_scalar.mp ((ok.atom ⟨a, .scalar s, .scalar s n⟩ typed evaluated).fits rfl)
  cases same
  exact lt

/-- Data for resolving an array or slice indexing place `.index base idx`. This is data. -/
private structure IndexPlace where
  /-- the base place being indexed -/
  base : Place
  /-- the index atom -/
  idx : Atom
  /-- the checked element type -/
  ty : Ty
  /-- the resolved target path -/
  path : Path

/-- Evidence that an array or slice indexing place `.index p.base p.idx` is typed and resolves
under `scope.Ok st`. This is proof-only evidence. -/
private structure IndexPlacePremises (scope : Scope) (st : State) (p : IndexPlace) : Prop where
  /-- the scope invariant holds for `st` -/
  ok : scope.Ok st
  /-- `Check.placeTy` accepts `.index p.base p.idx` at `p.ty` -/
  typed : Check.placeTy scope.check (.index p.base p.idx) = .ok p.ty
  /-- `.index p.base p.idx` resolves to `p.path` -/
  resolved : (Place.index p.base p.idx).resolve scope.check.width st = some p.path

/-- Resolving an array or slice index place preserves `PathTo`. -/
private theorem Scope.Ok.place_index {scope : Scope} {st : State} {p : IndexPlace}
    (pre : IndexPlacePremises scope st p)
    (ih :
      ∀ {ty path},
        Check.placeTy scope.check p.base = .ok ty →
          p.base.resolve scope.check.width st = some path → PathTo scope.top path ty) :
    PathTo scope.top p.path p.ty := by
  have ok := pre.ok
  have typed := pre.typed
  have resolved := pre.resolved
  simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
  obtain ⟨baseTy, baseTyped, typed⟩ :=
    Borrow.NoAlias.bind_eq_ok (Borrow.NoAlias.expectAtom_bind typed)
  simp only [Place.resolve] at resolved
  split at resolved <;> try cases resolved
  rename_i basePath i baseResolved _
  have to := ih baseTyped baseResolved
  obtain ⟨w, got, okW⟩ := ok.store.get to
  obtain ⟨root, found, selected⟩ := to.selected
  split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
  · rename_i elem len
    have hty : p.ty = elem := Borrow.NoAlias.pure_eq_ok typed
    rw [got] at resolved
    rcases okW.cases with ⟨-, fits⟩ | ref | ⟨_, pairOk⟩
    · obtain ⟨es, arr⟩ := fits_arr.mp fits
      rw [arr.valEq] at resolved
      simp only at resolved
      split at resolved <;> try cases resolved
      rename_i ilt
      have hpath : ⟨basePath.root, basePath.sel ++ [i]⟩ = p.path := Option.some.inj resolved
      have iLtLen : i < len := by
        rw [← arr.lengthEq]
        exact ilt
      rw [← hpath, hty]
      exact ⟨to.rootLt, root, found, by simp [select_append, selected, Ty.select, iLtLen]⟩
    · simp [RefOk] at ref
    · cases pairOk.tyEq
  · have hty := Borrow.NoAlias.pure_eq_ok typed
    rw [got] at resolved
    have ref := okW.asSlice
    cases w <;> simp only [RefOk] at ref
    simp only at resolved
    rename_i array start len
    obtain ⟨n, fits, arrTo⟩ := ref.inArray
    obtain ⟨arrRoot, arrFound, arrSelected⟩ := arrTo.selected
    split at resolved <;> try cases resolved
    have hpath : ⟨array.root, array.sel ++ [start + i]⟩ = p.path := Option.some.inj resolved
    rw [← hpath, hty]
    exact
      ⟨arrTo.rootLt, arrRoot, arrFound, by
        simp only [select_append, arrSelected, Option.bind_some, Ty.select,
          show start + i < n by omega, ↓reduceIte]⟩

/-- A place of a type resolves to a path that names a place of the type. -/
public theorem Scope.Ok.place {scope : Scope} {st : State} (ok : scope.Ok st) :
    ∀ (p : Place) {ty : Ty} {path : Path},
      Check.placeTy scope.check p = .ok ty →
        p.resolve scope.check.width st = some path → PathTo scope.top path ty
  | .var idx, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨var, found, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases Borrow.NoAlias.pure_eq_ok typed
    obtain ⟨lt, tyIs⟩ := ok.var found
    simp only [Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
    subst resolved
    have hlt : st.cells.length - 1 - idx < scope.tys.length := by
      have h := ok.store.length
      dsimp only [Scope.env] at h
      omega
    exact ⟨hlt, var.ty, tyIs, by simp [Ty.select]⟩
  | .field base k, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨baseTy, baseTyped, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    cases baseResolved : base.resolve scope.check.width st <;>
      simp only [Place.resolve, baseResolved, reduceCtorEq, Option.some.injEq] at resolved
    subst resolved
    have to := ok.place base baseTyped baseResolved
    obtain ⟨root, found, selected⟩ := to.selected
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    cases Borrow.NoAlias.pure_eq_ok typed
    exact ⟨to.rootLt, root, found, by simp [select_append, Ty.select, *]⟩
  | .index base a, ty, path, typed, resolved =>
    Scope.Ok.place_index (p := ⟨base, a, ty, path⟩) ⟨ok, typed, resolved⟩
      (fun ht hr => ok.place base ht hr)
  | .deref base, ty, path, typed, resolved => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
    obtain ⟨baseTy, baseTyped, typed⟩ := Borrow.NoAlias.bind_eq_ok typed
    simp only [Place.resolve] at resolved
    split at resolved <;> try cases resolved
    rename_i basePath baseResolved
    obtain ⟨w, got, okW⟩ := ok.store.get (ok.place base baseTyped baseResolved)
    split at typed <;> try exact absurd typed Borrow.NoAlias.throw_ne_ok
    cases Borrow.NoAlias.pure_eq_ok typed
    rw [got] at resolved
    have ref := okW.asRef
    cases w <;> simp only [RefOk] at ref
    simp only at resolved
    cases resolved
    exact ref.2

/-- Scrutinee atom and case-value list of a `switch` expression. This is data. -/
public structure SwitchHead where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the case numerals matched by the arms -/
  cases : List Nat

/-- A `switch` expression bundled into its header, case arms, and default branch. This is data. -/
public structure SwitchExpr where
  /-- the scrutinee atom and case list -/
  head : SwitchHead
  /-- the case arms -/
  arms : ExpList
  /-- the default branch -/
  dflt : Exp

end Millipede.TypeSound

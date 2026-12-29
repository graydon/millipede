module

public import Millipede.Compile.LabelSound
public import Millipede.Compile.BorrowSoundPlace
public import Millipede.Core.SemSteps

/-!
# The stores of runs the label check covers

The proof of `Millipede.LabelSound.Statement` follows a run of a function's body one term at a
time, keeping three facts about its stores against the labels the check gives the cells.

`Holds` is a fact about one run: a cell that the labels say holds no reference holds a value
without one, and a cell that holds a reference or a slice points into an older cell that holds no
reference and has its label. `Rel` relates the stores of two runs: both hold, the public cells are
equal, every cell holding a slice holds one of the same length in both, and the worlds agree on
public events. `Keeps` says that a run under a secret program counter changed no public cell, no
cell holding a reference or slice, and no event.

The lemmas here say how atoms and places read and write these stores. A place the check accepts
resolves into a cell with the label `placeLabel` gives it, and two runs that agree on the public
cells resolve a place of public labels alike.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow get_refFree)

/-! ## What cells hold -/

/-- The path a reference or slice points along. -/
@[expose]
public def _root_.Millipede.Core.Val.target : Val → Option Path
  | .ref path => some path
  | .slice path _ _ => some path
  | _ => none

/-- A target path and its target cell entry in `cells`. This is data. -/
public structure RefTarget where
  /-- the target path pointed to by the reference or slice -/
  path : Path
  /-- the target cell entry in `cells` -/
  cell : Cell

/-- Evidence that a reference or slice cell at index `idx` points into an older non-reference cell
whose sub-tree at `target.path.sel` equals `label`. This is proof-only evidence. -/
public structure RefTargetOk (cells : List Cell) (idx : Nat) (label : LabelTree) (v : Val)
    (target : RefTarget) : Prop where
  /-- the value points to `target.path` -/
  points : v.target = some target.path
  /-- `target.path.root` names an older cell below `idx` -/
  below : target.path.root + idx + 1 < cells.length
  /-- the target cell in `cells` is `target.cell` -/
  cell : cells[cells.length - 1 - target.path.root]? = some target.cell
  /-- the target cell holds no reference -/
  noRef : target.cell.ref = false
  /-- the sub-tree of `target.cell` at `target.path.sel` matches `label` -/
  labelEq : target.cell.label.atPath target.path.sel = label

/-- What the cell with index `idx`, whose label is `cell`, holds, among cells of labels `cells`,
innermost first: a value without references, or a reference or slice into an older cell that holds
no reference and whose sub-tree at `target.path.sel` is `cell.label`. This is a `Prop`. -/
@[expose]
public def CellOk (cells : List Cell) (idx : Nat) (cell : Cell) (v : Val) : Prop :=
  (cell.ref = false → refFree v = true) ∧
    (cell.ref = true → ∃ target : RefTarget, RefTargetOk cells idx cell.label v target)

/-- A store holds what the labels `cells` say of each of its cells. This is a `Prop`. -/
public structure Holds (cells : List Cell) (st : State) : Prop where
  /-- the store has a cell for each label -/
  length : st.cells.length = cells.length
  /-- each cell holds what its label says -/
  cell : ∀ idx c v, cells[idx]? = some c → st.cells[idx]? = some v → CellOk cells idx c v

/-- A function label map paired with the active cell labels, innermost first. This is data. -/
public structure RelEnv where
  /-- the function label environment -/
  labels : Callee → Option FnLabels
  /-- the cell labels, innermost first -/
  cells : List Cell

/-- The environment obtained by pushing one cell onto `env`. -/
public abbrev RelEnv.push (env : RelEnv) (c : Cell) : RelEnv :=
  ⟨env.labels, c :: env.cells⟩

/-- The stores of two runs hold what the labels `env.cells` say, agree on the public parts of cells
and on the length of every slice held by a cell, and their worlds agree on public events. This is
a `Prop`. -/
public structure Rel (env : RelEnv) (st₁ st₂ : State) : Prop where
  /-- the first store holds -/
  holds₁ : Holds env.cells st₁
  /-- the second store holds -/
  holds₂ : Holds env.cells st₂
  /-- the public parts of cells agree -/
  same :
    ∀ (idx : Nat) (c : Cell),
      env.cells[idx]? = some c →
        (c.ref = true → c.label.allSecret = false → st₁.cells[idx]? = st₂.cells[idx]?) ∧
          (c.ref = false →
            ∀ v₁ v₂, st₁.cells[idx]? = some v₁ → st₂.cells[idx]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- every cell holding a slice holds one of the same length in both runs -/
  sliceLen :
    ∀ (idx : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      st₁.cells[idx]? = some (.slice a₁ s₁ n₁) → st₂.cells[idx]? = some (.slice a₂ s₂ n₂) → n₁ = n₂
  /-- the worlds agree on public events -/
  world : publicTrace env.labels st₁.world = publicTrace env.labels st₂.world

/-- A function label map paired with cell labels and fixed-length flags, innermost first. This is
data. -/
public structure LensEnv where
  /-- the function label environment -/
  labels : Callee → Option FnLabels
  /-- the cell labels, innermost first -/
  cells : List Cell
  /-- the fixed-length flags, innermost first -/
  lens : List Bool

/-- The underlying `RelEnv` of a `LensEnv`. -/
public abbrev LensEnv.toRel (env : LensEnv) : RelEnv :=
  ⟨env.labels, env.cells⟩

/-- The environment obtained by pushing one cell and its fixed-length flag onto `env`. -/
public abbrev LensEnv.push (env : LensEnv) (c : Cell) (b : Bool) : LensEnv :=
  ⟨env.labels, c :: env.cells, b :: env.lens⟩

/-- A store relation extended with fixed-length tracking `env.lens` for local arrays and references
to them: non-reference cells flagged in `env.lens` hold arrays of equal length, and reference cells
flagged in `env.lens` hold the same root path into a target cell flagged in `env.lens`. This is
proof-only evidence. -/
public structure RelLens (env : LensEnv) (st₁ st₂ : State) : Prop where
  /-- the underlying store relation -/
  rel : Rel env.toRel st₁ st₂
  /-- every non-reference cell with a fixed length holds arrays of equal length -/
  arrLen :
    ∀ (idx : Nat) (c : Cell) (es₁ es₂ : List Val),
      env.cells[idx]? = some c →
        env.lens[idx]? = some true →
        c.ref = false →
        st₁.cells[idx]? = some (.agg es₁) →
        st₂.cells[idx]? = some (.agg es₂) → es₁.length = es₂.length
  /-- every reference cell with a fixed length holds the same reference path -/
  refLen :
    ∀ (idx : Nat) (c : Cell) (p₁ p₂ : Path),
      env.cells[idx]? = some c →
        env.lens[idx]? = some true →
        c.ref = true → st₁.cells[idx]? = some (.ref p₁) → st₂.cells[idx]? = some (.ref p₂) → p₁ = p₂
  /-- every reference cell with a fixed length points to the root of a fixed-length target cell -/
  refTarget :
    ∀ (idx : Nat) (c : Cell) (p : Path),
      env.cells[idx]? = some c →
        env.lens[idx]? = some true →
        c.ref = true →
        (st₁.cells[idx]? = some (.ref p) ∨ st₂.cells[idx]? = some (.ref p)) →
        p.root < env.cells.length ∧
          p.sel = [] ∧ env.lens[env.cells.length - 1 - p.root]? = some true

/-- A run from `st` to `st'` changed no public part of a value cell, no cell holding a reference
or slice, and no event. This is a `Prop`. -/
public structure Keeps (cells : List Cell) (st st' : State) : Prop where
  /-- the store keeps its length -/
  length : st'.cells.length = st.cells.length
  /-- the public parts of value cells and the cells holding a reference or slice are as they were -/
  same :
    ∀ (idx : Nat) (c : Cell),
      cells[idx]? = some c →
        (c.ref = true → st'.cells[idx]? = st.cells[idx]?) ∧
          (c.ref = false →
            ∀ v v', st.cells[idx]? = some v → st'.cells[idx]? = some v' → ValAgree c.label v v')
  /-- the world is as it was -/
  world : st'.world = st.world

/-! ## `ValAgree` lemmas -/

mutual
public theorem ValAgree.refl : ∀ (t : LabelTree) (v : Val), ValAgree t v v
  | .leaf _, _ => fun _ => rfl
  | .node _ fs, v => fun _ => by
    cases v with
    | agg es => exact ValAgreeList.refl fs es
    | _ => rfl
public theorem ValAgreeList.refl : ∀ (fs : List LabelTree) (es : List Val), ValAgreeList fs es es
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, e :: es => ⟨ValAgree.refl f e, ValAgreeList.refl fs es⟩
end

mutual
public theorem ValAgree.symm : ∀ {t : LabelTree} {v₁ v₂ : Val}, ValAgree t v₁ v₂ → ValAgree t v₂ v₁
  | .leaf _, _, _, h => fun s => (h s).symm
  | .node _ fs, v₁, v₂, h => fun hall => by
    have h' := h hall
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ => exact ValAgreeList.symm h'
      | _ => exact h'.symm
    | _ => cases v₂ <;> exact h'.symm
public theorem ValAgreeList.symm :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val}, ValAgreeList fs es₁ es₂ → ValAgreeList fs es₂ es₁
  | [], _, _, h => h.symm
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => h.symm
  | _ :: _, _ :: _, [], h => h.symm
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨ValAgree.symm h1, ValAgreeList.symm h2⟩
end

mutual
public theorem ValAgree.trans :
    ∀ {t : LabelTree} {v₁ v₂ v₃ : Val}, ValAgree t v₁ v₂ → ValAgree t v₂ v₃ → ValAgree t v₁ v₃
  | .leaf _, _, _, _, h₁, h₂ => fun s => (h₁ s).trans (h₂ s)
  | .node _ fs, v₁, v₂, v₃, h₁, h₂ => fun hall => by
    have h₁' := h₁ hall
    have h₂' := h₂ hall
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ =>
        cases v₃ with
        | agg es₃ => exact ValAgreeList.trans h₁' h₂'
        | _ => cases h₂'
      | _ => cases h₁'
    | _ =>
      cases v₂ <;> cases v₃ <;>
        first
        | exact h₁'.trans h₂'
        | cases h₁'
        | cases h₂'
public theorem ValAgreeList.trans :
    ∀ {fs : List LabelTree} {es₁ es₂ es₃ : List Val},
      ValAgreeList fs es₁ es₂ → ValAgreeList fs es₂ es₃ → ValAgreeList fs es₁ es₃
  | [], _, _, _, h₁, h₂ => h₁.trans h₂
  | _ :: _, [], _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | _ :: _, _ :: _, [], _, h₁, _ => by cases h₁
  | _ :: _, _ :: _, _ :: _, [], _, h₂ => by cases h₂
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨ValAgree.trans a1 b1, ValAgreeList.trans a2 b2⟩
end

public theorem ValAgree.of_allSecret :
    ∀ {t : LabelTree} {v₁ v₂ : Val}, t.allSecret = true → ValAgree t v₁ v₂
  | .leaf true, _, _, _ => fun h => by cases h
  | .node _ _, _, _, ht => fun h => by simp [ht] at h

public theorem LabelTree.not_allSecret_of_not_isSecret :
    ∀ {t : LabelTree}, t.isSecret = false → t.allSecret = false
  | .leaf false, _ => rfl
  | .node false [], _ => rfl
  | .node false (f :: _), ht => by
    simp only [LabelTree.isSecret, LabelTree.anySecretList, Bool.false_or,
      Bool.or_eq_false_iff] at ht
    simp [LabelTree.allSecret, LabelTree.allSecretList,
      LabelTree.not_allSecret_of_not_isSecret ht.1]

/-- A label tree whose leaves are all secret has `isSecret = true`. -/
private theorem isSecret_of_allSecret : ∀ {t : LabelTree}, t.allSecret = true → t.isSecret = true
  | .leaf true, _ => rfl
  | .node true _, _ => rfl
  | .node false (f :: _), ht => by
    simp only [LabelTree.allSecret, LabelTree.allSecretList, Bool.false_or, Bool.and_eq_true] at ht
    simp [LabelTree.isSecret, LabelTree.anySecretList, isSecret_of_allSecret ht.2.1]

mutual
public theorem ValAgree.eq_of_not_isSecret :
    ∀ {t : LabelTree} {v₁ v₂ : Val}, t.isSecret = false → ValAgree t v₁ v₂ → v₁ = v₂
  | .leaf false, _, _, _, h => h rfl
  | .node false fs, v₁, v₂, ht, h => by
    have h' := h (LabelTree.not_allSecret_of_not_isSecret ht)
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ =>
        simp only [LabelTree.isSecret, Bool.false_or] at ht
        rw [ValAgreeList.eq_of_not_isSecret ht h']
      | _ => cases h'
    | _ => cases v₂ <;> exact h'
public theorem ValAgreeList.eq_of_not_isSecret :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val},
      LabelTree.anySecretList fs = false → ValAgreeList fs es₁ es₂ → es₁ = es₂
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | _ :: _, _ :: _, [], _, h => h
  | f :: fs, e₁ :: es₁, e₂ :: es₂, ht, ⟨h1, h2⟩ => by
    simp only [LabelTree.anySecretList, Bool.or_eq_false_iff] at ht
    rw [ValAgree.eq_of_not_isSecret ht.1 h1, ValAgreeList.eq_of_not_isSecret ht.2 h2]
end

public theorem LabelTree.allSecret_of_le :
    ∀ {a b : LabelTree}, a.allSecret = true → LabelTree.le a b = true → b.allSecret = true
  | .leaf true, .leaf true, _, _ => rfl
  | .leaf true, .node y ys, _, hle => by simpa [LabelTree.le] using hle
  | .node x xs, .leaf y, ha, hle => by
    cases y
    · exfalso
      simp only [LabelTree.le, Bool.false_or] at hle
      have := isSecret_of_allSecret ha
      simp_all
    · rfl
  | .node x xs, .node y ys, ha, hle => by
    simp only [LabelTree.le, ha, Bool.not_true, Bool.false_and, Bool.or_false] at hle
    exact hle

mutual
/-- Value agreement is monotone with respect to `LabelTree.le`. -/
public theorem ValAgree.mono :
    ∀ {a b : LabelTree} {v₁ v₂ : Val}, LabelTree.le a b = true → ValAgree a v₁ v₂ → ValAgree b v₁ v₂
  | .leaf false, b, _, _, _, h => by
    rw [h rfl]
    exact ValAgree.refl b _
  | .leaf true, b, _, _, le, _ => ValAgree.of_allSecret (LabelTree.allSecret_of_le rfl le)
  | .node x xs, .leaf false, _, _, le, h => by
    simp only [LabelTree.le, Bool.false_or] at le
    intro _
    exact ValAgree.eq_of_not_isSecret (by simpa using le) h
  | .node _ _, .leaf true, _, _, _, _ => fun h => by cases h
  | .node x xs, .node y ys, v₁, v₂, le, h => fun hall => by
    simp only [LabelTree.le, hall, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at le
    obtain ⟨⟨hall_a, rfl⟩, hle⟩ := le
    have h' := h hall_a
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ => exact ValAgreeList.mono hle h'
      | _ => exact h'
    | _ => cases v₂ <;> exact h'
public theorem ValAgreeList.mono :
    ∀ {xs ys : List LabelTree} {es₁ es₂ : List Val},
      LabelTree.leList xs ys = true → ValAgreeList xs es₁ es₂ → ValAgreeList ys es₁ es₂
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, _, h => by
    cases h
    exact ValAgreeList.refl _ _
  | x :: xs, [], es₁, es₂, hle, h => by
    simp only [LabelTree.leList, Bool.and_eq_true, Bool.not_eq_true'] at hle
    have hsec : LabelTree.anySecretList (x :: xs) = false := by
      clear h
      induction xs generalizing x with
      | nil => simpa [LabelTree.anySecretList] using hle.1
      | cons x2 xs2
        ih =>
        simp only [LabelTree.leList, Bool.and_eq_true, Bool.not_eq_true'] at hle
        have h2 := ih x2 hle.2
        simp only [LabelTree.anySecretList, Bool.or_eq_false_iff] at h2 ⊢
        exact ⟨hle.1, h2⟩
    exact ValAgreeList.eq_of_not_isSecret hsec h
  | _ :: _, _ :: _, [], _, _, h => h
  | _ :: _, _ :: _, _ :: _, [], _, h => h
  | x :: xs, y :: ys, e₁ :: es₁, e₂ :: es₂, hle, ⟨h1, h2⟩ => by
    simp only [LabelTree.leList, Bool.and_eq_true] at hle
    exact ⟨ValAgree.mono hle.1 h1, ValAgreeList.mono hle.2 h2⟩
end

mutual
public theorem ValAgree.join :
    ∀ {a b : LabelTree} {v₁ v₂ : Val},
      ValAgree a v₁ v₂ → ValAgree b v₁ v₂ → ValAgree (a.join b) v₁ v₂
  | .leaf false, b, _, _, _, hb => by simpa [LabelTree.join] using hb
  | .leaf true, b, _, _, _, _ => by
    cases b with
    | leaf s => cases s <;> simp [LabelTree.join] <;> exact fun h => by cases h
    | node x xs =>
      simp [LabelTree.join]
      exact fun h => by simp at h
  | .node x xs, .leaf false, _, _, ha, _ => by simpa [LabelTree.join] using ha
  | .node x xs, .leaf true, _, _, _, _ => by
    change ValAgree (.leaf true) _ _
    exact fun h => by cases h
  | .node x xs, .node y ys, v₁, v₂, ha, hb => by
    cases h1 : LabelTree.allSecret (.node x xs)
    · cases h2 : LabelTree.allSecret (.node y ys)
      · have hx : x = false := by cases x <;> simp_all [LabelTree.allSecret]
        have hy : y = false := by cases y <;> simp_all [LabelTree.allSecret]
        subst hx hy
        simp only [LabelTree.join, h1, h2, Bool.or_false]
        intro _
        have ha' := ha h1
        have hb' := hb h2
        cases v₁ with
        | agg es₁ =>
          cases v₂ with
          | agg es₂ => exact ValAgreeList.join ha' hb'
          | _ => exact ha'
        | _ => cases v₂ <;> exact ha'
      · simp only [LabelTree.join, h2, Bool.or_true, ite_true]
        exact fun h => by cases h
    · simp only [LabelTree.join, h1, Bool.true_or, ite_true]
      exact fun h => by cases h
/-- Two element-wise value agreements combine under `LabelTree.joinList`. -/
public theorem ValAgreeList.join :
    ∀ {xs ys : List LabelTree} {es₁ es₂ : List Val},
      ValAgreeList xs es₁ es₂ →
        ValAgreeList ys es₁ es₂ → ValAgreeList (LabelTree.joinList xs ys) es₁ es₂
  | [], ys, _, _, ha, _ => by
    cases ha
    cases ys <;> simp [LabelTree.joinList] <;> exact ValAgreeList.refl _ _
  | xs, [], _, _, _, hb => by
    cases hb
    cases xs <;> simp [LabelTree.joinList] <;> exact ValAgreeList.refl _ _
  | x :: xs, y :: ys, [], [], _, _ => rfl
  | x :: xs, y :: ys, [], _ :: _, ha, _ => ha
  | x :: xs, y :: ys, _ :: _, [], ha, _ => ha
  | x :: xs, y :: ys, e₁ :: es₁, e₂ :: es₂, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ =>
    ⟨ValAgree.join ha1 hb1, ValAgreeList.join ha2 hb2⟩
end

/-- Raising a label tree preserves value agreement. -/
public theorem ValAgree.raise {t : LabelTree} {pc : Bool} {v₁ v₂ : Val} (h : ValAgree t v₁ v₂) :
    ValAgree (t.raise pc) v₁ v₂ := by
  cases pc with
  | false => cases t <;> simpa [LabelTree.raise] using h
  | true =>
    apply ValAgree.of_allSecret
    cases t <;> simp [LabelTree.raise, LabelTree.allSecret]

/-- Raising a label tree by `true` yields an all-secret tree. -/
public theorem LabelTree.allSecret_raise (t : LabelTree) {pc : Bool} (hpc : pc = true) :
    (t.raise pc).allSecret = true := by
  subst hpc
  cases t <;> simp [LabelTree.raise, LabelTree.allSecret]

/-- Raising a label tree by `false` leaves it unchanged. -/
public theorem LabelTree.raise_false (t : LabelTree) : t.raise false = t := by
  cases t <;> simp [LabelTree.raise]

public theorem LabelTree.allSecret_raise_tree (t : LabelTree) (pc : Bool)
    (ht : t.allSecret = true) : (t.raise pc).allSecret = true := by
  cases t with
  | leaf s => cases s <;> cases pc <;> simp [LabelTree.raise, LabelTree.allSecret] at ht ⊢
  | node s fs =>
    cases pc
    · simpa [LabelTree.raise, LabelTree.allSecret] using ht
    · simp [LabelTree.raise, LabelTree.allSecret]

/-- Joining an all-secret tree on the left yields an all-secret tree. -/
public theorem LabelTree.allSecret_join_left :
    ∀ {a b : LabelTree}, a.allSecret = true → (a.join b).allSecret = true
  | .leaf true, b, _ => by
    cases b with
    | leaf s => cases s <;> rfl
    | node _ _ => rfl
  | .node x xs, .leaf false, ha => by simpa [LabelTree.join] using ha
  | .node x xs, .leaf true, _ => rfl
  | .node x xs, .node y ys, ha => by
    have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
      simp only [LabelTree.join, ha, Bool.true_or, ite_true]
    rw [hj]
    rfl

public theorem LabelTree.allSecret_join_right :
    ∀ {a b : LabelTree}, b.allSecret = true → (a.join b).allSecret = true
  | .leaf false, b, hb => by cases b <;> exact hb
  | .leaf true, b, _ => by
    cases b with
    | leaf s => cases s <;> rfl
    | node _ _ => rfl
  | .node x xs, .leaf true, _ => rfl
  | .node x xs, .node y ys, hb => by
    have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
      simp only [LabelTree.join, hb, Bool.or_true, ite_true]
    rw [hj]
    rfl

mutual
public theorem LabelTree.le_refl : ∀ (t : LabelTree), t.le t = true
  | .leaf x => by cases x <;> rfl
  | .node x xs => by
    cases hall : LabelTree.allSecret (.node x xs)
    · have hx : x = false := by cases x <;> simp_all [LabelTree.allSecret]
      simp [LabelTree.le, hx, LabelTree.leList_refl xs]
    · simp [LabelTree.le, hall]
public theorem LabelTree.leList_refl : ∀ (xs : List LabelTree), LabelTree.leList xs xs = true
  | [] => rfl
  | x :: xs => by simp [LabelTree.leList, LabelTree.le_refl x, LabelTree.leList_refl xs]
end

mutual
public theorem LabelTree.le_join_left : ∀ (a b : LabelTree), a.le (a.join b) = true
  | .leaf false, b => by cases b <;> rfl
  | .leaf true, b => by
    cases b with
    | leaf s => cases s <;> rfl
    | node _ _ => rfl
  | .node x xs, .leaf false => by cases hx : x <;> simp [LabelTree.join, LabelTree.le_refl]
  | .node x xs, .leaf true => by
    dsimp only [LabelTree.join, LabelTree.le, LabelTree.allSecret]
    rfl
  | .node x xs, .node y ys => by
    cases hall1 : LabelTree.allSecret (.node x xs)
    · cases hall2 : LabelTree.allSecret (.node y ys)
      · have hx : x = false := by cases x <;> simp_all [LabelTree.allSecret]
        subst hx
        have hj :
          (LabelTree.node false xs).join (LabelTree.node y ys) =
            LabelTree.node (false || y) (LabelTree.joinList xs ys) := by
          simp only [LabelTree.join, hall1, hall2, Bool.or_false, Bool.false_eq_true, ite_false]
        rw [hj]
        have hrec := LabelTree.leList_join_left xs ys
        simp only [LabelTree.le, hall1, Bool.not_false, Bool.true_and, hrec, Bool.or_true]
      · have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
          simp only [LabelTree.join, hall2, Bool.or_true, ite_true]
        rw [hj]
        simp only [LabelTree.le, Bool.true_or]
    · have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
        simp only [LabelTree.join, hall1, Bool.true_or, ite_true]
      rw [hj]
      simp only [LabelTree.le, Bool.true_or]
public theorem LabelTree.leList_join_left :
    ∀ (xs ys : List LabelTree), LabelTree.leList xs (LabelTree.joinList xs ys) = true
  | [], _ => rfl
  | x :: xs, [] => by simp [LabelTree.joinList, LabelTree.leList_refl (x :: xs)]
  | x :: xs, y :: ys => by
    simp [LabelTree.joinList, LabelTree.leList, LabelTree.le_join_left x y,
      LabelTree.leList_join_left xs ys]
end

mutual
public theorem LabelTree.le_join_right : ∀ (a b : LabelTree), b.le (a.join b) = true
  | .leaf false, b => by cases b <;> simp [LabelTree.join, LabelTree.le_refl]
  | .leaf true, b => by
    cases b with
    | leaf s => cases s <;> rfl
    | node s
      fs =>
      have hj : (LabelTree.leaf true).join (LabelTree.node s fs) = LabelTree.leaf true := rfl
      rw [hj]
      simp only [LabelTree.le, Bool.true_or]
  | .node s fs, .leaf false => by
    cases hall : LabelTree.allSecret (.node s fs) <;> simp [LabelTree.join, LabelTree.le, hall]
  | .node x xs, .leaf true => by
    have hj : (LabelTree.node x xs).join (LabelTree.leaf true) = LabelTree.leaf true := rfl
    rw [hj]
    rfl
  | .node x xs, .node y ys => by
    cases hall1 : LabelTree.allSecret (.node x xs)
    · cases hall2 : LabelTree.allSecret (.node y ys)
      · have hy : y = false := by cases y <;> simp_all [LabelTree.allSecret]
        subst hy
        have hj :
          (LabelTree.node x xs).join (LabelTree.node false ys) =
            LabelTree.node (x || false) (LabelTree.joinList xs ys) := by
          simp only [LabelTree.join, hall1, hall2, Bool.or_false, Bool.false_eq_true, ite_false]
        rw [hj]
        have hrec := LabelTree.leList_join_right xs ys
        simp only [LabelTree.le, hall2, Bool.not_false, Bool.true_and, hrec, Bool.or_true]
      · have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
          simp only [LabelTree.join, hall2, Bool.or_true, ite_true]
        rw [hj]
        simp only [LabelTree.le, Bool.true_or]
    · have hj : (LabelTree.node x xs).join (LabelTree.node y ys) = LabelTree.leaf true := by
        simp only [LabelTree.join, hall1, Bool.true_or, ite_true]
      rw [hj]
      simp only [LabelTree.le, Bool.true_or]
public theorem LabelTree.leList_join_right :
    ∀ (xs ys : List LabelTree), LabelTree.leList ys (LabelTree.joinList xs ys) = true
  | [], ys => by cases ys <;> simp [LabelTree.joinList, LabelTree.leList_refl]
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp [LabelTree.joinList, LabelTree.leList, LabelTree.le_join_right x y,
      LabelTree.leList_join_right xs ys]
end

mutual
public theorem LabelTree.le_raiseAt :
    ∀ (t : LabelTree) (sel : List Nat) (need : LabelTree), t.le (t.raiseAt sel need) = true
  | .leaf s, [], need => by
    have hr : (LabelTree.leaf s).raiseAt [] need = (LabelTree.leaf s).join need := by
      simp only [LabelTree.raiseAt]
    rw [hr]
    exact LabelTree.le_join_left _ need
  | .node s fs, [], need => by
    have hr : (LabelTree.node s fs).raiseAt [] need = (LabelTree.node s fs).join need := by
      simp only [LabelTree.raiseAt]
    rw [hr]
    exact LabelTree.le_join_left _ need
  | .leaf false, k :: ks, need => by
    have hr :
      (LabelTree.leaf false).raiseAt (k :: ks) need =
        LabelTree.node false (LabelTree.raiseAtList [] k ks need) := by
      simp only [LabelTree.raiseAt, Bool.false_eq_true, ite_false]
    rw [hr]
    simp only [LabelTree.le, Bool.not_false, Bool.true_or]
  | .leaf true, k :: ks, need => by
    have hr : (LabelTree.leaf true).raiseAt (k :: ks) need = LabelTree.leaf true := by
      simp only [LabelTree.raiseAt, ite_true]
    rw [hr]
    simp only [LabelTree.le, Bool.or_true]
  | .node s fs, k :: ks, need => by
    cases hall : LabelTree.allSecret (.node s fs)
    · have hs : s = false := by cases s <;> simp_all [LabelTree.allSecret]
      subst hs
      have hr :
        (LabelTree.node false fs).raiseAt (k :: ks) need =
          LabelTree.node false (LabelTree.raiseAtList fs k ks need) := by
        simp only [LabelTree.raiseAt, hall, Bool.false_eq_true, ite_false]
      rw [hr]
      have hrec := LabelTree.leList_raiseAtList fs k ks need
      simp only [LabelTree.le, hall, Bool.not_false, Bool.true_and, hrec, Bool.or_true]
    · have hr : (LabelTree.node s fs).raiseAt (k :: ks) need = LabelTree.leaf true := by
        simp only [LabelTree.raiseAt, hall, ite_true]
      rw [hr]
      simp only [LabelTree.le, Bool.true_or]
public theorem LabelTree.leList_raiseAtList :
    ∀ (fs : List LabelTree) (k : Nat) (ks : List Nat) (need : LabelTree),
      LabelTree.leList fs (LabelTree.raiseAtList fs k ks need) = true
  | [], _, _, _ => rfl
  | f :: fs, 0, ks, need => by
    simp [LabelTree.raiseAtList, LabelTree.updateAt, LabelTree.leList,
      LabelTree.le_raiseAt f ks need, LabelTree.leList_refl fs]
  | f :: fs, k + 1, ks, need => by
    have hrec := LabelTree.leList_raiseAtList fs k ks need
    simp only [LabelTree.raiseAtList, LabelTree.updateAt, LabelTree.leList, LabelTree.le_refl f,
      Bool.true_and]
    simpa [LabelTree.raiseAtList] using hrec
end

/-- Element-wise value agreement yields agreement at matching list indices. -/
private theorem ValAgreeList.getElem :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {x₁ x₂ : Val},
      ValAgreeList fs es₁ es₂ →
        es₁[k]? = some x₁ → es₂[k]? = some x₂ → ValAgree (fs[k]?.getD (.leaf false)) x₁ x₂
  | [], _, _, _, _, _, h, h₁, h₂ => by
    cases h
    rw [h₁] at h₂
    cases h₂
    exact ValAgree.refl _ _
  | _ :: _, [], es₂, _, _, _, h, h₁, _ => by
    cases es₂ with
    | nil => simp at h₁
    | cons _ _ => cases h
  | _ :: _, es₁, [], _, _, _, h, _, h₂ => by
    cases es₁ with
    | nil => simp at h₂
    | cons _ _ => cases h
  | _ :: _, _ :: _, _ :: _, 0, _, _, ⟨h1, _⟩, h₁, h₂ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂ ⊢
    subst h₁ h₂
    exact h1
  | _ :: fs, _ :: es₁, _ :: es₂, k + 1, _, _, ⟨_, h2⟩, h₁, h₂ => by
    simp only [List.getElem?_cons_succ] at h₁ h₂ ⊢
    exact ValAgreeList.getElem h2 h₁ h₂

/-- A field index paired with two aggregate element lists and their selected elements. This is
data. -/
private structure AggFieldPair where
  /-- the field index -/
  index : Nat
  /-- the elements of the first aggregate -/
  elems₁ : List Val
  /-- the elements of the second aggregate -/
  elems₂ : List Val
  /-- the selected element of `elems₁` -/
  val₁ : Val
  /-- the selected element of `elems₂` -/
  val₂ : Val

/-- Two aggregates that agree at `t` agree on field `p.index` at `t.field p.index`. -/
private theorem ValAgree.field {t : LabelTree} (p : AggFieldPair)
    (h : ValAgree t (.agg p.elems₁) (.agg p.elems₂)) (h₁ : p.elems₁[p.index]? = some p.val₁)
    (h₂ : p.elems₂[p.index]? = some p.val₂) : ValAgree (t.field p.index) p.val₁ p.val₂ := by
  cases t with
  | leaf s =>
    cases s with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      have he : p.elems₁ = p.elems₂ := Val.agg.inj (h rfl)
      rw [← he, h₁] at h₂
      have hv : p.val₁ = p.val₂ := Option.some.inj h₂
      rw [hv]
      exact ValAgree.refl _ _
  | node s fs =>
    cases hall : LabelTree.allSecret (.node s fs) with
    | true =>
      simp only [LabelTree.field, hall, ite_true]
      exact ValAgree.of_allSecret rfl
    | false =>
      simp only [LabelTree.field, hall, List.getD_eq_getElem?_getD]
      exact ValAgreeList.getElem (h hall) h₁ h₂

/-- Selecting a path inside an all-secret label tree yields an all-secret tree. -/
private theorem allSecret_atPath :
    ∀ (sel : List Nat) (t : LabelTree), t.allSecret = true → (t.atPath sel).allSecret = true
  | [], t, ht => ht
  | _ :: ks, .leaf s, ht => by
    cases s <;> simp_all [LabelTree.atPath, LabelTree.field, LabelTree.allSecret]
    exact allSecret_atPath ks (.leaf true) rfl
  | _ :: ks, .node s fs, ht => by
    simp only [LabelTree.atPath, LabelTree.field, ht, ite_true]
    exact allSecret_atPath ks (.leaf true) rfl

/-- Every path into a public leaf remains not all-secret. -/
private theorem allSecret_atPath_leaf_false :
    ∀ (sel : List Nat), (LabelTree.atPath (.leaf false) sel).allSecret = false
  | [] => rfl
  | _ :: ks => allSecret_atPath_leaf_false ks

/-- Value agreement at a tree yields agreement at any selected sub-path. -/
public theorem ValAgree.atPath :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ x₁ x₂ : Val},
      ValAgree t v₁ v₂ → v₁.get sel = some x₁ → v₂.get sel = some x₂ → ValAgree (t.atPath sel) x₁ x₂
  | _, [], _, _, _, _, h, h₁, h₂ => by
    simp [Val.get] at h₁ h₂
    subst h₁ h₂
    exact h
  | t, k :: ks, v₁, v₂, x₁, x₂, h, h₁, h₂ => by
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ =>
        simp only [Val.get] at h₁ h₂
        cases he1 : es₁[k]? with
        | none => simp [he1] at h₁
        | some e₁ =>
          cases he2 : es₂[k]? with
          | none => simp [he2] at h₂
          | some e₂ =>
            simp only [he1, he2] at h₁ h₂
            exact
              ValAgree.atPath (t := t.field k) (ValAgree.field ⟨k, es₁, es₂, e₁, e₂⟩ h he1 he2) h₁
                h₂
      | _ =>
        cases hall : t.allSecret with
        | true => exact ValAgree.of_allSecret (allSecret_atPath (k :: ks) t hall)
        | false =>
          exfalso
          cases t with
          | leaf s =>
            cases s <;> simp_all [LabelTree.allSecret]
            have := h rfl
            cases this
          | node s fs =>
            have := h hall
            cases this
    | _ => simp [Val.get] at h₁

/-- Matching list elements with a public sub-path select identical sub-values. -/
private theorem ValAgreeList.get_eq_of_not_isSecret :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {ks : List Nat},
      ValAgreeList fs es₁ es₂ →
        ((fs[k]?.getD (.leaf false)).atPath ks).isSecret = false →
        (match es₁[k]? with
          | some e => e.get ks
          | none => none) =
          (match es₂[k]? with
          | some e => e.get ks
          | none => none)
  | [], _, _, _, _, h, _ => by
    cases h
    rfl
  | _ :: _, [], [], _, _, _, _ => rfl
  | _ :: _, [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h, _ => by cases h
  | f :: _, e₁ :: _, e₂ :: _, 0, ks, ⟨h1, _⟩, hsec => by
    simp only [List.getElem?_cons_zero] at hsec ⊢
    exact ValAgree.get_eq_of_not_isSecret h1 hsec
  | _ :: fs, _ :: es₁, _ :: es₂, k + 1, ks, ⟨_, h2⟩, hsec => by
    simp only [List.getElem?_cons_succ] at hsec ⊢
    exact ValAgreeList.get_eq_of_not_isSecret h2 hsec
where ValAgree.get_eq_of_not_isSecret :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ : Val},
      ValAgree t v₁ v₂ → (t.atPath sel).isSecret = false → v₁.get sel = v₂.get sel
    | t, [], _, _, h, hsec => by
      simp only [LabelTree.atPath] at hsec
      rw [ValAgree.eq_of_not_isSecret hsec h]
    | t, k :: ks, v₁, v₂, h, hsec => by
      cases hall : t.allSecret with
      | true =>
        have : (t.atPath (k :: ks)).isSecret = true :=
          isSecret_of_allSecret (allSecret_atPath (k :: ks) t hall)
        rw [this] at hsec
        cases hsec
      | false =>
        cases t with
        | leaf s =>
          cases s <;> simp_all [LabelTree.allSecret]
          rw [h rfl]
        | node s fs =>
          have h' := h hall
          cases v₁ with
          | agg es₁ =>
            cases v₂ with
            | agg es₂ =>
              simp only [Val.get]
              have hsec' : ((fs[k]?.getD (.leaf false)).atPath ks).isSecret = false := by
                simpa [LabelTree.atPath, LabelTree.field, hall, List.getD_eq_getElem?_getD] using
                  hsec
              exact ValAgreeList.get_eq_of_not_isSecret h' hsec'
            | _ => cases h'
          | _ => cases v₂ <;> cases h' <;> rfl

public theorem ValAgree.get_eq_of_not_isSecret :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ : Val},
      ValAgree t v₁ v₂ → (t.atPath sel).isSecret = false → v₁.get sel = v₂.get sel :=
  ValAgreeList.get_eq_of_not_isSecret.ValAgree.get_eq_of_not_isSecret

/-- Setting an element of a list to its existing value leaves the list unchanged. -/
private theorem list_set_eq_self {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α}, l[k]? = some x → l.set k x = l
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp at h
    subst h
    rfl
  | _ :: _, k + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [List.set, list_set_eq_self h]

/-- Updating one list element with an agreeing replacement preserves `ValAgreeList`. -/
private theorem ValAgreeList.set_one :
    ∀ {fs : List LabelTree} {es : List Val} {k : Nat} {el sub : Val},
      es[k]? = some el →
        ValAgree (fs[k]?.getD (.leaf false)) el sub → ValAgreeList fs es (es.set k sub)
  | [], _, _, el, sub, hx, hsub => by
    have heq : el = sub := hsub rfl
    subst heq
    exact (list_set_eq_self hx).symm
  | _ :: _, [], _, _, _, hx, _ => by simp at hx
  | _ :: fs, _ :: es, 0, _, _, hx, hsub => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    exact ⟨hsub, ValAgreeList.refl fs es⟩
  | f :: _, e :: _, k + 1, _, _, hx, hsub => by
    simp only [List.getElem?_cons_succ] at hx ⊢
    exact ⟨ValAgree.refl f e, ValAgreeList.set_one hx hsub⟩

public theorem ValAgree.set_secret :
    ∀ {t : LabelTree} {sel : List Nat} {oldV newV val : Val},
      (t.atPath sel).allSecret = true → oldV.set sel val = some newV → ValAgree t oldV newV
  | _, [], _, _, _, ht, _ => ValAgree.of_allSecret ht
  | t, k :: ks, oldV, newV, val, ht, hset => by
    cases oldV with
    | agg es =>
      simp only [Val.set] at hset
      rcases hget : es[k]? with _ | elem <;> rw [hget] at hset
      · cases hset
      dsimp only at hset
      rcases hsub : elem.set ks val with _ | newElem <;> rw [hsub] at hset
      · cases hset
      cases hset
      cases hall : t.allSecret with
      | true => exact ValAgree.of_allSecret hall
      | false =>
        cases t with
        | leaf s =>
          cases s <;> simp_all [LabelTree.allSecret]
          have : (LabelTree.atPath (.leaf false) (k :: ks)).allSecret = false :=
            allSecret_atPath_leaf_false (k :: ks)
          rw [this] at ht
          cases ht
        | node s fs =>
          intro _
          have ht' : ((fs[k]?.getD (.leaf false)).atPath ks).allSecret = true := by
            simpa [LabelTree.atPath, LabelTree.field, hall, List.getD_eq_getElem?_getD] using ht
          exact ValAgreeList.set_one hget (ValAgree.set_secret ht' hsub)
    | _ => simp [Val.set] at hset

/-- Updating matching list elements with agreeing values preserves `ValAgreeList`. -/
private theorem ValAgreeList.set_two :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {el₁ el₂ sub₁ sub₂ : Val},
      ValAgreeList fs es₁ es₂ →
        es₁[k]? = some el₁ →
        es₂[k]? = some el₂ →
        ValAgree (fs[k]?.getD (.leaf false)) sub₁ sub₂ →
        ValAgreeList fs (es₁.set k sub₁) (es₂.set k sub₂)
  | [], _, _, _, _, _, sub₁, sub₂, h, _, _, hsub => by
    cases h
    have heq : sub₁ = sub₂ := hsub rfl
    subst heq
    rfl
  | _ :: _, [], es₂, _, _, _, _, _, h, hx₁, _, _ => by
    cases es₂ with
    | nil => simp at hx₁
    | cons _ _ => cases h
  | _ :: _, es₁, [], _, _, _, _, _, h, _, hx₂, _ => by
    cases es₁ with
    | nil => simp at hx₂
    | cons _ _ => cases h
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, _, ⟨_, h2⟩, _, _, hsub => ⟨hsub, h2⟩
  | _ :: _, _ :: _, _ :: _, k + 1, _, _, _, _, ⟨h1, h2⟩, hx₁, hx₂, hsub =>
    ⟨h1, ValAgreeList.set_two h2 hx₁ hx₂ hsub⟩

/-- Selecting any path inside a public leaf yields `.leaf false`. -/
private theorem atPath_leaf_false :
    ∀ (sel : List Nat), LabelTree.atPath (.leaf false) sel = .leaf false
  | [] => rfl
  | _ :: ks => atPath_leaf_false ks

/-- Updating two agreeing values along a path with agreeing values preserves `ValAgree`. -/
public theorem ValAgree.set_agree :
    ∀ {t : LabelTree} {sel : List Nat} {old₁ old₂ new₁ new₂ val₁ val₂ : Val},
      ValAgree t old₁ old₂ →
        ValAgree (t.atPath sel) val₁ val₂ →
        old₁.set sel val₁ = some new₁ → old₂.set sel val₂ = some new₂ → ValAgree t new₁ new₂
  | _, [], _, _, _, _, _, _, _, hval, hs1, hs2 => by
    simp [Val.set] at hs1 hs2
    subst hs1 hs2
    exact hval
  | t, k :: ks, old₁, old₂, new₁, new₂, val₁, val₂, hold, hval, hs1, hs2 => by
    cases hall : t.allSecret with
    | true => exact ValAgree.of_allSecret hall
    | false =>
      cases old₁ with
      | agg es₁ =>
        cases old₂ with
        | agg es₂ =>
          simp only [Val.set] at hs1 hs2
          rcases hg1 : es₁[k]? with _ | el1 <;> rw [hg1] at hs1
          · cases hs1
          dsimp only at hs1
          rcases hsub1 : el1.set ks val₁ with _ | ne1 <;> rw [hsub1] at hs1
          · cases hs1
          cases hs1
          rcases hg2 : es₂[k]? with _ | el2 <;> rw [hg2] at hs2
          · cases hs2
          dsimp only at hs2
          rcases hsub2 : el2.set ks val₂ with _ | ne2 <;> rw [hsub2] at hs2
          · cases hs2
          cases hs2
          cases t with
          | leaf s =>
            cases s <;> simp_all [LabelTree.allSecret]
            have := hold rfl
            cases this
            have hval' : ValAgree (.leaf false) val₁ val₂ := by rwa [atPath_leaf_false] at hval
            have := hval' rfl
            subst this
            rw [hg1] at hg2
            cases hg2
            rw [hsub1] at hsub2
            cases hsub2
            exact ValAgree.refl _ _
          | node s fs =>
            intro _
            have hold' := hold hall
            have hel := ValAgreeList.getElem hold' hg1 hg2
            have hval' : ValAgree ((fs[k]?.getD (.leaf false)).atPath ks) val₁ val₂ := by
              simpa [LabelTree.atPath, LabelTree.field, hall, List.getD_eq_getElem?_getD] using hval
            exact ValAgreeList.set_two hold' hg1 hg2 (ValAgree.set_agree hel hval' hsub1 hsub2)
        | _ =>
          exfalso
          cases t with
          | leaf s =>
            cases s <;> simp_all [LabelTree.allSecret]
            cases (hold rfl)
          | node s fs =>
            have := hold hall
            cases this
      | _ => simp [Val.set] at hs1

/-- `Keeps` is reflexive on any store. -/
public theorem Keeps.refl (cells : List Cell) (st : State) : Keeps cells st st :=
  ⟨rfl, fun _ c _ =>
    ⟨fun _ => rfl, fun _ _ _ h₁ h₂ => by
      rw [h₁] at h₂
      cases h₂
      exact ValAgree.refl c.label _⟩,
    rfl⟩

public theorem Keeps.trans {cells : List Cell} {a b c : State} (ab : Keeps cells a b)
    (bc : Keeps cells b c) : Keeps cells a c :=
  ⟨bc.length.trans ab.length, fun idx cell h =>
    ⟨fun r => ((bc.same idx cell h).1 r).trans ((ab.same idx cell h).1 r), fun nr v₁ v₃ h₁ h₃ => by
      have hlt : idx < b.cells.length := by
        rw [ab.length]
        exact (List.getElem?_eq_some_iff.mp h₁).1
      obtain ⟨v₂, hv₂⟩ : ∃ v₂, b.cells[idx]? = some v₂ :=
        ⟨b.cells[idx], List.getElem?_eq_getElem hlt⟩
      exact
        ValAgree.trans ((ab.same idx cell h).2 nr v₁ v₂ h₁ hv₂)
          ((bc.same idx cell h).2 nr v₂ v₃ hv₂ h₃)⟩,
    bc.world.trans ab.world⟩

/-- Evidence that two stores `st₁` and `st₂` advance to `st₁'` and `st₂'` while keeping public
cells and preserving `Holds`. This is proof-only evidence. -/
public structure RelKeepsOk (cells : List Cell) (st₁ st₂ st₁' st₂' : State) : Prop where
  /-- the first run keeps public value cells, reference cells, and the world -/
  keeps₁ : Keeps cells st₁ st₁'
  /-- the second run keeps public value cells, reference cells, and the world -/
  keeps₂ : Keeps cells st₂ st₂'
  /-- the first resulting store satisfies `Holds` -/
  holds₁ : Holds cells st₁'
  /-- the second resulting store satisfies `Holds` -/
  holds₂ : Holds cells st₂'

/-- Two related stores, each changed by a run that keeps the public parts of value cells, the
reference cells and the world, stay related when the changed stores hold. -/
public theorem Rel.keeps {env : RelEnv} {st₁ st₂ st₁' st₂' : State} (rel : Rel env st₁ st₂)
    (ok : RelKeepsOk env.cells st₁ st₂ st₁' st₂') : Rel env st₁' st₂' := by
  refine
    ⟨ok.holds₁, ok.holds₂, fun idx c hc => ⟨fun r nas => ?_, fun nr v₁' v₂' hv₁' hv₂' => ?_⟩,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, by rw [ok.keeps₁.world, ok.keeps₂.world, rel.world]⟩
  · rw [(ok.keeps₁.same idx c hc).1 r, (ok.keeps₂.same idx c hc).1 r]
    exact (rel.same idx c hc).1 r nas
  · have hlt₁ : idx < st₁.cells.length := by
      rw [rel.holds₁.length]
      exact (List.getElem?_eq_some_iff.mp hc).1
    have hlt₂ : idx < st₂.cells.length := by
      rw [rel.holds₂.length]
      exact (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, st₁.cells[idx]? = some v₁ :=
      ⟨st₁.cells[idx], List.getElem?_eq_getElem hlt₁⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂, st₂.cells[idx]? = some v₂ :=
      ⟨st₂.cells[idx], List.getElem?_eq_getElem hlt₂⟩
    exact
      ValAgree.trans (ValAgree.symm ((ok.keeps₁.same idx c hc).2 nr v₁ v₁' hv₁ hv₁'))
        (ValAgree.trans ((rel.same idx c hc).2 nr v₁ v₂ hv₁ hv₂)
          ((ok.keeps₂.same idx c hc).2 nr v₂ v₂' hv₂ hv₂'))
  · have lt : idx < env.cells.length := by
      rw [← ok.holds₁.length]
      exact (List.getElem?_eq_some_iff.mp g₁).1
    obtain ⟨c, hc⟩ : ∃ c, env.cells[idx]? = some c := ⟨env.cells[idx], List.getElem?_eq_getElem lt⟩
    have ref : c.ref = true := by
      cases r : c.ref
      · have := (ok.holds₁.cell idx c _ hc g₁).1 r
        simp [pointsBelow] at this
      · rfl
    rw [(ok.keeps₁.same idx c hc).1 ref] at g₁
    rw [(ok.keeps₂.same idx c hc).1 ref] at g₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- A cell's index from its level, in a store of `n` cells. -/
private theorem index_of_level {n root : Nat} (lt : root < n) : n - 1 - (n - 1 - root) = root := by
  omega

/-! ## Ticks, pushes and pops -/

/-- Advancing a store's tick leaves its cells unchanged. -/
@[simp]
private theorem tick_cells (st : State) : st.tick.cells = st.cells :=
  rfl

/-- Advancing a store's tick leaves its world unchanged. -/
@[simp]
private theorem tick_world (st : State) : st.tick.world = st.world :=
  rfl

/-- Pushing a value onto a store prepends it to the store's cells. -/
@[simp]
private theorem push_cells (st : State) (v : Val) : (st.push v).cells = v :: st.cells :=
  rfl

/-- Pushing a value onto a store leaves its world unchanged. -/
@[simp]
private theorem push_world (st : State) (v : Val) : (st.push v).world = st.world :=
  rfl

/-- Popping a store drops the head of its cells. -/
@[simp]
private theorem pop_cells (st : State) : st.pop.cells = st.cells.tail :=
  rfl

/-- Popping a store leaves its world unchanged. -/
@[simp]
private theorem pop_world (st : State) : st.pop.world = st.world :=
  rfl

/-- Advancing the store tick preserves `Holds`. -/
public theorem Holds.tick {cells : List Cell} {st : State} (h : Holds cells st) :
    Holds cells st.tick :=
  ⟨h.length, h.cell⟩

/-- Advancing both store ticks preserves `Rel`. -/
public theorem Rel.tick {env : RelEnv} {st₁ st₂ : State} (rel : Rel env st₁ st₂) :
    Rel env st₁.tick st₂.tick :=
  ⟨rel.holds₁.tick, rel.holds₂.tick, rel.same, rel.sliceLen, rel.world⟩

/-- The label of an older cell, by level, under one more, younger cell. -/
public theorem level_push {α : Type} {cells : List α} {c : α} {root : Nat}
    (lt : root < cells.length) :
    (c :: cells)[(c :: cells).length - 1 - root]? = cells[cells.length - 1 - root]? := by
  have hidx : (c :: cells).length - 1 - root = (cells.length - 1 - root) + 1 := by
    simp
    omega
  rw [hidx]
  simp

/-- What a cell holds stays so under one more, younger cell. -/
public theorem CellOk.push {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk cells idx c v) : CellOk (new :: cells) (idx + 1) c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨target, rt⟩ := ok.2 r
  have hbelow := rt.below
  refine ⟨target, ⟨rt.points, ?_, ?_, rt.noRef, rt.labelEq⟩⟩
  · simp
    omega
  · rw [level_push (by omega)]
    exact rt.cell

/-- What a cell holds stays so once the youngest cell is gone. -/
public theorem CellOk.pop {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk (new :: cells) (idx + 1) c v) : CellOk cells idx c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨target, rt⟩ := ok.2 r
  have hlt := rt.below
  simp only [List.length_cons] at hlt
  have hcell := rt.cell
  rw [level_push (by omega)] at hcell
  exact ⟨target, ⟨rt.points, by omega, hcell, rt.noRef, rt.labelEq⟩⟩

public theorem Holds.push {cells : List Cell} {st : State} {c : Cell} {v : Val} (h : Holds cells st)
    (top : CellOk (c :: cells) 0 c v) : Holds (c :: cells) (st.push v) := by
  refine ⟨by simp [h.length], fun idx c' v' hc hv => ?_⟩
  cases idx with
  | zero =>
    simp at hc hv
    subst hc hv
    exact top
  | succ idx =>
    simp at hc hv
    exact (h.cell idx c' v' hc hv).push

public theorem Holds.pop {cells : List Cell} {st : State} {c : Cell} (h : Holds (c :: cells) st) :
    Holds cells st.pop := by
  have get : ∀ {idx v'}, st.pop.cells[idx]? = some v' → st.cells[idx + 1]? = some v' := by
    intro idx v' hv
    simp only [pop_cells] at hv
    rw [← hv]
    cases st.cells <;> simp
  exact
    ⟨by simp [h.length], fun idx c' v' hc hv =>
      (h.cell (idx + 1) c' v' (by simpa using hc) (get hv)).pop⟩

/-- Data for pushing a cell label and pair of values onto two related stores. This is data. -/
public structure CellPush where
  /-- the label of the new cell -/
  cell : Cell
  /-- the value pushed onto the first store -/
  val₁ : Val
  /-- the value pushed onto the second store -/
  val₂ : Val

/-- Premises for preserving `Rel` across pushing `p`. This is proof-only evidence. -/
public structure RelPushOk (cells : List Cell) (p : CellPush) : Prop where
  /-- the first pushed value satisfies `CellOk` -/
  top₁ : CellOk (p.cell :: cells) 0 p.cell p.val₁
  /-- the second pushed value satisfies `CellOk` -/
  top₂ : CellOk (p.cell :: cells) 0 p.cell p.val₂
  /-- non-all-secret reference cells hold equal values -/
  sameRef : p.cell.ref = true → p.cell.label.allSecret = false → p.val₁ = p.val₂
  /-- non-reference cells agree at `p.cell.label` -/
  sameVal : p.cell.ref = false → ValAgree p.cell.label p.val₁ p.val₂
  /-- slice values have equal lengths -/
  sliceLen : ∀ a₁ a₂ s₁ s₂ n₁ n₂, p.val₁ = .slice a₁ s₁ n₁ → p.val₂ = .slice a₂ s₂ n₂ → n₁ = n₂

/-- Pushing a pair of values satisfying `RelPushOk` preserves `Rel`. -/
public theorem Rel.push {env : RelEnv} {st₁ st₂ : State} {p : CellPush} (rel : Rel env st₁ st₂)
    (ok : RelPushOk env.cells p) : Rel (env.push p.cell) (st₁.push p.val₁) (st₂.push p.val₂) := by
  refine
    ⟨rel.holds₁.push ok.top₁, rel.holds₂.push ok.top₂, fun idx c' hc => ?_,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩
  · cases idx with
    | zero =>
      simp at hc
      subst hc
      exact
        ⟨fun r nas => by simp [ok.sameRef r nas], fun nr w₁ w₂ hw₁ hw₂ => by
          simp at hw₁ hw₂
          subst hw₁ hw₂
          exact ok.sameVal nr⟩
    | succ idx =>
      have := rel.same idx c' (by simpa using hc)
      exact
        ⟨fun r nas => by simpa using this.1 r nas, fun nr w₁ w₂ hw₁ hw₂ =>
          this.2 nr w₁ w₂ (by simpa using hw₁) (by simpa using hw₂)⟩
  · cases idx with
    | zero =>
      simp at g₁ g₂
      exact ok.sliceLen a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂
    | succ idx =>
      simpa using rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

/-- Popping the top cell preserves `Rel`. -/
public theorem Rel.pop {env : RelEnv} {st₁ st₂ : State} {c : Cell}
    (rel : Rel (env.push c) st₁ st₂) : Rel env st₁.pop st₂.pop := by
  refine
    ⟨rel.holds₁.pop, rel.holds₂.pop, fun idx c' hc => ?_, fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_,
      rel.world⟩
  · have := rel.same (idx + 1) c' (by simpa using hc)
    have get :
      ∀ {st : State} {v : Val}, st.pop.cells[idx]? = some v → st.cells[idx + 1]? = some v := by
      intro st v hv
      simp only [pop_cells] at hv
      rw [← hv]
      cases st.cells <;> simp
    refine ⟨fun r nas => ?_, fun nr v₁ v₂ hv₁ hv₂ => this.2 nr v₁ v₂ (get hv₁) (get hv₂)⟩
    have h1 := this.1 r nas
    simp only [pop_cells]
    rcases hst₁ : st₁.cells with _ | ⟨_, _⟩ <;> rcases hst₂ : st₂.cells with _ | ⟨_, _⟩ <;> simp_all
  · have get :
      ∀ {st : State} {v : Val}, st.pop.cells[idx]? = some v → st.cells[idx + 1]? = some v := by
      intro st v hv
      simp only [pop_cells] at hv
      rw [← hv]
      cases st.cells <;> simp
    exact rel.sliceLen (idx + 1) a₁ a₂ s₁ s₂ n₁ n₂ (get g₁) (get g₂)

/-- Ticking both stores preserves `RelLens`. -/
public theorem RelLens.tick {env : LensEnv} {st₁ st₂ : State} (r : RelLens env st₁ st₂) :
    RelLens env st₁.tick st₂.tick :=
  ⟨r.rel.tick, r.arrLen, r.refLen, r.refTarget⟩

/-- Premises for preserving `RelLens` when pushing `p` with fixed-length flag `b`. This is
proof-only evidence. -/
public structure RelLensPushOk (env : LensEnv) (p : CellPush) (b : Bool) : Prop where
  /-- the push preserves the underlying `Rel` -/
  base : RelPushOk env.cells p
  /-- a fixed-length non-reference cell holds arrays of equal length -/
  arrLen :
    b = true →
      p.cell.ref = false →
      ∀ es₁ es₂, p.val₁ = .agg es₁ → p.val₂ = .agg es₂ → es₁.length = es₂.length
  /-- a fixed-length reference cell holds equal target paths -/
  refSame : b = true → p.cell.ref = true → ∀ p₁ p₂, p.val₁ = .ref p₁ → p.val₂ = .ref p₂ → p₁ = p₂
  /-- a fixed-length reference cell points to the root of a fixed-length target cell -/
  refTgt :
    b = true →
      p.cell.ref = true →
      ∀ q,
        (p.val₁ = .ref q ∨ p.val₂ = .ref q) →
          q.root < env.cells.length ∧
            q.sel = [] ∧ env.lens[env.cells.length - 1 - q.root]? = some true

/-- Pushing a cell and fixed-length flag satisfying `RelLensPushOk` preserves `RelLens`. -/
public theorem RelLens.push {env : LensEnv} {st₁ st₂ : State} {p : CellPush} {b : Bool}
    (r : RelLens env st₁ st₂) (ok : RelLensPushOk env p b) :
    RelLens (env.push p.cell b) (st₁.push p.val₁) (st₂.push p.val₂) := by
  refine ⟨r.rel.push ok.base, ?_, ?_, ?_⟩
  · intro idx c' es₁ es₂ hc hl nr g₁ g₂
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, push_cells] at hc hl g₁ g₂
      subst hc hl
      exact ok.arrLen rfl nr es₁ es₂ g₁ g₂
    | succ idx =>
      exact
        r.arrLen idx c' es₁ es₂ (by simpa using hc) (by simpa using hl) nr (by simpa using g₁)
          (by simpa using g₂)
  · intro idx c' p₁ p₂ hc hl hr g₁ g₂
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, push_cells] at hc hl g₁ g₂
      subst hc hl
      exact ok.refSame rfl hr p₁ p₂ g₁ g₂
    | succ idx =>
      exact
        r.refLen idx c' p₁ p₂ (by simpa using hc) (by simpa using hl) hr (by simpa using g₁)
          (by simpa using g₂)
  · intro idx c' q hc hl hr gor
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, push_cells] at hc hl gor
      subst hc hl
      obtain ⟨hlt, hsel, htgt⟩ := ok.refTgt rfl hr q gor
      have hidx :
        (p.cell :: env.cells).length - 1 - q.root = (env.cells.length - 1 - q.root) + 1 := by
        simp
        omega
      have hlt' : q.root < (p.cell :: env.cells).length := by
        simp
        omega
      refine ⟨hlt', hsel, ?_⟩
      rw [hidx]
      exact htgt
    | succ
      idx =>
      obtain ⟨hlt, hsel, htgt⟩ :=
        r.refTarget idx c' q (by simpa using hc) (by simpa using hl) hr (by simpa using gor)
      have hidx :
        (p.cell :: env.cells).length - 1 - q.root = (env.cells.length - 1 - q.root) + 1 := by
        simp
        omega
      have hlt' : q.root < (p.cell :: env.cells).length := by
        simp
        omega
      refine ⟨hlt', hsel, ?_⟩
      rw [hidx]
      exact htgt

/-- Data for pushing two reference-free values with a label tree and fixed-length flag. This is
data. -/
public structure FreePush where
  /-- the label tree of the pushed value cell -/
  tree : LabelTree
  /-- the fixed-length flag for the pushed cell -/
  fixedLen : Bool
  /-- the value pushed onto the first store -/
  val₁ : Val
  /-- the value pushed onto the second store -/
  val₂ : Val

/-- Premises for pushing two reference-free values `p`. This is proof-only evidence. -/
public structure FreePushOk (p : FreePush) (tracked : Bool := true) : Prop where
  /-- the first pushed value is reference-free -/
  free₁ : refFree p.val₁ = true
  /-- the second pushed value is reference-free -/
  free₂ : refFree p.val₂ = true
  /-- the two pushed values agree at `p.tree` -/
  agree : ValAgree p.tree p.val₁ p.val₂
  /-- when tracking is active and `p.fixedLen` is true, aggregate values have equal length -/
  arrLen :
    tracked = true →
      p.fixedLen = true → ∀ es₁ es₂, p.val₁ = .agg es₁ → p.val₂ = .agg es₂ → es₁.length = es₂.length

/-- Pushing two reference-free values satisfying `FreePushOk` preserves `RelLens`. -/
public theorem RelLens.push_free {env : LensEnv} {st₁ st₂ : State} {p : FreePush}
    (r : RelLens env st₁ st₂) (ok : FreePushOk p) :
    RelLens (env.push ⟨p.tree, false⟩ p.fixedLen) (st₁.push p.val₁) (st₂.push p.val₂) :=
  r.push (p := ⟨⟨p.tree, false⟩, p.val₁, p.val₂⟩)
    ⟨⟨⟨fun _ => ok.free₁, nofun⟩, ⟨fun _ => ok.free₂, nofun⟩, nofun, fun _ => ok.agree,
        fun a₁ a₂ s₁ s₂ n₁ n₂ h _ => by
        have hf := ok.free₁
        dsimp only at h
        rw [h] at hf
        simp [pointsBelow] at hf⟩,
      fun hb _ => ok.arrLen rfl hb, nofun, nofun⟩

/-- Popping the top cell and fixed-length flag preserves `RelLens`. -/
public theorem RelLens.pop {env : LensEnv} {st₁ st₂ : State} {c : Cell} {b : Bool}
    (r : RelLens (env.push c b) st₁ st₂) : RelLens env st₁.pop st₂.pop := by
  have get :
    ∀ {st : State} {idx : Nat} {v : Val},
      st.pop.cells[idx]? = some v → st.cells[idx + 1]? = some v := by
    intro st idx v hv
    simp only [pop_cells] at hv
    rw [← hv]
    cases st.cells <;> simp
  refine ⟨r.rel.pop, ?_, ?_, ?_⟩
  · intro idx c' es₁ es₂ hc hl nr g₁ g₂
    exact r.arrLen (idx + 1) c' es₁ es₂ (by simpa using hc) (by simpa using hl) nr (get g₁) (get g₂)
  · intro idx c' p₁ p₂ hc hl hr g₁ g₂
    exact r.refLen (idx + 1) c' p₁ p₂ (by simpa using hc) (by simpa using hl) hr (get g₁) (get g₂)
  · intro idx c' p hc hl hr gor
    have gor' : st₁.cells[idx + 1]? = some (.ref p) ∨ st₂.cells[idx + 1]? = some (.ref p) :=
      gor.elim (fun h => .inl (get h)) (fun h => .inr (get h))
    obtain ⟨hlt, hsel, htgt⟩ :=
      r.refTarget (idx + 1) c' p (by simpa using hc) (by simpa using hl) hr gor'
    have hlt' : p.root < env.cells.length := by
      have hp :=
        gor'.elim (fun h => (r.rel.holds₁.cell (idx + 1) c' (.ref p) (by simpa using hc) h).2 hr)
          (fun h => (r.rel.holds₂.cell (idx + 1) c' (.ref p) (by simpa using hc) h).2 hr)
      obtain ⟨target, rt⟩ := hp
      have ht := rt.points
      simp only [Val.target, Option.some.injEq] at ht
      have hbelow := rt.below
      rw [← ht] at hbelow
      simp only [List.length_cons] at hbelow
      omega
    have hidx : (c :: env.cells).length - 1 - p.root = (env.cells.length - 1 - p.root) + 1 := by
      simp
      omega
    rw [hidx] at htgt
    exact ⟨hlt', hsel, htgt⟩

/-- Popping a store that kept public cells above a pushed cell keeps the enclosing store's public
cells. -/
public theorem Keeps.push {cells : List Cell} {st st' : State} {c : Cell} {v : Val}
    (k : Keeps (c :: cells) (st.push v) st') : Keeps cells st st'.pop := by
  refine
    ⟨by
      have := k.length
      simp at this ⊢
      omega, fun idx c' hc => ?_, by simpa using k.world⟩
  have := k.same (idx + 1) c' (by simpa using hc)
  have get :
    ∀ {st0 : State} {w : Val}, st0.pop.cells[idx]? = some w → st0.cells[idx + 1]? = some w := by
    intro st0 w hw
    simp only [pop_cells] at hw
    rw [← hw]
    cases st0.cells <;> simp
  refine ⟨fun r => ?_, fun nr w w' hw hw' => this.2 nr w w' (by simpa using hw) (get hw')⟩
  have h1 := this.1 r
  simp only [pop_cells]
  rcases hst' : st'.cells with _ | ⟨_, _⟩ <;> simp_all

/-! ## Atoms -/

/-- Evidence that variable `idx` in `cells` is a plain value cell matching label `l`. This is
proof-only evidence. -/
private structure AtomVarOk (cells : List Cell) (idx : Nat) (l : LabelTree) (c : Cell) : Prop where
  /-- cell `idx` in `cells` is `c` -/
  cell : cells[idx]? = some c
  /-- cell `c` does not hold a reference -/
  noRef : c.ref = false
  /-- cell `c` has label `l` -/
  labelEq : c.label = l

/-- Unpacking `atomLabel` on a variable produces a plain cell with its label. -/
private theorem atomLabel_var {cells : List Cell} {idx : Nat} {l : LabelTree}
    (h : atomLabel cells (.var idx) = .ok l) : ∃ c, AtomVarOk cells idx l c := by
  simp only [atomLabel] at h
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at h
  · cases h
  · cases hr : c.ref <;>
      simp only [hr, refuse, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
        Except.ok.injEq] at h
    exact ⟨c, ⟨hc, hr, h⟩⟩

/-- An atom together with its target word width and checked label tree. This is data. -/
public structure AtomQuery where
  /-- the target word width -/
  width : Width
  /-- the atom being evaluated -/
  atom : Atom
  /-- the checked label tree of `atom` -/
  label : LabelTree

/-- Evidence that `q.atom` checks at `q.label` in `cells` and evaluates to `v` in `st`. This is
proof-only evidence. -/
public structure AtomEvalOk (cells : List Cell) (st : State) (q : AtomQuery) (v : Val) : Prop where
  /-- `atomLabel` accepts `q.atom` at `q.label` -/
  checked : atomLabel cells q.atom = .ok q.label
  /-- `q.atom` evaluates to `v` in `st` -/
  eval : q.atom.eval q.width st.cells = some v

/-- Evidence that `q.atom` checks at `q.label` in `cells` and evaluates to `v₁` and `v₂` in `st₁`
and `st₂`. This is proof-only evidence. -/
public structure AtomEvalPairOk (cells : List Cell) (st₁ st₂ : State) (q : AtomQuery)
    (v₁ v₂ : Val) : Prop where
  /-- `atomLabel` accepts `q.atom` at `q.label` -/
  checked : atomLabel cells q.atom = .ok q.label
  /-- `q.atom` evaluates to `v₁` in `st₁` -/
  eval₁ : q.atom.eval q.width st₁.cells = some v₁
  /-- `q.atom` evaluates to `v₂` in `st₂` -/
  eval₂ : q.atom.eval q.width st₂.cells = some v₂

/-- Evidence that `q.atom` checks at an all-public label tree `q.label` in `cells`. This is
proof-only evidence. -/
public structure PublicAtom (cells : List Cell) (q : AtomQuery) : Prop where
  /-- `atomLabel` accepts `q.atom` at `q.label` -/
  checked : atomLabel cells q.atom = .ok q.label
  /-- `q.label` contains no secret leaf -/
  isPublic : q.label.isSecret = false

/-- The value of an atom the check accepts holds no reference. -/
public theorem Holds.atom_free {cells : List Cell} {st : State} {q : AtomQuery} {v : Val}
    (h : Holds cells st) (ok : AtomEvalOk cells st q v) : refFree v = true := by
  rcases q with ⟨width, a, l⟩
  have hl := ok.checked
  have hv := ok.eval
  dsimp only at hl hv
  cases a with
  | var idx =>
    obtain ⟨c, av⟩ := atomLabel_var hl
    exact (h.cell idx c v av.cell hv).1 av.noRef
  | lit ty n =>
    simp only [Atom.eval] at hv
    split at hv <;> cases hv
    rfl
  | unit =>
    cases hv
    rfl

/-- Two related runs give an atom values that agree at its label tree. -/
public theorem Rel.atom_agree {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} {v₁ v₂ : Val}
    (rel : Rel env st₁ st₂) (ok : AtomEvalPairOk env.cells st₁ st₂ q v₁ v₂) :
    ValAgree q.label v₁ v₂ := by
  rcases q with ⟨width, a, l⟩
  have hl := ok.checked
  have hv₁ := ok.eval₁
  have hv₂ := ok.eval₂
  dsimp only at hl hv₁ hv₂ ⊢
  cases a with
  | var idx =>
    obtain ⟨c, av⟩ := atomLabel_var hl
    rw [← av.labelEq]
    exact (rel.same idx c av.cell).2 av.noRef v₁ v₂ hv₁ hv₂
  | lit _ _ =>
    simp only [Atom.eval] at hv₁ hv₂
    split at hv₁ <;> cases hv₁
    split at hv₂ <;> cases hv₂
    · exact ValAgree.refl _ _
    · contradiction
  | unit =>
    cases hv₁
    cases hv₂
    exact ValAgree.refl _ _

/-- Two related runs give an atom whose label tree is all-public the same value. -/
public theorem Rel.atom_eq {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} (rel : Rel env st₁ st₂)
    (ok : PublicAtom env.cells q) :
    q.atom.eval q.width st₁.cells = q.atom.eval q.width st₂.cells := by
  rcases q with ⟨width, a, l⟩
  have hl := ok.checked
  have pub := ok.isPublic
  dsimp only at hl pub ⊢
  cases a with
  | var idx =>
    obtain ⟨c, av⟩ := atomLabel_var hl
    have hlt₁ : idx < st₁.cells.length := by
      rw [rel.holds₁.length]
      exact (List.getElem?_eq_some_iff.mp av.cell).1
    have hlt₂ : idx < st₂.cells.length := by
      rw [rel.holds₂.length]
      exact (List.getElem?_eq_some_iff.mp av.cell).1
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, st₁.cells[idx]? = some v₁ :=
      ⟨st₁.cells[idx], List.getElem?_eq_getElem hlt₁⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂, st₂.cells[idx]? = some v₂ :=
      ⟨st₂.cells[idx], List.getElem?_eq_getElem hlt₂⟩
    have pubC : c.label.isSecret = false := by
      rw [av.labelEq]
      exact pub
    have heq := ValAgree.eq_of_not_isSecret pubC ((rel.same idx c av.cell).2 av.noRef v₁ v₂ hv₁ hv₂)
    simp only [Atom.eval, hv₁, hv₂, heq]
  | lit _ _ => rfl
  | unit => rfl

/-- Two related runs give a public atom the same scalar evaluation. -/
public theorem Rel.atom_scalar {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} {ty : Scalar}
    (rel : Rel env st₁ st₂) (ok : PublicAtom env.cells q) :
    q.atom.evalScalar q.width st₁.cells ty = q.atom.evalScalar q.width st₂.cells ty := by
  simp only [Atom.evalScalar, rel.atom_eq ok]

/-- Two related runs give a public atom the same natural-number evaluation. -/
public theorem Rel.atom_nat {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} (rel : Rel env st₁ st₂)
    (ok : PublicAtom env.cells q) :
    q.atom.evalNat q.width st₁.cells = q.atom.evalNat q.width st₂.cells := by
  simp only [Atom.evalNat, rel.atom_eq ok]

/-! ## Places -/

public theorem cellAt_eq {st : State} {root : Nat} (lt : root < st.cells.length) :
    st.cellAt root = st.cells[st.cells.length - 1 - root]? := by simp [State.cellAt, lt]

public theorem get_eq {st : State} {path : Path} (lt : path.root < st.cells.length) :
    st.get path = (st.cells[st.cells.length - 1 - path.root]?).bind (·.get path.sel) := by
  rw [Borrow.NoAlias.State.get_eq, cellAt_eq lt]

public theorem get_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.get ⟨st.cells.length - 1 - idx, []⟩ = st.cells[idx]? := by
  rw [get_eq (show st.cells.length - 1 - idx < st.cells.length by omega)]
  simp only [index_of_level lt]
  cases st.cells[idx]? <;> rfl

/-- A succeeding `State.get` implies its path root lies within `st.cells`. -/
private theorem get_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

/-- Evidence that `path` lies in the specific non-reference cell `targetCell` of `cells`, with
sub-tree `tree` at `path.sel`. This is proof-only evidence. -/
public structure LiesInAt (cells : List Cell) (path : Path) (tree : LabelTree) (targetCell : Cell) :
    Prop where
  /-- the path's root cell level is within `cells` -/
  rootLt : path.root < cells.length
  /-- the cell at level `path.root` is `targetCell` -/
  cell : cells[cells.length - 1 - path.root]? = some targetCell
  /-- `targetCell` holds no reference -/
  noRef : targetCell.ref = false
  /-- the sub-tree of `targetCell` at `path.sel` equals `tree` -/
  labelEq : targetCell.label.atPath path.sel = tree

/-- The cell a path lies in: its target cell holds no reference and its sub-tree at `path.sel` is
`tree`. -/
public abbrev LiesIn (cells : List Cell) (path : Path) (tree : LabelTree) : Prop :=
  ∃ targetCell, LiesInAt cells path tree targetCell

/-- A valid reference target satisfies `LiesIn`. -/
public theorem RefTargetOk.liesIn {cells : List Cell} {idx : Nat} {label : LabelTree} {v : Val}
    {target : RefTarget} (rt : RefTargetOk cells idx label v target) :
    LiesIn cells target.path label := by
  have hbelow := rt.below
  exact ⟨target.cell, ⟨by omega, rt.cell, rt.noRef, rt.labelEq⟩⟩

/-- A path paired with its label tree and read value. This is data. -/
public structure PathRead where
  /-- the store path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree
  /-- the value read at `path` -/
  val : Val

/-- The value at a path into a cell without references holds none. -/
public theorem Holds.get_free {cells : List Cell} {st : State} {pr : PathRead} (h : Holds cells st)
    (lies : LiesIn cells pr.path pr.tree) (got : st.get pr.path = some pr.val) :
    refFree pr.val = true := by
  obtain ⟨targetCell, at_⟩ := lies
  have lt := get_lt got
  rw [get_eq lt, h.length] at got
  rcases hc : st.cells[cells.length - 1 - pr.path.root]? with _ | c <;> rw [hc] at got
  · cases got
  · exact get_refFree ((h.cell _ _ c at_.cell hc).1 at_.noRef) got

/-- A variable index together with its view label and stored value. This is data. -/
public structure ViewQuery where
  /-- the variable index -/
  idx : Nat
  /-- the view label returned by `viewLabel` -/
  label : PlaceLabel
  /-- the value stored in cell `idx` -/
  val : Val

/-- Evidence that `viewLabel` accepts `q.idx` and cell `q.idx` holds `q.val` in `st`. This is
proof-only evidence. -/
public structure ViewAtOk (cells : List Cell) (st : State) (q : ViewQuery) : Prop where
  /-- `viewLabel` accepts `q.idx` with `q.label` -/
  checked : viewLabel cells q.idx = .ok q.label
  /-- `q.idx` is in bounds of `st.cells` -/
  lt : q.idx < st.cells.length
  /-- reading variable `q.idx` yields `q.val` -/
  got : st.get ⟨st.cells.length - 1 - q.idx, []⟩ = some q.val

/-- A variable seen as an array lies in its own cell when it holds an array, and a slice in it
points into a cell of its label. -/
public theorem Holds.resolve_view {cells : List Cell} {st : State} {q : ViewQuery}
    (h : Holds cells st) (ok : ViewAtOk cells st q) :
    (∀ elems, q.val = .agg elems → LiesIn cells ⟨st.cells.length - 1 - q.idx, []⟩ q.label.tree) ∧
      (∀ array start len, q.val = .slice array start len → LiesIn cells array q.label.tree) := by
  rcases q with ⟨idx, l, v⟩
  have hl := ok.checked
  have lt := ok.lt
  have got := ok.got
  dsimp only at hl lt got ⊢
  rw [get_var lt] at got
  simp only [viewLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hl
  have cellOk := h.cell idx c v hc got
  have lt' : idx < cells.length := by
    rw [← h.length]
    exact lt
  constructor
  · rintro elems rfl
    cases hr : c.ref
    · have hrootLt : st.cells.length - 1 - idx < cells.length := by
        have := h.length
        omega
      refine ⟨c, ⟨hrootLt, ?_, hr, rfl⟩⟩
      show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
      rw [h.length, index_of_level lt', hc]
    · obtain ⟨_, rt⟩ := cellOk.2 hr
      have ht := rt.points
      simp [Val.target] at ht
  · rintro array start len rfl
    cases hr : c.ref
    · have := cellOk.1 hr
      simp [pointsBelow] at this
    · obtain ⟨target, rt⟩ := cellOk.2 hr
      have ht := rt.points
      simp only [Val.target, Option.some.injEq] at ht
      rw [ht]
      exact rt.liesIn

/-- Unpacked label components for an indexed place `.index base i`. This is data. -/
public structure IndexPlaceInfo where
  /-- the view label of the base place -/
  view : PlaceLabel
  /-- the label tree of the index atom -/
  idxLabel : LabelTree
  /-- the leaf secrecy bit of the element label -/
  secret : Bool

/-- Evidence that `placeLabel` accepted `.index base i` with components `info`. This is proof-only
evidence. -/
public structure IndexPlaceLabelOk (cells : List Cell) (base : Place) (i : Atom) (l : PlaceLabel)
    (info : IndexPlaceInfo) : Prop where
  /-- `viewPlace` accepts `base` with `info.view` -/
  viewOk : viewPlace cells base = .ok info.view
  /-- `atomLabel` accepts `i` with `info.idxLabel` -/
  idxOk : atomLabel cells i = .ok info.idxLabel
  /-- the base view has leaf tree `.leaf info.secret` -/
  viewTree : info.view.tree = .leaf info.secret
  /-- the resulting label has leaf tree `.leaf info.secret` -/
  labelTree : l.tree = .leaf info.secret
  /-- the resulting index taint combines the base index taint and `info.idxLabel.isSecret` -/
  indexEq : l.index = (info.view.index || info.idxLabel.isSecret)

/-- Unpacking `placeLabel` on an indexed place yields its base view, index label, and element
secrecy bit. -/
public theorem placeLabel_index {cells : List Cell} {base : Place} {i : Atom} {l : PlaceLabel}
    (hl : placeLabel cells (.index base i) = .ok l) :
    ∃ info : IndexPlaceInfo, IndexPlaceLabelOk cells base i l info := by
  have e :
    placeLabel cells (.index base i) =
      (do
        let index ← atomLabel cells i
        let view ← viewPlace cells base
        match view.tree with
        | .leaf _ =>
          return { view with index := view.index || index.isSecret }
        | .node _ _ =>
          refuse "an array or slice cannot have a per-field struct label") := by
    cases base <;> rfl
  rw [e] at hl
  simp only [bind, Except.bind] at hl
  split at hl
  · cases hl
  rename_i li hi
  split at hl
  · cases hl
  rename_i view hv
  cases ht : view.tree <;> simp only [ht, refuse, pure, Except.pure] at hl
  · cases hl
    exact ⟨⟨view, li, _⟩, ⟨hv, hi, ht, rfl, rfl⟩⟩
  · cases hl

/-- Appending a single field index to a path composes `LabelTree.atPath` with `LabelTree.field`. -/
private theorem atPath_append (t : LabelTree) (sel : List Nat) (k : Nat) :
    t.atPath (sel ++ [k]) = (t.atPath sel).field k := by
  induction sel generalizing t with
  | nil => rfl
  | cons a as ih => simp [LabelTree.atPath, ih]

/-- A place paired with its word width, checked label, and resolved path. This is data. -/
public structure PlaceQuery where
  /-- the target word width -/
  width : Width
  /-- the place being resolved -/
  place : Place
  /-- the checked place label -/
  label : PlaceLabel
  /-- the resolved store path -/
  path : Path

/-- Evidence that `q.place` checks at `q.label` in `cells` and resolves to `q.path` in `st`. This
is proof-only evidence. -/
public structure PlaceResolveOk (cells : List Cell) (st : State) (q : PlaceQuery) : Prop where
  /-- `placeLabel` accepts `q.place` with `q.label` -/
  checked : placeLabel cells q.place = .ok q.label
  /-- `q.place` resolves to `q.path` in `st` -/
  resolved : q.place.resolve q.width st = some q.path

/-- Resolving a variable place `.var idx` yields `LiesIn`. -/
private theorem Holds.resolve_var {cells : List Cell} {st : State} {q : PlaceQuery} {idx : Nat}
    (h : Holds cells st) (ok : PlaceResolveOk cells st { q with place := .var idx }) :
    LiesIn cells q.path q.label.tree := by
  have hl := ok.checked
  have hr := ok.resolved
  dsimp only at hl hr
  simp only [placeLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hcr : c.ref <;>
    simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq,
      Except.ok.injEq] at hl
  simp only [Place.resolve] at hr
  split at hr <;> try simp only [reduceCtorEq] at hr
  rename_i lt
  have hpath : ⟨st.cells.length - 1 - idx, []⟩ = q.path := Option.some.inj hr
  have lt' : idx < cells.length := by
    rw [← h.length]
    exact lt
  have at_ : cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = some c := by
    rw [h.length, index_of_level lt', hc]
  have hrootLt : st.cells.length - 1 - idx < cells.length := by
    have := h.length
    omega
  rw [← hpath, ← hl]
  refine ⟨c, ⟨hrootLt, ?_, hcr, rfl⟩⟩
  show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
  rw [at_]

/-- Query data for resolving an indexed place `.index base idx`. This is data. -/
private structure IndexPlaceQuery where
  /-- the target word width -/
  width : Width
  /-- the base place being indexed -/
  base : Place
  /-- the index atom -/
  idx : Atom
  /-- the checked place label -/
  label : PlaceLabel
  /-- the resolved store path -/
  path : Path

/-- `IndexPlaceQuery.toPlaceQuery` embeds an indexed place query as a `PlaceQuery`. -/
private abbrev IndexPlaceQuery.toPlaceQuery (q : IndexPlaceQuery) : PlaceQuery :=
  ⟨q.width, .index q.base q.idx, q.label, q.path⟩

/-- Resolving an indexed place `.index q.base q.idx` yields `LiesIn`, given the induction
hypothesis on `q.base`. -/
private theorem Holds.resolve_index {cells : List Cell} {st : State} {q : IndexPlaceQuery}
    (h : Holds cells st) (ok : PlaceResolveOk cells st q.toPlaceQuery)
    (ih :
      ∀ {lb pb},
        placeLabel cells q.base = .ok lb →
          q.base.resolve q.width st = some pb → LiesIn cells pb lb.tree) :
    LiesIn cells q.path q.label.tree := by
  have hl := ok.checked
  have hr := ok.resolved
  dsimp only [IndexPlaceQuery.toPlaceQuery] at hl hr
  obtain ⟨info, idxOk⟩ := placeLabel_index hl
  rw [idxOk.labelTree]
  simp only [Place.resolve] at hr
  split at hr <;> try simp only [reduceCtorEq] at hr
  rename_i bp n hbp hn
  have views :
    ∀ v,
      st.get bp = some v →
        (∀ elems, v = .agg elems → LiesIn cells bp (.leaf info.secret)) ∧
          (∀ array start len,
            v = .slice array start len → LiesIn cells array (.leaf info.secret)) := by
    intro v got
    cases hbase : q.base with
    | var idx =>
      rw [hbase] at hbp
      have hvo := idxOk.viewOk
      rw [hbase] at hvo
      simp only [Place.resolve] at hbp
      split at hbp <;> cases hbp
      simpa [idxOk.viewTree] using h.resolve_view (q := ⟨idx, info.view, v⟩) ⟨hvo, ‹_›, got⟩
    | _ =>
      have hvo := idxOk.viewOk
      rw [hbase] at hvo
      have lies :=
        ih
          (by
            rw [hbase]
            exact hvo)
          hbp
      refine ⟨fun _ _ => ?_, fun _ _ _ hv => ?_⟩
      · rw [← idxOk.viewTree]
        exact lies
      · have hfree := h.get_free (pr := ⟨bp, info.view.tree, v⟩) lies got
        subst hv
        simp [pointsBelow] at hfree
  split at hr <;> try simp only [reduceCtorEq] at hr
  · rename_i elems hget
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr]
    obtain ⟨tc, at_⟩ := (views _ hget).1 _ rfl
    exact
      ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq, LabelTree.field]⟩⟩
  · rename_i array start len hget
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr]
    obtain ⟨tc, at_⟩ := (views _ hget).2 array start len rfl
    exact
      ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq, LabelTree.field]⟩⟩

/-- Resolving a dereference place `.deref base` yields `LiesIn`. -/
private theorem Holds.resolve_deref {cells : List Cell} {st : State} {q : PlaceQuery} {base : Place}
    (h : Holds cells st) (ok : PlaceResolveOk cells st { q with place := .deref base }) :
    LiesIn cells q.path q.label.tree := by
  have hl := ok.checked
  have hr := ok.resolved
  dsimp only at hl hr
  cases base with
  | var idx =>
    simp only [placeLabel, bind, Except.bind] at hl
    split at hl
    · cases hl
    rename_i lr hlr
    have hlab := Except.ok.inj hl
    simp only [refLabel] at hlr
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hlr
    · cases hlr
    cases hcr : c.ref <;>
      simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq,
        Except.ok.injEq] at hlr
    subst hlr
    simp only [Place.resolve] at hr
    by_cases lt : idx < st.cells.length
    case neg => simp [lt] at hr
    simp only [lt, ite_true] at hr
    split at hr <;> try simp only [reduceCtorEq] at hr
    rename_i target hget
    have hpath := Option.some.inj hr
    rw [get_var lt] at hget
    obtain ⟨rtgt, rt⟩ := (h.cell idx c _ hc hget).2 hcr
    have ht := rt.points
    simp only [Val.target, Option.some.injEq] at ht
    rw [← hpath, ← hlab, ht]
    exact rt.liesIn
  | _ => cases hl

/-- A place the check accepts resolves into a cell that holds no reference and whose sub-tree at
`path.sel` is the place's label tree. -/
public theorem Holds.resolve {cells : List Cell} {st : State} {q : PlaceQuery} (h : Holds cells st)
    (ok : PlaceResolveOk cells st q) : LiesIn cells q.path q.label.tree := by
  match hp : q.place with
  |
  .var
      idx =>
    have ok' : PlaceResolveOk cells st { q with place := .var idx } :=
      ⟨by simpa [hp] using ok.checked, by simpa [hp] using ok.resolved⟩
    exact h.resolve_var ok'
  | .field base k =>
    have hl := ok.checked
    have hr := ok.resolved
    rw [hp] at hl hr
    simp only [placeLabel, bind, Except.bind, pure, Except.pure] at hl
    cases hb : placeLabel cells base with
    | error e => simp [hb] at hl
    | ok lb =>
      simp only [hb, Except.ok.injEq] at hl
      rw [← hl]
      simp only [Place.resolve] at hr
      split at hr
      · rename_i bp hbp
        have hpath : q.path = ⟨bp.root, bp.sel ++ [k]⟩ := Option.some.inj hr.symm
        rw [hpath]
        have sub := h.resolve (q := ⟨q.width, base, lb, bp⟩) ⟨hb, hbp⟩
        obtain ⟨tc, at_⟩ := sub
        exact ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq]⟩⟩
      · cases hr
  |
  .index base
      i =>
    have ok' :
      PlaceResolveOk cells st (IndexPlaceQuery.mk q.width base i q.label q.path).toPlaceQuery :=
      ⟨by simpa [hp] using ok.checked, by simpa [hp] using ok.resolved⟩
    exact h.resolve_index ok' fun hb hr => h.resolve (q := ⟨q.width, base, _, _⟩) ⟨hb, hr⟩
  |
  .deref
      base =>
    have ok' : PlaceResolveOk cells st { q with place := .deref base } :=
      ⟨by simpa [hp] using ok.checked, by simpa [hp] using ok.resolved⟩
    exact h.resolve_deref ok'
termination_by sizeOf q.place
decreasing_by
  · simp [hp]
    omega
  · simp [hp]
    omega

end Millipede.LabelSound

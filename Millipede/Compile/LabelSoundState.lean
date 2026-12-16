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

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow get_refFree)

/-! ## What cells hold -/

/-- The path a reference or slice points along. -/
def _root_.Millipede.Core.Val.target : Val → Option Path
  | .ref path => some path
  | .slice path _ _ => some path
  | _ => none

/-- What the cell with index `idx`, whose label is `cell`, holds, among cells of labels `cells`,
innermost first: a value without references, or a reference or slice into an older cell that holds
no reference and has its label. This is a `Prop`. -/
def CellOk (cells : List Cell) (idx : Nat) (cell : Cell) (v : Val) : Prop :=
  (cell.ref = false → refFree v = true) ∧
  (cell.ref = true → ∃ path, v.target = some path ∧ path.root + idx + 1 < cells.length ∧
      cells[cells.length - 1 - path.root]? = some ⟨cell.secret, false⟩)

/-- A store holds what the labels `cells` say of each of its cells. This is a `Prop`. -/
structure Holds (cells : List Cell) (st : State) : Prop where
  /-- the store has a cell for each label -/
  length : st.cells.length = cells.length
  /-- each cell holds what its label says -/
  cell : ∀ idx c v, cells[idx]? = some c → st.cells[idx]? = some v → CellOk cells idx c v

/-- The stores of two runs hold what the labels `cells` say, agree on the public cells and on the
length of every slice held by a cell, and their worlds agree on public events. This is a `Prop`. -/
structure Rel (labels : Callee → Option FnLabels) (cells : List Cell) (st₁ st₂ : State) : Prop where
  /-- the first store holds -/
  holds₁ : Holds cells st₁
  /-- the second store holds -/
  holds₂ : Holds cells st₂
  /-- the public cells are equal -/
  same : ∀ (idx : Nat) (c : Cell), cells[idx]? = some c → c.secret = false →
    st₁.cells[idx]? = st₂.cells[idx]?
  /-- every cell holding a slice holds one of the same length in both runs -/
  sliceLen : ∀ (idx : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
    st₁.cells[idx]? = some (.slice a₁ s₁ n₁) → st₂.cells[idx]? = some (.slice a₂ s₂ n₂) →
    n₁ = n₂
  /-- the worlds agree on public events -/
  world : publicTrace labels st₁.world = publicTrace labels st₂.world

/-- A run from `st` to `st'` changed no public cell, no cell holding a reference or slice, and no
event. This is a `Prop`. -/
structure Keeps (cells : List Cell) (st st' : State) : Prop where
  /-- the public cells and the cells holding a reference or slice are as they were -/
  same : ∀ (idx : Nat) (c : Cell), cells[idx]? = some c → (c.secret = false ∨ c.ref = true) →
    st'.cells[idx]? = st.cells[idx]?
  /-- the world is as it was -/
  world : st'.world = st.world

theorem Keeps.refl (cells : List Cell) (st : State) : Keeps cells st st := ⟨fun _ _ _ _ => rfl, rfl⟩

theorem Keeps.trans {cells : List Cell} {a b c : State} (ab : Keeps cells a b) (bc : Keeps cells b c) :
    Keeps cells a c :=
  ⟨fun idx cell h s => (bc.same idx cell h s).trans (ab.same idx cell h s), bc.world.trans ab.world⟩

/-- Two related stores, each changed by a run that keeps the public cells, the reference cells
and the world, stay related when the changed stores hold. -/
theorem Rel.keeps {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st₁' st₂' : State}
    (rel : Rel labels cells st₁ st₂) (k₁ : Keeps cells st₁ st₁') (k₂ : Keeps cells st₂ st₂')
    (h₁ : Holds cells st₁') (h₂ : Holds cells st₂') : Rel labels cells st₁' st₂' := by
  refine ⟨h₁, h₂, fun idx c hc s => by
    rw [k₁.same idx c hc (.inl s), k₂.same idx c hc (.inl s), rel.same idx c hc s],
    fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_,
    by rw [k₁.world, k₂.world, rel.world]⟩
  have lt : idx < cells.length := h₁.length ▸ (List.getElem?_eq_some_iff.mp g₁).1
  obtain ⟨c, hc⟩ : ∃ c, cells[idx]? = some c := ⟨cells[idx], List.getElem?_eq_getElem lt⟩
  have ref : c.ref = true := by
    cases r : c.ref
    · have := (h₁.cell idx c _ hc g₁).1 r; simp [pointsBelow] at this
    · rfl
  rw [k₁.same idx c hc (.inr ref)] at g₁
  rw [k₂.same idx c hc (.inr ref)] at g₂
  exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- A cell's index from its level, in a store of `n` cells. -/
theorem index_of_level {n root : Nat} (lt : root < n) : n - 1 - (n - 1 - root) = root := by omega

/-! ## Ticks, pushes and pops -/

@[simp] theorem tick_cells (st : State) : st.tick.cells = st.cells := rfl
@[simp] theorem tick_world (st : State) : st.tick.world = st.world := rfl
@[simp] theorem push_cells (st : State) (v : Val) : (st.push v).cells = v :: st.cells := rfl
@[simp] theorem push_world (st : State) (v : Val) : (st.push v).world = st.world := rfl
@[simp] theorem pop_cells (st : State) : st.pop.cells = st.cells.tail := rfl
@[simp] theorem pop_world (st : State) : st.pop.world = st.world := rfl

theorem Holds.tick {cells : List Cell} {st : State} (h : Holds cells st) : Holds cells st.tick :=
  ⟨h.length, h.cell⟩

theorem Rel.tick {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    (rel : Rel labels cells st₁ st₂) : Rel labels cells st₁.tick st₂.tick :=
  ⟨rel.holds₁.tick, rel.holds₂.tick, rel.same, rel.sliceLen, rel.world⟩

/-- The label of an older cell, by level, under one more, younger cell. -/
theorem level_push {α : Type} {cells : List α} {c : α} {root : Nat} (lt : root < cells.length) :
    (c :: cells)[(c :: cells).length - 1 - root]? = cells[cells.length - 1 - root]? := by
  rw [show (c :: cells).length - 1 - root = (cells.length - 1 - root) + 1 by simp; omega]; simp

theorem cellAt_push {st : State} {v : Val} {root : Nat} (lt : root < st.cells.length) :
    (st.push v).cellAt root = st.cellAt root := by
  simp only [State.cellAt, push_cells, List.length_cons, lt, show root < st.cells.length + 1 by omega,
    ite_true]
  exact level_push lt

theorem cellAt_pop {st : State} {root : Nat} (lt : root + 1 < st.cells.length) :
    st.pop.cellAt root = st.cellAt root := by
  obtain ⟨c, rest, e⟩ : ∃ c rest, st.cells = c :: rest := by
    cases h : st.cells <;> simp_all
  have lt' : root < rest.length := by rw [e] at lt; simp at lt; omega
  simp only [State.cellAt, pop_cells, e, List.tail_cons, lt', ite_true, List.length_cons,
    show root < rest.length + 1 by omega]
  exact (level_push (c := c) lt').symm

/-- What a cell holds stays so under one more, younger cell. -/
theorem CellOk.push {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk cells idx c v) : CellOk (new :: cells) (idx + 1) c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨path, target, lt, hat⟩ := ok.2 r
  exact ⟨path, target, by simp; omega, by rw [level_push (by omega)]; exact hat⟩

/-- What a cell holds stays so once the youngest cell is gone. -/
theorem CellOk.pop {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk (new :: cells) (idx + 1) c v) : CellOk cells idx c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨path, target, lt, hat⟩ := ok.2 r
  simp only [List.length_cons] at lt
  exact ⟨path, target, by omega, by rw [level_push (by omega)] at hat; exact hat⟩

theorem Holds.push {cells : List Cell} {st : State} {c : Cell} {v : Val} (h : Holds cells st)
    (top : CellOk (c :: cells) 0 c v) :
    Holds (c :: cells) (st.push v) := by
  refine ⟨by simp [h.length], fun idx c' v' hc hv => ?_⟩
  cases idx with
  | zero => simp at hc hv; subst hc hv; exact top
  | succ idx => simp at hc hv; exact (h.cell idx c' v' hc hv).push

theorem Holds.pop {cells : List Cell} {st : State} {c : Cell} (h : Holds (c :: cells) st) :
    Holds cells st.pop := by
  have get : ∀ {idx v'}, st.pop.cells[idx]? = some v' → st.cells[idx + 1]? = some v' := by
    intro idx v' hv; simp only [pop_cells] at hv; rw [← hv]; cases st.cells <;> simp
  exact ⟨by simp [h.length], fun idx c' v' hc hv =>
    (h.cell (idx + 1) c' v' (by simpa using hc) (get hv)).pop⟩

theorem Rel.push {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State} {c : Cell}
    {v₁ v₂ : Val} (rel : Rel labels cells st₁ st₂) (top₁ : CellOk (c :: cells) 0 c v₁)
    (top₂ : CellOk (c :: cells) 0 c v₂) (same : c.secret = false → v₁ = v₂)
    (slice : ∀ a₁ a₂ s₁ s₂ n₁ n₂, v₁ = .slice a₁ s₁ n₁ → v₂ = .slice a₂ s₂ n₂ → n₁ = n₂) :
    Rel labels (c :: cells) (st₁.push v₁) (st₂.push v₂) := by
  refine ⟨rel.holds₁.push top₁, rel.holds₂.push top₂, fun idx c' hc s => ?_,
    fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩
  · cases idx with
    | zero => simp at hc; subst hc; simp [same s]
    | succ idx => simpa using rel.same idx c' (by simpa using hc) s
  · cases idx with
    | zero => simp at g₁ g₂; exact slice a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂
    | succ idx =>
      simpa using rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

theorem Rel.pop {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State} {c : Cell}
    (rel : Rel labels (c :: cells) st₁ st₂) : Rel labels cells st₁.pop st₂.pop := by
  refine ⟨rel.holds₁.pop, rel.holds₂.pop, fun idx c' hc s => ?_,
    fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩
  · have := rel.same (idx + 1) c' (by simpa using hc) s
    simp only [pop_cells]
    rcases h₁ : st₁.cells with _ | ⟨_, _⟩ <;> rcases h₂ : st₂.cells with _ | ⟨_, _⟩ <;>
      simp_all
  · have get : ∀ {st : State} {v : Val}, st.pop.cells[idx]? = some v → st.cells[idx + 1]? = some v := by
      intro st v hv; simp only [pop_cells] at hv; rw [← hv]; cases st.cells <;> simp
    exact rel.sliceLen (idx + 1) a₁ a₂ s₁ s₂ n₁ n₂ (get g₁) (get g₂)

theorem Keeps.push {cells : List Cell} {st st' : State} {c : Cell} {v : Val}
    (k : Keeps (c :: cells) (st.push v) st') : Keeps cells st st'.pop := by
  refine ⟨fun idx c' hc s => ?_, by simpa using k.world⟩
  have := k.same (idx + 1) c' (by simpa using hc) s
  simp only [pop_cells]
  rcases h : st'.cells with _ | ⟨_, _⟩ <;> simp_all

/-! ## Atoms -/

theorem atomLabel_var {cells : List Cell} {idx : Nat} {l : Bool}
    (h : atomLabel cells (.var idx) = .ok l) :
    ∃ c, cells[idx]? = some c ∧ c.ref = false ∧ c.secret = l := by
  simp only [atomLabel] at h
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at h
  · cases h
  · cases hr : c.ref <;> simp only [hr, refuse, Bool.false_eq_true, ite_false, ite_true,
      reduceCtorEq, Except.ok.injEq] at h
    exact ⟨c, rfl, hr, h⟩

/-- The value of an atom the check accepts holds no reference. -/
theorem Holds.atom_free {cells : List Cell} {st : State} {width : Width} {a : Atom} {l : Bool}
    {v : Val} (h : Holds cells st) (hl : atomLabel cells a = .ok l) (hv : a.eval width st.cells = some v) :
    refFree v = true := by
  cases a with
  | var idx =>
    obtain ⟨c, hc, plain, -⟩ := atomLabel_var hl
    exact (h.cell idx c v hc hv).1 plain
  | lit ty n => simp only [Atom.eval] at hv; split at hv <;> cases hv; rfl
  | unit => cases hv; rfl

/-- Two related runs give a public atom the same value. -/
theorem Rel.atom_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {a : Atom} (rel : Rel labels cells st₁ st₂) (hl : atomLabel cells a = .ok false) :
    a.eval width st₁.cells = a.eval width st₂.cells := by
  cases a with
  | var idx =>
    obtain ⟨c, hc, -, s⟩ := atomLabel_var hl
    exact rel.same idx c hc s
  | lit _ _ => rfl
  | unit => rfl

theorem Rel.atom_scalar {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {a : Atom} {ty : Scalar} (rel : Rel labels cells st₁ st₂)
    (hl : atomLabel cells a = .ok false) :
    a.evalScalar width st₁.cells ty = a.evalScalar width st₂.cells ty := by
  simp only [Atom.evalScalar, rel.atom_eq hl]

theorem Rel.atom_nat {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {a : Atom} (rel : Rel labels cells st₁ st₂)
    (hl : atomLabel cells a = .ok false) :
    a.evalNat width st₁.cells = a.evalNat width st₂.cells := by
  simp only [Atom.evalNat, rel.atom_eq hl]

/-! ## Places -/

theorem cellAt_eq {st : State} {root : Nat} (lt : root < st.cells.length) :
    st.cellAt root = st.cells[st.cells.length - 1 - root]? := by
  simp [State.cellAt, lt]

theorem get_eq {st : State} {path : Path} (lt : path.root < st.cells.length) :
    st.get path = (st.cells[st.cells.length - 1 - path.root]?).bind (·.get path.sel) := by
  rw [Borrow.NoAlias.State.get_eq, cellAt_eq lt]

theorem get_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.get ⟨st.cells.length - 1 - idx, []⟩ = st.cells[idx]? := by
  rw [get_eq (show st.cells.length - 1 - idx < st.cells.length by omega)]
  simp only [index_of_level lt]; cases st.cells[idx]? <;> rfl

theorem get_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h; split at h <;> (try split at h) <;> simp_all

/-- A value without references is no slice and no reference. -/
theorem refFree_target {v : Val} (free : refFree v = true) : v.target = none := by
  cases v <;> simp_all [Val.target, pointsBelow]

/-- The cell a path lies in: its label, and that it holds no reference. -/
abbrev LiesIn (cells : List Cell) (path : Path) (secret : Bool) : Prop :=
  path.root < cells.length ∧ cells[cells.length - 1 - path.root]? = some ⟨secret, false⟩

/-- The value at a path into a cell without references holds none. -/
theorem Holds.get_free {cells : List Cell} {st : State} {path : Path} {s : Bool} {v : Val}
    (h : Holds cells st) (lies : LiesIn cells path s) (got : st.get path = some v) :
    refFree v = true := by
  obtain ⟨-, cell⟩ := lies
  have lt := get_lt got
  rw [get_eq lt, h.length] at got
  rcases hc : st.cells[cells.length - 1 - path.root]? with _ | c <;> rw [hc] at got
  · cases got
  · exact get_refFree ((h.cell _ _ c cell hc).1 rfl) got

/-- A variable seen as an array lies in its own cell when it holds an array, and a slice in it
points into a cell of its label. -/
theorem Holds.resolve_view {cells : List Cell} {st : State} {idx : Nat} {l : PlaceLabel}
    {v : Val} (h : Holds cells st) (hl : viewLabel cells idx = .ok l) (lt : idx < st.cells.length)
    (got : st.get ⟨st.cells.length - 1 - idx, []⟩ = some v) :
    (∀ elems, v = .agg elems → LiesIn cells ⟨st.cells.length - 1 - idx, []⟩ l.root) ∧
    (∀ array start len, v = .slice array start len → LiesIn cells array l.root) := by
  rw [get_var lt] at got
  simp only [viewLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hl
  have ok := h.cell idx c v hc got
  have lt' : idx < cells.length := h.length ▸ lt
  constructor
  · rintro elems rfl
    cases hr : c.ref
    · refine ⟨show st.cells.length - 1 - idx < cells.length by have := h.length; omega, ?_⟩
      show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
      rw [h.length, index_of_level lt', hc]; cases c; simp_all
    · obtain ⟨_, ht, -⟩ := ok.2 hr; simp [Val.target] at ht
  · rintro array start len rfl
    cases hr : c.ref
    · have := ok.1 hr; simp [pointsBelow] at this
    · obtain ⟨t, ht, tlt, tcell⟩ := ok.2 hr
      simp only [Val.target, Option.some.injEq] at ht; subst ht
      exact ⟨by omega, tcell⟩

theorem placeLabel_index {cells : List Cell} {base : Place} {i : Atom} {l : PlaceLabel}
    (hl : placeLabel cells (.index base i) = .ok l) :
    ∃ view li, viewPlace cells base = .ok view ∧ atomLabel cells i = .ok li ∧ l.root = view.root ∧
      l.index = (view.index || li) := by
  have e : placeLabel cells (.index base i) = (do
      let index ← atomLabel cells i
      let view ← viewPlace cells base
      return { view with index := view.index || index }) := by
    cases base <;> rfl
  rw [e] at hl
  simp only [bind, Except.bind] at hl
  split at hl
  · cases hl
  rename_i li hi
  split at hl
  · cases hl
  rename_i view hv
  cases hl; exact ⟨view, li, hv, hi, rfl, rfl⟩

/-- A place the check accepts resolves into a cell that holds no reference and has the label the
check gives the place's root. -/
theorem Holds.resolve {cells : List Cell} {st : State} {width : Width} (h : Holds cells st)
    {p : Place} {l : PlaceLabel} {path : Path} (hl : placeLabel cells p = .ok l)
    (hr : p.resolve width st = some path) : LiesIn cells path l.root := by
  match p with
  | .var idx =>
    simp only [placeLabel] at hl
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
    · cases hl
    cases hcr : c.ref <;> simp only [hcr, refuse, ite_true, ite_false,
      Bool.false_eq_true, reduceCtorEq, Except.ok.injEq] at hl
    subst hl
    simp only [Place.resolve] at hr
    split at hr <;> cases hr
    rename_i lt
    have lt' : idx < cells.length := h.length ▸ lt
    have at_ : cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = some c := by
      rw [h.length, index_of_level lt', hc]
    refine ⟨show st.cells.length - 1 - idx < cells.length by have := h.length; omega, ?_⟩
    show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
    rw [at_]; cases c; simp_all
  | .field base k =>
    simp only [Place.resolve] at hr
    split at hr <;> cases hr
    rename_i bp hb
    exact h.resolve (width := width) (p := base) (path := bp) hl hb
  | .index base i =>
    have ih := fun {l path} => h.resolve (width := width) (p := base) (l := l) (path := path)
    obtain ⟨view, -, hview, -, hroot, -⟩ := placeLabel_index hl
    rw [hroot]
    simp only [Place.resolve] at hr
    split at hr <;> try cases hr
    rename_i bp n hbp hn
    have views : ∀ v, st.get bp = some v →
        (∀ elems, v = .agg elems → LiesIn cells bp view.root) ∧
        (∀ array start len, v = .slice array start len → LiesIn cells array view.root) := by
      intro v got
      cases base with
      | var idx =>
        simp only [Place.resolve] at hbp; split at hbp <;> cases hbp
        exact h.resolve_view hview (by assumption) got
      | _ =>
        have lies := ih hview hbp
        refine ⟨fun _ _ => lies, fun _ _ _ hv => ?_⟩
        have := h.get_free lies got; subst hv; simp [pointsBelow] at this
    split at hr <;> try cases hr
    · rename_i elems hget
      split at hr <;> cases hr
      exact (views _ hget).1 _ rfl
    · rename_i array start len hget
      split at hr <;> cases hr
      exact (views _ hget).2 array start len rfl
  | .deref base =>
    cases base with
    | var idx =>
      simp only [placeLabel, bind, Except.bind] at hl
      split at hl; · cases hl
      rename_i lr hlr
      cases hl
      simp only [refLabel] at hlr
      rcases hc : cells[idx]? with _ | c <;> rw [hc] at hlr
      · cases hlr
      cases hcr : c.ref <;> simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true,
        reduceCtorEq, Except.ok.injEq] at hlr
      subst hlr
      simp only [Place.resolve] at hr
      by_cases lt : idx < st.cells.length
      case neg => simp [lt] at hr
      simp only [lt, ite_true] at hr
      split at hr <;> cases hr
      rename_i target hget
      rw [get_var lt] at hget
      obtain ⟨t, ht, tlt, tcell⟩ := (h.cell idx c _ hc hget).2 hcr
      simp only [Val.target, Option.some.injEq] at ht; subst ht
      exact ⟨by omega, tcell⟩
    | _ => cases hl

end Millipede.LabelSound

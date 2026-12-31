module

public import Millipede.Compile.InlineProofs
import Millipede.Core.PathLens

/-!
# A run in a caller's store

A substitute runs the callee's body in the caller's store, with the callee's frame above the
caller's cells and the substitute's own bindings. `eval_embed` proves that any in-scope term runs
the same way there, maintaining `Embed.Holds` (the frame's cells above `Embed.below`, with every
reference and slice moved by `Embed.path`, and an optional slice `Window` backed in place by the
caller's array).

- Store and window definitions: `Window`, `Embed`, `Embed.LowWindow`, `Embed.Low`, `Embed.Holds`,
  `Embed.Fine`, `Embed.Room`, `Embed.Fits`, `Embed.Ran`, `Movable`, and `Embed.EvalOut`.
- Partial lens homomorphism laws: `Embed.Holds.get`, `Embed.Holds.set`, `Embed.Fits.resolve`,
  `Embed.Holds.disjoint`, `Embed.Holds.passArgs`, and `Embed.Holds.writeBack`, built on
  `Millipede.Core.PathLens`.
- Main simulation theorem: `eval_embed`, obtained by instantiating `FrameMorph.eval` from
  `Millipede.Compile.InlineProofs`.
-/

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree allPointBelow Visit visits refFree_of_apply)

/-! ## Re-exported store-extension optics -/

/-- Prepending cells above `st.cells` leaves every level below `st.cells.length` unchanged. -/
public theorem cellAt_above {st : State} {above : List Val} {level : Nat}
    (lt : level < st.cells.length) :
    ({ st with cells := above ++ st.cells } : State).cellAt level = st.cellAt level :=
  State.cellAt_above rfl lt

/-- A path into the cells below reads the same value with more cells above them. -/
public theorem get_above {s st : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.get path = some v) : s.get path = some v :=
  State.get_above cells h

/-- A path into the cells below writes them alike with more cells above them. -/
public theorem set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } :=
  State.set_above cells h

/-! ## The embedding -/

/-- Where the elements of a slice parameter lie: the frame's target cell at `level` stands for
the run of `len` elements from element `start` of the array at `array`, in the cells below the
frame. This is data. -/
public structure Window where
  /-- the level of the slice parameter's target cell in the frame -/
  level : Nat
  /-- the path of the caller's array, in the cells below the frame -/
  array : Path
  /-- the first element of the run -/
  start : Nat
  /-- the number of elements of the run -/
  len : Nat

/-- How a callee's frame sits in a caller's store: on the cells `below`, each of its levels moved
up by their number, and with at most one target cell a window onto an array below. This is
data. -/
public structure Embed where
  /-- the cells below the frame -/
  below : List Val
  /-- the window, when a slice parameter's elements stay in the caller's array -/
  window : Option Window

namespace Embed

/-- The window whose target cell is at a level. -/
@[expose]
public def at? (embed : Embed) (level : Nat) : Option Window :=
  embed.window.filter (·.level == level)

/-- A selector into the window's cell as one into the caller's array, its first element moved
past the run's start. -/
@[expose]
public def shiftSel (start : Nat) : List Nat → List Nat
  | [] => []
  | k :: rest => (start + k) :: rest

/-- The path in the caller's store of a path of the frame. -/
@[expose]
public def path (embed : Embed) (p : Path) : Path :=
  match embed.at? p.root with
  | some w => ⟨w.array.root, w.array.sel ++ shiftSel w.start p.sel⟩
  | none => ⟨p.root + embed.below.length, p.sel⟩

/-- How far a slice of the array at a path starts in the caller's array past its own start: the
run's start for the window's cell, and nothing for any other array. -/
@[expose]
public def offset (embed : Embed) (p : Path) : Nat :=
  match embed.at? p.root, p.sel with
  | some w, [] => w.start
  | _, _ => 0

/-- Whether a path names the window's cell as a whole. -/
@[expose]
public def whole (embed : Embed) (p : Path) : Bool :=
  (embed.at? p.root).isSome && p.sel.isEmpty

mutual
/-- The value in the caller's store, every reference and slice it holds moved. -/
@[expose]
public def val (embed : Embed) : Val → Val
  | .unit => .unit
  | .scalar ty n => .scalar ty n
  | .agg elems => .agg (embed.vals elems)
  | .enum tag payload => .enum tag (embed.val payload)
  | .ref target => .ref (embed.path target)
  | .slice array start len => .slice (embed.path array) (embed.offset array + start) len
/-- The values in the caller's store. -/
@[expose]
public def vals (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => embed.val v :: embed.vals vs
end

@[simp]
public theorem vals_eq (embed : Embed) : ∀ vs : List Val, embed.vals vs = vs.map embed.val
  | [] => rfl
  | v :: vs => by simp [vals, vals_eq embed vs]

/-- How a signal's value reads in the caller's store. -/
@[expose]
public def signal (embed : Embed) : Signal → Signal
  | .normal v => .normal (embed.val v)
  | .ret v => .ret (embed.val v)
  | signal => signal

/-- The frame's cells in the caller's store, innermost first: each value moved, and the
window's cell `()`, since its elements are in the caller's array. -/
@[expose]
public def frame (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => (if (embed.at? vs.length).isSome then .unit else embed.val v) :: embed.frame vs

/-- Witness that `low` holds the caller's `embed.below` cells with window `w`'s slice replaced by
the moved elements `elems` from `small`. This is proof-only evidence. -/
public structure LowWindow (embed : Embed) (small : State) (low : List Val) (w : Window)
    (elems arr : List Val) : Prop where
  /-- the window's cell in `small` holds `elems` -/
  cell : small.cellAt w.level = some (.agg elems)
  /-- the window's cell has `w.len` elements -/
  len : elems.length = w.len
  /-- the caller's array in `embed.below` holds `arr` -/
  got : State.get ⟨embed.below, [], 0⟩ w.array = some (.agg arr)
  /-- the run fits in `arr`, or is empty -/
  fits : w.len = 0 ∨ w.start + w.len ≤ arr.length
  /-- splicing the moved elements into `arr` produces `low` -/
  set :
    State.set ⟨embed.below, [], 0⟩ w.array
        (.agg (arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len))) =
      some ⟨low, [], 0⟩

/-- The cells below the frame in the caller's store, given the frame's state: `below`, with the
window's run of elements replaced by those of the window's cell, moved. The caller's array has
room for the run unless the run is empty. This is a `Prop`. -/
@[expose]
public def Low (embed : Embed) (small : State) (low : List Val) : Prop :=
  match embed.window with
  | none => low = embed.below
  | some w => ∃ elems arr, LowWindow embed small low w elems arr

/-- A state of the caller's store holds a state of the frame: its cells are the frame's above the
cells `Low` gives, and its world and steps are the frame's. This is a `Prop`. -/
public structure Holds (embed : Embed) (small big : State) : Prop where
  /-- the frame's cells, moved, above the cells below -/
  cells : ∃ low, big.cells = embed.frame small.cells ++ low ∧ embed.Low small low
  /-- the same world -/
  world : big.world = small.world
  /-- the same steps -/
  steps : big.steps = small.steps

mutual
/-- Whether a value names the window's cell only through its elements: no reference names the
cell as a whole, and a slice of the cell lies inside it. -/
@[expose]
public def okVal (embed : Embed) : Val → Bool
  | .unit | .scalar .. => true
  | .agg elems => embed.okVals elems
  | .enum _ payload => embed.okVal payload
  | .ref target => !embed.whole target
  | .slice array start len =>
    match embed.at? array.root, array.sel with
    | some w, [] => decide (start + len ≤ w.len)
    | _, _ => true
/-- Whether each value names the window's cell only through its elements. -/
@[expose]
public def okVals (embed : Embed) : List Val → Bool
  | [] => true
  | v :: vs => embed.okVal v && embed.okVals vs
end

/-- The cells of a state name the window's cell only through its elements. This is a `Prop`. -/
@[expose]
public def Fine (embed : Embed) (st : State) : Prop :=
  ∀ v ∈ st.cells, embed.okVal v = true

/-- The window's cell lies below the `k` innermost cells of a state, which are the only ones a
term in scope of `k` variables names. This is a `Prop`. -/
@[expose]
public def Room (embed : Embed) (k : Nat) (st : State) : Prop :=
  ∀ w, embed.window = some w → w.level + k < st.cells.length

/-! ### Value optics under `Embed` -/

public theorem at?_eq_some {embed : Embed} {level : Nat} {w : Window} :
    embed.at? level = some w ↔ embed.window = some w ∧ w.level = level := by
  cases h : embed.window with
  | none => simp only [at?, h, Option.filter_none, reduceCtorEq, false_and]
  | some w' =>
    by_cases eq : w'.level = level <;> simp [at?, h, Option.filter, eq]
    · rintro rfl
      exact eq
    · rintro rfl eq'
      exact eq eq'

private theorem okVals_iff (embed : Embed) :
    ∀ vs : List Val, embed.okVals vs = true ↔ ∀ v ∈ vs, embed.okVal v = true
  | [] => by simp only [okVals, List.not_mem_nil, false_implies, implies_true]
  | v :: vs => by
    simp only [okVals, Bool.and_eq_true, okVals_iff embed vs, List.mem_cons, forall_eq_or_imp]

/-- A value without references does not move. -/
public theorem val_free (embed : Embed) (v : Val) (h : refFree v = true) : embed.val v = v := by
  induction v using
    Val.rec (motive_2 := fun vs => allPointBelow 0 vs = true → vs.map embed.val = vs) with
  | unit
  | scalar
  | nil => rfl
  | agg _ ih => exact congrArg Val.agg (by simpa only [vals_eq] using ih h)
  | enum tag _ ih => exact congrArg (Val.enum tag) (ih h)
  | ref _
  | slice _ _ _ => cases h
  | cons _ _ ih1 ih2 =>
    rename_i hm
    simp only [allPointBelow, Bool.and_eq_true] at hm
    simp only [List.map_cons, ih1 hm.1, ih2 hm.2]

public theorem vals_free' {embed : Embed} {vs : List Val} (h : ∀ v ∈ vs, refFree v = true) :
    vs.map embed.val = vs :=
  (List.map_congr_left fun v member => val_free embed v (h v member)).trans (List.map_id' vs)

/-- A value without references names no cell at all. -/
public theorem okVal_free (embed : Embed) (v : Val) (h : refFree v = true) :
    embed.okVal v = true := by
  induction v using
    Val.rec (motive_2 := fun vs => allPointBelow 0 vs = true → embed.okVals vs = true) with
  | unit
  | scalar
  | nil => rfl
  | agg _ ih
  | enum _ _ ih => exact ih h
  | ref _
  | slice _ _ _ => cases h
  | cons _ _ ih1 ih2 =>
    rename_i hm
    simp only [allPointBelow, Bool.and_eq_true] at hm
    simp only [okVals, ih1 hm.1, ih2 hm.2, Bool.and_self]

private theorem val_nonAgg (embed : Embed) :
    ∀ v, (∀ elems, v ≠ .agg elems) → ∀ elems, embed.val v ≠ .agg elems := fun v hNon _ hEq =>
  match v, hEq with
  | .agg _, _ => hNon _ rfl

/-- Selecting a part of a moved value selects the moved part. -/
private theorem get_val (embed : Embed) (sel : List Nat) (v : Val) :
    (embed.val v).get sel = (v.get sel).map embed.val :=
  Val.get_hom (fun _ => by simp only [val, vals_eq]) (val_nonAgg embed) sel v

/-- Replacing a part of a moved value by a moved value moves the replaced value. -/
private theorem set_val (embed : Embed) (sel : List Nat) (v new : Val) :
    (embed.val v).set sel (embed.val new) = (v.set sel new).map embed.val :=
  Val.set_hom (fun _ => by simp only [val, vals_eq]) (val_nonAgg embed) sel v new

/-! ### Frame cells and state invariants -/

@[simp]
public theorem frame_length (embed : Embed) :
    ∀ cells : List Val, (embed.frame cells).length = cells.length
  | [] => rfl
  | _ :: vs => congrArg Nat.succ (frame_length embed vs)

/-- The cell at index `idx` of the frame in the caller's store. -/
public theorem frame_getElem (embed : Embed) :
    ∀ (cells : List Val) (idx : Nat) (v : Val),
      cells[idx]? = some v →
        (embed.frame cells)[idx]? =
          some (if (embed.at? (cells.length - 1 - idx)).isSome then .unit else embed.val v)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by
    cases h
    rfl
  | _ :: vs, idx + 1, v, h => by
    simp only [frame, List.getElem?_cons_succ, frame_getElem embed vs idx v h, List.length_cons,
      show vs.length + 1 - 1 - (idx + 1) = vs.length - 1 - idx by omega]

/-- Writing a cell of the frame writes its moved value, or nothing for the window's cell. -/
private theorem frame_set (embed : Embed) :
    ∀ (cells : List Val) (idx : Nat) (v : Val),
      idx < cells.length →
        embed.frame (cells.set idx v) =
          (embed.frame cells).set idx
            (if (embed.at? (cells.length - 1 - idx)).isSome then .unit else embed.val v)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: vs, idx + 1, v, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [List.set_cons_succ, frame, List.length_set, frame_set embed vs idx v h,
      List.length_cons, show vs.length + 1 - 1 - (idx + 1) = vs.length - 1 - idx by omega]

/-- Updating the window cell leaves the moved frame unchanged because its slot holds `()`. -/
private theorem frame_set_window {embed : Embed} {cells : List Val} {idx : Nat} {v : Val}
    (lt : idx < cells.length) (atw : (embed.at? (cells.length - 1 - idx)).isSome = true) :
    embed.frame (cells.set idx v) = embed.frame cells := by
  have got := frame_getElem embed cells idx _ (List.getElem?_eq_getElem lt)
  rw [ite_eq_left atw] at got
  rw [frame_set embed cells idx v lt, ite_eq_left atw, ← (List.getElem?_eq_some_iff.mp got).2,
    List.set_getElem_self]

public theorem Low.length {embed : Embed} {small : State} {low : List Val}
    (h : embed.Low small low) : low.length = embed.below.length := by
  cases hw : embed.window <;> simp only [Low, hw] at h
  · rw [h]
  · obtain ⟨_, _, lw⟩ := h
    simpa using State.set_length lw.set

/-- `Low` reads only the window's cell. -/
public theorem Low.congr {embed : Embed} {small small' : State} {low : List Val}
    (h : embed.Low small low)
    (same : ∀ w, embed.window = some w → small'.cellAt w.level = small.cellAt w.level) :
    embed.Low small' low := by
  cases hw : embed.window <;> simp only [Low, hw] at h ⊢
  · exact h
  · obtain ⟨elems, arr, lw⟩ := h
    exact ⟨elems, arr, ⟨(same _ hw).trans lw.cell, lw.len, lw.got, lw.fits, lw.set⟩⟩

public theorem at?_none_of_lt {embed : Embed} {level : Nat}
    (lt : ∀ w, embed.window = some w → w.level < level) : embed.at? level = none := by
  cases h : embed.at? level with
  | none => rfl
  | some w =>
    obtain ⟨hw, eq⟩ := at?_eq_some.mp h
    have := lt w hw
    omega

/-- A variable in scope names no window's cell. -/
public theorem at?_var {embed : Embed} {k idx : Nat} {small : State} (room : embed.Room k small)
    (lt : idx < k) : embed.at? (small.cells.length - 1 - idx) = none :=
  at?_none_of_lt fun w hw => by
    have := room w hw
    omega

public theorem Holds.cellAt {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {level : Nat} (free : embed.at? level = none) :
    big.cellAt (level + embed.below.length) = (small.cellAt level).map embed.val := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  simp only [State.cellAt, cells, List.length_append, frame_length, lowOk.length]
  by_cases lt : level < small.cells.length
  · have hv :=
      List.getElem?_eq_getElem (l := small.cells) (i := small.cells.length - 1 - level) (by omega)
    rw [ite_eq_left (by omega), ite_eq_left lt,
      show
        small.cells.length + embed.below.length - 1 - (level + embed.below.length) =
          small.cells.length - 1 - level
        by omega,
      List.getElem?_append_left
        (by
          simpa only [frame_length] using
            (show small.cells.length - 1 - level < small.cells.length by omega)),
      frame_getElem embed _ _ _ hv, hv,
      show small.cells.length - 1 - (small.cells.length - 1 - level) = level by omega, free]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right lt]
    rfl

public theorem Holds.tick {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    embed.Holds small.tick big.tick := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  exact ⟨⟨low, cells, lowOk.congr fun _ _ => rfl⟩, holds.world, by simp [State.tick, holds.steps]⟩

public theorem Holds.push {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 0 small) (v : Val) :
    embed.Holds (small.push v) (big.push (embed.val v)) := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.push, cells, frame,
      at?_none_of_lt fun w hw => by simpa only [Nat.add_zero] using room w hw, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, List.cons_append]
  · rw [Borrow.NoAlias.cellAt_push,
      ite_eq_right (Nat.ne_of_lt (by simpa only [Nat.add_zero] using room w hw))]

public theorem Holds.pop {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 1 small) (nonempty : small.cells ≠ []) : embed.Holds small.pop big.pop := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  obtain ⟨v, rest, hs⟩ := List.exists_cons_of_ne_nil nonempty
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.pop, cells, hs, frame, List.cons_append, List.tail_cons]
  · have := room w hw
    simp only [State.cellAt, State.pop, hs, List.tail_cons, List.length_cons] at this ⊢
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show rest.length + 1 - 1 - w.level = (rest.length - 1 - w.level) + 1 by omega,
      List.getElem?_cons_succ]

public theorem Fine.push {embed : Embed} {st : State} (fine : embed.Fine st) {v : Val}
    (ok : embed.okVal v = true) : embed.Fine (st.push v) := fun x m =>
  (List.mem_cons.mp m).elim (fun h => by rwa [h]) (fine x)

public theorem Fine.pop {embed : Embed} {st : State} (fine : embed.Fine st) : embed.Fine st.pop :=
  fun x m => fine x (List.mem_of_mem_tail m)

private theorem Fine.cellAt {embed : Embed} {st : State} (fine : embed.Fine st) {level : Nat}
    {v : Val} (h : st.cellAt level = some v) : embed.okVal v = true := by
  simp only [State.cellAt] at h
  split at h
  · exact fine v (List.mem_of_getElem? h)
  · cases h

private theorem Fine.get {embed : Embed} {st : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (h : st.get p = some v) : embed.okVal v = true := by
  simp only [State.get] at h
  cases found : st.cellAt p.root <;> simp only [found, reduceCtorEq] at h
  exact
    Val.pred_get (P := fun v => embed.okVal v = true)
      (fun elems hp => (okVals_iff embed elems).mp hp) p.sel _ v (fine.cellAt found) h

private theorem Fine.atom {embed : Embed} {st : State} (fine : embed.Fine st) :
    ∀ {width : Width} {a : Atom} {v : Val},
      a.eval width st.cells = some v → embed.okVal v = true := by
  intro width a v h
  cases a with
  | var _ => exact fine v (List.mem_of_getElem? h)
  | lit _ _ =>
    simp only [Atom.eval] at h
    split at h <;> cases h
    rfl
  | unit =>
    cases h
    rfl

private theorem Fine.set {embed : Embed} {st : State} (fine : embed.Fine st) :
    ∀ {st' : State} {p : Path} {v : Val},
      embed.okVal v = true → st.set p v = some st' → embed.Fine st' := by
  intro st' p v ok h
  obtain ⟨cell, _, res⟩ := State.set_inv h
  intro x m
  rw [res.cells] at m
  exact
    (List.mem_or_eq_of_mem_set m).elim (fine x) fun eq => by
      rw [eq]
      exact
        Val.pred_set (P := fun v => embed.okVal v = true) (okVals_iff embed) p.sel cell v _
          (fine.cellAt res.found) ok res.set

private theorem Fine.mapM {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} :
    ∀ {as : List Atom} {vs : List Val},
      as.mapM (Atom.eval width st.cells) = some vs → embed.okVals vs = true
  | [], _, h => by
    cases h
    rfl
  | _ :: _, [], h => by
    have := mapM_option_length h
    simp at this
  | _ :: _, _ :: _, h => by
    have ⟨hv, hr⟩ := mapM_option_cons_inv.mp h
    simp only [okVals, fine.atom hv, fine.mapM hr, Bool.and_self]

/-! ### Path and slice helpers -/

private theorem path_index (embed : Embed) (a : Path) (n : Nat) :
    embed.path ⟨a.root, a.sel ++ [n]⟩ =
      ⟨(embed.path a).root, (embed.path a).sel ++ [embed.offset a + n]⟩ := by
  simp only [path, offset]
  cases embed.at? a.root with
  | none => simp
  | some _ => cases a.sel <;> simp [shiftSel]

private theorem offset_of_whole {embed : Embed} {p : Path} (h : embed.whole p = false) :
    embed.offset p = 0 := by
  unfold offset
  split <;> simp_all [whole]

/-- Re-exported window-run indexing optic from `Core.PathLens`. -/
public theorem getElem?_run {α : Type} {arr mid tail : List α} {s k : Nat} (fits : s ≤ arr.length)
    (lt : k < mid.length) : (arr.take s ++ mid ++ tail)[s + k]? = mid[k]? :=
  List.getElem?_run fits lt

/-! ### Partial lens homomorphism on `Embed.Holds` -/

private theorem LowWindow.start_le {embed : Embed} {small : State} {w : Window}
    {low elems arr : List Val} (win : embed.LowWindow small low w elems arr) :
    ∀ {k : Nat}, k < elems.length → w.start ≤ arr.length := fun _ => by
  have := win.len
  rcases win.fits with _ | _ <;> omega

/-- Inputs for updating the active window cell in `small` via `State.set`. This is a mix of data
and proof. -/
private structure WindowUpdate (embed : Embed) (small small' : State) (w : Window)
    (elems' : List Val) where
  /-- the low portion of the caller's store before the write -/
  low : List Val
  /-- the window's elements before the write -/
  elems : List Val
  /-- the caller's backing array elements in `embed.below` -/
  arr : List Val
  /-- selector updated within the window cell -/
  sel : List Nat
  /-- replacement value written to the window cell -/
  x : Val
  /-- `embed.window` is `some w` -/
  hw : embed.window = some w
  /-- `low` satisfies `LowWindow` for `w`, `elems`, and `arr` -/
  win : embed.LowWindow small low w elems arr
  /-- writing `x` at `⟨w.level, sel⟩` in `small` yields `small'` -/
  hSet : small.set ⟨w.level, sel⟩ x = some small'
  /-- `small'` holds `.agg elems'` at `w.level` -/
  got' : small'.cellAt w.level = some (.agg elems')
  /-- the updated window cell preserves the window length `w.len` -/
  len' : elems'.length = w.len

/-- Updating the window cell in `small` via `State.set` updates the caller's backing array in
`embed.below` and preserves `Embed.Holds`. -/
private theorem Holds.updateWindow {embed : Embed} {small big small' : State} {w : Window}
    {elems' : List Val} (holds : embed.Holds small big)
    (upd : WindowUpdate embed small small' w elems') :
    ∃ low'',
      (⟨embed.below, [], 0⟩ : State).set w.array
            (.agg
              (upd.arr.take w.start ++ elems'.map embed.val ++ upd.arr.drop (w.start + w.len))) =
          some ⟨low'', [], 0⟩ ∧
        embed.Holds small' { big with cells := embed.frame small.cells ++ low'' } := by
  obtain ⟨_, _, res⟩ := State.set_inv upd.hSet
  obtain ⟨low'', hLow⟩ :=
    State.set_of_get upd.win.got
      (.agg (upd.arr.take w.start ++ elems'.map embed.val ++ upd.arr.drop (w.start + w.len)))
  have lt := State.cellAt_lt upd.win.cell
  refine
    ⟨low'', hLow,
      ⟨⟨low'', ?_, by
          simp only [Low, upd.hw]
          exact ⟨elems', upd.arr, ⟨upd.got', upd.len', upd.win.got, upd.win.fits, hLow⟩⟩⟩,
        by simp [State.set_world upd.hSet, holds.world], by
        simp [State.set_steps upd.hSet, holds.steps]⟩⟩
  rw [res.cells,
    frame_set_window (by omega)
      (by
        rw [show small.cells.length - 1 - (small.cells.length - 1 - w.level) = w.level by omega,
          at?_eq_some.mpr ⟨upd.hw, rfl⟩]
        rfl)]

/-- Reading any path that does not name the window cell as a whole yields the moved value in the
caller's store. -/
private theorem Holds.get {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ {p : Path} {v : Val},
      small.get p = some v →
        embed.whole p = false → big.get (embed.path p) = some (embed.val v) := by
  intro ⟨root, sel⟩ v h notWhole
  cases atp : embed.at? root with
  | none =>
    simp only [path, atp, State.get, holds.cellAt atp] at h ⊢
    cases found : small.cellAt root <;> simp only [found, reduceCtorEq] at h
    simp only [get_val, h, Option.map_some]
  | some w =>
    obtain ⟨hw, rfl⟩ := at?_eq_some.mp atp
    cases sel with
    | nil => simp [whole, atp] at notWhole
    | cons k rest =>
      obtain ⟨low, cells, lowOk⟩ := holds.cells
      simp only [Low, hw] at lowOk
      obtain ⟨elems, arr, win⟩ := lowOk
      simp only [State.get, win.cell, Val.get] at h
      cases found : elems[k]? <;> simp only [found, reduceCtorEq] at h
      have klt := (List.getElem?_eq_some_iff.mp found).1
      simp only [path, atp, shiftSel]
      refine State.get_above (st := ⟨low, [], 0⟩) (above := embed.frame small.cells) cells ?_
      rw [State.get_append, State.get_set_self win.set]
      simp only [Option.bind_some, Val.get,
        List.getElem?_run (mid := elems.map embed.val) (win.start_le klt) (by simpa using klt),
        List.getElem?_map, found, Option.map_some, get_val, h]

/-- Writing any path that does not name the window cell as a whole updates the caller's store
and preserves `Embed.Holds`. -/
private theorem Holds.set {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ {small' : State} {p : Path} {v : Val},
      small.set p v = some small' →
        embed.whole p = false →
        ∃ big', big.set (embed.path p) (embed.val v) = some big' ∧ embed.Holds small' big' := by
  intro small' p v h notWhole
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  cases atp : embed.at? p.root with
  | none =>
    obtain ⟨_, _, res⟩ := State.set_inv h
    have lt := State.cellAt_lt res.found
    have bigAt := holds.cellAt atp
    rw [res.found] at bigAt
    simp only [path, atp, State.set, bigAt, Option.map_some, set_val, res.set]
    refine
      ⟨_, rfl,
        ⟨low, ?_,
          lowOk.congr fun w hw =>
            State.cellAt_set_ne h fun eq => by
              rw [← eq, at?_eq_some.mpr ⟨hw, rfl⟩] at atp
              cases atp⟩,
        by simp [State.set_world h, holds.world], by simp [State.set_steps h, holds.steps]⟩
    simp only [cells, res.cells, List.length_append, frame_length, lowOk.length]
    rw [show
        small.cells.length + embed.below.length - 1 - (p.root + embed.below.length) =
          small.cells.length - 1 - p.root
        by omega,
      List.set_append_left _ _
        (by
          simpa only [frame_length] using
            show small.cells.length - 1 - p.root < small.cells.length by omega),
      frame_set embed _ _ _ (by omega),
      show small.cells.length - 1 - (small.cells.length - 1 - p.root) = p.root by omega, atp]
    rfl
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp
    obtain ⟨root, sel⟩ := p
    cases lvl
    cases sel with
    | nil => simp [whole, atp] at notWhole
    | cons k rest =>
      simp only [Low, hw] at lowOk
      obtain ⟨elems, arr, win⟩ := lowOk
      obtain ⟨_, _, res⟩ := State.set_inv h
      have hfound : _ = Val.agg elems := Option.some.inj (res.found.symm.trans win.cell)
      subst hfound
      obtain ⟨_, _, vres⟩ := Val.set_cons_inv res.set
      rw [vres.eq] at res
      have klt := (List.getElem?_eq_some_iff.mp vres.found).1
      have klt' : k < (elems.map embed.val).length := by simpa using klt
      obtain ⟨low'', set'', holds'⟩ :=
        holds.updateWindow
          ⟨low, elems, arr, k :: rest, v, hw, win, h, res.got, by
            simp only [List.length_set, win.len]⟩
      refine ⟨_, ?_, holds'⟩
      simp only [path, atp, shiftSel]
      refine State.set_above (st := ⟨low, [], 0⟩) (st' := ⟨low'', [], 0⟩) cells ?_
      rw [State.set_append, State.get_set_self win.set]
      simp only [Option.bind_some, Val.set, List.getElem?_run (win.start_le klt) klt',
        List.getElem?_map, vres.found, Option.map_some, set_val, vres.set,
        List.set_run (win.start_le klt) klt', ← List.map_set, State.set_set_self win.set, ← set'']

/-- Two paths that are apart stay apart in the caller's store. -/
private theorem Holds.disjoint {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ {p q : Path},
      embed.whole p = false →
        embed.whole q = false →
        p.disjoint q = true → (embed.path p).disjoint (embed.path q) = true := by
  intro ⟨pr, ps⟩ ⟨qr, qs⟩ pNot qNot apart
  obtain ⟨_, _, lowOk⟩ := holds.cells
  have below : ∀ w, embed.window = some w → w.array.root < embed.below.length := fun w hw => by
    simp only [Low, hw] at lowOk
    obtain ⟨_, _, lw⟩ := lowOk
    exact State.root_lt lw.got
  simp only [Path.disjoint, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.or_eq_false_iff, path] at apart ⊢
  cases ap : embed.at? pr <;> cases aq : embed.at? qr
  · simp only
    exact apart.elim (fun ne => .inl (by omega)) .inr
  · left
    have := below _ (at?_eq_some.mp aq).1
    dsimp only
    omega
  · left
    have := below _ (at?_eq_some.mp ap).1
    dsimp only
    omega
  · obtain ⟨hw, _⟩ := at?_eq_some.mp ap
    obtain ⟨hw', _⟩ := at?_eq_some.mp aq
    rw [hw] at hw'
    cases hw'
    simp only [whole, ap, aq, Option.isSome_some, Bool.true_and,
      List.isEmpty_eq_false_iff] at pNot qNot
    rcases apart with _ | h
    · omega
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil pNot
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil qNot
    exact .inr (by simpa [shiftSel, Path.isPrefixOf_append, List.isPrefixOf] using h)

/-! ### Calls and window slicing -/

/-- Unpacked witness for a whole-window slice read in `small`. This is a mix of data and proof. -/
private structure WholeSlice (embed : Embed) (small big : State) (array : Path) (start len : Nat)
    (elems : List Val) where
  /-- the active window -/
  w : Window
  /-- the low portion of the caller's store -/
  low : List Val
  /-- the caller's backing array elements in `embed.below` -/
  arr : List Val
  /-- `embed.window` is `some w` -/
  hw : embed.window = some w
  /-- `array` names the window cell as a whole -/
  arrEq : array = ⟨w.level, []⟩
  /-- the slice lies inside the window -/
  inWindow : start + len ≤ w.len
  /-- `big.cells` splits into the moved frame and `low` -/
  cells : big.cells = embed.frame small.cells ++ low
  /-- `low` satisfies `LowWindow` for `w`, `elems`, and `arr` -/
  win : embed.LowWindow small low w elems arr

private theorem Holds.wholeSlice {embed : Embed} {small big : State}
    (holds : embed.Holds small big) :
    ∀ {array : Path} {start len : Nat} {elems : List Val},
      embed.okVal (.slice array start len) = true →
        embed.whole array = true →
        small.get array = some (.agg elems) →
        Nonempty (WholeSlice embed small big array start len elems) := by
  intro ⟨root, sel⟩ start len elems ok wh got
  simp only [whole, Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at wh
  obtain ⟨⟨w, atw⟩, rfl⟩ := wh
  obtain ⟨hw, rfl⟩ := at?_eq_some.mp atw
  simp only [okVal, atw, decide_eq_true_eq] at ok
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  simp only [Low, hw] at lowOk
  obtain ⟨elems', arr, win⟩ := lowOk
  simp only [State.get, win.cell, Val.get, Option.some.injEq, Val.agg.injEq] at got
  subst got
  exact ⟨⟨w, low, arr, hw, rfl, ok, cells, win⟩⟩

private theorem Holds.passArg {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ {ty : Ty} {v x : Val},
      embed.okVal v = true →
        small.passArg ty v = some x → big.passArg ty (embed.val v) = some (embed.val x) := by
  intro ty v x ok h
  cases byRef : ty.isByRef
  · simp only [State.passArg, byRef, Option.some.injEq] at h ⊢
    rw [h]
  cases v with
  | ref _ =>
    simp only [State.passArg, byRef, val] at h ⊢
    exact holds.get h (by simpa [okVal] using ok)
  | slice array start len =>
    simp only [State.passArg, byRef, val] at h ⊢
    split at h <;> try cases h
    rename_i elems got
    cases wh : embed.whole array
    · rw [holds.get got wh, offset_of_whole wh]
      simp only [val, vals_eq, Nat.zero_add, List.map_drop, List.map_take]
    obtain ⟨ws⟩ := holds.wholeSlice ok wh got
    rw [ws.arrEq]
    simp only [path, offset, at?_eq_some.mpr ⟨ws.hw, rfl⟩, shiftSel, List.append_nil]
    rw [State.get_above (st := ⟨ws.low, [], 0⟩) ws.cells (State.get_set_self ws.win.set)]
    simp only [val, vals_eq, Option.some.injEq, Val.agg.injEq]
    have := ws.inWindow
    have := ws.win.len
    rcases ws.win.fits with _ | _
    · simp only [show len = 0 by omega, List.take_zero, List.map_nil]
    · rw [List.take_drop_run (by omega)
          (by simpa only [List.length_map] using (show start + len ≤ elems.length by omega)),
        List.map_take, List.map_drop]
  | _ => simp [State.passArg, byRef] at h

/-- Passing all arguments of a call in the caller's store yields the list of moved passed values. -/
private theorem Holds.passArgs {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ (tys : List Ty) (vs passed : List Val),
      embed.okVals vs = true →
        small.passArgs tys vs = some passed →
        big.passArgs tys (vs.map embed.val) = some (passed.map embed.val)
  | [], [], _, _, h => by
    cases h
    rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | ty :: tys, v :: vs, passed, ok, h => by
    simp only [okVals, Bool.and_eq_true] at ok
    simp only [State.passArgs] at h
    split at h <;> try cases h
    rename_i here later one rest
    simp only [List.map_cons, State.passArgs, holds.passArg ok.1 one,
      holds.passArgs tys vs later ok.2 rest]

private theorem okVal_splice {embed : Embed} {elems new : List Val} {start len : Nat}
    (old : embed.okVal (.agg elems) = true) (fresh : embed.okVal (.agg new) = true) :
    embed.okVal (.agg (elems.take start ++ new ++ elems.drop (start + len))) = true := by
  simp only [okVal, okVals_iff] at old fresh ⊢
  intro x m
  simp only [List.mem_append] at m
  rcases m with (m | m) | m
  · exact old x (List.mem_of_mem_take m)
  · exact fresh x m
  · exact old x (List.mem_of_mem_drop m)

/-- Invariants preserved after writing back an exclusive argument: the caller's store still holds
the frame and no frame cell names the window as a whole. This is proof-only evidence. -/
private structure WriteResult (embed : Embed) (small' big' : State) : Prop where
  /-- the caller's store still holds the frame -/
  holds : embed.Holds small' big'
  /-- no cell in `small'` names the window as a whole -/
  fine : embed.Fine small'

/-- Writing back one exclusive argument in the caller's store preserves `WriteResult`. -/
private theorem Holds.writeArg {embed : Embed} {small big small' : State} {v final : Val}
    (res : WriteResult embed small big) :
    embed.okVal v = true →
      embed.okVal final = true →
      small.writeArg v final = some small' →
      ∃ big',
        big.writeArg (embed.val v) (embed.val final) = some big' ∧
          WriteResult embed small' big' := by
  intro okV okF h
  cases v with
  | ref _ =>
    simp only [State.writeArg] at h
    obtain ⟨big', set, holds'⟩ := res.holds.set h (by simpa [okVal] using okV)
    exact ⟨big', set, ⟨holds', res.fine.set okF h⟩⟩
  | slice array start len =>
    cases final with
    | agg new =>
      simp only [State.writeArg] at h
      split at h <;> try cases h
      rename_i elems got
      split at h <;> try cases h
      rename_i newLen
      have fine' := res.fine.set (okVal_splice (res.fine.get got) okF) h
      cases wh : embed.whole array
      · obtain ⟨big', set, holds'⟩ := res.holds.set h wh
        refine ⟨big', ?_, ⟨holds', fine'⟩⟩
        simp only [State.writeArg, val, vals_eq, res.holds.get got wh, offset_of_whole wh,
          Nat.zero_add, List.length_map, newLen, ↓reduceIte]
        simpa only [val, vals_eq, List.map_append, List.map_take, List.map_drop] using set
      · obtain ⟨ws⟩ := res.holds.wholeSlice okV wh got
        rw [ws.arrEq] at h
        obtain ⟨_, _, sres⟩ := State.set_inv h
        have hSetCell : _ = _ := Option.some.inj (by simpa only [Val.set] using sres.set)
        have := ws.inWindow
        have := ws.win.len
        obtain ⟨low'', set'', holds'⟩ :=
          res.holds.updateWindow
            ⟨ws.low, elems, ws.arr, [], _, ws.hw, ws.win, h, by
              simpa only [← hSetCell] using sres.got, by
              simp only [List.length_append, List.length_take, List.length_drop, newLen]
              omega⟩
        refine ⟨_, ?_, ⟨holds', fine'⟩⟩
        rw [ws.arrEq]
        simp only [State.writeArg, val, vals_eq, path, offset, at?_eq_some.mpr ⟨ws.hw, rfl⟩,
          shiftSel, List.append_nil]
        rw [State.get_above (st := ⟨ws.low, [], 0⟩) ws.cells (State.get_set_self ws.win.set)]
        simp only [List.length_map, newLen, ↓reduceIte, Nat.add_assoc]
        rw [← Nat.add_assoc]
        refine State.set_above (st := ⟨ws.low, [], 0⟩) (st' := ⟨low'', [], 0⟩) ws.cells ?_
        rw [List.splice_run
            (ws.win.fits.imp (fun h0 => by simp [h0, ‹elems.length = ws.w.len›]) (by omega))
            (by
              simp only [List.length_map]
              omega)
            (by simpa only [List.length_map] using newLen),
          State.set_set_self ws.win.set, ← set'']
        simp only [List.map_append, List.map_take, List.map_drop]
    | _ => simp only [State.writeArg, reduceCtorEq] at h
  | _ => simp only [State.writeArg, reduceCtorEq] at h

/-- An `okVals`-checked list maps pointwise to `embed.val` under `Forall₂`. -/
private theorem okVals_forall₂ (embed : Embed) :
    ∀ {vs : List Val},
      embed.okVals vs = true →
        Forall₂ (fun a b => embed.okVal a = true ∧ b = embed.val a) vs (vs.map embed.val)
  | [], _ => .nil
  | _ :: _, h => by
    simp only [okVals, Bool.and_eq_true] at h
    exact .cons ⟨h.1, rfl⟩ (okVals_forall₂ embed h.2)

/-- Writing back all exclusive arguments of a call in the caller's store preserves
`WriteResult`. -/
private theorem Holds.writeBack {embed : Embed} {tys : List Ty} {vs finals : List Val}
    {small big small' : State} (res : WriteResult embed small big) :
    embed.okVals vs = true →
      embed.okVals finals = true →
      small.writeBack tys vs finals = some small' →
      ∃ big',
        big.writeBack tys (vs.map embed.val) (finals.map embed.val) = some big' ∧
          WriteResult embed small' big' :=
  fun okVs okFs h =>
  State.writeBack_rel (R := WriteResult embed) (V := fun a b =>
    embed.okVal a = true ∧ b = embed.val a)
    (fun s1 s2 ty v1 v2 f1 f2 cur hv hf wrote => by
      rw [hv.2, hf.2]
      exact Holds.writeArg cur hv.1 hf.1 wrote)
    res (okVals_forall₂ embed okVs) (okVals_forall₂ embed okFs) h

/-! ### `Fits`, `Ran`, and atom/place evaluation -/

/-- Whether a signal's value names the window's cell only through its elements. -/
public def okSignal (embed : Embed) : Signal → Bool
  | .normal v | .ret v => embed.okVal v
  | .brk | .cont => true

/-- What a run of a term in scope of `k` variables needs in the frame's state `small` and the
caller's store `big`. This is a `Prop`. -/
public structure Fits (embed : Embed) (k : Nat) (small big : State) : Prop where
  /-- the caller's store holds the frame -/
  holds : embed.Holds small big
  /-- no value names the window's cell as a whole -/
  fine : embed.Fine small
  /-- the window's cell lies below the term's variables -/
  room : embed.Room k small

/-- How the outcome `out'` of a run in the caller's store follows the outcome `out` of the run in
the frame. This is a `Prop`. -/
public structure Ran (embed : Embed) (out out' : Core.Outcome) : Prop where
  /-- the signal, its value moved -/
  signal : out'.signal = embed.signal out.signal
  /-- the caller's store holds the frame -/
  holds : embed.Holds out.state out'.state
  /-- no value names the window's cell as a whole -/
  fine : embed.Fine out.state
  /-- nor does the signal's value -/
  ok : embed.okSignal out.signal = true

public theorem Room.le {embed : Embed} {k j : Nat} {st : State} (room : embed.Room k st)
    (le : j ≤ k) : embed.Room j st := fun w hw => by
  have := room w hw
  omega

public theorem Fits.tick {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) : embed.Fits k small.tick big.tick :=
  ⟨fits.holds.tick, fits.fine, fits.room⟩

public theorem Fits.push {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {v : Val} (ok : embed.okVal v = true) :
    embed.Fits (k + 1) (small.push v) (big.push (embed.val v)) :=
  ⟨fits.holds.push (fits.room.le (Nat.zero_le k)) v, fits.fine.push ok, fun w hw => by
    have := fits.room w hw
    simp only [State.push, List.length_cons]
    omega⟩

private theorem Fits.atom {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {width : Width} {a : Atom} {v : Val},
      inScopeAtom k a = true →
        a.eval width small.cells = some v → a.eval width big.cells = some (embed.val v) := by
  intro width a v inSc h
  obtain ⟨_, cells, _⟩ := fits.holds.cells
  cases a with
  | var idx =>
    simp only [inScopeAtom, decide_eq_true_eq] at inSc
    simp only [Atom.eval] at h ⊢
    rw [cells,
      List.getElem?_append_left
        (by simpa only [frame_length] using (List.getElem?_eq_some_iff.mp h).1),
      frame_getElem embed _ _ _ h]
    simp only [at?_var fits.room inSc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | lit _ _ =>
    simp only [Atom.eval] at h ⊢
    split at h <;> cases h
    simp only [ite_eq_left ‹_›]
    rfl
  | unit =>
    cases h
    rfl

private theorem Fits.evalScalar {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {width : Width} {a : Atom} {ty : Scalar} {n : Nat},
      inScopeAtom k a = true →
        a.evalScalar width small.cells ty = some n → a.evalScalar width big.cells ty = some n := by
  intro width a ty n inSc h
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [fits.atom inSc ‹_›]
  exact h

private theorem Fits.mapM {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {width : Width} :
    ∀ {as : List Atom} {vs : List Val},
      as.all (inScopeAtom k) = true →
        as.mapM (Atom.eval width small.cells) = some vs →
        as.mapM (Atom.eval width big.cells) = some (vs.map embed.val)
  | [], _, _, h => by
    cases h
    rfl
  | _ :: _, [], _, h => by
    have := mapM_option_length h
    simp at this
  | _ :: _, _ :: _, inSc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at inSc
    have ⟨hv, hr⟩ := mapM_option_cons_inv.mp h
    simp only [List.mapM_cons, fits.atom inSc.1 hv, fits.mapM inSc.2 hr, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, List.map_cons]

/-- A place in scope resolves in the caller's store to the moved path, which never names the
window's cell as a whole. -/
private theorem Fits.resolve {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {width : Width} :
    ∀ {p : Place} {path : Path},
      inScopePlace k p = true →
        p.resolve width small = some path →
        p.resolve width big = some (embed.path path) ∧ embed.whole path = false
  | .var idx, _, scope, h => by
    simp only [inScopePlace, decide_eq_true_eq, Place.resolve] at scope h ⊢
    split at h <;> cases h
    obtain ⟨_, cells, lowOk⟩ := fits.holds.cells
    have lowLen := lowOk.length
    have free := at?_var fits.room scope
    simp only [cells, List.length_append, frame_length, lowLen]
    rw [ite_eq_left (by omega)]
    simp only [Embed.path, free, whole, Option.isSome_none, Bool.false_and, Option.some.injEq,
      Path.mk.injEq, and_true]
    omega
  | .field _ _, _, scope, h => by
    simp only [inScopePlace, Place.resolve] at scope h ⊢
    split at h <;> cases h
    obtain ⟨found', nw⟩ := fits.resolve scope ‹_›
    rw [found', path_index, offset_of_whole nw, Nat.zero_add]
    exact ⟨rfl, by simp [whole]⟩
  | .deref _, _, scope, h => by
    simp only [inScopePlace, Place.resolve] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨found', nw⟩ := fits.resolve scope ‹_›
    rw [found']
    dsimp only
    split at h <;> try cases h
    rename_i _ got
    rw [fits.holds.get got nw]
    exact ⟨rfl, by simpa [okVal] using fits.fine.get got⟩
  | .index _ _, _, scope, h => by
    simp only [inScopePlace, Bool.and_eq_true, Place.resolve] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨found', nw⟩ := fits.resolve scope.1 ‹_›
    rw [found', fits.evalScalar scope.2 ‹_›]
    dsimp only
    split at h <;> try cases h
    all_goals
      rw [fits.holds.get ‹_› nw]
      simp only [val, vals_eq, List.length_map]
      split at h <;> cases h
      rw [ite_eq_left ‹_›, path_index]
    · rw [offset_of_whole nw, Nat.zero_add]
      exact ⟨rfl, by simp [whole]⟩
    · rw [Nat.add_assoc]
      exact ⟨rfl, by simp [whole]⟩

/-- Producing a single well-formed value after one tick satisfies `Embed.Ran`. -/
private theorem ran_value {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {v : Val} (ok : embed.okVal v = true) :
    embed.Ran (Outcome.value v small.tick) (Outcome.value (embed.val v) big.tick) :=
  ⟨rfl, fits.holds.tick, fits.fine, ok⟩

end Embed

/-! ## Runs via `FrameMorph` -/

/-- What a run needs of its callees and calls, for the symbols `syms` its term calls and the
visits `run` of its run: the callees give back no reference when passed none, and each call
passes values without references. This is proof-only evidence. -/
public structure Movable (ctx : Ctx) (syms : List String) (run : List Visit) : Prop where
  /-- the callees give back no reference when passed none -/
  refFree : ∀ sym ∈ syms, RefFree (ctx.env sym)
  /-- each call of the run passes values without references -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

/-- Outcome of running a term in the caller's store under an embedding: the outcome relation and
valid call arguments at every visit of the embedded run. This is proof-only evidence. -/
public structure Embed.EvalOut (ctx : Ctx) (embed : Embed) (out : Core.Outcome) (run : List Visit)
    (out' : Core.Outcome) : Prop where
  /-- the embedded outcome holds the frame's outcome -/
  ran : embed.Ran out out'
  /-- every visit of the embedded run passes valid arguments -/
  visits : ∀ visit ∈ run, passesArgs ctx.width visit

private abbrev embedMorph (ctx : Ctx) (embed : Embed) : FrameMorph :=
  { ctx, mapExp := id, mapArms := id, mapVal := embed.val, mapPath := embed.path, useScope := true,
    trackVisits := true, Rel := embed.Fits, OutRel := embed.Ran,
    okVal := fun v => embed.okVal v = true, okPath := fun p => embed.whole p = false,
    onCallee := fun sym => RefFree (ctx.env sym) }

private theorem embed_simLeaf {ctx : Ctx} {embed : Embed} {e : Exp} {big : State}
    {out : Core.Outcome} :
    (∃ out', e.eval ctx big = some out' ∧ embed.Ran out out') →
      visits ctx e big = [⟨e, big⟩] →
      passesArgs ctx.width ⟨e, big⟩ → ∃ out', (embedMorph ctx embed).SimOut e big out out' := by
  intro ⟨out', ev, ran⟩ hLeaf hOk
  refine ⟨out', ev, ran, fun _ _ mv => ?_⟩
  dsimp only [embedMorph, id] at mv
  rw [hLeaf, List.mem_singleton] at mv
  simpa only [mv] using hOk

private theorem embed_ran_scalar {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {out : Core.Outcome} {o : Option Val},
      o.map (Outcome.value · small.tick) = some out →
        (∀ v, o = some v → refFree v = true) →
        ∃ out', o.map (Outcome.value · big.tick) = some out' ∧ embed.Ran out out' := by
  intro out o h free
  obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [found, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simpa [Embed.val_free embed v (free v found)] using
    Embed.ran_value fits (Embed.okVal_free embed v (free v found))

open Embed in
private theorem embed_leaf_val {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {e : Exp} {out : Core.Outcome},
      (match e with
          | .atom _ | .ctor .. | .ret _ | .brk | .cont | .mk .. | .bin .. | .checked .. | .un .. =>
            true
          | _ => false) =
          true →
        inScope k e = true →
        e.eval ctx small = some out → ∃ out', e.eval ctx big = some out' ∧ embed.Ran out out' := by
  intro e out isVal scope h
  cases e with
  | atom _ =>
    obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, by simp [Exp.eval, fits.atom scope found], ran_value fits (fits.fine.atom found)⟩
  | ctor _ tag _ =>
    obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      ⟨_, by simp [Exp.eval, fits.atom scope found, val],
        ran_value fits (v := .enum tag _) (by simpa [okVal] using fits.fine.atom found)⟩
  | ret _ =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      ⟨⟨.ret (embed.val v), big.tick⟩, by simp [Exp.eval, fits.atom scope found, State.tick],
        ⟨rfl, fits.holds.tick, fits.fine, fits.fine.atom found⟩⟩
  | brk =>
    obtain rfl := Option.some.inj h
    exact ⟨⟨.brk, big.tick⟩, rfl, ⟨rfl, fits.holds.tick, fits.fine, rfl⟩⟩
  | cont =>
    obtain rfl := Option.some.inj h
    exact ⟨⟨.cont, big.tick⟩, rfl, ⟨rfl, fits.holds.tick, fits.fine, rfl⟩⟩
  | mk _ _ =>
    obtain ⟨vs, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have ran := ran_value fits (v := .agg vs) (by simpa [okVal] using fits.fine.mapM found)
    simp only [val, vals_eq] at ran
    exact ⟨_, by simp [Exp.eval, fits.mapM scope found], ran⟩
  | bin op ty _ _ =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rw [fits.evalScalar scope.1 ‹_›, fits.evalScalar scope.2 ‹_›]
    exact embed_ran_scalar fits h fun _ => refFree_of_apply.1 ctx.width op ty _ _
  | checked op ty _ _ =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rw [fits.evalScalar scope.1 ‹_›, fits.evalScalar scope.2 ‹_›]
    exact embed_ran_scalar fits h fun _ => refFree_of_apply.2.1 ctx.width op ty _ _
  | un op ty _ =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rw [fits.evalScalar scope ‹_›]
    exact embed_ran_scalar fits h fun _ => refFree_of_apply.2.2 ctx.width op ty _
  | _ => cases isVal

open Embed in
private theorem embed_leaf_place {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {e : Exp} {out : Core.Outcome},
      (match e with
          | .read _ | .borrow .. | .borrow2 .. | .slice .. | .len _ => true
          | _ => false) =
          true →
        inScope k e = true →
        e.eval ctx small = some out → ∃ out', e.eval ctx big = some out' ∧ embed.Ran out out' := by
  intro e out isPl scope h
  cases e with
  | read _ =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨res', nw⟩ := fits.resolve scope ‹_›
    obtain ⟨_, got, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, by simp [res', fits.holds.get got nw], ran_value fits (fits.fine.get got)⟩
  | borrow _ _ =>
    obtain ⟨_, res, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨res', nw⟩ := fits.resolve scope res
    exact ⟨_, by simp [Exp.eval, res', val], ran_value fits (v := .ref _) (by simp [okVal, nw])⟩
  | borrow2 _ _ =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨rp', np⟩ := fits.resolve scope.1 ‹_›
    obtain ⟨rq', nq⟩ := fits.resolve scope.2 ‹_›
    split at h <;> try cases h
    exact
      ⟨_, by simp [rp', rq', ite_eq_left (fits.holds.disjoint np nq ‹_›), val, vals],
        ran_value fits (v := .agg [.ref _, .ref _]) (by simp [okVal, okVals, np, nq])⟩
  | slice ex p lo hi =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i path l u resolved lOk uOk
    obtain ⟨res', nw⟩ := fits.resolve scope.1.1 resolved
    rw [res', fits.evalScalar scope.1.2 lOk, fits.evalScalar scope.2 uOk]
    dsimp only
    split at h <;> try cases h
    · rw [fits.holds.get ‹_› nw]
      simp only [val, vals_eq, List.length_map]
      split at h <;> try cases h
      rw [ite_eq_left ‹_›]
      have hOk : embed.okVal (.slice path l (u - l)) = true := by
        unfold okVal
        split <;> simp_all [whole]
      exact ⟨_, rfl, by simpa only [val, offset_of_whole nw, Nat.zero_add] using ran_value fits hOk⟩
    · rename_i array start len got
      rw [fits.holds.get got nw]
      simp only [val]
      split at h <;> try cases h
      rw [ite_eq_left ‹_›]
      have hOk := fits.fine.get got
      have hSub : embed.okVal (.slice array (start + l) (u - l)) = true := by
        unfold okVal at hOk ⊢
        split <;> simp_all <;> omega
      exact ⟨_, rfl, by simpa only [val, ← Nat.add_assoc] using ran_value fits hSub⟩
  | len _ =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨res', nw⟩ := fits.resolve scope ‹_›
    split at h <;>
      try
        cases h <;>
          exact ⟨_, by simp [res', fits.holds.get ‹_› nw, val, vals_eq], ran_value fits rfl⟩
  | _ => cases isPl

open Embed in
private theorem embed_call {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) :
    ∀ {callee : Callee} {sig : Sig} {args : List Atom} {out : Core.Outcome},
      RunPrem ctx (fun sym => RefFree (ctx.env sym)) (Exp.call callee sig args).callees
          (visits ctx (.call callee sig args) small) →
        inScope k (.call callee sig args) = true →
        (Exp.call callee sig args).eval ctx small = some out →
        ∃ out', (embedMorph ctx embed).SimOut (.call callee sig args) big out out' := by
  intro callee sig args out prem scope h
  have passes : ArgsPassed ctx.width small sig args :=
    prem.args ⟨.call callee sig args, small⟩ (by simp only [visits, List.mem_singleton])
  simp only [inScope, Exp.eval] at scope h ⊢
  split at h <;> try cases h
  rename_i vals found
  split at h <;> try cases h
  rename_i passed passedFound
  split at h <;> try cases h
  rename_i r called
  have pAll := passes vals found
  have free := pAll.2.2 passed passedFound
  have back : refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true := by
    cases callee with
    | fn sym => exact prem.callee sym (by simp [Exp.callees]) passed small.world r free called
    | externC _
    | syscall _ =>
      exact
        Borrow.NoAlias.callExtern_refFree ⟨ctx, _, sig, passed, small.world⟩
          (by simpa only [Ctx.call] using called)
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  have okArgs := fits.fine.mapM found
  obtain ⟨big', written', hWb⟩ :=
    Holds.writeBack ⟨fits.holds, fits.fine⟩ okArgs
      ((okVals_iff embed _).mpr fun v m => okVal_free embed v (back.2 v m)) written
  have mapB := fits.mapM scope found
  have passB := fits.holds.passArgs sig.params vals passed okArgs passedFound
  obtain ⟨lowWb, cellsWb, lowOkWb⟩ := hWb.holds.cells
  refine
    embed_simLeaf
      ⟨Outcome.value r.result
          { big' with
            world := r.world, steps := big.steps + 1 },
        by
        simp only [Exp.eval, mapB, passB, vals_free' free, fits.holds.world, called]
        rw [← vals_free' (embed := embed) back.2, written', Option.map_some],
        ⟨by simp [Outcome.value, signal, val_free embed _ back.1],
          ⟨⟨lowWb, cellsWb, lowOkWb.congr fun _ _ => rfl⟩, rfl, by
            simp [Outcome.value, fits.holds.steps]⟩,
          hWb.fine, okVal_free embed _ back.1⟩⟩
      rfl fun vals' found' => ?_
  rw [mapB] at found'
  cases found'
  refine ⟨fun i ex target v' hty hv' => ?_, fun i ex target v' hty hv' => ?_, fun passed' hp' => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [List.getElem?_map] using hv')
    obtain ⟨p, rfl⟩ := pAll.1 i ex target v hty hv
    exact ⟨embed.path p, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [List.getElem?_map] using hv')
    obtain ⟨a, s, hSl⟩ := pAll.2.1 i ex target v hty hv
    obtain ⟨l, rfl⟩ := hSl
    exact ⟨embed.path a, embed.offset a + s, l, rfl⟩
  · rw [passB, vals_free' free] at hp'
    cases hp'
    exact free

open Embed in
/-- A run in the caller's store, proved by instantiating `FrameMorph.eval` with `embedMorph`. -/
public theorem eval_embed (ctx : Ctx) (embed : Embed) :
    ∀ (e : Exp) (k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx e.callees (visits ctx e small) →
        inScope k e = true →
        embed.Fits k small big →
        e.eval ctx small = some out →
        ∃ out', e.eval ctx big = some out' ∧ embed.EvalOut ctx out (visits ctx e big) out' := by
  intro e k small big out mov scope fits ran
  have laws : (embedMorph ctx embed).Laws :=
    { map_letIn := fun _ _ _ => rfl, map_assign := fun _ _ => rfl, map_seq := fun _ _ => rfl,
      map_ite := fun _ _ _ => rfl, map_matchEnum := fun _ _ => rfl,
      map_switch := fun a cs arms dflt => rfl, map_loop := fun ty lo hi lim body => rfl,
      map_armAt := fun hat => hat, tick := fun f => f.tick, push := fun f ok => f.push ok,
      scalarVal := fun _ _ => ⟨rfl, rfl⟩, evalAtom := fun f sc h => f.atom (sc rfl) h,
      resolve := fun f sc h => f.resolve (sc rfl) h,
      getEnum := fun f nw h => ⟨f.holds.get h nw, by simpa only [okVal] using f.fine.get h⟩,
      set := fun f nw ok h =>
        let ⟨b', set', h'⟩ := f.holds.set h nw
        ⟨b', set', ⟨rfl, h', f.fine.set ok h, rfl⟩⟩,
      sig := fun {o _} r => by
        rw [r.signal]
        cases o.signal <;> rfl,
      okNormal := fun r => r.ok,
      afterEval := fun f r len =>
        ⟨r.holds, r.fine, fun w hw => by
          have := f.room w hw
          omega⟩,
      popOut := fun f r len =>
        ⟨r.signal,
          r.holds.pop
            (fun w hw => by
              have := f.room w hw
              simp [State.push] at len
              omega)
            (fun emp => by simp [emp, State.push] at len),
          r.fine.pop, r.ok⟩,
      unitOut := fun f => ⟨rfl, f.holds, f.fine, rfl⟩,
      leaf := fun {e' k s b o} isLeaf sc f h =>
        match e', isLeaf, sc, h with
        | .atom _, _, sc, h | .bin .., _, sc, h | .checked .., _, sc, h | .un .., _, sc, h | .mk ..,
          _, sc, h | .ctor .., _, sc, h | .brk, _, sc, h | .cont, _, sc, h | .ret _, _, sc, h =>
          embed_simLeaf (embed_leaf_val f rfl (sc rfl) h) rfl trivial
        | .read _, _, sc, h | .borrow .., _, sc, h | .borrow2 .., _, sc, h | .slice .., _, sc, h |
          .len _, _, sc, h => embed_simLeaf (embed_leaf_place f rfl (sc rfl) h) rfl trivial
        | .call .., h, _, _ | .letIn .., h, _, _ | .assign .., h, _, _ | .seq .., h, _, _ | .ite ..,
          h, _, _ | .matchEnum .., h, _, _ | .switch .., h, _, _ | .loop .., h, _, _ =>
          False.elim h,
      call := fun prem sc f h => embed_call f prem (sc rfl) h }
  obtain ⟨out', sim⟩ := FrameMorph.eval laws ⟨mov.refFree, mov.args⟩ (fun _ => scope) fits ran
  exact ⟨out', sim.eval, ⟨sim.rel, sim.visits rfl⟩⟩

end Millipede.Inline

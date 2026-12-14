module

public import Millipede.Compile.InlineProofs

/-!
# A run in a caller's store

A substitute runs the callee's body in the caller's store, with the callee's frame above the
caller's cells and the substitute's own bindings. `eval_embed` says that a term runs the same way
there, `Embed.Holds`: the frame's cells sit on other cells, `Embed.below`, with every reference and
slice they hold moved by `Embed.path`, and the target cell of a slice parameter, the window, stands
for the run of the caller's array that the slice names, which holds the cell's elements. The run
needs its calls to pass values without references and its callees to give back none, so that
every call sees what it saw before, and it needs the term to name no cell below its frame and no
value to name the window's cell as a whole, `Embed.Fine`, so that the window's cell is reached
only through its elements.

The lemmas before `eval_embed` show that reading, writing, resolving, passing and writing back
commute with the embedding.
-/

@[expose] public section

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree pointsBelow allPointBelow Visit visits visitArm visitIterate
  refFree_of_apply)

/-! ## Values and cells -/

/-- Replacing a part of a value at a path in two parts replaces the second part inside the
first. -/
theorem Val.set_append : ∀ (v : Val) (a b : List Nat) (x : Val),
    v.set (a ++ b) x = (v.get a).bind fun u => (u.set b x).bind fun u' => v.set a u'
  | v, [], b, x => by
    simp only [List.nil_append, Val.get, Option.bind_some]
    cases v.set b x <;> rfl
  | v, k :: rest, b, x => by
    cases v <;> simp only [List.cons_append, Val.set, Val.get, Option.bind_none] <;> try rfl
    rename_i elems
    cases elems[k]? with
    | none => rfl
    | some elem =>
      simp only [Val.set_append elem rest b x]
      cases elem.get rest <;> try rfl
      rename_i u
      simp only [Option.bind_some]
      cases u.set b x <;> rfl

/-- A part just replaced reads as its replacement. -/
theorem Val.get_set_self : ∀ (v : Val) (sel : List Nat) (x v' : Val), v.set sel x = some v' →
    v'.get sel = some x
  | _, [], _, _, h => by cases h; rfl
  | v, k :: rest, x, v', h => by
    cases v with
    | agg elems =>
      simp only [Val.set] at h
      cases found : elems[k]? with
      | none => simp [found] at h
      | some elem =>
        cases set : elem.set rest x with
        | none => simp [found, set] at h
        | some elem' =>
          simp only [found, set, Option.some.injEq] at h; subst h
          simp only [Val.get, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
          exact Val.get_set_self elem rest x elem' set
    | _ => simp [Val.set] at h

/-- Replacing a part twice is replacing it with the second value. -/
theorem Val.set_set_self : ∀ (v : Val) (sel : List Nat) (x y v' : Val), v.set sel x = some v' →
    v'.set sel y = v.set sel y
  | _, [], _, _, _, h => by cases h; rfl
  | v, k :: rest, x, y, v', h => by
    cases v with
    | agg elems =>
      simp only [Val.set] at h
      cases found : elems[k]? with
      | none => simp [found] at h
      | some elem =>
        cases set : elem.set rest x with
        | none => simp [found, set] at h
        | some elem' =>
          simp only [found, set, Option.some.injEq] at h; subst h
          simp only [Val.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found,
            Val.set_set_self elem rest x y elem' set]
          cases elem.set rest y <;> simp [List.set_set]
    | _ => simp [Val.set] at h

theorem State.set_append {st : State} {root : Nat} {a b : List Nat} {x : Val} :
    st.set ⟨root, a ++ b⟩ x =
      (st.get ⟨root, a⟩).bind fun u => (u.set b x).bind fun u' => st.set ⟨root, a⟩ u' := by
  simp only [State.set, State.get]
  cases st.cellAt root with
  | none => rfl
  | some cell =>
    simp only [Val.set_append cell a b x]
    cases cell.get a <;> try rfl
    rename_i u
    simp only [Option.bind_some]
    cases u.set b x <;> rfl

theorem State.get_append {st : State} {root : Nat} {a b : List Nat} :
    st.get ⟨root, a ++ b⟩ = (st.get ⟨root, a⟩).bind (·.get b) := by
  simp only [State.get]
  cases st.cellAt root <;> simp [Val.get_append]

theorem State.cellAt_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') :
    ∃ cell cell', st.cellAt path.root = some cell ∧ cell.set path.sel v = some cell' ∧
      st'.cellAt path.root = some cell' ∧ st'.cells = st.cells.set
        (st.cells.length - 1 - path.root) cell' ∧ st'.world = st.world ∧ st'.steps = st.steps := by
  simp only [State.set] at h
  cases found : st.cellAt path.root with
  | none => simp [found] at h
  | some cell =>
    cases set : cell.set path.sel v with
    | none => simp [found, set] at h
    | some cell' =>
      simp only [found, set, Option.some.injEq] at h; subst h
      have lt : path.root < st.cells.length := by
        simp only [State.cellAt] at found; split at found <;> first | omega | cases found
      refine ⟨cell, cell', rfl, set, ?_, rfl, rfl, rfl⟩
      simp only [State.cellAt, List.length_set, ite_eq_left lt]
      exact List.getElem?_set_self (by omega)

theorem State.get_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.get path = some v := by
  obtain ⟨_, cell', _, set, got, _⟩ := State.cellAt_set_self h
  simp only [State.get, got]
  exact Val.get_set_self _ _ _ _ set

theorem State.set_set_self {st st' : State} {path : Path} {v w : Val}
    (h : st.set path v = some st') : st'.set path w = st.set path w := by
  obtain ⟨cell, cell', found, set, got, cells, world, steps⟩ := State.cellAt_set_self h
  simp only [State.set, got, found, Val.set_set_self _ _ _ w _ set, cells, List.length_set]
  cases cell.set path.sel w <;> try rfl
  obtain ⟨_, _, _⟩ := st'
  simp_all [List.set_set]

theorem cellAt_above {st : State} {above : List Val} {level : Nat} (lt : level < st.cells.length) :
    ({ st with cells := above ++ st.cells } : State).cellAt level = st.cellAt level := by
  simp only [State.cellAt, List.length_append, ite_eq_left lt, ite_eq_left (by omega : level <
    above.length + st.cells.length)]
  rw [List.getElem?_append_right (by omega)]; congr 1; omega

theorem root_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get] at h
  split at h
  · rename_i found
    simp only [State.cellAt] at found
    split at found <;> first | assumption | cases found
  · cases h

/-- A path into the cells below reads the same value with more cells above them. -/
theorem get_above {s st : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.get path = some v) : s.get path = some v := by
  have same : s.cellAt path.root = st.cellAt path.root := by
    rw [show s.cellAt path.root = ({ st with cells := above ++ st.cells } : State).cellAt path.root
      by simp only [State.cellAt, cells]]
    exact cellAt_above (root_lt h)
  simp only [State.get, same]; exact h

/-- A path into the cells below writes them alike with more cells above them. -/
theorem set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } := by
  have lt : path.root < st.cells.length := by
    simp only [State.set] at h
    split at h
    · rename_i found
      simp only [State.cellAt] at found
      split at found <;> first | assumption | cases found
    · cases h
  have same : s.cellAt path.root = st.cellAt path.root := by
    rw [show s.cellAt path.root = ({ st with cells := above ++ st.cells } : State).cellAt path.root
      by simp only [State.cellAt, cells]]
    exact cellAt_above lt
  simp only [State.set, same] at h ⊢
  split at h <;> try cases h
  split at h <;> cases h
  simp only [cells, List.length_append, Option.some.injEq, State.mk.injEq, and_true]
  rw [show above.length + st.cells.length - 1 - path.root =
    above.length + (st.cells.length - 1 - path.root) by omega, List.set_append_right _ _ (by omega)]
  simp

/-! ## The embedding -/

/-- Where the elements of a slice parameter lie: the frame's target cell at `level` stands for
the run of `len` elements from element `start` of the array at `array`, in the cells below the
frame. This is data. -/
structure Window where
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
structure Embed where
  /-- the cells below the frame -/
  below : List Val
  /-- the window, when a slice parameter's elements stay in the caller's array -/
  window : Option Window

namespace Embed

/-- The window whose target cell is at a level. -/
def at? (embed : Embed) (level : Nat) : Option Window := embed.window.filter (·.level == level)

/-- A selector into the window's cell as one into the caller's array, its first element moved
past the run's start. -/
def shiftSel (start : Nat) : List Nat → List Nat
  | [] => []
  | k :: rest => (start + k) :: rest

/-- The path in the caller's store of a path of the frame. -/
def path (embed : Embed) (p : Path) : Path :=
  match embed.at? p.root with
  | some w => ⟨w.array.root, w.array.sel ++ shiftSel w.start p.sel⟩
  | none => ⟨p.root + embed.below.length, p.sel⟩

/-- How far a slice of the array at a path starts in the caller's array past its own start: the
run's start for the window's cell, and nothing for any other array. -/
def offset (embed : Embed) (p : Path) : Nat :=
  match embed.at? p.root, p.sel with
  | some w, [] => w.start
  | _, _ => 0

/-- Whether a path names the window's cell as a whole. -/
def whole (embed : Embed) (p : Path) : Bool := (embed.at? p.root).isSome && p.sel.isEmpty

mutual
/-- The value in the caller's store, every reference and slice it holds moved. -/
def val (embed : Embed) : Val → Val
  | .unit => .unit
  | .scalar ty n => .scalar ty n
  | .agg elems => .agg (embed.vals elems)
  | .enum tag payload => .enum tag (embed.val payload)
  | .ref target => .ref (embed.path target)
  | .slice array start len => .slice (embed.path array) (embed.offset array + start) len
/-- The values in the caller's store. -/
def vals (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => embed.val v :: embed.vals vs
end

@[simp] theorem vals_eq (embed : Embed) : ∀ vs : List Val, embed.vals vs = vs.map embed.val
  | [] => rfl
  | v :: vs => by simp [vals, vals_eq embed vs]

/-- How a signal's value reads in the caller's store. -/
def signal (embed : Embed) : Signal → Signal
  | .normal v => .normal (embed.val v)
  | .ret v => .ret (embed.val v)
  | signal => signal

/-- The frame's cells in the caller's store, innermost first: each value moved, and the
window's cell `()`, since its elements are in the caller's array. -/
def frame (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => (if (embed.at? vs.length).isSome then .unit else embed.val v) :: embed.frame vs

/-- The cells below the frame in the caller's store, given the frame's state: `below`, with the
window's run of elements replaced by those of the window's cell, moved. The caller's array has
room for the run unless the run is empty. This is a `Prop`. -/
def Low (embed : Embed) (small : State) (low : List Val) : Prop :=
  match embed.window with
  | none => low = embed.below
  | some w => ∃ elems arr, small.cellAt w.level = some (.agg elems) ∧ elems.length = w.len ∧
      State.get ⟨embed.below, [], 0⟩ w.array = some (.agg arr) ∧
      (w.len = 0 ∨ w.start + w.len ≤ arr.length) ∧
      State.set ⟨embed.below, [], 0⟩ w.array
        (.agg (arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len))) =
        some ⟨low, [], 0⟩

/-- A state of the caller's store holds a state of the frame: its cells are the frame's above the
cells `Low` gives, and its world and steps are the frame's. This is a `Prop`. -/
structure Holds (embed : Embed) (small big : State) : Prop where
  /-- the frame's cells, moved, above the cells below -/
  cells : ∃ low, big.cells = embed.frame small.cells ++ low ∧ embed.Low small low
  /-- the same world -/
  world : big.world = small.world
  /-- the same steps -/
  steps : big.steps = small.steps

mutual
/-- Whether a value names the window's cell only through its elements: no reference names the
cell as a whole, and a slice of the cell lies inside it. -/
def okVal (embed : Embed) : Val → Bool
  | .unit | .scalar .. => true
  | .agg elems => embed.okVals elems
  | .enum _ payload => embed.okVal payload
  | .ref target => !embed.whole target
  | .slice array start len =>
    match embed.at? array.root, array.sel with
    | some w, [] => decide (start + len ≤ w.len)
    | _, _ => true
/-- Whether each value names the window's cell only through its elements. -/
def okVals (embed : Embed) : List Val → Bool
  | [] => true
  | v :: vs => embed.okVal v && embed.okVals vs
end

/-- The cells of a state name the window's cell only through its elements. This is a `Prop`. -/
def Fine (embed : Embed) (st : State) : Prop := ∀ v ∈ st.cells, embed.okVal v = true

/-- The window's cell lies below the `k` innermost cells of a state, which are the only ones a
term in scope of `k` variables names. This is a `Prop`. -/
def Room (embed : Embed) (k : Nat) (st : State) : Prop :=
  ∀ w, embed.window = some w → w.level + k < st.cells.length

/-! ### Values -/

theorem at?_eq_some {embed : Embed} {level : Nat} {w : Window} :
    embed.at? level = some w ↔ embed.window = some w ∧ w.level = level := by
  simp only [at?]
  cases embed.window <;> simp [Option.filter]
  grind

theorem okVals_iff (embed : Embed) : ∀ vs : List Val,
    embed.okVals vs = true ↔ ∀ v ∈ vs, embed.okVal v = true
  | [] => by simp [okVals]
  | v :: vs => by simp [okVals, okVals_iff embed vs]

mutual
/-- A value without references does not move. -/
theorem val_free (embed : Embed) : ∀ v : Val, refFree v = true → embed.val v = v
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => by
    simp only [val, vals_eq, Val.agg.injEq]
    exact vals_free embed elems h
  | .enum _ payload, h => by
    simp only [val, Val.enum.injEq, true_and]
    exact val_free embed payload h
  | .ref _, h | .slice .., h => by simp [pointsBelow] at h
/-- Values without references do not move. -/
theorem vals_free (embed : Embed) :
    ∀ vs : List Val, allPointBelow 0 vs = true → vs.map embed.val = vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp [val_free embed v h.1, vals_free embed vs h.2]
end

theorem vals_free' {embed : Embed} {vs : List Val} (h : ∀ v ∈ vs, refFree v = true) :
    vs.map embed.val = vs :=
  (List.map_congr_left fun v member => val_free embed v (h v member)).trans (List.map_id' vs)

mutual
/-- A value without references names no cell at all. -/
theorem okVal_free (embed : Embed) : ∀ v : Val, refFree v = true → embed.okVal v = true
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => by simpa [okVal] using okVals_free embed elems h
  | .enum _ payload, h => by simpa [okVal] using okVal_free embed payload h
  | .ref _, h | .slice .., h => by simp [pointsBelow] at h
/-- Values without references name no cell at all. -/
theorem okVals_free (embed : Embed) :
    ∀ vs : List Val, allPointBelow 0 vs = true → embed.okVals vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp [okVals, okVal_free embed v h.1, okVals_free embed vs h.2]
end

/-- Selecting a part of a moved value selects the moved part. -/
theorem get_val (embed : Embed) : ∀ (sel : List Nat) (v : Val),
    (embed.val v).get sel = (v.get sel).map embed.val
  | [], _ => rfl
  | k :: rest, v => by
    cases v <;> simp only [val, vals_eq, Val.get, Option.map_none] <;> try rfl
    rename_i elems
    rw [List.getElem?_map]
    cases elems[k]? <;> simp [get_val embed rest]

/-- Replacing a part of a moved value by a moved value moves the replaced value. -/
theorem set_val (embed : Embed) : ∀ (sel : List Nat) (v new : Val),
    (embed.val v).set sel (embed.val new) = (v.set sel new).map embed.val
  | [], _, _ => rfl
  | k :: rest, v, new => by
    cases v <;> simp only [val, vals_eq, Val.set, Option.map_none] <;> try rfl
    rename_i elems
    rw [List.getElem?_map]
    cases elems[k]? with
    | none => rfl
    | some elem =>
      simp only [Option.map_some, set_val embed rest]
      cases elem.set rest new <;> simp [List.map_set, val]

/-- A part of a value that names the window's cell only through its elements does too. -/
theorem okVal_get (embed : Embed) : ∀ (sel : List Nat) (v u : Val), embed.okVal v = true →
    v.get sel = some u → embed.okVal u = true
  | [], _, _, ok, h => by cases h; exact ok
  | k :: rest, v, u, ok, h => by
    cases v <;> simp only [Val.get, reduceCtorEq] at h
    rename_i elems
    cases found : elems[k]? with
    | none => simp [found] at h
    | some elem =>
      simp only [found] at h
      exact okVal_get embed rest elem u
        ((okVals_iff embed elems).mp (by simpa [okVal] using ok) _ (List.mem_of_getElem? found)) h

/-- Replacing a part of such a value by such a value gives such a value. -/
theorem okVal_set (embed : Embed) : ∀ (sel : List Nat) (v new u : Val), embed.okVal v = true →
    embed.okVal new = true → v.set sel new = some u → embed.okVal u = true
  | [], _, _, _, _, okNew, h => by cases h; exact okNew
  | k :: rest, v, new, u, ok, okNew, h => by
    cases v <;> simp only [Val.set, reduceCtorEq] at h
    rename_i elems
    have all := (okVals_iff embed elems).mp (by simpa [okVal] using ok)
    cases found : elems[k]? with
    | none => simp [found] at h
    | some elem =>
      cases set : elem.set rest new with
      | none => simp [found, set] at h
      | some elem' =>
        simp only [found, set, Option.some.injEq] at h; subst h
        have okElem := okVal_set embed rest elem new elem'
          (all _ (List.mem_of_getElem? found)) okNew set
        simp only [okVal, okVals_iff]
        intro x member
        rcases List.mem_or_eq_of_mem_set member with member | rfl
        · exact all x member
        · exact okElem

/-! ### The frame's cells -/

@[simp] theorem frame_length (embed : Embed) : ∀ cells : List Val,
    (embed.frame cells).length = cells.length
  | [] => rfl
  | _ :: vs => by simp [frame, frame_length embed vs]

/-- The cell at index `idx` of the frame in the caller's store. -/
theorem frame_getElem (embed : Embed) : ∀ (cells : List Val) (idx : Nat) (v : Val),
    cells[idx]? = some v → (embed.frame cells)[idx]? =
      some (if (embed.at? (cells.length - 1 - idx)).isSome then .unit else embed.val v)
  | [], _, _, h => by simp at h
  | u :: vs, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [frame]
  | u :: vs, idx + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    simp only [frame, List.getElem?_cons_succ, frame_getElem embed vs idx v h, List.length_cons]
    simp only [show vs.length + 1 - 1 - (idx + 1) = vs.length - 1 - idx by omega]

/-- Writing a cell of the frame writes its moved value, or nothing for the window's cell. -/
theorem frame_set (embed : Embed) : ∀ (cells : List Val) (idx : Nat) (v : Val),
    idx < cells.length → embed.frame (cells.set idx v) = (embed.frame cells).set idx
      (if (embed.at? (cells.length - 1 - idx)).isSome then .unit else embed.val v)
  | [], _, _, h => by simp at h
  | u :: vs, 0, v, _ => by simp [frame]
  | u :: vs, idx + 1, v, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [List.set_cons_succ, frame, List.length_set, frame_set embed vs idx v h,
      List.length_cons]
    simp only [show vs.length + 1 - 1 - (idx + 1) = vs.length - 1 - idx by omega]

/-! ### States -/

theorem Low.length {embed : Embed} {small : State} {low : List Val} (h : embed.Low small low) :
    low.length = embed.below.length := by
  cases hw : embed.window with
  | none => simp only [Low, hw] at h; rw [h]
  | some w =>
    simp only [Low, hw] at h
    obtain ⟨_, _, _, _, _, _, set⟩ := h
    simpa using State.set_length set

/-- `Low` reads only the window's cell. -/
theorem Low.congr {embed : Embed} {small small' : State} {low : List Val} (h : embed.Low small low)
    (same : ∀ w, embed.window = some w → small'.cellAt w.level = small.cellAt w.level) :
    embed.Low small' low := by
  cases hw : embed.window with
  | none => simp only [Low, hw] at h ⊢; exact h
  | some w => simp only [Low, hw] at h ⊢; rw [same w hw]; exact h

/-- The caller's array lies in the cells below the frame. -/
theorem Low.array_lt {embed : Embed} {small : State} {low : List Val} {w : Window}
    (h : embed.Low small low) (hw : embed.window = some w) :
    w.array.root < embed.below.length := by
  simp only [Low, hw] at h
  obtain ⟨_, _, _, _, got, _⟩ := h
  exact root_lt got

theorem at?_none_of_lt {embed : Embed} {level : Nat}
    (lt : ∀ w, embed.window = some w → w.level < level) : embed.at? level = none := by
  cases h : embed.at? level with
  | none => rfl
  | some w => obtain ⟨hw, eq⟩ := at?_eq_some.mp h; have := lt w hw; omega

/-- A variable in scope names no window's cell. -/
theorem at?_var {embed : Embed} {k idx : Nat} {small : State} (room : embed.Room k small)
    (lt : idx < k) : embed.at? (small.cells.length - 1 - idx) = none :=
  at?_none_of_lt fun w hw => by have := room w hw; omega

theorem Holds.cellAt {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {level : Nat} (free : embed.at? level = none) :
    big.cellAt (level + embed.below.length) = (small.cellAt level).map embed.val := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  have lowLen := lowOk.length
  simp only [State.cellAt, cells, List.length_append, frame_length, lowLen]
  by_cases lt : level < small.cells.length
  · rw [ite_eq_left (by omega), ite_eq_left lt, List.getElem?_append_left (by simp; omega),
      show small.cells.length + embed.below.length - 1 - (level + embed.below.length) =
        small.cells.length - 1 - level by omega]
    have hv := List.getElem?_eq_getElem (l := small.cells) (i := small.cells.length - 1 - level)
      (by omega)
    rw [frame_getElem embed _ _ _ hv, hv,
      show small.cells.length - 1 - (small.cells.length - 1 - level) = level by omega, free]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right lt]; rfl

theorem Holds.tick {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    embed.Holds small.tick big.tick :=
  ⟨holds.cells, holds.world, by simp [State.tick, holds.steps]⟩

theorem Holds.push {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 0 small) (v : Val) :
    embed.Holds (small.push v) (big.push (embed.val v)) := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  have free : embed.at? small.cells.length = none :=
    at?_none_of_lt fun w hw => by have := room w hw; omega
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp [State.push, cells, frame, free]
  · rw [Borrow.NoAlias.cellAt_push, ite_eq_right (by have := room w hw; omega)]

theorem Holds.pop {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 1 small) (nonempty : small.cells ≠ []) :
    embed.Holds small.pop big.pop := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  obtain ⟨v, rest, hs⟩ := List.exists_cons_of_ne_nil nonempty
  have back : small = small.pop.push v := by
    obtain ⟨c, w, s⟩ := small; simp only at hs; simp [hs, State.pop, State.push]
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp [State.pop, cells, hs, frame]
  · have := room w hw
    rw [back, Borrow.NoAlias.cellAt_push, ite_eq_right (by simp [State.pop, hs] at this ⊢; omega)]
    simp [State.pop, State.push, hs]

theorem Holds.atom {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {k : Nat} (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {v : Val} (h : a.eval width small.cells = some v) :
    a.eval width big.cells = some (embed.val v) := by
  obtain ⟨low, cells, _⟩ := holds.cells
  cases a with
  | var idx =>
    simp only [inScopeAtom, decide_eq_true_eq] at scope
    simp only [Atom.eval] at h ⊢
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [cells, List.getElem?_append_left (by simp; omega), frame_getElem embed _ _ _ h,
      at?_var room scope]
    rfl
  | lit ty value => simp only [Atom.eval] at h ⊢; split at h <;> cases h; simp_all [val]
  | unit => cases h; rfl

theorem Holds.scalar {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {k : Nat} (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {ty : Scalar} {n : Nat} (h : a.evalScalar width small.cells ty = some n) :
    a.evalScalar width big.cells ty = some n := by
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [holds.atom room scope ‹_›]; simp only [val]; exact h

theorem Holds.nat {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {k : Nat} (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {n : Nat} (h : a.evalNat width small.cells = some n) : a.evalNat width big.cells = some n := by
  simp only [Atom.evalNat] at h ⊢
  split at h <;> cases h
  rw [holds.atom room scope ‹_›]; rfl

theorem Holds.mapM {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {k : Nat} (room : embed.Room k small) {width : Width} :
    ∀ {as : List Atom} {vs : List Val}, as.all (inScopeAtom k) = true →
      as.mapM (Atom.eval width small.cells) = some vs →
      as.mapM (Atom.eval width big.cells) = some (vs.map embed.val)
  | [], vs, _, h => by cases h; rfl
  | a :: as, vs, scope, h => by
    simp only [List.all_cons, Bool.and_eq_true] at scope
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨v, found, rest, more, rfl⟩ := h
    exact ⟨_, holds.atom room scope.1 found, _, holds.mapM room scope.2 more, rfl⟩

/-! ### Values the frame holds -/

theorem fine_cellAt {embed : Embed} {st : State} (fine : embed.Fine st) {level : Nat} {v : Val}
    (h : st.cellAt level = some v) : embed.okVal v = true := by
  simp only [State.cellAt] at h
  split at h
  · exact fine v (List.mem_of_getElem? h)
  · cases h

theorem fine_get {embed : Embed} {st : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (h : st.get p = some v) : embed.okVal v = true := by
  simp only [State.get] at h
  split at h
  · exact okVal_get embed _ _ _ (fine_cellAt fine ‹_›) h
  · cases h

theorem fine_atom {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} {a : Atom}
    {v : Val} (h : a.eval width st.cells = some v) : embed.okVal v = true := by
  cases a with
  | var idx => exact fine v (List.mem_of_getElem? h)
  | lit ty value => simp only [Atom.eval] at h; split at h <;> cases h; rfl
  | unit => cases h; rfl

theorem Fine.push {embed : Embed} {st : State} (fine : embed.Fine st) {v : Val}
    (ok : embed.okVal v = true) : embed.Fine (st.push v) := by
  intro x member
  simp only [State.push, List.mem_cons] at member
  rcases member with rfl | member
  · exact ok
  · exact fine x member

theorem Fine.pop {embed : Embed} {st : State} (fine : embed.Fine st) : embed.Fine st.pop :=
  fun x member => fine x (List.mem_of_mem_tail member)

theorem Fine.set {embed : Embed} {st st' : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (ok : embed.okVal v = true) (h : st.set p v = some st') : embed.Fine st' := by
  obtain ⟨cell, cell', found, set, _, cells, _⟩ := State.cellAt_set_self h
  intro x member
  rw [cells] at member
  rcases List.mem_or_eq_of_mem_set member with member | rfl
  · exact fine x member
  · exact okVal_set embed _ _ _ _ (fine_cellAt fine found) ok set

/-! ### Paths -/

theorem path_index (embed : Embed) (a : Path) (n : Nat) :
    embed.path ⟨a.root, a.sel ++ [n]⟩ =
      ⟨(embed.path a).root, (embed.path a).sel ++ [embed.offset a + n]⟩ := by
  simp only [path, offset]
  cases embed.at? a.root with
  | none => simp
  | some w => cases a.sel <;> simp [shiftSel]

theorem offset_of_whole {embed : Embed} {p : Path} (h : embed.whole p = false) :
    embed.offset p = 0 := by
  unfold offset; split <;> simp_all [whole]

theorem path_field {embed : Embed} {p : Path} (h : embed.whole p = false) (k : Nat) :
    embed.path ⟨p.root, p.sel ++ [k]⟩ = ⟨(embed.path p).root, (embed.path p).sel ++ [k]⟩ := by
  rw [path_index, offset_of_whole h, Nat.zero_add]

theorem whole_extend (embed : Embed) (p : Path) (k : Nat) :
    embed.whole ⟨p.root, p.sel ++ [k]⟩ = false := by
  simp [whole]


/-! ### The window's elements -/

/-- A path that reads a part of a value can write it with any value. -/
theorem _root_.Millipede.Inline.Val.set_of_get : ∀ (v : Val) (sel : List Nat) (u x : Val),
    v.get sel = some u → ∃ v', v.set sel x = some v'
  | _, [], _, x, _ => ⟨x, rfl⟩
  | v, k :: rest, u, x, h => by
    cases v with
    | agg elems =>
      simp only [Val.get] at h
      cases found : elems[k]? with
      | none => simp [found] at h
      | some elem =>
        simp only [found] at h
        obtain ⟨e', set⟩ := Val.set_of_get elem rest u x h
        exact ⟨.agg (elems.set k e'), by simp [Val.set, found, set]⟩
    | _ => simp [Val.get] at h

theorem _root_.Millipede.Inline.State.set_of_get {st : State} {p : Path} {u : Val}
    (h : st.get p = some u) (x : Val) : ∃ st', st.set p x = some st' ∧ st'.world = st.world ∧
      st'.steps = st.steps := by
  simp only [State.get] at h
  cases found : st.cellAt p.root with
  | none => simp [found] at h
  | some cell =>
    simp only [found] at h
    obtain ⟨c', set⟩ := Val.set_of_get cell p.sel u x h
    exact ⟨{ st with cells := st.cells.set (st.cells.length - 1 - p.root) c' },
      by simp [State.set, found, set], rfl, rfl⟩

theorem getElem?_run {α : Type} {arr mid tail : List α} {s k : Nat} (fits : s ≤ arr.length)
    (lt : k < mid.length) : (arr.take s ++ mid ++ tail)[s + k]? = mid[k]? := by
  have short : (arr.take s).length = s := by simp; omega
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), short, Nat.add_sub_cancel_left]

theorem set_run {α : Type} {arr mid tail : List α} {s k : Nat} {x : α} (fits : s ≤ arr.length)
    (lt : k < mid.length) :
    (arr.take s ++ mid ++ tail).set (s + k) x = arr.take s ++ mid.set k x ++ tail := by
  have short : (arr.take s).length = s := by simp; omega
  rw [List.set_append_left _ _ (by simp only [List.length_append]; omega),
    List.set_append_right _ _ (by omega), short, Nat.add_sub_cancel_left]

theorem State.cellAt_set_ne {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st')
    {level : Nat} (ne : level ≠ path.root) : st'.cellAt level = st.cellAt level := by
  obtain ⟨_, _, found, _, _, cells, _⟩ := State.cellAt_set_self h
  have lt : path.root < st.cells.length := by
    simp only [State.cellAt] at found; split at found <;> first | omega | cases found
  simp only [State.cellAt, cells, List.length_set]
  split
  · rw [List.getElem?_set_ne (by omega)]
  · rfl

/-- Writing the window's cell leaves the frame in the caller's store as it was. -/
theorem frame_set_window (embed : Embed) (cells : List Val) (idx : Nat) (v : Val)
    (lt : idx < cells.length) (atw : (embed.at? (cells.length - 1 - idx)).isSome = true) :
    embed.frame (cells.set idx v) = embed.frame cells := by
  rw [frame_set embed cells idx v lt, ite_eq_left atw]
  have got := frame_getElem embed cells idx _ (List.getElem?_eq_getElem lt)
  rw [ite_eq_left atw] at got
  apply List.ext_getElem?; intro i
  rw [List.getElem?_set]; split <;> simp_all

theorem Holds.getWindow {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {w : Window} (hw : embed.window = some w) {k : Nat} {rest : List Nat} {v : Val}
    (h : small.get ⟨w.level, k :: rest⟩ = some v) :
    big.get (embed.path ⟨w.level, k :: rest⟩) = some (embed.val v) := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  simp only [Low, hw] at lowOk
  obtain ⟨elems, arr, cell, len, got, fits, set⟩ := lowOk
  simp only [State.get, cell, Val.get] at h
  cases found : elems[k]? with
  | none => simp [found] at h
  | some e =>
    simp only [found] at h
    have klt := (List.getElem?_eq_some_iff.mp found).1
    have sle : w.start ≤ arr.length := by rcases fits with z | le <;> omega
    have atw : embed.at? w.level = some w := at?_eq_some.mpr ⟨hw, rfl⟩
    simp only [path, atw, shiftSel]
    refine get_above (st := ⟨low, [], 0⟩) (above := embed.frame small.cells) cells ?_
    have whole : (⟨low, [], 0⟩ : State).get ⟨w.array.root, w.array.sel⟩ = some _ :=
      State.get_set_self set
    rw [State.get_append, whole]
    simp only [Option.bind_some, Val.get]
    rw [getElem?_run (mid := elems.map embed.val) sle (by simpa using klt)]
    simp [found, get_val, h]

theorem Holds.setWindow {embed : Embed} {small big small' : State}
    (holds : embed.Holds small big) {w : Window} (hw : embed.window = some w) {k : Nat}
    {rest : List Nat} {v : Val} (h : small.set ⟨w.level, k :: rest⟩ v = some small') :
    ∃ big', big.set (embed.path ⟨w.level, k :: rest⟩) (embed.val v) = some big' ∧
      embed.Holds small' big' := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  simp only [Low, hw] at lowOk
  obtain ⟨elems, arr, cell, len, got, fits, set⟩ := lowOk
  obtain ⟨c, c', found, setCell, got', cells', world', steps'⟩ := State.cellAt_set_self h
  simp only [cell, Option.some.injEq] at found; subst found
  simp only [Val.set] at setCell
  cases foundK : elems[k]? with
  | none => simp [foundK] at setCell
  | some e =>
    cases setE : e.set rest v with
    | none => simp [foundK, setE] at setCell
    | some e' =>
      simp only [foundK, setE, Option.some.injEq] at setCell; subst setCell
      have klt := (List.getElem?_eq_some_iff.mp foundK).1
      have sle : w.start ≤ arr.length := by rcases fits with z | le <;> omega
      have atw : embed.at? w.level = some w := at?_eq_some.mpr ⟨hw, rfl⟩
      -- the caller's array is written again, with the element replaced
      obtain ⟨st'', set'', world'', steps''⟩ := State.set_of_get got
        (.agg (arr.take w.start ++ (elems.set k e').map embed.val ++ arr.drop (w.start + w.len)))
      obtain ⟨low'', _, _⟩ := st''
      simp only at world'' steps''; subst world'' steps''
      have whole : (⟨low, [], 0⟩ : State).get ⟨w.array.root, w.array.sel⟩ = some _ :=
        State.get_set_self set
      have lowSet : (⟨low, [], 0⟩ : State).set
          ⟨w.array.root, w.array.sel ++ (w.start + k) :: rest⟩ (embed.val v) =
          some ⟨low'', [], 0⟩ := by
        have klt' : k < (elems.map embed.val).length := by simpa using klt
        rw [State.set_append, whole]
        simp only [Option.bind_some, Val.set]
        rw [getElem?_run sle klt']
        simp only [List.getElem?_map, foundK, Option.map_some, set_val, setE, Option.map_some,
          Option.bind_some]
        rw [set_run sle klt', ← List.map_set, State.set_set_self set, ← set'']
      refine ⟨_, by simp only [path, atw, shiftSel]; exact set_above (st := ⟨low, [], 0⟩) cells lowSet,
        ⟨⟨low'', ?_, ?_⟩, by simp [world', holds.world], by simp [steps', holds.steps]⟩⟩
      · have lt : w.level < small.cells.length := by
          simp only [State.cellAt] at cell; split at cell <;> first | omega | cases cell
        rw [cells', frame_set_window embed small.cells _ _ (by omega)
          (by rw [show small.cells.length - 1 - (small.cells.length - 1 - w.level) = w.level
            by omega, atw]; rfl)]
      · simp only [Low, hw]
        exact ⟨_, arr, got', by simp [len], got, fits, set''⟩

theorem Holds.get {embed : Embed} {small big : State} (holds : embed.Holds small big) {p : Path}
    {v : Val} (h : small.get p = some v) (notWhole : embed.whole p = false) :
    big.get (embed.path p) = some (embed.val v) := by
  cases atp : embed.at? p.root with
  | none =>
    simp only [path, atp]
    simp only [State.get] at h ⊢
    rw [holds.cellAt atp]
    cases found : small.cellAt p.root with
    | none => simp [found] at h
    | some cell => simp only [found] at h; simp [get_val, h]
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp
    obtain ⟨root, sel⟩ := p
    simp only at lvl; subst lvl
    cases sel with
    | nil => simp [whole, atp] at notWhole
    | cons k rest => exact holds.getWindow hw h

theorem Holds.set {embed : Embed} {small big small' : State} (holds : embed.Holds small big)
    {p : Path} {v : Val} (h : small.set p v = some small') (notWhole : embed.whole p = false) :
    ∃ big', big.set (embed.path p) (embed.val v) = some big' ∧ embed.Holds small' big' := by
  cases atp : embed.at? p.root with
  | none =>
    obtain ⟨low, cells, lowOk⟩ := holds.cells
    have lowLen := lowOk.length
    obtain ⟨cell, cell', found, setCell, _, cells', world', steps'⟩ := State.cellAt_set_self h
    have lt : p.root < small.cells.length := by
      simp only [State.cellAt] at found; split at found <;> first | omega | cases found
    have bigAt := holds.cellAt atp
    rw [found] at bigAt
    simp only [path, atp, State.set, bigAt, Option.map_some, set_val, setCell]
    refine ⟨_, rfl, ⟨low, ?_, lowOk.congr fun w hw => State.cellAt_set_ne h ?_⟩,
      by simp [world', holds.world], by simp [steps', holds.steps]⟩
    · simp only [cells, cells', List.length_append, frame_length, lowLen]
      rw [show small.cells.length + embed.below.length - 1 - (p.root + embed.below.length) =
        small.cells.length - 1 - p.root by omega, List.set_append_left _ _ (by simp; omega),
        frame_set embed _ _ _ (by omega),
        show small.cells.length - 1 - (small.cells.length - 1 - p.root) = p.root by omega, atp]
      rfl
    · intro same; rw [← same] at atp; simp [at?_eq_some.mpr ⟨hw, rfl⟩] at atp
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp
    obtain ⟨root, sel⟩ := p
    simp only at lvl; subst lvl
    cases sel with
    | nil => simp [whole, atp] at notWhole
    | cons k rest => exact holds.setWindow hw h

/-- A place in scope resolves in the caller's store to the moved path, which never names the
window's cell as a whole. -/
theorem Holds.resolve {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) (fine : embed.Fine small) {width : Width} :
    ∀ {p : Place} {path : Path}, inScopePlace k p = true → p.resolve width small = some path →
      p.resolve width big = some (embed.path path) ∧ embed.whole path = false
  | .var idx, path, scope, h => by
    simp only [inScopePlace, decide_eq_true_eq] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    obtain ⟨low, cells, lowOk⟩ := holds.cells
    have lowLen := lowOk.length
    have free := at?_var room scope
    simp only [cells, List.length_append, frame_length, lowLen]
    rw [ite_eq_left (by omega)]
    refine ⟨?_, by simp [whole, free]⟩
    simp only [Embed.path, free, Option.some.injEq, Path.mk.injEq, and_true]
    omega
  | .field base k', path, scope, h => by
    simp only [inScopePlace] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    rename_i p0 found
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope found
    rw [found']
    exact ⟨by rw [path_field notWhole], whole_extend embed p0 k'⟩
  | .deref base, path, scope, h => by
    simp only [inScopePlace] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> try cases h
    rename_i p0 found
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope found
    rw [found']; dsimp only
    split at h <;> try cases h
    rename_i target got
    rw [holds.get got notWhole]
    refine ⟨rfl, ?_⟩
    simpa [okVal] using fine_get fine got
  | .index base a, path, scope, h => by
    simp only [inScopePlace, Bool.and_eq_true] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> try cases h
    rename_i p0 i found index
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope.1 found
    rw [found', holds.scalar room scope.2 index]; dsimp only
    split at h <;> try cases h
    · rename_i elems got
      rw [holds.get got notWhole]
      simp only [val, vals_eq, List.length_map]
      split at h <;> cases h
      rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_field notWhole], whole_extend embed p0 i⟩
    · rename_i array start len got
      rw [holds.get got notWhole]
      simp only [val]
      split at h <;> cases h
      rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_index, Nat.add_assoc], whole_extend embed array (start + i)⟩

theorem isPrefixOf_append : ∀ (l a b : List Nat), (l ++ a).isPrefixOf (l ++ b) = a.isPrefixOf b
  | [], _, _ => rfl
  | x :: l, a, b => by simp [isPrefixOf_append l a b]

/-- Two paths that are apart stay apart in the caller's store. -/
theorem Holds.disjoint {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {p q : Path} (pNot : embed.whole p = false) (qNot : embed.whole q = false)
    (apart : p.disjoint q = true) : (embed.path p).disjoint (embed.path q) = true := by
  obtain ⟨low, _, lowOk⟩ := holds.cells
  have below : ∀ w, embed.window = some w → w.array.root < embed.below.length :=
    fun w hw => lowOk.array_lt hw
  obtain ⟨pr, ps⟩ := p
  obtain ⟨qr, qs⟩ := q
  simp only [Path.disjoint, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.or_eq_false_iff] at apart ⊢
  simp only [path]
  cases ap : embed.at? pr <;> cases aq : embed.at? qr
  · simp only; rcases apart with ne | h
    · left; omega
    · right; exact h
  · rename_i w; obtain ⟨hw, _⟩ := at?_eq_some.mp aq; left; have := below w hw; simp only; omega
  · rename_i w; obtain ⟨hw, _⟩ := at?_eq_some.mp ap; left; have := below w hw; simp only; omega
  · rename_i w w'
    obtain ⟨hw, lp⟩ := at?_eq_some.mp ap
    obtain ⟨hw', lq⟩ := at?_eq_some.mp aq
    rw [hw] at hw'; cases hw'
    right
    simp only [whole, ap, aq, Option.isSome_some, Bool.true_and, List.isEmpty_eq_false_iff] at pNot qNot
    rcases apart with ne | h
    · omega
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil pNot
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil qNot
    simpa [shiftSel, isPrefixOf_append, List.isPrefixOf] using h

/-! ### Calls -/

theorem take_drop_run {α : Type} {arr mid tail : List α} {s start len : Nat}
    (fits : s ≤ arr.length) (inside : start + len ≤ mid.length) :
    ((arr.take s ++ mid ++ tail).drop (s + start)).take len = (mid.drop start).take len := by
  have short : (arr.take s).length = s := by simp; omega
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), short,
    Nat.add_sub_cancel_left, List.nil_append, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem Holds.passArg {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {ty : Ty} {v x : Val} (ok : embed.okVal v = true) (h : small.passArg ty v = some x) :
    big.passArg ty (embed.val v) = some (embed.val x) := by
  cases byRef : ty.isByRef
  · simp only [State.passArg, byRef, Option.some.injEq] at h ⊢; rw [h]
  cases v with
  | ref target =>
    simp only [State.passArg, byRef, val] at h ⊢
    exact holds.get h (by simpa [okVal] using ok)
  | slice array start len =>
    simp only [State.passArg, byRef, val] at h ⊢
    split at h
    case h_2 => cases h
    rename_i elems got
    cases h
    cases wh : embed.whole array
    · rw [holds.get got wh, offset_of_whole wh]
      simp [val, List.map_drop, List.map_take]
    -- a slice of the window's cell reads the run of the caller's array
    obtain ⟨root, sel⟩ := array
    simp only [whole, Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at wh
    obtain ⟨⟨w, atw⟩, selNil⟩ := wh
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atw
    subst lvl selNil
    simp only [okVal, atw, decide_eq_true_eq] at ok
    obtain ⟨low, cells, lowOk⟩ := holds.cells
    simp only [Low, hw] at lowOk
    obtain ⟨elems', arr, cell, len', _, fits, set⟩ := lowOk
    simp only [State.get, cell, Val.get, Option.some.injEq, Val.agg.injEq] at got; subst got
    have whole : (⟨low, [], 0⟩ : State).get w.array = some _ := State.get_set_self set
    simp only [path, offset, atw, shiftSel, List.append_nil]
    rw [get_above (st := ⟨low, [], 0⟩) cells whole]
    simp only [val, vals_eq, Option.some.injEq, Val.agg.injEq]
    rcases fits with z | le
    · have : len = 0 := by omega
      simp [this]
    · rw [take_drop_run (by omega) (by simp; omega), List.map_take, List.map_drop]
  | _ => simp [State.passArg, byRef] at h

theorem splice_run {α : Type} {arr mid tail new : List α} {s start len : Nat}
    (fits : mid.length = 0 ∨ s ≤ arr.length) (inside : start + len ≤ mid.length)
    (newLen : new.length = len) :
    (arr.take s ++ mid ++ tail).take (s + start) ++ new ++
        (arr.take s ++ mid ++ tail).drop (s + start + len) =
      arr.take s ++ (mid.take start ++ new ++ mid.drop (start + len)) ++ tail := by
  rcases fits with empty | le
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    obtain rfl : start = 0 := by simp at inside; omega
    obtain rfl : len = 0 := by simp at inside; omega
    obtain rfl := List.eq_nil_of_length_eq_zero newLen
    simp
  · have short : (arr.take s).length = s := by simp; omega
    rw [List.append_assoc (arr.take s), List.take_append, List.drop_append, short,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
      Nat.add_sub_cancel_left, show s + start + len - s = start + len by omega,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    simp

theorem okVal_splice {embed : Embed} {elems new : List Val} {start len : Nat}
    (old : embed.okVal (.agg elems) = true) (fresh : embed.okVal (.agg new) = true) :
    embed.okVal (.agg (elems.take start ++ new ++ elems.drop (start + len))) = true := by
  simp only [okVal, okVals_iff] at old fresh ⊢
  intro x member
  simp only [List.mem_append] at member
  rcases member with (member | member) | member
  · exact old x (List.mem_of_mem_take member)
  · exact fresh x member
  · exact old x (List.mem_of_mem_drop member)

theorem Holds.writeArg {embed : Embed} {small big small' : State} (holds : embed.Holds small big)
    (fine : embed.Fine small) {v final : Val} (okV : embed.okVal v = true)
    (okF : embed.okVal final = true) (h : small.writeArg v final = some small') :
    ∃ big', big.writeArg (embed.val v) (embed.val final) = some big' ∧ embed.Holds small' big' ∧
      embed.Fine small' := by
  cases v with
  | ref target =>
    simp only [State.writeArg] at h
    obtain ⟨big', set, holds'⟩ := holds.set h (by simpa [okVal] using okV)
    exact ⟨big', set, holds', fine.set okF h⟩
  | slice array start len =>
    cases final with
    | agg new =>
      simp only [State.writeArg] at h
      split at h
      case h_2 => cases h
      rename_i elems got
      split at h
      case isFalse => cases h
      rename_i newLen
      have fine' := fine.set (okVal_splice (fine_get fine got) okF) h
      cases wh : embed.whole array
      · obtain ⟨big', set, holds'⟩ := holds.set h wh
        refine ⟨big', ?_, holds', fine'⟩
        simp only [State.writeArg, val, vals_eq, holds.get got wh, offset_of_whole wh,
          Nat.zero_add, List.length_map, newLen, ↓reduceIte]
        simpa [val, List.map_take, List.map_drop] using set
      -- the window's cell as a whole: write the run of the caller's array
      obtain ⟨root, sel⟩ := array
      simp only [whole, Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at wh
      obtain ⟨⟨w, atw⟩, selNil⟩ := wh
      obtain ⟨hw, lvl⟩ := at?_eq_some.mp atw
      subst lvl selNil
      simp only [okVal, atw, decide_eq_true_eq] at okV
      obtain ⟨low, cells, lowOk⟩ := holds.cells
      simp only [Low, hw] at lowOk
      obtain ⟨elems', arr, cell, len', gotA, fits, set⟩ := lowOk
      simp only [State.get, cell, Val.get, Option.some.injEq, Val.agg.injEq] at got; subst got
      have whole : (⟨low, [], 0⟩ : State).get w.array = some _ := State.get_set_self set
      obtain ⟨cellOld, cellNew, found, setCell, got', cells', world', steps'⟩ :=
        State.cellAt_set_self h
      simp only [Val.set, Option.some.injEq] at setCell; subst setCell
      have lenE : (elems'.take start ++ new ++ elems'.drop (start + len)).length = w.len := by
        simp; omega
      obtain ⟨st'', set'', world'', steps''⟩ := State.set_of_get gotA (.agg (arr.take w.start ++
        (elems'.take start ++ new ++ elems'.drop (start + len)).map embed.val ++
        arr.drop (w.start + w.len)))
      obtain ⟨low'', _, _⟩ := st''
      simp only at world'' steps''; subst world'' steps''
      have lowSet : (⟨low, [], 0⟩ : State).set w.array
          (.agg ((arr.take w.start ++ elems'.map embed.val ++ arr.drop (w.start + w.len)).take
              (w.start + start) ++ new.map embed.val ++
            (arr.take w.start ++ elems'.map embed.val ++ arr.drop (w.start + w.len)).drop
              (w.start + start + len))) = some ⟨low'', [], 0⟩ := by
        have fitsRun : (elems'.map embed.val).length = 0 ∨ w.start ≤ arr.length := by
          rcases fits with z | le
          · exact .inl (by rw [List.length_map]; omega)
          · exact .inr (by omega)
        rw [splice_run fitsRun (by simp; omega) (by simpa using newLen), State.set_set_self set, ← set'']
        simp [List.map_take, List.map_drop]
      refine ⟨{ big with cells := embed.frame small.cells ++ low'' }, ?_,
        ⟨⟨low'', ?_, ?_⟩, ?_, ?_⟩, fine'⟩
      · simp only [State.writeArg, val, vals_eq, path, offset, atw, shiftSel, List.append_nil]
        rw [get_above (st := ⟨low, [], 0⟩) cells whole]
        simp only [List.length_map, newLen, ↓reduceIte, Nat.add_assoc]
        rw [← Nat.add_assoc]
        exact set_above (st := ⟨low, [], 0⟩) cells lowSet
      · have lt : w.level < small.cells.length := by
          simp only [State.cellAt] at cell; split at cell <;> first | omega | cases cell
        rw [cells', frame_set_window embed small.cells _ _ (by omega)
          (by rw [show small.cells.length - 1 - (small.cells.length - 1 - w.level) = w.level
            by omega, atw]; rfl)]
      · simp only [Low, hw]
        exact ⟨_, arr, got', lenE, gotA, fits, set''⟩
      · simp [world', holds.world]
      · simp [steps', holds.steps]
    | _ => simp [State.writeArg] at h
  | _ => simp [State.writeArg] at h

theorem Holds.writeBack {embed : Embed} :
    ∀ (tys : List Ty) (vs finals : List Val) (small big small' : State),
      embed.Holds small big → embed.Fine small → embed.okVals vs = true →
      embed.okVals finals = true → small.writeBack tys vs finals = some small' →
      ∃ big', big.writeBack tys (vs.map embed.val) (finals.map embed.val) = some big' ∧
        embed.Holds small' big' ∧ embed.Fine small'
  | [], [], [], _, _, _, holds, fine, _, _, h => by cases h; exact ⟨_, rfl, holds, fine⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, _, h => by cases h
  | ty :: tys, v :: vs, finals, small, big, small', holds, fine, okVs, okFs, h => by
    simp only [okVals, Bool.and_eq_true] at okVs
    simp only [State.writeBack] at h
    simp only [List.map_cons, State.writeBack]
    split at h
    · rename_i ex
      simp only [ex, ↓reduceIte]
      cases finals with
      | nil => cases h
      | cons final rest =>
        simp only [okVals, Bool.and_eq_true] at okFs
        simp only [List.map_cons]
        cases wrote : small.writeArg v final with
        | none => simp [wrote] at h
        | some s1 =>
        simp only [wrote] at h
        obtain ⟨b1, wrote', holds1, fine1⟩ := holds.writeArg fine okVs.1 okFs.1 wrote
        rw [wrote']
        exact Holds.writeBack tys vs rest s1 b1 small' holds1 fine1 okVs.2 okFs.2 h
    · rename_i ex
      simp only [ex, Bool.false_eq_true, ↓reduceIte]
      exact Holds.writeBack tys vs finals small big small' holds fine okVs.2 okFs h

theorem Holds.passArgs {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ (tys : List Ty) (vs passed : List Val), embed.okVals vs = true →
      small.passArgs tys vs = some passed →
      big.passArgs tys (vs.map embed.val) = some (passed.map embed.val)
  | [], [], _, _, h => by cases h; rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | ty :: tys, v :: vs, passed, ok, h => by
    simp only [okVals, Bool.and_eq_true] at ok
    simp only [State.passArgs] at h
    cases one : small.passArg ty v with
    | none => simp [one] at h
    | some here =>
      cases rest : small.passArgs tys vs with
      | none => simp [one, rest] at h
      | some later =>
        simp only [one, rest, Option.some.injEq] at h; subst h
        simp only [List.map_cons, State.passArgs, holds.passArg ok.1 one,
          Holds.passArgs holds tys vs later ok.2 rest]

theorem fine_mapM {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} :
    ∀ {as : List Atom} {vs : List Val}, as.mapM (Atom.eval width st.cells) = some vs →
      embed.okVals vs = true
  | [], vs, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, found, rest, more, rfl⟩ := h
    simp only [okVals, fine_atom fine found, fine_mapM fine more, Bool.and_self]

theorem okVal_slice {embed : Embed} {array : Path} (h : embed.whole array = false) (start len : Nat) :
    embed.okVal (.slice array start len) = true := by
  simp only [okVal]
  split <;> simp_all [whole]

theorem val_slice {embed : Embed} {array : Path} (h : embed.whole array = false) (start len : Nat) :
    embed.val (.slice array start len) = .slice (embed.path array) start len := by
  simp [val, offset_of_whole h]

theorem okVal_subslice {embed : Embed} {array : Path} {start len l u : Nat}
    (ok : embed.okVal (.slice array start len) = true) (lu : l ≤ u) (un : u ≤ len) :
    embed.okVal (.slice array (start + l) (u - l)) = true := by
  simp only [okVal] at ok ⊢
  split <;> simp_all <;> omega

/-! ## Runs -/

/-- Whether a signal's value names the window's cell only through its elements. -/
def okSignal (embed : Embed) : Signal → Bool
  | .normal v | .ret v => embed.okVal v
  | .brk | .cont => true

/-- What a run of a term in scope of `k` variables needs in the frame's state `small` and the
caller's store `big`. This is a `Prop`. -/
structure Fits (embed : Embed) (k : Nat) (small big : State) : Prop where
  /-- the caller's store holds the frame -/
  holds : embed.Holds small big
  /-- no value names the window's cell as a whole -/
  fine : embed.Fine small
  /-- the window's cell lies below the term's variables -/
  room : embed.Room k small

/-- How the outcome `out'` of a run in the caller's store follows the outcome `out` of the run in
the frame. This is a `Prop`. -/
structure Ran (embed : Embed) (out out' : Core.Outcome) : Prop where
  /-- the signal, its value moved -/
  signal : out'.signal = embed.signal out.signal
  /-- the caller's store holds the frame -/
  holds : embed.Holds out.state out'.state
  /-- no value names the window's cell as a whole -/
  fine : embed.Fine out.state
  /-- nor does the signal's value -/
  ok : embed.okSignal out.signal = true

theorem Room.grow {embed : Embed} {k j : Nat} {st st' : State} (room : embed.Room k st)
    (len : st'.cells.length = st.cells.length + j) : embed.Room (k + j) st' :=
  fun w hw => by have := room w hw; omega

theorem Room.le {embed : Embed} {k j : Nat} {st : State} (room : embed.Room k st) (le : j ≤ k) :
    embed.Room j st :=
  fun w hw => by have := room w hw; omega

theorem Fits.tick {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big) :
    embed.Fits k small.tick big.tick :=
  ⟨fits.holds.tick, fits.fine, fits.room⟩

theorem Fits.push {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big)
    {v : Val} (ok : embed.okVal v = true) :
    embed.Fits (k + 1) (small.push v) (big.push (embed.val v)) :=
  ⟨fits.holds.push (fits.room.le (Nat.zero_le k)) v, fits.fine.push ok, fits.room.grow rfl⟩

/-- A run that ends as it started, and its outcome. -/
theorem Ran.fits {embed : Embed} {k : Nat} {small : State} {out out' : Core.Outcome}
    (ran : embed.Ran out out') (room : embed.Room k small)
    (len : out.state.cells.length = small.cells.length) : embed.Fits k out.state out'.state :=
  ⟨ran.holds, ran.fine, room.grow (j := 0) len⟩

theorem Ran.pop {embed : Embed} {small : State} {v : Val} {out out' : Core.Outcome}
    (ran : embed.Ran out out') (room : embed.Room 0 small)
    (len : out.state.cells.length = (small.push v).cells.length) : embed.Ran out.pop out'.pop := by
  have nonempty : out.state.cells ≠ [] := by
    intro empty; simp [empty, State.push] at len
  exact ⟨ran.signal, ran.holds.pop (room.grow (j := 1) len) nonempty, ran.fine.pop, ran.ok⟩

theorem ran_value {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big)
    {v : Val} (ok : embed.okVal v = true) :
    embed.Ran (Outcome.value v small.tick) (Outcome.value (embed.val v) big.tick) :=
  ⟨rfl, fits.holds.tick, fits.fine, ok⟩


end Embed

/-! ## Runs -/

/-- What a run needs of its callees and calls, for the symbols `syms` its term calls and the
visits `run` of its run: the callees give back no reference when passed none, and each call
passes values without references. This is proof-only evidence. -/
structure Movable (ctx : Ctx) (syms : List String) (run : List Visit) : Prop where
  /-- the callees give back no reference when passed none -/
  refFree : ∀ sym ∈ syms, RefFree (ctx.env sym)
  /-- each call of the run passes values without references -/
  args : ∀ visit ∈ run, passesArgs ctx.width visit

/-- Iterating loop bodies that run the same way in the caller's store does too. -/
theorem iterate_embed {embed : Embed} {k : Nat} {body : Nat → State → Option Core.Outcome}
    {visitBody : Nat → State → List Visit} {good : Visit → Prop}
    (step : ∀ i small big out, (∀ visit ∈ visitBody i small, good visit) →
      embed.Fits k small big → body i small = some out →
        ∃ out', body i big = some out' ∧ embed.Ran out out' ∧
          out.state.cells.length = small.cells.length) :
    ∀ (count counter : Nat) (small big : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody body count counter small, good visit) →
      embed.Fits k small big → Exp.iterate body count counter small = some out →
        ∃ out', Exp.iterate body count counter big = some out' ∧ embed.Ran out out'
  | 0, _, small, big, out, _, fits, h => by
    cases h; exact ⟨_, rfl, ⟨rfl, fits.holds, fits.fine, rfl⟩⟩
  | count + 1, counter, small, big, out, goodAll, fits, h => by
    simp only [visitIterate, List.mem_append] at goodAll
    simp only [Exp.iterate] at h ⊢
    cases found : body counter small with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', found', ran, len⟩ :=
        step _ _ _ _ (fun visit member => goodAll visit (.inl member)) fits found
      rw [found']
      have fits' := ran.fits fits.room len
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      have same := ran.signal; simp only at same; subst same
      cases signal with
      | normal v =>
        exact iterate_embed step count (counter + 1) s s' out
          (fun visit member => goodAll visit (.inr (by rw [found]; exact member))) fits' h
      | cont =>
        exact iterate_embed step count (counter + 1) s s' out
          (fun visit member => goodAll visit (.inr (by rw [found]; exact member))) fits' h
      | brk => cases h; exact ⟨_, rfl, ⟨rfl, ran.holds, ran.fine, rfl⟩⟩
      | ret v => cases h; exact ⟨_, rfl, ran⟩

open Embed in
mutual
/-- **A run in the caller's store.** A term in scope of `k` variables that runs from a state of
the frame to an outcome, whose callees give back no reference when passed none and whose calls
pass values without references, runs from any state of the caller's store that holds the frame,
with the window's cell below the term's variables and no value naming that cell as a whole, to an
outcome that holds the frame's outcome. The proof follows the term: each node reads and writes
the moved paths, the window's elements in the caller's array, and a call passes and gets back the
same values, which hold no reference. -/
theorem eval_embed (ctx : Ctx) (embed : Embed) :
    ∀ (e : Exp) (k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx e.callees (visits ctx e small) → inScope k e = true →
      embed.Fits k small big → e.eval ctx small = some out →
        ∃ out', e.eval ctx big = some out' ∧ embed.Ran out out'
  | .atom _, k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, found, rfl⟩ := h
    exact ⟨_, ⟨_, fits.holds.atom fits.room scope found, rfl⟩,
      ran_value fits (fine_atom fits.fine found)⟩
  | .ctor .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, found, rfl⟩ := h
    exact ⟨_, ⟨_, fits.holds.atom fits.room scope found, rfl⟩,
      ran_value fits (v := .enum _ v) (by simpa [okVal] using fine_atom fits.fine found)⟩
  | .ret _, k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, found, rfl⟩ := h
    exact ⟨_, ⟨_, fits.holds.atom fits.room scope found, rfl⟩,
      ⟨rfl, fits.holds.tick, fits.fine, fine_atom fits.fine found⟩⟩
  | .brk, k, small, big, out, _, _, fits, h | .cont, k, small, big, out, _, _, fits, h => by
    cases h; exact ⟨_, rfl, ⟨rfl, fits.holds.tick, fits.fine, rfl⟩⟩
  | .bin .., k, small, big, out, _, scope, fits, h
  | .checked .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i first second
    rw [fits.holds.scalar fits.room scope.1 first, fits.holds.scalar fits.room scope.2 second]
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    have free : refFree v = true := by
      first
        | exact refFree_of_apply.1 _ _ _ _ _ found
        | exact refFree_of_apply.2.1 _ _ _ _ _ found
    rw [found, Option.map_some]
    have ran := ran_value fits (okVal_free embed v free)
    rw [val_free embed v free] at ran
    exact ⟨_, rfl, ran⟩
  | .un .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rw [fits.holds.scalar fits.room scope ‹_›]
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    have free : refFree v = true := refFree_of_apply.2.2 _ _ _ _ found
    rw [found, Option.map_some]
    have ran := ran_value fits (okVal_free embed v free)
    rw [val_free embed v free] at ran
    exact ⟨_, rfl, ran⟩
  | .read _, k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i path resolved
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope resolved
    rw [resolved']; dsimp only
    obtain ⟨v, got, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fits.holds.get got notWhole]
    exact ⟨_, rfl, ran_value fits (fine_get fits.fine got)⟩
  | .borrow .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval] at h ⊢
    obtain ⟨path, resolved, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope resolved
    rw [resolved']
    exact ⟨_, rfl, ran_value fits (v := .ref path) (by simp [okVal, notWhole])⟩
  | .borrow2 .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i pp qp rp rq
    obtain ⟨rp', np⟩ := fits.holds.resolve fits.room fits.fine scope.1 rp
    obtain ⟨rq', nq⟩ := fits.holds.resolve fits.room fits.fine scope.2 rq
    rw [rp', rq']; dsimp only
    split at h <;> cases h
    rename_i apart
    rw [ite_eq_left (fits.holds.disjoint np nq apart)]
    exact ⟨_, rfl, ran_value fits (v := .agg [.ref pp, .ref qp])
      (by simp [okVal, okVals, np, nq])⟩
  | .slice .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i path l u resolved lOk uOk
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope.1.1 resolved
    rw [resolved', fits.holds.scalar fits.room scope.1.2 lOk,
      fits.holds.scalar fits.room scope.2 uOk]
    dsimp only
    split at h <;> try cases h
    · rename_i elems got
      rw [fits.holds.get got notWhole]
      simp only [val, vals_eq, List.length_map]
      split at h <;> cases h
      rw [ite_eq_left ‹_›]
      have ran := ran_value fits (okVal_slice notWhole l (u - l))
      rw [val_slice notWhole] at ran
      exact ⟨_, rfl, ran⟩
    · rename_i array start len got
      rw [fits.holds.get got notWhole]
      simp only [val]
      split at h <;> cases h
      rename_i bounds
      rw [ite_eq_left bounds]
      have ran := ran_value fits
        (okVal_subslice (fine_get fits.fine got) bounds.1 bounds.2)
      simp only [val, ← Nat.add_assoc] at ran
      exact ⟨_, rfl, ran⟩
  | .len _, k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i path resolved
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope resolved
    rw [resolved']; dsimp only
    split at h <;> try cases h
    · rename_i array start len got
      rw [fits.holds.get got notWhole]
      exact ⟨_, rfl, ran_value fits rfl⟩
    · rename_i elems got
      rw [fits.holds.get got notWhole]
      simp only [val, vals_eq, List.length_map]
      exact ⟨_, rfl, ran_value fits rfl⟩
  | .mk .., k, small, big, out, _, scope, fits, h => by
    simp only [inScope] at scope
    simp only [Exp.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨vs, found, rfl⟩ := h
    have ran := ran_value fits (v := .agg vs) (by simpa [okVal] using fine_mapM fits.fine found)
    simp only [val, vals_eq] at ran
    exact ⟨_, ⟨_, fits.holds.mapM fits.room scope found, rfl⟩, ran⟩
  | .call callee sig args, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    -- the call passes and gets back values without references, which do not move
    have passes : passesArgs ctx.width ⟨.call callee sig args, small⟩ := good _ (by simp [visits])
    simp only [passesArgs, ArgsPassed] at passes
    simp only [inScope] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i vals found
    split at h <;> try cases h
    rename_i passed passedFound
    split at h <;> try cases h
    rename_i r called
    have free := (passes vals found).2.2 passed passedFound
    have back : refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true := by
      cases callee with
      | fn sym => exact refFree' sym (by simp [Exp.callees]) passed small.world r free called
      | externC _ | syscall _ =>
        exact Borrow.NoAlias.callExtern_refFree (by simpa only [Ctx.call] using called)
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    have okArgs := fine_mapM fits.fine found
    obtain ⟨big', written', holds', fine'⟩ := Holds.writeBack sig.params vals r.finals small big
      st' fits.holds fits.fine okArgs
      ((okVals_iff embed _).mpr fun v member => okVal_free embed v (back.2 v member)) written
    rw [fits.holds.mapM fits.room scope found]; dsimp only
    rw [fits.holds.passArgs sig.params vals passed okArgs passedFound, vals_free' free]
    dsimp only
    rw [fits.holds.world, called]; dsimp only
    rw [← vals_free' (embed := embed) back.2, written']
    refine ⟨_, rfl, ⟨by simp [Outcome.value, signal, val_free embed _ back.1],
      ⟨holds'.cells, rfl, by simp [Outcome.value, fits.holds.steps]⟩, fine', okVal_free embed _ back.1⟩⟩
  | .letIn ty bound body, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    cases found : bound.eval ctx small.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', found', ran⟩ := eval_embed ctx embed bound k _ _ _
        ⟨fun sym member => refFree' sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ scope.1 fits.tick found
      rw [found']
      have fits' := ran.fits fits.tick.room (Exp.eval_length ctx bound _ _ found)
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      have same := ran.signal; simp only at same; subst same
      cases signal with
      | normal v =>
        obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨o2', ran2', r⟩ := eval_embed ctx embed body (k + 1) _ _ _
          ⟨fun sym member => refFree' sym (.inr member),
            fun visit member => good visit (.inr (by rw [found]; exact member))⟩ scope.2
          (fits'.push ran.ok) ran2
        simp only [Embed.signal]
        rw [ran2']
        exact ⟨_, rfl, r.pop (fits'.room.le (Nat.zero_le k)) (Exp.eval_length ctx body _ _ ran2)⟩
      | brk | cont | ret _ => cases h; exact ⟨_, rfl, ran⟩
  | .assign p rhs, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    cases found : rhs.eval ctx small.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', found', ran⟩ := eval_embed ctx embed rhs k _ _ _
        ⟨refFree', fun visit member => good visit (.inr member)⟩ scope.2 fits.tick found
      rw [found']
      have fits' := ran.fits fits.tick.room (Exp.eval_length ctx rhs _ _ found)
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      have same := ran.signal; simp only at same; subst same
      cases signal with
      | normal v =>
        simp only [Embed.signal] at h ⊢
        split at h <;> try cases h
        rename_i path resolved
        obtain ⟨resolved', notWhole⟩ := fits'.holds.resolve fits'.room fits'.fine scope.1 resolved
        rw [resolved']; dsimp only
        obtain ⟨s2, written, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨b2, written', holds2⟩ := fits'.holds.set written notWhole
        rw [written']
        exact ⟨_, rfl, ⟨rfl, holds2, fits'.fine.set ran.ok written, rfl⟩⟩
      | brk | cont | ret _ => cases h; exact ⟨_, rfl, ran⟩
  | .seq first second, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons, List.mem_append] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    cases found : first.eval ctx small.tick with
    | none => rw [found] at h; cases h
    | some o =>
      rw [found] at h
      obtain ⟨o', found', ran⟩ := eval_embed ctx embed first k _ _ _
        ⟨fun sym member => refFree' sym (.inl member),
          fun visit member => good visit (.inl (.inr member))⟩ scope.1 fits.tick found
      rw [found']
      have fits' := ran.fits fits.tick.room (Exp.eval_length ctx first _ _ found)
      obtain ⟨signal, s⟩ := o
      obtain ⟨signal', s'⟩ := o'
      have same := ran.signal; simp only at same; subst same
      cases signal with
      | normal v =>
        exact eval_embed ctx embed second k _ _ _ ⟨fun sym member => refFree' sym (.inr member),
          fun visit member => good visit (.inr (by rw [found]; exact member))⟩ scope.2 fits' h
      | brk | cont | ret _ => cases h; exact ⟨_, rfl, ran⟩
  | .ite cond a b, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h
    · rename_i isTrue
      rw [fits.holds.scalar fits.room scope.1.1 isTrue]
      exact eval_embed ctx embed a k _ _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (.inr (by rw [isTrue]; exact member))⟩ scope.1.2
        fits.tick h
    · rename_i isFalse
      rw [fits.holds.scalar fits.room scope.1.1 isFalse]
      exact eval_embed ctx embed b k _ _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (.inr (by rw [isFalse]; exact member))⟩ scope.2
        fits.tick h
    · cases h
  | .matchEnum scrut arms, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i path resolved
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope.1 resolved
    rw [resolved']; dsimp only
    split at h <;> try cases h
    rename_i tag payload got
    rw [fits.holds.get got notWhole]; simp only [val]
    obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    have okP : embed.okVal payload = true := by simpa [okVal] using fine_get fits.fine got
    obtain ⟨o', ran', r⟩ := evalArm_embed ctx embed arms tag (k + 1) _ _ _
      ⟨refFree', fun visit member => good visit (.inr (by
        rw [resolved]; simp only [got]; exact member))⟩ scope.2 (fits.tick.push okP) ran
    rw [ran']
    exact ⟨_, rfl, r.pop (fits.tick.room.le (Nat.zero_le k))
      (ExpList.evalArm_length ctx arms _ _ _ ran)⟩
  | .switch scrut cases arms dflt, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees, List.mem_append] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i n found
    rw [fits.holds.nat fits.room scope.1.1 found]; dsimp only
    split at h
    · rename_i i picked
      exact evalArm_embed ctx embed arms i k _ _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (.inr (by rw [found]; simp only [picked]; exact member))⟩
        scope.1.2 fits.tick h
    · rename_i none'
      exact eval_embed ctx embed dflt k _ _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (.inr (by rw [found]; simp only [none']; exact member))⟩
        scope.2 fits.tick h
  | .loop ty lo hi limit body, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [Exp.callees] at refFree'
    simp only [visits, List.mem_cons] at good
    simp only [inScope, Bool.and_eq_true] at scope
    simp only [Exp.eval] at h ⊢
    split at h <;> try cases h
    rename_i l u lOk uOk
    rw [fits.holds.scalar fits.room scope.1.1 lOk, fits.holds.scalar fits.room scope.1.2 uOk]
    dsimp only
    split at h <;> try cases h
    rename_i bounded
    rw [ite_eq_left bounded]
    refine iterate_embed (good := passesArgs ctx.width) (fun i s b o goodBody fitsI ran => ?_)
      _ _ _ _ _ (fun visit member => good visit (.inr (by
        rw [lOk, uOk]; simp only [bounded, ↓reduceIte]; exact member))) fits.tick h
    obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨o2', ran2', r⟩ := eval_embed ctx embed body (k + 1) _ _ _ ⟨refFree', goodBody⟩
      scope.2 (fitsI.push (v := .scalar ty i) rfl) ran2
    have len := Exp.eval_length ctx body _ _ ran2
    simp only [val] at ran2'
    refine ⟨_, by rw [ran2']; rfl, r.pop (fitsI.room.le (Nat.zero_le k)) len, ?_⟩
    simp only [Outcome.pop, State.pop, List.length_tail, len, State.push, List.length_cons]
    omega

/-- Arms run the same way in the caller's store, as `eval_embed` says of a term. -/
theorem evalArm_embed (ctx : Ctx) (embed : Embed) :
    ∀ (arms : ExpList) (i k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx arms.callees (visitArm ctx arms i small) → inScopeArms k arms = true →
      embed.Fits k small big → arms.evalArm ctx i small = some out →
        ∃ out', arms.evalArm ctx i big = some out' ∧ embed.Ran out out'
  | .nil, _, _, _, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, i, k, small, big, out, ⟨refFree', good⟩, scope, fits, h => by
    simp only [ExpList.callees, List.mem_append] at refFree'
    simp only [inScopeArms, Bool.and_eq_true] at scope
    cases i with
    | zero =>
      exact eval_embed ctx embed arm k _ _ _ ⟨fun sym member => refFree' sym (.inl member),
        fun visit member => good visit (by simp only [visitArm]; exact member)⟩ scope.1 fits h
    | succ i =>
      exact evalArm_embed ctx embed rest i k _ _ _ ⟨fun sym member => refFree' sym (.inr member),
        fun visit member => good visit (by simp only [visitArm]; exact member)⟩ scope.2 fits h
end

end Millipede.Inline

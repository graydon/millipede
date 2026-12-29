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

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree pointsBelow allPointBelow Visit visits visitArm visitIterate
  refFree_of_apply)

/-! ## Values and cells -/

/-- Replacing a part of a value at a path in two parts replaces the second part inside the
first. -/
private theorem Val.set_append :
    ∀ (v : Val) (a b : List Nat) (x : Val),
      v.set (a ++ b) x = (v.get a).bind fun u => (u.set b x).bind fun u' => v.set a u'
  | v, [], b, x => by
    simp only [List.nil_append, Val.get, Option.bind_some]; cases v.set b x <;> rfl
  | v, k :: rest, b, x => by
    cases v <;> simp only [List.cons_append, Val.set, Val.get, Option.bind_none] <;> try rfl
    rename_i elems
    cases elems[k]? with
    | none => rfl
    | some elem =>
      simp only [Val.set_append elem rest b x]
      cases elem.get rest with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]; cases u.set b x <;> rfl

private theorem Val.set_cons_some {elems : List Val} {k : Nat} {rest : List Nat} {x v' : Val}
    (h : Val.set (.agg elems) (k :: rest) x = some v') :
    ∃ elem elem',
      elems[k]? = some elem ∧ elem.set rest x = some elem' ∧ v' = .agg (elems.set k elem') := by
  simp only [Val.set] at h
  cases hk : elems[k]? <;> simp only [hk, reduceCtorEq] at h
  rename_i elem
  cases hs : elem.set rest x <;> simp only [hs, Option.some.injEq, reduceCtorEq] at h
  exact ⟨elem, _, rfl, hs, h.symm⟩

/-- A part just replaced reads as its replacement. -/
private theorem Val.get_set_self :
    ∀ (v : Val) (sel : List Nat) (x v' : Val), v.set sel x = some v' → v'.get sel = some x
  | _, [], _, _, h => by cases h; rfl
  | .agg elems, k :: rest, x, v', h => by
    obtain ⟨elem, elem', found, set, rfl⟩ := Val.set_cons_some h
    simp only [Val.get, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
    exact Val.get_set_self elem rest x elem' set
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h | .ref _,
    _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by cases h

/-- Replacing a part twice is replacing it with the second value. -/
private theorem Val.set_set_self :
    ∀ (v : Val) (sel : List Nat) (x y v' : Val), v.set sel x = some v' → v'.set sel y = v.set sel y
  | _, [], _, _, _, h => by cases h; rfl
  | .agg elems, k :: rest, x, y, v', h => by
    obtain ⟨elem, elem', found, set, rfl⟩ := Val.set_cons_some h
    simp only [Val.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found,
      Val.set_set_self elem rest x y elem' set]
    cases elem.set rest y with
    | none => rfl
    | some e => simp only [List.set_set]
  | .unit, _ :: _, _, _, _, h | .scalar .., _ :: _, _, _, _, h | .enum .., _ :: _, _, _, _, h |
    .ref _, _ :: _, _, _, _, h | .slice .., _ :: _, _, _, _, h => by cases h

private theorem State.set_append {st : State} {root : Nat} {a b : List Nat} {x : Val} :
    st.set ⟨root, a ++ b⟩ x =
      (st.get ⟨root, a⟩).bind fun u => (u.set b x).bind fun u' => st.set ⟨root, a⟩ u' := by
  simp only [State.set, State.get]
  cases st.cellAt root with
  | none => rfl
  | some cell =>
    simp only [Val.set_append cell a b x]
    cases cell.get a with
    | none => rfl
    | some u =>
      simp only [Option.bind_some]; cases u.set b x <;> rfl

private theorem State.get_append {st : State} {root : Nat} {a b : List Nat} :
    st.get ⟨root, a ++ b⟩ = (st.get ⟨root, a⟩).bind (·.get b) := by
  simp only [State.get]
  cases st.cellAt root with
  | none => rfl
  | some cell => exact Val.get_append cell a b

private theorem cellAt_lt {st : State} {level : Nat} {v : Val} (h : st.cellAt level = some v) :
    level < st.cells.length := by
  simp only [State.cellAt] at h; split at h <;> first | assumption | cases h

private theorem State.cellAt_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') :
    ∃ cell cell',
      st.cellAt path.root = some cell ∧ cell.set path.sel v = some cell' ∧
        st'.cellAt path.root = some cell' ∧
        st'.cells = st.cells.set (st.cells.length - 1 - path.root) cell' ∧
        st'.world = st.world ∧ st'.steps = st.steps := by
  simp only [State.set] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h; rename_i cell
  cases set : cell.set path.sel v <;> simp only [set, Option.some.injEq, reduceCtorEq] at h
  subst h; have lt := cellAt_lt found
  exact ⟨cell, _, rfl, set, by
    simp only [State.cellAt, List.length_set, ite_eq_left lt]
    exact List.getElem?_set_self (by omega), rfl, rfl, rfl⟩

private theorem State.get_set_self {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st') :
    st'.get path = some v := by
  obtain ⟨_, cell', _, set, got, _⟩ := State.cellAt_set_self h
  simp only [State.get, got]; exact Val.get_set_self _ _ _ _ set

private theorem State.set_set_self {st st' : State} {path : Path} {v w : Val}
    (h : st.set path v = some st') : st'.set path w = st.set path w := by
  obtain ⟨cell, cell', found, set, got, cells, world, steps⟩ := State.cellAt_set_self h
  simp only [State.set, got, found, Val.set_set_self _ _ _ w _ set, cells, List.length_set]
  cases cell.set path.sel w with
  | none => rfl
  | some c =>
    obtain ⟨_, _, _⟩ := st'
    simp only at world steps
    simp only [List.set_set, world, steps]

public theorem cellAt_above {st : State} {above : List Val} {level : Nat} (lt : level < st.cells.length) :
    ({ st with cells := above ++ st.cells } : State).cellAt level = st.cellAt level := by
  simp only [State.cellAt, List.length_append, ite_eq_left lt,
    ite_eq_left (by omega : level < above.length + st.cells.length)]
  rw [List.getElem?_append_right (by omega)]; congr 1; omega

private theorem root_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get] at h
  cases found : st.cellAt path.root with
  | none => simp only [found, reduceCtorEq] at h
  | some _ => exact cellAt_lt found

private theorem cellAt_above_eq {s st : State} {above : List Val} {level : Nat}
    (cells : s.cells = above ++ st.cells) (lt : level < st.cells.length) :
    s.cellAt level = st.cellAt level := by
  rw [show s.cellAt level = ({ st with cells := above ++ st.cells } : State).cellAt level by
      simp only [State.cellAt, cells]]
  exact cellAt_above lt

/-- A path into the cells below reads the same value with more cells above them. -/
public theorem get_above {s st : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.get path = some v) : s.get path = some v := by
  simp only [State.get, cellAt_above_eq cells (root_lt h)]; exact h

/-- A path into the cells below writes them alike with more cells above them. -/
public theorem set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } := by
  obtain ⟨_, _, found, _⟩ := State.cellAt_set_self h
  have lt := cellAt_lt found
  simp only [State.set, cellAt_above_eq cells lt] at h ⊢
  split at h <;> try cases h
  split at h <;> cases h
  simp only [cells, List.length_append, Option.some.injEq, State.mk.injEq, and_true]
  rw [show above.length + st.cells.length - 1 - path.root =
      above.length + (st.cells.length - 1 - path.root) by omega, List.set_append_right _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left]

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
@[expose] public def at? (embed : Embed) (level : Nat) : Option Window :=
  embed.window.filter (·.level == level)

/-- A selector into the window's cell as one into the caller's array, its first element moved
past the run's start. -/
@[expose] public def shiftSel (start : Nat) : List Nat → List Nat
  | [] => []
  | k :: rest => (start + k) :: rest

/-- The path in the caller's store of a path of the frame. -/
@[expose] public def path (embed : Embed) (p : Path) : Path :=
  match embed.at? p.root with
  | some w => ⟨w.array.root, w.array.sel ++ shiftSel w.start p.sel⟩
  | none => ⟨p.root + embed.below.length, p.sel⟩

/-- How far a slice of the array at a path starts in the caller's array past its own start: the
run's start for the window's cell, and nothing for any other array. -/
@[expose] public def offset (embed : Embed) (p : Path) : Nat :=
  match embed.at? p.root, p.sel with
  | some w, [] => w.start
  | _, _ => 0

/-- Whether a path names the window's cell as a whole. -/
@[expose] public def whole (embed : Embed) (p : Path) : Bool :=
  (embed.at? p.root).isSome && p.sel.isEmpty

mutual
/-- The value in the caller's store, every reference and slice it holds moved. -/
@[expose] public def val (embed : Embed) : Val → Val
  | .unit => .unit
  | .scalar ty n => .scalar ty n
  | .agg elems => .agg (embed.vals elems)
  | .enum tag payload => .enum tag (embed.val payload)
  | .ref target => .ref (embed.path target)
  | .slice array start len => .slice (embed.path array) (embed.offset array + start) len
/-- The values in the caller's store. -/
@[expose] public def vals (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => embed.val v :: embed.vals vs
end

@[simp]
public theorem vals_eq (embed : Embed) : ∀ vs : List Val, embed.vals vs = vs.map embed.val
  | [] => rfl
  | v :: vs => by simp [vals, vals_eq embed vs]

/-- How a signal's value reads in the caller's store. -/
@[expose] public def signal (embed : Embed) : Signal → Signal
  | .normal v => .normal (embed.val v)
  | .ret v => .ret (embed.val v)
  | signal => signal

/-- The frame's cells in the caller's store, innermost first: each value moved, and the
window's cell `()`, since its elements are in the caller's array. -/
@[expose] public def frame (embed : Embed) : List Val → List Val
  | [] => []
  | v :: vs => (if (embed.at? vs.length).isSome then .unit else embed.val v) :: embed.frame vs

/-- The cells below the frame in the caller's store, given the frame's state: `below`, with the
window's run of elements replaced by those of the window's cell, moved. The caller's array has
room for the run unless the run is empty. This is a `Prop`. -/
@[expose] public def Low (embed : Embed) (small : State) (low : List Val) : Prop :=
  match embed.window with
  | none => low = embed.below
  | some w =>
    ∃ elems arr,
      small.cellAt w.level = some (.agg elems) ∧
        elems.length = w.len ∧
        State.get ⟨embed.below, [], 0⟩ w.array = some (.agg arr) ∧
        (w.len = 0 ∨ w.start + w.len ≤ arr.length) ∧
        State.set ⟨embed.below, [], 0⟩ w.array
            (.agg (arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len))) =
          some ⟨low, [], 0⟩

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
@[expose] public def okVal (embed : Embed) : Val → Bool
  | .unit | .scalar .. => true
  | .agg elems => embed.okVals elems
  | .enum _ payload => embed.okVal payload
  | .ref target => !embed.whole target
  | .slice array start len =>
    match embed.at? array.root, array.sel with
    | some w, [] => decide (start + len ≤ w.len)
    | _, _ => true
/-- Whether each value names the window's cell only through its elements. -/
@[expose] public def okVals (embed : Embed) : List Val → Bool
  | [] => true
  | v :: vs => embed.okVal v && embed.okVals vs
end

/-- The cells of a state name the window's cell only through its elements. This is a `Prop`. -/
@[expose] public def Fine (embed : Embed) (st : State) : Prop :=
  ∀ v ∈ st.cells, embed.okVal v = true

/-- The window's cell lies below the `k` innermost cells of a state, which are the only ones a
term in scope of `k` variables names. This is a `Prop`. -/
@[expose] public def Room (embed : Embed) (k : Nat) (st : State) : Prop :=
  ∀ w, embed.window = some w → w.level + k < st.cells.length

/-! ### Values -/

public theorem at?_eq_some {embed : Embed} {level : Nat} {w : Window} :
    embed.at? level = some w ↔ embed.window = some w ∧ w.level = level := by
  cases h : embed.window with
  | none => simp only [at?, h, Option.filter_none, reduceCtorEq, false_and]
  | some w' =>
    by_cases eq : w'.level = level <;> simp [at?, h, Option.filter, eq]
    · rintro rfl; exact eq
    · rintro rfl eq'; exact eq eq'

private theorem okVals_iff (embed : Embed) :
    ∀ vs : List Val, embed.okVals vs = true ↔ ∀ v ∈ vs, embed.okVal v = true
  | [] => by simp only [okVals, List.not_mem_nil, false_implies, implies_true]
  | v :: vs => by
    simp only [okVals, Bool.and_eq_true, okVals_iff embed vs, List.mem_cons, forall_eq_or_imp]

mutual
/-- A value without references does not move. -/
public theorem val_free (embed : Embed) : ∀ v : Val, refFree v = true → embed.val v = v
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => by simp only [val, vals_eq, Val.agg.injEq]; exact vals_free embed elems h
  | .enum tag payload, h => congrArg (Val.enum tag) (val_free embed payload h)
  | .ref _, h | .slice .., h => by cases h
/-- Values without references do not move. -/
private theorem vals_free (embed : Embed) :
    ∀ vs : List Val, allPointBelow 0 vs = true → vs.map embed.val = vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp only [List.map_cons, val_free embed v h.1, vals_free embed vs h.2]
end

public theorem vals_free' {embed : Embed} {vs : List Val} (h : ∀ v ∈ vs, refFree v = true) :
    vs.map embed.val = vs :=
  (List.map_congr_left fun v member => val_free embed v (h v member)).trans (List.map_id' vs)

mutual
/-- A value without references names no cell at all. -/
public theorem okVal_free (embed : Embed) : ∀ v : Val, refFree v = true → embed.okVal v = true
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => okVals_free embed elems h
  | .enum _ payload, h => okVal_free embed payload h
  | .ref _, h | .slice .., h => by cases h
/-- Values without references name no cell at all. -/
private theorem okVals_free (embed : Embed) :
    ∀ vs : List Val, allPointBelow 0 vs = true → embed.okVals vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp only [okVals, okVal_free embed v h.1, okVals_free embed vs h.2, Bool.and_self]
end

/-- Selecting a part of a moved value selects the moved part. -/
private theorem get_val (embed : Embed) :
    ∀ (sel : List Nat) (v : Val), (embed.val v).get sel = (v.get sel).map embed.val
  | [], _ => rfl
  | k :: rest, v => by
    cases v <;> simp only [val, vals_eq, Val.get, Option.map_none] <;> try rfl
    rename_i elems
    rw [List.getElem?_map]
    cases elems[k]? <;> simp only [Option.map_none, Option.map_some, get_val embed rest]

/-- Replacing a part of a moved value by a moved value moves the replaced value. -/
private theorem set_val (embed : Embed) :
    ∀ (sel : List Nat) (v new : Val),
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
      cases elem.set rest new <;>
        simp only [Option.map_none, Option.map_some, List.map_set, val, vals_eq]

/-- A part of a value that names the window's cell only through its elements does too. -/
private theorem okVal_get (embed : Embed) :
    ∀ (sel : List Nat) (v u : Val), embed.okVal v = true → v.get sel = some u → embed.okVal u = true
  | [], _, _, ok, h => by cases h; exact ok
  | k :: rest, .agg elems, u, ok, h => by
    simp only [Val.get] at h
    cases found : elems[k]? with
    | none => simp only [found, reduceCtorEq] at h
    | some elem =>
      rw [found] at h
      exact okVal_get embed rest elem u ((okVals_iff embed elems).mp ok _ (List.mem_of_getElem? found)) h
  | _ :: _, .unit, _, _, h | _ :: _, .scalar .., _, _, h | _ :: _, .enum .., _, _, h | _ :: _,
    .ref _, _, _, h | _ :: _, .slice .., _, _, h => by cases h

/-- Replacing a part of such a value by such a value gives such a value. -/
private theorem okVal_set (embed : Embed) :
    ∀ (sel : List Nat) (v new u : Val),
      embed.okVal v = true → embed.okVal new = true → v.set sel new = some u → embed.okVal u = true
  | [], _, _, _, _, okNew, h => by cases h; exact okNew
  | k :: rest, .agg elems, new, u, ok, okNew, h => by
    have all := (okVals_iff embed elems).mp ok
    obtain ⟨elem, elem', found, set, rfl⟩ := Val.set_cons_some h
    have okElem := okVal_set embed rest elem new elem' (all _ (List.mem_of_getElem? found)) okNew set
    exact (okVals_iff embed _).mpr fun x m => (List.mem_or_eq_of_mem_set m).elim (all x) (· ▸ okElem)
  | _ :: _, .unit, _, _, _, _, h | _ :: _, .scalar .., _, _, _, _, h | _ :: _, .enum .., _, _, _, _,
    h | _ :: _, .ref _, _, _, _, _, h | _ :: _, .slice .., _, _, _, _, h => by cases h

/-! ### The frame's cells -/

@[simp]
public theorem frame_length (embed : Embed) : ∀ cells : List Val, (embed.frame cells).length = cells.length
  | [] => rfl
  | _ :: vs => congrArg Nat.succ (frame_length embed vs)

/-- The cell at index `idx` of the frame in the caller's store. -/
public theorem frame_getElem (embed : Embed) :
    ∀ (cells : List Val) (idx : Nat) (v : Val),
      cells[idx]? = some v →
        (embed.frame cells)[idx]? =
          some (if (embed.at? (cells.length - 1 - idx)).isSome then .unit else embed.val v)
  | [], _, _, h => by cases h
  | _ :: vs, 0, v, h => by cases h; rfl
  | _ :: vs, idx + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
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
  | _ :: vs, 0, _, _ => rfl
  | u :: vs, idx + 1, v, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [List.set_cons_succ, frame, List.length_set, frame_set embed vs idx v h,
      List.length_cons, show vs.length + 1 - 1 - (idx + 1) = vs.length - 1 - idx by omega]

/-! ### States -/

public theorem Low.length {embed : Embed} {small : State} {low : List Val} (h : embed.Low small low) :
    low.length = embed.below.length := by
  cases hw : embed.window with
  | none => simp only [Low, hw] at h; rw [h]
  | some w => simp only [Low, hw] at h; obtain ⟨_, _, _, _, _, _, set⟩ := h; simpa using State.set_length set

/-- `Low` reads only the window's cell. -/
public theorem Low.congr {embed : Embed} {small small' : State} {low : List Val} (h : embed.Low small low)
    (same : ∀ w, embed.window = some w → small'.cellAt w.level = small.cellAt w.level) :
    embed.Low small' low := by
  cases hw : embed.window with
  | none => simpa [Low, hw] using h
  | some w => simp only [Low, hw] at h ⊢; rw [same w hw]; exact h

/-- The caller's array lies in the cells below the frame. -/
private theorem Low.array_lt {embed : Embed} {small : State} {low : List Val} {w : Window}
    (h : embed.Low small low) (hw : embed.window = some w) : w.array.root < embed.below.length := by
  simp only [Low, hw] at h; obtain ⟨_, _, _, _, got, _⟩ := h; exact root_lt got

public theorem at?_none_of_lt {embed : Embed} {level : Nat}
    (lt : ∀ w, embed.window = some w → w.level < level) : embed.at? level = none := by
  cases h : embed.at? level with
  | none => rfl
  | some w => obtain ⟨hw, eq⟩ := at?_eq_some.mp h; have := lt w hw; omega

/-- A variable in scope names no window's cell. -/
public theorem at?_var {embed : Embed} {k idx : Nat} {small : State} (room : embed.Room k small)
    (lt : idx < k) : embed.at? (small.cells.length - 1 - idx) = none :=
  at?_none_of_lt fun w hw => by have := room w hw; omega

public theorem Holds.cellAt {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {level : Nat} (free : embed.at? level = none) :
    big.cellAt (level + embed.below.length) = (small.cellAt level).map embed.val := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells; have lowLen := lowOk.length
  simp only [State.cellAt, cells, List.length_append, frame_length, lowLen]
  by_cases lt : level < small.cells.length
  · rw [ite_eq_left (by omega), ite_eq_left lt, List.getElem?_append_left (by simp; omega),
      show small.cells.length + embed.below.length - 1 - (level + embed.below.length) =
        small.cells.length - 1 - level by omega]
    have hv := List.getElem?_eq_getElem (l := small.cells) (i := small.cells.length - 1 - level) (by omega)
    rw [frame_getElem embed _ _ _ hv, hv,
      show small.cells.length - 1 - (small.cells.length - 1 - level) = level by omega, free]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right lt]; rfl

public theorem Holds.tick {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    embed.Holds small.tick big.tick :=
  ⟨holds.cells, holds.world, by simp [State.tick, holds.steps]⟩

public theorem Holds.push {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 0 small) (v : Val) :
    embed.Holds (small.push v) (big.push (embed.val v)) := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  have free : embed.at? small.cells.length = none :=
    at?_none_of_lt fun w hw => by have := room w hw; omega
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.push, cells, frame, free, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
  · rw [Borrow.NoAlias.cellAt_push, ite_eq_right (by have := room w hw; omega)]

public theorem Holds.pop {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 1 small) (nonempty : small.cells ≠ []) : embed.Holds small.pop big.pop := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  obtain ⟨v, rest, hs⟩ := List.exists_cons_of_ne_nil nonempty
  have back : small = small.pop.push v := by
    obtain ⟨c, w, s⟩ := small; simp only at hs; simp only [hs, State.pop, State.push, List.tail_cons]
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.pop, cells, hs, frame, List.cons_append, List.tail_cons]
  · have := room w hw
    rw [back, Borrow.NoAlias.cellAt_push,
      ite_eq_right (by simp only [State.pop, hs, List.tail_cons, List.length_cons] at this ⊢; omega)]
    simp only [State.pop, State.push, hs, List.tail_cons]

public theorem Holds.atom {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {v : Val} (h : a.eval width small.cells = some v) :
    a.eval width big.cells = some (embed.val v) := by
  obtain ⟨low, cells, _⟩ := holds.cells
  cases a with
  | var idx =>
    simp only [inScopeAtom, decide_eq_true_eq] at scope; simp only [Atom.eval] at h ⊢
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [cells, List.getElem?_append_left (by simp only [frame_length]; omega), frame_getElem embed _ _ _ h]
    simp only [at?_var room scope, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | lit ty value =>
    simp only [Atom.eval] at h ⊢; split at h <;> cases h; simp only [ite_eq_left ‹_›]; rfl
  | unit => cases h; rfl

public theorem Holds.scalar {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {ty : Scalar} {n : Nat} (h : a.evalScalar width small.cells ty = some n) :
    a.evalScalar width big.cells ty = some n := by
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [holds.atom room scope ‹_›]; simp only [val]; exact h

private theorem Holds.nat {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) {width : Width} {a : Atom} (scope : inScopeAtom k a = true)
    {n : Nat} (h : a.evalNat width small.cells = some n) : a.evalNat width big.cells = some n := by
  simp only [Atom.evalNat] at h ⊢
  split at h <;> cases h
  rw [holds.atom room scope ‹_›]; rfl

public theorem Holds.mapM {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) {width : Width} :
    ∀ {as : List Atom} {vs : List Val},
      as.all (inScopeAtom k) = true →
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

private theorem fine_cellAt {embed : Embed} {st : State} (fine : embed.Fine st) {level : Nat} {v : Val}
    (h : st.cellAt level = some v) : embed.okVal v = true := by
  simp only [State.cellAt] at h; split at h; exact fine v (List.mem_of_getElem? h); cases h

private theorem fine_get {embed : Embed} {st : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (h : st.get p = some v) : embed.okVal v = true := by
  simp only [State.get] at h; split at h; exact okVal_get embed _ _ _ (fine_cellAt fine ‹_›) h; cases h

private theorem fine_atom {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} {a : Atom}
    {v : Val} (h : a.eval width st.cells = some v) : embed.okVal v = true := by
  cases a with
  | var idx => exact fine v (List.mem_of_getElem? h)
  | lit ty value => simp only [Atom.eval] at h; split at h <;> cases h; rfl
  | unit => cases h; rfl

public theorem Fine.push {embed : Embed} {st : State} (fine : embed.Fine st) {v : Val}
    (ok : embed.okVal v = true) : embed.Fine (st.push v) := by
  intro x member; simp only [State.push, List.mem_cons] at member
  rcases member with rfl | member; exact ok; exact fine x member

public theorem Fine.pop {embed : Embed} {st : State} (fine : embed.Fine st) : embed.Fine st.pop :=
  fun x member => fine x (List.mem_of_mem_tail member)

public theorem Fine.set {embed : Embed} {st st' : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (ok : embed.okVal v = true) (h : st.set p v = some st') : embed.Fine st' := by
  obtain ⟨cell, cell', found, set, _, cells, _⟩ := State.cellAt_set_self h
  intro x member
  rw [cells] at member
  rcases List.mem_or_eq_of_mem_set member with member | rfl
  · exact fine x member
  · exact okVal_set embed _ _ _ _ (fine_cellAt fine found) ok set

/-! ### Paths -/

private theorem path_index (embed : Embed) (a : Path) (n : Nat) :
    embed.path ⟨a.root, a.sel ++ [n]⟩ =
      ⟨(embed.path a).root, (embed.path a).sel ++ [embed.offset a + n]⟩ := by
  simp only [path, offset]
  cases embed.at? a.root with
  | none => simp
  | some w => cases a.sel <;> simp [shiftSel]

private theorem offset_of_whole {embed : Embed} {p : Path} (h : embed.whole p = false) :
    embed.offset p = 0 := by
  unfold offset; split <;> simp_all [whole]

private theorem path_field {embed : Embed} {p : Path} (h : embed.whole p = false) (k : Nat) :
    embed.path ⟨p.root, p.sel ++ [k]⟩ = ⟨(embed.path p).root, (embed.path p).sel ++ [k]⟩ := by
  rw [path_index, offset_of_whole h, Nat.zero_add]

private theorem whole_extend (embed : Embed) (p : Path) (k : Nat) :
    embed.whole ⟨p.root, p.sel ++ [k]⟩ = false := by simp [whole]

/-! ### The window's elements -/

/-- A path that reads a part of a value can write it with any value. -/
private theorem _root_.Millipede.Inline.Val.set_of_get :
    ∀ (v : Val) (sel : List Nat) (u x : Val), v.get sel = some u → ∃ v', v.set sel x = some v'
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

private theorem _root_.Millipede.Inline.State.set_of_get {st : State} {p : Path} {u : Val}
    (h : st.get p = some u) (x : Val) :
    ∃ st', st.set p x = some st' ∧ st'.world = st.world ∧ st'.steps = st.steps := by
  simp only [State.get] at h
  cases found : st.cellAt p.root with
  | none => simp [found] at h
  | some cell =>
    simp only [found] at h
    obtain ⟨c', set⟩ := Val.set_of_get cell p.sel u x h
    exact ⟨{ st with cells := st.cells.set (st.cells.length - 1 - p.root) c' },
      by simp [State.set, found, set], rfl, rfl⟩

public theorem getElem?_run {α : Type} {arr mid tail : List α} {s k : Nat} (fits : s ≤ arr.length)
    (lt : k < mid.length) : (arr.take s ++ mid ++ tail)[s + k]? = mid[k]? := by
  have short : (arr.take s).length = s := by simp; omega
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), short, Nat.add_sub_cancel_left]

private theorem set_run {α : Type} {arr mid tail : List α} {s k : Nat} {x : α} (fits : s ≤ arr.length)
    (lt : k < mid.length) :
    (arr.take s ++ mid ++ tail).set (s + k) x = arr.take s ++ mid.set k x ++ tail := by
  have short : (arr.take s).length = s := by simp; omega
  rw [List.set_append_left _ _ (by simp only [List.length_append]; omega),
    List.set_append_right _ _ (by omega), short, Nat.add_sub_cancel_left]

private theorem State.cellAt_set_ne {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st')
    {level : Nat} (ne : level ≠ path.root) : st'.cellAt level = st.cellAt level := by
  obtain ⟨_, _, found, _, _, cells, _⟩ := State.cellAt_set_self h
  have lt := cellAt_lt found
  simp only [State.cellAt, cells, List.length_set]
  split
  · rw [List.getElem?_set_ne (by omega)]
  · rfl

/-- Writing the window's cell leaves the frame in the caller's store as it was. -/
private theorem frame_set_window (embed : Embed) (cells : List Val) (idx : Nat) (v : Val)
    (lt : idx < cells.length) (atw : (embed.at? (cells.length - 1 - idx)).isSome = true) :
    embed.frame (cells.set idx v) = embed.frame cells := by
  rw [frame_set embed cells idx v lt, ite_eq_left atw]
  have got := frame_getElem embed cells idx _ (List.getElem?_eq_getElem lt)
  rw [ite_eq_left atw] at got
  apply List.ext_getElem?; intro i
  rw [List.getElem?_set]; split <;> simp_all

private theorem Holds.getWindow {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {w : Window} (hw : embed.window = some w) {k : Nat} {rest : List Nat} {v : Val}
    (h : small.get ⟨w.level, k :: rest⟩ = some v) :
    big.get (embed.path ⟨w.level, k :: rest⟩) = some (embed.val v) := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells; simp only [Low, hw] at lowOk
  obtain ⟨elems, arr, cell, _, _, fits, set⟩ := lowOk
  simp only [State.get, cell, Val.get] at h
  cases found : elems[k]? <;> simp only [found, reduceCtorEq] at h
  have klt := (List.getElem?_eq_some_iff.mp found).1
  have sle : w.start ≤ arr.length := by rcases fits with z | le <;> omega
  have atw : embed.at? w.level = some w := at?_eq_some.mpr ⟨hw, rfl⟩
  simp only [path, atw, shiftSel]
  refine get_above (st := ⟨low, [], 0⟩) (above := embed.frame small.cells) cells ?_
  rw [State.get_append, State.get_set_self set]; simp only [Option.bind_some, Val.get]
  rw [getElem?_run (mid := elems.map embed.val) sle (by simpa only [List.length_map] using klt)]
  simp only [List.getElem?_map, found, Option.map_some, get_val, h]

private theorem Holds.replaceWindow {embed : Embed} {small big small' : State}
    (holds : embed.Holds small big) {w : Window} (hw : embed.window = some w) {elems arr : List Val}
    (elems' : List Val) (cell : small.cellAt w.level = some (.agg elems))
    (got : (⟨embed.below, [], 0⟩ : State).get w.array = some (.agg arr))
    (fits : w.len = 0 ∨ w.start + w.len ≤ arr.length)
    (got' : small'.cellAt w.level = some (.agg elems')) (len' : elems'.length = w.len)
    (cells' : small'.cells = small.cells.set (small.cells.length - 1 - w.level) (.agg elems'))
    (world' : small'.world = small.world) (steps' : small'.steps = small.steps) :
    ∃ low'',
      (⟨embed.below, [], 0⟩ : State).set w.array
            (.agg (arr.take w.start ++ elems'.map embed.val ++ arr.drop (w.start + w.len))) =
          some ⟨low'', [], 0⟩ ∧
        embed.Holds small' { big with cells := embed.frame small.cells ++ low'' } := by
  obtain ⟨⟨low'', world'', steps''⟩, set'', hw'', hs''⟩ :=
    State.set_of_get got (.agg (arr.take w.start ++ elems'.map embed.val ++ arr.drop (w.start + w.len)))
  simp only at hw'' hs''; subst hw'' hs''
  refine ⟨low'', set'', ⟨⟨low'', ?_, ?_⟩, by simp only [world', holds.world], by simp only [steps', holds.steps]⟩⟩
  · have lt := cellAt_lt cell; have atw : embed.at? w.level = some w := at?_eq_some.mpr ⟨hw, rfl⟩
    rw [cells', frame_set_window embed small.cells _ _ (by omega)
      (by rw [show small.cells.length - 1 - (small.cells.length - 1 - w.level) = w.level by omega, atw]; rfl)]
  · simp only [Low, hw]; exact ⟨_, arr, got', len', got, fits, set''⟩

private theorem Holds.setWindow {embed : Embed} {small big small' : State} (holds : embed.Holds small big)
    {w : Window} (hw : embed.window = some w) {k : Nat} {rest : List Nat} {v : Val}
    (h : small.set ⟨w.level, k :: rest⟩ v = some small') :
    ∃ big', big.set (embed.path ⟨w.level, k :: rest⟩) (embed.val v) = some big' ∧ embed.Holds small' big' := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells; simp only [Low, hw] at lowOk
  obtain ⟨elems, arr, cell, len, got, fits, set⟩ := lowOk
  obtain ⟨c, c', found, setCell, got', cells', world', steps'⟩ := State.cellAt_set_self h
  simp only [cell, Option.some.injEq] at found; subst found
  obtain ⟨e, e', foundK, setE, rfl⟩ := Val.set_cons_some setCell
  have klt := (List.getElem?_eq_some_iff.mp foundK).1
  have sle : w.start ≤ arr.length := by rcases fits with z | le <;> omega
  have atw : embed.at? w.level = some w := at?_eq_some.mpr ⟨hw, rfl⟩
  obtain ⟨low'', set'', holds'⟩ :=
    holds.replaceWindow hw (elems.set k e') cell got fits got' (by simp only [List.length_set, len])
      cells' world' steps'
  have lowSet : (⟨low, [], 0⟩ : State).set ⟨w.array.root, w.array.sel ++ (w.start + k) :: rest⟩ (embed.val v) =
      some ⟨low'', [], 0⟩ := by
    have klt' : k < (elems.map embed.val).length := by simpa only [List.length_map] using klt
    rw [State.set_append, State.get_set_self set]; simp only [Option.bind_some, Val.set]
    rw [getElem?_run sle klt']
    simp only [List.getElem?_map, foundK, Option.map_some, set_val, setE, Option.bind_some]
    rw [set_run sle klt', ← List.map_set, State.set_set_self set, ← set'']
  exact ⟨_, by simp only [path, atw, shiftSel]; exact set_above (st := ⟨low, [], 0⟩) cells lowSet, holds'⟩

public theorem Holds.get {embed : Embed} {small big : State} (holds : embed.Holds small big) {p : Path}
    {v : Val} (h : small.get p = some v) (notWhole : embed.whole p = false) :
    big.get (embed.path p) = some (embed.val v) := by
  cases atp : embed.at? p.root with
  | none =>
    simp only [path, atp, State.get, holds.cellAt atp] at h ⊢
    cases found : small.cellAt p.root with
    | none => simp only [found, reduceCtorEq] at h
    | some cell => simp only [found] at h; simp only [get_val, h, Option.map_some]
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp; obtain ⟨root, sel⟩ := p; simp only at lvl; subst lvl
    cases sel with
    | nil => simp only [whole, atp, Option.isSome_some, List.isEmpty_nil, Bool.and_self, Bool.true_eq_false] at notWhole
    | cons k rest => exact holds.getWindow hw h

public theorem Holds.set {embed : Embed} {small big small' : State} (holds : embed.Holds small big)
    {p : Path} {v : Val} (h : small.set p v = some small') (notWhole : embed.whole p = false) :
    ∃ big', big.set (embed.path p) (embed.val v) = some big' ∧ embed.Holds small' big' := by
  cases atp : embed.at? p.root with
  | none =>
    obtain ⟨low, cells, lowOk⟩ := holds.cells; have lowLen := lowOk.length
    obtain ⟨cell, cell', found, setCell, _, cells', world', steps'⟩ := State.cellAt_set_self h
    have lt := cellAt_lt found; have bigAt := holds.cellAt atp; rw [found] at bigAt
    simp only [path, atp, State.set, bigAt, Option.map_some, set_val, setCell]
    refine ⟨_, rfl, ⟨low, ?_, lowOk.congr fun w hw => State.cellAt_set_ne h ?_⟩,
      by simp only [world', holds.world], by simp only [steps', holds.steps]⟩
    · simp only [cells, cells', List.length_append, frame_length, lowLen]
      rw [show small.cells.length + embed.below.length - 1 - (p.root + embed.below.length) =
            small.cells.length - 1 - p.root by omega,
        List.set_append_left _ _ (by simp only [frame_length]; omega),
        frame_set embed _ _ _ (by omega),
        show small.cells.length - 1 - (small.cells.length - 1 - p.root) = p.root by omega, atp]; rfl
    · intro same; rw [← same] at atp; simp only [at?_eq_some.mpr ⟨hw, rfl⟩, reduceCtorEq] at atp
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp; obtain ⟨root, sel⟩ := p; simp only at lvl; subst lvl
    cases sel with
    | nil => simp only [whole, atp, Option.isSome_some, List.isEmpty_nil, Bool.and_self, Bool.true_eq_false] at notWhole
    | cons k rest => exact holds.setWindow hw h

/-- A place in scope resolves in the caller's store to the moved path, which never names the
window's cell as a whole. -/
public theorem Holds.resolve {embed : Embed} {small big : State} (holds : embed.Holds small big) {k : Nat}
    (room : embed.Room k small) (fine : embed.Fine small) {width : Width} :
    ∀ {p : Place} {path : Path},
      inScopePlace k p = true →
        p.resolve width small = some path →
        p.resolve width big = some (embed.path path) ∧ embed.whole path = false
  | .var idx, path, scope, h => by
    simp only [inScopePlace, decide_eq_true_eq] at scope; simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    obtain ⟨low, cells, lowOk⟩ := holds.cells; have lowLen := lowOk.length; have free := at?_var room scope
    simp only [cells, List.length_append, frame_length, lowLen]; rw [ite_eq_left (by omega)]
    exact ⟨by simp only [Embed.path, free, Option.some.injEq, Path.mk.injEq, and_true]; omega,
      by simp only [whole, free, Option.isSome_none, Bool.false_and]⟩
  | .field base k', path, scope, h => by
    simp only [inScopePlace] at scope; simp only [Place.resolve] at h ⊢; split at h <;> cases h
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope ‹_›
    rw [found']; exact ⟨by rw [path_field notWhole], whole_extend embed _ k'⟩
  | .deref base, path, scope, h => by
    simp only [inScopePlace] at scope; simp only [Place.resolve] at h ⊢; split at h <;> (try cases h)
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope ‹_›
    rw [found']; dsimp only; split at h <;> (try cases h)
    rename_i _ got; rw [holds.get got notWhole]
    exact ⟨rfl, by simpa [okVal] using fine_get fine got⟩
  | .index base a, path, scope, h => by
    simp only [inScopePlace, Bool.and_eq_true] at scope; simp only [Place.resolve] at h ⊢
    split at h <;> (try cases h); rename_i p0 i found index
    obtain ⟨found', notWhole⟩ := holds.resolve room fine scope.1 found
    rw [found', holds.scalar room scope.2 index]; dsimp only
    split at h <;> (try cases h)
    · rw [holds.get ‹_› notWhole]; simp only [val, vals_eq, List.length_map]
      split at h <;> cases h; rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_field notWhole], whole_extend embed p0 i⟩
    · rename_i array start len got; rw [holds.get got notWhole]; simp only [val]
      split at h <;> cases h; rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_index, Nat.add_assoc], whole_extend embed array (start + i)⟩

private theorem isPrefixOf_append : ∀ (l a b : List Nat), (l ++ a).isPrefixOf (l ++ b) = a.isPrefixOf b
  | [], _, _ => rfl
  | _ :: l, a, b => by simp [isPrefixOf_append l a b]

/-- Two paths that are apart stay apart in the caller's store. -/
public theorem Holds.disjoint {embed : Embed} {small big : State} (holds : embed.Holds small big)
    {p q : Path} (pNot : embed.whole p = false) (qNot : embed.whole q = false)
    (apart : p.disjoint q = true) : (embed.path p).disjoint (embed.path q) = true := by
  obtain ⟨low, _, lowOk⟩ := holds.cells
  have below : ∀ w, embed.window = some w → w.array.root < embed.below.length := fun w hw =>
    lowOk.array_lt hw
  obtain ⟨pr, ps⟩ := p; obtain ⟨qr, qs⟩ := q
  simp only [Path.disjoint, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.or_eq_false_iff, path] at apart ⊢
  cases ap : embed.at? pr <;> cases aq : embed.at? qr
  · simp only; exact apart.elim (fun ne => .inl (by omega)) .inr
  · obtain ⟨hw, _⟩ := at?_eq_some.mp aq; left; have := below _ hw; simp only; omega
  · obtain ⟨hw, _⟩ := at?_eq_some.mp ap; left; have := below _ hw; simp only; omega
  · obtain ⟨hw, lp⟩ := at?_eq_some.mp ap; obtain ⟨hw', lq⟩ := at?_eq_some.mp aq
    rw [hw] at hw'; cases hw'; right
    simp only [whole, ap, aq, Option.isSome_some, Bool.true_and, List.isEmpty_eq_false_iff] at pNot qNot
    rcases apart with ne | h; · omega
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil pNot
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil qNot
    simpa [shiftSel, isPrefixOf_append, List.isPrefixOf] using h

/-! ### Calls -/

private theorem take_drop_run {α : Type} {arr mid tail : List α} {s start len : Nat} (fits : s ≤ arr.length)
    (inside : start + len ≤ mid.length) :
    ((arr.take s ++ mid ++ tail).drop (s + start)).take len = (mid.drop start).take len := by
  have short : (arr.take s).length = s := by simp only [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), short,
    Nat.add_sub_cancel_left, List.nil_append, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

private theorem Holds.windowArray {embed : Embed} {small big : State}
    (holds : embed.Holds small big) {array : Path} {start len : Nat} {elems : List Val}
    (ok : embed.okVal (.slice array start len) = true) (wh : embed.whole array = true)
    (got : small.get array = some (.agg elems)) :
    ∃ w low arr,
      embed.window = some w ∧
        array = ⟨w.level, []⟩ ∧
        embed.at? w.level = some w ∧
        start + len ≤ w.len ∧
        elems.length = w.len ∧
        small.cellAt w.level = some (.agg elems) ∧
        big.cells = embed.frame small.cells ++ low ∧
        (⟨embed.below, [], 0⟩ : State).get w.array = some (.agg arr) ∧
        (w.len = 0 ∨ w.start + w.len ≤ arr.length) ∧
        (⟨embed.below, [], 0⟩ : State).set w.array
            (.agg (arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len))) =
          some ⟨low, [], 0⟩ := by
  obtain ⟨root, sel⟩ := array
  simp only [whole, Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at wh
  obtain ⟨⟨w, atw⟩, selNil⟩ := wh; obtain ⟨hw, lvl⟩ := at?_eq_some.mp atw; subst lvl selNil
  simp only [okVal, atw, decide_eq_true_eq] at ok
  obtain ⟨low, cells, lowOk⟩ := holds.cells; simp only [Low, hw] at lowOk
  obtain ⟨elems', arr, cell, len', gotA, fits, set⟩ := lowOk
  simp only [State.get, cell, Val.get, Option.some.injEq, Val.agg.injEq] at got; subst got
  exact ⟨w, low, arr, hw, rfl, atw, ok, len', cell, cells, gotA, fits, set⟩

public theorem Holds.passArg {embed : Embed} {small big : State} (holds : embed.Holds small big) {ty : Ty}
    {v x : Val} (ok : embed.okVal v = true) (h : small.passArg ty v = some x) :
    big.passArg ty (embed.val v) = some (embed.val x) := by
  cases byRef : ty.isByRef
  · simp only [State.passArg, byRef, Option.some.injEq] at h ⊢; rw [h]
  cases v with
  | ref target => simp only [State.passArg, byRef, val] at h ⊢; exact holds.get h (by simpa [okVal] using ok)
  | slice array start len =>
    simp only [State.passArg, byRef, val] at h ⊢; split at h
    case h_2 => cases h
    rename_i elems got; cases h
    cases wh : embed.whole array
    · rw [holds.get got wh, offset_of_whole wh]; simp only [val, vals_eq, Nat.zero_add, List.map_drop, List.map_take]
    obtain ⟨w, low, arr, _, arrEq, atw, ok, len', _, cells, _, fits, set⟩ := holds.windowArray ok wh got
    subst arrEq; have whole : (⟨low, [], 0⟩ : State).get w.array = some _ := State.get_set_self set
    simp only [path, offset, atw, shiftSel, List.append_nil]
    rw [get_above (st := ⟨low, [], 0⟩) cells whole]; simp only [val, vals_eq, Option.some.injEq, Val.agg.injEq]
    rcases fits with z | le
    · have : len = 0 := by omega
      simp only [this, List.take_zero, List.map_nil]
    · rw [take_drop_run (by omega) (by simp only [List.length_map]; omega), List.map_take, List.map_drop]
  | _ => simp only [State.passArg, byRef] at h; cases h

private theorem splice_run {α : Type} {arr mid tail new : List α} {s start len : Nat}
    (fits : mid.length = 0 ∨ s ≤ arr.length) (inside : start + len ≤ mid.length) (newLen : new.length = len) :
    (arr.take s ++ mid ++ tail).take (s + start) ++ new ++
        (arr.take s ++ mid ++ tail).drop (s + start + len) =
      arr.take s ++ (mid.take start ++ new ++ mid.drop (start + len)) ++ tail := by
  rcases fits with empty | le
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    obtain rfl : start = 0 := by simp only [List.length_nil] at inside; omega
    obtain rfl : len = 0 := by simp only [List.length_nil] at inside; omega
    obtain rfl := List.eq_nil_of_length_eq_zero newLen; simp [List.take_append_drop]
  · have short : (arr.take s).length = s := by simp only [List.length_take]; omega
    rw [List.append_assoc (arr.take s), List.take_append, List.drop_append, short,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
      show s + start + len - s = start + len by omega, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]; simp

private theorem okVal_splice {embed : Embed} {elems new : List Val} {start len : Nat}
    (old : embed.okVal (.agg elems) = true) (fresh : embed.okVal (.agg new) = true) :
    embed.okVal (.agg (elems.take start ++ new ++ elems.drop (start + len))) = true := by
  simp only [okVal, okVals_iff] at old fresh ⊢
  intro x member; simp only [List.mem_append] at member
  rcases member with (member | member) | member
  · exact old x (List.mem_of_mem_take member)
  · exact fresh x member
  · exact old x (List.mem_of_mem_drop member)

public theorem Holds.writeArg {embed : Embed} {small big small' : State} (holds : embed.Holds small big)
    (fine : embed.Fine small) {v final : Val} (okV : embed.okVal v = true)
    (okF : embed.okVal final = true) (h : small.writeArg v final = some small') :
    ∃ big', big.writeArg (embed.val v) (embed.val final) = some big' ∧ embed.Holds small' big' ∧ embed.Fine small' := by
  cases v with
  | ref _ =>
    simp only [State.writeArg] at h
    obtain ⟨big', set, holds'⟩ := holds.set h (by simpa [okVal] using okV)
    exact ⟨big', set, holds', fine.set okF h⟩
  | slice array start len =>
    cases final with
    | agg new =>
      simp only [State.writeArg] at h
      split at h <;> (try cases h); rename_i elems got
      split at h <;> (try cases h); rename_i newLen
      have fine' := fine.set (okVal_splice (fine_get fine got) okF) h
      cases wh : embed.whole array
      · obtain ⟨big', set, holds'⟩ := holds.set h wh; refine ⟨big', ?_, holds', fine'⟩
        simp only [State.writeArg, val, vals_eq, holds.get got wh, offset_of_whole wh, Nat.zero_add,
          List.length_map, newLen, ↓reduceIte]
        simpa only [val, vals_eq, List.map_append, List.map_take, List.map_drop] using set
      · obtain ⟨w, low, arr, hw, arrEq, atw, _, _, cell, cells, gotA, fits, set⟩ := holds.windowArray okV wh got
        subst arrEq; obtain ⟨_, _, _, setCell, got', cells', world', steps'⟩ := State.cellAt_set_self h
        simp only [Val.set, Option.some.injEq] at setCell; subst setCell
        obtain ⟨low'', set'', holds'⟩ :=
          holds.replaceWindow hw (elems.take start ++ new ++ elems.drop (start + len)) cell gotA fits got'
            (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
            cells' world' steps'
        have lowSet :
          (⟨low, [], 0⟩ : State).set w.array (.agg
            ((arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len)).take (w.start + start) ++
              new.map embed.val ++
              (arr.take w.start ++ elems.map embed.val ++ arr.drop (w.start + w.len)).drop (w.start + start + len))) =
            some ⟨low'', [], 0⟩ := by
          rw [splice_run (by rcases fits with z | le; exact .inl (by rw [List.length_map]; omega); exact .inr (by omega))
              (by simp only [List.length_map]; omega) (by simpa only [List.length_map] using newLen),
            State.set_set_self set, ← set'']
          simp only [List.map_append, List.map_take, List.map_drop]
        refine ⟨{ big with cells := embed.frame small.cells ++ low'' }, ?_, holds', fine'⟩
        simp only [State.writeArg, val, vals_eq, path, offset, atw, shiftSel, List.append_nil]
        rw [get_above (st := ⟨low, [], 0⟩) cells (State.get_set_self set)]
        simp only [List.length_map, newLen, ↓reduceIte, Nat.add_assoc]
        rw [← Nat.add_assoc]; exact set_above (st := ⟨low, [], 0⟩) cells lowSet
    | _ => simp only [State.writeArg, reduceCtorEq] at h
  | _ => simp only [State.writeArg, reduceCtorEq] at h

public theorem Holds.writeBack {embed : Embed} :
    ∀ (tys : List Ty) (vs finals : List Val) (small big small' : State),
      embed.Holds small big → embed.Fine small → embed.okVals vs = true → embed.okVals finals = true →
        small.writeBack tys vs finals = some small' →
        ∃ big', big.writeBack tys (vs.map embed.val) (finals.map embed.val) = some big' ∧
          embed.Holds small' big' ∧ embed.Fine small'
  | [], [], [], _, _, _, holds, fine, _, _, h => by cases h; exact ⟨_, rfl, holds, fine⟩
  | ty :: tys, v :: vs, finals, small, big, small', holds, fine, okVs, okFs, h => by
    simp only [okVals, Bool.and_eq_true] at okVs; simp only [State.writeBack, List.map_cons] at h ⊢
    cases ex : ty.isExclusive <;> simp only [ex, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact Holds.writeBack tys vs finals small big small' holds fine okVs.2 okFs h
    · cases finals with
      | nil => cases h
      | cons final rest =>
        simp only [okVals, Bool.and_eq_true] at okFs; simp only [List.map_cons]
        cases wrote : small.writeArg v final <;> simp only [wrote, reduceCtorEq] at h; rename_i s1
        obtain ⟨b1, wrote', holds1, fine1⟩ := holds.writeArg fine okVs.1 okFs.1 wrote
        rw [wrote']; exact Holds.writeBack tys vs rest s1 b1 small' holds1 fine1 okVs.2 okFs.2 h
  | [], [], _ :: _, _, _, _, _, _, _, _, h | [], _ :: _, _, _, _, _, _, _, _, _, h | _ :: _, [], _,
    _, _, _, _, _, _, _, h => by cases h

public theorem Holds.passArgs {embed : Embed} {small big : State} (holds : embed.Holds small big) :
    ∀ (tys : List Ty) (vs passed : List Val),
      embed.okVals vs = true → small.passArgs tys vs = some passed →
        big.passArgs tys (vs.map embed.val) = some (passed.map embed.val)
  | [], [], _, _, h => by cases h; rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | ty :: tys, v :: vs, passed, ok, h => by
    simp only [okVals, Bool.and_eq_true] at ok; simp only [State.passArgs] at h
    cases one : small.passArg ty v <;> simp only [one, reduceCtorEq] at h; rename_i here
    cases rest : small.passArgs tys vs <;> simp only [rest, Option.some.injEq, reduceCtorEq] at h
    subst h; simp only [List.map_cons, State.passArgs, holds.passArg ok.1 one,
      Holds.passArgs holds tys vs _ ok.2 rest]

private theorem fine_mapM {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} :
    ∀ {as : List Atom} {vs : List Val},
      as.mapM (Atom.eval width st.cells) = some vs → embed.okVals vs = true
  | [], vs, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, found, rest, more, rfl⟩ := h
    simp only [okVals, fine_atom fine found, fine_mapM fine more, Bool.and_self]

private theorem okVal_slice {embed : Embed} {array : Path} (h : embed.whole array = false)
    (start len : Nat) : embed.okVal (.slice array start len) = true := by
  simp only [okVal]; split <;> simp_all [whole]

private theorem val_slice {embed : Embed} {array : Path} (h : embed.whole array = false) (start len : Nat) :
    embed.val (.slice array start len) = .slice (embed.path array) start len := by
  simp [val, offset_of_whole h]

private theorem okVal_subslice {embed : Embed} {array : Path} {start len l u : Nat}
    (ok : embed.okVal (.slice array start len) = true) (lu : l ≤ u) (un : u ≤ len) :
    embed.okVal (.slice array (start + l) (u - l)) = true := by
  simp only [okVal] at ok ⊢; split <;> simp_all <;> omega

/-! ## Runs -/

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

private theorem Room.grow {embed : Embed} {k j : Nat} {st st' : State} (room : embed.Room k st)
    (len : st'.cells.length = st.cells.length + j) : embed.Room (k + j) st' := fun w hw => by
  have := room w hw; omega

public theorem Room.le {embed : Embed} {k j : Nat} {st : State} (room : embed.Room k st) (le : j ≤ k) :
    embed.Room j st := fun w hw => by
  have := room w hw; omega

public theorem Fits.tick {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big) :
    embed.Fits k small.tick big.tick :=
  ⟨fits.holds.tick, fits.fine, fits.room⟩

public theorem Fits.push {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big)
    {v : Val} (ok : embed.okVal v = true) :
    embed.Fits (k + 1) (small.push v) (big.push (embed.val v)) :=
  ⟨fits.holds.push (fits.room.le (Nat.zero_le k)) v, fits.fine.push ok, fits.room.grow rfl⟩

/-- A run that ends as it started, and its outcome. -/
public theorem Ran.fits {embed : Embed} {k : Nat} {small : State} {out out' : Core.Outcome}
    (ran : embed.Ran out out') (room : embed.Room k small)
    (len : out.state.cells.length = small.cells.length) : embed.Fits k out.state out'.state :=
  ⟨ran.holds, ran.fine, room.grow (j := 0) len⟩

public theorem Ran.pop {embed : Embed} {small : State} {v : Val} {out out' : Core.Outcome}
    (ran : embed.Ran out out') (room : embed.Room 0 small)
    (len : out.state.cells.length = (small.push v).cells.length) : embed.Ran out.pop out'.pop := by
  have nonempty : out.state.cells ≠ [] := by
    intro empty; simp [empty, State.push] at len
  exact ⟨ran.signal, ran.holds.pop (room.grow (j := 1) len) nonempty, ran.fine.pop, ran.ok⟩

private theorem ran_value {embed : Embed} {k : Nat} {small big : State} (fits : embed.Fits k small big)
    {v : Val} (ok : embed.okVal v = true) :
    embed.Ran (Outcome.value v small.tick) (Outcome.value (embed.val v) big.tick) :=
  ⟨rfl, fits.holds.tick, fits.fine, ok⟩

end Embed

/-! ## Runs -/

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
public structure Embed.EvalOut (ctx : Ctx) (embed : Embed) (out : Core.Outcome)
    (run : List Visit) (out' : Core.Outcome) : Prop where
  /-- the embedded outcome holds the frame's outcome -/
  ran : embed.Ran out out'
  /-- every visit of the embedded run passes valid arguments -/
  visits : ∀ visit ∈ run, passesArgs ctx.width visit

/-- Iterating loop bodies that run the same way in the caller's store does too, preserving visit
validity across iterations. -/
-- readability-allow: binders (loop iteration induction over body, visits, and cell-count step)
private theorem iterate_embed {ctx : Ctx} {embed : Embed} {k : Nat}
    {body : Nat → State → Option Core.Outcome} {visitBody : Nat → State → List Visit}
    (stepLen : ∀ i s o, body i s = some o → o.state.cells.length = s.cells.length)
    (step : ∀ i small big out,
      (∀ visit ∈ visitBody i small, passesArgs ctx.width visit) →
        embed.Fits k small big → body i small = some out →
        ∃ out', body i big = some out' ∧ embed.EvalOut ctx out (visitBody i big) out') :
    ∀ (count counter : Nat) (small big : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody body count counter small, passesArgs ctx.width visit) →
        embed.Fits k small big → Exp.iterate body count counter small = some out →
        ∃ out', Exp.iterate body count counter big = some out' ∧
          embed.EvalOut ctx out (visitIterate visitBody body count counter big) out'
  | 0, _, _, _, _, _, fits, h => by
    cases h
    exact ⟨_, rfl, ⟨rfl, fits.holds, fits.fine, rfl⟩, fun _ m => by cases m⟩
  | count + 1, counter, small, big, out, goodAll, fits, h => by
    simp only [visitIterate, List.mem_append, Exp.iterate] at goodAll h ⊢
    cases found : body counter small with
    | none => simp [found] at h
    | some o =>
      rw [found] at h
      obtain ⟨o', found', eo⟩ := step counter small big o (fun _ m => goodAll _ (.inl m)) fits found
      rw [found']
      rcases o with ⟨sig, s⟩
      rcases o' with ⟨sig', s'⟩
      obtain rfl : sig' = embed.signal sig := eo.ran.signal
      cases sig
      case normal | cont =>
        obtain ⟨out', iter', iout⟩ := iterate_embed stepLen step count (counter + 1) s s' out
          (fun _ m => goodAll _ (.inr (by simpa [found] using m)))
          (eo.ran.fits fits.room (stepLen counter small _ found)) h
        exact ⟨out', iter', iout.ran, fun v mv =>
          (List.mem_append.mp (by simpa only [visitIterate, found', Embed.signal] using mv)).elim
            (eo.visits v) (iout.visits v)⟩
      case brk =>
        cases h
        exact ⟨_, rfl, ⟨rfl, eo.ran.holds, eo.ran.fine, rfl⟩, fun v mv =>
          eo.visits v (by simpa only [visitIterate, found', Embed.signal, List.append_nil] using mv)⟩
      case ret _ =>
        cases h
        exact ⟨_, rfl, eo.ran, fun v mv =>
          eo.visits v (by simpa only [visitIterate, found', Embed.signal, List.append_nil] using mv)⟩

private theorem Movable.sub {ctx : Ctx} {syms syms' : List String} {run run' : List Visit}
    (m : Movable ctx syms run) (hSyms : ∀ sym ∈ syms', sym ∈ syms) (hRun : ∀ v ∈ run', v ∈ run) :
    Movable ctx syms' run' :=
  ⟨fun sym h => m.1 sym (hSyms sym h), fun v h => m.2 v (hRun v h)⟩

private theorem embed_ran_scalar_apply {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {o : Option Val} {out : Core.Outcome}
    (h : o.map (Outcome.value · small.tick) = some out)
    (free : ∀ v, o = some v → refFree v = true) :
    ∃ out', o.map (Outcome.value · big.tick) = some out' ∧ embed.Ran out out' := by
  obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [found, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simpa [Embed.val_free embed v (free v found)] using
    Embed.ran_value fits (Embed.okVal_free embed v (free v found))

-- readability-allow: binders (leaf-term wrapper turning `embed.Ran` into `embed.EvalOut`)
private theorem evalOut_leaf {ctx : Ctx} {embed : Embed} {e : Exp} {big : State}
    {r : Option Core.Outcome} {out : Core.Outcome}
    (h : ∃ out', r = some out' ∧ embed.Ran out out')
    (hLeaf : visits ctx e big = [⟨e, big⟩]) (hOk : passesArgs ctx.width ⟨e, big⟩) :
    ∃ out', r = some out' ∧ embed.EvalOut ctx out (visits ctx e big) out' :=
  let ⟨out', ev, ran⟩ := h
  ⟨out', ev, ran, fun _ mv => by simpa only [List.mem_singleton.mp (by rwa [hLeaf] at mv)] using hOk⟩

-- readability-allow: binders (prepends a non-call visit head onto `EvalOut`)
private theorem evalOut_cons {ctx : Ctx} {embed : Embed} {e : Exp} {big : State}
    {out out' : Core.Outcome} {rest : List Visit} (hOk : passesArgs ctx.width ⟨e, big⟩)
    (eo : embed.EvalOut ctx out rest out') :
    embed.EvalOut ctx out (⟨e, big⟩ :: rest) out' :=
  ⟨eo.ran, fun v mv => (List.mem_cons.mp mv).elim (fun h => by simpa only [h] using hOk) (eo.visits v)⟩

-- readability-allow: binders (sequential evaluation step under an embedding)
private theorem eval_embed_step {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    {outer e : Exp} {cont cont' : Val → State → Option Core.Outcome} {vcont : Val → State → List Visit}
    {out : Core.Outcome} (fits : embed.Fits k small big) (hHead : passesArgs ctx.width ⟨outer, big⟩)
    (ih : ∀ o, e.eval ctx small.tick = some o →
      ∃ o', e.eval ctx big.tick = some o' ∧ embed.EvalOut ctx o (visits ctx e big.tick) o')
    (h : (match e.eval ctx small.tick with
      | some ⟨.normal v, s⟩ => cont v s
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) = some out)
    (hk : ∀ v s s', e.eval ctx small.tick = some ⟨.normal v, s⟩ → embed.Fits k s s' →
      embed.okVal v = true → cont v s = some out →
      ∃ out', cont' (embed.val v) s' = some out' ∧
        embed.EvalOut ctx out (vcont (embed.val v) s') out') :
    ∃ out', (match e.eval ctx big.tick with
      | some ⟨.normal v, s⟩ => cont' v s
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) = some out' ∧
      embed.EvalOut ctx out (⟨outer, big⟩ :: (visits ctx e big.tick ++
        match e.eval ctx big.tick with | some ⟨.normal v, s⟩ => vcont v s | _ => [])) out' := by
  cases found : e.eval ctx small.tick with
  | none => simp [found] at h
  | some o =>
    rw [found] at h
    obtain ⟨o', found', eo⟩ := ih o found
    rw [found']
    rcases o with ⟨sig, s⟩
    rcases o' with ⟨sig', s'⟩
    obtain rfl : sig' = embed.signal sig := eo.ran.signal
    cases sig
    case normal v =>
      obtain ⟨out', ran', eo2⟩ := hk v s s' found (eo.ran.fits fits.tick.room (Exp.eval_length ctx e _ _ found)) eo.ran.ok h
      exact ⟨out', ran', evalOut_cons hHead ⟨eo2.ran, fun vis mv =>
        (List.mem_append.mp (by simpa only [Embed.signal] using mv)).elim (eo.visits vis) (eo2.visits vis)⟩⟩
    all_goals
      cases h
      exact ⟨_, rfl, evalOut_cons hHead ⟨eo.ran, fun vis mv =>
        eo.visits vis (by simpa only [Embed.signal, List.append_nil] using mv)⟩⟩

open Embed in
private theorem eval_embed_slice {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    {exclusive : Bool} {p : Place} {lo hi : Atom} {out : Core.Outcome}
    (scope : inScope k (.slice exclusive p lo hi) = true) (fits : embed.Fits k small big)
    (h : (Exp.slice exclusive p lo hi).eval ctx small = some out) :
    ∃ out', (Exp.slice exclusive p lo hi).eval ctx big = some out' ∧ embed.Ran out out' := by
  simp only [inScope, Bool.and_eq_true] at scope; simp only [Exp.eval] at h ⊢
  split at h <;> try cases h
  rename_i path l u resolved lOk uOk
  obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope.1.1 resolved
  rw [resolved', fits.holds.scalar fits.room scope.1.2 lOk, fits.holds.scalar fits.room scope.2 uOk]; dsimp only
  split at h <;> try cases h
  · rename_i elems got; rw [fits.holds.get got notWhole]; simp only [val, vals_eq, List.length_map]
    split at h <;> cases h; rw [ite_eq_left ‹_›]
    have ran := ran_value fits (okVal_slice notWhole l (u - l))
    rw [val_slice notWhole] at ran; exact ⟨_, rfl, ran⟩
  · rename_i array start len got; rw [fits.holds.get got notWhole]; simp only [val]
    split at h <;> cases h; rename_i bounds; rw [ite_eq_left bounds]
    have ran := ran_value fits (okVal_subslice (fine_get fits.fine got) bounds.1 bounds.2)
    simp only [val, ← Nat.add_assoc] at ran; exact ⟨_, rfl, ran⟩

open Embed in
-- readability-allow: binders (loop evaluation under an embedding with body induction hypothesis)
private theorem eval_embed_loop {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {out : Core.Outcome}
    (mov : Movable ctx (Exp.loop ty lo hi limit body).callees
      (visits ctx (.loop ty lo hi limit body) small))
    (scope : inScope k (.loop ty lo hi limit body) = true) (fits : embed.Fits k small big)
    (step : ∀ (i : Nat) (s b : State) (o : Core.Outcome),
      (∀ v ∈ visits ctx body (s.push (.scalar ty i)), passesArgs ctx.width v) →
      embed.Fits (k + 1) (s.push (.scalar ty i)) (b.push (.scalar ty i)) →
      body.eval ctx (s.push (.scalar ty i)) = some o →
      ∃ o', body.eval ctx (b.push (.scalar ty i)) = some o' ∧
        embed.EvalOut ctx o (visits ctx body (b.push (.scalar ty i))) o')
    (h : (Exp.loop ty lo hi limit body).eval ctx small = some out) :
    ∃ out', (Exp.loop ty lo hi limit body).eval ctx big = some out' ∧
      embed.EvalOut ctx out (visits ctx (.loop ty lo hi limit body) big) out' := by
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  split at h <;> (try cases h)
  rename_i l u lOk uOk
  have lB := fits.holds.scalar fits.room scope.1.1 lOk
  have uB := fits.holds.scalar fits.room scope.1.2 uOk
  simp only [lB, uB]
  split at h <;> (try cases h)
  rename_i bounded
  rw [ite_eq_left bounded]
  obtain ⟨out', iter', iout⟩ := iterate_embed
    (fun _ _ _ ran => by
      obtain ⟨_, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
      simp [Outcome.pop, State.pop, Exp.eval_length ctx body _ _ ran2, State.push])
    (fun i s b o goodBody fitsI ran => by
      obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
      obtain ⟨o2', ran2', eo⟩ := step i s b o2 goodBody (fitsI.push (v := .scalar ty i) rfl) ran2
      exact ⟨_, by simp only [ran2', Option.map_some],
        eo.ran.pop (fitsI.room.le (Nat.zero_le k)) (Exp.eval_length ctx body _ _ ran2), eo.visits⟩)
    (u - l) l small.tick big.tick out
    (fun _ m => mov.args _ (by simpa only [visits, List.mem_cons, lOk, uOk, bounded, ↓reduceIte] using Or.inr m))
    fits.tick h
  exact ⟨out', iter', iout.ran, fun v mv =>
    (List.mem_cons.mp (by simpa only [visits, lB, uB, bounded, ↓reduceIte] using mv)).elim
      (fun hEq => by simp [hEq, passesArgs]) (iout.visits v)⟩

open Embed in
-- readability-allow: binders (mirrors explicit call evaluation components)
private theorem eval_embed_call {ctx : Ctx} {embed : Embed} {k : Nat} {small big : State}
    {callee : Callee} {sig : Sig} {args : List Atom} {out : Core.Outcome}
    (mov : Movable ctx (Exp.call callee sig args).callees (visits ctx (.call callee sig args) small))
    (scope : inScope k (.call callee sig args) = true) (fits : embed.Fits k small big)
    (h : (Exp.call callee sig args).eval ctx small = some out) :
    ∃ out', (Exp.call callee sig args).eval ctx big = some out' ∧
      embed.EvalOut ctx out (visits ctx (.call callee sig args) big) out' := by
  have passes : ArgsPassed ctx.width small sig args :=
    mov.args ⟨.call callee sig args, small⟩ (by simp only [visits, List.mem_singleton])
  simp only [inScope, Exp.eval] at scope h ⊢
  split at h <;> (try cases h)
  rename_i vals found
  split at h <;> (try cases h)
  rename_i passed passedFound
  split at h <;> (try cases h)
  rename_i r called
  have pAll := passes vals found
  have free := pAll.2.2 passed passedFound
  have back : refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true := by
    cases callee with
    | fn sym => exact mov.refFree sym (by simp only [Exp.callees, List.mem_singleton]) passed small.world r free called
    | externC _ | syscall _ => exact Borrow.NoAlias.callExtern_refFree (by simpa only [Ctx.call] using called)
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  have okArgs := fine_mapM fits.fine found
  obtain ⟨big', written', hWb⟩ :=
    Holds.writeBack sig.params vals r.finals small big st' fits.holds fits.fine okArgs
      ((okVals_iff embed _).mpr fun v m => okVal_free embed v (back.2 v m)) written
  obtain ⟨holds', fine'⟩ := hWb
  have mapB := fits.holds.mapM fits.room scope found
  have passB := fits.holds.passArgs sig.params vals passed okArgs passedFound
  simp only [mapB, passB, vals_free' free, fits.holds.world, called]
  rw [← vals_free' (embed := embed) back.2, written', Option.map_some]
  refine evalOut_leaf ⟨_, rfl, ⟨by simp only [Outcome.value, signal, val_free embed _ back.1],
    ⟨holds'.cells, rfl, by simp only [Outcome.value, fits.holds.steps]⟩, fine',
    okVal_free embed _ back.1⟩⟩ rfl fun vals' found' => ?_
  rw [mapB] at found'
  cases found'
  refine ⟨fun i ex target v' hty hv' => ?_, fun i ex target v' hty hv' => ?_, fun passed' hp' => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hv')
    obtain ⟨p, rfl⟩ := pAll.1 i ex target v hty hv
    exact ⟨embed.path p, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hv')
    obtain ⟨a, s, hRest⟩ := pAll.2.1 i ex target v hty hv
    obtain ⟨n, rfl⟩ := hRest
    exact ⟨embed.path a, _, n, rfl⟩
  · rw [passB, vals_free' free] at hp'
    cases hp'
    exact free

private theorem append_nil_match (xs : List Visit) : ∀ o : Option Core.Outcome,
    xs ++ (match o with | some ⟨.normal _, _⟩ => [] | _ => []) = xs
  | none => List.append_nil xs
  | some ⟨.normal _, _⟩ | some ⟨.brk, _⟩ | some ⟨.cont, _⟩ | some ⟨.ret _, _⟩ => List.append_nil xs

open Embed in
mutual
/-- **A run in the caller's store.** A term in scope of `k` variables that runs from a state of
the frame to an outcome, whose callees give back no reference when passed none and whose calls
pass values without references, runs from any state of the caller's store that holds the frame,
with the window's cell below the term's variables and no value naming that cell as a whole, to an
outcome that holds the frame's outcome and preserves valid call arguments at every visit. -/
-- readability-allow: length (case split over all `Exp` constructors)
public theorem eval_embed (ctx : Ctx) (embed : Embed) :
    ∀ (e : Exp) (k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx e.callees (visits ctx e small) →
        inScope k e = true →
        embed.Fits k small big →
        e.eval ctx small = some out →
        ∃ out', e.eval ctx big = some out' ∧ embed.EvalOut ctx out (visits ctx e big) out'
  | .atom _, _, _, _, _, _, scope, fits, h => by
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evalOut_leaf ⟨_, by simp only [Exp.eval, fits.holds.atom fits.room scope found, Option.map_some],
      ran_value fits (fine_atom fits.fine found)⟩ rfl trivial
  | .ctor .., _, _, _, _, _, scope, fits, h => by
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evalOut_leaf ⟨_, by simp only [Exp.eval, fits.holds.atom fits.room scope found, Option.map_some, val],
      ran_value fits (v := .enum _ v) (by simpa only [okVal] using fine_atom fits.fine found)⟩ rfl trivial
  | .ret _, _, _, big, _, _, scope, fits, h => by
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evalOut_leaf ⟨⟨.ret (embed.val v), big.tick⟩,
      by simp only [Exp.eval, fits.holds.atom fits.room scope found, Option.map_some, State.tick],
      ⟨rfl, fits.holds.tick, fits.fine, fine_atom fits.fine found⟩⟩ rfl trivial
  | .brk, k, small, big, out, mov, scope, fits, h | .cont, k, small, big, out, mov, scope, fits, h => by
    cases h
    exact evalOut_leaf ⟨_, rfl, ⟨rfl, fits.holds.tick, fits.fine, rfl⟩⟩ rfl trivial
  | .bin op ty a b, _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va vb ha hb
    rw [fits.holds.scalar fits.room scope.1 ha, fits.holds.scalar fits.room scope.2 hb]
    exact evalOut_leaf (embed_ran_scalar_apply fits h (fun _ => refFree_of_apply.1 ctx.width op ty va vb)) rfl trivial
  | .checked op ty a b, _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va vb ha hb
    rw [fits.holds.scalar fits.room scope.1 ha, fits.holds.scalar fits.room scope.2 hb]
    exact evalOut_leaf (embed_ran_scalar_apply fits h (fun _ => refFree_of_apply.2.1 ctx.width op ty va vb)) rfl trivial
  | .un op ty a, _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va ha
    rw [fits.holds.scalar fits.room scope ha]
    exact evalOut_leaf (embed_ran_scalar_apply fits h (fun _ => refFree_of_apply.2.2 ctx.width op ty va)) rfl trivial
  | .read _, _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> (try cases h)
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope ‹_›
    simp only [resolved']
    obtain ⟨v, got, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evalOut_leaf ⟨_, by simp only [fits.holds.get got notWhole, Option.map_some],
      ran_value fits (fine_get fits.fine got)⟩ rfl trivial
  | .borrow .., _, _, _, _, _, scope, fits, h => by
    obtain ⟨path, resolved, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope resolved
    exact evalOut_leaf ⟨_, by simp only [Exp.eval, resolved', Option.map_some, val],
      ran_value fits (v := .ref path) (by simp only [okVal, notWhole, Bool.not_false])⟩ rfl trivial
  | .borrow2 .., _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨rp', np⟩ := fits.holds.resolve fits.room fits.fine scope.1 ‹_›
    obtain ⟨rq', nq⟩ := fits.holds.resolve fits.room fits.fine scope.2 ‹_›
    simp only [rp', rq']
    split at h <;> cases h
    rw [ite_eq_left (fits.holds.disjoint np nq ‹_›)]
    exact evalOut_leaf ⟨_, rfl, ran_value fits (v := .agg [.ref _, .ref _])
      (by simp only [okVal, okVals, np, nq, Bool.not_false, Bool.and_self])⟩ rfl trivial
  | .slice .., k, small, big, out, mov, scope, fits, h => evalOut_leaf (eval_embed_slice scope fits h) rfl trivial
  | .len _, _, _, _, _, _, scope, fits, h => by
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope ‹_›
    simp only [resolved']
    split at h <;> try cases h
    · exact evalOut_leaf ⟨_, by simp only [fits.holds.get ‹_› notWhole, val], ran_value fits rfl⟩ rfl trivial
    · exact evalOut_leaf ⟨_, by simp only [fits.holds.get ‹_› notWhole, val, vals_eq, List.length_map], ran_value fits rfl⟩ rfl trivial
  | .mk .., _, _, _, _, _, scope, fits, h => by
    obtain ⟨vs, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have ran := ran_value fits (v := .agg vs) (by simpa only [okVal] using fine_mapM fits.fine found)
    simp only [val, vals_eq] at ran
    exact evalOut_leaf ⟨_, by simp only [Exp.eval, fits.holds.mapM fits.room scope found, Option.map_some], ran⟩ rfl trivial
  | .call .., k, small, big, out, mov, scope, fits, h => eval_embed_call mov scope fits h
  | .letIn ty bound body, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    exact eval_embed_step (outer := .letIn ty bound body) (vcont := fun v s => visits ctx body (s.push v)) fits trivial
      (fun _ found => eval_embed ctx embed bound k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) scope.1 fits.tick found)
      h fun v _ _ found fits' ok h => by
        obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨o2', ran2', eo2⟩ := eval_embed ctx embed body (k + 1) _ _ _
          (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m]))
          scope.2 (fits'.push ok) ran2
        exact ⟨_, by simp only [ran2', Option.map_some],
          eo2.ran.pop (fits'.room.le (Nat.zero_le k)) (Exp.eval_length ctx body _ _ ran2), eo2.visits⟩
  | .assign p rhs, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    rw [visits, ← append_nil_match (visits ctx rhs big.tick) (rhs.eval ctx big.tick)]
    exact eval_embed_step (outer := .assign p rhs) (vcont := fun _ _ => []) fits trivial
      (fun _ found => eval_embed ctx embed rhs k _ _ _
        (mov.sub (fun _ m => m) (fun _ m => by simp [visits, m])) scope.2 fits.tick found)
      h fun v s s' _ fits' ok h => by
        cases res : p.resolve ctx.width s <;> simp only [res, reduceCtorEq] at h
        rename_i path
        obtain ⟨resolved', notWhole⟩ := fits'.holds.resolve fits'.room fits'.fine scope.1 res
        simp only [resolved']
        obtain ⟨s2, written, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨b2, written', holds2⟩ := fits'.holds.set written notWhole
        exact ⟨Outcome.value .unit b2, by simp only [written', Option.map_some],
          ⟨rfl, holds2, fits'.fine.set ok written, rfl⟩, fun _ m => by cases m⟩
  | .seq first second, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    exact eval_embed_step (outer := .seq first second) (vcont := fun _ s => visits ctx second s) fits trivial
      (fun _ found => eval_embed ctx embed first k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m])) scope.1 fits.tick found)
      h fun _ _ _ found fits' _ h => eval_embed ctx embed second k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m])) scope.2 fits' h
  | .ite cond a b, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    · rename_i isTrue
      have hB := fits.holds.scalar fits.room scope.1.1 isTrue
      rw [hB]
      obtain ⟨out', ev, eo⟩ := eval_embed ctx embed a k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isTrue, m])) scope.1.2 fits.tick h
      simpa only [visits, hB] using ⟨out', ev, evalOut_cons (e := .ite cond a b) trivial eo⟩
    · rename_i isFalse
      have hB := fits.holds.scalar fits.room scope.1.1 isFalse
      rw [hB]
      obtain ⟨out', ev, eo⟩ := eval_embed ctx embed b k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isFalse, m])) scope.2 fits.tick h
      simpa only [visits, hB] using ⟨out', ev, evalOut_cons (e := .ite cond a b) trivial eo⟩
  | .matchEnum scrut arms, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> (try cases h)
    rename_i path resolved
    obtain ⟨resolved', notWhole⟩ := fits.holds.resolve fits.room fits.fine scope.1 resolved
    simp only [resolved']
    split at h <;> (try cases h)
    rename_i tag payload got
    have hG := fits.holds.get got notWhole
    simp only [hG, val]
    obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o', ran', eo⟩ := evalArm_embed ctx embed arms tag (k + 1) _ _ _
      (mov.sub (fun _ m => m) (fun _ m => by simp [visits, resolved, got, m])) scope.2
      (fits.tick.push (by simpa only [okVal] using fine_get fits.fine got)) ran
    exact ⟨o'.pop, by simp only [ran', Option.map_some], by
      simpa only [visits, resolved', hG, val] using
        evalOut_cons (e := .matchEnum scrut arms) trivial
          ⟨eo.ran.pop (fits.tick.room.le (Nat.zero_le k)) (ExpList.evalArm_length ctx arms _ _ _ ran), eo.visits⟩⟩
  | .switch scrut cases arms dflt, k, small, big, out, mov, scope, fits, h => by
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> (try cases h)
    rename_i n found
    have hN := fits.holds.nat fits.room scope.1.1 found
    simp only [hN]
    split at h
    · rename_i i picked
      obtain ⟨out', ev, eo⟩ := evalArm_embed ctx embed arms i k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, picked, m]))
        scope.1.2 fits.tick h
      simpa only [visits, hN, picked] using ⟨out', ev, evalOut_cons (e := .switch scrut cases arms dflt) trivial eo⟩
    · rename_i none'
      obtain ⟨out', ev, eo⟩ := eval_embed ctx embed dflt k _ _ _
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, none', m]))
        scope.2 fits.tick h
      simpa only [visits, hN, none'] using ⟨out', ev, evalOut_cons (e := .switch scrut cases arms dflt) trivial eo⟩
  | .loop ty lo hi limit body, k, small, big, out, mov, scope, fits, h =>
    eval_embed_loop mov scope fits (fun i s b o goodBody fitsP ran =>
      eval_embed ctx embed body (k + 1) _ _ o ⟨fun sym m => mov.refFree sym (by simp [Exp.callees, m]), goodBody⟩
        ((Bool.and_eq_true _ _).mp scope).2 fitsP ran) h
/-- Arms run the same way in the caller's store, as `eval_embed` says of a term. -/
private theorem evalArm_embed (ctx : Ctx) (embed : Embed) :
    ∀ (arms : ExpList) (i k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx arms.callees (visitArm ctx arms i small) → inScopeArms k arms = true →
        embed.Fits k small big → arms.evalArm ctx i small = some out →
        ∃ out', arms.evalArm ctx i big = some out' ∧ embed.EvalOut ctx out (visitArm ctx arms i big) out'
  | .nil, _, _, _, _, _, _, _, _, h => by cases h
  | .cons arm _, 0, k, _, _, _, mov, scope, fits, h =>
    eval_embed ctx embed arm k _ _ _
      (mov.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m]))
      ((Bool.and_eq_true _ _).mp scope).1 fits h
  | .cons _ rest, i + 1, k, _, _, _, mov, scope, fits, h =>
    evalArm_embed ctx embed rest i k _ _ _
      (mov.sub (fun _ m => by simp [ExpList.callees, m]) (fun _ m => by simp [visitArm, m]))
      ((Bool.and_eq_true _ _).mp scope).2 fits h
end

end Millipede.Inline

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
    simp only [List.nil_append, Val.get, Option.bind_some]
    cases v.set b x <;> rfl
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
        simp only [Option.bind_some]
        cases u.set b x <;> rfl

/-- Decomposition of a successful `Val.set` on an aggregate at a non-empty selector. This is
proof-only evidence. -/
private structure ValSetCons (elems : List Val) (k : Nat) (rest : List Nat)
    (x v' elem elem' : Val) : Prop where
  /-- the original element at index `k` -/
  found : elems[k]? = some elem
  /-- updating `elem` at `rest` yields `elem'` -/
  set : elem.set rest x = some elem'
  /-- the updated aggregate replaces index `k` with `elem'` -/
  eq : v' = .agg (elems.set k elem')

private theorem Val.set_cons_some {elems : List Val} {k : Nat} {rest : List Nat} {x v' : Val}
    (h : Val.set (.agg elems) (k :: rest) x = some v') :
    ∃ elem elem', ValSetCons elems k rest x v' elem elem' := by
  simp only [Val.set] at h
  cases hk : elems[k]? <;> simp only [hk, reduceCtorEq] at h
  rename_i elem
  cases hs : elem.set rest x <;> simp only [hs, Option.some.injEq, reduceCtorEq] at h
  exact ⟨elem, _, ⟨hk, hs, h.symm⟩⟩

/-- A part just replaced reads as its replacement. -/
private theorem Val.get_set_self :
    ∀ (v : Val) (sel : List Nat) (x v' : Val), v.set sel x = some v' → v'.get sel = some x
  | _, [], _, _, h => by
    cases h
    rfl
  | .agg elems, k :: rest, x, v', h => by
    obtain ⟨elem, elem', res⟩ := Val.set_cons_some h
    rw [res.eq]
    simp only [Val.get, List.getElem?_set_self (List.getElem?_eq_some_iff.mp res.found).1]
    exact Val.get_set_self elem rest x elem' res.set
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h | .ref _,
    _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by cases h

/-- Replacing a part twice is replacing it with the second value. -/
private theorem Val.set_set_self :
    ∀ (v : Val) (sel : List Nat) (x y v' : Val), v.set sel x = some v' → v'.set sel y = v.set sel y
  | _, [], _, _, _, h => by
    cases h
    rfl
  | .agg elems, k :: rest, x, y, v', h => by
    obtain ⟨elem, elem', res⟩ := Val.set_cons_some h
    rw [res.eq]
    simp only [Val.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp res.found).1,
      res.found, Val.set_set_self elem rest x y elem' res.set]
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
      simp only [Option.bind_some]
      cases u.set b x <;> rfl

private theorem State.get_append {st : State} {root : Nat} {a b : List Nat} :
    st.get ⟨root, a ++ b⟩ = (st.get ⟨root, a⟩).bind (·.get b) := by
  simp only [State.get]
  cases st.cellAt root with
  | none => rfl
  | some cell => exact Val.get_append cell a b

private theorem cellAt_lt {st : State} {level : Nat} {v : Val} (h : st.cellAt level = some v) :
    level < st.cells.length := by
  simp only [State.cellAt] at h
  split at h <;>
    first
    | assumption
    | cases h

/-- Decomposition of a successful `State.set` at `path`, naming the old and new root cells and
the preserved state fields. This is proof-only evidence. -/
private structure CellSetResult (st st' : State) (path : Path) (v cell cell' : Val) : Prop where
  /-- the root cell in `st` before the write -/
  found : st.cellAt path.root = some cell
  /-- updating the root cell at `path.sel` produces `cell'` -/
  set : cell.set path.sel v = some cell'
  /-- `path.root` holds `cell'` in `st'` -/
  got : st'.cellAt path.root = some cell'
  /-- `st'.cells` updates only the entry for `path.root` -/
  cells : st'.cells = st.cells.set (st.cells.length - 1 - path.root) cell'
  /-- the world is unchanged -/
  world : st'.world = st.world
  /-- the step count is unchanged -/
  steps : st'.steps = st.steps

private theorem State.cellAt_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : ∃ cell cell', CellSetResult st st' path v cell cell' := by
  simp only [State.set] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h
  rename_i cell
  cases set : cell.set path.sel v <;> simp only [set, Option.some.injEq, reduceCtorEq] at h
  subst h
  have lt := cellAt_lt found
  refine ⟨cell, _, ⟨found, set, ?_, rfl, rfl, rfl⟩⟩
  simp only [State.cellAt, List.length_set, ite_eq_left lt]
  exact List.getElem?_set_self (by omega)

private theorem State.get_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.get path = some v := by
  obtain ⟨cell, cell', res⟩ := State.cellAt_set_self h
  simp only [State.get, res.got]
  exact Val.get_set_self cell path.sel v cell' res.set

private theorem State.set_set_self {st st' : State} {path : Path} {v w : Val}
    (h : st.set path v = some st') : st'.set path w = st.set path w := by
  obtain ⟨cell, cell', res⟩ := State.cellAt_set_self h
  simp only [State.set, res.got, res.found, Val.set_set_self cell path.sel v w cell' res.set,
    res.cells, List.length_set]
  cases cell.set path.sel w with
  | none => rfl
  | some c =>
    have hw := res.world
    have hs := res.steps
    obtain ⟨_, _, _⟩ := st'
    simp only at hw hs
    simp only [List.set_set, hw, hs]

public theorem cellAt_above {st : State} {above : List Val} {level : Nat}
    (lt : level < st.cells.length) :
    ({ st with cells := above ++ st.cells } : State).cellAt level = st.cellAt level := by
  simp only [State.cellAt, List.length_append, ite_eq_left lt,
    ite_eq_left (by omega : level < above.length + st.cells.length)]
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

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
  simp only [State.get, cellAt_above_eq cells (root_lt h)]
  exact h

/-- A path into the cells below writes them alike with more cells above them. -/
public theorem set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } := by
  obtain ⟨_, _, res⟩ := State.cellAt_set_self h
  have lt := cellAt_lt res.found
  simp only [State.set, cellAt_above_eq cells lt] at h ⊢
  split at h <;> try cases h
  split at h <;> cases h
  simp only [cells, List.length_append, Option.some.injEq, State.mk.injEq, and_true]
  rw [show
      above.length + st.cells.length - 1 - path.root =
        above.length + (st.cells.length - 1 - path.root)
      by omega,
    List.set_append_right _ _ (by omega)]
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

/-! ### Values -/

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

mutual
/-- A value without references does not move. -/
public theorem val_free (embed : Embed) : ∀ v : Val, refFree v = true → embed.val v = v
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => by
    simp only [val, vals_eq, Val.agg.injEq]
    exact vals_free embed elems h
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
  | [], _, _, ok, h => by
    cases h
    exact ok
  | k :: rest, .agg elems, u, ok, h => by
    simp only [Val.get] at h
    cases found : elems[k]? with
    | none => simp only [found, reduceCtorEq] at h
    | some elem =>
      rw [found] at h
      exact
        okVal_get embed rest elem u ((okVals_iff embed elems).mp ok _ (List.mem_of_getElem? found))
          h
  | _ :: _, .unit, _, _, h | _ :: _, .scalar .., _, _, h | _ :: _, .enum .., _, _, h | _ :: _,
    .ref _, _, _, h | _ :: _, .slice .., _, _, h => by cases h

/-- Replacing a part of such a value by such a value gives such a value. -/
private theorem okVal_set (embed : Embed) :
    ∀ (sel : List Nat) (v new u : Val),
      embed.okVal v = true → embed.okVal new = true → v.set sel new = some u → embed.okVal u = true
  | [], _, _, _, _, okNew, h => by
    cases h
    exact okNew
  | k :: rest, .agg elems, new, u, ok, okNew, h => by
    have all := (okVals_iff embed elems).mp ok
    obtain ⟨elem, elem', res⟩ := Val.set_cons_some h
    rw [res.eq]
    have okElem :=
      okVal_set embed rest elem new elem' (all _ (List.mem_of_getElem? res.found)) okNew res.set
    refine (okVals_iff embed _).mpr fun x m => (List.mem_or_eq_of_mem_set m).elim (all x) ?_
    intro hEq
    rw [hEq]
    exact okElem
  | _ :: _, .unit, _, _, _, _, h | _ :: _, .scalar .., _, _, _, _, h | _ :: _, .enum .., _, _, _, _,
    h | _ :: _, .ref _, _, _, _, _, h | _ :: _, .slice .., _, _, _, _, h => by cases h

/-! ### The frame's cells -/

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
  | _ :: vs, 0, v, h => by
    cases h
    rfl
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

public theorem Low.length {embed : Embed} {small : State} {low : List Val}
    (h : embed.Low small low) : low.length = embed.below.length := by
  cases hw : embed.window with
  | none =>
    simp only [Low, hw] at h
    rw [h]
  | some w =>
    simp only [Low, hw] at h
    obtain ⟨_, _, lw⟩ := h
    simpa using State.set_length lw.set

/-- `Low` reads only the window's cell. -/
public theorem Low.congr {embed : Embed} {small small' : State} {low : List Val}
    (h : embed.Low small low)
    (same : ∀ w, embed.window = some w → small'.cellAt w.level = small.cellAt w.level) :
    embed.Low small' low := by
  cases hw : embed.window with
  | none => simpa [Low, hw] using h
  | some w =>
    simp only [Low, hw] at h ⊢
    obtain ⟨elems, arr, lw⟩ := h
    exact ⟨elems, arr, ⟨(same w hw).trans lw.cell, lw.len, lw.got, lw.fits, lw.set⟩⟩

/-- The caller's array lies in the cells below the frame. -/
private theorem Low.array_lt {embed : Embed} {small : State} {low : List Val} {w : Window}
    (h : embed.Low small low) (hw : embed.window = some w) : w.array.root < embed.below.length := by
  simp only [Low, hw] at h
  obtain ⟨_, _, lw⟩ := h
  exact root_lt lw.got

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
  have lowLen := lowOk.length
  simp only [State.cellAt, cells, List.length_append, frame_length, lowLen]
  by_cases lt : level < small.cells.length
  · have hlt :
      small.cells.length + embed.below.length - 1 - (level + embed.below.length) <
        (embed.frame small.cells).length := by
      simp
      omega
    rw [ite_eq_left (by omega), ite_eq_left lt, List.getElem?_append_left hlt,
      show
        small.cells.length + embed.below.length - 1 - (level + embed.below.length) =
          small.cells.length - 1 - level
        by omega]
    have hv :=
      List.getElem?_eq_getElem (l := small.cells) (i := small.cells.length - 1 - level) (by omega)
    rw [frame_getElem embed _ _ _ hv, hv,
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
  have free : embed.at? small.cells.length = none :=
    at?_none_of_lt fun w hw => by
      have := room w hw
      omega
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.push, cells, frame, free, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
  · rw [Borrow.NoAlias.cellAt_push,
      ite_eq_right
        (by
          have := room w hw
          omega)]

public theorem Holds.pop {embed : Embed} {small big : State} (holds : embed.Holds small big)
    (room : embed.Room 1 small) (nonempty : small.cells ≠ []) : embed.Holds small.pop big.pop := by
  obtain ⟨low, cells, lowOk⟩ := holds.cells
  obtain ⟨v, rest, hs⟩ := List.exists_cons_of_ne_nil nonempty
  have back : small = small.pop.push v := by
    obtain ⟨c, w, s⟩ := small
    simp only at hs
    simp only [hs, State.pop, State.push, List.tail_cons]
  refine ⟨⟨low, ?_, lowOk.congr fun w hw => ?_⟩, holds.world, holds.steps⟩
  · simp only [State.pop, cells, hs, frame, List.cons_append, List.tail_cons]
  · have := room w hw
    rw [back, Borrow.NoAlias.cellAt_push,
      ite_eq_right
        (by
          simp only [State.pop, hs, List.tail_cons, List.length_cons] at this ⊢
          omega)]
    simp only [State.pop, State.push, hs, List.tail_cons]

/-- A frame state paired with a caller store state satisfying `Embed.Holds`. This is a mix of
data and proof. -/
private structure HoldsPair where
  /-- the embedding relating the two stores -/
  embed : Embed
  /-- the callee's frame state -/
  small : State
  /-- the caller's store state -/
  big : State
  /-- the caller's store holds the frame -/
  holds : embed.Holds small big

/-- A `HoldsPair` at scope depth `k` and target word width `width`, carrying `Room`. This is a
mix of data and proof. -/
private structure EmbedScope where
  /-- the target word width -/
  width : Width
  /-- the embedding relating the two stores -/
  embed : Embed
  /-- the number of variables in scope -/
  k : Nat
  /-- the callee's frame state -/
  small : State
  /-- the caller's store state -/
  big : State
  /-- the caller's store holds the frame -/
  holds : embed.Holds small big
  /-- the window's cell lies below the `k` in-scope variables -/
  room : embed.Room k small

private theorem EmbedScope.atom (s : EmbedScope) {a : Atom} {v : Val}
    (scope : inScopeAtom s.k a = true) (h : a.eval s.width s.small.cells = some v) :
    a.eval s.width s.big.cells = some (s.embed.val v) := by
  obtain ⟨low, cells, _⟩ := s.holds.cells
  cases a with
  | var idx =>
    simp only [inScopeAtom, decide_eq_true_eq] at scope
    simp only [Atom.eval] at h ⊢
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have hlt : idx < (s.embed.frame s.small.cells).length := by
      simp only [frame_length]
      omega
    rw [cells, List.getElem?_append_left hlt, frame_getElem s.embed _ _ _ h]
    simp only [at?_var s.room scope, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | lit ty value =>
    simp only [Atom.eval] at h ⊢
    split at h <;> cases h
    simp only [ite_eq_left ‹_›]
    rfl
  | unit =>
    cases h
    rfl

private theorem EmbedScope.scalar (s : EmbedScope) {a : Atom} {ty : Scalar} {n : Nat}
    (scope : inScopeAtom s.k a = true) (h : a.evalScalar s.width s.small.cells ty = some n) :
    a.evalScalar s.width s.big.cells ty = some n := by
  simp only [Atom.evalScalar] at h ⊢
  split at h <;> try cases h
  rw [s.atom scope ‹_›]
  simp only [val]
  exact h

private theorem EmbedScope.nat (s : EmbedScope) {a : Atom} {n : Nat}
    (scope : inScopeAtom s.k a = true) (h : a.evalNat s.width s.small.cells = some n) :
    a.evalNat s.width s.big.cells = some n := by
  simp only [Atom.evalNat] at h ⊢
  split at h <;> cases h
  rw [s.atom scope ‹_›]
  rfl

private theorem EmbedScope.mapM (s : EmbedScope) :
    ∀ {as : List Atom} {vs : List Val},
      as.all (inScopeAtom s.k) = true →
        as.mapM (Atom.eval s.width s.small.cells) = some vs →
        as.mapM (Atom.eval s.width s.big.cells) = some (vs.map s.embed.val)
  | [], vs, _, h => by
    cases h
    rfl
  | a :: as, vs, scope, h => by
    simp only [List.all_cons, Bool.and_eq_true] at scope
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨v, found, hRest⟩ := h
    obtain ⟨rest, more, rfl⟩ := hRest
    exact ⟨_, s.atom scope.1 found, _, s.mapM scope.2 more, rfl⟩

/-! ### Values the frame holds -/

/-- A state paired with its `Embed.Fine` invariant. This is a mix of data and proof. -/
private structure FineState where
  /-- the embedding -/
  embed : Embed
  /-- the frame state -/
  st : State
  /-- no cell in `st` names the window's cell as a whole -/
  fine : embed.Fine st

private theorem fine_cellAt {embed : Embed} {st : State} (fine : embed.Fine st) {level : Nat}
    {v : Val} (h : st.cellAt level = some v) : embed.okVal v = true := by
  simp only [State.cellAt] at h
  split at h
  · exact fine v (List.mem_of_getElem? h)
  · cases h

private theorem fine_get {embed : Embed} {st : State} (fine : embed.Fine st) {p : Path} {v : Val}
    (h : st.get p = some v) : embed.okVal v = true := by
  simp only [State.get] at h
  split at h
  · exact okVal_get embed _ _ _ (fine_cellAt fine ‹_›) h
  · cases h

private theorem fine_atom (fs : FineState) {width : Width} {a : Atom} {v : Val}
    (h : a.eval width fs.st.cells = some v) : fs.embed.okVal v = true := by
  cases a with
  | var idx => exact fs.fine v (List.mem_of_getElem? h)
  | lit ty value =>
    simp only [Atom.eval] at h
    split at h <;> cases h
    rfl
  | unit =>
    cases h
    rfl

public theorem Fine.push {embed : Embed} {st : State} (fine : embed.Fine st) {v : Val}
    (ok : embed.okVal v = true) : embed.Fine (st.push v) := by
  intro x member
  simp only [State.push, List.mem_cons] at member
  rcases member with rfl | member
  · exact ok
  · exact fine x member

public theorem Fine.pop {embed : Embed} {st : State} (fine : embed.Fine st) : embed.Fine st.pop :=
  fun x member => fine x (List.mem_of_mem_tail member)

private theorem FineState.set (fs : FineState) {st' : State} {p : Path} {v : Val}
    (ok : fs.embed.okVal v = true) (h : fs.st.set p v = some st') : fs.embed.Fine st' := by
  obtain ⟨cell, cell', res⟩ := State.cellAt_set_self h
  intro x member
  rw [res.cells] at member
  rcases List.mem_or_eq_of_mem_set member with member | rfl
  · exact fs.fine x member
  · exact okVal_set fs.embed p.sel cell v x (fine_cellAt fs.fine res.found) ok res.set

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
  unfold offset
  split <;> simp_all [whole]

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

/-- Outcome of writing a value at a readable path: the write succeeds and preserves world and
steps. This is proof-only evidence. -/
private structure _root_.Millipede.Inline.State.SetOfGet (st : State) (p : Path) (x : Val)
    (st' : State) : Prop where
  /-- the write succeeds and produces `st'` -/
  set : st.set p x = some st'
  /-- the world is unchanged -/
  world : st'.world = st.world
  /-- the step count is unchanged -/
  steps : st'.steps = st.steps

private theorem _root_.Millipede.Inline.State.set_of_get {st : State} {p : Path} {u : Val}
    (h : st.get p = some u) (x : Val) : ∃ st', State.SetOfGet st p x st' := by
  simp only [State.get] at h
  cases found : st.cellAt p.root with
  | none => simp [found] at h
  | some cell =>
    simp only [found] at h
    obtain ⟨c', set⟩ := Val.set_of_get cell p.sel u x h
    exact
      ⟨{ st with cells := st.cells.set (st.cells.length - 1 - p.root) c' },
        ⟨by simp [State.set, found, set], rfl, rfl⟩⟩

public theorem getElem?_run {α : Type} {arr mid tail : List α} {s k : Nat} (fits : s ≤ arr.length)
    (lt : k < mid.length) : (arr.take s ++ mid ++ tail)[s + k]? = mid[k]? := by
  have short : (arr.take s).length = s := by
    simp
    omega
  have hlt : s + k < (arr.take s ++ mid).length := by
    simp only [List.length_append]
    omega
  rw [List.getElem?_append_left hlt, List.getElem?_append_right (by omega), short,
    Nat.add_sub_cancel_left]

private theorem set_run {α : Type} {arr mid tail : List α} {s k : Nat} {x : α}
    (fits : s ≤ arr.length) (lt : k < mid.length) :
    (arr.take s ++ mid ++ tail).set (s + k) x = arr.take s ++ mid.set k x ++ tail := by
  have short : (arr.take s).length = s := by
    simp
    omega
  have hlt : s + k < (arr.take s ++ mid).length := by
    simp only [List.length_append]
    omega
  rw [List.set_append_left _ _ hlt, List.set_append_right _ _ (by omega), short,
    Nat.add_sub_cancel_left]

private theorem State.cellAt_set_ne {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') {level : Nat} (ne : level ≠ path.root) :
    st'.cellAt level = st.cellAt level := by
  obtain ⟨_, _, res⟩ := State.cellAt_set_self h
  have lt := cellAt_lt res.found
  simp only [State.cellAt, res.cells, List.length_set]
  split
  · rw [List.getElem?_set_ne (by omega)]
  · rfl

/-- Writing the window's cell leaves the frame in the caller's store as it was. -/
private theorem frame_set_window {embed : Embed} {cells : List Val} {idx : Nat} {v : Val}
    (lt : idx < cells.length) (atw : (embed.at? (cells.length - 1 - idx)).isSome = true) :
    embed.frame (cells.set idx v) = embed.frame cells := by
  rw [frame_set embed cells idx v lt, ite_eq_left atw]
  have got := frame_getElem embed cells idx _ (List.getElem?_eq_getElem lt)
  rw [ite_eq_left atw] at got
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  split <;> simp_all

/-- Parameters for reading or writing a non-empty selector inside window `w`. This is a mix of
data and proof. -/
private structure WindowAccess (embed : Embed) where
  /-- the window being accessed -/
  w : Window
  /-- `embed.window` is `some w` -/
  hw : embed.window = some w
  /-- the leading element index inside the window -/
  k : Nat
  /-- the remaining selector inside that element -/
  rest : List Nat

private theorem HoldsPair.getWindow (hp : HoldsPair) (wa : WindowAccess hp.embed) {v : Val}
    (h : hp.small.get ⟨wa.w.level, wa.k :: wa.rest⟩ = some v) :
    hp.big.get (hp.embed.path ⟨wa.w.level, wa.k :: wa.rest⟩) = some (hp.embed.val v) := by
  obtain ⟨low, cells, lowOk⟩ := hp.holds.cells
  simp only [Low, wa.hw] at lowOk
  obtain ⟨elems, arr, lw⟩ := lowOk
  simp only [State.get, lw.cell, Val.get] at h
  cases found : elems[wa.k]? <;> simp only [found, reduceCtorEq] at h
  have klt := (List.getElem?_eq_some_iff.mp found).1
  have sle : wa.w.start ≤ arr.length := by
    have hlen := lw.len
    rcases lw.fits with z | le <;> omega
  have atw : hp.embed.at? wa.w.level = some wa.w := at?_eq_some.mpr ⟨wa.hw, rfl⟩
  simp only [path, atw, shiftSel]
  refine get_above (st := ⟨low, [], 0⟩) (above := hp.embed.frame hp.small.cells) cells ?_
  rw [State.get_append, State.get_set_self lw.set]
  simp only [Option.bind_some, Val.get]
  rw [getElem?_run (mid := elems.map hp.embed.val) sle (by simpa only [List.length_map] using klt)]
  simp only [List.getElem?_map, found, Option.map_some, get_val, h]

/-- Specification for replacing the window cell's elements with `elems'` in `small'`. This is a
mix of data and proof. -/
private structure WindowReplace (hp : HoldsPair) (small' : State) where
  /-- the active window -/
  w : Window
  /-- `hp.embed.window` is `some w` -/
  hw : hp.embed.window = some w
  /-- the window cell's old elements -/
  elems : List Val
  /-- the caller's array in `hp.embed.below` -/
  arr : List Val
  /-- the window cell's replacement elements -/
  elems' : List Val
  /-- the window cell held `elems` in `hp.small` -/
  cell : hp.small.cellAt w.level = some (.agg elems)
  /-- the caller's array in `hp.embed.below` holds `arr` -/
  got : (⟨hp.embed.below, [], 0⟩ : State).get w.array = some (.agg arr)
  /-- the window run fits in `arr`, or is empty -/
  fits : w.len = 0 ∨ w.start + w.len ≤ arr.length
  /-- the window cell holds `elems'` in `small'` -/
  got' : small'.cellAt w.level = some (.agg elems')
  /-- `elems'` has length `w.len` -/
  len' : elems'.length = w.len
  /-- `small'.cells` updates only the window's cell -/
  cells' : small'.cells = hp.small.cells.set (hp.small.cells.length - 1 - w.level) (.agg elems')
  /-- the world is unchanged -/
  world' : small'.world = hp.small.world
  /-- the step count is unchanged -/
  steps' : small'.steps = hp.small.steps

private theorem HoldsPair.replaceWindow {hp : HoldsPair} {small' : State}
    (wr : WindowReplace hp small') :
    ∃ low'',
      (⟨hp.embed.below, [], 0⟩ : State).set wr.w.array
            (.agg
              (wr.arr.take wr.w.start ++ wr.elems'.map hp.embed.val ++
                wr.arr.drop (wr.w.start + wr.w.len))) =
          some ⟨low'', [], 0⟩ ∧
        hp.embed.Holds small' { hp.big with cells := hp.embed.frame hp.small.cells ++ low'' } := by
  obtain ⟨stLow, setRes⟩ :=
    State.set_of_get wr.got
      (.agg
        (wr.arr.take wr.w.start ++ wr.elems'.map hp.embed.val ++
          wr.arr.drop (wr.w.start + wr.w.len)))
  rcases stLow with ⟨low'', world'', steps''⟩
  have hw'' : world'' = [] := setRes.world
  have hs'' : steps'' = 0 := setRes.steps
  subst hw'' hs''
  refine
    ⟨low'', setRes.set,
      ⟨⟨low'', ?_, ?_⟩, by simp only [wr.world', hp.holds.world], by
        simp only [wr.steps', hp.holds.steps]⟩⟩
  · have lt := cellAt_lt wr.cell
    have atw : hp.embed.at? wr.w.level = some wr.w := at?_eq_some.mpr ⟨wr.hw, rfl⟩
    have hidx : hp.small.cells.length - 1 - wr.w.level < hp.small.cells.length := by omega
    have hatw :
      (hp.embed.at? (hp.small.cells.length - 1 - (hp.small.cells.length - 1 - wr.w.level))).isSome =
        true := by
      rw [show hp.small.cells.length - 1 - (hp.small.cells.length - 1 - wr.w.level) = wr.w.level by
          omega,
        atw]
      rfl
    rw [wr.cells', frame_set_window hidx hatw]
  · simp only [Low, wr.hw]
    exact ⟨_, wr.arr, ⟨wr.got', wr.len', wr.got, wr.fits, setRes.set⟩⟩

private theorem HoldsPair.setWindow (hp : HoldsPair) (wa : WindowAccess hp.embed) {small' : State}
    {v : Val} (h : hp.small.set ⟨wa.w.level, wa.k :: wa.rest⟩ v = some small') :
    ∃ big',
      hp.big.set (hp.embed.path ⟨wa.w.level, wa.k :: wa.rest⟩) (hp.embed.val v) = some big' ∧
        hp.embed.Holds small' big' := by
  obtain ⟨low, cells, lowOk⟩ := hp.holds.cells
  simp only [Low, wa.hw] at lowOk
  obtain ⟨elems, arr, lw⟩ := lowOk
  obtain ⟨c, c', res⟩ := State.cellAt_set_self h
  have hfound := res.found
  simp only [lw.cell, Option.some.injEq] at hfound
  subst hfound
  obtain ⟨e, e', vres⟩ := Val.set_cons_some res.set
  have hceq := vres.eq
  subst hceq
  have klt := (List.getElem?_eq_some_iff.mp vres.found).1
  have sle : wa.w.start ≤ arr.length := by
    have hlen := lw.len
    rcases lw.fits with z | le <;> omega
  have atw : hp.embed.at? wa.w.level = some wa.w := at?_eq_some.mpr ⟨wa.hw, rfl⟩
  let wr : WindowReplace hp small' :=
    { w := wa.w, hw := wa.hw, elems, arr, elems' := elems.set wa.k e', cell := lw.cell,
      got := lw.got, fits := lw.fits, got' := res.got,
      len' := by simp only [List.length_set, lw.len], cells' := res.cells, world' := res.world,
      steps' := res.steps }
  obtain ⟨low'', set'', holds'⟩ := hp.replaceWindow wr
  have lowSet :
    (⟨low, [], 0⟩ : State).set ⟨wa.w.array.root, wa.w.array.sel ++ (wa.w.start + wa.k) :: wa.rest⟩
        (hp.embed.val v) =
      some ⟨low'', [], 0⟩ := by
    have klt' : wa.k < (elems.map hp.embed.val).length := by simpa only [List.length_map] using klt
    rw [State.set_append, State.get_set_self lw.set]
    simp only [Option.bind_some, Val.set]
    rw [getElem?_run sle klt']
    simp only [List.getElem?_map, vres.found, Option.map_some, set_val, vres.set, Option.bind_some]
    rw [set_run sle klt', ← List.map_set, State.set_set_self lw.set, ← set'']
  refine ⟨_, ?_, holds'⟩
  simp only [path, atw, shiftSel]
  exact set_above (st := ⟨low, [], 0⟩) cells lowSet

private theorem HoldsPair.get (hp : HoldsPair) {p : Path} {v : Val} (h : hp.small.get p = some v)
    (notWhole : hp.embed.whole p = false) :
    hp.big.get (hp.embed.path p) = some (hp.embed.val v) := by
  cases atp : hp.embed.at? p.root with
  | none =>
    simp only [path, atp, State.get, hp.holds.cellAt atp] at h ⊢
    cases found : hp.small.cellAt p.root with
    | none => simp only [found, reduceCtorEq] at h
    | some cell =>
      simp only [found] at h
      simp only [get_val, h, Option.map_some]
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp
    obtain ⟨root, sel⟩ := p
    simp only at lvl
    subst lvl
    cases sel with
    | nil =>
      simp only [whole, atp, Option.isSome_some, List.isEmpty_nil, Bool.and_self,
        Bool.true_eq_false] at notWhole
    | cons k rest => exact hp.getWindow ⟨w, hw, k, rest⟩ h

private theorem HoldsPair.set (hp : HoldsPair) {small' : State} {p : Path} {v : Val}
    (h : hp.small.set p v = some small') (notWhole : hp.embed.whole p = false) :
    ∃ big',
      hp.big.set (hp.embed.path p) (hp.embed.val v) = some big' ∧ hp.embed.Holds small' big' := by
  cases atp : hp.embed.at? p.root with
  | none =>
    obtain ⟨low, cells, lowOk⟩ := hp.holds.cells
    have lowLen := lowOk.length
    obtain ⟨cell, cell', res⟩ := State.cellAt_set_self h
    have lt := cellAt_lt res.found
    have bigAt := hp.holds.cellAt atp
    rw [res.found] at bigAt
    simp only [path, atp, State.set, bigAt, Option.map_some, set_val, res.set]
    refine
      ⟨_, rfl, ⟨low, ?_, lowOk.congr fun w hw => State.cellAt_set_ne h ?_⟩, by
        simp only [res.world, hp.holds.world], by simp only [res.steps, hp.holds.steps]⟩
    · simp only [cells, res.cells, List.length_append, frame_length, lowLen]
      have hsub : hp.small.cells.length - 1 - p.root < (hp.embed.frame hp.small.cells).length := by
        simp only [frame_length]
        omega
      rw [show
          hp.small.cells.length + hp.embed.below.length - 1 - (p.root + hp.embed.below.length) =
            hp.small.cells.length - 1 - p.root
          by omega,
        List.set_append_left _ _ hsub, frame_set hp.embed _ _ _ (by omega),
        show hp.small.cells.length - 1 - (hp.small.cells.length - 1 - p.root) = p.root by omega,
        atp]
      rfl
    · intro same
      rw [← same] at atp
      simp only [at?_eq_some.mpr ⟨hw, rfl⟩, reduceCtorEq] at atp
  | some w =>
    obtain ⟨hw, lvl⟩ := at?_eq_some.mp atp
    obtain ⟨root, sel⟩ := p
    simp only at lvl
    subst lvl
    cases sel with
    | nil =>
      simp only [whole, atp, Option.isSome_some, List.isEmpty_nil, Bool.and_self,
        Bool.true_eq_false] at notWhole
    | cons k rest => exact hp.setWindow ⟨w, hw, k, rest⟩ h

/-- A place in scope resolves in the caller's store to the moved path, which never names the
window's cell as a whole. -/
private theorem EmbedScope.resolve (s : EmbedScope) (fine : s.embed.Fine s.small) :
    ∀ {p : Place} {path : Path},
      inScopePlace s.k p = true →
        p.resolve s.width s.small = some path →
        p.resolve s.width s.big = some (s.embed.path path) ∧ s.embed.whole path = false
  | .var idx, path, scope, h => by
    simp only [inScopePlace, decide_eq_true_eq] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    obtain ⟨low, cells, lowOk⟩ := s.holds.cells
    have lowLen := lowOk.length
    have free := at?_var s.room scope
    simp only [cells, List.length_append, frame_length, lowLen]
    rw [ite_eq_left (by omega)]
    refine ⟨?_, by simp only [whole, free, Option.isSome_none, Bool.false_and]⟩
    simp only [Embed.path, free, Option.some.injEq, Path.mk.injEq, and_true]
    omega
  | .field base k', path, scope, h => by
    simp only [inScopePlace] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> cases h
    obtain ⟨found', notWhole⟩ := s.resolve fine scope ‹_›
    rw [found']
    exact ⟨by rw [path_field notWhole], whole_extend s.embed _ k'⟩
  | .deref base, path, scope, h => by
    simp only [inScopePlace] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> (try cases h)
    obtain ⟨found', notWhole⟩ := s.resolve fine scope ‹_›
    rw [found']
    dsimp only
    split at h <;> (try cases h)
    rename_i _ got
    let hp : HoldsPair := ⟨s.embed, s.small, s.big, s.holds⟩
    rw [hp.get got notWhole]
    exact ⟨rfl, by simpa [okVal] using fine_get fine got⟩
  | .index base a, path, scope, h => by
    simp only [inScopePlace, Bool.and_eq_true] at scope
    simp only [Place.resolve] at h ⊢
    split at h <;> (try cases h)
    rename_i p0 i found index
    obtain ⟨found', notWhole⟩ := s.resolve fine scope.1 found
    rw [found', s.scalar scope.2 index]
    dsimp only
    let hp : HoldsPair := ⟨s.embed, s.small, s.big, s.holds⟩
    split at h <;> (try cases h)
    · rw [hp.get ‹_› notWhole]
      simp only [val, vals_eq, List.length_map]
      split at h <;> cases h
      rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_field notWhole], whole_extend s.embed p0 i⟩
    · rename_i array start len got
      rw [hp.get got notWhole]
      simp only [val]
      split at h <;> cases h
      rw [ite_eq_left ‹_›]
      exact ⟨by rw [path_index, Nat.add_assoc], whole_extend s.embed array (start + i)⟩

private theorem isPrefixOf_append :
    ∀ (l a b : List Nat), (l ++ a).isPrefixOf (l ++ b) = a.isPrefixOf b
  | [], _, _ => rfl
  | _ :: l, a, b => by simp [isPrefixOf_append l a b]

/-- Two paths that are apart stay apart in the caller's store. -/
private theorem HoldsPair.disjoint (hp : HoldsPair) {p q : Path} (pNot : hp.embed.whole p = false)
    (qNot : hp.embed.whole q = false) (apart : p.disjoint q = true) :
    (hp.embed.path p).disjoint (hp.embed.path q) = true := by
  obtain ⟨low, _, lowOk⟩ := hp.holds.cells
  have below : ∀ w, hp.embed.window = some w → w.array.root < hp.embed.below.length := fun w hw =>
    lowOk.array_lt hw
  obtain ⟨pr, ps⟩ := p
  obtain ⟨qr, qs⟩ := q
  simp only [Path.disjoint, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.or_eq_false_iff, path] at apart ⊢
  cases ap : hp.embed.at? pr <;> cases aq : hp.embed.at? qr
  · simp only
    exact apart.elim (fun ne => .inl (by omega)) .inr
  · obtain ⟨hw, _⟩ := at?_eq_some.mp aq
    left
    have := below _ hw
    simp only
    omega
  · obtain ⟨hw, _⟩ := at?_eq_some.mp ap
    left
    have := below _ hw
    simp only
    omega
  · obtain ⟨hw, lp⟩ := at?_eq_some.mp ap
    obtain ⟨hw', lq⟩ := at?_eq_some.mp aq
    rw [hw] at hw'
    cases hw'
    right
    simp only [whole, ap, aq, Option.isSome_some, Bool.true_and,
      List.isEmpty_eq_false_iff] at pNot qNot
    rcases apart with ne | h
    · omega
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil pNot
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil qNot
    simpa [shiftSel, isPrefixOf_append, List.isPrefixOf] using h

/-! ### Calls -/

private theorem take_drop_run {α : Type} {arr mid tail : List α} {s start len : Nat}
    (fits : s ≤ arr.length) (inside : start + len ≤ mid.length) :
    ((arr.take s ++ mid ++ tail).drop (s + start)).take len = (mid.drop start).take len := by
  have short : (arr.take s).length = s := by
    simp only [List.length_take]
    omega
  have hlen : len ≤ (mid.drop start).length := by
    simp only [List.length_drop]
    omega
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), short,
    Nat.add_sub_cancel_left, List.nil_append, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length hlen]

/-- The window, caller's low store, and caller's underlying array for a whole-window slice. This is
data. -/
private structure WindowArr where
  /-- the active window -/
  w : Window
  /-- the low portion of the caller's store -/
  low : List Val
  /-- the caller's array elements in `embed.below` -/
  arr : List Val

/-- A slice of the window cell unpacked into its window, caller array, and low-store witness. This
is proof-only evidence. -/
private structure WindowArray (hp : HoldsPair) (array : Path) (start len : Nat) (elems : List Val)
    (a : WindowArr) : Prop where
  /-- `hp.embed.window` is `some a.w` -/
  hw : hp.embed.window = some a.w
  /-- `array` names the window cell as a whole -/
  arrEq : array = ⟨a.w.level, []⟩
  /-- `hp.embed.at? a.w.level` is `some a.w` -/
  atw : hp.embed.at? a.w.level = some a.w
  /-- the slice lies inside the window -/
  inWindow : start + len ≤ a.w.len
  /-- `elems` has length `a.w.len` -/
  lenEq : elems.length = a.w.len
  /-- the window cell holds `elems` in `hp.small` -/
  cell : hp.small.cellAt a.w.level = some (.agg elems)
  /-- `hp.big.cells` splits into the moved frame and `a.low` -/
  cells : hp.big.cells = hp.embed.frame hp.small.cells ++ a.low
  /-- the caller's array in `hp.embed.below` holds `a.arr` -/
  gotA : (⟨hp.embed.below, [], 0⟩ : State).get a.w.array = some (.agg a.arr)
  /-- the window fits in `a.arr`, or is empty -/
  fits : a.w.len = 0 ∨ a.w.start + a.w.len ≤ a.arr.length
  /-- splicing the moved `elems` into `a.arr` produces `a.low` -/
  set :
    (⟨hp.embed.below, [], 0⟩ : State).set a.w.array
        (.agg
          (a.arr.take a.w.start ++ elems.map hp.embed.val ++ a.arr.drop (a.w.start + a.w.len))) =
      some ⟨a.low, [], 0⟩

/-- Premises identifying a whole-window slice read in `hp.small`. This is proof-only evidence. -/
private structure WindowSlicePrem (hp : HoldsPair) (array : Path) (start len : Nat)
    (elems : List Val) : Prop where
  /-- the slice value is well-formed for `hp.embed` -/
  ok : hp.embed.okVal (.slice array start len) = true
  /-- `array` names the window cell as a whole -/
  wh : hp.embed.whole array = true
  /-- reading `array` in `hp.small` yields `elems` -/
  got : hp.small.get array = some (.agg elems)

private theorem HoldsPair.windowArray {hp : HoldsPair} {array : Path} {start len : Nat}
    {elems : List Val} (prem : WindowSlicePrem hp array start len elems) :
    ∃ a, WindowArray hp array start len elems a := by
  obtain ⟨root, sel⟩ := array
  have wh := prem.wh
  have ok := prem.ok
  have got := prem.got
  simp only [whole, Bool.and_eq_true, Option.isSome_iff_exists, List.isEmpty_iff] at wh
  obtain ⟨⟨w, atw⟩, selNil⟩ := wh
  obtain ⟨hw, lvl⟩ := at?_eq_some.mp atw
  subst lvl selNil
  simp only [okVal, atw, decide_eq_true_eq] at ok
  obtain ⟨low, cells, lowOk⟩ := hp.holds.cells
  simp only [Low, hw] at lowOk
  obtain ⟨elems', arr, lw⟩ := lowOk
  have hcell := lw.cell
  simp only [State.get, hcell, Val.get, Option.some.injEq, Val.agg.injEq] at got
  subst got
  exact ⟨⟨w, low, arr⟩, ⟨hw, rfl, atw, ok, lw.len, hcell, cells, lw.got, lw.fits, lw.set⟩⟩

private theorem HoldsPair.passArg (hp : HoldsPair) {ty : Ty} {v x : Val}
    (ok : hp.embed.okVal v = true) (h : hp.small.passArg ty v = some x) :
    hp.big.passArg ty (hp.embed.val v) = some (hp.embed.val x) := by
  cases byRef : ty.isByRef
  · simp only [State.passArg, byRef, Option.some.injEq] at h ⊢
    rw [h]
  cases v with
  | ref target =>
    simp only [State.passArg, byRef, val] at h ⊢
    exact hp.get h (by simpa [okVal] using ok)
  | slice array start len =>
    simp only [State.passArg, byRef, val] at h ⊢
    split at h
    case h_2 => cases h
    rename_i elems got
    cases h
    cases wh : hp.embed.whole array
    · rw [hp.get got wh, offset_of_whole wh]
      simp only [val, vals_eq, Nat.zero_add, List.map_drop, List.map_take]
    obtain ⟨a, wa⟩ := hp.windowArray ⟨ok, wh, got⟩
    rcases a with ⟨w, low, arr⟩
    have hArrEq := wa.arrEq
    subst hArrEq
    have wholeArr : (⟨low, [], 0⟩ : State).get w.array = some _ := State.get_set_self wa.set
    simp only [path, offset, wa.atw, shiftSel, List.append_nil]
    rw [get_above (st := ⟨low, [], 0⟩) wa.cells wholeArr]
    simp only [val, vals_eq, Option.some.injEq, Val.agg.injEq]
    have hIn := wa.inWindow
    have hLen := wa.lenEq
    dsimp only at hIn hLen
    rcases wa.fits with z | le
    · dsimp only at z
      have : len = 0 := by omega
      simp only [this, List.take_zero, List.map_nil]
    · dsimp only at le
      have hInside : start + len ≤ (elems.map hp.embed.val).length := by
        simp only [List.length_map]
        omega
      rw [take_drop_run (by omega) hInside, List.map_take, List.map_drop]
  | _ =>
    simp only [State.passArg, byRef] at h
    cases h

private theorem splice_run {α : Type} {arr mid tail new : List α} {s start len : Nat}
    (fits : mid.length = 0 ∨ s ≤ arr.length) (inside : start + len ≤ mid.length)
    (newLen : new.length = len) :
    (arr.take s ++ mid ++ tail).take (s + start) ++ new ++
        (arr.take s ++ mid ++ tail).drop (s + start + len) =
      arr.take s ++ (mid.take start ++ new ++ mid.drop (start + len)) ++ tail := by
  rcases fits with empty | le
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    obtain rfl : start = 0 := by
      simp only [List.length_nil] at inside
      omega
    obtain rfl : len = 0 := by
      simp only [List.length_nil] at inside
      omega
    obtain rfl := List.eq_nil_of_length_eq_zero newLen
    simp [List.take_append_drop]
  · have short : (arr.take s).length = s := by
      simp only [List.length_take]
      omega
    rw [List.append_assoc (arr.take s), List.take_append, List.drop_append, short,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
      show s + start + len - s = start + len by omega, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
    simp

private theorem okVal_splice {embed : Embed} {elems new : List Val} {start len : Nat}
    (old : embed.okVal (.agg elems) = true) (fresh : embed.okVal (.agg new) = true) :
    embed.okVal (.agg (elems.take start ++ new ++ elems.drop (start + len))) = true := by
  simp only [okVal, okVals_iff] at old fresh ⊢
  intro x member
  simp only [List.mem_append] at member
  rcases member with (member | member) | member
  · exact old x (List.mem_of_mem_take member)
  · exact fresh x member
  · exact old x (List.mem_of_mem_drop member)

/-- Invariants preserved after writing back an exclusive argument or parameter list: the caller's
store still holds the frame and no frame cell names the window as a whole. This is proof-only
evidence. -/
private structure WriteResult (embed : Embed) (small' big' : State) : Prop where
  /-- the caller's store still holds the frame -/
  holds : embed.Holds small' big'
  /-- no cell in `small'` names the window as a whole -/
  fine : embed.Fine small'

/-- Validity hypotheses for `HoldsPair.writeArg`: `hp.small` is fine and both the argument and
its final value are well-formed. This is proof-only evidence. -/
private structure WriteArgOk (hp : HoldsPair) (v final : Val) : Prop where
  /-- no cell in `hp.small` names the window as a whole -/
  fine : hp.embed.Fine hp.small
  /-- the argument value is well-formed -/
  okV : hp.embed.okVal v = true
  /-- the final value written back is well-formed -/
  okF : hp.embed.okVal final = true

/-- Parameters for writing back a slice that names the window cell as a whole. This is a mix of
data and proof. -/
private structure WindowSliceWrite (hp : HoldsPair) (small' : State) where
  /-- the slice's array path -/
  array : Path
  /-- the slice's starting index -/
  start : Nat
  /-- the slice's length -/
  len : Nat
  /-- the window cell's elements before the write -/
  elems : List Val
  /-- the replacement slice elements -/
  new : List Val
  /-- the slice value is well-formed -/
  okV : hp.embed.okVal (.slice array start len) = true
  /-- `array` names the window cell as a whole -/
  wh : hp.embed.whole array = true
  /-- reading `array` in `hp.small` yields `elems` -/
  got : hp.small.get array = some (.agg elems)
  /-- `new` matches the slice's length -/
  newLen : new.length = len
  /-- writing the spliced aggregate in `hp.small` yields `small'` -/
  set :
    hp.small.set array (.agg (elems.take start ++ new ++ elems.drop (start + len))) = some small'

private theorem HoldsPair.writeArgWindow (hp : HoldsPair) {small' : State}
    (ws : WindowSliceWrite hp small') (fine' : hp.embed.Fine small') :
    ∃ big',
      hp.big.writeArg (hp.embed.val (.slice ws.array ws.start ws.len))
            (hp.embed.val (.agg ws.new)) =
          some big' ∧
        WriteResult hp.embed small' big' := by
  rcases ws with ⟨array, start, len, elems, new, okV, wh, got, newLen, h⟩
  obtain ⟨a, wa⟩ := hp.windowArray ⟨okV, wh, got⟩
  rcases a with ⟨w, low, arr⟩
  have hArrEq := wa.arrEq
  subst hArrEq
  obtain ⟨_, _, res⟩ := State.cellAt_set_self h
  have hSetCell := res.set
  simp only [Val.set, Option.some.injEq] at hSetCell
  subst hSetCell
  have hIn := wa.inWindow
  have hLen := wa.lenEq
  dsimp only at hIn hLen
  have hElemsLen : (elems.take start ++ new ++ elems.drop (start + len)).length = w.len := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  obtain ⟨low'', set'', holds'⟩ :=
    hp.replaceWindow
      { w, hw := wa.hw, elems, arr, elems' := elems.take start ++ new ++ elems.drop (start + len),
        cell := wa.cell, got := wa.gotA, fits := wa.fits, got' := res.got, len' := hElemsLen,
        cells' := res.cells, world' := res.world, steps' := res.steps }
  have hFitsRun : (elems.map hp.embed.val).length = 0 ∨ w.start ≤ arr.length := by
    rcases wa.fits with z | le
    · dsimp only at z
      refine .inl ?_
      rw [List.length_map]
      omega
    · dsimp only at le
      exact .inr (by omega)
  have hInsideRun : start + len ≤ (elems.map hp.embed.val).length := by
    simp only [List.length_map]
    omega
  have lowSet :
    (⟨low, [], 0⟩ : State).set w.array
        (.agg
          ((arr.take w.start ++ elems.map hp.embed.val ++ arr.drop (w.start + w.len)).take
              (w.start + start) ++
            new.map hp.embed.val ++
            (arr.take w.start ++ elems.map hp.embed.val ++ arr.drop (w.start + w.len)).drop
              (w.start + start + len))) =
      some ⟨low'', [], 0⟩ := by
    rw [splice_run hFitsRun hInsideRun (by simpa only [List.length_map] using newLen),
      State.set_set_self wa.set, ← set'']
    simp only [List.map_append, List.map_take, List.map_drop]
  refine ⟨{ hp.big with cells := hp.embed.frame hp.small.cells ++ low'' }, ?_, ⟨holds', fine'⟩⟩
  simp only [State.writeArg, val, vals_eq, path, offset, wa.atw, shiftSel, List.append_nil]
  rw [get_above (st := ⟨low, [], 0⟩) wa.cells (State.get_set_self wa.set)]
  simp only [List.length_map, newLen, ↓reduceIte, Nat.add_assoc]
  rw [← Nat.add_assoc]
  exact set_above (st := ⟨low, [], 0⟩) wa.cells lowSet

private theorem HoldsPair.writeArg (hp : HoldsPair) {small' : State} {v final : Val}
    (ok : WriteArgOk hp v final) (h : hp.small.writeArg v final = some small') :
    ∃ big',
      hp.big.writeArg (hp.embed.val v) (hp.embed.val final) = some big' ∧
        WriteResult hp.embed small' big' := by
  cases v with
  | ref _ =>
    simp only [State.writeArg] at h
    obtain ⟨big', set, holds'⟩ := hp.set h (by simpa [okVal] using ok.okV)
    exact ⟨big', set, ⟨holds', FineState.set ⟨hp.embed, hp.small, ok.fine⟩ ok.okF h⟩⟩
  | slice array start len =>
    cases final with
    | agg new =>
      simp only [State.writeArg] at h
      split at h <;> (try cases h)
      rename_i elems got
      split at h <;> (try cases h)
      rename_i newLen
      have fine' :=
        FineState.set ⟨hp.embed, hp.small, ok.fine⟩ (okVal_splice (fine_get ok.fine got) ok.okF) h
      cases wh : hp.embed.whole array
      · obtain ⟨big', set, holds'⟩ := hp.set h wh
        refine ⟨big', ?_, ⟨holds', fine'⟩⟩
        simp only [State.writeArg, val, vals_eq, hp.get got wh, offset_of_whole wh, Nat.zero_add,
          List.length_map, newLen, ↓reduceIte]
        simpa only [val, vals_eq, List.map_append, List.map_take, List.map_drop] using set
      · exact hp.writeArgWindow ⟨array, start, len, elems, new, ok.okV, wh, got, newLen, h⟩ fine'
    | _ => simp only [State.writeArg, reduceCtorEq] at h
  | _ => simp only [State.writeArg, reduceCtorEq] at h

private theorem Holds.writeBack {embed : Embed} :
    ∀ (tys : List Ty) (vs finals : List Val) (small big small' : State),
      embed.Holds small big →
        embed.Fine small →
        embed.okVals vs = true →
        embed.okVals finals = true →
        small.writeBack tys vs finals = some small' →
        ∃ big',
          big.writeBack tys (vs.map embed.val) (finals.map embed.val) = some big' ∧
            WriteResult embed small' big'
  | [], [], [], _, _, _, holds, fine, _, _, h => by
    cases h
    exact ⟨_, rfl, ⟨holds, fine⟩⟩
  | ty :: tys, v :: vs, finals, small, big, small', holds, fine, okVs, okFs, h => by
    simp only [okVals, Bool.and_eq_true] at okVs
    simp only [State.writeBack, List.map_cons] at h ⊢
    cases ex : ty.isExclusive <;> simp only [ex, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact Holds.writeBack tys vs finals small big small' holds fine okVs.2 okFs h
    · cases finals with
      | nil => cases h
      | cons final rest =>
        simp only [okVals, Bool.and_eq_true] at okFs
        simp only [List.map_cons]
        cases wrote : small.writeArg v final <;> simp only [wrote, reduceCtorEq] at h
        rename_i s1
        let hp : HoldsPair := ⟨embed, small, big, holds⟩
        obtain ⟨b1, wrote', res1⟩ := hp.writeArg ⟨fine, okVs.1, okFs.1⟩ wrote
        rw [wrote']
        exact Holds.writeBack tys vs rest s1 b1 small' res1.holds res1.fine okVs.2 okFs.2 h
  | [], [], _ :: _, _, _, _, _, _, _, _, h | [], _ :: _, _, _, _, _, _, _, _, _, h | _ :: _, [], _,
    _, _, _, _, _, _, _, h => by cases h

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
    cases one : small.passArg ty v <;> simp only [one, reduceCtorEq] at h
    rename_i here
    cases rest : small.passArgs tys vs <;> simp only [rest, Option.some.injEq, reduceCtorEq] at h
    subst h
    have hOne := HoldsPair.passArg ⟨embed, small, big, holds⟩ ok.1 one
    simp only [List.map_cons, State.passArgs, hOne, Holds.passArgs holds tys vs _ ok.2 rest]

private theorem fine_mapM {embed : Embed} {st : State} (fine : embed.Fine st) {width : Width} :
    ∀ {as : List Atom} {vs : List Val},
      as.mapM (Atom.eval width st.cells) = some vs → embed.okVals vs = true
  | [], vs, h => by
    cases h
    rfl
  | a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, found, hRest⟩ := h
    obtain ⟨rest, more, rfl⟩ := hRest
    simp only [okVals, fine_atom ⟨embed, st, fine⟩ found, fine_mapM fine more, Bool.and_self]

private theorem okVal_slice {embed : Embed} {array : Path} (h : embed.whole array = false)
    (start len : Nat) : embed.okVal (.slice array start len) = true := by
  simp only [okVal]
  split <;> simp_all [whole]

private theorem val_slice {embed : Embed} {array : Path} (h : embed.whole array = false)
    (start len : Nat) :
    embed.val (.slice array start len) = .slice (embed.path array) start len := by
  simp [val, offset_of_whole h]

private theorem okVal_subslice {embed : Embed} {array : Path} {start len l u : Nat}
    (ok : embed.okVal (.slice array start len) = true) (lu : l ≤ u) (un : u ≤ len) :
    embed.okVal (.slice array (start + l) (u - l)) = true := by
  simp only [okVal] at ok ⊢
  split <;> simp_all <;> omega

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
  have := room w hw
  omega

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
  ⟨fits.holds.push (fits.room.le (Nat.zero_le k)) v, fits.fine.push ok, fits.room.grow rfl⟩

/-- A `Fits` proof projected to an `EmbedScope` at word width `width`. -/
private abbrev Fits.scope {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) (width : Width) : EmbedScope :=
  ⟨width, embed, k, small, big, fits.holds, fits.room⟩

/-- A `Fits` proof projected to a `HoldsPair`. -/
private abbrev Fits.pair {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) : HoldsPair :=
  ⟨embed, small, big, fits.holds⟩

/-- A `Ran` outcome pair bundled with its embedding. This is a mix of data and proof. -/
private structure RanPair where
  /-- the embedding relating the outcomes -/
  embed : Embed
  /-- the frame's outcome -/
  out : Core.Outcome
  /-- the caller store's outcome -/
  out' : Core.Outcome
  /-- the embedding relation between `out` and `out'` -/
  ran : embed.Ran out out'

/-- A run that ends as it started, and its outcome. -/
private theorem RanPair.fits (rp : RanPair) {k : Nat} {small : State} (room : rp.embed.Room k small)
    (len : rp.out.state.cells.length = small.cells.length) :
    rp.embed.Fits k rp.out.state rp.out'.state :=
  ⟨rp.ran.holds, rp.ran.fine, room.grow (j := 0) len⟩

private theorem RanPair.pop (rp : RanPair) {small : State} {v : Val} (room : rp.embed.Room 0 small)
    (len : rp.out.state.cells.length = (small.push v).cells.length) :
    rp.embed.Ran rp.out.pop rp.out'.pop := by
  have nonempty : rp.out.state.cells ≠ [] := by
    intro empty
    simp [empty, State.push] at len
  exact
    ⟨rp.ran.signal, rp.ran.holds.pop (room.grow (j := 1) len) nonempty, rp.ran.fine.pop, rp.ran.ok⟩

private theorem ran_value {embed : Embed} {k : Nat} {small big : State}
    (fits : embed.Fits k small big) {v : Val} (ok : embed.okVal v = true) :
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
public structure Embed.EvalOut (ctx : Ctx) (embed : Embed) (out : Core.Outcome) (run : List Visit)
    (out' : Core.Outcome) : Prop where
  /-- the embedded outcome holds the frame's outcome -/
  ran : embed.Ran out out'
  /-- every visit of the embedded run passes valid arguments -/
  visits : ∀ visit ∈ run, passesArgs ctx.width visit

/-- The evaluation context, embedding, and scope depth fixed across a sub-proof. This is data. -/
private structure EvalEnv where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the store embedding -/
  embed : Embed
  /-- the number of variables in scope -/
  k : Nat

/-- Iterating loop bodies that run the same way in the caller's store does too, preserving visit
validity across iterations. -/
private theorem iterate_embed {env : EvalEnv} {body : Nat → State → Option Core.Outcome}
    {visitBody : Nat → State → List Visit}
    (stepLen : ∀ i s o, body i s = some o → o.state.cells.length = s.cells.length)
    (step :
      ∀ i small big out,
        (∀ visit ∈ visitBody i small, passesArgs env.ctx.width visit) →
          env.embed.Fits env.k small big →
          body i small = some out →
          ∃ out', body i big = some out' ∧ env.embed.EvalOut env.ctx out (visitBody i big) out') :
    ∀ (count counter : Nat) (small big : State) (out : Core.Outcome),
      (∀ visit ∈ visitIterate visitBody body count counter small, passesArgs env.ctx.width visit) →
        env.embed.Fits env.k small big →
        Exp.iterate body count counter small = some out →
        ∃ out',
          Exp.iterate body count counter big = some out' ∧
            env.embed.EvalOut env.ctx out (visitIterate visitBody body count counter big) out'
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
      obtain rfl : sig' = env.embed.signal sig := eo.ran.signal
      cases sig
      case normal | cont =>
        let rp : Embed.RanPair := ⟨env.embed, _, _, eo.ran⟩
        obtain ⟨out', iter', iout⟩ :=
          iterate_embed stepLen step count (counter + 1) s s' out
            (fun _ m => goodAll _ (.inr (by simpa [found] using m)))
            (rp.fits fits.room (stepLen counter small _ found)) h
        exact
          ⟨out', iter', iout.ran, fun v mv =>
            (List.mem_append.mp (by simpa only [visitIterate, found', Embed.signal] using mv)).elim
              (eo.visits v) (iout.visits v)⟩
      case brk =>
        cases h
        exact
          ⟨_, rfl, ⟨rfl, eo.ran.holds, eo.ran.fine, rfl⟩, fun v mv =>
            eo.visits v
              (by simpa only [visitIterate, found', Embed.signal, List.append_nil] using mv)⟩
      case ret _ =>
        cases h
        exact
          ⟨_, rfl, eo.ran, fun v mv =>
            eo.visits v
              (by simpa only [visitIterate, found', Embed.signal, List.append_nil] using mv)⟩

private theorem Movable.sub {ctx : Ctx} {syms syms' : List String} {run run' : List Visit}
    (m : Movable ctx syms run) (hSyms : ∀ sym ∈ syms', sym ∈ syms) (hRun : ∀ v ∈ run', v ∈ run) :
    Movable ctx syms' run' :=
  ⟨fun sym h => m.1 sym (hSyms sym h), fun v h => m.2 v (hRun v h)⟩

/-- Shared state and outcome data for one case of `eval_embed`. This is data. -/
private structure EmbedGoal where
  /-- the evaluation context, embedding, and scope depth -/
  env : EvalEnv
  /-- the frame state before evaluation -/
  small : State
  /-- the caller store state before evaluation -/
  big : State
  /-- the outcome produced in the frame -/
  out : Core.Outcome

private theorem embed_ran_scalar_apply {g : EmbedGoal}
    (fits : g.env.embed.Fits g.env.k g.small g.big) {o : Option Val}
    (h : o.map (Outcome.value · g.small.tick) = some g.out)
    (free : ∀ v, o = some v → refFree v = true) :
    ∃ out', o.map (Outcome.value · g.big.tick) = some out' ∧ g.env.embed.Ran g.out out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  dsimp only at fits h ⊢
  obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [found, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simpa [Embed.val_free embed v (free v found)] using
    Embed.ran_value fits (Embed.okVal_free embed v (free v found))

/-- Context for wrapping a leaf or head visit into `Embed.EvalOut`. This is data. -/
private structure VisitHead where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the store embedding -/
  embed : Embed
  /-- the expression at the head of the visit list -/
  e : Exp
  /-- the caller store state at the head visit -/
  big : State

private theorem evalOut_leaf {vh : VisitHead} {r : Option Core.Outcome} {out : Core.Outcome}
    (h : ∃ out', r = some out' ∧ vh.embed.Ran out out')
    (hLeaf : visits vh.ctx vh.e vh.big = [⟨vh.e, vh.big⟩])
    (hOk : passesArgs vh.ctx.width ⟨vh.e, vh.big⟩) :
    ∃ out', r = some out' ∧ vh.embed.EvalOut vh.ctx out (visits vh.ctx vh.e vh.big) out' :=
  let ⟨out', ev, ran⟩ := h
  ⟨out', ev, ran, fun _ mv => by
    simpa only [List.mem_singleton.mp (by rwa [hLeaf] at mv)] using hOk⟩

private theorem evalOut_cons {vh : VisitHead} {out out' : Core.Outcome} {rest : List Visit}
    (hOk : passesArgs vh.ctx.width ⟨vh.e, vh.big⟩) (eo : vh.embed.EvalOut vh.ctx out rest out') :
    vh.embed.EvalOut vh.ctx out (⟨vh.e, vh.big⟩ :: rest) out' :=
  ⟨eo.ran, fun v mv =>
    (List.mem_cons.mp mv).elim (fun h => by simpa only [h] using hOk) (eo.visits v)⟩

/-- Continuation specification for a two-stage expression evaluation under an embedding. This is
data. -/
private structure StepSpec (g : EmbedGoal) where
  /-- the enclosing compound expression -/
  outer : Exp
  /-- the first subexpression to evaluate -/
  first : Exp
  /-- the source continuation after `first` ends normally -/
  cont : Val → State → Option Core.Outcome
  /-- the embedded continuation after `first` ends normally -/
  cont' : Val → State → Option Core.Outcome
  /-- the visits produced by the embedded continuation -/
  vcont : Val → State → List Visit

private theorem eval_embed_step {g : EmbedGoal} {sp : StepSpec g}
    (fits : g.env.embed.Fits g.env.k g.small g.big)
    (ih :
      passesArgs g.env.ctx.width ⟨sp.outer, g.big⟩ ∧
        ∀ o,
          sp.first.eval g.env.ctx g.small.tick = some o →
            ∃ o',
              sp.first.eval g.env.ctx g.big.tick = some o' ∧
                g.env.embed.EvalOut g.env.ctx o (visits g.env.ctx sp.first g.big.tick) o')
    (h :
      (match sp.first.eval g.env.ctx g.small.tick with
        | some ⟨.normal v, s⟩ => sp.cont v s
        | some ⟨sig, s⟩ => some ⟨sig, s⟩
        | none => none) =
        some g.out)
    (hk :
      ∀ v s s',
        sp.first.eval g.env.ctx g.small.tick = some ⟨.normal v, s⟩ →
          g.env.embed.Fits g.env.k s s' →
          g.env.embed.okVal v = true →
          sp.cont v s = some g.out →
          ∃ out',
            sp.cont' (g.env.embed.val v) s' = some out' ∧
              g.env.embed.EvalOut g.env.ctx g.out (sp.vcont (g.env.embed.val v) s') out') :
    ∃ out',
      (match sp.first.eval g.env.ctx g.big.tick with
          | some ⟨.normal v, s⟩ => sp.cont' v s
          | some ⟨sig, s⟩ => some ⟨sig, s⟩
          | none => none) =
          some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out
          (⟨sp.outer, g.big⟩ ::
            (visits g.env.ctx sp.first g.big.tick ++
              match sp.first.eval g.env.ctx g.big.tick with
              | some ⟨.normal v, s⟩ => sp.vcont v s
              | _ => []))
          out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases sp with ⟨outer, e, cont, cont', vcont⟩
  dsimp only at fits ih h hk ⊢
  cases found : e.eval ctx small.tick with
  | none => simp [found] at h
  | some o =>
    rw [found] at h
    obtain ⟨o', found', eo⟩ := ih.2 o found
    rw [found']
    rcases o with ⟨sig, s⟩
    rcases o' with ⟨sig', s'⟩
    obtain rfl : sig' = embed.signal sig := eo.ran.signal
    cases sig
    case normal v =>
      let rp : Embed.RanPair := ⟨embed, _, _, eo.ran⟩
      obtain ⟨out', ran', eo2⟩ :=
        hk v s s' found (rp.fits fits.tick.room (Exp.eval_length ctx e _ _ found)) eo.ran.ok h
      exact
        ⟨out', ran',
          evalOut_cons (vh := ⟨ctx, embed, outer, big⟩) ih.1
            ⟨eo2.ran, fun vis mv =>
              (List.mem_append.mp (by simpa only [Embed.signal] using mv)).elim (eo.visits vis)
                (eo2.visits vis)⟩⟩
    all_goals
      cases h
      exact
        ⟨_, rfl,
          evalOut_cons (vh := ⟨ctx, embed, outer, big⟩) ih.1
            ⟨eo.ran, fun vis mv =>
              eo.visits vis (by simpa only [Embed.signal, List.append_nil] using mv)⟩⟩

/-- A `slice` expression's fields for `eval_embed_slice`. This is data. -/
private structure SliceExp where
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- the sliced place -/
  place : Place
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom

/-- The `Exp.slice` term built from `SliceExp`. -/
private abbrev SliceExp.toExp (s : SliceExp) : Exp :=
  .slice s.exclusive s.place s.lo s.hi

open Embed in
private theorem eval_embed_slice {g : EmbedGoal} {s : SliceExp}
    (scope : inScope g.env.k s.toExp = true) (fits : g.env.embed.Fits g.env.k g.small g.big)
    (h : s.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out', s.toExp.eval g.env.ctx g.big = some out' ∧ g.env.embed.Ran g.out out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases s with ⟨exclusive, p, lo, hi⟩
  dsimp only [SliceExp.toExp] at scope fits h ⊢
  simp only [inScope, Bool.and_eq_true] at scope
  simp only [Exp.eval] at h ⊢
  split at h <;> try cases h
  rename_i path l u resolved lOk uOk
  obtain ⟨resolved', notWhole⟩ := (fits.scope ctx.width).resolve fits.fine scope.1.1 resolved
  rw [resolved', (fits.scope ctx.width).scalar scope.1.2 lOk,
    (fits.scope ctx.width).scalar scope.2 uOk]
  dsimp only
  split at h <;> try cases h
  · rename_i elems got
    rw [fits.pair.get got notWhole]
    simp only [val, vals_eq, List.length_map]
    split at h <;> cases h
    rw [ite_eq_left ‹_›]
    have ran := ran_value fits (okVal_slice notWhole l (u - l))
    rw [val_slice notWhole] at ran
    exact ⟨_, rfl, ran⟩
  · rename_i array start len got
    rw [fits.pair.get got notWhole]
    simp only [val]
    split at h <;> cases h
    rename_i bounds
    rw [ite_eq_left bounds]
    have ran := ran_value fits (okVal_subslice (fine_get fits.fine got) bounds.1 bounds.2)
    simp only [val, ← Nat.add_assoc] at ran
    exact ⟨_, rfl, ran⟩

/-- A `loop` expression's fields for `eval_embed_loop`. This is data. -/
private structure LoopExp where
  /-- the loop index scalar type -/
  ty : Scalar
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp

/-- The `Exp.loop` term built from `LoopExp`. -/
private def LoopExp.toExp (l : LoopExp) : Exp :=
  .loop l.ty l.lo l.hi l.limit l.body

open Embed in
private theorem eval_embed_loop {g : EmbedGoal} {l : LoopExp}
    (prem :
      Movable g.env.ctx l.toExp.callees (visits g.env.ctx l.toExp g.small) ∧
        inScope g.env.k l.toExp = true ∧ g.env.embed.Fits g.env.k g.small g.big)
    (step :
      ∀ (i : Nat) (s b : State) (o : Core.Outcome),
        (∀ v ∈ visits g.env.ctx l.body (s.push (.scalar l.ty i)), passesArgs g.env.ctx.width v) →
          g.env.embed.Fits (g.env.k + 1) (s.push (.scalar l.ty i)) (b.push (.scalar l.ty i)) →
          l.body.eval g.env.ctx (s.push (.scalar l.ty i)) = some o →
          ∃ o',
            l.body.eval g.env.ctx (b.push (.scalar l.ty i)) = some o' ∧
              g.env.embed.EvalOut g.env.ctx o (visits g.env.ctx l.body (b.push (.scalar l.ty i)))
                o')
    (h : l.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      l.toExp.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx l.toExp g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases l with ⟨ty, lo, hi, limit, body⟩
  obtain ⟨mov, scope, fits⟩ := prem
  dsimp only [LoopExp.toExp] at mov scope fits step h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  split at h <;> (try cases h)
  rename_i l u lOk uOk
  have lB := (fits.scope ctx.width).scalar scope.1.1 lOk
  have uB := (fits.scope ctx.width).scalar scope.1.2 uOk
  simp only [lB, uB]
  split at h <;> (try cases h)
  rename_i bounded
  rw [ite_eq_left bounded]
  obtain ⟨out', iter', iout⟩ :=
    iterate_embed (env := ⟨ctx, embed, k⟩)
      (fun _ _ _ ran => by
        obtain ⟨_, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
        simp [Outcome.pop, State.pop, Exp.eval_length ctx body _ _ ran2, State.push])
      (fun i s b o goodBody fitsI ran => by
        obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp ran
        obtain ⟨o2', ran2', eo⟩ := step i s b o2 goodBody (fitsI.push (v := .scalar ty i) rfl) ran2
        let rp : RanPair := ⟨embed, o2, o2', eo.ran⟩
        exact
          ⟨_, by simp only [ran2', Option.map_some, rp],
            rp.pop (fitsI.room.le (Nat.zero_le k)) (Exp.eval_length ctx body _ _ ran2), eo.visits⟩)
      (u - l) l small.tick big.tick out
      (fun _ m =>
        mov.args _
          (by simpa only [visits, List.mem_cons, lOk, uOk, bounded, ↓reduceIte] using Or.inr m))
      fits.tick h
  exact
    ⟨out', iter', iout.ran, fun v mv =>
      (List.mem_cons.mp (by simpa only [visits, lB, uB, bounded, ↓reduceIte] using mv)).elim
        (fun hEq => by simp [hEq, passesArgs]) (iout.visits v)⟩

/-- A `call` expression's fields for `eval_embed_call`. This is data. -/
private structure CallExp where
  /-- the callee target, whether internal function, extern C, or syscall -/
  callee : Callee
  /-- the callee's signature -/
  sig : Sig
  /-- the call's argument atoms -/
  args : List Atom

/-- The `Exp.call` term built from `CallExp`. -/
private def CallExp.toExp (c : CallExp) : Exp :=
  .call c.callee c.sig c.args

open Embed in
private theorem eval_embed_call {g : EmbedGoal} {c : CallExp}
    (mov : Movable g.env.ctx c.toExp.callees (visits g.env.ctx c.toExp g.small))
    (scope : inScope g.env.k c.toExp = true) (fits : g.env.embed.Fits g.env.k g.small g.big)
    (h : c.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      c.toExp.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx c.toExp g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases c with ⟨callee, sig, args⟩
  dsimp only [CallExp.toExp] at mov scope fits h ⊢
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
    | fn sym =>
      exact
        mov.refFree sym (by simp only [Exp.callees, List.mem_singleton]) passed small.world r free
          called
    | externC _
    | syscall _ => exact Borrow.NoAlias.callExtern_refFree (by simpa only [Ctx.call] using called)
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
  have okArgs := fine_mapM fits.fine found
  obtain ⟨big', written', hWb⟩ :=
    Holds.writeBack sig.params vals r.finals small big st' fits.holds fits.fine okArgs
      ((okVals_iff embed _).mpr fun v m => okVal_free embed v (back.2 v m)) written
  have mapB := (fits.scope ctx.width).mapM scope found
  have passB := fits.holds.passArgs sig.params vals passed okArgs passedFound
  simp only [mapB, passB, vals_free' free, fits.holds.world, called]
  rw [← vals_free' (embed := embed) back.2, written', Option.map_some]
  obtain ⟨lowWb, cellsWb, lowOkWb⟩ := hWb.holds.cells
  refine
    evalOut_leaf (vh := ⟨ctx, embed, .call callee sig args, big⟩)
      ⟨_, rfl,
        ⟨by simp only [Outcome.value, signal, val_free embed _ back.1],
          ⟨⟨lowWb, cellsWb, lowOkWb.congr fun _ _ => rfl⟩, rfl, by
            simp only [Outcome.value, fits.holds.steps]⟩,
          hWb.fine, okVal_free embed _ back.1⟩⟩
      rfl fun vals' found' => ?_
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

private theorem append_nil_match (xs : List Visit) :
    ∀ o : Option Core.Outcome,
      xs ++
          (match o with
          | some ⟨.normal _, _⟩ => []
          | _ => []) =
        xs
  | none => List.append_nil xs
  | some ⟨.normal _, _⟩ | some ⟨.brk, _⟩ | some ⟨.cont, _⟩ | some ⟨.ret _, _⟩ => List.append_nil xs

open Embed in
/-- Helper for leaf expressions that evaluate atoms, constructors, control signals, or aggregates. -/
private theorem eval_embed_atom {g : EmbedGoal} {e : Exp}
    (isAtom :
      (match e with
        | .atom _ | .ctor .. | .ret _ | .brk | .cont | .mk .. => true
        | _ => false) =
        true)
    (scope : inScope g.env.k e = true) (fits : g.env.embed.Fits g.env.k g.small g.big)
    (h : e.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      e.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx e g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  dsimp only at scope fits h ⊢
  let fs : FineState := ⟨embed, small, fits.fine⟩
  cases e with
  | atom a =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .atom a, big⟩)
        ⟨_, by simp only [Exp.eval, (fits.scope ctx.width).atom scope found, Option.map_some],
          ran_value fits (fine_atom fs found)⟩
        rfl trivial
  | ctor ty tag a =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .ctor ty tag a, big⟩)
        ⟨_, by simp only [Exp.eval, (fits.scope ctx.width).atom scope found, Option.map_some, val],
          ran_value fits (v := .enum tag v) (by simpa only [okVal] using fine_atom fs found)⟩
        rfl trivial
  | ret a =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .ret a, big⟩)
        ⟨⟨.ret (embed.val v), big.tick⟩, by
          simp only [Exp.eval, (fits.scope ctx.width).atom scope found, Option.map_some,
            State.tick],
          ⟨rfl, fits.holds.tick, fits.fine, fine_atom fs found⟩⟩
        rfl trivial
  | brk
  | cont =>
    cases h
    exact
      evalOut_leaf (vh := ⟨ctx, embed, _, big⟩) ⟨_, rfl, ⟨rfl, fits.holds.tick, fits.fine, rfl⟩⟩ rfl
        trivial
  | mk ty args =>
    obtain ⟨vs, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have ran :=
      ran_value fits (v := .agg vs) (by simpa only [okVal] using fine_mapM fits.fine found)
    simp only [val, vals_eq] at ran
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .mk ty args, big⟩)
        ⟨_, by simp only [Exp.eval, (fits.scope ctx.width).mapM scope found, Option.map_some], ran⟩
        rfl trivial
  | _ => cases isAtom

open Embed in
/-- Helper for leaf expressions that apply binary, checked, or unary scalar operators. -/
private theorem eval_embed_op {g : EmbedGoal} {e : Exp}
    (isOp :
      (match e with
        | .bin .. | .checked .. | .un .. => true
        | _ => false) =
        true)
    (scope : inScope g.env.k e = true) (fits : g.env.embed.Fits g.env.k g.small g.big)
    (h : e.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      e.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx e g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  dsimp only at scope fits h ⊢
  cases e with
  | bin op ty a b =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va vb ha hb
    rw [(fits.scope ctx.width).scalar scope.1 ha, (fits.scope ctx.width).scalar scope.2 hb]
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .bin op ty a b, big⟩)
        (embed_ran_scalar_apply (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) fits h
          (fun _ => refFree_of_apply.1 ctx.width op ty va vb))
        rfl trivial
  | checked op ty a b =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va vb ha hb
    rw [(fits.scope ctx.width).scalar scope.1 ha, (fits.scope ctx.width).scalar scope.2 hb]
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .checked op ty a b, big⟩)
        (embed_ran_scalar_apply (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) fits h
          (fun _ => refFree_of_apply.2.1 ctx.width op ty va vb))
        rfl trivial
  | un op ty a =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    rename_i va ha
    rw [(fits.scope ctx.width).scalar scope ha]
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .un op ty a, big⟩)
        (embed_ran_scalar_apply (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) fits h
          (fun _ => refFree_of_apply.2.2 ctx.width op ty va))
        rfl trivial
  | _ => cases isOp

open Embed in
/-- Helper for leaf expressions that resolve and read, borrow, slice, or measure places. -/
private theorem eval_embed_place {g : EmbedGoal} {e : Exp}
    (isPlace :
      (match e with
        | .read _ | .borrow .. | .borrow2 .. | .slice .. | .len _ => true
        | _ => false) =
        true)
    (scope : inScope g.env.k e = true) (fits : g.env.embed.Fits g.env.k g.small g.big)
    (h : e.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      e.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx e g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  dsimp only at scope fits h ⊢
  cases e with
  | read p =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> (try cases h)
    obtain ⟨resolved', notWhole⟩ := (fits.scope ctx.width).resolve fits.fine scope ‹_›
    simp only [resolved']
    obtain ⟨v, got, rfl⟩ := Option.map_eq_some_iff.mp h
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .read p, big⟩)
        ⟨_, by simp only [fits.pair.get got notWhole, Option.map_some],
          ran_value fits (fine_get fits.fine got)⟩
        rfl trivial
  | borrow ex p =>
    obtain ⟨path, resolved, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨resolved', notWhole⟩ := (fits.scope ctx.width).resolve fits.fine scope resolved
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .borrow ex p, big⟩)
        ⟨_, by simp only [Exp.eval, resolved', Option.map_some, val],
          ran_value fits (v := .ref path) (by simp only [okVal, notWhole, Bool.not_false])⟩
        rfl trivial
  | borrow2 p q =>
    simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨rp', np⟩ := (fits.scope ctx.width).resolve fits.fine scope.1 ‹_›
    obtain ⟨rq', nq⟩ := (fits.scope ctx.width).resolve fits.fine scope.2 ‹_›
    simp only [rp', rq']
    split at h <;> cases h
    rw [ite_eq_left (fits.pair.disjoint np nq ‹_›)]
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .borrow2 p q, big⟩)
        ⟨_, rfl,
          ran_value fits (v := .agg [.ref _, .ref _])
            (by simp only [okVal, okVals, np, nq, Bool.not_false, Bool.and_self])⟩
        rfl trivial
  | slice ex p lo hi =>
    exact
      evalOut_leaf (vh := ⟨ctx, embed, .slice ex p lo hi, big⟩)
        (eval_embed_slice (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (s := ⟨ex, p, lo, hi⟩) scope
          fits h)
        rfl trivial
  | len p =>
    simp only [inScope, Exp.eval] at scope h ⊢
    split at h <;> try cases h
    obtain ⟨resolved', notWhole⟩ := (fits.scope ctx.width).resolve fits.fine scope ‹_›
    simp only [resolved']
    split at h <;> try cases h
    · exact
        evalOut_leaf (vh := ⟨ctx, embed, .len p, big⟩)
          ⟨_, by simp only [fits.pair.get ‹_› notWhole, val], ran_value fits rfl⟩ rfl trivial
    · exact
        evalOut_leaf (vh := ⟨ctx, embed, .len p, big⟩)
          ⟨_, by simp only [fits.pair.get ‹_› notWhole, val, vals_eq, List.length_map],
            ran_value fits rfl⟩
          rfl trivial
  | _ => cases isPlace

/-- Movability, scope, and frame-fitting hypotheses for evaluating `e` at `g`. This is proof-only
evidence. -/
private structure EvalPrem (g : EmbedGoal) (e : Exp) : Prop where
  /-- callees are ref-free and visited calls pass valid arguments -/
  mov : Movable g.env.ctx e.callees (visits g.env.ctx e g.small)
  /-- `e` is in scope of `g.env.k` variables -/
  scope : inScope g.env.k e = true
  /-- `g.big` holds the frame `g.small` at scope depth `g.env.k` -/
  fits : g.env.embed.Fits g.env.k g.small g.big

/-- A `letIn` expression's fields for `eval_embed_letIn`. This is data. -/
private structure LetInExp where
  /-- the bound variable's type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp

/-- The `Exp.letIn` term built from `LetInExp`. -/
private abbrev LetInExp.toExp (l : LetInExp) : Exp :=
  .letIn l.ty l.bound l.body

open Embed in
/-- Helper for the `letIn` case of `eval_embed`. -/
private theorem eval_embed_letIn {g : EmbedGoal} {l : LetInExp} (p : EvalPrem g l.toExp)
    (boundStep :
      ∀ o,
        Movable g.env.ctx l.bound.callees (visits g.env.ctx l.bound g.small.tick) →
          inScope g.env.k l.bound = true →
          g.env.embed.Fits g.env.k g.small.tick g.big.tick →
          l.bound.eval g.env.ctx g.small.tick = some o →
          ∃ o',
            l.bound.eval g.env.ctx g.big.tick = some o' ∧
              g.env.embed.EvalOut g.env.ctx o (visits g.env.ctx l.bound g.big.tick) o')
    (bodyStep :
      ∀ (v : Val) (s b : State) (o2 : Core.Outcome),
        Movable g.env.ctx l.body.callees (visits g.env.ctx l.body (s.push v)) →
          inScope (g.env.k + 1) l.body = true →
          g.env.embed.Fits (g.env.k + 1) (s.push v) (b.push (g.env.embed.val v)) →
          l.body.eval g.env.ctx (s.push v) = some o2 →
          ∃ o2',
            l.body.eval g.env.ctx (b.push (g.env.embed.val v)) = some o2' ∧
              g.env.embed.EvalOut g.env.ctx o2
                (visits g.env.ctx l.body (b.push (g.env.embed.val v))) o2')
    (h : l.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      l.toExp.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx l.toExp g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases l with ⟨ty, bound, body⟩
  obtain ⟨mov, scope, fits⟩ := p
  dsimp only [LetInExp.toExp] at mov scope fits boundStep bodyStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  exact
    eval_embed_step (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (sp :=
      ⟨.letIn ty bound body, bound, fun v s => (body.eval ctx (s.push v)).map Outcome.pop,
        fun v s => (body.eval ctx (s.push v)).map Outcome.pop, fun v s =>
        visits ctx body (s.push v)⟩)
      fits
      ⟨trivial, fun o found =>
        boundStep o (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m]))
          scope.1 fits.tick found⟩
      h fun v s b found fits' ok h => by
      dsimp only at found h ⊢
      obtain ⟨o2, ran2, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨o2', ran2', eo2⟩ :=
        bodyStep v s b o2
          (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m]))
          scope.2 (fits'.push ok) ran2
      let rp : RanPair := ⟨embed, o2, o2', eo2.ran⟩
      exact
        ⟨_, by simp only [ran2', Option.map_some, rp],
          rp.pop (fits'.room.le (Nat.zero_le k)) (Exp.eval_length ctx body _ _ ran2), eo2.visits⟩

open Embed in
/-- Helper for the `seq` case of `eval_embed`. -/
private theorem eval_embed_seq {g : EmbedGoal} {first second : Exp}
    (p : EvalPrem g (.seq first second))
    (firstStep :
      ∀ o,
        Movable g.env.ctx first.callees (visits g.env.ctx first g.small.tick) →
          inScope g.env.k first = true →
          g.env.embed.Fits g.env.k g.small.tick g.big.tick →
          first.eval g.env.ctx g.small.tick = some o →
          ∃ o',
            first.eval g.env.ctx g.big.tick = some o' ∧
              g.env.embed.EvalOut g.env.ctx o (visits g.env.ctx first g.big.tick) o')
    (secondStep :
      ∀ (s b : State),
        Movable g.env.ctx second.callees (visits g.env.ctx second s) →
          inScope g.env.k second = true →
          g.env.embed.Fits g.env.k s b →
          second.eval g.env.ctx s = some g.out →
          ∃ out',
            second.eval g.env.ctx b = some out' ∧
              g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx second b) out')
    (h : (Exp.seq first second).eval g.env.ctx g.small = some g.out) :
    ∃ out',
      (Exp.seq first second).eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx (.seq first second) g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  obtain ⟨mov, scope, fits⟩ := p
  dsimp only at mov scope fits firstStep secondStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  exact
    eval_embed_step (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (sp :=
      ⟨.seq first second, first, fun _ s => second.eval ctx s, fun _ s => second.eval ctx s,
        fun _ s => visits ctx second s⟩)
      fits
      ⟨trivial, fun o found =>
        firstStep o (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, m]))
          scope.1 fits.tick found⟩
      h fun _ s b found fits' _ h =>
      secondStep s b
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, found, m]))
        scope.2 fits' h

/-- An `ite` expression's fields for `eval_embed_ite`. This is data. -/
private structure IteExp where
  /-- the condition atom -/
  cond : Atom
  /-- the true branch expression -/
  thenBr : Exp
  /-- the false branch expression -/
  elseBr : Exp

/-- The `Exp.ite` term built from `IteExp`. -/
private abbrev IteExp.toExp (i : IteExp) : Exp :=
  .ite i.cond i.thenBr i.elseBr

open Embed in
/-- Helper for the `ite` case of `eval_embed`. -/
private theorem eval_embed_ite {g : EmbedGoal} {it : IteExp} (p : EvalPrem g it.toExp)
    (trueStep :
      Movable g.env.ctx it.thenBr.callees (visits g.env.ctx it.thenBr g.small.tick) →
        inScope g.env.k it.thenBr = true →
        g.env.embed.Fits g.env.k g.small.tick g.big.tick →
        it.thenBr.eval g.env.ctx g.small.tick = some g.out →
        ∃ out',
          it.thenBr.eval g.env.ctx g.big.tick = some out' ∧
            g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx it.thenBr g.big.tick) out')
    (falseStep :
      Movable g.env.ctx it.elseBr.callees (visits g.env.ctx it.elseBr g.small.tick) →
        inScope g.env.k it.elseBr = true →
        g.env.embed.Fits g.env.k g.small.tick g.big.tick →
        it.elseBr.eval g.env.ctx g.small.tick = some g.out →
        ∃ out',
          it.elseBr.eval g.env.ctx g.big.tick = some out' ∧
            g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx it.elseBr g.big.tick) out')
    (h : it.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      it.toExp.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx it.toExp g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases it with ⟨cond, a, b⟩
  obtain ⟨mov, scope, fits⟩ := p
  dsimp only [IteExp.toExp] at mov scope fits trueStep falseStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  split at h <;> try cases h
  · rename_i isTrue
    have hB := (fits.scope ctx.width).scalar scope.1.1 isTrue
    rw [hB]
    obtain ⟨out', ev, eo⟩ :=
      trueStep
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isTrue, m]))
        scope.1.2 fits.tick h
    simpa only [visits, hB] using
      ⟨out', ev, evalOut_cons (vh := ⟨ctx, embed, .ite cond a b, big⟩) trivial eo⟩
  · rename_i isFalse
    have hB := (fits.scope ctx.width).scalar scope.1.1 isFalse
    rw [hB]
    obtain ⟨out', ev, eo⟩ :=
      falseStep
        (mov.sub (fun _ m => by simp [Exp.callees, m]) (fun _ m => by simp [visits, isFalse, m]))
        scope.2 fits.tick h
    simpa only [visits, hB] using
      ⟨out', ev, evalOut_cons (vh := ⟨ctx, embed, .ite cond a b, big⟩) trivial eo⟩

open Embed in
/-- Helper for the `matchEnum` case of `eval_embed`. -/
private theorem eval_embed_matchEnum {g : EmbedGoal} {scrut : Place} {arms : ExpList}
    (p : EvalPrem g (.matchEnum scrut arms))
    (armStep :
      ∀ (tag : Nat) (payload : Val) (o : Core.Outcome),
        Movable g.env.ctx arms.callees (visitArm g.env.ctx arms tag (g.small.tick.push payload)) →
          inScopeArms (g.env.k + 1) arms = true →
          g.env.embed.Fits (g.env.k + 1) (g.small.tick.push payload)
            (g.big.tick.push (g.env.embed.val payload)) →
          arms.evalArm g.env.ctx tag (g.small.tick.push payload) = some o →
          ∃ o',
            arms.evalArm g.env.ctx tag (g.big.tick.push (g.env.embed.val payload)) = some o' ∧
              g.env.embed.EvalOut g.env.ctx o
                (visitArm g.env.ctx arms tag (g.big.tick.push (g.env.embed.val payload))) o')
    (h : (Exp.matchEnum scrut arms).eval g.env.ctx g.small = some g.out) :
    ∃ out',
      (Exp.matchEnum scrut arms).eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx (.matchEnum scrut arms) g.big)
          out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  obtain ⟨mov, scope, fits⟩ := p
  dsimp only at mov scope fits armStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  split at h <;> (try cases h)
  rename_i path resolved
  obtain ⟨resolved', notWhole⟩ := (fits.scope ctx.width).resolve fits.fine scope.1 resolved
  simp only [resolved']
  split at h <;> (try cases h)
  rename_i tag payload got
  have hG := fits.pair.get got notWhole
  simp only [hG, val]
  obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨o', ran', eo⟩ :=
    armStep tag payload o (mov.sub (fun _ m => m) (fun _ m => by simp [visits, resolved, got, m]))
      scope.2 (fits.tick.push (by simpa only [okVal] using fine_get fits.fine got)) ran
  let rp : RanPair := ⟨embed, o, o', eo.ran⟩
  exact
    ⟨o'.pop, by simp only [ran', Option.map_some], by
      simpa only [visits, resolved', hG, val] using
        evalOut_cons (vh := ⟨ctx, embed, .matchEnum scrut arms, big⟩) trivial
          ⟨rp.pop (fits.tick.room.le (Nat.zero_le k)) (ExpList.evalArm_length ctx arms _ _ _ ran),
            eo.visits⟩⟩

/-- A `switch` expression's fields for `eval_embed_switch`. This is data. -/
private structure SwitchExp where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the switch case values -/
  cases : List Nat
  /-- the case arm bodies -/
  arms : ExpList
  /-- the default arm expression -/
  dflt : Exp

/-- The `Exp.switch` term built from `SwitchExp`. -/
private abbrev SwitchExp.toExp (sw : SwitchExp) : Exp :=
  .switch sw.scrut sw.cases sw.arms sw.dflt

open Embed in
/-- Helper for the `switch` case of `eval_embed`. -/
private theorem eval_embed_switch {g : EmbedGoal} {sw : SwitchExp} (p : EvalPrem g sw.toExp)
    (armStep :
      ∀ (i : Nat),
        Movable g.env.ctx sw.arms.callees (visitArm g.env.ctx sw.arms i g.small.tick) →
          inScopeArms g.env.k sw.arms = true →
          g.env.embed.Fits g.env.k g.small.tick g.big.tick →
          sw.arms.evalArm g.env.ctx i g.small.tick = some g.out →
          ∃ out',
            sw.arms.evalArm g.env.ctx i g.big.tick = some out' ∧
              g.env.embed.EvalOut g.env.ctx g.out (visitArm g.env.ctx sw.arms i g.big.tick) out')
    (dfltStep :
      Movable g.env.ctx sw.dflt.callees (visits g.env.ctx sw.dflt g.small.tick) →
        inScope g.env.k sw.dflt = true →
        g.env.embed.Fits g.env.k g.small.tick g.big.tick →
        sw.dflt.eval g.env.ctx g.small.tick = some g.out →
        ∃ out',
          sw.dflt.eval g.env.ctx g.big.tick = some out' ∧
            g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx sw.dflt g.big.tick) out')
    (h : sw.toExp.eval g.env.ctx g.small = some g.out) :
    ∃ out',
      sw.toExp.eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx sw.toExp g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  rcases sw with ⟨scrut, cases, arms, dflt⟩
  obtain ⟨mov, scope, fits⟩ := p
  dsimp only [SwitchExp.toExp] at mov scope fits armStep dfltStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  split at h <;> (try cases h)
  rename_i n found
  have hN := (fits.scope ctx.width).nat scope.1.1 found
  simp only [hN]
  split at h
  · rename_i i picked
    obtain ⟨out', ev, eo⟩ :=
      armStep i
        (mov.sub (fun _ m => by simp [Exp.callees, m])
          (fun _ m => by simp [visits, found, picked, m]))
        scope.1.2 fits.tick h
    simpa only [visits, hN, picked] using
      ⟨out', ev, evalOut_cons (vh := ⟨ctx, embed, .switch scrut cases arms dflt, big⟩) trivial eo⟩
  · rename_i none'
    obtain ⟨out', ev, eo⟩ :=
      dfltStep
        (mov.sub (fun _ m => by simp [Exp.callees, m])
          (fun _ m => by simp [visits, found, none', m]))
        scope.2 fits.tick h
    simpa only [visits, hN, none'] using
      ⟨out', ev, evalOut_cons (vh := ⟨ctx, embed, .switch scrut cases arms dflt, big⟩) trivial eo⟩

open Embed in
/-- Helper for the `assign` case of `eval_embed`. -/
private theorem eval_embed_assign {g : EmbedGoal} {p : Place} {rhs : Exp}
    (prem : EvalPrem g (.assign p rhs))
    (rhsStep :
      ∀ o,
        Movable g.env.ctx rhs.callees (visits g.env.ctx rhs g.small.tick) →
          inScope g.env.k rhs = true →
          g.env.embed.Fits g.env.k g.small.tick g.big.tick →
          rhs.eval g.env.ctx g.small.tick = some o →
          ∃ o',
            rhs.eval g.env.ctx g.big.tick = some o' ∧
              g.env.embed.EvalOut g.env.ctx o (visits g.env.ctx rhs g.big.tick) o')
    (h : (Exp.assign p rhs).eval g.env.ctx g.small = some g.out) :
    ∃ out',
      (Exp.assign p rhs).eval g.env.ctx g.big = some out' ∧
        g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx (.assign p rhs) g.big) out' := by
  rcases g with ⟨⟨ctx, embed, k⟩, small, big, out⟩
  obtain ⟨mov, scope, fits⟩ := prem
  dsimp only at mov scope fits rhsStep h ⊢
  simp only [inScope, Bool.and_eq_true, Exp.eval] at scope h ⊢
  rw [visits, ← append_nil_match (visits ctx rhs big.tick) (rhs.eval ctx big.tick)]
  exact
    eval_embed_step (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (sp :=
      ⟨.assign p rhs, rhs, fun v s =>
        match p.resolve ctx.width s with
        | some path => (s.set path v).map (Outcome.value .unit)
        | none => none,
        fun v s =>
        match p.resolve ctx.width s with
        | some path => (s.set path v).map (Outcome.value .unit)
        | none => none,
        fun _ _ => []⟩)
      fits
      ⟨trivial, fun o found =>
        rhsStep o (mov.sub (fun _ m => m) (fun _ m => by simp [visits, m])) scope.2 fits.tick found⟩
      h fun v s s' _ fits' ok h => by
      dsimp only at h ⊢
      cases res : p.resolve ctx.width s <;> simp only [res, reduceCtorEq] at h
      rename_i path
      obtain ⟨resolved', notWhole⟩ := (fits'.scope ctx.width).resolve fits'.fine scope.1 res
      simp only [resolved']
      obtain ⟨s2, written, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b2, written', holds2⟩ := fits'.pair.set written notWhole
      exact
        ⟨Outcome.value .unit b2, by simp only [written', Option.map_some],
          ⟨rfl, holds2, FineState.set ⟨embed, s, fits'.fine⟩ ok written, rfl⟩, fun _ m => by
          cases m⟩

open Embed in
/-- Dispatch helper for all non-recursive leaf expressions. -/
private theorem eval_embed_leaf {g : EmbedGoal} :
    ∀ {e : Exp},
      (match e with
          | .atom _ | .ctor .. | .ret _ | .brk | .cont | .mk .. | .bin .. | .checked .. | .un .. |
            .read _ | .borrow .. | .borrow2 .. | .slice .. | .len _ => true
          | _ => false) =
          true →
        inScope g.env.k e = true →
        g.env.embed.Fits g.env.k g.small g.big →
        e.eval g.env.ctx g.small = some g.out →
        ∃ out',
          e.eval g.env.ctx g.big = some out' ∧
            g.env.embed.EvalOut g.env.ctx g.out (visits g.env.ctx e g.big) out'
  | .atom _, _, scope, fits, h | .ctor .., _, scope, fits, h | .ret _, _, scope, fits, h | .brk, _,
    scope, fits, h | .cont, _, scope, fits, h | .mk .., _, scope, fits, h =>
    eval_embed_atom rfl scope fits h
  | .bin .., _, scope, fits, h | .checked .., _, scope, fits, h | .un .., _, scope, fits, h =>
    eval_embed_op rfl scope fits h
  | .read _, _, scope, fits, h | .borrow .., _, scope, fits, h | .borrow2 .., _, scope, fits, h |
    .slice .., _, scope, fits, h | .len _, _, scope, fits, h => eval_embed_place rfl scope fits h
  | .call .., isLeaf, _, _, _ | .letIn .., isLeaf, _, _, _ | .assign .., isLeaf, _, _, _ | .seq ..,
    isLeaf, _, _, _ | .ite .., isLeaf, _, _, _ | .matchEnum .., isLeaf, _, _, _ | .switch ..,
    isLeaf, _, _, _ | .loop .., isLeaf, _, _, _ => by cases isLeaf

open Embed in
mutual
/-- A run in the caller's store. A term in scope of `k` variables that runs from a state of
the frame to an outcome, whose callees give back no reference when passed none and whose calls
pass values without references, runs from any state of the caller's store that holds the frame,
with the window's cell below the term's variables and no value naming that cell as a whole, to an
outcome that holds the frame's outcome and preserves valid call arguments at every visit. -/
public theorem eval_embed (ctx : Ctx) (embed : Embed) :
    ∀ (e : Exp) (k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx e.callees (visits ctx e small) →
        inScope k e = true →
        embed.Fits k small big →
        e.eval ctx small = some out →
        ∃ out', e.eval ctx big = some out' ∧ embed.EvalOut ctx out (visits ctx e big) out'
  | .call callee sig args, k, small, big, out, mov, scope, fits, h =>
    eval_embed_call (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (c := ⟨callee, sig, args⟩) mov scope
      fits h
  | .letIn ty bound body, k, small, big, out, mov, scope, fits, h =>
    eval_embed_letIn (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (l := ⟨ty, bound, body⟩)
      ⟨mov, scope, fits⟩ (fun o => eval_embed ctx embed bound k _ _ o)
      (fun _ _ _ o => eval_embed ctx embed body (k + 1) _ _ o) h
  | .assign p rhs, k, small, big, out, mov, scope, fits, h =>
    eval_embed_assign (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) ⟨mov, scope, fits⟩
      (fun o => eval_embed ctx embed rhs k _ _ o) h
  | .seq first second, k, small, big, out, mov, scope, fits, h =>
    eval_embed_seq (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) ⟨mov, scope, fits⟩
      (fun o => eval_embed ctx embed first k _ _ o)
      (fun s b => eval_embed ctx embed second k s b out) h
  | .ite cond a b, k, small, big, out, mov, scope, fits, h =>
    eval_embed_ite (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (it := ⟨cond, a, b⟩) ⟨mov, scope, fits⟩
      (eval_embed ctx embed a k _ _ out) (eval_embed ctx embed b k _ _ out) h
  | .matchEnum scrut arms, k, small, big, out, mov, scope, fits, h =>
    eval_embed_matchEnum (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) ⟨mov, scope, fits⟩
      (fun tag _ o => evalArm_embed ctx embed arms tag (k + 1) _ _ o) h
  | .switch scrut cases arms dflt, k, small, big, out, mov, scope, fits, h =>
    eval_embed_switch (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (sw := ⟨scrut, cases, arms, dflt⟩)
      ⟨mov, scope, fits⟩ (fun i => evalArm_embed ctx embed arms i k _ _ out)
      (eval_embed ctx embed dflt k _ _ out) h
  | .loop ty lo hi limit body, k, small, big, out, mov, scope, fits, h =>
    eval_embed_loop (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) (l := ⟨ty, lo, hi, limit, body⟩)
      ⟨mov, scope, fits⟩
      (fun _ _ _ o gb fp r =>
        eval_embed ctx embed body (k + 1) _ _ o
          ⟨fun _ m => mov.refFree _ (by simp [Exp.callees, m]), gb⟩
          ((Bool.and_eq_true _ _).mp scope).2 fp r)
      h
  | .atom _, k, small, big, out, _, scope, fits, h | .ctor .., k, small, big, out, _, scope, fits,
    h | .ret _, k, small, big, out, _, scope, fits, h | .brk, k, small, big, out, _, scope, fits,
    h | .cont, k, small, big, out, _, scope, fits, h | .mk .., k, small, big, out, _, scope, fits,
    h | .bin .., k, small, big, out, _, scope, fits, h | .checked .., k, small, big, out, _, scope,
    fits, h | .un .., k, small, big, out, _, scope, fits, h | .read _, k, small, big, out, _, scope,
    fits, h | .borrow .., k, small, big, out, _, scope, fits, h | .borrow2 .., k, small, big, out,
    _, scope, fits, h | .slice .., k, small, big, out, _, scope, fits, h | .len _, k, small, big,
    out, _, scope, fits, h =>
    eval_embed_leaf (g := ⟨⟨ctx, embed, k⟩, small, big, out⟩) rfl scope fits h
/-- Arms run the same way in the caller's store, as `eval_embed` says of a term. -/
private theorem evalArm_embed (ctx : Ctx) (embed : Embed) :
    ∀ (arms : ExpList) (i k : Nat) (small big : State) (out : Core.Outcome),
      Movable ctx arms.callees (visitArm ctx arms i small) →
        inScopeArms k arms = true →
        embed.Fits k small big →
        arms.evalArm ctx i small = some out →
        ∃ out',
          arms.evalArm ctx i big = some out' ∧ embed.EvalOut ctx out (visitArm ctx arms i big) out'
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

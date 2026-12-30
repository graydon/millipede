module

public import Millipede.Core.SemSteps

/-!
# Lawful value and store path optics

This module centralises the optic laws for `Val.get`, `Val.set`, `State.get`, `State.set`,
`Place.resolve`, and contiguous array-window runs in `Core`.

- Value optics: `Val.SetCons`, `Val.set_cons_inv`, `Val.get_hom`, `Val.set_hom`, `Val.pred_get`,
  and `Val.pred_set`.
- Store optics: `State.cellAt_lt`, `State.root_lt`, `State.cellAt_last`, `State.SetStep`,
  `State.set_inv`, `State.get_append`, `State.set_append`, `State.get_set_self`,
  `State.set_set_self`, `State.set_get_self`, `State.set_of_get`, and `State.cellAt_set_ne`.
- Frame-extension and place-resolution optics: `State.cellAt_above`, `State.get_above`,
  `State.set_above`, `Place.resolve_var_some`, `Place.resolve_deref_var`, `Place.resolve_same`,
  `State.set_same`, and `Path.isPrefixOf_append`.
- Contiguous window-run list optics: `List.getElem?_run`, `List.set_run`, `List.take_drop_run`,
  `List.splice_run`, and `List.take_drop_self`.
-/

namespace Millipede.Core

/-! ## Value path optics -/

/-- Decomposition of a successful `Val.set` on an aggregate at a non-empty selector. This is
proof-only evidence. -/
public structure Val.SetCons (elems : List Val) (k : Nat) (rest : List Nat)
    (x v' elem elem' : Val) : Prop where
  /-- the original element at index `k` -/
  found : elems[k]? = some elem
  /-- updating `elem` at `rest` yields `elem'` -/
  set : elem.set rest x = some elem'
  /-- the updated aggregate replaces index `k` with `elem'` -/
  eq : v' = .agg (elems.set k elem')

/-- A successful `Val.set` on an aggregate at a non-empty selector decomposes into an element lookup
and recursive update. -/
public theorem Val.set_cons_inv {elems : List Val} {k : Nat} {rest : List Nat} {x v' : Val}
    (h : Val.set (.agg elems) (k :: rest) x = some v') :
    ∃ elem elem', Val.SetCons elems k rest x v' elem elem' := by
  simp only [Val.set] at h
  cases hk : elems[k]? <;> simp only [hk, reduceCtorEq] at h
  rename_i elem
  cases hs : elem.set rest x <;> simp only [hs, Option.some.injEq, reduceCtorEq] at h
  exact ⟨elem, _, ⟨hk, hs, h.symm⟩⟩

/-- Replacing a part of a value at a concatenated selector replaces the second part inside the
first. -/
private theorem Val.set_append :
    ∀ (v : Val) (a b : List Nat) (x : Val),
      v.set (a ++ b) x = (v.get a).bind fun u => (u.set b x).bind fun u' => v.set a u'
  | v, [], b, x => by
    simp only [List.nil_append, Val.get, Option.bind_some]
    cases v.set b x <;> rfl
  | v, k :: rest, b, x => by
    cases v with
    | agg elems =>
      simp only [List.cons_append, Val.set, Val.get]
      cases elems[k]? with
      | none => rfl
      | some elem =>
        simp only [Val.set_append elem rest b x]
        cases elem.get rest with
        | none => rfl
        | some u =>
          simp only [Option.bind_some]
          cases u.set b x <;> rfl
    | _ => rfl

/-- Reading a selector just updated by `Val.set` returns the replacement value. -/
private theorem Val.get_set_self :
    ∀ (v : Val) (sel : List Nat) (x v' : Val), v.set sel x = some v' → v'.get sel = some x
  | _, [], _, _, h => by
    cases h
    rfl
  | .agg elems, k :: rest, x, v', h => by
    obtain ⟨elem, elem', res⟩ := Val.set_cons_inv h
    rw [res.eq]
    simp only [Val.get, List.getElem?_set_self (List.getElem?_eq_some_iff.mp res.found).1]
    exact Val.get_set_self elem rest x elem' res.set
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h | .ref _,
    _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by cases h

/-- Updating the same selector twice in a value overwrites the first update. -/
private theorem Val.set_set_self :
    ∀ (v : Val) (sel : List Nat) (x y v' : Val), v.set sel x = some v' → v'.set sel y = v.set sel y
  | _, [], _, _, _, h => by
    cases h
    rfl
  | .agg elems, k :: rest, x, y, v', h => by
    obtain ⟨elem, elem', res⟩ := Val.set_cons_inv h
    rw [res.eq]
    simp only [Val.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp res.found).1,
      res.found, Val.set_set_self elem rest x y elem' res.set]
    cases elem.set rest y <;> simp only [List.set_set]
  | .unit, _ :: _, _, _, _, h | .scalar .., _ :: _, _, _, _, h | .enum .., _ :: _, _, _, _, h |
    .ref _, _ :: _, _, _, _, h | .slice .., _ :: _, _, _, _, h => by cases h

/-- Writing back the value already stored at a selector leaves the value unchanged. -/
private theorem Val.set_get_self :
    ∀ (v : Val) (sel : List Nat) (u : Val), v.get sel = some u → v.set sel u = some v
  | _, [], _, h => by
    cases h
    rfl
  | .agg elems, k :: rest, u, h => by
    simp only [Val.get] at h
    cases found : elems[k]? <;> simp only [found, reduceCtorEq] at h
    simp only [Val.set, found, Val.set_get_self _ rest u h, Option.some.injEq, Val.agg.injEq]
    rw [← (List.getElem?_eq_some_iff.mp found).2, List.set_getElem_self]
  | .unit, _ :: _, _, h | .scalar .., _ :: _, _, h | .enum .., _ :: _, _, h | .ref _, _ :: _, _, h |
    .slice .., _ :: _, _, h => by cases h

/-- Any readable selector in a value can be updated to any new value. -/
private theorem Val.set_of_get :
    ∀ (v : Val) (sel : List Nat) (u x : Val), v.get sel = some u → ∃ v', v.set sel x = some v'
  | _, [], _, x, _ => ⟨x, rfl⟩
  | .agg elems, k :: rest, u, x, h => by
    simp only [Val.get] at h
    cases found : elems[k]? <;> simp only [found, reduceCtorEq] at h
    obtain ⟨e', hset⟩ := Val.set_of_get _ rest u x h
    exact ⟨.agg (elems.set k e'), by simp only [Val.set, found, hset]⟩
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h | .ref _,
    _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by cases h

/-- Any aggregate-preserving value map `f` commutes with `Val.get`. -/
public theorem Val.get_hom {f : Val → Val} (hAgg : ∀ elems, f (.agg elems) = .agg (elems.map f))
    (hNonAgg : ∀ v, (∀ elems, v ≠ .agg elems) → ∀ elems, f v ≠ .agg elems) :
    ∀ (sel : List Nat) (v : Val), (f v).get sel = (v.get sel).map f
  | [], _ => rfl
  | k :: rest, v => by
    cases v with
    | agg elems =>
      rw [hAgg]
      simp only [Val.get, List.getElem?_map]
      cases elems[k]? <;>
        simp only [Option.map_none, Option.map_some, Val.get_hom hAgg hNonAgg rest]
    | _ =>
      cases hf : f _ with
      | agg elems => exact absurd hf (hNonAgg _ (fun _ h => by cases h) elems)
      | _ => rfl

/-- Any aggregate-preserving value map `f` commutes with `Val.set`. -/
public theorem Val.set_hom {f : Val → Val} (hAgg : ∀ elems, f (.agg elems) = .agg (elems.map f))
    (hNonAgg : ∀ v, (∀ elems, v ≠ .agg elems) → ∀ elems, f v ≠ .agg elems) :
    ∀ (sel : List Nat) (v new : Val), (f v).set sel (f new) = (v.set sel new).map f
  | [], _, _ => rfl
  | k :: rest, v, new => by
    cases v with
    | agg elems =>
      rw [hAgg]
      simp only [Val.set, List.getElem?_map]
      cases elems[k]? <;> try rfl
      simp only [Option.map_some, Val.set_hom hAgg hNonAgg rest]
      cases Val.set _ rest new <;> simp only [Option.map_none, Option.map_some, List.map_set, hAgg]
    | _ =>
      cases hf : f _ with
      | agg elems => exact absurd hf (hNonAgg _ (fun _ h => by cases h) elems)
      | _ => rfl

/-- Any predicate inherited by aggregate elements is preserved by `Val.get`. -/
public theorem Val.pred_get {P : Val → Prop} (hAgg : ∀ elems, P (.agg elems) → ∀ x ∈ elems, P x) :
    ∀ (sel : List Nat) (v u : Val), P v → v.get sel = some u → P u
  | [], _, _, pv, h => by
    cases h
    exact pv
  | k :: rest, v, u, pv, h => by
    cases v with
    | agg elems =>
      simp only [Val.get] at h
      cases found : elems[k]? <;> simp only [found, reduceCtorEq] at h
      exact Val.pred_get hAgg rest _ u (hAgg elems pv _ (List.mem_of_getElem? found)) h
    | _ => cases h

/-- Any predicate characterized elementwise on aggregates is preserved by `Val.set`. -/
public theorem Val.pred_set {P : Val → Prop} (hAgg : ∀ elems, P (.agg elems) ↔ ∀ x ∈ elems, P x) :
    ∀ (sel : List Nat) (v new u : Val), P v → P new → v.set sel new = some u → P u
  | [], _, _, _, _, pNew, h => by
    cases h
    exact pNew
  | k :: rest, v, new, u, pv, pNew, h => by
    cases v with
    | agg elems =>
      have all := (hAgg elems).mp pv
      obtain ⟨elem, elem', res⟩ := Val.set_cons_inv h
      rw [res.eq]
      have pElem :=
        Val.pred_set hAgg rest elem new elem' (all elem (List.mem_of_getElem? res.found)) pNew
          res.set
      exact
        (hAgg _).mpr fun x m =>
          (List.mem_or_eq_of_mem_set m).elim (all x) fun hEq => by
            rw [hEq]
            exact pElem
    | _ => cases h

/-! ## Store cell and path optics -/

/-- A successful `State.cellAt` lookup implies the level lies below `st.cells.length`. -/
public theorem State.cellAt_lt {st : State} {level : Nat} {v : Val} (h : st.cellAt level = some v) :
    level < st.cells.length := by
  simp only [State.cellAt] at h
  split at h <;>
    first
    | assumption
    | cases h

/-- A successful `State.get` implies the path root lies below `st.cells.length`. -/
public theorem State.root_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h
  exact State.cellAt_lt found

/-- Looking up cell level `st.cells.length - 1 - idx` returns de Bruijn variable `idx`. -/
private theorem State.cellAt_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt, ite_eq_left (by omega : st.cells.length - 1 - idx < st.cells.length),
    show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

/-- Level 0 of a cell list ending with `x` holds `x`. -/
public theorem State.cellAt_last {cells : List Val} {x : Val} {world : World} {steps : Nat} :
    (⟨cells ++ [x], world, steps⟩ : State).cellAt 0 = some x := by
  simp only [State.cellAt, List.length_append, List.length_singleton, Nat.zero_lt_succ, ↓reduceIte,
    Nat.add_sub_cancel, Nat.sub_zero, List.getElem?_append_right (Nat.le_refl cells.length),
    Nat.sub_self, List.getElem?_cons_zero]

/-- Decomposition of a successful `State.set` at `path`, naming the old and new root cells and the
updated cell list. This is proof-only evidence. -/
public structure State.SetStep (st st' : State) (path : Path) (v cell cell' : Val) : Prop where
  /-- the root cell in `st` before the write -/
  found : st.cellAt path.root = some cell
  /-- updating the root cell at `path.sel` produces `cell'` -/
  set : cell.set path.sel v = some cell'
  /-- `path.root` holds `cell'` in `st'` -/
  got : st'.cellAt path.root = some cell'
  /-- `st'.cells` updates only the entry for `path.root` -/
  cells : st'.cells = st.cells.set (st.cells.length - 1 - path.root) cell'

/-- A successful `State.set` decomposes into a root lookup, `Val.set`, and single-cell update. -/
public theorem State.set_inv {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : ∃ cell cell', State.SetStep st st' path v cell cell' := by
  simp only [State.set] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h
  rename_i cell
  cases set : cell.set path.sel v <;> simp only [set, Option.some.injEq, reduceCtorEq] at h
  subst h
  have lt := State.cellAt_lt found
  refine ⟨cell, _, ⟨found, set, ?_, rfl⟩⟩
  simp only [State.cellAt, List.length_set, ite_eq_left lt]
  exact List.getElem?_set_self (by omega)

/-- Reading a concatenated path in a store reads the prefix path then the suffix selector. -/
public theorem State.get_append {st : State} {root : Nat} {a b : List Nat} :
    st.get ⟨root, a ++ b⟩ = (st.get ⟨root, a⟩).bind (·.get b) := by
  simp only [State.get]
  cases st.cellAt root <;>
    first
    | rfl
    | exact Val.get_append _ a b

/-- Writing a concatenated path in a store updates the suffix inside the prefix value and writes
that prefix value back. -/
public theorem State.set_append {st : State} {root : Nat} {a b : List Nat} {x : Val} :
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

/-- Reading a path just written by `State.set` yields the written value. -/
public theorem State.get_set_self {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.get path = some v := by
  obtain ⟨cell, cell', res⟩ := State.set_inv h
  simp only [State.get, res.got]
  exact Val.get_set_self cell path.sel v cell' res.set

/-- Writing the same path twice in a store overwrites the first write. -/
public theorem State.set_set_self {st st' : State} {path : Path} {v w : Val}
    (h : st.set path v = some st') : st'.set path w = st.set path w := by
  obtain ⟨cell, cell', res⟩ := State.set_inv h
  have hw := State.set_world h
  have hs := State.set_steps h
  simp only [State.set, res.got, res.found, Val.set_set_self cell path.sel v w cell' res.set,
    res.cells, List.length_set]
  cases cell.set path.sel w with
  | none => rfl
  | some _ =>
    obtain ⟨_, _, _⟩ := st'
    simp only at hw hs
    simp only [List.set_set, hw, hs]

/-- Writing a path with the value it already holds leaves the store unchanged. -/
public theorem State.set_get_self {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    st.set path v = some st := by
  simp only [State.get] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h
  rename_i cell
  have lt := State.cellAt_lt found
  have got : st.cells[st.cells.length - 1 - path.root]? = some cell := by
    simpa only [State.cellAt, ite_eq_left lt] using found
  have hElem := List.getElem?_eq_some_iff.mp got
  simp only [State.set, found, Val.set_get_self cell path.sel v h]
  rw [← hElem.2, List.set_getElem_self]

/-- Any readable path in a store can be updated to any new value, preserving `world` and `steps`. -/
public theorem State.set_of_get {st : State} {path : Path} {u : Val} (h : st.get path = some u)
    (x : Val) : ∃ cells', st.set path x = some { st with cells := cells' } := by
  simp only [State.get] at h
  cases found : st.cellAt path.root <;> simp only [found, reduceCtorEq] at h
  obtain ⟨c', hset⟩ := Val.set_of_get _ path.sel u x h
  exact ⟨st.cells.set (st.cells.length - 1 - path.root) c', by simp only [State.set, found, hset]⟩

/-- Updating a path leaves cells at every other root level unchanged. -/
public theorem State.cellAt_set_ne {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') {level : Nat} (ne : level ≠ path.root) :
    st'.cellAt level = st.cellAt level := by
  obtain ⟨_, _, res⟩ := State.set_inv h
  have lt := State.cellAt_lt res.found
  simp only [State.cellAt, res.cells, List.length_set]
  split
  · rw [List.getElem?_set_ne (by omega)]
  · rfl

/-! ## Frame extension, `Same`, and place resolution -/

/-- Prepending cells above `st.cells` leaves every level below `st.cells.length` unchanged. -/
public theorem State.cellAt_above {s st : State} {above : List Val} {level : Nat}
    (cells : s.cells = above ++ st.cells) (lt : level < st.cells.length) :
    s.cellAt level = st.cellAt level := by
  simp only [State.cellAt, cells, List.length_append, ite_eq_left lt,
    ite_eq_left (by omega : level < above.length + st.cells.length)]
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

/-- A path into the cells below reads the same value with more cells prepended above them. -/
public theorem State.get_above {s st : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.get path = some v) : s.get path = some v := by
  simpa only [State.get, State.cellAt_above cells (State.root_lt h)] using h

/-- A path into the cells below updates them alike with more cells prepended above them. -/
public theorem State.set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } := by
  obtain ⟨_, _, res⟩ := State.set_inv h
  have lt := State.cellAt_lt res.found
  simp only [State.set, State.cellAt_above cells lt, res.found, res.set, cells, List.length_append,
    res.cells, Option.some.injEq, State.mk.injEq, and_true]
  rw [show
      above.length + st.cells.length - 1 - path.root =
        above.length + (st.cells.length - 1 - path.root)
      by omega,
    List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]

/-- A present de Bruijn variable resolves to its level and reads back its stored value. -/
public theorem Place.resolve_var_some {width : Width} {st : State} {idx : Nat} {v : Val}
    (h : st.cells[idx]? = some v) :
    (Place.var idx).resolve width st = some ⟨st.cells.length - 1 - idx, []⟩ ∧
      st.get ⟨st.cells.length - 1 - idx, []⟩ = some v := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp only [Place.resolve, State.get, ite_eq_left lt, State.cellAt_var lt, h, Val.get, and_self]

/-- Dereferencing a variable cell holding `.ref path` resolves directly to `path`. -/
public theorem Place.resolve_deref_var {width : Width} {st : State} {idx : Nat} {path : Path}
    (h : st.cells[idx]? = some (.ref path)) :
    (Place.deref (.var idx)).resolve width st = some path := by
  simp only [Place.resolve, ite_eq_left (List.getElem?_eq_some_iff.mp h).1,
    (Place.resolve_var_some (width := width) h).2]

private theorem State.Same.zeroSteps {a b : State} (same : a.Same b) :
    ({ a with steps := 0 } : State) = { b with steps := 0 } := by
  cases a
  cases b
  simp only [State.Same] at same
  simp only [same.1, same.2]

/-- States with the same cells and world resolve every place alike. -/
public theorem Place.resolve_same {width : Width} {a b : State} (same : a.Same b) (p : Place) :
    p.resolve width b = p.resolve width a := by
  rw [State.eq_addSteps a, State.eq_addSteps b, Place.resolve_addSteps, Place.resolve_addSteps,
    same.zeroSteps]

/-- States with the same cells and world update any path to states that remain `State.Same`. -/
public theorem State.set_same {a b a' : State} (same : a.Same b) {path : Path} {v : Val}
    (written : a.set path v = some a') : ∃ b', b.set path v = some b' ∧ a'.Same b' := by
  rw [State.eq_addSteps a, State.addSteps_set, same.zeroSteps] at written
  rw [State.eq_addSteps b, State.addSteps_set]
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp written
  exact ⟨s.addSteps b.steps, by simp [hs], rfl, rfl⟩

/-- Stripping a common list prefix preserves `List.isPrefixOf`. -/
public theorem Path.isPrefixOf_append :
    ∀ (l a b : List Nat), (l ++ a).isPrefixOf (l ++ b) = a.isPrefixOf b
  | [], _, _ => rfl
  | _ :: l, a, b => by simp [Path.isPrefixOf_append l a b]

/-! ## Contiguous window-run list optics -/

/-- Indexing at `s + k` into `arr.take s ++ mid ++ tail` reads `mid[k]?` when `s ≤ arr.length` and
`k < mid.length`. -/
public theorem List.getElem?_run {α : Type} {arr mid tail : List α} {s k : Nat}
    (fits : s ≤ arr.length) (lt : k < mid.length) :
    (arr.take s ++ mid ++ tail)[s + k]? = mid[k]? := by
  have short := List.length_take_of_le fits
  rw [List.getElem?_append_left
      (by
        simp only [List.length_append, short]
        omega),
    List.getElem?_append_right (by omega), short, Nat.add_sub_cancel_left]

/-- Updating index `s + k` of `arr.take s ++ mid ++ tail` updates `mid` at `k`. -/
public theorem List.set_run {α : Type} {arr mid tail : List α} {s k : Nat} {x : α}
    (fits : s ≤ arr.length) (lt : k < mid.length) :
    (arr.take s ++ mid ++ tail).set (s + k) x = arr.take s ++ mid.set k x ++ tail := by
  have short := List.length_take_of_le fits
  rw [List.set_append_left _ _
      (by
        simp only [List.length_append, short]
        omega),
    List.set_append_right _ _ (by omega), short, Nat.add_sub_cancel_left]

/-- Slicing `[s + start, s + start + len)` out of `arr.take s ++ mid ++ tail` extracts the
corresponding sub-run of `mid`. -/
public theorem List.take_drop_run {α : Type} {arr mid tail : List α} {s start len : Nat}
    (fits : s ≤ arr.length) (inside : start + len ≤ mid.length) :
    ((arr.take s ++ mid ++ tail).drop (s + start)).take len = (mid.drop start).take len := by
  have short := List.length_take_of_le fits
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), short,
    Nat.add_sub_cancel_left, List.nil_append, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length
      (by
        simp only [List.length_drop]
        omega)]

/-- Splicing `new` of length `len` at offset `s + start` into `arr.take s ++ mid ++ tail` splices
`new` into `mid` at offset `start`. -/
public theorem List.splice_run {α : Type} {arr mid tail new : List α} {s start len : Nat}
    (fits : mid.length = 0 ∨ s ≤ arr.length) (inside : start + len ≤ mid.length)
    (newLen : new.length = len) :
    (arr.take s ++ mid ++ tail).take (s + start) ++ new ++
        (arr.take s ++ mid ++ tail).drop (s + start + len) =
      arr.take s ++ (mid.take start ++ new ++ mid.drop (start + len)) ++ tail := by
  rcases fits with empty | le
  · obtain rfl := List.eq_nil_of_length_eq_zero empty
    obtain ⟨rfl, rfl⟩ : start = 0 ∧ len = 0 := by
      simp only [List.length_nil] at inside
      omega
    obtain rfl := List.eq_nil_of_length_eq_zero newLen
    simp [List.take_append_drop]
  · have short := List.length_take_of_le le
    rw [List.append_assoc (arr.take s), List.take_append, List.drop_append, short,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
      show s + start + len - s = start + len by omega, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
    simp

/-- Splitting a list into prefix `take s`, run `(drop s).take n`, and the remaining suffix
reconstructs the list. -/
public theorem List.take_drop_self {α : Type} (arr : List α) (s n : Nat) :
    arr.take s ++ (arr.drop s).take n ++ arr.drop (s + ((arr.drop s).take n).length) = arr := by
  rw [List.append_assoc, ← List.drop_drop, List.length_take]
  rcases Nat.le_total n (arr.drop s).length with h | h
  · rw [Nat.min_eq_left h, List.take_append_drop, List.take_append_drop]
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le (Nat.le_refl _), List.take_of_length_le h,
      List.append_nil, List.take_append_drop]

end Millipede.Core

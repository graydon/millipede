module

public import Millipede.Compile.LowerSimFresh
public import Millipede.Compile.BorrowSoundCall

/-!
# Entering and leaving a variable's scope in the simulation of lower

A `let`, a loop and a `match` arm bind a variable for the term they run, and `Inv` must then hold
of the scope with one more innermost cell. `Inv.push` gives it from `Inv` of the outer scope, a
home for the variable in storage allocated after the outer cells, and the variable's value held
there, and `Inv.pop` drops the cell again when the term ends.

Both rest on `Holds.congrHome`: whether a cell holds a value depends only on where the paths its
references name live, and every reference points at an older cell, so the cells below the new one
hold their values whether or not it is in scope.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias

/-! ## Levels of the store -/

/-- The cells of a scope with one more variable are its cell and the scope's. -/
theorem cellsOf_push {width : Width} (run : Run width) (scope : Scope) (v : Var) :
    cellsOf run (scope.push v) = varCell run.dataAddr v :: cellsOf run scope := by
  simp [cellsOf, Scope.push]

/-- A new innermost cell leaves the cells at the existing levels where they were. -/
theorem cellAt_cons {cells : List Cell} {level : Nat} (cell : Cell) (lt : level < cells.length) :
    cellAt (cell :: cells) level = cellAt cells level := by
  simp only [cellAt, List.length_cons, lt, Nat.lt_succ_of_lt lt, ite_true]
  rw [show cells.length + 1 - 1 - level = (cells.length - 1 - level) + 1 by omega]
  rfl

/-- A new innermost cell leaves where the paths into the existing cells live. -/
theorem pathHome_cons {width : Width} {cells : List Cell} {path : Path} (cell : Cell)
    (lt : path.root < cells.length) : pathHome width (cell :: cells) path = pathHome width cells path := by
  simp only [pathHome, cellAt_cons cell lt]

/-! ## Where references point -/

/-- Two functions agree on each element of a list, so mapping either gives the same. -/
theorem mapM_congr {α β : Type} {f g : α → Option β} :
    (xs : List α) → (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp),
      mapM_congr xs fun y mem => h y (List.mem_cons_of_mem _ mem)]

section congr

-- the width of a word
variable {width : Width}
-- two ways of finding where a path lives
variable {homeOf homeOf' : Path → Option PathHome}
-- the level below which they agree
variable {lvl : Nat}

mutual
/-- A value's encoding depends only on where the paths its references name live. -/
theorem Ty.encodeIn_congr (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (ty : Ty) → (v : Val) → pointsBelow lvl v = true →
      Ty.encodeIn width homeOf' ty v = Ty.encodeIn width homeOf ty v
  | .unit, _, _ | .scalar _, _, _ | .slice .., _, _ | .slots .., _, _ => by simp [Ty.encodeIn]
  | .arr elem _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    rw [mapM_congr _ fun x mem => Ty.encodeIn_congr agree elem x (allPointBelow_iff.1 h x mem)]
  | .struct fields _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    next elems => rw [TyList.encodeFieldsIn_congr agree fields elems 0 h]
  | .enum payloads _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    next tag payload => rw [TyList.encodeAtIn_congr agree payloads tag payload h]
  | .ref _ _, v, h => by
    cases v <;> simp_all [pointsBelow, Ty.encodeIn, refAddr]
/-- A structure's encoding depends only on where the paths its references name live. -/
theorem TyList.encodeFieldsIn_congr
    (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (fields : TyList) → (vs : List Val) → (offset : Nat) → allPointBelow lvl vs = true →
      TyList.encodeFieldsIn width homeOf' fields vs offset =
        TyList.encodeFieldsIn width homeOf fields vs offset
  | .nil, _, _, _ => by simp [TyList.encodeFieldsIn]
  | .cons t ts, vs, offset, h => by
    cases vs with
    | nil => simp [TyList.encodeFieldsIn]
    | cons v rest =>
      simp only [allPointBelow, Bool.and_eq_true] at h
      simp only [TyList.encodeFieldsIn, Ty.encodeIn_congr agree t v h.1,
        TyList.encodeFieldsIn_congr agree ts rest _ h.2]
/-- An enum payload's encoding depends only on where the paths its references name live. -/
theorem TyList.encodeAtIn_congr (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (payloads : TyList) → (tag : Nat) → (v : Val) → pointsBelow lvl v = true →
      TyList.encodeAtIn width homeOf' payloads tag v = TyList.encodeAtIn width homeOf payloads tag v
  | .nil, _, _, _ => by simp [TyList.encodeAtIn]
  | .cons t ts, 0, v, h => by simp only [TyList.encodeAtIn, Ty.encodeIn_congr agree t v h]
  | .cons t ts, k + 1, v, h => by
    simp only [TyList.encodeAtIn, TyList.encodeAtIn_congr agree ts k v h]
end

/-- Whether a cell holds a value depends only on where the paths the value's references name
live. -/
theorem Holds.congrHome {fst : Flat.State width.bits} {cell : Cell} {v : Val}
    (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path)
    (below : pointsBelow lvl v = true) (h : Holds width homeOf fst cell v) :
    Holds width homeOf' fst cell v := by
  unfold Holds at h ⊢
  split at h
  · exact h
  · obtain ⟨admits, w, word, slot⟩ := h
    refine ⟨admits, w, ?_, slot⟩
    unfold wordOf at word ⊢; split at word <;> simp_all [pointsBelow, refAddr]
  · split at h <;> simp_all [pointsBelow, SliceHolds]
  · rwa [Ty.encodeIn_congr agree _ _ below]

end congr

/-! ## Spans -/

/-- Two spans that share no byte are disjoint. -/
theorem Span.disjoint_of_bytes {s t : Span}
    (apart : ∀ a, s.contains a = true → t.contains a = true → False) : s.disjoint t = true := by
  have := apart s.addr; have := apart t.addr
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at *
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  grind

/-- Disjointness of spans does not depend on their order. -/
theorem Span.disjoint_comm (s t : Span) : s.disjoint t = t.disjoint s := by
  simp only [Span.disjoint]
  cases s.len == 0 <;> cases t.len == 0 <;>
    simp only [Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_comm]

/-- The bytes of the data block below its size are readable and writable. -/
theorem frame_access {mem : Memory} {dataAddr dataBytes : Nat} {rest : List Region}
    (regions : mem.regions = frameRegion dataAddr dataBytes :: rest) {addr len : Nat}
    (lo : dataAddr ≤ addr) (hi : addr + len ≤ dataAddr + dataBytes) :
    mem.readable addr len = true ∧ mem.writable addr len = true := by
  simp only [Memory.readable, Memory.writable, regions, List.all_eq_true, List.mem_range,
    List.any_cons, frameRegion, Region.contains, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  exact ⟨fun i lt => .inl ⟨by omega, by omega⟩, fun i lt => .inl (by simp; omega)⟩

/-! ## References point down -/

/-- Every reference in the store points at a cell older than its own: the cell at index `i`,
level `length - 1 - i`, points below that level. -/
theorem pointsDown_iff {st : State} :
    pointsDown st = true ↔ ∀ i v, st.cells[i]? = some v →
      pointsBelow (st.cells.length - 1 - i) v = true := by
  simp only [pointsDown, State.cellAt, List.all_eq_true, List.mem_range]
  constructor
  · intro h i v hv
    have lt := (List.getElem?_eq_some_iff.1 hv).1
    have := h (st.cells.length - 1 - i) (by omega)
    have lt' : st.cells.length - 1 - i < st.cells.length := by omega
    rwa [ite_eq_left lt', show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega,
      hv] at this
  · intro h lvl lt
    rw [ite_eq_left lt]
    split
    · next v hv =>
      have := h _ v hv
      rwa [show st.cells.length - 1 - (st.cells.length - 1 - lvl) = lvl by omega] at this
    · rfl

/-- Dropping the newest cell keeps every reference pointing down. -/
theorem pointsDown_pop {st : State} (h : pointsDown st = true) : pointsDown st.pop = true := by
  rw [pointsDown_iff] at h ⊢
  intro i v hv
  simp only [State.pop, List.getElem?_tail, List.length_tail] at hv ⊢
  have := h (i + 1) v hv
  rwa [show st.cells.length - 1 - (i + 1) = st.cells.length - 1 - 1 - i by omega] at this

/-! ## Leaving a scope -/

/-- Dropping the innermost variable's cell keeps `Inv`, because the cells below it hold no
reference to it. -/
theorem Inv.pop {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {nv : Var}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run (scope.push nv) alloc st fst) :
    Inv run scope alloc st.pop fst := by
  have len := inv.cells.1
  rw [cellsOf_push, List.length_cons] at len
  have agree : ∀ path, path.root < (cellsOf run scope).length →
      homeIn run scope path = homeIn run (scope.push nv) path := fun path lt => by
    simp only [homeIn, cellsOf_push, pathHome_cons _ lt]
  have down := pointsDown_iff.1 inv.refsDown
  have mem : ∀ c ∈ cellsOf run scope, c ∈ cellsOf run (scope.push nv) := fun c h => by
    rw [cellsOf_push]; exact List.mem_cons_of_mem _ h
  refine
    { inv with
      scopeWidth := inv.scopeWidth
      cells := ⟨by simp [State.pop, len], fun i cell v hc hv => ?_⟩
      slots := by
        have := inv.slots
        rw [cellsOf_push, List.flatMap_cons] at this
        exact (List.nodup_append.1 this).2.1
      allocated :=
        { slots := fun n h => inv.allocated.slots n (by
            rw [cellsOf_push, List.flatMap_cons]; exact List.mem_append_right _ h)
          hidden := inv.allocated.hidden
          data := fun v h => inv.allocated.data v (List.mem_cons_of_mem _ h)
          top := inv.allocated.top }
      apart := fun i j ne s t hs ht => by
        have := inv.apart (i + 1) (j + 1) (by omega) s t
        simp only [cellsOf_push, List.getElem?_cons_succ] at this
        exact this hs ht
      spans := fun c h => inv.spans c (mem c h)
      hiddenBuf := fun bytes h => by
        obtain ⟨a, b, c, d⟩ := inv.hiddenBuf bytes h
        exact ⟨a, b, c, fun cell hc => d cell (mem cell hc)⟩
      refsDown := pointsDown_pop inv.refsDown }
  -- a cell below the innermost holds its value, whose references name cells below it
  simp only [State.pop, List.getElem?_tail] at hv
  have holds := inv.cells.2 (i + 1) cell v (by rw [cellsOf_push]; exact hc) hv
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  exact holds.congrHome agree
    (pointsBelow_mono (by omega) v (down (i + 1) v hv))

/-! ## Entering a scope -/

/-- What a new variable's home must be for `Inv` to extend to it: its slots and bytes were
allocated from `alloc` on and before `alloc'`, which fits in the data block. This is proof-only
evidence. -/
structure FreshHome {width : Width} (run : Run width) (alloc alloc' : Alloc) (nv : Var) :
    Prop where
  /-- the allocation state grows -/
  grows : Alloc.Grows alloc alloc'
  /-- the data block holds what is allocated -/
  fits : alloc'.dataMax ≤ run.dataBytes
  /-- the variable's slots are new -/
  slots : ∀ n ∈ (varCell run.dataAddr nv).slots, alloc.nextSlot ≤ n ∧ n < alloc'.nextSlot
  /-- the variable's bytes are new -/
  bytes : ∀ off, nv.home = .frame off →
    alloc.dataTop ≤ off ∧ off + nv.ty.size width ≤ alloc'.dataTop

/-- A variable's cell has a span only when its home is in the data block. -/
theorem varCell_span {width : Width} {dataAddr : Nat} {v : Var} {s : Span}
    (h : (varCell dataAddr v).span width = some s) :
    ∃ off, v.home = .frame off ∧ s = ⟨dataAddr + off, v.ty.size width, v.writable⟩ := by
  unfold varCell at h; split at h <;> (try split at h) <;> simp_all [Cell.span]

/-- A new variable's cell, in new storage, shares no byte with the cells of the scope or the
hidden result buffer, and its bytes are readable, writable and in the free stack. -/
theorem FreshHome.span {width : Width} {run : Run width} {scope : Scope} {alloc alloc' : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {nv : Var}
    (inv : Inv run scope alloc st fst) (home : FreshHome run alloc alloc' nv) {s : Span}
    (hs : (varCell run.dataAddr nv).span width = some s) :
    (∀ c ∈ cellsOf run scope, ∀ t, c.span width = some t → s.disjoint t = true) ∧
      (∀ bytes, scope.result = .hidden bytes → s.disjoint ⟨run.hidden, bytes, true⟩ = true) ∧
      s.addr + s.len ≤ 2 ^ width.bits ∧ fst.mem.readable s.addr s.len = true ∧
      fst.mem.writable s.addr s.len = true ∧ ∀ a, s.contains a = true → run.free a = true := by
  have runOk := inv.runOk
  -- the new bytes are those of the data block from the top of the outer variables' bytes
  obtain ⟨off, homeEq, rfl⟩ := varCell_span hs
  obtain ⟨lo, hi⟩ := home.bytes off homeEq
  have top := home.grows.fit inv.allocated.top
  have fits := home.fits
  have free : ∀ a, (Span.contains ⟨run.dataAddr + off, nv.ty.size width, nv.writable⟩ a) = true →
      run.free a = true := fun a h => by
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
    exact runOk.block a (by omega) (by omega)
  refine ⟨fun c hc t ht => ?_, fun bytes h => ?_, by have := runOk.blockEnd; simp; omega,
    (frame_access inv.regions (by simp) (by simp; omega)).1,
    (frame_access inv.regions (by simp) (by simp; omega)).2, free⟩
  · simp only [cellsOf, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩ | target
    · -- an outer variable's bytes lie below the top of the data block before the new one
      obtain ⟨off', hh, rfl⟩ := varCell_span ht
      have := inv.allocated.data w hw off' hh
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    · -- a target's bytes lie outside the free stack
      exact Span.disjoint_of_bytes fun a h h' => by
        simpa [runOk.targets c target t ht a h'] using free a h
  · obtain ⟨-, -, outside, -⟩ := inv.hiddenBuf bytes h
    exact Span.disjoint_of_bytes fun a h h' => by
      simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h'
      simpa [free a h] using (outside a h'.1 h'.2).1

/-- A new innermost variable, in new storage that holds its value, extends `Inv` to the scope
with the variable, when the references in the store still point down. -/
theorem Inv.push {width : Width} {run : Run width} {scope : Scope} {alloc alloc' : Alloc}
    {nv : Var} {st : Core.State} {fst : Flat.State width.bits} {v : Val}
    (inv : Inv run scope alloc st fst) (home : FreshHome run alloc alloc' nv)
    (holds : Holds width (homeIn run scope) fst (varCell run.dataAddr nv) v)
    (down : pointsDown (st.push v) = true) :
    Inv run (scope.push nv) alloc' (st.push v) fst := by
  have len := inv.cells.1
  have agree : ∀ path, path.root < (cellsOf run scope).length →
      homeIn run (scope.push nv) path = homeIn run scope path := fun path lt => by
    simp only [homeIn, cellsOf_push, pathHome_cons _ lt]
  have pushDown := pointsDown_iff.1 down
  have oldSlots : ∀ n ∈ (varCell run.dataAddr nv).slots,
      n ∉ (cellsOf run scope).flatMap Cell.slots ∧ n ∉ hiddenSlots scope := fun n h =>
    ⟨fun mem => by have := (inv.allocated.slots n mem).1; have := (home.slots n h).1; omega,
     fun mem => by have := inv.allocated.hidden n mem; have := (home.slots n h).1; omega⟩
  refine
    { inv with
      scopeWidth := inv.scopeWidth
      cells := ⟨by simp [State.push, cellsOf_push, len], fun i cell w hc hw => ?_⟩
      slots := by
        rw [cellsOf_push, List.flatMap_cons, List.nodup_append]
        refine ⟨?_, inv.slots, fun a ha b hb eq => (oldSlots a ha).1 (eq ▸ hb)⟩
        unfold Cell.slots; split <;> simp
      allocated :=
        { slots := fun n h => by
            rw [cellsOf_push, List.flatMap_cons, List.mem_append] at h
            rcases h with h | h
            · exact ⟨(home.slots n h).2, (oldSlots n h).2⟩
            · exact ⟨Nat.lt_of_lt_of_le (inv.allocated.slots n h).1 home.grows.slots,
                (inv.allocated.slots n h).2⟩
          hidden := fun n h => Nat.lt_of_lt_of_le (inv.allocated.hidden n h) home.grows.slots
          data := fun w h off hw => by
            rcases List.mem_cons.1 h with rfl | h
            · exact (home.bytes off hw).2
            · exact Nat.le_trans (inv.allocated.data w h off hw) home.grows.top
          top := home.grows.fit inv.allocated.top }
      apart := fun i j ne s t hs ht _ => by
        rw [cellsOf_push] at hs ht
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl ne
          | succ j =>
            exact (home.span inv hs).1 _ (List.mem_of_getElem? (Option.bind_eq_some_iff.1 ht).choose_spec.1) t
              (Option.bind_eq_some_iff.1 ht).choose_spec.2
        | succ i =>
          cases j with
          | zero =>
            obtain ⟨c, hc, span⟩ := Option.bind_eq_some_iff.1 hs
            rw [Span.disjoint_comm]
            exact (home.span inv ht).1 c (List.mem_of_getElem? hc) s span
          | succ j => exact inv.apart i j (by omega) s t hs ht ‹_›
      spans := fun c h s hs => by
        rw [cellsOf_push] at h
        rcases List.mem_cons.1 h with rfl | h
        · obtain ⟨-, -, end_, readable, writable, free⟩ := home.span inv hs
          exact ⟨end_, readable, fun _ => ⟨writable, fun a h => .inl (free a h)⟩⟩
        · exact inv.spans c h s hs
      hiddenBuf := fun bytes h => by
        obtain ⟨a, b, c, d⟩ := inv.hiddenBuf bytes h
        refine ⟨a, b, c, fun cell hc s hs => ?_⟩
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact (home.span inv hs).2.1 bytes h
        · exact d cell hc s hs
      refsDown := down }
  -- each cell holds its value, whose references name cells below it
  rw [cellsOf_push] at hc
  have below := pushDown i w hw
  simp only [State.push, List.length_cons] at below hw
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hw
    subst hc hw
    exact holds.congrHome agree (by simpa [len] using below)
  | succ i =>
    simp only [List.getElem?_cons_succ] at hc hw
    have lt := (List.getElem?_eq_some_iff.1 hc).1
    exact (inv.cells.2 i cell w hc hw).congrHome agree (pointsBelow_mono (by omega) w below)

end Millipede.Lower.Sim

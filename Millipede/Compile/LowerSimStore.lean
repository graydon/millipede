module

public import Millipede.Compile.LowerSimReturn
public import Millipede.Compile.LowerSimScope

/-!
# Putting a value at a destination

Every term that computes a value ends with code that puts the value at its destination, and this
file proves once that such code finishes as `Finish` asks. `Stored` says what the code leaves: the
value's word in the destination's slot, a slice's two words in its two slots, or the value's bytes
written over the destination's memory, with nothing else changed but temporaries.
`stored_finish` turns `Stored` into the term's `Finish` from the state before the code.

A destination in fresh storage shares no slot or byte with a cell, so the cells keep their values,
which `Inv.writeApart` shows of memory. A destination that is the home of a place changes one
cell, and `Inv.update` shows that `Inv` then holds of the Core state with that cell's new value,
given what `CellWrite` collects: only that cell's slots and bytes change, it holds the new value,
and the new value's references point below it.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias

/-! ## Memory that keeps its regions -/

theorem readable_congr {mem mem' : Memory} (regions : mem'.regions = mem.regions) (addr len : Nat) :
    mem'.readable addr len = mem.readable addr len := by
  simp only [Memory.readable, regions]

theorem writable_congr {mem mem' : Memory} (regions : mem'.regions = mem.regions) (addr len : Nat) :
    mem'.writable addr len = mem.writable addr len := by
  simp only [Memory.writable, regions]

@[simp] theorem writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions := rfl

/-- A byte that a write changes lies in the bytes written. -/
theorem writeBytes_changed {mem : Memory} {addr : Nat} {data : List UInt8} {a : Nat}
    (ne : (mem.writeBytes addr data).bytes a ≠ mem.bytes a) : addr ≤ a ∧ a < addr + data.length := by
  simp only [Memory.writeBytes] at ne
  split at ne
  · assumption
  · exact absurd rfl ne

/-- Whether a cell holds a value depends only on its slots and on the bytes of its span. -/
theorem Holds.congrState {width : Width} {homeOf : Path → Option PathHome}
    {fst fst' : Flat.State width.bits} {cell : Cell} {v : Val} (h : Holds width homeOf fst cell v)
    (slots : ∀ n ∈ cell.slots, fst'.frame.slots n = fst.frame.slots n)
    (mem : ∀ s, cell.span width = some s → ∀ a, s.contains a = true →
      fst'.mem.bytes a = fst.mem.bytes a) :
    Holds width homeOf fst' cell v := by
  have step : Holds width homeOf { fst with mem := fst'.mem } cell v :=
    h.congrMem rfl mem
  exact step.congr slots rfl

/-! ## Writing storage no cell occupies -/

/-- Writing bytes that share none with a cell and that the run may change keeps `Inv`. -/
theorem Inv.writeApart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {addr : Nat} {data : List UInt8}
    (apart : ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s →
      s.disjoint ⟨addr, data.length, true⟩ = true)
    (may : ∀ a, addr ≤ a → a < addr + data.length → run.mayWrite a) :
    Inv run scope alloc st { fst with mem := fst.mem.writeBytes addr data } := by
  refine { inv with cells := ⟨inv.cells.1, fun i cell v hc hv => ?_⟩, untouched := ?_ }
  · refine (inv.cells.2 i cell v hc hv).congrMem rfl fun s hs a ha => ?_
    have disjoint := apart cell (List.mem_of_getElem? hc) s hs
    apply Classical.byContradiction
    intro ne
    have := writeBytes_changed ne
    simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.and_eq_true] at disjoint ha
    omega
  · intro a notFree notSpans
    by_cases same : (fst.mem.writeBytes addr data).bytes a = fst.mem.bytes a
    · rw [same]; exact inv.untouched a notFree notSpans
    · obtain ⟨lo, hi⟩ := writeBytes_changed same
      rcases may a lo hi with free | ⟨span, mem, exclusive, contains⟩
      · rw [free] at notFree; cases notFree
      · exact absurd (notSpans span mem exclusive) (by simp [contains])

/-! ## Changing one cell -/

/-- What a change of the Flat state from `fst₀` to `fst` that writes the cell at index `i` with
the value `v` must keep: the other cells' slots and the hidden pointer's, the bytes outside that
cell, which may be written, the regions, the data block's address and the events, and the cell
must hold `v`, whose references point below it. This is proof-only evidence. -/
structure CellWrite {width : Width} (run : Run width) (scope : Scope) (st : Core.State)
    (fst₀ fst : Flat.State width.bits) (i : Nat) (v : Val) : Prop where
  /-- the cell is in the store -/
  index : i < st.cells.length
  /-- every other slot of a cell, and the hidden pointer's, keeps its word -/
  slots : ∀ n, (n ∈ (cellsOf run scope).flatMap Cell.slots ∨ n ∈ hiddenSlots scope) →
    (∀ c, (cellsOf run scope)[i]? = some c → n ∉ c.slots) → fst.frame.slots n = fst₀.frame.slots n
  /-- a byte that changes lies in the cell, which may be written -/
  bytes : ∀ a, fst.mem.bytes a ≠ fst₀.mem.bytes a → ∃ c s, (cellsOf run scope)[i]? = some c ∧
    c.writable = true ∧ c.span width = some s ∧ s.contains a = true
  /-- the regions are kept -/
  regions : fst.mem.regions = fst₀.mem.regions
  /-- the data block's address is kept -/
  dataAddr : fst.frame.dataAddr = fst₀.frame.dataAddr
  /-- the events are kept -/
  world : fst.world = fst₀.world
  /-- the cell holds the new value -/
  holds : ∀ c, (cellsOf run scope)[i]? = some c → Holds width (homeIn run scope) fst c v
  /-- the new value's references point below the cell -/
  down : pointsBelow (st.cells.length - 1 - i) v = true

/-- A cell's span may be written exactly when the cell may. -/
theorem Cell.span_exclusive {width : Width} {cell : Cell} {s : Span}
    (h : cell.span width = some s) : s.exclusive = cell.writable := by
  unfold Cell.span at h; split at h <;> simp_all; cases h; rfl

/-- Two cells at different indices of a list whose slots are distinct share no slot. -/
theorem slots_apart {cells : List Cell} (nodup : (cells.flatMap Cell.slots).Nodup) {i j : Nat}
    (ne : i ≠ j) {c d : Cell} (hc : cells[i]? = some c) (hd : cells[j]? = some d) {n : Nat}
    (inC : n ∈ c.slots) : n ∉ d.slots := by
  have pairwise := List.pairwise_iff_getElem.1 (List.pairwise_flatMap.1 nodup).2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  intro inD
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pairwise i j hi hj lt n inC n inD rfl
  · exact pairwise j i hj hi lt n inD n inC rfl

/-- Changing one cell as `CellWrite` says keeps `Inv` of the Core state with that cell's new
value. The other cells keep their slots, being distinct, and their bytes, because the changed
cell may be written and so shares no byte with another. -/
theorem Inv.update {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {i : Nat} {v : Val}
    (inv : Inv run scope alloc st fst₀) (write : CellWrite run scope st fst₀ fst i v) :
    Inv run scope alloc { st with cells := st.cells.set i v } fst := by
  have len := inv.cells.1
  obtain ⟨c, hc⟩ : ∃ c, (cellsOf run scope)[i]? = some c :=
    ⟨_, List.getElem?_eq_getElem (by rw [← len]; exact write.index)⟩
  -- a byte that changes lies in the written cell, which shares no byte with another cell
  have changed : ∀ j d, j ≠ i → (cellsOf run scope)[j]? = some d → ∀ s, d.span width = some s →
      ∀ a, s.contains a = true → fst.mem.bytes a = fst₀.mem.bytes a := by
    intro j d ne hd s hs a ha
    apply Classical.byContradiction
    intro diff
    obtain ⟨c', t, hc', writable, ht, contains⟩ := write.bytes a diff
    rw [hc] at hc'; cases hc'
    have disjoint := inv.apart j i ne s t (by rw [hd]; exact hs) (by rw [hc]; exact ht)
      (by simp [Cell.span_exclusive ht, writable])
    simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.and_eq_true] at disjoint ha contains
    omega
  have spanOf : ∀ a, fst.mem.bytes a ≠ fst₀.mem.bytes a → run.mayWrite a := by
    intro a diff
    obtain ⟨c', t, hc', writable, ht, contains⟩ := write.bytes a diff
    exact ((inv.spans c' (List.mem_of_getElem? hc') t ht).2.2 writable).2 a contains
  refine
    { inv with
      cells := ⟨by simp [len], fun j d w hd hw => ?_⟩
      spans := fun c' h s hs => by
        rw [readable_congr write.regions, writable_congr write.regions]
        exact inv.spans c' h s hs
      hiddenBuf := fun bytes h => by
        obtain ⟨a, b, c', d'⟩ := inv.hiddenBuf bytes h
        exact ⟨a, by rw [writable_congr write.regions]; exact b, c', d'⟩
      dataAddr := write.dataAddr.trans inv.dataAddr
      regions := write.regions.trans inv.regions
      untouched := fun a notFree notSpans => by
        by_cases same : fst.mem.bytes a = fst₀.mem.bytes a
        · rw [same]; exact inv.untouched a notFree notSpans
        · rcases spanOf a same with free | ⟨span, mem, exclusive, contains⟩
          · rw [free] at notFree; cases notFree
          · exact absurd (notSpans span mem exclusive) (by simp [contains])
      world := write.world.trans inv.world
      hidden := fun n h => by
        rw [write.slots n (.inr h) fun c' hc' inC => (inv.allocated.slots n
          (List.mem_flatMap.2 ⟨c', List.mem_of_getElem? hc', inC⟩)).2 h]
        exact inv.hidden n h
      refsDown := by
        have down := pointsDown_iff.1 inv.refsDown
        refine pointsDown_iff.2 fun j w hw => ?_
        simp only [List.length_set] at hw ⊢
        by_cases same : j = i
        · subst same
          rw [List.getElem?_set_self write.index] at hw
          cases hw; exact write.down
        · rw [List.getElem?_set_ne (Ne.symm same)] at hw
          exact down j w hw }
  -- the written cell holds the new value, and every other cell its old one
  by_cases same : j = i
  · subst same
    rw [List.getElem?_set_self write.index] at hw
    cases hw; exact write.holds d hd
  · rw [List.getElem?_set_ne (Ne.symm same)] at hw
    exact (inv.cells.2 j d w hd hw).congrState
      (fun n inD => write.slots n
        (.inl (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩))
        fun c' hc' => slots_apart inv.slots same hd hc' inD)
      (changed j d same hd)

/-! ## What code that stores a value leaves -/

/-- What code that puts the value `v` of type `ty` at a destination leaves, run from `fst₀`, when
it was lowered from `alloc`: nothing but temporaries changed for no destination, the value's word
in a slot, a slice's two words in two slots, or the value's bytes written over memory at the
destination's address. This is proof-only evidence. -/
def Stored {width : Width} (homeOf : Path → Option PathHome) (alloc : Alloc) (ty : Ty) (v : Val)
    (fst₀ fst : Flat.State width.bits) : Dest → Prop
  | .none => OnlyFresh alloc fst₀ fst
  | .slot n => ∃ w, OnlyFresh alloc { fst₀ with frame := fst₀.frame.set n w } fst ∧
      Holds width homeOf fst ⟨ty, .slot n, true⟩ v
  | .pair n => ∃ w₁ w₂,
      OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set n w₁).set (n + 1) w₂ } fst ∧
      Holds width homeOf fst ⟨ty, .pair n, true⟩ v
  | .mem a o => ∃ bytes, Ty.encodeIn width homeOf ty v = some bytes ∧
      OnlyFresh alloc
        { fst₀ with mem := fst₀.mem.writeBytes (effectiveAddr (fst₀.frame.slots a) o) bytes } fst

/-- Whether a cell holds a value does not depend on whether it may be written. -/
theorem Holds.rewritable {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {ty : Ty} {place : Place} {w w' : Bool} {v : Val}
    (h : Holds width homeOf fst ⟨ty, place, w⟩ v) : Holds width homeOf fst ⟨ty, place, w'⟩ v := h

/-- What `stored_finish` needs of the state before the code that stores a value: the states are
related, the destination may receive the value, and the data block holds what was allocated. This
is proof-only evidence. -/
structure StoreReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : Core.State) (fst₀ : Flat.State width.bits) (ty : Ty) (dest : Dest) (target : Target) :
    Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst₀
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst₀ ty dest target
  /-- the data block holds what was allocated -/
  fits : alloc.dataMax ≤ run.dataBytes

/-- Code that stores a value leaves alone what every term of the value's type must, when the slot
of a destination's address was allocated before it. -/
theorem Stored.keeps {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val}
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest)
    (below : ∀ n ∈ destReads dest, n < alloc.nextSlot) :
    Keeps run scope alloc (some ty) dest fst₀ fst := by
  cases dest with
  | none => exact OnlyFresh.keeps stored
  | slot n =>
    obtain ⟨w, fresh, -⟩ := stored
    refine ⟨fun m lt _ notDest => ?_, fun a _ _ _ _ => by rw [fresh.mem]⟩
    simp only [destWrites, List.mem_singleton] at notDest
    rw [fresh.slots m lt]; simp [notDest]
  | pair n =>
    obtain ⟨w₁, w₂, fresh, -⟩ := stored
    refine ⟨fun m lt _ notDest => ?_, fun a _ _ _ _ => by rw [fresh.mem]⟩
    simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at notDest
    rw [fresh.slots m lt]; simp [notDest.1, notDest.2]
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    refine ⟨fun m lt _ _ => fresh.slots m lt, fun x _ _ _ notDest => ?_⟩
    -- a byte outside the destination keeps its value
    have outside := notDest ty _ rfl rfl
      ⟨effectiveAddr (fst₀.frame.slots a) o, ty.size width, true⟩ rfl
    rw [fresh.mem]
    apply Classical.byContradiction
    intro ne
    have := writeBytes_changed ne
    simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not] at outside
    have := outside this.1
    omega

/-- The slot of a destination's address was allocated before the term. -/
theorem DestOk.reads {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {target : Target}
    (h : DestOk run scope alloc fst ty dest target) : ∀ n ∈ destReads dest, n < alloc.nextSlot := by
  intro n hn
  cases dest with
  | mem a o =>
    simp only [destReads, List.mem_singleton] at hn; subst hn
    exact (h.below n (by simp [destSlots])).1
  | _ => simp [destReads] at hn

/-- Storing a value at a destination in fresh storage keeps `Inv`, leaves alone what `Keeps` says,
and leaves the value at the destination. -/
theorem stored_fresh {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val}
    (ready : StoreReady run scope alloc st fst₀ ty dest .fresh)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) :
    Keeps run scope alloc (some ty) dest fst₀ fst ∧ Inv run scope alloc st fst ∧
      ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v := by
  obtain ⟨inv, destOk, fits⟩ := ready
  obtain ⟨freeSlots, freeBytes⟩ := destOk.fresh rfl
  -- a destination slot is no cell's and not the hidden pointer's
  have notCell : ∀ n ∈ destSlots dest, ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨
      m ∈ hiddenSlots scope) → m ≠ n := by
    rintro n hn m (hm | hm) rfl
    · obtain ⟨c, hc, inC⟩ := List.mem_flatMap.1 hm
      exact freeSlots m hn c hc inC
    · exact (destOk.below m hn).2 hm
  have keeps := stored.keeps destOk.reads
  refine ⟨keeps, ?_⟩
  cases dest with
  | none =>
    exact ⟨stored.inv inv, by simp [destCell]⟩
  | slot n =>
    obtain ⟨w, fresh, holds⟩ := stored
    have inv₁ : Inv run scope alloc st { fst₀ with frame := fst₀.frame.set n w } :=
      inv.frame (fun m hm => by simp [notCell n (by simp [destSlots]) m hm]) rfl rfl rfl
    refine ⟨fresh.inv inv₁, fun cell hc => ?_⟩
    simp only [destCell, Option.some.injEq] at hc; subst hc; exact holds
  | pair n =>
    obtain ⟨w₁, w₂, fresh, holds⟩ := stored
    have inv₁ : Inv run scope alloc st
        { fst₀ with frame := (fst₀.frame.set n w₁).set (n + 1) w₂ } :=
      inv.frame (fun m hm => by
        simp [notCell n (by simp [destSlots]) m hm, notCell (n + 1) (by simp [destSlots]) m hm])
        rfl rfl rfl
    refine ⟨fresh.inv inv₁, fun cell hc => ?_⟩
    simp only [destCell, Option.some.injEq] at hc; subst hc; exact holds
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    let addr := effectiveAddr (fst₀.frame.slots a) o
    have top := Nat.le_trans inv.allocated.top fits
    -- the bytes written are none, or bytes of the data block that no cell occupies
    have inv₁ : Inv run scope alloc st { fst₀ with mem := fst₀.mem.writeBytes addr bytes } := by
      by_cases pos : 0 < ty.size width
      · obtain ⟨lo, hi, apart⟩ := freeBytes ⟨ty, .mem addr, true⟩ rfl ⟨addr, ty.size width, true⟩
          rfl pos
        exact inv.writeApart (addr := addr) (data := bytes)
          (fun c hc t ht => by rw [Span.disjoint_comm, len]; exact apart c hc t ht)
          (fun x lo' hi' => .inl (inv.runOk.block x (by simp at lo; omega) (by simp at hi; omega)))
      · exact inv.writeApart (addr := addr) (data := bytes)
          (fun c hc t ht => by simp [Span.disjoint, len, show ty.size width = 0 by omega])
          (fun x lo' hi' => by omega)
    have aKept : fst.frame.slots a = fst₀.frame.slots a :=
      fresh.slots a (destOk.below a (by simp [destSlots])).1
    refine ⟨fresh.inv inv₁, fun cell hc => ?_⟩
    -- the destination holds the value's bytes
    simp only [destCell, aKept, Option.some.injEq] at hc
    subst hc
    refine ⟨bytes, enc, ?_⟩
    rw [fresh.mem]
    exact readBytes_writeBytes_self _ _ _

/-! ## Storing at a place -/

/-- The cell at a level is at the index counted from the innermost. -/
theorem cellAt_some {cells : List Cell} {level : Nat} {c : Cell} (h : cellAt cells level = some c) :
    level < cells.length ∧ cells[cells.length - 1 - level]? = some c := by
  unfold cellAt at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- Setting the place at a path of a cell sets the cell at the path's index. -/
theorem State.set_of_cell {st : Core.State} {path : Path} {old new v : Val}
    (lt : path.root < st.cells.length) (cell : st.cells[st.cells.length - 1 - path.root]? = some old)
    (set : old.set path.sel v = some new) :
    st.set path v = some { st with cells := st.cells.set (st.cells.length - 1 - path.root) new } := by
  simp only [State.set, State.cellAt, lt, ↓reduceIte, cell, set]

/-- The cell a place destination writes, as `Inv` sees it: its index `i`, its `Flat` cell `c`, its
value `old` and the facts that tie them to the path's root. This is proof-only evidence. -/
structure PlaceCell {width : Width} (run : Run width) (scope : Scope) (st : Core.State)
    (path : Path) (i : Nat) (c : Cell) (old : Val) : Prop where
  /-- the index of the root's cell -/
  index : i = st.cells.length - 1 - path.root
  /-- the root is a level of the store -/
  lt : path.root < st.cells.length
  /-- the root's cell -/
  cell : (cellsOf run scope)[i]? = some c
  /-- the root's value -/
  value : st.cells[i]? = some old

/-- The cell at a place's root level is a cell of the store, with a value. -/
theorem PlaceCell.of_cellAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {c : Cell} (h : cellAt (cellsOf run scope) path.root = some c) :
    ∃ old, PlaceCell run scope st path (st.cells.length - 1 - path.root) c old := by
  obtain ⟨lt, cell⟩ := cellAt_some h
  rw [← inv.cells.1] at lt cell
  obtain ⟨old, value⟩ : ∃ old, st.cells[st.cells.length - 1 - path.root]? = some old :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨old, rfl, lt, cell, value⟩

/-- A scalar points below every level. -/
theorem pointsBelow_of_word {homeOf : Path → Option PathHome} {s : Scalar} {v : Val} {w lvl : Nat}
    (h : wordOf homeOf (.scalar s) v = some w) : pointsBelow lvl v = true := by
  cases v <;> simp [wordOf] at h; rfl

/-- Storing a value at a place that is a whole variable in a slot, or of `Unit`, sets the
variable in Core and keeps `Inv`. -/
theorem stored_place_word {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val}
    {path : Path} (ready : StoreReady run scope alloc st fst₀ ty dest (.place path))
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest)
    (unit : ty = .unit → v = .unit) (notMem : ∀ a o, dest ≠ .mem a o) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨inv, destOk, -⟩ := ready
  have noRef := destOk.noRef path rfl
  have place := destOk.place path rfl
  -- the slots a cell or the hidden pointer occupies were allocated before
  have below : ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope) →
      m < alloc.nextSlot := by
    rintro m (hm | hm)
    · exact (inv.allocated.slots m hm).1
    · exact inv.allocated.hidden m hm
  cases dest with
  | mem a o => exact absurd rfl (notMem a o)
  | none =>
    obtain ⟨sel, c, hc, cPlace, cTy⟩ := place
    obtain ⟨old, pc⟩ := PlaceCell.of_cellAt inv hc
    have holdsOld := inv.cells.2 _ c old pc.cell pc.value
    simp only [Holds, cPlace] at holdsOld
    obtain ⟨isUnit, rfl⟩ := holdsOld
    have vUnit := unit (cTy ▸ isUnit)
    subst vUnit
    refine ⟨_, State.set_of_cell pc.lt (pc.index ▸ pc.value) (by rw [sel]; rfl),
      inv.update ⟨by have := pc.lt; omega, fun m hm _ => stored.slots m (below m hm),
        fun a ne => absurd (by rw [stored.mem]) ne, by rw [stored.mem], stored.dataAddr,
        stored.world, fun c' hc' => ?_, rfl⟩⟩
    rw [pc.cell] at hc'; cases hc'
    simp [Holds, cPlace, isUnit]
  | slot n =>
    obtain ⟨sel, c, hc, head, cTy, -⟩ := place
    obtain ⟨old, pc⟩ := PlaceCell.of_cellAt inv hc
    obtain ⟨w, fresh, holds⟩ := stored
    -- the place's type is a scalar, since it is a word and holds no reference
    have fits := destOk.fits
    obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
      cases ty <;> simp_all [destFits, Ty.isWord, Ty.holdsRef]
    have holdsOld := inv.cells.2 _ c old pc.cell pc.value
    -- the cell lives in slot `n`
    have cPlace : c.place = .slot n := by
      unfold Cell.slots at head
      unfold Holds at holdsOld
      split at head <;> simp_all
    refine ⟨_, State.set_of_cell pc.lt (pc.index ▸ pc.value) (by rw [sel]; rfl),
      inv.update ⟨by have := pc.lt; omega, fun m hm other => ?_,
        fun a ne => absurd (by rw [fresh.mem]) ne, by rw [fresh.mem], fresh.dataAddr,
        fresh.world, fun c' hc' => ?_, ?_⟩⟩
    · have ne : m ≠ n := fun eq => other c pc.cell (by simp [Cell.slots, cPlace, eq])
      rw [fresh.slots m (below m hm)]; simp [ne]
    · rw [pc.cell] at hc'; cases hc'
      obtain ⟨cty, cplace, cw⟩ := c
      simp only at cTy cPlace; subst cTy cPlace
      exact holds.rewritable
    · obtain ⟨-, w', word, -⟩ := holds
      exact pointsBelow_of_word word
  | pair n =>
    -- a slice holds a reference, so no place of one is a destination
    have fits := destOk.fits
    cases ty <;> simp_all [destFits, Ty.holdsRef]

end Millipede.Lower.Sim

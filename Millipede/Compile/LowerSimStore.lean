module

public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimScope

/-!
# Putting a value at a destination

Every term that computes a value ends with code that puts the value at its destination, and
`stored_finish` proves once that such code finishes as `Finish` asks. A destination that is the
home of a place changes one cell, and `Inv.update` keeps `Inv` with that cell's new value via
`Memory.WritesOnly`.

`Stored`, `StoreReady`, `stored_fresh`, and `stored_finish` prove preservation of `Inv` and
`Keeps` when writing fresh storage. `PlaceDest`, `PathWrite`, `Inv.writePath`, and `stored_place`
lift in-place writes at a place's home back to `State.set`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias
-- Shared target word width, run, scope, and allocation state across store proofs.
variable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
-- Shared Flat states, Core types, destinations, values, and paths across store proofs.
variable {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val} {path : Path}

/-! ## Changing one cell -/

/-- Witness that two cells occupy distinct indices in a list of cells. This is proof-only
evidence. -/
public structure DistinctCellsAt (cells : List Cell) (i j : Nat) (c d : Cell) : Prop where
  /-- the indices differ -/
  ne : i ≠ j
  /-- `c` is at index `i` -/
  atFirst : cells[i]? = some c
  /-- `d` is at index `j` -/
  atSecond : cells[j]? = some d

/-- Two cells at different indices of a list whose slots are distinct share no slot, by induction
on `cells`. -/
public theorem slots_apart {cells : List Cell} {i j n : Nat} {c d : Cell}
    (nodup : (cells.flatMap Cell.slots).Nodup) (pair : DistinctCellsAt cells i j c d)
    (inC : n ∈ c.slots) : n ∉ d.slots := by
  have ne := pair.ne
  have hc := pair.atFirst
  have hd := pair.atSecond
  clear pair
  induction cells generalizing i j with
  | nil => simp at hc
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.nodup_append] at nodup
    cases i <;> cases j
    · exact absurd rfl ne
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact fun inD => nodup.2.2 n inC n (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩) rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      exact fun inD => nodup.2.2 n inD n (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hc, inC⟩) rfl
    · exact ih nodup.2.1 (by omega) hc hd

/-- What a change from `fst₀` to `fst` that writes `v` to cell `c` at index `i` keeps. This is
proof-only evidence. -/
private structure CellWrite {width : Width} (run : Run width) (scope : Scope) (st : State)
    (fst₀ fst : Flat.State width.bits) (i : Nat) (c : Cell) (v : Val) : Prop where
  /-- the cell index lies in `st.cells` -/
  index : i < st.cells.length
  /-- `c` is the cell at index `i` -/
  cellAt : (cellsOf run scope)[i]? = some c
  /-- every slot of another cell or the hidden pointer keeps its word -/
  slots :
    ∀ n,
      (n ∈ (cellsOf run scope).flatMap Cell.slots ∨ n ∈ hiddenSlots scope) →
        n ∉ c.slots → fst.frame.slots n = fst₀.frame.slots n
  /-- either memory is unchanged or writes stay within `c`'s writable span -/
  memOnly :
    fst.mem = fst₀.mem ∨
      (c.writable = true ∧ ∃ s, c.span width = some s ∧ Memory.WritesOnly s fst₀.mem fst.mem)
  /-- the data block's address is kept -/
  dataAddr : fst.frame.dataAddr = fst₀.frame.dataAddr
  /-- the events are kept -/
  world : fst.world = fst₀.world
  /-- the cost is kept -/
  cost : fst.cost = fst₀.cost
  /-- cell `c` holds the new value `v` -/
  holds : Holds width (homeIn run scope) fst c v
  /-- the new value's references point below cell `i` -/
  down : pointsBelow (st.cells.length - 1 - i) v = true

/-- Memory regions are preserved by any `CellWrite`. -/
private theorem CellWrite.regions {i : Nat} {c : Cell}
    (write : CellWrite run scope st fst₀ fst i c v) : fst.mem.regions = fst₀.mem.regions := by
  rcases write.memOnly with hEq | ⟨_, _, _, hW⟩
  · rw [hEq]
  · exact hW.regions

/-- Any cell other than index `i` keeps its value across `CellWrite`, by `slots_apart` and
`Memory.WritesOnly.eq_of_disjoint`. -/
private theorem Inv.update_otherCell {i j : Nat} {c d : Cell} {w : Val}
    (inv : Inv run scope alloc st fst₀) (write : CellWrite run scope st fst₀ fst i c v)
    (hCell : j ≠ i ∧ (cellsOf run scope)[j]? = some d) :
    Holds width (homeIn run scope) fst₀ d w → Holds width (homeIn run scope) fst d w := fun hPre =>
  (Holds.congrMem (c := ⟨homeIn run scope, fst₀, d, w⟩) hPre (fst' := { fst₀ with mem := fst.mem })
        rfl fun s hs a ha => by
        rcases write.memOnly with hEq | ⟨hWrt, t, hSpanC, hWrites⟩
        · rw [hEq]
        · have hEx : t.exclusive = true := by
            cases hp : c.place <;>
              simp only [Cell.span, hp, Option.some.injEq, reduceCtorEq] at hSpanC
            subst hSpanC
            exact hWrt
          exact
            hWrites.eq_of_disjoint
              (inv.apart j i hCell.1 s t
                (by
                  rw [hCell.2]
                  exact hs)
                (by
                  rw [write.cellAt]
                  exact hSpanC)
                (by simp [hEx]))
              ha).congr
    (fun n inD =>
      write.slots n (.inl (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hCell.2, inD⟩))
        (slots_apart inv.slots ⟨hCell.1, hCell.2, write.cellAt⟩ inD))
    rfl

/-- Changing one cell as `CellWrite` says keeps `Inv` of the state with that cell's new value. -/
private theorem Inv.update {i : Nat} {c : Cell} (inv : Inv run scope alloc st fst₀)
    (write : CellWrite run scope st fst₀ fst i c v) :
    Inv run scope alloc { st with cells := st.cells.set i v } fst := by
  have hReg := write.regions
  refine
    { inv with
      cells :=
        ⟨by simp [inv.cells.1], fun j d w hd hw => by
          by_cases ne : j = i
          · subst ne
            rw [List.getElem?_set_self write.index] at hw
            cases hw
            cases Option.some.inj (hd.symm.trans write.cellAt)
            exact write.holds
          · rw [List.getElem?_set_ne (Ne.symm ne)] at hw
            exact inv.update_otherCell write ⟨ne, hd⟩ (inv.cells.2 j d w hd hw)⟩
      spans := by simpa only [SpansOk, Memory.readable, Memory.writable, hReg] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, hReg] using inv.hiddenBuf
      dataAddr := write.dataAddr.trans inv.dataAddr
      regions := hReg.trans inv.regions
      untouched := fun a notFree notSpans => by
        rcases write.memOnly with hEq | ⟨hWrt, t, hSpanC, hWrites⟩
        · rw [hEq]
          exact inv.untouched a notFree notSpans
        · cases hIn : t.contains a
          · rw [hWrites.outside a hIn]
            exact inv.untouched a notFree notSpans
          · rcases
              ((inv.spans c (List.mem_of_getElem? write.cellAt) t hSpanC).2.2 hWrt).2 a hIn with
              free | ⟨span, mem, ex, contains⟩
            · rw [free] at notFree
              cases notFree
            · rw [notSpans span mem ex] at contains
              cases contains
      world := write.world.trans inv.world
      cost := by
        rw [write.cost]
        exact inv.cost
      hidden := fun n h => by
        rw [write.slots n (.inr h) fun inC =>
            (inv.allocated.slots n
                  (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? write.cellAt, inC⟩)).2
              h]
        exact inv.hidden n h
      refsDown :=
        pointsDown_iff.2 fun j w hw => by
          by_cases eq : j = i
          · subst eq
            rw [List.getElem?_set_self write.index, Option.some.injEq] at hw
            subst hw
            simpa [List.length_set] using write.down
          · rw [List.getElem?_set_ne (Ne.symm eq)] at hw
            simpa [List.length_set] using pointsDown_iff.1 inv.refsDown j w hw }

/-! ## What code that stores a value leaves -/

/-- Witness words and scalar identity for `Stored` at a wide slot-pair destination. This is data. -/
public structure StoredWideData (width : Width) where
  /-- word written to the low destination slot -/
  wordLo : Word width.bits
  /-- word written to the high destination slot -/
  wordHi : Word width.bits
  /-- scalar type stored in the wide slot pair -/
  scalar : Scalar
  /-- numeric value stored in the wide slot pair -/
  val : Nat

/-- Evidence that a wide scalar value was stored into slots `(lo, hi)`. This is proof-only
evidence. -/
public structure StoredWide (width : Width) (alloc : Alloc) (ty : Ty) (v : Val)
    (fst₀ fst : Flat.State width.bits) (lo hi : Nat) (d : StoredWideData width) : Prop where
  /-- target type matches the scalar type -/
  tyEq : ty = .scalar d.scalar
  /-- Core value matches the scalar value -/
  valEq : v = .scalar d.scalar d.val
  /-- target type admits the value -/
  admits : ty.admits width v = true
  /-- post-state agrees with updating `(lo, hi)` up to fresh slots -/
  fresh : OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set lo d.wordLo).set hi d.wordHi } fst
  /-- low slot holds the low word of `d.val` -/
  loVal : fst.frame.slots lo = BitVec.ofNat width.bits (d.val % 2 ^ width.bits)
  /-- high slot holds the high word of `d.val` -/
  hiVal : fst.frame.slots hi = BitVec.ofNat width.bits (d.val / 2 ^ width.bits)

/-- What code that puts `v` at a destination leaves, run from `fst₀`. Proof-only evidence. -/
@[expose]
public def Stored {width : Width} (homeOf : Path → Option PathHome) (alloc : Alloc) (ty : Ty)
    (v : Val) (fst₀ fst : Flat.State width.bits) : Dest → Prop
  | .none => OnlyFresh alloc fst₀ fst
  | .slot n =>
    ∃ w,
      OnlyFresh alloc { fst₀ with frame := fst₀.frame.set n w } fst ∧
        Holds width homeOf fst ⟨ty, .slot n, true⟩ v
  | .pair n =>
    ∃ w₁ w₂,
      OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set n w₁).set (n + 1) w₂ } fst ∧
        Holds width homeOf fst ⟨ty, .pair n, true⟩ v
  | .mem a o =>
    ∃ bytes,
      Ty.encodeIn width homeOf ty v = some bytes ∧
        OnlyFresh alloc
          { fst₀ with mem := fst₀.mem.writeBytes (effectiveAddr (fst₀.frame.slots a) o) bytes } fst
  | .wide (.slot lo) (.slot hi) =>
    ∃ d : StoredWideData width, StoredWide width alloc ty v fst₀ fst lo hi d
  | .wide _ _ => False

/-- Extracts the `OnlyFresh` frame update from `Stored` at a `.wide (.slot lo) (.slot hi)`
destination. -/
private theorem Stored.wide_fresh {homeOf : Path → Option PathHome} {lo hi : Nat}
    (stored : Stored homeOf alloc ty v fst₀ fst (.wide (.slot lo) (.slot hi))) :
    ∃ w₁ w₂, OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set lo w₁).set hi w₂ } fst :=
  let ⟨d, hWide⟩ := stored
  ⟨d.wordLo, d.wordHi, hWide.fresh⟩

/-- What `stored_finish` needs before the code that stores a value. This is proof-only
evidence. -/
public structure StoreReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst₀ : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst₀
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst₀ ty dest
  /-- the data block holds what was allocated -/
  fits : alloc.dataMax ≤ run.dataBytes

/-- Code that stores a value leaves alone what every term of the value's type must, by case
analysis on `dest`. -/
public theorem Stored.keeps (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest)
    (below : ∀ n ∈ destReads dest, n < alloc.nextSlot) :
    Keeps run scope alloc (some ty) dest fst₀ fst := by
  cases dest with
  | none => exact OnlyFresh.keeps stored
  | slot n =>
    obtain ⟨_, fresh, -⟩ := stored
    exact
      ⟨fun m lt _ nd => by
        rw [fresh.slots m lt]
        simp [Frame.set_slots, by simpa [destWrites] using nd], fun _a _lo _hi _c _nd => by
        rw [fresh.mem]⟩
  | pair n =>
    obtain ⟨_, _, hPair⟩ := stored
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        rw [hPair.1.slots m lt]
        simp [Frame.set_slots, nd.1, nd.2], fun _a _lo _hi _c _nd => by rw [hPair.1.mem]⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    have writes :=
      Memory.WritesOnly.writeBytes fst₀.mem (effectiveAddr (fst₀.frame.slots a) o) bytes
    exact
      ⟨fun m lt _ _ => fresh.slots m lt, fun x _ _ _ notDest => by
        rw [fresh.mem]
        exact
          writes.outside x
            (by
              simpa [len] using
                notDest ty _ rfl rfl ⟨effectiveAddr (fst₀.frame.slots a) o, ty.size width, true⟩
                  rfl)⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨_, _, fresh⟩ := Stored.wide_fresh stored
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, operandSlots, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at nd
        rw [fresh.slots m lt]
        simp [Frame.set_slots, nd.1, nd.2], fun _a _lo _hi _c _nd => by rw [fresh.mem]⟩

/-- Code that stores a value keeps the cost, by reading `OnlyFresh.cost` in each `dest` case. -/
public theorem Stored.cost {homeOf : Path → Option PathHome}
    (stored : Stored homeOf alloc ty v fst₀ fst dest) : fst.cost = fst₀.cost := by
  cases dest with
  | none => exact stored.cost
  | slot _ => exact stored.choose_spec.1.cost
  | pair _ =>
    obtain ⟨_, _, hPair⟩ := stored
    exact hPair.1.cost
  | mem _ _ => exact stored.choose_spec.2.cost
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨_, _, h⟩ := Stored.wide_fresh stored
    exact h.cost

/-- The slot of a destination's address was allocated before the term, by `DestOk.below`. -/
public theorem DestOk.reads (h : DestOk run scope alloc fst ty dest) :
    ∀ n ∈ destReads dest, n < alloc.nextSlot := by
  cases dest <;> simp [destReads]
  exact (h.below _ (by simp [destSlots])).1

/-- Storing a value into fresh frame memory keeps `Inv` and leaves the value held at `destCell`. -/
private theorem stored_fresh_mem {a o : Nat}
    (ready : StoreReady run scope alloc st fst₀ ty (.mem a o))
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.mem a o)) :
    Inv run scope alloc st fst ∧
      ∀ cell,
        destCell fst ty (.mem a o) = some cell → Holds width (homeIn run scope) fst cell v := by
  have inv := ready.inv
  have destOk := ready.dest
  obtain ⟨bytes, enc, fresh⟩ := stored
  have len := Ty.encodeIn_length width _ ty v bytes enc
  have top := Nat.le_trans inv.allocated.top ready.fits
  have aKept := fresh.slots a (destOk.below a (by simp [destSlots])).1
  refine ⟨fresh.inv ?_, fun cell hc => ?_⟩
  · by_cases pos : 0 < ty.size width
    · obtain ⟨lo, hi, apart⟩ :=
        destOk.fresh.2 ⟨ty, .mem _, true⟩ rfl ⟨_, ty.size width, true⟩ rfl pos
      exact
        inv.writeOnly (Memory.WritesOnly.writeBytes fst₀.mem _ bytes)
          ⟨fun c hc t ht => by
            rw [Span.disjoint_comm, len]
            exact apart c hc t ht, fun x hx => by
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at hx
            exact
              .inl
                (inv.runOk.block x
                  (by
                    simp at lo
                    omega)
                  (by
                    simp at hi
                    omega))⟩
    · exact
        inv.writeOnly (Memory.WritesOnly.writeBytes fst₀.mem _ bytes)
          ⟨fun _c _hc _s _hs => by simp [Span.disjoint, len, show ty.size width = 0 by omega],
            fun _ hx => by
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at hx
            omega⟩
  · simp only [destCell, aKept, Option.some.injEq] at hc
    subst hc
    exact
      ⟨bytes, enc, by
        rw [fresh.mem]
        exact readBytes_writeBytes_self _ _ _⟩

/-- Storing a value in fresh storage keeps `Inv` and `Keeps` and leaves the value there, by case
analysis on `dest` using `Inv.frame` and `stored_fresh_mem`. -/
public theorem stored_fresh (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) :
    Keeps run scope alloc (some ty) dest fst₀ fst ∧
      Inv run scope alloc st fst ∧
      ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v := by
  have inv := ready.inv
  have destOk := ready.dest
  have notCell :
    ∀ n ∈ destSlots dest,
      ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope) → m ≠ n := by
    rintro n hn m (hm | hm) rfl
    · obtain ⟨c, hc, inC⟩ := List.mem_flatMap.1 hm
      exact destOk.fresh.1 m hn c hc inC
    · exact (destOk.below m hn).2 hm
  refine ⟨stored.keeps destOk.reads, ?_⟩
  cases dest with
  | none => exact ⟨stored.inv inv, by simp [destCell]⟩
  | slot n =>
    obtain ⟨_, fresh, holds⟩ := stored
    exact
      ⟨fresh.inv
          (inv.frame
            ⟨fun m hm => by simp [notCell n (by simp [destSlots]) m hm], rfl, rfl, rfl, rfl⟩),
        fun _ hc => by
        cases hc
        exact holds⟩
  | pair n =>
    obtain ⟨_, _, hPair⟩ := stored
    exact
      ⟨hPair.1.inv
          (inv.frame
            ⟨fun m hm => by
              simp [notCell n (by simp [destSlots]) m hm,
                notCell (n + 1) (by simp [destSlots]) m hm],
              rfl, rfl, rfl, rfl⟩),
        fun _ hc => by
        cases hc
        exact hPair.2⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    rename_i nlo nhi
    obtain ⟨_, _, fresh⟩ := Stored.wide_fresh stored
    exact
      ⟨fresh.inv
          (inv.frame
            ⟨fun m hm => by
              simp [notCell nlo (by simp [destSlots, operandSlots]) m hm,
                notCell nhi (by simp [destSlots, operandSlots]) m hm],
              rfl, rfl, rfl, rfl⟩),
        fun _ hc => by simp [destCell] at hc⟩
  | mem _ _ => exact stored_fresh_mem ready stored

/-! ## Storing at a place -/

/-- Whether a destination is the home of the place at `path`, which has the type `ty`, holds no
reference and may be written. A place in memory is reached through a slot that no cell occupies
or that holds a reference, which no code writes. This is proof-only evidence. -/
public structure PlaceDest {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) (path : Path) : Prop where
  /-- the destination's slots were allocated before the store -/
  below : ∀ n ∈ destSlots dest, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope
  /-- the destination's kind fits the type -/
  fits : destFits width ty dest = true
  /-- the place's home is the destination, of type `ty` and writable -/
  home :
    match dest with
    | .slot n | .pair n =>
      path.sel = [] ∧
        ∃ c,
          cellAt (cellsOf run scope) path.root = some c ∧
            c.slots.head? = some n ∧ c.ty = ty ∧ c.writable = true
    | .mem a o =>
      (∃ addr,
          homeIn run scope path = some ⟨addr, ty, true⟩ ∧
            (0 < ty.size width → effectiveAddr (fst.frame.slots a) o = addr)) ∧
        ∀ c ∈ cellsOf run scope, a ∈ c.slots → c.isRef = true
    | .none =>
      path.sel = [] ∧
        ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.place = .none ∧ c.ty = ty
    | .wide _ _ => False
  /-- the place's type holds no reference, because the checks refuse an assignment of one -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the address of bytes in memory is the slot's number plus the offset, with no wrap -/
  noWrap :
    ∀ a o, dest = .mem a o → 0 < ty.size width → (fst.frame.slots a).toNat + o < 2 ^ width.bits

/-- Facts relating a root cell at `path.root` to its entry in `st.cells` and to `st.set`. This is
proof-only evidence. -/
private structure RootCellInfo {width : Width} (run : Run width) (scope : Scope) (st : State)
    (path : Path) (c : Cell) (v old : Val) : Prop where
  /-- the root level lies within `st.cells` -/
  lt : path.root < st.cells.length
  /-- `c` sits at the corresponding reversed index of `cellsOf` -/
  cellAt : (cellsOf run scope)[st.cells.length - 1 - path.root]? = some c
  /-- `old` is the current value of that cell -/
  valAt : st.cells[st.cells.length - 1 - path.root]? = some old
  /-- setting `path` in `st` replaces that cell with `new` -/
  setEq :
    ∀ new,
      old.set path.sel v = some new →
        st.set path v = some { st with cells := st.cells.set (st.cells.length - 1 - path.root) new }

/-- The cell at a place's root level has a value, and setting the place sets that cell. -/
private theorem cell_of_cellAt (inv : Inv run scope alloc st fst) {c : Cell}
    (h : cellAt (cellsOf run scope) path.root = some c) (v : Val) :
    ∃ old, RootCellInfo run scope st path c v old := by
  obtain ⟨lt, cell⟩ := cellAt_index h
  rw [← inv.cells.1] at lt cell
  have value :=
    List.getElem?_eq_getElem (l := st.cells) (by omega : st.cells.length - 1 - path.root < _)
  exact
    ⟨_,
      ⟨lt, cell, value, fun new set => by
        simp only [State.set, State.cellAt, lt, ↓reduceIte, value, set]⟩⟩

/-- Writing bytes over a part of a run of bytes in memory replaces that part of the run. -/
private theorem readBytes_writeBytes_inside {mem : Memory} {base : Nat}
    {pre old post new : List UInt8}
    (holds : mem.readBytes base (pre ++ old ++ post).length = pre ++ old ++ post)
    (same : new.length = old.length) :
    (mem.writeBytes (base + pre.length) new).readBytes base (pre ++ new ++ post).length =
      pre ++ new ++ post := by
  simp only [List.length_append, same] at holds ⊢
  rw [readBytes_add, readBytes_add] at holds ⊢
  have l₁ := readBytes_length mem base pre.length
  obtain ⟨h₁, h₂⟩ := List.append_inj holds (by simp [l₁, readBytes_length])
  obtain ⟨hpre, -⟩ := List.append_inj h₁ (by simp [l₁])
  rw [readBytes_writeBytes_apart _ _ (by omega), hpre, ← same, readBytes_writeBytes_self,
    readBytes_writeBytes_apart _ _ (by omega), same, h₂]

/-- Replacing a part of a value by a value with no reference keeps its references below a level. -/
private theorem pointsBelow_set {lvl : Nat} {new : Val} (hnew : pointsBelow 0 new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val},
      pointsBelow lvl cell = true → cell.set sel new = some c → pointsBelow lvl c = true
  | _, [], _, _, h => by
    cases h
    exact pointsBelow_mono (Nat.zero_le _) _ hnew
  | .agg elems, _ :: _, _, hc, h => by
    simp only [Val.set] at h
    split at h <;> (try split at h) <;> cases h
    next _ elem helem _ _ hset =>
      refine allPointBelow_iff.2 fun v hv => ?_
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact allPointBelow_iff.1 hc v hv
      · exact pointsBelow_set hnew (allPointBelow_iff.1 hc elem (List.mem_of_getElem? helem)) hset
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h | .ref _,
    _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by simp [Val.set] at h

/-- Byte splice describing an in-place update to a path's encoded representation. This is data. -/
public structure PathWrite where
  /-- byte address of the path's home -/
  addr : Nat
  /-- previous Core value at the path -/
  old : Val
  /-- replacement Core value at the path -/
  val : Val
  /-- unchanged bytes before the modified slice -/
  pre : List UInt8
  /-- previous bytes of the modified slice -/
  mid : List UInt8
  /-- replacement bytes of the modified slice -/
  mid' : List UInt8
  /-- unchanged bytes after the modified slice -/
  post : List UInt8

/-- Proof obligations for `Inv.writePath`. This is proof-only evidence. -/
public structure PathWriteOk {width : Width} (run : Run width) (scope : Scope) (st : State)
    (path : Path) (ty : Ty) (w : PathWrite) : Prop where
  /-- the path lives at writable address `w.addr` with type `ty` -/
  home : homeIn run scope path = some ⟨w.addr, ty, true⟩
  /-- the stored type contains no references -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- `st` currently holds `w.old` at `path` -/
  get : st.get path = some w.old
  /-- `w.old` encodes as `w.pre ++ w.mid ++ w.post` -/
  oldEnc : ty.encode width w.old = some (w.pre ++ w.mid ++ w.post)
  /-- `w.val` encodes as `w.pre ++ w.mid' ++ w.post` -/
  newEnc : ty.encode width w.val = some (w.pre ++ w.mid' ++ w.post)
  /-- replacement slice has the same byte length as the previous slice -/
  same : w.mid'.length = w.mid.length

/-- Writing, at the home of a place of a type without references that may be written, the bytes
by which a new value's encoding differs from the old value's sets the place in Core and keeps
`Inv`, by splicing the bytes via `Ty.encodeIn_set` and updating the root cell with `Inv.update`. -/
public theorem Inv.writePath (inv : Inv run scope alloc st fst) {w : PathWrite}
    (ok : PathWriteOk run scope st path ty w) :
    ∃ st',
      st.set path w.val = some st' ∧
        Inv run scope alloc st'
          { fst with mem := fst.mem.writeBytes (w.addr + w.pre.length) w.mid' } := by
  obtain ⟨ty₀, base, hPair⟩ := homeIn_cell ok.home
  obtain ⟨cv, hRoot⟩ := cell_of_cellAt inv hPair.1 w.val
  obtain ⟨ob, oenc, oread⟩ := inv.cells.2 _ _ cv hRoot.cellAt hRoot.valAt
  obtain ⟨slice, hSlice⟩ := Ty.encodeIn_set path.sel ty₀ cv ob base (w.addr, ty) oenc hPair.2
  have penc := hSlice.enc
  have replace := hSlice.replace
  simp only [Ty.encodeIn_eq width _ ty ok.noRef] at penc replace
  have hPartEq : slice.part = w.old := by
    have get := ok.get
    simp only [State.get, State.cellAt_index hRoot.lt, hRoot.valAt, hSlice.getEq] at get
    exact Option.some.inj get
  rw [hPartEq, ok.oldEnc] at penc
  have hBytesEq : slice.partBytes = w.pre ++ w.mid ++ w.post := (Option.some.inj penc).symm
  obtain ⟨new, nset, nenc⟩ := replace w.val _ ok.newEnc
  have hLt := hRoot.lt
  have hAddr : base + slice.pre.length = w.addr := hSlice.addrEq
  have hSame := ok.same
  have hLen : (slice.pre ++ (w.pre ++ w.mid ++ w.post) ++ slice.post).length = ty₀.size width := by
    rw [← hBytesEq, ← hSlice.bytesEq]
    exact Ty.encodeIn_length width _ ty₀ cv ob oenc
  have hWrites :
    Memory.WritesOnly ⟨base, ty₀.size width, true⟩ fst.mem
      (fst.mem.writeBytes (w.addr + w.pre.length) w.mid') :=
    ⟨rfl, fun x hx =>
      (Memory.WritesOnly.writeBytes fst.mem (w.addr + w.pre.length) w.mid').outside x
        (by
          simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx ⊢
          simp only [List.length_append] at hLen
          omega)⟩
  refine
    ⟨_, hRoot.setEq _ nset,
      inv.update
        ⟨by omega, hRoot.cellAt, fun _ _ _ => rfl, .inr ⟨rfl, _, rfl, hWrites⟩, rfl, rfl, rfl,
          ⟨slice.pre ++ (w.pre ++ w.mid' ++ w.post) ++ slice.post, nenc, ?_⟩,
          pointsBelow_set (Borrow.NoAlias.encode_refFree width ty w.val _ ok.newEnc)
            (pointsDown_iff.1 inv.refsDown _ cv hRoot.valAt) nset⟩⟩
  rw [show w.addr + w.pre.length = base + (slice.pre ++ w.pre).length
      by
      simp
      omega]
  simpa using
    readBytes_writeBytes_inside (mem := fst.mem) (pre := slice.pre ++ w.pre) (old := w.mid) (post :=
      w.post ++ slice.post) (by simpa [hSlice.bytesEq, hBytesEq] using oread) ok.same

/-- Code that stores a value finishes as a term of its type that ends normally with it, by
packaging `stored_fresh`. -/
public theorem stored_finish (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    Finish run scope alloc (some ty) dest fst₀ ⟨.normal v, st⟩ (.normal fst) := by
  obtain ⟨keeps, inv, holds⟩ := stored_fresh ready stored
  exact
    ⟨keeps, ⟨ty, rfl, unit⟩, inv, fun _ cell ht hc => by
      cases ht
      exact holds cell hc⟩

/-- Memory destination case of `stored_place`. -/
private theorem stored_place_mem {a o : Nat} (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty (.mem a o) path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.mem a o)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨addr, home, at_⟩ := destOk.home.1
  obtain ⟨bytes, enc, fresh⟩ := stored
  obtain ⟨-, old, hPathVal⟩ := Inv.pathValue (c := ⟨run, scope, alloc, st, fst₀⟩) inv home
  obtain ⟨ob, oenc, -⟩ := hPathVal.2
  simp only [Ty.encodeIn_eq width _ ty destOk.noRef] at enc oenc
  have len := (Layout.roundTrip width _ _ _ enc).1
  obtain ⟨st', set, inv'⟩ :=
    inv.writePath (w := ⟨addr, old, v, [], ob, bytes, []⟩)
      ⟨home, destOk.noRef, hPathVal.1, by simpa using oenc, by simpa using enc, by
        rw [len, (Layout.roundTrip width _ _ _ oenc).1]⟩
  refine ⟨st', set, fresh.inv ?_⟩
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · rw [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil] at inv' ⊢
    exact inv'
  · rwa [at_ pos]

/-- Preconditions for updating a root non-memory cell in place in `stored_place_root`. This is
proof-only evidence. -/
private structure RootStoreReq (run : Run width) (scope : Scope) (fst : Flat.State width.bits)
    (path : Path) (c : Cell) (v : Val) : Prop where
  /-- the path targets the root cell directly -/
  selNil : path.sel = []
  /-- the cell at `path.root` is `c` -/
  cellAt : cellAt (cellsOf run scope) path.root = some c
  /-- the updated Flat state holds `v` in `c` -/
  holds : Holds width (homeIn run scope) fst c v
  /-- `v` contains no references above scope `0` -/
  down : pointsBelow 0 v = true

/-- Updates a root non-memory cell in place when only slots in `c.slots` and fresh temporaries
changed, keeping memory, `dataAddr`, world, and cost unchanged. -/
private theorem stored_place_root {c : Cell} (inv : Inv run scope alloc st fst₀)
    (req : RootStoreReq run scope fst path c v)
    (hFr : FramePreserved ⟨fun m => m ∈ c.slots ∨ alloc.nextSlot ≤ m, false⟩ 0 fst₀ fst) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨old, hRoot⟩ := cell_of_cellAt inv req.cellAt v
  have hLt := hRoot.lt
  have below :
    ∀ m, m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope → m < alloc.nextSlot :=
    fun _ h => h.elim (fun h => (inv.allocated.slots _ h).1) (inv.allocated.hidden _)
  exact
    ⟨_,
      hRoot.setEq _
        (by
          rw [req.selNil]
          rfl),
      inv.update
        ⟨by omega, hRoot.cellAt, fun m hm notIn =>
          hFr.slots m
            (fun hOr => by
              have hB := below m hm
              rcases hOr with hIn | hGe
              · exact notIn hIn
              · omega),
          .inl (hFr.mem rfl), hFr.dataAddr, hFr.world, by simpa using hFr.cost, req.holds,
          pointsBelow_mono (Nat.zero_le _) _ req.down⟩⟩

/-- Any value held by a scalar cell contains no references, so it satisfies `pointsBelow 0`. -/
private theorem pointsBelow_scalar {place : Place} {s : Scalar}
    (hHolds : Holds width (homeIn run scope) fst ⟨.scalar s, place, true⟩ v) :
    pointsBelow 0 v = true := by
  cases place <;> cases v <;> simp [Holds, wordOf, Ty.encodeIn, Ty.encode] at hHolds
  all_goals rfl

/-- Pair-slot destination case of `stored_place`. -/
private theorem stored_place_pair {n : Nat} (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty (.pair n) path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.pair n)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have fits := destOk.fits
  have noRef := destOk.noRef
  cases ty <;> try simp [destFits, Ty.isWide, Ty.holdsRef] at fits noRef
  obtain ⟨c, hc, hSlotInfo⟩ := destOk.home.2
  obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
  obtain ⟨_, _, hPair⟩ := stored
  have holdsOld := inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
  have head := hSlotInfo.1
  have cTy := hSlotInfo.2.1
  have cPlace : c.place = .pair n := by
    cases hp : c.place <;>
      simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
        Option.some.injEq] at head
    · subst head
      cases old <;> simp [Holds, hp, cTy, wordOf, Ty.admits] at holdsOld
      have hS := holdsOld.1.1
      subst hS
      obtain ⟨-, _, hWord⟩ := holdsOld
      have := hWord.1.1
      omega
    · subst head
      rfl
  have hHolds : Holds width (homeIn run scope) fst c v := by
    cases c
    cases cTy
    cases cPlace
    exact hPair.2
  exact
    stored_place_root inv ⟨destOk.home.1, hc, hHolds, pointsBelow_scalar hPair.2⟩
      ⟨fun m hNot => by
        simp only [not_or, Nat.not_le] at hNot
        rw [hPair.1.slots m hNot.2]
        have h1 : m ≠ n := fun eq => hNot.1 (by simp [Cell.slots, cPlace, eq])
        have h2 : m ≠ n + 1 := fun eq => hNot.1 (by simp [Cell.slots, cPlace, eq])
        simp [Frame.set_slots, h1, h2], hPair.1.dataAddr, fun _ => hPair.1.mem, hPair.1.world, by
        simpa using hPair.1.cost⟩

/-- Storing a value at a place's home sets the place in Core and keeps `Inv`, using
`Inv.writePath` for a place in memory and `stored_place_root` for a slot, pair, or `Unit`
variable. -/
public theorem stored_place (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty dest path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have fits := destOk.fits
  have noRef := destOk.noRef
  cases dest with
  | mem _ _ => exact stored_place_mem inv destOk stored
  | pair _ => exact stored_place_pair inv destOk stored
  | slot n =>
    cases ty <;> try simp [destFits, Ty.isWord, Ty.holdsRef] at fits noRef
    obtain ⟨c, hc, hSlotInfo⟩ := destOk.home.2
    obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
    obtain ⟨_, fresh, holds⟩ := stored
    have holdsOld := inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
    have head := hSlotInfo.1
    have cTy := hSlotInfo.2.1
    have cPlace : c.place = .slot n := by
      cases hp : c.place <;>
        simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
          Option.some.injEq] at head
      · subst head
        rfl
      · cases old <;> simp [Holds, hp, cTy] at holdsOld
        omega
    have hHolds : Holds width (homeIn run scope) fst c v := by
      cases c
      cases cTy
      cases cPlace
      exact holds
    exact
      stored_place_root inv ⟨destOk.home.1, hc, hHolds, pointsBelow_scalar holds⟩
        ⟨fun m hNot => by
          simp only [not_or, Nat.not_le] at hNot
          rw [fresh.slots m hNot.2]
          have hNe : m ≠ n := fun eq => hNot.1 (by simp [Cell.slots, cPlace, eq])
          exact set_slots_ne hNe, fresh.dataAddr, fun _ => fresh.mem, fresh.world, by
          simpa using fresh.cost⟩
  | none =>
    obtain ⟨c, hc, hNoneInfo⟩ := destOk.home.2
    obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
    obtain ⟨isUnit, rfl⟩ := by
      simpa only [Holds, hNoneInfo.1] using inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
    obtain rfl :=
      unit
        (by
          rw [← hNoneInfo.2]
          exact isUnit)
    exact
      stored_place_root inv ⟨destOk.home.1, hc, by simp [Holds, hNoneInfo.1, isUnit], rfl⟩
        (stored.toFramePreserved.mono ⟨fun _ => Or.inr, id⟩ rfl)
  | wide _ _ => exact False.elim destOk.home

end Millipede.Lower.Sim

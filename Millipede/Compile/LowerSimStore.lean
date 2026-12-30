module

public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimScope

/-!
# Putting a value at a destination

Every term that computes a value ends with code that puts the value at its destination, and
`stored_finish` proves once that such code finishes as `Finish` asks. A destination that is the
home of a place changes one cell, and `Inv.update` keeps `Inv` with that cell's new value.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias
variable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
  {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val} {path : Path}

/-! ## Changing one cell -/

/-- Witness that a byte modified by `CellWrite` belongs to the writable cell at index `i`. This is
proof-only evidence. -/
private structure WrittenByte {width : Width} (run : Run width) (scope : Scope) (i a : Nat)
    (cell : Cell) (span : Span) : Prop where
  /-- `cell` is the cell at index `i` -/
  cellAt : (cellsOf run scope)[i]? = some cell
  /-- the cell is writable -/
  writable : cell.writable = true
  /-- the cell occupies `span` in memory -/
  spanEq : cell.span width = some span
  /-- `span` contains byte `a` -/
  contains : span.contains a = true

/-- What a change from `fst₀` to `fst` that writes `v` to cell `i` keeps. Proof-only evidence. -/
private structure CellWrite {width : Width} (run : Run width) (scope : Scope) (st : State)
    (fst₀ fst : Flat.State width.bits) (i : Nat) (v : Val) : Prop where
  /-- the cell is in the store -/
  index : i < st.cells.length
  /-- every other slot of a cell, and the hidden pointer's, keeps its word -/
  slots :
    ∀ n,
      (n ∈ (cellsOf run scope).flatMap Cell.slots ∨ n ∈ hiddenSlots scope) →
        (∀ c, (cellsOf run scope)[i]? = some c → n ∉ c.slots) →
        fst.frame.slots n = fst₀.frame.slots n
  /-- a byte that changes lies in the cell, which may be written -/
  bytes : ∀ a, fst.mem.bytes a ≠ fst₀.mem.bytes a → ∃ c s, WrittenByte run scope i a c s
  /-- the regions are kept -/
  regions : fst.mem.regions = fst₀.mem.regions
  /-- the data block's address is kept -/
  dataAddr : fst.frame.dataAddr = fst₀.frame.dataAddr
  /-- the events are kept -/
  world : fst.world = fst₀.world
  /-- the cost is kept -/
  cost : fst.cost = fst₀.cost
  /-- the cell holds the new value -/
  holds : ∀ c, (cellsOf run scope)[i]? = some c → Holds width (homeIn run scope) fst c v
  /-- the new value's references point below the cell -/
  down : pointsBelow (st.cells.length - 1 - i) v = true

/-- Witness that two cells occupy distinct indices in a list of cells. This is proof-only
evidence. -/
public structure DistinctCellsAt (cells : List Cell) (i j : Nat) (c d : Cell) : Prop where
  /-- the indices differ -/
  ne : i ≠ j
  /-- `c` is at index `i` -/
  atFirst : cells[i]? = some c
  /-- `d` is at index `j` -/
  atSecond : cells[j]? = some d

/-- Two cells at different indices of a list whose slots are distinct share no slot. -/
public theorem slots_apart {cells : List Cell} {i j n : Nat} {c d : Cell}
    (nodup : (cells.flatMap Cell.slots).Nodup) (pair : DistinctCellsAt cells i j c d)
    (inC : n ∈ c.slots) : n ∉ d.slots := by
  have ne := pair.ne
  have hc := pair.atFirst
  have hd := pair.atSecond
  clear pair
  induction cells generalizing i j with
  | nil => simp at hc
  | cons c' cs ih =>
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

/-- Witness that a byte changed by `CellWrite` lies in a specific cell `c`'s writable span. This
is proof-only evidence. -/
private structure ChangedInCell (width : Width) (c : Cell) (a : Nat) (span : Span) : Prop where
  /-- the cell is writable -/
  writable : c.writable = true
  /-- the cell occupies `span` -/
  spanEq : c.span width = some span
  /-- `span` contains byte `a` -/
  contains : span.contains a = true

/-- Narrow a changed byte witness to the known cell `c` at index `i`. -/
private theorem CellWrite.changedIn {i : Nat} {c : Cell}
    (write : CellWrite run scope st fst₀ fst i v) (hc : (cellsOf run scope)[i]? = some c) {a : Nat}
    (ne : fst.mem.bytes a ≠ fst₀.mem.bytes a) : ∃ t, ChangedInCell width c a t := by
  obtain ⟨c', t, hByte⟩ := write.bytes a ne
  have hEq : c' = c := Option.some.inj (hByte.cellAt.symm.trans hc)
  subst hEq
  exact ⟨t, ⟨hByte.writable, hByte.spanEq, hByte.contains⟩⟩

/-- Evidence identifying an unmodified cell `d` at index `j ≠ i` alongside the written cell `c`
at index `i`. This is proof-only evidence. -/
private structure OtherCellAt {width : Width} (run : Run width) (scope : Scope) (st : State)
    (i j : Nat) (c d : Cell) (w : Val) : Prop where
  /-- `c` is the written cell at index `i` -/
  writtenCell : (cellsOf run scope)[i]? = some c
  /-- `j` differs from `i` -/
  ne : j ≠ i
  /-- `d` is the unmodified cell at index `j` -/
  otherCell : (cellsOf run scope)[j]? = some d
  /-- `w` is the Core value of cell `j` -/
  otherVal : st.cells[j]? = some w

/-- Any cell other than index `i` keeps its value across `CellWrite`. -/
private theorem Inv.update_otherCell {i j : Nat} {c d : Cell} {w : Val}
    (inv : Inv run scope alloc st fst₀) (write : CellWrite run scope st fst₀ fst i v)
    (other : OtherCellAt run scope st i j c d w) : Holds width (homeIn run scope) fst d w := by
  have hc := other.writtenCell
  have ne := other.ne
  have hd := other.otherCell
  have hw := other.otherVal
  refine
    ((inv.cells.2 j d w hd hw).congrMem (fst' := { fst₀ with mem := fst.mem }) rfl fun s hs a ha =>
          Classical.byContradiction fun diff => ?_).congr
      (fun n inD =>
        write.slots n (.inl (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩)) fun c' hc' =>
          slots_apart inv.slots ⟨ne, hd, hc'⟩ inD)
      rfl
  obtain ⟨t, hCh⟩ := write.changedIn hc diff
  have ex : t.exclusive = true := by
    have ht := hCh.spanEq
    cases hp : c.place <;> simp only [Cell.span, hp, Option.some.injEq, reduceCtorEq] at ht
    subst ht
    exact hCh.writable
  have hSpanD : (cellsOf run scope)[j]?.bind (Cell.span width) = some s := by
    rw [hd]
    exact hs
  have hSpanC : (cellsOf run scope)[i]?.bind (Cell.span width) = some t := by
    rw [hc]
    exact hCh.spanEq
  have hApart := inv.apart j i ne s t hSpanD hSpanC (by simp [ex])
  have hCont := hCh.contains
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_true] at hApart ha hCont
  omega

/-- Changing one cell as `CellWrite` says keeps `Inv` of the state with that cell's new value. -/
private theorem Inv.update {i : Nat} (inv : Inv run scope alloc st fst₀)
    (write : CellWrite run scope st fst₀ fst i v) :
    Inv run scope alloc { st with cells := st.cells.set i v } fst := by
  have len := inv.cells.1
  obtain ⟨c, hc⟩ : ∃ c, (cellsOf run scope)[i]? = some c :=
    ⟨_,
      List.getElem?_eq_getElem
        (by
          rw [← len]
          exact write.index)⟩
  refine
    { inv with
      cells :=
        ⟨by simp [len], fun j d w hd hw => by
          by_cases ne : j = i
          · subst ne
            rw [List.getElem?_set_self write.index] at hw
            cases hw
            exact write.holds d hd
          · rw [List.getElem?_set_ne (Ne.symm ne)] at hw
            exact inv.update_otherCell write ⟨hc, ne, hd, hw⟩⟩
      spans := by
        simpa only [SpansOk, Memory.readable, Memory.writable, write.regions] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, write.regions] using inv.hiddenBuf
      dataAddr := write.dataAddr.trans inv.dataAddr
      regions := write.regions.trans inv.regions
      untouched := fun a notFree notSpans => by
        by_cases same : fst.mem.bytes a = fst₀.mem.bytes a
        · rw [same]
          exact inv.untouched a notFree notSpans
        obtain ⟨t, hCh⟩ := write.changedIn hc same
        rcases
          ((inv.spans c (List.mem_of_getElem? hc) t hCh.spanEq).2.2 hCh.writable).2 a
            hCh.contains with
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
        rw [write.slots n (.inr h) fun c' hc' inC =>
            (inv.allocated.slots n (List.mem_flatMap.2 ⟨c', List.mem_of_getElem? hc', inC⟩)).2 h]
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
    ∃ w₁ w₂, OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set lo w₁).set hi w₂ } fst := by
  obtain ⟨d, hWide⟩ := stored
  exact ⟨d.wordLo, d.wordHi, hWide.fresh⟩

/-- What `stored_finish` needs before the code that stores a value. Proof-only evidence. -/
public structure StoreReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst₀ : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst₀
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst₀ ty dest
  /-- the data block holds what was allocated -/
  fits : alloc.dataMax ≤ run.dataBytes

/-- Code that stores a value leaves alone what every term of the value's type must. -/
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
        simp [Frame.set_slots, by simpa [destWrites] using nd], fun _addr _lo _hi _cells _notDest =>
        by rw [fresh.mem]⟩
  | pair n =>
    obtain ⟨w₁, w₂, hPair⟩ := stored
    have fresh := hPair.1
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        rw [fresh.slots m lt]
        simp [Frame.set_slots, nd.1, nd.2], fun _addr _lo _hi _cells _notDest => by rw [fresh.mem]⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    refine
      ⟨fun m lt _ _ => fresh.slots m lt, fun x _ _ _ notDest => by
        have outside :=
          notDest ty _ rfl rfl ⟨effectiveAddr (fst₀.frame.slots a) o, ty.size width, true⟩ rfl
        exact
          Classical.byContradiction fun ne => by
            have hMem :
              fst.mem = fst₀.mem.writeBytes (effectiveAddr (fst₀.frame.slots a) o) bytes :=
              fresh.mem
            have hNe :
              (fst₀.mem.writeBytes (effectiveAddr (fst₀.frame.slots a) o) bytes).bytes x ≠
                fst₀.mem.bytes x := by
              rw [← hMem]
              exact ne
            have hChanged := writeBytes_changed hNe
            simp [Span.contains] at outside
            omega⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨w₁, w₂, fresh⟩ := Stored.wide_fresh stored
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, operandSlots, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at nd
        rw [fresh.slots m lt]
        simp [Frame.set_slots, nd.1, nd.2], fun _addr _lo _hi _cells _notDest => by rw [fresh.mem]⟩

/-- Code that stores a value keeps the cost. -/
public theorem Stored.cost {homeOf : Path → Option PathHome}
    (stored : Stored homeOf alloc ty v fst₀ fst dest) : fst.cost = fst₀.cost := by
  cases dest with
  | none => exact OnlyFresh.cost stored
  | slot _ =>
    obtain ⟨_, h, -⟩ := stored
    exact h.cost
  | pair _ =>
    obtain ⟨_, _, hPair⟩ := stored
    exact hPair.1.cost
  | mem _ _ =>
    obtain ⟨_, _, h⟩ := stored
    exact h.cost
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨_, _, h⟩ := Stored.wide_fresh stored
    exact h.cost

/-- The slot of a destination's address was allocated before the term. -/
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
  have freeBytes := destOk.fresh.2
  obtain ⟨bytes, enc, fresh⟩ := stored
  have len := Ty.encodeIn_length width _ ty v bytes enc
  have top := Nat.le_trans inv.allocated.top ready.fits
  have aKept := fresh.slots a (destOk.below a (by simp [destSlots])).1
  refine ⟨fresh.inv ?_, fun cell hc => ?_⟩
  · -- the bytes written are none, or bytes of the data block that no cell occupies
    by_cases pos : 0 < ty.size width
    · obtain ⟨lo, hi, apart⟩ := freeBytes ⟨ty, .mem _, true⟩ rfl ⟨_, ty.size width, true⟩ rfl pos
      exact
        inv.writeApart
          (fun c hc t ht => by
            rw [Span.disjoint_comm, len]
            exact apart c hc t ht)
          (fun x _ _ =>
            .inl
              (inv.runOk.block x
                (by
                  simp at lo
                  omega)
                (by
                  simp at hi
                  omega)))
    · exact
        inv.writeApart
          (fun c hc t ht => by simp [Span.disjoint, len, show ty.size width = 0 by omega])
          (fun x _ _ => by omega)
  · simp only [destCell, aKept, Option.some.injEq] at hc
    subst hc
    refine ⟨bytes, enc, ?_⟩
    rw [fresh.mem]
    exact readBytes_writeBytes_self _ _ _

/-- Storing a value in fresh storage keeps `Inv` and `Keeps` and leaves the value there. -/
public theorem stored_fresh (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) :
    Keeps run scope alloc (some ty) dest fst₀ fst ∧
      Inv run scope alloc st fst ∧
      ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v := by
  have inv := ready.inv
  have destOk := ready.dest
  have freeSlots := destOk.fresh.1
  -- a destination slot is no cell's and not the hidden pointer's
  have notCell :
    ∀ n ∈ destSlots dest,
      ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope) → m ≠ n := by
    rintro n hn m (hm | hm) rfl
    · obtain ⟨c, hc, inC⟩ := List.mem_flatMap.1 hm
      exact freeSlots m hn c hc inC
    · exact (destOk.below m hn).2 hm
  refine ⟨stored.keeps destOk.reads, ?_⟩
  cases dest with
  | none => exact ⟨stored.inv inv, by simp [destCell]⟩
  | slot n =>
    obtain ⟨w, fresh, holds⟩ := stored
    exact
      ⟨fresh.inv
          (inv.frame
            ⟨fun m hm => by simp [notCell n (by simp [destSlots]) m hm], rfl, rfl, rfl, rfl⟩),
        fun _ hc => by
        cases hc
        exact holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, hPair⟩ := stored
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
    obtain ⟨w₁, w₂, fresh⟩ := Stored.wide_fresh stored
    exact
      ⟨fresh.inv
          (inv.frame
            ⟨fun m hm => by
              simp [notCell nlo (by simp [destSlots, operandSlots]) m hm,
                notCell nhi (by simp [destSlots, operandSlots]) m hm],
              rfl, rfl, rfl, rfl⟩),
        fun _ hc => by simp [destCell] at hc⟩
  | mem a o => exact stored_fresh_mem ready stored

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
  | .agg elems, k :: rest, c, hc, h => by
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
`Inv`. The new encoding keeps the old one's bytes before and after the run written. -/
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
    simp only [State.get, State.cellAt_index hRoot.lt, hRoot.valAt] at get
    rw [hSlice.getEq] at get
    exact Option.some.inj get
  rw [hPartEq, ok.oldEnc] at penc
  have hBytesEq : slice.partBytes = w.pre ++ w.mid ++ w.post := (Option.some.inj penc).symm
  obtain ⟨new, nset, nenc⟩ := replace w.val _ ok.newEnc
  have olen := Ty.encodeIn_length width _ ty₀ cv ob oenc
  have hLt := hRoot.lt
  have hAddr : base + slice.pre.length = w.addr := hSlice.addrEq
  have hSame := ok.same
  refine
    ⟨_, hRoot.setEq _ nset,
      inv.update
        ⟨by omega, fun m _ _ => rfl, fun x ne => ?_, rfl, rfl, rfl, rfl, fun c' hc' => ?_,
          pointsBelow_set (Borrow.NoAlias.encode_refFree width ty w.val _ ok.newEnc)
            (pointsDown_iff.1 inv.refsDown _ cv hRoot.valAt) nset⟩⟩
  · have hCh := writeBytes_changed ne
    have hLen :
      (slice.pre ++ (w.pre ++ w.mid ++ w.post) ++ slice.post).length = ty₀.size width := by
      rw [← hBytesEq, ← hSlice.bytesEq]
      exact olen
    refine ⟨_, _, ⟨hRoot.cellAt, rfl, rfl, ?_⟩⟩
    simp [Span.contains] at hLen ⊢
    omega
  · rw [hRoot.cellAt] at hc'
    cases hc'
    refine ⟨slice.pre ++ (w.pre ++ w.mid' ++ w.post) ++ slice.post, nenc, ?_⟩
    rw [show w.addr + w.pre.length = base + (slice.pre ++ w.pre).length
        by
        simp
        omega]
    simpa using
      readBytes_writeBytes_inside (mem := fst.mem) (pre := slice.pre ++ w.pre) (old := w.mid)
        (post := w.post ++ slice.post) (by simpa [hSlice.bytesEq, hBytesEq] using oread) ok.same

/-- Code that stores a value finishes as a term of its type that ends normally with it. -/
public theorem stored_finish (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    Finish run scope alloc (some ty) dest fst₀ ⟨.normal v, st⟩ (.normal fst) := by
  obtain ⟨keeps, inv, holds⟩ := stored_fresh ready stored
  exact
    ⟨keeps, ⟨ty, rfl, unit⟩, inv, fun t cell ht hc => by
      cases ht
      exact holds cell hc⟩

/-- Memory destination case of `stored_place`. -/
private theorem stored_place_mem {a o : Nat} (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty (.mem a o) path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.mem a o)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨addr, home, at_⟩ := destOk.home.1
  obtain ⟨bytes, enc, fresh⟩ := stored
  obtain ⟨-, old, hPathVal⟩ := inv.pathValue home
  have get := hPathVal.1
  obtain ⟨ob, oenc, -⟩ := hPathVal.2
  simp only [Ty.encodeIn_eq width _ ty destOk.noRef] at enc oenc
  have len := (Layout.roundTrip width _ _ _ enc).1
  obtain ⟨st', set, inv'⟩ :=
    inv.writePath (w := ⟨addr, old, v, [], ob, bytes, []⟩)
      ⟨home, destOk.noRef, get, by simpa using oenc, by simpa using enc, by
        rw [len, (Layout.roundTrip width _ _ _ oenc).1]⟩
  refine ⟨st', set, fresh.inv ?_⟩
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · rw [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil] at inv' ⊢
    exact inv'
  · rw [at_ pos]
    exact inv'

/-- Single-slot destination case of `stored_place`. -/
private theorem stored_place_slot {n : Nat} (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty (.slot n) path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.slot n)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have fits := destOk.fits
  have noRef := destOk.noRef
  have below :
    ∀ m, m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope → m < alloc.nextSlot :=
    fun _ h => h.elim (fun h => (inv.allocated.slots _ h).1) (inv.allocated.hidden _)
  have sel := destOk.home.1
  obtain ⟨c, hc, hSlotInfo⟩ := destOk.home.2
  have head := hSlotInfo.1
  have cTy := hSlotInfo.2.1
  obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
  obtain ⟨w, fresh, holds⟩ := stored
  obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
    cases ty <;>
      first
      | exact ⟨_, rfl⟩
      | simp [destFits, Ty.isWord, Ty.holdsRef] at fits noRef
  have holdsOld := inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
  have cPlace : c.place = .slot n := by
    cases hp : c.place <;>
      simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
        Option.some.injEq] at head
    · subst head
      rfl
    · cases old <;> simp [Holds, hp, cTy] at holdsOld
      simp [destFits, Ty.isWord] at fits
      omega
  have hLt := hRoot.lt
  have hSetEq : old.set path.sel v = some v := by
    rw [sel]
    rfl
  refine
    ⟨_, hRoot.setEq _ hSetEq,
      inv.update
        ⟨by omega, fun m hm other => by
          rw [fresh.slots m (below m hm)]
          simp [show m ≠ n from fun eq => other c hRoot.cellAt (by simp [Cell.slots, cPlace, eq])],
          fun a ne => absurd (by rw [fresh.mem]) ne, by rw [fresh.mem], fresh.dataAddr, fresh.world,
          fresh.cost, fun c' hc' => by
          rw [hRoot.cellAt] at hc'
          cases hc'
          cases c
          cases cTy
          cases cPlace
          exact holds, by
          obtain ⟨-, w', hWord⟩ := holds
          have word := hWord.1
          cases v <;> simp [wordOf] at word
          rfl⟩⟩

/-- Pair-slot destination case of `stored_place`. -/
private theorem stored_place_pair {n : Nat} (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty (.pair n) path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.pair n)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have fits := destOk.fits
  have noRef := destOk.noRef
  have below :
    ∀ m, m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope → m < alloc.nextSlot :=
    fun _ h => h.elim (fun h => (inv.allocated.slots _ h).1) (inv.allocated.hidden _)
  cases ty <;> try simp [destFits, Ty.isWide, Ty.holdsRef] at fits noRef
  rename_i s
  have sel := destOk.home.1
  obtain ⟨c, hc, hSlotInfo⟩ := destOk.home.2
  have head := hSlotInfo.1
  have cTy := hSlotInfo.2.1
  obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
  obtain ⟨w₁, w₂, hPair⟩ := stored
  have fresh := hPair.1
  have holds := hPair.2
  have holdsOld := inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
  have cPlace : c.place = .pair n := by
    cases hp : c.place <;>
      simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
        Option.some.injEq] at head
    · subst head
      cases old <;> simp [Holds, hp, cTy, wordOf, Ty.admits] at holdsOld
      have hScalarEq := holdsOld.1.1
      subst hScalarEq
      obtain ⟨-, _, hWord⟩ := holdsOld
      have hSmall := hWord.1.1
      omega
    · subst head
      rfl
  have hLt := hRoot.lt
  have hSetEq : old.set path.sel v = some v := by
    rw [sel]
    rfl
  refine
    ⟨_, hRoot.setEq _ hSetEq,
      inv.update
        ⟨by omega, fun m hm other => by
          rw [fresh.slots m (below m hm)]
          have hne1 : m ≠ n := fun eq => other c hRoot.cellAt (by simp [Cell.slots, cPlace, eq])
          have hne2 : m ≠ n + 1 := fun eq => other c hRoot.cellAt (by simp [Cell.slots, cPlace, eq])
          simp [Frame.set_slots, hne1, hne2], fun a ne => absurd (by rw [fresh.mem]) ne, by
          rw [fresh.mem], fresh.dataAddr, fresh.world, fresh.cost, fun c' hc' => by
          rw [hRoot.cellAt] at hc'
          cases hc'
          cases c
          cases cTy
          cases cPlace
          exact holds, by
          cases v <;> simp [Holds] at holds
          rfl⟩⟩

/-- Storing a value at a place's home sets the place in Core and keeps `Inv`: a place in memory
by `Inv.writePath`, and a slot or `Unit` variable by `Inv.update` of its cell. -/
public theorem stored_place (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty dest path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have below :
    ∀ m, m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope → m < alloc.nextSlot :=
    fun _ h => h.elim (fun h => (inv.allocated.slots _ h).1) (inv.allocated.hidden _)
  cases dest with
  | mem a o => exact stored_place_mem inv destOk stored
  | slot n => exact stored_place_slot inv destOk stored
  | pair n => exact stored_place_pair inv destOk stored
  | none =>
    have sel := destOk.home.1
    obtain ⟨c, hc, hNoneInfo⟩ := destOk.home.2
    have cPlace := hNoneInfo.1
    have cTy := hNoneInfo.2
    obtain ⟨old, hRoot⟩ := cell_of_cellAt inv hc v
    obtain ⟨isUnit, rfl⟩ := by
      simpa only [Holds, cPlace] using inv.cells.2 _ c old hRoot.cellAt hRoot.valAt
    have hUnit : ty = .unit := by
      rw [← cTy]
      exact isUnit
    obtain rfl := unit hUnit
    have hLt := hRoot.lt
    have hSetEq : Val.unit.set path.sel .unit = some .unit := by
      rw [sel]
      rfl
    refine
      ⟨_, hRoot.setEq _ hSetEq,
        inv.update
          ⟨by omega, fun m hm _ => stored.slots m (below m hm), fun a ne =>
            absurd (by rw [stored.mem]) ne, by rw [stored.mem], stored.dataAddr, stored.world,
            stored.cost, fun c' hc' => ?_, rfl⟩⟩
    rw [hRoot.cellAt] at hc'
    cases hc'
    simp [Holds, cPlace, isUnit]
  | wide _ _ => exact False.elim destOk.home

end Millipede.Lower.Sim

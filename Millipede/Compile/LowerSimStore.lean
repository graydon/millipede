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
  bytes :
    ∀ a,
      fst.mem.bytes a ≠ fst₀.mem.bytes a →
        ∃ c s,
          (cellsOf run scope)[i]? = some c ∧
            c.writable = true ∧ c.span width = some s ∧ s.contains a = true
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

/-- Two cells at different indices of a list whose slots are distinct share no slot. -/
public theorem slots_apart {cells : List Cell} (nodup : (cells.flatMap Cell.slots).Nodup) {i j : Nat}
    (ne : i ≠ j) {c d : Cell} (hc : cells[i]? = some c) (hd : cells[j]? = some d) {n : Nat}
    (inC : n ∈ c.slots) : n ∉ d.slots := by
  induction cells generalizing i j with
  | nil => simp at hc
  | cons c' cs ih =>
    simp only [List.flatMap_cons, List.nodup_append] at nodup
    cases i <;> cases j
    · exact absurd rfl ne
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      exact fun inD => nodup.2.2 n inC n (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩) rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
      exact fun inD => nodup.2.2 n inD n (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hc, inC⟩) rfl
    · exact ih nodup.2.1 (by omega) hc hd

/-- Changing one cell as `CellWrite` says keeps `Inv` of the state with that cell's new value. -/
private theorem Inv.update {i : Nat} (inv : Inv run scope alloc st fst₀)
    (write : CellWrite run scope st fst₀ fst i v) :
    Inv run scope alloc { st with cells := st.cells.set i v } fst := by
  have len := inv.cells.1
  obtain ⟨c, hc⟩ : ∃ c, (cellsOf run scope)[i]? = some c :=
    ⟨_,
      List.getElem?_eq_getElem
        (by
          rw [← len]; exact write.index)⟩
  have changed :
    ∀ a,
      fst.mem.bytes a ≠ fst₀.mem.bytes a →
        ∃ t, c.writable = true ∧ c.span width = some t ∧ t.contains a = true :=
    fun a ne => by
    obtain ⟨c', t, hc', w, ht, ct⟩ := write.bytes a ne
    rw [hc] at hc'; cases hc'; exact ⟨t, w, ht, ct⟩
  refine
    { inv with
      cells :=
        ⟨by simp [len], fun j d w hd hw => by
          by_cases ne : j = i
          · subst ne; rw [List.getElem?_set_self write.index] at hw; cases hw;
            exact write.holds d hd
          rw [List.getElem?_set_ne (Ne.symm ne)] at hw
          refine
            ((inv.cells.2 j d w hd hw).congrMem (fst' := { fst₀ with mem := fst.mem }) rfl
                  fun s hs a ha => Classical.byContradiction fun diff => ?_).congr
              (fun n inD =>
                write.slots n (.inl (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩))
                  fun c' hc' => slots_apart inv.slots ne hd hc' inD)
              rfl
          obtain ⟨t, w', ht, ct⟩ := changed a diff
          have ex : t.exclusive = true := by
            cases hp : c.place <;> simp only [Cell.span, hp, Option.some.injEq, reduceCtorEq] at ht
            subst ht; rw [w']
          have := inv.apart j i ne s t (hd ▸ hs) (hc ▸ ht) (by simp [ex])
          simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.and_eq_true] at this ha ct
          omega⟩
      spans := by
        simpa only [SpansOk, Memory.readable, Memory.writable, write.regions] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, write.regions] using inv.hiddenBuf
      dataAddr := write.dataAddr.trans inv.dataAddr
      regions := write.regions.trans inv.regions
      untouched := fun a notFree notSpans => by
        by_cases same : fst.mem.bytes a = fst₀.mem.bytes a
        · rw [same]; exact inv.untouched a notFree notSpans
        obtain ⟨t, w, ht, ct⟩ := changed a same
        rcases ((inv.spans c (List.mem_of_getElem? hc) t ht).2.2 w).2 a ct with free |
          ⟨span, mem, ex, contains⟩
        · rw [free] at notFree; cases notFree
        · rw [notSpans span mem ex] at contains; cases contains
      world := write.world.trans inv.world
      cost := write.cost ▸ inv.cost
      hidden := fun n h => by
        rw [write.slots n (.inr h) fun c' hc' inC =>
            (inv.allocated.slots n (List.mem_flatMap.2 ⟨c', List.mem_of_getElem? hc', inC⟩)).2 h]
        exact inv.hidden n h
      refsDown :=
        pointsDown_iff.2 fun j w hw => by
          by_cases eq : j = i
          · subst eq; rw [List.getElem?_set_self write.index, Option.some.injEq] at hw; subst hw
            simpa [List.length_set] using write.down
          · rw [List.getElem?_set_ne (Ne.symm eq)] at hw
            simpa [List.length_set] using pointsDown_iff.1 inv.refsDown j w hw }

/-! ## What code that stores a value leaves -/

/-- What code that puts `v` at a destination leaves, run from `fst₀`. Proof-only evidence. -/
@[expose] public def Stored {width : Width} (homeOf : Path → Option PathHome) (alloc : Alloc) (ty : Ty) (v : Val)
    (fst₀ fst : Flat.State width.bits) : Dest → Prop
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
    ∃ w₁ w₂ s val,
      ty = .scalar s ∧ v = .scalar s val ∧ ty.admits width v = true ∧
        OnlyFresh alloc { fst₀ with frame := (fst₀.frame.set lo w₁).set hi w₂ } fst ∧
        fst.frame.slots lo = BitVec.ofNat width.bits (val % 2 ^ width.bits) ∧
        fst.frame.slots hi = BitVec.ofNat width.bits (val / 2 ^ width.bits)
  | .wide _ _ => False

/-- What `stored_finish` needs before the code that stores a value. Proof-only evidence. -/
public structure StoreReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (st : State)
    (fst₀ : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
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
        rw [fresh.slots m lt]; simp [Frame.set_slots, by simpa [destWrites] using nd],
        fun _ _ _ _ _ => by rw [fresh.mem]⟩
  | pair n =>
    obtain ⟨_, _, fresh, -⟩ := stored
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
        rw [fresh.slots m lt]; simp [Frame.set_slots, nd.1, nd.2], fun _ _ _ _ _ => by
        rw [fresh.mem]⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    refine
      ⟨fun m lt _ _ => fresh.slots m lt, fun x _ _ _ notDest => by
        have outside :=
          notDest ty _ rfl rfl ⟨effectiveAddr (fst₀.frame.slots a) o, ty.size width, true⟩ rfl
        exact
          Classical.byContradiction fun ne => by
            have := writeBytes_changed (fresh.mem ▸ ne); simp [Span.contains] at outside; omega⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨_, _, _, _, _, _, _, fresh, -⟩ := stored
    exact
      ⟨fun m lt _ nd => by
        simp only [destWrites, operandSlots, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at nd
        rw [fresh.slots m lt]; simp [Frame.set_slots, nd.1, nd.2], fun _ _ _ _ _ => by
        rw [fresh.mem]⟩

/-- Code that stores a value keeps the cost. -/
public theorem Stored.cost {homeOf : Path → Option PathHome}
    (stored : Stored homeOf alloc ty v fst₀ fst dest) : fst.cost = fst₀.cost := by
  cases dest with
  | none => exact OnlyFresh.cost stored
  | slot _ =>
    obtain ⟨_, h, -⟩ := stored; exact h.cost
  | pair _ =>
    obtain ⟨_, _, h, -⟩ := stored; exact h.cost
  | mem _ _ =>
    obtain ⟨_, _, h⟩ := stored; exact h.cost
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    obtain ⟨_, _, _, _, _, _, _, h, -⟩ := stored; exact h.cost

/-- The slot of a destination's address was allocated before the term. -/
public theorem DestOk.reads (h : DestOk run scope alloc fst ty dest) :
    ∀ n ∈ destReads dest, n < alloc.nextSlot := by
  cases dest <;> simp [destReads]; exact (h.below _ (by simp [destSlots])).1

/-- Storing a value in fresh storage keeps `Inv` and `Keeps` and leaves the value there. -/
public theorem stored_fresh (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) :
    Keeps run scope alloc (some ty) dest fst₀ fst ∧
      Inv run scope alloc st fst ∧
      ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v := by
  obtain ⟨inv, destOk, fits⟩ := ready
  obtain ⟨freeSlots, freeBytes⟩ := destOk.fresh
  -- a destination slot is no cell's and not the hidden pointer's
  have notCell :
    ∀ n ∈ destSlots dest,
      ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope) → m ≠ n := by
    rintro n hn m (hm | hm) rfl
    · obtain ⟨c, hc, inC⟩ := List.mem_flatMap.1 hm; exact freeSlots m hn c hc inC
    · exact (destOk.below m hn).2 hm
  refine ⟨stored.keeps destOk.reads, ?_⟩
  cases dest with
  | none => exact ⟨stored.inv inv, by simp [destCell]⟩
  | slot n =>
    obtain ⟨w, fresh, holds⟩ := stored
    exact
      ⟨fresh.inv
          (inv.frame (fun m hm => by simp [notCell n (by simp [destSlots]) m hm]) rfl rfl rfl rfl),
        fun _ hc => by
        cases hc; exact holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, fresh, holds⟩ := stored
    exact
      ⟨fresh.inv
          (inv.frame
            (fun m hm => by
              simp [notCell n (by simp [destSlots]) m hm,
                notCell (n + 1) (by simp [destSlots]) m hm])
            rfl rfl rfl rfl),
        fun _ hc => by
        cases hc; exact holds⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim stored)
    rename_i nlo nhi
    obtain ⟨w₁, w₂, _, _, _, _, _, fresh, -⟩ := stored
    exact
      ⟨fresh.inv
          (inv.frame
            (fun m hm => by
              simp [notCell nlo (by simp [destSlots, operandSlots]) m hm,
                notCell nhi (by simp [destSlots, operandSlots]) m hm])
            rfl rfl rfl rfl),
        fun _ hc => by simp [destCell] at hc⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    have top := Nat.le_trans inv.allocated.top fits
    have aKept := fresh.slots a (destOk.below a (by simp [destSlots])).1
    refine ⟨fresh.inv ?_, fun cell hc => ?_⟩
    · -- the bytes written are none, or bytes of the data block that no cell occupies
      by_cases pos : 0 < ty.size width
      · obtain ⟨lo, hi, apart⟩ := freeBytes ⟨ty, .mem _, true⟩ rfl ⟨_, ty.size width, true⟩ rfl pos
        exact
          inv.writeApart
            (fun c hc t ht => by
              rw [Span.disjoint_comm, len]; exact apart c hc t ht)
            (fun x _ _ =>
              .inl
                (inv.runOk.block x
                  (by
                    simp at lo; omega)
                  (by
                    simp at hi; omega)))
      · exact
          inv.writeApart
            (fun c hc t ht => by simp [Span.disjoint, len, show ty.size width = 0 by omega])
            (fun x _ _ => by omega)
    simp only [destCell, aKept, Option.some.injEq] at hc; subst hc
    exact
      ⟨bytes, enc, by
        rw [fresh.mem]; exact readBytes_writeBytes_self _ _ _⟩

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

/-- The cell at a place's root level has a value, and setting the place sets that cell. -/
private theorem cell_of_cellAt (inv : Inv run scope alloc st fst) {c : Cell}
    (h : cellAt (cellsOf run scope) path.root = some c) (v : Val) :
    ∃ old,
      path.root < st.cells.length ∧
        (cellsOf run scope)[st.cells.length - 1 - path.root]? = some c ∧
        st.cells[st.cells.length - 1 - path.root]? = some old ∧
        ∀ new,
          old.set path.sel v = some new →
            st.set path v =
              some { st with cells := st.cells.set (st.cells.length - 1 - path.root) new } := by
  obtain ⟨lt, cell⟩ := cellAt_index h
  rw [← inv.cells.1] at lt cell
  have value :=
    List.getElem?_eq_getElem (l := st.cells) (by omega : st.cells.length - 1 - path.root < _)
  exact
    ⟨_, lt, cell, value, fun new set => by
      simp only [State.set, State.cellAt, lt, ↓reduceIte, value, set]⟩

/-- Writing bytes over a part of a run of bytes in memory replaces that part of the run. -/
private theorem readBytes_writeBytes_inside {mem : Memory} {base : Nat} {pre old post new : List UInt8}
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
    cases h; exact pointsBelow_mono (Nat.zero_le _) _ hnew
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

/-- Writing, at the home of a place of a type without references that may be written, the bytes
by which a new value's encoding differs from the old value's sets the place in Core and keeps
`Inv`. The new encoding keeps the old one's bytes before and after the run written. -/
public theorem Inv.writePath (inv : Inv run scope alloc st fst) {addr : Nat}
    (home : homeIn run scope path = some ⟨addr, ty, true⟩) (noRef : Lower.Ty.holdsRef ty = false)
    {old v : Val} {pre mid mid' post : List UInt8} (get : st.get path = some old)
    (oldEnc : ty.encode width old = some (pre ++ mid ++ post))
    (newEnc : ty.encode width v = some (pre ++ mid' ++ post)) (same : mid'.length = mid.length) :
    ∃ st',
      st.set path v = some st' ∧
        Inv run scope alloc st'
          { fst with mem := fst.mem.writeBytes (addr + pre.length) mid' } := by
  obtain ⟨ty₀, base, hcell, hsel⟩ := homeIn_cell home
  obtain ⟨cv, lt, cell, value, set⟩ := cell_of_cellAt inv hcell v
  obtain ⟨ob, oenc, oread⟩ := inv.cells.2 _ _ cv cell value
  obtain ⟨part, pb, pre₀, post₀, pget, penc, split, paddr, replace⟩ :=
    Ty.encodeIn_set path.sel ty₀ cv ob base (addr, ty) oenc hsel
  simp only [Ty.encodeIn_eq width _ ty noRef] at penc replace
  have : part = old := by
    simp only [State.get, State.cellAt_index lt, value] at get; rw [pget] at get; cases get; rfl
  subst this; rw [oldEnc] at penc; cases penc
  obtain ⟨new, nset, nenc⟩ := replace v _ newEnc
  have olen := Ty.encodeIn_length width _ ty₀ cv ob oenc
  refine
    ⟨_, set _ nset,
      inv.update
        ⟨by omega, fun m _ _ => rfl, fun x ne => ?_, rfl, rfl, rfl, rfl, fun c' hc' => ?_,
          pointsBelow_set (Borrow.NoAlias.encode_refFree width ty v _ newEnc)
            (pointsDown_iff.1 inv.refsDown _ cv value) nset⟩⟩
  · have := writeBytes_changed ne
    have : (pre₀ ++ (pre ++ mid ++ post) ++ post₀).length = ty₀.size width := split ▸ olen
    exact
      ⟨_, _, cell, rfl, rfl, by
        simp [Span.contains] at this ⊢; omega⟩
  · rw [cell] at hc'; cases hc'; refine ⟨pre₀ ++ (pre ++ mid' ++ post) ++ post₀, nenc, ?_⟩
    rw [show addr + pre.length = base + (pre₀ ++ pre).length by
        simp; omega]
    simpa using
      readBytes_writeBytes_inside (mem := fst.mem) (pre := pre₀ ++ pre) (old := mid) (post :=
        post ++ post₀) (by simpa [split] using oread) same

/-- Code that stores a value finishes as a term of its type that ends normally with it. -/
public theorem stored_finish (ready : StoreReady run scope alloc st fst₀ ty dest)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    Finish run scope alloc (some ty) dest fst₀ ⟨.normal v, st⟩ (.normal fst) := by
  obtain ⟨keeps, inv, holds⟩ := stored_fresh ready stored
  exact
    ⟨keeps, ⟨ty, rfl, unit⟩, inv, fun t cell ht hc => by
      cases ht; exact holds cell hc⟩

/-- Storing a value at a place's home sets the place in Core and keeps `Inv`: a place in memory
by `Inv.writePath`, and a slot or `Unit` variable by `Inv.update` of its cell. -/
public theorem stored_place (inv : Inv run scope alloc st fst₀)
    (destOk : PlaceDest run scope alloc fst₀ ty dest path)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  have place := destOk.home; have fits := destOk.fits; have noRef := destOk.noRef
  have below :
    ∀ m, m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope → m < alloc.nextSlot :=
    fun _ h => h.elim (fun h => (inv.allocated.slots _ h).1) (inv.allocated.hidden _)
  cases dest with
  | mem a o =>
    obtain ⟨⟨addr, home, at_⟩, -⟩ := place
    obtain ⟨bytes, enc, fresh⟩ := stored
    obtain ⟨-, old, get, ob, oenc, -⟩ := inv.pathValue home
    simp only [Ty.encodeIn_eq width _ ty noRef] at enc oenc
    have len := (Layout.roundTrip width _ _ _ enc).1
    obtain ⟨st', set, inv'⟩ :=
      inv.writePath home noRef get (pre := []) (post := []) (by simpa using oenc)
        (by simpa using enc) (by rw [len, (Layout.roundTrip width _ _ _ oenc).1])
    refine ⟨st', set, fresh.inv ?_⟩
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · rw [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil] at inv' ⊢; exact inv'
    · rw [at_ pos]; exact inv'
  | none =>
    obtain ⟨sel, c, hc, cPlace, cTy⟩ := place
    obtain ⟨old, lt, cell, value, set⟩ := cell_of_cellAt inv hc v
    obtain ⟨isUnit, rfl⟩ := by simpa only [Holds, cPlace] using inv.cells.2 _ c old cell value
    obtain rfl := unit (cTy ▸ isUnit)
    refine
      ⟨_,
        set _
          (by
            rw [sel]; rfl),
        inv.update
          ⟨by omega, fun m hm _ => stored.slots m (below m hm), fun a ne =>
            absurd (by rw [stored.mem]) ne, by rw [stored.mem], stored.dataAddr, stored.world,
            stored.cost, fun c' hc' => ?_, rfl⟩⟩
    rw [cell] at hc'; cases hc'; simp [Holds, cPlace, isUnit]
  | slot n =>
    obtain ⟨sel, c, hc, head, cTy, -⟩ := place
    obtain ⟨old, lt, cell, value, set⟩ := cell_of_cellAt inv hc v
    obtain ⟨w, fresh, holds⟩ := stored
    obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
      cases ty <;>
        first
        | exact ⟨_, rfl⟩
        | simp [destFits, Ty.isWord, Ty.holdsRef] at fits noRef
    have holdsOld := inv.cells.2 _ c old cell value
    have cPlace : c.place = .slot n := by
      cases hp : c.place <;>
        simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
          Option.some.injEq] at head
      · subst head; rfl
      · cases old <;> simp [Holds, hp, cTy] at holdsOld
        simp [destFits, Ty.isWord] at fits; omega
    refine
      ⟨_,
        set _
          (by
            rw [sel]; rfl),
        inv.update
          ⟨by omega, fun m hm other => by
            rw [fresh.slots m (below m hm)];
            simp [show m ≠ n from fun eq => other c cell (by simp [Cell.slots, cPlace, eq])],
            fun a ne => absurd (by rw [fresh.mem]) ne, by rw [fresh.mem], fresh.dataAddr,
            fresh.world, fresh.cost, fun c' hc' => by
            rw [cell] at hc'; cases hc'; obtain ⟨_, _, _⟩ := c; cases cTy; cases cPlace;
            exact holds, by
            obtain ⟨-, w', word, -⟩ := holds; cases v <;> simp [wordOf] at word; rfl⟩⟩
  | pair n =>
    cases ty <;> try simp [destFits, Ty.isWide, Ty.holdsRef] at fits noRef
    rename_i s
    obtain ⟨sel, c, hc, head, cTy, -⟩ := place
    obtain ⟨old, lt, cell, value, set⟩ := cell_of_cellAt inv hc v
    obtain ⟨w₁, w₂, fresh, holds⟩ := stored
    have holdsOld := inv.cells.2 _ c old cell value
    have cPlace : c.place = .pair n := by
      cases hp : c.place <;>
        simp only [Cell.slots, hp, List.head?_cons, List.head?_nil, reduceCtorEq,
          Option.some.injEq] at head
      · subst head; cases old <;> simp [Holds, hp, cTy, wordOf, Ty.admits] at holdsOld
        obtain ⟨⟨rfl, -⟩, _, ⟨hle, -⟩, -⟩ := holdsOld; omega
      · subst head; rfl
    refine
      ⟨_,
        set _
          (by
            rw [sel]; rfl),
        inv.update
          ⟨by omega, fun m hm other => by
            rw [fresh.slots m (below m hm)]
            have hne1 : m ≠ n := fun eq => other c cell (by simp [Cell.slots, cPlace, eq])
            have hne2 : m ≠ n + 1 := fun eq => other c cell (by simp [Cell.slots, cPlace, eq])
            simp [Frame.set_slots, hne1, hne2],
            fun a ne => absurd (by rw [fresh.mem]) ne, by rw [fresh.mem], fresh.dataAddr,
            fresh.world, fresh.cost, fun c' hc' => by
            rw [cell] at hc'; cases hc'; obtain ⟨_, _, _⟩ := c; cases cTy; cases cPlace;
            exact holds, by
            cases v <;> simp [Holds] at holds; rfl⟩⟩
  | wide _ _ => exact False.elim place

end Millipede.Lower.Sim

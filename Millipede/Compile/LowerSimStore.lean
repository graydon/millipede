module

public import Millipede.Compile.LowerSimReturn
public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimWindow
public import Millipede.Compile.BorrowSoundCall
public import Millipede.Compile.LowerSimScope

/-!
# Putting a value at a destination

Every term that computes a value ends with code that puts the value at its destination, and
`stored_finish` proves once that such code finishes as `Finish` asks, from what `Stored` says the
code leaves. A destination in fresh storage shares no slot or byte with a cell, so the cells keep
their values. A destination that is the home of a place changes one cell, and `Inv.update` shows
that `Inv` then holds of the Core state with that cell's new value, given what `CellWrite`
collects.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias

@[simp] theorem writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions := rfl

/-! ## Changing one cell -/

/-- What a change of the Flat state from `fst₀` to `fst` that writes the cell at index `i` with
the value `v` must keep. This is proof-only evidence. -/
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

/-- Two cells at different indices of a list whose slots are distinct share no slot. -/
theorem slots_apart {cells : List Cell} (nodup : (cells.flatMap Cell.slots).Nodup) {i j : Nat}
    (ne : i ≠ j) {c d : Cell} (hc : cells[i]? = some c) (hd : cells[j]? = some d) {n : Nat}
    (inC : n ∈ c.slots) : n ∉ d.slots := fun inD => by
  have pairwise := List.pairwise_iff_getElem.1 (List.pairwise_flatMap.1 nodup).2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hd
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
  have changed : ∀ a, fst.mem.bytes a ≠ fst₀.mem.bytes a →
      ∃ t, c.writable = true ∧ c.span width = some t ∧ t.contains a = true := fun a ne => by
    obtain ⟨c', t, hc', w, ht, ct⟩ := write.bytes a ne
    rw [hc] at hc'; cases hc'; exact ⟨t, w, ht, ct⟩
  refine
    { inv with
      cells := ⟨by simp [len], fun j d w hd hw => ?_⟩
      spans := by simpa only [SpansOk, Memory.readable, Memory.writable, write.regions] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, write.regions] using inv.hiddenBuf
      dataAddr := write.dataAddr.trans inv.dataAddr
      regions := write.regions.trans inv.regions
      untouched := fun a notFree notSpans => by
        by_cases same : fst.mem.bytes a = fst₀.mem.bytes a
        · rw [same]; exact inv.untouched a notFree notSpans
        obtain ⟨t, w, ht, ct⟩ := changed a same
        rcases ((inv.spans c (List.mem_of_getElem? hc) t ht).2.2 w).2 a ct with
          free | ⟨span, mem, ex, contains⟩
        · simp [free] at notFree
        · simp [notSpans span mem ex] at contains
      world := write.world.trans inv.world
      hidden := fun n h => by
        rw [write.slots n (.inr h) fun c' hc' inC => (inv.allocated.slots n
          (List.mem_flatMap.2 ⟨c', List.mem_of_getElem? hc', inC⟩)).2 h]
        exact inv.hidden n h
      refsDown := pointsDown_iff.2 fun j w hw => by
        rw [List.length_set]
        by_cases ne : j = i
        · subst ne; rw [List.getElem?_set_self write.index] at hw; cases hw; exact write.down
        · rw [List.getElem?_set_ne (Ne.symm ne)] at hw; exact pointsDown_iff.1 inv.refsDown j w hw }
  -- the written cell holds the new value, and every other cell its old one
  by_cases ne : j = i
  · subst ne; rw [List.getElem?_set_self write.index] at hw; cases hw; exact write.holds d hd
  rw [List.getElem?_set_ne (Ne.symm ne)] at hw
  refine ((inv.cells.2 j d w hd hw).congrMem (fst' := { fst₀ with mem := fst.mem }) rfl
    fun s hs a ha => Classical.byContradiction fun diff => ?_).congr (fun n inD => write.slots n
      (.inl (List.mem_flatMap.2 ⟨d, List.mem_of_getElem? hd, inD⟩))
      fun c' hc' => slots_apart inv.slots ne hd hc' inD) rfl
  obtain ⟨t, w', ht, ct⟩ := changed a diff
  have ex : t.exclusive = true := by
    unfold Cell.span at ht; split at ht <;> simp_all <;> cases ht <;> rfl
  have := inv.apart j i ne s t (by rw [hd]; exact hs) (by rw [hc]; exact ht) (by simp [ex])
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_true] at this ha ct
  omega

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

/-- What `stored_finish` needs of the state before the code that stores a value. This is
proof-only evidence. -/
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
    obtain ⟨_, fresh, -⟩ := stored
    exact ⟨fun m lt _ nd => by rw [fresh.slots m lt]; simp_all [destWrites],
      fun _ _ _ _ _ => by rw [fresh.mem]⟩
  | pair n =>
    obtain ⟨_, _, fresh, -⟩ := stored
    exact ⟨fun m lt _ nd => by rw [fresh.slots m lt]; simp_all [destWrites],
      fun _ _ _ _ _ => by rw [fresh.mem]⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    refine ⟨fun m lt _ _ => fresh.slots m lt, fun x _ _ _ notDest => ?_⟩
    -- a byte outside the destination keeps its value
    have outside := notDest ty _ rfl rfl
      ⟨effectiveAddr (fst₀.frame.slots a) o, ty.size width, true⟩ rfl
    refine Classical.byContradiction fun ne => ?_
    rw [fresh.mem] at ne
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
  cases dest <;> simp only [destReads, List.mem_singleton, List.not_mem_nil] at hn
  subst hn; exact (h.below n (by simp [destSlots])).1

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
  refine ⟨stored.keeps destOk.reads, ?_⟩
  cases dest with
  | none => exact ⟨stored.inv inv, by simp [destCell]⟩
  | slot n =>
    obtain ⟨w, fresh, holds⟩ := stored
    exact ⟨fresh.inv (inv.frame (fun m hm => by simp [notCell n (by simp [destSlots]) m hm])
      rfl rfl rfl), fun cell hc => by cases hc; exact holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, fresh, holds⟩ := stored
    exact ⟨fresh.inv (inv.frame (fun m hm => by simp [notCell n (by simp [destSlots]) m hm,
      notCell (n + 1) (by simp [destSlots]) m hm]) rfl rfl rfl),
      fun cell hc => by cases hc; exact holds⟩
  | mem a o =>
    obtain ⟨bytes, enc, fresh⟩ := stored
    have len := Ty.encodeIn_length width _ ty v bytes enc
    have top := Nat.le_trans inv.allocated.top fits
    have aKept := fresh.slots a (destOk.below a (by simp [destSlots])).1
    refine ⟨fresh.inv ?_, fun cell hc => ?_⟩
    · -- the bytes written are none, or bytes of the data block that no cell occupies
      by_cases pos : 0 < ty.size width
      · obtain ⟨lo, hi, apart⟩ := freeBytes ⟨ty, .mem _, true⟩ rfl ⟨_, ty.size width, true⟩ rfl pos
        exact inv.writeApart (fun c hc t ht => by rw [Span.disjoint_comm, len]; exact apart c hc t ht)
          (fun x _ _ => .inl (inv.runOk.block x (by simp at lo; omega) (by simp at hi; omega)))
      · exact inv.writeApart (fun c hc t ht => by
          simp [Span.disjoint, len, show ty.size width = 0 by omega]) (fun x _ _ => by omega)
    · simp only [destCell, aKept, Option.some.injEq] at hc
      subst hc
      exact ⟨bytes, enc, by rw [fresh.mem]; exact readBytes_writeBytes_self _ _ _⟩

/-! ## Storing at a place -/

/-- Setting the place at a path of a cell sets the cell at the path's index. -/
theorem State.set_of_cell {st : Core.State} {path : Path} {old new v : Val}
    (lt : path.root < st.cells.length) (cell : st.cells[st.cells.length - 1 - path.root]? = some old)
    (set : old.set path.sel v = some new) :
    st.set path v = some { st with cells := st.cells.set (st.cells.length - 1 - path.root) new } := by
  simp only [State.set, State.cellAt, lt, ↓reduceIte, cell, set]

/-- The cell at a place's root level is a cell of the store, with a value. -/
theorem cell_of_cellAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {c : Cell} (h : cellAt (cellsOf run scope) path.root = some c) :
    ∃ old, path.root < st.cells.length ∧
      (cellsOf run scope)[st.cells.length - 1 - path.root]? = some c ∧
      st.cells[st.cells.length - 1 - path.root]? = some old := by
  obtain ⟨lt, cell⟩ := cellAt_index h
  rw [← inv.cells.1] at lt cell
  exact ⟨_, lt, cell, List.getElem?_eq_getElem (by omega)⟩

/-- Storing a value at a place that is a whole variable in a slot, or of `Unit`, sets the
variable in Core and keeps `Inv`. -/
theorem stored_place_word {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {v : Val}
    {path : Path} (ready : StoreReady run scope alloc st fst₀ ty dest (.place path))
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest)
    (unit : ty = .unit → v = .unit) (notMem : ∀ a o, dest ≠ .mem a o) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨inv, destOk, -⟩ := ready
  have place := destOk.place path rfl
  have fits := destOk.fits
  have noRef := destOk.noRef path rfl
  -- the slots a cell or the hidden pointer occupies were allocated before
  have below : ∀ m, (m ∈ (cellsOf run scope).flatMap Cell.slots ∨ m ∈ hiddenSlots scope) →
      m < alloc.nextSlot := fun m hm => hm.elim (fun hm => (inv.allocated.slots m hm).1)
        (inv.allocated.hidden m)
  cases dest with
  | mem a o => exact absurd rfl (notMem a o)
  | none =>
    obtain ⟨sel, c, hc, cPlace, cTy⟩ := place
    obtain ⟨old, lt, cell, value⟩ := cell_of_cellAt inv hc
    have holdsOld := inv.cells.2 _ c old cell value
    simp only [Holds, cPlace] at holdsOld
    obtain ⟨isUnit, rfl⟩ := holdsOld
    obtain rfl := unit (cTy ▸ isUnit)
    refine ⟨_, State.set_of_cell lt value (by rw [sel]; rfl), inv.update ⟨by omega,
      fun m hm _ => stored.slots m (below m hm), fun a ne => absurd (by rw [stored.mem]) ne,
      by rw [stored.mem], stored.dataAddr, stored.world, fun c' hc' => ?_, rfl⟩⟩
    rw [cell] at hc'; cases hc'
    simp [Holds, cPlace, isUnit]
  | slot n =>
    obtain ⟨sel, c, hc, head, cTy, -⟩ := place
    obtain ⟨old, lt, cell, value⟩ := cell_of_cellAt inv hc
    obtain ⟨w, fresh, holds⟩ := stored
    -- the place's type is a scalar, since it is a word and holds no reference
    obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
      cases ty <;> simp_all [destFits, Ty.isWord, Ty.holdsRef]
    have holdsOld := inv.cells.2 _ c old cell value
    -- the cell lives in slot `n`
    have cPlace : c.place = .slot n := by
      unfold Cell.slots at head; unfold Holds at holdsOld; split at head <;> simp_all
    refine ⟨_, State.set_of_cell lt value (by rw [sel]; rfl), inv.update ⟨by omega,
      fun m hm other => ?_, fun a ne => absurd (by rw [fresh.mem]) ne, by rw [fresh.mem],
      fresh.dataAddr, fresh.world, fun c' hc' => ?_, ?_⟩⟩
    · have ne : m ≠ n := fun eq => other c cell (by simp [Cell.slots, cPlace, eq])
      rw [fresh.slots m (below m hm)]; simp [ne]
    · rw [cell] at hc'; cases hc'
      obtain ⟨cty, cplace, cw⟩ := c
      simp only at cTy cPlace; subst cTy cPlace
      exact holds
    · obtain ⟨-, w', word, -⟩ := holds
      cases v <;> simp [wordOf] at word; rfl
  | pair n =>
    -- a slice holds a reference, so no place of one is a destination
    cases ty <;> simp_all [destFits, Ty.holdsRef]

/-- Writing bytes over a part of a run of bytes in memory replaces that part of the run. -/
theorem readBytes_writeBytes_inside {mem : Memory} {base : Nat} {pre old post new : List UInt8}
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

/-- Replacing a part of a value with a value that holds no reference keeps every reference the
value holds below a level. -/
theorem pointsBelow_set {lvl : Nat} {new : Val} (hnew : pointsBelow 0 new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val}, pointsBelow lvl cell = true →
      cell.set sel new = some c → pointsBelow lvl c = true
  | _, [], _, _, h => by cases h; exact pointsBelow_mono (Nat.zero_le _) _ hnew
  | .agg elems, k :: rest, c, hc, h => by
    simp only [Val.set] at h
    split at h
    · next elem helem =>
      split at h
      · next elem' hset =>
        cases h
        have all := allPointBelow_iff.1 hc
        refine allPointBelow_iff.2 fun v hv => ?_
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · exact all v hv
        · exact pointsBelow_set hnew (all elem (List.mem_of_getElem? helem)) hset
      · cases h
    · cases h
  | .unit, _ :: _, _, _, h | .scalar .., _ :: _, _, _, h | .enum .., _ :: _, _, _, h
  | .ref _, _ :: _, _, _, h | .slice .., _ :: _, _, _, h => by simp [Val.set] at h

/-- Storing a value at a place in memory sets the place in Core and keeps `Inv`: the bytes
written are the part of the root cell's bytes that the place's value has, by `Ty.encodeIn_set`,
and the cell may be written. -/
theorem stored_place_mem {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {v : Val} {a o : Nat}
    {path : Path} (ready : StoreReady run scope alloc st fst₀ ty (.mem a o) (.place path))
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst (.mem a o)) :
    ∃ st', st.set path v = some st' ∧ Inv run scope alloc st' fst := by
  obtain ⟨inv, destOk, -⟩ := ready
  have noRef := destOk.noRef path rfl
  obtain ⟨home, -⟩ := destOk.place path rfl
  obtain ⟨bytes, enc, fresh⟩ := stored
  -- the place lies in the bytes of its root cell, which may be written
  unfold homeIn pathHome at home
  split at home
  · next ty₀ base writable hcell =>
    obtain ⟨found, hsel, hfound⟩ := Option.map_eq_some_iff.1 home
    obtain ⟨faddr, fty, rfl⟩ := PathHome.mk.inj hfound
    obtain ⟨old, lt, cell, value⟩ := cell_of_cellAt inv hcell
    obtain ⟨ob, oenc, oread⟩ := inv.cells.2 _ _ old cell value
    obtain ⟨part, pb, pre, post, -, penc, split, paddr, replace⟩ :=
      Ty.encodeIn_set path.sel ty₀ old ob base found oenc hsel
    rw [fty] at penc replace
    obtain ⟨new, nset, nenc⟩ := replace v bytes enc
    have same : bytes.length = pb.length := by
      rw [Ty.encodeIn_length width _ ty v bytes enc, Ty.encodeIn_length width _ ty part pb penc]
    have olen := Ty.encodeIn_length width _ ty₀ old ob oenc
    have vFree : pointsBelow 0 v = true := Borrow.NoAlias.encode_refFree width ty v bytes
      (by rwa [Ty.encodeIn_eq width _ ty noRef] at enc)
    refine ⟨_, State.set_of_cell lt value nset, inv.update ⟨by omega,
      fun m hm _ => fresh.slots m (hm.elim (fun hm => (inv.allocated.slots m hm).1)
        (inv.allocated.hidden m)), fun x ne => ?_, by rw [fresh.mem]; rfl, fresh.dataAddr,
      fresh.world, fun c' hc' => ?_,
      pointsBelow_set vFree (pointsDown_iff.1 inv.refsDown _ old value) nset⟩⟩
    · -- a byte that changes lies in the place, inside the root cell
      rw [fresh.mem] at ne
      have := writeBytes_changed ne
      refine ⟨_, _, cell, rfl, rfl, ?_⟩
      have : (pre ++ pb ++ post).length = ty₀.size width := by rw [← split, olen]
      simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at this ⊢
      omega
    · rw [cell] at hc'; cases hc'
      refine ⟨pre ++ bytes ++ post, nenc, ?_⟩
      rw [fresh.mem, ← faddr, ← paddr]
      exact readBytes_writeBytes_inside (by rw [← split]; exact oread) same
  · simp at home

/-- Code that stores a value at a destination finishes as a term of the value's type that ends
normally with it. -/
theorem stored_finish {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {target : Target}
    {v : Val} (ready : StoreReady run scope alloc st fst₀ ty dest target)
    (stored : Stored (homeIn run scope) alloc ty v fst₀ fst dest) (unit : ty = .unit → v = .unit) :
    Finish run scope alloc (some ty) dest target fst₀ ⟨.normal v, st⟩ (.normal fst) := by
  refine ⟨stored.keeps ready.dest.reads, ⟨ty, rfl, unit⟩, ?_⟩
  cases target with
  | fresh =>
    obtain ⟨-, inv, holds⟩ := stored_fresh ready stored
    exact ⟨inv, fun t cell ht hc => by cases ht; exact holds cell hc⟩
  | place path =>
    cases dest with
    | mem a o => exact stored_place_mem ready stored
    | _ => exact stored_place_word ready stored unit (by simp)

end Millipede.Lower.Sim

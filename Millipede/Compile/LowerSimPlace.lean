module

public import Millipede.Compile.LowerSimBuild
import Millipede.Core.SemSteps

/-!
# Resolving a place in the simulation of lower

`resolvePlace` computes where a place lives before a term reads, borrows, slices or writes it,
and `resolvePlace_found` shows once what its code leaves: a whole variable's cell for a place
that is a variable kept in slots or nowhere, and otherwise the address of the home that
`homeIn` gives the path `Place.resolve` finds, held in a slot plus an offset, through fields,
indices into arrays and slices with their bounds, and dereferences. The slot is a temporary or
a reference variable's, which no code writes. A place the checker lets the code write is in a
cell that may be written.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Local unpacking helpers -/

/-- Monotonicity of `resolvePlace` with implicit parameters. -/
private theorem grows_resolve {scope : Scope} {p : Core.Place} {a mid : Alloc} {r : Resolved}
    (h : resolvePlace scope p a = .ok (r, mid)) : Alloc.Grows a mid :=
  grows_resolvePlace scope p a r mid h

/-- Monotonicity of `atomOperand` with implicit parameters. -/
private theorem grows_atomOp {scope : Scope} {atom : Atom} {a mid : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : atomOperand scope atom a = .ok (res, mid)) :
    Alloc.Grows a mid :=
  grows_atomOperand scope atom a res mid h

/-- The root cell of a path's home matches its writability. -/
private theorem homeIn_rootCell {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (hh : homeIn run scope path = some home) :
    ∃ cell, cellAt (cellsOf run scope) path.root = some cell ∧ cell.writable = home.writable := by
  obtain ⟨_, _, hCell⟩ := homeIn_cell hh
  exact ⟨_, hCell.1, rfl⟩

/-- Simulation state shared across local place-resolution lemmas. This is data. -/
private structure SimState (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current slot allocator -/
  alloc : Alloc
  /-- Core evaluation state -/
  st : State
  /-- Flat machine state -/
  fst : Flat.State width.bits

/-- Target cell and value for a root-cell lookup. This is data. -/
private structure RootLookup where
  /-- root cell index from top of stack -/
  root : Nat
  /-- cell at `root` -/
  cell : Cell
  /-- Core value at `⟨root, []⟩` -/
  val : Val

/-! ## Whole cells -/

/-- A whole cell holds the value at its path. -/
private theorem Inv.rootHolds {width : Width} {sim : SimState width} {look : RootLookup}
    (inv : Inv sim.run sim.scope sim.alloc sim.st sim.fst)
    (hCell : cellAt (cellsOf sim.run sim.scope) look.root = some look.cell)
    (hGet : sim.st.get ⟨look.root, []⟩ = some look.val) :
    Holds width (homeIn sim.run sim.scope) sim.fst look.cell look.val := by
  obtain ⟨lt, idx⟩ := cellAt_index hCell
  rw [← inv.cells.1] at idx lt
  refine inv.cells.2 _ _ _ idx ?_
  simp only [State.get, State.cellAt_index lt] at hGet
  cases e : sim.st.cells[sim.st.cells.length - 1 - look.root]? <;>
    simp only [e, Val.get, reduceCtorEq] at hGet
  exact hGet

/-! ## Where a resolved place is -/

/-- The slots a location uses. -/
@[expose]
public def locSlots : Loc → List Nat
  | .none => []
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]

/-- The place of a cell that a location names, for a location that is a whole cell. -/
@[expose]
public def cellPlaceOf : Loc → Option Place
  | .none => some .none
  | .slot n => some (.slot n)
  | .pair n => some (.pair n)
  | .mem _ _ => none

/-- Where the place at a path, of type `ty`, lives in `fst` when `resolvePlace` gave the
location: a whole cell kept in slots or nowhere, or bytes in memory at the path's home, whose
address is the slot's word plus the offset, without wrapping when the place has bytes. The slot
of an address is a temporary or a reference's. This is proof-only evidence. -/
@[expose]
public def LocAt {width : Width} (run : Run width) (scope : Scope) (fst : Flat.State width.bits)
    (ty : Ty) (path : Path) : Loc → Prop
  | .mem a o =>
    ∃ home,
      homeIn run scope path = some home ∧
        home.ty = ty ∧
        (0 < ty.size width → (fst.frame.slots a).toNat + o = home.addr) ∧
        fst.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits home.addr ∧
        ∀ c ∈ cellsOf run scope, a ∈ c.slots → c.isRef = true
  | loc =>
    path.sel = [] ∧
      ∃ c,
        cellAt (cellsOf run scope) path.root = some c ∧ cellPlaceOf loc = some c.place ∧ c.ty = ty

/-- The cell at a path's root may be written. -/
@[expose]
public def RootWritable {width : Width} (run : Run width) (scope : Scope) (path : Path) : Prop :=
  ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.writable = true

/-- What the code that resolves a place leaves, from `fst` to `fst'`: it changes only
temporaries, and the place lives where the location says, in slots allocated before `mid`.
Proof-only evidence. -/
public structure PlaceFound {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (r : Resolved) (fst fst' : Flat.State width.bits) (path : Path) : Prop where
  /-- the code runs -/
  reach : Reaches run.flat r.code fst fst'
  /-- it changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the place lives where the location says -/
  at_ : LocAt run scope fst' r.ty path r.loc
  /-- the location's slots were allocated before `mid` and are not the hidden pointer's -/
  below : ∀ n ∈ locSlots r.loc, n < mid.nextSlot ∧ n ∉ hiddenSlots scope

/-! ## Named unpackers for compound invariants -/

/-- Machine state and target place parameters for `LocAt` unpackers. This is data. -/
private structure LocTarget (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- Flat machine state -/
  fst : Flat.State width.bits
  /-- type of the place -/
  ty : Ty
  /-- resolved Core path -/
  path : Path

/-- Unpacked memory-location evidence from `LocAt ... (.mem addr off)`. Proof-only evidence. -/
private structure MemLocInfo {width : Width} (tgt : LocTarget width) (addr off : Nat)
    (home : PathHome) : Prop where
  /-- path maps to `home` -/
  homeEq : homeIn tgt.run tgt.scope tgt.path = some home
  /-- home type matches `tgt.ty` -/
  tyEq : home.ty = tgt.ty
  /-- slot value plus offset equals `home.addr` without wrapping when non-empty -/
  addrEq : 0 < tgt.ty.size width → (tgt.fst.frame.slots addr).toNat + off = home.addr
  /-- wrapping word sum equals `home.addr` -/
  wordEq :
    tgt.fst.frame.slots addr + BitVec.ofNat width.bits off = BitVec.ofNat width.bits home.addr
  /-- any cell owning `addr` holds a reference -/
  refOnly : ∀ c ∈ cellsOf tgt.run tgt.scope, addr ∈ c.slots → c.isRef = true

/-- Unpacks `LocAt ... (.mem addr off)` into `MemLocInfo`. -/
private theorem MemLocInfo.of_locAt {width : Width} {tgt : LocTarget width} {addr off : Nat}
    (h : LocAt tgt.run tgt.scope tgt.fst tgt.ty tgt.path (.mem addr off)) :
    ∃ home, MemLocInfo tgt addr off home := by
  obtain ⟨home, hRaw⟩ := h
  refine ⟨home, ?_⟩
  revert hRaw
  simpa only [and_imp] using @MemLocInfo.mk width tgt addr off home

/-- Unpacked whole-cell evidence from `LocAt` on a non-memory location. Proof-only evidence. -/
private structure CellLocInfo {width : Width} (tgt : LocTarget width) (loc : Loc) (cell : Cell) :
    Prop where
  /-- path has no field or index selectors -/
  selEmpty : tgt.path.sel = []
  /-- root cell lookup gives `cell` -/
  cellEq : cellAt (cellsOf tgt.run tgt.scope) tgt.path.root = some cell
  /-- location matches `cell.place` -/
  placeEq : cellPlaceOf loc = some cell.place
  /-- cell type matches `tgt.ty` -/
  tyEq : cell.ty = tgt.ty

/-- Unpacks `LocAt` on a slot, pair, or none location into `CellLocInfo`. -/
private theorem CellLocInfo.of_locAt {width : Width} {tgt : LocTarget width} {loc : Loc}
    (hNotMem : ∀ a o, loc ≠ .mem a o) (h : LocAt tgt.run tgt.scope tgt.fst tgt.ty tgt.path loc) :
    ∃ cell, CellLocInfo tgt loc cell := by
  cases loc with
  | mem a o => exact (hNotMem a o rfl).elim
  | none
  | slot _
  | pair _ =>
    obtain ⟨selEmpty, cell, hRaw⟩ := h
    exact ⟨cell, selEmpty, hRaw.1, hRaw.2.1, hRaw.2.2⟩

/-- Data returned when unpacking `Inv.pathValue`. -/
private structure PathValData where
  /-- Core value stored at the path -/
  val : Val
  /-- encoded bytes in memory -/
  bytes : List UInt8

/-- Unpacked `Inv.pathValue` witness with named fields. Proof-only evidence. -/
private structure PathValInfo {width : Width} (run : Run width) (scope : Scope) (st : State)
    (fst : Flat.State width.bits) (path : Path) (home : PathHome) (d : PathValData) : Prop where
  /-- home address range fits in machine address space -/
  fits : home.addr + home.ty.size width ≤ 2 ^ width.bits
  /-- Core state yields `d.val` at `path` -/
  getEq : st.get path = some d.val
  /-- `d.val` encodes to `d.bytes` -/
  enc : Ty.encodeIn width (homeIn run scope) home.ty d.val = some d.bytes
  /-- Flat memory holds `d.bytes` at `home.addr` -/
  read : fst.mem.readBytes home.addr d.bytes.length = d.bytes

/-- Unpacks `Inv.pathValue` into `PathValData` and `PathValInfo`. -/
private theorem PathValInfo.of_home {width : Width} {sim : SimState width} {path : Path}
    {home : PathHome} (inv : Inv sim.run sim.scope sim.alloc sim.st sim.fst)
    (hHome : homeIn sim.run sim.scope path = some home) :
    ∃ d, PathValInfo sim.run sim.scope sim.st sim.fst path home d := by
  have hPv := inv.pathValue hHome
  obtain ⟨val, hVal⟩ := hPv.2
  obtain ⟨bytes, hBytes⟩ := hVal.2
  exact ⟨⟨val, bytes⟩, hPv.1, hVal.1, hBytes.1, hBytes.2⟩

/-- Data returned when unpacking `homeIn_within`. -/
private structure HomeSpanData where
  /-- index of the owning root cell -/
  cellIdx : Nat
  /-- type of the owning root cell -/
  rootTy : Ty
  /-- base memory address of the root cell -/
  base : Nat

/-- Unpacked `homeIn_within` bounds. Proof-only evidence. -/
private structure HomeSpanInfo {width : Width} (run : Run width) (scope : Scope) (home : PathHome)
    (d : HomeSpanData) : Prop where
  /-- root cell lives in `cellsOf run scope` at `d.cellIdx` -/
  cellEq : (cellsOf run scope)[d.cellIdx]? = some ⟨d.rootTy, .mem d.base, home.writable⟩
  /-- home starts at or past `d.base` -/
  lo : d.base ≤ home.addr
  /-- home ends within the root cell -/
  hi : home.addr + home.ty.size width ≤ d.base + d.rootTy.size width

/-- Unpacks `homeIn_within` into `HomeSpanData` and `HomeSpanInfo`. -/
private theorem HomeSpanInfo.of_home {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ d, HomeSpanInfo run scope home d := by
  obtain ⟨cellIdx, hCell⟩ := homeIn_within h
  obtain ⟨rootTy, base, hRaw⟩ := hCell
  refine ⟨⟨cellIdx, rootTy, base⟩, ?_⟩
  revert hRaw
  simpa only [and_imp] using @HomeSpanInfo.mk width run scope home ⟨cellIdx, rootTy, base⟩

/-- Parameters for unpacking `SliceHolds`. This is data. -/
private structure SliceTarget (width : Width) where
  /-- path-to-home map -/
  homeOf : Path → Option PathHome
  /-- Flat machine state -/
  fst : Flat.State width.bits
  /-- pointer slot of the slice pair -/
  ptrSlot : Nat
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty
  /-- underlying array path -/
  array : Path
  /-- start element index -/
  start : Nat
  /-- slice length -/
  len : Nat

/-- Data returned when unpacking `SliceHolds`. -/
private structure SliceHoldsData where
  /-- home of the underlying array -/
  home : PathHome
  /-- length of the underlying array -/
  count : Nat

/-- Unpacked `SliceHolds` fields. Proof-only evidence. -/
private structure SliceHoldsInfo {width : Width} (tgt : SliceTarget width) (d : SliceHoldsData) :
    Prop where
  /-- array path maps to `d.home` -/
  homeEq : tgt.homeOf tgt.array = some d.home
  /-- home has array type `.arr tgt.elem d.count` -/
  tyEq : d.home.ty = .arr tgt.elem d.count
  /-- slice bounds stay within the array -/
  inside : tgt.start + tgt.len ≤ d.count
  /-- array is writable when the slice is exclusive -/
  writable : (!tgt.exclusive || d.home.writable) = true
  /-- slice length fits in a machine word -/
  lenLt : tgt.len < 2 ^ width.bits
  /-- pointer slot holds the first element's address -/
  ptrVal :
    tgt.fst.frame.slots tgt.ptrSlot =
      BitVec.ofNat width.bits (d.home.addr + tgt.start * tgt.elem.size width)
  /-- length slot holds `tgt.len` -/
  lenVal : tgt.fst.frame.slots (tgt.ptrSlot + 1) = BitVec.ofNat width.bits tgt.len

/-- Unpacks `SliceHolds` into `SliceHoldsData` and `SliceHoldsInfo`. -/
private theorem SliceHoldsInfo.of_holds {width : Width} {tgt : SliceTarget width}
    (h :
      SliceHolds width tgt.homeOf tgt.fst tgt.ptrSlot tgt.exclusive tgt.elem tgt.array tgt.start
        tgt.len) :
    ∃ d, SliceHoldsInfo tgt d := by
  obtain ⟨home, count, hRaw⟩ := h
  refine ⟨⟨home, count⟩, ?_⟩
  revert hRaw
  simpa only [and_imp] using @SliceHoldsInfo.mk width tgt ⟨home, count⟩

/-! ## Facts the cases share -/

/-- A slot at or above the first free slot is no cell's and not the hidden pointer's. -/
private theorem allocated_temp {width : Width} {sim : SimState width} {t : Nat}
    (h : Allocated sim.run sim.scope sim.alloc) (ge : sim.alloc.nextSlot ≤ t) :
    (∀ c ∈ cellsOf sim.run sim.scope, t ∉ c.slots) ∧ t ∉ hiddenSlots sim.scope :=
  ⟨fun c hc ht => by
    have := (h.slots t (List.mem_flatMap.2 ⟨c, hc, ht⟩)).1
    omega, fun ht => by
    have := h.hidden t ht
    omega⟩

/-- Target parameters for `Inv.derefAt`. This is data. -/
private structure DerefTarget (width : Width) where
  /-- simulation state -/
  sim : SimState width
  /-- target path -/
  path : Path
  /-- memory home of `path` -/
  home : PathHome
  /-- slot holding `home.addr` -/
  slot : Nat

/-- The place a reference's word names lives in memory at that word, read from a slot. -/
private theorem Inv.derefAt {width : Width} {t : DerefTarget width}
    (inv : Inv t.sim.run t.sim.scope t.sim.alloc t.sim.st t.sim.fst)
    (hHome : homeIn t.sim.run t.sim.scope t.path = some t.home)
    (hSlot : t.sim.fst.frame.slots t.slot = BitVec.ofNat width.bits t.home.addr)
    (hRef : ∀ c ∈ cellsOf t.sim.run t.sim.scope, t.slot ∈ c.slots → c.isRef = true) :
    LocAt t.sim.run t.sim.scope t.sim.fst t.home.ty t.path (.mem t.slot 0) := by
  have hWord :
    t.sim.fst.frame.slots t.slot + BitVec.ofNat width.bits 0 =
      BitVec.ofNat width.bits t.home.addr := by
    rw [hSlot]
    simp
  refine ⟨t.home, hHome, rfl, fun pos => ?_, hWord, hRef⟩
  have hFits := (inv.pathValue hHome).1
  rw [hSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_zero]

/-- A path's home is readable. -/
-- readability-allow: binders (public LowerSimPlace API called by LowerCtExpr, LowerSimMatch)
public theorem Inv.homeReadable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    fst.mem.readable home.addr (home.ty.size width) = true := by
  obtain ⟨span, hSpan⟩ := HomeSpanInfo.of_home h
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? hSpan.cellEq) _ rfl
  dsimp only at readable
  have hLo := hSpan.lo
  have hHi := hSpan.hi
  simpa [Nat.add_sub_cancel' hLo] using
    readable_within readable (start := home.addr - span.base) (len := home.ty.size width) (by omega)

/-- Target for `Inv.refSlot`. This is data. -/
private structure RefSlotTarget (width : Width) where
  /-- simulation state -/
  sim : SimState width
  /-- root cell index -/
  root : Nat
  /-- reference slot -/
  slot : Nat
  /-- cell holding the reference -/
  cell : Cell

/-- A slot of a cell that holds a reference is no other cell's, so no code writes it. -/
private theorem Inv.refSlot {width : Width} {r : RefSlotTarget width}
    (inv : Inv r.sim.run r.sim.scope r.sim.alloc r.sim.st r.sim.fst)
    (hCell : cellAt (cellsOf r.sim.run r.sim.scope) r.root = some r.cell)
    (hRef : r.slot ∈ r.cell.slots ∧ r.cell.isRef = true) :
    ∀ d ∈ cellsOf r.sim.run r.sim.scope, r.slot ∈ d.slots → d.isRef = true := by
  intro d hd inD
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  have hi := (cellAt_index hCell).2
  by_cases same : (cellsOf r.sim.run r.sim.scope).length - 1 - r.root = j
  · rw [same, hj] at hi
    cases hi
    exact hRef.2
  · exact absurd inD (slots_apart inv.slots ⟨same, hi, hj⟩ hRef.1)

/-- Inputs for `indexAddr_reaches`. This is data. -/
private structure IndexAddrCtx (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- base address operand -/
  base : Flat.Operand
  /-- element index operand -/
  index : Flat.Operand
  /-- element byte size -/
  elemSize : Nat
  /-- allocator before `indexAddr` -/
  alloc : Alloc
  /-- allocator after `indexAddr` -/
  after : Alloc
  /-- lowered address-computation code -/
  code : Flat.Stmt
  /-- destination slot -/
  destSlot : Nat
  /-- initial Flat state -/
  fst : Flat.State w

/-- Post-state of `indexAddr_reaches`. Proof-only evidence. -/
private structure IndexAddrOut {w : Nat} (c : IndexAddrCtx w) (fst' : Flat.State w) : Prop where
  /-- destination slot is freshly allocated -/
  ge : c.alloc.nextSlot ≤ c.destSlot
  /-- destination slot is below `c.after.nextSlot` -/
  lt : c.destSlot < c.after.nextSlot
  /-- lowered code reaches `fst'` -/
  reach : Reaches c.ctx c.code c.fst fst'
  /-- only temporaries above `c.alloc` change -/
  fresh : OnlyFresh c.alloc c.fst fst'
  /-- destination slot holds `base + index * elemSize` -/
  slotVal :
    fst'.frame.slots c.destSlot =
      c.base.eval c.fst.frame + c.index.eval c.fst.frame * BitVec.ofNat w c.elemSize

/-- `indexAddr` puts into a fresh slot the base plus the index times the element size, and
changes only temporaries. -/
private theorem indexAddr_reaches {w : Nat} {c : IndexAddrCtx w}
    (lowered : indexAddr c.base c.index c.elemSize c.alloc = .ok ((c.code, c.destSlot), c.after))
    (reads : ∀ k, (c.base = .slot k ∨ c.index = .slot k) → k < c.alloc.nextSlot) :
    ∃ fst', IndexAddrOut c fst' := by
  have hUnfold := lowered
  simp only [indexAddr] at hUnfold
  obtain ⟨r1, step1⟩ := BindStep.of_bind hUnfold
  obtain ⟨hSlot1, hMid1⟩ := freshSlot_ok.1 step1.first
  have rest := step1.next
  split at rest
  · rename_i hOne
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    obtain ⟨hCode, hDst⟩ := Prod.mk.inj hPair
    have hSlotEq : c.destSlot = c.alloc.nextSlot := by rw [← hDst, hSlot1]
    have hAfterEq : c.after = { c.alloc with nextSlot := c.alloc.nextSlot + 1 } := by
      rw [← hAfter, hMid1]
    have hLt : c.destSlot < c.after.nextSlot := by
      rw [hAfterEq]
      simp [hSlotEq]
    refine
      ⟨{ c.fst with
          frame :=
            c.fst.frame.set c.alloc.nextSlot
              (Flat.BinOp.add.eval (c.base.eval c.fst.frame) (c.index.eval c.fst.frame)) },
        by omega, hLt, ?_, OnlyFresh.set (Nat.le_refl _) _, ?_⟩
    · rw [← hCode, hSlot1]
      exact Reaches.bin c.fst c.alloc.nextSlot .add c.base c.index
    · simp only [hSlotEq, hOne, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval]
      simp
  · obtain ⟨r2, step2⟩ := BindStep.of_bind rest
    obtain ⟨hSlot2, hMid2⟩ := freshSlot_ok.1 step2.first
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 step2.next
    obtain ⟨hCode, hDst⟩ := Prod.mk.inj hPair
    have hSlotEq : c.destSlot = c.alloc.nextSlot := by rw [← hDst, hSlot1]
    have hSlot2Eq : r2.val = c.alloc.nextSlot + 1 := by rw [hSlot2, hMid1]
    have hAfterEq : c.after = { c.alloc with nextSlot := c.alloc.nextSlot + 1 + 1 } := by
      rw [← hAfter, hMid2, hMid1]
    have hLt : c.destSlot < c.after.nextSlot := by
      rw [hAfterEq]
      simp only [hSlotEq]
      omega
    let f₁ :=
      c.fst.frame.set (c.alloc.nextSlot + 1)
        (Flat.BinOp.mul.eval (c.index.eval c.fst.frame) (BitVec.ofNat w c.elemSize))
    have hBaseSame : c.base.eval f₁ = c.base.eval c.fst.frame :=
      (OnlyFresh.set (alloc := c.alloc) (fst := c.fst) (Nat.le_succ _)
            (Flat.BinOp.mul.eval (c.index.eval c.fst.frame) (BitVec.ofNat w c.elemSize))).operand
        (fun k h => reads k (.inl h))
    refine
      ⟨{ c.fst with
          frame :=
            f₁.set c.alloc.nextSlot
              (Flat.BinOp.add.eval (c.base.eval f₁) (f₁.slots (c.alloc.nextSlot + 1))) },
        by omega, hLt, ?_,
        (OnlyFresh.set (Nat.le_succ _) _).trans (OnlyFresh.set (Nat.le_refl _) _), ?_⟩
    · rw [← hCode, hSlot1, hSlot2Eq]
      exact
        Reaches.seqs_cons (ss := [_])
          (Reaches.bin c.fst (c.alloc.nextSlot + 1) .mul c.index (.imm c.elemSize))
          (Reaches.bin _ c.alloc.nextSlot .add c.base (.slot (c.alloc.nextSlot + 1)))
    · simp only [hSlotEq, Frame.set_slots, ↓reduceIte, hBaseSame]
      simp only [f₁, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval]

/-- Context for advancing a memory `LocAt` across one selector step. This is data. -/
private structure StepLocCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- Flat machine state -/
  fst : Flat.State width.bits
  /-- parent type -/
  parentTy : Ty
  /-- selected child type -/
  subTy : Ty
  /-- parent path -/
  path : Path
  /-- selector index -/
  idx : Nat
  /-- byte offset added by `idx` -/
  delta : Nat
  /-- base address slot -/
  addrSlot : Nat
  /-- current offset from `addrSlot` -/
  off : Nat

/-- Advances a memory `LocAt` across a single selector step of fixed offset `delta`. -/
private theorem LocAt.step {width : Width} {s : StepLocCtx width}
    (at_ : LocAt s.run s.scope s.fst s.parentTy s.path (.mem s.addrSlot s.off))
    (sel : ∀ addr, selAddr width s.parentTy addr [s.idx] = some (addr + s.delta, s.subTy)) :
    LocAt s.run s.scope s.fst s.subTy { s.path with sel := s.path.sel ++ [s.idx] }
      (.mem s.addrSlot (s.off + s.delta)) := by
  obtain ⟨home, info⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨s.run, s.scope, s.fst, s.parentTy, s.path⟩) at_
  have hSel := sel home.addr
  have hTyEq := info.tyEq
  have within :=
    selAddr_within width [s.idx] s.parentTy home.addr (home.addr + s.delta) s.subTy hSel
  have hHomeSnoc :
    homeIn s.run s.scope { s.path with sel := s.path.sel ++ [s.idx] } =
      some ⟨home.addr + s.delta, s.subTy, home.writable⟩ := by
    simp [homeIn_snoc info.homeEq, hTyEq, hSel]
  refine
    ⟨⟨home.addr + s.delta, s.subTy, home.writable⟩, hHomeSnoc, rfl, fun pos => ?_, ?_, info.refOnly⟩
  · have hParentPos : 0 < s.parentTy.size width := by omega
    rw [← Nat.add_assoc, info.addrEq hParentPos]
  · rw [BitVec.ofNat_add home.addr s.delta, ← info.wordEq, BitVec.ofNat_add]
    ac_rfl

/-- Unpacks an `if c then throw msg else pure x = .ok r` guard. -/
private theorem ite_throw_ok {α : Type} {c : Prop} [Decidable c] {msg : String} {x r : α}
    (h : (if c then (throw msg : Except String α) else pure x) = .ok r) : ¬c ∧ r = x := by
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at h
  exact ⟨‹_›, h.symm⟩

/-- Inputs for `atomOperand_usize`. This is data. -/
private structure AtomUsizeCtx (width : Width) where
  /-- simulation state before the atom -/
  sim : SimState width
  /-- `usize` atom -/
  atom : Atom
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered atom code -/
  code : Flat.Stmt
  /-- lowered atom operand -/
  op : Flat.Operand
  /-- evaluated `usize` value -/
  val : Nat

/-- Post-state of `atomOperand_usize`. Proof-only evidence. -/
private structure AtomUsizeOut {width : Width} (run : Run width) (alloc : Alloc) (code : Flat.Stmt)
    (op : Flat.Operand) (fst fst' : Flat.State width.bits) (val : Nat) : Prop where
  /-- atom code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` change -/
  fresh : OnlyFresh alloc fst fst'
  /-- operand evaluates to `val` -/
  evalEq : op.eval fst'.frame = BitVec.ofNat width.bits val

/-- Evaluates a `usize` atom operand into `AtomUsizeOut`. -/
private theorem atomOperand_usize {width : Width} {c : AtomUsizeCtx width}
    (inv : Inv c.sim.run c.sim.scope c.sim.alloc c.sim.st c.sim.fst)
    (ok : atomOperand c.sim.scope c.atom c.sim.alloc = .ok ((c.code, c.op), c.after))
    (ev : Atom.evalScalar width c.sim.st.cells .usize c.atom = some c.val) :
    ∃ fst', AtomUsizeOut c.sim.run c.sim.alloc c.code c.op c.sim.fst fst' c.val := by
  obtain ⟨fuel, fst', hRun⟩ :=
    atomOperand_word
      ⟨c.sim.run, c.sim.scope, c.sim.alloc, c.sim.st, c.sim.fst, c.code, c.op, c.after, .usize,
        c.val⟩
      inv ok (Atom.evalScalar_eval ev)
  have hWord := hRun.2.2
  dsimp only at hWord
  rw [Scalar.word_of_ne width (by decide)] at hWord
  exact ⟨fst', ⟨fuel, hRun.1⟩, hRun.2.1, hWord⟩

section found

variable {width : Width} {run : Run width} {scope : Scope} {ctx : Check.Ctx} {alloc : Alloc}
  {st : State} {fst : Flat.State width.bits}

/-- How a place was lowered, typed and resolved. This is proof-only evidence. -/
public structure Resolves (scope : Scope) (ctx : Check.Ctx) (st : State) (alloc : Alloc)
    (p : Core.Place) (r : Resolved) (mid : Alloc) (t : Ty) (path : Path) : Prop where
  /-- `resolvePlace` gave `r` -/
  lowered : resolvePlace scope p alloc = .ok (r, mid)
  /-- the checker gave the place the type `t` -/
  typed : Check.placeTy ctx p = .ok t
  /-- Core resolved the place to `path` -/
  resolved : p.resolve scope.width st = some path

/-- What `resolvePlace_found` gives: the type, where the code leaves the place, and that a place
the checker lets the code write is in a cell that may be written. This is proof-only evidence. -/
public structure Found (run : Run width) (scope : Scope) (ctx : Check.Ctx) (alloc mid : Alloc)
    (fst : Flat.State width.bits) (p : Core.Place) (r : Resolved) (t : Ty) (path : Path) :
    Prop where
  /-- the resolved type is the checker's -/
  ty : r.ty = t
  /-- the code leaves the place where the location says -/
  found : ∃ fst', PlaceFound run scope alloc mid r fst fst' path
  /-- a place that may be written is in a cell that may be written -/
  writable : Check.placeWritable ctx p = .ok true → RootWritable run scope path

/-- Parameters for `resolvePlace_ty_var`. This is data. -/
private structure VarTyCtx where
  /-- current lowering scope -/
  scope : Scope
  /-- checker context -/
  ctx : Check.Ctx
  /-- variable index -/
  idx : Nat
  /-- allocator before `resolvePlace` -/
  before : Alloc
  /-- allocator after `resolvePlace` -/
  after : Alloc
  /-- resolved place -/
  resolved : Resolved
  /-- expected type -/
  ty : Ty

/-- Variable case of `resolvePlace_ty`. -/
private theorem resolvePlace_ty_var {v : VarTyCtx} (agrees : Agrees v.scope v.ctx)
    (low : resolvePlace v.scope (.var v.idx) v.before = .ok (v.resolved, v.after))
    (typed : Check.placeTy v.ctx (.var v.idx) = .ok v.ty) : v.resolved.ty = v.ty := by
  cases hv : v.scope.vars[v.idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at low
  | some
    var =>
    obtain ⟨cv, hc, hTyV⟩ : ∃ cv, v.ctx.vars[v.idx]? = some cv ∧ cv.ty = v.ty := by
      simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
      split at typed
      · exact ⟨_, ‹_›, Except.ok.inj typed⟩
      · cases typed
    have tyEq : cv.ty = var.ty := by
      simpa only [hc, hv, List.getElem?_map, Option.map_some, Option.some.injEq] using
        congrArg (·[v.idx]?) agrees.vars
    simp only [resolvePlace, hv] at low
    rw [← hTyV, tyEq]
    cases hHome : var.home with
    | none =>
      simp only [hHome] at low
      rw [← (M.pure_ok.1 low).1]
    | frame _ =>
      simp only [hHome] at low
      obtain ⟨_, step⟩ := BindStep.of_bind low
      rw [← (M.pure_ok.1 step.next).1]
    | slot _ =>
      simp only [hHome] at low
      cases hTy : var.ty <;> simp only [hTy] at low
      all_goals rw [← (M.pure_ok.1 low).1]

/-- The type `resolvePlace` gives a place is the checker's. -/
public theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, low, typed =>
    resolvePlace_ty_var (v := ⟨scope, ctx, idx, a, a', r, t⟩) agrees low typed
  | .field base k, a, a', r, t, low, typed => by
    simp only [resolvePlace] at low
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    have hBaseTy := resolvePlace_ty agrees base stepBase.first tb
    have rest := stepBase.next
    rw [hBaseTy] at rest
    cases t₁ with
    | struct fields
      _ =>
      cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest
      cases hg : fields.get? k <;> cases ho : (fields.fieldOffsets scope.width)[k]? <;>
        simp only [hg, ho, M.refuse_ok, pure, Except.pure, Except.ok.injEq] at rest hty
      have hPure := M.pure_ok.1 rest
      rw [← hPure.1, hty]
    | _ => simp only [M.refuse_ok] at rest
  | .index base i, a, a', r, t, low, typed => by
    simp only [resolvePlace] at low
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
    obtain ⟨_, stepIdx⟩ := BindStep.of_bind stepBase.next
    obtain ⟨_, -, hTyped2⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain ⟨t₁, tb, hty⟩ := hTyped2
    have hBaseTy := resolvePlace_ty agrees base stepBase.first tb
    have rest := stepIdx.next
    rw [hBaseTy] at rest
    cases t₁ <;>
      (cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at hty
    · cases i
      all_goals
        first
        | rw [← (M.pure_ok.1 rest).1, hty]
        | ( obtain ⟨_, step⟩ := BindStep.of_bind rest
            rw [← (M.pure_ok.1 step.next).1, hty])
    · obtain ⟨_, step⟩ := BindStep.of_bind rest
      rw [← (M.pure_ok.1 step.next).1, hty]
  | .deref base, a, a', r, t, low, typed => by
    simp only [resolvePlace] at low
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    have hBaseTy := resolvePlace_ty agrees base stepBase.first tb
    have rest := stepBase.next
    rw [hBaseTy] at rest
    cases t₁ <;>
      (cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at hty
    · rw [← (M.pure_ok.1 rest).1, hty]
    · obtain ⟨_, stepW⟩ := BindStep.of_bind rest
      obtain ⟨_, stepT⟩ := BindStep.of_bind stepW.next
      rw [← (M.pure_ok.1 stepT.next).1, hty]

/-- The induction hypothesis of `resolvePlace_found` for a place's base. -/
public abbrev BaseFound (run : Run width) (scope : Scope) (ctx : Check.Ctx) (st : State)
    (alloc : Alloc) (fst : Flat.State width.bits) (base : Core.Place) : Prop :=
  ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
    Resolves scope ctx st alloc base r mid t path → Found run scope ctx alloc mid fst base r t path

end found

/-- Inputs for `found_var_slot` and `found_var_frame`. This is data. -/
private structure VarFoundCtx (width : Width) where
  /-- simulation state -/
  sim : SimState width
  /-- variable index in scope -/
  idx : Nat
  /-- variable entry -/
  var : Var
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- slot index or frame offset -/
  homePos : Nat

/-- Resolves a variable kept in a single-slot or wide-pair home. -/
private theorem found_var_slot {width : Width} {c : VarFoundCtx width}
    (inv : Inv c.sim.run c.sim.scope c.sim.alloc c.sim.st c.sim.fst)
    (hv : c.sim.scope.vars[c.idx]? = some c.var) (home : c.var.home = .slot c.homePos)
    (hLow : resolvePlace c.sim.scope (.var c.idx) c.sim.alloc = .ok (c.resolved, c.mid)) :
    ∃ fst',
      PlaceFound c.sim.run c.sim.scope c.sim.alloc c.mid c.resolved c.sim.fst fst'
        ⟨c.sim.st.cells.length - 1 - c.idx, []⟩ := by
  have lt : c.idx < c.sim.st.cells.length := by
    rw [inv.cells.1]
    exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := c.sim.run) hv)).1
  have cell :
    cellAt (cellsOf c.sim.run c.sim.scope) (c.sim.st.cells.length - 1 - c.idx) =
      some (varCell width c.sim.run.dataAddr c.var) := by
    simp only [cellAt, ← inv.cells.1,
      show c.sim.st.cells.length - 1 - c.idx < c.sim.st.cells.length by omega, ↓reduceIte,
      show c.sim.st.cells.length - 1 - (c.sim.st.cells.length - 1 - c.idx) = c.idx by omega,
      cellsOf_var hv]
  have hCellSlot :
    ∀ m,
      m ∈ (varCell width c.sim.run.dataAddr c.var).slots →
        m < c.sim.alloc.nextSlot ∧ m ∉ hiddenSlots c.sim.scope :=
    fun m hm =>
    inv.allocated.slots m (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? (cellsOf_var hv), hm⟩)
  cases hty : c.var.ty with
  | scalar sc =>
    simp only [resolvePlace, hv, home, hty, inv.scopeWidth] at hLow
    by_cases hw : Ty.isWide width (.scalar sc) = true
    · simp only [hw, ↓reduceIte] at hLow
      obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 hLow
      rw [← hResEq, ← hMidEq]
      refine
        ⟨c.sim.fst, Reaches.skip c.sim.fst, OnlyFresh.refl _ _,
          ⟨rfl, _, cell, by simp only [varCell, home, hty, hw, ↓reduceIte, cellPlaceOf], by
            simp only [varCell, home, hty, hw, ↓reduceIte]⟩,
          fun m hm =>
          hCellSlot m
            (by simpa only [varCell, home, hty, hw, ↓reduceIte, Cell.slots, locSlots] using hm)⟩
    · have hw' : Ty.isWide width (.scalar sc) = false := Bool.eq_false_iff.2 hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte] at hLow
      obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 hLow
      rw [← hResEq, ← hMidEq]
      refine
        ⟨c.sim.fst, Reaches.skip c.sim.fst, OnlyFresh.refl _ _,
          ⟨rfl, _, cell, by
            simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, cellPlaceOf], by
            simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte]⟩,
          fun m hm =>
          hCellSlot m
            (by
              simpa only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, Cell.slots,
                locSlots] using hm)⟩
  | _ =>
    simp only [resolvePlace, hv, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte] at hLow
    obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 hLow
    rw [← hResEq, ← hMidEq]
    refine
      ⟨c.sim.fst, Reaches.skip c.sim.fst, OnlyFresh.refl _ _,
        ⟨rfl, _, cell, by
          simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte, cellPlaceOf], by
          simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte]⟩,
        fun m hm =>
        hCellSlot m
          (by
            simpa only [varCell, home, hty, Ty.isWide, Cell.slots, locSlots,
              ite_eq_right Bool.false_ne_true] using hm)⟩

/-- Resolves a variable kept in a stack-frame home by `frameAddr`. -/
private theorem found_var_frame {width : Width} {c : VarFoundCtx width}
    (inv : Inv c.sim.run c.sim.scope c.sim.alloc c.sim.st c.sim.fst)
    (hv : c.sim.scope.vars[c.idx]? = some c.var) (home : c.var.home = .frame c.homePos)
    (hLow : resolvePlace c.sim.scope (.var c.idx) c.sim.alloc = .ok (c.resolved, c.mid)) :
    ∃ fst',
      PlaceFound c.sim.run c.sim.scope c.sim.alloc c.mid c.resolved c.sim.fst fst'
        ⟨c.sim.st.cells.length - 1 - c.idx, []⟩ := by
  have lt : c.idx < c.sim.st.cells.length := by
    rw [inv.cells.1]
    exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := c.sim.run) hv)).1
  have cell :
    cellAt (cellsOf c.sim.run c.sim.scope) (c.sim.st.cells.length - 1 - c.idx) =
      some (varCell width c.sim.run.dataAddr c.var) := by
    simp only [cellAt, ← inv.cells.1,
      show c.sim.st.cells.length - 1 - c.idx < c.sim.st.cells.length by omega, ↓reduceIte,
      show c.sim.st.cells.length - 1 - (c.sim.st.cells.length - 1 - c.idx) = c.idx by omega,
      cellsOf_var hv]
  simp only [resolvePlace, hv, home] at hLow
  obtain ⟨rSlot, stepSlot⟩ := BindStep.of_bind hLow
  obtain ⟨hSlotEq, hMidEq⟩ := freshSlot_ok.1 stepSlot.first
  obtain ⟨hResEq, hAfterEq⟩ := M.pure_ok.1 stepSlot.next
  rw [← hResEq, ← hAfterEq, hSlotEq, hMidEq]
  have vc :
    varCell width c.sim.run.dataAddr c.var =
      ⟨c.var.ty, .mem (c.sim.run.dataAddr + c.homePos), c.var.writable⟩ := by
    simp only [varCell, home]
  have hSpan :
    (varCell width c.sim.run.dataAddr c.var).span width =
      some ⟨c.sim.run.dataAddr + c.homePos, c.var.ty.size width, c.var.writable⟩ := by
    simp only [Cell.span, vc]
  obtain ⟨fits, -⟩ := inv.spans _ (List.mem_of_getElem? (cellsOf_var hv)) _ hSpan
  have temp := allocated_temp (sim := c.sim) inv.allocated (Nat.le_refl c.sim.alloc.nextSlot)
  refine
    ⟨_, Reaches.frameAddr c.sim.fst _ c.homePos, OnlyFresh.set (Nat.le_refl _) _,
      ⟨⟨c.sim.run.dataAddr + c.homePos, c.var.ty, c.var.writable⟩, by
        simp only [homeIn, pathHome, cell, vc, selAddr, Option.map_some], rfl, fun pos => ?_, by
        simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.add_zero], fun d hd ht =>
        absurd ht (temp.1 d hd)⟩,
      fun m hm => ?_⟩
  · have hFits : c.sim.run.dataAddr + c.homePos + c.var.ty.size width ≤ 2 ^ width.bits := fits
    have hPos : 0 < c.var.ty.size width := pos
    simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [locSlots, List.mem_singleton] at hm
    subst hm
    exact ⟨Nat.lt_succ_self _, temp.2⟩

/-- Shared target bundle for `found_var`, `found_field`, `found_deref`, and `found_index`. This is data. -/
private structure PlaceCase (width : Width) where
  /-- simulation state before resolving the place -/
  sim : SimState width
  /-- checker context -/
  ctx : Check.Ctx
  /-- resolved place output -/
  resolved : Resolved
  /-- allocator after resolving the place -/
  mid : Alloc
  /-- checker type of the place -/
  ty : Ty
  /-- resolved Core path -/
  path : Path

/-- A variable resolves to its cell: in slots or nowhere, in place, or in memory at the address
of its bytes, which `frameAddr` puts in a fresh slot. -/
private theorem found_var {width : Width} {pc : PlaceCase width} {idx : Nat}
    (inv : Inv pc.sim.run pc.sim.scope pc.sim.alloc pc.sim.st pc.sim.fst)
    (agrees : Agrees pc.sim.scope pc.ctx)
    (h :
      Resolves pc.sim.scope pc.ctx pc.sim.st pc.sim.alloc (.var idx) pc.resolved pc.mid pc.ty
        pc.path) :
    Found pc.sim.run pc.sim.scope pc.ctx pc.sim.alloc pc.mid pc.sim.fst (.var idx) pc.resolved pc.ty
      pc.path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  cases hv : pc.sim.scope.vars[idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at lowered
  | some
    var =>
    have lt : idx < pc.sim.st.cells.length := by
      rw [inv.cells.1]
      exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := pc.sim.run) hv)).1
    have cell :
      cellAt (cellsOf pc.sim.run pc.sim.scope) (pc.sim.st.cells.length - 1 - idx) =
        some (varCell width pc.sim.run.dataAddr var) := by
      simp only [cellAt, ← inv.cells.1,
        show pc.sim.st.cells.length - 1 - idx < pc.sim.st.cells.length by omega, ↓reduceIte,
        show pc.sim.st.cells.length - 1 - (pc.sim.st.cells.length - 1 - idx) = idx by omega,
        cellsOf_var hv]
    simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
    have hPathEq : pc.path = ⟨pc.sim.st.cells.length - 1 - idx, []⟩ := resolved.symm
    rw [hPathEq]
    refine ⟨resolvePlace_ty agrees _ lowered typed, ?_, fun w => ⟨_, cell, ?_⟩⟩
    · cases home : var.home with
      | none =>
        simp only [resolvePlace, hv, home] at lowered
        obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 lowered
        rw [← hResEq, ← hMidEq]
        refine
          ⟨pc.sim.fst, Reaches.skip pc.sim.fst, OnlyFresh.refl _ _,
            ⟨rfl, _, cell, by simp only [varCell, home, cellPlaceOf], by simp only [varCell, home]⟩,
            fun m hm => ?_⟩
        exact
          inv.allocated.slots m
            (List.mem_flatMap.2
              ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                simp only [varCell, home, Cell.slots, locSlots] at hm ⊢
                exact hm⟩)
      | slot s =>
        exact found_var_slot (c := ⟨pc.sim, idx, var, pc.resolved, pc.mid, s⟩) inv hv home lowered
      | frame off =>
        exact
          found_var_frame (c := ⟨pc.sim, idx, var, pc.resolved, pc.mid, off⟩) inv hv home lowered
    · have hw := congrArg (·[idx]?) agrees.writable
      cases hc : pc.ctx.vars[idx]? <;>
        simp only [Check.placeWritable, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
          List.getElem?_map, hv, Option.map_some, Option.some.injEq] at w hw
      · cases w
      · unfold varCell
        split <;> (try split) <;> (try split) <;> dsimp only <;> rw [← hw] <;> exact Except.ok.inj w

/-- Field-case bundle for `found_field`. This is data. -/
private structure FieldCase (width : Width) where
  /-- shared place-resolution case -/
  baseCase : PlaceCase width
  /-- base place -/
  base : Core.Place
  /-- field index -/
  fieldIdx : Nat

/-- A field resolves to its offset past its structure's address. -/
private theorem found_field {width : Width} {fc : FieldCase width}
    (inv :
      Inv fc.baseCase.sim.run fc.baseCase.sim.scope fc.baseCase.sim.alloc fc.baseCase.sim.st
        fc.baseCase.sim.fst)
    (h :
      Resolves fc.baseCase.sim.scope fc.baseCase.ctx fc.baseCase.sim.st fc.baseCase.sim.alloc
        (.field fc.base fc.fieldIdx) fc.baseCase.resolved fc.baseCase.mid fc.baseCase.ty
        fc.baseCase.path)
    (ih :
      BaseFound fc.baseCase.sim.run fc.baseCase.sim.scope fc.baseCase.ctx fc.baseCase.sim.st
        fc.baseCase.sim.alloc fc.baseCase.sim.fst fc.base) :
    Found fc.baseCase.sim.run fc.baseCase.sim.scope fc.baseCase.ctx fc.baseCase.sim.alloc
      fc.baseCase.mid fc.baseCase.sim.fst (.field fc.base fc.fieldIdx) fc.baseCase.resolved
      fc.baseCase.ty fc.baseCase.path := by
  obtain ⟨low, typed, resolved⟩ := h
  simp only [resolvePlace] at low
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb
  have hPathEq : fc.baseCase.path = { bp with sel := bp.sel ++ [fc.fieldIdx] } := resolved.symm
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  have hBase := ih ⟨stepBase.first, tb, hb⟩
  have hTy₁ := hBase.ty
  obtain ⟨fst₁, fb⟩ := hBase.found
  have rest := stepBase.next
  cases hTy : rBase.val.ty with
  | struct fields linear =>
    rw [hTy] at rest hTy₁
    subst hTy₁
    cases hLoc : rBase.val.loc with
    | mem addr off =>
      rw [hLoc] at rest
      cases hget : fields.get? fc.fieldIdx <;>
        cases hoff : (fields.fieldOffsets fc.baseCase.sim.scope.width)[fc.fieldIdx]? <;>
        simp only [hget, hoff, M.refuse_ok] at rest
      rename_i fty delta
      obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 rest
      have hFtyEq : fty = fc.baseCase.ty := by
        simpa only [hget, pure, Except.pure, Except.ok.injEq] using typed
      rw [inv.scopeWidth] at hoff
      have hAt :
        LocAt fc.baseCase.sim.run fc.baseCase.sim.scope fst₁ (.struct fields linear) bp
          (.mem addr off) := by
        simpa [hLoc, hTy] using fb.at_
      rw [← hResEq, ← hMidEq, hPathEq, ← hFtyEq]
      refine
        ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, ?_, by simpa [hLoc, locSlots] using fb.below⟩,
          hBase.writable⟩
      exact
        hAt.step (s :=
          ⟨fc.baseCase.sim.run, fc.baseCase.sim.scope, fst₁, .struct fields linear, fty, bp,
            fc.fieldIdx, delta, addr, off⟩)
          fun a => by simp only [selAddr, hget, hoff]
    | none
    | slot _
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-- Parameters for `refTarget`. This is data. -/
private structure RefTargetCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- referenced target type -/
  target : Ty
  /-- target path -/
  path : Path
  /-- address word -/
  word : Nat

/-- The target of a reference's word is a home of the reference's target type, in a cell that
may be written when the reference is exclusive. This is proof-only evidence. -/
private structure RefTargetInfo {width : Width} (c : RefTargetCtx width) (home : PathHome) :
    Prop where
  /-- path maps to `home` -/
  homeEq : homeIn c.run c.scope c.path = some home
  /-- home type matches `c.target` -/
  tyEq : home.ty = c.target
  /-- exclusive reference implies root is writable -/
  writable : c.exclusive = true → RootWritable c.run c.scope c.path
  /-- address word equals `home.addr` -/
  addrEq : c.word = home.addr

/-- Unpacks `refAddr` into `RefTargetInfo`. -/
private theorem refTarget {width : Width} {c : RefTargetCtx width}
    (h : refAddr (homeIn c.run c.scope) c.exclusive c.target c.path = some c.word) :
    ∃ home, RefTargetInfo c home := by
  unfold refAddr at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next home hh cond =>
    obtain ⟨cell, hc, hWr⟩ := homeIn_rootCell hh
    refine ⟨home, hh, cond.1, fun e => ⟨cell, hc, ?_⟩, h.symm⟩
    simp [e] at cond
    rw [hWr]
    exact cond.2

/-- Parameters for `found_deref_mem` and `found_deref_slot`. This is data. -/
private structure DerefMemCtx (width : Width) where
  /-- simulation state before resolving the base place -/
  sim : SimState width
  /-- allocator after resolving the base place -/
  afterBase : Alloc
  /-- allocator after dereferencing -/
  mid : Alloc
  /-- Flat state after resolving the base place -/
  fst₁ : Flat.State width.bits
  /-- resolved base place -/
  rBase : Resolved
  /-- resolved dereferenced place -/
  resolved : Resolved
  /-- base path -/
  basePath : Path
  /-- target path -/
  path : Path
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- target type -/
  target : Ty
  /-- base address slot -/
  addr : Nat
  /-- base offset -/
  off : Nat

/-- Evidence for `found_deref_mem`. This is proof-only evidence. -/
private structure DerefMemReq {width : Width} (d : DerefMemCtx width) : Prop where
  /-- invariant before resolving the base place -/
  inv : Inv d.sim.run d.sim.scope d.sim.alloc d.sim.st d.sim.fst
  /-- allocator grew through resolving the base place -/
  growBase : Alloc.Grows d.sim.alloc d.afterBase
  /-- base place resolved -/
  foundBase :
    PlaceFound d.sim.run d.sim.scope d.sim.alloc d.afterBase d.rBase d.sim.fst d.fst₁ d.basePath
  /-- base location is `.mem d.addr d.off` -/
  locEq : d.rBase.loc = .mem d.addr d.off
  /-- base type is `.ref d.exclusive d.target` -/
  tyEq : d.rBase.ty = .ref d.exclusive d.target
  /-- base path holds `.ref d.path` -/
  getRef : d.sim.st.get d.basePath = some (.ref d.path)

/-- Evidence for `found_deref_slot`. This is proof-only evidence. -/
private structure DerefSlotReq {width : Width} (d : DerefMemCtx width) : Prop where
  /-- invariant before resolving the base place -/
  inv : Inv d.sim.run d.sim.scope d.sim.alloc d.sim.st d.sim.fst
  /-- base place resolved -/
  foundBase :
    PlaceFound d.sim.run d.sim.scope d.sim.alloc d.afterBase d.rBase d.sim.fst d.fst₁ d.basePath
  /-- base location is `.slot d.addr` -/
  locEq : d.rBase.loc = .slot d.addr
  /-- base type is `.ref d.exclusive d.target` -/
  tyEq : d.rBase.ty = .ref d.exclusive d.target
  /-- base path holds `.ref d.path` -/
  getRef : d.sim.st.get d.basePath = some (.ref d.path)

/-- Parameters for `deref_mem_loaded`. This is data. -/
private structure DerefLoadCtx (width : Width) where
  /-- Flat state before the load -/
  fst₁ : Flat.State width.bits
  /-- memory home holding the reference bytes -/
  refHome : PathHome
  /-- referenced target home -/
  tgtHome : PathHome
  /-- memory access width -/
  wAcc : Flat.Width
  /-- destination slot -/
  slot : Nat

/-- Computes the loaded address word from the reference's bytes in memory. -/
private theorem deref_mem_loaded {width : Width} {c : DerefLoadCtx width}
    (wAccBytes : c.wAcc.bytes = width.bytes)
    (hRead :
      c.fst₁.mem.readBytes c.refHome.addr (Memory.natBytes c.tgtHome.addr width.bytes).length =
        Memory.natBytes c.tgtHome.addr width.bytes) :
    (c.fst₁.frame.set c.slot
            (BitVec.ofNat width.bits (c.fst₁.mem.readNat c.refHome.addr c.wAcc.bytes))).slots
        c.slot =
      BitVec.ofNat width.bits c.tgtHome.addr := by
  have hReadNat :
    c.fst₁.mem.readNat c.refHome.addr c.wAcc.bytes = c.tgtHome.addr % 2 ^ width.bits := by
    rw [Memory.natBytes_length, ← wAccBytes] at hRead
    rw [readNat_eq_bytesToNat, hRead, Layout.bytesToNat_natBytes]
    have hPow : 256 ^ c.wAcc.bytes = 2 ^ width.bits := by
      rw [wAccBytes]
      rcases width.valid with h | h <;> simp [Width.bytes, h] <;> decide
    rw [hPow]
  simp only [Frame.set_slots, ↓reduceIte, hReadNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-- Unpacked reference-load facts for `found_deref_mem`. This is proof-only evidence. -/
private structure DerefMemLoadInfo {width : Width} (d : DerefMemCtx width) (wAcc : Flat.Width)
    (home₁ home : PathHome) : Prop where
  /-- target path maps to `home` -/
  tgt : RefTargetInfo ⟨d.sim.run, d.sim.scope, d.exclusive, d.target, d.path, home.addr⟩ home
  /-- effective load address equals `home₁.addr` -/
  atAddr : effectiveAddr (d.fst₁.frame.slots d.addr) d.off = home₁.addr
  /-- `home₁` is readable for `wAcc.bytes` -/
  readable : d.fst₁.mem.readable home₁.addr wAcc.bytes = true
  /-- memory at `home₁` holds the bytes of `home.addr` -/
  readBytes :
    d.fst₁.mem.readBytes home₁.addr (Memory.natBytes home.addr width.bytes).length =
      Memory.natBytes home.addr width.bytes

/-- Extracts the target home and readable reference bytes for `found_deref_mem`. -/
private theorem deref_mem_load_info {width : Width} {d : DerefMemCtx width} {wAcc : Flat.Width}
    (req : DerefMemReq d) (wAccBytes : wAcc.bytes = width.bytes) :
    ∃ home₁ home, DerefMemLoadInfo d wAcc home₁ home := by
  have inv₁ := req.foundBase.fresh.inv req.inv
  have hAt :
    LocAt d.sim.run d.sim.scope d.fst₁ (.ref d.exclusive d.target) d.basePath
      (.mem d.addr d.off) := by
    simpa [req.locEq, req.tyEq] using req.foundBase.at_
  obtain ⟨home₁, hLoc₁⟩ :=
    MemLocInfo.of_locAt (tgt :=
      ⟨d.sim.run, d.sim.scope, d.fst₁, .ref d.exclusive d.target, d.basePath⟩) hAt
  obtain ⟨pv, hPv⟩ :=
    PathValInfo.of_home (sim := ⟨d.sim.run, d.sim.scope, d.sim.alloc, d.sim.st, d.fst₁⟩) inv₁
      hLoc₁.homeEq
  have hValEq : Val.ref d.path = pv.val := Option.some.inj (req.getRef.symm.trans hPv.getEq)
  have hEnc := hPv.enc
  have hFits := hPv.fits
  rw [← hValEq, hLoc₁.tyEq] at hEnc
  rw [hLoc₁.tyEq] at hFits
  obtain ⟨w, hw, hBytesEq⟩ := by simpa only [Ty.encodeIn, Option.map_eq_some_iff] using hEnc
  obtain ⟨home, hTgt⟩ :=
    refTarget (c := ⟨d.sim.run, d.sim.scope, d.exclusive, d.target, d.path, w⟩) hw
  have hSizeW : Ty.size width (.ref d.exclusive d.target) = width.bytes := by
    simp only [Ty.size, Ty.shape]
  have hPosW : 0 < width.bytes := _root_.Millipede.Core.Width.bytes_pos width
  have hAddrEq : (d.fst₁.frame.slots d.addr).toNat + d.off = home₁.addr :=
    hLoc₁.addrEq
      (by
        rw [hSizeW]
        exact hPosW)
  have hFitsAddr : (d.fst₁.frame.slots d.addr).toNat + d.off + width.bytes ≤ 2 ^ width.bits := by
    rw [hSizeW] at hFits
    rw [hAddrEq]
    exact hFits
  have readable := inv₁.homeReadable hLoc₁.homeEq
  rw [hLoc₁.tyEq, hSizeW, ← wAccBytes] at readable
  have hAddrTgt : w = home.addr := hTgt.addrEq
  have hReadBytes :
    d.fst₁.mem.readBytes home₁.addr (Memory.natBytes home.addr width.bytes).length =
      Memory.natBytes home.addr width.bytes := by
    have hRead := hPv.read
    rw [← hBytesEq, hAddrTgt] at hRead
    exact hRead
  exact
    ⟨home₁, home, ⟨hTgt.homeEq, hTgt.tyEq, hTgt.writable, rfl⟩, by
      rw [effectiveAddr_of_fits (size := width.bytes) hPosW hFitsAddr, hAddrEq], readable,
      hReadBytes⟩

/-- Dereferencing a reference stored in a memory location loads the target address. -/
private theorem found_deref_mem {width : Width} {d : DerefMemCtx width} (req : DerefMemReq d)
    (hRest :
      (do
            let w ← accessOf d.sim.scope.width.bytes
            let t ← freshSlot
            pure
                (Resolved.mk (seqs [d.rBase.code, .load t w (.slot d.addr) d.off]) (.mem t 0)
                  d.target))
          d.afterBase =
        .ok (d.resolved, d.mid)) :
    (∃ fst', PlaceFound d.sim.run d.sim.scope d.sim.alloc d.mid d.resolved d.sim.fst fst' d.path) ∧
      (d.exclusive = true → RootWritable d.sim.run d.sim.scope d.path) := by
  have inv₁ := req.foundBase.fresh.inv req.inv
  obtain ⟨rW, stepW⟩ := BindStep.of_bind hRest
  obtain ⟨rT, stepT⟩ := BindStep.of_bind stepW.next
  obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 stepT.next
  obtain ⟨hSlotEq, hMidT⟩ := freshSlot_ok.1 stepT.first
  have wOk := stepW.first
  rw [req.inv.scopeWidth] at wOk
  obtain ⟨wAccBytes, hMidW⟩ := accessOf_ok wOk
  obtain ⟨home₁, home, hInfo⟩ := deref_mem_load_info req wAccBytes
  have grows : d.sim.alloc.nextSlot ≤ rW.mid.nextSlot := by
    rw [hMidW]
    exact req.growBase.slots
  have temp := allocated_temp (sim := d.sim) req.inv.allocated grows
  have hLoadedSlot :=
    deref_mem_loaded (c := ⟨d.fst₁, home₁, home, rW.val, rW.mid.nextSlot⟩) wAccBytes hInfo.readBytes
  let fstLoaded : Flat.State width.bits :=
    { d.fst₁ with
      frame :=
        d.fst₁.frame.set rW.mid.nextSlot
          (BitVec.ofNat width.bits (d.fst₁.mem.readNat home₁.addr rW.val.bytes)) }
  have hDeref :=
    ((OnlyFresh.set (alloc := d.sim.alloc) grows _).inv inv₁).derefAt (t :=
      ⟨⟨d.sim.run, d.sim.scope, d.sim.alloc, d.sim.st, fstLoaded⟩, d.path, home, rW.mid.nextSlot⟩)
      hInfo.tgt.homeEq hLoadedSlot (fun c hc ht => absurd ht (temp.1 c hc))
  rw [hInfo.tgt.tyEq] at hDeref
  refine ⟨?_, hInfo.tgt.writable⟩
  rw [← hResEq, ← hMidEq, hMidT, hSlotEq]
  refine
    ⟨fstLoaded,
      req.foundBase.reach.seq
        (Reaches.load (st := d.fst₁) (dst := rW.mid.nextSlot) (width := rW.val) (base :=
          .slot d.addr) (offset := d.off) hInfo.atAddr hInfo.readable),
      req.foundBase.fresh.trans (OnlyFresh.set grows _), hDeref, fun m hm => ?_⟩
  simp only [locSlots, List.mem_singleton] at hm
  subst hm
  exact ⟨Nat.lt_succ_self _, temp.2⟩

/-- Slot-location branch of `found_deref`. -/
private theorem found_deref_slot {width : Width} {d : DerefMemCtx width} (req : DerefSlotReq d)
    (hRest :
      (pure (Resolved.mk d.rBase.code (.mem d.addr 0) d.target) : M Resolved) d.afterBase =
        .ok (d.resolved, d.mid)) :
    d.resolved.ty = d.target ∧
      (∃ fst',
        PlaceFound d.sim.run d.sim.scope d.sim.alloc d.mid d.resolved d.sim.fst fst' d.path) ∧
      (d.exclusive = true → RootWritable d.sim.run d.sim.scope d.path) := by
  have inv₁ := req.foundBase.fresh.inv req.inv
  obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 hRest
  obtain ⟨c, hCellLoc⟩ :=
    CellLocInfo.of_locAt (tgt := ⟨d.sim.run, d.sim.scope, d.fst₁, d.rBase.ty, d.basePath⟩)
      (by simp [req.locEq]) req.foundBase.at_
  have hPlaceEq : Place.slot d.addr = c.place :=
    Option.some.inj (by simpa [req.locEq, cellPlaceOf] using hCellLoc.placeEq)
  have hGetBp : d.sim.st.get ⟨d.basePath.root, []⟩ = some (.ref d.path) := by
    have hSel : d.basePath.sel = [] := hCellLoc.selEmpty
    have hBpEq : ({ root := d.basePath.root, sel := [] } : Path) = d.basePath := by
      cases hB : d.basePath
      rw [hB] at hSel
      dsimp only at hSel
      rw [hSel]
    rw [hBpEq]
    exact req.getRef
  have hRoot :=
    req.inv.rootHolds (sim := d.sim) (look := ⟨d.basePath.root, c, .ref d.path⟩) hCellLoc.cellEq
      hGetBp
  simp only [Holds, ← hPlaceEq, hCellLoc.tyEq, req.tyEq] at hRoot
  obtain ⟨_, w, hW⟩ := hRoot
  obtain ⟨home, hTgt⟩ :=
    refTarget (c := ⟨d.sim.run, d.sim.scope, d.exclusive, d.target, d.path, w⟩) hW.1
  have inN : d.addr ∈ c.slots := by simp only [Cell.slots, ← hPlaceEq, List.mem_singleton]
  have hSlot1 : d.fst₁.frame.slots d.addr = BitVec.ofNat width.bits home.addr := by
    have hLtN :=
      (req.inv.allocated.slots d.addr
          (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, inN⟩)).1
    have hAddrTgt : w = home.addr := hTgt.addrEq
    rw [req.foundBase.fresh.slots d.addr hLtN, hW.2, hAddrTgt]
  have hDeref :=
    inv₁.derefAt (t :=
      ⟨⟨d.sim.run, d.sim.scope, d.sim.alloc, d.sim.st, d.fst₁⟩, d.path, home, d.addr⟩) hTgt.homeEq
      hSlot1
      (req.inv.refSlot (r := ⟨d.sim, d.basePath.root, d.addr, c⟩) hCellLoc.cellEq
        ⟨inN, by simp only [Cell.isRef, hCellLoc.tyEq, req.tyEq]⟩)
  rw [hTgt.tyEq] at hDeref
  rw [← hResEq, ← hMidEq]
  exact
    ⟨rfl,
      ⟨d.fst₁, req.foundBase.reach, req.foundBase.fresh, hDeref, by
        simpa [req.locEq, locSlots] using req.foundBase.below⟩,
      hTgt.writable⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
private theorem found_deref {width : Width} {pc : PlaceCase width} {base : Core.Place}
    (inv : Inv pc.sim.run pc.sim.scope pc.sim.alloc pc.sim.st pc.sim.fst)
    (h :
      Resolves pc.sim.scope pc.ctx pc.sim.st pc.sim.alloc (.deref base) pc.resolved pc.mid pc.ty
        pc.path)
    (ih : BaseFound pc.sim.run pc.sim.scope pc.ctx pc.sim.st pc.sim.alloc pc.sim.fst base) :
    Found pc.sim.run pc.sim.scope pc.ctx pc.sim.alloc pc.mid pc.sim.fst (.deref base) pc.resolved
      pc.ty pc.path := by
  obtain ⟨low, typed, resolved⟩ := h
  simp only [resolvePlace] at low
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> (try split at resolved) <;>
    simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb _ target' hv
  have hPathEq : pc.path = target' := resolved.symm
  subst hPathEq
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  have hBase := ih ⟨stepBase.first, tb, hb⟩
  have hTy₁ := hBase.ty
  obtain ⟨fst₁, fb⟩ := hBase.found
  have rest := stepBase.next
  cases hTy : rBase.val.ty with
  | ref ex target =>
    rw [hTy] at rest hTy₁
    subst hTy₁
    have hTargetEq : target = pc.ty := by
      simpa only [pure, Except.pure, Except.ok.injEq] using typed
    have wderef :
      (ex = true → RootWritable pc.sim.run pc.sim.scope pc.path) →
        Check.placeWritable pc.ctx (.deref base) = .ok true →
        RootWritable pc.sim.run pc.sim.scope pc.path :=
      fun wr w => by
      simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w
      obtain ⟨_, ⟨⟩, w⟩ := w
      exact wr (Except.ok.inj w)
    cases hLoc : rBase.val.loc with
    | slot n =>
      rw [hLoc] at rest
      obtain ⟨hTyRes, hFound, hWr⟩ :=
        found_deref_slot (d :=
          ⟨pc.sim, rBase.mid, pc.mid, fst₁, rBase.val, pc.resolved, bp, pc.path, ex, target, n, 0⟩)
          ⟨inv, fb, hLoc, hTy, hv⟩ rest
      rw [← hTargetEq]
      exact ⟨hTyRes, hFound, wderef hWr⟩
    | mem a o =>
      rw [hLoc] at rest
      obtain ⟨hFound, hWr⟩ :=
        found_deref_mem (d :=
          ⟨pc.sim, rBase.mid, pc.mid, fst₁, rBase.val, pc.resolved, bp, pc.path, ex, target, a, o⟩)
          ⟨inv, grows_resolve stepBase.first, fb, hLoc, hTy, hv⟩ rest
      have hResTy : pc.resolved.ty = pc.ty := by
        rw [← hTargetEq]
        obtain ⟨_, sW⟩ := BindStep.of_bind rest
        obtain ⟨_, sT⟩ := BindStep.of_bind sW.next
        rw [← (M.pure_ok.1 sT.next).1]
      exact ⟨hResTy, hFound, wderef hWr⟩
    | none
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-- Context for the shared dynamic-index address computation in `found_index`. This is data. -/
private structure IndexStepCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator before the base place -/
  alloc : Alloc
  /-- allocator after the base place -/
  afterBase : Alloc
  /-- allocator after the index atom -/
  afterIdx : Alloc
  /-- allocator after `indexAddr` -/
  afterAddr : Alloc
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- state after resolving the base place -/
  fst₁ : Flat.State width.bits
  /-- state after evaluating the index atom -/
  fst₂ : Flat.State width.bits
  /-- base place code -/
  code₁ : Flat.Stmt
  /-- index atom code -/
  icode : Flat.Stmt
  /-- index address code -/
  acode : Flat.Stmt
  /-- index operand -/
  iop : Flat.Operand
  /-- element type -/
  elem : Ty
  /-- resulting element path -/
  path' : Path
  /-- whether the element home is writable -/
  writable : Bool
  /-- base address slot -/
  addrSlot : Nat
  /-- base offset -/
  off : Nat
  /-- base memory address -/
  baseAddr : Nat
  /-- evaluated index value -/
  idxVal : Nat
  /-- destination slot from `indexAddr` -/
  tSlot : Nat

/-- Evidence for `found_index_step`. Proof-only evidence. -/
private structure IndexStepReq {width : Width} (s : IndexStepCtx width) : Prop where
  /-- invariant at `s.fst` -/
  inv : Inv s.run s.scope s.alloc s.st s.fst
  /-- allocator grew from `s.alloc` to `s.afterBase` -/
  growBase : Alloc.Grows s.alloc s.afterBase
  /-- allocator grew from `s.afterBase` to `s.afterIdx` -/
  growIdx : Alloc.Grows s.afterBase s.afterIdx
  /-- base code reaches `s.fst₁` -/
  reach₁ : Reaches s.run.flat s.code₁ s.fst s.fst₁
  /-- index code reaches `s.fst₂` -/
  reach₂ : Reaches s.run.flat s.icode s.fst₁ s.fst₂
  /-- base code touches only temporaries -/
  fresh₁ : OnlyFresh s.alloc s.fst s.fst₁
  /-- index code touches only temporaries above `s.afterBase` -/
  fresh₂ : OnlyFresh s.afterBase s.fst₁ s.fst₂
  /-- index operand evaluates to `s.idxVal` in `s.fst₂` -/
  iopVal : s.iop.eval s.fst₂.frame = BitVec.ofNat width.bits s.idxVal
  /-- index operand reads only slots below `s.afterIdx` -/
  iopBelow : ∀ k, s.iop = .slot k → k < s.afterIdx.nextSlot
  /-- base slot is below `s.afterBase` -/
  aBelow : s.addrSlot < s.afterBase.nextSlot
  /-- `indexAddr` lowered to `(s.acode, s.tSlot)` -/
  addrOk :
    indexAddr (.slot s.addrSlot) s.iop (Ty.size width s.elem) s.afterIdx =
      .ok ((s.acode, s.tSlot), s.afterAddr)
  /-- non-wrapping base address when element has bytes -/
  addrEq : 0 < Ty.size width s.elem → (s.fst₁.frame.slots s.addrSlot).toNat + s.off = s.baseAddr
  /-- wrapping base address word -/
  wordEq :
    s.fst₁.frame.slots s.addrSlot + BitVec.ofNat width.bits s.off =
      BitVec.ofNat width.bits s.baseAddr
  /-- resulting path maps to the element home -/
  newHome :
    homeIn s.run s.scope s.path' =
      some ⟨s.baseAddr + s.idxVal * Ty.size width s.elem, s.elem, s.writable⟩

/-- Combines base resolution, index evaluation, and `indexAddr` into a `PlaceFound`. -/
private theorem found_index_step {width : Width} {s : IndexStepCtx width} (req : IndexStepReq s) :
    ∃ fst₃,
      PlaceFound s.run s.scope s.alloc s.afterAddr
        ⟨seqs [s.code₁, s.icode, s.acode], .mem s.tSlot s.off, s.elem⟩ s.fst fst₃ s.path' := by
  have fits := (req.inv.pathValue req.newHome).1
  simp only at fits
  have hReads :
    ∀ k, (Flat.Operand.slot s.addrSlot = .slot k ∨ s.iop = .slot k) → k < s.afterIdx.nextSlot :=
    fun k hk =>
    hk.elim
      (fun h => by
        cases h
        exact Nat.lt_of_lt_of_le req.aBelow req.growIdx.slots)
      (req.iopBelow k)
  obtain ⟨fst₃, out₃⟩ :=
    indexAddr_reaches (c :=
      ⟨s.run.flat, .slot s.addrSlot, s.iop, Ty.size width s.elem, s.afterIdx, s.afterAddr, s.acode,
        s.tSlot, s.fst₂⟩)
      req.addrOk hReads
  have value := out₃.slotVal
  rw [Operand.eval_slot, req.fresh₂.slots s.addrSlot req.aBelow, req.iopVal] at value
  have tmp :=
    allocated_temp (sim := ⟨s.run, s.scope, s.alloc, s.st, s.fst⟩) req.inv.allocated
      (Nat.le_trans (req.growBase.trans req.growIdx).slots out₃.ge)
  have fresh := req.fresh₁.trans (req.fresh₂.mono req.growBase.slots)
  refine
    ⟨fst₃, Reaches.seqs_cons req.reach₁ (Reaches.seqs_cons req.reach₂ out₃.reach),
      fresh.trans (out₃.fresh.mono (req.growBase.trans req.growIdx).slots),
      ⟨_, req.newHome, rfl, fun pos => ?_, ?_, fun c hc ht => absurd ht (tmp.1 c hc)⟩, fun m hm =>
      ?_⟩
  · dsimp only at pos
    have hBase := req.addrEq pos
    simp only [value, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
      Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [value, BitVec.ofNat_add, ← req.wordEq, BitVec.ofNat_mul]
    ac_rfl
  · simp only [locSlots, List.mem_singleton] at hm
    subst hm
    exact ⟨out₃.lt, tmp.2⟩

/-- Context shared by the array and slice branches of `found_index`. This is data. -/
private structure IndexBaseCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- type-checking context -/
  ctx : Check.Ctx
  /-- initial allocator -/
  alloc : Alloc
  /-- allocator after base place -/
  afterBase : Alloc
  /-- allocator after index atom -/
  afterIdx : Alloc
  /-- final allocator -/
  mid : Alloc
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- state after base place -/
  fst₁ : Flat.State width.bits
  /-- state after index atom -/
  fst₂ : Flat.State width.bits
  /-- base place expression -/
  base : Core.Place
  /-- index atom -/
  idxAtom : Atom
  /-- resolved base place -/
  rBase : Resolved
  /-- index code -/
  icode : Flat.Stmt
  /-- index operand -/
  iop : Flat.Operand
  /-- resulting resolved place -/
  resolvedPlace : Resolved
  /-- base path -/
  basePath : Path
  /-- evaluated index -/
  idxVal : Nat
  /-- resulting element path -/
  path : Path

/-- Shared evidence for `found_index_arr` and `found_index_slice`. This is proof-only evidence. -/
private structure IndexBaseReq {width : Width} (b : IndexBaseCtx width) : Prop where
  /-- invariant at `b.fst` -/
  inv : Inv b.run b.scope b.alloc b.st b.fst
  /-- base place resolved -/
  foundBase : PlaceFound b.run b.scope b.alloc b.afterBase b.rBase b.fst b.fst₁ b.basePath
  /-- base place type-checked -/
  typedBase : Check.placeTy b.ctx b.base = .ok b.rBase.ty
  /-- base writability transfers -/
  writableBase : Check.placeWritable b.ctx b.base = .ok true → RootWritable b.run b.scope b.basePath
  /-- allocator grew from `b.alloc` to `b.afterBase` -/
  growBase : Alloc.Grows b.alloc b.afterBase
  /-- allocator grew from `b.afterBase` to `b.afterIdx` -/
  growIdx : Alloc.Grows b.afterBase b.afterIdx
  /-- index atom evaluated in `b.fst₁` -/
  idxOut : AtomUsizeOut b.run b.afterBase b.icode b.iop b.fst₁ b.fst₂ b.idxVal
  /-- index operand reads only slots below `b.afterIdx` -/
  iopBelow : ∀ k, b.iop = .slot k → k < b.afterIdx.nextSlot
  /-- index atom evaluates to `b.idxVal` in Core -/
  evalIdx : Atom.evalScalar width b.st.cells .usize b.idxAtom = some b.idxVal
  /-- Core index resolution succeeded -/
  resolved :
    (match b.st.get b.basePath with
      | some (.agg elems) =>
        if b.idxVal < elems.length then some { b.basePath with sel := b.basePath.sel ++ [b.idxVal] }
        else none
      | some (.slice arr start len) =>
        if b.idxVal < len then some { arr with sel := arr.sel ++ [start + b.idxVal] } else none
      | _ => none) =
      some b.path

/-- Array-specific parameters for `found_index_arr`. This is data. -/
private structure IndexArrSpec where
  /-- element type -/
  elem : Ty
  /-- array length -/
  count : Nat
  /-- base address slot -/
  addr : Nat
  /-- base byte offset -/
  off : Nat

/-- Array-specific evidence for `found_index_arr`. This is proof-only evidence. -/
private structure IndexArrReq {width : Width} (b : IndexBaseCtx width) (sp : IndexArrSpec) :
    Prop where
  /-- base type is `.arr sp.elem sp.count` -/
  tyEq : b.rBase.ty = .arr sp.elem sp.count
  /-- base location is `.mem sp.addr sp.off` -/
  locEq : b.rBase.loc = .mem sp.addr sp.off
  /-- lowering continuation succeeded -/
  lowered :
    (match b.idxAtom with
        | .lit _ v =>
          pure
            (Resolved.mk b.rBase.code (.mem sp.addr (sp.off + v * sp.elem.size b.scope.width))
              sp.elem)
        | _ => do
          let (acode, tSlot) ← indexAddr (.slot sp.addr) b.iop (sp.elem.size b.scope.width)
          pure (Resolved.mk (seqs [b.rBase.code, b.icode, acode]) (.mem tSlot sp.off) sp.elem))
        b.afterIdx =
      .ok (b.resolvedPlace, b.mid)

/-- Literal-index evidence for `found_index_arr_lit`. This is proof-only evidence. -/
private structure IndexArrLitReq {width : Width} (b : IndexBaseCtx width) (sp : IndexArrSpec)
    (ty : Scalar) (v : Nat) : Prop where
  /-- base index-resolution evidence -/
  baseReq : IndexBaseReq b
  /-- array branch evidence -/
  arrReq : IndexArrReq b sp
  /-- index atom is a literal -/
  atomEq : b.idxAtom = .lit ty v
  /-- base array location holds -/
  at_ : LocAt b.run b.scope b.fst₁ (.arr sp.elem sp.count) b.basePath (.mem sp.addr sp.off)
  /-- index is in bounds -/
  idxLt : b.idxVal < sp.count
  /-- resolved path extends `b.basePath` by `[b.idxVal]` -/
  pathEq : b.path = { b.basePath with sel := b.basePath.sel ++ [b.idxVal] }
  /-- writability transfers from indexed place to base path -/
  writableOut :
    Check.placeWritable b.ctx (.index b.base b.idxAtom) = .ok true →
      RootWritable b.run b.scope b.basePath

/-- Literal-index subcase of `found_index_arr`. -/
private theorem found_index_arr_lit {width : Width} {b : IndexBaseCtx width} {sp : IndexArrSpec}
    {ty : Scalar} {v : Nat} (lit : IndexArrLitReq b sp ty v) :
    Found b.run b.scope b.ctx b.alloc b.mid b.fst (.index b.base b.idxAtom) b.resolvedPlace sp.elem
      b.path := by
  have hRest := lit.arrReq.lowered
  rw [lit.baseReq.inv.scopeWidth, lit.atomEq] at hRest
  obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 hRest
  obtain rfl : v = b.idxVal := by
    have hev := Atom.evalScalar_eval lit.baseReq.evalIdx
    rw [lit.atomEq] at hev
    simp only [Atom.eval] at hev
    split at hev <;> cases hev
    rfl
  have hStep :=
    lit.at_.step (s :=
      ⟨b.run, b.scope, b.fst₁, .arr sp.elem sp.count, sp.elem, b.basePath, b.idxVal,
        b.idxVal * sp.elem.size width, sp.addr, sp.off⟩)
      fun addr => by simp only [selAddr, lit.idxLt, ↓reduceIte]
  rw [lit.pathEq, ← hREq, ← hMidEq]
  refine
    ⟨rfl, ⟨b.fst₁, lit.baseReq.foundBase.reach, lit.baseReq.foundBase.fresh, hStep, fun m hm => ?_⟩,
      lit.writableOut⟩
  have hBel := lit.baseReq.foundBase.below m (by simpa only [lit.arrReq.locEq, locSlots] using hm)
  exact ⟨Nat.lt_of_lt_of_le hBel.1 lit.baseReq.growIdx.slots, hBel.2⟩

/-- Propagates root writability through an array-index place. -/
private theorem found_index_arr_wb {width : Width} {b : IndexBaseCtx width} {sp : IndexArrSpec}
    (req : IndexBaseReq b) (arrReq : IndexArrReq b sp)
    (w : Check.placeWritable b.ctx (.index b.base b.idxAtom) = .ok true) :
    RootWritable b.run b.scope b.basePath :=
  req.writableBase
    (by
      simpa only [Check.placeWritable, req.typedBase, arrReq.tyEq, except_bind_ok, Except.ok.injEq,
        exists_eq_left'] using w)

/-- Array branch of `found_index`. -/
private theorem found_index_arr {width : Width} {b : IndexBaseCtx width} {sp : IndexArrSpec}
    (req : IndexBaseReq b) (arrReq : IndexArrReq b sp) :
    Found b.run b.scope b.ctx b.alloc b.mid b.fst (.index b.base b.idxAtom) b.resolvedPlace sp.elem
      b.path := by
  have hAt :
    LocAt b.run b.scope b.fst₁ (.arr sp.elem sp.count) b.basePath (.mem sp.addr sp.off) := by
    simpa [arrReq.tyEq, arrReq.locEq] using req.foundBase.at_
  obtain ⟨home, hLoc⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨b.run, b.scope, b.fst₁, .arr sp.elem sp.count, b.basePath⟩) hAt
  obtain ⟨pv, hPv⟩ :=
    PathValInfo.of_home (sim := ⟨b.run, b.scope, b.alloc, b.st, b.fst⟩) req.inv hLoc.homeEq
  have hEnc := hPv.enc
  cases hVal : pv.val <;> simp only [hVal, hLoc.tyEq, Ty.encodeIn, reduceCtorEq] at hEnc
  rename_i elems
  have hLen : elems.length = sp.count := by
    split at hEnc <;>
      first
      | assumption
      | cases hEnc
  have hRes := req.resolved
  simp only [hPv.getEq, hVal] at hRes
  split at hRes <;> simp only [reduceCtorEq, Option.some.injEq] at hRes
  have hPathEq : b.path = { b.basePath with sel := b.basePath.sel ++ [b.idxVal] } := hRes.symm
  have hIvLt : b.idxVal < sp.count := by omega
  have wb' := found_index_arr_wb req arrReq
  cases hAtom : b.idxAtom with
  | lit ty v =>
    rw [← hAtom]
    exact found_index_arr_lit ⟨req, arrReq, hAtom, hAt, hIvLt, hPathEq, wb'⟩
  | unit
  | var _ =>
    have hRest := arrReq.lowered
    rw [req.inv.scopeWidth, hAtom] at hRest
    obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind hRest
    obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 stepAddr.next
    have hSel :
      selAddr width home.ty home.addr [b.idxVal] =
        some (home.addr + b.idxVal * Ty.size width sp.elem, sp.elem) := by
      simp only [hLoc.tyEq, selAddr, hIvLt, ↓reduceIte]
    have aBelow : sp.addr < b.afterBase.nextSlot :=
      (req.foundBase.below sp.addr (by simp only [arrReq.locEq, locSlots, List.mem_singleton])).1
    have hAddrElem :
      0 < Ty.size width sp.elem → (b.fst₁.frame.slots sp.addr).toNat + sp.off = home.addr := by
      intro pos
      apply hLoc.addrEq
      simp only [Ty.size]
      exact Nat.mul_pos (by omega) pos
    rw [hPathEq, ← hREq, ← hMidEq]
    exact
      ⟨rfl,
        found_index_step (s :=
          ⟨b.run, b.scope, b.alloc, b.afterBase, b.afterIdx, rAddr.mid, b.st, b.fst, b.fst₁, b.fst₂,
            b.rBase.code, b.icode, rAddr.val.1, b.iop, sp.elem,
            { b.basePath with sel := b.basePath.sel ++ [b.idxVal] }, home.writable, sp.addr, sp.off,
            home.addr, b.idxVal, rAddr.val.2⟩)
          ⟨req.inv, req.growBase, req.growIdx, req.foundBase.reach, req.idxOut.reach,
            req.foundBase.fresh, req.idxOut.fresh, req.idxOut.evalEq, req.iopBelow, aBelow,
            stepAddr.first, hAddrElem, hLoc.wordEq, by
            simp only [homeIn_snoc hLoc.homeEq, hSel, Option.map_some]⟩,
        wb'⟩

/-- Slice-specific parameters for `found_index_slice`. This is data. -/
private structure IndexSliceSpec where
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty
  /-- pair base slot -/
  pairSlot : Nat

/-- Slice-specific evidence for `found_index_slice`. This is proof-only evidence. -/
private structure IndexSliceReq {width : Width} (b : IndexBaseCtx width) (sp : IndexSliceSpec) :
    Prop where
  /-- base type is `.slice sp.exclusive sp.elem` -/
  tyEq : b.rBase.ty = .slice sp.exclusive sp.elem
  /-- base location is `.pair sp.pairSlot` -/
  locEq : b.rBase.loc = .pair sp.pairSlot
  /-- lowering continuation succeeded -/
  lowered :
    (do
          let (acode, tSlot) ← indexAddr (.slot sp.pairSlot) b.iop (sp.elem.size b.scope.width)
          pure (Resolved.mk (seqs [b.rBase.code, b.icode, acode]) (.mem tSlot 0) sp.elem))
        b.afterIdx =
      .ok (b.resolvedPlace, b.mid)

/-- Unpacked element home and base-slot facts for `found_index_slice`. This is proof-only
evidence. -/
private structure SliceElemHome {width : Width} (b : IndexBaseCtx width) (sp : IndexSliceSpec)
    (array : Path) (start : Nat) (home : PathHome) : Prop where
  /-- array path maps to `home` -/
  homeEq : homeIn b.run b.scope array = some home
  /-- array is writable when the slice is exclusive -/
  writable : (!sp.exclusive || home.writable) = true
  /-- element path maps to the indexed home -/
  elemHome :
    homeIn b.run b.scope { array with sel := array.sel ++ [start + b.idxVal] } =
      some
        ⟨home.addr + start * Ty.size width sp.elem + b.idxVal * Ty.size width sp.elem, sp.elem,
          home.writable⟩
  /-- slice pointer slot is below `b.alloc.nextSlot` -/
  fBelow : sp.pairSlot < b.alloc.nextSlot
  /-- non-wrapping base address when element has bytes -/
  addrEq :
    0 < Ty.size width sp.elem →
      (b.fst₁.frame.slots sp.pairSlot).toNat + 0 = home.addr + start * Ty.size width sp.elem
  /-- wrapping base address word -/
  wordEq :
    b.fst₁.frame.slots sp.pairSlot + BitVec.ofNat width.bits 0 =
      BitVec.ofNat width.bits (home.addr + start * Ty.size width sp.elem)

/-- Parameters for `found_index_slice_home`. This is data. -/
private structure SliceHomeTarget (width : Width) where
  /-- base index-resolution context -/
  base : IndexBaseCtx width
  /-- slice specification -/
  spec : IndexSliceSpec
  /-- underlying array path -/
  array : Path
  /-- start element index -/
  start : Nat
  /-- slice length -/
  len : Nat
  /-- cell holding the slice -/
  cell : Cell

/-- Evidence for `found_index_slice_home`. This is proof-only evidence. -/
private structure SliceHomeReq {width : Width} (t : SliceHomeTarget width) : Prop where
  /-- base index-resolution evidence -/
  baseReq : IndexBaseReq t.base
  /-- root path maps to `t.cell` -/
  cellEq : cellAt (cellsOf t.base.run t.base.scope) t.base.basePath.root = some t.cell
  /-- cell lives in pair `t.spec.pairSlot` -/
  placeEq : Place.pair t.spec.pairSlot = t.cell.place
  /-- slice pair holds the slice -/
  holds :
    SliceHolds width (homeIn t.base.run t.base.scope) t.base.fst t.spec.pairSlot t.spec.exclusive
      t.spec.elem t.array t.start t.len
  /-- index is in bounds of the slice -/
  idxLt : t.base.idxVal < t.len

/-- Derives the indexed element's home and base-slot equalities from a held slice. -/
private theorem found_index_slice_home {width : Width} {t : SliceHomeTarget width}
    (h : SliceHomeReq t) : ∃ home, SliceElemHome t.base t.spec t.array t.start home := by
  obtain ⟨shData, hSh⟩ :=
    SliceHoldsInfo.of_holds (tgt :=
      ⟨homeIn t.base.run t.base.scope, t.base.fst, t.spec.pairSlot, t.spec.exclusive, t.spec.elem,
        t.array, t.start, t.len⟩)
      h.holds
  have hInside := hSh.inside
  have hTyEq := hSh.tyEq
  have hHomeEq := hSh.homeEq
  have hWr := hSh.writable
  have hPtrVal := hSh.ptrVal
  have hIvLt := h.idxLt
  dsimp only at hInside hTyEq hHomeEq hWr hPtrVal
  have hSel :
    selAddr width shData.home.ty shData.home.addr [t.start + t.base.idxVal] =
      some
        (shData.home.addr + (t.start + t.base.idxVal) * Ty.size width t.spec.elem,
          t.spec.elem) := by
    simp only [hTyEq, selAddr, show t.start + t.base.idxVal < shData.count by omega, ↓reduceIte]
  have newHome :
    homeIn t.base.run t.base.scope
        { t.array with sel := t.array.sel ++ [t.start + t.base.idxVal] } =
      some
        ⟨shData.home.addr + t.start * Ty.size width t.spec.elem +
            t.base.idxVal * Ty.size width t.spec.elem,
          t.spec.elem, shData.home.writable⟩ := by
    simp only [homeIn_snoc hHomeEq, hSel, Option.map_some, Nat.add_mul, Nat.add_assoc]
  have fits := (h.baseReq.inv.pathValue newHome).1
  dsimp only at fits
  have fBelow : t.spec.pairSlot < t.base.alloc.nextSlot :=
    (h.baseReq.inv.allocated.slots t.spec.pairSlot
        (List.mem_flatMap.2
          ⟨t.cell, List.mem_of_getElem? (cellAt_index h.cellEq).2, by
            simp only [Cell.slots, ← h.placeEq, List.mem_cons, true_or]⟩)).1
  refine ⟨shData.home, hHomeEq, hWr, newHome, fBelow, ?_, ?_⟩
  · intro pos
    rw [h.baseReq.foundBase.fresh.slots t.spec.pairSlot fBelow, hPtrVal, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [h.baseReq.foundBase.fresh.slots t.spec.pairSlot fBelow, hPtrVal]
    simp only [BitVec.add_zero]

/-- Slice branch of `found_index`. -/
private theorem found_index_slice {width : Width} {b : IndexBaseCtx width} {sp : IndexSliceSpec}
    (req : IndexBaseReq b) (slReq : IndexSliceReq b sp) :
    Found b.run b.scope b.ctx b.alloc b.mid b.fst (.index b.base b.idxAtom) b.resolvedPlace sp.elem
      b.path := by
  obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind slReq.lowered
  obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 stepAddr.next
  have addrOk := stepAddr.first
  rw [req.inv.scopeWidth] at addrOk
  obtain ⟨c, hCellLoc⟩ :=
    CellLocInfo.of_locAt (tgt := ⟨b.run, b.scope, b.fst₁, b.rBase.ty, b.basePath⟩)
      (by simp [slReq.locEq]) req.foundBase.at_
  have hPlaceEq : Place.pair sp.pairSlot = c.place :=
    Option.some.inj (by simpa [slReq.locEq, cellPlaceOf] using hCellLoc.placeEq)
  have hRes := req.resolved
  cases hv : b.st.get b.basePath with
  | none => simp only [hv, reduceCtorEq] at hRes
  | some
    v =>
    have hGetRoot : b.st.get ⟨b.basePath.root, []⟩ = some v := by
      have hSel : b.basePath.sel = [] := hCellLoc.selEmpty
      have hBpEq : ({ root := b.basePath.root, sel := [] } : Path) = b.basePath := by
        cases hBp : b.basePath
        rw [hBp] at hSel
        dsimp only at hSel
        rw [hSel]
      rw [hBpEq]
      exact hv
    have holds :=
      req.inv.rootHolds (sim := ⟨b.run, b.scope, b.alloc, b.st, b.fst⟩) (look :=
        ⟨b.basePath.root, c, v⟩) hCellLoc.cellEq hGetRoot
    cases v <;> simp only [Holds, ← hPlaceEq, hCellLoc.tyEq, slReq.tyEq] at holds
    rename_i array start len
    simp only [hv] at hRes
    split at hRes <;> simp only [reduceCtorEq, Option.some.injEq] at hRes
    have hPathEq : b.path = { array with sel := array.sel ++ [start + b.idxVal] } := hRes.symm
    obtain ⟨home, hHome⟩ :=
      found_index_slice_home (t := ⟨b, sp, array, start, len, c⟩)
        ⟨req, hCellLoc.cellEq, hPlaceEq, holds, ‹b.idxVal < len›⟩
    rw [← hREq, ← hMidEq, hPathEq]
    refine
      ⟨rfl,
        found_index_step (s :=
          ⟨b.run, b.scope, b.alloc, b.afterBase, b.afterIdx, rAddr.mid, b.st, b.fst, b.fst₁, b.fst₂,
            b.rBase.code, b.icode, rAddr.val.1, b.iop, sp.elem,
            { array with sel := array.sel ++ [start + b.idxVal] }, home.writable, sp.pairSlot, 0,
            home.addr + start * Ty.size width sp.elem, b.idxVal, rAddr.val.2⟩)
          ⟨req.inv, req.growBase, req.growIdx, req.foundBase.reach, req.idxOut.reach,
            req.foundBase.fresh, req.idxOut.fresh, req.idxOut.evalEq, req.iopBelow,
            Nat.lt_of_lt_of_le hHome.fBelow req.growBase.slots, addrOk, hHome.addrEq, hHome.wordEq,
            hHome.elemHome⟩,
        fun w => ?_⟩
    obtain ⟨cell', hc', hWrEq⟩ := homeIn_rootCell hHome.homeEq
    simp only [Check.placeWritable, req.typedBase, slReq.tyEq, except_bind_ok, pure,
      Except.pure] at w
    obtain ⟨_, ⟨⟩, w⟩ := w
    have hExEq : sp.exclusive = true := Except.ok.inj w
    have hWr := hHome.writable
    rw [hExEq] at hWr
    simp only [Bool.not_true, Bool.false_or] at hWr
    exact
      ⟨cell', hc', by
        rw [hWrEq]
        exact hWr⟩

/-- Index-case bundle for `found_index`. This is data. -/
private structure IndexCase (width : Width) where
  /-- shared place-resolution case -/
  baseCase : PlaceCase width
  /-- base place -/
  base : Core.Place
  /-- index atom -/
  idxAtom : Atom

/-- Unpacks the type-checking obligations for an indexing place expression. -/
private theorem placeTy_index_ok {ctx : Check.Ctx} {base : Core.Place} {idx : Atom} {ty : Ty}
    (typed : Check.placeTy ctx (.index base idx) = .ok ty) :
    ∃ t₁, Check.placeTy ctx base = .ok t₁ ∧ ((∃ n, t₁ = .arr ty n) ∨ ∃ ex, t₁ = .slice ex ty) := by
  simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
  cases hExp : Check.expectAtom ctx idx .usize "an index" with
  | error _ => simp only [hExp, bind, Except.bind, reduceCtorEq] at typed
  | ok _ =>
    simp only [hExp, bind, Except.bind] at typed
    cases tb : Check.placeTy ctx base with
    | error _ => simp only [tb, reduceCtorEq] at typed
    | ok t₁ =>
      simp only [tb] at typed
      cases t₁ with
      | arr elem
        n =>
        have hEq : elem = ty := by simpa only [pure, Except.pure, Except.ok.injEq] using typed
        subst hEq
        exact ⟨.arr elem n, rfl, .inl ⟨n, rfl⟩⟩
      | slice ex
        elem =>
        have hEq : elem = ty := by simpa only [pure, Except.pure, Except.ok.injEq] using typed
        subst hEq
        exact ⟨.slice ex elem, rfl, .inr ⟨ex, rfl⟩⟩
      | _ => simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at typed

/-- An index resolves to the element's address, computed from the address of the array, or the
address of a slice's first element, by `indexAddr`. -/
private theorem found_index {width : Width} {ic : IndexCase width}
    (inv :
      Inv ic.baseCase.sim.run ic.baseCase.sim.scope ic.baseCase.sim.alloc ic.baseCase.sim.st
        ic.baseCase.sim.fst)
    (h :
      Resolves ic.baseCase.sim.scope ic.baseCase.ctx ic.baseCase.sim.st ic.baseCase.sim.alloc
        (.index ic.base ic.idxAtom) ic.baseCase.resolved ic.baseCase.mid ic.baseCase.ty
        ic.baseCase.path)
    (ih :
      BaseFound ic.baseCase.sim.run ic.baseCase.sim.scope ic.baseCase.ctx ic.baseCase.sim.st
        ic.baseCase.sim.alloc ic.baseCase.sim.fst ic.base) :
    Found ic.baseCase.sim.run ic.baseCase.sim.scope ic.baseCase.ctx ic.baseCase.sim.alloc
      ic.baseCase.mid ic.baseCase.sim.fst (.index ic.base ic.idxAtom) ic.baseCase.resolved
      ic.baseCase.ty ic.baseCase.path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  simp only [resolvePlace] at lowered
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind lowered
  obtain ⟨rIdx, stepIdx⟩ := BindStep.of_bind stepBase.next
  simp only [Core.Place.resolve] at resolved
  split at resolved
  case h_2 => simp only [reduceCtorEq] at resolved
  rename_i bp iv hb hi
  obtain ⟨t₁, tb, hShape⟩ := placeTy_index_ok typed
  have hBase := ih ⟨stepBase.first, tb, hb⟩
  have hTy₁ := hBase.ty
  obtain ⟨fst₁, fb⟩ := hBase.found
  have g₁ := grows_resolve stepBase.first
  have g₂ := grows_atomOp stepIdx.first
  rw [inv.scopeWidth] at hi
  have inv₁ := (fb.fresh.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fst₂, idxOut⟩ :=
    atomOperand_usize (c :=
      ⟨⟨ic.baseCase.sim.run, ic.baseCase.sim.scope, rBase.mid, ic.baseCase.sim.st, fst₁⟩,
        ic.idxAtom, rIdx.mid, rIdx.val.1, rIdx.val.2, iv⟩)
      inv₁ stepIdx.first hi
  have hReq :
    IndexBaseReq
      ⟨ic.baseCase.sim.run, ic.baseCase.sim.scope, ic.baseCase.ctx, ic.baseCase.sim.alloc,
        rBase.mid, rIdx.mid, ic.baseCase.mid, ic.baseCase.sim.st, ic.baseCase.sim.fst, fst₁, fst₂,
        ic.base, ic.idxAtom, rBase.val, rIdx.val.1, rIdx.val.2, ic.baseCase.resolved, bp, iv,
        ic.baseCase.path⟩ :=
    ⟨inv, fb, by
      rw [hTy₁]
      exact tb, hBase.writable, g₁, g₂, idxOut, fun k hk => by
      have hStep := stepIdx.first
      dsimp only at hk
      rw [show rIdx.val = (rIdx.val.1, .slot k) from Prod.ext rfl hk] at hStep
      exact
        atomOperand_below (c :=
          ⟨ic.baseCase.sim.run, ic.baseCase.sim.scope, rBase.mid, ic.baseCase.sim.st, fst₁⟩) inv₁
          ⟨ic.idxAtom, rIdx.val.1, k, rIdx.mid⟩ hStep,
      hi, resolved⟩
  have rest := stepIdx.next
  rcases hShape with ⟨n, rfl⟩ | ⟨ex, rfl⟩
  · cases hLoc : rBase.val.loc with
    | mem a o =>
      rw [hTy₁, hLoc] at rest
      exact found_index_arr (sp := ⟨ic.baseCase.ty, n, a, o⟩) hReq ⟨hTy₁, hLoc, rest⟩
    | none
    | slot _
    | pair _ => simp only [hTy₁, hLoc, M.refuse_ok] at rest
  · cases hLoc : rBase.val.loc with
    | pair f =>
      rw [hTy₁, hLoc] at rest
      exact found_index_slice (sp := ⟨ex, ic.baseCase.ty, f⟩) hReq ⟨hTy₁, hLoc, rest⟩
    | none
    | slot _
    | mem _ _ => simp only [hTy₁, hLoc, M.refuse_ok] at rest

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
public theorem resolvePlace_found {width : Width} {c : InvStateCtx width} {ctx : Check.Ctx}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (agrees : Agrees c.scope ctx) :
    ∀ p : Core.Place, BaseFound c.run c.scope ctx c.state c.alloc c.flatState p
  | .var _, r, mid, t, path, h =>
    found_var (pc := ⟨⟨c.run, c.scope, c.alloc, c.state, c.flatState⟩, ctx, r, mid, t, path⟩) inv
      agrees h
  | .field base k, r, mid, t, path, h =>
    found_field (fc :=
      ⟨⟨⟨c.run, c.scope, c.alloc, c.state, c.flatState⟩, ctx, r, mid, t, path⟩, base, k⟩) inv h
      (resolvePlace_found inv agrees base)
  | .index base i, r, mid, t, path, h =>
    found_index (ic :=
      ⟨⟨⟨c.run, c.scope, c.alloc, c.state, c.flatState⟩, ctx, r, mid, t, path⟩, base, i⟩) inv h
      (resolvePlace_found inv agrees base)
  | .deref base, r, mid, t, path, h =>
    found_deref (pc := ⟨⟨c.run, c.scope, c.alloc, c.state, c.flatState⟩, ctx, r, mid, t, path⟩) inv
      h (resolvePlace_found inv agrees base)

/-- A term on a place resolves the place after its tick as `resolvePlace_found` says, when Core
resolves it before the tick. -/
-- readability-allow: binders (public LowerSimPlace API called by LowerSimMatch)
public theorem Before.placeFound {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {e : Exp} {st : State} {fst : Flat.State width.bits} (before : Before run low chk e st fst)
    {p : Core.Place} {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (lowered : resolvePlace low.scope p low.before = .ok (r, mid))
    (typed : Check.placeTy chk.ctx p = .ok t) (resolved : p.resolve run.core.width st = some path) :
    Found run low.scope chk.ctx low.before mid { fst with cost := fst.cost + 1 } p r t path :=
  resolvePlace_found (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
    before.inv.tick before.agrees p
    ⟨lowered, typed, by
      rw [before.inv.runOk.coreWidth] at resolved
      rw [before.inv.scopeWidth]
      exact (Core.Place.resolve_addSteps _ st 1 p).trans resolved⟩

/-- Parameters for `holds_arr` and `holds_slice`. This is data. -/
private structure CellHoldsCtx (width : Width) where
  /-- path-to-home map -/
  homeOf : Path → Option PathHome
  /-- Flat machine state -/
  fst : Flat.State width.bits
  /-- cell holding the value -/
  cell : Cell
  /-- Core value held by the cell -/
  val : Val

/-- A cell of an array type holds the array's elements, as many as its type says. -/
private theorem holds_arr {width : Width} {c : CellHoldsCtx width} {elem : Ty} {n : Nat}
    (hTy : c.cell.ty = .arr elem n) (holds : Holds width c.homeOf c.fst c.cell c.val) :
    ∃ elems, c.val = .agg elems ∧ elems.length = n := by
  cases hCell : c.cell with
  | mk cty place writable =>
    rw [hCell] at hTy holds
    simp only at hTy
    subst hTy
    cases place with
    | none => cases holds.1
    | pair _ => cases holds
    | slot _ =>
      obtain ⟨_, w, hW⟩ := holds
      cases c.val <;> cases hW.1
    | mem _ =>
      obtain ⟨bytes, enc, -⟩ := holds
      cases hVal : c.val with
      | agg elems =>
        rw [hVal] at enc
        simp only [Ty.encodeIn] at enc
        by_cases hLen : elems.length = n
        · exact ⟨elems, rfl, hLen⟩
        · simp [hLen] at enc
      | _ =>
        rw [hVal] at enc
        simp only [Ty.encodeIn] at enc
        cases enc

/-- Unpacked slice value and cell place from `holds_slice`. This is data. -/
private structure HeldSliceData where
  /-- pointer slot of the pair -/
  ptrSlot : Nat
  /-- underlying array path -/
  array : Path
  /-- start element index -/
  start : Nat
  /-- slice length -/
  len : Nat

/-- Proof that a slice cell holds `d`. Proof-only evidence. -/
private structure HeldSlice {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (place : Place) (v : Val)
    (d : HeldSliceData) : Prop where
  /-- cell lives in pair `d.ptrSlot` -/
  placeEq : place = .pair d.ptrSlot
  /-- value is `.slice d.array d.start d.len` -/
  valEq : v = .slice d.array d.start d.len
  /-- pair of slots holds the slice -/
  holds : SliceHolds width homeOf fst d.ptrSlot ex elem d.array d.start d.len

/-- A cell of a slice type holds a slice in its pair of slots. -/
private theorem holds_slice {width : Width} {c : CellHoldsCtx width} {ex : Bool} {elem : Ty}
    (hTy : c.cell.ty = .slice ex elem) (holds : Holds width c.homeOf c.fst c.cell c.val) :
    ∃ d, HeldSlice c.homeOf c.fst ex elem c.cell.place c.val d := by
  cases hCell : c.cell with
  | mk cty place writable =>
    rw [hCell] at hTy holds
    simp only at hTy
    subst hTy
    cases place with
    | none => cases holds.1
    | mem _ =>
      obtain ⟨bytes, enc, -⟩ := holds
      cases c.val <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
    | slot _ =>
      obtain ⟨_, w, hW⟩ := holds
      cases c.val <;> cases hW.1
    | pair f =>
      cases hVal : c.val with
      | slice array start len =>
        rw [hVal] at holds
        exact ⟨⟨f, array, start, len⟩, rfl, rfl, holds⟩
      | _ =>
        rw [hVal] at holds
        cases holds

/-! ## Reading a place -/

/-- Target parameters for `locAt_srcOk`. This is data. -/
private structure SrcOkTarget (width : Width) where
  /-- simulation state -/
  sim : SimState width
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- type of the resolved place -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- Core value at `path` -/
  val : Val
  /-- resolved location -/
  loc : Loc

/-- Hypotheses for the memory-location branch of `locAt_srcOk`. Proof-only evidence. -/
private structure SrcOkMemReq {width : Width} (t : SrcOkTarget width) (addr off : Nat) : Prop where
  /-- simulation invariant at the starting state -/
  inv : Inv t.sim.run t.sim.scope t.sim.alloc t.sim.st t.sim.fst
  /-- resolved memory location holds the place -/
  at_ : LocAt t.sim.run t.sim.scope t.sim.fst t.ty t.path (.mem addr off)
  /-- location slots lie below `t.mid.nextSlot` and outside hidden slots -/
  below : ∀ n ∈ locSlots (.mem addr off), n < t.mid.nextSlot ∧ n ∉ hiddenSlots t.sim.scope
  /-- Core state lookup yields `t.val` -/
  getEq : t.sim.st.get t.path = some t.val

/-- Memory-location branch of `locAt_srcOk`. -/
private theorem locAt_srcOk_mem {width : Width} {t : SrcOkTarget width} {a o : Nat}
    (req : SrcOkMemReq t a o) :
    SrcOk t.sim.run t.sim.scope t.mid t.sim.fst t.ty t.val (Loc.mem a o).src := by
  have inv := req.inv
  have at_ := req.at_
  have below := req.below
  have getEq := req.getEq
  obtain ⟨home, hLocInfo⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨t.sim.run, t.sim.scope, t.sim.fst, t.ty, t.path⟩) at_
  obtain ⟨pv, hPv⟩ := PathValInfo.of_home inv hLocInfo.homeEq
  have hValEq : t.val = pv.val := Option.some.inj (getEq.symm.trans hPv.getEq)
  have hTyEq : home.ty = t.ty := hLocInfo.tyEq
  have len := Ty.encodeIn_length width _ home.ty pv.val pv.bytes hPv.enc
  have hLen : pv.bytes.length = t.ty.size width := by
    rw [← hTyEq]
    exact len
  have hAddr : 0 < t.ty.size width → (t.sim.fst.frame.slots a).toNat + o = home.addr :=
    hLocInfo.addrEq
  have hFits :
    0 < t.ty.size width →
      (t.sim.fst.frame.slots a).toNat + o + pv.bytes.length ≤ 2 ^ width.bits := by
    intro pos
    rw [hAddr pos, len]
    exact hPv.fits
  have hBelow : ∀ n ∈ srcSlots (Loc.mem a o).src, n < t.mid.nextSlot := by
    intro n hn
    simp only [Loc.src, srcSlots] at hn
    exact (below n (by simp [locSlots, hn])).1
  have hReadable :
    t.sim.fst.mem.readable ((t.sim.fst.frame.slots a).toNat + o) pv.bytes.length = true := by
    rcases Nat.eq_zero_or_pos pv.bytes.length with zero | pos
    · simp [zero, Memory.readable]
    · rw [hAddr (by omega), len]
      exact inv.homeReadable hLocInfo.homeEq
  have hRead :
    t.sim.fst.mem.readBytes ((t.sim.fst.frame.slots a).toNat + o) pv.bytes.length = pv.bytes := by
    rcases Nat.eq_zero_or_pos pv.bytes.length with zero | pos
    · rw [List.eq_nil_of_length_eq_zero zero]
      simp [Memory.readBytes]
    · rw [hAddr (by omega)]
      exact hPv.read
  rw [hValEq, ← hTyEq]
  refine
    ⟨⟨pv.bytes, hPv.enc, fun pos => hFits (by omega), hReadable, hRead⟩, hBelow, by simp [Loc.src],
      fun t' o' h => ?_⟩
  cases h
  exact
    ⟨t.path, home, hLocInfo.homeEq, rfl, fun pos =>
      hAddr
        (by
          rw [← hTyEq]
          exact pos)⟩

/-- The value at a resolved place is where its location says, as a source to copy from. -/
private theorem locAt_srcOk {width : Width} {t : SrcOkTarget width}
    (inv : Inv t.sim.run t.sim.scope t.sim.alloc t.sim.st t.sim.fst)
    (at_ : LocAt t.sim.run t.sim.scope t.sim.fst t.ty t.path t.loc)
    (below : ∀ n ∈ locSlots t.loc, n < t.mid.nextSlot ∧ n ∉ hiddenSlots t.sim.scope)
    (getEq : t.sim.st.get t.path = some t.val) :
    SrcOk t.sim.run t.sim.scope t.mid t.sim.fst t.ty t.val t.loc.src := by
  cases hLoc : t.loc with
  | mem a o =>
    rw [hLoc] at at_ below
    exact locAt_srcOk_mem ⟨inv, at_, below, getEq⟩
  | none
  | slot _ =>
    rw [hLoc] at at_ below
    obtain ⟨c, hCellLoc⟩ :=
      CellLocInfo.of_locAt (tgt := ⟨t.sim.run, t.sim.scope, t.sim.fst, t.ty, t.path⟩) (by simp) at_
    have hGetRoot : t.sim.st.get ⟨t.path.root, []⟩ = some t.val := by
      have hSel : t.path.sel = [] := hCellLoc.selEmpty
      have hPEq : ({ root := t.path.root, sel := [] } : Path) = t.path := by
        cases hP : t.path
        rw [hP] at hSel
        dsimp only at hSel
        rw [hSel]
      rw [hPEq]
      exact getEq
    have holds := inv.rootHolds (look := ⟨t.path.root, c, t.val⟩) hCellLoc.cellEq hGetRoot
    have hPlaceEq : _ = c.place := Option.some.inj hCellLoc.placeEq
    have hTyEq : c.ty = t.ty := hCellLoc.tyEq
    have hBelow : ∀ n ∈ srcSlots t.loc.src, n < t.mid.nextSlot := by
      intro n hn
      rw [hLoc] at hn
      simp only [Loc.src, srcSlots] at hn
      exact (below n (by simp only [locSlots, hn])).1
    rw [← hTyEq]
    exact
      ⟨by simpa only [Loc.src, SrcAt, Holds, ← hPlaceEq, Flat.Operand.eval] using holds, by
        simpa only [hLoc] using hBelow, fun _ h => by simp only [Loc.src, reduceCtorEq] at h,
        fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
  | pair f =>
    rw [hLoc] at at_ below
    obtain ⟨c, hCellLoc⟩ :=
      CellLocInfo.of_locAt (tgt := ⟨t.sim.run, t.sim.scope, t.sim.fst, t.ty, t.path⟩) (by simp) at_
    have hGetRoot : t.sim.st.get ⟨t.path.root, []⟩ = some t.val := by
      have hSel : t.path.sel = [] := hCellLoc.selEmpty
      have hPEq : ({ root := t.path.root, sel := [] } : Path) = t.path := by
        cases hP : t.path
        rw [hP] at hSel
        dsimp only at hSel
        rw [hSel]
      rw [hPEq]
      exact getEq
    have holds := inv.rootHolds (look := ⟨t.path.root, c, t.val⟩) hCellLoc.cellEq hGetRoot
    have hPlaceEq : Place.pair f = c.place := Option.some.inj hCellLoc.placeEq
    have hTyEq : c.ty = t.ty := hCellLoc.tyEq
    have hBelow : ∀ n ∈ srcSlots (Loc.pair f).src, n < t.mid.nextSlot := by
      intro n hn
      simp only [Loc.src, srcSlots] at hn
      exact (below n (by simp only [locSlots, hn])).1
    rw [← hTyEq]
    refine
      ⟨by simpa only [Loc.src, SrcAt, Holds, ← hPlaceEq] using holds, hBelow, fun g hg => ?_,
        fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
    cases hg
    exact
      ⟨c, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, by
        simp only [Cell.slots, ← hPlaceEq, List.mem_cons, true_or], by
        simp only [Cell.slots, ← hPlaceEq, List.mem_cons, true_or, or_true]⟩

/-- The destination slot of `indexAddr` is at or above `a.nextSlot`. -/
private theorem indexAddr_slot {base idx : Flat.Operand} {sz : Nat} {a a' : Alloc} {c : Flat.Stmt}
    {t : Nat} (h : indexAddr base idx sz a = .ok ((c, t), a')) : a.nextSlot ≤ t := by
  simp only [indexAddr] at h
  obtain ⟨r1, step1⟩ := BindStep.of_bind h
  obtain ⟨hSlot1, hMid1⟩ := freshSlot_ok.1 step1.first
  have rest := step1.next
  split at rest
  · obtain ⟨hPair, _⟩ := M.pure_ok.1 rest
    rw [← (Prod.mk.inj hPair).2, hSlot1]
    exact Nat.le_refl _
  · obtain ⟨r2, step2⟩ := BindStep.of_bind rest
    obtain ⟨hPair, _⟩ := M.pure_ok.1 step2.next
    rw [← (Prod.mk.inj hPair).2, hSlot1]
    exact Nat.le_refl _

/-- Environment for `resolvePlace_mem_slot`. This is data. -/
private structure MemSlotEnv (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- slot being checked -/
  slot : Nat

/-- Allocator and resolved-place arguments for `resolvePlace_mem_slot`. This is data. -/
private structure MemSlotArgs where
  /-- allocator before `resolvePlace` -/
  alloc : Alloc
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- resolved place -/
  resolved : Resolved

/-- Evidence for `resolvePlace_mem_slot`. Proof-only evidence. -/
private structure MemSlotReq {width : Width} (env : MemSlotEnv width) (q : Core.Place)
    (a : MemSlotArgs) : Prop where
  /-- `resolvePlace` succeeded -/
  resolved : resolvePlace env.scope q a.alloc = .ok (a.resolved, a.mid)
  /-- `env.slot` appears in `a.resolved.loc` -/
  inLoc : env.slot ∈ locSlots a.resolved.loc
  /-- `env.slot` was allocated before `resolvePlace` -/
  ltBefore : env.slot < a.alloc.nextSlot

/-- Variable case of `resolvePlace_mem_slot`. -/
private theorem resolvePlace_mem_slot_var {width : Width} {env : MemSlotEnv width} {a : MemSlotArgs}
    {idx : Nat} (hsw : env.scope.width = width) (req : MemSlotReq env (.var idx) a) :
    ∃ c ∈ cellsOf env.run env.scope, env.slot ∈ c.slots := by
  have hq := req.resolved
  have hIn := req.inLoc
  have hLt := req.ltBefore
  cases hv : env.scope.vars[idx]? with
  | none => simp [resolvePlace, hv] at hq
  | some var =>
    simp only [resolvePlace, hv] at hq
    cases home : var.home with
    | none =>
      simp only [home, M.pure_ok] at hq
      obtain ⟨hResEq, _⟩ := hq
      rw [← hResEq] at hIn
      simp [locSlots] at hIn
    | frame _ =>
      simp only [home] at hq
      obtain ⟨r1, step1⟩ := BindStep.of_bind hq
      obtain ⟨hSlot1, _⟩ := freshSlot_ok.1 step1.first
      obtain ⟨hResEq, _⟩ := M.pure_ok.1 step1.next
      rw [← hResEq, hSlot1] at hIn
      simp only [locSlots, List.mem_singleton] at hIn
      omega
    | slot s =>
      cases hty : var.ty with
      | scalar sc =>
        simp only [home, hty, hsw] at hq
        by_cases hw : Ty.isWide width (.scalar sc) = true
        · simp only [hw, ↓reduceIte] at hq
          obtain ⟨hResEq, _⟩ := M.pure_ok.1 hq
          rw [← hResEq] at hIn
          refine ⟨varCell width env.run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
          simp only [varCell, home, hty, hw, ↓reduceIte, Cell.slots, locSlots] at hIn ⊢
          exact hIn
        · have hw' : Ty.isWide width (.scalar sc) = false := Bool.eq_false_iff.2 hw
          simp only [hw', Bool.false_eq_true, ↓reduceIte] at hq
          obtain ⟨hResEq, _⟩ := M.pure_ok.1 hq
          rw [← hResEq] at hIn
          refine ⟨varCell width env.run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
          simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, Cell.slots,
            locSlots] at hIn ⊢
          exact hIn
      | _ =>
        simp only [home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte] at hq
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 hq
        rw [← hResEq] at hIn
        refine ⟨varCell width env.run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
        simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte, Cell.slots,
          locSlots] at hIn ⊢
        exact hIn

/-- Evidence for the index case of `resolvePlace_mem_slot`. Proof-only evidence. -/
private structure MemSlotIndexReq {width : Width} (env : MemSlotEnv width) (base : Core.Place)
    (idxAtom : Atom) (a : MemSlotArgs) : Prop where
  /-- index resolution hypotheses -/
  step : MemSlotReq env (.index base idxAtom) a
  /-- inductive hypothesis on `base` -/
  ih :
    ∀ {a' : MemSlotArgs},
      MemSlotReq env base a' → ∃ c ∈ cellsOf env.run env.scope, env.slot ∈ c.slots

/-- Index case of `resolvePlace_mem_slot`. -/
private theorem resolvePlace_mem_slot_index {width : Width} {env : MemSlotEnv width}
    {a : MemSlotArgs} {base : Core.Place} {i : Atom} (indexReq : MemSlotIndexReq env base i a) :
    ∃ c ∈ cellsOf env.run env.scope, env.slot ∈ c.slots := by
  have req := indexReq.step
  have ih := @indexReq.ih
  have hq := req.resolved
  have hIn := req.inLoc
  have hLt := req.ltBefore
  simp only [resolvePlace] at hq
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind hq
  obtain ⟨rIdx, stepIdx⟩ := BindStep.of_bind stepBase.next
  have g₁₂ := (grows_resolve stepBase.first).trans (grows_atomOp stepIdx.first)
  have rest := stepIdx.next
  cases hTy : rBase.val.ty with
  | arr _ _ =>
    cases hLoc : rBase.val.loc with
    | none
    | slot _
    | pair _ => simp [hTy, hLoc] at rest
    | mem _ _ =>
      simp only [hTy, hLoc] at rest
      cases i <;> simp only [] at rest <;>
        first
        | ( obtain ⟨hResEq, _⟩ := M.pure_ok.1 rest
            rw [← hResEq] at hIn
            exact
              ih (a' := ⟨a.alloc, rBase.mid, rBase.val⟩)
                ⟨stepBase.first, by simpa [hLoc, locSlots] using hIn, hLt⟩)
        | ( obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind rest
            obtain ⟨hResEq, _⟩ := M.pure_ok.1 stepAddr.next
            have hge : rIdx.mid.nextSlot ≤ rAddr.val.2 := indexAddr_slot stepAddr.first
            rw [← hResEq] at hIn
            simp only [locSlots, List.mem_singleton] at hIn
            have := g₁₂.slots
            omega)
  | slice _ _ =>
    cases hLoc : rBase.val.loc with
    | none
    | slot _
    | mem _ _ => simp [hTy, hLoc] at rest
    | pair _ =>
      simp only [hTy, hLoc] at rest
      obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind rest
      obtain ⟨hResEq, _⟩ := M.pure_ok.1 stepAddr.next
      have hge : rIdx.mid.nextSlot ≤ rAddr.val.2 := indexAddr_slot stepAddr.first
      rw [← hResEq] at hIn
      simp only [locSlots, List.mem_singleton] at hIn
      have := g₁₂.slots
      omega
  | _ => simp [hTy] at rest

/-- If `resolvePlace` returns a location using a slot allocated before `resolvePlace`, that slot
belongs to a cell in `cellsOf env.run env.scope`. -/
private theorem resolvePlace_mem_slot {width : Width} {env : MemSlotEnv width}
    (hsw : env.scope.width = width) (q : Core.Place) {a : MemSlotArgs} (req : MemSlotReq env q a) :
    ∃ c ∈ cellsOf env.run env.scope, env.slot ∈ c.slots := by
  have hq := req.resolved
  have hIn := req.inLoc
  have hLt := req.ltBefore
  match q with
  | .var idx => exact resolvePlace_mem_slot_var hsw req
  | .deref base =>
    simp only [resolvePlace] at hq
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind hq
    have g₁ := grows_resolve stepBase.first
    have rest := stepBase.next
    cases hTy : rBase.val.ty with
    | ref _ _ =>
      cases hLoc : rBase.val.loc with
      | none
      | pair _ => simp [hTy, hLoc] at rest
      | slot s =>
        simp only [hTy, hLoc] at rest
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 rest
        rw [← hResEq] at hIn
        exact
          resolvePlace_mem_slot hsw base (a := ⟨a.alloc, rBase.mid, rBase.val⟩)
            ⟨stepBase.first, by simpa [hLoc, locSlots] using hIn, hLt⟩
      | mem _ _ =>
        simp only [hTy, hLoc] at rest
        obtain ⟨rW, stepW⟩ := BindStep.of_bind rest
        obtain ⟨rT, stepT⟩ := BindStep.of_bind stepW.next
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 stepT.next
        obtain ⟨_, hMidW⟩ := accessOf_ok stepW.first
        obtain ⟨hSlotEq, _⟩ := freshSlot_ok.1 stepT.first
        rw [← hResEq, hSlotEq, hMidW] at hIn
        simp only [locSlots, List.mem_singleton] at hIn
        have := g₁.slots
        omega
    | _ => simp [hTy] at rest
  | .field base k =>
    simp only [resolvePlace] at hq
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind hq
    have rest := stepBase.next
    cases hTy : rBase.val.ty with
    | struct fields =>
      cases hLoc : rBase.val.loc with
      | none
      | slot _
      | pair _ => simp [hTy, hLoc] at rest
      | mem addr _ =>
        simp only [hTy, hLoc] at rest
        cases hget : fields.get? k <;> simp only [hget, M.refuse_ok] at rest
        cases hoff : (TyList.fieldOffsets env.scope.width fields)[k]? <;>
          simp only [hoff, M.refuse_ok] at rest
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 rest
        rw [← hResEq] at hIn
        exact
          resolvePlace_mem_slot hsw base (a := ⟨a.alloc, rBase.mid, rBase.val⟩)
            ⟨stepBase.first, by simpa [hLoc, locSlots] using hIn, hLt⟩
    | _ => simp [hTy] at rest
  | .index base i =>
    exact resolvePlace_mem_slot_index ⟨req, fun req' => resolvePlace_mem_slot hsw base req'⟩

/-- Context for `read_pairApart`. This is data. -/
private structure ReadPairCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- place being read -/
  place : Core.Place
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  mid : Alloc

/-- Disjointness between a resolved place's source slots and a pair destination. -/
private theorem read_pairApart {width : Width} {c : ReadPairCtx width}
    (before : Before c.run c.low c.chk (.read c.place) c.st c.fst)
    (chkTy : c.chk.ty = some c.resolved.ty)
    (hRes : resolvePlace c.low.scope c.place c.low.before = .ok (c.resolved, c.mid)) :
    (∀ lo hi g, c.resolved.loc.src = .wide lo hi → c.low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.resolved.loc.src = .mem a o → c.low.dest = .pair g → a ≠ g) := by
  refine
    ⟨fun lo hi g h _ => by cases hloc : c.resolved.loc <;> simp [hloc, Loc.src] at h,
      fun a o g hs hd => ?_⟩
  have hgOld : g < c.low.before.nextSlot :=
    ((before.start chkTy).dest.below g (by simp [hd, destSlots])).1
  have hgFresh : ∀ d ∈ cellsOf c.run c.low.scope, g ∉ d.slots := fun d hd' =>
    (before.start chkTy).dest.fresh.1 g (by simp [hd, destSlots]) d hd'
  have haIn : a ∈ locSlots c.resolved.loc := by
    cases hr : c.resolved.loc <;> simp [hr, Loc.src] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      simp [locSlots]
  intro heq
  subst heq
  obtain ⟨d, hd', hmem⟩ :=
    resolvePlace_mem_slot (env := ⟨c.run, c.low.scope, a⟩) before.inv.scopeWidth c.place (a :=
      ⟨c.low.before, c.mid, c.resolved⟩) ⟨hRes, haIn, hgOld⟩
  exact hgFresh d hd' hmem

/-- Context for the wide-scalar pair-location branch of `read_sim`. This is data. -/
private structure ReadWideCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- Flat state before the expression -/
  fst : Flat.State width.bits
  /-- Flat state after resolving the place -/
  fst₁ : Flat.State width.bits
  /-- place being read -/
  place : Core.Place
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- copy code -/
  copyCode : Flat.Stmt
  /-- read value -/
  val : Val
  /-- base slot of the pair -/
  slot : Nat
  /-- wide scalar type -/
  scalar : Scalar

/-- Evidence for `read_sim_wide_pair`. Proof-only evidence. -/
private structure ReadWideReq {width : Width} (w : ReadWideCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before w.run w.low w.chk (.read w.place) w.st w.fst
  /-- checked type is `some (.scalar w.scalar)` -/
  chkTy : w.chk.ty = some (.scalar w.scalar)
  /-- resolved location is `.pair w.slot` -/
  locEq : w.resolved.loc = .pair w.slot
  /-- resolved type is `.scalar w.scalar` -/
  tyEq : w.resolved.ty = .scalar w.scalar
  /-- scalar is wide for `width` -/
  isWide : Ty.isWide width (.scalar w.scalar) = true
  /-- source holds `w.val` -/
  src : SrcOk w.run w.low.scope w.mid w.fst₁ (.scalar w.scalar) w.val w.resolved.loc.src
  /-- destination is ready to store -/
  ready : StoreReady w.run w.low.scope w.mid w.st.tick w.fst₁ (.scalar w.scalar) w.low.dest
  /-- wide copy lowered to `w.copyCode` -/
  copyOk :
    copy width (.scalar w.scalar) (.wide (.slot w.slot) (.slot (w.slot + 1))) w.low.dest w.mid =
      .ok (w.copyCode, w.low.after)

/-- Post-state of `read_sim_wide_pair`. Proof-only evidence. -/
private structure ReadWideOut {width : Width} (w : ReadWideCtx width) (fst₂ : Flat.State width.bits)
    (charged : Nat) : Prop where
  /-- charged work fits in the allocator budget -/
  workLe : w.mid.work + charged ≤ w.low.after.work
  /-- copy code reaches `fst₂` with `charged` extra cost -/
  reach : Reaches w.run.flat w.copyCode w.fst₁ { fst₂ with cost := fst₂.cost + charged }
  /-- destination stores `w.val` -/
  stored : Stored (homeIn w.run w.low.scope) w.mid (.scalar w.scalar) w.val w.fst₁ fst₂ w.low.dest

/-- Unpacked wide-scalar pair-slot representation. Proof-only evidence. -/
private structure WidePairHolds {width : Width} (fst : Flat.State width.bits) (slot : Nat)
    (sc : Scalar) (num : Nat) : Prop where
  /-- scalar is wide for `width` -/
  isWide : width.bytes < sc.bytes width
  /-- scalar admits `num` -/
  admits : Ty.admits width (.scalar sc) (.scalar sc num)
  /-- low slot holds the low word -/
  loEq : fst.frame.slots slot = BitVec.ofNat width.bits (num % 2 ^ width.bits)
  /-- high slot holds the high word -/
  hiEq : fst.frame.slots (slot + 1) = BitVec.ofNat width.bits (num / 2 ^ width.bits)

/-- Handles the wide-scalar `.pair n` copy case of `read_sim`. -/
private theorem read_sim_wide_pair {width : Width} {w : ReadWideCtx width} (req : ReadWideReq w) :
    ∃ fst₂ charged, ReadWideOut w fst₂ charged := by
  have hw' : width.bytes < w.scalar.bytes width := by simpa [Ty.isWide] using req.isWide
  cases hv : w.val with
  | scalar s' num =>
    have holdsW := req.src.holds
    simp only [req.locEq, Loc.src, SrcAt, Holds, hv] at holdsW
    obtain ⟨hSEq, hWideRaw⟩ := holdsW
    subst hSEq
    have hWide : WidePairHolds w.fst₁ w.slot w.scalar num := by
      revert hWideRaw
      simpa only [and_imp] using @WidePairHolds.mk width w.fst₁ w.slot w.scalar num
    obtain ⟨c, hc, hSlots⟩ := req.src.pairCell w.slot (by simp [req.locEq, Loc.src])
    let srcW :
      SrcOk w.run w.low.scope w.mid w.fst₁ (.scalar w.scalar) (.scalar w.scalar num)
        (.wide (.slot w.slot) (.slot (w.slot + 1))) :=
      { holds := ⟨w.scalar, num, rfl, rfl, hw', hWide.admits, hWide.loEq, hWide.hiEq⟩
        below := fun k hk => by
          simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
          rcases hk with rfl | rfl <;>
            exact req.src.below _ (by simp [req.locEq, Loc.src, srcSlots])
        pairCell := fun _ h => by cases h
        memHome := fun _ _ h => by cases h }
    have pairApartW :
      (∀ lo hi g,
          Src.wide (.slot w.slot) (.slot (w.slot + 1)) = .wide lo hi →
            w.low.dest = .pair g → hi ≠ .slot g) ∧
        (∀ a o g,
          Src.wide (.slot w.slot) (.slot (w.slot + 1)) = .mem a o → w.low.dest = .pair g → a ≠ g) :=
      ⟨fun lo hi g h1 hd => by
        cases h1
        have hgFresh := (req.before.start req.chkTy).dest.fresh.1 g (by simp [hd, destSlots]) c hc
        intro heq
        cases heq
        exact hgFresh hSlots.2, fun _ _ _ h => by cases h⟩
    obtain ⟨fst₂, charged, hOut⟩ :=
      copy_stored (ctx := w.run.flat) (srcW.copyReady req.ready pairApartW) req.copyOk
    exact
      ⟨fst₂, charged, hOut.1, hOut.2.1, by
        rw [hv]
        exact hOut.2.2⟩
  | _ =>
    have holdsW := req.src.holds
    simp only [req.locEq, Loc.src, SrcAt, Holds, hv] at holdsW

/-- Context for the copy-dispatch tail of `read_sim`. This is data. -/
private structure ReadCopyCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- Flat state after resolving the place -/
  fst₁ : Flat.State width.bits
  /-- place being read -/
  place : Core.Place
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- copy statement -/
  copyCode : Flat.Stmt
  /-- value read from the place -/
  val : Val

/-- Evidence for `read_sim_copy`. Proof-only evidence. -/
private structure ReadCopyReq {width : Width} (c : ReadCopyCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before c.run c.low c.chk (.read c.place) c.st c.fst
  /-- checked type matches resolved type -/
  chkTy : c.chk.ty = some c.resolved.ty
  /-- place code reaches `c.fst₁` -/
  reach₁ : Reaches c.run.flat c.resolved.code { c.fst with cost := c.fst.cost + 1 } c.fst₁
  /-- source holds `c.val` at `c.resolved.loc.src` -/
  src : SrcOk c.run c.low.scope c.mid c.fst₁ c.resolved.ty c.val c.resolved.loc.src
  /-- destination is ready to store -/
  ready : StoreReady c.run c.low.scope c.mid c.st.tick c.fst₁ c.resolved.ty c.low.dest
  /-- pair disjointness between source and destination -/
  pairApart :
    (∀ lo hi g, c.resolved.loc.src = .wide lo hi → c.low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.resolved.loc.src = .mem a o → c.low.dest = .pair g → a ≠ g)
  /-- copy lowered to `c.copyCode` -/
  copyOk :
    copy width c.resolved.ty
        (match c.resolved.loc with
        | .pair n =>
          if Ty.isWide width c.resolved.ty then .wide (.slot n) (.slot (n + 1)) else .pair n
        | loc => loc.src)
        c.low.dest c.mid =
      .ok (c.copyCode, c.low.after)

/-- Outcome of `read_sim_copy`. Proof-only evidence. -/
private structure ReadCopyOut {width : Width} (c : ReadCopyCtx width) (fst₂ : Flat.State width.bits)
    (charged : Nat) : Prop where
  /-- charged work fits within the allocator's work bound -/
  workLe : charged ≤ c.low.after.work
  /-- resolution and copy reach `fst₂` with `charged` extra cost -/
  reach :
    Reaches c.run.flat (c.resolved.code.seq c.copyCode) { c.fst with cost := c.fst.cost + 1 }
      { fst₂ with cost := fst₂.cost + charged }
  /-- destination stores `c.val` -/
  stored : Stored (homeIn c.run c.low.scope) c.mid c.resolved.ty c.val c.fst₁ fst₂ c.low.dest

/-- Dispatches the copy step of `read_sim` between wide pairs and ordinary locations. -/
private theorem read_sim_copy {width : Width} {c : ReadCopyCtx width} (req : ReadCopyReq c) :
    ∃ fst₂ charged, ReadCopyOut c fst₂ charged := by
  have copyOk := req.copyOk
  have src := req.src
  have ready := req.ready
  have chkTy := req.chkTy
  cases hr : c.resolved.loc with
  | pair n =>
    by_cases hw : Ty.isWide width c.resolved.ty = true
    · simp only [hr, hw, ↓reduceIte] at copyOk
      cases hty : c.resolved.ty with
      | scalar s =>
        simp only [hty] at hw src copyOk ready chkTy
        obtain ⟨fst₂, charged, hWideOut⟩ :=
          read_sim_wide_pair (w :=
            ⟨c.run, c.low, c.chk, c.st, c.fst, c.fst₁, c.place, c.resolved, c.mid, c.copyCode,
              c.val, n, s⟩)
            ⟨req.before, chkTy, hr, hty, hw, src, ready, copyOk⟩
        refine ⟨fst₂, charged, ?_, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_add_left _ _) hWideOut.workLe
        · exact req.reach₁.seq hWideOut.reach
        · rw [hty]
          exact hWideOut.stored
      | _ => simp [hty, Ty.isWide] at hw
    · simp only [hr, hw, Bool.false_eq_true, ↓reduceIte] at copyOk
      have copyOk' :
        copy width c.resolved.ty c.resolved.loc.src c.low.dest c.mid =
          .ok (c.copyCode, c.low.after) := by
        simpa [hr, Loc.src] using copyOk
      obtain ⟨fst₂, charged, hOut⟩ :=
        copy_stored (ctx := c.run.flat) (src.copyReady ready req.pairApart) copyOk'
      exact
        ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) hOut.1, req.reach₁.seq hOut.2.1,
          hOut.2.2⟩
  | none
  | slot _
  | mem _
    _ =>
    have copyOk' :
      copy width c.resolved.ty c.resolved.loc.src c.low.dest c.mid =
        .ok (c.copyCode, c.low.after) := by
      simpa [hr] using copyOk
    obtain ⟨fst₂, charged, hOut⟩ :=
      copy_stored (ctx := c.run.flat) (src.copyReady ready req.pairApart) copyOk'
    exact
      ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) hOut.1, req.reach₁.seq hOut.2.1, hOut.2.2⟩

/-- Reading a place copies the value at its path, which the resolved place's code leaves where
its location says, to the destination. -/
public theorem read_sim (width : Width) (p : Core.Place) : ExpSim width (.read p) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_read] at lowered
  obtain ⟨rRes, stepRes⟩ := BindStep.of_bind lowered
  obtain ⟨rCp, stepCp⟩ := BindStep.of_bind stepRes.next
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  obtain ⟨t, typedP, chkTy⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using before.typed
  simp only [Exp.eval] at eval
  split at eval <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at eval
  obtain ⟨v, hget, rfl⟩ := eval
  have hFound := before.placeFound stepRes.first typedP ‹_›
  have hTyEq := hFound.ty
  subst hTyEq
  obtain ⟨fst₁, found⟩ := hFound.found
  have src :=
    locAt_srcOk (t :=
      ⟨⟨run, low.scope, low.before, st.tick, fst₁⟩, rRes.mid, rRes.val.ty, _, v, rRes.val.loc⟩)
      (found.fresh.inv before.inv.tick) found.at_ found.below hget
  have copyOk := stepCp.first
  rw [hAfter, before.inv.scopeWidth] at copyOk
  have pairApart :=
    read_pairApart (c := ⟨run, low, chk, st, fst, p, rRes.val, rRes.mid⟩) before chkTy.symm
      stepRes.first
  have hUnit : rRes.val.ty = .unit → v = .unit := by
    intro unit
    have h := src.holds
    rw [unit] at h
    exact h.unit
  have gCp : Alloc.Grows rRes.mid low.after :=
    grows_copy width rRes.val.ty
      (match rRes.val.loc with
      | .pair n => if Ty.isWide width rRes.val.ty then .wide (.slot n) (.slot (n + 1)) else .pair n
      | loc => loc.src)
      low.dest rRes.mid rCp.val low.after copyOk
  rw [← lowCode]
  refine
    before.storesCharged chkTy.symm found.fresh ⟨grows_resolve stepRes.first, gCp⟩ hUnit
      fun ready => by
      obtain ⟨fst₂, charged, hOut⟩ :=
        read_sim_copy (c := ⟨run, low, chk, st, fst, fst₁, p, rRes.val, rRes.mid, rCp.val, v⟩)
          ⟨before, chkTy.symm, found.reach, src, ready, pairApart, copyOk⟩
      exact ⟨fst₂, charged, hOut.workLe, hOut.reach, hOut.stored⟩

/-! ## The length of a place -/

/-- The value at a resolved place is held by a cell of the place's type: its whole cell, or its
home's bytes. This is proof-only evidence. -/
private structure HeldPlace {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (ty : Ty) (loc : Loc) (v : Val) (cell : Cell) : Prop where
  /-- cell type matches `ty` -/
  tyEq : cell.ty = ty
  /-- cell holds `v` -/
  holds : Holds width (homeIn run scope) fst cell v
  /-- pair cell implies pair location -/
  pairLoc : ∀ n, cell.place = .pair n → loc = .pair n

/-- Target parameters for `locAt_holds`. This is data. -/
private structure HoldsTarget (width : Width) where
  /-- simulation state -/
  sim : SimState width
  /-- Flat state after resolving the place -/
  fst' : Flat.State width.bits
  /-- place type -/
  ty : Ty
  /-- Core path -/
  path : Path
  /-- resolved location -/
  loc : Loc
  /-- Core value at `path` -/
  val : Val

/-- Finds a cell holding the value at a resolved place. -/
private theorem locAt_holds {width : Width} {t : HoldsTarget width}
    (inv : Inv t.sim.run t.sim.scope t.sim.alloc t.sim.st t.sim.fst)
    (at_ : LocAt t.sim.run t.sim.scope t.fst' t.ty t.path t.loc)
    (get : t.sim.st.get t.path = some t.val) :
    ∃ cell, HeldPlace t.sim.run t.sim.scope t.sim.fst t.ty t.loc t.val cell := by
  cases hLoc : t.loc with
  | mem a o =>
    rw [hLoc] at at_
    obtain ⟨home, hLocInfo⟩ :=
      MemLocInfo.of_locAt (tgt := ⟨t.sim.run, t.sim.scope, t.fst', t.ty, t.path⟩) at_
    obtain ⟨pv, hPv⟩ := PathValInfo.of_home inv hLocInfo.homeEq
    have hValEq : t.val = pv.val := Option.some.inj (get.symm.trans hPv.getEq)
    rw [hValEq]
    exact
      ⟨⟨home.ty, .mem home.addr, home.writable⟩, hLocInfo.tyEq, ⟨pv.bytes, hPv.enc, hPv.read⟩,
        fun _ h => nomatch h⟩
  | none
  | slot _
  | pair _ =>
    rw [hLoc] at at_
    obtain ⟨c, hCellLoc⟩ :=
      CellLocInfo.of_locAt (tgt := ⟨t.sim.run, t.sim.scope, t.fst', t.ty, t.path⟩) (by simp) at_
    have hGetRoot : t.sim.st.get ⟨t.path.root, []⟩ = some t.val := by
      have hSel : t.path.sel = [] := hCellLoc.selEmpty
      have hPEq : ({ root := t.path.root, sel := [] } : Path) = t.path := by
        cases hP : t.path
        rw [hP] at hSel
        dsimp only at hSel
        rw [hSel]
      rw [hPEq]
      exact get
    refine
      ⟨c, hCellLoc.tyEq, inv.rootHolds (look := ⟨t.path.root, c, t.val⟩) hCellLoc.cellEq hGetRoot,
        fun n h => ?_⟩
    have hPlace := hCellLoc.placeEq
    rw [h] at hPlace
    cases hPlace <;> rfl

/-- Context for finishing a `len` expression by copying a `usize` operand. This is data. -/
private structure LenCopyCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- place whose length is taken -/
  place : Core.Place
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- copy statement -/
  copyCode : Flat.Stmt
  /-- operand holding the length -/
  op : Flat.Operand
  /-- length value -/
  lenVal : Nat

/-- Evidence for `len_sim_copy`. Proof-only evidence. -/
private structure LenCopyReq {width : Width} (c : LenCopyCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before c.run c.low c.chk (.len c.place) c.st c.fst
  /-- allocator grew through `resolvePlace` -/
  growPlace : Alloc.Grows c.low.before c.mid
  /-- copy lowered to `c.copyCode` -/
  copyOk :
    copy c.low.scope.width .usize (.word c.op) c.low.dest c.mid = .ok (c.copyCode, c.low.after)
  /-- lowered code is `.tick 1` followed by `c.copyCode` -/
  codeEq : seqs [.tick 1, c.copyCode] = c.low.code
  /-- checked type is `some .usize` -/
  chkTy : c.chk.ty = some .usize
  /-- length fits in `usize` -/
  lenLt : c.lenVal < 2 ^ width.bits
  /-- operand reads only slots below `c.mid` -/
  opBelow : ∀ k, c.op = .slot k → k < c.mid.nextSlot
  /-- operand evaluates to `c.lenVal` -/
  opEval : c.op.eval { c.fst with cost := c.fst.cost + 1 }.frame = BitVec.ofNat width.bits c.lenVal

/-- Shared copy-and-finish step of `len_sim`. -/
private theorem len_sim_copy {width : Width} {c : LenCopyCtx width} (req : LenCopyReq c) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst
        (.value (.usize c.lenVal) c.st.tick) (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  have gCp : Alloc.Grows c.mid c.low.after :=
    grows_copy c.low.scope.width .usize (.word c.op) c.low.dest c.mid c.copyCode c.low.after
      req.copyOk
  rw [← req.codeEq]
  refine
    req.before.stores req.chkTy (OnlyFresh.refl _ _) ⟨req.growPlace, gCp⟩ (by simp) fun ready => ?_
  have copyOk := req.copyOk
  rw [req.before.inv.scopeWidth] at copyOk
  have hAdmits : Ty.admits width .usize (.usize c.lenVal) := by
    simp [Ty.admits, Scalar.size, req.lenLt]
  have hWord :
    wordOf width (homeIn c.run c.low.scope) .usize (.usize c.lenVal) = some c.lenVal := by
    simp [wordOf, Scalar.bytes]
  let src :
    SrcOk c.run c.low.scope c.mid { c.fst with cost := c.fst.cost + 1 } .usize (.usize c.lenVal)
      (.word c.op) :=
    ⟨⟨hAdmits, c.lenVal, hWord, req.opEval⟩, fun k hk => by
      cases hOp : c.op <;> simp only [hOp, srcSlots, List.not_mem_nil, List.mem_singleton] at hk
      subst hk
      exact req.opBelow k hOp, by simp, by simp⟩
  exact copy_stored_flat (ctx := c.run.flat) (src.copyReady ready (by simp)) copyOk (by simp)

/-- Slice branch of `len_sim`. This is data. -/
private structure LenSliceCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- Flat state after resolving the place -/
  fst₁ : Flat.State width.bits
  /-- place whose length is taken -/
  place : Core.Place
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  mid : Alloc
  /-- holding cell -/
  cell : Cell
  /-- slice value -/
  val : Val
  /-- Core evaluation outcome -/
  out : Outcome
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty
  /-- pair slot -/
  pairSlot : Nat

/-- Evidence for `len_sim_slice`. Proof-only evidence. -/
private structure LenSliceReq {width : Width} (s : LenSliceCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before s.run s.low s.chk (.len s.place) s.st s.fst
  /-- allocator grew through `resolvePlace` -/
  growPlace : Alloc.Grows s.low.before s.mid
  /-- cell type is `.slice s.exclusive s.elem` -/
  cellTy : s.cell.ty = .slice s.exclusive s.elem
  /-- resolved location is `.pair s.pairSlot` -/
  locEq : s.resolved.loc = .pair s.pairSlot
  /-- place holds `s.val` in `s.cell` -/
  held : HeldPlace s.run s.low.scope s.fst s.resolved.ty s.resolved.loc s.val s.cell
  /-- resolved location slots are below `s.mid` -/
  below : ∀ n ∈ locSlots s.resolved.loc, n < s.mid.nextSlot ∧ n ∉ hiddenSlots s.low.scope
  /-- checked type is `some .usize` -/
  chkTy : s.chk.ty = some .usize
  /-- Core `len` evaluation on `s.val` produced `s.out` -/
  evalVal :
    (match some s.val with
      | some (.slice _ _ n) => some (Outcome.value (.usize n) s.st.tick)
      | some (.agg elems) => some (Outcome.value (.usize elems.length) s.st.tick)
      | _ => none) =
      some s.out
  /-- `lowerLen` continuation succeeded -/
  rest :
    (do
          let code ← copy s.low.scope.width .usize (.word (.slot (s.pairSlot + 1))) s.low.dest
          pure (seqs [.tick 1, code]))
        s.mid =
      .ok (s.low.code, s.low.after)

/-- Handles the slice-place branch of `len_sim`. -/
private theorem len_sim_slice {width : Width} {s : LenSliceCtx width} (req : LenSliceReq s) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨rCp, stepCp⟩ := BindStep.of_bind req.rest
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  obtain ⟨sd, hSlice⟩ :=
    holds_slice (c := ⟨homeIn s.run s.low.scope, s.fst, s.cell, s.val⟩) req.cellTy req.held.holds
  obtain ⟨_, hSh⟩ :=
    SliceHoldsInfo.of_holds (tgt :=
      ⟨homeIn s.run s.low.scope, s.fst, sd.ptrSlot, s.exclusive, s.elem, sd.array, sd.start,
        sd.len⟩)
      hSlice.holds
  have hSlotEq : s.pairSlot = sd.ptrSlot := by
    have hP := req.held.pairLoc sd.ptrSlot hSlice.placeEq
    rw [req.locEq] at hP
    exact Loc.pair.inj hP
  have hValEq : s.val = .slice sd.array sd.start sd.len := hSlice.valEq
  have hEval := req.evalVal
  rw [hValEq] at hEval
  have hOutEq : Outcome.value (.usize sd.len) s.st.tick = s.out := Option.some.inj hEval
  rw [← hOutEq]
  have hCpOk :
    copy s.low.scope.width .usize (.word (.slot (s.pairSlot + 1))) s.low.dest s.mid =
      .ok (rCp.val, s.low.after) := by
    rw [← hAfter]
    exact stepCp.first
  have hBelowLen : ∀ k, Flat.Operand.slot (s.pairSlot + 1) = .slot k → k < s.mid.nextSlot := by
    intro k hk
    cases hk
    exact
      (req.below (s.pairSlot + 1)
          (by simp only [req.locEq, locSlots, List.mem_cons, true_or, or_true])).1
  have hEvalLen :
    (Flat.Operand.slot (s.pairSlot + 1)).eval { s.fst with cost := s.fst.cost + 1 }.frame =
      BitVec.ofNat width.bits sd.len := by
    rw [hSlotEq]
    simpa using hSh.lenVal
  exact
    len_sim_copy (c :=
      ⟨s.run, s.low, s.chk, s.st, s.fst, s.place, s.mid, rCp.val, .slot (s.pairSlot + 1), sd.len⟩)
      ⟨req.before, req.growPlace, hCpOk, lowCode, req.chkTy, hSh.lenLt, hBelowLen, hEvalLen⟩

/-- Evidence for the array-place branch of `len_sim`. This is proof-only evidence. -/
private structure LenArrReq {width : Width} (s : LenSliceCtx width) (count : Nat) : Prop where
  /-- precondition before evaluating `len` -/
  before : Before s.run s.low s.chk (.len s.place) s.st s.fst
  /-- allocator grew through `resolvePlace` -/
  growPlace : Alloc.Grows s.low.before s.mid
  /-- cell type is `.arr s.elem count` -/
  cellTy : s.cell.ty = .arr s.elem count
  /-- place holds `s.val` in `s.cell` -/
  held : HeldPlace s.run s.low.scope s.fst s.resolved.ty s.resolved.loc s.val s.cell
  /-- raw type-checker range check succeeded -/
  chkTy :
    (if 2 ^ s.low.scope.width.bits ≤ count then do
        throw s!"the length {count} of an array does not fit a usize"
        pure (some Ty.usize)
      else pure (some Ty.usize)) =
      Except.ok s.chk.ty
  /-- Core `len` evaluation on `s.val` produced `s.out` -/
  evalVal :
    (match some s.val with
      | some (.slice _ _ n) => some (Outcome.value (.usize n) s.st.tick)
      | some (.agg elems) => some (Outcome.value (.usize elems.length) s.st.tick)
      | _ => none) =
      some s.out
  /-- raw `lowerLen` array continuation succeeded -/
  rest :
    (if 2 ^ s.low.scope.width.bits ≤ count then do
          refuse s!"the length {count} of an array does not fit a usize"
          let code ← copy s.low.scope.width .usize (.word (.imm count)) s.low.dest
          pure (seqs [.tick 1, code])
        else do
          let code ← copy s.low.scope.width .usize (.word (.imm count)) s.low.dest
          pure (seqs [.tick 1, code]))
        s.mid =
      .ok (s.low.code, s.low.after)

/-- Handles the array-place branch of `len_sim`. -/
private theorem len_sim_arr {width : Width} {s : LenSliceCtx width} {count : Nat}
    (req : LenArrReq s count) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have chkTy := req.chkTy
  have rest := req.rest
  by_cases hLt : count < 2 ^ s.low.scope.width.bits
  · have hNotGe : ¬(2 ^ s.low.scope.width.bits ≤ count) := by omega
    simp only [hNotGe, ↓reduceIte] at rest chkTy
    have hChkTy : some .usize = s.chk.ty := Except.ok.inj chkTy
    obtain ⟨rCp, stepCp⟩ := BindStep.of_bind rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
    obtain ⟨elems, hValEq, hLen⟩ :=
      holds_arr (c := ⟨homeIn s.run s.low.scope, s.fst, s.cell, s.val⟩) req.cellTy req.held.holds
    dsimp only at hValEq
    have hEval := req.evalVal
    rw [hValEq] at hEval
    have hOutEq : Outcome.value (.usize elems.length) s.st.tick = s.out := Option.some.inj hEval
    rw [← hOutEq, hLen]
    rw [req.before.inv.scopeWidth] at hLt
    have hCpOk :
      copy s.low.scope.width .usize (.word (.imm count)) s.low.dest s.mid =
        .ok (rCp.val, s.low.after) := by
      rw [← hAfter]
      exact stepCp.first
    exact
      len_sim_copy (c :=
        ⟨s.run, s.low, s.chk, s.st, s.fst, s.place, s.mid, rCp.val, .imm count, count⟩)
        ⟨req.before, req.growPlace, hCpOk, lowCode, hChkTy.symm, hLt, by simp, by simp⟩
  · simp only [show 2 ^ s.low.scope.width.bits ≤ count by omega, ↓reduceIte, M.bind_ok, M.refuse_ok,
      false_and, exists_false] at rest

/-- The length of an array or slice place is a number put at the destination: the array's
length as an immediate, or a slice's length from its second slot. -/
public theorem len_sim (width : Width) (p : Core.Place) : ExpSim width (.len p) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_len, lowerLen] at lowered
  obtain ⟨rRes, stepRes⟩ := BindStep.of_bind lowered
  obtain ⟨t, typedP, chkTy⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp only [reduceCtorEq] at eval
  rename_i path hres
  cases hget : st.get path with
  | none => simp only [hget, reduceCtorEq] at eval
  | some v =>
    have hFound := before.placeFound stepRes.first typedP hres
    have hTyEq := hFound.ty
    obtain ⟨fst₁, found⟩ := hFound.found
    obtain ⟨c, hHeld⟩ :=
      locAt_holds (t :=
        ⟨⟨run, low.scope, low.before, st, fst⟩, fst₁, rRes.val.ty, path, rRes.val.loc, v⟩)
        before.inv found.at_ hget
    have g₁ := grows_resolve stepRes.first
    have rest := stepRes.next
    simp only [hget] at eval
    cases hCTy : c.ty with
    | arr elem n =>
      have hRTy : rRes.val.ty = .arr elem n := hHeld.tyEq.symm.trans hCTy
      rw [hRTy] at rest
      rw [hTyEq] at hRTy
      rw [hRTy, before.agrees.width] at chkTy
      exact
        len_sim_arr (s :=
          ⟨run, low, chk, st, fst, fst₁, p, rRes.val, rRes.mid, c, v, out, false, elem, 0⟩)
          ⟨before, g₁, hCTy, hHeld, chkTy, eval, rest⟩
    | slice ex elem =>
      have hRTy : rRes.val.ty = .slice ex elem := hHeld.tyEq.symm.trans hCTy
      rw [hRTy] at rest
      cases hLoc : rRes.val.loc with
      | pair gSlot =>
        rw [hLoc] at rest
        rw [hTyEq] at hRTy
        rw [hRTy] at chkTy
        simp only [pure, Except.pure, Except.ok.injEq] at chkTy
        exact
          len_sim_slice (s :=
            ⟨run, low, chk, st, fst, fst₁, p, rRes.val, rRes.mid, c, v, out, ex, elem, gSlot⟩)
            ⟨before, g₁, hCTy, hLoc, hHeld, found.below, chkTy.symm, eval, rest⟩
      | none
      | slot _
      | mem _ _ => simp only [hLoc, M.refuse_ok] at rest
    | _ =>
      have hRTy : rRes.val.ty = c.ty := hHeld.tyEq.symm
      rw [hRTy, hCTy] at rest
      simp only [M.refuse_ok] at rest

/-! ## Borrows -/

/-- A place whose root cell may be written has a home that may be written. -/
-- readability-allow: binders (public LowerSimPlace API called by LowerSimAssign)
public theorem RootWritable.home {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : RootWritable run scope path) (hh : homeIn run scope path = some home) :
    home.writable = true := by
  obtain ⟨cell, hc', hWr⟩ := homeIn_rootCell hh
  obtain ⟨c, hc, w⟩ := h
  rw [hc] at hc'
  cases Option.some.inj hc'
  rw [← hWr]
  exact w

/-- A place the checker accepts as written may be written. -/
public theorem expectWritable_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {u : Unit}
    (h : Check.expectWritable ctx p what = .ok u) : Check.placeWritable ctx p = .ok true := by
  unfold Check.expectWritable at h
  cases hw : Check.placeWritable ctx p with
  | error e => simp only [hw, bind, Except.bind, reduceCtorEq] at h
  | ok b =>
    cases b with
    | false =>
      simp only [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Bool.false_eq_true,
        ↓reduceIte, reduceCtorEq] at h
    | true => rfl

/-- Inputs to a conditional writability check in Core's type checker. This is data. -/
public structure WriteCheck where
  /-- checker context -/
  ctx : Check.Ctx
  /-- place being checked -/
  place : Core.Place
  /-- diagnostic description passed to `expectWritable` -/
  what : String
  /-- whether exclusive writability is required -/
  exclusive : Bool

/-- The checker's test that a place may be written when `check.exclusive` holds passes, and so
does what follows it. -/
public theorem expectWritableIf_ok (check : WriteCheck) {α : Type} {k : Except String α} {r : α}
    (h :
      (if check.exclusive = true then
          Check.expectWritable check.ctx check.place check.what >>= fun _ => k
        else k) =
        .ok r) :
    (check.exclusive = true → Check.placeWritable check.ctx check.place = .ok true) ∧
      k = .ok r := by
  cases hex : check.exclusive <;> rw [hex] at h <;>
    simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok] at h
  · exact ⟨nofun, h⟩
  · obtain ⟨u, ok, rest⟩ := h
    exact ⟨fun _ => expectWritable_ok ok, rest⟩

/-- A reference's code does not depend on whether it is exclusive. -/
private theorem toDest_ref {width : Width} (e e' : Bool) (t : Ty) (dest : Dest)
    (make : Nat → Flat.Stmt) :
    toDest width (.ref e t) dest make = toDest width (.ref e' t) dest make := by cases dest <;> rfl

/-- A borrow puts the address of its place's home at the destination: the address slot of the
resolved place plus its offset. -/
public theorem borrow_sim (width : Width) (exclusive : Bool) (p : Core.Place) :
    ExpSim width (.borrow exclusive p) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_borrow, lowerBorrow] at lowered
  obtain ⟨rRes, stepRes⟩ := BindStep.of_bind lowered
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨wr, rest'⟩ := expectWritableIf_ok ⟨chk.ctx, p, "`&mut`", exclusive⟩ checks
  have chkTy := (ite_throw_ok rest').2
  obtain ⟨path, hres, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  have hFound := before.placeFound stepRes.first typedP hres
  have hTyEq := hFound.ty
  obtain ⟨fst₁, found⟩ := hFound.found
  have rest := stepRes.next
  cases hLoc : rRes.val.loc with
  | none
  | slot _
  | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | mem a o =>
    rw [hLoc] at rest
    obtain ⟨rDest, stepDest⟩ := BindStep.of_bind rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepDest.next
    have hAt : LocAt run low.scope fst₁ rRes.val.ty path (.mem a o) := by
      simpa [hLoc] using found.at_
    obtain ⟨home, hHomeInfo⟩ :=
      MemLocInfo.of_locAt (tgt := ⟨run, low.scope, fst₁, rRes.val.ty, path⟩) hAt
    have cOk := stepDest.first
    rw [hAfter] at cOk
    have gDest : Alloc.Grows rRes.mid low.after :=
      grows_toDest low.scope.width (.ref false rRes.val.ty) low.dest
        (fun dst => .bin dst .add (.slot a) (.imm o)) rRes.mid rDest.val low.after cOk
    rw [← lowCode]
    refine
      before.stores chkTy found.fresh ⟨grows_resolve stepRes.first, gDest⟩ (by simp) fun ready => ?_
    rw [before.inv.scopeWidth, toDest_ref false exclusive, hTyEq] at cOk
    have hWordOf :
      wordOf width (homeIn run low.scope) (.ref exclusive t) (.ref path) = some home.addr := by
      cases exclusive <;> simp [wordOf, refAddr, hHomeInfo.homeEq, hHomeInfo.tyEq, hTyEq]
      exact (hFound.writable (wr rfl)).home hHomeInfo.homeEq
    obtain ⟨fst₂, reach, stored⟩ :=
      toDest_stored (word := home.addr) (v := .ref path) ready
        ⟨rfl, hWordOf, fun dst => by
          simpa [Flat.BinOp.eval, hHomeInfo.wordEq] using
            Reaches.bin fst₁ dst .add (.slot a) (.imm o),
          cOk⟩
    exact ⟨fst₂, found.reach.seq reach, stored⟩

/-- Context for the resolved memory-pair tail of `borrow2_sim`. This is data. -/
private structure Borrow2PairCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- state after resolving `firstPlace` -/
  fst₁ : Flat.State width.bits
  /-- state after resolving `secondPlace` -/
  fst₂ : Flat.State width.bits
  /-- first place expression -/
  firstPlace : Core.Place
  /-- second place expression -/
  secondPlace : Core.Place
  /-- resolved first place -/
  firstRes : BindRes Resolved
  /-- resolved second place -/
  secondRes : BindRes Resolved
  /-- first checked type -/
  firstTy : Ty
  /-- second checked type -/
  secondTy : Ty
  /-- first target path -/
  firstPath : Path
  /-- second target path -/
  secondPath : Path
  /-- first place address slot -/
  firstSlot : Nat
  /-- first place offset -/
  firstOff : Nat
  /-- second place address slot -/
  secondSlot : Nat
  /-- second place offset -/
  secondOff : Nat

/-- Context for storing a double-borrow pair into a memory destination. This is data. -/
private structure Borrow2MemCtx (width : Width) where
  /-- shared pair-resolution context -/
  pair : Borrow2PairCtx width
  /-- first home -/
  firstHome : PathHome
  /-- second home -/
  secondHome : PathHome
  /-- destination address slot -/
  destSlot : Nat
  /-- destination byte offset -/
  destOff : Nat

/-- Evidence for `borrow2_sim_mem`. This is proof-only evidence. -/
private structure Borrow2MemReq {width : Width} (c : Borrow2MemCtx width) : Prop where
  /-- `Before` invariant -/
  before :
    Before c.pair.run c.pair.low c.pair.chk (.borrow2 c.pair.firstPlace c.pair.secondPlace)
      c.pair.st c.pair.fst
  /-- checked type is `some (pair (&mut firstRes.val.ty) (&mut secondRes.val.ty))` -/
  chkTy :
    c.pair.chk.ty =
      some (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
  /-- destination is `.mem c.destSlot c.destOff` -/
  destEq : c.pair.low.dest = .mem c.destSlot c.destOff
  /-- allocator grew through resolving both places -/
  growBoth : Alloc.Grows c.pair.low.before c.pair.secondRes.mid
  /-- resolving both places reaches `c.pair.fst₂` -/
  reachBoth :
    Reaches c.pair.run.flat (seqs [c.pair.firstRes.val.code, c.pair.secondRes.val.code])
      { c.pair.fst with cost := c.pair.fst.cost + 1 } c.pair.fst₂
  /-- resolving both places touches only temporaries -/
  fresh : OnlyFresh c.pair.low.before { c.pair.fst with cost := c.pair.fst.cost + 1 } c.pair.fst₂
  /-- second address slot is below `c.pair.secondRes.mid` -/
  secondBelow : c.pair.secondSlot < c.pair.secondRes.mid.nextSlot
  /-- first address word in `c.pair.fst₂` -/
  wordFirst :
    c.pair.fst₂.frame.slots c.pair.firstSlot + BitVec.ofNat width.bits c.pair.firstOff =
      BitVec.ofNat width.bits c.firstHome.addr
  /-- second address word in `c.pair.fst₂` -/
  wordSecond :
    c.pair.fst₂.frame.slots c.pair.secondSlot + BitVec.ofNat width.bits c.pair.secondOff =
      BitVec.ofNat width.bits c.secondHome.addr
  /-- pair of references encodes to the concatenation of both address words -/
  encoded :
    Ty.encodeIn width (homeIn c.pair.run c.pair.low.scope)
        (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
        (.agg [.ref c.pair.firstPath, .ref c.pair.secondPath]) =
      some
        (Memory.natBytes c.firstHome.addr width.bytes ++
          Memory.natBytes c.secondHome.addr width.bytes)

/-- Address and writability facts for the two word stores in `borrow2_mem_stores`. This is
proof-only evidence. -/
private structure Borrow2MemAddrs {width : Width} (c : Borrow2MemCtx width) : Prop where
  /-- destination slot is distinct from both temporary slots -/
  destNe :
    c.destSlot ≠ c.pair.secondRes.mid.nextSlot ∧ c.destSlot ≠ c.pair.secondRes.mid.nextSlot + 1
  /-- first store address does not wrap -/
  at₁ :
    effectiveAddr (c.pair.fst₂.frame.slots c.destSlot) c.destOff =
      (c.pair.fst₂.frame.slots c.destSlot).toNat + c.destOff
  /-- second store address does not wrap -/
  at₂ :
    effectiveAddr (c.pair.fst₂.frame.slots c.destSlot) (c.destOff + width.bytes) =
      (c.pair.fst₂.frame.slots c.destSlot).toNat + c.destOff + width.bytes
  /-- destination range of `2 * width.bytes` is writable -/
  writable :
    c.pair.fst₂.mem.writable ((c.pair.fst₂.frame.slots c.destSlot).toNat + c.destOff)
        (2 * width.bytes) =
      true

/-- Derives non-wrapping addresses and writability for `borrow2_mem_stores`. -/
private theorem borrow2_mem_addrs {width : Width} {c : Borrow2MemCtx width} (req : Borrow2MemReq c)
    (ready :
      StoreReady c.pair.run c.pair.low.scope c.pair.secondRes.mid c.pair.st.tick c.pair.fst₂
        (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
        (.mem c.destSlot c.destOff)) :
    Borrow2MemAddrs c := by
  have size2W :
    Ty.size width (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty)) =
      2 * width.bytes := by
    have hLen :=
      Ty.encodeIn_length width (homeIn c.pair.run c.pair.low.scope)
        (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
        (.agg [.ref c.pair.firstPath, .ref c.pair.secondPath])
        (Memory.natBytes c.firstHome.addr width.bytes ++
          Memory.natBytes c.secondHome.addr width.bytes)
        req.encoded
    simp [Memory.natBytes_length] at hLen
    omega
  have hbp := _root_.Millipede.Core.Width.bytes_pos width
  have hPos2W :
    0 <
      Ty.size width
        (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty)) := by
    rw [size2W]
    omega
  obtain ⟨room, writable⟩ := DestOk.room ready hPos2W
  rw [size2W] at room writable
  have hDestBelow := ready.dest.reads c.destSlot (by simp only [destReads, List.mem_singleton])
  refine ⟨by omega, effectiveAddr_of_fits (size := 2 * width.bytes) (by omega) room, ?_, writable⟩
  rw [effectiveAddr_of_fits (size := width.bytes) (by omega) (by omega)]
  omega

/-- Reduces `natBytes` modulo `2 ^ width.bits` for word-sized byte writes. -/
private theorem natBytes_mod_word (width : Width) (x : Nat) :
    Memory.natBytes (x % 2 ^ width.bits) width.bytes = Memory.natBytes x width.bytes :=
  natBytes_mod width.bits width.valid x width.bytes
    (by rcases width.valid with hw | hw <;> simp [hw, Width.bytes])

/-- Executes the two address additions and two word stores for `borrow2_sim_mem`. -/
private theorem borrow2_mem_stores {width : Width} {c : Borrow2MemCtx width} {wAcc : Flat.Width}
    (req : Borrow2MemReq c)
    (ready :
      StoreReady c.pair.run c.pair.low.scope c.pair.secondRes.mid c.pair.st.tick c.pair.fst₂
        (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
        (.mem c.destSlot c.destOff))
    (wAccBytes : wAcc.bytes = width.bytes) :
    ∃ fst',
      Reaches c.pair.run.flat
          (seqs
            [c.pair.firstRes.val.code, c.pair.secondRes.val.code,
              .bin c.pair.secondRes.mid.nextSlot .add (.slot c.pair.firstSlot)
                (.imm c.pair.firstOff),
              .bin (c.pair.secondRes.mid.nextSlot + 1) .add (.slot c.pair.secondSlot)
                (.imm c.pair.secondOff),
              .store wAcc (.slot c.destSlot) c.destOff (.slot c.pair.secondRes.mid.nextSlot),
              .store wAcc (.slot c.destSlot) (c.destOff + width.bytes)
                (.slot (c.pair.secondRes.mid.nextSlot + 1))])
          { c.pair.fst with cost := c.pair.fst.cost + 1 } fst' ∧
        Stored (homeIn c.pair.run c.pair.low.scope) c.pair.secondRes.mid
          (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
          (.agg [.ref c.pair.firstPath, .ref c.pair.secondPath]) c.pair.fst₂ fst'
          (.mem c.destSlot c.destOff) := by
  have addrs := borrow2_mem_addrs req ready
  let base := c.pair.secondRes.mid.nextSlot
  let destAddr := (c.pair.fst₂.frame.slots c.destSlot).toNat + c.destOff
  let s1 : Flat.State width.bits :=
    { c.pair.fst₂ with
      frame :=
        c.pair.fst₂.frame.set base
          (Flat.BinOp.add.eval (c.pair.fst₂.frame.slots c.pair.firstSlot)
            (BitVec.ofNat width.bits c.pair.firstOff)) }
  let s2 : Flat.State width.bits :=
    { s1 with
      frame :=
        s1.frame.set (base + 1)
          (Flat.BinOp.add.eval (s1.frame.slots c.pair.secondSlot)
            (BitVec.ofNat width.bits c.pair.secondOff)) }
  have hStore1 :=
    Reaches.store (ctx := c.pair.run.flat) (st := s2) (width := wAcc) (base := .slot c.destSlot)
      (offset := c.destOff) (src := .slot base)
      (by
        simpa only [s2, s1, base, Flat.Operand.eval, Frame.set_slots, addrs.destNe.1,
          addrs.destNe.2, ite_false] using addrs.at₁)
      (by
        simpa only [s2, s1, wAccBytes, Nat.add_zero] using
          writable_within addrs.writable (start := 0) (len := width.bytes) (by omega))
  have hStore2 :=
    Reaches.store (ctx := c.pair.run.flat) (st :=
      { s2 with mem := s2.mem.writeNat destAddr wAcc.bytes (s2.frame.slots base).toNat }) (width :=
      wAcc) (base := .slot c.destSlot) (offset := c.destOff + width.bytes) (src := .slot (base + 1))
      (by
        simpa only [s2, s1, base, Flat.Operand.eval, Frame.set_slots, addrs.destNe.1,
          addrs.destNe.2, ite_false] using addrs.at₂)
      (by
        simpa only [s2, s1, Memory.writeNat, writable_writeBytes, wAccBytes, Nat.add_assoc] using
          writable_within addrs.writable (start := width.bytes) (len := width.bytes) (by omega))
  have hFullReach :=
    Reaches.seqs_append req.reachBoth
      (Reaches.seqs_cons
        (Reaches.bin c.pair.fst₂ base .add (.slot c.pair.firstSlot) (.imm c.pair.firstOff))
        (Reaches.seqs_cons
          (Reaches.bin s1 (base + 1) .add (.slot c.pair.secondSlot) (.imm c.pair.secondOff))
          (Reaches.seqs_cons (ss := [_]) hStore1 hStore2)))
  have hB := req.secondBelow
  let sFinal : Flat.State width.bits :=
    { s2 with
      mem :=
        (s2.mem.writeNat destAddr wAcc.bytes (s2.frame.slots base).toNat).writeNat
          (destAddr + width.bytes) wAcc.bytes (s2.frame.slots (base + 1)).toNat }
  refine
    ⟨sFinal, by simpa [seqs, sFinal] using hFullReach, _, req.encoded, fun n lt => ?_, rfl, ?_, rfl,
      rfl⟩
  · simp only [sFinal, s2, s1, Frame.set_slots, show n ≠ base ∧ n ≠ base + 1 by omega, ite_false]
  · simp only [sFinal, s2, s1, destAddr, base, Frame.set_slots, Flat.BinOp.eval, Memory.writeNat,
      wAccBytes, addrs.at₁, show c.pair.secondSlot ≠ c.pair.secondRes.mid.nextSlot by omega,
      ite_false, ite_true,
      show c.pair.secondRes.mid.nextSlot ≠ c.pair.secondRes.mid.nextSlot + 1 by omega,
      req.wordFirst, req.wordSecond, BitVec.toNat_ofNat, natBytes_mod_word, ← writeBytes_append,
      Memory.natBytes_length, Nat.add_assoc]

/-- Completes the memory-destination branch of `borrow2_sim`. -/
private theorem borrow2_sim_mem {width : Width} {c : Borrow2MemCtx width} (req : Borrow2MemReq c)
    (hRest :
      (do
            let (d, e) ← memDest (.mem c.destSlot c.destOff) "a pair of references"
            let w ← accessOf c.pair.low.scope.width.bytes
            let t1 ← freshSlot
            let t2 ← freshSlot
            pure
                (seqs
                  [.tick 1, c.pair.firstRes.val.code, c.pair.secondRes.val.code,
                    .bin t1 .add (.slot c.pair.firstSlot) (.imm c.pair.firstOff),
                    .bin t2 .add (.slot c.pair.secondSlot) (.imm c.pair.secondOff),
                    .store w (.slot d) e (.slot t1),
                    .store w (.slot d) (e + c.pair.low.scope.width.bytes) (.slot t2)]))
          c.pair.secondRes.mid =
        .ok (c.pair.low.code, c.pair.low.after)) :
    ∃ fuel,
      Finish c.pair.run c.pair.low.scope c.pair.low.before c.pair.chk.ty c.pair.low.dest c.pair.fst
        (Outcome.value (.agg [.ref c.pair.firstPath, .ref c.pair.secondPath]) c.pair.st.tick)
        (Flat.exec c.pair.run.flat fuel c.pair.low.code c.pair.fst) := by
  simp only [memDest] at hRest
  obtain ⟨rMem, sMem⟩ := BindStep.of_bind hRest
  obtain ⟨hMemVal, hMemMid⟩ := M.pure_ok.1 sMem.first
  have hN1 := sMem.next
  rw [← hMemVal, ← hMemMid] at hN1
  obtain ⟨rW, sW⟩ := BindStep.of_bind hN1
  obtain ⟨rT1, sT1⟩ := BindStep.of_bind sW.next
  obtain ⟨rT2, sT2⟩ := BindStep.of_bind sT1.next
  obtain ⟨lowCode, lowAfter⟩ := M.pure_ok.1 sT2.next
  have wOk := sW.first
  rw [req.before.inv.scopeWidth] at wOk
  obtain ⟨wAccBytes, hMidW⟩ := accessOf_ok wOk
  obtain ⟨hT1Eq, hMid1⟩ := freshSlot_ok.1 sT1.first
  obtain ⟨hT2Eq, hMid2⟩ := freshSlot_ok.1 sT2.first
  have hGrow2 : Alloc.Grows c.pair.secondRes.mid c.pair.low.after := by
    rw [← lowAfter, hMid2, hMid1, hMidW]
    refine ⟨?_, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩
    simp
    omega
  rw [← lowCode]
  refine
    req.before.stores (v := .agg [.ref c.pair.firstPath, .ref c.pair.secondPath]) req.chkTy
      req.fresh ⟨req.growBoth, hGrow2⟩ (by simp) fun ready => ?_
  rw [req.destEq] at ready ⊢
  rw [req.before.inv.scopeWidth, hT1Eq, hT2Eq, hMid1, hMidW]
  exact borrow2_mem_stores req ready wAccBytes

/-- Parameters for `borrow2_encode`. This is data. -/
private structure Borrow2EncodeCtx where
  /-- path-to-home map -/
  homeOf : Path → Option PathHome
  /-- first referenced path -/
  firstPath : Path
  /-- second referenced path -/
  secondPath : Path
  /-- first home -/
  firstHome : PathHome
  /-- second home -/
  secondHome : PathHome

/-- Encodes a pair of exclusive references as two adjacent address words. -/
private theorem borrow2_encode {width : Width} {e : Borrow2EncodeCtx}
    (hpEq : e.homeOf e.firstPath = some e.firstHome)
    (hqEq : e.homeOf e.secondPath = some e.secondHome) (hpWr : e.firstHome.writable = true)
    (hqWr : e.secondHome.writable = true) :
    Ty.encodeIn width e.homeOf (.pair (.ref true e.firstHome.ty) (.ref true e.secondHome.ty))
        (.agg [.ref e.firstPath, .ref e.secondPath]) =
      some
        (Memory.natBytes e.firstHome.addr width.bytes ++
          Memory.natBytes e.secondHome.addr width.bytes) := by
  rcases width.valid with hw | hw <;>
    simp [Ty.encodeIn, TyList.encodeFieldsIn, refAddr, hpEq, hqEq, Width.bytes, hw, Ty.align,
      Ty.size, Ty.shape, Layout.roundUp, Layout.structShape, Layout.fieldsEnd, Layout.maxAlign,
      TyList.shapes, Layout.zeros, hpWr, hqWr, Bool.or_true]
  all_goals rfl

/-- Unpacked type-checking facts for `.borrow2 p q`. This is proof-only evidence. -/
private structure Borrow2Typed (ctx : Check.Ctx) (p q : Core.Place) (tp tq : Ty)
    (outTy : Option Ty) : Prop where
  /-- first place has type `tp` -/
  typedP : Check.placeTy ctx p = .ok tp
  /-- second place has type `tq` -/
  typedQ : Check.placeTy ctx q = .ok tq
  /-- first place is writable -/
  writP : Check.placeWritable ctx p = .ok true
  /-- second place is writable -/
  writQ : Check.placeWritable ctx q = .ok true
  /-- checked expression type is `some (pair (&mut tp) (&mut tq))` -/
  chkTy : outTy = some (.pair (.ref true tp) (.ref true tq))

/-- Unpacks `Check.typeOf ctx (.borrow2 p q) = .ok outTy` into `Borrow2Typed`. -/
private theorem borrow2_typed_ok {ctx : Check.Ctx} {p q : Core.Place} {outTy : Option Ty}
    (h : Check.typeOf ctx (.borrow2 p q) = .ok outTy) :
    ∃ tp tq, Borrow2Typed ctx p q tp tq outTy := by
  simp only [Check.typeOf] at h
  cases hTp : Check.placeTy ctx p with
  | error _ => simp only [hTp, bind, Except.bind, reduceCtorEq] at h
  | ok tp =>
    simp only [hTp, bind, Except.bind] at h
    cases hTq : Check.placeTy ctx q with
    | error _ => simp only [hTq, reduceCtorEq] at h
    | ok tq =>
      simp only [hTq] at h
      cases hWp : Check.expectWritable ctx p "a double borrow" with
      | error _ => simp only [hWp, reduceCtorEq] at h
      | ok _ =>
        simp only [hWp] at h
        cases hWq : Check.expectWritable ctx q "a double borrow" with
        | error _ => simp only [hWq, reduceCtorEq] at h
        | ok _ =>
          simp only [hWq] at h
          exact ⟨tp, tq, hTp, hTq, expectWritable_ok hWp, expectWritable_ok hWq, (ite_throw_ok h).2⟩

/-- Evidence for `borrow2_sim_pair`. This is proof-only evidence. -/
private structure Borrow2PairReq {width : Width} (c : Borrow2PairCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before c.run c.low c.chk (.borrow2 c.firstPlace c.secondPlace) c.st c.fst
  /-- type-checking facts -/
  typed : Borrow2Typed c.chk.ctx c.firstPlace c.secondPlace c.firstTy c.secondTy c.chk.ty
  /-- allocator grew through resolving `firstPlace` -/
  growFirst : Alloc.Grows c.low.before c.firstRes.mid
  /-- allocator grew through resolving `secondPlace` -/
  growSecond : Alloc.Grows c.firstRes.mid c.secondRes.mid
  /-- first place found -/
  foundFirst :
    Found c.run c.low.scope c.chk.ctx c.low.before c.firstRes.mid
      { c.fst with cost := c.fst.cost + 1 } c.firstPlace c.firstRes.val c.firstTy c.firstPath
  /-- first place resolution state -/
  placeFirst :
    PlaceFound c.run c.low.scope c.low.before c.firstRes.mid c.firstRes.val
      { c.fst with cost := c.fst.cost + 1 } c.fst₁ c.firstPath
  /-- second place found -/
  foundSecond :
    Found c.run c.low.scope c.chk.ctx c.firstRes.mid c.secondRes.mid c.fst₁ c.secondPlace
      c.secondRes.val c.secondTy c.secondPath
  /-- second place resolution state -/
  placeSecond :
    PlaceFound c.run c.low.scope c.firstRes.mid c.secondRes.mid c.secondRes.val c.fst₁ c.fst₂
      c.secondPath
  /-- first location is `.mem c.firstSlot c.firstOff` -/
  locFirst : c.firstRes.val.loc = .mem c.firstSlot c.firstOff
  /-- second location is `.mem c.secondSlot c.secondOff` -/
  locSecond : c.secondRes.val.loc = .mem c.secondSlot c.secondOff

/-- Completes the memory-pair branch of `borrow2_sim`. -/
private theorem borrow2_sim_pair {width : Width} {c : Borrow2PairCtx width} (req : Borrow2PairReq c)
    (rest :
      (match c.low.dest with
          | .none => pure (seqs [.tick 1, c.firstRes.val.code, c.secondRes.val.code])
          | _ => do
            let (d, e) ← memDest c.low.dest "a pair of references"
            let w ← accessOf c.low.scope.width.bytes
            let t1 ← freshSlot
            let t2 ← freshSlot
            pure
                (seqs
                  [.tick 1, c.firstRes.val.code, c.secondRes.val.code,
                    .bin t1 .add (.slot c.firstSlot) (.imm c.firstOff),
                    .bin t2 .add (.slot c.secondSlot) (.imm c.secondOff),
                    .store w (.slot d) e (.slot t1),
                    .store w (.slot d) (e + c.low.scope.width.bytes) (.slot t2)]))
          c.secondRes.mid =
        .ok (c.low.code, c.low.after)) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst
        (Outcome.value (.agg [.ref c.firstPath, .ref c.secondPath]) c.st.tick)
        (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  obtain ⟨hP, hPInfo⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨c.run, c.low.scope, c.fst₁, c.firstRes.val.ty, c.firstPath⟩)
      (by simpa [req.locFirst] using req.placeFirst.at_)
  obtain ⟨hQ, hQInfo⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨c.run, c.low.scope, c.fst₂, c.secondRes.val.ty, c.secondPath⟩)
      (by simpa [req.locSecond] using req.placeSecond.at_)
  have bBelow : c.secondSlot < c.secondRes.mid.nextSlot :=
    (req.placeSecond.below c.secondSlot (by simp [req.locSecond, locSlots])).1
  have wordP :
    c.fst₂.frame.slots c.firstSlot + BitVec.ofNat width.bits c.firstOff =
      BitVec.ofNat width.bits hP.addr := by
    rw [req.placeSecond.fresh.slots c.firstSlot
        (req.placeFirst.below c.firstSlot (by simp [req.locFirst, locSlots])).1]
    exact hPInfo.wordEq
  have fresh := req.placeFirst.fresh.trans (req.placeSecond.fresh.mono req.growFirst.slots)
  have hPTy : hP.ty = c.firstRes.val.ty := hPInfo.tyEq
  have hQTy : hQ.ty = c.secondRes.val.ty := hQInfo.tyEq
  have encoded :
    Ty.encodeIn width (homeIn c.run c.low.scope)
        (.pair (.ref true c.firstRes.val.ty) (.ref true c.secondRes.val.ty))
        (.agg [.ref c.firstPath, .ref c.secondPath]) =
      some (Memory.natBytes hP.addr width.bytes ++ Memory.natBytes hQ.addr width.bytes) := by
    rw [← hPTy, ← hQTy]
    exact
      borrow2_encode (e := ⟨homeIn c.run c.low.scope, c.firstPath, c.secondPath, hP, hQ⟩)
        hPInfo.homeEq hQInfo.homeEq ((req.foundFirst.writable req.typed.writP).home hPInfo.homeEq)
        ((req.foundSecond.writable req.typed.writQ).home hQInfo.homeEq)
  cases hd : c.low.dest with
  | none =>
    simp only [hd] at rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 rest
    have hGrow2 : Alloc.Grows c.secondRes.mid c.low.after := by
      rw [← hAfter]
      exact .refl _
    have hOut :=
      req.before.stores (v := .agg [.ref c.firstPath, .ref c.secondPath]) req.typed.chkTy fresh
        ⟨req.growFirst.trans req.growSecond, hGrow2⟩ (by simp) fun _ => by
        rw [hd]
        exact
          ⟨c.fst₂, Reaches.seqs_cons (ss := [_]) req.placeFirst.reach req.placeSecond.reach,
            OnlyFresh.refl _ _⟩
    simpa [hd, ← lowCode, seqs] using hOut
  | mem d e =>
    simp only [hd] at rest
    have hPairTy :
      c.chk.ty = some (.pair (.ref true c.firstRes.val.ty) (.ref true c.secondRes.val.ty)) := by
      rw [req.foundFirst.ty, req.foundSecond.ty]
      exact req.typed.chkTy
    rw [← hd]
    exact
      borrow2_sim_mem (c := ⟨c, hP, hQ, d, e⟩)
        ⟨req.before, hPairTy, hd, req.growFirst.trans req.growSecond,
          Reaches.seqs_cons (ss := [_]) req.placeFirst.reach req.placeSecond.reach, fresh, bBelow,
          wordP, hQInfo.wordEq, encoded⟩
        rest
  | slot _
  | pair _
  | wide _ _ => simp only [hd, memDest, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
public theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_borrow2, lowerBorrow2] at lowered
  obtain ⟨rP, stepP⟩ := BindStep.of_bind lowered
  obtain ⟨rQ, stepQ⟩ := BindStep.of_bind stepP.next
  obtain ⟨tp, tq, hTyped⟩ := borrow2_typed_ok before.typed
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp at eval
  rename_i pp qp hp hq
  split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
  subst eval
  have g₁ := grows_resolve stepP.first
  have g₂ := grows_resolve stepQ.first
  have hFP := before.placeFound stepP.first hTyped.typedP hp
  obtain ⟨fst₁, fP⟩ := hFP.found
  have inv₁ := (fP.fresh.inv before.inv.tick).realloc (before.inv.allocated.grow g₁)
  have hq' : q.resolve low.scope.width st.tick = some qp := by
    rw [before.inv.runOk.coreWidth] at hq
    rw [before.inv.scopeWidth]
    exact (Core.Place.resolve_addSteps _ st 1 q).trans hq
  have hFQ :=
    resolvePlace_found (c := ⟨run, low.scope, rP.mid, st.tick, fst₁⟩) inv₁ before.agrees q
      ⟨stepQ.first, hTyped.typedQ, hq'⟩
  obtain ⟨fst₂, fQ⟩ := hFQ.found
  have rest := stepQ.next
  cases hLp : rP.val.loc with
  | none
  | slot _
  | pair _ => cases hLq : rQ.val.loc <;> simp only [hLp, hLq, M.refuse_ok] at rest
  | mem a o =>
    cases hLq : rQ.val.loc with
    | none
    | slot _
    | pair _ => simp only [hLp, hLq, M.refuse_ok] at rest
    | mem b o' =>
      rw [hLp, hLq] at rest
      dsimp only at rest
      exact
        borrow2_sim_pair (c :=
          ⟨run, low, chk, st, fst, fst₁, fst₂, p, q, rP, rQ, tp, tq, pp, qp, a, o, b, o'⟩)
          ⟨before, hTyped, g₁, g₂, hFP, fP, hFQ, fQ, hLp, hLq⟩ rest

/-! ## Slices -/

/-- A move from a slot reaches the state with the moved word in its destination slot. -/
private theorem reaches_mov_slot {w dst src : Nat} {ctx : Flat.Ctx w} {st : Flat.State w}
    {v : Word w} (h : (Flat.Operand.slot src).eval st.frame = v) :
    Reaches ctx (.mov dst (.slot src)) st { st with frame := st.frame.set dst v } := by
  rw [← h]
  exact Reaches.mov st dst (.slot src)

/-- The pieces of a slice's code after its base address, and the slice it makes: the base slot,
the bounds' operands and numbers, and the array, its home, its length and where the slice of
the base starts in it. This is data. -/
private structure SliceArgs where
  /-- the slot of the base address -/
  base : Nat
  /-- operand of the lower bound -/
  lop : Flat.Operand
  /-- operand of the upper bound -/
  hop : Flat.Operand
  /-- lower bound value -/
  lo : Nat
  /-- upper bound value -/
  hi : Nat
  /-- the array the slice views -/
  array : Path
  /-- memory home of the array -/
  home : PathHome
  /-- the array's length -/
  count : Nat
  /-- the element the base address is of -/
  start : Nat

/-- What the code of a slice's base address leaves: the base slot, allocated before `m`, holds
the address of the element the base starts from, in an array that has a home, and the bounds lie
inside the array. Proof-only evidence. -/
private structure SliceBase {width : Width} (run : Run width) (scope : Scope) (m : Alloc)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (a : SliceArgs) : Prop where
  /-- the base slot was allocated before -/
  below : a.base < m.nextSlot
  /-- the array has a home of an array type, which may be written when the slice is exclusive -/
  home :
    homeIn run scope a.array = some a.home ∧
      a.home.ty = .arr elem a.count ∧ (!ex || a.home.writable) = true
  /-- the base slot holds the address of the element the base starts from -/
  baseVal :
    fst.frame.slots a.base = BitVec.ofNat width.bits (a.home.addr + a.start * elem.size width)
  /-- the bounds are in order and inside the array -/
  inside : a.lo ≤ a.hi ∧ a.hi < 2 ^ width.bits ∧ a.start + a.hi ≤ a.count

/-- What the code of a slice needs after its base address: the destination may receive the
slice, the base is as `SliceBase` says, and the bounds' operands, whose slots were allocated
before, hold the bounds. Proof-only evidence. -/
private structure SliceTail {width : Width} (run : Run width) (scope : Scope) (m : Alloc)
    (st : State) (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (dest : Dest)
    (a : SliceArgs) : Prop where
  /-- the destination may receive the slice -/
  ready : StoreReady run scope m st fst (.slice ex elem) dest
  /-- the base slot holds the base address -/
  base : SliceBase run scope m fst ex elem a
  /-- the bounds' slots, if any, were allocated before -/
  below : ∀ k, (a.lop = .slot k ∨ a.hop = .slot k) → k < m.nextSlot
  /-- the bounds' operands hold the bounds -/
  bounds :
    a.lop.eval fst.frame = BitVec.ofNat width.bits a.lo ∧
      a.hop.eval fst.frame = BitVec.ofNat width.bits a.hi

/-- Parameters for `sliceTail_stored`. This is data. -/
private structure SliceTailCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator before `indexAddr` -/
  beforeAddr : Alloc
  /-- allocator after `indexAddr` -/
  afterAddr : Alloc
  /-- final allocator after `copy` -/
  after : Alloc
  /-- Core state -/
  st : State
  /-- Flat state before the tail -/
  fst : Flat.State width.bits
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty
  /-- destination -/
  dest : Dest
  /-- slice arguments -/
  args : SliceArgs
  /-- `indexAddr` code -/
  addrCode : Flat.Stmt
  /-- `copy` code -/
  copyCode : Flat.Stmt
  /-- pointer slot produced by `indexAddr` -/
  ptr : Nat

/-- Builds the `CopyReady` obligation for the fresh slice pair in `sliceTail_stored`. -/
private theorem sliceTail_copyReady {width : Width} {s : SliceTailCtx width}
    {fst₅ : Flat.State width.bits}
    (tail : SliceTail s.run s.scope s.beforeAddr s.st s.fst s.exclusive s.elem s.dest s.args)
    (hGrow : s.beforeAddr.nextSlot ≤ s.afterAddr.nextSlot) :
    let L := s.afterAddr.nextSlot
    let f₈ : Flat.State width.bits :=
      { fst₅ with
        frame :=
          (((fst₅.frame.set L (BitVec.ofNat width.bits (s.args.hi - s.args.lo))).set (L + 1)
                (BitVec.ofNat width.bits
                  (s.args.home.addr + (s.args.start + s.args.lo) * s.elem.size width))).set
            (L + 1 + 1) (BitVec.ofNat width.bits (s.args.hi - s.args.lo))) }
    CopyReady (homeIn s.run s.scope) s.beforeAddr
      { s.afterAddr with nextSlot := s.afterAddr.nextSlot + 1 + 1 + 1 } f₈
      (.slice s.exclusive s.elem)
      (.slice s.args.array (s.args.start + s.args.lo) (s.args.hi - s.args.lo)) (.pair (L + 1))
      s.dest := by
  intro L f₈
  have ready := tail.ready
  have base := tail.base
  have le := base.inside.1
  have lt := base.inside.2.1
  have inside := base.inside.2.2
  exact
    { grows := by
        simp only
        omega
      holds :=
        ⟨s.args.home, s.args.count, base.home.1, base.home.2.1, by omega, base.home.2.2, by omega,
          by simp [f₈, Frame.set_slots], by simp [f₈, Frame.set_slots]⟩
      srcBelow := by simp [srcSlots, L]
      destBelow := fun n hn => by
        have := ready.dest.reads n hn
        simp only
        omega
      fits := ready.dest.fits
      room := fun _ _ h _ => by
        have hFits := ready.dest.fits
        rw [h] at hFits
        simp [destFits] at hFits
      pairApart :=
        ⟨fun f g hf hg => by
          cases hf
          have hBel := (ready.dest.below (g + 1) (by simp [hg, destSlots])).1
          omega, (fun lo hi g h _ => nomatch h), (fun a o g h _ => nomatch h)⟩
      memApart := fun _a _o _d _e h => nomatch h }

/-- The code after a slice's base address stores the slice from the lower bound to the upper
one at the destination: the address of its first element by `indexAddr`, its length, the two in
fresh slots, and their copy. -/
private theorem sliceTail_stored {width : Width} {s : SliceTailCtx width}
    (tail : SliceTail s.run s.scope s.beforeAddr s.st s.fst s.exclusive s.elem s.dest s.args)
    (acOk :
      indexAddr (.slot s.args.base) s.args.lop (s.elem.size width) s.beforeAddr =
        .ok ((s.addrCode, s.ptr), s.afterAddr))
    (c3Ok :
      copy width (.slice false s.elem) (.pair (s.afterAddr.nextSlot + 1)) s.dest
          { s.afterAddr with nextSlot := s.afterAddr.nextSlot + 1 + 1 + 1 } =
        .ok (s.copyCode, s.after)) :
    ∃ fst',
      Reaches s.run.flat
          (seqs
            [s.addrCode, .bin s.afterAddr.nextSlot .sub s.args.hop s.args.lop,
              .mov (s.afterAddr.nextSlot + 1) (.slot s.ptr),
              .mov (s.afterAddr.nextSlot + 1 + 1) (.slot s.afterAddr.nextSlot), s.copyCode])
          s.fst fst' ∧
        Stored (homeIn s.run s.scope) s.beforeAddr (.slice s.exclusive s.elem)
          (.slice s.args.array (s.args.start + s.args.lo) (s.args.hi - s.args.lo)) s.fst fst'
          s.dest := by
  have base := tail.base
  obtain ⟨fst₅, out₅⟩ :=
    indexAddr_reaches (c :=
      ⟨s.run.flat, .slot s.args.base, s.args.lop, s.elem.size width, s.beforeAddr, s.afterAddr,
        s.addrCode, s.ptr, s.fst⟩)
      acOk fun k hk =>
      hk.elim
        (fun h => by
          cases h
          exact base.below)
        (fun h => tail.below k (.inl h))
  let L := s.afterAddr.nextSlot
  let lenWord := BitVec.ofNat width.bits (s.args.hi - s.args.lo)
  let ptrWord :=
    BitVec.ofNat width.bits (s.args.home.addr + (s.args.start + s.args.lo) * s.elem.size width)
  have hHiLt : s.args.hi < 2 ^ width.bits := base.inside.2.1
  have lenVal :
    Flat.BinOp.eval .sub (s.args.hop.eval fst₅.frame) (s.args.lop.eval fst₅.frame) = lenWord := by
    rw [(out₅.fresh.operand fun k h => tail.below k (.inl h)).trans tail.bounds.1,
      (out₅.fresh.operand fun k h => tail.below k (.inr h)).trans tail.bounds.2]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt base.inside.1 hHiLt) base.inside.1
  have ptrEq : fst₅.frame.slots s.ptr = ptrWord := by
    rw [out₅.slotVal, Operand.eval_slot, base.baseVal, tail.bounds.1]
    simp only [ptrWord, Nat.add_mul, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  have hGrow : s.beforeAddr.nextSlot ≤ s.afterAddr.nextSlot :=
    Nat.le_trans out₅.ge (Nat.le_of_lt out₅.lt)
  have c3OkEx :
    copy width (.slice s.exclusive s.elem) (.pair (L + 1)) s.dest
        { s.afterAddr with nextSlot := L + 1 + 1 + 1 } =
      .ok (s.copyCode, s.after) := by
    cases hDest : s.dest <;> rw [hDest] at c3Ok <;> exact c3Ok
  obtain ⟨fst', reach, stored⟩ :=
    copy_stored_flat (ctx := s.run.flat) (sliceTail_copyReady (fst₅ := fst₅) tail hGrow) c3OkEx
      (by simp)
  have hPtrNe : s.ptr ≠ L := Nat.ne_of_lt out₅.lt
  have hMovPtr : (Flat.Operand.slot s.ptr).eval (fst₅.frame.set L lenWord) = ptrWord := by
    simp [Frame.set_slots, hPtrNe, ptrEq]
  have hMovLen :
    (Flat.Operand.slot L).eval ((fst₅.frame.set L lenWord).set (L + 1) ptrWord) = lenWord := by
    simp [Frame.set_slots]
  exact
    ⟨fst',
      Reaches.seqs_cons out₅.reach
        (Reaches.seqs_cons (Reaches.bin_to ⟨L, .sub, s.args.hop, s.args.lop⟩ lenVal)
          (Reaches.seqs_cons (reaches_mov_slot hMovPtr)
            (Reaches.seqs_cons (reaches_mov_slot hMovLen) reach))),
      Stored.prefix
        (out₅.fresh.trans
          ((OnlyFresh.set hGrow _).trans
            ((OnlyFresh.set (by omega : s.beforeAddr.nextSlot ≤ L + 1) _).trans
              (OnlyFresh.set (by omega : s.beforeAddr.nextSlot ≤ L + 1 + 1) _))))
        tail.ready.dest.reads stored⟩

/-- Context shared across the base-evaluation and array/slice branches of `slice_sim`. This is
data. -/
private structure SliceSimCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- state after resolving the place -/
  fst₁ : Flat.State width.bits
  /-- state after evaluating `lo` -/
  fst₂ : Flat.State width.bits
  /-- state after evaluating `hi` -/
  fst₃ : Flat.State width.bits
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- place being sliced -/
  place : Core.Place
  /-- lower bound atom -/
  loAtom : Atom
  /-- upper bound atom -/
  hiAtom : Atom
  /-- resolved place -/
  resolved : Resolved
  /-- allocator after `resolvePlace` -/
  afterPlace : Alloc
  /-- lower bound code -/
  loCode : Flat.Stmt
  /-- lower bound operand -/
  lop : Flat.Operand
  /-- allocator after `lo` -/
  afterLo : Alloc
  /-- upper bound code -/
  hiCode : Flat.Stmt
  /-- upper bound operand -/
  hop : Flat.Operand
  /-- allocator after `hi` -/
  afterHi : Alloc
  /-- lower bound value -/
  loVal : Nat
  /-- upper bound value -/
  hiVal : Nat

/-- Prefix evidence shared by `slice_sim_tail`, `slice_sim_arr`, and `slice_sim_slice`. This is
proof-only evidence. -/
private structure SliceSimPre {width : Width} (s : SliceSimCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before s.run s.low s.chk (.slice s.exclusive s.place s.loAtom s.hiAtom) s.st s.fst
  /-- place code reaches `s.fst₁` -/
  reach₁ : Reaches s.run.flat s.resolved.code { s.fst with cost := s.fst.cost + 1 } s.fst₁
  /-- lower bound code reaches `s.fst₂` -/
  reachL : Reaches s.run.flat s.loCode s.fst₁ s.fst₂
  /-- upper bound code reaches `s.fst₃` -/
  reachH : Reaches s.run.flat s.hiCode s.fst₂ s.fst₃
  /-- prefix touches only temporaries above `s.low.before` -/
  fresh₃ : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } s.fst₃
  /-- `hi` evaluation touches only temporaries above `s.afterLo` -/
  freshH : OnlyFresh s.afterLo s.fst₂ s.fst₃
  /-- allocator grew from `s.low.before` to `s.afterHi` -/
  growPrefix : Alloc.Grows s.low.before s.afterHi
  /-- `lop` evaluates to `s.loVal` in `s.fst₂` -/
  loEval : s.lop.eval s.fst₂.frame = BitVec.ofNat width.bits s.loVal
  /-- `hop` evaluates to `s.hiVal` in `s.fst₃` -/
  hiEval : s.hop.eval s.fst₃.frame = BitVec.ofNat width.bits s.hiVal
  /-- `lop` reads only slots below `s.afterLo` -/
  loBelow : ∀ k, s.lop = .slot k → k < s.afterLo.nextSlot
  /-- both bound operands read only slots below `s.afterHi` -/
  belowPrefix : ∀ k, (s.lop = .slot k ∨ s.hop = .slot k) → k < s.afterHi.nextSlot
  /-- upper bound fits in `usize` -/
  hiLt : s.hiVal < 2 ^ width.bits

/-- Parameters for the base-address computation feeding `slice_sim_tail`. This is data. -/
private structure SliceStepData (width : Width) where
  /-- element type -/
  elem : Ty
  /-- base-address statement -/
  baseCode : Flat.Stmt
  /-- `indexAddr` statement -/
  addrCode : Flat.Stmt
  /-- `copy` statement -/
  copyCode : Flat.Stmt
  /-- base address slot -/
  baseSlot : Nat
  /-- pointer slot from `indexAddr` -/
  ptr : Nat
  /-- allocator after `baseCode` -/
  afterBase : Alloc
  /-- allocator after `indexAddr` -/
  afterAddr : Alloc
  /-- Flat state after `baseCode` -/
  fst₄ : Flat.State width.bits
  /-- underlying array path -/
  array : Path
  /-- home of `array` -/
  home : PathHome
  /-- array length -/
  count : Nat
  /-- starting element index -/
  start : Nat

/-- Evidence connecting `SliceStepData` to `sliceTail_stored`. This is proof-only evidence. -/
private structure SliceStepReq {width : Width} (s : SliceSimCtx width) (d : SliceStepData width) :
    Prop where
  /-- `indexAddr` lowered to `(d.addrCode, d.ptr)` -/
  addrOk :
    indexAddr (.slot d.baseSlot) s.lop (d.elem.size s.low.scope.width) d.afterBase =
      .ok ((d.addrCode, d.ptr), d.afterAddr)
  /-- `copy` lowered to `d.copyCode` -/
  copyOk :
    copy s.low.scope.width (.slice false d.elem) (.pair (d.afterAddr.nextSlot + 1)) s.low.dest
        { d.afterAddr with nextSlot := d.afterAddr.nextSlot + 1 + 1 + 1 } =
      .ok (d.copyCode, s.low.after)
  /-- full lowered statement matches `s.low.code` -/
  lowCode :
    seqs
        [.tick 1, s.resolved.code, s.loCode, s.hiCode, d.baseCode, d.addrCode,
          .bin d.afterAddr.nextSlot .sub s.hop s.lop, .mov (d.afterAddr.nextSlot + 1) (.slot d.ptr),
          .mov (d.afterAddr.nextSlot + 1 + 1) (.slot d.afterAddr.nextSlot), d.copyCode] =
      s.low.code
  /-- `d.baseCode` reaches `d.fst₄` -/
  reach₄ : Reaches s.run.flat d.baseCode s.fst₃ d.fst₄
  /-- `d.baseCode` touches only temporaries above `s.afterHi` -/
  fresh₄ : OnlyFresh s.afterHi s.fst₃ d.fst₄
  /-- allocator grew from `s.afterHi` to `d.afterBase` -/
  growBase : Alloc.Grows s.afterHi d.afterBase
  /-- checked type is `some (.slice s.exclusive d.elem)` -/
  chkTy : s.chk.ty = some (.slice s.exclusive d.elem)
  /-- base address satisfies `SliceBase` -/
  base :
    SliceBase s.run s.low.scope d.afterBase d.fst₄ s.exclusive d.elem
      ⟨d.baseSlot, s.lop, s.hop, s.loVal, s.hiVal, d.array, d.home, d.count, d.start⟩

/-- Shared tail of `slice_sim` after computing the base element address. -/
private theorem slice_sim_tail {width : Width} {s : SliceSimCtx width} {d : SliceStepData width}
    (pre : SliceSimPre s) (step : SliceStepReq s d) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst
        (.value (.slice d.array (d.start + s.loVal) (s.hiVal - s.loVal)) s.st.tick)
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have acOk := step.addrOk
  have c3Ok := step.copyOk
  rw [pre.before.inv.scopeWidth] at acOk c3Ok
  have gI :=
    grows_indexAddr (.slot d.baseSlot) s.lop (Ty.size width d.elem) d.afterBase (d.addrCode, d.ptr)
      d.afterAddr acOk
  have gC3 :=
    grows_copy width (.slice false d.elem) (.pair (d.afterAddr.nextSlot + 1)) s.low.dest
      { d.afterAddr with nextSlot := d.afterAddr.nextSlot + 1 + 1 + 1 } d.copyCode s.low.after c3Ok
  rw [← step.lowCode]
  refine
    pre.before.stores step.chkTy (pre.fresh₃.trans (step.fresh₄.mono pre.growPrefix.slots))
      ⟨pre.growPrefix.trans step.growBase,
        gI.trans ((Alloc.Grows.bump d.afterAddr (1 + 1 + 1)).trans gC3)⟩
      (by simp) fun ready => ?_
  have hBounds :
    s.lop.eval d.fst₄.frame = BitVec.ofNat width.bits s.loVal ∧
      s.hop.eval d.fst₄.frame = BitVec.ofNat width.bits s.hiVal :=
    ⟨(step.fresh₄.operand fun k hk => pre.belowPrefix k (.inl hk)).trans
        ((pre.freshH.operand pre.loBelow).trans pre.loEval),
      (step.fresh₄.operand fun k hk => pre.belowPrefix k (.inr hk)).trans pre.hiEval⟩
  obtain ⟨fst', reachT, stored⟩ :=
    sliceTail_stored (s :=
      ⟨s.run, s.low.scope, d.afterBase, d.afterAddr, s.low.after, s.st.tick, d.fst₄, s.exclusive,
        d.elem, s.low.dest,
        ⟨d.baseSlot, s.lop, s.hop, s.loVal, s.hiVal, d.array, d.home, d.count, d.start⟩, d.addrCode,
        d.copyCode, d.ptr⟩)
      ⟨ready, step.base, fun k hk => Nat.lt_of_lt_of_le (pre.belowPrefix k hk) step.growBase.slots,
        hBounds⟩
      acOk c3Ok
  exact
    ⟨fst',
      Reaches.seqs_cons pre.reach₁
        (Reaches.seqs_cons pre.reachL
          (Reaches.seqs_cons pre.reachH (Reaches.seqs_cons step.reach₄ reachT))),
      stored⟩

/-- Array-specific parameters for `slice_sim_arr`. This is data. -/
private structure SliceArrSpec where
  /-- element type -/
  elem : Ty
  /-- array length -/
  count : Nat
  /-- base address slot -/
  addr : Nat
  /-- base offset -/
  off : Nat
  /-- array path -/
  path : Path

/-- Evidence for `slice_sim_arr`. This is proof-only evidence. -/
private structure SliceArrReq {width : Width} (s : SliceSimCtx width) (sp : SliceArrSpec) :
    Prop where
  /-- resolved type is `.arr sp.elem sp.count` -/
  tyEq : s.resolved.ty = .arr sp.elem sp.count
  /-- resolved location is `.mem sp.addr sp.off` -/
  locEq : s.resolved.loc = .mem sp.addr sp.off
  /-- place resolution post-state -/
  found :
    PlaceFound s.run s.low.scope s.low.before s.afterPlace s.resolved
      { s.fst with cost := s.fst.cost + 1 } s.fst₁ sp.path
  /-- place writability implies root writability -/
  writable :
    Check.placeWritable s.chk.ctx s.place = .ok true → RootWritable s.run s.low.scope sp.path
  /-- evaluating `lo` touches only temporaries above `s.afterPlace` -/
  freshL : OnlyFresh s.afterPlace s.fst₁ s.fst₂
  /-- allocator grew from `s.afterPlace` to `s.afterLo` -/
  growLo : Alloc.Grows s.afterPlace s.afterLo
  /-- lower bound does not exceed upper bound -/
  loLeHi : s.loVal ≤ s.hiVal
  /-- upper bound fits within array length -/
  hiLeCount : s.hiVal ≤ sp.count
  /-- checker accepted the slice writability check -/
  checks :
    (if s.exclusive = true then
        Check.expectWritable s.chk.ctx s.place "`&mut` slice" >>= fun _ =>
          pure (some (.slice s.exclusive sp.elem))
      else pure (some (.slice s.exclusive sp.elem))) =
      .ok s.chk.ty
  /-- lowering continuation succeeded -/
  rest :
    (do
          let baseSlot ← freshSlot
          let (ac, ptr) ← indexAddr (.slot baseSlot) s.lop (sp.elem.size s.low.scope.width)
          let lenSlot ← freshSlot
          let pSlot ← freshSlot
          let _ ← freshSlot
          let c3 ← copy s.low.scope.width (.slice false sp.elem) (.pair pSlot) s.low.dest
          pure
              (seqs
                [.tick 1, s.resolved.code, s.loCode, s.hiCode,
                  .bin baseSlot .add (.slot sp.addr) (.imm sp.off), ac,
                  .bin lenSlot .sub s.hop s.lop, .mov pSlot (.slot ptr),
                  .mov (pSlot + 1) (.slot lenSlot), c3]))
        s.afterHi =
      .ok (s.low.code, s.low.after)

/-- Array branch of `slice_sim`. -/
private theorem slice_sim_arr {width : Width} {s : SliceSimCtx width} {sp : SliceArrSpec}
    (pre : SliceSimPre s) (req : SliceArrReq s sp) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst
        (.value (.slice sp.path s.loVal (s.hiVal - s.loVal)) s.st.tick)
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨rB, sB⟩ := BindStep.of_bind req.rest
  obtain ⟨hBEq, hMidB⟩ := freshSlot_ok.1 sB.first
  obtain ⟨rAc, sAc⟩ := BindStep.of_bind sB.next
  obtain ⟨rLen, sLen⟩ := BindStep.of_bind sAc.next
  obtain ⟨hLenEq, hMidLen⟩ := freshSlot_ok.1 sLen.first
  obtain ⟨rP, sP⟩ := BindStep.of_bind sLen.next
  obtain ⟨hPEq, hMidP⟩ := freshSlot_ok.1 sP.first
  obtain ⟨rL, sL⟩ := BindStep.of_bind sP.next
  obtain ⟨-, hMidL⟩ := freshSlot_ok.1 sL.first
  obtain ⟨rC3, sC3⟩ := BindStep.of_bind sL.next
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 sC3.next
  obtain ⟨wr, checks⟩ :=
    expectWritableIf_ok ⟨s.chk.ctx, s.place, "`&mut` slice", s.exclusive⟩ req.checks
  have hAt :
    LocAt s.run s.low.scope s.fst₁ (.arr sp.elem sp.count) sp.path (.mem sp.addr sp.off) := by
    simpa [req.tyEq, req.locEq] using req.found.at_
  obtain ⟨home, hHome⟩ :=
    MemLocInfo.of_locAt (tgt := ⟨s.run, s.low.scope, s.fst₁, .arr sp.elem sp.count, sp.path⟩) hAt
  have aBelow : sp.addr < s.afterPlace.nextSlot :=
    (req.found.below sp.addr (by simp only [req.locEq, locSlots, List.mem_singleton])).1
  have hBinEq :
    Flat.BinOp.eval .add (s.fst₃.frame.slots sp.addr) (BitVec.ofNat width.bits sp.off) =
      BitVec.ofNat width.bits home.addr := by
    have hA2 : s.fst₃.frame.slots sp.addr = s.fst₁.frame.slots sp.addr := by
      have g₂ := req.growLo.slots
      rw [pre.freshH.slots sp.addr (by omega), req.freshL.slots sp.addr aBelow]
    rw [hA2]
    exact hHome.wordEq
  have hBaseWr : (!s.exclusive || home.writable) = true := by
    cases hEx : s.exclusive
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      exact (req.writable (wr hEx)).home hHome.homeEq
  have acOk := sAc.first
  rw [hBEq, hMidB] at acOk
  have c3Ok := sC3.first
  rw [hPEq, hMidL, hMidP, hMidLen, hAfter] at c3Ok
  rw [hBEq, hLenEq, hPEq, hMidLen] at lowCode
  have hTail :=
    slice_sim_tail pre (d :=
      ⟨sp.elem, .bin s.afterHi.nextSlot .add (.slot sp.addr) (.imm sp.off), rAc.val.1, rC3.val,
        s.afterHi.nextSlot, rAc.val.2, { s.afterHi with nextSlot := s.afterHi.nextSlot + 1 },
        rAc.mid,
        { s.fst₃ with
          frame := s.fst₃.frame.set s.afterHi.nextSlot (BitVec.ofNat width.bits home.addr) },
        sp.path, home, sp.count, 0⟩)
      ⟨acOk, c3Ok, lowCode,
        Reaches.bin_to ⟨s.afterHi.nextSlot, .add, .slot sp.addr, .imm sp.off⟩ hBinEq,
        OnlyFresh.set (Nat.le_refl _) _, Alloc.Grows.bump _ 1, by
        simpa only [pure, Except.pure, Except.ok.injEq] using checks.symm,
        ⟨Nat.lt_succ_self s.afterHi.nextSlot, ⟨hHome.homeEq, hHome.tyEq, hBaseWr⟩, by
          simp only [Frame.set_slots, ↓reduceIte, Nat.zero_mul, Nat.add_zero],
          ⟨req.loLeHi, pre.hiLt, by
            have hHiLe := req.hiLeCount
            dsimp only
            omega⟩⟩⟩
  simpa only [Nat.zero_add] using hTail

/-- Slice-specific parameters for `slice_sim_slice`. This is data. -/
private structure SliceSliceSpec where
  /-- whether the inner slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty
  /-- pair base slot -/
  pairSlot : Nat
  /-- path of the slice variable -/
  path : Path
  /-- unpacked held slice data -/
  held : HeldSliceData

/-- Evidence for `slice_sim_slice`. This is proof-only evidence. -/
private structure SliceSliceReq {width : Width} (s : SliceSimCtx width) (sp : SliceSliceSpec) :
    Prop where
  /-- resolved type is `.slice sp.exclusive sp.elem` -/
  tyEq : s.resolved.ty = .slice sp.exclusive sp.elem
  /-- resolved location is `.pair sp.pairSlot` -/
  locEq : s.resolved.loc = .pair sp.pairSlot
  /-- place resolution post-state -/
  found :
    PlaceFound s.run s.low.scope s.low.before s.afterPlace s.resolved
      { s.fst with cost := s.fst.cost + 1 } s.fst₁ sp.path
  /-- pair holds the inner slice -/
  holds :
    SliceHolds width (homeIn s.run s.low.scope) s.fst sp.pairSlot sp.exclusive sp.elem sp.held.array
      sp.held.start sp.held.len
  /-- lower bound does not exceed upper bound -/
  loLeHi : s.loVal ≤ s.hiVal
  /-- upper bound fits within inner slice length -/
  hiLeLen : s.hiVal ≤ sp.held.len
  /-- checker accepted the exclusive-of-shared check -/
  checks :
    (if s.exclusive && !sp.exclusive then
        (throw "an exclusive slice of a shared slice" : Except String (Option Ty))
      else pure (some (.slice s.exclusive sp.elem))) =
      .ok s.chk.ty
  /-- lowering continuation succeeded -/
  rest :
    (do
          let (ac, ptr) ← indexAddr (.slot sp.pairSlot) s.lop (sp.elem.size s.low.scope.width)
          let lenSlot ← freshSlot
          let pSlot ← freshSlot
          let _ ← freshSlot
          let c3 ← copy s.low.scope.width (.slice false sp.elem) (.pair pSlot) s.low.dest
          pure
              (seqs
                [.tick 1, s.resolved.code, s.loCode, s.hiCode, .skip, ac,
                  .bin lenSlot .sub s.hop s.lop, .mov pSlot (.slot ptr),
                  .mov (pSlot + 1) (.slot lenSlot), c3]))
        s.afterHi =
      .ok (s.low.code, s.low.after)

/-- Slice branch of `slice_sim`. -/
private theorem slice_sim_slice {width : Width} {s : SliceSimCtx width} {sp : SliceSliceSpec}
    (pre : SliceSimPre s) (req : SliceSliceReq s sp) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst
        (.value (.slice sp.held.array (sp.held.start + s.loVal) (s.hiVal - s.loVal)) s.st.tick)
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨rAc, sAc⟩ := BindStep.of_bind req.rest
  obtain ⟨rLen, sLen⟩ := BindStep.of_bind sAc.next
  obtain ⟨hLenEq, hMidLen⟩ := freshSlot_ok.1 sLen.first
  obtain ⟨rP, sP⟩ := BindStep.of_bind sLen.next
  obtain ⟨hPEq, hMidP⟩ := freshSlot_ok.1 sP.first
  obtain ⟨rL, sL⟩ := BindStep.of_bind sP.next
  obtain ⟨-, hMidL⟩ := freshSlot_ok.1 sL.first
  obtain ⟨rC3, sC3⟩ := BindStep.of_bind sL.next
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 sC3.next
  obtain ⟨shData, hSh⟩ :=
    SliceHoldsInfo.of_holds (tgt :=
      ⟨homeIn s.run s.low.scope, s.fst, sp.pairSlot, sp.exclusive, sp.elem, sp.held.array,
        sp.held.start, sp.held.len⟩)
      req.holds
  obtain ⟨c, hCellLoc⟩ :=
    CellLocInfo.of_locAt (tgt := ⟨s.run, s.low.scope, s.fst₁, s.resolved.ty, sp.path⟩)
      (by simp [req.locEq]) req.found.at_
  have hPlaceEq : Place.pair sp.pairSlot = c.place :=
    Option.some.inj (by simpa [req.locEq, cellPlaceOf] using hCellLoc.placeEq)
  have fBelow : sp.pairSlot < s.low.before.nextSlot :=
    (pre.before.inv.allocated.slots sp.pairSlot
        (List.mem_flatMap.2
          ⟨c, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, by
            simp only [Cell.slots, ← hPlaceEq, List.mem_cons, true_or]⟩)).1
  obtain ⟨hok, chkTy⟩ := ite_throw_ok req.checks
  have hBaseWr : (!s.exclusive || shData.home.writable) = true := by
    have hShWr := hSh.writable
    dsimp only at hShWr
    cases hExS : s.exclusive <;> cases hExIn : sp.exclusive
    · rfl
    · rfl
    · simp [hExS, hExIn] at hok
    · rw [hExIn] at hShWr
      exact hShWr
  have hInside := hSh.inside
  dsimp only at hInside
  have hBaseVal :
    s.fst₃.frame.slots sp.pairSlot =
      BitVec.ofNat width.bits (shData.home.addr + sp.held.start * sp.elem.size width) := by
    rw [pre.fresh₃.slots sp.pairSlot fBelow]
    exact hSh.ptrVal
  have c3Ok := sC3.first
  rw [hPEq, hMidL, hMidP, hMidLen, hAfter] at c3Ok
  rw [hLenEq, hPEq, hMidLen] at lowCode
  exact
    slice_sim_tail pre (d :=
      ⟨sp.elem, .skip, rAc.val.1, rC3.val, sp.pairSlot, rAc.val.2, s.afterHi, rAc.mid, s.fst₃,
        sp.held.array, shData.home, shData.count, sp.held.start⟩)
      ⟨sAc.first, c3Ok, lowCode, Reaches.skip s.fst₃, OnlyFresh.refl _ _, Alloc.Grows.refl _, chkTy,
        ⟨Nat.lt_of_lt_of_le fBelow pre.growPrefix.slots, ⟨hSh.homeEq, hSh.tyEq, hBaseWr⟩, hBaseVal,
          ⟨req.loLeHi, pre.hiLt, by
            have hHiLe := req.hiLeLen
            dsimp only
            omega⟩⟩⟩

/-- Unpacked bound-evaluation outputs for `slice_sim`. This is proof-only evidence. -/
private structure SliceBoundsOut {width : Width} (s : SliceSimCtx width) : Prop where
  /-- prefix invariants for `slice_sim_tail` -/
  pre : SliceSimPre s
  /-- evaluating `lo` touches only temporaries above `s.afterPlace` -/
  freshL : OnlyFresh s.afterPlace s.fst₁ s.fst₂
  /-- allocator grew from `s.afterPlace` to `s.afterLo` -/
  growLo : Alloc.Grows s.afterPlace s.afterLo

/-- Inputs for `slice_sim_eval_bounds`. This is data. -/
private structure SliceBoundsCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state -/
  st : State
  /-- initial Flat state -/
  fst : Flat.State width.bits
  /-- state after resolving the base place -/
  fst₁ : Flat.State width.bits
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- place being sliced -/
  place : Core.Place
  /-- lower bound atom -/
  loAtom : Atom
  /-- upper bound atom -/
  hiAtom : Atom
  /-- resolved place bind result -/
  placeRes : BindRes Resolved
  /-- lower bound bind result -/
  loRes : BindRes (Flat.Stmt × Flat.Operand)
  /-- upper bound bind result -/
  hiRes : BindRes (Flat.Stmt × Flat.Operand)
  /-- lower bound value -/
  loVal : Nat
  /-- upper bound value -/
  hiVal : Nat
  /-- resolved base path -/
  path : Path

/-- Evidence for `slice_sim_eval_bounds`. This is proof-only evidence. -/
private structure SliceBoundsReq {width : Width} (b : SliceBoundsCtx width) : Prop where
  /-- `Before` invariant -/
  before : Before b.run b.low b.chk (.slice b.exclusive b.place b.loAtom b.hiAtom) b.st b.fst
  /-- base place lowered -/
  hRes : resolvePlace b.low.scope b.place b.low.before = .ok (b.placeRes.val, b.placeRes.mid)
  /-- lower bound atom lowered -/
  hLo : atomOperand b.low.scope b.loAtom b.placeRes.mid = .ok (b.loRes.val, b.loRes.mid)
  /-- upper bound atom lowered -/
  hHi : atomOperand b.low.scope b.hiAtom b.loRes.mid = .ok (b.hiRes.val, b.hiRes.mid)
  /-- base place resolved -/
  found :
    PlaceFound b.run b.low.scope b.low.before b.placeRes.mid b.placeRes.val
      { b.fst with cost := b.fst.cost + 1 } b.fst₁ b.path
  /-- lower bound atom evaluated to `b.loVal` -/
  loEval : Atom.evalScalar width b.st.cells .usize b.loAtom = some b.loVal
  /-- upper bound atom evaluated to `b.hiVal` -/
  hiEval : Atom.evalScalar width b.st.cells .usize b.hiAtom = some b.hiVal

/-- Evaluates the lower and upper bound atoms of `slice_sim` after resolving the base place. -/
private theorem slice_sim_eval_bounds {width : Width} {b : SliceBoundsCtx width}
    (req : SliceBoundsReq b) :
    ∃ fst₂ fst₃,
      SliceBoundsOut
        ⟨b.run, b.low, b.chk, b.st, b.fst, b.fst₁, fst₂, fst₃, b.exclusive, b.place, b.loAtom,
          b.hiAtom, b.placeRes.val, b.placeRes.mid, b.loRes.val.1, b.loRes.val.2, b.loRes.mid,
          b.hiRes.val.1, b.hiRes.val.2, b.hiRes.mid, b.loVal, b.hiVal⟩ := by
  have g₁ := grows_resolve req.hRes
  have g₂ := grows_atomOp req.hLo
  have g₃ := grows_atomOp req.hHi
  have inv₀ := req.before.inv.tick
  have inv₁ := (req.found.fresh.inv inv₀).realloc (inv₀.allocated.grow g₁)
  obtain ⟨fst₂, outL⟩ :=
    atomOperand_usize (c :=
      ⟨⟨b.run, b.low.scope, b.placeRes.mid, b.st.tick, b.fst₁⟩, b.loAtom, b.loRes.mid,
        b.loRes.val.1, b.loRes.val.2, b.loVal⟩)
      inv₁ req.hLo req.loEval
  have inv₂ := (outL.fresh.inv inv₁).realloc (inv₀.allocated.grow (g₁.trans g₂))
  obtain ⟨fst₃, outH⟩ :=
    atomOperand_usize (c :=
      ⟨⟨b.run, b.low.scope, b.loRes.mid, b.st.tick, fst₂⟩, b.hiAtom, b.hiRes.mid, b.hiRes.val.1,
        b.hiRes.val.2, b.hiVal⟩)
      inv₂ req.hHi req.hiEval
  have hLt : b.hiVal < 2 ^ width.bits := by
    have hAtom := inv₀.atom_lt (Atom.evalScalar_eval req.hiEval)
    simpa only [Scalar.size] using hAtom
  have lBelow : ∀ k, b.loRes.val.2 = .slot k → k < b.loRes.mid.nextSlot := by
    intro k hk
    have hLo :
      atomOperand b.low.scope b.loAtom b.placeRes.mid =
        .ok ((b.loRes.val.1, b.loRes.val.2), b.loRes.mid) :=
      req.hLo
    rw [hk] at hLo
    exact
      atomOperand_below (c := ⟨b.run, b.low.scope, b.placeRes.mid, b.st.tick, b.fst₁⟩) inv₁
        ⟨b.loAtom, b.loRes.val.1, k, b.loRes.mid⟩ hLo
  have below₃ :
    ∀ k, (b.loRes.val.2 = .slot k ∨ b.hiRes.val.2 = .slot k) → k < b.hiRes.mid.nextSlot := by
    rintro k (hk | hk)
    · exact Nat.lt_of_lt_of_le (lBelow k hk) g₃.slots
    · have hHi :
        atomOperand b.low.scope b.hiAtom b.loRes.mid =
          .ok ((b.hiRes.val.1, b.hiRes.val.2), b.hiRes.mid) :=
        req.hHi
      rw [hk] at hHi
      exact
        atomOperand_below (c := ⟨b.run, b.low.scope, b.loRes.mid, b.st.tick, fst₂⟩) inv₂
          ⟨b.hiAtom, b.hiRes.val.1, k, b.hiRes.mid⟩ hHi
  exact
    ⟨fst₂, fst₃,
      ⟨req.before, req.found.reach, outL.reach, outH.reach,
        req.found.fresh.trans
          ((outL.fresh.mono g₁.slots).trans (outH.fresh.mono (g₁.trans g₂).slots)),
        outH.fresh, (g₁.trans g₂).trans g₃, outL.evalEq, outH.evalEq, lBelow, below₃, hLt⟩,
      outL.fresh, g₂⟩

/-- Dispatch bundle for the array/slice cases of `slice_sim`. This is proof-only evidence. -/
private structure SliceDispatchReq {width : Width} (s : SliceSimCtx width) (path : Path)
    (cell : Cell) (val : Val) (out : Outcome) : Prop where
  /-- evaluated bound invariants -/
  bnd : SliceBoundsOut s
  /-- place resolution post-state -/
  found :
    PlaceFound s.run s.low.scope s.low.before s.afterPlace s.resolved
      { s.fst with cost := s.fst.cost + 1 } s.fst₁ path
  /-- writability transfers to root -/
  writable : Check.placeWritable s.chk.ctx s.place = .ok true → RootWritable s.run s.low.scope path
  /-- cell holds `val` -/
  held : HeldPlace s.run s.low.scope s.fst s.resolved.ty s.resolved.loc val cell
  /-- Core slice evaluation produced `out` -/
  evalVal :
    (match some val with
      | some (.agg elems) =>
        if s.loVal ≤ s.hiVal ∧ s.hiVal ≤ elems.length then
          some (Outcome.value (.slice path s.loVal (s.hiVal - s.loVal)) s.st.tick)
        else none
      | some (.slice array start len) =>
        if s.loVal ≤ s.hiVal ∧ s.hiVal ≤ len then
          some (Outcome.value (.slice array (start + s.loVal) (s.hiVal - s.loVal)) s.st.tick)
        else none
      | _ => none) =
      some out
  /-- type check continuation -/
  checks :
    (match s.resolved.ty with
      | .arr elem _ => do
        if s.exclusive then
          Check.expectWritable s.chk.ctx s.place "`&mut` slice"
        return some (Ty.slice s.exclusive elem)
      | .slice ex elem => do
        if s.exclusive && !ex then
          throw "an exclusive slice of a shared slice"
        return some (Ty.slice s.exclusive elem)
      | t => throw s!"a slice of a value of type {repr t}, which is not an array or slice") =
      .ok s.chk.ty
  /-- lowering continuation -/
  rest :
    (do
          let (baseCode, baseSlot, elem) ←
            match s.resolved.ty, s.resolved.loc with
            | .arr elem _, .mem a o =>
              do
                let t ← freshSlot
                pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
            | .slice _ elem, .pair f =>
              pure (Flat.Stmt.skip, f, elem)
            | _, _ =>
              refuse "a slice of a value that is not an array or a slice"
          let (ac, ptr) ← indexAddr (.slot baseSlot) s.lop (elem.size s.low.scope.width)
          let len ← freshSlot
          let pair ← freshSlot
          let _ ← freshSlot
          let c3 ← copy s.low.scope.width (.slice false elem) (.pair pair) s.low.dest
          return seqs
              [.tick 1, s.resolved.code, s.loCode, s.hiCode, baseCode, ac,
                .bin len .sub s.hop s.lop, .mov pair (.slot ptr), .mov (pair + 1) (.slot len), c3])
        s.afterHi =
      .ok (s.low.code, s.low.after)

/-- Target place, cell, value, and outcome for `slice_sim_dispatch`. This is data. -/
private structure SliceDispatchTarget where
  /-- resolved runtime path -/
  path : Path
  /-- backing cell of the place -/
  cell : Cell
  /-- Core value stored at the place -/
  val : Val
  /-- Core evaluation outcome -/
  out : Outcome

/-- Element type and length of an array cell in `slice_sim_dispatch`. This is data. -/
private structure SliceArrShape where
  /-- element type -/
  elem : Ty
  /-- array length -/
  count : Nat

/-- Array-cell arm of `slice_sim_dispatch`. -/
private theorem slice_sim_dispatch_arr {width : Width} {s : SliceSimCtx width}
    {t : SliceDispatchTarget} {shape : SliceArrShape}
    (req : SliceDispatchReq s t.path t.cell t.val t.out)
    (hCTy : t.cell.ty = .arr shape.elem shape.count) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst t.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have rest := req.rest
  have checks := req.checks
  have eval := req.evalVal
  have hRTy : s.resolved.ty = .arr shape.elem shape.count := req.held.tyEq.symm.trans hCTy
  rw [hRTy] at rest checks
  cases hLoc : s.resolved.loc with
  | mem a o =>
    rw [hLoc] at rest
    dsimp only at rest
    simp only [pure_bind] at rest
    obtain ⟨elems, hValEq, hLen⟩ :=
      holds_arr (c := ⟨homeIn s.run s.low.scope, s.fst, t.cell, t.val⟩) hCTy req.held.holds
    dsimp only at hValEq
    rw [hValEq] at eval
    dsimp only at eval
    split at eval
    · rename_i hBnds
      rw [← Option.some.inj eval]
      have hHiLe : s.hiVal ≤ shape.count := by
        have h2 := hBnds.2
        omega
      exact
        slice_sim_arr (sp := ⟨shape.elem, shape.count, a, o, t.path⟩) req.bnd.pre
          ⟨hRTy, hLoc, req.found, req.writable, req.bnd.freshL, req.bnd.growLo, hBnds.1, hHiLe,
            checks, rest⟩
    · cases eval
  | none
  | slot _
  | pair _ =>
    rw [hLoc] at rest
    dsimp only at rest
    simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- Exclusivity and element type of a slice cell in `slice_sim_dispatch`. This is data. -/
private structure SliceCellKind where
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- element type -/
  elem : Ty

/-- Slice-cell arm of `slice_sim_dispatch`. -/
private theorem slice_sim_dispatch_slice {width : Width} {s : SliceSimCtx width}
    {t : SliceDispatchTarget} {kind : SliceCellKind}
    (req : SliceDispatchReq s t.path t.cell t.val t.out)
    (hCTy : t.cell.ty = .slice kind.exclusive kind.elem) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst t.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  have rest := req.rest
  have checks := req.checks
  have eval := req.evalVal
  have hRTy : s.resolved.ty = .slice kind.exclusive kind.elem := req.held.tyEq.symm.trans hCTy
  rw [hRTy] at rest checks
  cases hLoc : s.resolved.loc with
  | pair f =>
    rw [hLoc] at rest
    dsimp only at rest
    simp only [pure_bind] at rest
    have checks' :
      (if s.exclusive && !kind.exclusive then
          (throw "an exclusive slice of a shared slice" : Except String (Option Ty))
        else pure (some (.slice s.exclusive kind.elem))) =
        .ok s.chk.ty := by
      dsimp only at checks
      by_cases hBad : (s.exclusive && !kind.exclusive) = true
      · simp only [hBad, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
          reduceCtorEq] at checks
      · simp only [hBad] at checks ⊢
        exact checks
    obtain ⟨sd, hSlice⟩ :=
      holds_slice (c := ⟨homeIn s.run s.low.scope, s.fst, t.cell, t.val⟩) hCTy req.held.holds
    dsimp only at hSlice
    have hSlotEq : f = sd.ptrSlot := by
      have hP := req.held.pairLoc sd.ptrSlot hSlice.placeEq
      rw [hLoc] at hP
      exact Loc.pair.inj hP
    subst hSlotEq
    rw [hSlice.valEq] at eval
    dsimp only at eval
    split at eval
    · rename_i hBnds
      rw [← Option.some.inj eval]
      exact
        slice_sim_slice (sp := ⟨kind.exclusive, kind.elem, sd.ptrSlot, t.path, sd⟩) req.bnd.pre
          ⟨hRTy, hLoc, req.found, hSlice.holds, hBnds.1, hBnds.2, checks', rest⟩
    · cases eval
  | none
  | slot _
  | mem _ _ =>
    rw [hLoc] at rest
    dsimp only at rest
    simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- Dispatches `slice_sim` between array places and slice places. -/
private theorem slice_sim_dispatch {width : Width} {s : SliceSimCtx width} {t : SliceDispatchTarget}
    (req : SliceDispatchReq s t.path t.cell t.val t.out) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst t.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  cases hCTy : t.cell.ty with
  | arr elem n => exact slice_sim_dispatch_arr (shape := ⟨elem, n⟩) req hCTy
  | slice ex elem => exact slice_sim_dispatch_slice (kind := ⟨ex, elem⟩) req hCTy
  | _ =>
    have rest := req.rest
    have hRTy : s.resolved.ty = t.cell.ty := req.held.tyEq.symm
    rw [hRTy, hCTy] at rest
    dsimp only at rest
    simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- A slice of an array or slice place puts the address of its first element and its length in
the destination: the address of the array's or the slice's first element, then
`sliceTail_stored`. -/
public theorem slice_sim (width : Width) (exclusive : Bool) (p : Core.Place) (lo hi : Atom) :
    ExpSim width (.slice exclusive p lo hi) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_slice, lowerSlice] at lowered
  obtain ⟨rP, stepP⟩ := BindStep.of_bind lowered
  obtain ⟨rLo, stepLo⟩ := BindStep.of_bind stepP.next
  obtain ⟨rHi, stepHi⟩ := BindStep.of_bind stepLo.next
  have hT := before.typed
  simp only [Check.typeOf] at hT
  cases hLoT : Check.expectAtom chk.ctx lo .usize "the start of a slice" with
  | error _ => simp only [hLoT, bind, Except.bind, reduceCtorEq] at hT
  | ok _ =>
    simp only [hLoT, bind, Except.bind] at hT
    cases hHiT : Check.expectAtom chk.ctx hi .usize "the end of a slice" with
    | error _ => simp only [hHiT, reduceCtorEq] at hT
    | ok _ =>
      simp only [hHiT] at hT
      cases typedP : Check.placeTy chk.ctx p with
      | error _ => simp only [typedP, reduceCtorEq] at hT
      | ok t =>
        simp only [typedP] at hT
        simp only [Exp.eval] at eval
        split at eval
        case h_2 => simp only [reduceCtorEq] at eval
        rename_i path l h hres hl hh
        rw [before.inv.runOk.coreWidth] at hl hh
        have hFound := before.placeFound stepP.first typedP hres
        obtain ⟨fst₁, found⟩ := hFound.found
        obtain ⟨fst₂, fst₃, hBnd⟩ :=
          slice_sim_eval_bounds (b :=
            ⟨run, low, chk, st, fst, fst₁, exclusive, p, lo, hi, rP, rLo, rHi, l, h, path⟩)
            ⟨before, stepP.first, stepLo.first, stepHi.first, found, hl, hh⟩
        cases hv' : st.get path with
        | none => simp only [hv', reduceCtorEq] at eval
        | some
          v =>
          obtain ⟨c, hHeld⟩ :=
            locAt_holds (t :=
              ⟨⟨run, low.scope, low.before, st, fst⟩, fst₁, rP.val.ty, path, rP.val.loc, v⟩)
              before.inv found.at_ hv'
          rw [← hFound.ty] at hT
          simp only [hv'] at eval
          exact
            slice_sim_dispatch (t := ⟨path, c, v, out⟩)
              ⟨hBnd, found, hFound.writable, hHeld, eval, hT, stepHi.next⟩

end Millipede.Lower.Sim

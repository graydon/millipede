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

/-! ## Whole cells -/

/-- A whole cell holds the value at its path. -/
private theorem Inv.rootHolds {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {root : Nat} {cell : Cell} {val : Val},
      cellAt (cellsOf c.run c.scope) root = some cell →
        c.state.get ⟨root, []⟩ = some val →
        Holds width (homeIn c.run c.scope) c.flatState cell val := by
  intro root cell val hCell hGet
  obtain ⟨lt, idx⟩ := cellAt_index hCell
  rw [← inv.cells.1] at idx lt
  refine inv.cells.2 _ _ _ idx ?_
  simp only [State.get, State.cellAt_index lt] at hGet
  cases e : c.state.cells[c.state.cells.length - 1 - root]? <;>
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

/-- Unpacked memory-location evidence from `LocAt ... (.mem addr off)`. Proof-only evidence. -/
public structure MemLocInfo {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (ty : Ty) (path : Path) (addr off : Nat) (home : PathHome) :
    Prop where
  /-- path maps to `home` -/
  homeEq : homeIn run scope path = some home
  /-- home type matches `ty` -/
  tyEq : home.ty = ty
  /-- slot value plus offset equals `home.addr` without wrapping when non-empty -/
  addrEq : 0 < ty.size width → (fst.frame.slots addr).toNat + off = home.addr
  /-- wrapping word sum equals `home.addr` -/
  wordEq : fst.frame.slots addr + BitVec.ofNat width.bits off = BitVec.ofNat width.bits home.addr
  /-- any cell owning `addr` holds a reference -/
  refOnly : ∀ c ∈ cellsOf run scope, addr ∈ c.slots → c.isRef = true

/-- Unpacks `LocAt ... (.mem addr off)` into `MemLocInfo`. -/
public theorem MemLocInfo.of_locAt {width : Width} {run : Run width} {scope : Scope}
    {fst : Flat.State width.bits} :
    ∀ {ty : Ty} {path : Path} {addr off : Nat},
      LocAt run scope fst ty path (.mem addr off) →
        ∃ home, MemLocInfo run scope fst ty path addr off home := by
  intro ty path addr off h
  obtain ⟨home, hRaw⟩ := h
  refine ⟨home, ?_⟩
  revert hRaw
  simpa only [and_imp] using @MemLocInfo.mk width run scope fst ty path addr off home

/-- Unpacked whole-cell evidence from `LocAt` on a non-memory location. Proof-only evidence. -/
public structure CellLocInfo {width : Width} (run : Run width) (scope : Scope) (ty : Ty)
    (path : Path) (loc : Loc) (cell : Cell) : Prop where
  /-- path has no field or index selectors -/
  selEmpty : path.sel = []
  /-- root cell lookup gives `cell` -/
  cellEq : cellAt (cellsOf run scope) path.root = some cell
  /-- location matches `cell.place` -/
  placeEq : cellPlaceOf loc = some cell.place
  /-- cell type matches `ty` -/
  tyEq : cell.ty = ty

/-- Unpacks `LocAt` on a slot, pair, or none location into `CellLocInfo`. -/
public theorem CellLocInfo.of_locAt {width : Width} {run : Run width} {scope : Scope}
    {fst : Flat.State width.bits} :
    ∀ {ty : Ty} {path : Path} {loc : Loc},
      (∀ a o, loc ≠ .mem a o) →
        LocAt run scope fst ty path loc → ∃ cell, CellLocInfo run scope ty path loc cell := by
  intro ty path loc hNotMem h
  cases loc with
  | mem a o => exact (hNotMem a o rfl).elim
  | none
  | slot _
  | pair _ =>
    obtain ⟨selEmpty, cell, hRaw⟩ := h
    exact ⟨cell, selEmpty, hRaw.1, hRaw.2.1, hRaw.2.2⟩

/-- Data returned when unpacking `SliceHolds`. -/
private structure SliceHoldsData where
  /-- home of the underlying array -/
  home : PathHome
  /-- length of the underlying array -/
  count : Nat

/-- Unpacked `SliceHolds` fields. Proof-only evidence. -/
private structure SliceHoldsInfo {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ptrSlot : Nat) (exclusive : Bool) (elem : Ty) (array : Path)
    (start len : Nat) (d : SliceHoldsData) : Prop where
  /-- array path maps to `d.home` -/
  homeEq : homeOf array = some d.home
  /-- home has array type `.arr elem d.count` -/
  tyEq : d.home.ty = .arr elem d.count
  /-- slice bounds stay within the array -/
  inside : start + len ≤ d.count
  /-- array is writable when the slice is exclusive -/
  writable : (!exclusive || d.home.writable) = true
  /-- slice length fits in a machine word -/
  lenLt : len < 2 ^ width.bits
  /-- pointer slot holds the first element's address -/
  ptrVal : fst.frame.slots ptrSlot = BitVec.ofNat width.bits (d.home.addr + start * elem.size width)
  /-- length slot holds `len` -/
  lenVal : fst.frame.slots (ptrSlot + 1) = BitVec.ofNat width.bits len

/-- Unpacks `SliceHolds` into `SliceHoldsData` and `SliceHoldsInfo`. -/
private theorem SliceHoldsInfo.of_holds {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} :
    ∀ {ptrSlot : Nat} {exclusive : Bool} {elem : Ty} {array : Path} {start len : Nat},
      SliceHolds width homeOf fst ptrSlot exclusive elem array start len →
        ∃ d, SliceHoldsInfo homeOf fst ptrSlot exclusive elem array start len d := by
  intro ptrSlot exclusive elem array start len h
  obtain ⟨home, count, hRaw⟩ := h
  refine ⟨⟨home, count⟩, ?_⟩
  revert hRaw
  simpa only [and_imp] using
    @SliceHoldsInfo.mk width homeOf fst ptrSlot exclusive elem array start len ⟨home, count⟩

/-! ## Facts the cases share -/

/-- A slot at or above the first free slot is no cell's and not the hidden pointer's. -/
private theorem allocated_temp {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    (h : Allocated run scope alloc) :
    ∀ {t : Nat},
      alloc.nextSlot ≤ t → (∀ c ∈ cellsOf run scope, t ∉ c.slots) ∧ t ∉ hiddenSlots scope :=
  fun {t} ge =>
  ⟨fun c hc ht => by
    have := (h.slots t (List.mem_flatMap.2 ⟨c, hc, ht⟩)).1
    omega, fun ht => by
    have := h.hidden t ht
    omega⟩

/-- The place a reference's word names lives in memory at that word, read from a slot. -/
private theorem Inv.derefAt {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {path : Path} {home : PathHome} {slot : Nat},
      homeIn c.run c.scope path = some home →
        c.flatState.frame.slots slot = BitVec.ofNat width.bits home.addr →
        (∀ d ∈ cellsOf c.run c.scope, slot ∈ d.slots → d.isRef = true) →
        LocAt c.run c.scope c.flatState home.ty path (.mem slot 0) := by
  intro path home slot hHome hSlot hRef
  refine ⟨home, hHome, rfl, fun pos => ?_, by simp [hSlot], hRef⟩
  have hFits := (inv.pathValue hHome).1
  rw [hSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_zero]

/-- A path's home is readable. -/
-- readability-allow: binders (public LowerSimPlace API called by LowerCtExpr, LowerSimMatch)
public theorem Inv.homeReadable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    fst.mem.readable home.addr (home.ty.size width) = true := by
  obtain ⟨root, hRoot⟩ := RootMemCell.of_homeIn h
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? hRoot.cell) _ rfl
  dsimp only at readable
  have hLo := hRoot.lo
  have hHi := hRoot.hi
  simpa [Nat.add_sub_cancel' hLo] using
    readable_within readable (start := home.addr - root.base) (len := home.ty.size width) (by omega)

/-- A slot of a cell that holds a reference is no other cell's, so no code writes it. -/
private theorem Inv.refSlot {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {root slot : Nat} {cell : Cell},
      cellAt (cellsOf c.run c.scope) root = some cell →
        slot ∈ cell.slots →
        cell.isRef = true → ∀ d ∈ cellsOf c.run c.scope, slot ∈ d.slots → d.isRef = true := by
  intro root slot cell hCell inC hRef d hd inD
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  have hi := (cellAt_index hCell).2
  by_cases same : (cellsOf c.run c.scope).length - 1 - root = j
  · rw [same, hj] at hi
    cases hi
    exact hRef
  · exact absurd inD (slots_apart inv.slots ⟨same, hi, hj⟩ inC)

/-- `indexAddr` puts into a fresh slot the base plus the index times the element size, packaged as
a `FreshPhase`. -/
private theorem indexAddr_phase {w : Nat} {ctx : Flat.Ctx w} {alloc after : Alloc}
    {fst : Flat.State w} :
    ∀ {base index : Flat.Operand} {elemSize destSlot : Nat} {code : Flat.Stmt},
      indexAddr base index elemSize alloc = .ok ((code, destSlot), after) →
        (∀ k, (base = .slot k ∨ index = .slot k) → k < alloc.nextSlot) →
        alloc.nextSlot ≤ destSlot ∧
          destSlot < after.nextSlot ∧
          FreshPhase ctx alloc after code fst fun fst' =>
            fst'.frame.slots destSlot =
              base.eval fst.frame + index.eval fst.frame * BitVec.ofNat w elemSize := by
  intro base index elemSize destSlot code lowered reads
  simp only [indexAddr] at lowered
  have h1 := freshSlot_bind_ok lowered
  split at h1
  · rename_i hOne
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    subst hAfter
    refine
      ⟨Nat.le_refl _, Nat.lt_succ_self _,
        FreshPhase.of_bin (Nat.le_refl _) (Alloc.Grows.bump alloc 1) ?_⟩
    simp [Frame.set_slots, Flat.BinOp.eval, hOne]
  · have h2 := freshSlot_bind_ok h1
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    subst hAfter
    refine
      ⟨Nat.le_refl _, by
        dsimp only
        omega, ?_⟩
    have hWrites :
      ∀
        d ∈
          pureWrites
            (seqs
              [.bin (alloc.nextSlot + 1) .mul index (.imm elemSize),
                .bin alloc.nextSlot .add base (.slot (alloc.nextSlot + 1))]),
        alloc.nextSlot ≤ d := by
      intro d hd
      simp only [seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
      omega
    refine FreshPhase.of_isPure rfl hWrites (Alloc.Grows.bump alloc 2) ?_
    have hBaseSame : ∀ v, base.eval (fst.frame.set (alloc.nextSlot + 1) v) = base.eval fst.frame :=
      fun v =>
      (OnlyFresh.set (alloc := alloc) (fst := fst) (Nat.le_succ _) v).operand fun k h =>
        reads k (.inl h)
    simp [seqs, runPure, Frame.set_slots, Flat.BinOp.eval, hBaseSame]

/-- Advances a memory `LocAt` across a single selector step of fixed offset `delta`. -/
private theorem LocAt.step {width : Width} {run : Run width} {scope : Scope}
    {fst : Flat.State width.bits} :
    ∀ {parentTy subTy : Ty} {path : Path} {idx delta addrSlot off : Nat},
      LocAt run scope fst parentTy path (.mem addrSlot off) →
        (∀ addr, selAddr width parentTy addr [idx] = some (addr + delta, subTy)) →
        LocAt run scope fst subTy { path with sel := path.sel ++ [idx] }
          (.mem addrSlot (off + delta)) := by
  intro parentTy subTy path idx delta addrSlot off at_ sel
  obtain ⟨home, info⟩ := MemLocInfo.of_locAt at_
  have hSel := sel home.addr
  have within := selAddr_within width [idx] parentTy home.addr (home.addr + delta) subTy hSel
  have hHomeSnoc :
    homeIn run scope { path with sel := path.sel ++ [idx] } =
      some ⟨home.addr + delta, subTy, home.writable⟩ := by
    simp [homeIn_snoc info.homeEq, info.tyEq, hSel]
  refine
    ⟨⟨home.addr + delta, subTy, home.writable⟩, hHomeSnoc, rfl, fun pos => ?_, ?_, info.refOnly⟩
  · rw [← Nat.add_assoc, info.addrEq (by omega)]
  · rw [BitVec.ofNat_add home.addr delta, ← info.wordEq, BitVec.ofNat_add]
    ac_rfl

/-- Unpacks an `if c then throw msg else pure x = .ok r` guard. -/
private theorem ite_throw_ok {α : Type} {c : Prop} [Decidable c] {msg : String} {x r : α}
    (h : (if c then (throw msg : Except String α) else pure x) = .ok r) : ¬c ∧ r = x := by
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at h
  exact ⟨‹_›, h.symm⟩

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

/-- Variable case of `resolvePlace_ty`. -/
private theorem resolvePlace_ty_var (agrees : Agrees scope ctx) :
    ∀ {idx : Nat} {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope (.var idx) a = .ok (r, a') →
        Check.placeTy ctx (.var idx) = .ok t → r.ty = t := by
  intro idx a a' r t low typed
  cases hv : scope.vars[idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at low
  | some
    var =>
    obtain ⟨cv, hc, hTyV⟩ : ∃ cv, ctx.vars[idx]? = some cv ∧ cv.ty = t := by
      simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
      split at typed
      · exact ⟨_, ‹_›, Except.ok.inj typed⟩
      · cases typed
    have tyEq : cv.ty = var.ty := by
      simpa only [hc, hv, List.getElem?_map, Option.map_some, Option.some.injEq] using
        congrArg (·[idx]?) agrees.vars
    simp only [resolvePlace, hv] at low
    rw [← hTyV, tyEq]
    cases hHome : var.home with
    | none =>
      simp only [hHome] at low
      rw [← (M.pure_ok.1 low).1]
    | frame _ =>
      simp only [hHome] at low
      have hF := freshSlot_bind_ok low
      rw [← (M.pure_ok.1 hF).1]
    | slot _ =>
      simp only [hHome] at low
      cases hTy : var.ty <;> simp only [hTy] at low
      all_goals rw [← (M.pure_ok.1 low).1]

/-- The type `resolvePlace` gives a place is the checker's. -/
public theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, low, typed => resolvePlace_ty_var agrees low typed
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
      rw [← (M.pure_ok.1 rest).1, hty]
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
      have hF := freshSlot_bind_ok stepW.next
      rw [← (M.pure_ok.1 hF).1, hty]

/-- The induction hypothesis of `resolvePlace_found` for a place's base. -/
public abbrev BaseFound (run : Run width) (scope : Scope) (ctx : Check.Ctx) (st : State)
    (alloc : Alloc) (fst : Flat.State width.bits) (base : Core.Place) : Prop :=
  ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
    Resolves scope ctx st alloc base r mid t path → Found run scope ctx alloc mid fst base r t path

/-- Resolves a variable kept in a single-slot or wide-pair home. -/
private theorem found_var_slot (inv : Inv run scope alloc st fst) :
    ∀ {idx homePos : Nat} {var : Var} {r : Resolved} {mid : Alloc},
      scope.vars[idx]? = some var →
        var.home = .slot homePos →
        resolvePlace scope (.var idx) alloc = .ok (r, mid) →
        ∃ fst', PlaceFound run scope alloc mid r fst fst' ⟨st.cells.length - 1 - idx, []⟩ := by
  intro idx homePos var r mid hv home hLow
  have lt : idx < st.cells.length := by
    rw [inv.cells.1]
    exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := run) hv)).1
  have cell :
    cellAt (cellsOf run scope) (st.cells.length - 1 - idx) =
      some (varCell width run.dataAddr var) := by
    simp only [cellAt, ← inv.cells.1, show st.cells.length - 1 - idx < st.cells.length by omega,
      ↓reduceIte, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
      cellsOf_var hv]
  have hCellSlot :
    ∀ m ∈ (varCell width run.dataAddr var).slots, m < alloc.nextSlot ∧ m ∉ hiddenSlots scope :=
    fun m hm =>
    inv.allocated.slots m (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? (cellsOf_var hv), hm⟩)
  cases hty : var.ty with
  | scalar sc =>
    simp only [resolvePlace, hv, home, hty, inv.scopeWidth] at hLow
    by_cases hw : Ty.isWide width (.scalar sc) = true
    · simp only [hw, ↓reduceIte] at hLow
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hLow
      exact
        ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
          ⟨rfl, _, cell, by simp only [varCell, home, hty, hw, ↓reduceIte, cellPlaceOf], by
            simp only [varCell, home, hty, hw, ↓reduceIte]⟩,
          fun m hm =>
          hCellSlot m
            (by simpa only [varCell, home, hty, hw, ↓reduceIte, Cell.slots, locSlots] using hm)⟩
    · have hw' : Ty.isWide width (.scalar sc) = false := Bool.eq_false_iff.2 hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte] at hLow
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hLow
      exact
        ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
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
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hLow
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        ⟨rfl, _, cell, by
          simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte, cellPlaceOf], by
          simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte]⟩,
        fun m hm =>
        hCellSlot m
          (by
            simpa only [varCell, home, hty, Ty.isWide, Cell.slots, locSlots,
              ite_eq_right Bool.false_ne_true] using hm)⟩

/-- Resolves a variable kept in a stack-frame home by `frameAddr`. -/
private theorem found_var_frame (inv : Inv run scope alloc st fst) :
    ∀ {idx homePos : Nat} {var : Var} {r : Resolved} {mid : Alloc},
      scope.vars[idx]? = some var →
        var.home = .frame homePos →
        resolvePlace scope (.var idx) alloc = .ok (r, mid) →
        ∃ fst', PlaceFound run scope alloc mid r fst fst' ⟨st.cells.length - 1 - idx, []⟩ := by
  intro idx homePos var r mid hv home hLow
  have lt : idx < st.cells.length := by
    rw [inv.cells.1]
    exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := run) hv)).1
  have cell :
    cellAt (cellsOf run scope) (st.cells.length - 1 - idx) =
      some (varCell width run.dataAddr var) := by
    simp only [cellAt, ← inv.cells.1, show st.cells.length - 1 - idx < st.cells.length by omega,
      ↓reduceIte, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
      cellsOf_var hv]
  simp only [resolvePlace, hv, home] at hLow
  have hF := freshSlot_bind_ok hLow
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF
  have vc :
    varCell width run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + homePos), var.writable⟩ := by
    simp only [varCell, home]
  obtain ⟨fits, -⟩ :=
    inv.spans _ (List.mem_of_getElem? (cellsOf_var hv))
      ⟨run.dataAddr + homePos, var.ty.size width, var.writable⟩ (by simp only [Cell.span, vc])
  have temp := allocated_temp inv.allocated (Nat.le_refl alloc.nextSlot)
  refine
    ⟨_, Reaches.frameAddr fst _ homePos, OnlyFresh.set (Nat.le_refl _) _,
      ⟨⟨run.dataAddr + homePos, var.ty, var.writable⟩, by
        simp only [homeIn, pathHome, cell, vc, selAddr, Option.map_some], rfl, fun pos => ?_, by
        simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.add_zero], fun d hd ht =>
        absurd ht (temp.1 d hd)⟩,
      fun m hm => ?_⟩
  · have hFits : run.dataAddr + homePos + var.ty.size width ≤ 2 ^ width.bits := fits
    have hPos : 0 < var.ty.size width := pos
    simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [locSlots, List.mem_singleton] at hm
    subst hm
    exact ⟨Nat.lt_succ_self _, temp.2⟩

/-- A variable resolves to its cell: in slots or nowhere, in place, or in memory at the address
of its bytes, which `frameAddr` puts in a fresh slot. -/
private theorem found_var (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) :
    ∀ {idx : Nat} {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
      Resolves scope ctx st alloc (.var idx) r mid t path →
        Found run scope ctx alloc mid fst (.var idx) r t path := by
  intro idx r mid t path ⟨lowered, typed, resolved⟩
  cases hv : scope.vars[idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at lowered
  | some
    var =>
    have lt : idx < st.cells.length := by
      rw [inv.cells.1]
      exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := run) hv)).1
    have cell :
      cellAt (cellsOf run scope) (st.cells.length - 1 - idx) =
        some (varCell width run.dataAddr var) := by
      simp only [cellAt, ← inv.cells.1, show st.cells.length - 1 - idx < st.cells.length by omega,
        ↓reduceIte, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
        cellsOf_var hv]
    simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
    subst resolved
    refine ⟨resolvePlace_ty agrees _ lowered typed, ?_, fun w => ⟨_, cell, ?_⟩⟩
    · cases home : var.home with
      | none =>
        simp only [resolvePlace, hv, home] at lowered
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
        exact
          ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
            ⟨rfl, _, cell, by simp only [varCell, home, cellPlaceOf], by simp only [varCell, home]⟩,
            fun m hm =>
            inv.allocated.slots m
              (List.mem_flatMap.2
                ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                  simpa only [varCell, home, Cell.slots, locSlots] using hm⟩)⟩
      | slot s => exact found_var_slot inv hv home lowered
      | frame off => exact found_var_frame inv hv home lowered
    · have hw := congrArg (·[idx]?) agrees.writable
      cases hc : ctx.vars[idx]? <;>
        simp only [Check.placeWritable, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
          List.getElem?_map, hv, Option.map_some, Option.some.injEq] at w hw
      · cases w
      · unfold varCell
        split <;> (try split) <;> (try split) <;> dsimp only <;> rw [← hw] <;> exact Except.ok.inj w

/-- A field resolves to its offset past its structure's address. -/
private theorem found_field (inv : Inv run scope alloc st fst) {base : Core.Place}
    (ih : BaseFound run scope ctx st alloc fst base) :
    ∀ {k : Nat} {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
      Resolves scope ctx st alloc (.field base k) r mid t path →
        Found run scope ctx alloc mid fst (.field base k) r t path := by
  intro k r mid t path ⟨low, typed, resolved⟩
  simp only [resolvePlace] at low
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb
  subst resolved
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
      cases hget : fields.get? k <;> cases hoff : (fields.fieldOffsets scope.width)[k]? <;>
        simp only [hget, hoff, M.refuse_ok] at rest
      rename_i fty delta
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
      have hFtyEq : fty = t := by simpa only [hget, pure, Except.pure, Except.ok.injEq] using typed
      rw [inv.scopeWidth] at hoff
      have hAt : LocAt run scope fst₁ (.struct fields linear) bp (.mem addr off) := by
        simpa [hLoc, hTy] using fb.at_
      rw [← hFtyEq]
      refine
        ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, ?_, by simpa [hLoc, locSlots] using fb.below⟩,
          hBase.writable⟩
      exact hAt.step fun a => by simp only [selAddr, hget, hoff]
    | none
    | slot _
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-- Unpacked target home evidence from `refAddr`. This is proof-only evidence. -/
private structure RefTargetInfo (run : Run width) (scope : Scope) (exclusive : Bool) (target : Ty)
    (path : Path) (word : Nat) (home : PathHome) : Prop where
  /-- path maps to `home` -/
  homeEq : homeIn run scope path = some home
  /-- home type matches `target` -/
  tyEq : home.ty = target
  /-- exclusive reference implies root is writable -/
  writable : exclusive = true → RootWritable run scope path
  /-- address word equals `home.addr` -/
  addrEq : word = home.addr

/-- Unpacks `refAddr` into `RefTargetInfo`. -/
private theorem refTarget :
    ∀ {ex : Bool} {target : Ty} {path : Path} {word : Nat},
      refAddr (homeIn run scope) ex target path = some word →
        ∃ home, RefTargetInfo run scope ex target path word home := by
  intro ex target path word h
  unfold refAddr at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next home hh cond =>
    obtain ⟨cell, hc, hWr⟩ := homeIn_rootCell hh
    refine ⟨home, hh, cond.1, fun e => ⟨cell, hc, ?_⟩, h.symm⟩
    simp [e] at cond
    rw [hWr]
    exact cond.2

/-- Computes the loaded address word from the reference's bytes in memory. -/
private theorem deref_mem_loaded {fst₁ : Flat.State width.bits} {refHome tgtHome : PathHome}
    {wAcc : Flat.Width} {slot : Nat} (wAccBytes : wAcc.bytes = width.bytes)
    (hRead :
      fst₁.mem.readBytes refHome.addr (Memory.natBytes tgtHome.addr width.bytes).length =
        Memory.natBytes tgtHome.addr width.bytes) :
    (fst₁.frame.set slot (BitVec.ofNat width.bits (fst₁.mem.readNat refHome.addr wAcc.bytes))).slots
        slot =
      BitVec.ofNat width.bits tgtHome.addr := by
  have hReadNat : fst₁.mem.readNat refHome.addr wAcc.bytes = tgtHome.addr % 2 ^ width.bits := by
    rw [Memory.natBytes_length, ← wAccBytes] at hRead
    rw [readNat_eq_bytesToNat, hRead, Layout.bytesToNat_natBytes]
    have hPow : 256 ^ wAcc.bytes = 2 ^ width.bits := by
      rw [wAccBytes]
      rcases width.valid with h | h <;> simp [Width.bytes, h] <;> decide
    rw [hPow]
  simp only [Frame.set_slots, ↓reduceIte, hReadNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-- Dereferencing a reference stored in a memory location loads the target address. -/
private theorem found_deref_mem (inv : Inv run scope alloc st fst) :
    ∀ {afterBase mid : Alloc} {fst₁ : Flat.State width.bits} {rBase resolved : Resolved}
      {basePath path : Path} {ex : Bool} {target : Ty} {addr off : Nat},
      Alloc.Grows alloc afterBase →
        PlaceFound run scope alloc afterBase rBase fst fst₁ basePath →
        rBase.loc = .mem addr off →
        rBase.ty = .ref ex target →
        st.get basePath = some (.ref path) →
        (do
              let w ← accessOf scope.width.bytes
              let t ← freshSlot
              pure (Resolved.mk (seqs [rBase.code, .load t w (.slot addr) off]) (.mem t 0) target))
            afterBase =
          .ok (resolved, mid) →
        (∃ fst', PlaceFound run scope alloc mid resolved fst fst' path) ∧
          (ex = true → RootWritable run scope path) := by
  intro afterBase mid fst₁ rBase resolved basePath path ex target addr off growBase foundBase locEq
    tyEq getRef hRest
  have inv₁ := foundBase.fresh.inv inv
  obtain ⟨rW, stepW⟩ := BindStep.of_bind hRest
  have hF := freshSlot_bind_ok stepW.next
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF
  have wOk := stepW.first
  rw [inv.scopeWidth] at wOk
  obtain ⟨wAccBytes, hMidW⟩ := accessOf_ok wOk
  obtain ⟨home₁, hLoc₁⟩ :=
    MemLocInfo.of_locAt
      (by simpa [locEq, tyEq] using foundBase.at_ :
        LocAt run scope fst₁ (.ref ex target) basePath (.mem addr off))
  obtain ⟨val, bytes, hPv⟩ :=
    Inv.pathValue_view (ctx := ⟨run, scope, alloc, st, fst₁⟩) inv₁ hLoc₁.homeEq
  have hValEq : Val.ref path = val := Option.some.inj (getRef.symm.trans hPv.get)
  have hEnc := hPv.enc
  have hFits := hPv.fits
  rw [← hValEq, hLoc₁.tyEq] at hEnc
  rw [hLoc₁.tyEq] at hFits
  obtain ⟨w, hw, hBytesEq⟩ := by simpa only [Ty.encodeIn, Option.map_eq_some_iff] using hEnc
  obtain ⟨home, hTgt⟩ := refTarget hw
  have hSizeW : Ty.size width (.ref ex target) = width.bytes := rfl
  have hPosW : 0 < width.bytes := _root_.Millipede.Core.Width.bytes_pos width
  have hAddrEq : (fst₁.frame.slots addr).toNat + off = home₁.addr := hLoc₁.addrEq hPosW
  have hFitsAddr : (fst₁.frame.slots addr).toNat + off + width.bytes ≤ 2 ^ width.bits := by
    simpa only [hSizeW, hAddrEq] using hFits
  have readable := inv₁.homeReadable hLoc₁.homeEq
  rw [hLoc₁.tyEq, hSizeW, ← wAccBytes] at readable
  have grows : alloc.nextSlot ≤ rW.mid.nextSlot := by simpa only [hMidW] using growBase.slots
  have temp := allocated_temp inv.allocated grows
  have hLoadedSlot :=
    deref_mem_loaded (slot := rW.mid.nextSlot) wAccBytes
      (by simpa [← hBytesEq, hTgt.addrEq] using hPv.read)
  let fstLoaded : Flat.State width.bits :=
    { fst₁ with
      frame :=
        fst₁.frame.set rW.mid.nextSlot
          (BitVec.ofNat width.bits (fst₁.mem.readNat home₁.addr rW.val.bytes)) }
  have hDeref :=
    ((OnlyFresh.set (alloc := alloc) grows _).inv inv₁).derefAt (c :=
      ⟨run, scope, alloc, st, fstLoaded⟩) hTgt.homeEq hLoadedSlot fun c hc ht =>
      absurd ht (temp.1 c hc)
  rw [hTgt.tyEq] at hDeref
  refine
    ⟨⟨fstLoaded,
        foundBase.reach.seq
          (Reaches.load (st := fst₁)
            (by
              rw [Operand.eval_slot, effectiveAddr_of_fits (size := width.bytes) hPosW hFitsAddr,
                hAddrEq])
            readable),
        foundBase.fresh.trans (OnlyFresh.set grows _), hDeref, fun m hm => ?_⟩,
      hTgt.writable⟩
  simp only [locSlots, List.mem_singleton] at hm
  subst hm
  exact ⟨Nat.lt_succ_self _, temp.2⟩

/-- Slot-location branch of `found_deref`. -/
private theorem found_deref_slot (inv : Inv run scope alloc st fst) :
    ∀ {afterBase mid : Alloc} {fst₁ : Flat.State width.bits} {rBase resolved : Resolved}
      {basePath path : Path} {ex : Bool} {target : Ty} {addr : Nat},
      PlaceFound run scope alloc afterBase rBase fst fst₁ basePath →
        rBase.loc = .slot addr →
        rBase.ty = .ref ex target →
        st.get basePath = some (.ref path) →
        (pure (Resolved.mk rBase.code (.mem addr 0) target) : M Resolved) afterBase =
          .ok (resolved, mid) →
        resolved.ty = target ∧
          (∃ fst', PlaceFound run scope alloc mid resolved fst fst' path) ∧
          (ex = true → RootWritable run scope path) := by
  intro afterBase mid fst₁ rBase resolved basePath path ex target addr foundBase locEq tyEq getRef
    hRest
  have inv₁ := foundBase.fresh.inv inv
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hRest
  obtain ⟨c, hCellLoc⟩ := CellLocInfo.of_locAt (by simp [locEq]) foundBase.at_
  have hPlaceEq : Place.slot addr = c.place :=
    Option.some.inj (by simpa [locEq, cellPlaceOf] using hCellLoc.placeEq)
  have hGetBp : st.get ⟨basePath.root, []⟩ = some (.ref path) := by
    have hSel := hCellLoc.selEmpty
    cases basePath
    dsimp only at hSel
    subst hSel
    exact getRef
  have hRoot := inv.rootHolds (c := ⟨run, scope, alloc, st, fst⟩) hCellLoc.cellEq hGetBp
  simp only [Holds, ← hPlaceEq, hCellLoc.tyEq, tyEq] at hRoot
  obtain ⟨_, w, hW⟩ := hRoot
  obtain ⟨home, hTgt⟩ := refTarget hW.1
  have inN : addr ∈ c.slots := by simp only [Cell.slots, ← hPlaceEq, List.mem_singleton]
  have hSlot1 : fst₁.frame.slots addr = BitVec.ofNat width.bits home.addr := by
    have hLtN :=
      (inv.allocated.slots addr
          (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, inN⟩)).1
    rw [foundBase.fresh.slots addr hLtN, hW.2, hTgt.addrEq]
  have hDeref :=
    inv₁.derefAt (c := ⟨run, scope, alloc, st, fst₁⟩) hTgt.homeEq hSlot1
      (inv.refSlot (c := ⟨run, scope, alloc, st, fst⟩) hCellLoc.cellEq inN
        (by simp only [Cell.isRef, hCellLoc.tyEq, tyEq]))
  rw [hTgt.tyEq] at hDeref
  exact
    ⟨rfl,
      ⟨fst₁, foundBase.reach, foundBase.fresh, hDeref, by
        simpa [locEq, locSlots] using foundBase.below⟩,
      hTgt.writable⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
private theorem found_deref (inv : Inv run scope alloc st fst) {base : Core.Place}
    (ih : BaseFound run scope ctx st alloc fst base) :
    ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
      Resolves scope ctx st alloc (.deref base) r mid t path →
        Found run scope ctx alloc mid fst (.deref base) r t path := by
  intro r mid t path ⟨low, typed, resolved⟩
  simp only [resolvePlace] at low
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> (try split at resolved) <;>
    simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb _ target' hv
  subst target'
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
    have hTargetEq : target = t := by simpa only [pure, Except.pure, Except.ok.injEq] using typed
    have wderef :
      (ex = true → RootWritable run scope path) →
        Check.placeWritable ctx (.deref base) = .ok true → RootWritable run scope path :=
      fun wr w => by
      simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w
      obtain ⟨_, ⟨⟩, w⟩ := w
      exact wr (Except.ok.inj w)
    cases hLoc : rBase.val.loc with
    | slot n =>
      rw [hLoc] at rest
      obtain ⟨hTyRes, hFound, hWr⟩ := found_deref_slot inv fb hLoc hTy hv rest
      rw [← hTargetEq]
      exact ⟨hTyRes, hFound, wderef hWr⟩
    | mem a o =>
      rw [hLoc] at rest
      obtain ⟨hFound, hWr⟩ := found_deref_mem inv (grows_resolve stepBase.first) fb hLoc hTy hv rest
      have hResTy : r.ty = t := by
        rw [← hTargetEq]
        obtain ⟨_, sW⟩ := BindStep.of_bind rest
        have hF := freshSlot_bind_ok sW.next
        rw [← (M.pure_ok.1 hF).1]
      exact ⟨hResTy, hFound, wderef hWr⟩
    | none
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-- Combines base resolution, index evaluation, and `indexAddr` into a `PlaceFound` using
`indexAddr_phase`. -/
private theorem found_index_step (inv : Inv run scope alloc st fst) :
    ∀ {afterBase afterIdx afterAddr : Alloc} {fst₁ fst₂ : Flat.State width.bits}
      {code₁ icode acode : Flat.Stmt} {iop : Flat.Operand} {elem : Ty} {path' : Path}
      {writable : Bool} {addrSlot off baseAddr idxVal tSlot : Nat},
      Alloc.Grows alloc afterBase →
        Alloc.Grows afterBase afterIdx →
        Reaches run.flat code₁ fst fst₁ →
        Reaches run.flat icode fst₁ fst₂ →
        OnlyFresh alloc fst fst₁ →
        OnlyFresh afterBase fst₁ fst₂ →
        iop.eval fst₂.frame = BitVec.ofNat width.bits idxVal →
        (∀ k, iop = .slot k → k < afterIdx.nextSlot) →
        addrSlot < afterBase.nextSlot →
        indexAddr (.slot addrSlot) iop (Ty.size width elem) afterIdx =
          .ok ((acode, tSlot), afterAddr) →
        (0 < Ty.size width elem → (fst₁.frame.slots addrSlot).toNat + off = baseAddr) →
        fst₁.frame.slots addrSlot + BitVec.ofNat width.bits off = BitVec.ofNat width.bits baseAddr →
        homeIn run scope path' = some ⟨baseAddr + idxVal * Ty.size width elem, elem, writable⟩ →
        ∃ fst₃,
          PlaceFound run scope alloc afterAddr ⟨seqs [code₁, icode, acode], .mem tSlot off, elem⟩
            fst fst₃ path' := by
  intro afterBase afterIdx afterAddr fst₁ fst₂ code₁ icode acode iop elem path' writable addrSlot
    off baseAddr idxVal tSlot growBase growIdx reach₁ reach₂ fresh₁ fresh₂ iopVal iopBelow aBelow
    addrOk addrEq wordEq newHome
  have fits := (inv.pathValue newHome).1
  simp only at fits
  have hReads :
    ∀ k, (Flat.Operand.slot addrSlot = .slot k ∨ iop = .slot k) → k < afterIdx.nextSlot :=
    fun k hk =>
    hk.elim
      (fun h => by
        cases h
        exact Nat.lt_of_lt_of_le aBelow growIdx.slots)
      (iopBelow k)
  obtain ⟨hGe, hLt, hPh₃⟩ := indexAddr_phase (ctx := run.flat) (fst := fst₂) addrOk hReads
  obtain ⟨fst₃, r₃⟩ := hPh₃
  have value := r₃.post
  rw [Operand.eval_slot, fresh₂.slots addrSlot aBelow, iopVal] at value
  have tmp := allocated_temp inv.allocated (Nat.le_trans (growBase.trans growIdx).slots hGe)
  have fresh := fresh₁.trans (fresh₂.mono growBase.slots)
  refine
    ⟨fst₃, Reaches.seqs_cons reach₁ (Reaches.seqs_cons reach₂ r₃.reaches),
      fresh.trans (r₃.fresh.mono (growBase.trans growIdx).slots),
      ⟨_, newHome, rfl, fun pos => ?_, ?_, fun c hc ht => absurd ht (tmp.1 c hc)⟩, fun m hm => ?_⟩
  · dsimp only at pos
    have hBase := addrEq pos
    simp only [value, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
      Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [value, BitVec.ofNat_add, ← wordEq, BitVec.ofNat_mul]
    ac_rfl
  · simp only [locSlots, List.mem_singleton] at hm
    subst hm
    exact ⟨hLt, tmp.2⟩

/-- Unpacks the type-checking obligations for an indexing place expression. -/
private theorem placeTy_index_ok {base : Core.Place} {idx : Atom} {ty : Ty}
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

/-- A scalar literal atom evaluates to its own numeric payload. -/
private theorem evalScalar_lit_eq {width : Width} {cells : List Val} {s : Scalar} :
    ∀ {ty : Scalar} {v idxVal : Nat},
      Atom.evalScalar width cells s (.lit ty v) = some idxVal → v = idxVal := by
  intro ty v idxVal h
  have hev := Atom.evalScalar_eval h
  simp only [Atom.eval] at hev
  split at hev <;> cases hev
  rfl

/-- Array branch of `found_index`. -/
private theorem found_index_arr (inv : Inv run scope alloc st fst) :
    ∀ {afterBase afterIdx mid : Alloc} {fst₁ fst₂ : Flat.State width.bits} {base : Core.Place}
      {idxAtom : Atom} {rBase resolvedPlace : Resolved} {icode : Flat.Stmt} {iop : Flat.Operand}
      {basePath path : Path} {elem : Ty} {count addr off idxVal : Nat},
      PlaceFound run scope alloc afterBase rBase fst fst₁ basePath →
        Check.placeTy ctx base = .ok rBase.ty →
        (Check.placeWritable ctx base = .ok true → RootWritable run scope basePath) →
        Alloc.Grows alloc afterBase →
        Alloc.Grows afterBase afterIdx →
        FreshPhaseRun run.flat afterBase afterIdx icode
          (fun s => iop.eval s.frame = BitVec.ofNat width.bits idxVal) fst₁ fst₂ →
        (∀ k, iop = .slot k → k < afterIdx.nextSlot) →
        Atom.evalScalar width st.cells .usize idxAtom = some idxVal →
        (match st.get basePath with
          | some (.agg elems) =>
            if idxVal < elems.length then some { basePath with sel := basePath.sel ++ [idxVal] }
            else none
          | some (.slice arr start len) =>
            if idxVal < len then some { arr with sel := arr.sel ++ [start + idxVal] } else none
          | _ => none) =
          some path →
        rBase.ty = .arr elem count →
        rBase.loc = .mem addr off →
        (match idxAtom with
            | .lit _ v =>
              pure (Resolved.mk rBase.code (.mem addr (off + v * elem.size scope.width)) elem)
            | _ => do
              let (acode, tSlot) ← indexAddr (.slot addr) iop (elem.size scope.width)
              pure (Resolved.mk (seqs [rBase.code, icode, acode]) (.mem tSlot off) elem))
            afterIdx =
          .ok (resolvedPlace, mid) →
        Found run scope ctx alloc mid fst (.index base idxAtom) resolvedPlace elem path := by
  intro afterBase afterIdx mid fst₁ fst₂ base idxAtom rBase resolvedPlace icode iop basePath path
    elem count addr off idxVal foundBase typedBase writableBase growBase growIdx idxRun iopBelow
    evalIdx resolved tyEq locEq lowered
  have hAt : LocAt run scope fst₁ (.arr elem count) basePath (.mem addr off) := by
    simpa [tyEq, locEq] using foundBase.at_
  obtain ⟨home, hLoc⟩ := MemLocInfo.of_locAt hAt
  obtain ⟨val, _, hPv⟩ := Inv.pathValue_view (ctx := ⟨run, scope, alloc, st, fst⟩) inv hLoc.homeEq
  have hEnc := hPv.enc
  cases val <;> simp only [hLoc.tyEq, Ty.encodeIn, reduceCtorEq] at hEnc
  rename_i elems
  have hLen : elems.length = count := by split at hEnc <;> simp_all
  simp only [hPv.get] at resolved
  split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved
  subst resolved
  have hIvLt : idxVal < count := by omega
  have wb' :
    Check.placeWritable ctx (.index base idxAtom) = .ok true → RootWritable run scope basePath :=
    fun w =>
    writableBase
      (by
        simpa only [Check.placeWritable, typedBase, tyEq, except_bind_ok, Except.ok.injEq,
          exists_eq_left'] using w)
  rw [inv.scopeWidth] at lowered
  cases hAtom : idxAtom with
  | lit ty v =>
    rw [hAtom] at lowered evalIdx
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    have hVEq := evalScalar_lit_eq evalIdx
    subst v
    refine
      ⟨rfl,
        ⟨fst₁, foundBase.reach, foundBase.fresh,
          hAt.step (subTy := elem) (idx := idxVal) (delta := idxVal * elem.size width)
            (fun _ => by simp only [selAddr, hIvLt, ↓reduceIte]),
          fun m hm =>
            let hBel := foundBase.below m (by simpa only [locEq, locSlots] using hm)
            ⟨Nat.lt_of_lt_of_le hBel.1 growIdx.slots, hBel.2⟩⟩,
        wb'⟩
  | _ =>
    rw [hAtom] at lowered
    obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind lowered
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 stepAddr.next
    have aBelow : addr < afterBase.nextSlot :=
      (foundBase.below addr (by simp only [locEq, locSlots, List.mem_singleton])).1
    exact
      ⟨rfl,
        found_index_step inv growBase growIdx foundBase.reach idxRun.reaches foundBase.fresh
          idxRun.fresh idxRun.post iopBelow aBelow stepAddr.first
          (fun pos =>
            hLoc.addrEq (by simpa only [Ty.size, Ty.shape] using Nat.mul_pos (by omega) pos))
          hLoc.wordEq (writable := home.writable)
          (by
            simp only [homeIn_snoc hLoc.homeEq, hLoc.tyEq, selAddr, hIvLt, ↓reduceIte,
              Option.map_some]),
        wb'⟩

/-- Slice branch of `found_index`. -/
private theorem found_index_slice (inv : Inv run scope alloc st fst) :
    ∀ {afterBase afterIdx mid : Alloc} {fst₁ fst₂ : Flat.State width.bits} {base : Core.Place}
      {idxAtom : Atom} {rBase resolvedPlace : Resolved} {icode : Flat.Stmt} {iop : Flat.Operand}
      {basePath path : Path} {ex : Bool} {elem : Ty} {pairSlot idxVal : Nat},
      PlaceFound run scope alloc afterBase rBase fst fst₁ basePath →
        Check.placeTy ctx base = .ok rBase.ty →
        Alloc.Grows alloc afterBase →
        Alloc.Grows afterBase afterIdx →
        FreshPhaseRun run.flat afterBase afterIdx icode
          (fun s => iop.eval s.frame = BitVec.ofNat width.bits idxVal) fst₁ fst₂ →
        (∀ k, iop = .slot k → k < afterIdx.nextSlot) →
        (match st.get basePath with
          | some (.agg elems) =>
            if idxVal < elems.length then some { basePath with sel := basePath.sel ++ [idxVal] }
            else none
          | some (.slice arr start len) =>
            if idxVal < len then some { arr with sel := arr.sel ++ [start + idxVal] } else none
          | _ => none) =
          some path →
        rBase.ty = .slice ex elem →
        rBase.loc = .pair pairSlot →
        (do
              let (acode, tSlot) ← indexAddr (.slot pairSlot) iop (elem.size scope.width)
              pure (Resolved.mk (seqs [rBase.code, icode, acode]) (.mem tSlot 0) elem))
            afterIdx =
          .ok (resolvedPlace, mid) →
        Found run scope ctx alloc mid fst (.index base idxAtom) resolvedPlace elem path := by
  intro afterBase afterIdx mid fst₁ fst₂ base idxAtom rBase resolvedPlace icode iop basePath path ex
    elem pairSlot idxVal foundBase typedBase growBase growIdx idxRun iopBelow resolved tyEq locEq
    lowered
  obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind lowered
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 stepAddr.next
  have addrOk := stepAddr.first
  rw [inv.scopeWidth] at addrOk
  obtain ⟨c, hCellLoc⟩ := CellLocInfo.of_locAt (by simp [locEq]) foundBase.at_
  have hPlaceEq : Place.pair pairSlot = c.place :=
    Option.some.inj (by simpa [locEq, cellPlaceOf] using hCellLoc.placeEq)
  rcases basePath with ⟨bRoot, bSel⟩
  have hSelEmpty : bSel = [] := hCellLoc.selEmpty
  subst hSelEmpty
  cases hv : st.get ⟨bRoot, []⟩ with
  | none => simp only [hv, reduceCtorEq] at resolved
  | some v =>
    have holds := inv.rootHolds (c := ⟨run, scope, alloc, st, fst⟩) hCellLoc.cellEq hv
    cases v <;> simp only [Holds, ← hPlaceEq, hCellLoc.tyEq, tyEq] at holds
    rename_i array start len
    simp only [hv] at resolved
    split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved
    subst resolved
    obtain ⟨shData, hSh⟩ := SliceHoldsInfo.of_holds holds
    have newHome :
      homeIn run scope { array with sel := array.sel ++ [start + idxVal] } =
        some
          ⟨shData.home.addr + start * Ty.size width elem + idxVal * Ty.size width elem, elem,
            shData.home.writable⟩ := by
      simp only [homeIn_snoc hSh.homeEq, hSh.tyEq, selAddr,
        show start + idxVal < shData.count by
            have := hSh.inside
            omega,
        ↓reduceIte, Option.map_some, Nat.add_mul, Nat.add_assoc]
    have fits := (inv.pathValue newHome).1
    have fBelow : pairSlot < alloc.nextSlot :=
      (inv.allocated.slots pairSlot
          (List.mem_flatMap.2
            ⟨c, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, by
              simp only [Cell.slots, ← hPlaceEq, List.mem_cons, true_or]⟩)).1
    refine
      ⟨rfl,
        found_index_step inv growBase growIdx foundBase.reach idxRun.reaches foundBase.fresh
          idxRun.fresh idxRun.post iopBelow (Nat.lt_of_lt_of_le fBelow growBase.slots) addrOk
          (fun pos => by
            dsimp only at fits
            rw [foundBase.fresh.slots pairSlot fBelow, hSh.ptrVal, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            rfl)
          (by
            rw [foundBase.fresh.slots pairSlot fBelow, hSh.ptrVal]
            simp only [BitVec.add_zero])
          newHome,
        fun w => ?_⟩
    obtain ⟨cell', hc', hWrEq⟩ := homeIn_rootCell hSh.homeEq
    simp only [Check.placeWritable, typedBase, tyEq, except_bind_ok, pure, Except.pure] at w
    obtain ⟨_, ⟨⟩, w⟩ := w
    have hWr := hSh.writable
    rw [Except.ok.inj w, ← hWrEq] at hWr
    exact ⟨cell', hc', by simpa only [Bool.not_true, Bool.false_or] using hWr⟩

/-- An index resolves to the element's address, computed from the address of the array, or the
address of a slice's first element, by `indexAddr`. -/
private theorem found_index (inv : Inv run scope alloc st fst) {base : Core.Place}
    (ih : BaseFound run scope ctx st alloc fst base) :
    ∀ {idxAtom : Atom} {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
      Resolves scope ctx st alloc (.index base idxAtom) r mid t path →
        Found run scope ctx alloc mid fst (.index base idxAtom) r t path := by
  intro idxAtom r mid t path ⟨lowered, typed, resolved⟩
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
  obtain ⟨fst₂, idxRun⟩ :=
    (FreshPhase.of_atomOperand inv₁ stepIdx.first (Atom.evalScalar_eval hi)).conseq fun _ _ w => by
      simpa [Scalar.word_of_ne width (s := .usize) (by decide)] using w
  have iopBelow : ∀ k, rIdx.val.2 = .slot k → k < rIdx.mid.nextSlot := fun k hk => by
    have hStep := stepIdx.first
    rw [show rIdx.val = (rIdx.val.1, .slot k) from Prod.ext rfl hk] at hStep
    exact
      atomOperand_below (c := ⟨run, scope, rBase.mid, st, fst₁⟩) inv₁
        ⟨idxAtom, rIdx.val.1, k, rIdx.mid⟩ hStep
  have tb' : Check.placeTy ctx base = .ok rBase.val.ty := by
    rw [hTy₁]
    exact tb
  have rest := stepIdx.next
  rcases hShape with ⟨n, rfl⟩ | ⟨ex, rfl⟩
  · cases hLoc : rBase.val.loc with
    | mem a o =>
      rw [hTy₁, hLoc] at rest
      exact
        found_index_arr inv fb tb' hBase.writable g₁ g₂ idxRun iopBelow hi resolved hTy₁ hLoc rest
    | none
    | slot _
    | pair _ => simp only [hTy₁, hLoc, M.refuse_ok] at rest
  · cases hLoc : rBase.val.loc with
    | pair f =>
      rw [hTy₁, hLoc] at rest
      exact found_index_slice inv fb tb' g₁ g₂ idxRun iopBelow resolved hTy₁ hLoc rest
    | none
    | slot _
    | mem _ _ => simp only [hTy₁, hLoc, M.refuse_ok] at rest

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
public theorem resolvePlace_found {width : Width} {c : InvStateCtx width} {ctx : Check.Ctx}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (agrees : Agrees c.scope ctx) :
    ∀ p : Core.Place, BaseFound c.run c.scope ctx c.state c.alloc c.flatState p
  | .var _, _, _, _, _, h => found_var inv agrees h
  | .field base _, _, _, _, _, h => found_field inv (resolvePlace_found inv agrees base) h
  | .index base _, _, _, _, _, h => found_index inv (resolvePlace_found inv agrees base) h
  | .deref base, _, _, _, _, h => found_deref inv (resolvePlace_found inv agrees base) h

end found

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

/-- A cell of an array type holds the array's elements, as many as its type says. -/
private theorem holds_arr {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {cell : Cell} {val : Val} :
    ∀ {elem : Ty} {n : Nat},
      cell.ty = .arr elem n →
        Holds width homeOf fst cell val → ∃ elems, val = .agg elems ∧ elems.length = n := by
  intro elem n hTy holds
  cases hCell : cell with
  | mk cty place writable =>
    rw [hCell] at hTy holds
    simp only at hTy
    subst hTy
    cases place with
    | none => cases holds.1
    | pair _ => cases holds
    | slot _ =>
      obtain ⟨_, w, hW⟩ := holds
      cases val <;> cases hW.1
    | mem _ =>
      obtain ⟨bytes, enc, -⟩ := holds
      cases hVal : val with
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
private theorem holds_slice {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {cell : Cell} {val : Val} :
    ∀ {ex : Bool} {elem : Ty},
      cell.ty = .slice ex elem →
        Holds width homeOf fst cell val → ∃ d, HeldSlice homeOf fst ex elem cell.place val d := by
  intro ex elem hTy holds
  cases hCell : cell with
  | mk cty place writable =>
    rw [hCell] at hTy holds
    simp only at hTy
    subst hTy
    cases place with
    | none => cases holds.1
    | mem _ =>
      obtain ⟨bytes, enc, -⟩ := holds
      cases val <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
    | slot _ =>
      obtain ⟨_, w, hW⟩ := holds
      cases val <;> cases hW.1
    | pair f =>
      cases hVal : val with
      | slice array start len =>
        rw [hVal] at holds
        exact ⟨⟨f, array, start, len⟩, rfl, rfl, holds⟩
      | _ =>
        rw [hVal] at holds
        cases holds

/-! ## Reading a place -/

/-- Memory-location branch of `locAt_srcOk`. -/
private theorem locAt_srcOk_mem {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {mid : Alloc} {ty : Ty} {path : Path} {val : Val} {a o : Nat},
      LocAt c.run c.scope c.flatState ty path (.mem a o) →
        (∀ n ∈ locSlots (.mem a o), n < mid.nextSlot ∧ n ∉ hiddenSlots c.scope) →
        c.state.get path = some val →
        SrcOk c.run c.scope mid c.flatState ty val (Loc.mem a o).src := by
  intro mid ty path val a o at_ below getEq
  obtain ⟨home, hLocInfo⟩ := MemLocInfo.of_locAt at_
  obtain ⟨pvVal, pvBytes, hPv⟩ := Inv.pathValue_view inv hLocInfo.homeEq
  have hValEq : val = pvVal := Option.some.inj (getEq.symm.trans hPv.get)
  have hTyEq : home.ty = ty := hLocInfo.tyEq
  have len := Ty.encodeIn_length width _ home.ty pvVal pvBytes hPv.enc
  have hLen : pvBytes.length = ty.size width := by
    rw [← hTyEq]
    exact len
  have hAddr : 0 < ty.size width → (c.flatState.frame.slots a).toNat + o = home.addr :=
    hLocInfo.addrEq
  have hFits :
    0 < ty.size width → (c.flatState.frame.slots a).toNat + o + pvBytes.length ≤ 2 ^ width.bits :=
    fun pos => by
    rw [hAddr pos, len]
    exact hPv.fits
  have hBelow : ∀ n ∈ srcSlots (Loc.mem a o).src, n < mid.nextSlot := fun n hn => by
    simp only [Loc.src, srcSlots] at hn
    exact (below n (by simp [locSlots, hn])).1
  have hReadable :
    c.flatState.mem.readable ((c.flatState.frame.slots a).toNat + o) pvBytes.length = true := by
    rcases Nat.eq_zero_or_pos pvBytes.length with zero | pos
    · simp [zero, Memory.readable]
    · rw [hAddr (by omega), len]
      exact inv.homeReadable hLocInfo.homeEq
  have hRead :
    c.flatState.mem.readBytes ((c.flatState.frame.slots a).toNat + o) pvBytes.length = pvBytes := by
    rcases Nat.eq_zero_or_pos pvBytes.length with zero | pos
    · rw [List.eq_nil_of_length_eq_zero zero]
      simp [Memory.readBytes]
    · rw [hAddr (by omega)]
      exact hPv.read
  rw [hValEq, ← hTyEq]
  refine
    ⟨⟨pvBytes, hPv.enc, fun pos => hFits (by omega), hReadable, hRead⟩, hBelow, by simp [Loc.src],
      fun t' o' h => ?_⟩
  cases h
  exact
    ⟨path, home, hLocInfo.homeEq, rfl, fun pos =>
      hAddr
        (by
          rw [← hTyEq]
          exact pos)⟩

/-- The value at a resolved place is where its location says, as a source to copy from. -/
private theorem locAt_srcOk {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {mid : Alloc} {ty : Ty} {path : Path} {val : Val} {loc : Loc},
      LocAt c.run c.scope c.flatState ty path loc →
        (∀ n ∈ locSlots loc, n < mid.nextSlot ∧ n ∉ hiddenSlots c.scope) →
        c.state.get path = some val → SrcOk c.run c.scope mid c.flatState ty val loc.src := by
  intro mid ty path val loc at_ below getEq
  cases hLoc : loc with
  | mem a o =>
    rw [hLoc] at at_ below
    exact locAt_srcOk_mem inv at_ below getEq
  | none
  | slot _ =>
    rw [hLoc] at at_ below
    obtain ⟨cell, hCellLoc⟩ := CellLocInfo.of_locAt (by simp) at_
    have holds :=
      inv.rootHolds hCellLoc.cellEq
        (by
          have hSel := hCellLoc.selEmpty
          cases path
          dsimp only at hSel
          subst hSel
          exact getEq)
    have hPlaceEq : _ = cell.place := Option.some.inj hCellLoc.placeEq
    have hBelow : ∀ n ∈ srcSlots loc.src, n < mid.nextSlot := fun n hn => by
      rw [hLoc] at hn
      simp only [Loc.src, srcSlots] at hn
      exact (below n (by simp only [locSlots, hn])).1
    rw [← hCellLoc.tyEq]
    exact
      ⟨by simpa only [Loc.src, SrcAt, Holds, ← hPlaceEq, Flat.Operand.eval] using holds, by
        simpa only [hLoc] using hBelow, fun _ h => by simp only [Loc.src, reduceCtorEq] at h,
        fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
  | pair f =>
    rw [hLoc] at at_ below
    obtain ⟨cell, hCellLoc⟩ := CellLocInfo.of_locAt (by simp) at_
    have holds :=
      inv.rootHolds hCellLoc.cellEq
        (by
          have hSel := hCellLoc.selEmpty
          cases path
          dsimp only at hSel
          subst hSel
          exact getEq)
    have hPlaceEq : Place.pair f = cell.place := Option.some.inj hCellLoc.placeEq
    have hBelow : ∀ n ∈ srcSlots (Loc.pair f).src, n < mid.nextSlot := fun n hn => by
      simp only [Loc.src, srcSlots] at hn
      exact (below n (by simp only [locSlots, hn])).1
    rw [← hCellLoc.tyEq]
    refine
      ⟨by simpa only [Loc.src, SrcAt, Holds, ← hPlaceEq] using holds, hBelow, fun g hg => ?_,
        fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
    cases hg
    exact
      ⟨cell, List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, by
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

/-- Variable case of `resolvePlace_mem_slot`. -/
private theorem resolvePlace_mem_slot_var {width : Width} {run : Run width} {scope : Scope}
    (hsw : scope.width = width) :
    ∀ {idx slot : Nat} {alloc mid : Alloc} {resolved : Resolved},
      resolvePlace scope (.var idx) alloc = .ok (resolved, mid) →
        slot ∈ locSlots resolved.loc →
        slot < alloc.nextSlot → ∃ c ∈ cellsOf run scope, slot ∈ c.slots := by
  intro idx slot alloc mid resolved hq hIn hLt
  cases hv : scope.vars[idx]? with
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
          refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
          simp only [varCell, home, hty, hw, ↓reduceIte, Cell.slots, locSlots] at hIn ⊢
          exact hIn
        · have hw' : Ty.isWide width (.scalar sc) = false := Bool.eq_false_iff.2 hw
          simp only [hw', Bool.false_eq_true, ↓reduceIte] at hq
          obtain ⟨hResEq, _⟩ := M.pure_ok.1 hq
          rw [← hResEq] at hIn
          refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
          simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, Cell.slots,
            locSlots] at hIn ⊢
          exact hIn
      | _ =>
        simp only [home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte] at hq
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 hq
        rw [← hResEq] at hIn
        refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
        simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte, Cell.slots,
          locSlots] at hIn ⊢
        exact hIn

/-- Index case of `resolvePlace_mem_slot`. -/
private theorem resolvePlace_mem_slot_index {width : Width} {run : Run width} {scope : Scope} :
    ∀ {base : Core.Place} {i : Atom} {slot : Nat} {alloc mid : Alloc} {resolved : Resolved},
      resolvePlace scope (.index base i) alloc = .ok (resolved, mid) →
        slot ∈ locSlots resolved.loc →
        slot < alloc.nextSlot →
        (∀ {alloc' mid' : Alloc} {r' : Resolved},
          resolvePlace scope base alloc' = .ok (r', mid') →
            slot ∈ locSlots r'.loc →
            slot < alloc'.nextSlot → ∃ c ∈ cellsOf run scope, slot ∈ c.slots) →
        ∃ c ∈ cellsOf run scope, slot ∈ c.slots := by
  intro base i slot alloc mid resolved hq hIn hLt ih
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
            exact ih stepBase.first (by simpa [hLoc, locSlots] using hIn) hLt)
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
belongs to a cell in `cellsOf run scope`. -/
private theorem resolvePlace_mem_slot {width : Width} {run : Run width} {scope : Scope}
    (hsw : scope.width = width) (q : Core.Place) :
    ∀ {slot : Nat} {alloc mid : Alloc} {resolved : Resolved},
      resolvePlace scope q alloc = .ok (resolved, mid) →
        slot ∈ locSlots resolved.loc →
        slot < alloc.nextSlot → ∃ c ∈ cellsOf run scope, slot ∈ c.slots := by
  intro slot alloc mid resolved hq hIn hLt
  match q with
  | .var idx => exact resolvePlace_mem_slot_var hsw hq hIn hLt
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
          resolvePlace_mem_slot hsw base stepBase.first (by simpa [hLoc, locSlots] using hIn) hLt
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
        cases hoff : (TyList.fieldOffsets scope.width fields)[k]? <;>
          simp only [hoff, M.refuse_ok] at rest
        obtain ⟨hResEq, _⟩ := M.pure_ok.1 rest
        rw [← hResEq] at hIn
        exact
          resolvePlace_mem_slot hsw base stepBase.first (by simpa [hLoc, locSlots] using hIn) hLt
    | _ => simp [hTy] at rest
  | .index base i =>
    exact
      resolvePlace_mem_slot_index hq hIn hLt
        (fun h1 h2 h3 => resolvePlace_mem_slot hsw base h1 h2 h3)

/-- Disjointness between a resolved place's source slots and a pair destination. -/
private theorem read_pairApart {width : Width} {ctx : ExpSimCtx width} {place : Core.Place}
    (before : Before ctx.run ctx.low ctx.chk (.read place) ctx.state ctx.flatState) :
    ∀ {resolved : Resolved} {mid : Alloc},
      ctx.chk.ty = some resolved.ty →
        resolvePlace ctx.low.scope place ctx.low.before = .ok (resolved, mid) →
        (∀ lo hi g, resolved.loc.src = .wide lo hi → ctx.low.dest = .pair g → hi ≠ .slot g) ∧
          (∀ a o g, resolved.loc.src = .mem a o → ctx.low.dest = .pair g → a ≠ g) := by
  intro resolved mid chkTy hRes
  refine
    ⟨fun lo hi g h _ => by cases hloc : resolved.loc <;> simp [hloc, Loc.src] at h,
      fun a o g hs hd => ?_⟩
  have hgOld : g < ctx.low.before.nextSlot :=
    ((before.start chkTy).dest.below g (by simp [hd, destSlots])).1
  have hgFresh : ∀ d ∈ cellsOf ctx.run ctx.low.scope, g ∉ d.slots := fun d hd' =>
    (before.start chkTy).dest.fresh.1 g (by simp [hd, destSlots]) d hd'
  have haIn : a ∈ locSlots resolved.loc := by
    cases hr : resolved.loc <;> simp [hr, Loc.src] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
      simp [locSlots]
  intro heq
  subst heq
  obtain ⟨d, hd', hmem⟩ := resolvePlace_mem_slot before.inv.scopeWidth place hRes haIn hgOld
  exact hgFresh d hd' hmem

/-- Handles the wide-scalar `.pair n` copy case of `read_sim`. -/
private theorem read_sim_wide_pair {width : Width} {ctx : ExpSimCtx width} {place : Core.Place}
    (before : Before ctx.run ctx.low ctx.chk (.read place) ctx.state ctx.flatState) :
    ∀ {fst₁ : Flat.State width.bits} {resolved : Resolved} {mid : Alloc} {copyCode : Flat.Stmt}
      {val : Val} {slot : Nat} {sc : Scalar},
      ctx.chk.ty = some (.scalar sc) →
        resolved.loc = .pair slot →
        Ty.isWide width (.scalar sc) = true →
        SrcOk ctx.run ctx.low.scope mid fst₁ (.scalar sc) val resolved.loc.src →
        StoreReady ctx.run ctx.low.scope mid ctx.state.tick fst₁ (.scalar sc) ctx.low.dest →
        copy width (.scalar sc) (.wide (.slot slot) (.slot (slot + 1))) ctx.low.dest mid =
          .ok (copyCode, ctx.low.after) →
        ∃ fst₂ charged,
          CopyStoredOut ctx.run.flat (homeIn ctx.run ctx.low.scope) mid mid ctx.low.after
            (.scalar sc) val ctx.low.dest copyCode fst₁ fst₂ charged := by
  intro fst₁ resolved mid copyCode val slot sc chkTy locEq isWide src ready copyOk
  have hw' : width.bytes < sc.bytes width := by simpa [Ty.isWide] using isWide
  cases hv : val with
  | scalar s' num =>
    have holdsW := src.holds
    simp only [locEq, Loc.src, SrcAt, Holds, hv] at holdsW
    obtain ⟨hSEq, hWideRaw⟩ := holdsW
    subst hSEq
    obtain ⟨c, hc, hSlots⟩ := src.pairCell slot (by simp [locEq, Loc.src])
    let srcW :
      SrcOk ctx.run ctx.low.scope mid fst₁ (.scalar sc) (.scalar sc num)
        (.wide (.slot slot) (.slot (slot + 1))) :=
      { holds := ⟨sc, num, rfl, rfl, hw', hWideRaw.2.1, hWideRaw.2.2.1, hWideRaw.2.2.2⟩
        below := fun k hk => by
          simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact src.below _ (by simp [locEq, Loc.src, srcSlots])
        pairCell := fun _ h => by cases h
        memHome := fun _ _ h => by cases h }
    have pairApartW :
      (∀ lo hi g,
          Src.wide (.slot slot) (.slot (slot + 1)) = .wide lo hi →
            ctx.low.dest = .pair g → hi ≠ .slot g) ∧
        (∀ a o g,
          Src.wide (.slot slot) (.slot (slot + 1)) = .mem a o → ctx.low.dest = .pair g → a ≠ g) :=
      ⟨fun lo hi g h1 hd => by
        cases h1
        have hgFresh := (before.start chkTy).dest.fresh.1 g (by simp [hd, destSlots]) c hc
        intro heq
        cases heq
        exact hgFresh hSlots.2, fun _ _ _ h => by cases h⟩
    obtain ⟨fst₂, charged, hOut⟩ :=
      copy_stored (ctx := ctx.run.flat) (srcW.copyReady ready pairApartW) copyOk
    exact ⟨fst₂, charged, hOut.1, hOut.2.1, hOut.2.2⟩
  | _ =>
    have holdsW := src.holds
    simp only [locEq, Loc.src, SrcAt, Holds, hv] at holdsW

/-- Dispatches the copy step of `read_sim` between wide pairs and ordinary locations. -/
private theorem read_sim_copy {width : Width} {ctx : ExpSimCtx width} {place : Core.Place}
    (before : Before ctx.run ctx.low ctx.chk (.read place) ctx.state ctx.flatState) :
    ∀ {fst₁ : Flat.State width.bits} {resolved : Resolved} {mid : Alloc} {copyCode : Flat.Stmt}
      {val : Val},
      ctx.chk.ty = some resolved.ty →
        SrcOk ctx.run ctx.low.scope mid fst₁ resolved.ty val resolved.loc.src →
        StoreReady ctx.run ctx.low.scope mid ctx.state.tick fst₁ resolved.ty ctx.low.dest →
        ((∀ lo hi g, resolved.loc.src = .wide lo hi → ctx.low.dest = .pair g → hi ≠ .slot g) ∧
          (∀ a o g, resolved.loc.src = .mem a o → ctx.low.dest = .pair g → a ≠ g)) →
        copy width resolved.ty
            (match resolved.loc with
            | .pair n =>
              if Ty.isWide width resolved.ty then .wide (.slot n) (.slot (n + 1)) else .pair n
            | loc => loc.src)
            ctx.low.dest mid =
          .ok (copyCode, ctx.low.after) →
        ∃ fst₂ charged,
          CopyStoredOut ctx.run.flat (homeIn ctx.run ctx.low.scope) mid mid ctx.low.after
            resolved.ty val ctx.low.dest copyCode fst₁ fst₂ charged := by
  intro fst₁ resolved mid copyCode val chkTy src ready pairApart copyOk
  cases hr : resolved.loc with
  | pair n =>
    by_cases hw : Ty.isWide width resolved.ty = true
    · simp only [hr, hw, ↓reduceIte] at copyOk
      cases hty : resolved.ty with
      | scalar s =>
        simp only [hty] at hw src copyOk ready chkTy
        obtain ⟨fst₂, charged, hWideOut⟩ := read_sim_wide_pair before chkTy hr hw src ready copyOk
        exact ⟨fst₂, charged, hWideOut.workLe, hWideOut.reach, hWideOut.stored⟩
      | _ => simp [hty, Ty.isWide] at hw
    · simp only [hr, hw, Bool.false_eq_true, ↓reduceIte] at copyOk
      have copyOk' :
        copy width resolved.ty resolved.loc.src ctx.low.dest mid =
          .ok (copyCode, ctx.low.after) := by
        simpa [hr, Loc.src] using copyOk
      obtain ⟨fst₂, charged, hOut⟩ :=
        copy_stored (ctx := ctx.run.flat) (src.copyReady ready pairApart) copyOk'
      exact ⟨fst₂, charged, hOut.1, hOut.2.1, hOut.2.2⟩
  | none
  | slot _
  | mem _
    _ =>
    have copyOk' :
      copy width resolved.ty resolved.loc.src ctx.low.dest mid = .ok (copyCode, ctx.low.after) := by
      simpa [hr] using copyOk
    obtain ⟨fst₂, charged, hOut⟩ :=
      copy_stored (ctx := ctx.run.flat) (src.copyReady ready pairApart) copyOk'
    exact ⟨fst₂, charged, hOut.1, hOut.2.1, hOut.2.2⟩

/-- Reading a place copies the value at its path, which the resolved place's code leaves where
its location says, to the destination. -/
public theorem read_sim (width : Width) (p : Core.Place) : ExpSim width (.read p) := by
  intro run low chk st fst out before eval
  obtain ⟨rRes, stepRes⟩ := BindStep.of_bind (by simpa only [lowerExp_read] using before.lowered)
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
    locAt_srcOk (c := ⟨run, low.scope, low.before, st.tick, fst₁⟩) (found.fresh.inv before.inv.tick)
      found.at_ found.below hget
  have copyOk := stepCp.first
  rw [hAfter, before.inv.scopeWidth] at copyOk
  have pairApart := read_pairApart (ctx := ⟨run, low, chk, st, fst⟩) before chkTy.symm stepRes.first
  have hUnit : rRes.val.ty = .unit → v = .unit := fun unit => by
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
        read_sim_copy (ctx := ⟨run, low, chk, st, fst⟩) before chkTy.symm src ready pairApart copyOk
      exact
        ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) hOut.workLe, found.reach.seq hOut.reach,
          hOut.stored⟩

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

/-- Finds a cell holding the value at a resolved place. -/
private theorem locAt_holds {width : Width} {c : InvStateCtx width} {fst' : Flat.State width.bits}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {ty : Ty} {path : Path} {loc : Loc} {val : Val},
      LocAt c.run c.scope fst' ty path loc →
        c.state.get path = some val →
        ∃ cell, HeldPlace c.run c.scope c.flatState ty loc val cell := by
  intro ty path loc val at_ get
  cases loc with
  | mem a o =>
    obtain ⟨home, hLocInfo⟩ := MemLocInfo.of_locAt at_
    obtain ⟨pvVal, pvBytes, hPv⟩ := Inv.pathValue_view inv hLocInfo.homeEq
    have hValEq : val = pvVal := Option.some.inj (get.symm.trans hPv.get)
    rw [hValEq]
    exact
      ⟨⟨home.ty, .mem home.addr, home.writable⟩, hLocInfo.tyEq, ⟨pvBytes, hPv.enc, hPv.read⟩,
        fun _ h => nomatch h⟩
  | none
  | slot _
  | pair _ =>
    obtain ⟨cell, hCellLoc⟩ := CellLocInfo.of_locAt (by simp) at_
    have holds :=
      inv.rootHolds hCellLoc.cellEq
        (by
          have hSel := hCellLoc.selEmpty
          cases path
          dsimp only at hSel
          subst hSel
          exact get)
    refine ⟨cell, hCellLoc.tyEq, holds, fun n h => ?_⟩
    have hPlace := hCellLoc.placeEq
    rw [h] at hPlace
    cases hPlace <;> rfl

/-- Shared copy-and-finish step of `len_sim`, storing a `usize` length operand at the destination. -/
private theorem len_sim_copy {width : Width} {ctx : ExpSimCtx width} {p : Core.Place}
    (before : Before ctx.run ctx.low ctx.chk (.len p) ctx.state ctx.flatState) :
    ∀ {mid : Alloc} {copyCode : Flat.Stmt} {op : Flat.Operand} {lenVal : Nat},
      Alloc.Grows ctx.low.before mid →
        copy ctx.low.scope.width .usize (.word op) ctx.low.dest mid =
          .ok (copyCode, ctx.low.after) →
        seqs [.tick 1, copyCode] = ctx.low.code →
        ctx.chk.ty = some .usize →
        lenVal < 2 ^ width.bits →
        (∀ k, op = .slot k → k < mid.nextSlot) →
        op.eval ctx.flatState.frame = BitVec.ofNat width.bits lenVal →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState
            (.value (.usize lenVal) ctx.state.tick)
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro mid copyCode op lenVal growPlace copyOk codeEq chkTy lenLt opBelow opEval
  have gCp := grows_copy ctx.low.scope.width .usize (.word op) ctx.low.dest mid _ _ copyOk
  rw [← codeEq]
  refine before.stores chkTy (OnlyFresh.refl _ _) ⟨growPlace, gCp⟩ (by simp) fun ready => ?_
  rw [before.inv.scopeWidth] at copyOk
  let src :
    SrcOk ctx.run ctx.low.scope mid { ctx.flatState with cost := ctx.flatState.cost + 1 } .usize
      (.usize lenVal) (.word op) :=
    ⟨⟨by simp [Ty.admits, Scalar.size, lenLt], lenVal, by simp [wordOf, Scalar.bytes], opEval⟩,
      fun k hk => by
      cases hOp : op <;> simp only [hOp, srcSlots, List.not_mem_nil, List.mem_singleton] at hk
      subst hk
      exact opBelow k hOp, by simp, by simp⟩
  exact copy_stored_flat (ctx := ctx.run.flat) (src.copyReady ready (by simp)) copyOk (by simp)

/-- The length of an array or slice place is a number put at the destination: the array's
length as an immediate, or a slice's length from its second slot. -/
public theorem len_sim (width : Width) (p : Core.Place) : ExpSim width (.len p) := by
  intro run low chk st fst out before eval
  obtain ⟨rRes, stepRes⟩ :=
    BindStep.of_bind (by simpa only [lowerExp_len, lowerLen] using before.lowered)
  obtain ⟨t, typedP, chkTy⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp only [reduceCtorEq] at eval
  rename_i path hres
  cases hget : st.get path with
  | none => simp only [hget, reduceCtorEq] at eval
  | some v =>
    have hFound := before.placeFound stepRes.first typedP hres
    obtain ⟨fst₁, found⟩ := hFound.found
    obtain ⟨c, hHeld⟩ :=
      locAt_holds (c := ⟨run, low.scope, low.before, st, fst⟩) before.inv found.at_ hget
    have rest := stepRes.next
    simp only [hget] at eval
    cases hCTy : c.ty with
    | arr elem n =>
      have hRTy : rRes.val.ty = .arr elem n := hHeld.tyEq.symm.trans hCTy
      rw [hRTy] at rest
      rw [← hFound.ty, hRTy, before.agrees.width] at chkTy
      by_cases hLt : n < 2 ^ low.scope.width.bits
      · simp only [show ¬(2 ^ low.scope.width.bits ≤ n) by omega, ↓reduceIte] at rest chkTy
        obtain ⟨rCp, stepCp⟩ := BindStep.of_bind rest
        obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
        obtain ⟨elems, hValEq, hLen⟩ := holds_arr hCTy hHeld.holds
        subst hValEq
        rw [← Option.some.inj eval, hLen]
        exact
          len_sim_copy (ctx := ⟨run, low, chk, st, fst⟩) before (grows_resolve stepRes.first)
            (by simpa only [hAfter] using stepCp.first) lowCode (Except.ok.inj chkTy).symm
            (by simpa only [before.inv.scopeWidth] using hLt) (by simp) (by simp)
      · simp only [show 2 ^ low.scope.width.bits ≤ n by omega, ↓reduceIte, M.bind_ok, M.refuse_ok,
          false_and, exists_false] at rest
    | slice ex elem =>
      have hRTy : rRes.val.ty = .slice ex elem := hHeld.tyEq.symm.trans hCTy
      rw [hRTy] at rest
      cases hLoc : rRes.val.loc with
      | pair gSlot =>
        rw [hLoc] at rest
        rw [← hFound.ty, hRTy] at chkTy
        obtain ⟨rCp, stepCp⟩ := BindStep.of_bind rest
        obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
        obtain ⟨sd, hSlice⟩ := holds_slice hCTy hHeld.holds
        obtain ⟨_, hSh⟩ := SliceHoldsInfo.of_holds hSlice.holds
        have hSlotEq := Loc.pair.inj (hLoc.symm.trans (hHeld.pairLoc sd.ptrSlot hSlice.placeEq))
        cases hSlice.valEq
        rw [← Option.some.inj eval]
        exact
          len_sim_copy (ctx := ⟨run, low, chk, st, fst⟩) before (grows_resolve stepRes.first)
            (by simpa only [hAfter] using stepCp.first) lowCode (Except.ok.inj chkTy).symm hSh.lenLt
            (fun _ hk => by
              cases hk
              exact (found.below (gSlot + 1) (by simp [hLoc, locSlots])).1)
            (by simpa [hSlotEq] using hSh.lenVal)
      | _ => simp only [hLoc, M.refuse_ok] at rest
    | _ =>
      rw [hHeld.tyEq.symm, hCTy] at rest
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
  obtain ⟨rRes, stepRes⟩ :=
    BindStep.of_bind (by simpa only [lowerExp_borrow, lowerBorrow] using before.lowered)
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
    obtain ⟨home, hHomeInfo⟩ := MemLocInfo.of_locAt (by simpa [hLoc] using found.at_)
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

/-- Reduces `natBytes` modulo `2 ^ width.bits` for word-sized byte writes. -/
private theorem natBytes_mod_word (width : Width) (x : Nat) :
    Memory.natBytes (x % 2 ^ width.bits) width.bytes = Memory.natBytes x width.bytes :=
  natBytes_mod width.bits width.valid x width.bytes
    (by rcases width.valid with hw | hw <;> simp [hw, Width.bytes])

/-- Encodes a pair of exclusive references as two adjacent address words. -/
private theorem borrow2_encode {width : Width} {homeOf : Path → Option PathHome} :
    ∀ {firstPath secondPath : Path} {firstHome secondHome : PathHome},
      homeOf firstPath = some firstHome →
        homeOf secondPath = some secondHome →
        firstHome.writable = true →
        secondHome.writable = true →
        Ty.encodeIn width homeOf (.pair (.ref true firstHome.ty) (.ref true secondHome.ty))
            (.agg [.ref firstPath, .ref secondPath]) =
          some
            (Memory.natBytes firstHome.addr width.bytes ++
              Memory.natBytes secondHome.addr width.bytes) := by
  intro firstPath secondPath firstHome secondHome hpEq hqEq hpWr hqWr
  rcases width.valid with hw | hw <;>
    simp [Ty.encodeIn, TyList.encodeFieldsIn, refAddr, hpEq, hqEq, Width.bytes, hw, Ty.align,
      Ty.size, Ty.shape, Layout.roundUp, Layout.structShape, Layout.fieldsEnd, Layout.maxAlign,
      TyList.shapes, Layout.zeros, hpWr, hqWr, Bool.or_true]
  all_goals rfl

/-- Execution step for `borrow2_mem_stores`: computes both addresses into `base` and `base + 1`,
then stores them to consecutive word-sized slots at memory destination `(d, e)`. -/
private theorem borrow2_mem_reach {width : Width} {ctx : Flat.Ctx width.bits}
    {fst fst₂ : Flat.State width.bits} :
    ∀ {code₁ code₂ : Flat.Stmt} {s₁ o₁ s₂ o₂ d e base : Nat} {wAcc : Flat.Width},
      Reaches ctx (seqs [code₁, code₂]) { fst with cost := fst.cost + 1 } fst₂ →
        d < base →
          wAcc.bytes = width.bytes →
            (fst₂.frame.slots d).toNat + e + 2 * width.bytes ≤ 2 ^ width.bits →
              fst₂.mem.writable ((fst₂.frame.slots d).toNat + e) (2 * width.bytes) →
                let f₁ :=
                  fst₂.frame.set base
                    (Flat.BinOp.add.eval (fst₂.frame.slots s₁) (BitVec.ofNat width.bits o₁))
                let f₂ :=
                  f₁.set (base + 1) (Flat.BinOp.add.eval (f₁.slots s₂) (BitVec.ofNat width.bits o₂))
                Reaches ctx
                  (seqs
                    [code₁, code₂, .bin base .add (.slot s₁) (.imm o₁),
                      .bin (base + 1) .add (.slot s₂) (.imm o₂),
                      .store wAcc (.slot d) e (.slot base),
                      .store wAcc (.slot d) (e + width.bytes) (.slot (base + 1))])
                  { fst with cost := fst.cost + 1 }
                  { fst₂ with
                    frame := f₂,
                    mem :=
                      (fst₂.mem.writeNat ((fst₂.frame.slots d).toNat + e) wAcc.bytes
                            (f₂.slots base).toNat).writeNat
                        ((fst₂.frame.slots d).toNat + e + width.bytes) wAcc.bytes
                        (f₂.slots (base + 1)).toNat } := by
  intro code₁ code₂ s₁ o₁ s₂ o₂ d e base wAcc reachBoth hDestBelow wAccBytes room writable
  have hbp := _root_.Millipede.Core.Width.bytes_pos width
  have at₁ := effectiveAddr_of_fits (size := 2 * width.bytes) (by omega) room
  have at₂ :
    effectiveAddr (fst₂.frame.slots d) (e + width.bytes) =
      (fst₂.frame.slots d).toNat + e + width.bytes := by
    rw [effectiveAddr_of_fits (size := width.bytes) (by omega) (by omega)]
    omega
  refine
    Reaches.seqs_append reachBoth
      (Reaches.seqs_cons (Reaches.bin fst₂ base .add (.slot s₁) (.imm o₁))
        (Reaches.seqs_cons (Reaches.bin _ (base + 1) .add (.slot s₂) (.imm o₂))
          (Reaches.seqs_cons (ss := [_])
            (Reaches.store (ctx := ctx) (width := wAcc) (base := .slot d) (offset := e) (src :=
              .slot base)
              (by
                simpa only [Flat.Operand.eval, Frame.set_slots, show d ≠ base by omega,
                  show d ≠ base + 1 by omega, ite_false] using at₁)
              (by
                simpa only [wAccBytes, Nat.add_zero] using
                  writable_within writable (start := 0) (len := width.bytes) (by omega)))
            (Reaches.store (ctx := ctx) (width := wAcc) (base := .slot d) (offset :=
              e + width.bytes) (src := .slot (base + 1))
              (by
                simpa only [Flat.Operand.eval, Frame.set_slots, show d ≠ base by omega,
                  show d ≠ base + 1 by omega, ite_false] using at₂)
              (by
                simpa only [Memory.writeNat, writable_writeBytes, wAccBytes, Nat.add_assoc] using
                  writable_within writable (start := width.bytes) (len := width.bytes)
                    (by omega))))))

/-- Memory-destination arm of `borrow2_sim`: computes both target addresses into fresh slots and
stores them to consecutive word-sized slots at `(d, e)`. -/
private theorem borrow2_mem_stores {width : Width} {run : Run width} {scope : Scope} {mid : Alloc}
    {fst fst₂ : Flat.State width.bits} :
    ∀ {st : State} {code₁ code₂ : Flat.Stmt} {t₁ t₂ : Ty} {p₁ p₂ : Path} {h₁ h₂ : PathHome}
      {s₁ o₁ s₂ o₂ d e : Nat} {wAcc : Flat.Width},
      StoreReady run scope mid st.tick fst₂ (.pair (.ref true t₁) (.ref true t₂)) (.mem d e) →
        Reaches run.flat (seqs [code₁, code₂]) { fst with cost := fst.cost + 1 } fst₂ →
        s₂ < mid.nextSlot →
        fst₂.frame.slots s₁ + BitVec.ofNat width.bits o₁ = BitVec.ofNat width.bits h₁.addr →
        fst₂.frame.slots s₂ + BitVec.ofNat width.bits o₂ = BitVec.ofNat width.bits h₂.addr →
        Ty.encodeIn width (homeIn run scope) (.pair (.ref true t₁) (.ref true t₂))
            (.agg [.ref p₁, .ref p₂]) =
          some (Memory.natBytes h₁.addr width.bytes ++ Memory.natBytes h₂.addr width.bytes) →
        wAcc.bytes = width.bytes →
        ∃ fst',
          Reaches run.flat
              (seqs
                [code₁, code₂, .bin mid.nextSlot .add (.slot s₁) (.imm o₁),
                  .bin (mid.nextSlot + 1) .add (.slot s₂) (.imm o₂),
                  .store wAcc (.slot d) e (.slot mid.nextSlot),
                  .store wAcc (.slot d) (e + width.bytes) (.slot (mid.nextSlot + 1))])
              { fst with cost := fst.cost + 1 } fst' ∧
            Stored (homeIn run scope) mid (.pair (.ref true t₁) (.ref true t₂))
              (.agg [.ref p₁, .ref p₂]) fst₂ fst' (.mem d e) := by
  intro st code₁ code₂ t₁ t₂ p₁ p₂ h₁ h₂ s₁ o₁ s₂ o₂ d e wAcc ready reachBoth s₂Below word₁ word₂
    encoded wAccBytes
  have size2W : Ty.size width (.pair (.ref true t₁) (.ref true t₂)) = 2 * width.bytes := by
    have hLen := Ty.encodeIn_length width (homeIn run scope) _ _ _ encoded
    simp [Memory.natBytes_length] at hLen
    omega
  have hbp := _root_.Millipede.Core.Width.bytes_pos width
  obtain ⟨room, writable⟩ := DestOk.room ready (by omega)
  rw [size2W] at room writable
  have hDestBelow := ready.dest.reads d (by simp only [destReads, List.mem_singleton])
  have at₁ := effectiveAddr_of_fits (size := 2 * width.bytes) (by omega) room
  have hReach :=
    borrow2_mem_reach (s₁ := s₁) (o₁ := o₁) (s₂ := s₂) (o₂ := o₂) reachBoth hDestBelow wAccBytes
      room writable
  refine
    ⟨_, hReach, _, encoded, fun n lt => by
      simp only [Frame.set_slots, show n ≠ mid.nextSlot ∧ n ≠ mid.nextSlot + 1 by omega, ite_false],
      rfl, ?_, rfl, rfl⟩
  simp only [Frame.set_slots, Flat.BinOp.eval, Memory.writeNat, wAccBytes, at₁,
    show s₂ ≠ mid.nextSlot by omega, ite_false, ite_true,
    show mid.nextSlot ≠ mid.nextSlot + 1 by omega, word₁, word₂, BitVec.toNat_ofNat,
    natBytes_mod_word, ← writeBytes_append, Memory.natBytes_length, Nat.add_assoc]

/-- Completes the memory-pair branch of `borrow2_sim`. -/
private theorem borrow2_sim_pair {width : Width} {ctx : ExpSimCtx width} {p q : Core.Place}
    (before : Before ctx.run ctx.low ctx.chk (.borrow2 p q) ctx.state ctx.flatState) :
    ∀ {rP rQ : BindRes Resolved} {tp tq : Ty} {pp qp : Path} {a o b o' : Nat}
      {fst₁ fst₂ : Flat.State width.bits},
      ctx.chk.ty = some (.pair (.ref true tp) (.ref true tq)) →
        Check.placeWritable ctx.chk.ctx p = .ok true →
        Check.placeWritable ctx.chk.ctx q = .ok true →
        Alloc.Grows ctx.low.before rP.mid →
        Alloc.Grows rP.mid rQ.mid →
        Found ctx.run ctx.low.scope ctx.chk.ctx ctx.low.before rP.mid
          { ctx.flatState with cost := ctx.flatState.cost + 1 } p rP.val tp pp →
        PlaceFound ctx.run ctx.low.scope ctx.low.before rP.mid rP.val
          { ctx.flatState with cost := ctx.flatState.cost + 1 } fst₁ pp →
        Found ctx.run ctx.low.scope ctx.chk.ctx rP.mid rQ.mid fst₁ q rQ.val tq qp →
        PlaceFound ctx.run ctx.low.scope rP.mid rQ.mid rQ.val fst₁ fst₂ qp →
        rP.val.loc = .mem a o →
        rQ.val.loc = .mem b o' →
        (match ctx.low.dest with
            | .none => pure (seqs [.tick 1, rP.val.code, rQ.val.code])
            | _ => do
              let (d, e) ← memDest ctx.low.dest "a pair of references"
              let w ← accessOf ctx.low.scope.width.bytes
              let t1 ← freshSlot
              let t2 ← freshSlot
              pure
                  (seqs
                    [.tick 1, rP.val.code, rQ.val.code, .bin t1 .add (.slot a) (.imm o),
                      .bin t2 .add (.slot b) (.imm o'), .store w (.slot d) e (.slot t1),
                      .store w (.slot d) (e + ctx.low.scope.width.bytes) (.slot t2)]))
            rQ.mid =
          .ok (ctx.low.code, ctx.low.after) →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState
            (Outcome.value (.agg [.ref pp, .ref qp]) ctx.state.tick)
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro rP rQ tp tq pp qp a o b o' fst₁ fst₂ chkTy writP writQ g₁ g₂ foundP placeP foundQ placeQ
    locP locQ rest
  obtain ⟨hP, hPInfo⟩ := MemLocInfo.of_locAt (by simpa [locP] using placeP.at_)
  obtain ⟨hQ, hQInfo⟩ := MemLocInfo.of_locAt (by simpa [locQ] using placeQ.at_)
  have bBelow : b < rQ.mid.nextSlot := (placeQ.below b (by simp [locQ, locSlots])).1
  have wordP :
    fst₂.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits hP.addr := by
    rw [placeQ.fresh.slots a (placeP.below a (by simp [locP, locSlots])).1]
    exact hPInfo.wordEq
  have fresh := placeP.fresh.trans (placeQ.fresh.mono g₁.slots)
  have encoded :
    Ty.encodeIn width (homeIn ctx.run ctx.low.scope)
        (.pair (.ref true rP.val.ty) (.ref true rQ.val.ty)) (.agg [.ref pp, .ref qp]) =
      some (Memory.natBytes hP.addr width.bytes ++ Memory.natBytes hQ.addr width.bytes) := by
    rw [← hPInfo.tyEq, ← hQInfo.tyEq]
    exact
      borrow2_encode hPInfo.homeEq hQInfo.homeEq ((foundP.writable writP).home hPInfo.homeEq)
        ((foundQ.writable writQ).home hQInfo.homeEq)
  have reachBoth := Reaches.seqs_cons (ss := [_]) placeP.reach placeQ.reach
  cases hd : ctx.low.dest with
  | none =>
    simp only [hd] at rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 rest
    have hOut :=
      before.stores (v := .agg [.ref pp, .ref qp]) chkTy fresh
        ⟨g₁.trans g₂, by
          rw [← hAfter]
          exact .refl _⟩
        (by simp) fun _ => by
        rw [hd]
        exact ⟨fst₂, reachBoth, OnlyFresh.refl _ _⟩
    simpa [hd, ← lowCode, seqs] using hOut
  | mem d e =>
    simp only [hd, memDest, pure_bind] at rest
    obtain ⟨wAcc, hWBytes, restW⟩ := accessOf_bind_ok (by simpa [before.inv.scopeWidth] using rest)
    have restT1 := freshSlot_bind_ok restW
    have restT2 := freshSlot_bind_ok (by simpa only [map_eq_pure_bind] using restT1)
    obtain ⟨lowCode, lowAfter⟩ := M.pure_ok.1 restT2
    have hPairTy : ctx.chk.ty = some (.pair (.ref true rP.val.ty) (.ref true rQ.val.ty)) := by
      rw [foundP.ty, foundQ.ty]
      exact chkTy
    rw [← hd, ← lowCode]
    refine
      before.stores (v := .agg [.ref pp, .ref qp]) hPairTy fresh
        ⟨g₁.trans g₂, by
          rw [← lowAfter]
          exact Alloc.Grows.bump rQ.mid 2⟩
        (by simp) fun ready => ?_
    rw [hd] at ready ⊢
    exact
      borrow2_mem_stores (st := ctx.state) ready reachBoth bBelow wordP hQInfo.wordEq encoded
        hWBytes
  | slot _
  | pair _
  | wide _ _ => simp only [hd, memDest, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
public theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk st fst out before eval
  obtain ⟨rP, stepP⟩ :=
    BindStep.of_bind (by simpa only [lowerExp_borrow2, lowerBorrow2] using before.lowered)
  obtain ⟨rQ, stepQ⟩ := BindStep.of_bind stepP.next
  obtain ⟨tp, typedP, hT1⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨tq, typedQ, hT2⟩ := simExBind_ok hT1
  obtain ⟨_, hWp, hT3⟩ := simExBind_ok hT2
  obtain ⟨_, hWq, hT4⟩ := simExBind_ok hT3
  have chkTy := (ite_throw_ok hT4).2
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp at eval
  rename_i pp qp hp hq
  split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
  subst eval
  have g₁ := grows_resolve stepP.first
  have g₂ := grows_resolve stepQ.first
  have hFP := before.placeFound stepP.first typedP hp
  obtain ⟨fst₁, fP⟩ := hFP.found
  have inv₁ := (fP.fresh.inv before.inv.tick).realloc (before.inv.allocated.grow g₁)
  have hq' : q.resolve low.scope.width st.tick = some qp := by
    rw [before.inv.runOk.coreWidth] at hq
    rw [before.inv.scopeWidth]
    exact (Core.Place.resolve_addSteps _ st 1 q).trans hq
  have hFQ :=
    resolvePlace_found (c := ⟨run, low.scope, rP.mid, st.tick, fst₁⟩) inv₁ before.agrees q
      ⟨stepQ.first, typedQ, hq'⟩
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
        borrow2_sim_pair (ctx := ⟨run, low, chk, st, fst⟩) before chkTy (expectWritable_ok hWp)
          (expectWritable_ok hWq) g₁ g₂ hFP fP hFQ fQ hLp hLq rest

/-! ## Slices -/

/-- The pieces of a slice's code after its base address, and the slice it makes. This is data. -/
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

/-- Pure three-instruction slice-pair construction: computes `len := hop - lop`, moves `ptr` and
`len` into consecutive fresh slots `L + 1` and `L + 2`, packaged as a `FreshPhase`. -/
private theorem slice_pair_phase {width : Width} {ctx : Flat.Ctx width.bits} {aAddr : Alloc}
    {fst₅ : Flat.State width.bits} {args : SliceArgs} :
    ∀ {ptr : Nat} {elem : Ty},
      ptr < aAddr.nextSlot →
        args.lo ≤ args.hi →
        args.hi < 2 ^ width.bits →
        args.lop.eval fst₅.frame = BitVec.ofNat width.bits args.lo →
        args.hop.eval fst₅.frame = BitVec.ofNat width.bits args.hi →
        fst₅.frame.slots ptr =
          BitVec.ofNat width.bits (args.home.addr + (args.start + args.lo) * elem.size width) →
        FreshPhase ctx aAddr { aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 }
          (seqs
            [.bin aAddr.nextSlot .sub args.hop args.lop, .mov (aAddr.nextSlot + 1) (.slot ptr),
              .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot)])
          fst₅ fun fst' =>
          fst'.frame.slots (aAddr.nextSlot + 1) =
              BitVec.ofNat width.bits (args.home.addr + (args.start + args.lo) * elem.size width) ∧
            fst'.frame.slots (aAddr.nextSlot + 1 + 1) =
              BitVec.ofNat width.bits (args.hi - args.lo) := by
  intro ptr elem ptrLt loLe hiLt hLo hHi hPtr
  have hWrites :
    ∀
      d ∈
        pureWrites
          (seqs
            [.bin aAddr.nextSlot .sub args.hop args.lop, .mov (aAddr.nextSlot + 1) (.slot ptr),
              .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot)]),
      aAddr.nextSlot ≤ d := by
    intro d hd
    simp only [seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
    omega
  refine FreshPhase.of_isPure rfl hWrites (Alloc.Grows.bump aAddr 3) ?_
  have hLen :
    Flat.BinOp.eval .sub (args.hop.eval fst₅.frame) (args.lop.eval fst₅.frame) =
      BitVec.ofNat width.bits (args.hi - args.lo) := by
    rw [hHi, hLo]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt loLe hiLt) loLe
  simp only [seqs, runPure, Frame.set_slots, Operand.eval_slot, ↓reduceIte,
    show aAddr.nextSlot + 1 ≠ aAddr.nextSlot + 1 + 1 by omega, show ptr ≠ aAddr.nextSlot by omega,
    show aAddr.nextSlot ≠ aAddr.nextSlot + 1 by omega, hPtr, hLen, and_self]

/-- The code after a slice's base address stores the slice from the lower bound to the upper
one at the destination via `indexAddr_phase`, `slice_pair_phase`, and `copy_stored_flat`. -/
private theorem sliceTail_stored {width : Width} {c : InvStateCtx width} {ex : Bool} {elem : Ty}
    {dest : Dest} {args : SliceArgs} :
    ∀ {aAddr after : Alloc} {ac c3 : Flat.Stmt} {ptr : Nat},
      StoreReady c.run c.scope c.alloc c.state c.flatState (.slice ex elem) dest →
        SliceBase c.run c.scope c.alloc c.flatState ex elem args →
        (∀ k, (args.lop = .slot k ∨ args.hop = .slot k) → k < c.alloc.nextSlot) →
        (args.lop.eval c.flatState.frame = BitVec.ofNat width.bits args.lo ∧
          args.hop.eval c.flatState.frame = BitVec.ofNat width.bits args.hi) →
        indexAddr (.slot args.base) args.lop (elem.size width) c.alloc = .ok ((ac, ptr), aAddr) →
        copy width (.slice false elem) (.pair (aAddr.nextSlot + 1)) dest
            { aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 } =
          .ok (c3, after) →
        ∃ fst',
          Reaches c.run.flat
              (seqs
                [ac, .bin aAddr.nextSlot .sub args.hop args.lop,
                  .mov (aAddr.nextSlot + 1) (.slot ptr),
                  .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot), c3])
              c.flatState fst' ∧
            Stored (homeIn c.run c.scope) c.alloc (.slice ex elem)
              (.slice args.array (args.start + args.lo) (args.hi - args.lo)) c.flatState fst'
              dest := by
  intro aAddr after ac c3 ptr ready base below bounds acOk c3Ok
  obtain ⟨hGe, hLt, hPh₅⟩ :=
    indexAddr_phase (ctx := c.run.flat) (fst := c.flatState) acOk fun k hk =>
      hk.elim
        (fun h => by
          cases h
          exact base.below)
        (fun h => below k (.inl h))
  obtain ⟨fst₅, out₅⟩ := hPh₅
  have hGrow : c.alloc.nextSlot ≤ aAddr.nextSlot := out₅.grows.slots
  have hPtr :
    fst₅.frame.slots ptr =
      BitVec.ofNat width.bits (args.home.addr + (args.start + args.lo) * elem.size width) := by
    rw [out₅.post, Operand.eval_slot, base.baseVal, bounds.1]
    simp only [Nat.add_mul, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  obtain ⟨fst₈, rPair⟩ :=
    slice_pair_phase (ctx := c.run.flat) (aAddr := aAddr) (fst₅ := fst₅) (args := args) hLt
      base.inside.1 base.inside.2.1
      ((out₅.fresh.operand fun k h => below k (.inl h)).trans bounds.1)
      ((out₅.fresh.operand fun k h => below k (.inr h)).trans bounds.2) hPtr
  have c3OkEx :
    copy width (.slice ex elem) (.pair (aAddr.nextSlot + 1)) dest
        { aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 } =
      .ok (c3, after) := by
    cases hd : dest <;> rw [hd] at c3Ok <;> exact c3Ok
  have hIn := base.inside
  have hBump :
    aAddr.nextSlot ≤ ({ aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 } : Alloc).nextSlot :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  have hCopyReady :
    CopyReady (homeIn c.run c.scope) c.alloc { aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 }
      fst₈ (.slice ex elem) (.slice args.array (args.start + args.lo) (args.hi - args.lo))
      (.pair (aAddr.nextSlot + 1)) dest :=
    { grows := Nat.le_trans hGrow hBump
      holds :=
        ⟨args.home, args.count, base.home.1, base.home.2.1, by omega, base.home.2.2,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) hIn.2.1, rPair.post.1, rPair.post.2⟩
      srcBelow := by simp [srcSlots]
      destBelow := fun n hn => Nat.lt_of_lt_of_le (ready.dest.reads n hn) (Nat.le_trans hGrow hBump)
      fits := ready.dest.fits
      room := fun _ _ h _ => by
        have hFits := ready.dest.fits
        rw [h] at hFits
        simp [destFits] at hFits
      pairApart :=
        ⟨fun f g hf hg => by
          cases hf
          have hB := (ready.dest.below (g + 1) (by simp [hg, destSlots])).1
          omega, nofun, nofun⟩
      memApart := nofun }
  obtain ⟨fst', reachC, stored⟩ := copy_stored_flat (ctx := c.run.flat) hCopyReady c3OkEx (by simp)
  exact
    ⟨fst',
      Reaches.seqs_cons out₅.reaches
        (by
          simpa only [List.cons_append, List.nil_append] using
            Reaches.seqs_append (ys := [c3]) rPair.reaches reachC),
      Stored.prefix (out₅.fresh.trans (rPair.fresh.mono hGrow)) ready.dest.reads stored⟩

/-- Shared tail of `slice_sim` after computing the base element address via a `FreshPhase`
prefix. -/
private theorem slice_sim_finish {width : Width} {ctx : ExpSimCtx width} {ex : Bool}
    {p : Core.Place} {lo hi : Atom}
    (before : Before ctx.run ctx.low ctx.chk (.slice ex p lo hi) ctx.state ctx.flatState) :
    ∀ {elem : Ty} {afterBase aAddr : Alloc} {pre : List Flat.Stmt} {ac c3 : Flat.Stmt} {ptr : Nat}
      {args : SliceArgs},
      FreshPhase ctx.run.flat ctx.low.before afterBase (seqs pre)
          { ctx.flatState with cost := ctx.flatState.cost + 1 }
          (fun fst₄ =>
            SliceBase ctx.run ctx.low.scope afterBase fst₄ ex elem args ∧
              args.lop.eval fst₄.frame = BitVec.ofNat width.bits args.lo ∧
              args.hop.eval fst₄.frame = BitVec.ofNat width.bits args.hi) →
        (∀ k, (args.lop = .slot k ∨ args.hop = .slot k) → k < afterBase.nextSlot) →
        ctx.chk.ty = some (.slice ex elem) →
        indexAddr (.slot args.base) args.lop (elem.size ctx.low.scope.width) afterBase =
          .ok ((ac, ptr), aAddr) →
        copy ctx.low.scope.width (.slice false elem) (.pair (aAddr.nextSlot + 1)) ctx.low.dest
            { aAddr with nextSlot := aAddr.nextSlot + 1 + 1 + 1 } =
          .ok (c3, ctx.low.after) →
        ctx.low.code =
          seqs
            (Flat.Stmt.tick 1 :: pre ++
              [ac, .bin aAddr.nextSlot .sub args.hop args.lop,
                .mov (aAddr.nextSlot + 1) (.slot ptr),
                .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot), c3]) →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState
            (.value (.slice args.array (args.start + args.lo) (args.hi - args.lo)) ctx.state.tick)
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro elem afterBase aAddr pre ac c3 ptr args hPre below chkTy acOk c3Ok codeEq
  obtain ⟨fst₄, rPre⟩ := hPre
  rw [before.inv.scopeWidth] at acOk c3Ok
  have gI := grows_indexAddr (.slot args.base) args.lop (elem.size width) afterBase _ _ acOk
  have gC3 :=
    grows_copy width (.slice false elem) (.pair (aAddr.nextSlot + 1)) ctx.low.dest _ _ _ c3Ok
  have hTickSplit :
    seqs
        (Flat.Stmt.tick 1 :: pre ++
          [ac, .bin aAddr.nextSlot .sub args.hop args.lop, .mov (aAddr.nextSlot + 1) (.slot ptr),
            .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot), c3]) =
      (Flat.Stmt.tick 1).seq
        (seqs
          (pre ++
            [ac, .bin aAddr.nextSlot .sub args.hop args.lop, .mov (aAddr.nextSlot + 1) (.slot ptr),
              .mov (aAddr.nextSlot + 1 + 1) (.slot aAddr.nextSlot), c3])) := by
    cases pre <;> rfl
  rw [codeEq, hTickSplit]
  refine
    before.stores chkTy rPre.fresh ⟨rPre.grows, gI.trans ((Alloc.Grows.bump aAddr 3).trans gC3)⟩
      (by simp) fun ready => ?_
  obtain ⟨fst', reachT, stored⟩ :=
    sliceTail_stored (c := ⟨ctx.run, ctx.low.scope, afterBase, ctx.state.tick, fst₄⟩) ready
      rPre.post.1 below rPre.post.2 acOk c3Ok
  exact ⟨fst', Reaches.seqs_append rPre.reaches reachT, stored⟩

/-- Unpacked lowered components of `lowerSlice`'s shared tail after the base-address step. This is
data. -/
private structure SliceTailParts where
  /-- lowered `indexAddr` statement -/
  ac : Flat.Stmt
  /-- lowered `copy` statement -/
  c3 : Flat.Stmt
  /-- pointer slot produced by `indexAddr` -/
  ptr : Nat
  /-- allocator after `indexAddr` -/
  aAddr : Alloc

/-- Proof obligations linking `SliceTailParts` to `lowerSlice`'s tail. This is proof-only
evidence. -/
private structure SliceTailOk (scope : Scope) (elem : Ty) (lop hop : Flat.Operand) (dest : Dest)
    (baseSlot : Nat) (pre : List Flat.Stmt) (code : Flat.Stmt) (afterBase after : Alloc)
    (p : SliceTailParts) : Prop where
  /-- `indexAddr` lowered cleanly -/
  acOk :
    indexAddr (.slot baseSlot) lop (elem.size scope.width) afterBase = .ok ((p.ac, p.ptr), p.aAddr)
  /-- `copy` lowered cleanly -/
  c3Ok :
    copy scope.width (.slice false elem) (.pair (p.aAddr.nextSlot + 1)) dest
        { p.aAddr with nextSlot := p.aAddr.nextSlot + 1 + 1 + 1 } =
      .ok (p.c3, after)
  /-- full lowered statement matches `code` -/
  codeEq :
    code =
      seqs
        (Flat.Stmt.tick 1 :: pre ++
          [p.ac, .bin p.aAddr.nextSlot .sub hop lop, .mov (p.aAddr.nextSlot + 1) (.slot p.ptr),
            .mov (p.aAddr.nextSlot + 1 + 1) (.slot p.aAddr.nextSlot), p.c3])

/-- Unpacks the shared tail of `lowerSlice` after the base-address step. -/
private theorem slice_tail_unpack {scope : Scope} {elem : Ty} {lop hop : Flat.Operand} {dest : Dest}
    {baseSlot : Nat} :
    ∀ {pre : List Flat.Stmt} {code : Flat.Stmt} {afterBase after : Alloc},
      (do
              let (ac, ptr) ← indexAddr (.slot baseSlot) lop (elem.size scope.width)
              let len ← freshSlot
              let pair ← freshSlot
              let _ ← freshSlot
              let c3 ← copy scope.width (.slice false elem) (.pair pair) dest
              pure
                  (seqs
                    (Flat.Stmt.tick 1 :: pre ++
                      [ac, .bin len .sub hop lop, .mov pair (.slot ptr),
                        .mov (pair + 1) (.slot len), c3])))
            afterBase =
          .ok (code, after) →
        ∃ p : SliceTailParts,
          SliceTailOk scope elem lop hop dest baseSlot pre code afterBase after p := by
  intro pre code afterBase after h
  obtain ⟨rAc, sAc⟩ := BindStep.of_bind h
  have h1 := freshSlot_bind_ok sAc.next
  have h2 := freshSlot_bind_ok h1
  have h3 := freshSlot_bind_ok h2
  obtain ⟨rC3, sC3⟩ := BindStep.of_bind h3
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sC3.next
  refine ⟨⟨rAc.val.1, rC3.val, rAc.val.2, rAc.mid⟩, sAc.first, ?_, hCode.symm⟩
  rw [← hAfter]
  exact sC3.first

/-- Prefix execution witness for `slice_sim`, bundling place resolution and both bound operands
into one `FreshPhase`. This is proof-only evidence. -/
private structure SlicePrefixOut {width : Width} (ctx : ExpSimCtx width) (rP : BindRes Resolved)
    (rLo rHi : BindRes (Flat.Stmt × Flat.Operand)) (path : Path) (l h : Nat)
    (fst₁ : Flat.State width.bits) : Prop where
  /-- base place resolution witness -/
  found :
    PlaceFound ctx.run ctx.low.scope ctx.low.before rP.mid rP.val
      { ctx.flatState with cost := ctx.flatState.cost + 1 } fst₁ path
  /-- composed `FreshPhase` for place resolution followed by both bound operands -/
  phase :
    FreshPhase ctx.run.flat ctx.low.before rHi.mid (seqs [rP.val.code, rLo.val.1, rHi.val.1])
      { ctx.flatState with cost := ctx.flatState.cost + 1 } fun fst₃ =>
      (∀ k, k < rP.mid.nextSlot → fst₃.frame.slots k = fst₁.frame.slots k) ∧
        rLo.val.2.eval fst₃.frame = BitVec.ofNat width.bits l ∧
        rHi.val.2.eval fst₃.frame = BitVec.ofNat width.bits h
  /-- both bound operands read only slots below `rHi.mid` -/
  below : ∀ k, (rLo.val.2 = .slot k ∨ rHi.val.2 = .slot k) → k < rHi.mid.nextSlot

/-- Composes place resolution and lower/upper bound operand evaluation for `slice_sim` into a single
`FreshPhase`. -/
private theorem slice_prefix_phase {width : Width} {ctx : ExpSimCtx width} {ex : Bool}
    {p : Core.Place} {lo hi : Atom}
    (before : Before ctx.run ctx.low ctx.chk (.slice ex p lo hi) ctx.state ctx.flatState) :
    ∀ {rP : BindRes Resolved} {rLo rHi : BindRes (Flat.Stmt × Flat.Operand)} {path : Path}
      {l h : Nat},
      resolvePlace ctx.low.scope p ctx.low.before = .ok (rP.val, rP.mid) →
        atomOperand ctx.low.scope lo rP.mid = .ok (rLo.val, rLo.mid) →
        atomOperand ctx.low.scope hi rLo.mid = .ok (rHi.val, rHi.mid) →
        Check.placeTy ctx.chk.ctx p = .ok rP.val.ty →
        p.resolve ctx.run.core.width ctx.state = some path →
        Atom.evalScalar width ctx.state.cells .usize lo = some l →
        Atom.evalScalar width ctx.state.cells .usize hi = some h →
        ∃ fst₁, SlicePrefixOut ctx rP rLo rHi path l h fst₁ := by
  intro rP rLo rHi path l h hP hLo hHi typedP hres hl hh
  have g₁ := grows_resolve hP
  have g₂ := grows_atomOp hLo
  have g₃ := grows_atomOp hHi
  obtain ⟨fst₁, found⟩ := (before.placeFound hP typedP hres).found
  have inv₁ := (found.fresh.inv before.inv.tick).realloc (before.inv.tick.allocated.grow g₁)
  have hPhLo :
    FreshPhase ctx.run.flat rP.mid rLo.mid rLo.val.1 fst₁ fun fst₂ =>
      rLo.val.2.eval fst₂.frame = BitVec.ofNat width.bits l :=
    (FreshPhase.of_atomOperand inv₁ hLo (Atom.evalScalar_eval hl)).conseq fun _ _ w => by
      simpa [Scalar.word_of_ne width (s := .usize) (by decide)] using w
  have lBelow : ∀ k, rLo.val.2 = .slot k → k < rLo.mid.nextSlot := fun k hk => by
    have hLo' : atomOperand ctx.low.scope lo rP.mid = .ok ((rLo.val.1, .slot k), rLo.mid) := by
      rw [← hk]
      exact hLo
    exact
      atomOperand_below (c := ⟨ctx.run, ctx.low.scope, rP.mid, ctx.state.tick, fst₁⟩) inv₁
        ⟨lo, rLo.val.1, k, rLo.mid⟩ hLo'
  have hPhP :
    FreshPhase ctx.run.flat ctx.low.before rP.mid rP.val.code
      { ctx.flatState with cost := ctx.flatState.cost + 1 } (fun st => st = fst₁) :=
    ⟨fst₁, found.reach, found.fresh, g₁, rfl⟩
  have hPhAll :
    FreshPhase ctx.run.flat ctx.low.before rHi.mid (seqs [rP.val.code, rLo.val.1, rHi.val.1])
      { ctx.flatState with cost := ctx.flatState.cost + 1 } fun fst₃ =>
      (∀ k, k < rP.mid.nextSlot → fst₃.frame.slots k = fst₁.frame.slots k) ∧
        rLo.val.2.eval fst₃.frame = BitVec.ofNat width.bits l ∧
        rHi.val.2.eval fst₃.frame = BitVec.ofNat width.bits h :=
    hPhP.seq fun _ _ hEq => by
      subst hEq
      refine hPhLo.seq fun fst₂ fresh₂ hLoEq => ?_
      have inv₂ := (fresh₂.inv inv₁).realloc (before.inv.tick.allocated.grow (g₁.trans g₂))
      exact
        (FreshPhase.of_atomOperand inv₂ hHi (Atom.evalScalar_eval hh)).conseq fun fst₃ fresh₃ w =>
          ⟨fun k hk => (fresh₃.slots k (Nat.lt_of_lt_of_le hk g₂.slots)).trans (fresh₂.slots k hk),
            (fresh₃.operand lBelow).trans hLoEq, by
            simpa [Scalar.word_of_ne width (s := .usize) (by decide)] using w⟩
  obtain ⟨fst₂, r₂⟩ := hPhLo
  have inv₂ := (r₂.fresh.inv inv₁).realloc (before.inv.tick.allocated.grow (g₁.trans g₂))
  have below₃ : ∀ k, (rLo.val.2 = .slot k ∨ rHi.val.2 = .slot k) → k < rHi.mid.nextSlot := by
    rintro k (hk | hk)
    · exact Nat.lt_of_lt_of_le (lBelow k hk) g₃.slots
    · have hHi' : atomOperand ctx.low.scope hi rLo.mid = .ok ((rHi.val.1, .slot k), rHi.mid) := by
        rw [← hk]
        exact hHi
      exact
        atomOperand_below (c := ⟨ctx.run, ctx.low.scope, rLo.mid, ctx.state.tick, fst₂⟩) inv₂
          ⟨hi, rHi.val.1, k, rHi.mid⟩ hHi'
  exact ⟨fst₁, found, hPhAll, below₃⟩

/-- Array-place arm of `slice_sim`, computing the array's base pointer in a fresh slot and
delegating to `slice_sim_finish`. -/
private theorem slice_sim_arr {width : Width} {ctx : ExpSimCtx width} {ex : Bool} {p : Core.Place}
    {lo hi : Atom}
    (before : Before ctx.run ctx.low ctx.chk (.slice ex p lo hi) ctx.state ctx.flatState) :
    ∀ {rP : BindRes Resolved} {rLo rHi : BindRes (Flat.Stmt × Flat.Operand)} {path : Path}
      {l h n a o : Nat} {elem : Ty} {fst₁ : Flat.State width.bits} {tp : SliceTailParts},
      SlicePrefixOut ctx rP rLo rHi path l h fst₁ →
        rP.val.ty = .arr elem n →
        rP.val.loc = .mem a o →
        (Check.placeWritable ctx.chk.ctx p = .ok true → RootWritable ctx.run ctx.low.scope path) →
        l ≤ h →
        h ≤ n →
        h < 2 ^ width.bits →
        (if ex = true then
            Check.expectWritable ctx.chk.ctx p "`&mut` slice" >>= fun _ =>
              pure (some (.slice ex elem))
          else pure (some (.slice ex elem))) =
          .ok ctx.chk.ty →
        SliceTailOk ctx.low.scope elem rLo.val.2 rHi.val.2 ctx.low.dest rHi.mid.nextSlot
          [rP.val.code, rLo.val.1, rHi.val.1, .bin rHi.mid.nextSlot .add (.slot a) (.imm o)]
          ctx.low.code { rHi.mid with nextSlot := rHi.mid.nextSlot + 1 } ctx.low.after tp →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState
            (.value (.slice path l (h - l)) ctx.state.tick)
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro rP rLo rHi path l h n a o elem fst₁ tp pref hRTy hLoc hWr loLe hiLe hiLt hT tpOk
  obtain ⟨wr, checks⟩ := expectWritableIf_ok ⟨ctx.chk.ctx, p, "`&mut` slice", ex⟩ hT
  obtain ⟨home, hHome⟩ := MemLocInfo.of_locAt (by simpa [hRTy, hLoc] using pref.found.at_)
  have aBelow : a < rP.mid.nextSlot := (pref.found.below a (by simp [hLoc, locSlots])).1
  have hBaseWr : (!ex || home.writable) = true := by
    cases hEx : ex
    · simp
    · exact (hWr (wr hEx)).home hHome.homeEq
  have hLoBelow : ∀ m ∈ operandSlots rLo.val.2, m < rHi.mid.nextSlot := fun m hm => by
    cases hOp : rLo.val.2 with
    | imm _ => simp [hOp, operandSlots] at hm
    | slot j =>
      simp only [hOp, operandSlots, List.mem_singleton] at hm
      exact pref.below m (.inl (by rw [hOp, hm]))
  have hHiBelow : ∀ m ∈ operandSlots rHi.val.2, m < rHi.mid.nextSlot := fun m hm => by
    cases hOp : rHi.val.2 with
    | imm _ => simp [hOp, operandSlots] at hm
    | slot j =>
      simp only [hOp, operandSlots, List.mem_singleton] at hm
      exact pref.below m (.inr (by rw [hOp, hm]))
  have hPreBase :
    FreshPhase ctx.run.flat ctx.low.before { rHi.mid with nextSlot := rHi.mid.nextSlot + 1 }
      (seqs [rP.val.code, rLo.val.1, rHi.val.1, .bin rHi.mid.nextSlot .add (.slot a) (.imm o)])
      { ctx.flatState with cost := ctx.flatState.cost + 1 }
      (fun fst₄ =>
        SliceBase ctx.run ctx.low.scope { rHi.mid with nextSlot := rHi.mid.nextSlot + 1 } fst₄ ex
            elem ⟨rHi.mid.nextSlot, rLo.val.2, rHi.val.2, l, h, path, home, n, 0⟩ ∧
          rLo.val.2.eval fst₄.frame = BitVec.ofNat width.bits l ∧
          rHi.val.2.eval fst₄.frame = BitVec.ofNat width.bits h) :=
    FreshPhase.seqs_append (ys := [.bin rHi.mid.nextSlot .add (.slot a) (.imm o)]) pref.phase
      fun fst₃ _ hP3 =>
      FreshPhase.of_bin (dst := rHi.mid.nextSlot) (op := .add) (lhs := .slot a) (rhs := .imm o)
        (Nat.le_refl _) (Alloc.Grows.bump rHi.mid 1)
        ⟨⟨Nat.lt_succ_self _, ⟨hHome.homeEq, hHome.tyEq, hBaseWr⟩, by
            simp [Frame.set_slots, Flat.BinOp.eval, hP3.1 a aBelow, hHome.wordEq],
            ⟨loLe, hiLt, by simpa only [Nat.zero_add] using hiLe⟩⟩,
          (operand_eval_set_ge hLoBelow (Nat.le_refl _)).trans hP3.2.1,
          (operand_eval_set_ge hHiBelow (Nat.le_refl _)).trans hP3.2.2⟩
  simpa only [Nat.zero_add] using
    slice_sim_finish before hPreBase (fun k hk => Nat.lt_succ_of_lt (pref.below k hk))
      (by simpa [pure, Except.pure, Except.ok.injEq] using checks.symm) tpOk.acOk tpOk.c3Ok
      tpOk.codeEq

/-- Slice-place arm of `slice_sim`, keeping the slice's base pointer and delegating to
`slice_sim_finish`. -/
private theorem slice_sim_slice {width : Width} {ctx : ExpSimCtx width} {ex : Bool} {p : Core.Place}
    {lo hi : Atom}
    (before : Before ctx.run ctx.low ctx.chk (.slice ex p lo hi) ctx.state ctx.flatState) :
    ∀ {rP : BindRes Resolved} {rLo rHi : BindRes (Flat.Stmt × Flat.Operand)} {path : Path}
      {l h : Nat} {exIn : Bool} {elem : Ty} {sd : HeldSliceData} {fst₁ : Flat.State width.bits}
      {tp : SliceTailParts},
      SlicePrefixOut ctx rP rLo rHi path l h fst₁ →
        Alloc.Grows ctx.low.before rHi.mid →
        rP.val.ty = .slice exIn elem →
        rP.val.loc = .pair sd.ptrSlot →
        SliceHolds width (homeIn ctx.run ctx.low.scope) ctx.flatState sd.ptrSlot exIn elem sd.array
          sd.start sd.len →
        l ≤ h →
        h ≤ sd.len →
        h < 2 ^ width.bits →
        (if ex && !exIn then
            (throw "an exclusive slice of a shared slice" : Except String Unit) >>= fun _ =>
              pure (some (.slice ex elem))
          else pure (some (.slice ex elem))) =
          .ok ctx.chk.ty →
        SliceTailOk ctx.low.scope elem rLo.val.2 rHi.val.2 ctx.low.dest sd.ptrSlot
          [rP.val.code, rLo.val.1, rHi.val.1, .skip] ctx.low.code rHi.mid ctx.low.after tp →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState
            (.value (.slice sd.array (sd.start + l) (h - l)) ctx.state.tick)
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro rP rLo rHi path l h exIn elem sd fst₁ tp pref gPre hRTy hLoc hSlice loLe hiLe hiLt hChk tpOk
  obtain ⟨shData, hSh⟩ := SliceHoldsInfo.of_holds hSlice
  obtain ⟨c', hCellLoc⟩ := CellLocInfo.of_locAt (by simp [hLoc]) pref.found.at_
  have hPlaceEq : Place.pair sd.ptrSlot = c'.place :=
    Option.some.inj (by simpa [hLoc, cellPlaceOf] using hCellLoc.placeEq)
  have fBelow : sd.ptrSlot < ctx.low.before.nextSlot :=
    (before.inv.allocated.slots sd.ptrSlot
        (List.mem_flatMap.2
          ⟨c', List.mem_of_getElem? (cellAt_index hCellLoc.cellEq).2, by
            simp [Cell.slots, ← hPlaceEq]⟩)).1
  have hNotBad : ¬(ex && !exIn) = true := by
    intro hBad
    simp [hBad, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hChk
  have chkTy : ctx.chk.ty = some (.slice ex elem) := by
    simpa [hNotBad, pure, Except.pure, Except.ok.injEq] using hChk.symm
  have hBaseWr : (!ex || shData.home.writable) = true := by
    cases hExS : ex <;> cases hExIn : exIn
    · rfl
    · rfl
    · simp [hExS, hExIn] at hNotBad
    · simpa [hExIn] using hSh.writable
  have hPreSkip :
    FreshPhase ctx.run.flat ctx.low.before rHi.mid (seqs [rP.val.code, rLo.val.1, rHi.val.1, .skip])
      { ctx.flatState with cost := ctx.flatState.cost + 1 }
      (fun fst₄ =>
        SliceBase ctx.run ctx.low.scope rHi.mid fst₄ ex elem
            ⟨sd.ptrSlot, rLo.val.2, rHi.val.2, l, h, sd.array, shData.home, shData.count,
              sd.start⟩ ∧
          rLo.val.2.eval fst₄.frame = BitVec.ofNat width.bits l ∧
          rHi.val.2.eval fst₄.frame = BitVec.ofNat width.bits h) :=
    FreshPhase.seqs_append (ys := [.skip]) pref.phase fun fst₃ fresh₃ hP3 =>
      FreshPhase.skip
        ⟨⟨Nat.lt_of_lt_of_le fBelow gPre.slots, ⟨hSh.homeEq, hSh.tyEq, hBaseWr⟩, by
            rw [fresh₃.slots sd.ptrSlot fBelow]
            exact hSh.ptrVal, ⟨loLe, hiLt, Nat.le_trans (Nat.add_le_add_left hiLe _) hSh.inside⟩⟩,
          hP3.2.1, hP3.2.2⟩
  exact slice_sim_finish before hPreSkip pref.below chkTy tpOk.acOk tpOk.c3Ok tpOk.codeEq

/-- Dispatches the array or slice body of `slice_sim` once the prefix has been evaluated. -/
private theorem slice_sim_body {width : Width} {ctx : ExpSimCtx width} {exclusive : Bool}
    {p : Core.Place} {lo hi : Atom} :
    ∀ {out : Outcome} {path : Path} {v : Val} {l h : Nat} {rP : BindRes Resolved}
      {rLo rHi : BindRes (Flat.Stmt × Flat.Operand)} {fst₁ : Flat.State width.bits},
      Before ctx.run ctx.low ctx.chk (.slice exclusive p lo hi) ctx.state ctx.flatState →
        SlicePrefixOut ctx rP rLo rHi path l h fst₁ →
        ctx.low.before.Grows rHi.mid →
        (Check.placeWritable ctx.chk.ctx p = .ok true → RootWritable ctx.run ctx.low.scope path) →
        ctx.state.get path = some v →
        h < 2 ^ width.bits →
        (match ctx.state.get path with
          | some (.agg elems) =>
            if l ≤ h ∧ h ≤ elems.length then
              some (Outcome.value (.slice path l (h - l)) ctx.state.tick)
            else none
          | some (.slice array start len) =>
            if l ≤ h ∧ h ≤ len then
              some (Outcome.value (.slice array (start + l) (h - l)) ctx.state.tick)
            else none
          | _ => none) =
          some out →
        (match rP.val.ty with
          | .arr elem _ =>
            (if exclusive = true then
              Check.expectWritable ctx.chk.ctx p "`&mut` slice" >>= fun _ =>
                pure (some (Ty.slice exclusive elem))
            else pure (some (Ty.slice exclusive elem)))
          | .slice exIn elem =>
            (if exclusive && !exIn then
              (throw "an exclusive slice of a shared slice" : Except String Unit) >>= fun _ =>
                pure (some (Ty.slice exclusive elem))
            else pure (some (Ty.slice exclusive elem)))
          | t =>
            (throw s!"a slice of a value of type {repr t}, which is not an array or slice" :
              Except String (Option Ty))) =
          .ok ctx.chk.ty →
        (do
              let (baseCode, baseSlot, elem) ←
                match rP.val.ty, rP.val.loc with
                | .arr elem _, .mem a o =>
                  do
                    let t ← freshSlot
                    pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
                | .slice _ elem, .pair f =>
                  pure (Flat.Stmt.skip, f, elem)
                | _, _ =>
                  refuse "a slice of a value that is not an array or a slice"
              let (ac, ptr) ← indexAddr (.slot baseSlot) rLo.val.2 (elem.size ctx.low.scope.width)
              let len ← freshSlot
              let pair ← freshSlot
              let _ ← freshSlot
              let c3 ← copy ctx.low.scope.width (.slice false elem) (.pair pair) ctx.low.dest
              pure
                  (seqs
                    [.tick 1, rP.val.code, rLo.val.1, rHi.val.1, baseCode, ac,
                      .bin len .sub rHi.val.2 rLo.val.2, .mov pair (.slot ptr),
                      .mov (pair + 1) (.slot len), c3]))
            rHi.mid =
          .ok (ctx.low.code, ctx.low.after) →
        ∃ fuel,
          Finish ctx.run ctx.low.scope ctx.low.before ctx.chk.ty ctx.low.dest ctx.flatState out
            (Flat.exec ctx.run.flat fuel ctx.low.code ctx.flatState) := by
  intro out path v l h rP rLo rHi fst₁ before pref growsAll hWr hv' hiLt eval hT rest
  obtain ⟨c, hHeld⟩ :=
    locAt_holds (c := ⟨ctx.run, ctx.low.scope, ctx.low.before, ctx.state, ctx.flatState⟩) before.inv
      pref.found.at_ hv'
  simp only [hv'] at eval
  cases hCTy : c.ty with
  | arr elem n =>
    have hRTy : rP.val.ty = .arr elem n := hHeld.tyEq.symm.trans hCTy
    rw [hRTy] at rest hT
    cases hLoc : rP.val.loc with
    | mem a o =>
      rw [hLoc] at rest
      simp only [pure_bind] at rest
      obtain ⟨elems, hValEq, hLen⟩ := holds_arr hCTy hHeld.holds
      simp only [hValEq] at eval
      split at eval
      · rename_i hBnds
        rw [← Option.some.inj eval]
        have hAfterBase := freshSlot_bind_ok rest
        obtain ⟨tp, tpOk⟩ :=
          slice_tail_unpack (pre :=
            [rP.val.code, rLo.val.1, rHi.val.1, .bin rHi.mid.nextSlot .add (.slot a) (.imm o)])
            hAfterBase
        exact slice_sim_arr before pref hRTy hLoc hWr hBnds.1 (by omega) hiLt hT tpOk
      · cases eval
    | none
    | slot _
    | pair _ => simp only [hLoc, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
  | slice exIn
    elem =>
    have hRTy : rP.val.ty = .slice exIn elem := hHeld.tyEq.symm.trans hCTy
    rw [hRTy] at rest hT
    cases hLoc : rP.val.loc with
    | pair f =>
      rw [hLoc] at rest
      simp only [pure_bind] at rest
      obtain ⟨sd, hSlice⟩ := holds_slice hCTy hHeld.holds
      cases Loc.pair.inj (hLoc.symm.trans (hHeld.pairLoc sd.ptrSlot hSlice.placeEq))
      simp only [hSlice.valEq] at eval
      split at eval
      · rename_i hBnds
        rw [← Option.some.inj eval]
        obtain ⟨tp, tpOk⟩ :=
          slice_tail_unpack (pre := [rP.val.code, rLo.val.1, rHi.val.1, .skip]) rest
        exact
          slice_sim_slice before pref growsAll hRTy hLoc hSlice.holds hBnds.1 hBnds.2 hiLt hT tpOk
      · cases eval
    | none
    | slot _
    | mem _ _ => simp only [hLoc, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
  | _ =>
    rw [hHeld.tyEq.symm, hCTy] at rest
    simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- A slice of an array or slice place puts the address of its first element and its length in
the destination: the address of the array's or the slice's first element, then
`sliceTail_stored`. -/
public theorem slice_sim (width : Width) (exclusive : Bool) (p : Core.Place) (lo hi : Atom) :
    ExpSim width (.slice exclusive p lo hi) := by
  intro run low chk st fst out before eval
  obtain ⟨rP, stepP⟩ :=
    BindStep.of_bind (by simpa only [lowerExp_slice, lowerSlice] using before.lowered)
  obtain ⟨rLo, stepLo⟩ := BindStep.of_bind stepP.next
  obtain ⟨rHi, stepHi⟩ := BindStep.of_bind stepLo.next
  obtain ⟨_, _, hT1⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨_, _, hT2⟩ := simExBind_ok hT1
  obtain ⟨t, typedP, hT⟩ := simExBind_ok hT2
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp only [reduceCtorEq] at eval
  rename_i path l h hres hl hh
  rw [before.inv.runOk.coreWidth] at hl hh
  have hFound := before.placeFound stepP.first typedP hres
  rw [← hFound.ty] at typedP hT
  obtain ⟨fst₁, pref⟩ :=
    slice_prefix_phase (ctx := ⟨run, low, chk, st, fst⟩) before stepP.first stepLo.first
      stepHi.first typedP hres hl hh
  have hiLt : h < 2 ^ width.bits := by
    simpa only [Scalar.size] using before.inv.tick.atom_lt (Atom.evalScalar_eval hh)
  cases hv' : st.get path with
  | none => simp only [hv', reduceCtorEq] at eval
  | some v =>
    exact
      slice_sim_body (ctx := ⟨run, low, chk, st, fst⟩) before pref
        ((grows_resolve stepP.first).trans
          ((grows_atomOp stepLo.first).trans (grows_atomOp stepHi.first)))
        hFound.writable hv' hiLt eval hT stepHi.next

end Millipede.Lower.Sim

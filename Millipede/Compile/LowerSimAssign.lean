module

public import Millipede.Compile.LowerSimPlace
import Millipede.Compile.LowerSimFn
import Millipede.Meta.ProofTactics

/-!
# The simulation of an assignment

`lower` runs an assignment's right side into a temporary of the place's type, then resolves the
place and copies the temporary there, so the Flat code resolves the place where Core does, after
the right side. `assign_sim` follows these parts: the right side's `ExpSim` with the temporary as
a fresh destination, `resolvePlace_found` in the state after it, `copy_stored`, and
`stored_finish`, which sets the place in Core as `State.set` does.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Unpack a monadic bind step in `M`. -/
private theorem assignBind_ok {α β : Type} {m : M α} {f : α → M β} {a a' : Alloc} {y : β}
    (h : (m >>= f) a = .ok (y, a')) : ∃ x a₁, m a = .ok (x, a₁) ∧ f x a₁ = .ok (y, a') :=
  M.bind_ok.1 h

/-- Unpack a `Check`/`Borrow` `Except` bind step. -/
private theorem assignExBind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {y : β}
    (h : (m >>= f) = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok x =>
    simp only [hm, bind, Except.bind] at h
    exact ⟨x, rfl, h⟩

/-- Type-checking consequences for an assignment expression. This is proof-only evidence. -/
public structure TypedAssign (ctx : Check.Ctx) (p : Core.Place) (rhs : Exp) (ty : Option Ty)
    (placeTy : Ty) (rhsTy : Option Ty) : Prop where
  /-- place has type `placeTy` -/
  place : Check.placeTy ctx p = .ok placeTy
  /-- place type holds no reference -/
  noRef : Lower.Ty.holdsRef placeTy = false
  /-- right-hand side has type `rhsTy` -/
  rhs : Check.typeOf ctx rhs = .ok rhsTy
  /-- diverging right-hand side makes the assignment diverge -/
  noneImp : rhsTy = none → ty = none
  /-- normally typed right-hand side matches `placeTy` and yields `Unit` -/
  someImp : ∀ r, rhsTy = some r → r = placeTy ∧ ty = some .unit

/-- How the checker saw an assignment: its place may be written and has a type that holds no
reference, its right side has that type or never finishes normally, and the assignment's value
is `()`. -/
public theorem typed_assign {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    Check.placeWritable ctx p = .ok true ∧ ∃ t tyR, TypedAssign ctx p rhs ty t tyR := by
  simp only [Check.typeOf] at h
  obtain ⟨u, hWr⟩ := assignExBind_ok h
  obtain ⟨t, hPt⟩ := assignExBind_ok hWr.2
  refine ⟨expectWritable_ok hWr.1, t, ?_⟩
  have rest := hPt.2
  cases hr : Lower.Ty.holdsRef t <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at rest
  · by_cases ha : Check.assignsOutside 0 rhs
    · simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨tyR, hTyR⟩ := assignExBind_ok rest
    have rest' := hTyR.2
    cases tyR with
    | none =>
      cases rest'
      exact ⟨none, hPt.1, hr, hTyR.1, fun _ => rfl, nofun⟩
    | some r =>
      by_cases eq : r = t
      · subst eq
        simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest'
        exact
          ⟨some _, hPt.1, hr, hTyR.1, nofun, fun _ hEq => by
            cases hEq
            exact ⟨rfl, rest'.symm⟩⟩
      · simp [eq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest'
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-! ## Places as destinations -/

/-- Context for weakening `Keeps` across a writable ref-free place destination. This is data. -/
private structure PlaceKeepsCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Core state before the store -/
  st : State
  /-- Flat state before the store -/
  fstBefore : Flat.State width.bits
  /-- Flat state after the store -/
  fstAfter : Flat.State width.bits
  /-- stored value type -/
  ty : Ty
  /-- destination representing the place -/
  dest : Dest
  /-- Core path of the place -/
  path : Path

/-- Query for unpacking `PlaceDest.home` on a slot or pair destination. This is data. -/
private structure PlaceCellQuery (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Flat state before storing -/
  fst : Flat.State width.bits
  /-- place type -/
  ty : Ty
  /-- Core path of the place -/
  path : Path
  /-- head slot index -/
  slot : Nat

/-- View of a slot or pair cell from `PlaceDest.home`. This is proof-only evidence. -/
private structure PlaceCellView {width : Width} (q : PlaceCellQuery width) (cell : Cell) :
    Prop where
  /-- root cell lookup -/
  cellAt : cellAt (cellsOf q.run q.scope) q.path.root = some cell
  /-- head slot equals `q.slot` -/
  headSlot : cell.slots.head? = some q.slot
  /-- cell type equals `q.ty` -/
  cellTy : cell.ty = q.ty
  /-- cell is writable -/
  writable : cell.writable = true

/-- Unpack `PlaceDest.home` for a `.slot q.slot` destination. -/
private theorem placeDest_slot_view {width : Width} {q : PlaceCellQuery width}
    (ok : PlaceDest q.run q.scope q.alloc q.fst q.ty (.slot q.slot) q.path) :
    ∃ cell, PlaceCellView q cell := by
  obtain ⟨_, cell, hCell⟩ := ok.home
  revert hCell
  simp only [and_imp]
  intro hc head cty w
  exact ⟨cell, hc, head, cty, w⟩

/-- Unpack `PlaceDest.home` for a `.pair q.slot` destination. -/
private theorem placeDest_pair_view {width : Width} {q : PlaceCellQuery width}
    (ok : PlaceDest q.run q.scope q.alloc q.fst q.ty (.pair q.slot) q.path) :
    ∃ cell, PlaceCellView q cell := by
  obtain ⟨_, cell, hCell⟩ := ok.home
  revert hCell
  simp only [and_imp]
  intro hc head cty w
  exact ⟨cell, hc, head, cty, w⟩

/-- Membership witness for a slot belonging to a writable cell of type `c.ty`. This is proof-only
evidence. -/
private structure PairCellHit {width : Width} (c : PlaceKeepsCtx width) (n : Nat) (cell : Cell) :
    Prop where
  /-- cell belongs to the scope -/
  inScope : cell ∈ cellsOf c.run c.scope
  /-- `n` belongs to the cell's slots -/
  inCell : n ∈ cell.slots
  /-- cell type equals `c.ty` -/
  cellTy : cell.ty = c.ty
  /-- cell is writable -/
  writable : cell.writable = true

/-- A `.pair` destination of a writable ref-free place belongs to a `.pair` cell whose slots
contain both pair slots. -/
private theorem placeDest_pair_inCell {width : Width} {c : PlaceKeepsCtx width} {m n : Nat}
    (inv : Inv c.run c.scope c.alloc c.st c.fstBefore)
    (ok : PlaceDest c.run c.scope c.alloc c.fstBefore c.ty (.pair m) c.path)
    (hn : n ∈ destWrites (.pair m)) : ∃ cell, PairCellHit c n cell := by
  have noRef := ok.noRef
  have fits := ok.fits
  obtain ⟨cell, pv⟩ :=
    placeDest_pair_view (q := ⟨c.run, c.scope, c.alloc, c.fstBefore, c.ty, c.path, m⟩) ok
  have hcMem := List.mem_of_getElem? (cellAt_index pv.cellAt).2
  have ⟨ltRoot, idx⟩ := cellAt_index pv.cellAt
  dsimp only at ltRoot
  have hbd : (cellsOf c.run c.scope).length - 1 - c.path.root < c.st.cells.length := by
    have := inv.cells.1
    omega
  have hholds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
  have hwide : Lower.Ty.isWide width cell.ty = true := by
    rw [pv.cellTy]
    cases hty : c.ty <;> simp [hty, destFits, Lower.Ty.holdsRef, Lower.Ty.isWide] at fits noRef ⊢
    exact fits
  have isPair : ∃ p, cell.place = .pair p := by
    have head := pv.headSlot
    rcases cell with ⟨cty', cp, _⟩
    dsimp only at hwide head
    cases cp with
    | pair p => exact ⟨p, rfl⟩
    | slot p =>
      cases cty' with
      | scalar s =>
        simp only [Lower.Ty.isWide, decide_eq_true_eq] at hwide
        simp only [Holds] at hholds
        have hadm := hholds.1
        obtain ⟨_, hword, -⟩ := hholds.2
        cases hval : c.st.cells[(cellsOf c.run c.scope).length - 1 - c.path.root]'hbd <;>
          simp [hval, Ty.admits, wordOf] at hadm hword
        obtain ⟨rfl, -⟩ := hadm
        omega
      | _ => simp [Lower.Ty.isWide] at hwide
    | mem _
    | none => simp only [Cell.slots, List.head?_nil, reduceCtorEq] at head
  obtain ⟨p, hp⟩ := isPair
  have head := pv.headSlot
  simp only [hp, Cell.slots, List.head?_cons, Option.some.injEq] at head
  subst head
  simp only [destWrites, List.mem_cons, List.not_mem_nil] at hn
  refine ⟨cell, hcMem, ?_, pv.cellTy, pv.writable⟩
  rcases hn with rfl | rfl | hfalse
  · simp [Cell.slots, hp]
  · simp [Cell.slots, hp]
  · exact hfalse.elim

/-- Enclosing cell index, type, and base address returned by `homeIn_within`. This is data. -/
private structure HomeWithinData where
  /-- cell index in the scope -/
  idx : Nat
  /-- enclosing cell type -/
  cellTy : Ty
  /-- base address of the enclosing cell -/
  base : Nat

/-- View of a `homeIn_within` witness. This is proof-only evidence. -/
private structure HomeWithinView {width : Width} (run : Run width) (scope : Scope) (home : PathHome)
    (d : HomeWithinData) : Prop where
  /-- enclosing memory cell in the scope -/
  cellAt : (cellsOf run scope)[d.idx]? = some ⟨d.cellTy, .mem d.base, home.writable⟩
  /-- `home.addr` is at or after `d.base` -/
  lo : d.base ≤ home.addr
  /-- `home` ends within `d.base + d.cellTy.size width` -/
  hi : home.addr + home.ty.size width ≤ d.base + d.cellTy.size width

/-- Unpack `homeIn_cell` and `selAddr_within` into `HomeWithinView`. -/
private theorem homeIn_within_view {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ d : HomeWithinData, HomeWithinView run scope home d := by
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  obtain ⟨lo, hi⟩ := selAddr_within width path.sel ty₀ base home.addr home.ty cellAndSel.2
  exact ⟨⟨_, ty₀, base⟩, (cellAt_index cellAndSel.1).2, lo, hi⟩

/-- What storing at a place's home leaves alone is what every term leaves alone: the place is in
a cell that may be written and holds no reference. -/
private theorem Keeps.ofPlace {width : Width} {c : PlaceKeepsCtx width}
    (inv : Inv c.run c.scope c.alloc c.st c.fstBefore)
    (h : Keeps c.run c.scope c.alloc (some c.ty) c.dest c.fstBefore c.fstAfter)
    (ok : PlaceDest c.run c.scope c.alloc c.fstBefore c.ty c.dest c.path) :
    Keeps c.run c.scope c.alloc none .none c.fstBefore c.fstAfter
    where
  slots n lt cells _ :=
    h.slots n lt cells fun hn => by
      have noRef := ok.noRef
      cases hd : c.dest with
      | none
      | mem _ _ => simp [hd, destWrites] at hn
      | wide _ _ =>
        rw [hd] at ok
        exact ok.home.elim
      | slot m =>
        rw [hd] at ok hn
        simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false] at hn
        subst hn
        obtain ⟨cell, pv⟩ :=
          placeDest_slot_view (q := ⟨c.run, c.scope, c.alloc, c.fstBefore, c.ty, c.path, n⟩) ok
        have head := pv.headSlot
        have inC : n ∈ cell.slots := by
          cases hp : cell.place <;>
            simp only [hp, Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
              Option.some.injEq] at head
          all_goals
            subst head
            simp [Cell.slots, hp]
        rcases cells cell (List.mem_of_getElem? (cellAt_index pv.cellAt).2) inC with r | r
        · cases hty : c.ty <;> simp [hty, Cell.isRef, pv.cellTy, Lower.Ty.holdsRef] at r noRef
        · rw [pv.writable] at r
          cases r
      | pair m =>
        rw [hd] at ok hn
        obtain ⟨cell, hit⟩ := placeDest_pair_inCell inv ok hn
        rcases cells cell hit.inScope hit.inCell with r | r
        · cases hty : c.ty <;> simp [hty, Cell.isRef, hit.cellTy, Lower.Ty.holdsRef] at r noRef
        · rw [hit.writable] at r
          cases r
  bytes a lo hi cells _ :=
    h.bytes a lo hi cells fun t cell ht hc s hs => by
      simp only [Option.some.injEq] at ht
      subst ht
      cases hd : c.dest <;> rw [hd] at hc ok <;>
        simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;>
        subst hc <;>
        simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
      have hHome := ok.home.1
      obtain ⟨addr, home, at_⟩ := hHome
      subst hs
      rcases Nat.eq_zero_or_pos (c.ty.size width) with zero | pos
      · simp [Span.contains, zero]
      obtain ⟨d, wv⟩ := homeIn_within_view home
      have hOut := cells _ (List.mem_of_getElem? wv.cellAt) _ rfl
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt] at hOut ⊢
      have lo' := wv.lo
      have hi' := wv.hi
      simp only at lo' hi'
      rw [at_ pos]
      intro le
      have := hOut (by omega)
      omega

/-- Context for converting a resolved `LocAt` into a `PlaceDest`. This is data. -/
private structure PlaceDestCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- place type -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- resolved Flat location -/
  loc : Loc

/-- Proof obligations for `LocAt.placeDest`. This is proof-only evidence. -/
private structure PlaceDestReady {width : Width} (c : PlaceDestCtx width) : Prop where
  /-- state invariant holds -/
  inv : Inv c.run c.scope c.alloc c.st c.fst
  /-- resolved location matches `c.path` -/
  at_ : LocAt c.run c.scope c.fst c.ty c.path c.loc
  /-- location slots are allocated and not hidden -/
  below : ∀ n ∈ locSlots c.loc, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope
  /-- root cell is writable -/
  writable : RootWritable c.run c.scope c.path
  /-- type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false

/-- View of a resolved memory location from `LocAt`. This is proof-only evidence. -/
private structure MemLocAtView {width : Width} (c : PlaceDestCtx width) (a o : Nat)
    (home : PathHome) : Prop where
  /-- path home in memory -/
  homeEq : homeIn c.run c.scope c.path = some home
  /-- home type equals `c.ty` -/
  tyEq : home.ty = c.ty
  /-- base slot plus offset equals `home.addr` when size is positive -/
  addrEq : 0 < c.ty.size width → (c.fst.frame.slots a).toNat + o = home.addr
  /-- any scope cell holding `a` is a reference -/
  refs : ∀ cell ∈ cellsOf c.run c.scope, a ∈ cell.slots → cell.isRef = true

/-- Unpack `LocAt` for a `.mem a o` location. -/
private theorem locAt_mem_view {width : Width} {c : PlaceDestCtx width} {a o : Nat}
    (at_ : LocAt c.run c.scope c.fst c.ty c.path (.mem a o)) : ∃ home, MemLocAtView c a o home := by
  obtain ⟨home, hLoc⟩ := at_
  revert hLoc
  simp only [and_imp]
  intro hh hTy addr _ refs
  exact ⟨home, hh, hTy, addr, refs⟩

/-- View of a resolved non-memory location from `LocAt`. This is proof-only evidence. -/
private structure NonMemLocView {width : Width} (c : PlaceDestCtx width) (loc : Loc) (cell : Cell) :
    Prop where
  /-- path has empty selector list -/
  selEmpty : c.path.sel = []
  /-- root cell lookup -/
  cellAt : cellAt (cellsOf c.run c.scope) c.path.root = some cell
  /-- location matches the cell's place -/
  placeEq : cellPlaceOf loc = some cell.place
  /-- cell type equals `c.ty` -/
  cellTy : cell.ty = c.ty

/-- Unpack `LocAt` for a non-memory location into `NonMemLocView`. -/
private theorem locAt_nonMem_view {width : Width} {c : PlaceDestCtx width} {loc : Loc}
    (notMem : ∀ a o, loc ≠ .mem a o) (at_ : LocAt c.run c.scope c.fst c.ty c.path loc) :
    ∃ cell, NonMemLocView c loc cell := by
  cases loc with
  | mem a o => exact absurd rfl (notMem a o)
  | none
  | slot _
  | pair _ =>
    obtain ⟨sel, cell, hLoc⟩ := at_
    revert hLoc
    simp only [and_imp]
    intro hc place cty
    exact ⟨cell, sel, hc, place, cty⟩

/-- Extract the small-scalar bound from a word-held scalar witness. -/
private theorem word_scalar_le {width : Width} {s : Core.Scalar} {v : Nat} {P : Nat → Prop}
    (h : ∃ w, (s.bytes width ≤ width.bytes ∧ s.word width v = w) ∧ P w) :
    s.bytes width ≤ width.bytes :=
  let ⟨_, hLe, _⟩ := h
  hLe.1

/-- The destination of a resolved ref-free location satisfies `destFits`. -/
private theorem placeDest_fits {width : Width} {c : PlaceDestCtx width} (ready : PlaceDestReady c) :
    destFits width c.ty c.loc.dest = true := by
  have noRef := ready.noRef
  cases hLoc : c.loc with
  | mem _ _ => cases hty : c.ty <;> simp [hty, Loc.dest, destFits, Lower.Ty.holdsRef] at noRef ⊢
  | none => rfl
  | slot _
  | pair _ =>
    have at_ := ready.at_
    rw [hLoc] at at_
    obtain ⟨cell, nv⟩ := locAt_nonMem_view (by simp) at_
    obtain ⟨lt, idx⟩ := cellAt_index nv.cellAt
    have hbd : (cellsOf c.run c.scope).length - 1 - c.path.root < c.st.cells.length := by
      have := ready.inv.cells.1
      omega
    have holds := ready.inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
    have place := nv.placeEq
    have cty := nv.cellTy
    simp only [cellPlaceOf, Option.some.injEq] at place
    simp only [Holds, ← place] at holds
    rcases cell with ⟨cty', _, _⟩
    dsimp only at cty holds
    generalize hty : c.ty = ty at cty noRef ⊢
    subst cty
    generalize c.st.cells[(cellsOf c.run c.scope).length - 1 - c.path.root]'hbd = val at holds
    cases cty' <;> cases val <;>
      simp [wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef,
        Lower.Ty.isWide] at holds noRef ⊢
    all_goals
      simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
      obtain ⟨rfl, _⟩ := holds.1
      first
      | exact holds.2.1
      | exact word_scalar_le holds.2

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
private theorem LocAt.placeDest {width : Width} {c : PlaceDestCtx width}
    (ready : PlaceDestReady c) : PlaceDest c.run c.scope c.alloc c.fst c.ty c.loc.dest c.path := by
  have hFits := placeDest_fits ready
  have hBelow : ∀ n ∈ destSlots c.loc.dest, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope :=
    fun n hn =>
    ready.below n
      (by
        cases hLoc : c.loc <;>
          ( rw [hLoc] at hn
            simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil, List.mem_cons] at hn ⊢
            try exact hn))
  have hAt := ready.at_
  obtain ⟨cell, hc, cw⟩ := ready.writable
  cases hLoc : c.loc with
  | mem a o =>
    rw [hLoc] at hAt hFits hBelow
    obtain ⟨home, mv⟩ := locAt_mem_view hAt
    have fits := (ready.inv.pathValue mv.homeEq).1
    rw [mv.tyEq] at fits
    refine ⟨hBelow, hFits, ?_, ready.noRef, fun a' o' hd pos => ?_⟩
    · refine
        ⟨⟨home.addr, by
            rw [mv.homeEq, (RootWritable.home ⟨cell, hc, cw⟩ mv.homeEq : home.writable = true).symm,
              ← mv.tyEq],
            fun pos => by
            rw [effectiveAddr_of_fits pos (by simpa [mv.addrEq pos] using fits), mv.addrEq pos]⟩,
          mv.refs⟩
    · simp only [Loc.dest, Dest.mem.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      rw [mv.addrEq pos]
      omega
  | _ =>
    rw [hLoc] at hAt hFits hBelow
    obtain ⟨cell', nv⟩ := locAt_nonMem_view (by simp) hAt
    have hc' := nv.cellAt
    have place := nv.placeEq
    rw [hc, Option.some.injEq] at hc'
    subst hc'
    simp only [cellPlaceOf, Option.some.injEq] at place
    refine ⟨hBelow, hFits, ?_, ready.noRef, fun a o hd _ => by simp [Loc.dest] at hd⟩
    simp [Loc.dest, nv.selEmpty, hc, Cell.slots, ← place, nv.cellTy, cw]

/-- Setting a value at a path keeps the steps. -/
private theorem State.set_steps {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.steps = st.steps := by
  unfold State.set at h
  split at h <;> (try split at h) <;> cases h
  rfl

/-! ## Unpacking and simulating assignments -/

/-- Unpacked components of a lowered assignment expression. This is data. -/
private structure AssignLowered where
  /-- pre-resolution used to determine the place type -/
  res0 : Resolved
  /-- allocator after pre-resolution -/
  a1 : Alloc
  /-- temporary address setup statement -/
  tc : Flat.Stmt
  /-- temporary destination -/
  td : Dest
  /-- temporary source -/
  ts : Src
  /-- allocator after `tempFor` -/
  a2 : Alloc
  /-- lowered right-hand side statement -/
  rhsCode : Flat.Stmt
  /-- allocator after the right-hand side -/
  a3 : Alloc
  /-- post-right-hand-side place resolution -/
  res : Resolved
  /-- allocator after post-resolution -/
  a4 : Alloc
  /-- copy statement from temporary to place -/
  copyCode : Flat.Stmt

/-- Proof obligations linking `AssignLowered` to `lowerExp`. This is proof-only evidence. -/
private structure AssignLoweredOk (low : Lowered) (p : Core.Place) (rhs : Exp) (l : AssignLowered) :
    Prop where
  /-- pre-resolution succeeds -/
  r0Ok : resolvePlace low.scope p low.before = .ok (l.res0, l.a1)
  /-- `tempFor` allocates the temporary -/
  tempOk : tempFor low.scope.width l.res0.ty l.a1 = .ok ((l.tc, l.td, l.ts), l.a2)
  /-- right-hand side lowers into `l.td` -/
  rhsOk : lowerExp low.scope rhs l.td l.a2 = .ok (l.rhsCode, l.a3)
  /-- post-right-hand-side place resolution succeeds -/
  rOk : resolvePlace low.scope p l.a3 = .ok (l.res, l.a4)
  /-- copy from temporary to place lowers -/
  ccOk : copy low.scope.width l.res.ty l.ts l.res.loc.dest l.a4 = .ok (l.copyCode, low.after)
  /-- enclosing code sequences tick, temp setup, rhs, place resolution, and copy -/
  codeEq : low.code = seqs [.tick 1, l.tc, l.rhsCode, l.res.code, l.copyCode]

/-- Unpack `lowerExp` on `.assign p rhs` into `AssignLowered`. -/
private theorem lowered_assign {low : Lowered} {p : Core.Place} {rhs : Exp}
    (h : lowerExp low.scope (.assign p rhs) low.dest low.before = .ok (low.code, low.after)) :
    ∃ l : AssignLowered, AssignLoweredOk low p rhs l := by
  rw [lowerExp_assign] at h
  obtain ⟨r0, a1, h1⟩ := assignBind_ok h
  obtain ⟨tmp, a2, h2⟩ := assignBind_ok h1.2
  obtain ⟨rhsCode, a3, h3⟩ := assignBind_ok h2.2
  obtain ⟨r, a4, h4⟩ := assignBind_ok h3.2
  obtain ⟨cc, a5, h5⟩ := assignBind_ok h4.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 h5.2
  exact
    ⟨⟨r0, a1, tmp.1, tmp.2.1, tmp.2.2, a2, rhsCode, a3, r, a4, cc⟩, h1.1, h2.1, h3.1, h4.1, h5.1,
      codeEq.symm⟩

/-- Context for proving pair-apartness when copying a temporary into a ref-free place. This is
data. -/
private structure CopyPairApartCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator before the assignment -/
  before : Alloc
  /-- allocator before `tempFor` -/
  a1 : Alloc
  /-- allocator after `tempFor` -/
  a2 : Alloc
  /-- allocator after place resolution -/
  a4 : Alloc
  /-- Flat state after place resolution -/
  fstP : Flat.State width.bits
  /-- assigned type -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- temporary destination -/
  td : Dest
  /-- place destination -/
  dl : Dest
  /-- temporary source -/
  ts : Src
  /-- temporary address setup statement -/
  tc : Flat.Stmt

/-- Proof obligations for `assign_copy_pairApart`. This is proof-only evidence. -/
private structure CopyPairApartReady {width : Width} (c : CopyPairApartCtx width) : Prop where
  /-- initial allocator invariant -/
  allocBefore : Allocated c.run c.scope c.before
  /-- allocator grew from `c.before` to `c.a1` -/
  g1 : Alloc.Grows c.before c.a1
  /-- assigned type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false
  /-- `tempFor` allocated the temporary -/
  tempOk : tempFor c.scope.width c.ty c.a1 = .ok ((c.tc, c.td, c.ts), c.a2)
  /-- temporary source corresponds to destination -/
  srcIs : TempSrc c.scope.width c.ty c.td c.ts
  /-- scope width equals `width` -/
  scopeW : c.scope.width = width
  /-- destination stands for `c.path` -/
  destP : PlaceDest c.run c.scope c.a4 c.fstP c.ty c.dl c.path

/-- A ref-free temporary is never a `.pair` source. -/
private theorem assign_copy_no_pair_src {width : Width} {c : CopyPairApartCtx width}
    (ok : CopyPairApartReady c) {f : Nat} (hs : c.ts = .pair f) : False := by
  have srcIs := ok.srcIs
  have tempOk := ok.tempOk
  have noRef := ok.noRef
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, hD, hS⟩ | ⟨_, _, _, hS⟩ | ⟨_, _, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  cases hty : c.ty with
  | unit =>
    simp only [hty, tempFor, M.pure_ok] at tempOk
    cases (Prod.mk.inj (Prod.mk.inj tempOk.1).2).2
  | scalar s =>
    simp only [hty, tempFor] at tempOk
    split at tempOk
    · obtain ⟨_, _, h1⟩ := assignBind_ok tempOk
      obtain ⟨_, _, h2⟩ := assignBind_ok h1.2
      obtain ⟨hT, -⟩ := M.pure_ok.1 h2.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
    · obtain ⟨_, _, h1⟩ := assignBind_ok tempOk
      obtain ⟨hT, -⟩ := M.pure_ok.1 h1.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
  | ref _ _
  | slice _ _ => simp [hty, Lower.Ty.holdsRef] at noRef
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [hty, tempFor] at tempOk
    obtain ⟨_, _, h1⟩ := assignBind_ok tempOk
    obtain ⟨_, _, h2⟩ := assignBind_ok h1.2
    obtain ⟨hT, -⟩ := M.pure_ok.1 h2.2
    cases (Prod.mk.inj (Prod.mk.inj hT).2).2

/-- Operands and destination slot for proving wide-temporary apartness. This is data. -/
private structure WidePairTarget where
  /-- low 32-bit operand of the wide source -/
  lo : Flat.Operand
  /-- high 32-bit operand of the wide source -/
  hi : Flat.Operand
  /-- base slot of the pair destination -/
  pairSlot : Nat

/-- Wide temporary high slot cannot collide with a `.pair` destination's base slot. -/
private theorem assign_copy_wide_apart {width : Width} {c : CopyPairApartCtx width}
    {t : WidePairTarget} (ok : CopyPairApartReady c) (hs : c.ts = .wide t.lo t.hi)
    (hd : c.dl = .pair t.pairSlot) : t.hi ≠ .slot t.pairSlot := by
  rcases t with ⟨lo, hi, g⟩
  dsimp only at hs hd ⊢
  have srcIs := ok.srcIs
  have tempOk := ok.tempOk
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, hS⟩ | ⟨n, wide, hD, hS⟩ | ⟨_, _, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  cases hty : c.ty <;> simp [hty, Lower.Ty.isWide] at wide
  rename_i s
  have hlt : c.scope.width.bytes < s.bytes c.scope.width := wide
  simp only [hty, tempFor, hlt, ↓reduceIte] at tempOk
  obtain ⟨lo', a1', h1⟩ := assignBind_ok tempOk
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨hi', a2', h2⟩ := assignBind_ok h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
  have hTs := (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  cases hTs
  have destP := ok.destP
  rw [hd] at destP
  obtain ⟨cell, pv⟩ :=
    placeDest_pair_view (q := ⟨c.run, c.scope, c.a4, c.fstP, c.ty, c.path, g⟩) destP
  have head := pv.headSlot
  have gInC : g ∈ cell.slots := by
    rcases cell with ⟨_, cp, _⟩
    cases cp <;>
      simp only [Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
        Option.some.injEq] at head
    all_goals
      subst head
      simp [Cell.slots]
  have hgLt : g < c.before.nextSlot :=
    (ok.allocBefore.slots g
        (List.mem_flatMap.2 ⟨cell, List.mem_of_getElem? (cellAt_index pv.cellAt).2, gInC⟩)).1
  have := ok.g1.slots
  intro heq
  cases heq
  omega

/-- Pair-apartness obligations for copying a temporary into a ref-free place destination. -/
private theorem assign_copy_pairApart {width : Width} {c : CopyPairApartCtx width}
    (ok : CopyPairApartReady c) :
    (∀ f g, c.ts = .pair f → c.dl = .pair g → g ≠ f + 1) ∧
      (∀ lo hi g, c.ts = .wide lo hi → c.dl = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.ts = .mem a o → c.dl = .pair g → a ≠ g) := by
  refine
    ⟨fun f _ hs _ => (assign_copy_no_pair_src ok hs).elim, fun lo hi g hs hd =>
      assign_copy_wide_apart (t := ⟨lo, hi, g⟩) ok hs hd, fun a o g hs hd => ?_⟩
  have srcIs := ok.srcIs
  have tempOk := ok.tempOk
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, _, hS⟩ | ⟨t, hD, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  have fits := ok.destP.fits
  rw [hd] at fits
  cases hty : c.ty with
  | scalar s =>
    simp only [hty, destFits, Lower.Ty.isWide, decide_eq_true_eq] at fits
    have hlt : c.scope.width.bytes < s.bytes c.scope.width := by
      rw [ok.scopeW]
      exact fits
    simp only [hty, tempFor, hlt, ↓reduceIte] at tempOk
    obtain ⟨_, a1', h1⟩ := assignBind_ok tempOk
    obtain ⟨_, a2', h2⟩ := assignBind_ok h1.2
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
    cases (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  | _ =>
    have noRef := ok.noRef
    simp [hty, destFits, Lower.Ty.isWide, Lower.Ty.holdsRef] at fits noRef

/-- Context for finishing an assignment once its right-hand side finishes normally. This is data. -/
private structure AssignAfterRhsCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered enclosing assignment -/
  low : Lowered
  /-- checked enclosing assignment -/
  chk : Checked
  /-- Core state before the assignment -/
  st : State
  /-- Core state after the right-hand side -/
  stRhs : State
  /-- Core state after writing the place -/
  stOut : State
  /-- Flat state before the assignment -/
  fst : Flat.State width.bits
  /-- Flat state after temporary address setup -/
  fstHome : Flat.State width.bits
  /-- Flat state after the right-hand side -/
  fstRhs : Flat.State width.bits
  /-- assigned place -/
  place : Core.Place
  /-- resolved Core path -/
  path : Path
  /-- right-hand side expression -/
  rhs : Exp
  /-- place type -/
  ty : Ty
  /-- checked type of the right-hand side -/
  tyRhs : Option Ty
  /-- value computed by the right-hand side -/
  val : Val
  /-- unpacked assignment lowering -/
  lowParts : AssignLowered
  /-- temporary home -/
  home : Home

/-- Proof obligations for `assign_sim_after_rhs`. This is proof-only evidence. -/
private structure AssignAfterRhsReady {width : Width} (c : AssignAfterRhsCtx width) : Prop where
  /-- pre-state invariant for the assignment -/
  before : Before c.run c.low c.chk (.assign c.place c.rhs) c.st c.fst
  /-- unpacked lowering evidence -/
  lOk : AssignLoweredOk c.low c.place c.rhs c.lowParts
  /-- place is writable -/
  wr : Check.placeWritable c.chk.ctx c.place = .ok true
  /-- place has type `c.ty` -/
  typedP : Check.placeTy c.chk.ctx c.place = .ok c.ty
  /-- place type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false
  /-- assignment checked type is `some .unit` -/
  chkUnit : c.chk.ty = some .unit
  /-- pre-resolution type equals `c.ty` -/
  r0Ty : c.lowParts.res0.ty = c.ty
  /-- temporary home shape -/
  shape :
    HomeShape c.low.scope.width c.ty c.lowParts.a1 c.home c.lowParts.tc c.lowParts.td c.lowParts.a2
  /-- temporary source matches destination -/
  srcIs : TempSrc c.low.scope.width c.ty c.lowParts.td c.lowParts.ts
  /-- temporary home witness -/
  temp :
    LetHome c.run c.low.scope c.lowParts.a1 c.lowParts.a2 ⟨c.ty, c.home, true⟩ c.lowParts.td
      c.fstHome
  /-- normal-exit witness from `Before.intoHome` -/
  norm :
    IntoHomeNormal
      ⟨c.run, c.low, c.chk, c.st, c.fst, .assign c.place c.rhs, c.rhs, ⟨c.ty, c.home, true⟩,
        c.lowParts.a1, c.lowParts.a2, c.lowParts.a3, c.lowParts.tc, c.lowParts.rhsCode,
        c.lowParts.res.code, [c.lowParts.copyCode], c.lowParts.td,
        ⟨c.chk.ctx, c.tyRhs, c.chk.loans, c.chk.liveAfter ++ Borrow.placeLevels c.chk.ctx c.place⟩,
        ⟨.normal c.val, c.stRhs⟩⟩
      c.fstHome c.fstRhs c.val
  /-- place resolves to `c.path` in `c.stRhs` -/
  hres : c.place.resolve c.run.core.width c.stRhs = some c.path
  /-- setting `c.path` to `c.val` produces `c.stOut` -/
  hset : c.stRhs.set c.path c.val = some c.stOut

/-- Outcome of copying the assignment's temporary into the resolved place. This is proof-only
evidence. -/
private structure AssignCopyOut {width : Width} (c : AssignAfterRhsCtx width)
    (fstP fstC : Flat.State width.bits) (charged : Nat) : Prop where
  /-- work charged stays within `c.low.after.work` -/
  workLe : c.lowParts.a4.work + charged ≤ c.low.after.work
  /-- copy statement reaches `fstC` with `charged` added to cost -/
  reach : Reaches c.run.flat c.lowParts.copyCode fstP { fstC with cost := fstC.cost + charged }
  /-- place destination holds `c.val` in `fstC` -/
  stored :
    Stored (homeIn c.run c.low.scope) c.lowParts.a4 c.ty c.val fstP fstC c.lowParts.res.loc.dest

/-- Proof obligations for `assign_copy_temp`. This is proof-only evidence. -/
private structure AssignCopyReady {width : Width} (c : AssignAfterRhsCtx width)
    (fstP : Flat.State width.bits) : Prop where
  /-- outer post-rhs readiness -/
  ready : AssignAfterRhsReady c
  /-- resolved place type equals `c.ty` -/
  rTy : c.lowParts.res.ty = c.ty
  /-- place resolution found `fstP` -/
  found :
    PlaceFound c.run c.low.scope c.lowParts.a3 c.lowParts.a4 c.lowParts.res c.fstRhs fstP c.path
  /-- state invariant at `fstP` -/
  invP : Inv c.run c.low.scope c.lowParts.a4 c.stRhs fstP
  /-- resolved location stands for `c.path` -/
  destP : PlaceDest c.run c.low.scope c.lowParts.a4 fstP c.ty c.lowParts.res.loc.dest c.path

/-- A memory-backed temporary is disjoint from the resolved place's memory home. -/
private theorem assign_copy_memApart {width : Width} {c : AssignAfterRhsCtx width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP)
    (tempBelow : ∀ n ∈ srcSlots c.lowParts.ts, n < c.lowParts.a3.nextSlot) :
    ∀ tSlot o b q,
      c.lowParts.ts = .mem tSlot o →
        c.lowParts.res.loc.dest = .mem b q →
        (fstP.frame.slots tSlot).toNat + o + c.ty.size width ≤ (fstP.frame.slots b).toNat + q ∨
          (fstP.frame.slots b).toNat + q + c.ty.size width ≤ (fstP.frame.slots tSlot).toNat + o ∨
          (fstP.frame.slots tSlot).toNat + o = (fstP.frame.slots b).toNat + q := by
  intro tSlot o b q hs hd
  rcases ok.ready.srcIs with ⟨hTd, hTs⟩ | ⟨_, hTd, hTs⟩ | ⟨_, hTd, hTs⟩ | ⟨_, _, hTd, hTs⟩ |
    ⟨_, hTd, hTs⟩
  all_goals
    rw [hTs] at hs
    cases hs
  have dP := ok.destP
  rw [hd] at dP
  have hHome := dP.home.1
  obtain ⟨addr, home', at_⟩ := hHome
  have hTempDest : DestOk c.run c.low.scope c.lowParts.a2 c.fstHome c.ty (.mem tSlot 0) := by
    have hD := ok.ready.temp.dest
    rw [hTd] at hD
    exact hD
  have hAp := hTempDest.freshApart home' (y := addr) ⟨Nat.le_refl _, Nat.le_refl _⟩
  rw [← ok.ready.norm.kept tSlot (by simp [hTd, destReads]), ←
    ok.found.fresh.slots tSlot (tempBelow tSlot (by simp [hTs, srcSlots]))] at hAp
  rcases Nat.eq_zero_or_pos (c.ty.size width) with zero | pos
  · omega
  · rw [← at_ pos, effectiveAddr_of_fits pos (dP.room ok.invP pos).1] at hAp
    omega

/-- Copy the assignment's temporary into the resolved place via `copy_stored`. -/
private theorem assign_copy_temp {width : Width} {c : AssignAfterRhsCtx width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP) :
    ∃ fstC charged, AssignCopyOut c fstP fstC charged := by
  have ready := ok.ready
  have g1 :=
    grows_resolvePlace c.low.scope c.place c.low.before c.lowParts.res0 c.lowParts.a1 ready.lOk.r0Ok
  have tempOkT :
    tempFor c.low.scope.width c.ty c.lowParts.a1 =
      .ok ((c.lowParts.tc, c.lowParts.td, c.lowParts.ts), c.lowParts.a2) := by
    rw [← ready.r0Ty]
    exact ready.lOk.tempOk
  have g3 :=
    lowerExp_grows c.rhs c.low.scope c.lowParts.td c.lowParts.a2 c.lowParts.rhsCode c.lowParts.a3
      ready.lOk.rhsOk
  have g4 :=
    grows_resolvePlace c.low.scope c.place c.lowParts.a3 c.lowParts.res c.lowParts.a4 ready.lOk.rOk
  have g5 :=
    grows_copy c.low.scope.width c.lowParts.res.ty c.lowParts.ts c.lowParts.res.loc.dest
      c.lowParts.a4 c.lowParts.copyCode c.low.after ready.lOk.ccOk
  have ccOkW := ready.lOk.ccOk
  rw [ok.rTy, ready.before.inv.scopeWidth] at ccOkW
  obtain ⟨srcR, srcIn⟩ :=
    StoreReady.tempSrc (c :=
      ⟨c.run, c.low.scope, c.lowParts.a2, c.stRhs, c.fstRhs, c.ty, c.lowParts.td, c.lowParts.ts,
        c.val⟩)
      ⟨⟨ready.norm.inv, ready.temp.dest.reframe ready.norm.kept,
          Nat.le_trans (g3.trans (g4.trans g5)).size ready.before.fits⟩,
        by
        dsimp only
        simpa [ready.before.inv.scopeWidth] using ready.srcIs, fun h => by
        dsimp only at h ⊢
        have sh := ready.shape
        rw [h] at sh
        generalize c.home = hHome at sh
        generalize c.lowParts.tc = tc at sh
        generalize c.lowParts.a2 = a2 at sh
        cases sh with
        | none hUnit => exact ⟨hUnit, ready.norm.unitImp hUnit⟩,
        ready.norm.holds⟩
  dsimp only at srcR srcIn
  have tempBelow : ∀ n ∈ srcSlots c.lowParts.ts, n < c.lowParts.a3.nextSlot := fun n h =>
    Nat.lt_of_lt_of_le (ready.temp.dest.below n (srcIn n h)).1 g3.slots
  have hCopy :=
    copy_stored (ctx := c.run.flat)
      { grows := Nat.le_refl _, holds := srcR.fresh ok.found.fresh tempBelow
        srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) g4.slots
        destBelow := fun n h => (ok.destP.below n (destReads_slots h).1).1, fits := ok.destP.fits
        room := fun b q h pos => by
          have dP := ok.destP
          rw [h] at dP
          exact dP.room ok.invP pos
        pairApart :=
          assign_copy_pairApart (c :=
            ⟨c.run, c.low.scope, c.low.before, c.lowParts.a1, c.lowParts.a2, c.lowParts.a4, fstP,
              c.ty, c.path, c.lowParts.td, c.lowParts.res.loc.dest, c.lowParts.ts, c.lowParts.tc⟩)
            ⟨ready.before.inv.allocated, g1, ready.noRef, tempOkT, ready.srcIs,
              ready.before.inv.scopeWidth, ok.destP⟩
        memApart := assign_copy_memApart ok tempBelow } ccOkW
  obtain ⟨fstC, charged, hRes⟩ := hCopy
  exact ⟨fstC, charged, hRes.1, hRes.2.1, hRes.2.2⟩

/-- Resolve the place, copy the temporary into it, and finish an assignment with `Unit`. -/
private theorem assign_sim_after_rhs {width : Width} (c : AssignAfterRhsCtx width)
    (ready : AssignAfterRhsReady c) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst (.value .unit c.stOut)
        (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  have g1 :=
    grows_resolvePlace c.low.scope c.place c.low.before c.lowParts.res0 c.lowParts.a1 ready.lOk.r0Ok
  have g2 :=
    grows_tempFor c.low.scope.width c.ty c.lowParts.a1 (c.lowParts.tc, c.lowParts.td, c.lowParts.ts)
      c.lowParts.a2 (by simpa [ready.r0Ty] using ready.lOk.tempOk)
  have g3 :=
    lowerExp_grows c.rhs c.low.scope c.lowParts.td c.lowParts.a2 c.lowParts.rhsCode c.lowParts.a3
      ready.lOk.rhsOk
  have g4 :=
    grows_resolvePlace c.low.scope c.place c.lowParts.a3 c.lowParts.res c.lowParts.a4 ready.lOk.rOk
  have g5 :=
    grows_copy c.low.scope.width c.lowParts.res.ty c.lowParts.ts c.lowParts.res.loc.dest
      c.lowParts.a4 c.lowParts.copyCode c.low.after ready.lOk.ccOk
  have invR' := ready.norm.inv.realloc (ready.before.inv.allocated.grow (g1.trans (g2.trans g3)))
  obtain ⟨rTy, hFound, writ⟩ :=
    resolvePlace_found invR' ready.before.agrees c.place
      ⟨ready.lOk.rOk, ready.typedP, by
        simpa [ready.before.inv.scopeWidth, ready.before.inv.runOk.coreWidth] using ready.hres⟩
  obtain ⟨fstP, found⟩ := hFound
  have invP' := (found.fresh.inv invR').realloc ((found.fresh.inv invR').allocated.grow g4)
  have destP :
    PlaceDest c.run c.low.scope c.lowParts.a4 fstP c.ty c.lowParts.res.loc.dest c.path := by
    have hD :=
      LocAt.placeDest (c :=
        ⟨c.run, c.low.scope, c.lowParts.a4, c.stRhs, fstP, c.lowParts.res.ty, c.path,
          c.lowParts.res.loc⟩)
        ⟨invP', found.at_, found.below, writ ready.wr, by simpa [rTy] using ready.noRef⟩
    dsimp only at hD
    rw [rTy] at hD
    exact hD
  obtain ⟨fstC, charged, copyOut⟩ := assign_copy_temp ⟨ready, rTy, found, invP', destP⟩
  obtain ⟨st3', set, invC⟩ := stored_place invP' destP copyOut.stored ready.norm.unitImp
  rw [ready.hset, Option.some.injEq] at set
  subst set
  have keepsAll : Keeps c.run c.low.scope c.low.before none .none c.fst fstC :=
    (ready.norm.keeps.then (found.fresh.mono (g1.trans (g2.trans g3)).slots).keeps).trans
      (Keeps.ofPlace (c :=
        ⟨c.run, c.low.scope, c.lowParts.a4, c.stRhs, fstP, fstC, c.ty, c.lowParts.res.loc.dest,
          c.path⟩)
        invP' (copyOut.stored.keeps fun n h => (destP.below n (destReads_slots h).1).1) destP)
      (g1.trans (g2.trans (g3.trans g4))) (by simp [destReads])
  obtain ⟨-, fuel, ex⟩ :=
    ready.norm.cont (Reaches.seqs_cons (ss := [c.lowParts.copyCode]) found.reach copyOut.reach).ends
  refine ⟨fuel, ?_⟩
  rw [ex, ready.chkUnit]
  have invPaid :=
    (invC.realloc ready.before.inv.allocated).withCost (cost := fstC.cost + charged)
      (by
        have := copyOut.workLe
        have := g5.work
        have := ready.before.workFits
        have slack := ready.norm.slack
        simp only [copyOut.stored.cost, found.fresh.cost, State.set_steps ready.hset] at slack ⊢
        omega)
  exact
    finish_unit (c :=
      ⟨c.run, c.low.scope, c.low.before, c.stOut, c.fst, { fstC with cost := fstC.cost + charged },
        c.low.dest⟩)
      invPaid ⟨keepsAll.slots, keepsAll.bytes⟩ (ready.before.dest .unit ready.chkUnit)

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
public theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk st fst out before eval
  obtain ⟨l, lOk⟩ := lowered_assign before.lowered
  have hTyA := typed_assign before.typed
  obtain ⟨t, tyR, hTyped⟩ := hTyA.2
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp] at borrowed
  obtain ⟨_, hBorrowR⟩ := assignExBind_ok borrowed
  have g1 := grows_resolvePlace low.scope p low.before l.res0 l.a1 lOk.r0Ok
  have r0Ty := resolvePlace_ty before.agrees p lOk.r0Ok hTyped.place
  have g3 := lowerExp_grows rhs low.scope l.td l.a2 l.rhsCode l.a3 lOk.rhsOk
  have g4 := grows_resolvePlace low.scope p l.a3 l.res l.a4 lOk.rOk
  have g5 :=
    grows_copy low.scope.width l.res.ty l.ts l.res.loc.dest l.a4 l.copyCode low.after lOk.ccOk
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape (by simpa [r0Ty] using lOk.tempOk)
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some
    outR =>
    obtain ⟨fstH, hOut⟩ :=
      Before.intoHome (c :=
        ⟨run, low, chk, st, fst, .assign p rhs, rhs, ⟨t, home, true⟩, l.a1, l.a2, l.a3, l.tc,
          l.rhsCode, l.res.code, [l.copyCode], l.td,
          ⟨chk.ctx, tyR, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx p⟩, outR⟩)
        ⟨before, g1, shape, Nat.le_trans (g3.trans (g4.trans g5)).size before.fits, lOk.codeEq,
          fun t' ht => (hTyped.someImp t' ht).1, fun fstH inv dest =>
          { lowered := lOk.rhsOk, fits := Nat.le_trans (g4.trans g5).size before.fits,
            typed := hTyped.rhs, workFits := Nat.le_trans (g4.trans g5).work before.workFits,
            borrowed := ⟨_, hBorrowR.1⟩, agrees := before.agrees,
            callees := before.callees.mono (by sites_within), inv, dest,
            sound := fun visit mem =>
              before.sound visit
                (by
                  rw [Borrow.NoAlias.visits.eq_def]
                  exact List.mem_cons_of_mem _ mem) },
          simRhs, evalR⟩
    rw [evalR] at eval
    obtain ⟨signal, stR⟩ := outR
    cases signal with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval
      rw [← eval]
      exact hOut.stops (by simp)
    | normal v =>
      obtain ⟨fstR, norm⟩ := hOut.normal v rfl
      cases hres : p.resolve run.core.width stR with
      | none => simp [hres] at eval
      | some path =>
        cases hset : stR.set path v with
        | none => simp [hres, hset] at eval
        | some st3 =>
          simp only [hres, hset, Option.map_some, Option.some.injEq] at eval
          subst eval
          exact
            assign_sim_after_rhs
              ⟨run, low, chk, st, stR, st3, fst, fstH, fstR, p, path, rhs, t, tyR, v, l, home⟩
              ⟨before, lOk, hTyA.1, hTyped.place, hTyped.noRef, (hTyped.someImp t norm.tyEq).2,
                r0Ty, shape, srcIs, hOut.home, norm, hres, hset⟩

end Millipede.Lower.Sim

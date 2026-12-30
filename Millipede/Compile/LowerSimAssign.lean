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
  obtain ⟨u, hWr⟩ := simExBind_ok h
  obtain ⟨t, hPt⟩ := simExBind_ok hWr.2
  refine ⟨expectWritable_ok hWr.1, t, ?_⟩
  have rest := hPt.2
  cases hr : Lower.Ty.holdsRef t <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at rest
  · by_cases ha : Check.assignsOutside 0 rhs
    · simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨tyR, hTyR⟩ := simExBind_ok rest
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
  /-- invariant state context before the store -/
  invCtx : InvStateCtx width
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

/-- `PlaceDest.home` for a `.slot q.slot` destination yields `PlaceCellView`. -/
private theorem placeDest_slot_view {width : Width} {q : PlaceCellQuery width}
    (ok : PlaceDest q.run q.scope q.alloc q.fst q.ty (.slot q.slot) q.path) :
    ∃ cell, PlaceCellView q cell := by
  obtain ⟨_, cell, hCell⟩ := ok.home
  revert hCell
  simp only [and_imp]
  intro hc head cty w
  exact ⟨cell, hc, head, cty, w⟩

/-- `PlaceDest.home` for a `.pair q.slot` destination yields `PlaceCellView`. -/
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
  inScope : cell ∈ cellsOf c.invCtx.run c.invCtx.scope
  /-- `n` belongs to the cell's slots -/
  inCell : n ∈ cell.slots
  /-- cell type equals `c.ty` -/
  cellTy : cell.ty = c.ty
  /-- cell is writable -/
  writable : cell.writable = true

/-- A `.pair` destination of a writable ref-free place belongs to a `.pair` cell whose slots
contain both pair slots. -/
private theorem placeDest_pair_inCell {width : Width} {c : PlaceKeepsCtx width} {m n : Nat}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (ok :
      PlaceDest c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.flatState c.ty (.pair m) c.path)
    (hn : n ∈ destWrites (.pair m)) : ∃ cell, PairCellHit c n cell := by
  have noRef := ok.noRef
  have fits := ok.fits
  obtain ⟨cell, pv⟩ :=
    placeDest_pair_view (q :=
      ⟨c.invCtx.run, c.invCtx.scope, c.invCtx.alloc, c.invCtx.flatState, c.ty, c.path, m⟩) ok
  have hcMem := List.mem_of_getElem? (cellAt_index pv.cellAt).2
  have ⟨ltRoot, idx⟩ := cellAt_index pv.cellAt
  dsimp only at ltRoot
  have hbd :
    (cellsOf c.invCtx.run c.invCtx.scope).length - 1 - c.path.root <
      c.invCtx.state.cells.length := by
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
        cases hval :
            c.invCtx.state.cells[(cellsOf c.invCtx.run c.invCtx.scope).length - 1 -
                c.path.root]'hbd <;>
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

/-- `homeIn_cell` and `selAddr_within` yield `HomeWithinView`. -/
private theorem homeIn_within_view {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ d : HomeWithinData, HomeWithinView run scope home d := by
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  obtain ⟨lo, hi⟩ := selAddr_within width path.sel ty₀ base home.addr home.ty cellAndSel.2
  exact ⟨⟨_, ty₀, base⟩, (cellAt_index cellAndSel.1).2, lo, hi⟩

/-- What storing at a place's home leaves alone is what every term leaves alone: the place is in
a cell that may be written and holds no reference. -/
private theorem Keeps.ofPlace {width : Width} {c : PlaceKeepsCtx width}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (h :
      Keeps c.invCtx.run c.invCtx.scope c.invCtx.alloc (some c.ty) c.dest c.invCtx.flatState
        c.fstAfter)
    (ok :
      PlaceDest c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.flatState c.ty c.dest c.path) :
    Keeps c.invCtx.run c.invCtx.scope c.invCtx.alloc none .none c.invCtx.flatState c.fstAfter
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
          placeDest_slot_view (q :=
            ⟨c.invCtx.run, c.invCtx.scope, c.invCtx.alloc, c.invCtx.flatState, c.ty, c.path, n⟩) ok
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
  /-- invariant state context -/
  invCtx : InvStateCtx width
  /-- place type -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- resolved Flat location -/
  loc : Loc

/-- Proof obligations for `LocAt.placeDest`. This is proof-only evidence. -/
private structure PlaceDestReady {width : Width} (c : PlaceDestCtx width) : Prop where
  /-- state invariant holds -/
  inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState
  /-- resolved location matches `c.path` -/
  at_ : LocAt c.invCtx.run c.invCtx.scope c.invCtx.flatState c.ty c.path c.loc
  /-- location slots are allocated and not hidden -/
  below : ∀ n ∈ locSlots c.loc, n < c.invCtx.alloc.nextSlot ∧ n ∉ hiddenSlots c.invCtx.scope
  /-- root cell is writable -/
  writable : RootWritable c.invCtx.run c.invCtx.scope c.path
  /-- type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false

/-- View of a resolved memory location from `LocAt`. This is proof-only evidence. -/
private structure MemLocAtView {width : Width} (c : PlaceDestCtx width) (a o : Nat)
    (home : PathHome) : Prop where
  /-- path home in memory -/
  homeEq : homeIn c.invCtx.run c.invCtx.scope c.path = some home
  /-- home type equals `c.ty` -/
  tyEq : home.ty = c.ty
  /-- base slot plus offset equals `home.addr` when size is positive -/
  addrEq : 0 < c.ty.size width → (c.invCtx.flatState.frame.slots a).toNat + o = home.addr
  /-- any scope cell holding `a` is a reference -/
  refs : ∀ cell ∈ cellsOf c.invCtx.run c.invCtx.scope, a ∈ cell.slots → cell.isRef = true

/-- `LocAt` for a `.mem a o` location yields `MemLocAtView`. -/
private theorem locAt_mem_view {width : Width} {c : PlaceDestCtx width} {a o : Nat}
    (at_ : LocAt c.invCtx.run c.invCtx.scope c.invCtx.flatState c.ty c.path (.mem a o)) :
    ∃ home, MemLocAtView c a o home := by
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
  cellAt : cellAt (cellsOf c.invCtx.run c.invCtx.scope) c.path.root = some cell
  /-- location matches the cell's place -/
  placeEq : cellPlaceOf loc = some cell.place
  /-- cell type equals `c.ty` -/
  cellTy : cell.ty = c.ty

/-- `LocAt` for a non-memory location yields `NonMemLocView`. -/
private theorem locAt_nonMem_view {width : Width} {c : PlaceDestCtx width} {loc : Loc}
    (notMem : ∀ a o, loc ≠ .mem a o)
    (at_ : LocAt c.invCtx.run c.invCtx.scope c.invCtx.flatState c.ty c.path loc) :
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

/-- A word-held scalar fits within the machine word byte width. -/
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
    have hbd :
      (cellsOf c.invCtx.run c.invCtx.scope).length - 1 - c.path.root <
        c.invCtx.state.cells.length := by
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
    generalize
      c.invCtx.state.cells[(cellsOf c.invCtx.run c.invCtx.scope).length - 1 - c.path.root]'hbd =
      val at holds
    cases cty' <;> cases val <;>
      simp [wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef,
        Lower.Ty.isWide] at holds noRef ⊢
    all_goals
      simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
      obtain ⟨hAdm, hPair⟩ := holds
      obtain ⟨rfl, _⟩ := hAdm
      first
      | exact hPair.1
      | exact word_scalar_le hPair

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
private theorem LocAt.placeDest {width : Width} {c : PlaceDestCtx width}
    (ready : PlaceDestReady c) :
    PlaceDest c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.flatState c.ty c.loc.dest
      c.path := by
  have hFits := placeDest_fits ready
  have hBelow :
    ∀ n ∈ destSlots c.loc.dest, n < c.invCtx.alloc.nextSlot ∧ n ∉ hiddenSlots c.invCtx.scope :=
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
  afterPre : Alloc
  /-- temporary address setup statement -/
  tempCode : Flat.Stmt
  /-- temporary destination -/
  tempDest : Dest
  /-- temporary source -/
  tempSrc : Src
  /-- allocator after `tempFor` -/
  afterTemp : Alloc
  /-- lowered right-hand side statement -/
  rhsCode : Flat.Stmt
  /-- allocator after the right-hand side -/
  afterRhs : Alloc
  /-- post-right-hand-side place resolution -/
  res : Resolved
  /-- allocator after post-resolution -/
  afterRes : Alloc
  /-- copy statement from temporary to place -/
  copyCode : Flat.Stmt

/-- Proof obligations linking `AssignLowered` to `lowerExp`. This is proof-only evidence. -/
private structure AssignLoweredOk (low : Lowered) (p : Core.Place) (rhs : Exp) (l : AssignLowered) :
    Prop where
  /-- pre-resolution succeeds -/
  r0Ok : resolvePlace low.scope p low.before = .ok (l.res0, l.afterPre)
  /-- `tempFor` allocates the temporary -/
  tempOk :
    tempFor low.scope.width l.res0.ty l.afterPre =
      .ok ((l.tempCode, l.tempDest, l.tempSrc), l.afterTemp)
  /-- right-hand side lowers into `l.tempDest` -/
  rhsOk : lowerExp low.scope rhs l.tempDest l.afterTemp = .ok (l.rhsCode, l.afterRhs)
  /-- post-right-hand-side place resolution succeeds -/
  rOk : resolvePlace low.scope p l.afterRhs = .ok (l.res, l.afterRes)
  /-- copy from temporary to place lowers -/
  ccOk :
    copy low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes = .ok (l.copyCode, low.after)
  /-- enclosing code sequences tick, temp setup, rhs, place resolution, and copy -/
  codeEq : low.code = seqs [.tick 1, l.tempCode, l.rhsCode, l.res.code, l.copyCode]

/-- Lowering `.assign p rhs` decomposes into `AssignLowered` and `AssignLoweredOk`. -/
private theorem lowered_assign {low : Lowered} {p : Core.Place} {rhs : Exp}
    (h : lowerExp low.scope (.assign p rhs) low.dest low.before = .ok (low.code, low.after)) :
    ∃ l : AssignLowered, AssignLoweredOk low p rhs l := by
  rw [lowerExp_assign] at h
  obtain ⟨r0, afterPre, h1⟩ := simBind_ok h
  obtain ⟨tmp, afterTemp, h2⟩ := simBind_ok h1.2
  obtain ⟨tempCode, tempDest, tempSrc⟩ := tmp
  obtain ⟨rhsCode, afterRhs, h3⟩ := simBind_ok h2.2
  obtain ⟨r, afterRes, h4⟩ := simBind_ok h3.2
  obtain ⟨cc, afterCopy, h5⟩ := simBind_ok h4.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 h5.2
  exact
    ⟨⟨r0, afterPre, tempCode, tempDest, tempSrc, afterTemp, rhsCode, afterRhs, r, afterRes, cc⟩,
      h1.1, h2.1, h3.1, h4.1, h5.1, codeEq.symm⟩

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
  afterPre : Alloc
  /-- allocator after `tempFor` -/
  afterTemp : Alloc
  /-- allocator after place resolution -/
  afterRes : Alloc
  /-- Flat state after place resolution -/
  fstPlace : Flat.State width.bits
  /-- assigned type -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- temporary destination -/
  tempDest : Dest
  /-- place destination -/
  placeDest : Dest
  /-- temporary source -/
  tempSrc : Src
  /-- temporary address setup statement -/
  tempCode : Flat.Stmt

/-- Proof obligations for `assign_copy_pairApart`. This is proof-only evidence. -/
private structure CopyPairApartReady {width : Width} (c : CopyPairApartCtx width) : Prop where
  /-- initial allocator invariant -/
  allocBefore : Allocated c.run c.scope c.before
  /-- allocator grew from `c.before` to `c.afterPre` -/
  growsPre : Alloc.Grows c.before c.afterPre
  /-- assigned type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false
  /-- `tempFor` allocated the temporary -/
  tempOk :
    tempFor c.scope.width c.ty c.afterPre = .ok ((c.tempCode, c.tempDest, c.tempSrc), c.afterTemp)
  /-- temporary source corresponds to destination -/
  srcIs : TempSrc c.scope.width c.ty c.tempDest c.tempSrc
  /-- scope width equals `width` -/
  scopeW : c.scope.width = width
  /-- destination stands for `c.path` -/
  destP : PlaceDest c.run c.scope c.afterRes c.fstPlace c.ty c.placeDest c.path

/-- A ref-free temporary is never a `.pair` source. -/
private theorem assign_copy_no_pair_src {width : Width} {c : CopyPairApartCtx width}
    (ok : CopyPairApartReady c) {f : Nat} (hs : c.tempSrc = .pair f) : False := by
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
    · obtain ⟨_, _, h1⟩ := simBind_ok tempOk
      obtain ⟨_, _, h2⟩ := simBind_ok h1.2
      obtain ⟨hT, -⟩ := M.pure_ok.1 h2.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
    · obtain ⟨_, _, h1⟩ := simBind_ok tempOk
      obtain ⟨hT, -⟩ := M.pure_ok.1 h1.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
  | ref _ _
  | slice _ _ => simp [hty, Lower.Ty.holdsRef] at noRef
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [hty, tempFor] at tempOk
    obtain ⟨_, _, h1⟩ := simBind_ok tempOk
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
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
    {t : WidePairTarget} (ok : CopyPairApartReady c) (hs : c.tempSrc = .wide t.lo t.hi)
    (hd : c.placeDest = .pair t.pairSlot) : t.hi ≠ .slot t.pairSlot := by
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
  obtain ⟨lo', a1', h1⟩ := simBind_ok tempOk
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨hi', a2', h2⟩ := simBind_ok h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
  have hTs := (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  cases hTs
  have destP := ok.destP
  rw [hd] at destP
  obtain ⟨cell, pv⟩ :=
    placeDest_pair_view (q := ⟨c.run, c.scope, c.afterRes, c.fstPlace, c.ty, c.path, g⟩) destP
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
  have := ok.growsPre.slots
  intro heq
  cases heq
  omega

/-- Pair-apartness obligations for copying a temporary into a ref-free place destination. -/
private theorem assign_copy_pairApart {width : Width} {c : CopyPairApartCtx width}
    (ok : CopyPairApartReady c) :
    (∀ f g, c.tempSrc = .pair f → c.placeDest = .pair g → g ≠ f + 1) ∧
      (∀ lo hi g, c.tempSrc = .wide lo hi → c.placeDest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.tempSrc = .mem a o → c.placeDest = .pair g → a ≠ g) := by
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
    obtain ⟨_, a1', h1⟩ := simBind_ok tempOk
    obtain ⟨_, a2', h2⟩ := simBind_ok h1.2
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
    cases (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  | _ =>
    have noRef := ok.noRef
    simp [hty, destFits, Lower.Ty.isWide, Lower.Ty.holdsRef] at fits noRef

/-- Context for finishing an assignment once its right-hand side finishes normally. This is data. -/
private structure AssignAfterRhsCtx (width : Width) where
  /-- shared expression simulation context for the enclosing assignment -/
  base : ExpSimCtx width
  /-- Core state after the right-hand side -/
  stRhs : State
  /-- Core state after writing the place -/
  stOut : State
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
  before :
    Before c.base.run c.base.low c.base.chk (.assign c.place c.rhs) c.base.state c.base.flatState
  /-- unpacked lowering evidence -/
  lOk : AssignLoweredOk c.base.low c.place c.rhs c.lowParts
  /-- place is writable -/
  writable : Check.placeWritable c.base.chk.ctx c.place = .ok true
  /-- place has type `c.ty` -/
  typedP : Check.placeTy c.base.chk.ctx c.place = .ok c.ty
  /-- place type holds no reference -/
  noRef : Lower.Ty.holdsRef c.ty = false
  /-- assignment checked type is `some .unit` -/
  chkUnit : c.base.chk.ty = some .unit
  /-- pre-resolution type equals `c.ty` -/
  r0Ty : c.lowParts.res0.ty = c.ty
  /-- temporary home shape -/
  shape :
    HomeShape c.base.low.scope.width c.ty c.lowParts.afterPre c.home c.lowParts.tempCode
      c.lowParts.tempDest c.lowParts.afterTemp
  /-- temporary source matches destination -/
  srcIs : TempSrc c.base.low.scope.width c.ty c.lowParts.tempDest c.lowParts.tempSrc
  /-- temporary home witness -/
  temp :
    LetHome c.base.run c.base.low.scope c.lowParts.afterPre c.lowParts.afterTemp
      ⟨c.ty, c.home, true⟩ c.lowParts.tempDest c.fstHome
  /-- normal-exit witness from `Before.intoHome` -/
  norm :
    IntoHomeNormal
      ⟨c.base, .assign c.place c.rhs, c.rhs, ⟨c.ty, c.home, true⟩, c.lowParts.afterPre,
        c.lowParts.afterTemp, c.lowParts.afterRhs, c.lowParts.tempCode, c.lowParts.rhsCode,
        c.lowParts.res.code, [c.lowParts.copyCode], c.lowParts.tempDest,
        ⟨c.base.chk.ctx, c.tyRhs, c.base.chk.loans,
          c.base.chk.liveAfter ++ Borrow.placeLevels c.base.chk.ctx c.place⟩,
        ⟨.normal c.val, c.stRhs⟩⟩
      c.fstHome c.fstRhs c.val
  /-- place resolves to `c.path` in `c.stRhs` -/
  resolved : c.place.resolve c.base.run.core.width c.stRhs = some c.path
  /-- setting `c.path` to `c.val` produces `c.stOut` -/
  setOk : c.stRhs.set c.path c.val = some c.stOut

/-- Proof obligations for `assign_copy_temp`. This is proof-only evidence. -/
private structure AssignCopyReady {width : Width} (c : AssignAfterRhsCtx width)
    (fstP : Flat.State width.bits) : Prop where
  /-- outer post-rhs readiness -/
  ready : AssignAfterRhsReady c
  /-- resolved place type equals `c.ty` -/
  rTy : c.lowParts.res.ty = c.ty
  /-- place resolution found `fstP` -/
  found :
    PlaceFound c.base.run c.base.low.scope c.lowParts.afterRhs c.lowParts.afterRes c.lowParts.res
      c.fstRhs fstP c.path
  /-- state invariant at `fstP` -/
  invP : Inv c.base.run c.base.low.scope c.lowParts.afterRes c.stRhs fstP
  /-- resolved location stands for `c.path` -/
  destP :
    PlaceDest c.base.run c.base.low.scope c.lowParts.afterRes fstP c.ty c.lowParts.res.loc.dest
      c.path

/-- A memory-backed temporary is disjoint from the resolved place's memory home. -/
private theorem assign_copy_memApart {width : Width} {c : AssignAfterRhsCtx width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP)
    (tempBelow : ∀ n ∈ srcSlots c.lowParts.tempSrc, n < c.lowParts.afterRhs.nextSlot) :
    ∀ tSlot o b q,
      c.lowParts.tempSrc = .mem tSlot o →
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
  have hTempDest :
    DestOk c.base.run c.base.low.scope c.lowParts.afterTemp c.fstHome c.ty (.mem tSlot 0) := by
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

/-- Copying the assignment's temporary into the resolved place produces `CopyStoredOut`. -/
private theorem assign_copy_temp {width : Width} {c : AssignAfterRhsCtx width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP) :
    ∃ fstC charged,
      CopyStoredOut c.base.run.flat (homeIn c.base.run c.base.low.scope) c.lowParts.afterRes
        c.lowParts.afterRes c.base.low.after c.ty c.val c.lowParts.res.loc.dest c.lowParts.copyCode
        fstP fstC charged := by
  have ready := ok.ready
  have g1 :=
    grows_resolvePlace c.base.low.scope c.place c.base.low.before c.lowParts.res0
      c.lowParts.afterPre ready.lOk.r0Ok
  have tempOkT :
    tempFor c.base.low.scope.width c.ty c.lowParts.afterPre =
      .ok
        ((c.lowParts.tempCode, c.lowParts.tempDest, c.lowParts.tempSrc), c.lowParts.afterTemp) := by
    rw [← ready.r0Ty]
    exact ready.lOk.tempOk
  have g3 := simGrows_lowerExp ready.lOk.rhsOk
  have g4 :=
    grows_resolvePlace c.base.low.scope c.place c.lowParts.afterRhs c.lowParts.res
      c.lowParts.afterRes ready.lOk.rOk
  have g5 :=
    grows_copy c.base.low.scope.width c.lowParts.res.ty c.lowParts.tempSrc c.lowParts.res.loc.dest
      c.lowParts.afterRes c.lowParts.copyCode c.base.low.after ready.lOk.ccOk
  have ccOkW := ready.lOk.ccOk
  rw [ok.rTy, ready.before.inv.scopeWidth] at ccOkW
  obtain ⟨srcR, srcIn⟩ :=
    StoreReady.tempSrc (c :=
      ⟨c.base.run, c.base.low.scope, c.lowParts.afterTemp, c.stRhs, c.fstRhs, c.ty,
        c.lowParts.tempDest, c.lowParts.tempSrc, c.val⟩)
      ⟨⟨ready.norm.inv, ready.temp.dest.reframe ready.norm.kept,
          Nat.le_trans (g3.trans (g4.trans g5)).size ready.before.fits⟩,
        by
        dsimp only
        simpa [ready.before.inv.scopeWidth] using ready.srcIs, fun h => by
        dsimp only at h ⊢
        have sh := ready.shape
        rw [h] at sh
        generalize c.home = hHome at sh
        generalize c.lowParts.tempCode = tempCode at sh
        generalize c.lowParts.afterTemp = afterTemp at sh
        cases sh with
        | none hUnit => exact ⟨hUnit, ready.norm.unitImp hUnit⟩,
        ready.norm.holds⟩
  dsimp only at srcR srcIn
  have tempBelow : ∀ n ∈ srcSlots c.lowParts.tempSrc, n < c.lowParts.afterRhs.nextSlot := fun n h =>
    Nat.lt_of_lt_of_le (ready.temp.dest.below n (srcIn n h)).1 g3.slots
  exact
    copy_stored_view
      ⟨c.base.run.flat, homeIn c.base.run c.base.low.scope, c.lowParts.afterRes, c.base.low.after,
        c.ty, c.val, c.lowParts.tempSrc, c.lowParts.res.loc.dest, c.lowParts.copyCode, fstP⟩
      { grows := Nat.le_refl _, holds := srcR.fresh ok.found.fresh tempBelow
        srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) g4.slots
        destBelow := fun n h => (ok.destP.below n (destReads_slots h).1).1, fits := ok.destP.fits
        room := fun b q h pos => by
          dsimp only at h
          have dP := ok.destP
          rw [h] at dP
          exact dP.room ok.invP pos
        pairApart :=
          assign_copy_pairApart (c :=
            ⟨c.base.run, c.base.low.scope, c.base.low.before, c.lowParts.afterPre,
              c.lowParts.afterTemp, c.lowParts.afterRes, fstP, c.ty, c.path, c.lowParts.tempDest,
              c.lowParts.res.loc.dest, c.lowParts.tempSrc, c.lowParts.tempCode⟩)
            ⟨ready.before.inv.allocated, g1, ready.noRef, tempOkT, ready.srcIs,
              ready.before.inv.scopeWidth, ok.destP⟩
        memApart := assign_copy_memApart ok tempBelow } ccOkW

/-- An assignment finishes with `Unit` once its right-hand side finishes normally. -/
private theorem assign_sim_after_rhs {width : Width} (c : AssignAfterRhsCtx width)
    (ready : AssignAfterRhsReady c) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value .unit c.stOut)
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have g1 :=
    grows_resolvePlace c.base.low.scope c.place c.base.low.before c.lowParts.res0 _ ready.lOk.r0Ok
  have g2 :=
    grows_tempFor c.base.low.scope.width c.ty c.lowParts.afterPre _ _
      (by simpa [ready.r0Ty] using ready.lOk.tempOk)
  have g3 := simGrows_lowerExp ready.lOk.rhsOk
  have g4 :=
    grows_resolvePlace c.base.low.scope c.place c.lowParts.afterRhs c.lowParts.res _ ready.lOk.rOk
  have g5 :=
    grows_copy c.base.low.scope.width c.lowParts.res.ty c.lowParts.tempSrc c.lowParts.res.loc.dest
      c.lowParts.afterRes _ _ ready.lOk.ccOk
  have invR' := ready.norm.inv.realloc (ready.before.inv.allocated.grow (g1.trans (g2.trans g3)))
  have hPlace :=
    resolvePlace_found invR' ready.before.agrees c.place
      ⟨ready.lOk.rOk, ready.typedP, by
        simpa [ready.before.inv.scopeWidth, ready.before.inv.runOk.coreWidth] using ready.resolved⟩
  obtain ⟨fstP, found⟩ := hPlace.found
  have invP' := (found.fresh.inv invR').realloc ((found.fresh.inv invR').allocated.grow g4)
  have destP :
    PlaceDest c.base.run c.base.low.scope c.lowParts.afterRes fstP c.ty c.lowParts.res.loc.dest
      c.path := by
    have hD :=
      LocAt.placeDest (c :=
        ⟨⟨c.base.run, c.base.low.scope, c.lowParts.afterRes, c.stRhs, fstP⟩, c.lowParts.res.ty,
          c.path, c.lowParts.res.loc⟩)
        ⟨invP', found.at_, found.below, hPlace.writable ready.writable, by
          simpa [hPlace.ty] using ready.noRef⟩
    rwa [hPlace.ty] at hD
  obtain ⟨fstC, charged, copyOut⟩ := assign_copy_temp ⟨ready, hPlace.ty, found, invP', destP⟩
  obtain ⟨st3', set, invC⟩ := stored_place invP' destP copyOut.stored ready.norm.unitImp
  rw [ready.setOk, Option.some.injEq] at set
  subst set
  have keepsAll :
    Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstC :=
    (ready.norm.keeps.then (found.fresh.mono (g1.trans (g2.trans g3)).slots).keeps).trans
      (Keeps.ofPlace (c :=
        ⟨⟨c.base.run, c.base.low.scope, c.lowParts.afterRes, c.stRhs, fstP⟩, fstC, c.ty,
          c.lowParts.res.loc.dest, c.path⟩)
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
        simp only [copyOut.stored.cost, found.fresh.cost, State.set_steps ready.setOk] at slack ⊢
        omega)
  exact
    finish_unit (c :=
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.stOut, c.base.flatState,
        { fstC with cost := fstC.cost + charged }, c.base.low.dest⟩)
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
  obtain ⟨_, hBorrowR⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using borrowed)
  have g1 := grows_resolvePlace low.scope p low.before l.res0 l.afterPre lOk.r0Ok
  have r0Ty := resolvePlace_ty before.agrees p lOk.r0Ok hTyped.place
  have g3 := simGrows_lowerExp lOk.rhsOk
  have g4 := grows_resolvePlace low.scope p l.afterRhs l.res l.afterRes lOk.rOk
  have g5 := grows_copy low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes _ _ lOk.ccOk
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape (by simpa [r0Ty] using lOk.tempOk)
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some
    outR =>
    obtain ⟨fstH, hOut⟩ :=
      Before.intoHome (c :=
        ⟨⟨run, low, chk, st, fst⟩, .assign p rhs, rhs, ⟨t, home, true⟩, l.afterPre, l.afterTemp,
          l.afterRhs, l.tempCode, l.rhsCode, l.res.code, [l.copyCode], l.tempDest,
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
              ⟨⟨run, low, chk, st, fst⟩, stR, st3, fstH, fstR, p, path, rhs, t, tyR, v, l, home⟩
              ⟨before, lOk, hTyA.1, hTyped.place, hTyped.noRef, (hTyped.someImp t norm.tyEq).2,
                r0Ty, shape, srcIs, hOut.home, norm, hres, hset⟩

end Millipede.Lower.Sim

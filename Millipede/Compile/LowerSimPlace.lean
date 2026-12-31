module

public import Millipede.Compile.LowerSimBuild
import Millipede.Core.SemSteps

/-!
# Resolving a place in the simulation of lower

`resolvePlace` computes where a place lives before a term reads, borrows, slices, or writes it,
and `resolvePlace_found` shows once what its code leaves: a whole variable's cell for a place
that is a variable kept in slots or nowhere, and otherwise the address of the home that
`homeIn` gives the path `Place.resolve` finds, held in a slot plus an offset, through fields,
indices into arrays and slices with their bounds, and dereferences.

The proofs factor through three shared layers:
- `FreshPhase` combinators `FreshPhase.of_indexAddr`, `FreshPhase.of_isPure`, and
  `FreshPhase.of_atomOperand` composing temporary-only execution, allocator growth, and
  postconditions.
- The `LocAt` optic `LocAt.memView`, `LocAt.cellView`, `LocAt.stepOffset`, `LocAt.asArr`,
  `LocAt.asSlice`, `LocAt.toSrc`, and `LocAt.toPlaceDest` over `InvStateCtx` and `PlaceLoc`.
- The unified dynamic indexing law `found_index_mem` shared by array and slice indexing.

The headline theorems `resolvePlace_found`, `Before.placeFound`, `read_sim`, `len_sim`,
`borrow_sim`, `borrow2_sim`, and `slice_sim` feed `LowerSim`, `LowerSimAssign`, `LowerSimMatch`,
and `LowerCtAtoms`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Public place locations and writability -/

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
temporaries, and the place lives where the location says, in slots allocated before `mid`. This
is proof-only evidence. -/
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

/-- A typed Core path paired with its resolved Flat location. This is data. -/
public structure PlaceLoc where
  /-- type of the place -/
  ty : Ty
  /-- resolved Core path -/
  path : Path
  /-- resolved Flat location -/
  loc : Loc

/-- Evidence that a resolved place is writable and reference-free, ready to serve as a
`PlaceDest`. This is proof-only evidence. -/
public structure PlaceDestReq {width : Width} (c : InvStateCtx width) (p : PlaceLoc) : Prop where
  /-- state invariant holds -/
  inv : Inv c.run c.scope c.alloc c.state c.flatState
  /-- resolved location matches `p.path` -/
  at_ : LocAt c.run c.scope c.flatState p.ty p.path p.loc
  /-- location slots are allocated before `c.alloc` and are not hidden -/
  below : ∀ n ∈ locSlots p.loc, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope
  /-- root cell may be written -/
  writable : RootWritable c.run c.scope p.path
  /-- type holds no reference -/
  noRef : Lower.Ty.holdsRef p.ty = false

/-! ## Local helpers and `FreshPhase` combinators -/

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

/-- Unpacks an `if c then throw msg else pure x = .ok r` guard. -/
private theorem ite_throw_ok {α : Type} {c : Prop} [Decidable c] {msg : String} {x r : α}
    (h : (if c then (throw msg : Except String α) else pure x) = .ok r) : ¬c ∧ r = x := by
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at h
  exact ⟨‹_›, h.symm⟩

/-- A slot at or above the first free slot belongs to no cell and is not a hidden pointer. -/
private theorem allocated_temp {width : Width} {c : InvStateCtx width} {t : Nat}
    (h : Allocated c.run c.scope c.alloc) (ge : c.alloc.nextSlot ≤ t) :
    (∀ d ∈ cellsOf c.run c.scope, t ∉ d.slots) ∧ t ∉ hiddenSlots c.scope :=
  ⟨fun d hd ht => by
    have := (h.slots t (List.mem_flatMap.2 ⟨d, hd, ht⟩)).1
    omega, fun ht => by
    have := h.hidden t ht
    omega⟩

/-- A whole root cell in `cellsOf` has a Core value held by `c.flatState`. -/
private theorem Inv.rootHolds {width : Width} {c : InvStateCtx width} {root : Nat} {cell : Cell}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hCell : cellAt (cellsOf c.run c.scope) root = some cell) :
    ∃ val,
      c.state.get ⟨root, []⟩ = some val ∧
        Holds width (homeIn c.run c.scope) c.flatState cell val := by
  obtain ⟨lt, idx⟩ := cellAt_index hCell
  rw [← inv.cells.1] at idx lt
  have hElem :=
    List.getElem?_eq_getElem (l := c.state.cells) (i := c.state.cells.length - 1 - root) (by omega)
  refine ⟨_, ?_, inv.cells.2 _ _ _ idx hElem⟩
  simp only [State.get, State.cellAt_index lt, hElem, Val.get]

/-- A path's home is readable in memory, by restricting the root cell's `SpansOk` span with
`readable_within`. -/
public theorem Inv.homeReadable {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) {path : Path} {home : PathHome}
    (h : homeIn c.run c.scope path = some home) :
    c.flatState.mem.readable home.addr (home.ty.size width) = true := by
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  obtain ⟨lo, hi⟩ := selAddr_within width path.sel ty₀ base home.addr home.ty cellAndSel.2
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? (cellAt_index cellAndSel.1).2) _ rfl
  dsimp only at readable
  simpa [Nat.add_sub_cancel' lo] using
    readable_within readable (start := home.addr - base) (len := home.ty.size width) (by omega)

/-- A place whose root cell may be written has a writable path home, by matching the root cell
lookup in `homeIn_rootCell`. -/
public theorem RootWritable.home {width : Width} {env : RunScope width} {path : Path}
    {home : PathHome} (h : RootWritable env.run env.scope path)
    (hh : homeIn env.run env.scope path = some home) : home.writable = true := by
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

/-- Operands and element byte stride for an `indexAddr` computation. This is data. -/
private structure IndexOp where
  /-- base address operand -/
  base : Flat.Operand
  /-- element index operand -/
  idx : Flat.Operand
  /-- element size in bytes -/
  stride : Nat

/-- The destination slot allocated by `indexAddr` lies in `[a.nextSlot, r.mid.nextSlot)`. -/
private theorem indexAddr_slot {op : IndexOp} {a : Alloc} {r : BindRes (Flat.Stmt × Nat)}
    (h : indexAddr op.base op.idx op.stride a = .ok (r.val, r.mid)) :
    a.nextSlot ≤ r.val.2 ∧ r.val.2 < r.mid.nextSlot := by
  simp only [indexAddr] at h
  obtain ⟨r1, step1⟩ := BindStep.of_bind h
  obtain ⟨hSlot1, hMid1⟩ := freshSlot_ok.1 step1.first
  have rest := step1.next
  split at rest
  · obtain ⟨hPair, hMid⟩ := M.pure_ok.1 rest
    rw [← (Prod.mk.inj hPair).2, hSlot1, ← hMid, hMid1]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · obtain ⟨r2, step2⟩ := BindStep.of_bind rest
    obtain ⟨_, hMid2⟩ := freshSlot_ok.1 step2.first
    obtain ⟨hPair, hMid⟩ := M.pure_ok.1 step2.next
    rw [← (Prod.mk.inj hPair).2, hSlot1, ← hMid, hMid2, hMid1]
    refine ⟨Nat.le_refl _, ?_⟩
    simp only
    omega

/-- Runs `indexAddr` as a `FreshPhase` via `FreshPhase.of_isPure`, leaving
`base + idx * stride` in the freshly allocated destination slot. -/
private theorem FreshPhase.of_indexAddr {width : Width} {c : InvStateCtx width} {op : IndexOp}
    {r : BindRes (Flat.Stmt × Nat)}
    (lowered : indexAddr op.base op.idx op.stride c.alloc = .ok (r.val, r.mid))
    (reads : ∀ k, (op.base = .slot k ∨ op.idx = .slot k) → k < c.alloc.nextSlot) :
    FreshPhase c.run.flat c.alloc r.mid r.val.1 c.flatState fun fst' =>
      fst'.frame.slots r.val.2 =
        op.base.eval c.flatState.frame +
          op.idx.eval c.flatState.frame * BitVec.ofNat width.bits op.stride := by
  simp only [indexAddr] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨hSlot1, hMid1⟩ := freshSlot_ok.1 step1.first
  have rest := step1.next
  split at rest
  · rename_i hOne
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    rw [← (Prod.mk.inj hPair).1, ← (Prod.mk.inj hPair).2, ← hAfter, hSlot1, hMid1]
    refine FreshPhase.of_isPure rfl (fun d hd => ?_) (Alloc.Grows.bump _ 1) ?_
    · simp only [pureWrites, List.mem_singleton] at hd
      omega
    · simp [runPure, Frame.set_slots, Flat.BinOp.eval, hOne]
  · obtain ⟨r2, step2⟩ := BindStep.of_bind rest
    obtain ⟨hSlot2, hMid2⟩ := freshSlot_ok.1 step2.first
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 step2.next
    rw [← (Prod.mk.inj hPair).1, ← (Prod.mk.inj hPair).2, ← hAfter, hMid2, hSlot2, hMid1, hSlot1]
    have hGrows : Alloc.Grows c.alloc { c.alloc with nextSlot := c.alloc.nextSlot + 1 + 1 } :=
      (Alloc.Grows.bump c.alloc 1).trans (Alloc.Grows.bump _ 1)
    refine FreshPhase.of_isPure rfl (fun d hd => ?_) hGrows ?_
    · simp only [seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
      omega
    · have hBaseEq :
        op.base.eval
            (c.flatState.frame.set (c.alloc.nextSlot + 1)
              (op.idx.eval c.flatState.frame * BitVec.ofNat width.bits op.stride)) =
          op.base.eval c.flatState.frame :=
        operand_eval_set_ge
          (fun m hm => by
            cases hBase : op.base with
            | imm _ => simp [hBase, operandSlots] at hm
            | slot k =>
              simp only [hBase, operandSlots, List.mem_singleton] at hm
              subst hm
              exact reads m (.inl hBase))
          (Nat.le_succ _)
      simp [seqs, runPure, Frame.set_slots, Flat.BinOp.eval, hBaseEq]

/-! ## The `LocAt` optic -/

/-- Unpacked memory-location evidence from `LocAt ... (.mem addr off)`. This is proof-only
evidence. -/
private structure MemLoc {width : Width} (c : InvStateCtx width) (ty : Ty) (path : Path)
    (addr off : Nat) (home : PathHome) : Prop where
  /-- path maps to `home` -/
  homeEq : homeIn c.run c.scope path = some home
  /-- home type matches `ty` -/
  tyEq : home.ty = ty
  /-- slot value plus offset equals `home.addr` without wrapping when non-empty -/
  addrEq : 0 < ty.size width → (c.flatState.frame.slots addr).toNat + off = home.addr
  /-- wrapping word sum equals `home.addr` -/
  wordEq :
    c.flatState.frame.slots addr + BitVec.ofNat width.bits off = BitVec.ofNat width.bits home.addr
  /-- any cell owning `addr` holds a reference -/
  refOnly : ∀ d ∈ cellsOf c.run c.scope, addr ∈ d.slots → d.isRef = true

/-- Unpacks `LocAt ... (.mem addr off)` into `MemLoc`. -/
private theorem LocAt.memView {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    {addr off : Nat} (h : LocAt c.run c.scope c.flatState p.ty p.path (.mem addr off)) :
    ∃ home, MemLoc c p.ty p.path addr off home := by
  obtain ⟨home, hRaw⟩ := h
  refine ⟨home, ?_⟩
  revert hRaw
  simpa only [and_imp] using @MemLoc.mk width c p.ty p.path addr off home

/-- Unpacked whole-cell evidence from `LocAt` on a non-memory location. This is proof-only
evidence. -/
private structure CellLoc {width : Width} (c : InvStateCtx width) (p : PlaceLoc) (cell : Cell) :
    Prop where
  /-- path has no field or index selectors -/
  selEmpty : p.path.sel = []
  /-- root cell lookup gives `cell` -/
  cellEq : cellAt (cellsOf c.run c.scope) p.path.root = some cell
  /-- location matches `cell.place` -/
  placeEq : cellPlaceOf p.loc = some cell.place
  /-- cell type matches `p.ty` -/
  tyEq : cell.ty = p.ty

/-- Unpacks `LocAt` on a slot, pair, or none location into `CellLoc`. -/
private theorem LocAt.cellView {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (hNotMem : ∀ a o, p.loc ≠ .mem a o) (h : LocAt c.run c.scope c.flatState p.ty p.path p.loc) :
    ∃ cell, CellLoc c p cell := by
  cases hLoc : p.loc with
  | mem a o => exact (hNotMem a o hLoc).elim
  | none
  | slot _
  | pair _ =>
    rw [hLoc] at h
    obtain ⟨selEmpty, cell, hRaw⟩ := h
    refine ⟨cell, selEmpty, hRaw.1, ?_, hRaw.2.2⟩
    rw [hLoc]
    exact hRaw.2.1

/-- Selector index, byte offset, and resulting child type for `LocAt.stepOffset`. This is data. -/
private structure OffsetStep where
  /-- selector index appended to the path -/
  idx : Nat
  /-- byte offset added to the memory location -/
  delta : Nat
  /-- child type selected by `idx` -/
  subTy : Ty

/-- Advances a memory `LocAt` across one selector step of fixed offset `step.delta`. -/
private theorem LocAt.stepOffset {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    {step : OffsetStep} (hAt : LocAt c.run c.scope c.flatState p.ty p.path p.loc)
    (hSel : ∀ addr, selAddr width p.ty addr [step.idx] = some (addr + step.delta, step.subTy)) :
    match p.loc with
    | .mem a o =>
      LocAt c.run c.scope c.flatState step.subTy { p.path with sel := p.path.sel ++ [step.idx] }
        (.mem a (o + step.delta))
    | _ => True := by
  cases hLoc : p.loc with
  | none
  | slot _
  | pair _ => trivial
  | mem a o =>
    rw [hLoc] at hAt
    obtain ⟨home, info⟩ := LocAt.memView (p := p) hAt
    have hS := hSel home.addr
    have within :=
      selAddr_within width [step.idx] p.ty home.addr (home.addr + step.delta) step.subTy hS
    have hHomeSnoc :
      homeIn c.run c.scope { p.path with sel := p.path.sel ++ [step.idx] } =
        some ⟨home.addr + step.delta, step.subTy, home.writable⟩ := by
      simp [homeIn_snoc info.homeEq, info.tyEq, hS]
    refine
      ⟨⟨home.addr + step.delta, step.subTy, home.writable⟩, hHomeSnoc, rfl, fun pos => ?_, ?_,
        info.refOnly⟩
    · rw [← Nat.add_assoc, info.addrEq (by omega)]
    · rw [BitVec.ofNat_add home.addr step.delta, ← info.wordEq, BitVec.ofNat_add]
      ac_rfl

/-- A path with empty selectors equals its root-only path. -/
private theorem Path.eq_root {path : Path} (h : path.sel = []) : path = ⟨path.root, []⟩ := by
  cases path
  simp_all

/-- A resolved array place holds an aggregate of its declared element count in Core. -/
private theorem LocAt.asArr {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hAt : LocAt c.run c.scope c.flatState p.ty p.path p.loc) :
    match p.ty with
    | .arr _ count => ∃ elems, c.state.get p.path = some (.agg elems) ∧ elems.length = count
    | _ => True := by
  cases hTy : p.ty with
  | arr elem count =>
    cases hLoc : p.loc with
    | mem a o =>
      rw [hTy, hLoc] at hAt
      obtain ⟨home, info⟩ := LocAt.memView (p := ⟨.arr elem count, p.path, .mem a o⟩) hAt
      obtain ⟨val, bytes, pv⟩ := inv.pathValue_view info.homeEq
      have hEnc := pv.enc
      rw [info.tyEq] at hEnc
      cases hVal : val <;> simp only [hVal, Ty.encodeIn, reduceCtorEq] at hEnc
      rename_i elems
      split at hEnc <;> try cases hEnc
      exact ⟨elems, by simpa [← hVal] using pv.get, ‹_›⟩
    | none
    | slot _
    | pair _ =>
      rw [hTy, hLoc] at hAt
      obtain ⟨cell, cl⟩ :=
        LocAt.cellView (p := ⟨.arr elem count, p.path, p.loc⟩) (by simp [hLoc])
          (by simpa [hLoc] using hAt)
      obtain ⟨val, -, holds⟩ := inv.rootHolds cl.cellEq
      have hPlace := cl.placeEq
      cases hPl : cell.place <;>
        simp only [hLoc, hPl, cellPlaceOf, Option.some.injEq, reduceCtorEq] at hPlace
      all_goals simp only [Holds, hPl, cl.tyEq] at holds
      all_goals
        first
        | exact (Ty.noConfusion holds.1)
        | exact holds.elim
        | ( obtain ⟨_, w, hW⟩ := holds
            cases val <;> cases hW.1)
  | _ => trivial

/-- Unpacked slice representation and evidence for a resolved slice place in pair `slot`. This is
a mix of slice metadata and proof evidence. -/
private structure SliceAt {width : Width} (c : InvStateCtx width) (ex : Bool) (elem : Ty)
    (slot : Nat) (path : Path) where
  /-- underlying array path -/
  array : Path
  /-- memory home of the array -/
  home : PathHome
  /-- length of the underlying array -/
  count : Nat
  /-- starting element index -/
  start : Nat
  /-- number of elements in the slice -/
  len : Nat
  /-- Core state yields `.slice array start len` at `path` -/
  getEq : c.state.get path = some (.slice array start len)
  /-- array path maps to `home` -/
  homeEq : homeIn c.run c.scope array = some home
  /-- home has array type `.arr elem count` -/
  tyEq : home.ty = .arr elem count
  /-- slice bounds stay within the array -/
  inside : start + len ≤ count
  /-- array is writable when the slice is exclusive -/
  writable : (!ex || home.writable) = true
  /-- slice length fits in a machine word -/
  lenLt : len < 2 ^ width.bits
  /-- pointer slot holds the first element's address -/
  ptrVal :
    c.flatState.frame.slots slot = BitVec.ofNat width.bits (home.addr + start * elem.size width)
  /-- length slot holds `len` -/
  lenVal : c.flatState.frame.slots (slot + 1) = BitVec.ofNat width.bits len
  /-- pointer slot was allocated before `c.alloc` -/
  slotBelow : slot < c.alloc.nextSlot
  /-- length slot was allocated before `c.alloc` -/
  lenSlotBelow : slot + 1 < c.alloc.nextSlot

/-- A resolved slice place in a pair of slots holds a valid `SliceAt` in both Core and Flat. -/
private theorem LocAt.asSlice {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hAt : LocAt c.run c.scope c.flatState p.ty p.path p.loc) :
    match p.ty, p.loc with
    | .slice ex elem, .pair slot => Nonempty (SliceAt c ex elem slot p.path)
    | _, _ => True := by
  cases hTy : p.ty with
  | slice ex elem =>
    cases hLoc : p.loc with
    | pair slot =>
      rw [hTy, hLoc] at hAt
      obtain ⟨cell, cl⟩ := LocAt.cellView (p := ⟨.slice ex elem, p.path, .pair slot⟩) (by simp) hAt
      have hPlaceEq : Place.pair slot = cell.place :=
        Option.some.inj (by simpa [cellPlaceOf] using cl.placeEq)
      obtain ⟨val, hGet, holds⟩ := inv.rootHolds cl.cellEq
      have hGetPath : c.state.get p.path = some val := by
        rw [Path.eq_root cl.selEmpty]
        exact hGet
      cases hVal : val <;> simp only [Holds, ← hPlaceEq, cl.tyEq, hVal] at holds
      rename_i array start len
      obtain ⟨home, count, hRaw⟩ := holds
      have hCellMem := List.mem_of_getElem? (cellAt_index cl.cellEq).2
      have hBelow : ∀ k ∈ cell.slots, k < c.alloc.nextSlot := fun k hk =>
        (inv.allocated.slots k (List.mem_flatMap.2 ⟨cell, hCellMem, hk⟩)).1
      have hGetSlice : c.state.get p.path = some (.slice array start len) := by
        rw [← hVal]
        exact hGetPath
      revert hRaw
      simpa only [and_imp] using fun h1 h2 h3 h4 h5 h6 h7 =>
        (⟨⟨array, home, count, start, len, hGetSlice, h1, h2, h3, h4, h5, h6, h7,
              hBelow slot (by simp [Cell.slots, ← hPlaceEq]),
              hBelow (slot + 1) (by simp [Cell.slots, ← hPlaceEq])⟩⟩ :
          Nonempty (SliceAt c ex elem slot p.path))
    | none
    | slot _
    | mem _ _ => trivial
  | _ => trivial

/-- Slots read by `l.src` are contained in `locSlots l`. -/
private theorem locSlots_of_src {l : Loc} {k : Nat} (hk : k ∈ srcSlots l.src) : k ∈ locSlots l := by
  cases l <;> simp only [Loc.src, srcSlots, locSlots] at hk ⊢
  all_goals exact hk

/-- Converts a resolved `LocAt` into a copy source `SrcOk` holding the Core value at `p.path`. -/
private theorem LocAt.toSrc {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hAt : LocAt c.run c.scope c.flatState p.ty p.path p.loc)
    (hBelow : ∀ n ∈ locSlots p.loc, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope) :
    ∃ val,
      c.state.get p.path = some val ∧
        SrcOk c.run c.scope c.alloc c.flatState p.ty val p.loc.src := by
  cases hLoc : p.loc with
  | mem a o =>
    rw [hLoc] at hAt hBelow
    obtain ⟨home, info⟩ := LocAt.memView (p := p) hAt
    obtain ⟨val, bytes, pv⟩ := inv.pathValue_view info.homeEq
    have len := Ty.encodeIn_length width _ home.ty val bytes pv.enc
    have hPosAddr : 0 < bytes.length → (c.flatState.frame.slots a).toNat + o = home.addr :=
      fun pos => info.addrEq (by simpa [info.tyEq, len] using pos)
    refine ⟨val, pv.get, ?_⟩
    rw [← info.tyEq]
    refine
      ⟨⟨bytes, pv.enc, fun pos => by simpa [hPosAddr pos, len] using pv.fits, ?_, ?_⟩, fun n hn =>
        (hBelow n (by simpa [Loc.src, srcSlots, locSlots] using hn)).1, by simp [Loc.src],
        fun t' o' h => by
        cases h
        exact ⟨p.path, home, info.homeEq, rfl, fun pos => info.addrEq (by rwa [← info.tyEq])⟩⟩
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · simp [zero, Memory.readable]
      · rw [hPosAddr pos, len]
        exact inv.homeReadable info.homeEq
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]
        simp [Memory.readBytes]
      · rw [hPosAddr pos]
        exact pv.read
  | none
  | slot n
  | pair f =>
    rw [hLoc] at hAt hBelow
    obtain ⟨cell, cl⟩ :=
      LocAt.cellView (p := ⟨p.ty, p.path, p.loc⟩) (by simp [hLoc]) (by simpa [hLoc] using hAt)
    obtain ⟨val, hGet, holds⟩ := inv.rootHolds cl.cellEq
    have hPlaceEq : _ = cell.place :=
      Option.some.inj (by simpa [hLoc, cellPlaceOf] using cl.placeEq)
    refine ⟨val, by rwa [Path.eq_root cl.selEmpty], ?_⟩
    rw [← cl.tyEq]
    refine
      ⟨by simpa [Loc.src, SrcAt, Holds, ← hPlaceEq, Flat.Operand.eval] using holds, fun k hk =>
        (hBelow k (locSlots_of_src (by simpa [hLoc] using hk))).1, fun g hg => ?_, fun _ _ h => by
        simp [Loc.src] at h⟩
    cases hg <;>
      exact
        ⟨cell, List.mem_of_getElem? (cellAt_index cl.cellEq).2, by simp [Cell.slots, ← hPlaceEq], by
          simp [Cell.slots, ← hPlaceEq]⟩

/-- The destination of a resolved reference-free place satisfies `destFits`. -/
private theorem PlaceDestReq.fits {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (req : PlaceDestReq c p) : destFits width p.ty p.loc.dest = true := by
  have noRef := req.noRef
  cases hLoc : p.loc with
  | mem _ _ => cases hTy : p.ty <;> simp [hTy, Loc.dest, destFits, Lower.Ty.holdsRef] at noRef ⊢
  | none => rfl
  | slot n
  | pair n =>
    obtain ⟨cell, cl⟩ := LocAt.cellView (p := p) (by simp [hLoc]) req.at_
    obtain ⟨val, -, holds⟩ := req.inv.rootHolds cl.cellEq
    have hPlaceEq : _ = cell.place :=
      Option.some.inj (by simpa [hLoc, cellPlaceOf] using cl.placeEq)
    have hTyEq : cell.ty = p.ty := cl.tyEq
    simp only [Holds, ← hPlaceEq] at holds
    rw [← hTyEq] at noRef ⊢
    cases hCTy : cell.ty <;> cases hVal : val <;>
      simp [hCTy, hVal, wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef,
        Lower.Ty.isWide] at holds noRef ⊢
    all_goals
      simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
      obtain ⟨hAdm, hPair⟩ := holds
      obtain ⟨rfl, _⟩ := hAdm
      first
      | exact hPair.1
      | exact hPair.choose_spec.1.1

/-- A resolved place that may be written and holds no reference is a destination standing for its
path. -/
public theorem LocAt.toPlaceDest {width : Width} {c : InvStateCtx width} {p : PlaceLoc}
    (req : PlaceDestReq c p) :
    PlaceDest c.run c.scope c.alloc c.flatState p.ty p.loc.dest p.path := by
  have hFits := req.fits
  have hBelow : ∀ n ∈ destSlots p.loc.dest, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope :=
    fun n hn =>
    req.below n
      (by
        cases hLoc : p.loc <;>
          ( rw [hLoc] at hn
            simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil, List.mem_cons] at hn ⊢
            try exact hn))
  obtain ⟨cell, hc, cw⟩ := req.writable
  cases hLoc : p.loc with
  | mem a o =>
    have hAt := req.at_
    rw [hLoc] at hAt hFits hBelow
    obtain ⟨home, info⟩ := LocAt.memView (p := p) hAt
    have fits := (req.inv.pathValue info.homeEq).1
    rw [info.tyEq] at fits
    refine
      ⟨hBelow, hFits,
        ⟨⟨home.addr, by
            rw [info.homeEq,
              (RootWritable.home (env := ⟨c.run, c.scope⟩) ⟨cell, hc, cw⟩ info.homeEq :
                  home.writable = true).symm,
              ← info.tyEq],
            fun pos => by
            rw [effectiveAddr_of_fits pos (by simpa [info.addrEq pos] using fits),
              info.addrEq pos]⟩,
          info.refOnly⟩,
        req.noRef, fun a' o' hd pos => by
        obtain ⟨rfl, rfl⟩ := Dest.mem.inj hd
        rw [info.addrEq pos]
        omega⟩
  | none
  | slot _
  | pair _ =>
    obtain ⟨cell', cl⟩ := LocAt.cellView (p := p) (by simp [hLoc]) req.at_
    have hc' := cl.cellEq
    rw [hc, Option.some.injEq] at hc'
    subst hc'
    have hPlaceEq := cl.placeEq
    rw [hLoc] at hPlaceEq hBelow hFits
    obtain hPl := Option.some.inj hPlaceEq
    refine
      ⟨hBelow, hFits, by simp [Loc.dest, cl.selEmpty, hc, Cell.slots, ← hPl, cl.tyEq, cw],
        req.noRef, fun _ _ hd _ => by simp [Loc.dest] at hd⟩

/-! ## Resolving places -/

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

/-- The induction hypothesis of `resolvePlace_found` for a place's base. -/
public abbrev BaseFound (run : Run width) (scope : Scope) (ctx : Check.Ctx) (st : State)
    (alloc : Alloc) (fst : Flat.State width.bits) (base : Core.Place) : Prop :=
  ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
    Resolves scope ctx st alloc base r mid t path → Found run scope ctx alloc mid fst base r t path

end found

/-- Unpacks the type-checking obligations for an indexing place expression. -/
private theorem placeTy_index_ok {ctx : Check.Ctx} {base : Core.Place} {idx : Atom} {ty : Ty}
    (typed : Check.placeTy ctx (.index base idx) = .ok ty) :
    ∃ t₁, Check.placeTy ctx base = .ok t₁ ∧ ((∃ n, t₁ = .arr ty n) ∨ ∃ ex, t₁ = .slice ex ty) := by
  simp only [Check.placeTy, Check.placeWritable.placeTy] at typed
  obtain ⟨_, -, rest0⟩ := by simpa only [except_bind_ok] using typed
  obtain ⟨t₁, tb, rest⟩ := rest0
  cases t₁ with
  | arr elem
    n =>
    obtain rfl : elem = ty := by simpa only [pure, Except.pure, Except.ok.injEq] using rest
    exact ⟨.arr elem n, tb, .inl ⟨n, rfl⟩⟩
  | slice ex
    elem =>
    obtain rfl : elem = ty := by simpa only [pure, Except.pure, Except.ok.injEq] using rest
    exact ⟨.slice ex elem, tb, .inr ⟨ex, rfl⟩⟩
  | _ => simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest

/-- The type `resolvePlace` gives a place is the checker's. -/
public theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, low, typed => by
    cases hv : scope.vars[idx]? with
    | none => simp only [resolvePlace, hv, M.refuse_ok] at low
    | some var =>
      simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
      split at typed <;> try cases typed
      rename_i cv hc
      rw [show cv.ty = var.ty by simpa [hc, hv] using congrArg (·[idx]?) agrees.vars]
      simp only [resolvePlace, hv] at low
      cases hHome : var.home <;> simp only [hHome] at low
      · rw [← (M.pure_ok.1 low).1]
      · cases hTy : var.ty <;> simp only [hTy] at low <;> rw [← (M.pure_ok.1 low).1]
      · obtain ⟨_, step⟩ := BindStep.of_bind low
        rw [← (M.pure_ok.1 step.next).1]
  | .field base k, a, a', r, t, low, typed => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using low)
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    have rest := stepBase.next
    rw [resolvePlace_ty agrees base stepBase.first tb] at rest
    cases t₁ <;> try simp only [M.refuse_ok] at rest
    rename_i fields _
    cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest
    cases hg : fields.get? k <;> cases ho : (fields.fieldOffsets scope.width)[k]? <;>
      simp only [hg, ho, M.refuse_ok, pure, Except.pure, Except.ok.injEq] at rest hty
    rw [← (M.pure_ok.1 rest).1, hty]
  | .index base i, a, a', r, t, low, typed => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using low)
    obtain ⟨_, stepIdx⟩ := BindStep.of_bind stepBase.next
    obtain ⟨t₁, tb, hShape⟩ := placeTy_index_ok typed
    have rest := stepIdx.next
    rw [resolvePlace_ty agrees base stepBase.first tb] at rest
    rcases hShape with ⟨n, rfl⟩ | ⟨ex, rfl⟩ <;>
      (cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest)
    · cases i with
      | lit _ _ => rw [← (M.pure_ok.1 rest).1]
      | unit
      | var _ =>
        obtain ⟨_, step⟩ := BindStep.of_bind rest
        rw [← (M.pure_ok.1 step.next).1]
    · obtain ⟨_, step⟩ := BindStep.of_bind rest
      rw [← (M.pure_ok.1 step.next).1]
  | .deref base, a, a', r, t, low, typed => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using low)
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    have rest := stepBase.next
    rw [resolvePlace_ty agrees base stepBase.first tb] at rest
    cases t₁ <;>
      (cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at hty
    · rw [← (M.pure_ok.1 rest).1, hty]
    · obtain ⟨_, stepW⟩ := BindStep.of_bind rest
      obtain ⟨_, stepT⟩ := BindStep.of_bind stepW.next
      rw [← (M.pure_ok.1 stepT.next).1, hty]

/-- Simulation state paired with its checker context for `resolvePlace_found` cases. This is
data. -/
private structure CheckState (width : Width) where
  /-- simulation state -/
  st : InvStateCtx width
  /-- checker context -/
  ctx : Check.Ctx

/-- Looks up a scope variable's root cell in `cellsOf`, together with its bounds in `c.state`. -/
private theorem Inv.varCellAt {width : Width} {c : InvStateCtx width} {idx : Nat} {var : Var}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (hv : c.scope.vars[idx]? = some var) :
    idx < c.state.cells.length ∧
      cellAt (cellsOf c.run c.scope) (c.state.cells.length - 1 - idx) =
        some (varCell width c.run.dataAddr var) := by
  have lt : idx < c.state.cells.length := by
    rw [inv.cells.1]
    exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := c.run) hv)).1
  exact
    ⟨lt, by
      simp only [cellAt, ← inv.cells.1,
        show c.state.cells.length - 1 - idx < c.state.cells.length by omega, ↓reduceIte,
        show c.state.cells.length - 1 - (c.state.cells.length - 1 - idx) = idx by omega,
        cellsOf_var hv]⟩

/-- Resolves a variable kept in a stack-frame home by `frameAddr`. -/
private theorem found_var_frame {width : Width} {c : InvStateCtx width} {idx : Nat}
    {r : BindRes Resolved} (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hLow : resolvePlace c.scope (.var idx) c.alloc = .ok (r.val, r.mid)) :
    match c.scope.vars[idx]? with
    | some var =>
      match var.home with
      | .frame _ =>
        ∃ fst',
          PlaceFound c.run c.scope c.alloc r.mid r.val c.flatState fst'
            ⟨c.state.cells.length - 1 - idx, []⟩
      | _ => True
    | none => True := by
  cases hv : c.scope.vars[idx]? with
  | none => trivial
  | some var =>
    dsimp only
    cases home : var.home with
    | none
    | slot _ => trivial
    | frame off =>
      dsimp only
      obtain ⟨-, cell⟩ := inv.varCellAt hv
      simp only [resolvePlace, hv, home] at hLow
      obtain ⟨rSlot, stepSlot⟩ := BindStep.of_bind hLow
      obtain ⟨hSlotEq, hMidEq⟩ := freshSlot_ok.1 stepSlot.first
      obtain ⟨hResEq, hAfterEq⟩ := M.pure_ok.1 stepSlot.next
      rw [← hResEq, ← hAfterEq, hSlotEq, hMidEq]
      obtain ⟨fits, -⟩ :=
        inv.spans _ (List.mem_of_getElem? (cellsOf_var hv))
          ⟨c.run.dataAddr + off, var.ty.size width, var.writable⟩
          (by simp [Cell.span, varCell, home])
      have temp := allocated_temp inv.allocated (Nat.le_refl c.alloc.nextSlot)
      refine
        ⟨_, Reaches.frameAddr c.flatState _ off, OnlyFresh.set (Nat.le_refl _) _,
          ⟨⟨c.run.dataAddr + off, var.ty, var.writable⟩, by
            simp [homeIn, pathHome, cell, varCell, home, selAddr], rfl, fun pos => by
            dsimp only at fits pos
            simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega), by simp [inv.dataAddr, Frame.set_slots],
            fun d hd ht => absurd ht (temp.1 d hd)⟩,
          fun m hm => by
          simp only [locSlots, List.mem_singleton] at hm
          subst hm
          exact ⟨Nat.lt_succ_self _, temp.2⟩⟩

/-- Whole-cell location that `resolvePlace` assigns to a non-frame variable. -/
private def inPlaceLoc (width : Width) (var : Var) : Loc :=
  match var.home with
  | .none => .none
  | .slot s =>
    match var.ty with
    | .slice _ _ => .pair s
    | _ => if Ty.isWide width var.ty then .pair s else .slot s
  | .frame _ => .none

/-- `varCell` always preserves the variable's type. -/
private theorem varCell_ty (width : Width) (dataAddr : Nat) (var : Var) :
    (varCell width dataAddr var).ty = var.ty := by
  cases hH : var.home <;> simp [varCell, hH]
  split
  · rfl
  · cases var.ty <;> rfl

/-- For a non-frame variable, `inPlaceLoc` matches `varCell`'s cell place. -/
private theorem inPlaceLoc_place (width : Width) (dataAddr : Nat) (var : Var)
    (h : ∀ off, var.home ≠ .frame off) :
    cellPlaceOf (inPlaceLoc width var) = some (varCell width dataAddr var).place := by
  cases hH : var.home with
  | frame off => exact (h off hH).elim
  | none => simp [inPlaceLoc, varCell, hH, cellPlaceOf]
  | slot s =>
    cases hT : var.ty <;> simp only [inPlaceLoc, varCell, hH, hT, Ty.isWide] <;> (try split) <;>
      simp [cellPlaceOf]

/-- For a non-frame variable, `inPlaceLoc` uses the exact slots of `varCell`. -/
private theorem inPlaceLoc_slots (width : Width) (dataAddr : Nat) (var : Var)
    (h : ∀ off, var.home ≠ .frame off) :
    locSlots (inPlaceLoc width var) = (varCell width dataAddr var).slots := by
  cases hH : var.home with
  | frame off => exact (h off hH).elim
  | none => simp [inPlaceLoc, varCell, hH, locSlots, Cell.slots]
  | slot s =>
    cases hT : var.ty <;> simp only [inPlaceLoc, varCell, hH, hT, Ty.isWide] <;> (try split) <;>
      simp [locSlots, Cell.slots]

/-- `resolvePlace` on a non-frame variable returns `inPlaceLoc` directly without allocating. -/
private theorem resolvePlace_var_inPlace {scope : Scope} {idx : Nat} {var : Var} {a : Alloc}
    (hv : scope.vars[idx]? = some var) (h : ∀ off, var.home ≠ .frame off) :
    resolvePlace scope (.var idx) a = .ok (⟨.skip, inPlaceLoc scope.width var, var.ty⟩, a) := by
  cases hH : var.home with
  | frame off => exact (h off hH).elim
  | none => simp [resolvePlace, hv, hH, inPlaceLoc, pure, StateT.pure, Except.pure]
  | slot s =>
    cases hT : var.ty <;>
      simp [resolvePlace, hv, hH, hT, inPlaceLoc, pure, StateT.pure, Except.pure]

/-- Resolves a variable kept in a single-slot, wide-pair, or empty home. -/
private theorem found_var_inPlace {width : Width} {c : InvStateCtx width} {idx : Nat}
    {r : BindRes Resolved} (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hLow : resolvePlace c.scope (.var idx) c.alloc = .ok (r.val, r.mid)) :
    match c.scope.vars[idx]? with
    | some var =>
      match var.home with
      | .frame _ => True
      | _ =>
        ∃ fst',
          PlaceFound c.run c.scope c.alloc r.mid r.val c.flatState fst'
            ⟨c.state.cells.length - 1 - idx, []⟩
    | none => True := by
  cases hv : c.scope.vars[idx]? with
  | none => trivial
  | some var =>
    dsimp only
    cases home : var.home with
    | frame _ => trivial
    | none
    | slot _ =>
      dsimp only
      have hNonFrame : ∀ off, var.home ≠ .frame off := fun _ h => by simp [home] at h
      obtain ⟨-, cell⟩ := inv.varCellAt hv
      rw [resolvePlace_var_inPlace hv hNonFrame, Except.ok.injEq, Prod.mk.injEq] at hLow
      obtain ⟨hR, hM⟩ := hLow
      rw [inv.scopeWidth] at hR
      rw [← hR, ← hM]
      have hPl := inPlaceLoc_place width c.run.dataAddr var hNonFrame
      have hSl := inPlaceLoc_slots width c.run.dataAddr var hNonFrame
      have hLoc :
        LocAt c.run c.scope c.flatState var.ty ⟨c.state.cells.length - 1 - idx, []⟩
          (inPlaceLoc width var) := by
        cases hL : inPlaceLoc width var with
        | mem _ _ => simp [hL, cellPlaceOf] at hPl
        | none
        | slot _
        | pair _ => exact ⟨rfl, _, cell, by rwa [← hL], varCell_ty width c.run.dataAddr var⟩
      exact
        ⟨c.flatState, Reaches.skip c.flatState, OnlyFresh.refl _ _, hLoc, fun m hm =>
          inv.allocated.slots m
            (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? (cellsOf_var hv), by rwa [← hSl]⟩)⟩

/-- A variable resolves to its cell: in slots or nowhere, in place, or in memory at the address
of its bytes, which `frameAddr` puts in a fresh slot. -/
private theorem found_var {width : Width} {cs : CheckState width}
    (inv : Inv cs.st.run cs.st.scope cs.st.alloc cs.st.state cs.st.flatState)
    (agrees : Agrees cs.st.scope cs.ctx) (idx : Nat) :
    BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState (.var idx) := by
  intro r mid t path h
  obtain ⟨lowered, typed, resolved⟩ := h
  cases hv : cs.st.scope.vars[idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at lowered
  | some var =>
    obtain ⟨lt, cell⟩ := inv.varCellAt hv
    simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
    subst resolved
    refine ⟨resolvePlace_ty agrees _ lowered typed, ?_, fun w => ⟨_, cell, ?_⟩⟩
    · cases home : var.home with
      | frame off =>
        have hF := found_var_frame (r := ⟨r, mid⟩) inv lowered
        simp only [hv, home] at hF
        exact hF
      | none
      | slot _ =>
        have hI := found_var_inPlace (r := ⟨r, mid⟩) inv lowered
        simp only [hv, home] at hI
        exact hI
    · have hw := congrArg (·[idx]?) agrees.writable
      cases hc : cs.ctx.vars[idx]? <;>
        simp only [Check.placeWritable, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
          List.getElem?_map, hv, Option.map_some, Option.some.injEq] at w hw
      · cases w
      · unfold varCell
        split <;> (try split) <;> (try split) <;> dsimp only <;> rw [← hw] <;> exact Except.ok.inj w

/-- A field resolves to its offset past its structure's address. -/
private theorem found_field {width : Width} {cs : CheckState width} {base : Core.Place}
    (inv : Inv cs.st.run cs.st.scope cs.st.alloc cs.st.state cs.st.flatState)
    (ih : BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState base)
    (k : Nat) :
    BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState
      (.field base k) := by
  intro r mid t path ⟨low, typed, resolved⟩
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using low)
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb
  subst resolved
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  have hBase := ih ⟨stepBase.first, tb, hb⟩
  obtain ⟨fst₁, fb⟩ := hBase.found
  have rest := stepBase.next
  cases hTy : rBase.val.ty with
  | struct fields linear =>
    have hTy₁ := hBase.ty
    rw [hTy] at rest hTy₁
    subst hTy₁
    cases hLoc : rBase.val.loc with
    | mem addr off =>
      rw [hLoc] at rest
      cases hget : fields.get? k <;> cases hoff : (fields.fieldOffsets cs.st.scope.width)[k]? <;>
        simp only [hget, hoff, M.refuse_ok] at rest
      rename_i fty delta
      obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 rest
      have hFtyEq : fty = t := by simpa only [hget, pure, Except.pure, Except.ok.injEq] using typed
      rw [inv.scopeWidth] at hoff
      have hStep :=
        LocAt.stepOffset (c := { cs.st with flatState := fst₁ }) (p :=
          ⟨.struct fields linear, bp, .mem addr off⟩) (step := ⟨k, delta, fty⟩)
          (by simpa [hLoc, hTy] using fb.at_) fun a => by simp only [selAddr, hget, hoff]
      rw [← hResEq, ← hMidEq, ← hFtyEq]
      exact
        ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, hStep, by simpa [hLoc, locSlots] using fb.below⟩,
          hBase.writable⟩
    | none
    | slot _
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-- Unpacked `refAddr` witness: target home, matching type, writability, and word address. This
is proof-only evidence. -/
private structure RefTargetInfo {width : Width} (run : Run width) (scope : Scope) (ex : Bool)
    (target : Ty) (path : Path) (word : Nat) (home : PathHome) : Prop where
  /-- path maps to `home` -/
  homeEq : homeIn run scope path = some home
  /-- home type matches `target` -/
  tyEq : home.ty = target
  /-- exclusive reference implies root is writable -/
  writable : ex = true → RootWritable run scope path
  /-- address word equals `home.addr` -/
  addrEq : word = home.addr

/-- Parameters and proof obligations shared by the memory-load and slot branches of
`found_deref`. This is a mix of dereference state and proof evidence. -/
private structure DerefStep (width : Width) where
  /-- initial simulation state -/
  st : InvStateCtx width
  /-- resolved base place and allocator after it -/
  rBase : BindRes Resolved
  /-- resolved dereferenced place and allocator after it -/
  res : BindRes Resolved
  /-- Flat state after resolving the base place -/
  fst₁ : Flat.State width.bits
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
  /-- base byte offset -/
  off : Nat
  /-- invariant before resolving the base place -/
  inv : Inv st.run st.scope st.alloc st.state st.flatState
  /-- allocator grew through resolving the base place -/
  growBase : Alloc.Grows st.alloc rBase.mid
  /-- base place resolved -/
  foundBase : PlaceFound st.run st.scope st.alloc rBase.mid rBase.val st.flatState fst₁ basePath
  /-- base type is `.ref exclusive target` -/
  tyEq : rBase.val.ty = .ref exclusive target
  /-- base path holds `.ref path` -/
  getRef : st.state.get basePath = some (.ref path)

/-- Unpacks `refAddr` into `RefTargetInfo` for `d`. -/
private theorem DerefStep.refTarget {width : Width} {d : DerefStep width} {word : Nat}
    (h : refAddr (homeIn d.st.run d.st.scope) d.exclusive d.target d.path = some word) :
    ∃ home, RefTargetInfo d.st.run d.st.scope d.exclusive d.target d.path word home := by
  unfold refAddr at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next home hh cond =>
    obtain ⟨cell, hc, hWr⟩ := homeIn_rootCell hh
    refine ⟨home, hh, cond.1, fun e => ⟨cell, hc, ?_⟩, h.symm⟩
    simp [e] at cond
    rw [hWr]
    exact cond.2

/-- Reading back `width.bytes` bytes encoding `addr` yields `addr` modulo `2 ^ width.bits`. -/
private theorem readNat_natBytes_word {width : Width} {mem : Memory} {src addr : Nat}
    {wAcc : Flat.Width} (wAccBytes : wAcc.bytes = width.bytes)
    (hRead :
      mem.readBytes src (Memory.natBytes addr width.bytes).length =
        Memory.natBytes addr width.bytes) :
    BitVec.ofNat width.bits (mem.readNat src wAcc.bytes) = BitVec.ofNat width.bits addr := by
  rw [Memory.natBytes_length, ← wAccBytes] at hRead
  have hPow : 256 ^ wAcc.bytes = 2 ^ width.bits := by
    rw [wAccBytes]
    rcases width.valid with h | h <;> simp [Width.bytes, h] <;> decide
  rw [readNat_eq_bytesToNat, hRead, Layout.bytesToNat_natBytes, hPow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- Dereferencing a reference stored in memory loads the target address into a fresh slot. -/
private theorem found_deref_mem {width : Width} (d : DerefStep width)
    (locEq : d.rBase.val.loc = .mem d.addr d.off)
    (hRest :
      (do
            let w ← accessOf d.st.scope.width.bytes
            let t ← freshSlot
            pure
                (Resolved.mk (seqs [d.rBase.val.code, .load t w (.slot d.addr) d.off]) (.mem t 0)
                  d.target))
          d.rBase.mid =
        .ok (d.res.val, d.res.mid)) :
    (∃ fst',
        PlaceFound d.st.run d.st.scope d.st.alloc d.res.mid d.res.val d.st.flatState fst' d.path) ∧
      (d.exclusive = true → RootWritable d.st.run d.st.scope d.path) := by
  have inv₁ := d.foundBase.fresh.inv d.inv
  obtain ⟨rW, stepW⟩ := BindStep.of_bind hRest
  obtain ⟨rT, stepT⟩ := BindStep.of_bind stepW.next
  obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 stepT.next
  obtain ⟨hSlotEq, hMidT⟩ := freshSlot_ok.1 stepT.first
  obtain ⟨wAccBytes, hMidW⟩ := accessOf_ok (by simpa [d.inv.scopeWidth] using stepW.first)
  obtain ⟨home₁, hLoc₁⟩ :=
    LocAt.memView (c := { d.st with flatState := d.fst₁ }) (p :=
      ⟨.ref d.exclusive d.target, d.basePath, .mem d.addr d.off⟩)
      (by simpa [locEq, d.tyEq] using d.foundBase.at_)
  obtain ⟨val, bytes, pv⟩ := inv₁.pathValue_view hLoc₁.homeEq
  have hEnc := pv.enc
  rw [← Option.some.inj (d.getRef.symm.trans pv.get), hLoc₁.tyEq] at hEnc
  obtain ⟨w, hw, hBytesEq⟩ := by simpa only [Ty.encodeIn, Option.map_eq_some_iff] using hEnc
  obtain ⟨home, hTgt⟩ := DerefStep.refTarget (d := d) hw
  have hPosW : 0 < width.bytes := _root_.Millipede.Core.Width.bytes_pos width
  have hAddrEq : (d.fst₁.frame.slots d.addr).toNat + d.off = home₁.addr :=
    hLoc₁.addrEq (by simpa [Ty.size, Ty.shape] using hPosW)
  have hAtAddr : effectiveAddr (d.fst₁.frame.slots d.addr) d.off = home₁.addr := by
    have hFits := pv.fits
    rw [hLoc₁.tyEq] at hFits
    rw [effectiveAddr_of_fits (size := width.bytes) hPosW
        (by simpa [Ty.size, Ty.shape, hAddrEq] using hFits),
      hAddrEq]
  have hLoadedWord :
    BitVec.ofNat width.bits (d.fst₁.mem.readNat home₁.addr rW.val.bytes) =
      BitVec.ofNat width.bits home.addr :=
    readNat_natBytes_word wAccBytes (by simpa [← hBytesEq, hTgt.addrEq] using pv.read)
  have grows : d.st.alloc.nextSlot ≤ rW.mid.nextSlot := by simpa [hMidW] using d.growBase.slots
  have temp := allocated_temp d.inv.allocated grows
  have hFitsTgt := (inv₁.pathValue hTgt.homeEq).1
  refine ⟨?_, hTgt.writable⟩
  rw [← hResEq, ← hMidEq, hMidT, hSlotEq]
  refine
    ⟨_,
      d.foundBase.reach.seq
        (Reaches.load hAtAddr
          (by
            simpa [hLoc₁.tyEq, Ty.size, Ty.shape, wAccBytes] using inv₁.homeReadable hLoc₁.homeEq)),
      d.foundBase.fresh.trans (OnlyFresh.set grows _),
      ⟨home, hTgt.homeEq, hTgt.tyEq, fun pos => by
        dsimp only at pos ⊢
        rw [← hTgt.tyEq] at pos
        simp only [Frame.set_slots, ↓reduceIte, hLoadedWord, BitVec.toNat_ofNat, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega), by simp [Frame.set_slots, hLoadedWord], fun c hc ht =>
        absurd ht (temp.1 c hc)⟩,
      fun m hm => by
      simp only [locSlots, List.mem_singleton] at hm
      subst hm
      exact ⟨Nat.lt_succ_self _, temp.2⟩⟩

/-- Dereferencing a reference kept in a slot reuses that slot directly. -/
private theorem found_deref_slot {width : Width} (d : DerefStep width)
    (locEq : d.rBase.val.loc = .slot d.addr)
    (hRest :
      (pure (Resolved.mk d.rBase.val.code (.mem d.addr 0) d.target) : M Resolved) d.rBase.mid =
        .ok (d.res.val, d.res.mid)) :
    (∃ fst',
        PlaceFound d.st.run d.st.scope d.st.alloc d.res.mid d.res.val d.st.flatState fst' d.path) ∧
      (d.exclusive = true → RootWritable d.st.run d.st.scope d.path) := by
  obtain ⟨hResEq, hMidEq⟩ := M.pure_ok.1 hRest
  obtain ⟨c, cl⟩ :=
    LocAt.cellView (c := { d.st with flatState := d.fst₁ }) (p :=
      ⟨d.rBase.val.ty, d.basePath, d.rBase.val.loc⟩) (by simp [locEq]) d.foundBase.at_
  have hPlaceEq : Place.slot d.addr = c.place :=
    Option.some.inj (by simpa [locEq, cellPlaceOf] using cl.placeEq)
  obtain ⟨val, hGet, hRoot⟩ := d.inv.rootHolds cl.cellEq
  have hValEq : val = .ref d.path := by
    rw [← Path.eq_root cl.selEmpty] at hGet
    exact Option.some.inj (hGet.symm.trans d.getRef)
  simp only [Holds, ← hPlaceEq, cl.tyEq, d.tyEq, hValEq] at hRoot
  obtain ⟨_, w, hW⟩ := hRoot
  obtain ⟨home, hTgt⟩ := DerefStep.refTarget (d := d) hW.1
  have inN : d.addr ∈ c.slots := by simp only [Cell.slots, ← hPlaceEq, List.mem_singleton]
  have hSlot1 : d.fst₁.frame.slots d.addr = BitVec.ofNat width.bits home.addr := by
    have hLtN :=
      (d.inv.allocated.slots d.addr
          (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? (cellAt_index cl.cellEq).2, inN⟩)).1
    rw [d.foundBase.fresh.slots d.addr hLtN, hW.2, hTgt.addrEq]
  have hFitsTgt := ((d.foundBase.fresh.inv d.inv).pathValue hTgt.homeEq).1
  rw [← hResEq, ← hMidEq]
  exact
    ⟨⟨d.fst₁, d.foundBase.reach, d.foundBase.fresh,
        ⟨home, hTgt.homeEq, hTgt.tyEq, fun pos => by
          dsimp only at pos
          rw [← hTgt.tyEq] at pos
          rw [hSlot1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_zero], by
          simpa using hSlot1, fun cell hCell inCell => by
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hCell
          have hi := (cellAt_index cl.cellEq).2
          by_cases same : (cellsOf d.st.run d.st.scope).length - 1 - d.basePath.root = j
          · rw [same, hj] at hi
            cases hi
            simp [Cell.isRef, cl.tyEq, d.tyEq]
          · exact absurd inCell (slots_apart d.inv.slots ⟨same, hi, hj⟩ inN)⟩,
        by simpa [locEq, locSlots] using d.foundBase.below⟩,
      hTgt.writable⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
private theorem found_deref {width : Width} {cs : CheckState width} {base : Core.Place}
    (inv : Inv cs.st.run cs.st.scope cs.st.alloc cs.st.state cs.st.flatState)
    (ih : BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState base) :
    BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState
      (.deref base) := by
  intro r mid t path ⟨low, typed, resolved⟩
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using low)
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> (try split at resolved) <;>
    simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb _ target' hv
  subst resolved
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  have hBase := ih ⟨stepBase.first, tb, hb⟩
  obtain ⟨fst₁, fb⟩ := hBase.found
  have rest := stepBase.next
  cases hTy : rBase.val.ty with
  | ref ex target =>
    have hTy₁ := hBase.ty
    rw [hTy] at rest hTy₁
    subst hTy₁
    obtain rfl : target = t := by simpa only [pure, Except.pure, Except.ok.injEq] using typed
    have wderef :
      (ex = true → RootWritable cs.st.run cs.st.scope target') →
        Check.placeWritable cs.ctx (.deref base) = .ok true →
        RootWritable cs.st.run cs.st.scope target' :=
      fun wr w => by
      simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w
      obtain ⟨_, ⟨⟩, w⟩ := w
      exact wr (Except.ok.inj w)
    cases hLoc : rBase.val.loc with
    | slot n =>
      rw [hLoc] at rest
      obtain ⟨hFound, hWr⟩ :=
        found_deref_slot
          ⟨cs.st, rBase, ⟨r, mid⟩, fst₁, bp, target', ex, target, n, 0, inv,
            grows_resolve stepBase.first, fb, hTy, hv⟩
          hLoc rest
      exact ⟨by rw [← (M.pure_ok.1 rest).1], hFound, wderef hWr⟩
    | mem a o =>
      rw [hLoc] at rest
      obtain ⟨hFound, hWr⟩ :=
        found_deref_mem
          ⟨cs.st, rBase, ⟨r, mid⟩, fst₁, bp, target', ex, target, a, o, inv,
            grows_resolve stepBase.first, fb, hTy, hv⟩
          hLoc rest
      obtain ⟨_, sW⟩ := BindStep.of_bind rest
      obtain ⟨_, sT⟩ := BindStep.of_bind sW.next
      exact ⟨by rw [← (M.pure_ok.1 sT.next).1], hFound, wderef hWr⟩
    | none
    | pair _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-! ## Unified dynamic indexing -/

/-- The monadic tail of `resolvePlace (.index base i)` after resolving `base` and `i`. -/
private def indexRestM (scope : Scope) (rBase : Resolved) (idxAtom : Atom)
    (rIdx : Flat.Stmt × Flat.Operand) : M Resolved :=
  match rBase.ty, rBase.loc with
  | .arr elem _, .mem a o =>
    match idxAtom with
    | .lit _ v => pure (Resolved.mk rBase.code (.mem a (o + v * elem.size scope.width)) elem)
    | _ => do
      let (acode, tSlot) ← indexAddr (.slot a) rIdx.2 (elem.size scope.width)
      pure (Resolved.mk (seqs [rBase.code, rIdx.1, acode]) (.mem tSlot o) elem)
  | .slice _ elem, .pair f => do
    let (acode, tSlot) ← indexAddr (.slot f) rIdx.2 (elem.size scope.width)
    pure (Resolved.mk (seqs [rBase.code, rIdx.1, acode]) (.mem tSlot 0) elem)
  | _, _ => refuse "an index into a value that is not an array or a slice"

/-- Shared context and evidence after resolving the base place and index atom in `found_index`.
This is a mix of indexing state and proof evidence. -/
private structure IndexReady (width : Width) where
  /-- simulation state and checker context -/
  cs : CheckState width
  /-- base place expression -/
  base : Core.Place
  /-- index atom -/
  idxAtom : Atom
  /-- resolved base place and allocator -/
  rBase : BindRes Resolved
  /-- lowered index atom and allocator -/
  rIdx : BindRes (Flat.Stmt × Flat.Operand)
  /-- resulting resolved place and allocator -/
  res : BindRes Resolved
  /-- Flat state after resolving `base` -/
  fst₁ : Flat.State width.bits
  /-- Flat state after evaluating `idxAtom` -/
  fst₂ : Flat.State width.bits
  /-- base path -/
  basePath : Path
  /-- evaluated index -/
  idxVal : Nat
  /-- resulting element path -/
  path : Path
  /-- invariant at `cs.st` -/
  inv : Inv cs.st.run cs.st.scope cs.st.alloc cs.st.state cs.st.flatState
  /-- base place resolved -/
  foundBase :
    PlaceFound cs.st.run cs.st.scope cs.st.alloc rBase.mid rBase.val cs.st.flatState fst₁ basePath
  /-- base place type-checked -/
  typedBase : Check.placeTy cs.ctx base = .ok rBase.val.ty
  /-- base writability transfers -/
  writableBase :
    Check.placeWritable cs.ctx base = .ok true → RootWritable cs.st.run cs.st.scope basePath
  /-- allocator grew from initial to `rBase.mid` -/
  growBase : Alloc.Grows cs.st.alloc rBase.mid
  /-- index atom ran as a `FreshPhase` -/
  idxRun :
    FreshPhaseRun cs.st.run.flat rBase.mid rIdx.mid rIdx.val.1
      (fun fst' => rIdx.val.2.eval fst'.frame = BitVec.ofNat width.bits idxVal) fst₁ fst₂
  /-- index operand reads only slots below `rIdx.mid` -/
  iopBelow : ∀ k, rIdx.val.2 = .slot k → k < rIdx.mid.nextSlot
  /-- index atom evaluates to `idxVal` in Core -/
  evalIdx : Atom.evalScalar width cs.st.state.cells .usize idxAtom = some idxVal
  /-- Core index resolution succeeded -/
  resolved :
    (match cs.st.state.get basePath with
      | some (.agg elems) =>
        if idxVal < elems.length then some { basePath with sel := basePath.sel ++ [idxVal] }
        else none
      | some (.slice arr start len) =>
        if idxVal < len then some { arr with sel := arr.sel ++ [start + idxVal] } else none
      | _ => none) =
      some path
  /-- lowering continuation after evaluating the index atom -/
  hRest : indexRestM cs.st.scope rBase.val idxAtom rIdx.val rIdx.mid = .ok (res.val, res.mid)

/-- Inputs and proof obligations for the shared dynamic-index address computation of array and
slice indexing. This is a mix of indexing state and proof evidence. -/
private structure IndexMem (width : Width) where
  /-- enclosing resolved-base and index-atom state -/
  ready : IndexReady width
  /-- lowered `indexAddr` result and allocator after it -/
  rAddr : BindRes (Flat.Stmt × Nat)
  /-- element type -/
  elem : Ty
  /-- resulting element path -/
  path' : Path
  /-- whether the element home is writable -/
  writable : Bool
  /-- base address slot -/
  baseSlot : Nat
  /-- constant byte offset added to `baseSlot` -/
  off : Nat
  /-- base element address in memory -/
  baseAddr : Nat
  /-- base slot is below `ready.rBase.mid` -/
  baseBelow : baseSlot < ready.rBase.mid.nextSlot
  /-- `indexAddr` lowered to `rAddr` -/
  addrOk :
    indexAddr (.slot baseSlot) ready.rIdx.val.2 (Ty.size width elem) ready.rIdx.mid =
      .ok (rAddr.val, rAddr.mid)
  /-- non-wrapping base address when element has bytes -/
  addrEq : 0 < Ty.size width elem → (ready.fst₁.frame.slots baseSlot).toNat + off = baseAddr
  /-- wrapping base address word -/
  wordEq :
    ready.fst₁.frame.slots baseSlot + BitVec.ofNat width.bits off = BitVec.ofNat width.bits baseAddr
  /-- resulting path maps to the indexed element home -/
  newHome :
    homeIn ready.cs.st.run ready.cs.st.scope path' =
      some ⟨baseAddr + ready.idxVal * Ty.size width elem, elem, writable⟩

/-- Unified dynamic indexing law: combines base resolution, index evaluation, and
`FreshPhase.of_indexAddr` into a `PlaceFound` for both arrays and slices. -/
private theorem found_index_mem {width : Width} (s : IndexMem width) :
    ∃ fst₃,
      PlaceFound s.ready.cs.st.run s.ready.cs.st.scope s.ready.cs.st.alloc s.rAddr.mid
        ⟨seqs [s.ready.rBase.val.code, s.ready.rIdx.val.1, s.rAddr.val.1], .mem s.rAddr.val.2 s.off,
          s.elem⟩
        s.ready.cs.st.flatState fst₃ s.path' := by
  have fits := (s.ready.inv.pathValue s.newHome).1
  simp only at fits
  have hFits :
    s.baseAddr + s.ready.idxVal * Ty.size width s.elem + Ty.size width s.elem ≤ 2 ^ width.bits :=
    fits
  have hSlotBnd :=
    indexAddr_slot (op := ⟨.slot s.baseSlot, s.ready.rIdx.val.2, Ty.size width s.elem⟩) s.addrOk
  have hReads :
    ∀ k,
      (Flat.Operand.slot s.baseSlot = .slot k ∨ s.ready.rIdx.val.2 = .slot k) →
        k < s.ready.rIdx.mid.nextSlot :=
    fun k hk =>
    hk.elim
      (fun h => by
        cases h
        exact Nat.lt_of_lt_of_le s.baseBelow s.ready.idxRun.grows.slots)
      (s.ready.iopBelow k)
  obtain ⟨fst₃, run₃⟩ :=
    FreshPhase.of_indexAddr (c :=
      { s.ready.cs.st with
        alloc := s.ready.rIdx.mid, flatState := s.ready.fst₂ })
      (op := ⟨.slot s.baseSlot, s.ready.rIdx.val.2, Ty.size width s.elem⟩) s.addrOk hReads
  have value := run₃.post
  rw [Operand.eval_slot, s.ready.idxRun.fresh.slots s.baseSlot s.baseBelow,
    s.ready.idxRun.post] at value
  have tmp :=
    allocated_temp s.ready.inv.allocated
      (Nat.le_trans (s.ready.growBase.trans s.ready.idxRun.grows).slots hSlotBnd.1)
  have fresh := s.ready.foundBase.fresh.trans (s.ready.idxRun.fresh.mono s.ready.growBase.slots)
  refine
    ⟨fst₃,
      Reaches.seqs_cons s.ready.foundBase.reach
        (Reaches.seqs_cons s.ready.idxRun.reaches run₃.reaches),
      fresh.trans (run₃.fresh.mono (s.ready.growBase.trans s.ready.idxRun.grows).slots),
      ⟨_, s.newHome, rfl, fun pos => ?_, ?_, fun c hc ht => absurd ht (tmp.1 c hc)⟩, fun m hm => ?_⟩
  · have hBase := s.addrEq pos
    have hPos : 0 < Ty.size width s.elem := pos
    simp only [value, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
      Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [value, BitVec.ofNat_add, ← s.wordEq, BitVec.ofNat_mul]
    ac_rfl
  · simp only [locSlots, List.mem_singleton] at hm
    subst hm
    exact ⟨hSlotBnd.2, tmp.2⟩

/-- Array branch of `found_index`, dispatching literal indices to `LocAt.stepOffset` and dynamic
indices to `found_index_mem`. -/
private theorem found_index_arr {width : Width} {t : Ty} (b : IndexReady width)
    (hTy : ∃ n, b.rBase.val.ty = .arr t n) :
    Found b.cs.st.run b.cs.st.scope b.cs.ctx b.cs.st.alloc b.res.mid b.cs.st.flatState
      (.index b.base b.idxAtom) b.res.val t b.path := by
  obtain ⟨count, hTy⟩ := hTy
  have hRest := b.hRest
  cases hLoc : b.rBase.val.loc with
  | none
  | slot _
  | pair _ => simp only [indexRestM, hTy, hLoc, M.refuse_ok] at hRest
  | mem a o =>
    simp only [indexRestM, hTy, hLoc, b.inv.scopeWidth] at hRest
    let c₁ : InvStateCtx width := { b.cs.st with flatState := b.fst₁ }
    let p₁ : PlaceLoc := ⟨.arr t count, b.basePath, .mem a o⟩
    have hAt : LocAt c₁.run c₁.scope c₁.flatState p₁.ty p₁.path (.mem a o) := by
      simpa [c₁, p₁, hTy, hLoc] using b.foundBase.at_
    obtain ⟨home, hMem⟩ := LocAt.memView (c := c₁) (p := p₁) hAt
    dsimp only [c₁, p₁] at hMem
    obtain ⟨elems, hGet, hLen⟩ := LocAt.asArr (c := c₁) (p := p₁) (b.foundBase.fresh.inv b.inv) hAt
    have hRes := b.resolved
    simp only [show b.cs.st.state.get b.basePath = some (.agg elems) from hGet] at hRes
    split at hRes <;> simp only [reduceCtorEq, Option.some.injEq] at hRes
    have hIvLt : b.idxVal < count := by omega
    have wb :
      Check.placeWritable b.cs.ctx (.index b.base b.idxAtom) = .ok true →
        RootWritable b.cs.st.run b.cs.st.scope b.basePath :=
      fun w =>
      b.writableBase (by simpa [Check.placeWritable, b.typedBase, hTy, except_bind_ok] using w)
    cases hAtom : b.idxAtom with
    | lit ty v =>
      rw [hAtom] at hRest
      obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 hRest
      obtain rfl : v = b.idxVal := by
        have hev := Atom.evalScalar_eval b.evalIdx
        simp only [hAtom, Atom.eval] at hev
        split at hev <;> cases hev
        rfl
      have hStep :=
        LocAt.stepOffset (c := c₁) (p := p₁) (step := ⟨b.idxVal, b.idxVal * t.size width, t⟩) hAt
          fun _ => by simp only [p₁, selAddr, hIvLt, ↓reduceIte]
      rw [← hRes, ← hREq, ← hMidEq]
      exact
        ⟨rfl,
          ⟨b.fst₁, b.foundBase.reach, b.foundBase.fresh, hStep, fun m hm =>
            let hBel := b.foundBase.below m (by simpa only [hLoc, locSlots] using hm)
            ⟨Nat.lt_of_lt_of_le hBel.1 b.idxRun.grows.slots, hBel.2⟩⟩,
          wb⟩
    | unit
    | var _ =>
      rw [hAtom] at hRest
      obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind hRest
      obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 stepAddr.next
      rw [← hRes, ← hREq, ← hMidEq]
      exact
        ⟨rfl,
          found_index_mem
            ⟨b, rAddr, t, { b.basePath with sel := b.basePath.sel ++ [b.idxVal] }, home.writable, a,
              o, home.addr, (b.foundBase.below a (by simp [hLoc, locSlots])).1, stepAddr.first,
              fun pos =>
              hMem.addrEq (by simp [Ty.size, Ty.shape, Nat.mul_pos (show 0 < count by omega) pos]),
              hMem.wordEq, by simp [homeIn_snoc hMem.homeEq, hMem.tyEq, selAddr, hIvLt]⟩,
          wb⟩

/-- Slice branch of `found_index`, extracting the slice view via `LocAt.asSlice` and delegating
to `found_index_mem`. -/
private theorem found_index_slice {width : Width} {t : Ty} (b : IndexReady width)
    (hTy : ∃ ex, b.rBase.val.ty = .slice ex t) :
    Found b.cs.st.run b.cs.st.scope b.cs.ctx b.cs.st.alloc b.res.mid b.cs.st.flatState
      (.index b.base b.idxAtom) b.res.val t b.path := by
  obtain ⟨ex, hTy⟩ := hTy
  have hRest := b.hRest
  cases hLoc : b.rBase.val.loc with
  | none
  | slot _
  | mem _ _ => simp only [indexRestM, hTy, hLoc, M.refuse_ok] at hRest
  | pair f =>
    simp only [indexRestM, hTy, hLoc] at hRest
    obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind hRest
    obtain ⟨hREq, hMidEq⟩ := M.pure_ok.1 stepAddr.next
    have addrOk := stepAddr.first
    rw [b.inv.scopeWidth] at addrOk
    obtain ⟨sv⟩ :=
      LocAt.asSlice (c := { b.cs.st with flatState := b.fst₁ }) (p :=
        ⟨.slice ex t, b.basePath, .pair f⟩) (b.foundBase.fresh.inv b.inv)
        (by simpa [hTy, hLoc] using b.foundBase.at_)
    have hRes := b.resolved
    simp only [show b.cs.st.state.get b.basePath = some (.slice sv.array sv.start sv.len) from
          sv.getEq] at hRes
    split at hRes <;> simp only [reduceCtorEq, Option.some.injEq] at hRes
    have hIvLt : b.idxVal < sv.len := ‹_›
    have hIn := sv.inside
    have newHome :
      homeIn b.cs.st.run b.cs.st.scope
          { sv.array with sel := sv.array.sel ++ [sv.start + b.idxVal] } =
        some
          ⟨sv.home.addr + sv.start * Ty.size width t + b.idxVal * Ty.size width t, t,
            sv.home.writable⟩ := by
      simp only [homeIn_snoc sv.homeEq, sv.tyEq, selAddr,
        show sv.start + b.idxVal < sv.count by omega, ↓reduceIte, Option.map_some, Nat.add_mul,
        Nat.add_assoc]
    have hFits :
      sv.home.addr + sv.start * Ty.size width t + b.idxVal * Ty.size width t + Ty.size width t ≤
        2 ^ width.bits :=
      (b.inv.pathValue newHome).1
    rw [← hREq, ← hMidEq, ← hRes]
    refine
      ⟨rfl,
        found_index_mem
          ⟨b, rAddr, t, { sv.array with sel := sv.array.sel ++ [sv.start + b.idxVal] },
            sv.home.writable, f, 0, sv.home.addr + sv.start * Ty.size width t,
            Nat.lt_of_lt_of_le sv.slotBelow b.growBase.slots, addrOk, fun pos => by
            have hPos : 0 < Ty.size width t := pos
            rw [sv.ptrVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rfl, by simpa only [BitVec.add_zero] using sv.ptrVal, newHome⟩,
        fun w => ?_⟩
    obtain ⟨cell', hc', hWrEq⟩ := homeIn_rootCell sv.homeEq
    simp only [Check.placeWritable, b.typedBase, hTy, except_bind_ok, pure, Except.pure] at w
    obtain ⟨_, ⟨⟩, w⟩ := w
    have hWr := sv.writable
    simp only [Except.ok.inj w, Bool.not_true, Bool.false_or] at hWr
    exact ⟨cell', hc', by simpa [hWrEq] using hWr⟩

/-- An index resolves to the element's address, computed from the address of the array, or the
address of a slice's first element, by `indexAddr`. -/
private theorem found_index {width : Width} {cs : CheckState width} {base : Core.Place}
    (inv : Inv cs.st.run cs.st.scope cs.st.alloc cs.st.state cs.st.flatState)
    (ih : BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState base)
    (i : Atom) :
    BaseFound cs.st.run cs.st.scope cs.ctx cs.st.state cs.st.alloc cs.st.flatState
      (.index base i) := by
  intro r mid t path ⟨lowered, typed, resolved⟩
  obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using lowered)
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
  rw [inv.scopeWidth] at hi
  have inv₁ := (fb.fresh.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fst₂, idxRun⟩ := by
    simpa only [Scalar.word_of_ne width (s := .usize) (by decide)] using
      FreshPhase.of_atomOperand inv₁ stepIdx.first (Atom.evalScalar_eval hi)
  let hReq : IndexReady width :=
    ⟨cs, base, i, rBase, rIdx, ⟨r, mid⟩, fst₁, fst₂, bp, iv, path, inv, fb, by rwa [hTy₁],
      hBase.writable, g₁, idxRun, fun k hk => by
      have hStep := stepIdx.first
      rw [show rIdx.val = (rIdx.val.1, .slot k) from Prod.ext rfl hk] at hStep
      exact
        atomOperand_below (c :=
          { cs.st with
            alloc := rBase.mid, flatState := fst₁ })
          inv₁ ⟨i, rIdx.val.1, k, rIdx.mid⟩ hStep,
      hi, resolved, stepIdx.next⟩
  rcases hShape with ⟨n, rfl⟩ | ⟨ex, rfl⟩
  · exact found_index_arr hReq ⟨n, hTy₁⟩
  · exact found_index_slice hReq ⟨ex, hTy₁⟩

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
public theorem resolvePlace_found {width : Width} {c : InvStateCtx width} {ctx : Check.Ctx}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (agrees : Agrees c.scope ctx) :
    ∀ p : Core.Place, BaseFound c.run c.scope ctx c.state c.alloc c.flatState p
  | .var idx => found_var (cs := ⟨c, ctx⟩) inv agrees idx
  | .field base k => found_field (cs := ⟨c, ctx⟩) inv (resolvePlace_found inv agrees base) k
  | .index base i => found_index (cs := ⟨c, ctx⟩) inv (resolvePlace_found inv agrees base) i
  | .deref base => found_deref (cs := ⟨c, ctx⟩) inv (resolvePlace_found inv agrees base)

/-- Query parameters for resolving a Core place via `Before.placeFound`. This is data. -/
public structure PlaceQuery where
  /-- Core place being resolved -/
  place : Core.Place
  /-- resolved Flat place descriptor -/
  res : Resolved
  /-- allocator state after `resolvePlace` -/
  mid : Alloc
  /-- checked type of `place` -/
  ty : Ty
  /-- Core path resolved for `place` -/
  path : Path

/-- Proof obligations for `Before.placeFound`. This is proof-only evidence. -/
public structure PlaceQueryOk {width : Width} (c : BeforeCtx width) (q : PlaceQuery) : Prop where
  /-- `resolvePlace` lowered `q.place` -/
  lowered : resolvePlace c.low.scope q.place c.low.before = .ok (q.res, q.mid)
  /-- `q.place` type-checks to `q.ty` -/
  typed : Check.placeTy c.chk.ctx q.place = .ok q.ty
  /-- `q.place` resolves to `q.path` before the tick -/
  resolved : q.place.resolve c.run.core.width c.state = some q.path

/-- A term on a place resolves the place after its tick as `resolvePlace_found` says, when Core
resolves it before the tick. The proof delegates to `resolvePlace_found` after transporting the
Core resolution across `st.tick`. -/
public theorem Before.placeFound {width : Width} {c : BeforeCtx width} {q : PlaceQuery}
    (before : Before c.run c.low c.chk c.exp c.state c.flatState) (ok : PlaceQueryOk c q) :
    Found c.run c.low.scope c.chk.ctx c.low.before q.mid
      { c.flatState with cost := c.flatState.cost + 1 } q.place q.res q.ty q.path :=
  resolvePlace_found (c :=
    ⟨c.run, c.low.scope, c.low.before, c.state.tick,
      { c.flatState with cost := c.flatState.cost + 1 }⟩)
    before.inv.tick before.agrees q.place
    ⟨ok.lowered, ok.typed, by
      have resolved := ok.resolved
      rw [before.inv.runOk.coreWidth] at resolved
      rw [before.inv.scopeWidth]
      exact (Core.Place.resolve_addSteps _ c.state 1 q.place).trans resolved⟩

/-! ## Reading a place -/

/-- Query and proof obligations for proving that a pre-existing slot returned by `resolvePlace`
belongs to a scope cell. This is a mix of query data and proof evidence. -/
private structure OldSlot (width : Width) (p : Core.Place) where
  /-- run parameters -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- slot being checked -/
  slot : Nat
  /-- allocator before `resolvePlace` -/
  alloc : Alloc
  /-- resolved place and post-allocator -/
  res : BindRes Resolved
  /-- scope width matches `width` -/
  scopeW : scope.width = width
  /-- `resolvePlace` succeeded -/
  resolved : resolvePlace scope p alloc = .ok (res.val, res.mid)
  /-- `slot` appears in `res.val.loc` -/
  inLoc : slot ∈ locSlots res.val.loc
  /-- `slot` was allocated before `resolvePlace` -/
  ltBefore : slot < alloc.nextSlot

/-- Variable case of `resolvePlace_old_slot`. -/
private theorem resolvePlace_old_slot_var {width : Width} {idx : Nat}
    (q : OldSlot width (.var idx)) : ∃ c ∈ cellsOf q.run q.scope, q.slot ∈ c.slots := by
  have hq := q.resolved
  have hIn := q.inLoc
  cases hv : q.scope.vars[idx]? with
  | none => simp [resolvePlace, hv] at hq
  | some var =>
    cases home : var.home with
    | frame _ =>
      simp only [resolvePlace, hv, home] at hq
      obtain ⟨r1, step1⟩ := BindStep.of_bind hq
      rw [← (M.pure_ok.1 step1.next).1, (freshSlot_ok.1 step1.first).1] at hIn
      simp only [locSlots, List.mem_singleton] at hIn
      have := q.ltBefore
      omega
    | none
    | slot _ =>
      have hNonFrame : ∀ off, var.home ≠ .frame off := fun _ h => by simp [home] at h
      rw [resolvePlace_var_inPlace hv hNonFrame, Except.ok.injEq, Prod.mk.injEq] at hq
      rw [← hq.1, q.scopeW] at hIn
      exact
        ⟨varCell width q.run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), by
          rwa [← inPlaceLoc_slots width q.run.dataAddr var hNonFrame]⟩

/-- Builds an `OldSlot` query for a sub-place sharing the same slot and pre-allocator. -/
private def OldSlot.forBase {width : Width} {p : Core.Place} (q : OldSlot width p)
    (base : Core.Place) (rBase : BindRes Resolved)
    (hRes : resolvePlace q.scope base q.alloc = .ok (rBase.val, rBase.mid))
    (hIn : q.slot ∈ locSlots rBase.val.loc) : OldSlot width base :=
  ⟨q.run, q.scope, q.slot, q.alloc, rBase, q.scopeW, hRes, hIn, q.ltBefore⟩

/-- Any slot in `resolvePlace`'s output that was already allocated before `resolvePlace` belongs
to a cell in `cellsOf`. -/
private theorem resolvePlace_old_slot {width : Width} :
    ∀ (p : Core.Place) (q : OldSlot width p), ∃ c ∈ cellsOf q.run q.scope, q.slot ∈ c.slots
  | .var idx, q => resolvePlace_old_slot_var q
  | .deref base, q => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using q.resolved)
    have rest := stepBase.next
    have hIn := q.inLoc
    cases hTy : rBase.val.ty <;> rw [hTy] at rest <;> try simp only [M.refuse_ok] at rest
    cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest
    · rw [← (M.pure_ok.1 rest).1] at hIn
      exact
        resolvePlace_old_slot base
          (q.forBase base rBase stepBase.first (by simpa [hLoc, locSlots] using hIn))
    · obtain ⟨rW, stepW⟩ := BindStep.of_bind rest
      obtain ⟨rT, stepT⟩ := BindStep.of_bind stepW.next
      rw [← (M.pure_ok.1 stepT.next).1, (freshSlot_ok.1 stepT.first).1,
        (accessOf_ok stepW.first).2] at hIn
      simp only [locSlots, List.mem_singleton] at hIn
      have := (grows_resolve stepBase.first).slots
      have := q.ltBefore
      omega
  | .field base k, q => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using q.resolved)
    have rest := stepBase.next
    have hIn := q.inLoc
    cases hTy : rBase.val.ty <;> rw [hTy] at rest <;> try simp only [M.refuse_ok] at rest
    cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest
    rename_i fields _ _ _
    cases hget : fields.get? k <;> cases hoff : (TyList.fieldOffsets q.scope.width fields)[k]? <;>
      simp only [hget, hoff, M.refuse_ok] at rest
    rw [← (M.pure_ok.1 rest).1] at hIn
    exact
      resolvePlace_old_slot base
        (q.forBase base rBase stepBase.first (by simpa [hLoc, locSlots] using hIn))
  | .index base i, q => by
    obtain ⟨rBase, stepBase⟩ := BindStep.of_bind (by simpa only [resolvePlace] using q.resolved)
    obtain ⟨rIdx, stepIdx⟩ := BindStep.of_bind stepBase.next
    have g₁₂ := ((grows_resolve stepBase.first).trans (grows_atomOp stepIdx.first)).slots
    have hLt := q.ltBefore
    have rest := stepIdx.next
    have hIn := q.inLoc
    cases hTy : rBase.val.ty <;> rw [hTy] at rest <;> try simp only [M.refuse_ok] at rest
    all_goals
      cases hLoc : rBase.val.loc <;> rw [hLoc] at rest <;> try simp only [M.refuse_ok] at rest
    all_goals cases i
    all_goals
      first
      | ( rw [← (M.pure_ok.1 rest).1] at hIn
          exact
            resolvePlace_old_slot base
              (q.forBase base rBase stepBase.first (by simpa [hLoc, locSlots] using hIn)))
      | ( obtain ⟨rAddr, stepAddr⟩ := BindStep.of_bind rest
          have hge : rIdx.mid.nextSlot ≤ rAddr.1.2 :=
            (indexAddr_slot (op := ⟨_, _, _⟩) stepAddr.first).1
          rw [← (M.pure_ok.1 stepAddr.next).1] at hIn
          simp only [locSlots, List.mem_singleton] at hIn
          omega)

/-- Source expression that `lowerExp (.read p)` passes to `copy` for a resolved place. -/
private def readSrc (width : Width) (r : Resolved) : Src :=
  match r.loc with
  | .pair n => if Ty.isWide width r.ty then .wide (.slot n) (.slot (n + 1)) else .pair n
  | loc => loc.src

/-- Context for building `CopyReady` from a resolved place in `read_sim`. This is data. -/
private structure ReadCopyCtx (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
  /-- Flat state after resolving the place -/
  fst₁ : Flat.State width.bits
  /-- place being read -/
  place : Core.Place
  /-- resolved place and post-allocator -/
  res : BindRes Resolved
  /-- value read from the place -/
  val : Val

/-- Builds `CopyReady` for `readSrc width c.res.val`, handling wide-scalar pair locations and
ordinary locations uniformly. -/
private theorem read_copyReady {width : Width} {c : ReadCopyCtx width}
    (hStart :
      TermStart c.base.run c.base.low.scope c.base.low.before c.base.low.after c.base.state.tick
        { c.base.flatState with cost := c.base.flatState.cost + 1 } c.res.val.ty c.base.low.dest)
    (hRes : resolvePlace c.base.low.scope c.place c.base.low.before = .ok (c.res.val, c.res.mid))
    (src : SrcOk c.base.run c.base.low.scope c.res.mid c.fst₁ c.res.val.ty c.val c.res.val.loc.src)
    (ready :
      StoreReady c.base.run c.base.low.scope c.res.mid c.base.state.tick c.fst₁ c.res.val.ty
        c.base.low.dest) :
    CopyReady (homeIn c.base.run c.base.low.scope) c.res.mid c.res.mid c.fst₁ c.res.val.ty c.val
      (readSrc width c.res.val) c.base.low.dest := by
  have pairApart :
    (∀ lo hi g, c.res.val.loc.src = .wide lo hi → c.base.low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.res.val.loc.src = .mem a o → c.base.low.dest = .pair g → a ≠ g) :=
    ⟨fun _ _ _ h _ => by cases hL : c.res.val.loc <;> simp [hL, Loc.src] at h,
      fun a o g hs hd heq => by
      subst heq
      have haIn : a ∈ locSlots c.res.val.loc := by
        cases hr : c.res.val.loc <;> simp [hr, Loc.src] at hs <;> simp [hs.1, locSlots]
      obtain ⟨d, hd', hmem⟩ :=
        resolvePlace_old_slot c.place
          ⟨c.base.run, c.base.low.scope, a, c.base.low.before, c.res, hStart.inv.scopeWidth, hRes,
            haIn, (hStart.dest.below a (by simp [hd, destSlots])).1⟩
      exact hStart.dest.fresh.1 a (by simp [hd, destSlots]) d hd' hmem⟩
  cases hLoc : c.res.val.loc with
  | none
  | slot _
  | mem _ _ =>
    rw [show readSrc width c.res.val = c.res.val.loc.src by simp [readSrc, hLoc]]
    exact src.copyReady ready pairApart
  | pair n =>
    by_cases hw : Ty.isWide width c.res.val.ty = true
    · rw [show readSrc width c.res.val = .wide (.slot n) (.slot (n + 1)) by
          simp [readSrc, hLoc, hw]]
      cases hTy : c.res.val.ty with
      | scalar s =>
        have holdsW := src.holds
        cases hVal : c.val with
        | scalar s' num =>
          simp only [hLoc, hTy, hVal, Loc.src, SrcAt, Holds] at holdsW
          obtain ⟨rfl, hWide⟩ := holdsW
          obtain ⟨-, hAdm, hWords⟩ := hWide
          obtain ⟨cell, hCell, hSlots⟩ := src.pairCell n (by simp [hLoc, Loc.src])
          let srcW :
            SrcOk c.base.run c.base.low.scope c.res.mid c.fst₁ (.scalar s) (.scalar s num)
              (.wide (.slot n) (.slot (n + 1))) :=
            ⟨⟨s, num, rfl, rfl, by simpa [hTy, Ty.isWide] using hw, hAdm, hWords.1, hWords.2⟩,
              (fun k hk => by
                simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
                rcases hk with rfl | rfl <;> exact src.below _ (by simp [hLoc, Loc.src, srcSlots])),
              (fun _ h => nomatch h), fun _ _ h => nomatch h⟩
          rw [hTy] at ready
          exact
            srcW.copyReady ready
              ⟨fun _ _ g h1 hd heq => by
                cases h1
                cases heq
                exact hStart.dest.fresh.1 (n + 1) (by simp [hd, destSlots]) cell hCell hSlots.2,
                fun _ _ _ h => nomatch h⟩
        | _ => simp only [hLoc, hTy, hVal, Loc.src, SrcAt, Holds] at holdsW
      | _ => simp [hTy, Ty.isWide] at hw
    · rw [show readSrc width c.res.val = c.res.val.loc.src by simp [readSrc, hLoc, hw, Loc.src]]
      exact src.copyReady ready pairApart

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
  have hFound :=
    Before.placeFound (c := ⟨run, low, chk, .read p, st, fst⟩) (q := ⟨p, rRes.val, rRes.mid, t, _⟩)
      before ⟨stepRes.first, typedP, ‹_›⟩
  dsimp only at hFound
  have hTyEq := hFound.ty
  subst hTyEq
  obtain ⟨fst₁, found⟩ := hFound.found
  have g₁ := grows_resolve stepRes.first
  have inv₁ := (found.fresh.inv before.inv.tick).realloc (before.inv.tick.allocated.grow g₁)
  obtain ⟨v', hGet', src⟩ :=
    LocAt.toSrc (c := ⟨run, low.scope, rRes.mid, st.tick, fst₁⟩) (p :=
      ⟨rRes.val.ty, _, rRes.val.loc⟩) inv₁ found.at_ found.below
  obtain rfl : v' = v := Option.some.inj (hGet'.symm.trans hget)
  have copyOk :
    copy width rRes.val.ty (readSrc width rRes.val) low.dest rRes.mid =
      .ok (rCp.val, low.after) := by
    have hCp := stepCp.first
    rw [hAfter, before.inv.scopeWidth] at hCp
    exact hCp
  have gCp :=
    grows_copy width rRes.val.ty (readSrc width rRes.val) low.dest rRes.mid rCp.val low.after copyOk
  rw [← lowCode]
  refine
    Before.storesCharged (c := ⟨run, low, chk, .read p, st, fst⟩) (s :=
      ⟨fst₁, rRes.val.ty, rRes.mid, v', .seq rRes.val.code rCp.val⟩) before
      ⟨chkTy.symm, found.fresh, g₁, gCp, fun unit => by
        have h := src.holds
        dsimp only at unit h
        rw [unit] at h
        exact h.unit⟩
      fun ready => ?_
  obtain ⟨fst₂, charged, hOut⟩ :=
    copy_stored (ctx := run.flat)
      (read_copyReady (c := ⟨⟨run, low, chk, st, fst⟩, fst₁, p, rRes, v'⟩)
        (Before.start (c := ⟨run, low, chk, .read p, st, fst⟩) before chkTy.symm) stepRes.first src
        ready)
      copyOk
  exact
    ⟨fst₂, charged, Nat.le_trans (Nat.le_add_left _ _) hOut.1, found.reach.seq hOut.2.1, hOut.2.2⟩

/-! ## The length of a place -/

/-- Context and proof obligations for finishing a `.len` expression by copying a `usize`
operand to the destination. This is a mix of simulation data and proof evidence. -/
private structure LenCopy (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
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
  /-- `Before` invariant -/
  before : Before base.run base.low base.chk (.len place) base.state base.flatState
  /-- allocator grew through `resolvePlace` -/
  growPlace : Alloc.Grows base.low.before mid
  /-- copy lowered to `copyCode` -/
  copyOk :
    copy base.low.scope.width .usize (.word op) base.low.dest mid = .ok (copyCode, base.low.after)
  /-- lowered code is `.tick 1` followed by `copyCode` -/
  codeEq : seqs [.tick 1, copyCode] = base.low.code
  /-- checked type is `some .usize` -/
  chkTy : base.chk.ty = some .usize
  /-- length fits in `usize` -/
  lenLt : lenVal < 2 ^ width.bits
  /-- operand reads only slots below `mid` -/
  opBelow : ∀ k, op = .slot k → k < mid.nextSlot
  /-- operand evaluates to `lenVal` -/
  opEval :
    op.eval { base.flatState with cost := base.flatState.cost + 1 }.frame =
      BitVec.ofNat width.bits lenVal

/-- Shared copy-and-finish step of `len_sim`. -/
private theorem len_sim_copy {width : Width} (c : LenCopy width) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value (.usize c.lenVal) c.base.state.tick)
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have gCp :=
    grows_copy c.base.low.scope.width .usize (.word c.op) c.base.low.dest c.mid c.copyCode
      c.base.low.after c.copyOk
  rw [← c.codeEq]
  refine
    Before.stores (c :=
      ⟨c.base.run, c.base.low, c.base.chk, .len c.place, c.base.state, c.base.flatState⟩) (s :=
      ⟨{ c.base.flatState with cost := c.base.flatState.cost + 1 }, .usize, c.mid, .usize c.lenVal,
        c.copyCode⟩)
      c.before ⟨c.chkTy, OnlyFresh.refl _ _, c.growPlace, gCp, by simp⟩ fun ready => ?_
  have copyOk := c.copyOk
  rw [c.before.inv.scopeWidth] at copyOk
  let src :
    SrcOk c.base.run c.base.low.scope c.mid
      { c.base.flatState with cost := c.base.flatState.cost + 1 } .usize (.usize c.lenVal)
      (.word c.op) :=
    ⟨⟨by simp [Ty.admits, Scalar.size, c.lenLt], c.lenVal, by simp [wordOf, Scalar.bytes],
        c.opEval⟩,
      fun k hk => by
      cases hOp : c.op <;> simp only [hOp, srcSlots, List.not_mem_nil, List.mem_singleton] at hk
      subst hk
      exact c.opBelow k hOp, by simp, by simp⟩
  exact copy_stored_flat (ctx := c.base.run.flat) (src.copyReady ready (by simp)) copyOk (by simp)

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
  have hFound :=
    Before.placeFound (c := ⟨run, low, chk, .len p, st, fst⟩) (q :=
      ⟨p, rRes.val, rRes.mid, t, path⟩) before ⟨stepRes.first, typedP, hres⟩
  dsimp only at hFound
  obtain ⟨fst₁, found⟩ := hFound.found
  have g₁ := grows_resolve stepRes.first
  have rest := stepRes.next
  rw [← hFound.ty] at chkTy
  cases hTy : rRes.val.ty with
  | arr elem n =>
    rw [hTy, before.agrees.width] at chkTy
    rw [hTy] at rest
    have hLt : n < 2 ^ low.scope.width.bits :=
      Nat.lt_of_not_ge fun h => by simp [h, M.bind_ok, M.refuse_ok] at rest
    simp only [show ¬(2 ^ low.scope.width.bits ≤ n) by omega, ↓reduceIte] at rest chkTy
    obtain ⟨rCp, stepCp⟩ := BindStep.of_bind rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
    obtain ⟨elems, hGet, hLen⟩ :=
      LocAt.asArr (c := ⟨run, low.scope, low.before, st.tick, fst₁⟩) (p :=
        ⟨.arr elem n, path, rRes.val.loc⟩) (found.fresh.inv before.inv.tick)
        (by simpa [hTy] using found.at_)
    simp only [show st.get path = some (.agg elems) from hGet, Option.some.injEq] at eval
    rw [← eval, hLen]
    exact
      len_sim_copy
        ⟨⟨run, low, chk, st, fst⟩, p, rRes.mid, rCp.val, .imm n, n, before, g₁, by
          simpa [hAfter] using stepCp.first, lowCode, (Except.ok.inj chkTy).symm, by
          simpa [before.inv.scopeWidth] using hLt, by simp, by simp⟩
  | slice ex elem =>
    rw [hTy] at rest chkTy
    cases hLoc : rRes.val.loc with
    | pair f =>
      rw [hLoc] at rest
      obtain ⟨rCp, stepCp⟩ := BindStep.of_bind rest
      obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 stepCp.next
      obtain ⟨sv⟩ :=
        LocAt.asSlice (c := ⟨run, low.scope, low.before, st.tick, fst₁⟩) (p :=
          ⟨.slice ex elem, path, .pair f⟩) (found.fresh.inv before.inv.tick)
          (by simpa [hTy, hLoc] using found.at_)
      simp only [show st.get path = some (.slice sv.array sv.start sv.len) from sv.getEq,
        Option.some.injEq] at eval
      rw [← eval]
      exact
        len_sim_copy
          ⟨⟨run, low, chk, st, fst⟩, p, rRes.mid, rCp.val, .slot (f + 1), sv.len, before, g₁, by
            simpa [hAfter] using stepCp.first, lowCode, (Except.ok.inj chkTy).symm, sv.lenLt,
            fun k hk => by
            cases hk
            exact (found.below (f + 1) (by simp [hLoc, locSlots])).1, by
            simpa [Flat.Operand.eval, found.fresh.slots (f + 1) sv.lenSlotBelow] using sv.lenVal⟩
    | _ => simp only [hLoc, M.refuse_ok] at rest
  | _ => simp only [hTy, M.refuse_ok] at rest

/-! ## Borrows -/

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
  have hFound :=
    Before.placeFound (c := ⟨run, low, chk, .borrow exclusive p, st, fst⟩) (q :=
      ⟨p, rRes.val, rRes.mid, t, path⟩) before ⟨stepRes.first, typedP, hres⟩
  dsimp only at hFound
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
    obtain ⟨home, hHomeInfo⟩ :=
      LocAt.memView (c := ⟨run, low.scope, low.before, st.tick, fst₁⟩) (p :=
        ⟨rRes.val.ty, path, .mem a o⟩) (by simpa [hLoc] using found.at_)
    have cOk := stepDest.first
    rw [hAfter] at cOk
    have gDest :=
      grows_toDest low.scope.width (.ref false rRes.val.ty) low.dest
        (fun dst => .bin dst .add (.slot a) (.imm o)) rRes.mid rDest.val low.after cOk
    rw [← lowCode]
    refine
      Before.stores (c := ⟨run, low, chk, .borrow exclusive p, st, fst⟩) (s :=
        ⟨fst₁, .ref exclusive t, rRes.mid, .ref path, .seq rRes.val.code rDest.val⟩) before
        ⟨chkTy, found.fresh, grows_resolve stepRes.first, gDest, by simp⟩ fun ready => ?_
    rw [before.inv.scopeWidth, toDest_ref false exclusive, hTyEq] at cOk
    have hWordOf :
      wordOf width (homeIn run low.scope) (.ref exclusive t) (.ref path) = some home.addr := by
      cases exclusive <;> simp [wordOf, refAddr, hHomeInfo.homeEq, hHomeInfo.tyEq, hTyEq]
      exact RootWritable.home (env := ⟨run, low.scope⟩) (hFound.writable (wr rfl)) hHomeInfo.homeEq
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

/-- Context and evidence for the memory-pair tail of `borrow2_sim`. This is a mix of simulation
states and proof evidence. -/
private structure Borrow2Pair (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
  /-- Flat state after resolving `firstPlace` -/
  fst₁ : Flat.State width.bits
  /-- Flat state after resolving `secondPlace` -/
  fst₂ : Flat.State width.bits
  /-- first place expression -/
  firstPlace : Core.Place
  /-- second place expression -/
  secondPlace : Core.Place
  /-- resolved first place and allocator -/
  firstRes : BindRes Resolved
  /-- resolved second place and allocator -/
  secondRes : BindRes Resolved
  /-- first target path -/
  firstPath : Path
  /-- second target path -/
  secondPath : Path
  /-- first address slot -/
  firstSlot : Nat
  /-- first byte offset -/
  firstOff : Nat
  /-- second address slot -/
  secondSlot : Nat
  /-- second byte offset -/
  secondOff : Nat
  /-- `Before` invariant -/
  before :
    Before base.run base.low base.chk (.borrow2 firstPlace secondPlace) base.state base.flatState
  /-- checked expression type -/
  chkTy : base.chk.ty = some (.pair (.ref true firstRes.val.ty) (.ref true secondRes.val.ty))
  /-- allocator grew through resolving both places -/
  growFirst : Alloc.Grows base.low.before firstRes.mid
  /-- allocator grew through resolving the second place -/
  growSecond : Alloc.Grows firstRes.mid secondRes.mid
  /-- first place resolution state -/
  placeFirst :
    PlaceFound base.run base.low.scope base.low.before firstRes.mid firstRes.val
      { base.flatState with cost := base.flatState.cost + 1 } fst₁ firstPath
  /-- second place resolution state -/
  placeSecond :
    PlaceFound base.run base.low.scope firstRes.mid secondRes.mid secondRes.val fst₁ fst₂ secondPath
  /-- first place root is writable -/
  writFirst : RootWritable base.run base.low.scope firstPath
  /-- second place root is writable -/
  writSecond : RootWritable base.run base.low.scope secondPath
  /-- first location is `.mem firstSlot firstOff` -/
  locFirst : firstRes.val.loc = .mem firstSlot firstOff
  /-- second location is `.mem secondSlot secondOff` -/
  locSecond : secondRes.val.loc = .mem secondSlot secondOff

/-- Context and evidence for storing a double-borrow pair into a memory destination. This is a
mix of destination data and proof evidence. -/
private structure Borrow2Mem (width : Width) where
  /-- enclosing double-borrow pair context -/
  pair : Borrow2Pair width
  /-- first target home -/
  firstHome : PathHome
  /-- second target home -/
  secondHome : PathHome
  /-- destination address slot -/
  destSlot : Nat
  /-- destination byte offset -/
  destOff : Nat
  /-- first address word in `pair.fst₂` -/
  wordFirst :
    pair.fst₂.frame.slots pair.firstSlot + BitVec.ofNat width.bits pair.firstOff =
      BitVec.ofNat width.bits firstHome.addr
  /-- second address word in `pair.fst₂` -/
  wordSecond :
    pair.fst₂.frame.slots pair.secondSlot + BitVec.ofNat width.bits pair.secondOff =
      BitVec.ofNat width.bits secondHome.addr
  /-- pair of references encodes to the concatenation of both address words -/
  encoded :
    Ty.encodeIn width (homeIn pair.base.run pair.base.low.scope)
        (.pair (.ref true pair.firstRes.val.ty) (.ref true pair.secondRes.val.ty))
        (.agg [.ref pair.firstPath, .ref pair.secondPath]) =
      some
        (Memory.natBytes firstHome.addr width.bytes ++ Memory.natBytes secondHome.addr width.bytes)

/-- The two pure address-addition statements emitted for a double borrow into memory. -/
private def borrow2AddCode {width : Width} (p : Borrow2Pair width) : Flat.Stmt :=
  seqs
    [.bin p.secondRes.mid.nextSlot .add (.slot p.firstSlot) (.imm p.firstOff),
      .bin (p.secondRes.mid.nextSlot + 1) .add (.slot p.secondSlot) (.imm p.secondOff)]

/-- Evaluates `borrow2AddCode` as a `FreshPhase` via `FreshPhase.of_isPure`. -/
private theorem borrow2_add_phase {width : Width} (p : Borrow2Pair width) :
    FreshPhase p.base.run.flat p.secondRes.mid
      { p.secondRes.mid with nextSlot := p.secondRes.mid.nextSlot + 2 } (borrow2AddCode p) p.fst₂
      fun s => s = { p.fst₂ with frame := runPure p.fst₂.frame (borrow2AddCode p) } :=
  FreshPhase.of_isPure rfl
    (fun d hd => by
      simp only [borrow2AddCode, seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
      omega)
    (Alloc.Grows.bump _ 2) rfl

/-- Executes the two pure address additions via `borrow2_add_phase` and two word stores for a
double borrow into memory. -/
private theorem borrow2_mem_stores {width : Width} {wAcc : Flat.Width} (c : Borrow2Mem width)
    (ready :
      StoreReady c.pair.base.run c.pair.base.low.scope c.pair.secondRes.mid c.pair.base.state.tick
        c.pair.fst₂ (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
        (.mem c.destSlot c.destOff))
    (wAccBytes : wAcc.bytes = width.bytes) :
    ∃ fst',
      Reaches c.pair.base.run.flat
          (seqs
            [c.pair.firstRes.val.code, c.pair.secondRes.val.code,
              .bin c.pair.secondRes.mid.nextSlot .add (.slot c.pair.firstSlot)
                (.imm c.pair.firstOff),
              .bin (c.pair.secondRes.mid.nextSlot + 1) .add (.slot c.pair.secondSlot)
                (.imm c.pair.secondOff),
              .store wAcc (.slot c.destSlot) c.destOff (.slot c.pair.secondRes.mid.nextSlot),
              .store wAcc (.slot c.destSlot) (c.destOff + width.bytes)
                (.slot (c.pair.secondRes.mid.nextSlot + 1))])
          { c.pair.base.flatState with cost := c.pair.base.flatState.cost + 1 } fst' ∧
        Stored (homeIn c.pair.base.run c.pair.base.low.scope) c.pair.secondRes.mid
          (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty))
          (.agg [.ref c.pair.firstPath, .ref c.pair.secondPath]) c.pair.fst₂ fst'
          (.mem c.destSlot c.destOff) := by
  have hSize :
    Ty.size width (.pair (.ref true c.pair.firstRes.val.ty) (.ref true c.pair.secondRes.val.ty)) =
      2 * width.bytes := by
    simpa [List.length_append, Memory.natBytes_length, Nat.two_mul] using
      (Ty.encodeIn_length width (homeIn c.pair.base.run c.pair.base.low.scope) _ _ _ c.encoded).symm
  have := _root_.Millipede.Core.Width.bytes_pos width
  obtain ⟨room, writable⟩ := DestOk.room ready (by omega)
  rw [hSize] at room writable
  have hAt₁ :=
    effectiveAddr_of_fits (word := c.pair.fst₂.frame.slots c.destSlot) (o := c.destOff) (size :=
      2 * width.bytes) (by omega) room
  let base := c.pair.secondRes.mid.nextSlot
  obtain ⟨s2, runAdd⟩ := borrow2_add_phase c.pair
  have hSlotDest : s2.frame.slots c.destSlot = c.pair.fst₂.frame.slots c.destSlot :=
    runAdd.fresh.slots c.destSlot (ready.dest.reads c.destSlot (by simp [destReads]))
  let destAddr := (c.pair.fst₂.frame.slots c.destSlot).toNat + c.destOff
  let s1 : Flat.State width.bits :=
    { s2 with mem := s2.mem.writeNat destAddr wAcc.bytes (s2.frame.slots base).toNat }
  have hStore1 :=
    Reaches.store (ctx := c.pair.base.run.flat) (st := s2) (width := wAcc) (base :=
      .slot c.destSlot) (offset := c.destOff) (src := .slot base) (by simpa [hSlotDest] using hAt₁)
      (by
        simpa [runAdd.post, wAccBytes, Nat.add_zero] using
          writable_within writable (start := 0) (len := width.bytes) (by omega))
  have hStore2 :=
    Reaches.store (ctx := c.pair.base.run.flat) (st := s1) (width := wAcc) (base :=
      .slot c.destSlot) (offset := c.destOff + width.bytes) (src := .slot (base + 1)) (addr :=
      destAddr + width.bytes)
      (by
        simp only [s1, Flat.Operand.eval, hSlotDest]
        rw [effectiveAddr_of_fits (size := width.bytes) (by omega) (by omega)]
        omega)
      (by
        simpa [s1, runAdd.post, destAddr, Memory.writeNat, writable_writeBytes, wAccBytes,
          Nat.add_assoc] using
          writable_within writable (start := width.bytes) (len := width.bytes) (by omega))
  refine
    ⟨{ s1 with
        mem :=
          s1.mem.writeNat (destAddr + width.bytes) wAcc.bytes (s2.frame.slots (base + 1)).toNat },
      by
      have hBoth := Reaches.seqs_cons (ss := [_]) c.pair.placeFirst.reach c.pair.placeSecond.reach
      simpa [borrow2AddCode, s1, seqs, destAddr, hAt₁, hSlotDest] using
        Reaches.seqs_append hBoth
          (Reaches.seqs_append (xs := [_, _]) (ys := [_, _]) runAdd.reaches (hStore1.seq hStore2)),
      _, c.encoded, fun n lt => runAdd.fresh.slots n lt, runAdd.fresh.dataAddr, ?_,
      runAdd.fresh.world, runAdd.fresh.cost⟩
  have hNe2 : c.pair.secondSlot ≠ base :=
    Nat.ne_of_lt
      (c.pair.placeSecond.below c.pair.secondSlot (by simp [c.pair.locSecond, locSlots])).1
  simp [s1, runAdd.post, base, borrow2AddCode, seqs, runPure, Frame.set_slots, Flat.Operand.eval,
    Flat.BinOp.eval, hNe2, c.wordFirst, c.wordSecond, destAddr, Memory.writeNat, wAccBytes, hAt₁,
    BitVec.toNat_ofNat, natBytes_mod_word, ← writeBytes_append, Memory.natBytes_length,
    Nat.add_assoc]

/-- Encodes a pair of exclusive references as two adjacent address words. -/
private theorem borrow2_encode {width : Width} {homeOf : Path → Option PathHome} {p q : Path}
    {hP hQ : PathHome} (hp : refAddr homeOf true hP.ty p = some hP.addr)
    (hq : refAddr homeOf true hQ.ty q = some hQ.addr) :
    Ty.encodeIn width homeOf (.pair (.ref true hP.ty) (.ref true hQ.ty)) (.agg [.ref p, .ref q]) =
      some (Memory.natBytes hP.addr width.bytes ++ Memory.natBytes hQ.addr width.bytes) := by
  rcases width.valid with hw | hw <;>
    simp [Ty.encodeIn, TyList.encodeFieldsIn, hp, hq, Width.bytes, hw, Ty.align, Ty.size, Ty.shape,
      Layout.roundUp, Layout.structShape, Layout.fieldsEnd, Layout.maxAlign, TyList.shapes,
      Layout.zeros]
  all_goals rfl

/-- The monadic tail of `lowerBorrow2` after resolving both places to memory locations. -/
private def borrow2TailM {width : Width} (c : Borrow2Pair width) : M Flat.Stmt :=
  match c.base.low.dest with
  | .none => pure (seqs [.tick 1, c.firstRes.val.code, c.secondRes.val.code])
  | _ => do
    let (d, e) ← memDest c.base.low.dest "a pair of references"
    let w ← accessOf c.base.low.scope.width.bytes
    let t1 ← freshSlot
    let t2 ← freshSlot
    pure
        (seqs
          [.tick 1, c.firstRes.val.code, c.secondRes.val.code,
            .bin t1 .add (.slot c.firstSlot) (.imm c.firstOff),
            .bin t2 .add (.slot c.secondSlot) (.imm c.secondOff), .store w (.slot d) e (.slot t1),
            .store w (.slot d) (e + c.base.low.scope.width.bytes) (.slot t2)])

/-- Memory-destination arm of `borrow2_sim_pair`. -/
private theorem borrow2_sim_pair_mem {width : Width} (m : Borrow2Mem width)
    (hd : m.pair.base.low.dest = .mem m.destSlot m.destOff)
    (rest :
      borrow2TailM m.pair m.pair.secondRes.mid =
        .ok (m.pair.base.low.code, m.pair.base.low.after)) :
    ∃ fuel,
      Finish m.pair.base.run m.pair.base.low.scope m.pair.base.low.before m.pair.base.chk.ty
        m.pair.base.low.dest m.pair.base.flatState
        (Outcome.value (.agg [.ref m.pair.firstPath, .ref m.pair.secondPath])
          m.pair.base.state.tick)
        (Flat.exec m.pair.base.run.flat fuel m.pair.base.low.code m.pair.base.flatState) := by
  let c := m.pair
  let b := c.base
  have fresh := c.placeFirst.fresh.trans (c.placeSecond.fresh.mono c.growFirst.slots)
  simp only [borrow2TailM, hd, memDest, pure_bind] at rest
  obtain ⟨rW, sW⟩ := BindStep.of_bind rest
  obtain ⟨rT1, sT1⟩ := BindStep.of_bind sW.next
  obtain ⟨rT2, sT2⟩ := BindStep.of_bind sT1.next
  obtain ⟨lowCode, lowAfter⟩ := M.pure_ok.1 sT2.next
  obtain ⟨wAccBytes, hMidW⟩ := accessOf_ok (by simpa [c.before.inv.scopeWidth] using sW.first)
  obtain ⟨hT1Eq, hMid1⟩ := freshSlot_ok.1 sT1.first
  obtain ⟨hT2Eq, hMid2⟩ := freshSlot_ok.1 sT2.first
  let bCtx : BeforeCtx width :=
    ⟨b.run, b.low, b.chk, .borrow2 c.firstPlace c.secondPlace, b.state, b.flatState⟩
  let pairTy : Ty := .pair (.ref true c.firstRes.val.ty) (.ref true c.secondRes.val.ty)
  rw [← lowCode]
  refine
    Before.stores (c := bCtx) (s :=
      ⟨c.fst₂, pairTy, c.secondRes.mid, .agg [.ref c.firstPath, .ref c.secondPath], _⟩) c.before
      ⟨c.chkTy, fresh, c.growFirst.trans c.growSecond, by
        simpa [bCtx, b, c, ← lowAfter, hMid2, hMid1, hMidW] using
          (Alloc.Grows.bump c.secondRes.mid 1).trans (Alloc.Grows.bump _ 1),
        by simp [pairTy]⟩
      fun ready => ?_
  rw [hd] at ready ⊢
  rw [c.before.inv.scopeWidth, hT1Eq, hT2Eq, hMid1, hMidW]
  exact borrow2_mem_stores m ready (by simpa [c, c.before.inv.scopeWidth] using wAccBytes)

/-- Completes the memory-pair branch of `borrow2_sim`. -/
private theorem borrow2_sim_pair {width : Width} (c : Borrow2Pair width)
    (rest : borrow2TailM c c.secondRes.mid = .ok (c.base.low.code, c.base.low.after)) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState
        (Outcome.value (.agg [.ref c.firstPath, .ref c.secondPath]) c.base.state.tick)
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  let b := c.base
  obtain ⟨hP, hPInfo⟩ :=
    LocAt.memView (c := ⟨b.run, b.low.scope, b.low.before, b.state.tick, c.fst₁⟩) (p :=
      ⟨c.firstRes.val.ty, c.firstPath, .mem c.firstSlot c.firstOff⟩)
      (by simpa [c.locFirst] using c.placeFirst.at_)
  obtain ⟨hQ, hQInfo⟩ :=
    LocAt.memView (c := ⟨b.run, b.low.scope, c.firstRes.mid, b.state.tick, c.fst₂⟩) (p :=
      ⟨c.secondRes.val.ty, c.secondPath, .mem c.secondSlot c.secondOff⟩)
      (by simpa [c.locSecond] using c.placeSecond.at_)
  have wordP :
    c.fst₂.frame.slots c.firstSlot + BitVec.ofNat width.bits c.firstOff =
      BitVec.ofNat width.bits hP.addr := by
    rw [c.placeSecond.fresh.slots c.firstSlot
        (c.placeFirst.below c.firstSlot (by simp [c.locFirst, locSlots])).1]
    exact hPInfo.wordEq
  have fresh := c.placeFirst.fresh.trans (c.placeSecond.fresh.mono c.growFirst.slots)
  have encoded :=
    borrow2_encode (width := width) (homeOf := homeIn b.run b.low.scope) (p := c.firstPath) (q :=
      c.secondPath) (hP := hP) (hQ := hQ)
      (by
        simp [refAddr, hPInfo.homeEq,
          RootWritable.home (env := ⟨b.run, b.low.scope⟩) c.writFirst hPInfo.homeEq])
      (by
        simp [refAddr, hQInfo.homeEq,
          RootWritable.home (env := ⟨b.run, b.low.scope⟩) c.writSecond hQInfo.homeEq])
  rw [hPInfo.tyEq, hQInfo.tyEq] at encoded
  let bCtx : BeforeCtx width :=
    ⟨b.run, b.low, b.chk, .borrow2 c.firstPlace c.secondPlace, b.state, b.flatState⟩
  let pairTy : Ty := .pair (.ref true c.firstRes.val.ty) (.ref true c.secondRes.val.ty)
  cases hd : c.base.low.dest with
  | none =>
    simp only [borrow2TailM, hd] at rest
    obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 rest
    simpa [bCtx, b, hd, ← lowCode, seqs] using
      Before.stores (c := bCtx) (s :=
        ⟨c.fst₂, pairTy, c.secondRes.mid, .agg [.ref c.firstPath, .ref c.secondPath],
          .seq c.firstRes.val.code c.secondRes.val.code⟩)
        c.before
        ⟨c.chkTy, fresh, c.growFirst.trans c.growSecond, by
          simpa [bCtx, b, ← hAfter] using Alloc.Grows.refl _, by simp [pairTy]⟩
        fun _ => by
        rw [hd]
        exact
          ⟨c.fst₂, Reaches.seqs_cons (ss := [_]) c.placeFirst.reach c.placeSecond.reach,
            OnlyFresh.refl _ _⟩
  | mem d e =>
    rw [← hd]
    exact borrow2_sim_pair_mem ⟨c, hP, hQ, d, e, wordP, hQInfo.wordEq, encoded⟩ hd rest
  | slot _
  | pair _
  | wide _ _ =>
    simp only [borrow2TailM, hd, memDest, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
public theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk st fst out before eval
  obtain ⟨rP, stepP⟩ :=
    BindStep.of_bind (by simpa only [lowerExp_borrow2, lowerBorrow2] using before.lowered)
  obtain ⟨rQ, stepQ⟩ := BindStep.of_bind stepP.next
  obtain ⟨tp, hTp, hT1⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨tq, hTq, hT2⟩ := simExBind_ok hT1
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
  have hFP :=
    Before.placeFound (c := ⟨run, low, chk, .borrow2 p q, st, fst⟩) (q :=
      ⟨p, rP.val, rP.mid, tp, pp⟩) before ⟨stepP.first, hTp, hp⟩
  dsimp only at hFP
  obtain ⟨fst₁, fP⟩ := hFP.found
  have inv₁ := (fP.fresh.inv before.inv.tick).realloc (before.inv.allocated.grow g₁)
  have hFQ :=
    resolvePlace_found (c := ⟨run, low.scope, rP.mid, st.tick, fst₁⟩) inv₁ before.agrees q
      ⟨stepQ.first, hTq, by
        rw [before.inv.runOk.coreWidth] at hq
        rw [before.inv.scopeWidth]
        exact (Core.Place.resolve_addSteps _ st 1 q).trans hq⟩
  obtain ⟨fst₂, fQ⟩ := hFQ.found
  have rest := stepQ.next
  cases hLp : rP.val.loc <;> cases hLq : rQ.val.loc <;> simp only [hLp, hLq, M.refuse_ok] at rest
  rename_i a₁ o₁ a₂ o₂
  rw [← hFP.ty, ← hFQ.ty] at chkTy
  exact
    borrow2_sim_pair
      ⟨⟨run, low, chk, st, fst⟩, fst₁, fst₂, p, q, rP, rQ, pp, qp, a₁, o₁, a₂, o₂, before, chkTy,
        g₁, grows_resolve stepQ.first, fP, fQ, hFP.writable (expectWritable_ok hWp),
        hFQ.writable (expectWritable_ok hWq), hLp, hLq⟩
      rest

/-! ## Slices -/

/-- Parameters for the base-element slice computation and tail copy of `slice_sim`. This is
data. -/
private structure SliceArgs where
  /-- slot holding the address of element `start` -/
  baseSlot : Nat
  /-- operand of the lower bound -/
  lop : Flat.Operand
  /-- operand of the upper bound -/
  hop : Flat.Operand
  /-- lower bound value -/
  lo : Nat
  /-- upper bound value -/
  hi : Nat
  /-- underlying array path -/
  array : Path
  /-- memory home of the array -/
  home : PathHome
  /-- length of the underlying array -/
  count : Nat
  /-- starting element index of the base pointer -/
  start : Nat

/-- What the prefix of `lowerSlice` leaves before `indexAddr`: the base pointer slot holds
element `a.start`'s address, bounds lie inside the array, and bound operands hold `lo` and `hi`.
This is proof-only evidence. -/
private structure SlicePrefixPost {width : Width} (run : Run width) (scope : Scope) (m : Alloc)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (a : SliceArgs) : Prop where
  /-- base slot was allocated before `m` -/
  baseBelow : a.baseSlot < m.nextSlot
  /-- array path maps to `a.home` -/
  homeEq : homeIn run scope a.array = some a.home
  /-- home has array type `.arr elem a.count` -/
  tyEq : a.home.ty = .arr elem a.count
  /-- array is writable when the slice is exclusive -/
  writable : (!ex || a.home.writable) = true
  /-- base slot holds the address of element `a.start` -/
  baseVal :
    fst.frame.slots a.baseSlot = BitVec.ofNat width.bits (a.home.addr + a.start * elem.size width)
  /-- lower bound does not exceed upper bound -/
  loLeHi : a.lo ≤ a.hi
  /-- upper bound fits in a machine word -/
  hiLt : a.hi < 2 ^ width.bits
  /-- slice stays within the array -/
  inside : a.start + a.hi ≤ a.count
  /-- bound operands read only slots below `m` -/
  boundsBelow : ∀ k, (a.lop = .slot k ∨ a.hop = .slot k) → k < m.nextSlot
  /-- lower bound operand evaluates to `a.lo` -/
  loEval : a.lop.eval fst.frame = BitVec.ofNat width.bits a.lo
  /-- upper bound operand evaluates to `a.hi` -/
  hiEval : a.hop.eval fst.frame = BitVec.ofNat width.bits a.hi

/-- Prefix output handed from array and slice dispatch into `slice_sim_finish`. This is data. -/
private structure SliceFinishInput (width : Width) where
  /-- element type -/
  elem : Ty
  /-- prefix statements executed before `indexAddr` -/
  preStmts : List Flat.Stmt
  /-- allocator after the prefix -/
  afterBase : Alloc
  /-- Flat state after the prefix -/
  fst₄ : Flat.State width.bits
  /-- slice parameters -/
  args : SliceArgs

/-- Context and proof obligations for the tail of `slice_sim`, covering `indexAddr`, pure pair
packing, and `copy`. This is a mix of slice tail state and proof evidence. -/
private structure SliceTail (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
  /-- prefix output handed into the tail -/
  fi : SliceFinishInput width
  /-- `indexAddr` result and allocator -/
  rAddr : BindRes (Flat.Stmt × Nat)
  /-- `copy` code -/
  copyCode : Flat.Stmt
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- prefix invariants for the slice base -/
  post : SlicePrefixPost base.run base.low.scope fi.afterBase fi.fst₄ exclusive fi.elem fi.args
  /-- destination is ready to store the slice -/
  ready :
    StoreReady base.run base.low.scope fi.afterBase base.state.tick fi.fst₄
      (.slice exclusive fi.elem) base.low.dest
  /-- `indexAddr` lowered to `rAddr` -/
  acOk :
    indexAddr (.slot fi.args.baseSlot) fi.args.lop (fi.elem.size width) fi.afterBase =
      .ok (rAddr.val, rAddr.mid)
  /-- `copy` lowered to `copyCode` -/
  c3Ok :
    copy width (.slice false fi.elem) (.pair (rAddr.mid.nextSlot + 1)) base.low.dest
        { rAddr.mid with nextSlot := rAddr.mid.nextSlot + 1 + 1 + 1 } =
      .ok (copyCode, base.low.after)

/-- Builds `CopyReady` for the fresh slice pair written at `s.rAddr.mid.nextSlot + 1`. -/
private theorem sliceTail_copyReady {width : Width} (s : SliceTail width)
    {f₈ : Flat.State width.bits} (hGrow : s.fi.afterBase.nextSlot ≤ s.rAddr.mid.nextSlot)
    (hPtr :
      f₈.frame.slots (s.rAddr.mid.nextSlot + 1) =
        BitVec.ofNat width.bits
          (s.fi.args.home.addr + (s.fi.args.start + s.fi.args.lo) * s.fi.elem.size width))
    (hLen :
      f₈.frame.slots (s.rAddr.mid.nextSlot + 1 + 1) =
        BitVec.ofNat width.bits (s.fi.args.hi - s.fi.args.lo)) :
    CopyReady (homeIn s.base.run s.base.low.scope) s.fi.afterBase
      { s.rAddr.mid with nextSlot := s.rAddr.mid.nextSlot + 1 + 1 + 1 } f₈
      (.slice s.exclusive s.fi.elem)
      (.slice s.fi.args.array (s.fi.args.start + s.fi.args.lo) (s.fi.args.hi - s.fi.args.lo))
      (.pair (s.rAddr.mid.nextSlot + 1)) s.base.low.dest :=
  { grows := by
      simp only
      omega
    holds :=
      ⟨s.fi.args.home, s.fi.args.count, s.post.homeEq, s.post.tyEq, by
        have := s.post.loLeHi
        have := s.post.inside
        omega, s.post.writable, by
        have := s.post.hiLt
        omega, hPtr, hLen⟩
    srcBelow := by simp [srcSlots]
    destBelow := fun n hn => by
      have := s.ready.dest.reads n hn
      simp only
      omega
    fits := s.ready.dest.fits
    room := fun _ _ hEq _ => by
      have hF := s.ready.dest.fits
      rw [hEq] at hF
      simp [destFits] at hF
    pairApart :=
      ⟨fun f g hf hg => by
        cases hf
        have := (s.ready.dest.below (g + 1) (by simp [hg, destSlots])).1
        omega, (fun _ _ _ hEq _ => nomatch hEq), (fun _ _ _ hEq _ => nomatch hEq)⟩
    memApart := fun a o d e hEq => nomatch hEq }

/-- Runs `indexAddr`, packs the fresh slice pair via `FreshPhase.of_isPure`, and copies it to the
destination. -/
private theorem sliceTail_stored {width : Width} (s : SliceTail width) :
    ∃ fst',
      Reaches s.base.run.flat
          (seqs
            [s.rAddr.val.1, .bin s.rAddr.mid.nextSlot .sub s.fi.args.hop s.fi.args.lop,
              .mov (s.rAddr.mid.nextSlot + 1) (.slot s.rAddr.val.2),
              .mov (s.rAddr.mid.nextSlot + 1 + 1) (.slot s.rAddr.mid.nextSlot), s.copyCode])
          s.fi.fst₄ fst' ∧
        Stored (homeIn s.base.run s.base.low.scope) s.fi.afterBase (.slice s.exclusive s.fi.elem)
          (.slice s.fi.args.array (s.fi.args.start + s.fi.args.lo) (s.fi.args.hi - s.fi.args.lo))
          s.fi.fst₄ fst' s.base.low.dest := by
  let a := s.fi.args
  have hBnd := indexAddr_slot (op := ⟨.slot a.baseSlot, a.lop, s.fi.elem.size width⟩) s.acOk
  obtain ⟨fst₅, run₅⟩ :=
    FreshPhase.of_indexAddr (c :=
      ⟨s.base.run, s.base.low.scope, s.fi.afterBase, s.base.state.tick, s.fi.fst₄⟩) (op :=
      ⟨.slot a.baseSlot, a.lop, s.fi.elem.size width⟩) s.acOk
      (fun k hk =>
        hk.elim
          (fun h => by
            cases h
            exact s.post.baseBelow)
          fun h => s.post.boundsBelow k (.inl h))
  let L := s.rAddr.mid.nextSlot
  let packCode : Flat.Stmt :=
    seqs [.bin L .sub a.hop a.lop, .mov (L + 1) (.slot s.rAddr.val.2), .mov (L + 1 + 1) (.slot L)]
  obtain ⟨f₈, runPack⟩ :=
    FreshPhase.of_isPure (ctx := s.base.run.flat) (a := s.rAddr.mid) (b :=
      { s.rAddr.mid with nextSlot := L + 1 + 1 + 1 }) (stF := fst₅) (code := packCode) (Q :=
      fun fst' => fst' = { fst₅ with frame := runPure fst₅.frame packCode }) rfl
      (fun d hd => by
        simp only [packCode, seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
        omega)
      (Alloc.Grows.bump _ (1 + 1 + 1)) rfl
  have hLenVal :
    Flat.BinOp.eval .sub (s.fi.args.hop.eval fst₅.frame) (s.fi.args.lop.eval fst₅.frame) =
      BitVec.ofNat width.bits (s.fi.args.hi - s.fi.args.lo) := by
    rw [(run₅.fresh.operand fun k h => s.post.boundsBelow k (.inl h)).trans s.post.loEval,
      (run₅.fresh.operand fun k h => s.post.boundsBelow k (.inr h)).trans s.post.hiEval]
    exact
      BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt s.post.loLeHi s.post.hiLt) s.post.loLeHi
  have hPtrEq :
    fst₅.frame.slots s.rAddr.val.2 =
      BitVec.ofNat width.bits
        (s.fi.args.home.addr + (s.fi.args.start + s.fi.args.lo) * s.fi.elem.size width) := by
    rw [run₅.post, Operand.eval_slot, s.post.baseVal, s.post.loEval]
    simp only [Nat.add_mul, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  have hGrow : s.fi.afterBase.nextSlot ≤ L := Nat.le_trans hBnd.1 (Nat.le_of_lt hBnd.2)
  have hPtrNe : s.rAddr.val.2 ≠ L := Nat.ne_of_lt hBnd.2
  have hCopyReady :=
    sliceTail_copyReady s (f₈ := f₈) hGrow
      (by simp [runPack.post, packCode, seqs, runPure, Frame.set_slots, hPtrNe, hPtrEq, L, a])
      (by simp [runPack.post, packCode, seqs, runPure, Frame.set_slots, hLenVal, L, a])
  have c3OkEx :
    copy width (.slice s.exclusive s.fi.elem) (.pair (L + 1)) s.base.low.dest
        { s.rAddr.mid with nextSlot := L + 1 + 1 + 1 } =
      .ok (s.copyCode, s.base.low.after) := by
    have hC3 := s.c3Ok
    cases hd : s.base.low.dest <;> rw [hd] at hC3 <;> exact hC3
  obtain ⟨fst', reachC, stored⟩ :=
    copy_stored_flat (ctx := s.base.run.flat) hCopyReady c3OkEx (by simp)
  exact
    ⟨fst',
      Reaches.seqs_cons run₅.reaches
        (Reaches.seqs_append (xs := [_, _, _]) (ys := [s.copyCode]) runPack.reaches reachC),
      Stored.prefix (run₅.fresh.trans (runPack.fresh.mono hGrow)) s.ready.dest.reads stored⟩

/-- The monadic tail of `lowerSlice` after resolving the base place and both bound atoms. -/
private def sliceTailM (low : Lowered) (rP : Resolved) (rLo rHi : Flat.Stmt × Flat.Operand) :
    M Flat.Stmt := do
  let (baseCode, baseSlot, elem) ←
    match rP.ty, rP.loc with
    | .arr elem _, .mem a o =>
      do
        let t ← freshSlot
        pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
    | .slice _ elem, .pair f =>
      pure (Flat.Stmt.skip, f, elem)
    | _, _ =>
      refuse "a slice of a value that is not an array or a slice"
  let (ac, ptr) ← indexAddr (.slot baseSlot) rLo.2 (elem.size low.scope.width)
  let len ← freshSlot
  let pair ← freshSlot
  let _ ← freshSlot
  let c3 ← copy low.scope.width (.slice false elem) (.pair pair) low.dest
  return seqs
      [.tick 1, rP.code, rLo.1, rHi.1, baseCode, ac, .bin len .sub rHi.2 rLo.2,
        .mov pair (.slot ptr), .mov (pair + 1) (.slot len), c3]

/-- Inputs and proof obligations for the prefix-and-dispatch step of `slice_sim`. This is a mix
of slice simulation data and proof evidence. -/
private structure SlicePrefix (width : Width) where
  /-- enclosing expression simulation context -/
  base : ExpSimCtx width
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- place being sliced -/
  place : Core.Place
  /-- lower bound atom -/
  loAtom : Atom
  /-- upper bound atom -/
  hiAtom : Atom
  /-- resolved place and allocator -/
  rP : BindRes Resolved
  /-- lowered lower bound and allocator -/
  rLo : BindRes (Flat.Stmt × Flat.Operand)
  /-- lowered upper bound and allocator -/
  rHi : BindRes (Flat.Stmt × Flat.Operand)
  /-- resolved base path -/
  path : Path
  /-- lower bound value -/
  loVal : Nat
  /-- upper bound value -/
  hiVal : Nat
  /-- Core evaluation outcome -/
  out : Outcome
  /-- `Before` invariant -/
  before :
    Before base.run base.low base.chk (.slice exclusive place loAtom hiAtom) base.state
      base.flatState
  /-- place lowered -/
  hRes : resolvePlace base.low.scope place base.low.before = .ok (rP.val, rP.mid)
  /-- lower bound lowered -/
  hLo : atomOperand base.low.scope loAtom rP.mid = .ok (rLo.val, rLo.mid)
  /-- upper bound lowered -/
  hHi : atomOperand base.low.scope hiAtom rLo.mid = .ok (rHi.val, rHi.mid)
  /-- place resolved -/
  hFound :
    Found base.run base.low.scope base.chk.ctx base.low.before rP.mid
      { base.flatState with cost := base.flatState.cost + 1 } place rP.val rP.val.ty path
  /-- lower bound evaluates to `loVal` -/
  loEval : Atom.evalScalar width base.state.cells .usize loAtom = some loVal
  /-- upper bound evaluates to `hiVal` -/
  hiEval : Atom.evalScalar width base.state.cells .usize hiAtom = some hiVal
  /-- Core slice evaluation produced `out` -/
  evalOut :
    (match base.state.get path with
      | some (.agg elems) =>
        if loVal ≤ hiVal ∧ hiVal ≤ elems.length then
          some (Outcome.value (.slice path loVal (hiVal - loVal)) base.state.tick)
        else none
      | some (.slice array start len) =>
        if loVal ≤ hiVal ∧ hiVal ≤ len then
          some (Outcome.value (.slice array (start + loVal) (hiVal - loVal)) base.state.tick)
        else none
      | _ => none) =
      some out
  /-- type check continuation -/
  checks :
    (match rP.val.ty with
      | .arr elem _ => do
        if exclusive then
          Check.expectWritable base.chk.ctx place "`&mut` slice"
        return some (Ty.slice exclusive elem)
      | .slice ex elem => do
        if exclusive && !ex then
          throw "an exclusive slice of a shared slice"
        return some (Ty.slice exclusive elem)
      | t => throw s!"a slice of a value of type {repr t}, which is not an array or slice") =
      .ok base.chk.ty
  /-- lowering continuation after evaluating both bounds -/
  rest : sliceTailM base.low rP.val rLo.val rHi.val rHi.mid = .ok (base.low.code, base.low.after)

/-- Unpacks the shared monadic tail of `lowerSlice` and finishes via `before.stores` and
`sliceTail_stored`. -/
private theorem slice_sim_finish {width : Width} {fi : SliceFinishInput width}
    (s : SlicePrefix width)
    (hPre :
      FreshPhaseRun s.base.run.flat s.base.low.before fi.afterBase (seqs fi.preStmts)
        (fun fst' =>
          s.base.chk.ty = some (.slice s.exclusive fi.elem) ∧
            SlicePrefixPost s.base.run s.base.low.scope fi.afterBase fst' s.exclusive fi.elem
              fi.args)
        { s.base.flatState with cost := s.base.flatState.cost + 1 } fi.fst₄)
    (hTail :
      (do
            let (ac, ptr) ←
              indexAddr (.slot fi.args.baseSlot) fi.args.lop (fi.elem.size s.base.low.scope.width)
            let len ← freshSlot
            let pair ← freshSlot
            let _ ← freshSlot
            let c3 ← copy s.base.low.scope.width (.slice false fi.elem) (.pair pair) s.base.low.dest
            pure
                (seqs
                  ([Flat.Stmt.tick 1] ++ fi.preStmts ++
                    [ac, .bin len .sub fi.args.hop fi.args.lop, .mov pair (.slot ptr),
                      .mov (pair + 1) (.slot len), c3])))
          fi.afterBase =
        .ok (s.base.low.code, s.base.low.after)) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState
        (.value (.slice fi.args.array (fi.args.start + fi.args.lo) (fi.args.hi - fi.args.lo))
          s.base.state.tick)
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨rAc, sAc⟩ := BindStep.of_bind hTail
  obtain ⟨rLen, sLen⟩ := BindStep.of_bind sAc.next
  obtain ⟨hLenEq, hMidLen⟩ := freshSlot_ok.1 sLen.first
  obtain ⟨rP, sP⟩ := BindStep.of_bind sLen.next
  obtain ⟨hPEq, hMidP⟩ := freshSlot_ok.1 sP.first
  obtain ⟨rL, sL⟩ := BindStep.of_bind sP.next
  obtain ⟨-, hMidL⟩ := freshSlot_ok.1 sL.first
  obtain ⟨rC3, sC3⟩ := BindStep.of_bind sL.next
  obtain ⟨lowCode, hAfter⟩ := M.pure_ok.1 sC3.next
  have acOk := sAc.first
  have c3Ok := sC3.first
  rw [s.before.inv.scopeWidth] at acOk c3Ok
  rw [hPEq, hMidL, hMidP, hMidLen, hAfter] at c3Ok
  rw [hLenEq, hPEq, hMidLen] at lowCode
  have gI :=
    grows_indexAddr (.slot fi.args.baseSlot) fi.args.lop (Ty.size width fi.elem) fi.afterBase
      rAc.val rAc.mid acOk
  have gC3 :=
    grows_copy width (.slice false fi.elem) (.pair (rAc.mid.nextSlot + 1)) s.base.low.dest
      { rAc.mid with nextSlot := rAc.mid.nextSlot + 1 + 1 + 1 } rC3.val s.base.low.after c3Ok
  have hCodeEq :
    Flat.Stmt.seq (.tick 1)
        (seqs
          (fi.preStmts ++
            [rAc.val.1, .bin rAc.mid.nextSlot .sub fi.args.hop fi.args.lop,
              .mov (rAc.mid.nextSlot + 1) (.slot rAc.val.2),
              .mov (rAc.mid.nextSlot + 1 + 1) (.slot rAc.mid.nextSlot), rC3.val])) =
      s.base.low.code := by
    simpa [seqs] using lowCode
  rw [← hCodeEq]
  refine
    Before.stores (c :=
      ⟨s.base.run, s.base.low, s.base.chk, .slice s.exclusive s.place s.loAtom s.hiAtom,
        s.base.state, s.base.flatState⟩)
      (s :=
      ⟨fi.fst₄, .slice s.exclusive fi.elem, fi.afterBase,
        .slice fi.args.array (fi.args.start + fi.args.lo) (fi.args.hi - fi.args.lo),
        seqs
          (fi.preStmts ++
            [rAc.val.1, .bin rAc.mid.nextSlot .sub fi.args.hop fi.args.lop,
              .mov (rAc.mid.nextSlot + 1) (.slot rAc.val.2),
              .mov (rAc.mid.nextSlot + 1 + 1) (.slot rAc.mid.nextSlot), rC3.val])⟩)
      s.before
      ⟨hPre.post.1, hPre.fresh, hPre.grows,
        gI.trans ((Alloc.Grows.bump rAc.mid (1 + 1 + 1)).trans gC3), by simp⟩
      fun ready => ?_
  obtain ⟨fst', reachT, stored⟩ :=
    sliceTail_stored ⟨s.base, fi, rAc, rC3.val, s.exclusive, hPre.post.2, ready, acOk, c3Ok⟩
  exact ⟨fst', Reaches.seqs_append hPre.reaches reachT, stored⟩

/-- Intermediate Flat states and bound-evaluation facts shared by the array and slice arms of
`slice_sim_body`. This is a mix of intermediate Flat states and proof evidence. -/
private structure SliceBounds {width : Width} (s : SlicePrefix width) where
  /-- Flat state after resolving the base place -/
  fst₁ : Flat.State width.bits
  /-- Flat state after evaluating the lower bound -/
  fst₂ : Flat.State width.bits
  /-- Flat state after evaluating the upper bound -/
  fst₃ : Flat.State width.bits
  /-- base place resolution state -/
  found :
    PlaceFound s.base.run s.base.low.scope s.base.low.before s.rP.mid s.rP.val
      { s.base.flatState with cost := s.base.flatState.cost + 1 } fst₁ s.path
  /-- lower bound phase run -/
  runL :
    FreshPhaseRun s.base.run.flat s.rP.mid s.rLo.mid s.rLo.val.1
      (fun fst' => s.rLo.val.2.eval fst'.frame = BitVec.ofNat width.bits s.loVal) fst₁ fst₂
  /-- upper bound phase run -/
  runH :
    FreshPhaseRun s.base.run.flat s.rLo.mid s.rHi.mid s.rHi.val.1
      (fun fst' => s.rHi.val.2.eval fst'.frame = BitVec.ofNat width.bits s.hiVal) fst₂ fst₃
  /-- allocator grew through resolving the base place -/
  g₁ : Alloc.Grows s.base.low.before s.rP.mid
  /-- upper bound fits in a machine word -/
  hiLt : s.hiVal < 2 ^ width.bits
  /-- both bound operands read only slots below `s.rHi.mid` -/
  below₃ : ∀ k, (s.rLo.val.2 = .slot k ∨ s.rHi.val.2 = .slot k) → k < s.rHi.mid.nextSlot
  /-- prefix touches only temporaries above `s.base.low.before` -/
  fresh₃ :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 } fst₃
  /-- lower bound operand evaluates to `s.loVal` in `fst₃` -/
  loEval₃ : s.rLo.val.2.eval fst₃.frame = BitVec.ofNat width.bits s.loVal

/-- Composes the three prefix phases of `SliceBounds` with one trailing statement. -/
private theorem SliceBounds.reachesWith {width : Width} {s : SlicePrefix width}
    (bnd : SliceBounds s) {stmt : Flat.Stmt} {fst₄ : Flat.State width.bits}
    (hStep : Reaches s.base.run.flat stmt bnd.fst₃ fst₄) :
    Reaches s.base.run.flat (seqs [s.rP.val.code, s.rLo.val.1, s.rHi.val.1, stmt])
      { s.base.flatState with cost := s.base.flatState.cost + 1 } fst₄ :=
  Reaches.seqs_cons bnd.found.reach
    (Reaches.seqs_cons bnd.runL.reaches (Reaches.seqs_cons (ss := [_]) bnd.runH.reaches hStep))

/-- An exclusive slice requires its resolved home to be writable. -/
private theorem slice_home_writable {width : Width} {s : SlicePrefix width} {home : PathHome}
    (hHome : homeIn s.base.run s.base.low.scope s.path = some home)
    (wr : s.exclusive = true → Check.placeWritable s.base.chk.ctx s.place = .ok true) :
    (!s.exclusive || home.writable) = true := by
  cases hEx : s.exclusive with
  | false => rfl
  | true =>
    simpa using
      RootWritable.home (env := ⟨s.base.run, s.base.low.scope⟩) (s.hFound.writable (wr hEx)) hHome

/-- Array-place arm of `slice_sim_body`. -/
private theorem slice_sim_arr {width : Width} {s : SlicePrefix width} (bnd : SliceBounds s)
    (hTy : ∃ elem count, s.rP.val.ty = .arr elem count) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨elem, count, hTy⟩ := hTy
  have eval := s.evalOut
  have rest := s.rest
  simp only [sliceTailM, hTy] at rest
  cases hLoc : s.rP.val.loc with
  | mem a o =>
    simp only [hLoc, pure_bind] at rest
    obtain ⟨rB, sB⟩ := BindStep.of_bind rest
    obtain ⟨hBEq, hMidB⟩ := freshSlot_ok.1 sB.first
    let c₁ : InvStateCtx width :=
      ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state.tick, bnd.fst₁⟩
    have hAt : LocAt c₁.run c₁.scope c₁.flatState (.arr elem count) s.path (.mem a o) := by
      simpa [c₁, hTy, hLoc] using bnd.found.at_
    obtain ⟨home, hHome⟩ := LocAt.memView (c := c₁) (p := ⟨.arr elem count, s.path, .mem a o⟩) hAt
    obtain ⟨elems, hGet, hLen⟩ :=
      LocAt.asArr (c := c₁) (p := ⟨.arr elem count, s.path, .mem a o⟩)
        (bnd.found.fresh.inv s.before.inv.tick) hAt
    simp only [show s.base.state.get s.path = some (.agg elems) from hGet] at eval
    split at eval <;> try cases eval
    rename_i hBnds
    rw [← Option.some.inj eval]
    obtain ⟨wr, checks'⟩ :=
      expectWritableIf_ok ⟨s.base.chk.ctx, s.place, "`&mut` slice", s.exclusive⟩
        (by simpa only [hTy] using s.checks)
    have hAB := (bnd.found.below a (by simp [hLoc, locSlots])).1
    have hBinEq :
      Flat.BinOp.eval .add (bnd.fst₃.frame.slots a) (BitVec.ofNat width.bits o) =
        BitVec.ofNat width.bits home.addr := by
      simpa [c₁, Flat.BinOp.eval,
        bnd.runH.fresh.slots a (Nat.lt_of_lt_of_le hAB bnd.runL.grows.slots),
        bnd.runL.fresh.slots a hAB] using hHome.wordEq
    have hG3 := (bnd.g₁.trans bnd.runL.grows).trans bnd.runH.grows
    have hFSet :=
      OnlyFresh.set (alloc := s.rHi.mid) (fst := bnd.fst₃) (Nat.le_refl _)
        (BitVec.ofNat width.bits home.addr)
    simpa only [Nat.zero_add] using
      slice_sim_finish s (fi :=
        ⟨elem,
          [s.rP.val.code, s.rLo.val.1, s.rHi.val.1,
            .bin s.rHi.mid.nextSlot .add (.slot a) (.imm o)],
          { s.rHi.mid with nextSlot := s.rHi.mid.nextSlot + 1 },
          { bnd.fst₃ with
            frame := bnd.fst₃.frame.set s.rHi.mid.nextSlot (BitVec.ofNat width.bits home.addr) },
          ⟨s.rHi.mid.nextSlot, s.rLo.val.2, s.rHi.val.2, s.loVal, s.hiVal, s.path, home, count, 0⟩⟩)
        ⟨bnd.reachesWith (Reaches.bin_to ⟨s.rHi.mid.nextSlot, .add, .slot a, .imm o⟩ hBinEq),
          bnd.fresh₃.trans (hFSet.mono hG3.slots), hG3.trans (Alloc.Grows.bump _ 1), by
          simpa [pure, Except.pure, Except.ok.injEq] using checks'.symm,
          ⟨Nat.lt_succ_self _, hHome.homeEq, hHome.tyEq, slice_home_writable hHome.homeEq wr, by
            simp [Frame.set_slots], hBnds.1, bnd.hiLt, by
            simpa only [Nat.zero_add, ← hLen] using hBnds.2, fun k hk =>
            Nat.lt_succ_of_lt (bnd.below₃ k hk),
            (hFSet.operand fun k hk => bnd.below₃ k (.inl hk)).trans bnd.loEval₃,
            (hFSet.operand fun k hk => bnd.below₃ k (.inr hk)).trans bnd.runH.post⟩⟩
        (by simpa [hBEq, hMidB] using sB.next)
  | _ => simp only [hLoc, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

/-- Slice-place arm of `slice_sim_body`. -/
private theorem slice_sim_slice {width : Width} {s : SlicePrefix width} (bnd : SliceBounds s)
    (hTy : ∃ exIn elem, s.rP.val.ty = .slice exIn elem) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨exIn, elem, hTy⟩ := hTy
  have checks := s.checks
  have eval := s.evalOut
  have rest := s.rest
  simp only [sliceTailM, hTy] at rest
  rw [hTy] at checks
  cases hLoc : s.rP.val.loc with
  | none
  | slot _
  | mem _ _ => simp only [hLoc, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
  | pair f =>
    simp only [hLoc, pure_bind] at rest
    obtain ⟨sv⟩ :=
      LocAt.asSlice (c :=
        ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state.tick, bnd.fst₁⟩) (p :=
        ⟨.slice exIn elem, s.path, .pair f⟩) (bnd.found.fresh.inv s.before.inv.tick)
        (by simpa [hTy, hLoc] using bnd.found.at_)
    simp only [show s.base.state.get s.path = some (.slice sv.array sv.start sv.len) from
          sv.getEq] at eval
    split at eval <;> try cases eval
    rename_i hBnds
    rw [← Option.some.inj eval]
    dsimp only at checks
    cases hBad : (s.exclusive && !exIn) <;>
      simp only [hBad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at checks
    have hBaseWr : (!s.exclusive || sv.home.writable) = true := by
      cases hExS : s.exclusive
      · simp
      · simp only [hExS, Bool.true_and, Bool.not_eq_false'] at hBad
        have hShWr := sv.writable
        simp [hBad] at hShWr
        simp [hShWr]
    have hG3 := (bnd.g₁.trans bnd.runL.grows).trans bnd.runH.grows
    have hBaseVal :
      bnd.fst₃.frame.slots f =
        BitVec.ofNat width.bits (sv.home.addr + sv.start * elem.size width) := by
      rw [bnd.runH.fresh.slots f
          (Nat.lt_of_lt_of_le sv.slotBelow (bnd.g₁.trans bnd.runL.grows).slots),
        bnd.runL.fresh.slots f (Nat.lt_of_lt_of_le sv.slotBelow bnd.g₁.slots)]
      exact sv.ptrVal
    exact
      slice_sim_finish s (fi :=
        ⟨elem, [s.rP.val.code, s.rLo.val.1, s.rHi.val.1, .skip], s.rHi.mid, bnd.fst₃,
          ⟨f, s.rLo.val.2, s.rHi.val.2, s.loVal, s.hiVal, sv.array, sv.home, sv.count, sv.start⟩⟩)
        ⟨Reaches.seqs_cons bnd.found.reach
            (Reaches.seqs_cons bnd.runL.reaches
              (Reaches.seqs_cons (ss := [_]) bnd.runH.reaches (Reaches.skip bnd.fst₃))),
          bnd.fresh₃, hG3, checks.symm,
          ⟨Nat.lt_of_lt_of_le sv.slotBelow hG3.slots, sv.homeEq, sv.tyEq, hBaseWr, hBaseVal,
            hBnds.1, bnd.hiLt, by
            dsimp only
            have := sv.inside
            have := hBnds.2
            omega, bnd.below₃, bnd.loEval₃, bnd.runH.post⟩⟩
        rest

/-- Evaluates the bounds and dispatches array and slice places to `slice_sim_arr` and
`slice_sim_slice`. -/
private theorem slice_sim_body {width : Width} (s : SlicePrefix width) :
    ∃ fuel,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out
        (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨fst₁, found⟩ := s.hFound.found
  have g₁ := grows_resolve s.hRes
  have g₂ := grows_atomOp s.hLo
  have inv₀ := s.before.inv.tick
  have inv₁ := (found.fresh.inv inv₀).realloc (inv₀.allocated.grow g₁)
  obtain ⟨fst₂, runL⟩ := by
    simpa only [Scalar.word_of_ne width (s := .usize) (by decide)] using
      FreshPhase.of_atomOperand inv₁ s.hLo (Atom.evalScalar_eval s.loEval)
  have inv₂ := (runL.fresh.inv inv₁).realloc (inv₀.allocated.grow (g₁.trans g₂))
  obtain ⟨fst₃, runH⟩ := by
    simpa only [Scalar.word_of_ne width (s := .usize) (by decide)] using
      FreshPhase.of_atomOperand inv₂ s.hHi (Atom.evalScalar_eval s.hiEval)
  have lBelow : ∀ k, s.rLo.val.2 = .slot k → k < s.rLo.mid.nextSlot := fun k hk => by
    have hLo := s.hLo
    rw [show s.rLo.val = (s.rLo.val.1, .slot k) from Prod.ext rfl hk] at hLo
    exact
      atomOperand_below (c := ⟨s.base.run, s.base.low.scope, s.rP.mid, s.base.state.tick, fst₁⟩)
        inv₁ ⟨s.loAtom, s.rLo.val.1, k, s.rLo.mid⟩ hLo
  have bnd : SliceBounds s :=
    ⟨fst₁, fst₂, fst₃, found, runL, runH, g₁, by
      simpa only [Scalar.size] using
        Inv.atom_lt (c :=
          ⟨s.base.run, s.base.low.scope, s.base.low.before, s.base.state.tick,
            { s.base.flatState with cost := s.base.flatState.cost + 1 }⟩)
          (q := ⟨s.hiAtom, .usize, s.hiVal⟩) inv₀ (Atom.evalScalar_eval s.hiEval),
      fun k hk =>
      hk.elim (fun h => Nat.lt_of_lt_of_le (lBelow k h) (grows_atomOp s.hHi).slots) fun h => by
        have hHi := s.hHi
        rw [show s.rHi.val = (s.rHi.val.1, .slot k) from Prod.ext rfl h] at hHi
        exact
          atomOperand_below (c :=
            ⟨s.base.run, s.base.low.scope, s.rLo.mid, s.base.state.tick, fst₂⟩) inv₂
            ⟨s.hiAtom, s.rHi.val.1, k, s.rHi.mid⟩ hHi,
      found.fresh.trans ((runL.fresh.mono g₁.slots).trans (runH.fresh.mono (g₁.trans g₂).slots)),
      (runH.fresh.operand lBelow).trans runL.post⟩
  cases hTy : s.rP.val.ty with
  | arr elem count => exact slice_sim_arr bnd ⟨elem, count, hTy⟩
  | slice exIn elem => exact slice_sim_slice bnd ⟨exIn, elem, hTy⟩
  | _ =>
    have rest := s.rest
    simp only [sliceTailM, hTy, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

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
  obtain ⟨_, -, hT1⟩ := simExBind_ok (by simpa only [Check.typeOf] using before.typed)
  obtain ⟨_, -, hT2⟩ := simExBind_ok hT1
  obtain ⟨t, typedP, hT3⟩ := simExBind_ok hT2
  simp only [Exp.eval] at eval
  split at eval
  case h_2 => simp only [reduceCtorEq] at eval
  rename_i path l h hres hl hh
  rw [before.inv.runOk.coreWidth] at hl hh
  have hFound :=
    Before.placeFound (c := ⟨run, low, chk, .slice exclusive p lo hi, st, fst⟩) (q :=
      ⟨p, rP.val, rP.mid, t, path⟩) before ⟨stepP.first, typedP, hres⟩
  dsimp only at hFound
  have hTyEq := hFound.ty
  rw [← hTyEq] at hT3 hFound
  exact
    slice_sim_body
      ⟨⟨run, low, chk, st, fst⟩, exclusive, p, lo, hi, rP, rLo, rHi, path, l, h, out, before,
        stepP.first, stepLo.first, stepHi.first, hFound, hl, hh, eval, hT3, stepHi.next⟩

end Millipede.Lower.Sim

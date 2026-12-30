module

public import Millipede.Compile.LowerCtBase

/-!
# Atom, place, and reference-preservation lemmas for constant-time lowering

Establishes leakage equivalence for lowering public scalar atoms and places, plus reference-cell
preservation across Core memory writes and call write-backs. Used by `Millipede.Compile.LowerCtExpr`
for expression cases that read atoms, resolve places, or update mutable state.

The module exports four groups of lemmas:
- `AtomPubReq`, `AtomPubOut`, and `atomOperand_pub_eq` prove that lowering a public scalar atom
  produces equal operand words and identical leakage traces.
- `ArrAtQuery`, `arr_len_eq`, `SlicePlaceReq`, `SlicePlaceOut`, and `slice_place_holds` establish
  length and base-pointer agreement for arrays and slices.
- `PlaceQuery`, `PlaceOk`, and `resolvePlace_sameLeak` prove that resolving any Core place with
  public indices reaches the same Core path, agrees on any memory base slot, and emits identical
  leakage traces.
- `KeepsRefs`, `set_keeps_refs`, `WriteBackReq`, `WriteBackOk`, `writeBack_keeps_refs`,
  `RefAgree.of_keepsRefs`, and `RefAgree.pop` preserve reference agreement across Core updates.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Public atom lowering -/

/-- Inputs specifying one public scalar atom lowering check. This is data. -/
public structure AtomPubReq where
  /-- Core atom being lowered -/
  atom : Atom
  /-- Flat code produced by `Lower.atomOperand` -/
  code : Flat.Stmt
  /-- Flat operand produced by `Lower.atomOperand` -/
  op : Flat.Operand
  /-- allocator state after `Lower.atomOperand` -/
  after : Alloc
  /-- label tree assigned to `atom` -/
  label : LabelTree
  /-- scalar type of the evaluated value -/
  scalar : Scalar
  /-- numeric scalar value in Core -/
  val : Nat

/-- Evidence that `req` lowers a public scalar atom in `cs`. This is proof-only evidence. -/
public structure AtomPubReq.Ok (cs : CtState) (req : AtomPubReq) : Prop where
  /-- lowering `req.atom` produces `(req.code, req.op)` and `req.after` -/
  lowered : Lower.atomOperand cs.scope req.atom cs.alloc = .ok ((req.code, req.op), req.after)
  /-- label checking `req.atom` produces `req.label` -/
  labelOk : atomLabel cs.cells req.atom = .ok req.label
  /-- `req.label` is public -/
  pub : req.label.isSecret = false
  /-- the first Core state evaluates `req.atom` to `.scalar req.scalar req.val` -/
  eval₁ : req.atom.eval .w64 cs.st₁.cells = some (.scalar req.scalar req.val)

/-- Outcome of lowering a public scalar atom across two related states. This is proof-only
evidence bundled for callers of `atomOperand_pub_eq`. -/
public structure AtomPubOut (cs : CtState) (req : AtomPubReq) (fst₁' fst₂' : Flat.State 64) :
    Prop where
  /-- the second Core state evaluates `req.atom` to the same scalar value -/
  eval₂ : req.atom.eval .w64 cs.st₂.cells = some (.scalar req.scalar req.val)
  /-- the first Flat run executes `req.code` to `fst₁'` -/
  reach₁ : Reaches cs.pr.lctx₁.ctx req.code cs.fst₁ fst₁'
  /-- the second Flat run executes `req.code` to `fst₂'` -/
  reach₂ : Reaches cs.pr.lctx₂.ctx req.code cs.fst₂ fst₂'
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak cs.pr.lctx₁ cs.pr.lctx₂ req.code cs.fst₁ cs.fst₂
  /-- the first run writes only fresh slots above `cs.alloc` -/
  fresh₁ : OnlyFresh cs.alloc cs.fst₁ fst₁'
  /-- the second run writes only fresh slots above `cs.alloc` -/
  fresh₂ : OnlyFresh cs.alloc cs.fst₂ fst₂'
  /-- the lowered operand evaluates to the encoded scalar word in `fst₁'` -/
  word₁ : req.op.eval fst₁'.frame = BitVec.ofNat 64 (req.scalar.word .w64 req.val)
  /-- the lowered operand evaluates to the encoded scalar word in `fst₂'` -/
  word₂ : req.op.eval fst₂'.frame = BitVec.ofNat 64 (req.scalar.word .w64 req.val)

/-- Lowering a public scalar atom produces equal operand words and identical leakage traces. -/
public theorem atomOperand_pub_eq {cs : CtState} {req : AtomPubReq} (ct : CtInv cs)
    (h : req.Ok cs) : ∃ fst₁' fst₂', AtomPubOut cs req fst₁' fst₂' := by
  have hev₂ : req.atom.eval .w64 cs.st₂.cells = some (.scalar req.scalar req.val) := by
    rw [← Rel.atom_eq (q := ⟨.w64, req.atom, req.label⟩) ct.rel ⟨h.labelOk, h.pub⟩, h.eval₁]
  obtain ⟨f₁, fst₁', hw₁⟩ :=
    atomOperand_word
      ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁, req.code, req.op, req.after, req.scalar,
        req.val⟩
      ct.inv₁ h.lowered h.eval₁
  obtain ⟨f₂, fst₂', hw₂⟩ :=
    atomOperand_word
      ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂, req.code, req.op, req.after, req.scalar,
        req.val⟩
      ct.inv₂ h.lowered hev₂
  have r₁ : Reaches cs.pr.lctx₁.ctx req.code cs.fst₁ fst₁' := ct.reach₁ ⟨f₁, hw₁.1⟩
  have r₂ : Reaches cs.pr.lctx₂.ctx req.code cs.fst₂ fst₂' := ct.reach₂ ⟨f₂, hw₂.1⟩
  have hsf :=
    safe_atomOperand (s := ⟨⟨fun _ => False, cs.alloc, req.after⟩, cs.scope⟩)
      ⟨ct.inv₁.scopeWidth, fun _ => False.elim⟩ h.lowered
  exact
    ⟨fst₁', fst₂', hev₂, r₁, r₂,
      (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, cs.fst₁, cs.fst₂, fst₁', fst₂'⟩)
          ⟨⟨ct.dataAddrEq, fun _ => False.elim⟩, r₁, r₂⟩).1,
      hw₁.2.1, hw₂.2.1, hw₁.2.2, hw₂.2.2⟩

/-- A `placeLabel` check implies `viewPlace` with the same `PlaceLabel`. -/
public theorem viewPlace_of_placeLabel' {cells : List LabelCheck.Cell} {p : Core.Place}
    {pl : PlaceLabel} (h : placeLabel cells p = .ok pl) : viewPlace cells p = .ok pl := by
  cases p with
  | var idx =>
    simp only [placeLabel] at h
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at h
    | some c =>
      simp only [hc] at h
      split at h <;> simp [LabelCheck.refuse] at h
      subst h
      simp [viewPlace, viewLabel, hc]
  | _ => exact h

/-- Inputs locating an array value in one Core/Flat simulation state. This is data. -/
public structure ArrAtQuery where
  /-- 64-bit simulation run -/
  run : Run .w64
  /-- lowering variable scope -/
  scope : Lower.Scope
  /-- allocator state -/
  alloc : Alloc
  /-- Core state -/
  st : Core.State
  /-- Flat state -/
  fst : Flat.State 64
  /-- Core path pointing to the array -/
  path : Path
  /-- memory home of `path` -/
  home : PathHome
  /-- element type of the array -/
  elem : Ty
  /-- compile-time length of the array -/
  len : Nat

/-- Evidence that an `ArrAtQuery` refers to a valid array home under `Inv`. This is proof-only
evidence. -/
public structure ArrAtQuery.Ok (q : ArrAtQuery) : Prop where
  /-- the Flat state satisfies `Inv` -/
  inv : Inv q.run q.scope q.alloc q.st q.fst
  /-- `q.home` is the memory home of `q.path` -/
  homeEq : homeIn q.run q.scope q.path = some q.home
  /-- `q.home` has array type `.arr q.elem q.len` -/
  tyEq : q.home.ty = .arr q.elem q.len

/-- An array path whose home has type `.arr elem len` evaluates to an aggregate of length `len`. -/
public theorem arr_len_eq {q : ArrAtQuery} (hq : q.Ok) :
    ∃ es, q.st.get q.path = some (.agg es) ∧ es.length = q.len := by
  obtain ⟨_, v, hv⟩ := hq.inv.pathValue hq.homeEq
  obtain ⟨gv, _, hbe⟩ := hv
  have enc := hbe.1
  cases v <;> simp only [hq.tyEq, Ty.encodeIn, reduceCtorEq] at enc
  refine ⟨_, gv, ?_⟩
  split at enc
  · assumption
  · cases enc

/-! ## Slice and place resolution -/

/-- Inputs specifying a slice variable held in a slot pair. This is data. -/
public structure SlicePlaceReq where
  /-- Core path of the slice variable -/
  bp : Path
  /-- cell layout entry for `bp.root` -/
  cell : Lower.Sim.Cell
  /-- exclusivity flag of the slice type -/
  exclusive : Bool
  /-- element type of the slice -/
  elem : Ty
  /-- first slot holding the slice pointer -/
  slot : Nat
  /-- Core value read at `bp` in the first state -/
  val₁ : Val

/-- Evidence that `req` describes a slice cell in `cs`. This is proof-only evidence. -/
public structure SlicePlaceReq.Ok (cs : CtState) (req : SlicePlaceReq) : Prop where
  /-- the path points directly to a root cell -/
  selNil : req.bp.sel = []
  /-- `req.cell` is the layout cell of `req.bp.root` in the first run -/
  cellEq : cellAt (cellsOf cs.pr.run₁ cs.scope) req.bp.root = some req.cell
  /-- the cell lives in slot pair `req.slot` -/
  placeEq : req.cell.place = .pair req.slot
  /-- the cell has slice type `.slice req.exclusive req.elem` -/
  tyEq : req.cell.ty = .slice req.exclusive req.elem
  /-- the first Core state reads `req.val₁` at `req.bp` -/
  get₁ : cs.st₁.get req.bp = some req.val₁

/-- Agreement on a slice-typed place across two related states. This is proof-only evidence
returned by `slice_place_holds`. -/
public structure SlicePlaceOut (cs : CtState) (req : SlicePlaceReq) (array : Path)
    (start len : Nat) : Prop where
  /-- the first value is the slice with base `array`, offset `start`, and length `len` -/
  val₁ : req.val₁ = .slice array start len
  /-- the second Core state reads the same slice at `req.bp` -/
  get₂ : cs.st₂.get req.bp = some (.slice array start len)
  /-- both Flat frames hold the same slice base pointer in slot `req.slot` -/
  slotEq : cs.fst₁.frame.slots req.slot = cs.fst₂.frame.slots req.slot

/-- A slice variable held in a slot pair agrees on its slice metadata and pointer slot across two
`CtInv`-related states. -/
public theorem slice_place_holds {cs : CtState} {req : SlicePlaceReq} (ct : CtInv cs)
    (h : req.Ok cs) : ∃ array start len, SlicePlaceOut cs req array start len := by
  have hbp : req.bp = ⟨req.bp.root, []⟩ := by
    cases h' : req.bp with
    | mk rt sl =>
      have hsel := h.selNil
      simp only [h'] at hsel
      simp [hsel]
  have hg₁ := h.get₁
  have hlt₁ : req.bp.root < cs.st₁.cells.length := by
    rw [hbp] at hg₁
    clear hbp
    simp only [State.get, State.cellAt] at hg₁
    split at hg₁ <;> simp_all
  have hst₁ : cs.st₁.cells[cs.st₁.cells.length - 1 - req.bp.root]? = some req.val₁ := by
    rw [← cellAt_eq hlt₁]
    rw [hbp] at hg₁
    cases hv : cs.st₁.cellAt req.bp.root <;> simp [State.get, Val.get, hv] at hg₁
    rw [hg₁]
  have hc₁' :
    (cellsOf cs.pr.run₁ cs.scope)[cs.st₁.cells.length - 1 - req.bp.root]? = some req.cell := by
    rw [show
        cs.st₁.cells.length - 1 - req.bp.root =
          (cellsOf cs.pr.run₁ cs.scope).length - 1 - req.bp.root
        by
        have := ct.inv₁.cells.1
        omega]
    exact (cellAt_index h.cellEq).2
  have holds₁ := ct.inv₁.cells.2 _ _ _ hc₁' hst₁
  cases hv₁ : req.val₁ <;> simp only [hv₁, Lower.Sim.Holds, h.placeEq, h.tyEq] at holds₁
  rename_i array start len
  rw [hv₁] at hst₁
  have hlen₁ : cs.st₁.cells.length = cs.cells.length := ct.rel.holds₁.length
  have hlen₂ : cs.st₂.cells.length = cs.cells.length := ct.rel.holds₂.length
  have hc_at :=
    List.getElem?_eq_getElem (l := cs.cells)
      (show cs.cells.length - 1 - req.bp.root < cs.cells.length by omega)
  have href : cs.cells[cs.cells.length - 1 - req.bp.root].ref = true := by
    cases hcr : cs.cells[cs.cells.length - 1 - req.bp.root].ref
    · have hrf := (ct.rel.holds₁.cell _ _ _ hc_at (by rwa [← hlen₁])).1 hcr
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf
    · rfl
  have hst₂ :
    cs.st₂.cells[cs.st₂.cells.length - 1 - req.bp.root]? = some (.slice array start len) := by
    rw [hlen₂]
    exact (ct.refAgree _ _ hc_at href).symm.trans (by rwa [← hlen₁])
  have hc₂' :
    (cellsOf cs.pr.run₂ cs.scope)[cs.st₂.cells.length - 1 - req.bp.root]? = some req.cell := by
    rwa [← ct.cellsOf_eq, hlen₂, ← hlen₁]
  have holds₂ := ct.inv₂.cells.2 _ _ _ hc₂' hst₂
  simp only [Lower.Sim.Holds, h.placeEq, h.tyEq] at holds₂
  obtain ⟨_, _, hhm₁⟩ := holds₁
  obtain ⟨_, _, hhm₂⟩ := holds₂
  rw [congrFun ct.homeIn_eq array, hhm₂.1] at hhm₁
  obtain rfl := Option.some.inj hhm₁.1
  exact
    ⟨array, start, len, hv₁, by
      rw [hbp]
      simp [State.get, cellAt_eq (show req.bp.root < cs.st₂.cells.length by omega), hst₂, Val.get],
      hhm₁.2.2.2.2.2.1.trans hhm₂.2.2.2.2.2.1.symm⟩

/-- Inputs specifying one place-resolution check. This is data. -/
public structure PlaceQuery where
  /-- Core typing context -/
  ctx : Check.Ctx
  /-- Core place being resolved -/
  place : Core.Place
  /-- lowered result of `Lower.resolvePlace` -/
  res : Resolved
  /-- allocator state after `Lower.resolvePlace` -/
  mid : Alloc
  /-- Core type of `place` -/
  ty : Ty
  /-- Core path produced in the first run -/
  path : Path

/-- Evidence that a `PlaceQuery` is well-typed, lowered, and resolves in the first state. This is
proof-only evidence. -/
public structure PlaceQuery.Ok (cs : CtState) (q : PlaceQuery) : Prop where
  /-- `cs.scope` agrees with `q.ctx` -/
  agrees : Agrees cs.scope q.ctx
  /-- lowering `q.place` yields `(q.res, q.mid)` -/
  lowered : resolvePlace cs.scope q.place cs.alloc = .ok (q.res, q.mid)
  /-- `q.place` has type `q.ty` in `q.ctx` -/
  typed : Check.placeTy q.ctx q.place = .ok q.ty
  /-- the first Core state resolves `q.place` to `q.path` -/
  resolve₁ : q.place.resolve .w64 cs.st₁ = some q.path

/-- Paired result of resolving a Core place across two related states. This is proof-only evidence
returned by `resolvePlace_sameLeak`. -/
public structure PlaceOk (cs : CtState) (q : PlaceQuery) (fst₁' fst₂' : Flat.State 64) : Prop where
  /-- the second Core state resolves `q.place` to `q.path` -/
  resolve₂ : q.place.resolve .w64 cs.st₂ = some q.path
  /-- the first Flat run reaches `fst₁'` with `PlaceFound` -/
  found₁ : PlaceFound cs.pr.run₁ cs.scope cs.alloc q.mid q.res cs.fst₁ fst₁' q.path
  /-- the second Flat run reaches `fst₂'` with `PlaceFound` -/
  found₂ : PlaceFound cs.pr.run₂ cs.scope cs.alloc q.mid q.res cs.fst₂ fst₂' q.path
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak cs.pr.lctx₁ cs.pr.lctx₂ q.res.code cs.fst₁ cs.fst₂
  /-- when the resolved location is in memory, both frames hold the same base address slot -/
  memEq : ∀ a o, q.res.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a

/-- Combining `resolvePlace_found` on both runs with a leakage-equality proof yields `PlaceOk`. -/
private theorem finishPlace {cs : CtState} {q : PlaceQuery} (ct : CtInv cs) (hq : q.Ok cs)
    (hres₂ : q.place.resolve .w64 cs.st₂ = some q.path)
    (hsl :
      ∀ {fst₁' fst₂'},
        PlaceFound cs.pr.run₁ cs.scope cs.alloc q.mid q.res cs.fst₁ fst₁' q.path →
          PlaceFound cs.pr.run₂ cs.scope cs.alloc q.mid q.res cs.fst₂ fst₂' q.path →
          SameLeak cs.pr.lctx₁ cs.pr.lctx₂ q.res.code cs.fst₁ cs.fst₂) :
    ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  have hsw := ct.inv₁.scopeWidth
  have hr₁ : q.place.resolve cs.scope.width cs.st₁ = some q.path := by
    rw [hsw]
    exact hq.resolve₁
  have hr₂ : q.place.resolve cs.scope.width cs.st₂ = some q.path := by
    rw [hsw]
    exact hres₂
  obtain ⟨_, pf₁Pair, _⟩ :=
    resolvePlace_found (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁ hq.agrees
      q.place ⟨hq.lowered, hq.typed, hr₁⟩
  obtain ⟨fst₁', pf₁⟩ := pf₁Pair
  obtain ⟨_, pf₂Pair, _⟩ :=
    resolvePlace_found (c := ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂⟩) ct.inv₂ hq.agrees
      q.place ⟨hq.lowered, hq.typed, hr₂⟩
  obtain ⟨fst₂', pf₂⟩ := pf₂Pair
  refine ⟨fst₁', fst₂', hres₂, pf₁, pf₂, hsl pf₁ pf₂, fun a o hloc => ?_⟩
  have hat₁ := pf₁.at_
  have hat₂ := pf₂.at_
  rw [hloc] at hat₁ hat₂
  obtain ⟨_, hh₁, ha₁⟩ := hat₁
  obtain ⟨_, hh₂, ha₂⟩ := hat₂
  rw [ct.homeIn_eq, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  exact
    (by
      simpa [BitVec.add_sub_cancel] using
        congrArg (· - BitVec.ofNat Width.w64.bits o) (ha₁.2.2.1.trans ha₂.2.2.1.symm) :
      fst₁'.frame.slots a = fst₂'.frame.slots a)

/-- Intermediate state after resolving the base place and lowering the index atom in an indexed
place. This is data. -/
private structure IndexStep (cs : CtState) where
  /-- place query for the base expression -/
  baseQ : PlaceQuery
  /-- atom query for the index expression -/
  idxReq : AtomPubReq
  /-- first Flat state after resolving the base place -/
  fst₁_b : Flat.State 64
  /-- second Flat state after resolving the base place -/
  fst₂_b : Flat.State 64
  /-- first Flat state after evaluating the index atom -/
  fst₁_i : Flat.State 64
  /-- second Flat state after evaluating the index atom -/
  fst₂_i : Flat.State 64

/-- Proof-only evidence for an `IndexStep`, bundling allocator growth, base resolution, and public
index lowering. -/
private structure IndexStep.Ok {cs : CtState} (s : IndexStep cs) : Prop where
  /-- resolving the base grows the allocator monotonically -/
  grows : Alloc.Grows cs.alloc s.baseQ.mid
  /-- the base place resolves to `PlaceOk` -/
  baseOk : PlaceOk cs s.baseQ s.fst₁_b s.fst₂_b
  /-- the index atom lowers to a public `usize` scalar -/
  idxOk : AtomPubOut (cs.withFresh s.baseQ.mid s.fst₁_b s.fst₂_b) s.idxReq s.fst₁_i s.fst₂_i
  /-- the index scalar type is `.usize` -/
  isUsize : s.idxReq.scalar = .usize

/-- Bundled data for the final address-computation step of an indexed place resolution. This is
data. -/
private structure IndexFinishReq (cs : CtState) where
  /-- place query for the indexed place -/
  q : PlaceQuery
  /-- intermediate base-and-index step data -/
  step : IndexStep cs
  /-- element type of the indexed sequence -/
  elem : Ty
  /-- frame slot holding the base address -/
  baseSlot : Nat
  /-- byte offset inside the element -/
  off : Nat

/-- Proof-only preconditions for `resolvePlace_index_finish`. -/
private structure IndexFinishOk {cs : CtState} (req : IndexFinishReq cs) : Prop where
  /-- the outer place query satisfies `PlaceQuery.Ok` -/
  qOk : req.q.Ok cs
  /-- the base-and-index step succeeded -/
  stepOk : req.step.Ok
  /-- the second Core run resolves the indexed place to `req.q.path` -/
  resolve₂ : req.q.place.resolve .w64 cs.st₂ = some req.q.path
  /-- both post-index frames hold the same base address in `req.baseSlot` -/
  slotEq : req.step.fst₁_i.frame.slots req.baseSlot = req.step.fst₂_i.frame.slots req.baseSlot

/-- Once `indexAddr` and the second Core path are established, an indexed place resolution
produces `PlaceOk`. -/
private theorem resolvePlace_index_finish {cs : CtState} {req : IndexFinishReq cs} (ct : CtInv cs)
    (h : IndexFinishOk req)
    (rest :
      (do
            let (addrCode, t) ←
              indexAddr (.slot req.baseSlot) req.step.idxReq.op (req.elem.size .w64)
            pure
                (Resolved.mk (seqs [req.step.baseQ.res.code, req.step.idxReq.code, addrCode])
                  (.mem t req.off) req.elem))
          req.step.idxReq.after =
        .ok (req.q.res, req.q.mid)) :
    ∃ fst₁' fst₂', PlaceOk cs req.q fst₁' fst₂' := by
  have hs := h.stepOk
  refine finishPlace ct h.qOk h.resolve₂ fun {fst₁' fst₂'} pf₁ pf₂ => ?_
  obtain ⟨addrRes, a₃, haddr⟩ := mBind_ok rest
  rcases addrRes with ⟨acode, t⟩
  obtain ⟨hresEq, _⟩ := M.pure_ok.1 haddr.2
  have hcode : req.q.res.code = seqs [req.step.baseQ.res.code, req.step.idxReq.code, acode] := by
    rw [← hresEq]
  have ct₁ := ct.ofFresh hs.grows hs.baseOk.found₁.fresh hs.baseOk.found₂.fresh
  have hr₁ :
    Reaches cs.pr.lctx₁.ctx (seqs [req.step.baseQ.res.code, req.step.idxReq.code, acode]) cs.fst₁
      fst₁' := by
    rw [← hcode]
    exact ct.reach₁ pf₁.reach
  have hr₂ :
    Reaches cs.pr.lctx₂.ctx (seqs [req.step.baseQ.res.code, req.step.idxReq.code, acode]) cs.fst₂
      fst₂' := by
    rw [← hcode]
    exact ct.reach₂ pf₂.reach
  rw [hcode]
  refine
    SameLeak.seq_tail
      ⟨ct.reach₁ hs.baseOk.found₁.reach, ct.reach₂ hs.baseOk.found₂.reach, hs.baseOk.sameLeak⟩
      ⟨hr₁, hr₂⟩ fun prMid => ?_
  refine
    SameLeak.seq_tail ⟨hs.idxOk.reach₁, hs.idxOk.reach₂, hs.idxOk.sameLeak⟩ prMid fun prAddr => ?_
  have hda := hs.idxOk.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans hs.idxOk.fresh₂.dataAddr.symm)
  have hsf :=
    (safe_indexAddr (s :=
        ⟨(SlotSet.ofSlot req.baseSlot).or (.ofOp req.step.idxReq.op), req.step.idxReq.after, a₃⟩)
        (by simp) (by cases req.step.idxReq.op <;> simp) haddr.1).1
  exact
    (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, req.step.fst₁_i, req.step.fst₂_i, fst₁', fst₂'⟩)
        ⟨(FrameAgree.ofSlot hda h.slotEq).or
            (FrameAgree.ofOp hda (hs.idxOk.word₁.trans hs.idxOk.word₂.symm)),
          prAddr.run₁, prAddr.run₂⟩).1

/-- Inputs connecting an `IndexStep` to a slice-typed base place. This is data. -/
private structure SliceIndexReq (cs : CtState) where
  /-- place query for the indexed place -/
  q : PlaceQuery
  /-- intermediate base-and-index step data -/
  step : IndexStep cs
  /-- exclusivity flag of the slice type -/
  exclusive : Bool
  /-- element type of the slice -/
  elem : Ty
  /-- first slot holding the slice pointer -/
  slot : Nat

/-- Evidence connecting a `SliceIndexReq` to the Core evaluation and lowered location. This is
proof-only evidence. -/
private structure SliceIndexReq.Ok {cs : CtState} (req : SliceIndexReq cs) : Prop where
  /-- the place is `.index req.step.baseQ.place req.step.idxReq.atom` -/
  placeEq : req.q.place = .index req.step.baseQ.place req.step.idxReq.atom
  /-- the first Core state resolves the indexed place to `req.q.path` -/
  res₁ : req.q.place.resolve .w64 cs.st₁ = some req.q.path
  /-- the first Core state resolves the base place to `req.step.baseQ.path` -/
  base₁ : req.step.baseQ.place.resolve .w64 cs.st₁ = some req.step.baseQ.path
  /-- both Core states evaluate the index atom to `req.step.idxReq.val` -/
  idxEq :
    req.step.idxReq.atom.evalScalar .w64 cs.st₁.cells .usize = some req.step.idxReq.val ∧
      req.step.idxReq.atom.evalScalar .w64 cs.st₂.cells .usize = some req.step.idxReq.val
  /-- the lowered base has slice type and slot pair `req.slot` -/
  sliceLoc :
    req.step.baseQ.res.ty = .slice req.exclusive req.elem ∧ req.step.baseQ.res.loc = .pair req.slot

/-- A slice base place in an indexed lookup yields path agreement and base-slot agreement. -/
private theorem resolvePlace_index_slice_eq {cs : CtState} {req : SliceIndexReq cs} (ct : CtInv cs)
    (hs : req.step.Ok) (h : req.Ok) :
    req.q.place.resolve .w64 cs.st₂ = some req.q.path ∧
      req.step.fst₁_i.frame.slots req.slot = req.step.fst₂_i.frame.slots req.slot := by
  have hat := hs.baseOk.found₁.at_
  rw [h.sliceLoc.2] at hat
  obtain ⟨hsel, c, hc⟩ := hat
  have hc₁ := hc.1
  have cplace := hc.2.1
  have cty := hc.2.2
  simp only [cellPlaceOf, Option.some.injEq] at cplace
  have hres₁ := h.res₁
  rw [h.placeEq] at hres₁ ⊢
  cases hg₁' : cs.st₁.get req.step.baseQ.path with
  | none => simp [Core.Place.resolve, h.base₁, h.idxEq.1, hg₁'] at hres₁
  | some
    v₁ =>
    obtain ⟨_, _, hspo⟩ :=
      slice_place_holds ct (req := ⟨req.step.baseQ.path, c, req.exclusive, req.elem, req.slot, v₁⟩)
        ⟨hsel, hc₁, cplace.symm, cty.trans h.sliceLoc.1, hg₁'⟩
    obtain ⟨_, spo⟩ := hspo
    have hf_lt : req.slot < cs.alloc.nextSlot :=
      (ct.inv₁.allocated.slots req.slot
          (List.mem_flatMap.2
            ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2, by
              simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
    have hfr₁ := hs.idxOk.fresh₁
    have hfr₂ := hs.idxOk.fresh₂
    dsimp only [CtState.withFresh] at hfr₁ hfr₂
    exact
      ⟨by
        have hv₁ := spo.val₁
        subst hv₁
        simpa only [Core.Place.resolve, h.base₁, h.idxEq.1, hs.baseOk.resolve₂, h.idxEq.2, hg₁',
          spo.get₂] using hres₁,
        by
        rw [hfr₁.slots req.slot (Nat.lt_of_lt_of_le hf_lt hs.grows.slots),
          hfr₂.slots req.slot (Nat.lt_of_lt_of_le hf_lt hs.grows.slots),
          hs.baseOk.found₁.fresh.slots req.slot hf_lt, hs.baseOk.found₂.fresh.slots req.slot hf_lt,
          spo.slotEq]⟩

/-- Inputs connecting an `IndexStep` to an array-typed base place. This is data. -/
private structure ArrIndexReq (cs : CtState) where
  /-- place query for the indexed place -/
  q : PlaceQuery
  /-- intermediate base-and-index step data -/
  step : IndexStep cs
  /-- element type of the array -/
  elem : Ty
  /-- compile-time length of the array -/
  len : Nat
  /-- base address slot of the array -/
  baseSlot : Nat
  /-- byte offset inside the base memory block -/
  off : Nat

/-- Evidence connecting an `ArrIndexReq` to the Core evaluation and lowered location. This is
proof-only evidence. -/
private structure ArrIndexReq.Ok {cs : CtState} (req : ArrIndexReq cs) : Prop where
  /-- the place is `.index req.step.baseQ.place req.step.idxReq.atom` -/
  placeEq : req.q.place = .index req.step.baseQ.place req.step.idxReq.atom
  /-- the first Core state resolves the indexed place to `req.q.path` -/
  res₁ : req.q.place.resolve .w64 cs.st₁ = some req.q.path
  /-- the first Core state resolves the base place to `req.step.baseQ.path` -/
  base₁ : req.step.baseQ.place.resolve .w64 cs.st₁ = some req.step.baseQ.path
  /-- both Core states evaluate the index atom to `req.step.idxReq.val` -/
  idxEq :
    req.step.idxReq.atom.evalScalar .w64 cs.st₁.cells .usize = some req.step.idxReq.val ∧
      req.step.idxReq.atom.evalScalar .w64 cs.st₂.cells .usize = some req.step.idxReq.val
  /-- the lowered base has array type and memory location `.mem req.baseSlot req.off` -/
  arrLoc :
    req.step.baseQ.res.ty = .arr req.elem req.len ∧
      req.step.baseQ.res.loc = .mem req.baseSlot req.off

/-- An array base place in an indexed lookup yields path agreement and base-slot agreement. -/
private theorem resolvePlace_index_arr_eq {cs : CtState} {req : ArrIndexReq cs} (ct : CtInv cs)
    (hs : req.step.Ok) (h : req.Ok) :
    req.q.place.resolve .w64 cs.st₂ = some req.q.path ∧
      req.step.fst₁_i.frame.slots req.baseSlot = req.step.fst₂_i.frame.slots req.baseSlot := by
  have hat₁ := hs.baseOk.found₁.at_
  have hat₂ := hs.baseOk.found₂.at_
  rw [h.arrLoc.2] at hat₁ hat₂
  obtain ⟨h₁, hh₁, hty₁'⟩ := hat₁
  obtain ⟨h₂, hh₂, hty₂'⟩ := hat₂
  obtain ⟨_, gv₁, hl₁⟩ :=
    arr_len_eq (q :=
      ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁, req.step.baseQ.path, h₁, req.elem, req.len⟩)
      ⟨ct.inv₁, hh₁, hty₁'.1.trans h.arrLoc.1⟩
  obtain ⟨_, gv₂, hl₂⟩ :=
    arr_len_eq (q :=
      ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂, req.step.baseQ.path, h₂, req.elem, req.len⟩)
      ⟨ct.inv₂, hh₂, hty₂'.1.trans h.arrLoc.1⟩
  have hres₁ := h.res₁
  rw [h.placeEq] at hres₁
  have ha_lt : req.baseSlot < req.step.baseQ.mid.nextSlot :=
    (hs.baseOk.found₁.below req.baseSlot (by simp [h.arrLoc.2, locSlots])).1
  have hfr₁ := hs.idxOk.fresh₁
  have hfr₂ := hs.idxOk.fresh₂
  dsimp only [CtState.withFresh] at hfr₁ hfr₂
  refine ⟨?_, ?_⟩
  · rw [h.placeEq]
    simpa only [Core.Place.resolve, h.base₁, h.idxEq.1, hs.baseOk.resolve₂, h.idxEq.2, gv₁, gv₂,
      hl₁, hl₂] using hres₁
  · rw [hfr₁.slots req.baseSlot ha_lt, hfr₂.slots req.baseSlot ha_lt]
    exact hs.baseOk.memEq req.baseSlot req.off h.arrLoc.2

/-- Inputs specifying an indexed place resolution with its base, index, and place label. This is
data. -/
private structure IndexPlaceReq where
  /-- place query for the indexed place -/
  q : PlaceQuery
  /-- base place being indexed -/
  base : Core.Place
  /-- index atom -/
  idx : Atom
  /-- label assigned by `viewPlace` -/
  pl : PlaceLabel

/-- Proof-only evidence that a `PlaceQuery` matches `p` and has public index labels under
`viewPlace`. -/
public structure PlaceQuery.ViewOk (cs : CtState) (q : PlaceQuery) (p : Core.Place)
    (pl : PlaceLabel) : Prop where
  /-- the place query satisfies `PlaceQuery.Ok` -/
  qOk : q.Ok cs
  /-- the queried place equals `p` -/
  placeEq : q.place = p
  /-- `viewPlace` assigns label `pl` to `p` -/
  viewEq : viewPlace cs.cells p = .ok pl
  /-- all index expressions in `p` are public -/
  pubIdx : pl.index = false

/-- Finishing the array-base branch of `resolvePlace_index_sameLeak`, handling both literal and
computed indices. -/
private theorem resolvePlace_index_arr_finish {cs : CtState} {req : IndexFinishReq cs}
    (ct : CtInv cs) (h : IndexFinishOk req)
    (hrest :
      (match req.step.idxReq.atom with
          | .lit _ v =>
            pure
              (Resolved.mk req.step.baseQ.res.code
                (.mem req.baseSlot (req.off + v * req.elem.size .w64)) req.elem)
          | _ => do
            let (addrCode, t) ←
              indexAddr (.slot req.baseSlot) req.step.idxReq.op (req.elem.size .w64)
            pure
                (Resolved.mk (seqs [req.step.baseQ.res.code, req.step.idxReq.code, addrCode])
                  (.mem t req.off) req.elem))
          req.step.idxReq.after =
        .ok (req.q.res, req.q.mid)) :
    ∃ fst₁' fst₂', PlaceOk cs req.q fst₁' fst₂' := by
  cases hidx : req.step.idxReq.atom with
  | lit _ _ =>
    rw [hidx] at hrest
    obtain ⟨hrEq, _⟩ := M.pure_ok.1 hrest
    exact
      finishPlace ct h.qOk h.resolve₂ fun _ _ => by simpa [← hrEq] using h.stepOk.baseOk.sameLeak
  | _ =>
    rw [hidx] at hrest
    exact resolvePlace_index_finish ct h hrest

/-- Place resolution for an array or slice index expression with a public index atom. -/
private theorem resolvePlace_index_sameLeak {cs : CtState} {req : IndexPlaceReq} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs req.q (.index req.base req.idx) req.pl)
    (ih :
      ∀ (qb : PlaceQuery) (bl : PlaceLabel),
        PlaceQuery.ViewOk cs qb req.base bl → ∃ f₁ f₂, PlaceOk cs qb f₁ f₂) :
    ∃ fst₁' fst₂', PlaceOk cs req.q fst₁' fst₂' := by
  obtain ⟨rb, a₁, hstep₁⟩ := mBind_ok (by simpa only [h.placeEq, resolvePlace] using h.qOk.lowered)
  obtain ⟨idxRes, a₂, hstep₂⟩ := mBind_ok hstep₁.2
  have rest := hstep₂.2
  obtain ⟨_, hty₁⟩ :=
    exBind_ok
      (by simpa only [h.placeEq, Check.placeTy, Check.placeWritable.placeTy] using h.qOk.typed)
  obtain ⟨tb, hty₂⟩ := exBind_ok hty₁.2
  obtain ⟨info, hpi⟩ := placeLabel_index (by simpa [viewPlace] using h.viewEq)
  obtain ⟨hbi', hii'⟩ := Bool.or_eq_false_iff.1 (hpi.indexEq.symm.trans h.pubIdx)
  have hres₁_sp := h.qOk.resolve₁
  simp only [h.placeEq, Core.Place.resolve] at hres₁_sp
  split at hres₁_sp
  case h_2 => simp at hres₁_sp
  rename_i bp iv hbp₁ hiv₁
  obtain ⟨fst₁_b, fst₂_b, pfb⟩ :=
    ih ⟨req.q.ctx, req.base, rb, a₁, tb, bp⟩ info.view
      ⟨⟨h.qOk.agrees, hstep₁.1, hty₂.1, hbp₁⟩, rfl, hpi.viewOk, hbi'⟩
  have hg₁ := grows_resolvePlace' hstep₁.1
  obtain ⟨fst₁_i, fst₂_i, ao⟩ :=
    atomOperand_pub_eq (ct.ofFresh hg₁ pfb.found₁.fresh pfb.found₂.fresh) (req :=
      ⟨req.idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩)
      ⟨hstep₂.1, hpi.idxOk, hii', Atom.evalScalar_eval hiv₁⟩
  have hiv₂ : req.idx.evalScalar .w64 cs.st₂.cells .usize = some iv := by
    rwa [← Rel.atom_scalar (q := ⟨.w64, req.idx, info.idxLabel⟩) ct.rel ⟨hpi.idxOk, hii'⟩]
  let step : IndexStep cs :=
    ⟨⟨req.q.ctx, req.base, rb, a₁, tb, bp⟩,
      ⟨req.idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩, fst₁_b, fst₂_b, fst₁_i, fst₂_i⟩
  cases hty_rb : rb.ty with
  | arr elem n =>
    cases hloc : rb.loc with
    | mem a
      o =>
      obtain ⟨hres₂, haEq⟩ :=
        resolvePlace_index_arr_eq (req := ⟨req.q, step, elem, n, a, o⟩) ct ⟨hg₁, pfb, ao, rfl⟩
          ⟨h.placeEq, h.qOk.resolve₁, hbp₁, ⟨hiv₁, hiv₂⟩, ⟨hty_rb, hloc⟩⟩
      simp only [hty_rb, hloc, ct.inv₁.scopeWidth] at rest
      exact
        resolvePlace_index_arr_finish (req := ⟨req.q, step, elem, a, o⟩) ct
          ⟨h.qOk, ⟨hg₁, pfb, ao, rfl⟩, hres₂, haEq⟩ rest
    | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
  | slice ex elem =>
    cases hloc : rb.loc with
    | pair
      f =>
      obtain ⟨hres₂, hfEq⟩ :=
        resolvePlace_index_slice_eq (req := ⟨req.q, step, ex, elem, f⟩) ct ⟨hg₁, pfb, ao, rfl⟩
          ⟨h.placeEq, h.qOk.resolve₁, hbp₁, ⟨hiv₁, hiv₂⟩, ⟨hty_rb, hloc⟩⟩
      simp only [hty_rb, hloc, ct.inv₁.scopeWidth] at rest
      exact
        resolvePlace_index_finish (req := ⟨req.q, step, elem, f, 0⟩) ct
          ⟨h.qOk, ⟨hg₁, pfb, ao, rfl⟩, hres₂, hfEq⟩ rest
    | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
  | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

/-- Place resolution for a variable place `.var idx`. -/
private theorem resolvePlace_var_sameLeak {cs : CtState} {q : PlaceQuery} {idx : Nat}
    (ct : CtInv cs) (hq : q.Ok cs) (hp : q.place = .var idx) :
    ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  have hlow := hq.lowered
  have hres₁ := hq.resolve₁
  rw [hp] at hlow hres₁
  have hres₂ : q.place.resolve .w64 cs.st₂ = some q.path := by
    rw [hp]
    simpa only [Core.Place.resolve, ct.rel.holds₁.length, ct.rel.holds₂.length] using hres₁
  refine finishPlace ct hq hres₂ fun pf₁ pf₂ => ?_
  have hsf : SafeFlat (fun _ => False) q.res.code (fun _ => False) := by
    simp only [resolvePlace] at hlow
    cases hv : cs.scope.vars[idx]? with
    | none => simp [hv, M.refuse_ok] at hlow
    | some v =>
      simp only [hv] at hlow
      cases hh : v.home with
      | none =>
        obtain ⟨hr, _⟩ := M.pure_ok.1 (by simpa [hh] using hlow)
        rw [← hr]
        exact .skip
      | slot _ =>
        cases htv : v.ty <;>
          ( obtain ⟨hr, _⟩ := M.pure_ok.1 (by simpa [hh, htv] using hlow)
            rw [← hr]
            exact .skip)
      | frame _ =>
        simp only [hh] at hlow
        obtain ⟨hr, _⟩ := freshSlot_pure_ok hlow
        rw [← hr]
        exact SafeFlatBr.frameAddr.drop_add
  exact
    (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, cs.fst₁, cs.fst₂, _, _⟩)
        ⟨⟨ct.dataAddrEq, fun _ => False.elim⟩, ct.reach₁ pf₁.reach, ct.reach₂ pf₂.reach⟩).1

/-- A dereference of a reference variable resolves identically across two `CtInv`-related states. -/
private theorem deref_var_resolve_eq {cs : CtState} {idx pl path} (ct : CtInv cs)
    (hl : viewPlace cs.cells (.deref (.var idx)) = .ok pl)
    (hr : (Core.Place.deref (.var idx)).resolve .w64 cs.st₁ = some path) :
    idx < cs.st₁.cells.length ∧ (Core.Place.deref (.var idx)).resolve .w64 cs.st₂ = some path := by
  obtain ⟨_, href_ok, _⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
  simp only [refLabel] at href_ok
  cases hc : cs.cells[idx]? with
  | none => simp [hc, LabelCheck.refuse] at href_ok
  | some c =>
    simp only [hc] at href_ok
    split at href_ok <;> simp only [LabelCheck.refuse, Except.ok.injEq, reduceCtorEq] at href_ok
    rename_i href
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have hlt₁ : idx < cs.st₁.cells.length := by rwa [ct.rel.holds₁.length]
    have hlt₂ : idx < cs.st₂.cells.length := by rwa [ct.rel.holds₂.length]
    exact
      ⟨hlt₁, by
        simpa only [Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
          ct.refAgree idx c hc href] using hr⟩

/-- Place resolution for a dereference `.deref base`. -/
private theorem resolvePlace_deref_sameLeak {cs : CtState} {q base pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q (.deref base) pl) : ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  have hq := h.qOk
  have hp := h.placeEq
  have hl := h.viewEq
  have hlow := hq.lowered
  have hty := hq.typed
  have hres₁ := hq.resolve₁
  rw [hp] at hlow hty hres₁
  cases base with
  | field _ _
  | index _ _
  | deref _ => simp [viewPlace, placeLabel, LabelCheck.refuse] at hl
  | var idx =>
    obtain ⟨hlt₁, hres₂'⟩ := deref_var_resolve_eq ct hl hres₁
    have hres₂ : q.place.resolve .w64 cs.st₂ = some q.path := by rwa [hp]
    obtain ⟨rb, a₁, hstep⟩ := mBind_ok (by simpa only [resolvePlace] using hlow)
    obtain ⟨tb, htyStep⟩ :=
      exBind_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using hty)
    obtain ⟨fst₁_b, fst₂_b, pfb⟩ :=
      resolvePlace_var_sameLeak ct (q :=
        ⟨q.ctx, .var idx, rb, a₁, tb, ⟨cs.st₁.cells.length - 1 - idx, []⟩⟩)
        ⟨hq.agrees, hstep.1, htyStep.1, by simp [Core.Place.resolve, hlt₁]⟩ rfl
    refine finishPlace ct hq hres₂ fun {fst₁' fst₂'} pf₁ pf₂ => ?_
    have rest := hstep.2
    cases hty_rb : rb.ty with
    | ref _ _ =>
      simp only [hty_rb] at rest
      cases hloc : rb.loc with
      | none
      | pair _ => simp [hloc, M.refuse_ok] at rest
      | slot _ =>
        obtain ⟨hr, _⟩ := M.pure_ok.1 (by simpa only [hloc] using rest)
        rw [← hr]
        exact pfb.sameLeak
      | mem a o =>
        simp only [hloc] at rest
        obtain ⟨w, a₂, hacc⟩ := mBind_ok rest
        obtain ⟨hr, _⟩ := freshSlot_pure_ok hacc.2
        have hcode : q.res.code = rb.code.seq (.load a₂.nextSlot w (.slot a) o) := by rw [← hr]
        have hr₁ :
          Reaches cs.pr.lctx₁.ctx (rb.code.seq (.load a₂.nextSlot w (.slot a) o)) cs.fst₁
            fst₁' := by
          rw [← hcode]
          exact ct.reach₁ pf₁.reach
        have hr₂ :
          Reaches cs.pr.lctx₂.ctx (rb.code.seq (.load a₂.nextSlot w (.slot a) o)) cs.fst₂
            fst₂' := by
          rw [← hcode]
          exact ct.reach₂ pf₂.reach
        rw [hcode]
        refine
          SameLeak.seq_tail ⟨ct.reach₁ pfb.found₁.reach, ct.reach₂ pfb.found₂.reach, pfb.sameLeak⟩
            ⟨hr₁, hr₂⟩ fun prLoad => ?_
        have hda :=
          pfb.found₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pfb.found₂.fresh.dataAddr.symm)
        exact
          (SafeFlatBr.reaches (SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp)) (r :=
              ⟨cs.pr.lctx₁, cs.pr.lctx₂, fst₁_b, fst₂_b, fst₁', fst₂'⟩)
              ⟨FrameAgree.ofSlot hda (pfb.memEq a o hloc), prLoad.run₁, prLoad.run₂⟩).1
    | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

/-- Resolving any well-typed Core place with public indices across two `CtInv`-related states
yields `PlaceOk`. The proof proceeds by structural recursion on `p`. -/
public theorem resolvePlace_sameLeak {cs : CtState} (p : Core.Place) {q pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q p pl) : ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  have hq' := h.qOk
  have hp := h.placeEq
  have hl₁ := h.viewEq
  have hl₂ := h.pubIdx
  cases p with
  | var idx => exact resolvePlace_var_sameLeak ct hq' hp
  | field base
    k =>
    obtain ⟨rb, a₁, hstep⟩ := mBind_ok (by simpa only [hp, resolvePlace] using hq'.lowered)
    obtain ⟨tb, htyStep⟩ :=
      exBind_ok (by simpa only [hp, Check.placeTy, Check.placeWritable.placeTy] using hq'.typed)
    obtain ⟨bl, hbl, hpl_rest⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl₁)
    have hbi : bl.index = false := by
      simp only [pure, Except.pure, Except.ok.injEq] at hpl_rest
      subst hpl_rest
      exact hl₂
    have hres₁ := hq'.resolve₁
    simp only [hp, Core.Place.resolve] at hres₁
    split at hres₁ <;> simp only [Option.some.injEq, reduceCtorEq] at hres₁
    rename_i bp hbp₁
    obtain ⟨_, _, pfb⟩ :=
      resolvePlace_sameLeak base (q := ⟨q.ctx, base, rb, a₁, tb, bp⟩) ct
        ⟨⟨hq'.agrees, hstep.1, htyStep.1, hbp₁⟩, rfl, viewPlace_of_placeLabel' hbl, hbi⟩
    have hcode : q.res.code = rb.code := by
      have rest := hstep.2
      cases hty_rb : rb.ty with
      | struct fs _ =>
        cases hloc : rb.loc with
        | mem _ _ =>
          simp only [hty_rb, hloc] at rest
          cases h1 : fs.get? k <;> cases h2 : (fs.fieldOffsets cs.scope.width)[k]? <;>
            simp [h1, h2, M.pure_ok] at rest
          rw [← rest.1]
        | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
      | _ => simp [hty_rb, M.refuse_ok] at rest
    exact
      finishPlace ct hq' (by simp [hp, Core.Place.resolve, pfb.resolve₂, hres₁]) fun _ _ => by
        rw [hcode]
        exact pfb.sameLeak
  | deref base => exact resolvePlace_deref_sameLeak ct h
  | index base idx =>
    exact
      resolvePlace_index_sameLeak (req := ⟨q, base, idx, pl⟩) ct h fun qb bl hb =>
        resolvePlace_sameLeak base ct hb

/-! ## Reference-cell preservation for Core writes -/

/-- A Core state transition leaves every reference-typed cell unchanged. -/
public abbrev KeepsRefs (cells : List LabelCheck.Cell) (st st' : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell),
    cells[idx]? = some c → c.ref = true → st'.cells[idx]? = st.cells[idx]?

/-- Two `KeepsRefs` transitions preserve `RefAgree`. -/
public theorem RefAgree.of_keepsRefs {cells : List LabelCheck.Cell} {st₁ st₂ st₁' st₂' : Core.State}
    (hr : RefAgree cells st₁ st₂) (k₁ : KeepsRefs cells st₁ st₁') (k₂ : KeepsRefs cells st₂ st₂') :
    RefAgree cells st₁' st₂' := fun i c hc href =>
  (k₁ i c hc href).trans ((hr i c hc href).trans (k₂ i c hc href).symm)

/-- Popping the top cell preserves `RefAgree` on the remaining cells. -/
public theorem RefAgree.pop {cells : List LabelCheck.Cell} {c₀ : LabelCheck.Cell}
    {st₁ st₂ : Core.State} (hr : RefAgree (c₀ :: cells) st₁ st₂) :
    RefAgree cells st₁.pop st₂.pop := by
  intro idx c hc href
  have h := hr (idx + 1) c (by simpa using hc) href
  simp only [Core.State.pop]
  cases h1 : st₁.cells <;> cases h2 : st₂.cells <;> simp_all

/-- Evidence that `path` lies in a non-reference cell of a label-sound Core state. This is
proof-only evidence. -/
public structure SetTargetOk (cells : List LabelCheck.Cell) (st : Core.State) (path : Path) :
    Prop where
  /-- the Core state satisfies `LabelSound.Holds` -/
  holds : LabelSound.Holds cells st
  /-- `path` targets a non-reference cell under some label tree -/
  lies : ∃ tree, LiesIn cells path tree

/-- Writing to a non-reference cell target satisfies `KeepsRefs`. -/
public theorem set_keeps_refs {cells : List LabelCheck.Cell} {st st' : Core.State} {path : Path}
    {v : Val} (h : SetTargetOk cells st path) (hs : st.set path v = some st') :
    KeepsRefs cells st st' := by
  intro idx c hc href
  obtain ⟨_, hlies⟩ := h.lies
  obtain ⟨_, hli⟩ := hlies
  have label := hli.cell
  have tref := hli.noRef
  unfold State.set at hs
  split at hs <;> try cases hs
  split at hs <;> cases hs
  refine List.getElem?_set_ne fun heq => ?_
  rw [h.holds.length] at heq
  subst heq
  rw [label] at hc
  cases hc
  simp [href] at tref

/-- Inputs specifying one Core call write-back transition. This is data. -/
public structure WriteBackReq where
  /-- callee parameter types -/
  tys : List Ty
  /-- evaluated argument values -/
  vals : List Val
  /-- final values returned for exclusive parameters -/
  finals : List Val
  /-- Core state before write-back -/
  st : Core.State
  /-- Core state after write-back -/
  st' : Core.State

/-- Preconditions for `writeBack_keeps_refs`. This is proof-only evidence. -/
public structure WriteBackOk (cells : List LabelCheck.Cell) (req : WriteBackReq) : Prop where
  /-- the pre-state satisfies `LabelSound.Holds` -/
  holds : LabelSound.Holds cells req.st
  /-- every exclusive argument points to a non-reference cell target -/
  exclTargets :
    ∀ (i : Nat) (ty : Ty) (v : Val),
      req.tys[i]? = some ty →
        ty.isExclusive = true →
        req.vals[i]? = some v → ∃ path tree, v.target = some path ∧ LiesIn cells path tree
  /-- every returned final value is reference-free -/
  finalsFree : ∀ f ∈ req.finals, Borrow.NoAlias.refFree f = true
  /-- Core write-back succeeds from `req.st` to `req.st'` -/
  wbEq : req.st.writeBack req.tys req.vals req.finals = some req.st'

/-- Writing back exclusive call arguments satisfies `KeepsRefs`. The proof proceeds by induction
on the parameter and argument lists. -/
public theorem writeBack_keeps_refs {cells : List LabelCheck.Cell} {req : WriteBackReq}
    (h : WriteBackOk cells req) : KeepsRefs cells req.st req.st' := by
  have go :
    ∀ tys vals finals st st',
      LabelSound.Holds cells st →
        (∀ (i : Nat) (ty : Ty) (v : Val),
          tys[i]? = some ty →
            ty.isExclusive = true →
            vals[i]? = some v → ∃ path tree, v.target = some path ∧ LiesIn cells path tree) →
        (∀ f ∈ finals, Borrow.NoAlias.refFree f = true) →
        st.writeBack tys vals finals = some st' → KeepsRefs cells st st' := by
    intro tys
    induction tys with
    | nil =>
      intro vals finals st st' _ _ _ hw'
      cases vals with
      | nil =>
        cases finals with
        | nil =>
          cases hw'
          exact fun _idx _c _hc _hr => rfl
        | cons _ _ => cases hw'
      | cons _ _ => cases hw'
    | cons ty tys ih =>
      intro vals finals st st' hh ha hf hw'
      cases vals with
      | nil => cases hw'
      | cons v vs =>
        simp only [State.writeBack] at hw'
        have later := fun i t u (ht : tys[i]? = some t) ex hu =>
          ha (i + 1) t u (by simpa using ht) ex (by simpa using hu)
        split at hw'
        · split at hw' <;> try cases hw'
          split at hw' <;> try cases hw'
          rename_i final _ _ st_mid hwa
          obtain ⟨path, tree, hpt⟩ := ha 0 ty v rfl ‹_› rfl
          have h1 : KeepsRefs cells st st_mid := by
            unfold State.writeArg at hwa
            split at hwa
            · cases hpt.1
              exact set_keeps_refs ⟨hh, _, hpt.2⟩ hwa
            · cases hpt.1
              split at hwa <;> try cases hwa
              split at hwa <;> try cases hwa
              exact set_keeps_refs ⟨hh, _, hpt.2⟩ hwa
            · cases hwa
          have h2 :=
            ih vs _ st_mid st'
              (hh.writeArg (w := ⟨v, final, path, tree⟩)
                  ⟨hpt.1, hpt.2, hf final (List.mem_cons_self ..)⟩ hwa).1
              later (fun f hm => hf f (List.mem_cons_of_mem _ hm)) hw'
          exact fun i c hc hr => (h2 i c hc hr).trans (h1 i c hc hr)
        · exact ih vs finals st st' hh later hf hw'
  exact go req.tys req.vals req.finals req.st req.st' h.holds h.exclTargets h.finalsFree h.wbEq

end Millipede.LowerCt

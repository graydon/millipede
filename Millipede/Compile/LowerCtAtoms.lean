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
- `arr_len_eq`, `SlicePlaceOut`, and `slice_place_holds` establish length and base-pointer
  agreement for arrays and slices.
- `PlaceQuery`, `PlaceOk`, and `resolvePlace_sameLeak` prove that resolving any Core place with
  public indices reaches the same Core path, agrees on any memory base slot, and emits identical
  leakage traces.
- `KeepsRefs`, `set_keeps_refs`, `writeBack_keeps_refs`, `RefAgree.of_keepsRefs`, and
  `RefAgree.pop` preserve reference agreement across Core updates.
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

/-- `AtomPubOut` projects directly to a `StepSameLeak` step. -/
public theorem AtomPubOut.step {cs : CtState} {req : AtomPubReq} {fst₁' fst₂' : Flat.State 64}
    (h : AtomPubOut cs req fst₁' fst₂') :
    StepSameLeak cs.pr.lctx₁ cs.pr.lctx₂ req.code cs.fst₁ cs.fst₂ fst₁' fst₂' :=
  ⟨h.reach₁, h.reach₂, h.sameLeak⟩

/-- Proof-only evidence that a public scalar atom lowers, checks as public, and evaluates in the
first state. -/
public structure AtomPubReq.Ok (cs : CtState) (req : AtomPubReq) : Prop where
  /-- lowering `req.atom` produces `(req.code, req.op)` and allocator `req.after` -/
  lowered : Lower.atomOperand cs.scope req.atom cs.alloc = .ok ((req.code, req.op), req.after)
  /-- `atomLabel` assigns `req.label` to `req.atom` -/
  labelOk : atomLabel cs.cells req.atom = .ok req.label
  /-- `req.label` is public -/
  pub : req.label.isSecret = false
  /-- `req.atom` evaluates to `.scalar req.scalar req.val` in the first Core state -/
  eval₁ : req.atom.eval .w64 cs.st₁.cells = some (.scalar req.scalar req.val)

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
    safe_atomOperand (pub := fun _ => False) ct.inv₁.scopeWidth (fun _ => False.elim) h.lowered
  exact
    ⟨fst₁', fst₂', hev₂, r₁, r₂, (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ ⟨r₁, r₂⟩).1,
      hw₁.2.1, hw₂.2.1, hw₁.2.2, hw₂.2.2⟩

/-- A `placeLabel` check implies `viewPlace` with the same `PlaceLabel`. -/
public theorem viewPlace_of_placeLabel' {cells : List LabelCheck.Cell} {p : Core.Place}
    {pl : PlaceLabel} (h : placeLabel cells p = .ok pl) : viewPlace cells p = .ok pl := by
  cases p with
  | var idx =>
    simp only [placeLabel] at h
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at h
    | some _ =>
      simp only [hc] at h
      split at h <;> simp [LabelCheck.refuse] at h
      subst h
      simp [viewPlace, viewLabel, hc]
  | _ => exact h

/-- An array path whose home has type `.arr elem len` evaluates to an aggregate of length `len`. -/
public theorem arr_len_eq {run : Run .w64} {scope alloc st fst path home elem len}
    (hinv : Inv run scope alloc st fst) (hhome : homeIn run scope path = some home)
    (hty : home.ty = .arr elem len) : ∃ es, st.get path = some (.agg es) ∧ es.length = len := by
  obtain ⟨_, v, hv⟩ := hinv.pathValue hhome
  obtain ⟨gv, _, hbe⟩ := hv
  have enc := hbe.1
  cases v <;> simp only [hty, Ty.encodeIn, reduceCtorEq] at enc
  refine ⟨_, gv, ?_⟩
  split at enc
  · assumption
  · cases enc

/-! ## Slice and place resolution -/

/-- Agreement on a slice-typed place across two related states. This is proof-only evidence
returned by `slice_place_holds`. -/
public structure SlicePlaceOut (cs : CtState) (bp : Path) (slot : Nat) (val₁ : Val) (array : Path)
    (start len : Nat) : Prop where
  /-- the first value is the slice with base `array`, offset `start`, and length `len` -/
  val₁ : val₁ = .slice array start len
  /-- the second Core state reads the same slice at `bp` -/
  get₂ : cs.st₂.get bp = some (.slice array start len)
  /-- both Flat frames hold the same slice base pointer in slot `slot` -/
  slotEq : cs.fst₁.frame.slots slot = cs.fst₂.frame.slots slot

/-- Proof-only premises for `slice_place_holds`, identifying a root slice cell held in a slot
pair. -/
public structure SlicePlaceIn (cs : CtState) (bp : Path) (cell : Lower.Sim.Cell) (ex : Bool)
    (elem : Ty) (slot : Nat) (val₁ : Val) : Prop where
  /-- the path has no trailing projections -/
  selNil : bp.sel = []
  /-- the cell table at `bp.root` holds `cell` -/
  cellAt : cellAt (cellsOf cs.pr.run₁ cs.scope) bp.root = some cell
  /-- `cell` is stored in slot pair `slot` -/
  placePair : cell.place = .pair slot
  /-- `cell` has slice type `.slice ex elem` -/
  tySlice : cell.ty = .slice ex elem
  /-- reading `bp` in the first Core state yields `val₁` -/
  get₁ : cs.st₁.get bp = some val₁

/-- A slice variable held in a slot pair agrees on its slice metadata and pointer slot across two
`CtInv`-related states. -/
public theorem slice_place_holds {cs bp cell ex elem slot val₁} (ct : CtInv cs)
    (h : SlicePlaceIn cs bp cell ex elem slot val₁) :
    ∃ array start len, SlicePlaceOut cs bp slot val₁ array start len := by
  rcases bp with ⟨root, sel⟩
  obtain rfl : sel = [] := h.selNil
  have hg₁ := h.get₁
  have hlt₁ : root < cs.st₁.cells.length := by
    simp only [State.get, State.cellAt] at hg₁
    split at hg₁ <;> simp_all
  have hst₁ : cs.st₁.cells[cs.st₁.cells.length - 1 - root]? = some val₁ := by
    rw [← cellAt_eq hlt₁]
    cases hv : cs.st₁.cellAt root <;> simp [State.get, Val.get, hv] at hg₁
    rw [hg₁]
  have hc₁' : (cellsOf cs.pr.run₁ cs.scope)[cs.st₁.cells.length - 1 - root]? = some cell := by
    rw [ct.inv₁.cells.1]
    exact (cellAt_index h.cellAt).2
  have holds₁ := ct.inv₁.cells.2 _ _ _ hc₁' hst₁
  cases hv₁ : val₁ <;> simp only [hv₁, Lower.Sim.Holds, h.placePair, h.tySlice] at holds₁
  rename_i array start len
  rw [hv₁] at hst₁
  have hlen₁ : cs.st₁.cells.length = cs.cells.length := ct.rel.holds₁.length
  have hlen₂ : cs.st₂.cells.length = cs.cells.length := ct.rel.holds₂.length
  have hc_at :=
    List.getElem?_eq_getElem (l := cs.cells)
      (show cs.cells.length - 1 - root < cs.cells.length by omega)
  have href : cs.cells[cs.cells.length - 1 - root].ref = true := by
    cases hcr : cs.cells[cs.cells.length - 1 - root].ref
    · have hrf := (ct.rel.holds₁.cell _ _ _ hc_at (by rwa [← hlen₁])).1 hcr
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf
    · rfl
  have hst₂ : cs.st₂.cells[cs.st₂.cells.length - 1 - root]? = some (.slice array start len) := by
    rw [hlen₂]
    exact (ct.refAgree _ _ hc_at href).symm.trans (by rwa [← hlen₁])
  have holds₂ := ct.inv₂.cells.2 _ _ _ (by rwa [← ct.cellsOf_eq, hlen₂, ← hlen₁]) hst₂
  simp only [Lower.Sim.Holds, h.placePair, h.tySlice] at holds₂
  have extract :
    ∀ {rn : Run .w64} {fst : Flat.State 64},
      Lower.Sim.Holds .w64 (homeIn rn cs.scope) fst cell (.slice array start len) →
        ∃ h0 : PathHome,
          homeIn rn cs.scope array = some h0 ∧
            fst.frame.slots slot =
              BitVec.ofNat Width.w64.bits (h0.addr + start * Ty.size .w64 elem) :=
    fun hh => by
    simp only [Lower.Sim.Holds, h.placePair, h.tySlice] at hh
    rcases hh with ⟨h0, _, hh0, hrest⟩
    rcases hrest with ⟨_, _, _, _, hslot, _⟩
    exact ⟨h0, hh0, hslot⟩
  obtain ⟨_, hh₁, hslot₁⟩ :=
    extract (by simpa [Lower.Sim.Holds, h.placePair, h.tySlice] using holds₁)
  obtain ⟨_, hh₂, hslot₂⟩ :=
    extract (by simpa [Lower.Sim.Holds, h.placePair, h.tySlice] using holds₂)
  rw [congrFun ct.homeIn_eq array, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  exact
    ⟨array, start, len, rfl, by
      simp [State.get, cellAt_eq (show root < cs.st₂.cells.length by omega), hst₂, Val.get],
      hslot₁.trans hslot₂.symm⟩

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

/-- `PlaceOk` projects directly to a `StepSameLeak` step. -/
public theorem PlaceOk.step {cs : CtState} {q : PlaceQuery} {fst₁' fst₂' : Flat.State 64}
    (ct : CtInv cs) (h : PlaceOk cs q fst₁' fst₂') :
    StepSameLeak cs.pr.lctx₁ cs.pr.lctx₂ q.res.code cs.fst₁ cs.fst₂ fst₁' fst₂' :=
  ⟨ct.reach₁ h.found₁.reach, ct.reach₂ h.found₂.reach, h.sameLeak⟩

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
  rcases
    resolvePlace_found (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁ hq.agrees
      q.place ⟨hq.lowered, hq.typed, by simpa only [hsw] using hq.resolve₁⟩ with
    ⟨_, ⟨fst₁', pf₁⟩, _⟩
  rcases
    resolvePlace_found (c := ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂⟩) ct.inv₂ hq.agrees
      q.place ⟨hq.lowered, hq.typed, by simpa only [hsw] using hres₂⟩ with
    ⟨_, ⟨fst₂', pf₂⟩, _⟩
  refine ⟨fst₁', fst₂', hres₂, pf₁, pf₂, hsl pf₁ pf₂, fun a o hloc => ?_⟩
  have hat₁ := pf₁.at_
  have hat₂ := pf₂.at_
  rw [hloc] at hat₁ hat₂
  obtain ⟨_, hh₁, ha₁⟩ := hat₁
  obtain ⟨_, hh₂, ha₂⟩ := hat₂
  rw [ct.homeIn_eq, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  have haddr₁ := ha₁.2
  have haddr₂ := ha₂.2
  exact
    (by
      simpa [BitVec.add_sub_cancel] using
        congrArg (· - BitVec.ofNat Width.w64.bits o) (haddr₁.2.1.trans haddr₂.2.1.symm) :
      fst₁'.frame.slots a = fst₂'.frame.slots a)

/-- Paired base-place and index-atom resolution data and proofs for `.index`. This mixes data and
proof evidence. -/
private structure IndexCtx (cs : CtState) (q : PlaceQuery) where
  /-- base place query -/
  baseQ : PlaceQuery
  /-- public index atom query -/
  idxQ : AtomPubReq
  /-- first Flat state after base resolution -/
  fb₁ : Flat.State 64
  /-- second Flat state after base resolution -/
  fb₂ : Flat.State 64
  /-- first Flat state after index lowering -/
  fi₁ : Flat.State 64
  /-- second Flat state after index lowering -/
  fi₂ : Flat.State 64
  /-- queried place is `.index baseQ.place idxQ.atom` -/
  placeEq : q.place = .index baseQ.place idxQ.atom
  /-- outer place query holds -/
  qOk : q.Ok cs
  /-- base resolution grows the allocator -/
  grows : Alloc.Grows cs.alloc baseQ.mid
  /-- base place resolves cleanly -/
  baseOk : PlaceOk cs baseQ fb₁ fb₂
  /-- index atom lowers cleanly -/
  idxOk : AtomPubOut (cs.withFresh baseQ.mid fb₁ fb₂) idxQ fi₁ fi₂
  /-- index evaluates to `idxQ.val` in both Core states -/
  idxEq :
    idxQ.atom.evalScalar .w64 cs.st₁.cells .usize = some idxQ.val ∧
      idxQ.atom.evalScalar .w64 cs.st₂.cells .usize = some idxQ.val
  /-- base place resolves in the first Core state -/
  base₁ : baseQ.place.resolve .w64 cs.st₁ = some baseQ.path

/-- Finishing an indexed place once the second Core path and base-slot agreement are known. -/
private theorem resolvePlace_index_finish {cs q elem baseSlot off} {ic : IndexCtx cs q}
    (ct : CtInv cs)
    (hres :
      q.place.resolve .w64 cs.st₂ = some q.path ∧
        ic.fi₁.frame.slots baseSlot = ic.fi₂.frame.slots baseSlot)
    (rest :
      (do
            let (addrCode, t) ← indexAddr (.slot baseSlot) ic.idxQ.op (Ty.size .w64 elem)
            pure (Resolved.mk (seqs [ic.baseQ.res.code, ic.idxQ.code, addrCode]) (.mem t off) elem))
          ic.idxQ.after =
        .ok (q.res, q.mid)) :
    ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  refine finishPlace ct ic.qOk hres.1 fun {fst₁' fst₂'} pf₁ pf₂ => ?_
  rcases mBind_ok rest with ⟨⟨acode, t⟩, a₃, haddr⟩
  obtain ⟨hresEq, _⟩ := M.pure_ok.1 haddr.2
  have hcode : q.res.code = seqs [ic.baseQ.res.code, ic.idxQ.code, acode] := by rw [← hresEq]
  have ct₁ := ct.ofFresh ic.grows ic.baseOk.found₁.fresh ic.baseOk.found₂.fresh
  have hda := ic.idxOk.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans ic.idxOk.fresh₂.dataAddr.symm)
  have hsf :=
    (safe_indexAddr (pub := (SlotSet.ofSlot baseSlot).or (.ofOp ic.idxQ.op)) (by simp)
        (by cases ic.idxQ.op <;> simp) haddr.1).1
  rw [hcode]
  exact
    (CtTail.seq_step (ic.baseOk.step ct)
        (CtTail.seq_step ic.idxOk.step
          (CtTail.of_safeFlat hsf
            ((FrameAgree.ofSlot hda hres.2).or
              (FrameAgree.ofOp hda (ic.idxOk.word₁.trans ic.idxOk.word₂.symm))))))
      ⟨by simpa only [hcode, seqs] using ct.reach₁ pf₁.reach, by
        simpa only [hcode, seqs] using ct.reach₂ pf₂.reach⟩

/-- Base-slot and path agreement for array- and slice-typed indexed places. -/
private theorem resolvePlace_index_base_eq {cs q elem baseSlot off} (ct : CtInv cs)
    (ic : IndexCtx cs q)
    (hloc :
      (∃ n, ic.baseQ.res.ty = .arr elem n ∧ ic.baseQ.res.loc = .mem baseSlot off) ∨
        (∃ ex, ic.baseQ.res.ty = .slice ex elem ∧ ic.baseQ.res.loc = .pair baseSlot)) :
    q.place.resolve .w64 cs.st₂ = some q.path ∧
      ic.fi₁.frame.slots baseSlot = ic.fi₂.frame.slots baseSlot := by
  have hres₁ := ic.qOk.resolve₁
  rw [ic.placeEq] at hres₁ ⊢
  rcases hloc with ⟨len, hty, hl⟩ | ⟨ex, hty, hl⟩
  · have hat₁ := ic.baseOk.found₁.at_
    have hat₂ := ic.baseOk.found₂.at_
    rw [hl] at hat₁ hat₂
    obtain ⟨h₁, hh₁, hty₁'⟩ := hat₁
    obtain ⟨h₂, hh₂, hty₂'⟩ := hat₂
    obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ (hty₁'.1.trans hty)
    obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ (hty₂'.1.trans hty)
    have ha_lt : baseSlot < ic.baseQ.mid.nextSlot :=
      (ic.baseOk.found₁.below baseSlot (by simp [hl, locSlots])).1
    exact
      ⟨by
        simpa only [Core.Place.resolve, ic.base₁, ic.idxEq.1, ic.baseOk.resolve₂, ic.idxEq.2, gv₁,
          gv₂, hl₁, hl₂] using hres₁,
        by
        rw [ic.idxOk.fresh₁.slots baseSlot ha_lt, ic.idxOk.fresh₂.slots baseSlot ha_lt]
        exact ic.baseOk.memEq baseSlot off hl⟩
  · have hat := ic.baseOk.found₁.at_
    rw [hl] at hat
    obtain ⟨hsel, c, hc⟩ := hat
    have hc₁ := hc.1
    have cplace := hc.2.1
    have cty := hc.2.2
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    cases hg₁' : cs.st₁.get ic.baseQ.path with
    | none => simp [Core.Place.resolve, ic.base₁, ic.idxEq.1, hg₁'] at hres₁
    | some
      v₁ =>
      obtain ⟨_, _, hspo⟩ := slice_place_holds ct ⟨hsel, hc₁, cplace.symm, cty.trans hty, hg₁'⟩
      obtain ⟨_, spo⟩ := hspo
      have hf_lt : baseSlot < cs.alloc.nextSlot :=
        (ct.inv₁.allocated.slots baseSlot
            (List.mem_flatMap.2
              ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2, by
                simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
      exact
        ⟨by
          have hv₁ := spo.val₁
          subst hv₁
          simpa only [Core.Place.resolve, ic.base₁, ic.idxEq.1, ic.baseOk.resolve₂, ic.idxEq.2,
            hg₁', spo.get₂] using hres₁,
          by
          rw [ic.idxOk.fresh₁.slots baseSlot (Nat.lt_of_lt_of_le hf_lt ic.grows.slots),
            ic.idxOk.fresh₂.slots baseSlot (Nat.lt_of_lt_of_le hf_lt ic.grows.slots)]
          dsimp only [CtState.withFresh]
          rw [ic.baseOk.found₁.fresh.slots baseSlot hf_lt,
            ic.baseOk.found₂.fresh.slots baseSlot hf_lt, spo.slotEq]⟩

/-- Place resolution for an array or slice index expression with a public index atom. -/
private theorem resolvePlace_index_sameLeak {cs : CtState} {q base idx pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q (.index base idx) pl)
    (ih :
      ∀ (qb : PlaceQuery) (bl : PlaceLabel),
        PlaceQuery.ViewOk cs qb base bl → ∃ f₁ f₂, PlaceOk cs qb f₁ f₂) :
    ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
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
  obtain ⟨fb₁, fb₂, pfb⟩ :=
    ih ⟨q.ctx, base, rb, a₁, tb, bp⟩ info.view
      ⟨⟨h.qOk.agrees, hstep₁.1, hty₂.1, hbp₁⟩, rfl, hpi.viewOk, hbi'⟩
  have hg₁ := grows_resolvePlace' hstep₁.1
  obtain ⟨fi₁, fi₂, ao⟩ :=
    atomOperand_pub_eq (ct.ofFresh hg₁ pfb.found₁.fresh pfb.found₂.fresh) (req :=
      ⟨idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩)
      ⟨hstep₂.1, hpi.idxOk, hii', Atom.evalScalar_eval hiv₁⟩
  have hiv₂ : idx.evalScalar .w64 cs.st₂.cells .usize = some iv := by
    rwa [← Rel.atom_scalar (q := ⟨.w64, idx, info.idxLabel⟩) ct.rel ⟨hpi.idxOk, hii'⟩]
  let ic : IndexCtx cs q :=
    ⟨⟨q.ctx, base, rb, a₁, tb, bp⟩, ⟨idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩, fb₁,
      fb₂, fi₁, fi₂, h.placeEq, h.qOk, hg₁, pfb, ao, ⟨hiv₁, hiv₂⟩, hbp₁⟩
  cases hty_rb : rb.ty <;> cases hloc : rb.loc <;> try simp [hty_rb, hloc, M.refuse_ok] at rest
  · rename_i elem n a o
    have hres :=
      resolvePlace_index_base_eq ct ic (elem := elem) (baseSlot := a) (off := o)
        (.inl ⟨n, hty_rb, hloc⟩)
    simp only [ct.inv₁.scopeWidth] at rest
    cases hidx : idx <;> simp only [hidx] at rest
    all_goals
      try
        exact
          resolvePlace_index_finish (ic := ic) (elem := elem) (baseSlot := a) (off := o) ct hres
            rest
    obtain ⟨hrEq, _⟩ := M.pure_ok.1 rest
    exact finishPlace ct h.qOk hres.1 fun _ _ => by simpa [← hrEq] using pfb.sameLeak
  · rename_i ex elem f
    have hres :=
      resolvePlace_index_base_eq ct ic (elem := elem) (baseSlot := f) (off := 0)
        (.inr ⟨ex, hty_rb, hloc⟩)
    simp only [ct.inv₁.scopeWidth] at rest
    exact
      resolvePlace_index_finish (ic := ic) (elem := elem) (baseSlot := f) (off := 0) ct hres rest

/-- Place resolution for a variable place `.var idx`. -/
private theorem resolvePlace_var_sameLeak {cs : CtState} {q : PlaceQuery} {idx : Nat}
    (ct : CtInv cs) (hq : q.Ok cs) (hp : q.place = .var idx) :
    ∃ fst₁' fst₂', PlaceOk cs q fst₁' fst₂' := by
  have hlow := hq.lowered
  have hres₁ := hq.resolve₁
  rw [hp] at hlow hres₁
  refine
    finishPlace ct hq
      (by
        rw [hp]
        simpa only [Core.Place.resolve, ct.rel.holds₁.length, ct.rel.holds₂.length] using hres₁)
      fun pf₁ pf₂ => ?_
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
        obtain ⟨hr, _⟩ := freshSlot_pure_ok (by simpa only [hh] using hlow)
        rw [← hr]
        exact SafeFlatBr.frameAddr.drop_add
  exact
    (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ ⟨ct.reach₁ pf₁.reach, ct.reach₂ pf₂.reach⟩).1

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
  have hlow := h.qOk.lowered
  have hty := h.qOk.typed
  have hres₁ := h.qOk.resolve₁
  rw [h.placeEq] at hlow hty hres₁
  cases base with
  | field _ _
  | index _ _
  | deref _ =>
    have hl := h.viewEq
    simp [viewPlace, placeLabel, LabelCheck.refuse] at hl
  | var idx =>
    obtain ⟨hlt₁, hres₂'⟩ := deref_var_resolve_eq ct h.viewEq hres₁
    obtain ⟨rb, a₁, hstep⟩ := mBind_ok (by simpa only [resolvePlace] using hlow)
    obtain ⟨tb, htyStep⟩ :=
      exBind_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using hty)
    obtain ⟨_, _, pfb⟩ :=
      resolvePlace_var_sameLeak ct (q :=
        ⟨q.ctx, .var idx, rb, a₁, tb, ⟨cs.st₁.cells.length - 1 - idx, []⟩⟩)
        ⟨h.qOk.agrees, hstep.1, htyStep.1, by simp [Core.Place.resolve, hlt₁]⟩ rfl
    refine finishPlace ct h.qOk (by rwa [h.placeEq]) fun {fst₁' fst₂'} pf₁ pf₂ => ?_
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
        obtain ⟨w, a₂, hacc⟩ := mBind_ok (by simpa only [hloc] using rest)
        obtain ⟨hr, _⟩ := freshSlot_pure_ok hacc.2
        have hcode : q.res.code = rb.code.seq (.load a₂.nextSlot w (.slot a) o) := by rw [← hr]
        have hda :=
          pfb.found₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pfb.found₂.fresh.dataAddr.symm)
        rw [hcode]
        exact
          SameLeak.seq_tail (pfb.step ct)
            ⟨by simpa only [hcode] using ct.reach₁ pf₁.reach, by
              simpa only [hcode] using ct.reach₂ pf₂.reach⟩
            fun prLoad =>
            ((SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp)).reaches
                (FrameAgree.ofSlot hda (pfb.memEq a o hloc)) prLoad).1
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
    exact resolvePlace_index_sameLeak ct h fun qb bl hb => resolvePlace_sameLeak base ct hb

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

/-- Writing to a non-reference cell target satisfies `KeepsRefs`. -/
public theorem set_keeps_refs {cells st st' path v} (hh : LabelSound.Holds cells st)
    (hl : ∃ tree, LiesIn cells path tree) (hs : Core.State.set st path v = some st') :
    KeepsRefs cells st st' := by
  intro idx c hc href
  obtain ⟨_, hlies⟩ := hl
  obtain ⟨_, hli⟩ := hlies
  have label := hli.cell
  have tref := hli.noRef
  unfold State.set at hs
  split at hs <;> try cases hs
  split at hs <;> cases hs
  refine List.getElem?_set_ne fun heq => ?_
  rw [hh.length] at heq
  subst heq
  rw [label] at hc
  cases hc
  simp [href] at tref

/-- Writing back exclusive call arguments satisfies `KeepsRefs`. The proof proceeds by induction
on the parameter and argument lists. -/
public theorem writeBack_keeps_refs {cells tys vals finals st st'} (hh : LabelSound.Holds cells st)
    (ha :
      ∀ (i : Nat) (ty : Ty) (v : Val),
        tys[i]? = some ty →
          ty.isExclusive = true →
          vals[i]? = some v → ∃ path tree, v.target = some path ∧ LiesIn cells path tree)
    (hf : ∀ f ∈ finals, Borrow.NoAlias.refFree f = true)
    (hw : st.writeBack tys vals finals = some st') : KeepsRefs cells st st' := by
  induction tys generalizing vals finals st st' with
  | nil =>
    cases vals <;> cases finals <;> cases hw
    exact fun _idx _c _hc _hr => rfl
  | cons ty tys ih =>
    cases vals with
    | nil => cases hw
    | cons v vs =>
      simp only [State.writeBack] at hw
      have later := fun i t u (ht : tys[i]? = some t) ex hu =>
        ha (i + 1) t u (by simpa using ht) ex (by simpa using hu)
      split at hw
      · split at hw <;> try cases hw
        split at hw <;> try cases hw
        rename_i final _ _ st_mid hwa
        obtain ⟨path, tree, hpt⟩ := ha 0 ty v rfl ‹_› rfl
        have h1 : KeepsRefs cells st st_mid := by
          unfold State.writeArg at hwa
          split at hwa
          · cases hpt.1
            exact set_keeps_refs hh ⟨_, hpt.2⟩ hwa
          · cases hpt.1
            repeat' (split at hwa <;> try cases hwa)
            exact set_keeps_refs hh ⟨_, hpt.2⟩ hwa
          · cases hwa
        have h2 :=
          ih
            (hh.writeArg (w := ⟨v, final, path, tree⟩)
                ⟨hpt.1, hpt.2, hf final (List.mem_cons_self ..)⟩ hwa).1
            later (fun f hm => hf f (List.mem_cons_of_mem _ hm)) hw
        exact fun i c hc hr => (h2 i c hc hr).trans (h1 i c hc hr)
      · exact ih hh later hf hw

end Millipede.LowerCt

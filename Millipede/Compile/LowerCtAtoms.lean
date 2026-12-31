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
public structure AtomPubOut (cs : CtState) (req : AtomPubReq) (fst' : Side → Flat.State 64) :
    Prop where
  /-- the second Core state evaluates `req.atom` to the same scalar value -/
  eval₂ : req.atom.eval .w64 (cs.st .right).cells = some (.scalar req.scalar req.val)
  /-- each Flat run executes `req.code` to `fst' s` -/
  reach : ∀ s, Reaches (cs.pr.lctx s).ctx req.code (cs.fst s) (fst' s)
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak cs.pr.lctx req.code cs.fst
  /-- each run writes only fresh slots above `cs.alloc` -/
  fresh : ∀ s, OnlyFresh cs.alloc (cs.fst s) (fst' s)
  /-- the lowered operand evaluates to the encoded scalar word on each side -/
  word : ∀ s, req.op.eval (fst' s).frame = BitVec.ofNat 64 (req.scalar.word .w64 req.val)

/-- `AtomPubOut` projects directly to a `StepSameLeak` step. -/
public theorem AtomPubOut.step {cs : CtState} {req : AtomPubReq} {fst' : Side → Flat.State 64}
    (h : AtomPubOut cs req fst') : StepSameLeak cs.pr.lctx req.code cs.fst fst' :=
  ⟨h.reach, h.sameLeak⟩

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
  eval₁ : req.atom.eval .w64 (cs.st .left).cells = some (.scalar req.scalar req.val)

/-- Lowering a public scalar atom produces equal operand words and identical leakage traces. -/
public theorem atomOperand_pub_eq {cs : CtState} {req : AtomPubReq} (ct : CtInv cs)
    (h : req.Ok cs) : ∃ fst', AtomPubOut cs req fst' := by
  have hev₂ : req.atom.eval .w64 (cs.st .right).cells = some (.scalar req.scalar req.val) := by
    rw [← Rel.atom_eq (q := ⟨.w64, req.atom, req.label⟩) ct.rel ⟨h.labelOk, h.pub⟩, h.eval₁]
  have hev : ∀ s, req.atom.eval .w64 (cs.st s).cells = some (.scalar req.scalar req.val) :=
    Side.both h.eval₁ hev₂
  obtain ⟨fst', hword⟩ :=
    Side.choose fun s =>
      let ⟨f, st', hw⟩ :=
        atomOperand_word
          ⟨cs.pr.run s, cs.scope, cs.alloc, cs.st s, cs.fst s, req.code, req.op, req.after,
            req.scalar, req.val⟩
          (ct.inv s) h.lowered (hev s)
      ⟨st', And.intro (ct.reach s ⟨f, hw.1⟩) (And.intro hw.2.1 hw.2.2)⟩
  have hsf :=
    safe_atomOperand (pub := fun _ => False) (ct.inv .left).scopeWidth (fun _ => False.elim)
      h.lowered
  exact
    ⟨fst', hev₂, fun s => (hword s).1,
      (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ fun s => (hword s).1).1, fun s =>
      (hword s).2.1, fun s => (hword s).2.2⟩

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
  obtain ⟨_, v, hv⟩ := Inv.pathValue (c := ⟨run, scope, alloc, st, fst⟩) hinv hhome
  obtain ⟨gv, _, hbe⟩ := hv
  have enc := hbe.1
  cases v <;> simp only [hty, Ty.encodeIn, reduceCtorEq] at enc
  split at enc
  · exact ⟨_, gv, ‹_›⟩
  · cases enc

/-! ## Slice and place resolution -/

/-- Agreement on a slice-typed place across two related states. This is proof-only evidence
returned by `slice_place_holds`. -/
public structure SlicePlaceOut (cs : CtState) (bp : Path) (slot : Nat) (val₁ : Val) (array : Path)
    (start len : Nat) : Prop where
  /-- the first value is the slice with base `array`, offset `start`, and length `len` -/
  val₁ : val₁ = .slice array start len
  /-- the second Core state reads the same slice at `bp` -/
  get₂ : (cs.st .right).get bp = some (.slice array start len)
  /-- both Flat frames hold the same slice base pointer in slot `slot` -/
  slotEq : (cs.fst .left).frame.slots slot = (cs.fst .right).frame.slots slot

/-- Proof-only premises for `slice_place_holds`, identifying a root slice cell held in a slot
pair. -/
public structure SlicePlaceIn (cs : CtState) (bp : Path) (cell : Lower.Sim.Cell) (ex : Bool)
    (elem : Ty) (slot : Nat) (val₁ : Val) : Prop where
  /-- the path has no trailing projections -/
  selNil : bp.sel = []
  /-- the cell table at `bp.root` holds `cell` -/
  cellAt : cellAt (cellsOf (cs.pr.run .left) cs.scope) bp.root = some cell
  /-- `cell` is stored in slot pair `slot` -/
  placePair : cell.place = .pair slot
  /-- `cell` has slice type `.slice ex elem` -/
  tySlice : cell.ty = .slice ex elem
  /-- reading `bp` in the first Core state yields `val₁` -/
  get₁ : (cs.st .left).get bp = some val₁

/-- A slice variable held in a slot pair agrees on its slice metadata and pointer slot across two
`CtInv`-related states. -/
public theorem slice_place_holds {cs bp cell ex elem slot val₁} (ct : CtInv cs)
    (h : SlicePlaceIn cs bp cell ex elem slot val₁) :
    ∃ array start len, SlicePlaceOut cs bp slot val₁ array start len := by
  rcases bp with ⟨root, sel⟩
  obtain rfl : sel = [] := h.selNil
  have hg₁ := h.get₁
  have hlt₁ : root < (cs.st .left).cells.length := by
    simp only [State.get, State.cellAt] at hg₁
    split at hg₁ <;> simp_all
  have hst₁ : (cs.st .left).cells[(cs.st .left).cells.length - 1 - root]? = some val₁ := by
    rw [← cellAt_eq hlt₁]
    cases hv : (cs.st .left).cellAt root <;> simp [State.get, Val.get, hv] at hg₁
    rw [hg₁]
  have hc₁' :
    (cellsOf (cs.pr.run .left) cs.scope)[(cs.st .left).cells.length - 1 - root]? = some cell := by
    rw [(ct.inv .left).cells.1]
    exact (cellAt_index h.cellAt).2
  have holds₁ := (ct.inv .left).cells.2 _ _ _ hc₁' hst₁
  cases hv₁ : val₁ <;> simp only [hv₁, Lower.Sim.Holds, h.placePair, h.tySlice] at holds₁
  rename_i array start len
  rw [hv₁] at hst₁
  have hlen₁ : (cs.st .left).cells.length = cs.cells.length := ct.rel.holds₁.length
  have hlen₂ : (cs.st .right).cells.length = cs.cells.length := ct.rel.holds₂.length
  have hc_at :=
    List.getElem?_eq_getElem (l := cs.cells)
      (show cs.cells.length - 1 - root < cs.cells.length by omega)
  have href : cs.cells[cs.cells.length - 1 - root].ref = true := by
    cases hcr : cs.cells[cs.cells.length - 1 - root].ref
    · have hrf := (ct.rel.holds₁.cell _ _ _ hc_at (by rwa [← hlen₁])).1 hcr
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf
    · rfl
  have hst₂ :
    (cs.st .right).cells[(cs.st .right).cells.length - 1 - root]? =
      some (.slice array start len) := by
    rw [hlen₂]
    exact (ct.refAgree _ _ hc_at href).symm.trans (by rwa [← hlen₁])
  have holds₂ := (ct.inv .right).cells.2 _ _ _ (by rwa [← ct.cellsOf_eq, hlen₂, ← hlen₁]) hst₂
  simp only [Lower.Sim.Holds, h.placePair, h.tySlice] at holds₂
  have getSlot :
    ∀ {rn : Run .w64} {fst : Flat.State 64},
      SliceHolds .w64 (homeIn rn cs.scope) fst slot ex elem array start len →
        ∃ h0 : PathHome,
          homeIn rn cs.scope array = some h0 ∧
            fst.frame.slots slot =
              BitVec.ofNat Width.w64.bits (h0.addr + start * Ty.size .w64 elem) :=
    fun hh => by
    obtain ⟨h0, r1⟩ := hh
    obtain ⟨_, hh0, r2⟩ := r1
    obtain ⟨_, _, r3⟩ := r2
    obtain ⟨_, _, r4⟩ := r3
    exact ⟨h0, hh0, r4.1⟩
  obtain ⟨_, hh₁, hslot₁⟩ := getSlot holds₁
  obtain ⟨_, hh₂, hslot₂⟩ := getSlot holds₂
  rw [congrFun ct.homeIn_eq array, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  exact
    ⟨array, start, len, rfl, by
      simp [State.get, cellAt_eq (show root < (cs.st .right).cells.length by omega), hst₂, Val.get],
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
  resolve₁ : q.place.resolve .w64 (cs.st .left) = some q.path

/-- Paired result of resolving a Core place across two related states. This is proof-only evidence
returned by `resolvePlace_sameLeak`. -/
public structure PlaceOk (cs : CtState) (q : PlaceQuery) (fst' : Side → Flat.State 64) : Prop where
  /-- the second Core state resolves `q.place` to `q.path` -/
  resolve₂ : q.place.resolve .w64 (cs.st .right) = some q.path
  /-- each Flat run reaches `fst' s` with `PlaceFound` -/
  found : ∀ s, PlaceFound (cs.pr.run s) cs.scope cs.alloc q.mid q.res (cs.fst s) (fst' s) q.path
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak cs.pr.lctx q.res.code cs.fst
  /-- when the resolved location is in memory, both frames hold the same base address slot -/
  memEq : ∀ a o, q.res.loc = .mem a o → (fst' .left).frame.slots a = (fst' .right).frame.slots a

/-- `PlaceOk` projects directly to a `StepSameLeak` step. -/
public theorem PlaceOk.step {cs : CtState} {q : PlaceQuery} {fst' : Side → Flat.State 64}
    (ct : CtInv cs) (h : PlaceOk cs q fst') : StepSameLeak cs.pr.lctx q.res.code cs.fst fst' :=
  ⟨fun s => ct.reach s (h.found s).reach, h.sameLeak⟩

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
    (hres₂ : q.place.resolve .w64 (cs.st .right) = some q.path)
    (hsl :
      ∀ {fst' : Side → Flat.State 64},
        (∀ s, PlaceFound (cs.pr.run s) cs.scope cs.alloc q.mid q.res (cs.fst s) (fst' s) q.path) →
          SameLeak cs.pr.lctx q.res.code cs.fst) :
    ∃ fst', PlaceOk cs q fst' := by
  have hres : ∀ s, q.place.resolve .w64 (cs.st s) = some q.path := Side.both hq.resolve₁ hres₂
  obtain ⟨fst', hpf⟩ :=
    Side.choose fun s => by
      rcases
        resolvePlace_found (c := ⟨cs.pr.run s, cs.scope, cs.alloc, cs.st s, cs.fst s⟩) (ct.inv s)
          hq.agrees q.place
          ⟨hq.lowered, hq.typed, by simpa only [(ct.inv .left).scopeWidth] using hres s⟩ with
        ⟨_, ⟨st', pf⟩, _⟩
      exact ⟨st', pf⟩
  refine ⟨fst', hres₂, hpf, hsl hpf, fun a o hloc => ?_⟩
  obtain ⟨_, hh₁, ha₁⟩ := by simpa only [hloc] using (hpf .left).at_
  obtain ⟨_, hh₂, ha₂⟩ := by simpa only [hloc] using (hpf .right).at_
  obtain ⟨_, _, haddr₁⟩ := ha₁
  obtain ⟨_, _, haddr₂⟩ := ha₂
  rw [ct.homeIn_eq, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  exact
    (by
      simpa [BitVec.add_sub_cancel] using
        congrArg (· - BitVec.ofNat Width.w64.bits o) (haddr₁.1.trans haddr₂.1.symm) :
      (fst' .left).frame.slots a = (fst' .right).frame.slots a)

/-- Paired base-place and index-atom resolution data and proofs for `.index`. This mixes data and
proof evidence. -/
private structure IndexCtx (cs : CtState) (q : PlaceQuery) where
  /-- base place query -/
  baseQ : PlaceQuery
  /-- public index atom query -/
  idxQ : AtomPubReq
  /-- paired Flat states after base resolution -/
  fb : Side → Flat.State 64
  /-- paired Flat states after index lowering -/
  fi : Side → Flat.State 64
  /-- queried place is `.index baseQ.place idxQ.atom` -/
  placeEq : q.place = .index baseQ.place idxQ.atom
  /-- outer place query holds -/
  qOk : q.Ok cs
  /-- base resolution grows the allocator -/
  grows : Alloc.Grows cs.alloc baseQ.mid
  /-- base place resolves cleanly -/
  baseOk : PlaceOk cs baseQ fb
  /-- index atom lowers cleanly -/
  idxOk : AtomPubOut (cs.withFresh baseQ.mid fb) idxQ fi
  /-- index evaluates to `idxQ.val` in both Core states -/
  idxEq : ∀ s, idxQ.atom.evalScalar .w64 (cs.st s).cells .usize = some idxQ.val
  /-- base place resolves in the first Core state -/
  base₁ : baseQ.place.resolve .w64 (cs.st .left) = some baseQ.path

/-- Finishing an indexed place once the second Core path and base-slot agreement are known. -/
private theorem resolvePlace_index_finish {cs q elem baseSlot off} {ic : IndexCtx cs q}
    (ct : CtInv cs)
    (hres :
      q.place.resolve .w64 (cs.st .right) = some q.path ∧
        (ic.fi .left).frame.slots baseSlot = (ic.fi .right).frame.slots baseSlot)
    (rest :
      (do
            let (addrCode, t) ← indexAddr (.slot baseSlot) ic.idxQ.op (Ty.size .w64 elem)
            pure (Resolved.mk (seqs [ic.baseQ.res.code, ic.idxQ.code, addrCode]) (.mem t off) elem))
          ic.idxQ.after =
        .ok (q.res, q.mid)) :
    ∃ fst', PlaceOk cs q fst' := by
  refine finishPlace ct ic.qOk hres.1 fun {fst'} hpf => ?_
  rcases mBind_ok rest with ⟨⟨acode, t⟩, a₃, haddr⟩
  obtain ⟨hresEq, _⟩ := M.pure_ok.1 haddr.2
  have hcode : q.res.code = seqs [ic.baseQ.res.code, ic.idxQ.code, acode] := by rw [← hresEq]
  have ct₁ := ct.ofFresh ic.grows fun s => (ic.baseOk.found s).fresh
  have hda :=
    (ic.idxOk.fresh .left).dataAddr.trans
      (ct₁.dataAddrEq.trans (ic.idxOk.fresh .right).dataAddr.symm)
  have hsf :=
    (safe_indexAddr (pub := (SlotSet.ofSlot baseSlot).or (.ofOp ic.idxQ.op)) (by simp)
        (by cases ic.idxQ.op <;> simp) haddr.1).1
  rw [hcode]
  exact
    (CtTail.seq_step (ic.baseOk.step ct)
        (CtTail.seq_step ic.idxOk.step
          (CtTail.of_safeFlat hsf
            ((FrameAgree.ofSlot hda hres.2).or
              (FrameAgree.ofOp hda ((ic.idxOk.word .left).trans (ic.idxOk.word .right).symm))))))
      fun s => by simpa only [hcode, seqs] using ct.reach s (hpf s).reach

/-- Base-slot and path agreement for array- and slice-typed indexed places. -/
private theorem resolvePlace_index_base_eq {cs q elem baseSlot off} (ct : CtInv cs)
    (ic : IndexCtx cs q)
    (hloc :
      (∃ n, ic.baseQ.res.ty = .arr elem n ∧ ic.baseQ.res.loc = .mem baseSlot off) ∨
        (∃ ex, ic.baseQ.res.ty = .slice ex elem ∧ ic.baseQ.res.loc = .pair baseSlot)) :
    q.place.resolve .w64 (cs.st .right) = some q.path ∧
      (ic.fi .left).frame.slots baseSlot = (ic.fi .right).frame.slots baseSlot := by
  have hres₁ := ic.qOk.resolve₁
  rw [ic.placeEq] at hres₁ ⊢
  rcases hloc with ⟨len, hty, hl⟩ | ⟨ex, hty, hl⟩
  · have hlen : ∀ s, ∃ es, (cs.st s).get ic.baseQ.path = some (.agg es) ∧ es.length = len :=
      fun s => by
      obtain ⟨_, hh, hty'⟩ := by simpa only [hl] using (ic.baseOk.found s).at_
      exact arr_len_eq (ct.inv s) hh (hty'.1.trans hty)
    obtain ⟨_, gv₁, hl₁⟩ := hlen .left
    obtain ⟨_, gv₂, hl₂⟩ := hlen .right
    have ha_lt := ((ic.baseOk.found .left).below baseSlot (by simp [hl, locSlots])).1
    exact
      ⟨by
        simpa only [Core.Place.resolve, ic.base₁, ic.idxEq .left, ic.baseOk.resolve₂,
          ic.idxEq .right, gv₁, gv₂, hl₁, hl₂] using hres₁,
        by
        rw [(ic.idxOk.fresh .left).slots baseSlot ha_lt,
          (ic.idxOk.fresh .right).slots baseSlot ha_lt]
        exact ic.baseOk.memEq baseSlot off hl⟩
  · obtain ⟨hsel, c, hc⟩ := by simpa only [hl] using (ic.baseOk.found .left).at_
    have cplace := hc.2.1
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    cases hg₁' : (cs.st .left).get ic.baseQ.path with
    | none => simp [Core.Place.resolve, ic.base₁, ic.idxEq .left, hg₁'] at hres₁
    | some
      v₁ =>
      obtain ⟨_, _, hspo⟩ := slice_place_holds ct ⟨hsel, hc.1, cplace.symm, hc.2.2.trans hty, hg₁'⟩
      obtain ⟨_, spo⟩ := hspo
      have hf_lt :=
        ((ct.inv .left).allocated.slots baseSlot
            (List.mem_flatMap.2
              ⟨c, List.mem_of_getElem? (cellAt_index hc.1).2, by
                simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
      exact
        ⟨by
          have hv₁ := spo.val₁
          subst hv₁
          simpa only [Core.Place.resolve, ic.base₁, ic.idxEq .left, ic.baseOk.resolve₂,
            ic.idxEq .right, hg₁', spo.get₂] using hres₁,
          by
          rw [(ic.idxOk.fresh .left).slots baseSlot (Nat.lt_of_lt_of_le hf_lt ic.grows.slots),
            (ic.idxOk.fresh .right).slots baseSlot (Nat.lt_of_lt_of_le hf_lt ic.grows.slots)]
          dsimp only [CtState.withFresh]
          rw [(ic.baseOk.found .left).fresh.slots baseSlot hf_lt,
            (ic.baseOk.found .right).fresh.slots baseSlot hf_lt, spo.slotEq]⟩

/-- Place resolution for an array or slice index expression with a public index atom. -/
private theorem resolvePlace_index_sameLeak {cs : CtState} {q base idx pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q (.index base idx) pl)
    (ih :
      ∀ (qb : PlaceQuery) (bl : PlaceLabel),
        PlaceQuery.ViewOk cs qb base bl → ∃ f, PlaceOk cs qb f) :
    ∃ fst', PlaceOk cs q fst' := by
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
  obtain ⟨fb, pfb⟩ :=
    ih ⟨q.ctx, base, rb, a₁, tb, bp⟩ info.view
      ⟨⟨h.qOk.agrees, hstep₁.1, hty₂.1, hbp₁⟩, rfl, hpi.viewOk, hbi'⟩
  have hg₁ := grows_resolvePlace' hstep₁.1
  obtain ⟨fi, ao⟩ :=
    atomOperand_pub_eq (ct.ofFresh hg₁ fun s => (pfb.found s).fresh) (req :=
      ⟨idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩)
      ⟨hstep₂.1, hpi.idxOk, hii', Atom.evalScalar_eval hiv₁⟩
  have hiv₂ : idx.evalScalar .w64 (cs.st .right).cells .usize = some iv := by
    rwa [← Rel.atom_scalar (q := ⟨.w64, idx, info.idxLabel⟩) ct.rel ⟨hpi.idxOk, hii'⟩]
  let ic : IndexCtx cs q :=
    ⟨⟨q.ctx, base, rb, a₁, tb, bp⟩, ⟨idx, idxRes.1, idxRes.2, a₂, info.idxLabel, .usize, iv⟩, fb,
      fi, h.placeEq, h.qOk, hg₁, pfb, ao, Side.both hiv₁ hiv₂, hbp₁⟩
  cases hty_rb : rb.ty <;> cases hloc : rb.loc <;> try simp [hty_rb, hloc, M.refuse_ok] at rest
  · rename_i elem n a o
    have hres :=
      resolvePlace_index_base_eq ct ic (elem := elem) (baseSlot := a) (off := o)
        (.inl ⟨n, hty_rb, hloc⟩)
    simp only [(ct.inv .left).scopeWidth] at rest
    cases hidx : idx <;> simp only [hidx] at rest
    all_goals
      try
        exact
          resolvePlace_index_finish (ic := ic) (elem := elem) (baseSlot := a) (off := o) ct hres
            rest
    obtain ⟨hrEq, _⟩ := M.pure_ok.1 rest
    exact finishPlace ct h.qOk hres.1 fun _ => by simpa [← hrEq] using pfb.sameLeak
  · rename_i ex elem f
    have hres :=
      resolvePlace_index_base_eq ct ic (elem := elem) (baseSlot := f) (off := 0)
        (.inr ⟨ex, hty_rb, hloc⟩)
    simp only [(ct.inv .left).scopeWidth] at rest
    exact
      resolvePlace_index_finish (ic := ic) (elem := elem) (baseSlot := f) (off := 0) ct hres rest

/-- Place resolution for a variable place `.var idx`. -/
private theorem resolvePlace_var_sameLeak {cs : CtState} {q : PlaceQuery} {idx : Nat}
    (ct : CtInv cs) (hq : q.Ok cs) (hp : q.place = .var idx) : ∃ fst', PlaceOk cs q fst' := by
  have hlow := hq.lowered
  have hres₁ := hq.resolve₁
  rw [hp] at hlow hres₁
  refine
    finishPlace ct hq
      (by
        rw [hp]
        simpa only [Core.Place.resolve, ct.rel.holds₁.length, ct.rel.holds₂.length] using hres₁)
      fun hpf => ?_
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
  exact (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ fun s => ct.reach s (hpf s).reach).1

/-- A dereference of a reference variable resolves identically across two `CtInv`-related states. -/
private theorem deref_var_resolve_eq {cs : CtState} {idx pl path} (ct : CtInv cs)
    (hl : viewPlace cs.cells (.deref (.var idx)) = .ok pl)
    (hr : (Core.Place.deref (.var idx)).resolve .w64 (cs.st .left) = some path) :
    idx < (cs.st .left).cells.length ∧
      (Core.Place.deref (.var idx)).resolve .w64 (cs.st .right) = some path := by
  obtain ⟨_, href_ok, _⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
  simp only [refLabel] at href_ok
  cases hc : cs.cells[idx]? with
  | none => simp [hc, LabelCheck.refuse] at href_ok
  | some c =>
    simp only [hc] at href_ok
    split at href_ok <;> simp only [LabelCheck.refuse, Except.ok.injEq, reduceCtorEq] at href_ok
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have hlt₁ : idx < (cs.st .left).cells.length := by rwa [ct.rel.holds₁.length]
    have hlt₂ : idx < (cs.st .right).cells.length := by rwa [ct.rel.holds₂.length]
    exact
      ⟨hlt₁, by
        simpa only [Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
          ct.refAgree idx c hc ‹_›] using hr⟩

/-- Place resolution for a dereference `.deref base`. -/
private theorem resolvePlace_deref_sameLeak {cs : CtState} {q base pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q (.deref base) pl) : ∃ fst', PlaceOk cs q fst' := by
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
    obtain ⟨_, pfb⟩ :=
      resolvePlace_var_sameLeak ct (q :=
        ⟨q.ctx, .var idx, rb, a₁, tb, ⟨(cs.st .left).cells.length - 1 - idx, []⟩⟩)
        ⟨h.qOk.agrees, hstep.1, htyStep.1, by simp [Core.Place.resolve, hlt₁]⟩ rfl
    refine finishPlace ct h.qOk (by rwa [h.placeEq]) fun hpf => ?_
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
          (pfb.found .left).fresh.dataAddr.trans
            (ct.dataAddrEq.trans (pfb.found .right).fresh.dataAddr.symm)
        rw [hcode]
        exact
          SameLeak.seq_tail (pfb.step ct)
            (fun s => by simpa only [hcode] using ct.reach s (hpf s).reach) fun prLoad =>
            ((SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp)).reaches
                (FrameAgree.ofSlot hda (pfb.memEq a o hloc)) prLoad).1
    | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

/-- Resolving any well-typed Core place with public indices across two `CtInv`-related states
yields `PlaceOk`. The proof proceeds by structural recursion on `p`. -/
public theorem resolvePlace_sameLeak {cs : CtState} (p : Core.Place) {q pl} (ct : CtInv cs)
    (h : PlaceQuery.ViewOk cs q p pl) : ∃ fst', PlaceOk cs q fst' := by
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
    obtain ⟨_, pfb⟩ :=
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
      finishPlace ct hq' (by simp [hp, Core.Place.resolve, pfb.resolve₂, hres₁]) fun _ => by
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
public theorem RefAgree.of_keepsRefs {cells : List LabelCheck.Cell} {st st' : Side → Core.State}
    (hr : RefAgree cells (st .left) (st .right)) (k : ∀ s, KeepsRefs cells (st s) (st' s)) :
    RefAgree cells (st' .left) (st' .right) := fun i c hc href =>
  (k .left i c hc href).trans ((hr i c hc href).trans (k .right i c hc href).symm)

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

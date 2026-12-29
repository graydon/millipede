module

public import Millipede.Compile.LowerCtBase

/-!
# Atom, place, and reference-preservation lemmas for constant-time lowering

Establishes leakage equivalence for lowering public scalar atoms and places, plus reference-cell
preservation across Core memory writes and call write-backs. Used by `Millipede.Compile.LowerCtExpr`
for expression cases that read atoms, resolve places, or update mutable state.

The main exports are:
- `atomOperand_pub_eq` returning `AtomPubOut`: lowering a public scalar atom produces equal words
  and identical leakage traces.
- `resolvePlace_sameLeak` returning `PlaceOk`: resolving a place with public indices reaches the
  same Core path, agrees on any resulting memory base slot, and emits identical leakage traces.
- `slice_place_holds` returning `SlicePlaceOut` and `arr_len_eq`: structural helpers for slice and
  array place indexing.
- `set_keeps_refs`, `writeBack_keeps_refs`, `RefAgree.of_keepsRefs`, and `RefAgree.pop`: reference
  agreement preservation for assignments, calls, and scope exit.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Public atom lowering -/

/-- Outcome of lowering a public scalar atom across two related states. This is proof-only
evidence bundled for callers of `atomOperand_pub_eq`. -/
public structure AtomPubOut (pr : PairRuns) (alloc : Alloc) (a : Atom) (code : Flat.Stmt)
    (op : Flat.Operand) (s : Scalar) (n : Nat) (st₂ : Core.State)
    (fst₁ fst₂ fst₁' fst₂' : Flat.State 64) : Prop where
  /-- the second Core state evaluates `a` to the same scalar value -/
  eval₂ : a.eval .w64 st₂.cells = some (.scalar s n)
  /-- the first Flat run executes `code` to `fst₁'` -/
  reach₁ : Reaches pr.lctx₁.ctx code fst₁ fst₁'
  /-- the second Flat run executes `code` to `fst₂'` -/
  reach₂ : Reaches pr.lctx₂.ctx code fst₂ fst₂'
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak pr.lctx₁ pr.lctx₂ code fst₁ fst₂
  /-- the first run writes only fresh slots above `alloc` -/
  fresh₁ : OnlyFresh alloc fst₁ fst₁'
  /-- the second run writes only fresh slots above `alloc` -/
  fresh₂ : OnlyFresh alloc fst₂ fst₂'
  /-- the lowered operand evaluates to the encoded scalar word in `fst₁'` -/
  word₁ : op.eval fst₁'.frame = BitVec.ofNat 64 (s.word .w64 n)
  /-- the lowered operand evaluates to the encoded scalar word in `fst₂'` -/
  word₂ : op.eval fst₂'.frame = BitVec.ofNat 64 (s.word .w64 n)

/-- Lowering a public scalar atom produces equal operand words and identical leakage traces. -/
public theorem atomOperand_pub_eq {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ after a code op l s n},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Lower.atomOperand scope a alloc = .ok ((code, op), after) →
      atomLabel cells a = .ok l → l.isSecret = false →
      a.eval .w64 st₁.cells = some (.scalar s n) →
      ∃ fst₁' fst₂', AtomPubOut pr alloc a code op s n st₂ fst₁ fst₂ fst₁' fst₂' := by
  intro scope alloc st₁ st₂ fst₁ fst₂ after a code op l s n ct hlow hl hnsec hev₁
  have hev₂ : a.eval .w64 st₂.cells = some (.scalar s n) := by
    rw [← Rel.atom_eq ct.rel hl hnsec, hev₁]
  obtain ⟨f₁, fst₁', hrest₁⟩ := atomOperand_word ct.inv₁ hlow hev₁
  obtain ⟨e₁, of₁, ev₁⟩ := hrest₁
  obtain ⟨f₂, fst₂', hrest₂⟩ := atomOperand_word ct.inv₂ hlow hev₂
  obtain ⟨e₂, of₂, ev₂⟩ := hrest₂
  have r₁ : Reaches pr.lctx₁.ctx code fst₁ fst₁' := ct.reach₁ ⟨f₁, e₁⟩
  have r₂ : Reaches pr.lctx₂.ctx code fst₂ fst₂' := ct.reach₂ ⟨f₂, e₂⟩
  have hsf := safe_atomOperand (pub := fun _ => False) ct.inv₁.scopeWidth (fun _ => False.elim) hlow
  exact ⟨fst₁', fst₂', hev₂, r₁, r₂,
    (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁ r₂).1, of₁, of₂, ev₁, ev₂⟩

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

/-- An array path whose home has type `.arr elem n` evaluates to an aggregate of length `n`. -/
public theorem arr_len_eq {run : Run .w64} {scope : Lower.Scope} :
    ∀ {alloc st fst path h elem n}, Inv run scope alloc st fst →
      homeIn run scope path = some h → h.ty = .arr elem n →
      ∃ es, st.get path = some (.agg es) ∧ es.length = n := by
  intro alloc st fst path h elem n inv hh hty
  obtain ⟨_, v, hrest⟩ := inv.pathValue hh
  obtain ⟨gv, _, hrest₂⟩ := hrest
  obtain ⟨enc, _⟩ := hrest₂
  cases v <;> simp only [hty, Ty.encodeIn, reduceCtorEq] at enc
  refine ⟨_, gv, ?_⟩
  split at enc
  · assumption
  · cases enc

/-! ## Slice and place resolution -/

/-- Agreement on a slice-typed place across two related states. This is proof-only evidence
returned by `slice_place_holds`. -/
public structure SlicePlaceOut (bp : Path) (f : Nat) (v₁ : Val) (st₂ : Core.State)
    (fst₁ fst₂ : Flat.State 64) (array : Path) (start len : Nat) : Prop where
  /-- the first value is the slice `(array, start, len)` -/
  val₁ : v₁ = .slice array start len
  /-- the second Core state reads the same slice at `bp` -/
  get₂ : st₂.get bp = some (.slice array start len)
  /-- both Flat frames hold the same slice base pointer in slot `f` -/
  slotEq : fst₁.frame.slots f = fst₂.frame.slots f

/-- A slice variable held in slot pair `f` agrees on its slice metadata and pointer slot across
two `CtInv`-related states. -/
public theorem slice_place_holds {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ bp c ex elem f v₁},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → bp.sel = [] →
      cellAt (cellsOf pr.run₁ scope) bp.root = some c → c.place = .pair f →
      c.ty = .slice ex elem → st₁.get bp = some v₁ →
      ∃ array start len, SlicePlaceOut bp f v₁ st₂ fst₁ fst₂ array start len := by
  intro scope alloc st₁ st₂ fst₁ fst₂ bp c ex elem f v₁ ct hsel hc₁ cplace cty hg₁
  rcases bp with ⟨rt, sl⟩
  dsimp only at hsel
  subst hsel
  have hlt₁ : rt < st₁.cells.length := by
    simp only [State.get, State.cellAt] at hg₁
    split at hg₁ <;> simp_all
  have hst₁ : st₁.cells[st₁.cells.length - 1 - rt]? = some v₁ := by
    rw [← cellAt_eq hlt₁]
    cases h : st₁.cellAt rt <;> simp [State.get, Val.get, h] at hg₁
    rw [hg₁]
  have hc₁' : (cellsOf pr.run₁ scope)[st₁.cells.length - 1 - rt]? = some c := by
    rw [show st₁.cells.length - 1 - rt = (cellsOf pr.run₁ scope).length - 1 - rt by
      have := ct.inv₁.cells.1
      omega]
    exact (cellAt_index hc₁).2
  have holds₁ := ct.inv₁.cells.2 _ _ _ hc₁' hst₁
  cases v₁ <;> simp only [Lower.Sim.Holds, cplace, cty] at holds₁
  rename_i array start len
  have hlen₁ := ct.rel.holds₁.length
  have hlen₂ := ct.rel.holds₂.length
  have hc_at :=
    List.getElem?_eq_getElem (l := cells) (show cells.length - 1 - rt < cells.length by omega)
  have href : cells[cells.length - 1 - rt].ref = true := by
    cases hcr : cells[cells.length - 1 - rt].ref
    · have hrf := (ct.rel.holds₁.cell _ _ _ hc_at (by rwa [← hlen₁])).1 hcr
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf
    · rfl
  have hst₂ : st₂.cells[st₂.cells.length - 1 - rt]? = some (.slice array start len) := by
    rw [hlen₂]
    exact (ct.refAgree _ _ hc_at href).symm.trans (by rwa [← hlen₁])
  have hc₂' : (cellsOf pr.run₂ scope)[st₂.cells.length - 1 - rt]? = some c := by
    rwa [← ct.cellsOf_eq, hlen₂, ← hlen₁]
  have holds₂ := ct.inv₂.cells.2 _ _ _ hc₂' hst₂
  simp only [Lower.Sim.Holds, cplace, cty] at holds₂
  obtain ⟨_, _, hhm₁⟩ := holds₁
  obtain ⟨_, _, hhm₂⟩ := holds₂
  rw [congrFun ct.homeIn_eq array, hhm₂.1] at hhm₁
  obtain rfl := Option.some.inj hhm₁.1
  exact ⟨array, start, len, rfl,
    by simp [State.get, cellAt_eq (show rt < st₂.cells.length by omega), hst₂, Val.get],
    hhm₁.2.2.2.2.2.1.trans hhm₂.2.2.2.2.2.1.symm⟩

/-- Paired result of resolving a Core place across two related states. This is proof-only evidence
returned by `resolvePlace_sameLeak`. -/
public structure PlaceOk (pr : PairRuns) (scope : Lower.Scope) (alloc mid : Alloc)
    (r : Resolved) (p : Core.Place) (st₂ : Core.State)
    (fst₁ fst₂ fst₁' fst₂' : Flat.State 64) (path : Path) : Prop where
  /-- the second Core state resolves `p` to the same path -/
  resolve₂ : p.resolve .w64 st₂ = some path
  /-- the first Flat run reaches `fst₁'` with `PlaceFound` -/
  found₁ : PlaceFound pr.run₁ scope alloc mid r fst₁ fst₁' path
  /-- the second Flat run reaches `fst₂'` with `PlaceFound` -/
  found₂ : PlaceFound pr.run₂ scope alloc mid r fst₂ fst₂' path
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak pr.lctx₁ pr.lctx₂ r.code fst₁ fst₂
  /-- when the resolved location is in memory, both frames hold the same base address slot -/
  memEq : ∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a

/-- Assemble `PlaceOk` from `resolvePlace_found` on both runs and a leakage-equality proof. -/
private theorem finishPlace {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc ctx st₁ st₂ fst₁ fst₂ r mid p ty path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Agrees scope ctx →
      resolvePlace scope p alloc = .ok (r, mid) → Check.placeTy ctx p = .ok ty →
      p.resolve .w64 st₁ = some path → p.resolve .w64 st₂ = some path →
      (∀ {fst₁' fst₂'}, PlaceFound pr.run₁ scope alloc mid r fst₁ fst₁' path →
        PlaceFound pr.run₂ scope alloc mid r fst₂ fst₂' path →
        SameLeak pr.lctx₁ pr.lctx₂ r.code fst₁ fst₂) →
      ∃ fst₁' fst₂', PlaceOk pr scope alloc mid r p st₂ fst₁ fst₂ fst₁' fst₂' path := by
  intro scope alloc ctx st₁ st₂ fst₁ fst₂ r mid p ty path ct agrees hlow hty hres₁ hres₂ hsl
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨_, pf₁Pair, _⟩ := resolvePlace_found ct.inv₁ agrees p ⟨hlow, hty, by rwa [hsw]⟩
  obtain ⟨fst₁', pf₁⟩ := pf₁Pair
  obtain ⟨_, pf₂Pair, _⟩ := resolvePlace_found ct.inv₂ agrees p ⟨hlow, hty, by rwa [hsw]⟩
  obtain ⟨fst₂', pf₂⟩ := pf₂Pair
  refine ⟨fst₁', fst₂', hres₂, pf₁, pf₂, hsl pf₁ pf₂, fun a o hloc => ?_⟩
  have hat₁ := pf₁.at_
  have hat₂ := pf₂.at_
  rw [hloc] at hat₁ hat₂
  obtain ⟨_, hh₁, hrest₁⟩ := hat₁
  obtain ⟨_, hh₂, hrest₂⟩ := hat₂
  rw [ct.homeIn_eq, hh₂] at hh₁
  obtain rfl := Option.some.inj hh₁
  exact (by
    simpa [BitVec.add_sub_cancel] using
      congrArg (· - BitVec.ofNat Width.w64.bits o) (hrest₁.2.2.1.trans hrest₂.2.2.1.symm) :
    fst₁'.frame.slots a = fst₂'.frame.slots a)

/-- Finish an indexed place resolution once `indexAddr` and the second Core path are established. -/
private theorem resolvePlace_index_finish {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc a₁ a₂ ctx st₁ st₂ fst₁ fst₂ fst₁_b fst₂_b fst₁_i fst₂_i mid base idx rb r}
      {elem : Ty} {ty baseSlot o iv icode iop bp path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Agrees scope ctx →
      resolvePlace scope (.index base idx) alloc = .ok (r, mid) →
      Check.placeTy ctx (.index base idx) = .ok ty →
      (Core.Place.index base idx).resolve .w64 st₁ = some path →
      (Core.Place.index base idx).resolve .w64 st₂ = some path →
      Alloc.Grows alloc a₁ →
      PlaceOk pr scope alloc a₁ rb base st₂ fst₁ fst₂ fst₁_b fst₂_b bp →
      AtomPubOut pr a₁ idx icode iop .usize iv st₂ fst₁_b fst₂_b fst₁_i fst₂_i →
      fst₁_i.frame.slots baseSlot = fst₂_i.frame.slots baseSlot →
      (do
        let (addrCode, t) ← indexAddr (.slot baseSlot) iop (elem.size .w64)
        pure ({ code := seqs [rb.code, icode, addrCode], loc := .mem t o, ty := elem } :
          Resolved)) a₂ = .ok (r, mid) →
      ∃ fst₁' fst₂',
        PlaceOk pr scope alloc mid r (.index base idx) st₂ fst₁ fst₂ fst₁' fst₂' path := by
  intro scope alloc a₁ a₂ ctx st₁ st₂ fst₁ fst₂ fst₁_b fst₂_b fst₁_i fst₂_i mid base idx rb r
    elem ty baseSlot o iv icode iop bp path ct agrees hlow hty hres₁ hres₂ hg₁ pfb ao heq rest
  refine finishPlace ct agrees hlow hty hres₁ hres₂ fun pf₁ pf₂ => ?_
  obtain ⟨addrRes, a₃, haddr⟩ := mBind_ok rest
  rcases addrRes with ⟨acode, t⟩
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 haddr.2
  have ct₁ := ct.ofFresh hg₁ pfb.found₁.fresh pfb.found₂.fresh
  refine SameLeak.seq_tail (ct.reach₁ pfb.found₁.reach) (ct.reach₂ pfb.found₂.reach)
    (ct.reach₁ pf₁.reach) (ct.reach₂ pf₂.reach) pfb.sameLeak fun r₁' r₂' => ?_
  refine SameLeak.seq_tail ao.reach₁ ao.reach₂ r₁' r₂' ao.sameLeak fun ra₁ ra₂ => ?_
  have hda := ao.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans ao.fresh₂.dataAddr.symm)
  have hsf := (safe_indexAddr (pub := (SlotSet.ofSlot baseSlot).or (.ofOp iop))
    (by simp) (by cases iop <;> simp) haddr.1).1
  exact (hsf.reaches ((FrameAgree.ofSlot hda heq).or
    (FrameAgree.ofOp hda (ao.word₁.trans ao.word₂.symm))) ra₁ ra₂).1

/-- Extract path agreement and base-slot agreement for a slice base in `resolvePlace_index_sameLeak`. -/
private theorem resolvePlace_index_slice_eq {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc a₁ st₁ st₂ fst₁ fst₂ fst₁_b fst₂_b fst₁_i fst₂_i base idx rb ex elem f iv
       icode iop bp path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Alloc.Grows alloc a₁ →
      (Core.Place.index base idx).resolve .w64 st₁ = some path →
      base.resolve .w64 st₁ = some bp → idx.evalScalar .w64 st₁.cells .usize = some iv →
      idx.evalScalar .w64 st₂.cells .usize = some iv →
      PlaceOk pr scope alloc a₁ rb base st₂ fst₁ fst₂ fst₁_b fst₂_b bp →
      AtomPubOut pr a₁ idx icode iop .usize iv st₂ fst₁_b fst₂_b fst₁_i fst₂_i →
      rb.ty = .slice ex elem → rb.loc = .pair f →
      (Core.Place.index base idx).resolve .w64 st₂ = some path ∧
        fst₁_i.frame.slots f = fst₂_i.frame.slots f := by
  intro scope alloc a₁ st₁ st₂ fst₁ fst₂ fst₁_b fst₂_b fst₁_i fst₂_i base idx rb ex elem f iv
    icode iop bp path ct hg₁ hres₁ hbp₁ hiv₁ hiv₂ pfb ao hty_rb hloc
  obtain ⟨hsel, c, hrest⟩ := by simpa only [hloc] using pfb.found₁.at_
  obtain ⟨hc₁, cplace, cty⟩ := hrest
  simp only [cellPlaceOf, Option.some.injEq] at cplace
  cases hg₁' : st₁.get bp with
  | none => simp [Core.Place.resolve, hbp₁, hiv₁, hg₁'] at hres₁
  | some v₁ =>
    obtain ⟨_, _, hspo⟩ := slice_place_holds ct hsel hc₁ cplace.symm (cty.trans hty_rb) hg₁'
    obtain ⟨_, spo⟩ := hspo
    have hf_lt : f < alloc.nextSlot := (ct.inv₁.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2,
        by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
    exact ⟨by
        have hv₁ := spo.val₁
        subst hv₁
        simpa only [Core.Place.resolve, hbp₁, hiv₁, pfb.resolve₂, hiv₂, hg₁', spo.get₂] using hres₁,
      by
        rw [ao.fresh₁.slots f (Nat.lt_of_lt_of_le hf_lt hg₁.slots),
          ao.fresh₂.slots f (Nat.lt_of_lt_of_le hf_lt hg₁.slots),
          pfb.found₁.fresh.slots f hf_lt, pfb.found₂.fresh.slots f hf_lt, spo.slotEq]⟩

/-- Place resolution for an array or slice index expression with a public index atom. -/
private theorem resolvePlace_index_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc ctx st₁ st₂ fst₁ fst₂ mid base idx r ty pl path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Agrees scope ctx →
      resolvePlace scope (.index base idx) alloc = .ok (r, mid) →
      Check.placeTy ctx (.index base idx) = .ok ty →
      viewPlace cells (.index base idx) = .ok pl → pl.index = false →
      (Core.Place.index base idx).resolve .w64 st₁ = some path →
      (∀ {rb a₁ tb bl bp}, resolvePlace scope base alloc = .ok (rb, a₁) →
        Check.placeTy ctx base = .ok tb → viewPlace cells base = .ok bl → bl.index = false →
        base.resolve .w64 st₁ = some bp →
        ∃ f₁ f₂, PlaceOk pr scope alloc a₁ rb base st₂ fst₁ fst₂ f₁ f₂ bp) →
      ∃ fst₁' fst₂',
        PlaceOk pr scope alloc mid r (.index base idx) st₂ fst₁ fst₂ fst₁' fst₂' path := by
  intro scope alloc ctx st₁ st₂ fst₁ fst₂ mid base idx r ty pl path ct agrees hlow hty hl hidx hres₁ ih
  obtain ⟨rb, a₁, hstep₁⟩ := mBind_ok (by simpa only [resolvePlace] using hlow)
  obtain ⟨idxRes, a₂, hstep₂⟩ := mBind_ok hstep₁.2
  rcases idxRes with ⟨icode, iop⟩
  have rest := hstep₂.2
  obtain ⟨_, hty₁⟩ := exBind_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using hty)
  obtain ⟨tb, hty₂⟩ := exBind_ok hty₁.2
  obtain ⟨bl, li, hpi₁⟩ := placeLabel_index (by simpa [viewPlace] using hl)
  obtain ⟨_, hbl, hpi₂⟩ := hpi₁
  obtain ⟨hli, _, hpi₃⟩ := hpi₂
  obtain ⟨hbi', hii'⟩ := Bool.or_eq_false_iff.1 (hpi₃.2.symm.trans hidx)
  have hres₁_sp := hres₁
  simp only [Core.Place.resolve] at hres₁_sp
  split at hres₁_sp
  case h_2 => simp at hres₁_sp
  rename_i bp iv hbp₁ hiv₁
  obtain ⟨fst₁_b, fst₂_b, pfb⟩ := ih hstep₁.1 hty₂.1 hbl hbi' hbp₁
  have hg₁ := grows_resolvePlace' hstep₁.1
  obtain ⟨fst₁_i, fst₂_i, ao⟩ :=
    atomOperand_pub_eq (ct.ofFresh hg₁ pfb.found₁.fresh pfb.found₂.fresh) hstep₂.1 hli hii'
      (Atom.evalScalar_eval hiv₁)
  have hiv₂ : idx.evalScalar .w64 st₂.cells .usize = some iv := by
    rwa [← Rel.atom_scalar (width := .w64) ct.rel hli hii']
  cases hty_rb : rb.ty with
  | arr elem n =>
    cases hloc : rb.loc with
    | mem a o =>
      obtain ⟨_, hh₁, hty₁⟩ := by simpa only [hloc] using pfb.found₁.at_
      obtain ⟨_, hh₂, hty₂'⟩ := by simpa only [hloc] using pfb.found₂.at_
      obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ (hty₁.1.trans hty_rb)
      obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ (hty₂'.1.trans hty_rb)
      have hres₂ : (Core.Place.index base idx).resolve .w64 st₂ = some path := by
        simpa only [Core.Place.resolve, hbp₁, hiv₁, pfb.resolve₂, hiv₂, gv₁, gv₂, hl₁, hl₂] using hres₁
      simp only [hty_rb, hloc, ct.inv₁.scopeWidth] at rest
      split at rest
      · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
        exact finishPlace ct agrees hlow hty hres₁ hres₂ fun _ _ => pfb.sameLeak
      · have ha_lt : a < a₁.nextSlot := (pfb.found₁.below a (by simp [hloc, locSlots])).1
        exact resolvePlace_index_finish ct agrees hlow hty hres₁ hres₂ hg₁ pfb ao
          (by
            rw [ao.fresh₁.slots a ha_lt, ao.fresh₂.slots a ha_lt]
            exact pfb.memEq a o hloc) rest
    | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
  | slice ex elem =>
    cases hloc : rb.loc with
    | pair f =>
      obtain ⟨hres₂, hfEq⟩ := resolvePlace_index_slice_eq ct hg₁ hres₁ hbp₁ hiv₁ hiv₂ pfb ao hty_rb hloc
      simp only [hty_rb, hloc, ct.inv₁.scopeWidth] at rest
      exact resolvePlace_index_finish ct agrees hlow hty hres₁ hres₂ hg₁ pfb ao hfEq rest
    | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
  | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

/-- Place resolution for a variable place `.var idx`. -/
private theorem resolvePlace_var_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc ctx st₁ st₂ fst₁ fst₂ idx r mid ty path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Agrees scope ctx →
      resolvePlace scope (.var idx) alloc = .ok (r, mid) →
      Check.placeTy ctx (.var idx) = .ok ty →
      (Core.Place.var idx).resolve .w64 st₁ = some path →
      ∃ fst₁' fst₂', PlaceOk pr scope alloc mid r (.var idx) st₂ fst₁ fst₂ fst₁' fst₂' path := by
  intro scope alloc ctx st₁ st₂ fst₁ fst₂ idx r mid ty path ct agrees hlow hty hres₁
  refine finishPlace ct agrees hlow hty hres₁
    (by simpa only [Core.Place.resolve, ct.rel.holds₁.length, ct.rel.holds₂.length] using hres₁)
    fun pf₁ pf₂ => ?_
  have hsf : SafeFlat (fun _ => False) r.code (fun _ => False) := by
    simp only [resolvePlace] at hlow
    cases hv : scope.vars[idx]? with
    | none => simp [hv, M.refuse_ok] at hlow
    | some v =>
      simp only [hv] at hlow
      cases hh : v.home with
      | none =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hlow)
        exact .skip
      | slot _ =>
        cases htv : v.ty <;>
          (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [hh, htv] using hlow)
           exact .skip)
      | frame _ =>
        simp only [hh] at hlow
        obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
        exact SafeFlatBr.frameAddr.drop_add
  exact (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩
    (ct.reach₁ pf₁.reach) (ct.reach₂ pf₂.reach)).1

/-- Place resolution for a dereference `.deref base`. -/
private theorem resolvePlace_deref_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc ctx st₁ st₂ fst₁ fst₂ base r mid ty pl path},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Agrees scope ctx →
      resolvePlace scope (.deref base) alloc = .ok (r, mid) →
      Check.placeTy ctx (.deref base) = .ok ty →
      viewPlace cells (.deref base) = .ok pl →
      (Core.Place.deref base).resolve .w64 st₁ = some path →
      ∃ fst₁' fst₂',
        PlaceOk pr scope alloc mid r (.deref base) st₂ fst₁ fst₂ fst₁' fst₂' path := by
  intro scope alloc ctx st₁ st₂ fst₁ fst₂ base r mid ty pl path ct agrees hlow hty hl hres₁
  cases base with
  | field _ _ | index _ _ | deref _ => simp [viewPlace, placeLabel, LabelCheck.refuse] at hl
  | var idx =>
    obtain ⟨_, href_ok, _⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
    simp only [refLabel] at href_ok
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at href_ok
    | some c =>
      simp only [hc] at href_ok
      split at href_ok <;> simp only [LabelCheck.refuse, Except.ok.injEq, reduceCtorEq] at href_ok
      rename_i href
      have hlt := (List.getElem?_eq_some_iff.1 hc).1
      have hlt₁ : idx < st₁.cells.length := by rwa [ct.rel.holds₁.length]
      have hlt₂ : idx < st₂.cells.length := by rwa [ct.rel.holds₂.length]
      have hres₂ : (Core.Place.deref (.var idx)).resolve .w64 st₂ = some path := by
        simpa only [Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
          ct.refAgree idx c hc href] using hres₁
      obtain ⟨rb, a₁, hstep⟩ := mBind_ok (by simpa only [resolvePlace] using hlow)
      obtain ⟨tb, htyStep⟩ :=
        exBind_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using hty)
      obtain ⟨fst₁_b, fst₂_b, pfb⟩ :=
        resolvePlace_var_sameLeak ct agrees hstep.1 htyStep.1
          (path := ⟨st₁.cells.length - 1 - idx, []⟩) (by simp [Core.Place.resolve, hlt₁])
      refine finishPlace ct agrees hlow hty hres₁ hres₂ fun pf₁ pf₂ => ?_
      have rest := hstep.2
      cases hty_rb : rb.ty with
      | ref _ _ =>
        simp only [hty_rb] at rest
        cases hloc : rb.loc with
        | none | pair _ => simp [hloc, M.refuse_ok] at rest
        | slot _ =>
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [hloc] using rest)
          exact pfb.sameLeak
        | mem a o =>
          simp only [hloc] at rest
          obtain ⟨w, a₂, hacc⟩ := mBind_ok rest
          obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hacc.2
          refine SameLeak.seq_tail (ct.reach₁ pfb.found₁.reach) (ct.reach₂ pfb.found₂.reach)
            (ct.reach₁ pf₁.reach) (ct.reach₂ pf₂.reach) pfb.sameLeak fun rl₁ rl₂ => ?_
          have hda :=
            pfb.found₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pfb.found₂.fresh.dataAddr.symm)
          exact (SafeFlatBr.reaches (SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp))
            (FrameAgree.ofSlot hda (pfb.memEq a o hloc)) rl₁ rl₂).1
      | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

/-- Resolving any well-typed Core place with public indices across two `CtInv`-related states
yields `PlaceOk`. Proved by structural recursion over the place. -/
public theorem resolvePlace_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc ctx st₁ st₂ fst₁ fst₂}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Agrees scope ctx → ∀ (p : Core.Place) {r mid ty pl path},
        resolvePlace scope p alloc = .ok (r, mid) → Check.placeTy ctx p = .ok ty →
        viewPlace cells p = .ok pl → pl.index = false → p.resolve .w64 st₁ = some path →
        ∃ fst₁' fst₂', PlaceOk pr scope alloc mid r p st₂ fst₁ fst₂ fst₁' fst₂' path
  | _, _, _, _, _, _, _, ct, agrees, .var idx, _, _, _, _, _, hlow, hty, _, _, hres₁ =>
    resolvePlace_var_sameLeak ct agrees hlow hty hres₁
  | scope, _, _, _, _, _, _, ct, agrees, .field base k, r, _, _, _, _, hlow, hty, hl, hidx, hres₁ => by
    obtain ⟨rb, a₁, hstep⟩ := mBind_ok (by simpa only [resolvePlace] using hlow)
    obtain ⟨tb, htyStep⟩ :=
      exBind_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using hty)
    obtain ⟨bl, hbl, hpl_rest⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
    have hbi : bl.index = false := by
      simp only [pure, Except.pure, Except.ok.injEq] at hpl_rest
      subst hpl_rest
      exact hidx
    have hres₁' := hres₁
    simp only [Core.Place.resolve] at hres₁'
    split at hres₁' <;> simp only [Option.some.injEq, reduceCtorEq] at hres₁'
    rename_i bp hbp₁
    subst hres₁'
    obtain ⟨_, _, pfb⟩ :=
      resolvePlace_sameLeak ct agrees base hstep.1 htyStep.1 (viewPlace_of_placeLabel' hbl) hbi hbp₁
    have hcode : r.code = rb.code := by
      have rest := hstep.2
      cases hty_rb : rb.ty with
      | struct fs _ =>
        cases hloc : rb.loc with
        | mem _ _ =>
          simp only [hty_rb, hloc] at rest
          cases h1 : fs.get? k <;> cases h2 : (fs.fieldOffsets scope.width)[k]? <;>
            simp [h1, h2, M.pure_ok] at rest
          rw [← rest.1]
        | _ => simp [hty_rb, hloc, M.refuse_ok] at rest
      | _ => simp [hty_rb, M.refuse_ok] at rest
    exact finishPlace ct agrees hlow hty hres₁ (by simp [Core.Place.resolve, pfb.resolve₂])
      fun _ _ => by
        rw [hcode]
        exact pfb.sameLeak
  | _, _, _, _, _, _, _, ct, agrees, .deref base, _, _, _, _, _, hlow, hty, hl, _, hres₁ =>
    resolvePlace_deref_sameLeak ct agrees hlow hty hl hres₁
  | _, _, _, _, _, _, _, ct, agrees, .index base idx, _, _, _, _, _, hlow, hty, hl, hidx, hres₁ =>
    resolvePlace_index_sameLeak ct agrees hlow hty hl hidx hres₁ (resolvePlace_sameLeak ct agrees base)

/-! ## Reference-cell preservation for Core writes -/

/-- A Core state transition leaves every reference-typed cell unchanged. -/
public abbrev KeepsRefs (cells : List LabelCheck.Cell) (st st' : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
    st'.cells[idx]? = st.cells[idx]?

/-- Two `KeepsRefs` transitions preserve `RefAgree`. -/
public theorem RefAgree.of_keepsRefs {cells : List LabelCheck.Cell}
    {st₁ st₂ st₁' st₂' : Core.State} (hr : RefAgree cells st₁ st₂)
    (k₁ : KeepsRefs cells st₁ st₁') (k₂ : KeepsRefs cells st₂ st₂') :
    RefAgree cells st₁' st₂' :=
  fun i c hc href => (k₁ i c hc href).trans ((hr i c hc href).trans (k₂ i c hc href).symm)

/-- Popping the top cell preserves `RefAgree` on the remaining cells. -/
public theorem RefAgree.pop {cells : List LabelCheck.Cell} {c₀ : LabelCheck.Cell}
    {st₁ st₂ : Core.State} (hr : RefAgree (c₀ :: cells) st₁ st₂) :
    RefAgree cells st₁.pop st₂.pop := by
  intro idx c hc href
  have h := hr (idx + 1) c (by simpa using hc) href
  simp only [Core.State.pop]
  cases h1 : st₁.cells <;> cases h2 : st₂.cells <;> simp_all

/-- Writing to a non-reference cell target (`LiesIn`) satisfies `KeepsRefs`. -/
public theorem set_keeps_refs {cells : List LabelCheck.Cell} {st st' : Core.State}
    {path : Path} {tree : LabelTree} {v : Val} :
    LabelSound.Holds cells st → LiesIn cells path tree → st.set path v = some st' →
    KeepsRefs cells st st' := by
  intro h lies hs idx c hc href
  obtain ⟨_, _, hrest⟩ := lies
  obtain ⟨label, tref, _⟩ := hrest
  unfold State.set at hs
  split at hs <;> try cases hs
  split at hs <;> cases hs
  refine List.getElem?_set_ne fun heq => ?_
  rw [h.length] at heq
  subst heq
  rw [label] at hc
  cases hc
  simp [href] at tref

/-- Writing back exclusive call arguments satisfies `KeepsRefs`. Proved by induction on the
parameter and argument lists. -/
public theorem writeBack_keeps_refs {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : Core.State}, LabelSound.Holds cells st →
      (∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → ty.isExclusive = true →
        vals[i]? = some v → ∃ path tree, v.target = some path ∧ LiesIn cells path tree) →
      (∀ f ∈ finals, Borrow.NoAlias.refFree f = true) →
      st.writeBack tys vals finals = some st' → KeepsRefs cells st st'
  | [], [], [], _, _, _, _, _, hw => by
    cases hw
    exact fun _idx _c _hc _hr => rfl
  | ty :: tys, v :: vs, finals, st, st', h, hargs, hfree, hw => by
    simp only [State.writeBack] at hw
    have later := fun i t u (ht : tys[i]? = some t) ex hu =>
      hargs (i + 1) t u (by simpa using ht) ex (by simpa using hu)
    split at hw
    · split at hw <;> try cases hw
      split at hw <;> try cases hw
      rename_i final _ _ st_mid hwa
      obtain ⟨path, tree, hpt⟩ := hargs 0 ty v rfl ‹_› rfl
      have hpts := hpt.1
      have hlies := hpt.2
      have h1 : KeepsRefs cells st st_mid := by
        unfold State.writeArg at hwa
        split at hwa
        · cases hpts
          exact set_keeps_refs h hlies hwa
        · cases hpts
          split at hwa <;> try cases hwa
          split at hwa <;> try cases hwa
          exact set_keeps_refs h hlies hwa
        · cases hwa
      have h2 :=
        writeBack_keeps_refs (h.writeArg hpts hlies (hfree final (List.mem_cons_self ..)) hwa).1
          later (fun f hf => hfree f (List.mem_cons_of_mem _ hf)) hw
      exact fun i c hc hr => (h2 i c hc hr).trans (h1 i c hc hr)
    · exact writeBack_keeps_refs h later hfree hw
  | [], [], _ :: _, _, _, _, _, _, hw | [], _ :: _, _, _, _, _, _, _, hw
  | _ :: _, [], _, _, _, _, _, _, hw => by cases hw

end Millipede.LowerCt

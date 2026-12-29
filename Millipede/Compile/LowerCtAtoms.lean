module

public import Millipede.Compile.LowerCtBase

/-!
# Atom, place, and reference-preservation lemmas for constant-time lowering
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

section AtomsAndPlaces
variable {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
  {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
  {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}

public theorem atomOperand_pub_eq {after : Alloc} {a : Atom} {code : Flat.Stmt} {op : Flat.Operand}
    {l : LabelTree} {s : Scalar} {n : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hlow : Lower.atomOperand scope a alloc = .ok ((code, op), after))
    (hl : atomLabel cells a = .ok l) (hnsec : l.isSecret = false)
    (hev₁ : a.eval .w64 st₁.cells = some (.scalar s n)) :
    a.eval .w64 st₂.cells = some (.scalar s n) ∧
    ∃ fst₁' fst₂', Reaches lctx₁.ctx code fst₁ fst₁' ∧ Reaches lctx₂.ctx code fst₂ fst₂' ∧
      SameLeak lctx₁ lctx₂ code fst₁ fst₂ ∧ OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      op.eval fst₁'.frame = BitVec.ofNat 64 (s.word .w64 n) ∧
      op.eval fst₂'.frame = BitVec.ofNat 64 (s.word .w64 n) := by
  have hev₂ : a.eval .w64 st₂.cells = some (.scalar s n) := by rw [← Rel.atom_eq ct.rel hl hnsec, hev₁]
  obtain ⟨f₁, _, e₁, of₁, ev₁⟩ := atomOperand_word ct.inv₁ hlow hev₁
  obtain ⟨f₂, _, e₂, of₂, ev₂⟩ := atomOperand_word ct.inv₂ hlow hev₂
  exact ⟨hev₂, _, _, ⟨f₁, ct.ctx₁ ▸ e₁⟩, ⟨f₂, ct.ctx₂ ▸ e₂⟩,
    (SafeFlatBr.reaches (safe_atomOperand (pub := fun _ => False) ct.inv₁.scopeWidth
      (fun _ => False.elim) hlow) ⟨ct.dataAddrEq, fun _ => False.elim⟩
      ⟨f₁, ct.ctx₁ ▸ e₁⟩ ⟨f₂, ct.ctx₂ ▸ e₂⟩).1, of₁, of₂, ev₁, ev₂⟩

public theorem viewPlace_of_placeLabel' {p : Core.Place} {pl : PlaceLabel}
    (h : placeLabel cells p = .ok pl) : viewPlace cells p = .ok pl := by
  cases p with
  | var idx =>
    simp only [placeLabel] at h; cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at h
    | some c =>
      simp only [hc] at h; split at h <;> simp [LabelCheck.refuse] at h
      subst h; simp [viewPlace, viewLabel, hc]
  | _ => exact h

public theorem arr_len_eq {run : Run .w64} {st : Core.State} {fst : Flat.State 64}
    {path : Path} {h : PathHome} {elem : Ty} {n : Nat}
    (inv : Inv run scope alloc st fst) (hh : homeIn run scope path = some h)
    (hty : h.ty = .arr elem n) : ∃ es, st.get path = some (.agg es) ∧ es.length = n := by
  obtain ⟨_, v, gv, _, enc, _⟩ := inv.pathValue hh
  cases v <;> simp only [hty, Ty.encodeIn, reduceCtorEq] at enc
  exact ⟨_, gv, by split at enc; assumption; cases enc⟩

public theorem slice_place_holds {bp : Path} {c : Lower.Sim.Cell} {ex : Bool} {elem : Ty} {f : Nat}
    {v₁ : Val} (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hsel : bp.sel = []) (hc₁ : cellAt (cellsOf run₁ scope) bp.root = some c)
    (cplace : c.place = .pair f) (cty : c.ty = .slice ex elem) (hg₁ : st₁.get bp = some v₁) :
    ∃ array start len, v₁ = .slice array start len ∧
      st₂.get bp = some (.slice array start len) ∧ fst₁.frame.slots f = fst₂.frame.slots f := by
  rcases bp with ⟨rt, sl⟩; dsimp only at hsel; subst hsel
  have hlt₁ : rt < st₁.cells.length := by simp only [State.get, State.cellAt] at hg₁; split at hg₁ <;> simp_all
  have hst₁ : st₁.cells[st₁.cells.length - 1 - rt]? = some v₁ := by
    rw [← cellAt_eq hlt₁]; cases h : st₁.cellAt rt <;> simp [State.get, Val.get, h] at hg₁; exact hg₁ ▸ rfl
  have hc₁' : (cellsOf run₁ scope)[st₁.cells.length - 1 - rt]? = some c := by
    rw [show st₁.cells.length - 1 - rt = (cellsOf run₁ scope).length - 1 - rt by have := ct.inv₁.cells.1; omega]
    exact (cellAt_index hc₁).2
  have holds₁ := ct.inv₁.cells.2 _ _ _ hc₁' hst₁
  cases v₁ <;> simp only [Lower.Sim.Holds, cplace, cty] at holds₁
  have hlen₁ := ct.rel.holds₁.length; have hlen₂ := ct.rel.holds₂.length
  have hc_at := List.getElem?_eq_getElem (l := cells) (show cells.length - 1 - rt < cells.length by omega)
  have href : cells[cells.length - 1 - rt].ref = true := by
    cases hcr : cells[cells.length - 1 - rt].ref
    · have := (ct.rel.holds₁.cell _ _ _ hc_at (hlen₁ ▸ hst₁)).1 hcr
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at this
    · rfl
  have hst₂ : st₂.cells[st₂.cells.length - 1 - rt]? = some _ :=
    hlen₂ ▸ (ct.refAgree _ _ hc_at href).symm.trans (hlen₁ ▸ hst₁)
  have holds₂ := ct.inv₂.cells.2 _ _ _ (by rw [← ct.cellsOf_eq, hlen₂, ← hlen₁]; exact hc₁') hst₂
  simp only [Lower.Sim.Holds, cplace, cty] at holds₂
  obtain ⟨_, _, hhm₁, _, _, _, _, sf₁, _⟩ := holds₁; obtain ⟨_, _, hhm₂, _, _, _, _, sf₂, _⟩ := holds₂
  rw [ct.homeIn_eq, hhm₂] at hhm₁; obtain rfl := Option.some.inj hhm₁
  exact ⟨_, _, _, rfl, by simp [State.get, cellAt_eq (show rt < st₂.cells.length by omega), hst₂, Val.get],
    sf₁.trans sf₂.symm⟩

public abbrev PlaceOk (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (scope : Lower.Scope) (alloc mid : Alloc) (r : Resolved) (p : Core.Place)
    (st₂ : Core.State) (fst₁ fst₂ : Flat.State 64) (path : Path) : Prop :=
  p.resolve .w64 st₂ = some path ∧ ∃ fst₁' fst₂',
    PlaceFound run₁ scope alloc mid r fst₁ fst₁' path ∧
    PlaceFound run₂ scope alloc mid r fst₂ fst₂' path ∧
    SameLeak lctx₁ lctx₂ r.code fst₁ fst₂ ∧
    (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a)

private theorem finishPlace {ctx : Check.Ctx} {p : Core.Place} {r : Resolved} {mid : Alloc}
    {ty : Ty} {path : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) (agrees : Agrees scope ctx)
    (hlow : resolvePlace scope p alloc = .ok (r, mid)) (hty : Check.placeTy ctx p = .ok ty)
    (hres₁ : p.resolve .w64 st₁ = some path) (hres₂ : p.resolve .w64 st₂ = some path)
    (hsl : ∀ {fst₁' fst₂'}, PlaceFound run₁ scope alloc mid r fst₁ fst₁' path →
      PlaceFound run₂ scope alloc mid r fst₂ fst₂' path → SameLeak lctx₁ lctx₂ r.code fst₁ fst₂) :
    PlaceOk run₁ run₂ lctx₁ lctx₂ scope alloc mid r p st₂ fst₁ fst₂ path := by
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨_, ⟨fst₁', pf₁⟩, _⟩ := resolvePlace_found ct.inv₁ agrees p ⟨hlow, hty, hsw ▸ hres₁⟩
  obtain ⟨_, ⟨fst₂', pf₂⟩, _⟩ := resolvePlace_found ct.inv₂ agrees p ⟨hlow, hty, hsw ▸ hres₂⟩
  refine ⟨hres₂, fst₁', fst₂', pf₁, pf₂, hsl pf₁ pf₂, fun a o hloc => ?_⟩
  obtain ⟨_, hh₁, _, _, hw₁, _⟩ := hloc ▸ pf₁.at_; obtain ⟨_, hh₂, _, _, hw₂, _⟩ := hloc ▸ pf₂.at_
  rw [ct.homeIn_eq, hh₂] at hh₁; obtain rfl := Option.some.inj hh₁
  simpa [BitVec.add_sub_cancel] using congrArg (· - BitVec.ofNat Width.w64.bits o) (hw₁.trans hw₂.symm)

private theorem resolvePlace_index_sameLeak {ctx : Check.Ctx} {mid : Alloc}
    {base : Core.Place} {idx : Atom} {r : Resolved} {ty : Ty} {pl : PlaceLabel} {path : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) (agrees : Agrees scope ctx)
    (hlow : resolvePlace scope (.index base idx) alloc = .ok (r, mid))
    (hty : Check.placeTy ctx (.index base idx) = .ok ty)
    (hl : viewPlace cells (.index base idx) = .ok pl) (hidx : pl.index = false)
    (hres₁ : (Core.Place.index base idx).resolve .w64 st₁ = some path)
    (ih : ∀ {rb : Resolved} {a₁ : Alloc} {tb : Ty} {bl : PlaceLabel} {bp : Path},
      resolvePlace scope base alloc = .ok (rb, a₁) → Check.placeTy ctx base = .ok tb →
      viewPlace cells base = .ok bl → bl.index = false → base.resolve .w64 st₁ = some bp →
      PlaceOk run₁ run₂ lctx₁ lctx₂ scope alloc a₁ rb base st₂ fst₁ fst₂ bp) :
    PlaceOk run₁ run₂ lctx₁ lctx₂ scope alloc mid r (.index base idx) st₂ fst₁ fst₂ path := by
  obtain ⟨rb, a₁, baseOk, ⟨icode, iop⟩, a₂, idxOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hlow
  obtain ⟨_, _, tb, htb, _⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using hty
  obtain ⟨bl, li, _, hbl, hli, _, _, hbi⟩ := placeLabel_index (by simpa [viewPlace] using hl)
  obtain ⟨hbi', hii'⟩ := Bool.or_eq_false_iff.1 (hbi.symm.trans hidx)
  have hres₁_sp := hres₁; simp only [Core.Place.resolve] at hres₁_sp
  split at hres₁_sp; case h_2 => simp at hres₁_sp
  rename_i bp iv hbp₁ hiv₁
  obtain ⟨hbp₂, _, _, pf₁_b, pf₂_b, hsl_b, hmem_b⟩ := ih baseOk htb hbl hbi' hbp₁
  have hsw := ct.inv₁.scopeWidth; have hg₁ := grows_resolvePlace _ _ _ _ _ baseOk
  have ct₁ := ct.ofFresh hg₁ pf₁_b.fresh pf₂_b.fresh
  obtain ⟨_, fst₁_i, fst₂_i, r₁_i, r₂_i, hsl_i, of₁_i, of₂_i, iop₁, iop₂⟩ :=
    atomOperand_pub_eq ct₁ idxOk hli hii' (Atom.evalScalar_eval hiv₁)
  have hiv₂ : idx.evalScalar .w64 st₂.cells .usize = some iv := by
    rw [← Rel.atom_scalar (width := .w64) ct.rel hli hii']; exact hiv₁
  have seqIdx : ∀ {a₃ : Alloc} {acode : Flat.Stmt} {baseSlot sz t : Nat} {fst₁' fst₂' : Flat.State 64},
      Reaches run₁.flat (rb.code.seq (icode.seq acode)) fst₁ fst₁' →
      Reaches run₂.flat (rb.code.seq (icode.seq acode)) fst₂ fst₂' →
      fst₁_i.frame.slots baseSlot = fst₂_i.frame.slots baseSlot →
      Lower.indexAddr (.slot baseSlot) iop sz a₂ = .ok ((acode, t), a₃) →
      SameLeak lctx₁ lctx₂ (rb.code.seq (icode.seq acode)) fst₁ fst₂ :=
    fun {_ _ baseSlot _ _ _ _} r₁ r₂ heq addrOk =>
      SameLeak.seq_tail (ct.ctx₁ ▸ pf₁_b.reach) (ct.ctx₂ ▸ pf₂_b.reach) (ct.ctx₁ ▸ r₁) (ct.ctx₂ ▸ r₂) hsl_b
        fun r₁' r₂' => SameLeak.seq_tail r₁_i r₂_i r₁' r₂' hsl_i fun ra₁ ra₂ =>
          let hda := of₁_i.dataAddr.trans (ct₁.dataAddrEq.trans of₂_i.dataAddr.symm)
          let hsf := (safe_indexAddr (pub := (SlotSet.ofSlot baseSlot).or (.ofOp iop))
            (by simp) (by cases iop <;> simp) addrOk).1
          (hsf.reaches ((FrameAgree.ofSlot hda heq).or (FrameAgree.ofOp hda (iop₁.trans iop₂.symm))) ra₁ ra₂).1
  cases hty_rb : rb.ty with
  | arr elem n =>
    cases hloc : rb.loc <;> try (simp [hty_rb, hloc, M.refuse_ok] at rest; done)
    rename_i a o
    obtain ⟨_, hh₁, hty₁, _⟩ := hloc ▸ pf₁_b.at_; obtain ⟨_, hh₂, hty₂, _⟩ := hloc ▸ pf₂_b.at_
    obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ (hty₁.trans hty_rb)
    obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ (hty₂.trans hty_rb)
    refine finishPlace ct agrees hlow hty hres₁
      (by simpa only [Core.Place.resolve, hbp₁, hiv₁, hbp₂, hiv₂, gv₁, gv₂, hl₁, hl₂] using hres₁)
      fun pf₁ pf₂ => ?_
    simp only [hty_rb, hloc, hsw] at rest; split at rest
    · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest; exact hsl_b
    · obtain ⟨⟨_, _⟩, _, addrOk, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
      have ha_lt : a < a₁.nextSlot := (pf₁_b.below a (by simp [hloc, locSlots])).1
      exact seqIdx pf₁.reach pf₂.reach
        (by rw [of₁_i.slots a ha_lt, of₂_i.slots a ha_lt]; exact hmem_b a o hloc) addrOk
  | slice ex elem =>
    cases hloc : rb.loc <;> try (simp [hty_rb, hloc, M.refuse_ok] at rest; done)
    rename_i f; obtain ⟨hsel, c, hc₁, cplace, cty⟩ := hloc ▸ pf₁_b.at_
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    cases hg₁' : st₁.get bp with | none => simp [Core.Place.resolve, hbp₁, hiv₁, hg₁'] at hres₁ | some v₁ =>
    obtain ⟨_, _, _, rfl, hg₂_s, hsf_eq⟩ := slice_place_holds ct hsel hc₁ cplace.symm (cty.trans hty_rb) hg₁'
    refine finishPlace ct agrees hlow hty hres₁
      (by simpa only [Core.Place.resolve, hbp₁, hiv₁, hbp₂, hiv₂, hg₁', hg₂_s] using hres₁)
      fun pf₁ pf₂ => ?_
    obtain ⟨⟨_, _⟩, _, addrOk, rfl, rfl⟩ := by simpa only [hty_rb, hloc, hsw, M.bind_ok, M.pure_ok] using rest
    have hf_lt : f < alloc.nextSlot := (ct.inv₁.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2, by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
    exact seqIdx pf₁.reach pf₂.reach
      (by rw [of₁_i.slots f (Nat.lt_of_lt_of_le hf_lt hg₁.slots),
        of₂_i.slots f (Nat.lt_of_lt_of_le hf_lt hg₁.slots),
        pf₁_b.fresh.slots f hf_lt, pf₂_b.fresh.slots f hf_lt, hsf_eq]) addrOk
  | _ => cases rb.loc <;> simp [hty_rb, M.refuse_ok] at rest

public theorem resolvePlace_sameLeak {ctx : Check.Ctx}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {r : Resolved} {mid : Alloc} {ty : Ty} {pl : PlaceLabel} {path : Path},
      resolvePlace scope p alloc = .ok (r, mid) → Check.placeTy ctx p = .ok ty →
      viewPlace cells p = .ok pl → pl.index = false → p.resolve .w64 st₁ = some path →
      PlaceOk run₁ run₂ lctx₁ lctx₂ scope alloc mid r p st₂ fst₁ fst₂ path
  | .var idx, r, _, _, _, _, hlow, hty, _, _, hres₁ =>
    finishPlace ct agrees hlow hty hres₁
      (by simpa only [Core.Place.resolve, ct.rel.holds₁.length, ct.rel.holds₂.length] using hres₁)
      fun pf₁ pf₂ => by
        have hsf : SafeFlat (fun _ => False) r.code (fun _ => False) := by
          simp only [resolvePlace] at hlow; cases hv : scope.vars[idx]? with
          | none => simp [hv, M.refuse_ok] at hlow
          | some v => simp only [hv] at hlow; cases hh : v.home with
            | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hlow); exact .skip
            | slot _ =>
              cases htv : v.ty <;>
                (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [hh, htv] using hlow); exact .skip)
            | frame _ =>
              obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
                simpa only [hh, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
              exact SafeFlatBr.frameAddr.drop_add
        exact (hsf.reaches ⟨ct.dataAddrEq, fun _ => False.elim⟩ (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach)).1
  | .field base k, r, _, _, _, _, hlow, hty, hl, hidx, hres₁ => by
    obtain ⟨rb, _, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hlow
    obtain ⟨tb, htb, _⟩ := by simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using hty
    obtain ⟨bl, hbl, hpl_rest⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
    have hbi : bl.index = false := by
      simp only [pure, Except.pure, Except.ok.injEq] at hpl_rest; subst hpl_rest; exact hidx
    have hres₁' := hres₁; simp only [Core.Place.resolve] at hres₁'
    split at hres₁' <;> simp only [Option.some.injEq, reduceCtorEq] at hres₁'
    rename_i bp hbp₁; subst hres₁'
    obtain ⟨hbp₂, _, _, _, _, hsl, _⟩ :=
      resolvePlace_sameLeak ct agrees base baseOk htb (viewPlace_of_placeLabel' hbl) hbi hbp₁
    have hcode : r.code = rb.code := by
      cases hty_rb : rb.ty <;> try (simp [hty_rb] at rest; done)
      cases hloc : rb.loc <;> try (simp [hty_rb, hloc] at rest; done)
      rename_i fs _ _ _; simp only [hty_rb, hloc] at rest
      cases h1 : fs.get? k <;> cases h2 : (fs.fieldOffsets scope.width)[k]? <;> simp [h1, h2, M.pure_ok] at rest
      exact rest.1.symm ▸ rfl
    exact finishPlace ct agrees hlow hty hres₁ (by simp [Core.Place.resolve, hbp₂]) fun _ _ => hcode ▸ hsl
  | .deref base, r, _, _, _, path, hlow, hty, hl, _, hres₁ => by
    cases base with
    | field _ _ | index _ _ | deref _ => simp [viewPlace, placeLabel, LabelCheck.refuse] at hl
    | var idx =>
      obtain ⟨_, href_ok, _⟩ := bind_eq_ok (by simpa only [viewPlace, placeLabel] using hl)
      simp only [refLabel] at href_ok; cases hc : cells[idx]? with
      | none => simp [hc, LabelCheck.refuse] at href_ok
      | some c =>
        simp only [hc] at href_ok
        split at href_ok <;> simp only [LabelCheck.refuse, Except.ok.injEq, reduceCtorEq] at href_ok
        rename_i href; have hlt := (List.getElem?_eq_some_iff.1 hc).1
        have hlt₁ : idx < st₁.cells.length := ct.rel.holds₁.length ▸ hlt
        have hlt₂ : idx < st₂.cells.length := ct.rel.holds₂.length ▸ hlt
        have hres₂ : (Core.Place.deref (.var idx)).resolve .w64 st₂ = some path := by
          simpa only [Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
            ct.refAgree idx c hc href] using hres₁
        obtain ⟨rb, _, baseOk, rest⟩ := by have := hlow; simp only [resolvePlace] at this; exact M.bind_ok.1 this
        obtain ⟨tb, htb, _⟩ := by have := hty; simp only [Check.placeTy] at this; exact except_bind_ok.1 this
        obtain ⟨_, _, _, pf₁_b, pf₂_b, hsl_b, hmem_b⟩ :=
          resolvePlace_sameLeak ct agrees (.var idx) baseOk htb (pl := ⟨c.label, false, some (idx, [])⟩)
            (by simp [viewPlace, viewLabel, hc]) rfl (path := ⟨st₁.cells.length - 1 - idx, []⟩)
            (by simp [Core.Place.resolve, hlt₁])
        refine finishPlace ct agrees hlow hty hres₁ hres₂ fun pf₁ pf₂ => ?_
        cases hty_rb : rb.ty <;> try (simp [hty_rb, M.refuse_ok] at rest; done)
        cases hloc : rb.loc with
        | none | pair _ => simp [hty_rb, hloc, M.refuse_ok] at rest
        | slot _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [hty_rb, hloc] using rest); exact hsl_b
        | mem a o =>
          obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
            simpa only [hty_rb, hloc, M.bind_ok, freshSlot_ok, M.pure_ok] using rest
          exact SameLeak.seq_tail (ct.ctx₁ ▸ pf₁_b.reach) (ct.ctx₂ ▸ pf₂_b.reach)
            (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach) hsl_b fun rl₁ rl₂ =>
              (SafeFlatBr.reaches (SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp))
                (FrameAgree.ofSlot (pf₁_b.fresh.dataAddr.trans (ct.dataAddrEq.trans pf₂_b.fresh.dataAddr.symm))
                  (hmem_b a o hloc)) rl₁ rl₂).1
  | .index base idx, _, _, _, _, _, hlow, hty, hl, hidx, hres₁ =>
    resolvePlace_index_sameLeak ct agrees hlow hty hl hidx hres₁ (resolvePlace_sameLeak ct agrees base)
end AtomsAndPlaces

/-! ## Reference-cell preservation for Core writes -/

public abbrev KeepsRefs (cells : List LabelCheck.Cell) (st st' : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
    st'.cells[idx]? = st.cells[idx]?

public theorem RefAgree.of_keepsRefs {cells : List LabelCheck.Cell} {st₁ st₂ st₁' st₂' : Core.State}
    (hr : RefAgree cells st₁ st₂) (k₁ : KeepsRefs cells st₁ st₁') (k₂ : KeepsRefs cells st₂ st₂') :
    RefAgree cells st₁' st₂' := fun i c hc href =>
  (k₁ i c hc href).trans ((hr i c hc href).trans (k₂ i c hc href).symm)

public theorem RefAgree.pop {cells : List LabelCheck.Cell} {c₀ : LabelCheck.Cell}
    {st₁ st₂ : Core.State} (hr : RefAgree (c₀ :: cells) st₁ st₂) :
    RefAgree cells st₁.pop st₂.pop := fun idx c hc href => by
  have := hr (idx + 1) c (by simpa using hc) href; simp only [Core.State.pop]
  cases h1 : st₁.cells <;> cases h2 : st₂.cells <;> simp_all

public theorem set_keeps_refs {cells : List LabelCheck.Cell} {st st' : Core.State}
    {path : Path} {tree : LabelTree} {v : Val} (h : LabelSound.Holds cells st)
    (lies : LiesIn cells path tree) (hs : st.set path v = some st') : KeepsRefs cells st st' :=
  fun idx c hc href => by
    obtain ⟨_, _, label, tref, _⟩ := lies
    unfold State.set at hs; split at hs <;> try cases hs
    split at hs <;> cases hs
    exact List.getElem?_set_ne fun heq => by
      rw [h.length] at heq; subst heq; rw [label] at hc; cases hc; simp [href] at tref

public theorem writeBack_keeps_refs {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : Core.State}, LabelSound.Holds cells st →
      (∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → ty.isExclusive = true →
        vals[i]? = some v → ∃ path tree, v.target = some path ∧ LiesIn cells path tree) →
      (∀ f ∈ finals, Borrow.NoAlias.refFree f = true) →
      st.writeBack tys vals finals = some st' → KeepsRefs cells st st'
  | [], [], [], _, _, _, _, _, hw => by cases hw; exact fun _ _ _ _ => rfl
  | ty :: tys, v :: vs, finals, st, st', h, hargs, hfree, hw => by
    simp only [State.writeBack] at hw
    have later := fun i t u (ht : tys[i]? = some t) ex hu =>
      hargs (i + 1) t u (by simpa using ht) ex (by simpa using hu)
    split at hw
    · (split at hw <;> try cases hw); (split at hw <;> try cases hw)
      rename_i final _ _ st_mid hwa
      obtain ⟨path, tree, hpts, hlies⟩ := hargs 0 ty v rfl ‹_› rfl
      have h1 : KeepsRefs cells st st_mid := by
        unfold State.writeArg at hwa; split at hwa
        · cases hpts; exact set_keeps_refs h hlies hwa
        · cases hpts; (split at hwa <;> try cases hwa); (split at hwa <;> try cases hwa)
          exact set_keeps_refs h hlies hwa
        · cases hwa
      have h2 := writeBack_keeps_refs (h.writeArg hpts hlies (hfree final (List.mem_cons_self ..)) hwa).1
        later (fun f hf => hfree f (List.mem_cons_of_mem _ hf)) hw
      exact fun i c hc hr => (h2 i c hc hr).trans (h1 i c hc hr)
    · exact writeBack_keeps_refs h later hfree hw
  | [], [], _ :: _, _, _, _, _, _, hw | [], _ :: _, _, _, _, _, _, _, hw
  | _ :: _, [], _, _, _, _, _, _, hw => by cases hw

end Millipede.LowerCt

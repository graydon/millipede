module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Reads keep the invariant

A read of a place gives the value at the place's path, which has the shape of the place's type
by `resolve_placeAt`. When the type holds no reference the value holds none, and pushing it
keeps the invariant. The only places whose types hold references are variables and the two
fields of a pair of exclusive references, `place_ref_cases`: a read of a variable is a copy of
it, as an atom is, and a read of a field of a pair copies one of the pair's references, which
`slot_push` proves keeps the invariant. `read_keeps` puts the cases together.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The places whose types hold references -/

/-- Every variable's type is one a place may have, by the shape of its cell. -/
theorem Ghost.Inv.varTyOk {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {idx : Nat} {var : Check.Var} (hvar : g.ctx.vars[idx]? = some var) : TyOk var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hcell := cellAt_var h.len hidx
  cases hv : st.cells[idx]? with
  | none => have := List.getElem?_eq_none_iff.mp hv; rw [h.len] at this; omega
  | some v =>
    rw [hv] at hcell
    exact ⟨v, h.shapes _ _ v (Ghost.varTy_level hvar) hcell⟩

/-- A place's type is one a place may have, and when it holds a reference the place is a
variable or a field of a variable that holds a pair of exclusive references. -/
theorem place_ref_cases {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    ∀ {p : Place} {t : Ty}, Check.placeTy g.ctx p = .ok t → TyOk t ∧
      (Lower.Ty.holdsRef t = true → (∃ idx, p = .var idx) ∨
        ∃ idx k var a b, p = .field (.var idx) k ∧ g.ctx.vars[idx]? = some var ∧
          var.ty = .struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false)
  | .var idx, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at ht
    cases hvar : g.ctx.vars[idx]? with
    | none => simp [hvar, bind, Except.bind] at ht
    | some var =>
      simp only [hvar, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
      subst ht
      exact ⟨h.varTyOk hvar, fun _ => .inl ⟨idx, rfl⟩⟩
  | .field base k, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i fs l
      split at ht
      · rename_i t' hk
        rw [pure_eq_ok ht]
        rcases ih.1.struct with ⟨a, b, hpair, ha, hb⟩ | hfree
        · obtain ⟨rfl, rfl⟩ := refPair_eq hpair
          refine ⟨?_, fun _ => .inr ?_⟩
          · rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, ha]⟩
            · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, hb]⟩
          · -- the pair is a variable, since a field of a pair is a reference
            rcases ih.2 (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) with
              ⟨idx, rfl⟩ | ⟨idx, j, var, a', b', rfl, hvar, hty⟩
            · simp only [Check.placeWritable.placeTy, Check.Ctx.var] at htb
              cases hvar : g.ctx.vars[idx]? with
              | none => simp [hvar, bind, Except.bind] at htb
              | some var =>
                simp only [hvar, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at htb
                exact ⟨idx, k, var, a, b, rfl, hvar, htb⟩
            · exfalso
              simp only [Check.placeWritable.placeTy, Check.Ctx.var, hvar, bind,
                Except.bind, pure, Except.pure, hty] at htb
              split at htb
              · rename_i t'' hk'
                rcases pair_get hk' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at htb
              · simp [throw, throwThe, MonadExceptOf.throw] at htb
        · have ht' := holdsRef_fieldTy hfree hk
          exact ⟨⟨.unit, shapeOk_of_refFree ht' rfl⟩, fun hr => by rw [ht'] at hr; cases hr⟩
      · exact absurd ht throw_ne_ok
    · exact absurd ht throw_ne_ok
  | .index base a, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    have ht := expectAtom_bind ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i elem n
      rw [pure_eq_ok ht]
      have he : Lower.Ty.holdsRef elem = false := by simpa [Lower.Ty.holdsRef] using ih.1.arr
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · rename_i ex elem
      rw [pure_eq_ok ht]
      have he := ih.1.slice
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · exact absurd ht throw_ne_ok
  | .deref base, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i ex target
      rw [pure_eq_ok ht]
      have he := ih.1.ref
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · exact absurd ht throw_ne_ok

/-! ## What the checker gives for a read -/

/-- A read the borrow checker accepts: the place's type, the access it makes, which is exclusive
when the type holds an exclusive reference, and the places the value points at. -/
theorem readChecked_ok {c : Check.Ctx} {loans : List Loan} {live : List Nat} {p : Place}
    {t : List Target} (h : readChecked c loans live p = .ok t) :
    ∃ ty, Check.placeTy c p = .ok ty ∧
      access c loans live (holdsExclusive ty) p = .ok () ∧
      t = if Lower.Ty.holdsRef ty then
        (if holdsExclusive ty then [⟨(rootPath c p).1, (rootPath c p).2, true⟩] else []) ++
          heldBy loans (rootPath c p).1
      else [] := by
  unfold readChecked at h
  obtain ⟨ty, hty, h⟩ := bind_eq_ok h
  obtain ⟨u, hacc, h⟩ := bind_eq_ok h
  cases u
  refine ⟨ty, hty, ?_, ?_⟩
  · unfold accessPlace at hacc
    obtain ⟨u, hacc, _⟩ := bind_eq_ok hacc
    cases u
    exact hacc
  · unfold readTargets at h
    rw [hty] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i hr
      cases h
      simp at hr
      simp [hr]
    · rename_i hr
      cases h
      simp at hr
      simp [hr]

/-- An access that the checker accepts conflicts with no live loan of another holder on its
root at an overlapping place, unless both are shared. -/
theorem access_refuses {c : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {p : Place} (h : access c loans live write p = .ok ()) {l : Loan} (hl : l ∈ loans)
    (hlive : l.holder ∈ live) (hne : l.holder ≠ (rootPath c p).1)
    (hroot : l.target.root = (rootPath c p).1) (hov : overlap l.target.path (rootPath c p).2 = true) :
    l.target.exclusive = false ∧ write = false := by
  have := access_ok h l hl
  simp [hlive, hne, hroot, hov] at this
  exact this

/-- Steps that select a slot of a variable's cell overlap the steps to the slot. -/
theorem overlap_of_afterSlot :
    ∀ {sel : List Nat} {steps tail : List Step}, afterSlot sel steps = some tail →
      overlap steps (sel.map .field) = true
  | [], steps, _, _ => overlap_nil_right steps
  | _ :: _, [], _, _ => by simp [overlap]
  | k :: sel, .field j :: steps, tail, h => by
    simp only [afterSlot] at h
    split at h
    · rename_i hkj
      simp only [beq_iff_eq] at hkj
      subst hkj
      simp [overlap, overlap_of_afterSlot h]
    · cases h
  | _ :: _, .index _ :: _, _, h | _ :: _, .deref :: _, _, h => by simp [afterSlot] at h

/-! ## A read of a field of a pair -/

/-- What a read of one reference of a pair of exclusive references needs, given the checker's
state and the store at the read. This is proof-only evidence. -/
structure SlotRead (g : Ghost) (st : State) (lvl k : Nat) (targets : List Target) : Prop where
  /-- the invariant, with the pair live -/
  inv : g.Inv (g.liveAfter ++ [lvl]) st
  /-- the pair's type -/
  pair : ∃ a b, g.varTy lvl = some (.struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false)
  /-- the read field is one of the two -/
  slot : k = 0 ∨ k = 1
  /-- the copy points where the pair's loans point and at the pair's field exclusively -/
  targets : targets = ⟨lvl, [.field k], true⟩ :: heldBy g.loans lvl
  /-- no live loan of another holder on the field -/
  access : ∀ l ∈ g.loans, l.holder ∈ g.liveAfter → l.holder ≠ lvl → l.target.root = lvl →
    overlap l.target.path [.field k] = false

/-- Pushing a copy of one reference of a pair keeps the invariant: the copy is covered by the
pair's loans, linked to the pair by its own loan on the field, and linked to every other holder
as the pair is, and the checker's exclusive access to the field refuses a loan on it. -/
theorem SlotRead.push {g : Ghost} {st : State} {lvl k : Nat} {targets : List Target}
    (h : SlotRead g st lvl k targets) {cell : Val} (hcell : st.cellAt (g.base + lvl) = some cell)
    {ty : Ty} (hty : Lower.Ty.holdsRef ty = false) {target : Path}
    (hget : cell.get [k] = some (.ref target)) :
    (g.value (.ref true ty) targets).Inv (g.liveAfter ++ [g.ctx.vars.length])
      (st.push (.ref target)) := by
  show (g.pushed ⟨.ref true ty, .local, targets, .ref target⟩).Inv _ _
  have hinv := h.inv
  have hlen := hinv.len
  obtain ⟨a, b, hpairTy⟩ := h.pair
  have hlvl : lvl < g.ctx.vars.length := Ghost.varTy_lt hpairTy
  have hcellMem : cell ∈ st.cells := by
    unfold State.cellAt at hcell
    split at hcell
    · exact List.mem_of_getElem? hcell
    · cases hcell
  -- the pair's slot that holds the copied reference
  let xs : Held := ⟨[k], ⟨target, none⟩⟩
  have hxs : xs ∈ held cell := by
    obtain ⟨_, _, p0, q0, rfl⟩ := shapeOk_pair (hinv.shapes lvl _ cell hpairTy hcell)
    rcases h.slot with rfl | rfl <;> simp [Val.get] at hget <;> subst hget <;>
      simp [xs, held, heldElems]
  have hexs : g.exclusiveAt lvl xs = true := by
    rcases h.slot with hk | hk <;> simp [Ghost.exclusiveAt, hpairTy, slotExclusive, fieldExclusive, xs, hk]
  have hown : ∀ l ∈ g.loans, l.holder = lvl →
      ⟨g.ctx.vars.length, l.target⟩ ∈ (g.pushed ⟨.ref true ty, .local, targets, .ref target⟩).loans := by
    intro l hl hh
    simp only [Ghost.pushed, List.mem_append, List.mem_map, h.targets]
    exact .inl ⟨l.target, List.mem_cons_of_mem _ (hh ▸ mem_heldBy hl), rfl⟩
  have hexv : ∀ x : Held, x.sel = [] →
      (g.pushed ⟨.ref true ty, .local, targets, .ref target⟩).exclusiveAt g.ctx.vars.length x =
        true := by
    intro x hx
    have h1 := Ghost.varTy_pushed_top g ⟨.ref true ty, .local, targets, .ref target⟩
    unfold Ghost.exclusiveAt
    rw [h1]
    show slotExclusive (.ref true ty) x.sel = true
    rw [hx]
    rfl
  have hdown : pointsBelow st.cells.length (.ref target) = true := by
    have hd := hinv.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
    have := hd (g.base + lvl) (by omega)
    rw [hcell] at this
    have := held_root_lt cell this xs hxs
    simp only [xs] at this
    simp only [pointsBelow, decide_eq_true_eq]
    omega
  refine Ghost.Inv.push (p := ⟨.ref true ty, .local, targets, .ref target⟩)
    { old := hinv
      liveSub := fun x hx hlt => ?_
      down := hdown
      apart := by simp [held, heldApart]
      pointsAt := fun x hx => ?_
      shape := by simp [shapeOk, hty]
      scope := fun t ht => ?_
      covered := fun x hx => ?_
      pairs := fun x hx b hb => ?_ }
  · simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    · omega
  · simp only [held, List.mem_singleton] at hx
    subst hx
    exact (hinv.cells cell hcellMem).2 xs hxs
  · rw [h.targets] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_of_lt hlvl
    · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (Nat.le_of_lt hlvl)
  · -- the copy is covered by the loans that cover the pair's field
    simp only [held, List.mem_singleton] at hx
    subst hx
    have hcov := hinv.covered _ (mem_heldAt hlvl hcell hxs)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hcov ⊢
    rw [hexv _ rfl]
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩
    · exact .inl h1
    · rw [hexs] at hex
      exact .inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, by simpa using hex⟩⟩
  · -- the copy conflicts with no live reference without a loan
    simp only [held, List.mem_singleton] at hx
    subst hx
    obtain ⟨h', y⟩ := b
    have hlt' := mem_heldAt_lt hb
    simp only at hlt'
    have hexy := Ghost.exclusiveAt_pushed g ⟨.ref true ty, .local, targets, .ref target⟩ hlt' y
    by_cases hm : h' ∈ g.liveAfter
    case neg =>
      simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
    by_cases hsame : h' = lvl
    · -- the pair itself: the copy's own loan on the field links them
      subst hsame
      have hy := held_of_mem_heldAt hb hcell
      cases hov : (⟨[], ⟨target, none⟩⟩ : Held).span.overlaps y.span
      · simp [Ghost.pairOk, hov]
      · have hxy := heldApart_eq (hinv.cells cell hcellMem).1 hxs hy hov
        subst hxy
        have hmem : (⟨g.ctx.vars.length, ⟨h', [.field k], true⟩⟩ : Loan) ∈
            (g.pushed ⟨.ref true ty, .local, targets, .ref target⟩).loans := by
          simp [Ghost.pushed, h.targets]
        have hreach : reachesVia xs [.field k] target = true := by
          simp [reachesVia, xs, afterSlot, List.isPrefixOf_iff_prefix]
        have hl : (g.pushed ⟨.ref true ty, .local, targets, .ref target⟩).linked
            g.ctx.vars.length h' ⟨[], ⟨target, none⟩⟩ xs = true := by
          simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨_, hmem, ⟨⟨⟨⟨rfl, rfl⟩, hreach⟩, by simp⟩, by simp⟩⟩
        simp [Ghost.pairOk, hl]
    · have hold := hinv.pairs _ (mem_heldAt hlvl hcell hxs) _ hb
      simp only [Ghost.pairOk, Bool.or_eq_true] at hold ⊢
      rw [hexv _ rfl, hexy]
      rw [hexs] at hold
      rcases hold with (h0 | hl) | hl
      · -- no conflict before, none now
        left; left
        simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame, xs] using h0
      · -- the pair's link to the other holder is copied
        left; right
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl ⊢
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hroot⟩, hreach⟩, hex1⟩, hex2⟩⟩ := hl
        refine ⟨_, hown l hl hh, ⟨⟨⟨⟨rfl, hroot⟩, hreach⟩, ?_⟩, ?_⟩⟩
        · rw [hexv _ rfl]; rw [hexs] at hex1; simpa using hex1
        · rw [hexy]; exact hex2
      · -- a live loan on the field is refused by the checker's exclusive access
        exfalso
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hroot⟩, hreach⟩, _⟩, _⟩⟩ := hl
        have hslot : afterSlot [k] l.target.path ≠ none := by
          intro hn
          simp [reachesVia, xs, hn] at hreach
        obtain ⟨tail, htail⟩ := Option.ne_none_iff_exists'.mp hslot
        have := h.access l hl (by rw [hh]; exact hm) (by rw [hh]; exact hsame) hroot
        have h2 := overlap_of_afterSlot htail
        simp only [List.map_cons, List.map_nil] at h2
        rw [h2] at this
        cases this

/-! ## Reads -/

/-- A read of a place keeps the invariant. -/
theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ty, hpt, hacc, htargets⟩ := readChecked_ok hb
  have hpt' : Check.placeTy g.ctx p = .ok ty := by
    rw [← placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl p]; exact hpt
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt', bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout
  split at hout
  · rename_i path hres
    simp only [Option.map_eq_some_iff] at hout
    obtain ⟨v, hget, rfl⟩ := hout
    have hinv := hgood.inv.tick
    have hplace := resolve_placeAt hgood.inv hpt' hres
    refine post_normal.mpr ⟨ty, targets, htyR, hb, ?_⟩
    cases hr : Lower.Ty.holdsRef ty
    · -- a value of a type without references
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
      subst htargets
      have hv := refFree_of_shapeOk hr (hplace.shape v hget)
      have := hinv.pushRefFree hv hr .local (g.liveAfter ++ [g.ctx.vars.length]) (by
        intro x hx hlt
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · omega)
      exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
    · rcases (place_ref_cases hgood.inv hpt').2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, hvar, hvty⟩
      · -- a read of a variable is a copy of it
        have hsame : usedLevels g.ctx (.read (.var idx)) = usedLevels g.ctx (.atom (.var idx)) := by
          simp [usedLevels, placeLevels, atomLevels]
        have hbA : borrowExp g.borrowCtx g.loans g.liveAfter (.atom (.var idx)) =
            borrowExp g.borrowCtx g.loans g.liveAfter (.read (.var idx)) := by
          simp [borrowExp, usedLevels, placeLevels, atomLevels]
        have htyA : Check.typeOf g.ctx (.atom (.var idx)) = Check.typeOf g.ctx (.read (.var idx)) := by
          simp [Check.typeOf, Check.atomTy, Check.placeTy, Check.placeWritable.placeTy]
        have hgoodA : CVisit.good ⟨⟨.atom (.var idx), st⟩, g⟩ = true := by
          refine good_iff.mpr ⟨by rw [← hsame]; exact hgood.inv, ?_, ?_⟩
          · rw [htyA]; exact hgood.typed
          · rw [hbA]; exact hgood.borrowed
        have hevA : (Exp.atom (.var idx)).eval ctx st = some ⟨.normal v, st.tick⟩ := by
          simp only [Place.resolve] at hres
          split at hres
          · rename_i hlt
            cases hres
            have hv : st.cells[idx]? = some v := by
              rw [State.get_eq] at hget
              have hc : st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
                unfold State.cellAt
                rw [ite_eq_left (by omega)]
                congr 1
                omega
              rw [hc] at hget
              cases hw : st.cells[idx]? with
              | none => simp [hw] at hget
              | some w =>
                simp only [hw, Option.bind_some, Val.get, Option.some.injEq] at hget
                rw [hget]
            simp [Exp.eval, Atom.eval, hv, Outcome.value]
          · cases hres
        have := (var_keeps ctx idx g st (fun s hs => by simp [Exp.callees] at hs) hgoodA).2 _ hevA
        rw [post_congr _ htyA hbA] at this
        obtain ⟨ty', tgs', h1, h2, h3⟩ := post_normal.mp this
        rw [htyR] at h1
        cases h1
        rw [hb] at h2
        cases h2
        exact h3
      · -- a read of a field of a pair copies one of its references
        have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
        have hk : (TyList.cons (.ref true a) (.cons (.ref true b) .nil)).get? k = some ty := by
          have h := hpt'
          simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar, hvty, bind,
            Except.bind, pure, Except.pure] at h
          split at h
          · rename_i t' ht'; cases h; exact ht'
          · exact absurd h throw_ne_ok
        have hslot := pair_get hk
        obtain ⟨tyT, hyT, hyFree⟩ : ∃ tyT, ty = .ref true tyT ∧ Lower.Ty.holdsRef tyT = false := by
          rcases hslot with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨a, rfl, (TyOk.of_shapeOk (hplace.shape v hget)).ref⟩
          · exact ⟨b, rfl, (TyOk.of_shapeOk (hplace.shape v hget)).ref⟩
        subst hyT
        obtain ⟨_, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
        -- the field's path in the pair's cell
        have hlen : st.cells.length = g.base + g.ctx.vars.length := hinv.len
        have hres' : path = ⟨st.cells.length - 1 - idx, [k]⟩ := by
          simp only [Place.resolve] at hres
          split at hres
          · rename_i bp hbp
            split at hbp
            · cases hbp; cases hres; rfl
            · cases hbp
          · cases hres
        subst hres'
        have hcell : st.tick.cellAt (g.base + level g.ctx idx) = st.cells[idx]? :=
          cellAt_var hlen hidx
        cases hc : st.cells[idx]? with
        | none => have := List.getElem?_eq_none_iff.mp hc; rw [hlen] at this; omega
        | some cell =>
          rw [hc] at hcell
          have hget' : cell.get [k] = some (.ref target) := by
            rw [State.get_eq] at hget
            have hroot : st.cells.length - 1 - idx = g.base + level g.ctx idx := by
              rw [hlen]; unfold level; omega
            simp only [hroot] at hget
            rw [show st.cellAt (g.base + level g.ctx idx) = some cell from hcell] at hget
            simpa using hget
          have htg : targets = ⟨level g.ctx idx, [.field k], true⟩ ::
              heldBy g.loans (level g.ctx idx) := by
            rw [htargets]
            simp [Lower.Ty.holdsRef, holdsExclusive, rootPath, level, Ghost.borrowCtx]
          have hused : usedLevels g.ctx (.read (.field (.var idx) k)) = [level g.ctx idx] := by
            simp [usedLevels, placeLevels]
          refine SlotRead.push (k := k)
            { inv := by rw [← hused]; exact hinv
              pair := ⟨a, b, by rw [Ghost.varTy_level hvar, hvty]⟩
              slot := by rcases hslot with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
              targets := htg
              access := fun l hl hlive hne hroot => ?_ } hcell hyFree hget'
          cases hov : overlap l.target.path [.field k]
          · rfl
          · have := access_refuses hacc hl (by simp [hlive]) (by simpa [rootPath, level,
              Ghost.borrowCtx] using hne) (by simpa [rootPath, level, Ghost.borrowCtx] using hroot)
              (by simpa [rootPath] using hov)
            simp [holdsExclusive] at this
  · simp at hout

end Millipede.Borrow.NoAlias

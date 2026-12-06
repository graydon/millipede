module

public import Millipede.Compile.BorrowSoundCompound

/-!
# Copies keep the invariant

A term whose value is a copy of a variable gives a new variable that holds the references of the
old one. This file proves that pushing such a value keeps the invariant, and that an atom does,
as `atom_keeps`.

`CopyOk.push` proves, through `Ghost.Inv.push`, that pushing a copy of a variable keeps the
invariant: the old variable's loans, which `Borrow.heldBy` copies to the new variable, cover the
references and link the conflicting ones, and the checker's access to the copied variable refuses
a live loan on it that would conflict with the copy.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Facts about the new variable -/

theorem Ghost.varTy_value_top (g : Ghost) (ty : Ty) (targets : List Target) :
    (g.value ty targets).varTy g.ctx.vars.length = some ty := by
  simp [Ghost.value, Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

mutual
theorem slotExclusive_holds : ∀ (t : Ty) (sel : List Nat), slotExclusive t sel = true →
    holdsExclusive t = true
  | .ref _ _, [], h | .slice _ _, [], h => by simpa [slotExclusive, holdsExclusive] using h
  | .struct fields _, k :: rest, h => by
    simp only [slotExclusive] at h
    simpa [holdsExclusive] using fieldExclusive_holds fields k rest h
  | .ref _ _, _ :: _, h | .slice _ _, _ :: _, h | .unit, _, h | .scalar _, _, h
  | .arr .., _, h | .slots .., _, h | .enum .., _, h | .struct _ _, [], h => by
    simp [slotExclusive] at h
theorem fieldExclusive_holds : ∀ (fields : TyList) (k : Nat) (rest : List Nat),
    fieldExclusive fields k rest = true → holdsExclusive.listHoldsExclusive fields = true
  | .nil, _, _, h => by simp [fieldExclusive] at h
  | .cons t _, 0, rest, h => by
    simp only [fieldExclusive] at h
    simp [holdsExclusive.listHoldsExclusive, slotExclusive_holds t rest h]
  | .cons _ ts, k + 1, rest, h => by
    simp only [fieldExclusive] at h
    simp [holdsExclusive.listHoldsExclusive, fieldExclusive_holds ts k rest h]
end

theorem mem_heldBy {loans : List Loan} {l : Loan} (hl : l ∈ loans) :
    l.target ∈ heldBy loans l.holder := by
  simp only [heldBy, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨l, ⟨hl, rfl⟩, rfl⟩

theorem overlap_nil_right : ∀ (p : List Step), overlap p [] = true
  | [] => rfl
  | _ :: _ => by simp [overlap]

/-- A reference held by a variable is one its cell holds. -/
theorem held_of_mem_heldAt {g : Ghost} {st : State} {h : Nat} {x : Held} {v : Val}
    (hx : (h, x) ∈ g.heldAt st) (hv : st.cellAt (g.base + h) = some v) : x ∈ held v := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨h', _, hx⟩ := hx
  split at hx <;> simp_all

/-- Two references of one value that overlap are one reference, because the references a value
holds are apart. -/
theorem heldApart_eq : ∀ {l : List Held}, heldApart l = true → ∀ {x y : Held}, x ∈ l → y ∈ l →
    x.span.touches y.span = true → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: rest, h, x, y, hx, hy, hov => by
    simp only [heldApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    rcases List.mem_cons.mp hx with hxz | hxr <;> rcases List.mem_cons.mp hy with hyz | hyr
    · rw [hxz, hyz]
    · rw [hxz, h.1 y hyr] at hov; cases hov
    · rw [hyz, Span.touches_comm, h.1 x hxr] at hov; cases hov
    · exact heldApart_eq h.2 hxr hyr hov

/-- A copy of a variable that holds references, pushed as a new variable, keeps the invariant:
the copy holds the variable's references, which the variable's loans, copied to the new variable,
cover and link, and the copy borrows the variable itself when its references are exclusive.
This is proof-only evidence of what such a copy needs. -/
structure CopyOk (g : Ghost) (st : State) (lvl : Nat) (ty : Ty) (targets : List Target) : Prop
    where
  /-- the invariant at the copy, with the copied variable live -/
  inv : g.Inv (g.liveAfter ++ [lvl]) st
  /-- the copied variable is in scope and has the type -/
  varTy : g.varTy lvl = some ty
  /-- the copy points where the variable's loans point -/
  inherits : ∀ l ∈ g.loans, l.holder = lvl → l.target ∈ targets
  /-- the copy borrows the variable exclusively when the variable is exclusive -/
  own : holdsExclusive ty = true → ⟨lvl, [], true⟩ ∈ targets
  /-- the places the copy points at are rooted at old variables -/
  rooted : ∀ t ∈ targets, t.root ≤ g.ctx.vars.length
  /-- no live loan of another holder conflicts with the copy -/
  access : ∀ l ∈ g.loans, l.holder ∈ g.liveAfter → l.holder ≠ lvl → l.target.root = lvl →
    (l.target.exclusive || holdsExclusive ty) = false

/-- Pushing a copy of the cell of a variable that holds references keeps the invariant. -/
theorem CopyOk.push {g : Ghost} {st : State} {lvl : Nat} {ty : Ty} {targets : List Target}
    (h : CopyOk g st lvl ty targets) {v : Val} (hcell : st.cellAt (g.base + lvl) = some v) :
    (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  show (g.pushed ⟨ty, .local, targets, v⟩).Inv _ _
  have hinv := h.inv
  have hlen := hinv.len
  have hlvl : lvl < g.ctx.vars.length := Ghost.varTy_lt h.varTy
  have hvmem : v ∈ st.cells := by
    unfold State.cellAt at hcell
    split at hcell <;> first | exact List.mem_of_getElem? hcell | cases hcell
  -- the new variable has the copied variable's loans and exclusiveness
  have hown : ∀ l ∈ g.loans, l.holder = lvl →
      ⟨g.ctx.vars.length, l.target⟩ ∈ (g.pushed ⟨ty, .local, targets, v⟩).loans := by
    intro l hl hh
    simp [Ghost.pushed, h.inherits l hl hh]
  have hexv : ∀ x, (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt g.ctx.vars.length x =
      g.exclusiveAt lvl x :=
    fun x => by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  have hdown := hinv.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  have hdown := hdown (g.base + lvl) (by omega)
  rw [hcell] at hdown
  refine Ghost.Inv.push (p := ⟨ty, .local, targets, v⟩)
    { old := hinv
      liveSub := fun x hx hlt => by simp at hx ⊢; exact hx.imp_right (by omega)
      down := pointsBelow_mono (by omega) v hdown
      apart := (hinv.cells v hvmem).1
      pointsAt := (hinv.cells v hvmem).2
      shape := hinv.shapes lvl ty v h.varTy hcell
      scope := h.rooted
      covered := fun x hx => ?_
      pairs := fun x hx b hb => ?_ }
  · -- the copy's references are covered by the loans copied from the variable
    have hcov := hinv.covered _ (mem_heldAt hlvl hcell hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, hexv] at hcov ⊢
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩
    · exact .inl h1
    · exact .inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, hex⟩⟩
  · -- the copy conflicts with no live reference without a loan
    obtain ⟨h', y⟩ := b
    have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
    have hexy := Ghost.exclusiveAt_pushed g ⟨ty, .local, targets, v⟩ hlt' y
    by_cases hm : h' ∈ g.liveAfter
    case neg => simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
    by_cases hsame : h' = lvl
    · -- the copied variable itself: the copy borrows it exclusively when it is exclusive
      subst hsame
      cases hov : x.span.touches y.span
      · simp [Ghost.pairOk, hov]
      obtain rfl := heldApart_eq (hinv.cells v hvmem).1 hx (held_of_mem_heldAt hb hcell) hov
      cases hexc : holdsExclusive ty
      · have hx' : slotExclusive ty x.sel = false := by
          cases h' : slotExclusive ty x.sel
          · rfl
          · rw [slotExclusive_holds _ _ h'] at hexc; cases hexc
        simp only [Ghost.pairOk, hexv, hexy]
        simp [Ghost.exclusiveAt, h.varTy, hx']
      · have hl : (g.pushed ⟨ty, .local, targets, v⟩).linked g.ctx.vars.length h' x x = true := by
          have hslot : afterSlot x.sel [] = some [] := by cases x.sel <;> rfl
          simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨g.ctx.vars.length, ⟨h', [], true⟩⟩, by simp [Ghost.pushed, h.own hexc], by
            simp [reachesVia, hslot, List.isPrefixOf_iff_prefix]⟩
        simp [Ghost.pairOk, hl]
    · have hold := hinv.pairs _ (mem_heldAt hlvl hcell hx) _ hb
      simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, hexv, hexy] at hold ⊢
      rcases hold with (h0 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hreach⟩, hex1⟩, hex2⟩) | ⟨l, hl, hc⟩
      · -- no conflict before, none now
        left; left
        simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame] using h0
      · -- the variable's link to the other holder is copied
        exact .inl (.inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hreach⟩, hex1⟩, hex2⟩)
      · -- a live loan on the copied variable that conflicts with the copy is refused
        have := h.access l hl (by rw [hc.1.1.1.1]; exact hm) (by rw [hc.1.1.1.1]; exact hsame)
          hc.1.1.1.2
        have hex2 := hc.2
        simp only [Bool.or_eq_false_iff] at this
        simp [Ghost.exclusiveAt, h.varTy, this.1] at hex2
        simp [slotExclusive_holds _ _ hex2] at this

/-! ## Atoms -/

/-- A copy of a variable keeps the invariant: a copy of a variable without references holds
none, and a copy of one with references meets `CopyOk`. -/
theorem var_keeps (ctx : Ctx) (idx : Nat) : Keeps ctx (.atom (.var idx)) := by
  intro g st _ hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  -- what the borrow checker gives for a copy: the variable's read is accepted, and the places
  -- the copy points at are the variable's
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have hb' := hb
  simp only [borrowExp, readChecked, atomLevels, List.filterMap_cons, List.filterMap_nil] at hb'
  cases hvar : g.ctx.vars[idx]? with
  | none =>
    simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar, Ghost.borrowCtx, bind,
      Except.bind] at hb'
  | some var =>
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar, Ghost.borrowCtx,
    bind, Except.bind, pure, Except.pure, accessPlace, indexAtoms] at hb'
  split at hb'
  · cases hb'
  rename_i hacc
  have hacc : access g.borrowCtx g.loans (g.liveAfter ++ [level g.borrowCtx idx])
      (holdsExclusive var.ty) (.var idx) = .ok () := by
    revert hacc; split
    · intro h; cases h
    · rename_i u hu; intro; cases u; exact hu
  simp only [readTargets, Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar,
    rootPath, bind, Except.bind, pure, Except.pure] at hb'
  have hty : Check.typeOf g.ctx (.atom (.var idx)) = .ok (some var.ty) := by
    simp [Check.typeOf, Check.atomTy, Check.Ctx.var, hvar, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval, Atom.eval, Option.map_eq_some_iff] at hout
  obtain ⟨v, hv, rfl⟩ := hout
  have hinv := hgood.inv.tick
  simp only [usedLevels, atomLevels, List.filterMap_cons, List.filterMap_nil] at hinv
  have hlen := hinv.len
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
  have hcell : st.tick.cellAt (g.base + level g.ctx idx) = some v := by
    rw [cellAt_var hlen hidx]; exact hv
  refine post_normal.mpr ⟨var.ty, targets, hty, hb, ?_⟩
  cases hr : Lower.Ty.holdsRef var.ty
  · -- a variable of a type without references holds none
    have hfree := refFree_of_shapeOk hr (hinv.shapes _ _ v (Ghost.varTy_level hvar) hcell)
    simp only [hr, Bool.not_false, ↓reduceIte, Except.ok.injEq] at hb'
    subst hb'
    have := hinv.pushRefFree hfree hr .local (g.liveAfter ++ [g.ctx.vars.length])
      fun h hh hlt => by simp at hh ⊢; exact hh.imp_right (by omega)
    exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
  · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hb'
    subst hb'
    refine CopyOk.push (lvl := level g.ctx idx)
      ⟨hinv, Ghost.varTy_level hvar, fun l hl hh => ?_, fun hexc => ?_, fun t ht => ?_,
        fun l hl hlive hne hroot => access_var_ok hacc l hl (by simp [hlive]) hne hroot⟩ hcell
    · exact List.mem_append_right _ (hh ▸ mem_heldBy hl)
    · simp [hexc, level]
    · simp only [List.mem_append] at ht
      rcases ht with ht | ht
      · split at ht <;> simp_all [level, Ghost.borrowCtx]
        omega
      · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (Nat.le_of_lt hlvl)

/-- An atom keeps the invariant: a literal and `()` hold no reference, and a variable is
copied. -/
theorem atom_keeps (ctx : Ctx) : ∀ a : Atom, Keeps ctx (.atom a)
  | .var idx => var_keeps ctx idx
  | .lit .. | .unit => keeps_of_refFree_value (fun _ _ => by simp [cvisits])
      (fun _ st out _ h => by
        simp only [Exp.eval, Atom.eval] at h
        (try split at h) <;> simp at h
        subst h
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun c loans live t h => by simp [borrowExp, pure, Except.pure] at h; exact h)
      (fun c t h => by
        simp only [Check.typeOf] at h
        obtain ⟨_, hty, h⟩ := bind_eq_ok h
        refine ⟨_, pure_eq_ok h, ?_⟩
        simp only [Check.atomTy] at hty
        (try split at hty) <;> cases hty
        rfl)

end Millipede.Borrow.NoAlias

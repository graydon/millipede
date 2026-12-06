module

public import Millipede.Compile.BorrowSoundCompound

/-!
# Copies keep the invariant

A term whose value is a copy of a variable gives a new variable that holds the references of the
old one. This file proves that pushing such a value keeps the invariant, and that an atom does,
as `atom_keeps`.

`Ghost.Inv.push` proves that pushing a value as a new variable keeps the invariant when the
value's own references are fine: they point at older cells without references, they are apart,
the new variable's loans cover them, and they conflict with no live reference without a loan.
A copy of a variable meets these because the old variable met them: its loans, which
`Borrow.heldBy` copies to the new variable, cover the references and link the conflicting ones,
and the checker's access to the copied variable refuses a live loan on it that would conflict
with the copy.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Facts about the new variable -/

theorem Ghost.varTy_value_top (g : Ghost) (ty : Ty) (targets : List Target) :
    (g.value ty targets).varTy g.ctx.vars.length = some ty := by
  simp [Ghost.value, Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

theorem Ghost.exclusiveAt_value_top (g : Ghost) (ty : Ty) (targets : List Target) (x : Held) :
    (g.value ty targets).exclusiveAt g.ctx.vars.length x = slotExclusive ty x.sel := by
  simp [Ghost.exclusiveAt, Ghost.varTy_value_top]

theorem Ghost.exclusiveAt_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) (x : Held) :
    g.exclusiveAt (level g.ctx idx) x = slotExclusive var.ty x.sel := by
  simp [Ghost.exclusiveAt, Ghost.varTy_level hvar]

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
  split at hx
  · rename_i w hw
    simp only [List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨y, hy, rfl, rfl⟩ := hx
    rw [hv] at hw
    cases hw
    exact hy
  · simp at hx

/-- A loan of the whole of a variable reaches every reference the variable holds. -/
theorem reachesVia_self (x : Held) : reachesVia x [] x.span.path = true := by
  have hslot : afterSlot x.sel [] = some [] := by cases x.sel <;> rfl
  simp [reachesVia, hslot, List.isPrefixOf_iff_prefix]

/-- Two references of one value that overlap are one reference, because the references a value
holds are apart. -/
theorem heldApart_eq : ∀ {l : List Held}, heldApart l = true → ∀ {x y : Held}, x ∈ l → y ∈ l →
    x.span.overlaps y.span = true → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: rest, h, x, y, hx, hy, hov => by
    simp only [heldApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    rcases List.mem_cons.mp hx with hxz | hxr <;> rcases List.mem_cons.mp hy with hyz | hyr
    · rw [hxz, hyz]
    · rw [hxz, h.1 y hyr] at hov; cases hov
    · rw [hyz, Span.overlaps_comm, h.1 x hxr] at hov; cases hov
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
    split at hcell
    · exact List.mem_of_getElem? hcell
    · cases hcell
  have hown : ∀ l ∈ g.loans, l.holder = lvl →
      ⟨g.ctx.vars.length, l.target⟩ ∈ (g.pushed ⟨ty, .local, targets, v⟩).loans := by
    intro l hl hh
    simp only [Ghost.pushed, List.mem_append, List.mem_map]
    exact .inl ⟨l.target, h.inherits l hl hh, rfl⟩
  have hexv : ∀ x, (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt g.ctx.vars.length x =
      g.exclusiveAt lvl x := by
    intro x
    simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  have hdown : pointsBelow st.cells.length v = true := by
    have hd := hinv.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
    have := hd (g.base + lvl) (by omega)
    rw [hcell] at this
    exact pointsBelow_mono (by omega) v this
  refine Ghost.Inv.push (p := ⟨ty, .local, targets, v⟩)
    { old := hinv
      liveSub := fun x hx hlt => ?_
      down := hdown
      apart := (hinv.cells v hvmem).1
      pointsAt := (hinv.cells v hvmem).2
      shape := hinv.shapes lvl ty v h.varTy hcell
      scope := h.rooted
      covered := fun x hx => ?_
      pairs := fun x hx b hb => ?_ }
  · simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    · omega
  · -- the copy's references are covered by the loans copied from the variable
    have hcov := hinv.covered _ (mem_heldAt hlvl hcell hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hcov ⊢
    rw [hexv]
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩
    · exact .inl h1
    · exact .inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, hex⟩⟩
  · -- the copy conflicts with no live reference without a loan
    obtain ⟨h', y⟩ := b
    have hlt' := mem_heldAt_lt hb
    simp only at hlt'
    have hexy := Ghost.exclusiveAt_pushed g ⟨ty, .local, targets, v⟩ hlt' y
    by_cases hm : h' ∈ g.liveAfter
    case neg =>
      -- the other holder is not live after the copy
      simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
    by_cases hsame : h' = lvl
    · -- the copied variable itself: the copy borrows it exclusively when it is exclusive
      subst hsame
      have hy := held_of_mem_heldAt hb hcell
      cases hov : x.span.overlaps y.span
      · simp [Ghost.pairOk, hov]
      · have hxy := heldApart_eq (hinv.cells v hvmem).1 hx hy hov
        subst hxy
        cases hexc : holdsExclusive ty
        · have hx' : slotExclusive ty x.sel = false := by
            cases h' : slotExclusive ty x.sel
            · rfl
            · rw [slotExclusive_holds _ _ h'] at hexc; cases hexc
          have e1 : (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt g.ctx.vars.length x = false := by
            rw [hexv]; simp [Ghost.exclusiveAt, h.varTy, hx']
          have e2 : (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt h' x = false := by
            rw [hexy]; simp [Ghost.exclusiveAt, h.varTy, hx']
          simp [Ghost.pairOk, e1, e2]
        · have hmem : (⟨g.ctx.vars.length, ⟨h', [], true⟩⟩ : Loan) ∈
              (g.pushed ⟨ty, .local, targets, v⟩).loans := by
            simp only [Ghost.pushed, List.mem_append, List.mem_map]
            exact .inl ⟨_, h.own hexc, rfl⟩
          have hl : (g.pushed ⟨ty, .local, targets, v⟩).linked g.ctx.vars.length h' x x = true := by
            simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨_, hmem, ⟨⟨⟨⟨rfl, rfl⟩, reachesVia_self x⟩, by simp⟩, by simp⟩⟩
          simp [Ghost.pairOk, hl]
    · have hold := hinv.pairs _ (mem_heldAt hlvl hcell hx) _ hb
      simp only [Ghost.pairOk, Bool.or_eq_true] at hold ⊢
      rw [hexv, hexy]
      rcases hold with (h0 | hl) | hl
      · -- no conflict before, none now
        left; left
        simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame] using h0
      · -- the variable's link to the other holder is copied
        left; right
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl ⊢
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hroot⟩, hreach⟩, hex1⟩, hex2⟩⟩ := hl
        refine ⟨_, hown l hl hh, ⟨⟨⟨⟨rfl, hroot⟩, hreach⟩, ?_⟩, ?_⟩⟩
        · rw [hexv]; exact hex1
        · rw [hexy]; exact hex2
      · -- a live loan on the copied variable that conflicts with the copy is refused
        exfalso
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hroot⟩, _⟩, _⟩, hex2⟩⟩ := hl
        have := h.access l hl (by rw [hh]; exact hm) (by rw [hh]; exact hsame) hroot
        simp only [Bool.or_eq_false_iff] at this
        simp only [Ghost.exclusiveAt, h.varTy] at hex2
        rw [this.1, Bool.false_or] at hex2
        rw [slotExclusive_holds _ _ hex2] at this
        cases this.2

/-! ## Atoms -/

/-- What the borrow checker gives for a copy of a variable: the variable is in scope, its read is
accepted, and the places the copy points at. -/
theorem borrowExp_var {c : Check.Ctx} {loans : List Loan} {live : List Nat} {idx : Nat}
    {t : List Target} (h : borrowExp c loans live (.atom (.var idx)) = .ok t) :
    ∃ var, c.vars[idx]? = some var ∧
      access c loans (live ++ [level c idx]) (holdsExclusive var.ty) (.var idx) = .ok () ∧
      t = if Lower.Ty.holdsRef var.ty then
        (if holdsExclusive var.ty then [⟨level c idx, [], true⟩] else []) ++
          heldBy loans (level c idx)
      else [] := by
  simp only [borrowExp, readChecked, atomLevels, List.filterMap_cons, List.filterMap_nil] at h
  cases hv : c.vars[idx]? with
  | none =>
    simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv, bind, Except.bind] at h
  | some var =>
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv, bind,
      Except.bind, pure, Except.pure, accessPlace, indexAtoms] at h
    split at h
    · cases h
    · rename_i hacc
      refine ⟨var, rfl, ?_, ?_⟩
      · revert hacc
        split
        · intro h; cases h
        · rename_i u hu; intro; cases u; exact hu
      · simp only [readTargets, Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv,
          rootPath, bind, Except.bind, pure, Except.pure] at h
        split at h <;> cases h <;> simp_all

/-- A copy of a variable keeps the invariant: a copy of a variable without references holds
none, and a copy of one with references meets `CopyOk`. -/
theorem var_keeps (ctx : Ctx) (idx : Nat) : Keeps ctx (.atom (.var idx)) := by
  intro g st _ hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨var, hvar, hacc, htargets⟩ := borrowExp_var hb
  have hvar : g.ctx.vars[idx]? = some var := hvar
  have hty : Check.typeOf g.ctx (.atom (.var idx)) = .ok (some var.ty) := by
    simp [Check.typeOf, Check.atomTy, Check.Ctx.var, hvar, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval, Atom.eval, Option.map_eq_some_iff] at hout
  obtain ⟨v, hv, rfl⟩ := hout
  have hused : usedLevels g.ctx (.atom (.var idx)) = [level g.ctx idx] := by
    simp [usedLevels, atomLevels]
  have hinv := hgood.inv.tick
  rw [hused] at hinv
  have hlen := hinv.len
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
  have hcell : st.tick.cellAt (g.base + level g.ctx idx) = some v := by
    rw [cellAt_var hlen hidx]; exact hv
  refine post_normal.mpr ⟨var.ty, targets, hty, hb, ?_⟩
  cases hr : Lower.Ty.holdsRef var.ty
  · -- a variable of a type without references holds none
    have hfree := refFree_of_shapeOk hr (hinv.shapes _ _ v (Ghost.varTy_level hvar) hcell)
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
    subst htargets
    have := hinv.pushRefFree hfree hr .local (g.liveAfter ++ [g.ctx.vars.length]) (by
      intro h hh hlt
      simp only [List.mem_append, List.mem_singleton] at hh ⊢
      rcases hh with hh | hh
      · exact .inl hh
      · omega)
    exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
  · simp only [hr, ↓reduceIte] at htargets
    refine CopyOk.push (lvl := level g.ctx idx)
      ⟨hinv, Ghost.varTy_level hvar, ?_, ?_, ?_, ?_⟩ hcell
    · intro l hl hh
      rw [htargets]
      exact List.mem_append_right _ (hh ▸ mem_heldBy hl)
    · intro hexc
      rw [htargets]
      simp [hexc, level, Ghost.borrowCtx]
    · intro t ht
      rw [htargets] at ht
      rcases List.mem_append.mp ht with ht | ht
      · split at ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact Nat.le_of_lt hlvl
        · simp at ht
      · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (Nat.le_of_lt hlvl)
    · intro l hl hlive hne hroot
      exact access_var_ok hacc l hl (by simp [hlive]) hne hroot

/-- An atom keeps the invariant: a literal and `()` hold no reference, and a variable is
copied. -/
theorem atom_keeps (ctx : Ctx) : ∀ a : Atom, Keeps ctx (.atom a)
  | .var idx => var_keeps ctx idx
  | .lit ty value => keeps_of_refFree_value (fun _ _ => by simp [cvisits])
      (fun _ st out _ h => by
        simp only [Exp.eval, Atom.eval] at h
        split at h <;> simp at h
        subst h
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun c loans live t h => by simp [borrowExp, pure, Except.pure] at h; exact h)
      (fun c t h => by
        simp only [Check.typeOf] at h
        obtain ⟨_, hty, h⟩ := bind_eq_ok h
        refine ⟨_, pure_eq_ok h, ?_⟩
        simp only [Check.atomTy] at hty
        split at hty <;> cases hty
        rfl)
  | .unit => keeps_of_refFree_value (fun _ _ => by simp [cvisits])
      (fun _ st out _ h => by
        simp only [Exp.eval, Atom.eval, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun c loans live t h => by simp [borrowExp, pure, Except.pure] at h; exact h)
      (fun c t h => by
        simp only [Check.typeOf] at h
        obtain ⟨_, hty, h⟩ := bind_eq_ok h
        refine ⟨_, pure_eq_ok h, ?_⟩
        simp only [Check.atomTy] at hty
        cases hty
        rfl)

end Millipede.Borrow.NoAlias

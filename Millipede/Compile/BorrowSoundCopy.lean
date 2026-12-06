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

/-! ## References point below their cell -/

mutual
theorem held_root_lt {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true → ∀ x ∈ held v, x.span.path.root < lvl
  | .unit, _, _, hx | .scalar .., _, _, hx => by simp [held] at hx
  | .agg elems, h, x, hx => heldElems_root_lt elems 0 h x hx
  | .enum _ payload, h, x, hx => held_root_lt payload h x hx
  | .ref target, h, x, hx => by
    simp only [held, List.mem_singleton] at hx
    subst hx
    simpa [pointsBelow] using h
  | .slice array _ _, h, x, hx => by
    simp only [held, List.mem_singleton] at hx
    subst hx
    simpa [pointsBelow] using h
theorem heldElems_root_lt {lvl : Nat} :
    ∀ (vs : List Val) (k : Nat), allPointBelow lvl vs = true → ∀ x ∈ heldElems k vs,
      x.span.path.root < lvl
  | [], _, _, x, hx => by simp [heldElems] at hx
  | v :: vs, k, h, x, hx => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp only [heldElems, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact held_root_lt v h.1 y hy
    · exact heldElems_root_lt vs (k + 1) h.2 x hx
end

theorem State.mem_cells {st : State} {w : Val} (hw : w ∈ st.cells) :
    ∃ lvl, lvl < st.cells.length ∧ st.cellAt lvl = some w := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw
  refine ⟨st.cells.length - 1 - i, by omega, ?_⟩
  unfold State.cellAt
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega,
    List.getElem?_eq_getElem hi, hget]

/-- Every reference held in a state whose references point down names an existing cell. -/
theorem root_lt_of_down {st : State} (hdown : pointsDown st = true) {w : Val}
    (hw : w ∈ st.cells) {x : Held} (hx : x ∈ held w) : x.span.path.root < st.cells.length := by
  obtain ⟨lvl, hl, hc⟩ := State.mem_cells hw
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  have := hdown lvl hl
  rw [hc] at this
  have := held_root_lt w this x hx
  omega

/-! ## Pairs -/

theorem Span.overlaps_comm (a b : Span) : a.overlaps b = b.overlaps a := by
  unfold Span.overlaps
  by_cases h : a.path.root = b.path.root
  · simp [h, Bool.or_comm]
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rfl

theorem Ghost.pairOk_comm (g : Ghost) (live : List Nat) (a b : Nat × Held) :
    g.pairOk live a b = g.pairOk live b a := by
  obtain ⟨h1, x1⟩ := a
  obtain ⟨h2, x2⟩ := b
  have hb : (h2 != h1) = (h1 != h2) := by
    cases h21 : (h2 != h1) <;> cases h12 : (h1 != h2) <;> simp_all [bne_iff_ne]
  simp only [Ghost.pairOk, Span.overlaps_comm x2.span x1.span, hb]
  generalize g.linked h1 h2 x2 = l1
  generalize g.linked h2 h1 x1 = l2
  generalize live.contains h1 = c1
  generalize live.contains h2 = c2
  generalize g.exclusiveAt h1 x1 = e1
  generalize g.exclusiveAt h2 x2 = e2
  generalize x1.span.overlaps x2.span = o
  generalize (h1 != h2) = n
  revert l1 l2 c1 c2 e1 e2 o n
  decide

/-- A pair that is fine in one state of the checker is fine in another with more loans, the same
exclusiveness for its two holders, and no more of them live. -/
theorem Ghost.pairOk_transfer {g g' : Ghost} {live live' : List Nat} {a b : Nat × Held}
    (h : g.pairOk live a b = true) (hloans : ∀ l ∈ g.loans, l ∈ g'.loans)
    (hexa : g'.exclusiveAt a.1 a.2 = g.exclusiveAt a.1 a.2)
    (hexb : g'.exclusiveAt b.1 b.2 = g.exclusiveAt b.1 b.2)
    (hlive : a.1 ∈ live' → b.1 ∈ live' → a.1 ∈ live ∧ b.1 ∈ live) :
    g'.pairOk live' a b = true := by
  obtain ⟨h1, x1⟩ := a
  obtain ⟨h2, x2⟩ := b
  simp only at hexa hexb hlive
  simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, hexa, hexb] at h ⊢
  rcases h with (h0 | ⟨l, hl, hc⟩) | ⟨l, hl, hc⟩
  · left; left
    by_cases hm1 : h1 ∈ live' <;> by_cases hm2 : h2 ∈ live'
    · obtain ⟨hm1', hm2'⟩ := hlive hm1 hm2
      simp_all
    all_goals simp_all
  · exact .inl (.inr ⟨l, hloans l hl, hc⟩)
  · exact .inr ⟨l, hloans l hl, hc⟩

/-! ## Pushing a value with references -/

/-- A value pushed as a new variable: its type, the places it points at, which become the new
variable's loans, and the value. This is data. -/
structure Pushed where
  /-- the type of the new variable -/
  ty : Ty
  /-- the places the value points at -/
  targets : List Target
  /-- the value -/
  v : Val

/-- What pushing a value as a new variable needs, given the invariant before. This is
proof-only evidence. -/
structure PushOk (g : Ghost) (live : List Nat) (st : State) (p : Pushed) (live' : List Nat) :
    Prop where
  /-- the invariant before the push -/
  old : g.Inv live st
  /-- the old variables live after the push were live before it -/
  liveSub : ∀ h ∈ live', h < g.ctx.vars.length → h ∈ live
  /-- the value's references point at existing cells -/
  down : pointsBelow st.cells.length p.v = true
  /-- the value's references are apart -/
  apart : heldApart (held p.v) = true
  /-- the value's references point at cells without references -/
  pointsAt : ∀ x ∈ held p.v, (st.cellAt x.span.path.root).all refFree = true
  /-- a value of a type without references holds none -/
  type : (Lower.Ty.holdsRef p.ty || refFree p.v) = true
  /-- the new variable's loans cover its references -/
  covered : ∀ x ∈ held p.v, (g.value p.ty p.targets).covered g.ctx.vars.length x = true
  /-- the value's references conflict with no old live reference without a loan -/
  pairs : ∀ x ∈ held p.v, ∀ b ∈ g.heldAt st,
    (g.value p.ty p.targets).pairOk live' (g.ctx.vars.length, x) b = true

theorem Ghost.exclusiveAt_value (g : Ghost) (ty : Ty) (targets : List Target) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.value ty targets).exclusiveAt h x = g.exclusiveAt h x :=
  Ghost.exclusiveAt_pushVar g ty .local hh x

/-- Pushing a value as a new variable keeps the invariant when the value's own references are
fine. -/
theorem Ghost.Inv.push {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') :
    (g.value p.ty p.targets).Inv live' (st.push p.v) := by
  have hold := h.old
  have hlen := hold.len
  have hheld : (g.value p.ty p.targets).heldAt (st.push p.v) =
      g.heldAt st ++ (held p.v).map (g.ctx.vars.length, ·) := Ghost.heldAt_push p.ty .local hlen
  have hcell : ∀ lvl, lvl ≠ st.cells.length → (st.push p.v).cellAt lvl = st.cellAt lvl := by
    intro lvl hl
    simp [cellAt_push, hl]
  have hloans : ∀ l ∈ g.loans, l ∈ (g.value p.ty p.targets).loans := by
    intro l hl
    simp [Ghost.value, hl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.push, Ghost.value, Ghost.pushVar, Check.Ctx.push, hlen]
    omega
  · have hdown := hold.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown ⊢
    intro lvl hl
    rw [cellAt_push]
    by_cases heq : lvl = st.cells.length
    · simp only [heq, ↓reduceIte]
      exact h.down
    · simp only [heq, ↓reduceIte]
      simp only [State.push, List.length_cons] at hl
      exact hdown lvl (by omega)
  · intro lvl hl
    have hbase : (g.value p.ty p.targets).base = g.base := rfl
    rw [hbase] at hl
    have := hold.targets lvl hl
    rwa [hcell lvl (by omega)]
  · intro w hw
    simp only [State.push, List.mem_cons] at hw
    rcases hw with rfl | hw
    · refine ⟨h.apart, fun x hx => ?_⟩
      have hlt := held_root_lt p.v h.down x hx
      rw [hcell _ (by omega)]
      exact h.pointsAt x hx
    · obtain ⟨hapart, hpoint⟩ := hold.cells w hw
      refine ⟨hapart, fun x hx => ?_⟩
      have hlt := root_lt_of_down hold.down hw hx
      rw [hcell _ (by omega)]
      exact hpoint x hx
  · intro hv t w hh ht hw
    simp only [Ghost.value, Ghost.pushVar, Check.Ctx.push, List.length_cons] at hh
    have hvt : (g.value p.ty p.targets).varTy hv = (g.pushVar p.ty .local).varTy hv := rfl
    rw [hvt] at ht
    by_cases hlt : hv < g.ctx.vars.length
    · rw [Ghost.varTy_pushVar g p.ty .local hlt] at ht
      have hw' : st.cellAt (g.base + hv) = some w := by
        rw [← hw]; exact (hcell _ (by omega)).symm
      exact hold.types hv t w hlt ht hw'
    · have heq : hv = g.ctx.vars.length := by omega
      subst heq
      have hty : (g.pushVar p.ty .local).varTy g.ctx.vars.length = some p.ty := by
        simp [Ghost.varTy, Ghost.pushVar, Check.Ctx.push]
      have hc : (st.push p.v).cellAt (g.base + g.ctx.vars.length) = some p.v := by
        simp [cellAt_push, hlen]
      have ht' : t = p.ty := by
        rw [hty] at ht; cases ht; rfl
      have hw' : w = p.v := by
        have : (st.push p.v).cellAt ((g.value p.ty p.targets).base + g.ctx.vars.length) =
          some p.v := hc
        rw [this] at hw; cases hw; rfl
      subst ht' hw'
      exact h.type
  · intro a ha
    rw [hheld, List.mem_append] at ha
    rcases ha with ha | ha
    · have hlt := mem_heldAt_lt ha
      have := hold.covered a ha
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        Ghost.exclusiveAt_value g p.ty p.targets hlt] at this ⊢
      rcases this with h1 | ⟨l, hl, hc⟩
      · exact .inl h1
      · exact .inr ⟨l, hloans l hl, hc⟩
    · simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact h.covered x hx
  · intro a ha b hb
    rw [hheld, List.mem_append] at ha hb
    have hn : ∀ c ∈ (held p.v).map (g.ctx.vars.length, ·), c.1 = g.ctx.vars.length := by
      intro c hc
      simp only [List.mem_map] at hc
      obtain ⟨_, _, rfl⟩ := hc
      rfl
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Ghost.pairOk_transfer (hold.pairs a ha b hb) hloans
        (Ghost.exclusiveAt_value g _ _ (mem_heldAt_lt ha) _)
        (Ghost.exclusiveAt_value g _ _ (mem_heldAt_lt hb) _)
        (fun h1 h2 => ⟨h.liveSub _ h1 (mem_heldAt_lt ha), h.liveSub _ h2 (mem_heldAt_lt hb)⟩)
    · rw [Ghost.pairOk_comm]
      simp only [List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      exact h.pairs x hx a ha
    · simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact h.pairs x hx b hb
    · have h1 := hn a ha
      have h2 := hn b hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h2
      subst h1 h2
      simp [Ghost.pairOk, Ghost.linked]

/-! ## Facts about the new variable -/

theorem Ghost.varTy_value_top (g : Ghost) (ty : Ty) (targets : List Target) :
    (g.value ty targets).varTy g.ctx.vars.length = some ty := by
  simp [Ghost.value, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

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

/-- A copy of a variable keeps the invariant: the copy holds the variable's references, which
the variable's loans, copied to the new variable, cover and link. -/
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
  have hinv := hgood.inv
  have hlen := hinv.len
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
  have hcell : st.cellAt (g.base + level g.ctx idx) = some v := by rw [cellAt_var hlen hidx, hv]
  have hvmem : v ∈ st.cells := List.mem_of_getElem? hv
  have hlive : ∀ h ∈ g.liveAfter ++ [g.ctx.vars.length], h < g.ctx.vars.length →
      h ∈ g.liveAfter ++ usedLevels g.ctx (.atom (.var idx)) := by
    intro h hh hlt
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with hh | hh
    · exact List.mem_append_left _ hh
    · omega
  refine post_normal.mpr ⟨var.ty, targets, hty, hb, ?_⟩
  cases hr : Lower.Ty.holdsRef var.ty
  · -- a variable of a type without references holds none
    have hfree : refFree v = true := by
      have := hinv.types _ var.ty v hlvl (Ghost.varTy_level hvar) hcell
      simpa [hr] using this
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
    subst htargets
    have := hinv.tick.pushRefFree hfree var.ty .local _ hlive
    exact ⟨this.1, this.2, this.3, this.4, this.5, this.6, this.7⟩
  · simp only [hr, ↓reduceIte] at htargets
    have hown : ∀ l ∈ g.loans, l.holder = level g.ctx idx →
        ⟨g.ctx.vars.length, l.target⟩ ∈ (g.value var.ty targets).loans := by
      intro l hl hh
      simp only [Ghost.value, List.mem_append, List.mem_map]
      left
      exact ⟨l.target, by rw [htargets]; exact List.mem_append_right _ (hh ▸ mem_heldBy hl), rfl⟩
    have hdown : pointsBelow (st.cells.length) v = true := by
      have hd := hinv.down
      simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
      have := hd (g.base + level g.ctx idx) (by omega)
      rw [hcell] at this
      exact pointsBelow_mono (by omega) v this
    refine Ghost.Inv.push (p := ⟨var.ty, targets, v⟩) ⟨hinv.tick, hlive, hdown,
      (hinv.cells v hvmem).1, (hinv.cells v hvmem).2, by simp [hr], ?_, ?_⟩
    · -- the copy's references are covered by the loans copied from the variable
      intro x hx
      have hcov := hinv.covered _ (mem_heldAt hlvl hcell hx)
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hcov ⊢
      rw [Ghost.exclusiveAt_level hvar] at hcov
      rw [Ghost.exclusiveAt_value_top]
      rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩
      · exact .inl h1
      · exact .inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, hex⟩⟩
    · -- the copy conflicts with no live reference without a loan
      intro x hx b hb
      obtain ⟨h', y⟩ := b
      have hlt' := mem_heldAt_lt hb
      simp only at hlt'
      have hexv : (g.value var.ty targets).exclusiveAt g.ctx.vars.length x =
          g.exclusiveAt (level g.ctx idx) x := by
        rw [Ghost.exclusiveAt_value_top, Ghost.exclusiveAt_level hvar]
      have hexy := Ghost.exclusiveAt_value g var.ty targets hlt' y
      by_cases hm : h' ∈ g.liveAfter
      case neg =>
        -- the other holder is not live after the copy
        simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
      by_cases hsame : h' = level g.ctx idx
      · -- the copied variable itself: the copy borrows it exclusively when it is exclusive
        subst hsame
        cases hexc : holdsExclusive var.ty
        · have hx' : slotExclusive var.ty x.sel = false := by
            cases h : slotExclusive var.ty x.sel
            · rfl
            · rw [slotExclusive_holds _ _ h] at hexc; cases hexc
          have hy' : slotExclusive var.ty y.sel = false := by
            cases h : slotExclusive var.ty y.sel
            · rfl
            · rw [slotExclusive_holds _ _ h] at hexc; cases hexc
          simp [Ghost.pairOk, hexv, hexy, Ghost.exclusiveAt_level hvar, hx', hy']
        · have hmem : (⟨g.ctx.vars.length, ⟨level g.ctx idx, [], true⟩⟩ : Loan) ∈
              (g.value var.ty targets).loans := by
            simp only [Ghost.value, htargets, hexc, ↓reduceIte, List.mem_append, List.mem_map]
            exact .inl ⟨_, .inl (List.mem_singleton.mpr rfl), rfl⟩
          have hl : (g.value var.ty targets).linked g.ctx.vars.length (level g.ctx idx) y =
              true := by
            simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨_, hmem, ⟨⟨⟨rfl, rfl⟩, by simp [overlap]⟩, by simp⟩⟩
          simp [Ghost.pairOk, hl]
      · have hold := hinv.pairs _ (mem_heldAt hlvl hcell hx) _ hb
        simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hold ⊢
        rw [hexv, hexy]
        rcases hold with (h0 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hov⟩, hex⟩⟩) |
            ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hov⟩, hex⟩⟩
        · -- no conflict before, none now
          left; left
          have hlx : (g.liveAfter ++ usedLevels g.ctx (.atom (.var idx))).contains
              (level g.ctx idx) = true := by simp [usedLevels, atomLevels]
          have hlh : (g.liveAfter ++ usedLevels g.ctx (.atom (.var idx))).contains h' = true := by
            simp [hm]
          simp only [hlx, hlh, Bool.and_true] at h0
          have hne : level g.ctx idx ≠ h' := Ne.symm hsame
          simpa [hm, show g.ctx.vars.length ≠ h' by omega, hne] using h0
        · -- the variable's loan on the other holder is copied
          left; right
          exact ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hov⟩, hex⟩⟩
        · -- a live loan on the copied variable that conflicts with the copy is refused
          exfalso
          have := access_var_ok hacc l hl (by simp [hh, hm]) (by rw [hh]; exact hsame) hroot
          simp only [Bool.or_eq_false_iff] at this
          rw [Ghost.exclusiveAt_level hvar] at hex
          have hexc : holdsExclusive var.ty = true := by
            cases hl' : l.target.exclusive
            · simp [hl'] at hex; exact slotExclusive_holds _ _ hex
            · simp [hl'] at this
          simp [hexc] at this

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
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp [pure_eq_ok h])
  | .unit => keeps_of_refFree_value (fun _ _ => by simp [cvisits])
      (fun _ st out _ h => by
        simp only [Exp.eval, Atom.eval, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun c loans live t h => by simp [borrowExp, pure, Except.pure] at h; exact h)
      (fun c t h => by
        simp only [Check.typeOf] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp [pure_eq_ok h])

end Millipede.Borrow.NoAlias

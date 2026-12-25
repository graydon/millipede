module

public import Millipede.Compile.BorrowSoundCompound

/-!
# Copies keep the invariant

`atom_keeps` proves that an atom keeps the invariant. A copy of a variable holds the old
variable's references, and `CopyOk.push` proves, through `Ghost.Inv.push`, that pushing it keeps
the invariant: the loans `Borrow.heldBy` copies cover and link its references, and the checker's
access to the copied variable refuses a live loan that would conflict with the copy.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Facts about the new variable -/

public theorem Ghost.varTy_value_top (g : Ghost) (ty : Ty) (targets : List Target) :
    (g.value ty targets).varTy g.ctx.vars.length = some ty := by
  simp [Ghost.value, Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

mutual
private theorem slotExclusive_holds :
    ∀ (t : Ty) (sel : List Nat), slotExclusive t sel = true → holdsExclusive t = true
  | t, sel, h => by
    cases t <;> cases sel <;> simp_all [slotExclusive, holdsExclusive]
    exact fieldExclusive_holds _ _ _ h
private theorem fieldExclusive_holds :
    ∀ (fields : TyList) (k : Nat) (rest : List Nat),
      fieldExclusive fields k rest = true → holdsExclusive.listHoldsExclusive fields = true
  | fields, k, rest, h => by
    cases fields <;> cases k <;> simp_all [fieldExclusive, holdsExclusive.listHoldsExclusive]
    · exact .inl (slotExclusive_holds _ _ h)
    · exact .inr (fieldExclusive_holds _ _ _ h)
end

public theorem mem_heldBy {loans : List Loan} {l : Loan} (hl : l ∈ loans) :
    l.target ∈ heldBy loans l.holder :=
  List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩

public theorem overlap_nil_right (p : List Step) : overlap p [] = true := by cases p <;> simp [overlap]

/-- A reference held by a variable is one its cell holds. -/
public theorem held_of_mem_heldAt {g : Ghost} {st : State} {h : Nat} {x : Held} {v : Val}
    (hx : (h, x) ∈ g.heldAt st) (hv : st.cellAt (g.base + h) = some v) : x ∈ held v := by
  obtain ⟨h', _, hx⟩ := List.mem_flatMap.mp hx
  split at hx <;> simp_all

/-- Two overlapping references of one value are one, because a value's references are apart. -/
public theorem heldApart_eq :
    ∀ {l : List Held},
      heldApart l = true → ∀ {x y : Held}, x ∈ l → y ∈ l → x.span.touches y.span = true → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | _ :: _, h, _, _, hx, hy, hov => by
    simp only [heldApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · simp [h.1 _ hy'] at hov
    · rw [Span.touches_comm, h.1 _ hx'] at hov; cases hov
    · exact heldApart_eq h.2 hx' hy' hov

/-- What pushing a copy of the variable at level `lvl`, which holds references, needs. This is
proof-only evidence. -/
public structure CopyOk (g : Ghost) (st : State) (lvl : Nat) (ty : Ty) (targets : List Target) : Prop where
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
  access :
    ∀ l ∈ g.loans,
      l.holder ∈ g.liveAfter →
        l.holder ≠ lvl → l.target.root = lvl → (l.target.exclusive || holdsExclusive ty) = false

/-- Pushing a copy of the cell of a variable that holds references keeps the invariant. -/
public theorem CopyOk.push {g : Ghost} {st : State} {lvl : Nat} {ty : Ty} {targets : List Target}
    (h : CopyOk g st lvl ty targets) {v : Val} (hcell : st.cellAt (g.base + lvl) = some v) :
    (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  show (g.pushed ⟨ty, .local, targets, v⟩).Inv _ _
  have hinv := h.inv; have hlen := hinv.len;
  have hlvl : lvl < g.ctx.vars.length := Ghost.varTy_lt h.varTy
  have hvmem : v ∈ st.cells := by
    unfold State.cellAt at hcell; split at hcell; exact List.mem_of_getElem? hcell; cases hcell
  have hown :
    ∀ l ∈ g.loans,
      l.holder = lvl → ⟨g.ctx.vars.length, l.target⟩ ∈ (g.pushed ⟨ty, .local, targets, v⟩).loans :=
    fun l hl hh => by simp [Ghost.pushed, h.inherits l hl hh]
  have hexv :
    ∀ x,
      (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt g.ctx.vars.length x = g.exclusiveAt lvl x :=
    fun _ => by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  have hdown := hinv.down; simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  refine
    Ghost.Inv.push (p := ⟨ty, .local, targets, v⟩)
      { old := hinv,
        liveSub := fun _ hx _ => by
          simp at hx ⊢; exact hx.imp_right (by omega),
        down := pointsBelow_mono (by omega) v (hcell ▸ hdown (g.base + lvl) (by omega)),
        apart := (hinv.cells v hvmem).1, pointsAt := (hinv.cells v hvmem).2,
        shape := hinv.shapes lvl ty v h.varTy hcell, scope := h.rooted, covered := fun x hx => ?_,
        pairs := fun x hx ⟨h', y⟩ hb => ?_ }
  · have hcov := hinv.covered _ (mem_heldAt hlvl hcell hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      hexv] at hcov ⊢
    exact
      hcov.imp_right fun ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩ =>
        ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, hex⟩⟩
  · have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
    have hexy := Ghost.exclusiveAt_pushed g ⟨ty, .local, targets, v⟩ hlt' y
    by_cases hm : h' ∈ g.liveAfter; rotate_left
    · simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
    by_cases hsame : h' = lvl
    · subst hsame; cases hov : x.span.touches y.span; · simp [Ghost.pairOk, hov]
      obtain rfl := heldApart_eq (hinv.cells v hvmem).1 hx (held_of_mem_heldAt hb hcell) hov
      cases hexc : holdsExclusive ty
      · have hx' : slotExclusive ty x.sel = false :=
          Bool.eq_false_iff.mpr fun hs => by simp [slotExclusive_holds _ _ hs] at hexc
        simp only [Ghost.pairOk, hexv, hexy]; simp [Ghost.exclusiveAt, h.varTy, hx']
      · have hslot : afterSlot x.sel [] = some [] := by cases x.sel <;> rfl
        simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq]
        exact
          .inl
            (.inr
              ⟨⟨g.ctx.vars.length, ⟨h', [], true⟩⟩, by simp [Ghost.pushed, h.own hexc], by
                simp [reachesVia, hslot, List.isPrefixOf_iff_prefix]⟩)
    · have hold := hinv.pairs _ (mem_heldAt hlvl hcell hx) _ hb
      simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, hexv, hexy] at hold ⊢
      rcases hold with (h0 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hreach⟩, hex1⟩, hex2⟩) |
        ⟨l, hl, ⟨⟨⟨hh, hroot⟩, -⟩, -⟩, hex2⟩
      · exact
          .inl (.inl (by simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame] using h0))
      · exact .inl (.inr ⟨_, hown l hl hh, ⟨⟨⟨rfl, hroot⟩, hreach⟩, hex1⟩, hex2⟩)
      · have := h.access l hl (hh ▸ hm) (hh ▸ hsame) hroot; simp only [Bool.or_eq_false_iff] at this
        simp [Ghost.exclusiveAt, h.varTy, this.1] at hex2;
        simp [slotExclusive_holds _ _ hex2] at this

/-! ## Atoms -/

/-- A copy of a variable keeps the invariant: it holds no reference, or it meets `CopyOk`. -/
public theorem var_keeps (ctx : Ctx) (idx : Nat) : Keeps ctx (.atom (.var idx)) := by
  intro g st _ hgood; refine ⟨by simp [cvisits, hgood], fun out hout => ?_⟩
  have hgood := good_iff.mp hgood
  obtain ⟨t, hty⟩ := hgood.typed; obtain ⟨_, hvty, ht⟩ := bind_eq_ok hty
  obtain ⟨var, hvar, rfl⟩ := atomTy_var hvty; cases pure_eq_ok ht
  obtain ⟨targets, hb⟩ := hgood.borrowed; obtain ⟨_, hpty, hrest⟩ := bind_eq_ok hb
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hrest; obtain ⟨⟨⟩, hacc, -⟩ := bind_eq_ok hacc
  simp only [readTargets, Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar,
    Ghost.borrowCtx, rootPath, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hpty hb'
  subst hpty; simp only [Exp.eval, Atom.eval, Option.map_eq_some_iff] at hout;
  obtain ⟨v, hv, rfl⟩ := hout
  have hinv := hgood.inv.tick
  simp only [usedLevels, atomLevels, List.filterMap_cons, List.filterMap_nil] at hinv
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : level g.ctx idx < g.ctx.vars.length := by
    unfold level; omega
  have hcell : st.tick.cellAt (g.base + level g.ctx idx) = some v := cellAt_var hinv.len hidx ▸ hv
  cases hr : Lower.Ty.holdsRef var.ty <;>
    simp only [hr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Except.ok.injEq] at hb' <;>
    subst hb'
  · exact
      hinv.postRefFree hty hb
        (refFree_of_shapeOk hr (hinv.shapes _ _ v (Ghost.varTy_level hvar) hcell)) hr fun _ =>
        List.mem_append_left _
  · refine
      post_normal.mpr
        ⟨var.ty, _, hty, hb,
          CopyOk.push (lvl := level g.ctx idx)
            ⟨hinv, Ghost.varTy_level hvar, fun l hl hh =>
              List.mem_append_right _ (hh ▸ mem_heldBy hl), fun hexc => by simp [hexc, level],
              fun t ht => ?_, fun l hl hlive hne hroot =>
              access_var_ok hacc l hl (by simp [hlive]) hne hroot⟩
            hcell⟩
    exact
      (List.mem_append.mp ht).elim
        (fun ht => by
          split at ht <;> simp_all [level]; omega)
        fun ht => Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (Nat.le_of_lt hlvl)

/-- An atom keeps the invariant: a literal and `()` hold no reference, and a variable is
copied. -/
public theorem atom_keeps (ctx : Ctx) : ∀ a : Atom, Keeps ctx (.atom a)
  | .var idx => var_keeps ctx idx
  | .lit .. | .unit =>
    keeps_of_refFree_value (fun _ _ => rfl)
      (fun _ _ _ _ h => by
        simp only [Exp.eval, Atom.eval] at h; (try split at h) <;> cases h;
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun _ _ _ _ h => by
        cases h; rfl)
      (fun _ _ h => by
        obtain ⟨_, hty, h⟩ := bind_eq_ok h; simp only [Check.atomTy] at hty
        (try split at hty) <;> cases hty <;> exact ⟨_, pure_eq_ok h, rfl⟩)

end Millipede.Borrow.NoAlias

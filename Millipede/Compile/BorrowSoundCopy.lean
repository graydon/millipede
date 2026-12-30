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

mutual
/-- A type with an exclusive slot satisfies `holdsExclusive`. -/
private theorem slotExclusive_holds :
    ∀ (t : Ty) (sel : List Nat), slotExclusive t sel = true → holdsExclusive t = true
  | t, sel, h => by
    cases t <;> cases sel <;> simp_all [slotExclusive, holdsExclusive]
    exact fieldExclusive_holds _ _ _ h
/-- A field list with an exclusive slot satisfies `listHoldsExclusive`. -/
private theorem fieldExclusive_holds :
    ∀ (fields : TyList) (k : Nat) (rest : List Nat),
      fieldExclusive fields k rest = true → holdsExclusive.listHoldsExclusive fields = true
  | fields, k, rest, h => by
    cases fields <;> cases k <;> simp_all [fieldExclusive, holdsExclusive.listHoldsExclusive]
    · exact .inl (slotExclusive_holds _ _ h)
    · exact .inr (fieldExclusive_holds _ _ _ h)
end

/-- Every loan's target belongs to `heldBy loans` for its holder. -/
public theorem mem_heldBy {loans : List Loan} {l : Loan} (hl : l ∈ loans) :
    l.target ∈ heldBy loans l.holder :=
  List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩

/-- Every step list overlaps the empty step list. -/
public theorem overlap_nil_right (p : List Step) : overlap p [] = true := by
  cases p <;> simp [overlap]

/-- A reference held by a variable is one its cell holds. -/
public theorem held_of_mem_heldAt {g : Ghost} {st : State} {a : Nat × Held} {v : Val}
    (hx : a ∈ g.heldAt st) (hv : st.cellAt (g.base + a.1) = some v) : a.2 ∈ held v := by
  rcases a with ⟨h, x⟩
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
    · rw [Span.touches_comm, h.1 _ hx'] at hov
      cases hov
    · exact heldApart_eq h.2 hx' hy' hov

/-- What pushing a copy of the variable at level `lvl`, which holds references, needs.
This is proof-only evidence. -/
private structure CopyOk (g : Ghost) (st : State) (lvl : Nat) (ty : Ty) (targets : List Target) :
    Prop where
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

/-- Every reference in a copied cell is pair-compatible with every existing held reference. -/
private theorem CopyOk.pairOk_push {g : Ghost} {st : State} {lvl : Nat} {ty : Ty}
    {targets : List Target} (h : CopyOk g st lvl ty targets) :
    ∀ {v : Val},
      st.cellAt (g.base + lvl) = some v →
        ∀ x ∈ held v,
          ∀ b ∈ g.heldAt st,
            (g.pushed ⟨ty, .local, targets, v⟩).pairOk (g.liveAfter ++ [g.ctx.vars.length])
                (g.ctx.vars.length, x) b =
              true := by
  intro v hcell x hx ⟨h', y⟩ hb
  have hlt' := mem_heldAt_lt hb
  have hexv :
    ∀ x',
      (g.pushed ⟨ty, .local, targets, v⟩).exclusiveAt g.ctx.vars.length x' = g.exclusiveAt lvl x' :=
    fun _ => by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  have hexy := Ghost.exclusiveAt_pushed g ⟨ty, .local, targets, v⟩ hlt' y
  by_cases hm : h' ∈ g.liveAfter
  · by_cases hsame : h' = lvl
    · cases hsame
      cases hov : x.span.touches y.span
      · simp [Ghost.pairOk, hov]
      obtain rfl :=
        heldApart_eq (h.inv.cells v (State.cellAt_mem hcell)).1 hx (held_of_mem_heldAt hb hcell) hov
      cases hexc : holdsExclusive ty
      · have hx' : slotExclusive ty x.sel = false :=
          Bool.eq_false_iff.mpr fun hs => by simp [slotExclusive_holds _ _ hs] at hexc
        simp only [Ghost.pairOk, hexv, hexy]
        simp [Ghost.exclusiveAt, h.varTy, hx']
      · have hslot : afterSlot x.sel [] = some [] := by cases x.sel <;> rfl
        simp only [Ghost.pairOk, Bool.or_eq_true, Ghost.linked_iff]
        exact
          .inl
            (.inr
              ⟨⟨g.ctx.vars.length, ⟨lvl, [], true⟩⟩, by simp [Ghost.pushed, h.own hexc], rfl, rfl,
                by simp [reachesVia, hslot, List.isPrefixOf_iff_prefix], .inl rfl, .inl rfl⟩)
    · have hold := h.inv.pairs _ (mem_heldAt (Ghost.varTy_lt h.varTy) ⟨v, hcell, hx⟩) _ hb
      simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true, hexv, hexy] at hold ⊢
      rcases hold with (h0 | ⟨l, hl, link⟩) | ⟨l, hl, link⟩
      · exact
          .inl (.inl (by simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame] using h0))
      · exact
          .inl
            (.inr
              ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.inherits l hl link.holder],
                rfl, link.targetRoot, link.reaches, by simpa [hexv] using link.holderExcl, by
                simpa [hexy] using link.targetExcl⟩)
      · have hacc := h.access l hl (by grind [link.holder]) (by grind [link.holder]) link.targetRoot
        simp only [Bool.or_eq_false_iff] at hacc
        have hte := link.targetExcl
        simp [Ghost.exclusiveAt, h.varTy, hacc.1] at hte
        simp [slotExclusive_holds _ _ hte] at hacc
  · simp [Ghost.pairOk, hm, Nat.ne_of_lt hlt']

/-- Pushing a copy of the cell of a variable that holds references keeps the invariant. -/
private theorem CopyOk.push {g : Ghost} {st : State} {lvl : Nat} {ty : Ty} {targets : List Target}
    (h : CopyOk g st lvl ty targets) :
    ∀ {v : Val},
      st.cellAt (g.base + lvl) = some v →
        (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  intro v hcell
  have hlvl := Ghost.varTy_lt h.varTy
  have hdown := h.inv.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  exact
    Ghost.Inv.push (p := ⟨ty, .local, targets, v⟩)
      ⟨h.inv, fun _ hx _ => by grind,
        pointsBelow_mono (a := g.base + lvl) (by grind [h.inv.len]) v
          (by simpa [hcell] using hdown (g.base + lvl) (by grind [h.inv.len])),
        (h.inv.cells v (State.cellAt_mem hcell)).1, (h.inv.cells v (State.cellAt_mem hcell)).2,
        h.inv.shapes lvl ty v h.varTy hcell, h.rooted, fun x hx =>
        Ghost.covered_of_map (h.inv.covered _ (mem_heldAt hlvl ⟨v, hcell, hx⟩))
          ⟨rfl, by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy], fun l hl hh _ =>
            by simp [Ghost.pushed, h.inherits l hl hh]⟩,
        h.pairOk_push hcell⟩

/-! ## Atoms -/

/-- A copy of a variable keeps the invariant: it holds no reference, or it meets `CopyOk`. -/
public theorem var_keeps (ctx : Ctx) (idx : Nat) : Keeps ctx (.atom (.var idx)) := by
  refine keeps_one (fun _ _ => rfl) fun g st out _ hgood hout => ?_
  obtain ⟨t, hty⟩ := hgood.typed
  obtain ⟨_, hvty, ht⟩ := bind_eq_ok hty
  obtain ⟨var, hvar, rfl⟩ := atomTy_var hvty
  cases pure_eq_ok ht
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨_, hpty, hrest⟩ := bind_eq_ok hb
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hrest
  obtain ⟨⟨⟩, hacc, -⟩ := bind_eq_ok hacc
  simp only [readTargets, Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar,
    Ghost.borrowCtx, rootPath, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hpty hb'
  subst hpty
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hinv := hgood.inv.tick
  simp only [usedLevels, atomLevels, List.filterMap_cons, List.filterMap_nil] at hinv
  have hidx := (List.getElem?_eq_some_iff.mp hvar).1
  have hcell : st.tick.cellAt (g.base + level g.ctx idx) = some v := by
    rwa [cellAt_var hinv.len hidx]
  cases hr : Lower.Ty.holdsRef var.ty <;>
    simp only [hr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Except.ok.injEq] at hb' <;>
    subst hb'
  · exact
      RefFreePost.post
        ⟨hinv, fun _ => List.mem_append_left _, ⟨var.ty, hty, hr⟩, hb,
          refFree_of_shapeOk hr (hinv.shapes _ _ v (Ghost.varTy_level hvar) hcell)⟩
  · refine
      post_normal.mpr
        ⟨var.ty, _, hty, hb,
          CopyOk.push
            ⟨hinv, Ghost.varTy_level hvar, fun l hl hh =>
              List.mem_append_right _ (by simpa [level, hh] using mem_heldBy hl), fun hexc => by
              simp [hexc, level], fun t ht => ?_, fun l hl hlive hne hroot =>
              access_var_ok hacc l hl (by simp [hlive]) hne hroot⟩
            hcell⟩
    rcases List.mem_append.mp ht with ht | ht
    · split at ht <;> grind [level]
    · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (by grind [level])

/-- An atom keeps the invariant: a literal and `()` hold no reference, and a variable is
copied. -/
public theorem atom_keeps (ctx : Ctx) : ∀ a : Atom, Keeps ctx (.atom a)
  | .var idx => var_keeps ctx idx
  | .lit .. | .unit =>
    keeps_of_refFree_value (fun _ _ => rfl)
      (fun _g _st _out _good h => by
        simp only [Exp.eval, Atom.eval] at h
        (try split at h) <;> cases h
        exact ⟨rfl, _, rfl, rfl⟩)
      (fun _c _loans _live _t => pure_eq_ok)
      (fun _ _ h => by
        obtain ⟨_, hty, h⟩ := bind_eq_ok h
        simp only [Check.atomTy] at hty
        (try split at hty) <;> cases hty <;> exact ⟨_, pure_eq_ok h, rfl⟩)

end Millipede.Borrow.NoAlias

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

/-- The top variable pushed by `Ghost.value` has the pushed type. -/
public theorem Ghost.varTy_value_top (g : Ghost) (ty : Ty) (targets : List Target) :
    (g.value ty targets).varTy g.ctx.vars.length = some ty := by
  simp [Ghost.value, Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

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

/-- Data identifying a variable copy being pushed, holding the source level, type, and inherited
targets. This is data. -/
public structure CopySpec where
  /-- the level of the copied variable -/
  lvl : Nat
  /-- the type of the copied variable -/
  ty : Ty
  /-- the places the copy points at -/
  targets : List Target

/-- What pushing a copy of the variable at level `spec.lvl`, which holds references, needs.
This is proof-only evidence. -/
public structure CopyOk (g : Ghost) (st : State) (spec : CopySpec) : Prop where
  /-- the invariant at the copy, with the copied variable live -/
  inv : g.Inv (g.liveAfter ++ [spec.lvl]) st
  /-- the copied variable is in scope and has the type -/
  varTy : g.varTy spec.lvl = some spec.ty
  /-- the copy points where the variable's loans point -/
  inherits : ∀ l ∈ g.loans, l.holder = spec.lvl → l.target ∈ spec.targets
  /-- the copy borrows the variable exclusively when the variable is exclusive -/
  own : holdsExclusive spec.ty = true → ⟨spec.lvl, [], true⟩ ∈ spec.targets
  /-- the places the copy points at are rooted at old variables -/
  rooted : ∀ t ∈ spec.targets, t.root ≤ g.ctx.vars.length
  /-- no live loan of another holder conflicts with the copy -/
  access :
    ∀ l ∈ g.loans,
      l.holder ∈ g.liveAfter →
        l.holder ≠ spec.lvl →
        l.target.root = spec.lvl → (l.target.exclusive || holdsExclusive spec.ty) = false

/-- Every reference in a copied cell is pair-compatible with every existing held reference. -/
private theorem CopyOk.pairOk_push {g : Ghost} {st : State} {spec : CopySpec} (h : CopyOk g st spec)
    {v : Val} (hcell : st.cellAt (g.base + spec.lvl) = some v) :
    ∀ x ∈ held v,
      ∀ b ∈ g.heldAt st,
        (g.pushed ⟨spec.ty, .local, spec.targets, v⟩).pairOk (g.liveAfter ++ [g.ctx.vars.length])
            (g.ctx.vars.length, x) b =
          true := by
  intro x hx ⟨h', y⟩ hb
  have hlvl : spec.lvl < g.ctx.vars.length := Ghost.varTy_lt h.varTy
  have hvmem : v ∈ st.cells := by
    unfold State.cellAt at hcell
    split at hcell
    · exact List.mem_of_getElem? hcell
    · cases hcell
  have hown :
    ∀ l ∈ g.loans,
      l.holder = spec.lvl →
        ⟨g.ctx.vars.length, l.target⟩ ∈ (g.pushed ⟨spec.ty, .local, spec.targets, v⟩).loans :=
    fun l hl hh => by simp [Ghost.pushed, h.inherits l hl hh]
  have hexv :
    ∀ x',
      (g.pushed ⟨spec.ty, .local, spec.targets, v⟩).exclusiveAt g.ctx.vars.length x' =
        g.exclusiveAt spec.lvl x' :=
    fun _ => by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
  have hexy := Ghost.exclusiveAt_pushed g ⟨spec.ty, .local, spec.targets, v⟩ hlt' y
  by_cases hm : h' ∈ g.liveAfter
  rotate_left
  · simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
  by_cases hsame : h' = spec.lvl
  · subst hsame
    cases hov : x.span.touches y.span
    · simp [Ghost.pairOk, hov]
    obtain rfl := heldApart_eq (h.inv.cells v hvmem).1 hx (held_of_mem_heldAt hb hcell) hov
    cases hexc : holdsExclusive spec.ty
    · have hx' : slotExclusive spec.ty x.sel = false :=
        Bool.eq_false_iff.mpr fun hs => by simp [slotExclusive_holds _ _ hs] at hexc
      simp only [Ghost.pairOk, hexv, hexy]
      simp [Ghost.exclusiveAt, h.varTy, hx']
    · have hslot : afterSlot x.sel [] = some [] := by cases x.sel <;> rfl
      simp only [Ghost.pairOk, Bool.or_eq_true, Ghost.linked_iff]
      refine
        .inl
          (.inr ⟨⟨g.ctx.vars.length, ⟨spec.lvl, [], true⟩⟩, by simp [Ghost.pushed, h.own hexc], ?_⟩)
      exact ⟨rfl, rfl, by simp [reachesVia, hslot, List.isPrefixOf_iff_prefix], .inl rfl, .inl rfl⟩
  · have hold := h.inv.pairs _ (mem_heldAt ⟨hlvl, v, hcell, hx⟩) _ hb
    simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true, hexv, hexy] at hold ⊢
    rcases hold with (h0 | ⟨l, hl, link⟩) | ⟨l, hl, link⟩
    · exact
        .inl (.inl (by simpa [hm, show g.ctx.vars.length ≠ h' by omega, Ne.symm hsame] using h0))
    · refine .inl (.inr ⟨⟨g.ctx.vars.length, l.target⟩, hown l hl link.holder, ?_⟩)
      exact
        ⟨rfl, link.targetRoot, link.reaches, by simpa [hexv] using link.holderExcl, by
          simpa [hexy] using link.targetExcl⟩
    · have hne : l.holder ≠ spec.lvl := by
        rw [link.holder]
        exact hsame
      have hlive : l.holder ∈ g.liveAfter := by
        rw [link.holder]
        exact hm
      have hacc := h.access l hl hlive hne link.targetRoot
      simp only [Bool.or_eq_false_iff] at hacc
      have hte := link.targetExcl
      simp [Ghost.exclusiveAt, h.varTy, hacc.1] at hte
      simp [slotExclusive_holds _ _ hte] at hacc

/-- Pushing a copy of the cell of a variable that holds references keeps the invariant. -/
public theorem CopyOk.push {g : Ghost} {st : State} {spec : CopySpec} (h : CopyOk g st spec)
    {v : Val} (hcell : st.cellAt (g.base + spec.lvl) = some v) :
    (g.value spec.ty spec.targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  show (g.pushed ⟨spec.ty, .local, spec.targets, v⟩).Inv _ _
  have hinv := h.inv
  have hlen := hinv.len
  have hlvl : spec.lvl < g.ctx.vars.length := Ghost.varTy_lt h.varTy
  have hvmem : v ∈ st.cells := by
    unfold State.cellAt at hcell
    split at hcell
    · exact List.mem_of_getElem? hcell
    · cases hcell
  have hdown := hinv.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  have hvalDown : pointsBelow (g.base + spec.lvl) v = true := by
    have hd := hdown (g.base + spec.lvl) (by omega)
    rw [hcell] at hd
    exact hd
  refine
    Ghost.Inv.push (p := ⟨spec.ty, .local, spec.targets, v⟩)
      { old := hinv
        liveSub := fun _ hx _ => by
          simp at hx ⊢
          exact hx.imp_right (by omega)
        down := pointsBelow_mono (by omega) v hvalDown
        apart := (hinv.cells v hvmem).1
        pointsAt := (hinv.cells v hvmem).2
        shape := hinv.shapes spec.lvl spec.ty v h.varTy hcell
        scope := h.rooted
        covered := fun x hx => ?_
        pairs := h.pairOk_push hcell }
  have hexv :
    (g.pushed ⟨spec.ty, .local, spec.targets, v⟩).exclusiveAt g.ctx.vars.length x =
      g.exclusiveAt spec.lvl x := by
    simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, h.varTy]
  rw [Ghost.covered_iff]
  refine (Ghost.covered_iff.mp (hinv.covered _ (mem_heldAt ⟨hlvl, v, hcell, hx⟩))).imp_right ?_
  intro ⟨l, hl, cover⟩
  refine ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.inherits l hl cover.holder], ?_⟩
  exact ⟨rfl, cover.root, cover.steps, by simpa [hexv] using cover.exclusive⟩

/-! ## Atoms -/

/-- A copy of a variable keeps the invariant: it holds no reference, or it meets `CopyOk`. -/
public theorem var_keeps (ctx : Ctx) (idx : Nat) : Keeps ctx (.atom (.var idx)) := by
  intro g st _ hgood
  refine ⟨by simp [cvisits, hgood], fun out hout => ?_⟩
  have hgood := good_iff.mp hgood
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
  simp only [Exp.eval, Atom.eval, Option.map_eq_some_iff] at hout
  obtain ⟨v, hv, rfl⟩ := hout
  have hinv := hgood.inv.tick
  simp only [usedLevels, atomLevels, List.filterMap_cons, List.filterMap_nil] at hinv
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : level g.ctx idx < g.ctx.vars.length := by
    unfold level
    omega
  have hcell : st.tick.cellAt (g.base + level g.ctx idx) = some v := by
    rw [cellAt_var hinv.len hidx]
    exact hv
  cases hr : Lower.Ty.holdsRef var.ty <;>
    simp only [hr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Except.ok.injEq] at hb' <;>
    subst hb'
  · exact
      hinv.postRefFree (res := ⟨.atom (.var idx), var.ty, v⟩)
        ⟨hty, hb, refFree_of_shapeOk hr (hinv.shapes _ _ v (Ghost.varTy_level hvar) hcell), hr,
          fun _ => List.mem_append_left _⟩
  · refine
      post_normal.mpr
        ⟨var.ty, _, hty, hb, CopyOk.push (spec := ⟨level g.ctx idx, var.ty, _⟩) ?_ hcell⟩
    refine
      ⟨hinv, Ghost.varTy_level hvar, fun l hl hh => ?_, fun hexc => by simp [hexc, level],
        fun t ht => ?_, fun l hl hlive hne hroot =>
        access_var_ok hacc l hl (by simp [hlive]) hne hroot⟩
    · dsimp only at hh ⊢
      have hh' :
        l.holder =
          level
            { g.ctx with
              inLoop := false, callable := [] }
            idx := by
        simpa [level] using hh
      rw [← hh']
      exact List.mem_append_right _ (mem_heldBy hl)
    · rcases List.mem_append.mp ht with ht | ht
      · split at ht <;> simp_all [level]
        omega
      · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) ht) (Nat.le_of_lt hlvl)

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
      (fun _c _loans _live _t h => by
        cases h
        rfl)
      (fun _c _t h => by
        obtain ⟨_, hty, h⟩ := bind_eq_ok h
        simp only [Check.atomTy] at hty
        (try split at hty) <;> cases hty <;> exact ⟨_, pure_eq_ok h, rfl⟩)

end Millipede.Borrow.NoAlias

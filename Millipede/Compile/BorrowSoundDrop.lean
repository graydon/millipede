module

public import Millipede.Compile.BorrowSoundCall

/-!
# Dropping a variable from under a value

A `let` and the arm of an enum `match` bind a variable, run a term with it in scope, and drop it
when the term finishes. When the term finishes normally its value is pushed above the variable,
so the variable is dropped from under the value: the value's cell moves down one level and the
variable's cell and loans go. `Ghost.Inv.drop` proves that this keeps the invariant when the
value holds no reference into the dropped cell, the places the value points at keep those not
rooted at the dropped variable, and the old loans' holders are older than the dropped
variable, which the invariant's scope of loans gives.

`pairOk_move` is the step that carries one pair of references from the state with the variable
to the state without it, where the holders' levels may change.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- A pair of references that is fine in one state of the checker is fine in another where its
holders may have other levels, when the two holders stay apart, are live in the second state
only if they are in the first, have the same exclusiveness, and each link of the first is a
link of the second. -/
theorem Ghost.pairOk_move {g g' : Ghost} {live live' : List Nat} {h1 h2 h1' h2' : Nat}
    {x1 x2 : Held} (h : g.pairOk live (h1, x1) (h2, x2) = true)
    (hne : h1' ≠ h2' → h1 ≠ h2) (hlive : h1' ∈ live' → h2' ∈ live' → h1 ∈ live ∧ h2 ∈ live)
    (hex1 : g'.exclusiveAt h1' x1 = g.exclusiveAt h1 x1)
    (hex2 : g'.exclusiveAt h2' x2 = g.exclusiveAt h2 x2)
    (hl1 : g.linked h1 h2 x1 x2 = true → g'.linked h1' h2' x1 x2 = true)
    (hl2 : g.linked h2 h1 x2 x1 = true → g'.linked h2' h1' x2 x1 = true) :
    g'.pairOk live' (h1', x1) (h2', x2) = true := by
  simp only [Ghost.pairOk, Bool.or_eq_true] at h ⊢
  rcases h with (h0 | hl) | hl
  · left; left
    rw [hex1, hex2]
    by_cases hn : h1' = h2'
    · simp [hn]
    · have hn' := hne hn
      by_cases hm1 : h1' ∈ live' <;> by_cases hm2 : h2' ∈ live'
      · obtain ⟨hm1', hm2'⟩ := hlive hm1 hm2
        simp_all
      all_goals simp_all
  · exact .inl (.inr (hl1 hl))
  · exact .inr (hl2 hl)

/-- A link whose loan is carried to a holder at another level, with a place that is kept, and
the same exclusiveness, is a link in the second state. -/
theorem Ghost.linked_move {g g' : Ghost} {h h' hb : Nat} {x y : Held}
    (hl : g.linked h hb x y = true)
    (hloans : ∀ l ∈ g.loans, l.holder = h → l.target.root = hb → ⟨h', l.target⟩ ∈ g'.loans)
    (hex : g'.exclusiveAt h' x = g.exclusiveAt h x)
    (hey : g'.exclusiveAt hb y = g.exclusiveAt hb y) : g'.linked h' hb x y = true := by
  simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, hex, hey] at hl ⊢
  obtain ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, he1⟩, he2⟩⟩ := hl
  exact ⟨_, hloans l hl hh hr, ⟨⟨⟨⟨rfl, hr⟩, hreach⟩, he1⟩, he2⟩⟩

/-- A variable dropped from under a value: the state below both, the dropped variable, the
value, and the places the value points at after the drop. This is data. -/
structure Drop where
  /-- the state below the dropped variable -/
  st : State
  /-- the dropped variable, its value and its loans -/
  dropped : Pushed
  /-- the value pushed above it, and the places it points at before the drop -/
  value : Pushed
  /-- the places the value points at after the drop -/
  targets : List Target

/-- What dropping a variable from under a value needs. This is proof-only evidence. -/
structure DropOk (g : Ghost) (d : Drop) (live live' : List Nat) : Prop where
  /-- the invariant with the dropped variable and the value -/
  inv : ((g.pushed d.dropped).pushed d.value).Inv live ((d.st.push d.dropped.v).push d.value.v)
  /-- the old loans' holders are older than the dropped variable -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length
  /-- the value holds no reference into the dropped variable's cell -/
  noRef : ∀ x ∈ held d.value.v, x.span.path.root ≠ d.st.cells.length
  /-- the places the value points at that are not rooted at the dropped variable are kept -/
  keep : ∀ t ∈ d.value.targets, t.root ≠ g.ctx.vars.length → t ∈ d.targets
  /-- the kept places are rooted at older variables -/
  rooted : ∀ t ∈ d.targets, t.root ≤ g.ctx.vars.length
  /-- an old variable live after the drop was live before it, and the value is live after the
  drop only if it was before -/
  live : ∀ h ∈ live', (h < g.ctx.vars.length → h ∈ live) ∧
    (h = g.ctx.vars.length → g.ctx.vars.length + 1 ∈ live)

/-- Dropping a variable from under a value keeps the invariant. -/
theorem Ghost.Inv.drop {g : Ghost} {d : Drop} {live live' : List Nat} (h : DropOk g d live live') :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).Inv live'
      (d.st.push d.value.v) := by
  -- the names of the two states of the checker and of the store
  have hold := h.inv
  have hlen0 : (d.st.push d.dropped.v).cells.length =
      ((g.pushed d.dropped)).base + (g.pushed d.dropped).ctx.vars.length := by
    have := hold.len
    simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at this ⊢
    omega
  have hlen : d.st.cells.length = g.base + g.ctx.vars.length := by
    simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen0
    omega
  have hcell1 : ∀ lvl, lvl < d.st.cells.length →
      ((d.st.push d.dropped.v).push d.value.v).cellAt lvl = d.st.cellAt lvl := by
    intro lvl hl
    rw [cellAt_push, cellAt_push]
    simp [State.push, show lvl ≠ d.st.cells.length + 1 by omega,
      show lvl ≠ d.st.cells.length by omega]
  have hcellv : ((d.st.push d.dropped.v).push d.value.v).cellAt (d.st.cells.length + 1) =
      some d.value.v := by
    rw [cellAt_push]; simp [State.push]
  have hcell1' : ∀ lvl, lvl < d.st.cells.length → (d.st.push d.value.v).cellAt lvl =
      d.st.cellAt lvl := by
    intro lvl hl
    rw [cellAt_push]; simp [show lvl ≠ d.st.cells.length by omega]
  have hcellv' : (d.st.push d.value.v).cellAt d.st.cells.length = some d.value.v := by
    rw [cellAt_push]; simp
  have hheldOld : ((g.pushed d.dropped).pushed d.value).heldAt
      ((d.st.push d.dropped.v).push d.value.v) =
      (g.heldAt d.st ++ (held d.dropped.v).map (g.ctx.vars.length, ·)) ++
        (held d.value.v).map (g.ctx.vars.length + 1, ·) := by
    have h1 : ((g.pushed d.dropped).pushed d.value).heldAt
        ((d.st.push d.dropped.v).push d.value.v) =
        ((g.pushed d.dropped).pushVar d.value.ty d.value.binder).heldAt
          ((d.st.push d.dropped.v).push d.value.v) := rfl
    rw [h1, Ghost.heldAt_push _ _ hlen0]
    have h2 : (g.pushed d.dropped).heldAt (d.st.push d.dropped.v) =
        (g.pushVar d.dropped.ty d.dropped.binder).heldAt (d.st.push d.dropped.v) := rfl
    rw [h2, Ghost.heldAt_push _ _ hlen]
    rfl
  have hheldNew : (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
      (d.st.push d.value.v) = g.heldAt d.st ++ (held d.value.v).map (g.ctx.vars.length, ·) :=
    Ghost.heldAt_push (g := g) d.value.ty d.value.binder hlen
  -- the value's references point below the dropped cell
  have hvmem : d.value.v ∈ ((d.st.push d.dropped.v).push d.value.v).cells := by simp [State.push]
  have hvroot : ∀ x ∈ held d.value.v, x.span.path.root < d.st.cells.length := by
    intro x hx
    have hd := hold.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
    have := hd (d.st.cells.length + 1) (by simp [State.push])
    rw [hcellv] at this
    have := held_root_lt _ this x hx
    have := h.noRef x hx
    omega
  -- the old variables' types and exclusiveness are as they were
  have hvarOld : ∀ hh, hh < g.ctx.vars.length →
      ((g.pushed d.dropped).pushed d.value).varTy hh = g.varTy hh := by
    intro hh hl
    have h1 := Ghost.varTy_pushVar (g.pushed d.dropped) d.value.ty d.value.binder
      (h := hh) (by simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push]; omega)
    have h2 := Ghost.varTy_pushVar g d.dropped.ty d.dropped.binder hl
    exact h1.trans h2
  have hvarNew : ∀ hh, hh < g.ctx.vars.length →
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).varTy hh = g.varTy hh :=
    fun hh hl => Ghost.varTy_pushVar g d.value.ty d.value.binder hl
  have hvarTop : ((g.pushed d.dropped).pushed d.value).varTy (g.ctx.vars.length + 1) =
      some d.value.ty := by
    have := Ghost.varTy_pushed_top (g.pushed d.dropped) d.value
    simpa [Ghost.pushed, Ghost.pushVar, Check.Ctx.push] using this
  have hexOld : ∀ hh x, hh < g.ctx.vars.length →
      ((g.pushed d.dropped).pushed d.value).exclusiveAt hh x = g.exclusiveAt hh x := by
    intro hh x hl; simp only [Ghost.exclusiveAt, hvarOld hh hl]
  have hexNew : ∀ hh x, hh < g.ctx.vars.length →
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt hh x =
        g.exclusiveAt hh x := by
    intro hh x hl; simp only [Ghost.exclusiveAt, hvarNew hh hl]
  have hexTop : ∀ x,
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt
        g.ctx.vars.length x =
      ((g.pushed d.dropped).pushed d.value).exclusiveAt (g.ctx.vars.length + 1) x := by
    intro x
    simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hvarTop]
  -- the loans of the old holders and of the value
  have hloanOld : ∀ l ∈ ((g.pushed d.dropped).pushed d.value).loans,
      l.holder < g.ctx.vars.length → l ∈ g.loans := by
    intro l hl hlt
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl
    rcases hl with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | hl
    · exact absurd hlt (by simp)
    · exact absurd hlt (by simp)
    · exact hl
  have hloanNew : ∀ l ∈ g.loans, l ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets,
      d.value.v⟩).loans := by
    intro l hl; simp [Ghost.pushed, hl]
  have hloanTop : ∀ l ∈ ((g.pushed d.dropped).pushed d.value).loans,
      l.holder = g.ctx.vars.length + 1 → l.target.root ≠ g.ctx.vars.length →
      (⟨g.ctx.vars.length, l.target⟩ : Loan) ∈
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).loans := by
    intro l hl hh hr
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl ⊢
    rcases hl with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | hl
    · exact .inl ⟨t, h.keep t ht hr, rfl⟩
    · simp at hh
    · have := h.scope l hl; omega
  have hscopeOld := hold.scope
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]
    omega
  · -- references point down
    have hd := hold.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    simp only [State.push, List.length_cons] at hl
    by_cases heq : lvl = d.st.cells.length
    · subst heq
      rw [hcellv']
      exact pointsBelow_of_held hvroot
    · have := hd lvl (by simp [State.push]; omega)
      rwa [hcell1 lvl (by omega), ← hcell1' lvl (by omega)] at this
  · intro lvl hl
    have := hold.targets lvl hl
    have hlt : lvl < d.st.cells.length := by
      simp [Ghost.pushed, Ghost.pushVar] at hl; omega
    rwa [hcell1 lvl hlt, ← hcell1' lvl hlt] at this
  · intro w hw
    simp only [State.push, List.mem_cons] at hw
    rcases hw with rfl | hw
    · obtain ⟨hapart, hpoint⟩ := hold.cells _ hvmem
      refine ⟨hapart, fun x hx => ?_⟩
      have := hpoint x hx
      rwa [hcell1 _ (hvroot x hx), ← hcell1' _ (hvroot x hx)] at this
    · obtain ⟨hapart, hpoint⟩ := hold.cells w (by simp [State.push, hw])
      refine ⟨hapart, fun x hx => ?_⟩
      obtain ⟨lw, hlw, hcw⟩ := State.mem_cells hw
      have hd := hold.down
      simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
      have hb := hd lw (by simp [State.push]; omega)
      rw [hcell1 lw hlw, hcw] at hb
      have hroot := held_root_lt w hb x hx
      have := hpoint x hx
      rwa [hcell1 _ (by omega), ← hcell1' _ (by omega)] at this
  · -- the shapes of the variables
    intro hv t w ht hw
    have hlt := Ghost.varTy_lt ht
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons] at hlt
    have hb : (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).base = g.base := rfl
    rw [hb] at hw
    by_cases hold' : hv < g.ctx.vars.length
    · rw [hvarNew hv hold'] at ht
      rw [hcell1' _ (by omega)] at hw
      exact hold.shapes hv t w (by rw [hvarOld hv hold']; exact ht)
        (by rw [show ((g.pushed d.dropped).pushed d.value).base = g.base from rfl,
          hcell1 _ (by omega)]; exact hw)
    · have heq : hv = g.ctx.vars.length := by omega
      subst heq
      rw [Ghost.varTy_pushed_top] at ht
      cases ht
      rw [← hlen, hcellv'] at hw
      cases hw
      exact hold.shapes _ _ _ hvarTop (by
        rw [show ((g.pushed d.dropped).pushed d.value).base = g.base from rfl,
          show g.base + (g.ctx.vars.length + 1) = d.st.cells.length + 1 by omega, hcellv])
  · -- the loans' scope
    intro l hl
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl ⊢
    rcases hl with ⟨t, ht, rfl⟩ | hl
    · exact ⟨Nat.lt_succ_self _, h.rooted t ht⟩
    · have h1 := h.scope l hl
      have h2 := hscopeOld l (by simp [Ghost.pushed, hl])
      exact ⟨by omega, h2.2⟩
  · -- coverage
    intro a ha
    rw [hheldNew, List.mem_append] at ha
    rcases ha with ha | ha
    · have hlt := mem_heldAt_lt ha
      have := hold.covered a (by rw [hheldOld]; simp [ha])
      exact Ghost.covered_restrict (g := g.pushed ⟨_, _, d.targets, _⟩) this rfl
        (fun l hl hh => hloanNew l (hloanOld l hl (hh ▸ hlt)))
        ((hexOld _ _ hlt).trans (hexNew _ _ hlt).symm)
    · simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have hc := hold.covered (g.ctx.vars.length + 1, x) (by rw [hheldOld]; simp [hx])
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hc ⊢
      rw [hexTop]
      rcases hc with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hex⟩⟩
      · exact .inl h1
      · refine .inr ⟨_, hloanTop l hl hh ?_, ⟨⟨⟨rfl, hroot⟩, hsteps⟩, hex⟩⟩
        intro hr
        have := h.noRef x hx
        have hb : ((g.pushed d.dropped).pushed d.value).base = g.base := rfl
        rw [hb, hr] at hroot
        omega
  · -- pairs
    have hcase : ∀ a ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
        (d.st.push d.value.v), (a.1 < g.ctx.vars.length ∧ a ∈ g.heldAt d.st) ∨
          (a.1 = g.ctx.vars.length ∧ a.2 ∈ held d.value.v) := by
      intro a ha
      rw [hheldNew, List.mem_append] at ha
      rcases ha with ha | ha
      · exact .inl ⟨mem_heldAt_lt ha, ha⟩
      · simp only [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        exact .inr ⟨rfl, hx⟩
    -- the level a pair's holder had before the drop
    let before : Nat → Nat := fun hh => if hh = g.ctx.vars.length then hh + 1 else hh
    have hmemOld : ∀ a ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
        (d.st.push d.value.v),
        (before a.1, a.2) ∈ ((g.pushed d.dropped).pushed d.value).heldAt
          ((d.st.push d.dropped.v).push d.value.v) := by
      intro a ha
      rw [hheldOld]
      rcases hcase a ha with ⟨hlt, ha⟩ | ⟨heq, hx⟩
      · simp [before, show a.1 ≠ g.ctx.vars.length by omega, ha]
      · simp [before, heq, hx]
    have hexMove : ∀ a ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
        (d.st.push d.value.v),
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt a.1 a.2 =
          ((g.pushed d.dropped).pushed d.value).exclusiveAt (before a.1) a.2 := by
      intro a ha
      rcases hcase a ha with ⟨hlt, _⟩ | ⟨heq, _⟩
      · simp only [before, show a.1 ≠ g.ctx.vars.length by omega, ↓reduceIte]
        exact (hexNew _ _ hlt).trans (hexOld _ _ hlt).symm
      · simp only [before, heq, ↓reduceIte]
        exact hexTop _
    -- a link of the old state between the two holders is a link of the new one
    have hlinkMove : ∀ a ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
        (d.st.push d.value.v), ∀ b ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets,
        d.value.v⟩).heldAt (d.st.push d.value.v), a.1 ≠ b.1 →
        ((g.pushed d.dropped).pushed d.value).linked (before a.1) (before b.1) a.2 b.2 = true →
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).linked a.1 b.1 a.2 b.2 =
          true := by
      intro a ha b hb hab hl
      rcases hcase b hb with ⟨hltb, _⟩ | ⟨heqb, _⟩
      · -- a loan on an old variable
        have hbb : before b.1 = b.1 := by simp [before, show b.1 ≠ g.ctx.vars.length by omega]
        rw [hbb] at hl
        rcases hcase a ha with ⟨hlta, _⟩ | ⟨heqa, _⟩
        · have hba : before a.1 = a.1 := by
            simp [before, show a.1 ≠ g.ctx.vars.length by omega]
          rw [hba] at hl
          refine Ghost.linked_move hl (fun l hl' hh _ => ?_) ?_ ?_
          · have := hloanNew l (hloanOld l hl' (hh ▸ hlta))
            rw [← hh]; exact this
          · exact (hexNew _ _ hlta).trans (hexOld _ _ hlta).symm
          · exact (hexNew _ _ hltb).trans (hexOld _ _ hltb).symm
        · have hba : before a.1 = g.ctx.vars.length + 1 := by simp [before, heqa]
          rw [hba] at hl
          rw [heqa]
          refine Ghost.linked_move hl (fun l hl' hh hr => hloanTop l hl' hh (by omega)) ?_ ?_
          · exact hexTop _
          · exact (hexNew _ _ hltb).trans (hexOld _ _ hltb).symm
      · -- no old loan is on the value, which is younger than every old holder
        exfalso
        have hbb : before b.1 = g.ctx.vars.length + 1 := by simp [before, heqb]
        rw [hbb] at hl
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl', ⟨⟨⟨⟨hh, hr⟩, _⟩, _⟩, _⟩⟩ := hl
        have hsc := hscopeOld l hl'
        have hhl : l.holder ≤ g.ctx.vars.length + 1 := by
          simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hsc; omega
        rcases hcase a ha with ⟨hlta, _⟩ | ⟨heqa, _⟩
        · have : before a.1 = a.1 := by simp [before, show a.1 ≠ g.ctx.vars.length by omega]
          omega
        · exact hab (heqa.trans heqb.symm)
    intro a ha b hb
    by_cases hab : a.1 = b.1
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at hab
      subst hab
      simp [Ghost.pairOk]
    · have hbefore : ∀ c ∈ (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).heldAt
          (d.st.push d.value.v), c.1 ∈ live' → before c.1 ∈ live := by
        intro c hc hm
        have := h.live c.1 hm
        rcases hcase c hc with ⟨hlt, _⟩ | ⟨heq, _⟩
        · simp only [before, show c.1 ≠ g.ctx.vars.length by omega, ↓reduceIte]
          exact this.1 hlt
        · simp only [before, heq, ↓reduceIte]
          exact this.2 heq
      have hinj : before a.1 ≠ before b.1 := by
        rcases hcase a ha with ⟨hlta, _⟩ | ⟨heqa, _⟩ <;>
          rcases hcase b hb with ⟨hltb, _⟩ | ⟨heqb, _⟩ <;> simp only [before] <;>
          (try split) <;> (try split) <;> omega
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      exact Ghost.pairOk_move (hold.pairs _ (hmemOld _ ha) _ (hmemOld _ hb)) (fun _ => hinj)
        (fun h1 h2 => ⟨hbefore _ ha h1, hbefore _ hb h2⟩) (hexMove _ ha) (hexMove _ hb)
        (hlinkMove _ ha _ hb hab) (hlinkMove _ hb _ ha (Ne.symm hab))

end Millipede.Borrow.NoAlias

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
  simp only [Ghost.pairOk, Bool.or_eq_true, hex1, hex2] at h ⊢
  grind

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

/-- `Borrow.escape` keeps every place not rooted at the variable going out of scope. -/
theorem escape_keep {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) : ∀ x ∈ targets, x.root ≠ lvl → x ∈ t := by
  unfold escape at h
  split at h
  · cases h; intro x hx _; exact hx
  · split at h
    · cases h; intro x hx hne; simp [List.mem_filter, hx, hne]
    · cases h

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

/-- What dropping a variable from under a value needs, with the variables `live` live after
it besides the value. This is proof-only evidence. -/
structure DropOk (g : Ghost) (d : Drop) (live : List Nat) : Prop where
  /-- the invariant with the dropped variable and the value, the value live -/
  inv : ((g.pushed d.dropped).pushed d.value).Inv (live ++ [g.ctx.vars.length + 1])
    ((d.st.push d.dropped.v).push d.value.v)
  /-- the old loans' holders are older than the dropped variable -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length
  /-- the places the value points at pass `Borrow.escape` at the dropped variable, and those it
  keeps are among the kept places -/
  escape : ∃ what t, escape g.ctx.vars.length d.dropped.ty what d.value.targets = .ok t ∧
    ∀ x ∈ t, x ∈ d.targets
  /-- the kept places are rooted at older variables -/
  rooted : ∀ t ∈ d.targets, t.root ≤ g.ctx.vars.length

/-- Dropping a variable from under a value keeps the invariant: popping the value and the
variable gives the invariant below both, and pushing the value back with the kept places gives
it after the drop, by `Ghost.Inv.push`, whose conditions on the value hold before the drop. The
value holds no reference into the dropped cell: such a reference is covered by a loan on the
dropped variable, which `Borrow.escape` allows only when the variable holds references, and no
reference points into a cell that holds references. -/
theorem Ghost.Inv.drop {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).Inv
      (live ++ [g.ctx.vars.length]) (d.st.push d.value.v) := by
  have hold := h.inv
  obtain ⟨_, _, hesc, hsub⟩ := h.escape
  -- the invariant below both
  have hst : g.Inv (live ++ [g.ctx.vars.length + 1]) d.st := Ghost.inv_pop (by simp) h.scope
    (Ghost.inv_pop (by simp [Ghost.pushed]) (fun l hl => by
      have := h.scope l; simp [Ghost.pushVar, Check.Ctx.push] at hl ⊢; grind) hold)
  have hlen := hst.len
  have hliveSub : ∀ x ∈ live ++ [g.ctx.vars.length], x < g.ctx.vars.length →
      x ∈ live ++ [g.ctx.vars.length + 1] := fun x hx hlt => by simp at hx ⊢; grind
  have hcell : ∀ lvl, lvl < d.st.cells.length →
      ((d.st.push d.dropped.v).push d.value.v).cellAt lvl = d.st.cellAt lvl := by
    intro lvl hl
    rw [cellAt_push, cellAt_push]
    simp [State.push, show lvl ≠ d.st.cells.length + 1 by omega,
      show lvl ≠ d.st.cells.length by omega]
  have hvmem : d.value.v ∈ ((d.st.push d.dropped.v).push d.value.v).cells := by simp [State.push]
  have hvtop : ((d.st.push d.dropped.v).push d.value.v).cellAt (d.st.cells.length + 1) =
      some d.value.v := by rw [cellAt_push]; simp [State.push]
  have hdtop : ((d.st.push d.dropped.v).push d.value.v).cellAt d.st.cells.length =
      some d.dropped.v := by rw [cellAt_push, cellAt_push]; simp [State.push]
  -- the references held before the drop
  have hheld : ((g.pushed d.dropped).pushed d.value).heldAt
      ((d.st.push d.dropped.v).push d.value.v) =
      (g.heldAt d.st ++ (held d.dropped.v).map (g.ctx.vars.length, ·)) ++
        (held d.value.v).map (g.ctx.vars.length + 1, ·) :=
    (Ghost.heldAt_push (g := g.pushed d.dropped) d.value.ty d.value.binder
      (by simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]; omega)).trans
      (congrArg (· ++ _) (Ghost.heldAt_push (g := g) d.dropped.ty d.dropped.binder hlen))
  have hmem : ∀ x ∈ held d.value.v, (g.ctx.vars.length + 1, x) ∈
      ((g.pushed d.dropped).pushed d.value).heldAt ((d.st.push d.dropped.v).push d.value.v) :=
    fun x hx => by rw [hheld]; simp [hx]
  have hbase : ((g.pushed d.dropped).pushed d.value).base = g.base := rfl
  -- the value holds no reference into the dropped cell
  have hnoRef : ∀ x ∈ held d.value.v, x.span.path.root ≠ d.st.cells.length := by
    intro x hx heq
    have hc := hold.covered _ (hmem x hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hbase] at hc
    rcases hc with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, _⟩, _⟩⟩
    · omega
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl
    rcases hl with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | hl
    · unfold escape at hesc
      split at hesc
      · have := List.all_eq_true.mp ‹_› t ht
        simp at this hroot
        omega
      split at hesc
      · -- the dropped variable holds references, so no reference points into its cell
        have hcell := (hold.cells _ hvmem).2 x hx
        rw [heq, hdtop] at hcell
        have hshape := hold.shapes _ _ _ ((Ghost.varTy_pushVar (g.pushed d.dropped) _ _
          (Nat.lt_succ_self _)).trans (Ghost.varTy_pushed_top g d.dropped))
          (by rw [hbase, ← hlen, hdtop])
        have := holdsRef_of_shapeOk hshape (by simpa using hcell)
        simp_all
      · cases hesc
    · simp at hh
    · have := h.scope l hl; omega
  -- the value's references point below the dropped cell
  have hroot : ∀ x ∈ held d.value.v, x.span.path.root < d.st.cells.length := by
    intro x hx
    have hd := hold.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
    have := hd (d.st.cells.length + 1) (by simp [State.push])
    rw [hvtop] at this
    have := held_root_lt _ this x hx
    have := hnoRef x hx
    omega
  have hvarTop : ((g.pushed d.dropped).pushed d.value).varTy (g.ctx.vars.length + 1) =
      some d.value.ty := Ghost.varTy_pushed_top _ _
  -- the value's exclusiveness, and the old variables', are as they were
  have hexTop : ∀ x, (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt
      g.ctx.vars.length x =
      ((g.pushed d.dropped).pushed d.value).exclusiveAt (g.ctx.vars.length + 1) x := by
    intro x
    simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hvarTop]
  have hexOld : ∀ b ∈ g.heldAt d.st, ∀ x,
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt b.1 x =
        ((g.pushed d.dropped).pushed d.value).exclusiveAt b.1 x := fun b hb x => by
    have hlt := mem_heldAt_lt hb
    rw [Ghost.exclusiveAt_pushed _ _ hlt, Ghost.exclusiveAt_pushed _ _ (Nat.lt_succ_of_lt hlt),
      Ghost.exclusiveAt_pushed _ _ hlt]
  -- a loan of the value on a place not rooted at the dropped variable is kept
  have hloanTop : ∀ l ∈ ((g.pushed d.dropped).pushed d.value).loans,
      l.holder = g.ctx.vars.length + 1 → l.target.root ≠ g.ctx.vars.length →
      (⟨g.ctx.vars.length, l.target⟩ : Loan) ∈
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).loans := by
    intro l hl hh hr
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl ⊢
    rcases hl with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | hl
    · exact .inl ⟨t, hsub t (escape_keep hesc t ht hr), rfl⟩
    · simp at hh
    · have := h.scope l hl; omega
  exact Ghost.Inv.push
    { old := hst
      liveSub := hliveSub
      down := pointsBelow_of_held hroot
      apart := (hold.cells _ hvmem).1
      pointsAt := fun x hx => by
        rw [← hcell _ (hroot x hx)]; exact (hold.cells _ hvmem).2 x hx
      shape := hold.shapes _ _ _ hvarTop (by
        rw [show ((g.pushed d.dropped).pushed d.value).base = g.base from rfl,
          show g.base + (g.ctx.vars.length + 1) = d.st.cells.length + 1 by omega, hvtop])
      scope := h.rooted
      covered := fun x hx => by
        have hc := hold.covered _ (hmem x hx)
        simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hc ⊢
        rw [hexTop]
        rcases hc with h1 | ⟨l, hl, ⟨⟨⟨hh, hr⟩, hsteps⟩, hex⟩⟩
        · exact .inl h1
        · refine .inr ⟨_, hloanTop l hl hh fun he => ?_, ⟨⟨⟨rfl, hr⟩, hsteps⟩, hex⟩⟩
          have := hnoRef x hx
          rw [hbase, he] at hr
          omega
      pairs := fun x hx b hb => by
        have hlt := mem_heldAt_lt hb
        refine Ghost.pairOk_move (hold.pairs _ (hmem x hx) b (by rw [hheld]; simp [hb]))
          (fun _ => by omega) (fun _ h2 => ⟨by simp, hliveSub _ h2 hlt⟩)
          (hexTop x) (hexOld b hb _) (fun hl => Ghost.linked_move hl
            (fun l hl hh hr => hloanTop l hl hh (by omega)) (hexTop x) (hexOld b hb _))
          (fun hl => ?_)
        -- no old loan is on the value, which is younger than every old holder
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl', ⟨⟨⟨⟨hh, hr⟩, _⟩, _⟩, _⟩⟩ := hl
        have := hold.scope l hl'
        omega }

end Millipede.Borrow.NoAlias

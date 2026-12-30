module

public import Millipede.Compile.BorrowSoundCall

/-!
# Dropping a variable from under a value

A `let` and the arm of an enum `match` bind a variable, run a term with it in scope, and drop it
when the term finishes. When the term finishes normally its value is pushed above the variable,
so the variable is dropped from under the value: the value's cell moves down one level and the
variable's cell and loans go. `Ghost.Inv.drop` proves that this keeps the invariant when the
places the value points at pass `Borrow.escape`.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- `Borrow.escape` keeps every place not rooted at the variable going out of scope. -/
private theorem escape_keep {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) : ∀ x ∈ targets, x.root ≠ lvl → x ∈ t := by
  unfold escape at h
  split at h
  · cases h
    exact fun _ hx _ => hx
  split at h <;> cases h
  exact fun _ hx hne => List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hne⟩

/-- A variable dropped from under a value: the state below both, the dropped variable, the
value, and the places the value points at after the drop. This is data. -/
public structure Drop where
  /-- the state below the dropped variable -/
  st : State
  /-- the dropped variable, its value and its loans -/
  dropped : Pushed
  /-- the value pushed above it, and the places it points at before the drop -/
  value : Pushed
  /-- the places the value points at after the drop -/
  targets : List Target

/-- Proof-only evidence that `Borrow.escape` accepts `src` at level `lvl` of type `ty` and every
target it keeps belongs to `dst`. -/
public structure EscapeKept (lvl : Nat) (ty : Ty) (src dst kept : List Target) : Prop where
  /-- `Borrow.escape` succeeds with some binder description and yields `kept` -/
  ok : ∃ what, escape lvl ty what src = .ok kept
  /-- every kept target belongs to `dst` -/
  sub : ∀ x ∈ kept, x ∈ dst

/-- What dropping a variable from under a value needs, with the variables `live` live after
it besides the value. This is proof-only evidence. -/
public structure DropOk (g : Ghost) (d : Drop) (live : List Nat) : Prop where
  /-- the invariant with the dropped variable and the value, the value live -/
  inv :
    ((g.pushed d.dropped).pushed d.value).Inv (live ++ [g.ctx.vars.length + 1])
      ((d.st.push d.dropped.v).push d.value.v)
  /-- the old loans' holders are older than the dropped variable -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length
  /-- the places the value points at pass `Borrow.escape` at the dropped variable, and those it
  keeps are among the kept places -/
  escape : ∃ kept, EscapeKept g.ctx.vars.length d.dropped.ty d.value.targets d.targets kept
  /-- the kept places are rooted at older variables -/
  rooted : ∀ t ∈ d.targets, t.root ≤ g.ctx.vars.length

/-- Popping both the pushed value and the dropped variable recovers the invariant on `d.st`. -/
private theorem DropOk.popBelow {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    g.Inv (live ++ [g.ctx.vars.length + 1]) d.st :=
  Ghost.inv_pop h.scope (by simp)
    (Ghost.inv_pop
      (fun l hl =>
        (List.mem_append.mp hl).elim (fun hm => by grind [Ghost.pushVar, Check.Ctx.push]) fun hl =>
          Nat.lt_succ_of_lt (h.scope l hl))
      (by simp [Ghost.pushed]) h.inv)

/-- Every loan of the top value in the pre-drop checker state comes from `d.value.targets`. -/
private theorem DropOk.topLoan_mem {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ∀ {l : Loan},
      l ∈ ((g.pushed d.dropped).pushed d.value).loans →
        l.holder = g.ctx.vars.length + 1 → l.target ∈ d.value.targets := by
  intro l hl hh
  simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
    List.mem_map] at hl
  rcases hl with ⟨_, ht, rfl⟩ | ⟨_, _, rfl⟩ | hl
  · exact ht
  · simp at hh
  · grind [h.scope _ hl]

/-- Any loan of the pushed value whose target is not rooted at the dropped variable survives into
the post-drop checker state. -/
private theorem DropOk.topLoan_kept {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ∀ {l : Loan},
      l ∈ ((g.pushed d.dropped).pushed d.value).loans →
        l.holder = g.ctx.vars.length + 1 →
        l.target.root ≠ g.ctx.vars.length →
        (⟨g.ctx.vars.length, l.target⟩ : Loan) ∈
          (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).loans := by
  intro l hl hh hne
  obtain ⟨_, esc⟩ := h.escape
  obtain ⟨_, hesc⟩ := esc.ok
  simp [Ghost.pushed, esc.sub _ (escape_keep hesc _ (h.topLoan_mem hl hh) hne)]

/-- `heldAt` of the pre-drop two-frame state splits into the held references of `d.st`,
`d.dropped`, and `d.value`. -/
private theorem DropOk.heldAt_two {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ((g.pushed d.dropped).pushed d.value).heldAt ((d.st.push d.dropped.v).push d.value.v) =
      (g.heldAt d.st ++ (held d.dropped.v).map (g.ctx.vars.length, ·)) ++
        (held d.value.v).map (g.ctx.vars.length + 1, ·) :=
  (Ghost.heldAt_push (g := g.pushed d.dropped) d.value.ty d.value.binder
        (by grind [h.popBelow.len, State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push])).trans
    (congrArg (· ++ _) (Ghost.heldAt_push (g := g) d.dropped.ty d.dropped.binder h.popBelow.len))

/-- The pushed value keeps the same slot exclusiveness before and after dropping the variable
beneath it. -/
private theorem DropOk.exclusiveAt_top (g : Ghost) (d : Drop) (x : Held) :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt g.ctx.vars.length x =
      ((g.pushed d.dropped).pushed d.value).exclusiveAt (g.ctx.vars.length + 1) x := by
  have hvarTop :
    ((g.pushed d.dropped).pushed d.value).varTy (g.ctx.vars.length + 1) = some d.value.ty :=
    Ghost.varTy_pushed_top _ _
  simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hvarTop]

/-- No reference held by `d.value.v` points into the dropped cell, so every such reference points
strictly below `d.st.cells.length`. -/
private theorem DropOk.valueRoots_lt {g : Ghost} {d : Drop} {live : List Nat}
    (h : DropOk g d live) : ∀ x ∈ held d.value.v, x.span.path.root < d.st.cells.length := by
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hlen := h.popBelow.len
  obtain ⟨_, esc⟩ := h.escape
  obtain ⟨_, hesc⟩ := esc.ok
  have hvtop : st2.cellAt (d.st.cells.length + 1) = some d.value.v := by
    dsimp only [st2]
    rw [cellAt_push]
    simp [State.push]
  have hdtop : st2.cellAt d.st.cells.length = some d.dropped.v := by
    dsimp only [st2]
    rw [cellAt_push, cellAt_push]
    simp [State.push]
  intro x hx
  have hnoRef : x.span.path.root ≠ d.st.cells.length := by
    intro heq
    rcases
      Ghost.covered_iff.mp
        (h.inv.covered (g.ctx.vars.length + 1, x) (by simp [h.heldAt_two, hx])) with
      h1 | ⟨l, hl, cover⟩
    · change x.span.path.root < g.base at h1
      omega
    have ht := h.topLoan_mem hl cover.holder
    have hroot : g.base + l.target.root = x.span.path.root := cover.root
    unfold Borrow.escape at hesc
    split at hesc
    · grind [List.all_eq_true.mp ‹_› l.target ht]
    split at hesc
    · have hc := (h.inv.cells _ (by simp [State.push])).2 x hx
      rw [heq, hdtop] at hc
      have hs :=
        h.inv.shapes _ _ _
          ((Ghost.varTy_pushVar (g.pushed d.dropped) _ _ (Nat.lt_succ_self _)).trans
            (Ghost.varTy_pushed_top g d.dropped))
          (by simpa [Ghost.pushed, Ghost.pushVar, ← hlen] using hdtop)
      have := holdsRef_of_shapeOk hs (by simpa using hc)
      simp_all
    · cases hesc
  have hd := List.all_eq_true.mp h.inv.down (d.st.cells.length + 1) (by simp [State.push])
  have := held_root_lt _ (by simpa [hvtop, st2] using hd) x hx
  omega

/-- Every reference held by the pushed value stays pair-compatible with older references after
dropping the variable beneath it. -/
private theorem DropOk.drop_pairs {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ∀ x ∈ held d.value.v,
      ∀ b ∈ g.heldAt d.st,
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).pairOk
            (live ++ [g.ctx.vars.length]) (g.ctx.vars.length, x) b =
          true := by
  intro x hx ⟨h', y⟩ hb
  have hlt := mem_heldAt_lt hb
  have hexOld :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).exclusiveAt h' y =
      ((g.pushed d.dropped).pushed d.value).exclusiveAt h' y := by
    rw [Ghost.exclusiveAt_pushed _ _ hlt, Ghost.exclusiveAt_pushed _ _ (Nat.lt_succ_of_lt hlt),
      Ghost.exclusiveAt_pushed _ _ hlt]
  have hp :=
    h.inv.pairs (g.ctx.vars.length + 1, x) (by simp [h.heldAt_two, hx]) (h', y)
      (by simp [h.heldAt_two, hb])
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true] at hp ⊢
  rcases hp with (h0 | ⟨l, hl, link⟩) | ⟨_, hl, link⟩
  · exact .inl (.inl (by grind [DropOk.exclusiveAt_top g d x]))
  · exact
      .inl
        (.inr
          ⟨⟨g.ctx.vars.length, l.target⟩,
            h.topLoan_kept hl link.holder (by grind [link.targetRoot]), rfl, link.targetRoot,
            link.reaches, by simpa [DropOk.exclusiveAt_top] using link.holderExcl, by
            simpa [hexOld] using link.targetExcl⟩)
  · grind [h.inv.scope _ hl, link.holder, link.targetRoot]

/-- Dropping a variable from under a value keeps the invariant: popping the value and the
variable gives the invariant below both, and pushing the value back with the kept places gives
it after the drop, by `Ghost.Inv.push`. -/
public theorem Ghost.Inv.drop {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).Inv (live ++ [g.ctx.vars.length])
      (d.st.push d.value.v) := by
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hst := h.popBelow
  have hlen := hst.len
  have hroot := h.valueRoots_lt
  have hvmem : d.value.v ∈ st2.cells := by simp [st2, State.push]
  exact
    Ghost.Inv.push
      ⟨hst, fun _ hx _ => List.mem_append_left _ ((List.mem_append.mp hx).resolve_right (by grind)),
        pointsBelow_of_held hroot, (h.inv.cells _ hvmem).1, fun x hx => by
        have hlt := hroot x hx
        have hc := (h.inv.cells _ hvmem).2 x hx
        rw [cellAt_push, cellAt_push] at hc
        simpa [st2, State.push, show x.span.path.root ≠ d.st.cells.length + 1 by omega,
          show x.span.path.root ≠ d.st.cells.length by omega] using hc,
        h.inv.shapes _ _ _ (Ghost.varTy_pushed_top _ _)
          (by
            change st2.cellAt (g.base + (g.ctx.vars.length + 1)) = _
            dsimp only [st2]
            rw [cellAt_push]
            simp [State.push, hlen, Nat.add_assoc]),
        h.rooted, fun x hx =>
        Ghost.covered_of_map (h.inv.covered (g.ctx.vars.length + 1, x) (by simp [h.heldAt_two, hx]))
          ⟨rfl, DropOk.exclusiveAt_top g d x⟩ fun l hl hh hr =>
          h.topLoan_kept hl hh fun he => by
            have := hroot x hx
            change g.base + l.target.root = x.span.path.root at hr
            omega,
        h.drop_pairs⟩

end Millipede.Borrow.NoAlias

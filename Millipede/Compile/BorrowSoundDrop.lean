module

public import Millipede.Compile.BorrowSoundCall

/-!
# Dropping a variable from under a value

A `let` and the arm of an enum `match` bind a variable, run a term with it in scope, and drop it
when the term finishes. When the term finishes normally its value is pushed above the variable,
so the variable is dropped from under the value: the value's cell moves down one level and the
variable's cell and loans go. `Ghost.Inv.drop` proves that this keeps the invariant when the
places the value points at pass `Borrow.escape`, carrying each pair of references to the new
levels by `Ghost.pairOk_move`.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- Proof-only evidence allowing `Ghost.pairOk` to move from levels `(a.1, b.1)` in `(g, live)` to
levels `(a'.1, b'.1)` in `(g', live')`. -/
private structure PairMove (g g' : Ghost) (live live' : List Nat) (a b a' b' : Nat × Held) :
    Prop where
  /-- the first reference itself is unchanged -/
  sameHeldA : a'.2 = a.2
  /-- the second reference itself is unchanged -/
  sameHeldB : b'.2 = b.2
  /-- distinct moved holders come from distinct original holders -/
  distinct : a'.1 ≠ b'.1 → a.1 ≠ b.1
  /-- both moved holders live in `live'` implies both original holders live in `live` -/
  liveSub : a'.1 ∈ live' → b'.1 ∈ live' → a.1 ∈ live ∧ b.1 ∈ live
  /-- exclusiveness of the first reference is preserved -/
  exclA : g'.exclusiveAt a'.1 a'.2 = g.exclusiveAt a.1 a.2
  /-- exclusiveness of the second reference is preserved -/
  exclB : g'.exclusiveAt b'.1 b'.2 = g.exclusiveAt b.1 b.2
  /-- any link from `a` to `b` transports to a link from `a'` to `b'` -/
  linkAB : g.linked a.1 b.1 a.2 b.2 = true → g'.linked a'.1 b'.1 a'.2 b'.2 = true
  /-- any link from `b` to `a` transports to a link from `b'` to `a'` -/
  linkBA : g.linked b.1 a.1 b.2 a.2 = true → g'.linked b'.1 a'.1 b'.2 a'.2 = true

/-- A pair of references that is fine in one state of the checker is fine in another where its
holders may have other levels, when the two holders stay apart, are live in the second state
only if they are in the first, have the same exclusiveness, and each link of the first is a
link of the second. -/
private theorem Ghost.pairOk_move {g g' : Ghost} {live live' : List Nat} {a b a' b' : Nat × Held}
    (h : g.pairOk live a b = true) (mv : PairMove g g' live live' a b a' b') :
    g'.pairOk live' a' b' = true := by
  have h1 := mv.sameHeldA
  have h2 := mv.sameHeldB
  have hne := mv.distinct
  have hlive := mv.liveSub
  have hex1 := mv.exclA
  have hex2 := mv.exclB
  have hl1 := mv.linkAB
  have hl2 := mv.linkBA
  rcases a with ⟨hA, xA⟩
  rcases b with ⟨hB, xB⟩
  rcases a' with ⟨hA', xA'⟩
  rcases b' with ⟨hB', xB'⟩
  simp only at h1 h2 hne hlive hex1 hex2 hl1 hl2
  subst h1
  subst h2
  simp only [Ghost.pairOk, Bool.or_eq_true, hex1, hex2] at h ⊢
  grind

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
    g.Inv (live ++ [g.ctx.vars.length + 1]) d.st := by
  have hscope1 :
    ∀ l ∈ (g.pushed d.dropped).loans, l.holder < (g.pushed d.dropped).ctx.vars.length := by
    intro l hl
    rcases List.mem_append.mp hl with hm | hl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push]
    · exact Nat.lt_succ_of_lt (h.scope l hl)
  have hpopVal :=
    Ghost.inv_pop (g := g.pushed d.dropped) (frame :=
      ⟨d.value.ty, d.value.binder, d.value.targets.map (⟨(g.pushed d.dropped).ctx.vars.length, ·⟩),
        d.value.v⟩)
      ⟨by simp [Ghost.pushed], hscope1⟩ h.inv
  exact
    Ghost.inv_pop (g := g) (frame :=
      ⟨d.dropped.ty, d.dropped.binder, d.dropped.targets.map (⟨g.ctx.vars.length, ·⟩), d.dropped.v⟩)
      ⟨by simp, h.scope⟩ hpopVal

/-- Proof-only evidence that loan `l` belongs to the top pushed value before a drop. -/
private structure TopLoan (g : Ghost) (d : Drop) (l : Loan) : Prop where
  /-- the loan is in the pre-drop checker state -/
  mem : l ∈ ((g.pushed d.dropped).pushed d.value).loans
  /-- the loan's holder is the top pushed value -/
  isTop : l.holder = g.ctx.vars.length + 1

/-- Every loan of the top value in the pre-drop checker state comes from `d.value.targets`. -/
private theorem DropOk.topLoan_mem {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live)
    {l : Loan} (tl : TopLoan g d l) : l.target ∈ d.value.targets := by
  have hl := tl.mem
  have hh := tl.isTop
  simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
    List.mem_map] at hl
  rcases hl with ⟨t, ht, rfl⟩ | ⟨_, _, rfl⟩ | hl
  · exact ht
  · simp at hh
  · have hlt := h.scope _ hl
    omega

/-- Proof-only evidence that loan `l` belongs to the top pushed value and does not target the
dropped variable. -/
private structure KeptTopLoan (g : Ghost) (d : Drop) (l : Loan) : Prop where
  /-- the loan belongs to the top pushed value -/
  top : TopLoan g d l
  /-- the loan's target is not rooted at the dropped variable -/
  notDropped : l.target.root ≠ g.ctx.vars.length

/-- Any loan of the pushed value whose target is not rooted at the dropped variable survives into
the post-drop checker state. -/
private theorem DropOk.topLoan_kept {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live)
    {l : Loan} (tl : KeptTopLoan g d l) :
    (⟨g.ctx.vars.length, l.target⟩ : Loan) ∈
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).loans := by
  obtain ⟨_, esc⟩ := h.escape
  obtain ⟨_, hesc⟩ := esc.ok
  simp [Ghost.pushed, esc.sub _ (escape_keep hesc _ (h.topLoan_mem tl.top) tl.notDropped)]

/-- `heldAt` of the pre-drop two-frame state splits into the held references of `d.st`,
`d.dropped`, and `d.value`. -/
private theorem DropOk.heldAt_two {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ((g.pushed d.dropped).pushed d.value).heldAt ((d.st.push d.dropped.v).push d.value.v) =
      (g.heldAt d.st ++ (held d.dropped.v).map (g.ctx.vars.length, ·)) ++
        (held d.value.v).map (g.ctx.vars.length + 1, ·) := by
  have hlen := h.popBelow.len
  exact
    (Ghost.heldAt_push (g := g.pushed d.dropped) d.value.ty d.value.binder
          (by
            simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]
            omega)).trans
      (congrArg (· ++ _) (Ghost.heldAt_push (g := g) d.dropped.ty d.dropped.binder hlen))

/-- No reference held by `d.value.v` points into the dropped cell, so every such reference points
strictly below `d.st.cells.length`. -/
private theorem DropOk.valueRoots_lt {g : Ghost} {d : Drop} {live : List Nat}
    (h : DropOk g d live) : ∀ x ∈ held d.value.v, x.span.path.root < d.st.cells.length := by
  let g2 := (g.pushed d.dropped).pushed d.value
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hlen := h.popBelow.len
  obtain ⟨_, esc⟩ := h.escape
  obtain ⟨_, hesc⟩ := esc.ok
  have hvmem : d.value.v ∈ st2.cells := by simp [st2, State.push]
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
    have hmem : (g.ctx.vars.length + 1, x) ∈ g2.heldAt st2 := by
      rw [h.heldAt_two]
      simp [hx]
    rcases Ghost.covered_iff.mp (h.inv.covered _ hmem) with h1 | ⟨l, hl, cover⟩
    · change x.span.path.root < g.base at h1
      omega
    have ht := h.topLoan_mem ⟨hl, cover.holder⟩
    have hroot := cover.root
    unfold Borrow.escape at hesc
    split at hesc
    · have hall := List.all_eq_true.mp ‹_› l.target ht
      simp at hall hroot
      change g.base + _ = _ at hroot
      omega
    split at hesc
    · have hc := (h.inv.cells _ hvmem).2 x hx
      rw [heq, hdtop] at hc
      have hs :=
        h.inv.shapes _ _ _
          ((Ghost.varTy_pushVar (g.pushed d.dropped) _ _ (Nat.lt_succ_self _)).trans
            (Ghost.varTy_pushed_top g d.dropped))
          (by
            change st2.cellAt (g.base + g.ctx.vars.length) = _
            rw [← hlen, hdtop])
      have href := holdsRef_of_shapeOk hs (by simpa using hc)
      simp_all
    · cases hesc
  have hd := h.inv.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
  have hlt :=
    held_root_lt _ (by simpa [hvtop, st2] using hd (d.st.cells.length + 1) (by simp [State.push])) x
      hx
  omega

/-- Every reference held by the pushed value stays covered after dropping the variable beneath
it. -/
private theorem DropOk.drop_covered {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ∀ x ∈ held d.value.v,
      (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).covered g.ctx.vars.length x =
        true := by
  let g' := g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩
  let g2 := (g.pushed d.dropped).pushed d.value
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hlen := h.popBelow.len
  have hroot := h.valueRoots_lt
  have hvarTop : g2.varTy (g.ctx.vars.length + 1) = some d.value.ty := Ghost.varTy_pushed_top _ _
  have hexTop :
    ∀ x, g'.exclusiveAt g.ctx.vars.length x = g2.exclusiveAt (g.ctx.vars.length + 1) x := fun _ =>
    by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hvarTop, g']
  intro x hx
  have hmem : (g.ctx.vars.length + 1, x) ∈ g2.heldAt st2 := by
    rw [h.heldAt_two]
    simp [hx]
  rw [Ghost.covered_iff]
  refine (Ghost.covered_iff.mp (h.inv.covered _ hmem)).imp_right fun ⟨l, hl, cover⟩ => ?_
  have hne : l.target.root ≠ g.ctx.vars.length := by
    intro he
    have hlt := hroot x hx
    have hr := cover.root
    change g.base + l.target.root = x.span.path.root at hr
    rw [he] at hr
    omega
  refine ⟨⟨g.ctx.vars.length, l.target⟩, h.topLoan_kept ⟨⟨hl, cover.holder⟩, hne⟩, ?_⟩
  refine ⟨rfl, cover.root, cover.steps, ?_⟩
  rw [hexTop x]
  exact cover.exclusive

/-- Every reference held by the pushed value stays pair-compatible with older references after
dropping the variable beneath it. -/
private theorem DropOk.drop_pairs {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    ∀ x ∈ held d.value.v,
      ∀ b ∈ g.heldAt d.st,
        (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).pairOk
            (live ++ [g.ctx.vars.length]) (g.ctx.vars.length, x) b =
          true := by
  let g' := g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩
  let g2 := (g.pushed d.dropped).pushed d.value
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hvarTop : g2.varTy (g.ctx.vars.length + 1) = some d.value.ty := Ghost.varTy_pushed_top _ _
  have hexTop :
    ∀ x, g'.exclusiveAt g.ctx.vars.length x = g2.exclusiveAt (g.ctx.vars.length + 1) x := fun _ =>
    by simp only [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hvarTop, g']
  have hexOld : ∀ b ∈ g.heldAt d.st, ∀ x, g'.exclusiveAt b.1 x = g2.exclusiveAt b.1 x :=
    fun _ hb _ => by
    have hlt := mem_heldAt_lt hb
    rw [Ghost.exclusiveAt_pushed _ _ hlt, Ghost.exclusiveAt_pushed _ _ (Nat.lt_succ_of_lt hlt),
      Ghost.exclusiveAt_pushed _ _ hlt]
  intro x hx b hb
  have hlt := mem_heldAt_lt hb
  have hmem : (g.ctx.vars.length + 1, x) ∈ g2.heldAt st2 := by
    rw [h.heldAt_two]
    simp [hx]
  have hb2 : b ∈ g2.heldAt st2 := by
    rw [h.heldAt_two]
    simp [hb]
  have hliveSub :
    ∀ z ∈ live ++ [g.ctx.vars.length],
      z < g.ctx.vars.length → z ∈ live ++ [g.ctx.vars.length + 1] :=
    fun _ hz _ =>
    List.mem_append_left _
      ((List.mem_append.mp hz).resolve_right
        (by
          simp
          omega))
  refine
    Ghost.pairOk_move (h.inv.pairs _ hmem b hb2)
      ⟨rfl, rfl, fun _ => by omega, fun _ h2 => ⟨by simp, hliveSub _ h2 hlt⟩, hexTop x,
        hexOld b hb _, fun hl => ?_, fun hl => ?_⟩
  · obtain ⟨l, hl, link⟩ := Ghost.linked_iff.mp hl
    have hne : l.target.root ≠ g.ctx.vars.length := by
      rw [link.targetRoot]
      exact Nat.ne_of_lt hlt
    refine
      Ghost.linked_iff.mpr
        ⟨⟨g.ctx.vars.length, l.target⟩, h.topLoan_kept ⟨⟨hl, link.holder⟩, hne⟩, ?_⟩
    refine ⟨rfl, link.targetRoot, link.reaches, ?_, ?_⟩
    · rw [hexTop x]
      exact link.holderExcl
    · rw [hexOld b hb b.2]
      exact link.targetExcl
  · obtain ⟨_, hl, link⟩ := Ghost.linked_iff.mp hl
    have hsc := h.inv.scope _ hl
    have hh := link.holder
    have hr := link.targetRoot
    omega

/-- Dropping a variable from under a value keeps the invariant: popping the value and the
variable gives the invariant below both, and pushing the value back with the kept places gives
it after the drop, by `Ghost.Inv.push`, whose conditions on the value hold before the drop. The
value holds no reference into the dropped cell: such a reference is covered by a loan on the
dropped variable, which `Borrow.escape` allows only when the variable holds references, and no
reference points into a cell that holds references. -/
public theorem Ghost.Inv.drop {g : Ghost} {d : Drop} {live : List Nat} (h : DropOk g d live) :
    (g.pushed ⟨d.value.ty, d.value.binder, d.targets, d.value.v⟩).Inv (live ++ [g.ctx.vars.length])
      (d.st.push d.value.v) := by
  let st2 := (d.st.push d.dropped.v).push d.value.v
  have hst := h.popBelow
  have hlen := hst.len
  have hroot := h.valueRoots_lt
  have hvmem : d.value.v ∈ st2.cells := by simp [st2, State.push]
  have hvtop : st2.cellAt (d.st.cells.length + 1) = some d.value.v := by
    dsimp only [st2]
    rw [cellAt_push]
    simp [State.push]
  exact
    Ghost.Inv.push
      { old := hst
        liveSub := fun _ hx _ =>
          List.mem_append_left _
            ((List.mem_append.mp hx).resolve_right
              (by
                simp
                omega))
        down := pointsBelow_of_held hroot
        apart := (h.inv.cells _ hvmem).1
        pointsAt := fun x hx => by
          have hlt := hroot x hx
          have hc := (h.inv.cells _ hvmem).2 x hx
          rw [cellAt_push, cellAt_push] at hc
          simpa [st2, State.push, show x.span.path.root ≠ d.st.cells.length + 1 by omega,
            show x.span.path.root ≠ d.st.cells.length by omega] using hc
        shape :=
          h.inv.shapes _ _ _ (Ghost.varTy_pushed_top _ _)
            (by
              change st2.cellAt (g.base + (g.ctx.vars.length + 1)) = _
              rw [show g.base + (g.ctx.vars.length + 1) = d.st.cells.length + 1 by omega]
              exact hvtop)
        scope := h.rooted
        covered := h.drop_covered
        pairs := h.drop_pairs }

end Millipede.Borrow.NoAlias

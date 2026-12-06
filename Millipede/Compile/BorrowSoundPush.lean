module

public import Millipede.Compile.BorrowSoundSteps

/-!
# Pushing a value

`Ghost.Inv.push` proves that pushing a value as a new variable keeps the invariant when the
value's own references are fine, `PushOk`: they point at older cells without references, they
are apart, the value has the shape of its type, the new variable's loans cover its references,
and they conflict with no live reference without a loan. The cells below the new one do not
move, and the old loans still cover and link what they did.

A term whose value holds no reference, such as an operation on scalars, meets these at once,
which `Ghost.Inv.pushRefFree` states, and `keeps_bin`, `keeps_checked`, `keeps_un` and
`keeps_len` use it to prove that the operations on scalars and lengths keep the invariant. A structure, array or enum built from
atoms holds no reference either, because the type check gives each atom a type without
references and the invariant says that the cell of a variable of such a type holds none, so
`keeps_mk` and `keeps_ctor` prove that the constructions keep the invariant too.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Values without references -/

mutual
theorem pointsBelow_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (v : Val), pointsBelow a v = true → pointsBelow b v = true
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => allPointBelow_mono hab elems h
  | .enum _ payload, h => pointsBelow_mono hab payload h
  | .ref target, h => by simp only [pointsBelow, decide_eq_true_eq] at h ⊢; omega
  | .slice array _ _, h => by simp only [pointsBelow, decide_eq_true_eq] at h ⊢; omega
theorem allPointBelow_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (vs : List Val), allPointBelow a vs = true → allPointBelow b vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h ⊢
    exact ⟨pointsBelow_mono hab v h.1, allPointBelow_mono hab vs h.2⟩
end

mutual
theorem held_of_refFree : ∀ (v : Val), refFree v = true → held v = []
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => heldElems_of_refFree 0 elems h
  | .enum _ payload, h => held_of_refFree payload h
  | .ref _, h | .slice .., h => by simp [refFree, pointsBelow] at h
theorem heldElems_of_refFree :
    ∀ (k : Nat) (vs : List Val), allPointBelow 0 vs = true → heldElems k vs = []
  | _, [], _ => rfl
  | k, v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp [heldElems, held_of_refFree v h.1, heldElems_of_refFree (k + 1) vs h.2]
end

/-! ## The store and the checker's state after a push -/

theorem flatMap_congr {α β : Type} {l : List α} {f f' : α → List β}
    (h : ∀ a ∈ l, f a = f' a) : l.flatMap f = l.flatMap f' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem cellAt_push (st : State) (v : Val) (lvl : Nat) :
    (st.push v).cellAt lvl = if lvl = st.cells.length then some v else st.cellAt lvl := by
  unfold State.cellAt State.push
  simp only [List.length_cons]
  by_cases heq : lvl = st.cells.length
  · subst heq
    simp
  · by_cases hlt : lvl < st.cells.length
    · have : st.cells.length + 1 - 1 - lvl = (st.cells.length - 1 - lvl) + 1 := by omega
      simp only [heq, hlt, show lvl < st.cells.length + 1 by omega, this, ↓reduceIte, ↓reduceIte,
        List.getElem?_cons_succ]
    · simp [heq, hlt, show ¬ lvl < st.cells.length + 1 by omega]

/-- The checker's state with one more variable, of type `ty`. -/
def Ghost.pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) : Ghost :=
  { g with ctx := g.ctx.push ty binder }

theorem Ghost.varTy_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) : (g.pushVar ty binder).varTy h = g.varTy h := by
  simp only [Ghost.varTy, Ghost.pushVar, Check.Ctx.push, List.length_cons]
  have : g.ctx.vars.length + 1 - 1 - h = (g.ctx.vars.length - 1 - h) + 1 := by omega
  simp only [hh, show h < g.ctx.vars.length + 1 by omega, this, ↓reduceIte,
    List.getElem?_cons_succ]

theorem Ghost.exclusiveAt_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.pushVar ty binder).exclusiveAt h x = g.exclusiveAt h x := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_pushVar g ty binder hh]

theorem Ghost.heldAt_pushVar {g : Ghost} {st : State} {v : Val} (ty : Ty) (binder : Check.Binder)
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hv : refFree v = true) :
    (g.pushVar ty binder).heldAt (st.push v) = g.heldAt st := by
  simp only [Ghost.heldAt, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.range_succ,
    List.flatMap_append]
  have hlast : (st.push v).cellAt (g.base + g.ctx.vars.length) = some v := by
    simp [cellAt_push, hlen]
  simp only [List.flatMap_cons, List.flatMap_nil, hlast, held_of_refFree v hv, List.map_nil,
    List.append_nil]
  apply flatMap_congr
  intro h hh
  rw [List.mem_range] at hh
  simp [cellAt_push, show g.base + h ≠ st.cells.length by omega]

/-! ## Shapes -/

theorem refPair_eq {fields : TyList} {linear : Bool} {a b : Ty}
    (h : refPair fields linear = some (a, b)) :
    fields = .cons (.ref true a) (.cons (.ref true b) .nil) ∧ linear = false := by
  unfold refPair at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- A value without references has the shape of a type without references. -/
theorem shapeOk_of_refFree {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (hv : refFree v = true) : shapeOk ty v = true := by
  cases ty with
  | struct fields linear =>
    simp only [shapeOk]
    split
    · rename_i a b hp
      obtain ⟨rfl, rfl⟩ := refPair_eq hp
      simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at hty
    · simp [hty, hv]
  | _ => simp_all [shapeOk, Lower.Ty.holdsRef]

/-- A value with the shape of a type without references holds none. -/
theorem refFree_of_shapeOk {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (h : shapeOk ty v = true) : refFree v = true := by
  cases ty with
  | struct fields linear =>
    simp only [shapeOk] at h
    split at h
    · rename_i a b hp
      obtain ⟨rfl, rfl⟩ := refPair_eq hp
      simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at hty
    · simp_all
  | _ => simp_all [shapeOk, Lower.Ty.holdsRef]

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

theorem Span.touches_comm (a b : Span) : a.touches b = b.touches a := by
  unfold Span.touches
  by_cases h : a.path.root = b.path.root
  · simp [h, Bool.or_comm]
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rfl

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
  simp only [Ghost.pairOk, Span.touches_comm x2.span x1.span, hb]
  generalize g.linked h1 h2 x1 x2 = l1
  generalize g.linked h2 h1 x2 x1 = l2
  generalize live.contains h1 = c1
  generalize live.contains h2 = c2
  generalize g.exclusiveAt h1 x1 = e1
  generalize g.exclusiveAt h2 x2 = e2
  generalize x1.span.touches x2.span = o
  generalize (h1 != h2) = n
  revert l1 l2 c1 c2 e1 e2 o n
  decide

/-- A link in one state of the checker is a link in another with more loans and the same
exclusiveness for its two holders. -/
theorem Ghost.linked_transfer {g g' : Ghost} {h h' : Nat} {x x' : Held}
    (hl : g.linked h h' x x' = true) (hloans : ∀ l ∈ g.loans, l ∈ g'.loans)
    (hex : g'.exclusiveAt h x = g.exclusiveAt h x)
    (hex' : g'.exclusiveAt h' x' = g.exclusiveAt h' x') : g'.linked h h' x x' = true := by
  simp only [Ghost.linked, List.any_eq_true, hex, hex'] at hl ⊢
  obtain ⟨l, hl, hc⟩ := hl
  exact ⟨l, hloans l hl, hc⟩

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
  simp only [Ghost.pairOk, Bool.or_eq_true] at h ⊢
  rcases h with (h0 | hl) | hl
  · left; left
    rw [hexa, hexb]
    by_cases hm1 : h1 ∈ live' <;> by_cases hm2 : h2 ∈ live'
    · obtain ⟨hm1', hm2'⟩ := hlive hm1 hm2
      simp_all
    all_goals simp_all
  · exact .inl (.inr (Ghost.linked_transfer hl hloans hexa hexb))
  · exact .inr (Ghost.linked_transfer hl hloans hexb hexa)

/-! ## Pushing a value -/

/-- The references held after a push are those held before and those of the pushed value. -/
theorem Ghost.heldAt_push {g : Ghost} {st : State} {v : Val} (ty : Ty) (binder : Check.Binder)
    (hlen : st.cells.length = g.base + g.ctx.vars.length) :
    (g.pushVar ty binder).heldAt (st.push v) =
      g.heldAt st ++ (held v).map (g.ctx.vars.length, ·) := by
  simp only [Ghost.heldAt, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.range_succ,
    List.flatMap_append]
  have hlast : (st.push v).cellAt (g.base + g.ctx.vars.length) = some v := by
    simp [cellAt_push, hlen]
  simp only [List.flatMap_cons, List.flatMap_nil, hlast, List.append_nil]
  congr 1
  apply flatMap_congr
  intro h hh
  rw [List.mem_range] at hh
  simp [cellAt_push, show g.base + h ≠ st.cells.length by omega]

theorem mem_heldAt_lt {g : Ghost} {st : State} {a : Nat × Held} (ha : a ∈ g.heldAt st) :
    a.1 < g.ctx.vars.length := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
  obtain ⟨h, hh, ha⟩ := ha
  split at ha
  · simp only [List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha
    exact hh
  · simp at ha

/-- A value pushed as a new variable: its type, how it is bound, the places it points at, which
become the new variable's loans, and the value. This is data. -/
structure Pushed where
  /-- the type of the new variable -/
  ty : Ty
  /-- how the new variable is bound -/
  binder : Check.Binder
  /-- the places the value points at -/
  targets : List Target
  /-- the value -/
  v : Val

/-- The checker's state after a value is pushed as a new variable, whose loans are the places
the value points at. -/
def Ghost.pushed (g : Ghost) (p : Pushed) : Ghost :=
  { g.pushVar p.ty p.binder with loans := p.targets.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans }

/-- The checker's state after a value of type `ty` that points at `targets` is pushed as a new
variable, as a `let` binds it. -/
def Ghost.value (g : Ghost) (ty : Ty) (targets : List Target) : Ghost :=
  g.pushed ⟨ty, .local, targets, .unit⟩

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
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the places the value points at are rooted at old variables -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length
  /-- the new variable's loans cover its references -/
  covered : ∀ x ∈ held p.v, (g.pushed p).covered g.ctx.vars.length x = true
  /-- the value's references conflict with no old live reference without a loan -/
  pairs : ∀ x ∈ held p.v, ∀ b ∈ g.heldAt st,
    (g.pushed p).pairOk live' (g.ctx.vars.length, x) b = true

theorem Ghost.exclusiveAt_pushed (g : Ghost) (p : Pushed) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.pushed p).exclusiveAt h x = g.exclusiveAt h x :=
  Ghost.exclusiveAt_pushVar g p.ty p.binder hh x

theorem Ghost.exclusiveAt_value (g : Ghost) (ty : Ty) (targets : List Target) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.value ty targets).exclusiveAt h x = g.exclusiveAt h x :=
  Ghost.exclusiveAt_pushVar g ty .local hh x

theorem Ghost.varTy_pushed_top (g : Ghost) (p : Pushed) :
    (g.pushed p).varTy g.ctx.vars.length = some p.ty := by
  simp [Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

/-- Pushing a value as a new variable keeps the invariant when the value's own references are
fine. -/
theorem Ghost.Inv.push {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') :
    (g.pushed p).Inv live' (st.push p.v) := by
  have hold := h.old
  have hlen := hold.len
  have hheld : (g.pushed p).heldAt (st.push p.v) =
      g.heldAt st ++ (held p.v).map (g.ctx.vars.length, ·) :=
    Ghost.heldAt_push (g := g) p.ty p.binder hlen
  have hcell : ∀ lvl, lvl ≠ st.cells.length → (st.push p.v).cellAt lvl = st.cellAt lvl := by
    intro lvl hl
    simp [cellAt_push, hl]
  have hloans : ∀ l ∈ g.loans, l ∈ (g.pushed p).loans := by
    intro l hl
    simp [Ghost.pushed, hl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]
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
    have hbase : (g.pushed p).base = g.base := rfl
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
  · intro hv t w ht hw
    have hlt := Ghost.varTy_lt ht
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons] at hlt
    by_cases hold' : hv < g.ctx.vars.length
    · have ht' : g.varTy hv = some t := by
        rw [← ht]; exact (Ghost.varTy_pushVar g p.ty p.binder hold').symm
      have hw' : st.cellAt (g.base + hv) = some w := by
        rw [← hw]; exact (hcell _ (by omega)).symm
      exact hold.shapes hv t w ht' hw'
    · have heq : hv = g.ctx.vars.length := by omega
      subst heq
      rw [Ghost.varTy_pushed_top] at ht
      cases ht
      have hc : (st.push p.v).cellAt ((g.pushed p).base + g.ctx.vars.length) = some p.v := by
        simp [cellAt_push, hlen, Ghost.pushed, Ghost.pushVar]
      rw [hc] at hw
      cases hw
      exact h.shape
  · intro l hl
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl ⊢
    rcases hl with ⟨t, ht, rfl⟩ | hl
    · exact ⟨Nat.lt_succ_self _, h.scope t ht⟩
    · have := hold.scope l hl
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
  · intro a ha
    rw [hheld, List.mem_append] at ha
    rcases ha with ha | ha
    · have hlt := mem_heldAt_lt ha
      have := hold.covered a ha
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        Ghost.exclusiveAt_pushed g p hlt] at this ⊢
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
        (Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt ha) _)
        (Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt hb) _)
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
      simp [Ghost.pairOk]

/-- Pushing a value without references as a new variable of a type without references keeps
the invariant, for any live variables among which the old ones are live before the push. -/
theorem Ghost.Inv.pushRefFree {g : Ghost} {live : List Nat} {st : State} {v : Val}
    (h : g.Inv live st) (hv : refFree v = true) {ty : Ty} (hty : Lower.Ty.holdsRef ty = false)
    (binder : Check.Binder) (live' : List Nat)
    (hlive : ∀ x ∈ live', x < g.ctx.vars.length → x ∈ live) :
    (g.pushVar ty binder).Inv live' (st.push v) := by
  have hheld := held_of_refFree v hv
  have := Ghost.Inv.push (p := ⟨ty, binder, [], v⟩) (live' := live')
    { old := h
      liveSub := hlive
      down := pointsBelow_mono (Nat.zero_le _) v hv
      apart := by simp [hheld, heldApart]
      pointsAt := by simp [hheld]
      shape := shapeOk_of_refFree hty hv
      scope := by simp
      covered := by simp [hheld]
      pairs := by simp [hheld] }
  exact Ghost.Inv.congr this rfl (by simp [Ghost.pushed, Ghost.pushVar]) rfl

/-! ## Operations on scalars -/

/-- A term whose run is its own visit, that finishes with a value without references in the
ticked state, whose borrow check gives no places and whose type check gives a type without
references, keeps the invariant. -/
theorem keeps_of_refFree_value {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval : ∀ g st out, CVisit.good ⟨⟨e, st⟩, g⟩ = true → e.eval ctx st = some out →
      out.state = st.tick ∧ ∃ v, out.signal = .normal v ∧ refFree v = true)
    (hborrow : ∀ c loans live t, borrowExp c loans live e = .ok t → t = [])
    (htype : ∀ c t, Check.typeOf c e = .ok t → ∃ ty, t = some ty ∧ Lower.Ty.holdsRef ty = false) :
    Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], ?_⟩
  intro out hout
  obtain ⟨hst, v, hsig, hv⟩ := heval g st out hgood hout
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  obtain ⟨⟨hinv, htyped⟩, hb⟩ := hgood
  obtain ⟨t, ht⟩ := isSome_toOption htyped
  obtain ⟨targets, hbt⟩ := isSome_toOption hb
  have htargets := hborrow _ _ _ _ hbt
  subst htargets
  obtain ⟨ty, rfl, hfree⟩ := htype _ _ ht
  have hinv : g.Inv _ st.tick := Ghost.inv_iff.mp hinv
  have hpush := hinv.pushRefFree hv hfree .local
    (g.liveAfter ++ [g.ctx.vars.length]) (by
      intro h hh hlt
      simp only [List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | hh
      · exact List.mem_append_left _ hh
      · omega)
  simp only [Ghost.post, hsig, ht, hbt, List.map_nil, List.nil_append, hst]
  exact Ghost.inv_iff.mpr hpush

theorem refFree_scalar {ty : Scalar} {n : Nat} : refFree (.scalar ty n) = true := rfl

/-- A binary operation, a checked operation, a unary operation and a length give values without
references. -/
theorem refFree_of_apply {v : Val} :
    (∀ w op ty a b, BinOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a b, CheckedOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a, UnOp.apply w op ty a = some v → refFree v = true) := by
  refine ⟨fun w op ty a b h => ?_, fun w op ty a b h => ?_, fun w op ty a h => ?_⟩
  · cases op <;> simp only [BinOp.apply, Scalar.result] at h <;>
      (try split at h) <;> simp_all <;> subst h <;> rfl
  · simp only [CheckedOp.apply] at h
    split at h
    · cases op <;> simp only at h <;> split at h <;> simp_all <;> subst h <;> rfl
    · simp at h
  · cases op <;> simp only [UnOp.apply] at h <;> (try split at h) <;> (try split at h) <;>
      simp_all <;> subst h <;> rfl

theorem pure_eq_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : b = a := by
  cases h
  rfl

theorem keeps_bin (ctx : Ctx) (op : BinOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.bin op ty l r) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro _ st out _ h
    simp only [Exp.eval] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.1 _ _ _ _ _ hv⟩
    · simp at h
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    simp only [Check.typeOf] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    refine ⟨u, pure_eq_ok h, ?_⟩
    unfold Check.binTy at hu
    cases op <;> simp only at hu <;> (try split at hu) <;> (try cases hu) <;> rfl

theorem keeps_checked (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.checked op ty l r) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro _ st out _ h
    simp only [Exp.eval] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.2.1 _ _ _ _ _ hv⟩
    · simp at h
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    simp only [Check.typeOf] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · exact ⟨_, pure_eq_ok h, rfl⟩
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      simp [throw, throwThe, MonadExceptOf.throw] at h

theorem keeps_un (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) : Keeps ctx (.un op ty a) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro _ st out _ h
    simp only [Exp.eval] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨rfl, v, rfl, refFree_of_apply.2.2 _ _ _ _ hv⟩
    · simp at h
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    simp only [Check.typeOf] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    refine ⟨u, pure_eq_ok h, ?_⟩
    unfold Check.unTy at hu
    split at hu <;> cases hu <;> rfl

theorem keeps_len (ctx : Ctx) (p : Place) : Keeps ctx (.len p) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro _ st out _ h
    simp only [Exp.eval] at h
    split at h
    · split at h <;> simp at h <;> subst h <;> exact ⟨rfl, _, rfl, rfl⟩
    · simp at h
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    simp only [Check.typeOf] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · exact ⟨_, pure_eq_ok h, rfl⟩
    · exact ⟨_, pure_eq_ok h, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Constructions -/

theorem mem_of_mapM {f : Atom → Option Val} :
    ∀ {args : List Atom} {vs : List Val}, args.mapM f = some vs → ∀ v ∈ vs, ∃ a ∈ args, f a = some v
  | [], vs, h => by simp at h; subst h; simp
  | a :: args, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨a, by simp, hv⟩
    · obtain ⟨b, hb, hfb⟩ := mem_of_mapM hvs w hw
      exact ⟨b, by simp [hb], hfb⟩

theorem exists_mem_zip {α β : Type} :
    ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length → ∀ b ∈ l2, ∃ a, (a, b) ∈ l1.zip l2
  | [], [], _, _, hb => by simp at hb
  | a :: l1, b' :: l2, hlen, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp⟩
    · obtain ⟨a', ha'⟩ := exists_mem_zip (l1 := l1) (by simpa using hlen) b hb
      exact ⟨a', List.mem_cons_of_mem _ ha'⟩
  | [], _ :: _, hlen, _, _ | _ :: _, [], hlen, _, _ => by simp at hlen

theorem allPointBelow_of_forall {lvl : Nat} :
    ∀ {vs : List Val}, (∀ v ∈ vs, pointsBelow lvl v = true) → allPointBelow lvl vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allPointBelow, Bool.and_eq_true]
    exact ⟨h v (by simp), allPointBelow_of_forall (fun w hw => h w (by simp [hw]))⟩

theorem Ghost.varTy_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) : g.varTy (level g.ctx idx) = some var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hlvl : g.ctx.vars.length - 1 - level g.ctx idx = idx := by unfold level; omega
  have hlt : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
  simp [Ghost.varTy, hlt, hlvl, hvar]

/-- An atom of a type without references, at a good visit, has a value without references. -/
theorem refFree_atom {g : Ghost} {live : List Nat} {st : State} {width : Width} {a : Atom}
    {t : Ty} {v : Val} (hinv : g.inv live st = true) (hty : Check.atomTy g.ctx a = .ok t)
    (hfree : Lower.Ty.holdsRef t = false) (hv : a.eval width st.cells = some v) :
    refFree v = true := by
  cases a with
  | var x =>
    obtain ⟨var, hvar, hvt⟩ := atomTy_var hty
    have hinv := Ghost.inv_iff.mp hinv
    have hx : x < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
    simp only [Atom.eval] at hv
    have := hinv.shapes _ _ v (Ghost.varTy_level hvar) (by rw [cellAt_var hinv.len hx, hv])
    rw [hvt] at this
    exact refFree_of_shapeOk hfree this
  | lit ty value =>
    simp only [Atom.eval] at hv
    split at hv <;> simp at hv
    subst hv
    rfl
  | unit =>
    simp only [Atom.eval] at hv
    cases hv
    rfl

theorem holdsRef_fields_false :
    ∀ {fields : TyList}, Lower.Ty.holdsRef.TyList.holdsRef fields = false →
      ∀ t ∈ fields.toList, Lower.Ty.holdsRef t = false
  | .nil, _, t, ht => by simp [TyList.toList] at ht
  | .cons f fs, h, t, ht => by
    simp only [Lower.Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at h
    simp only [TyList.toList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact holdsRef_fields_false h.2 t ht

theorem holdsRef_get_false :
    ∀ {payloads : TyList} {k : Nat} {t : Ty}, Lower.Ty.holdsRef.TyList.holdsRef payloads = false →
      payloads.get? k = some t → Lower.Ty.holdsRef t = false
  | .nil, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons f fs, 0, t, h, hk => by
    simp only [Lower.Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at h
    simp only [TyList.get?, Option.some.injEq] at hk
    subst hk
    exact h.1
  | .cons f fs, k + 1, t, h, hk => by
    simp only [Lower.Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at h
    exact holdsRef_get_false h.2 hk

theorem throw_ne_ok {α : Type} {msg : String} {a : α} :
    (throw msg : Except String α) ≠ .ok a := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- A construction the types accept builds a type without references from atoms of types
without references. -/
theorem typeOf_mk_ok {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) :
    t = some ty ∧ Lower.Ty.holdsRef ty = false ∧ ∃ tys, Check.checkArgs ctx tys args = .ok () ∧
      ∀ t' ∈ tys, Lower.Ty.holdsRef t' = false := by
  simp only [Check.typeOf] at h
  split at h
  · obtain ⟨_, h, _⟩ := bind_eq_ok h
    exact absurd h throw_ne_ok
  · rename_i hr
    have hfree : Lower.Ty.holdsRef ty = false := by simpa using hr
    split at h
    · rename_i fields _
      obtain ⟨_, hm, h⟩ := bind_eq_ok h
      refine ⟨pure_eq_ok h, hfree, fields.toList, hm, holdsRef_fields_false ?_⟩
      simpa [Lower.Ty.holdsRef] using hfree
    · rename_i elem n
      split at h
      · obtain ⟨_, h, _⟩ := bind_eq_ok h
        exact absurd h throw_ne_ok
      · obtain ⟨_, hm, h⟩ := bind_eq_ok h
        refine ⟨pure_eq_ok h, hfree, List.replicate n elem, hm, fun t' ht' => ?_⟩
        rw [List.eq_of_mem_replicate ht']
        simpa [Lower.Ty.holdsRef] using hfree
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      exact absurd h throw_ne_ok

theorem keeps_mk (ctx : Ctx) (ty : Ty) (args : List Atom) : Keeps ctx (.mk ty args) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro g st out hgood h
    simp only [CVisit.good, Bool.and_eq_true] at hgood
    obtain ⟨⟨hinv, htyped⟩, _⟩ := hgood
    obtain ⟨t, ht⟩ := isSome_toOption htyped
    obtain ⟨_, _, tys, hargs, hfree⟩ := typeOf_mk_ok ht
    obtain ⟨hlen, htys⟩ := checkArgs_ok hargs
    simp only [Exp.eval, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    refine ⟨rfl, _, rfl, allPointBelow_of_forall fun v hv => ?_⟩
    obtain ⟨a, ha, hav⟩ := mem_of_mapM hvs v hv
    obtain ⟨t', ht'⟩ := exists_mem_zip hlen a ha
    exact refFree_atom hinv (htys _ ht') (hfree t' (List.of_mem_zip ht').1) hav
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    exact ⟨ty, (typeOf_mk_ok h).1, (typeOf_mk_ok h).2.1⟩

/-- An enum constructor the types accept builds a type without references from a payload of a
type without references. -/
theorem typeOf_ctor_ok {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    t = some ty ∧ Lower.Ty.holdsRef ty = false ∧
      ∃ t', Check.atomTy ctx payload = .ok t' ∧ Lower.Ty.holdsRef t' = false := by
  simp only [Check.typeOf] at h
  split at h
  · obtain ⟨_, h, _⟩ := bind_eq_ok h
    exact absurd h throw_ne_ok
  · rename_i hr
    have hfree : Lower.Ty.holdsRef ty = false := by simpa using hr
    split at h
    · rename_i payloads _
      split at h
      · rename_i t' hget
        obtain ⟨_, hm, h⟩ := bind_eq_ok h
        simp only [Check.expectAtom] at hm
        obtain ⟨t'', hty, hm⟩ := bind_eq_ok hm
        have hbeq : (t'' == t') = true := by
          cases hb : (t'' == t')
          · simp [hb, throw_ne_ok] at hm
          · rfl
        refine ⟨pure_eq_ok h, hfree, t'', hty, ?_⟩
        rw [eq_of_beq hbeq]
        exact holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hfree) hget
      · obtain ⟨_, h, _⟩ := bind_eq_ok h
        exact absurd h throw_ne_ok
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      exact absurd h throw_ne_ok

theorem keeps_ctor (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    Keeps ctx (.ctor ty tag payload) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro g st out hgood h
    simp only [CVisit.good, Bool.and_eq_true] at hgood
    obtain ⟨⟨hinv, htyped⟩, _⟩ := hgood
    obtain ⟨t, ht⟩ := isSome_toOption htyped
    obtain ⟨_, _, t', hty, hfree⟩ := typeOf_ctor_ok ht
    simp only [Exp.eval, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    refine ⟨rfl, _, rfl, ?_⟩
    show pointsBelow 0 (.enum tag v) = true
    simp only [pointsBelow]
    exact refFree_atom hinv hty hfree hv
  · intro c loans live t h
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact pure_eq_ok h
  · intro c t h
    exact ⟨ty, (typeOf_ctor_ok h).1, (typeOf_ctor_ok h).2.1⟩

end Millipede.Borrow.NoAlias

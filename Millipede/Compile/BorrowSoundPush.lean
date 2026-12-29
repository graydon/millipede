module

public import Millipede.Compile.BorrowSoundSteps

/-!
# Pushing a value

`Ghost.Inv.push` proves that pushing a value as a new variable keeps the invariant when the
value's own references are fine, `PushOk`: they point at older cells without references, they
are apart, the value has the shape of its type, the new variable's loans cover its references,
and they conflict with no live reference without a loan.

A value without references meets these at once, `Ghost.Inv.pushRefFree`, so the operations on
scalars and lengths keep the invariant (`keeps_bin`, `keeps_checked`, `keeps_un`, `keeps_len`).
The type check gives each atom of a construction a type without references, whose cell holds
none, so `keeps_mk` and `keeps_ctor` prove that the constructions keep it too.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Values without references -/

mutual
/-- A value points below a level exactly when every reference it holds does. -/
public theorem pointsBelow_held {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true ↔ ∀ x ∈ held v, x.span.path.root < lvl
  | .unit | .scalar .. | .ref _ | .slice .. => by simp [pointsBelow, held]
  | .agg elems => allPointBelow_held elems 0
  | .enum _ payload => pointsBelow_held payload
/-- A list of values points below a level exactly when every reference it holds does. -/
public theorem allPointBelow_held {lvl : Nat} :
    ∀ (vs : List Val) (k : Nat),
      allPointBelow lvl vs = true ↔ ∀ x ∈ heldElems k vs, x.span.path.root < lvl
  | [], _ => by simp [allPointBelow, heldElems]
  | v :: vs, k => by
    simp [allPointBelow, heldElems, pointsBelow_held v, allPointBelow_held vs (k + 1), or_imp,
      forall_and]
end

/-- A value that points below level `a` also points below any higher level `b`. -/
public theorem pointsBelow_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (v : Val), pointsBelow a v = true → pointsBelow b v = true := fun v h =>
  (pointsBelow_held v).mpr fun x hx => Nat.le_trans ((pointsBelow_held v).mp h x hx) hab

/-! ## The store and the checker's state after a push -/

/-- Looking up a cell after pushing `v` returns `v` at the top level and leaves older levels
unchanged. -/
public theorem cellAt_push (st : State) (v : Val) (lvl : Nat) :
    (st.push v).cellAt lvl = if lvl = st.cells.length then some v else st.cellAt lvl := by
  unfold State.cellAt State.push
  grind

/-- A variable declaration pushed onto or popped from a checker context, holding its type and
binder kind. This is data. -/
public structure BoundVar where
  /-- the type of the bound variable -/
  ty : Ty
  /-- the binder kind of the variable -/
  binder : Check.Binder

/-- The checker's state with one more variable, of type `ty`. -/
@[expose]
public def Ghost.pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) : Ghost :=
  { g with ctx := g.ctx.push ty binder }

/-- Pushing a new variable preserves the recorded types of all older variables. -/
public theorem Ghost.varTy_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) : (g.pushVar ty binder).varTy h = g.varTy h := by
  simp only [Ghost.varTy, Ghost.pushVar, Check.Ctx.push]
  grind

/-- Pushing a new variable preserves the exclusiveness of every older variable's reference slot. -/
public theorem Ghost.exclusiveAt_pushVar (g : Ghost) (var : BoundVar) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.pushVar var.ty var.binder).exclusiveAt h x = g.exclusiveAt h x := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_pushVar g var.ty var.binder hh]

/-! ## Shapes -/

/-- Unpacking a successful `refPair` check reveals the pair's two exclusive reference fields and
non-linear flag. -/
public theorem refPair_eq {fields : TyList} {linear : Bool} {a b : Ty}
    (h : refPair fields linear = some (a, b)) :
    fields = .cons (.ref true a) (.cons (.ref true b) .nil) ∧ linear = false := by
  unfold refPair at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- A value has the shape of a type without references exactly when it holds no reference. -/
private theorem shapeOk_eq_refFree {ty : Ty} (v : Val) (hty : Lower.Ty.holdsRef ty = false) :
    shapeOk ty v = refFree v := by
  cases ty with
  | struct fields linear =>
    simp only [shapeOk]
    split
    · obtain ⟨rfl, rfl⟩ := refPair_eq ‹_›
      simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at hty
    · simp [hty]
  | _ => simp_all [shapeOk, Lower.Ty.holdsRef]

/-- A value without references has the shape of a type without references. -/
public theorem shapeOk_of_refFree {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (hv : refFree v = true) : shapeOk ty v = true := by
  rw [shapeOk_eq_refFree v hty]
  exact hv

/-- A value with the shape of a type without references holds none. -/
public theorem refFree_of_shapeOk {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (h : shapeOk ty v = true) : refFree v = true := by
  rw [← shapeOk_eq_refFree v hty]
  exact h

/-! ## References point below their cell -/

/-- Every reference held by a value pointing below `lvl` has root strictly below `lvl`. -/
public theorem held_root_lt {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true → ∀ x ∈ held v, x.span.path.root < lvl := fun v =>
  (pointsBelow_held v).mp

/-- A reference-free value holds no references. -/
public theorem held_of_refFree : ∀ (v : Val), refFree v = true → held v = [] := fun v h =>
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => Nat.not_lt_zero _ (held_root_lt v h x hx)

/-- Every value stored in `st.cells` lies at some valid level of `st`. -/
public theorem State.mem_cells {st : State} {w : Val} (hw : w ∈ st.cells) :
    ∃ lvl, lvl < st.cells.length ∧ st.cellAt lvl = some w := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw
  refine ⟨st.cells.length - 1 - i, by omega, ?_⟩
  unfold State.cellAt
  grind

/-- Every reference held in a state whose references point down names an existing cell. -/
public theorem root_lt_of_down {st : State} (hdown : pointsDown st = true) {w : Val}
    (hw : w ∈ st.cells) {x : Held} (hx : x ∈ held w) : x.span.path.root < st.cells.length := by
  obtain ⟨lvl, hl, hc⟩ := State.mem_cells hw
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  have hlt := held_root_lt w (by simpa [hc] using hdown lvl hl) x hx
  omega

/-! ## Pairs -/

/-- Span touching is symmetric. -/
public theorem Span.touches_comm (a b : Span) : a.touches b = b.touches a := by
  unfold Span.touches
  grind

/-- Pair compatibility is symmetric. -/
private theorem Ghost.pairOk_comm (g : Ghost) (live : List Nat) (a b : Nat × Held) :
    g.pairOk live a b = g.pairOk live b a := by
  simp only [Ghost.pairOk, Span.touches_comm b.2.span a.2.span, bne_comm (a := b.1)]
  grind

/-- Proof-only evidence allowing `Ghost.pairOk` to transfer from `(g, live)` to `(g', live')`. -/
public structure PairTransfer (g g' : Ghost) (live live' : List Nat) (a b : Nat × Held) : Prop where
  /-- every loan of `g` remains present in `g'` -/
  loans : ∀ l ∈ g.loans, l ∈ g'.loans
  /-- exclusiveness of reference `a` is unchanged -/
  exclA : g'.exclusiveAt a.1 a.2 = g.exclusiveAt a.1 a.2
  /-- exclusiveness of reference `b` is unchanged -/
  exclB : g'.exclusiveAt b.1 b.2 = g.exclusiveAt b.1 b.2
  /-- both holders live in `live'` implies both live in `live` -/
  liveSub : a.1 ∈ live' → b.1 ∈ live' → a.1 ∈ live ∧ b.1 ∈ live

/-- A fine pair stays fine with more loans, the same exclusiveness and no more live holders. -/
public theorem Ghost.pairOk_transfer {g g' : Ghost} {live live' : List Nat} {a b : Nat × Held}
    (h : g.pairOk live a b = true) (tr : PairTransfer g g' live live' a b) :
    g'.pairOk live' a b = true := by
  have hloans := tr.loans
  have hexa := tr.exclA
  have hexb := tr.exclB
  have hlive := tr.liveSub
  simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, hexa, hexb] at *
  grind

/-! ## Pushing a value -/

/-- The references held after a push are those held before and those of the pushed value. -/
public theorem Ghost.heldAt_push {g : Ghost} {st : State} {v : Val} (ty : Ty)
    (binder : Check.Binder) (hlen : st.cells.length = g.base + g.ctx.vars.length) :
    (g.pushVar ty binder).heldAt (st.push v) =
      g.heldAt st ++ (held v).map (g.ctx.vars.length, ·) := by
  simp only [Ghost.heldAt, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.range_succ,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, cellAt_push, hlen,
    ↓reduceIte]
  rw [List.flatMap_def, List.flatMap_def]
  exact
    congrArg (· ++ _)
      (congrArg List.flatten
        (List.map_congr_left fun h hh => by simp [Nat.ne_of_lt (List.mem_range.mp hh)]))

/-- Every entry in `Ghost.heldAt` belongs to an in-scope variable level. -/
public theorem mem_heldAt_lt {g : Ghost} {st : State} {a : Nat × Held} (ha : a ∈ g.heldAt st) :
    a.1 < g.ctx.vars.length := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
  grind

/-- A value pushed as a new variable, with its type, binder and targets. This is data. -/
public structure Pushed where
  /-- the type of the new variable -/
  ty : Ty
  /-- how the new variable is bound -/
  binder : Check.Binder
  /-- the places the value points at -/
  targets : List Target
  /-- the value -/
  v : Val

/-- The checker's state after a value is pushed as a new variable that borrows its targets. -/
@[expose]
public def Ghost.pushed (g : Ghost) (p : Pushed) : Ghost :=
  { g.pushVar p.ty p.binder with loans := p.targets.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans }

/-- The checker's state after a `let` binds a value of type `ty` that points at `targets`. -/
@[expose]
public def Ghost.value (g : Ghost) (ty : Ty) (targets : List Target) : Ghost :=
  g.pushed ⟨ty, .local, targets, .unit⟩

/-- What pushing a value as a new variable needs. This is proof-only evidence. -/
public structure PushOk (g : Ghost) (live : List Nat) (st : State) (p : Pushed) (live' : List Nat) :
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
  pairs :
    ∀ x ∈ held p.v, ∀ b ∈ g.heldAt st, (g.pushed p).pairOk live' (g.ctx.vars.length, x) b = true

/-- Pushing a variable preserves the exclusiveness of every older variable's reference slot. -/
public theorem Ghost.exclusiveAt_pushed (g : Ghost) (p : Pushed) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) : (g.pushed p).exclusiveAt h x = g.exclusiveAt h x :=
  Ghost.exclusiveAt_pushVar g ⟨p.ty, p.binder⟩ hh x

/-- The newly pushed variable has the pushed type at the top level. -/
public theorem Ghost.varTy_pushed_top (g : Ghost) (p : Pushed) :
    (g.pushed p).varTy g.ctx.vars.length = some p.ty := by
  simp [Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

/-- Pushing a value keeps `pointsDown` when the pushed value points below the old store size. -/
private theorem PushOk.pointsDown_push {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') : pointsDown (st.push p.v) = true := by
  have hd := h.old.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
  intro lvl hl
  by_cases heq : lvl = st.cells.length
  · simpa [cellAt_push, heq] using h.down
  · simpa [cellAt_push, heq] using
      hd lvl
        (by
          simp [State.push] at hl
          omega)

/-- Pushing a value preserves cell shapes for both old variables and the new top variable. -/
private theorem PushOk.shapes_push {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') :
    ∀ hv t w,
      (g.pushed p).varTy hv = some t →
        (st.push p.v).cellAt ((g.pushed p).base + hv) = some w → shapeOk t w = true := by
  have hlen := h.old.len
  intro hv t w ht hw
  by_cases hlt : hv < g.ctx.vars.length
  · have hcell : (st.push p.v).cellAt (g.base + hv) = st.cellAt (g.base + hv) := by
      simp [cellAt_push, show g.base + hv ≠ st.cells.length by omega]
    exact
      h.old.shapes hv t w ((Ghost.varTy_pushVar g p.ty p.binder hlt).symm.trans ht)
        (hcell.symm.trans hw)
  · have hlt' := Ghost.varTy_lt ht
    obtain rfl : hv = g.ctx.vars.length := by
      simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlt'
      omega
    rw [Ghost.varTy_pushed_top, Option.some.injEq] at ht
    simp [cellAt_push, hlen, Ghost.pushed, Ghost.pushVar] at hw
    subst ht hw
    exact h.shape

/-- Pushing a value keeps loan coverage and pair compatibility across all held references. -/
private theorem PushOk.covered_and_pairs {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') :
    (∀ a ∈ (g.pushed p).heldAt (st.push p.v), (g.pushed p).covered a.1 a.2 = true) ∧
      ∀ a ∈ (g.pushed p).heldAt (st.push p.v),
        ∀ b ∈ (g.pushed p).heldAt (st.push p.v), (g.pushed p).pairOk live' a b = true := by
  have hheld :
    (g.pushed p).heldAt (st.push p.v) = g.heldAt st ++ (held p.v).map (g.ctx.vars.length, ·) :=
    Ghost.heldAt_push p.ty p.binder h.old.len
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [hheld] at ha
    rcases List.mem_append.mp ha with ha | hxm
    · have hc := h.old.covered a ha
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        Ghost.exclusiveAt_pushed g p (mem_heldAt_lt ha)] at hc ⊢
      exact hc.imp_right fun ⟨l, hl, hpart⟩ => ⟨l, by simp [Ghost.pushed, hl], hpart⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hxm
      exact h.covered x hx
  · intro a ha b hb
    simp only [hheld, List.mem_append, List.mem_map] at ha hb
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact
        Ghost.pairOk_transfer (h.old.pairs a ha b hb)
          { loans := fun _ hl => by simp [Ghost.pushed, hl]
            exclA := Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt ha) _
            exclB := Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt hb) _
            liveSub := fun h1 h2 =>
              ⟨h.liveSub _ h1 (mem_heldAt_lt ha), h.liveSub _ h2 (mem_heldAt_lt hb)⟩ }
    · rw [Ghost.pairOk_comm]
      exact h.pairs y hy a ha
    · exact h.pairs x hx b hb
    · simp [Ghost.pairOk]

/-- Pushing a value as a new variable keeps the invariant when the value's own references are
fine. The old cells do not move, and the old loans still cover and link what they did. -/
public theorem Ghost.Inv.push {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    {live' : List Nat} (h : PushOk g live st p live') : (g.pushed p).Inv live' (st.push p.v) := by
  have hold := h.old
  have hlen := hold.len
  have hcell : ∀ lvl < st.cells.length, (st.push p.v).cellAt lvl = st.cellAt lvl := fun _ hl => by
    simp [cellAt_push, Nat.ne_of_lt hl]
  have hcp := h.covered_and_pairs
  refine ⟨?_, h.pointsDown_push, ?_, ?_, h.shapes_push, ?_, hcp.1, hcp.2⟩
  · simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]
    omega
  · intro lvl (hl : lvl < g.base)
    rw [hcell lvl (by omega)]
    exact hold.targets lvl hl
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨h.apart, fun x hx => ?_⟩
      rw [hcell _ (held_root_lt _ h.down x hx)]
      exact h.pointsAt x hx
    · refine ⟨(hold.cells _ hw).1, fun x hx => ?_⟩
      rw [hcell _ (root_lt_of_down hold.down hw hx)]
      exact (hold.cells _ hw).2 x hx
  · intro l hl
    rcases List.mem_append.mp hl with hm | hl
    · obtain ⟨_, ht, rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.lt_succ_self _, h.scope _ ht⟩
    · exact ⟨Nat.lt_succ_of_lt (hold.scope l hl).1, (hold.scope l hl).2⟩

/-- A reference-free value pushed onto the store with its variable declaration. This is data. -/
public structure PushFree where
  /-- the type of the pushed variable -/
  ty : Ty
  /-- the binder kind of the pushed variable -/
  binder : Check.Binder
  /-- the pushed value -/
  val : Val

/-- Proof-only evidence that pushing `p : PushFree` onto `g` introduces no references and keeps
old live variables live. -/
public structure PushFreeOk (g : Ghost) (live live' : List Nat) (p : PushFree) : Prop where
  /-- the pushed value holds no reference -/
  valRefFree : refFree p.val = true
  /-- the pushed variable's type holds no reference -/
  tyRefFree : Lower.Ty.holdsRef p.ty = false
  /-- every old variable live after the push was live before it -/
  liveSub : ∀ x ∈ live', x < g.ctx.vars.length → x ∈ live

/-- Pushing a value without references as a new variable of a type without references keeps
the invariant, for any live variables among which the old ones are live before the push. -/
public theorem Ghost.Inv.pushRefFree {g : Ghost} {live live' : List Nat} {st : State} {p : PushFree}
    (h : g.Inv live st) (ok : PushFreeOk g live live' p) :
    (g.pushVar p.ty p.binder).Inv live' (st.push p.val) := by
  have hh := held_of_refFree p.val ok.valRefFree
  have hpushed :=
    Ghost.Inv.push (p := ⟨p.ty, p.binder, [], p.val⟩) (live' := live')
      { old := h
        liveSub := ok.liveSub
        down := pointsBelow_mono (Nat.zero_le _) p.val ok.valRefFree
        apart := by simp [hh, heldApart]
        pointsAt := by simp [hh]
        shape := shapeOk_of_refFree ok.tyRefFree ok.valRefFree
        scope := by simp
        covered := by simp [hh]
        pairs := by simp [hh] }
  exact Ghost.Inv.congr hpushed ⟨rfl, by simp [Ghost.pushed, Ghost.pushVar], rfl⟩

/-! ## Operations on scalars -/

/-- A term whose run is its own visit, that finishes with a value without references in the
ticked state, whose borrow check gives no places and whose type check gives a type without
references, keeps the invariant. -/
public theorem keeps_of_refFree_value {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval :
      ∀ g st out,
        CVisit.good ⟨⟨e, st⟩, g⟩ = true →
          e.eval ctx st = some out →
          out.state = st.tick ∧ ∃ v, out.signal = .normal v ∧ refFree v = true)
    (hborrow : ∀ c loans live t, borrowExp c loans live e = .ok t → t = [])
    (htype : ∀ c t, Check.typeOf c e = .ok t → ∃ ty, t = some ty ∧ Lower.Ty.holdsRef ty = false) :
    Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], fun out hout => ?_⟩
  obtain ⟨hst, hnorm⟩ := heval g st out hgood hout
  obtain ⟨v, hsig, hv⟩ := hnorm
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  obtain ⟨t, ht⟩ := isSome_toOption hgood.1.2
  obtain ⟨_, hbt⟩ := isSome_toOption hgood.2
  cases hborrow g.borrowCtx g.loans g.liveAfter _ hbt
  obtain ⟨ty, rfl, hfree⟩ := htype _ _ ht
  have hpush :=
    (Ghost.inv_iff.mp hgood.1.1 : g.Inv _ st.tick).pushRefFree (p := ⟨ty, .local, v⟩) (live' :=
      g.liveAfter ++ [g.ctx.vars.length])
      { valRefFree := hv
        tyRefFree := hfree
        liveSub := fun x hx hlt =>
          List.mem_append_left _
            ((List.mem_append.mp hx).resolve_right
              (by
                simp only [List.mem_singleton]
                omega)) }
  simpa [Ghost.post, hsig, ht, hbt, hst, Ghost.pushVar] using Ghost.inv_iff.mpr hpush

/-- A monadic bind ending in `pure []` succeeds only with the empty target list. -/
private theorem bind_nil {α : Type} {x : Except String α} {t : List Target}
    (h : (x >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;> cases h
  rfl

/-- Two monadic binds ending in `pure []` succeed only with the empty target list. -/
private theorem bind2_nil {α β : Type} {x : Except String α} {y : Except String β} {t : List Target}
    (h : (x >>= fun _ => y >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;>
    first
    | cases h
    | exact bind_nil h

/-- A scalar result holds no reference. -/
private theorem result_refFree {c : Bool} {n : Nat} {ty : Scalar} {v : Val}
    (h : ty.result c n = some v) : refFree v = true := by
  unfold Scalar.result at h
  split at h <;> cases h
  rfl

/-- Binary, checked and unary operations give values without references. -/
public theorem refFree_of_apply {v : Val} :
    (∀ w op ty a b, BinOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a b, CheckedOp.apply w op ty a b = some v → refFree v = true) ∧
      (∀ w op ty a, UnOp.apply w op ty a = some v → refFree v = true) := by
  refine ⟨fun w op ty a b h => ?_, fun w op ty a b h => ?_, fun w op ty a h => ?_⟩
  · simp only [BinOp.apply] at h
    split at h <;> cases op <;>
      first
      | exact result_refFree h
      | ( cases h
          rfl)
      | cases h
  · simp only [CheckedOp.apply] at h
    split at h <;>
      first
      | cases h
      | (cases op <;> cases h <;> split <;> rfl)
  · cases op <;> simp only [UnOp.apply] at h <;> (try cases ty) <;> (try split at h) <;> cases h <;>
      rfl

/-- `pure a = .ok b` forces `b = a`. -/
public theorem pure_eq_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : b = a :=
  (Except.ok.inj h).symm

/-- Binary scalar operations keep the invariant. -/
public theorem keeps_bin (ctx : Ctx) (op : BinOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.bin op ty l r) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _g _st _out _good h => ?_)
      (fun _c _loans _live _t => bind2_nil) (fun _c _t h => ?_)
  · simp only [Exp.eval] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨rfl, v, rfl, refFree_of_apply.1 ctx.width op ty _ _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, hp⟩ := bind_eq_ok h
    cases hp
    refine ⟨t, rfl, ?_⟩
    cases op <;> simp only [Check.binTy] at ht <;> (try split at ht) <;> cases ht <;> rfl

/-- Checked arithmetic operations keep the invariant. -/
public theorem keeps_checked (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.checked op ty l r) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _g _st _out _good h => ?_)
      (fun _c _loans _live _t => bind2_nil) (fun _c _t h => ?_)
  · simp only [Exp.eval] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨rfl, v, rfl, refFree_of_apply.2.1 ctx.width op ty _ _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> cases h
    exact ⟨_, rfl, rfl⟩

/-- Unary scalar operations keep the invariant. -/
public theorem keeps_un (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) :
    Keeps ctx (.un op ty a) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _g _st _out _good h => ?_)
      (fun _c _loans _live _t => bind_nil) (fun _c _t h => ?_)
  · simp only [Exp.eval] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨rfl, v, rfl, refFree_of_apply.2.2 ctx.width op ty _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, hp⟩ := bind_eq_ok h
    cases hp
    refine ⟨t, rfl, ?_⟩
    simp only [Check.unTy] at ht
    (repeat' split at ht) <;> cases ht <;> rfl

/-- Length queries keep the invariant. -/
public theorem keeps_len (ctx : Ctx) (p : Place) : Keeps ctx (.len p) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _g _st _out _good h => ?_)
      (fun _c _loans _live _t => bind_nil) (fun _c _t h => ?_)
  · simp only [Exp.eval] at h
    (repeat' split at h) <;> cases h <;> exact ⟨rfl, _, rfl, rfl⟩
  · obtain ⟨ty, _, h⟩ := bind_eq_ok h
    cases ty <;>
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h <;>
      (try split at h) <;>
      cases h <;>
      exact ⟨_, rfl, rfl⟩

/-! ## Constructions -/

/-- Every element in the output of `args.mapM f` comes from some atom in `args`. -/
public theorem mem_of_mapM {f : Atom → Option Val} :
    ∀ {args : List Atom} {vs : List Val}, args.mapM f = some vs → ∀ v ∈ vs, ∃ a ∈ args, f a = some v
  | [], _, h, _, hv => by simp_all
  | a :: as, _, h, v, hv => by
    obtain ⟨w, ws, hcons⟩ := mapM_cons_ok h
    rw [hcons.eq] at hv
    rcases List.mem_cons.mp hv with rfl | hw
    · exact ⟨a, .head _, hcons.head⟩
    · obtain ⟨a', ha', hfa'⟩ := mem_of_mapM hcons.tail v hw
      exact ⟨a', .tail _ ha', hfa'⟩

/-- A list whose elements each point below `lvl` satisfies `allPointBelow lvl`. -/
private theorem allPointBelow_of_forall {lvl : Nat} :
    ∀ {vs : List Val}, (∀ v ∈ vs, pointsBelow lvl v = true) → allPointBelow lvl vs = true
  | [], _ => rfl
  | _ :: _, h => by simp_all [allPointBelow, allPointBelow_of_forall]

/-- Inputs for showing an evaluated atom holds no reference. This is data. -/
private structure AtomCheck where
  /-- the target word width -/
  width : Width
  /-- the atom being evaluated -/
  atom : Atom
  /-- the type assigned to the atom -/
  ty : Ty
  /-- the evaluated value -/
  val : Val

/-- Proof-only evidence that an atom evaluates to `ev.val` at a valid invariant state with a
reference-free type. -/
private structure AtomCheckOk (g : Ghost) (live : List Nat) (st : State) (ev : AtomCheck) :
    Prop where
  /-- the borrow invariant holds at `st` -/
  inv : g.inv live st = true
  /-- the atom has type `ev.ty` -/
  typed : Check.atomTy g.ctx ev.atom = .ok ev.ty
  /-- the atom's type holds no reference -/
  noRef : Lower.Ty.holdsRef ev.ty = false
  /-- the atom evaluates to `ev.val` -/
  eval : ev.atom.eval ev.width st.cells = some ev.val

/-- An atom of a type without references, at a good visit, has a value without references. -/
private theorem refFree_atom {g : Ghost} {live : List Nat} {st : State} {ev : AtomCheck}
    (ok : AtomCheckOk g live st ev) : refFree ev.val = true := by
  have hty := ok.typed
  have hv := ok.eval
  cases ha : ev.atom with
  | var idx =>
    rw [ha] at hty hv
    obtain ⟨w, hvar, hwty⟩ := atomTy_var hty
    have hinv := Ghost.inv_iff.mp ok.inv
    have hcell : st.cellAt (g.base + level g.ctx idx) = some ev.val := by
      rw [cellAt_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1]
      exact hv
    have hnoRef : Lower.Ty.holdsRef w.ty = false := by
      rw [hwty]
      exact ok.noRef
    exact refFree_of_shapeOk hnoRef (hinv.shapes _ _ ev.val (Ghost.varTy_level hvar) hcell)
  | lit _ _ =>
    rw [ha] at hv
    simp only [Atom.eval] at hv
    split at hv
    · rw [← Option.some.inj hv]
      rfl
    · cases hv
  | unit =>
    rw [ha] at hv
    simp only [Atom.eval] at hv
    rw [← Option.some.inj hv]
    rfl

/-- Every field type in a reference-free `TyList` holds no reference. -/
public theorem holdsRef_fields_false :
    ∀ {fields : TyList},
      Lower.Ty.holdsRef.TyList.holdsRef fields = false →
        ∀ t ∈ fields.toList, Lower.Ty.holdsRef t = false
  | .nil, _, _, ht => by cases ht
  | .cons _ _, h, _, ht => by
    have hb := Bool.or_eq_false_iff.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hb.1
    · exact holdsRef_fields_false hb.2 _ ht

/-- Any payload type retrieved from a reference-free `TyList` holds no reference. -/
public theorem holdsRef_get_false :
    ∀ {payloads : TyList} {k : Nat} {t : Ty},
      Lower.Ty.holdsRef.TyList.holdsRef payloads = false →
        payloads.get? k = some t → Lower.Ty.holdsRef t = false
  | .nil, _, _, _, hk => by cases hk
  | .cons _ _, 0, _, h, hk => by
    cases hk
    exact (Bool.or_eq_false_iff.mp h).1
  | .cons _ _, _ + 1, _, h, hk => holdsRef_get_false (Bool.or_eq_false_iff.mp h).2 hk

/-- A `throw` error is never equal to `.ok`. -/
public theorem throw_ne_ok {α : Type} {msg : String} {a : α} :
    (throw msg : Except String α) ≠ .ok a :=
  nofun

/-- Proof-only evidence extracted from a well-typed `.mk ty args` construction. -/
private structure MkTyOk (ctx : Check.Ctx) (ty : Ty) (args : List Atom) (t : Option Ty) : Prop where
  /-- the inferred result type is `some ty` -/
  eqTy : t = some ty
  /-- the constructed type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the arguments match a list of reference-free component types -/
  argsOk : ∃ tys, Check.checkArgs ctx tys args = .ok () ∧ ∀ t' ∈ tys, Lower.Ty.holdsRef t' = false

/-- A construction the types accept has a type without references, built from such atoms. -/
private theorem typeOf_mk_ok {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) : MkTyOk ctx ty args t := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  · exact
      ⟨rfl, by simp [Lower.Ty.holdsRef, *], _, ‹_›, fun _ ht' => by
        simp_all [List.eq_of_mem_replicate ht']⟩
  · exact
      ⟨rfl, by simp [Lower.Ty.holdsRef, *], _, ‹_›,
        holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using ‹_›)⟩

/-- Aggregate constructions keep the invariant. -/
public theorem keeps_mk (ctx : Ctx) (ty : Ty) (args : List Atom) : Keeps ctx (.mk ty args) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun g _st _out hg h => ?_)
      (fun _c _loans _live _t => bind_nil) (fun _c _t h => ?_)
  · simp only [CVisit.good, Bool.and_eq_true] at hg
    obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
    have hmk := typeOf_mk_ok ht
    obtain ⟨tys, hargs, hfree⟩ := hmk.argsOk
    obtain ⟨hlen, htys⟩ := checkArgs_ok hargs
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨rfl, _, rfl, allPointBelow_of_forall fun v hv => ?_⟩
    obtain ⟨a, ha, hav⟩ := mem_of_mapM hvs v hv
    rw [← List.map_snd_zip (l₁ := tys) (l₂ := args) (by omega)] at ha
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp ha
    exact
      refFree_atom (ev := ⟨ctx.width, pair.2, pair.1, v⟩)
        ⟨hg.1.1, htys _ hpair, hfree pair.1 (List.of_mem_zip hpair).1, hav⟩
  · have hmk := typeOf_mk_ok h
    exact ⟨ty, hmk.eqTy, hmk.noRef⟩

/-- Proof-only evidence extracted from a well-typed `.ctor ty tag payload` expression. -/
private structure CtorTyOk (ctx : Check.Ctx) (ty : Ty) (payload : Atom) (t : Option Ty) : Prop where
  /-- the inferred result type is `some ty` -/
  eqTy : t = some ty
  /-- the enum type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the payload atom has a reference-free type -/
  payloadOk : ∃ t', Check.atomTy ctx payload = .ok t' ∧ Lower.Ty.holdsRef t' = false

/-- An enum constructor the types accept has a type and a payload without references. -/
private theorem typeOf_ctor_ok {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    CtorTyOk ctx ty payload t := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  exact ⟨rfl, by simp [Lower.Ty.holdsRef, *], _, expectAtom_ok ‹_›, holdsRef_get_false ‹_› ‹_›⟩

/-- Enum constructors keep the invariant. -/
public theorem keeps_ctor (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    Keeps ctx (.ctor ty tag payload) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun g _st _out hg h => ?_)
      (fun _c _loans _live _t => bind_nil) (fun _c _t h => ?_)
  · simp only [CVisit.good, Bool.and_eq_true] at hg
    obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
    have hctor := typeOf_ctor_ok ht
    obtain ⟨t', hty, hfree⟩ := hctor.payloadOk
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, _, rfl, refFree_atom (ev := ⟨ctx.width, payload, t', v⟩) ⟨hg.1.1, hty, hfree, hv⟩⟩
  · have hctor := typeOf_ctor_ok h
    exact ⟨ty, hctor.eqTy, hctor.noRef⟩

end Millipede.Borrow.NoAlias

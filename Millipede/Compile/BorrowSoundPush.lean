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

public theorem pointsBelow_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (v : Val), pointsBelow a v = true → pointsBelow b v = true := fun v h =>
  (pointsBelow_held v).mpr fun x hx => Nat.le_trans ((pointsBelow_held v).mp h x hx) hab

/-! ## The store and the checker's state after a push -/

public theorem cellAt_push (st : State) (v : Val) (lvl : Nat) :
    (st.push v).cellAt lvl = if lvl = st.cells.length then some v else st.cellAt lvl := by
  unfold State.cellAt State.push; grind

/-- The checker's state with one more variable, of type `ty`. -/
@[expose] public def Ghost.pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) : Ghost :=
  { g with ctx := g.ctx.push ty binder }

public theorem Ghost.varTy_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) : (g.pushVar ty binder).varTy h = g.varTy h := by
  simp only [Ghost.varTy, Ghost.pushVar, Check.Ctx.push]; grind

public theorem Ghost.exclusiveAt_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) :
    (g.pushVar ty binder).exclusiveAt h x = g.exclusiveAt h x := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_pushVar g ty binder hh]

/-! ## Shapes -/

public theorem refPair_eq {fields : TyList} {linear : Bool} {a b : Ty}
    (h : refPair fields linear = some (a, b)) :
    fields = .cons (.ref true a) (.cons (.ref true b) .nil) ∧ linear = false := by
  unfold refPair at h; split at h <;> cases h; exact ⟨rfl, rfl⟩

/-- A value has the shape of a type without references exactly when it holds no reference. -/
private theorem shapeOk_eq_refFree {ty : Ty} (v : Val) (hty : Lower.Ty.holdsRef ty = false) :
    shapeOk ty v = refFree v := by
  cases ty with
  | struct fields linear =>
    simp only [shapeOk]; split
    · obtain ⟨rfl, rfl⟩ := refPair_eq ‹_›;
      simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at hty
    · simp [hty]
  | _ => simp_all [shapeOk, Lower.Ty.holdsRef]

/-- A value without references has the shape of a type without references. -/
public theorem shapeOk_of_refFree {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (hv : refFree v = true) : shapeOk ty v = true :=
  shapeOk_eq_refFree v hty ▸ hv

/-- A value with the shape of a type without references holds none. -/
public theorem refFree_of_shapeOk {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (h : shapeOk ty v = true) : refFree v = true :=
  shapeOk_eq_refFree v hty ▸ h

/-! ## References point below their cell -/

public theorem held_root_lt {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true → ∀ x ∈ held v, x.span.path.root < lvl := fun v =>
  (pointsBelow_held v).mp

public theorem held_of_refFree : ∀ (v : Val), refFree v = true → held v = [] := fun v h =>
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => Nat.not_lt_zero _ (held_root_lt v h x hx)

public theorem State.mem_cells {st : State} {w : Val} (hw : w ∈ st.cells) :
    ∃ lvl, lvl < st.cells.length ∧ st.cellAt lvl = some w := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw
  exact
    ⟨st.cells.length - 1 - i, by omega, by
      unfold State.cellAt; grind⟩

/-- Every reference held in a state whose references point down names an existing cell. -/
public theorem root_lt_of_down {st : State} (hdown : pointsDown st = true) {w : Val} (hw : w ∈ st.cells)
    {x : Held} (hx : x ∈ held w) : x.span.path.root < st.cells.length := by
  obtain ⟨lvl, hl, hc⟩ := State.mem_cells hw
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  have := held_root_lt w (by simpa [hc] using hdown lvl hl) x hx; omega

/-! ## Pairs -/

public theorem Span.touches_comm (a b : Span) : a.touches b = b.touches a := by
  unfold Span.touches; grind

private theorem Ghost.pairOk_comm (g : Ghost) (live : List Nat) (a b : Nat × Held) :
    g.pairOk live a b = g.pairOk live b a := by
  simp only [Ghost.pairOk, Span.touches_comm b.2.span a.2.span, bne_comm (a := b.1)]; grind

/-- A fine pair stays fine with more loans, the same exclusiveness and no more live holders. -/
public theorem Ghost.pairOk_transfer {g g' : Ghost} {live live' : List Nat} {a b : Nat × Held}
    (h : g.pairOk live a b = true) (hloans : ∀ l ∈ g.loans, l ∈ g'.loans)
    (hexa : g'.exclusiveAt a.1 a.2 = g.exclusiveAt a.1 a.2)
    (hexb : g'.exclusiveAt b.1 b.2 = g.exclusiveAt b.1 b.2)
    (hlive : a.1 ∈ live' → b.1 ∈ live' → a.1 ∈ live ∧ b.1 ∈ live) : g'.pairOk live' a b = true := by
  simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, hexa, hexb] at *; grind

/-! ## Pushing a value -/

/-- The references held after a push are those held before and those of the pushed value. -/
public theorem Ghost.heldAt_push {g : Ghost} {st : State} {v : Val} (ty : Ty) (binder : Check.Binder)
    (hlen : st.cells.length = g.base + g.ctx.vars.length) :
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

public theorem mem_heldAt_lt {g : Ghost} {st : State} {a : Nat × Held} (ha : a ∈ g.heldAt st) :
    a.1 < g.ctx.vars.length := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha; grind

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
@[expose] public def Ghost.pushed (g : Ghost) (p : Pushed) : Ghost :=
  { g.pushVar p.ty p.binder with loans := p.targets.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans }

/-- The checker's state after a `let` binds a value of type `ty` that points at `targets`. -/
@[expose] public def Ghost.value (g : Ghost) (ty : Ty) (targets : List Target) : Ghost :=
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

public theorem Ghost.exclusiveAt_pushed (g : Ghost) (p : Pushed) {h : Nat} (hh : h < g.ctx.vars.length)
    (x : Held) : (g.pushed p).exclusiveAt h x = g.exclusiveAt h x :=
  Ghost.exclusiveAt_pushVar g p.ty p.binder hh x

public theorem Ghost.varTy_pushed_top (g : Ghost) (p : Pushed) :
    (g.pushed p).varTy g.ctx.vars.length = some p.ty := by
  simp [Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

/-- Pushing a value as a new variable keeps the invariant when the value's own references are
fine. The old cells do not move, and the old loans still cover and link what they did. -/
public theorem Ghost.Inv.push {g : Ghost} {live : List Nat} {st : State} {p : Pushed} {live' : List Nat}
    (h : PushOk g live st p live') : (g.pushed p).Inv live' (st.push p.v) := by
  have hold := h.old; have hlen := hold.len
  have hheld :
    (g.pushed p).heldAt (st.push p.v) = g.heldAt st ++ (held p.v).map (g.ctx.vars.length, ·) :=
    Ghost.heldAt_push p.ty p.binder hlen
  have hcell : ∀ lvl < st.cells.length, (st.push p.v).cellAt lvl = st.cellAt lvl := fun _ hl => by
    simp [cellAt_push, Nat.ne_of_lt hl]
  refine
    ⟨by
      simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]; omega, ?_,
      fun lvl (hl : lvl < g.base) => hcell lvl (by omega) ▸ hold.targets lvl hl, ?_, ?_, ?_, ?_, ?_⟩
  · have hd := hold.down; simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl; by_cases heq : lvl = st.cells.length
    · simpa [cellAt_push, heq] using h.down
    · simpa [cellAt_push, heq] using
        hd lvl
          (by
            simp [State.push] at hl; omega)
  · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨h.apart, fun x hx => hcell _ (held_root_lt _ h.down x hx) ▸ h.pointsAt x hx⟩
    · exact
        ⟨(hold.cells _ hw).1, fun x hx =>
          hcell _ (root_lt_of_down hold.down hw hx) ▸ (hold.cells _ hw).2 x hx⟩
  · intro hv t w ht hw; by_cases hlt : hv < g.ctx.vars.length
    · exact
        hold.shapes hv t w ((Ghost.varTy_pushVar g p.ty p.binder hlt).symm.trans ht)
          ((hcell _ (by omega)).symm.trans hw)
    · have hlt' := Ghost.varTy_lt ht
      obtain rfl : hv = g.ctx.vars.length := by
        simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlt'; omega
      rw [Ghost.varTy_pushed_top, Option.some.injEq] at ht
      simp [cellAt_push, hlen, Ghost.pushed, Ghost.pushVar] at hw; subst ht hw; exact h.shape
  · intro l hl
    exact
      (List.mem_append.mp hl).elim
        (fun hm =>
          let ⟨_, ht, e⟩ := List.mem_map.mp hm;
          e ▸ ⟨Nat.lt_succ_self _, h.scope _ ht⟩)
        fun hl => ⟨Nat.lt_succ_of_lt (hold.scope l hl).1, (hold.scope l hl).2⟩
  · intro a ha; rcases List.mem_append.mp (hheld ▸ ha) with ha | hxm
    · have hc := hold.covered a ha
      simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        Ghost.exclusiveAt_pushed g p (mem_heldAt_lt ha)] at hc ⊢
      exact hc.imp_right fun ⟨l, hl, h⟩ => ⟨l, by simp [Ghost.pushed, hl], h⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hxm; exact h.covered x hx
  · intro a ha b hb; simp only [hheld, List.mem_append, List.mem_map] at ha hb
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact
        Ghost.pairOk_transfer (hold.pairs a ha b hb) (fun _ hl => by simp [Ghost.pushed, hl])
          (Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt ha) _)
          (Ghost.exclusiveAt_pushed g _ (mem_heldAt_lt hb) _) fun h1 h2 =>
          ⟨h.liveSub _ h1 (mem_heldAt_lt ha), h.liveSub _ h2 (mem_heldAt_lt hb)⟩
    · exact Ghost.pairOk_comm .. ▸ h.pairs y hy a ha
    · exact h.pairs x hx b hb
    · simp [Ghost.pairOk]

/-- Pushing a value without references as a new variable of a type without references keeps
the invariant, for any live variables among which the old ones are live before the push. -/
public theorem Ghost.Inv.pushRefFree {g : Ghost} {live : List Nat} {st : State} {v : Val}
    (h : g.Inv live st) (hv : refFree v = true) {ty : Ty} (hty : Lower.Ty.holdsRef ty = false)
    (binder : Check.Binder) (live' : List Nat)
    (hlive : ∀ x ∈ live', x < g.ctx.vars.length → x ∈ live) :
    (g.pushVar ty binder).Inv live' (st.push v) := by
  have hh := held_of_refFree v hv
  exact
    Ghost.Inv.congr
      (Ghost.Inv.push (p := ⟨ty, binder, [], v⟩) (live' := live')
        ⟨h, hlive, pointsBelow_mono (Nat.zero_le _) v hv, by simp [hh, heldApart], by simp [hh],
          shapeOk_of_refFree hty hv, by simp, by simp [hh], by simp [hh]⟩)
      rfl (by simp [Ghost.pushed, Ghost.pushVar]) rfl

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
  obtain ⟨hst, v, hsig, hv⟩ := heval g st out hgood hout
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  obtain ⟨t, ht⟩ := isSome_toOption hgood.1.2; obtain ⟨_, hbt⟩ := isSome_toOption hgood.2
  cases hborrow _ _ _ _ hbt; obtain ⟨ty, rfl, hfree⟩ := htype _ _ ht
  have hpush :=
    (Ghost.inv_iff.mp hgood.1.1 : g.Inv _ st.tick).pushRefFree hv hfree .local
      (g.liveAfter ++ [g.ctx.vars.length]) fun _ hh _ =>
      List.mem_append_left _
        ((List.mem_append.mp hh).resolve_right
          (by
            simp; omega))
  simpa [Ghost.post, hsig, ht, hbt, hst, Ghost.pushVar] using Ghost.inv_iff.mpr hpush

private theorem bind_nil {α : Type} {x : Except String α} {t : List Target}
    (h : (x >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;> cases h; rfl

private theorem bind2_nil {α β : Type} {x : Except String α} {y : Except String β} {t : List Target}
    (h : (x >>= fun _ => y >>= fun _ => pure []) = .ok t) : t = [] := by
  cases x <;>
    first
    | cases h
    | exact bind_nil h

private theorem result_refFree {c : Bool} {n : Nat} {ty : Scalar} {v : Val}
    (h : ty.result c n = some v) : refFree v = true := by
  unfold Scalar.result at h; split at h <;> cases h; rfl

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
      | (cases h; rfl)
      | cases h
  · simp only [CheckedOp.apply] at h
    split at h <;>
      first
      | cases h
      | (cases op <;> cases h <;> split <;> rfl)
  · cases op <;> simp only [UnOp.apply] at h <;> (try cases ty) <;> (try split at h) <;> cases h <;>
      rfl

public theorem pure_eq_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : b = a :=
  (Except.ok.inj h).symm

public theorem keeps_bin (ctx : Ctx) (op : BinOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.bin op ty l r) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _ _ _ _ h => ?_) (fun _ _ _ _ => bind2_nil)
      (fun _ _ h => ?_)
  · simp only [Exp.eval] at h; split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h; exact ⟨rfl, v, rfl, refFree_of_apply.1 _ _ _ _ _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t, ht, hp⟩ := bind_eq_ok h; cases hp; refine ⟨t, rfl, ?_⟩
    cases op <;> simp only [Check.binTy] at ht <;> (try split at ht) <;> cases ht <;> rfl

public theorem keeps_checked (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.checked op ty l r) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _ _ _ _ h => ?_) (fun _ _ _ _ => bind2_nil)
      (fun _ _ h => ?_)
  · simp only [Exp.eval] at h; split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h; exact ⟨rfl, v, rfl, refFree_of_apply.2.1 _ _ _ _ _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> cases h; exact ⟨_, rfl, rfl⟩

public theorem keeps_un (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) : Keeps ctx (.un op ty a) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _ _ _ _ h => ?_) (fun _ _ _ _ => bind_nil)
      (fun _ _ h => ?_)
  · simp only [Exp.eval] at h; split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨v, hv, rfl⟩ := h; exact ⟨rfl, v, rfl, refFree_of_apply.2.2 _ _ _ _ hv⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨t, ht, hp⟩ := bind_eq_ok h; cases hp
    refine ⟨t, rfl, ?_⟩
    simp only [Check.unTy] at ht; (repeat' split at ht) <;> cases ht <;> rfl

public theorem keeps_len (ctx : Ctx) (p : Place) : Keeps ctx (.len p) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun _ _ _ _ h => ?_) (fun _ _ _ _ => bind_nil)
      (fun _ _ h => ?_)
  · simp only [Exp.eval] at h; (repeat' split at h) <;> cases h <;> exact ⟨rfl, _, rfl, rfl⟩
  · obtain ⟨ty, _, h⟩ := bind_eq_ok h
    cases ty <;>
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h <;>
      (try split at h) <;>
      cases h <;>
      exact ⟨_, rfl, rfl⟩

/-! ## Constructions -/

public theorem mem_of_mapM {f : Atom → Option Val} :
    ∀ {args : List Atom} {vs : List Val}, args.mapM f = some vs → ∀ v ∈ vs, ∃ a ∈ args, f a = some v
  | [], _, h, _, hv => by simp_all
  | _ :: _, _, h, _, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, hv', _, hvs, rfl⟩ := h
    exact
      (List.mem_cons.mp hv).elim (fun e => ⟨_, .head _, e ▸ hv'⟩) fun hw =>
        let ⟨a, ha, hfa⟩ := mem_of_mapM hvs _ hw;
        ⟨a, .tail _ ha, hfa⟩

private theorem allPointBelow_of_forall {lvl : Nat} :
    ∀ {vs : List Val}, (∀ v ∈ vs, pointsBelow lvl v = true) → allPointBelow lvl vs = true
  | [], _ => rfl
  | _ :: _, h => by simp_all [allPointBelow, allPointBelow_of_forall]

/-- An atom of a type without references, at a good visit, has a value without references. -/
private theorem refFree_atom {g : Ghost} {live : List Nat} {st : State} {width : Width} {a : Atom} {t : Ty}
    {v : Val} (hinv : g.inv live st = true) (hty : Check.atomTy g.ctx a = .ok t)
    (hfree : Lower.Ty.holdsRef t = false) (hv : a.eval width st.cells = some v) :
    refFree v = true := by
  cases a with
  | var _ =>
    obtain ⟨_, hvar, rfl⟩ := atomTy_var hty; have hinv := Ghost.inv_iff.mp hinv
    exact
      refFree_of_shapeOk hfree
        (hinv.shapes _ _ v (Ghost.varTy_level hvar)
          (cellAt_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1 ▸ hv))
  | lit _ _ =>
    simp only [Atom.eval] at hv; split at hv <;> cases hv; rfl
  | unit =>
    cases hv; rfl

public theorem holdsRef_fields_false :
    ∀ {fields : TyList},
      Lower.Ty.holdsRef.TyList.holdsRef fields = false →
        ∀ t ∈ fields.toList, Lower.Ty.holdsRef t = false
  | .nil, _, _, ht => by cases ht
  | .cons _ _, h, _, ht =>
    have hb := Bool.or_eq_false_iff.mp h
    (List.mem_cons.mp ht).elim (· ▸ hb.1) (holdsRef_fields_false hb.2 _)

public theorem holdsRef_get_false :
    ∀ {payloads : TyList} {k : Nat} {t : Ty},
      Lower.Ty.holdsRef.TyList.holdsRef payloads = false →
        payloads.get? k = some t → Lower.Ty.holdsRef t = false
  | .nil, _, _, _, hk => by cases hk
  | .cons _ _, 0, _, h, hk => by
    cases hk; exact (Bool.or_eq_false_iff.mp h).1
  | .cons _ _, _ + 1, _, h, hk => holdsRef_get_false (Bool.or_eq_false_iff.mp h).2 hk

public theorem throw_ne_ok {α : Type} {msg : String} {a : α} : (throw msg : Except String α) ≠ .ok a :=
  nofun

/-- A construction the types accept has a type without references, built from such atoms. -/
private theorem typeOf_mk_ok {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) :
    t = some ty ∧
      Lower.Ty.holdsRef ty = false ∧
      ∃ tys, Check.checkArgs ctx tys args = .ok () ∧ ∀ t' ∈ tys, Lower.Ty.holdsRef t' = false := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  · exact ⟨_, ‹_›, fun _ ht' => by simp_all [List.eq_of_mem_replicate ht']⟩
  · exact ⟨_, ‹_›, holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using ‹_›)⟩

public theorem keeps_mk (ctx : Ctx) (ty : Ty) (args : List Atom) : Keeps ctx (.mk ty args) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun g _ _ hg h => ?_) (fun _ _ _ _ => bind_nil)
      (fun _ _ h => ⟨ty, (typeOf_mk_ok h).1, (typeOf_mk_ok h).2.1⟩)
  simp only [CVisit.good, Bool.and_eq_true] at hg; obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
  obtain ⟨_, _, tys, hargs, hfree⟩ := typeOf_mk_ok ht; obtain ⟨hlen, htys⟩ := checkArgs_ok hargs
  obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, _, rfl, allPointBelow_of_forall fun v hv => ?_⟩
  obtain ⟨a, ha, hav⟩ := mem_of_mapM hvs v hv
  rw [← List.map_snd_zip (l₁ := tys) (l₂ := args) (by omega)] at ha
  obtain ⟨⟨t', _⟩, ht', rfl⟩ := List.mem_map.mp ha
  exact refFree_atom hg.1.1 (htys _ ht') (hfree t' (List.of_mem_zip ht').1) hav

/-- An enum constructor the types accept has a type and a payload without references. -/
private theorem typeOf_ctor_ok {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    t = some ty ∧
      Lower.Ty.holdsRef ty = false ∧
      ∃ t', Check.atomTy ctx payload = .ok t' ∧ Lower.Ty.holdsRef t' = false := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  cases ty <;> (repeat' split at h) <;> cases h <;> simp_all [Lower.Ty.holdsRef]
  exact ⟨_, expectAtom_ok ‹_›, holdsRef_get_false ‹_› ‹_›⟩

public theorem keeps_ctor (ctx : Ctx) (ty : Ty) (tag : Nat) (payload : Atom) :
    Keeps ctx (.ctor ty tag payload) := by
  refine
    keeps_of_refFree_value (fun _ _ => rfl) (fun g _ _ hg h => ?_) (fun _ _ _ _ => bind_nil)
      (fun _ _ h => ⟨ty, (typeOf_ctor_ok h).1, (typeOf_ctor_ok h).2.1⟩)
  simp only [CVisit.good, Bool.and_eq_true] at hg; obtain ⟨_, ht⟩ := isSome_toOption hg.1.2
  obtain ⟨_, _, t', hty, hfree⟩ := typeOf_ctor_ok ht;
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, _, rfl, refFree_atom (v := v) hg.1.1 hty hfree hv⟩

end Millipede.Borrow.NoAlias

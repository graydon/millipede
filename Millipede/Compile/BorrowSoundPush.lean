module

public import Millipede.Compile.BorrowSoundSteps

/-!
# Pushing a value without references

A term whose value holds no reference, such as an operation on scalars, leaves the invariant
true with its value pushed as a new variable: the new cell holds nothing that a loan must cover
or that may conflict, and the cells below it do not move. `Ghost.inv_push_refFree` proves it,
and `keeps_bin`, `keeps_checked`, `keeps_un` and `keeps_len` use it to prove that the
operations on scalars and lengths keep the invariant.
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

/-- Pushing a value without references as a new variable keeps the invariant, for any live
variables among which the old ones are live before the push. -/
theorem Ghost.inv_push_refFree {g : Ghost} {live : List Nat} {st : State} {v : Val}
    (hinv : g.inv live st = true) (hv : refFree v = true) (ty : Ty) (binder : Check.Binder)
    (live' : List Nat) (hlive : ∀ h ∈ live', h < g.ctx.vars.length → h ∈ live) :
    (g.pushVar ty binder).inv live' (st.push v) = true := by
  have hheldv := held_of_refFree v hv
  simp only [Ghost.inv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hinv
  obtain ⟨⟨⟨⟨⟨⟨hlen, hdown⟩, htargets⟩, hcells⟩, htypes⟩, hcover⟩, hpairs⟩ := hinv
  have hheld := Ghost.heldAt_pushVar (g := g) ty binder hlen hv
  have hcellOld : ∀ lvl, lvl < st.cells.length → (st.push v).cellAt lvl = st.cellAt lvl := by
    intro lvl hl
    simp [cellAt_push, show lvl ≠ st.cells.length by omega]
  have hrefCell : ∀ lvl, (st.cellAt lvl).all refFree = true →
      ((st.push v).cellAt lvl).all refFree = true := by
    intro lvl hl
    rw [cellAt_push]
    split <;> simp_all
  have hmemHeld : ∀ a ∈ g.heldAt st, a.1 < g.ctx.vars.length := by
    intro a ha
    simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨h, hh, ha⟩ := ha
    split at ha
    · simp only [List.mem_map] at ha
      obtain ⟨_, _, rfl⟩ := ha
      exact hh
    · simp at ha
  simp only [Ghost.inv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hheld]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [State.push, Ghost.pushVar, Check.Ctx.push, hlen]
    omega
  · simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown ⊢
    intro lvl hl
    rw [cellAt_push]
    by_cases heq : lvl = st.cells.length
    · simp only [heq, ↓reduceIte]
      exact pointsBelow_mono (Nat.zero_le _) v hv
    · simp only [heq, ↓reduceIte]
      simp only [State.push, List.length_cons] at hl
      exact hdown lvl (by omega)
  · intro lvl hl
    rw [List.mem_range] at hl
    exact hrefCell lvl (htargets lvl (List.mem_range.mpr hl))
  · intro w hw
    simp only [State.push, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hheldv]
      exact ⟨rfl, fun x hx => by simp at hx⟩
    · exact ⟨(hcells w hw).1, fun x hx => hrefCell _ ((hcells w hw).2 x hx)⟩
  · intro h hh
    simp only [Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_range] at hh
    by_cases hlt : h < g.ctx.vars.length
    · have := htypes h (List.mem_range.mpr hlt)
      have hbase : (g.pushVar ty binder).base = g.base := rfl
      rw [Ghost.varTy_pushVar g ty binder hlt, hbase, hcellOld _ (by omega)]
      exact this
    · have heq : h = g.ctx.vars.length := by omega
      subst heq
      have hbase : (g.pushVar ty binder).base = g.base := rfl
      have hc : (st.push v).cellAt (g.base + g.ctx.vars.length) = some v := by
        simp [cellAt_push, hlen]
      rw [hbase, hc]
      split <;> simp_all
  · intro a ha
    have hlt := hmemHeld a ha
    have := hcover a ha
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at this ⊢
    simp only [Ghost.pushVar] at *
    rcases this with h | h
    · exact .inl h
    · right
      obtain ⟨loan, hl, hc⟩ := h
      refine ⟨loan, hl, ?_⟩
      have hex := Ghost.exclusiveAt_pushVar g ty binder hlt a.2
      simp only [Ghost.pushVar] at hex
      rw [hex]
      exact hc
  · intro a ha b hb
    have hpair := hpairs a ha b hb
    have hla := hmemHeld a ha
    have hlb := hmemHeld b hb
    obtain ⟨h1, x1⟩ := a
    obtain ⟨h2, x2⟩ := b
    have hex1 := Ghost.exclusiveAt_pushVar g ty binder hla x1
    have hex2 := Ghost.exclusiveAt_pushVar g ty binder hlb x2
    simp only [Ghost.pushVar] at hex1 hex2
    simp only [Ghost.pairOk, Ghost.linked, Ghost.pushVar] at hpair ⊢
    rw [hex1, hex2]
    simp only [Ghost.exclusiveAt] at hex1 hex2
    by_cases hc1 : h1 ∈ live' <;> by_cases hc2 : h2 ∈ live'
    · have := hlive h1 hc1 hla
      have := hlive h2 hc2 hlb
      simp_all
    all_goals simp_all

/-! ## Operations on scalars -/

/-- A term whose run is its own visit, that finishes with a value without references in the
ticked state, whose borrow check gives no places and whose type check gives a type, keeps the
invariant. -/
theorem keeps_of_refFree_value {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval : ∀ st out, e.eval ctx st = some out →
      out.state = st.tick ∧ ∃ v, out.signal = .normal v ∧ refFree v = true)
    (hborrow : ∀ c loans live t, borrowExp c loans live e = .ok t → t = [])
    (htype : ∀ c t, Check.typeOf c e = .ok t → t ≠ none) : Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], ?_⟩
  intro out hout
  obtain ⟨hst, v, hsig, hv⟩ := heval st out hout
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  obtain ⟨⟨hinv, htyped⟩, hb⟩ := hgood
  obtain ⟨t, ht⟩ := isSome_toOption htyped
  obtain ⟨targets, hbt⟩ := isSome_toOption hb
  have htargets := hborrow _ _ _ _ hbt
  subst htargets
  obtain ⟨ty, rfl⟩ : ∃ ty, t = some ty := Option.ne_none_iff_exists'.mp (htype _ _ ht)
  have hpush := Ghost.inv_push_refFree (g := g) hinv hv ty .local
    (g.liveAfter ++ [g.ctx.vars.length]) (by
      intro h hh hlt
      simp only [List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | hh
      · exact List.mem_append_left _ hh
      · omega)
  simp only [Ghost.post, hsig, ht, hbt, List.map_nil, List.nil_append, hst]
  exact hpush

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
  · intro st out h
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
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp [pure_eq_ok h]

theorem keeps_checked (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (l r : Atom) :
    Keeps ctx (.checked op ty l r) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro st out h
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
    · simp [pure_eq_ok h]
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      simp [throw, throwThe, MonadExceptOf.throw] at h

theorem keeps_un (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) : Keeps ctx (.un op ty a) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro st out h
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
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp [pure_eq_ok h]

theorem keeps_len (ctx : Ctx) (p : Place) : Keeps ctx (.len p) := by
  refine keeps_of_refFree_value (fun _ _ => by simp [cvisits]) ?_ ?_ ?_
  · intro st out h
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
    · simp [pure_eq_ok h]
    · simp [pure_eq_ok h]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

end Millipede.Borrow.NoAlias

module

public import Millipede.Compile.BorrowSoundCall

/-!
# The visit at a function's entry is good

`entry_good` proves that the visit of a checked function's body at its entry is good. The
arguments hold no reference, and `entrySpec` proves that `Core.entryCells` gives each reference
or slice parameter a reference to its own target cell, below every parameter, and every other
parameter a value of the shape of its type. So every reference points down at a target cell without
references, no loan is needed to cover it, and no two parameters' references share a cell.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- What `Core.entryCells` lays out, given the parameter types and the first target level.
This is proof-only evidence. -/
structure EntrySpec (tys : List Ty) (next : Nat) (e : EntryCells) : Prop where
  /-- one cell per parameter -/
  len : e.params.length = tys.length
  /-- the target cells hold no reference -/
  targets : ∀ v ∈ e.targets, refFree v = true
  /-- a parameter of a type that passes the rule about references has its type's shape -/
  shapes : ∀ p ∈ tys.zip e.params, paramTyOk p.1 = true → shapeOk p.1 p.2 = true
  /-- a parameter holds at most one reference -/
  one : ∀ v ∈ e.params, (held v).length ≤ 1
  /-- the references point at the target cells -/
  below : ∀ v ∈ e.params, ∀ x ∈ held v,
    next ≤ x.span.path.root ∧ x.span.path.root < next + e.targets.length
  /-- no two parameters point at one target cell -/
  distinct : e.params.Pairwise
    (fun a b => ∀ x ∈ held a, ∀ y ∈ held b, x.span.path.root ≠ y.span.path.root)

theorem entrySpec :
    ∀ {tys : List Ty} {vs : List Val} {next : Nat} {e : EntryCells},
      (∀ v ∈ vs, refFree v = true) → entryCells tys vs next = some e → EntrySpec tys next e
  | [], [], _, e, _, h => by
    simp [entryCells] at h; subst h
    exact ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩
  | ty :: tys, v :: vs, next, e, hargs, h => by
    have hv := hargs v (by simp)
    simp only [entryCells] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;>
      obtain ⟨later, hl, rfl⟩ := h <;>
      have ih := entrySpec (fun w hw => hargs w (by simp [hw])) hl
    case h_4 =>
      -- a parameter passed by value holds no reference
      have hheld := held_of_refFree _ hv
      refine ⟨by simp [ih.len], ih.targets, List.forall_mem_cons.mpr ⟨fun hok =>
        shapeOk_of_refFree (by cases ty <;> simp_all [paramTyOk]) hv, ih.shapes⟩,
        List.forall_mem_cons.mpr ⟨by simp [hheld], ih.one⟩,
        List.forall_mem_cons.mpr ⟨by simp [hheld], ih.below⟩, .cons (by simp [hheld]) ih.distinct⟩
    -- a reference or slice parameter points at its own target cell `next`
    all_goals
      refine ⟨by simp [ih.len], List.forall_mem_cons.mpr ⟨hv, ih.targets⟩, ?_,
        List.forall_mem_cons.mpr ⟨by simp [held], ih.one⟩, List.forall_mem_cons.mpr
          ⟨by simp [held], fun w hw x hx => ?_⟩, .cons (fun w hw x hx y hy => ?_) ih.distinct⟩
      · exact List.forall_mem_cons.mpr ⟨by simp [shapeOk, paramTyOk], ih.shapes⟩
      · have := ih.below w hw x hx; simp only [List.length_cons]; omega
      · simp [held] at hx; subst hx; have := ih.below w hw y hy; simp only; omega
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [entryCells] at h

/-! ## The state at entry -/

theorem start_cellAt_target {e : EntryCells} {world : World} {lvl : Nat}
    (hl : lvl < e.targets.length) :
    ({ cells := e.params.reverse ++ e.targets.reverse, world, steps := 0 } : State).cellAt lvl =
      e.targets[lvl]? := by
  unfold State.cellAt
  simp only [List.length_append, List.length_reverse]
  rw [ite_eq_left (by omega), List.getElem?_append_right (by simp; omega)]
  simp only [List.length_reverse]
  exact List.getElem?_reverse' (by omega)

theorem start_cellAt_param {e : EntryCells} {world : World} {h : Nat}
    (hh : h < e.params.length) :
    ({ cells := e.params.reverse ++ e.targets.reverse, world, steps := 0 } : State).cellAt
      (e.targets.length + h) = e.params[h]? := by
  unfold State.cellAt
  simp only [List.length_append, List.length_reverse]
  rw [ite_eq_left (by omega), List.getElem?_append_left (by simp; omega)]
  exact List.getElem?_reverse' (by omega)

/-- The visit of the body of a function that passes the checks, at its entry, is good. -/
theorem entry_good (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) {entry : EntryCells} (hprem : Premises ctx callable f args)
    (hentry : entryCells f.sig.params args 0 = some entry) :
    CVisit.good { visit := { exp := f.body,
                             state := { cells := entry.params.reverse ++ entry.targets.reverse,
                                        world := world, steps := 0 } },
                  ghost := Ghost.entry ctx.width callable f entry.targets.length } = true := by
  have spec := entrySpec hprem.args hentry
  let g := Ghost.entry ctx.width callable f entry.targets.length
  let st : State := { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  have hvars : g.ctx.vars.length = entry.params.length := by
    simp [g, Ghost.entry, spec.len]
  -- the checks accept the signature and the body, as `Check.fn` and `Borrow.fn` start it
  have hchecked := hprem.checked
  unfold Check.fn at hchecked
  split at hchecked
  · cases hchecked
  have hparamOk := (ofSig_ok ‹_›).1
  have htyped : ∃ t, Check.typeOf g.ctx f.body = .ok t := by
    dsimp only at hchecked
    split at hchecked <;> first | exact ⟨_, ‹_›⟩ | cases hchecked
  have hborrowed : ∃ t, borrowExp g.borrowCtx g.loans g.liveAfter f.body = .ok t := by
    have h := hprem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact ⟨_, ‹_›⟩ | cases h | simp [bind, Except.bind] at h
  have htarget : ∀ lvl, lvl < entry.targets.length → (st.cellAt lvl).all refFree = true := by
    intro lvl hl
    rw [start_cellAt_target hl]
    cases hv : entry.targets[lvl]? with
    | none => rfl
    | some v => simpa using spec.targets v (List.mem_of_getElem? hv)
  have hparam : ∀ h, h < entry.params.length →
      st.cellAt (g.base + h) = entry.params[h]? := fun h hh => start_cellAt_param hh
  -- every reference a parameter holds points at a target cell
  have hheld : ∀ a ∈ g.heldAt st, ∃ v, entry.params[a.1]? = some v ∧ a.2 ∈ held v ∧
      a.2.span.path.root < entry.targets.length := by
    intro a ha
    simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨h, hh, ha⟩ := ha
    rw [hparam h (by omega)] at ha
    split at ha
    · rename_i v hv
      simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨v, hv, hx, by simpa using (spec.below v (List.mem_of_getElem? hv) x hx).2⟩
    · simp at ha
  refine good_iff.mpr ⟨⟨?_, ?_, htarget, ?_, ?_, ?_, ?_, ?_⟩, htyped, hborrowed⟩
  · simp [Ghost.entry, spec.len]; omega
  · simp only [pointsDown, List.all_eq_true, List.mem_range]
    intro lvl hl
    simp only [List.length_append, List.length_reverse] at hl
    by_cases hlt : lvl < entry.targets.length
    · have := htarget lvl hlt
      cases hc : st.cellAt lvl with
      | none => rfl
      | some v =>
        simp only [hc, Option.all_some] at this ⊢
        exact pointsBelow_mono (Nat.zero_le _) v this
    · obtain ⟨h, rfl⟩ : ∃ h, lvl = entry.targets.length + h := ⟨lvl - entry.targets.length, by omega⟩
      have := hparam h (by omega)
      simp only [g, Ghost.entry] at this
      rw [this]
      cases hv : entry.params[h]? with
      | none => rfl
      | some v =>
        simp only
        exact pointsBelow_of_held fun x hx => by
          have := (spec.below v (List.mem_of_getElem? hv) x hx).2
          omega
  · intro w hw
    simp only [List.mem_append, List.mem_reverse] at hw
    rcases hw with hw | hw
    · refine ⟨?_, fun x hx => htarget _ (by simpa using (spec.below w hw x hx).2)⟩
      match hl : held w, spec.one w hw with
      | [], _ | [_], _ => rfl
    · simp [held_of_refFree _ (spec.targets w hw), heldApart]
  · intro h ty w hty hw
    have hlt : h < entry.params.length := hvars ▸ Ghost.varTy_lt hty
    have hw' : entry.params[h]? = some w := (hparam h hlt).symm.trans hw
    have hty' : f.sig.params[h]? = some ty := by
      have hlen : f.sig.params.length = entry.params.length := spec.len.symm
      simp only [Ghost.varTy, Ghost.entry, List.length_map, List.length_reverse] at hty
      simp only [show h < f.sig.params.length by omega, ↓reduceIte, List.getElem?_map,
        Option.map_map] at hty
      rw [List.getElem?_reverse' (j := h) (by omega)] at hty
      cases hp : f.sig.params[h]? <;> simp_all
    exact spec.shapes (ty, w) (List.mem_iff_getElem?.mpr
      ⟨h, List.getElem?_zip_eq_some.mpr ⟨hty', hw'⟩⟩) (hparamOk ty (List.mem_of_getElem? hty'))
  · intro l hl
    simp [Ghost.entry] at hl
  · intro a ha
    obtain ⟨_, _, _, hroot⟩ := hheld a ha
    simp [Ghost.covered, Ghost.entry, hroot]
  · intro a ha b hb
    obtain ⟨v, hv, hx, _⟩ := hheld a ha
    obtain ⟨w, hw, hy, _⟩ := hheld b hb
    obtain ⟨h1, x⟩ := a
    obtain ⟨h2, y⟩ := b
    simp only at hv hw hx hy
    by_cases heq : h1 = h2
    · subst heq
      simp [Ghost.pairOk]
    · -- two parameters point at different target cells
      have hroot : x.span.path.root ≠ y.span.path.root := by
        have hd := List.pairwise_iff_getElem.mp spec.distinct
        have h1lt : h1 < entry.params.length := (List.getElem?_eq_some_iff.mp hv).1
        have h2lt : h2 < entry.params.length := (List.getElem?_eq_some_iff.mp hw).1
        rw [List.getElem?_eq_getElem h1lt] at hv
        rw [List.getElem?_eq_getElem h2lt] at hw
        cases hv; cases hw
        rcases Nat.lt_or_gt_of_ne heq with hlt | hlt
        · exact hd h1 h2 h1lt h2lt hlt x hx y hy
        · exact fun he => hd h2 h1 h2lt h1lt hlt y hy x hx he.symm
      simp [Ghost.pairOk, Span.touches, hroot]

end Millipede.Borrow.NoAlias

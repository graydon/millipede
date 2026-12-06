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

/-- The store at entry holds the target cells and then the parameters, oldest first. -/
theorem start_cellAt {e : EntryCells} {world : World} (lvl : Nat) :
    ({ cells := e.params.reverse ++ e.targets.reverse, world, steps := 0 } : State).cellAt lvl =
      (e.targets ++ e.params)[lvl]? := by
  rw [← List.reverse_append]
  unfold State.cellAt
  dsimp only
  simp only [List.length_reverse]
  split
  · rw [List.getElem?_reverse (by omega)]; congr 1; omega
  · simp_all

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
    rw [start_cellAt, List.getElem?_append_left hl]
    rcases hv : entry.targets[lvl]? with _ | v
    · rfl
    · simpa using spec.targets v (List.mem_of_getElem? hv)
  have hparam : ∀ h, st.cellAt (g.base + h) = entry.params[h]? := fun h => by
    rw [start_cellAt, List.getElem?_append_right (by simp [g, Ghost.entry])]
    simp [g, Ghost.entry]
  -- every reference a parameter holds points at a target cell
  have hheld : ∀ a ∈ g.heldAt st, ∃ v, entry.params[a.1]? = some v ∧ a.2 ∈ held v ∧
      a.2.span.path.root < entry.targets.length := by
    intro a ha
    simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨h, hh, ha⟩ := ha
    rw [hparam h] at ha
    split at ha
    · rename_i v hv
      simp only [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨v, hv, hx, by simpa using (spec.below v (List.mem_of_getElem? hv) x hx).2⟩
    · simp at ha
  refine good_iff.mpr ⟨⟨?_, ?_, htarget, ?_, ?_, ?_, ?_, ?_⟩, htyped, hborrowed⟩
  · simp [Ghost.entry, spec.len]; omega
  · simp only [pointsDown, List.all_eq_true, List.mem_range]
    intro lvl _
    rcases hc : st.cellAt lvl with _ | w
    · rfl
    refine pointsBelow_of_held fun x hx => ?_
    rw [start_cellAt] at hc
    by_cases hlt : lvl < entry.targets.length
    · rw [List.getElem?_append_left hlt] at hc
      simp [held_of_refFree _ (spec.targets w (List.mem_of_getElem? hc))] at hx
    · rw [List.getElem?_append_right (by omega)] at hc
      have := (spec.below w (List.mem_of_getElem? hc) x hx).2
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
    have hw' : entry.params[h]? = some w := (hparam h).symm.trans hw
    have hty' : f.sig.params[h]? = some ty := by
      have hlen : f.sig.params.length = entry.params.length := spec.len.symm
      simp only [Ghost.varTy, Ghost.entry, List.length_map, List.length_reverse,
        List.getElem?_map, List.getElem?_reverse (show f.sig.params.length - 1 - h <
          f.sig.params.length by omega)] at hty
      split at hty <;> simp_all
      grind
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
      have hd := List.pairwise_iff_getElem.mp spec.distinct
      obtain ⟨h1lt, rfl⟩ := List.getElem?_eq_some_iff.mp hv
      obtain ⟨h2lt, rfl⟩ := List.getElem?_eq_some_iff.mp hw
      have hroot : x.span.path.root ≠ y.span.path.root := by
        rcases Nat.lt_or_gt_of_ne heq with hlt | hlt
        · exact hd h1 h2 h1lt h2lt hlt x hx y hy
        · exact fun he => hd h2 h1 h2lt h1lt hlt y hy x hx he.symm
      simp [Ghost.pairOk, Span.touches, hroot]

end Millipede.Borrow.NoAlias

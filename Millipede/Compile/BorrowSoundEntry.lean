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

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- What `Core.entryCells` lays out, given the parameter types and the first target level.
This is proof-only evidence. -/
public structure EntrySpec (tys : List Ty) (next : Nat) (e : EntryCells) : Prop where
  /-- one cell per parameter -/
  len : e.params.length = tys.length
  /-- the target cells hold no reference -/
  targets : ∀ v ∈ e.targets, refFree v = true
  /-- a parameter of a type that passes the rule about references has its type's shape -/
  shapes : ∀ p ∈ tys.zip e.params, paramTyOk p.1 = true → shapeOk p.1 p.2 = true
  /-- the references of a parameter are apart -/
  apart : ∀ v ∈ e.params, heldApart (held v) = true
  /-- the references point at the target cells -/
  below :
    ∀ v ∈ e.params,
      ∀ x ∈ held v, next ≤ x.span.path.root ∧ x.span.path.root < next + e.targets.length
  /-- no two parameters point at one target cell -/
  distinct :
    e.params.Pairwise (fun a b => ∀ x ∈ held a, ∀ y ∈ held b, x.span.path.root ≠ y.span.path.root)

/-- `entryCells` on reference-free arguments produces an `EntrySpec` layout. -/
public theorem entrySpec :
    ∀ {tys : List Ty} {vs : List Val} {next : Nat} {e : EntryCells},
      (∀ v ∈ vs, refFree v = true) → entryCells tys vs next = some e → EntrySpec tys next e
  | [], [], _, _, _, h => by
    simp only [entryCells, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩
  | ty :: _, v :: _, _, _, hargs, h => by
    have hv := hargs v (.head _)
    simp only [entryCells] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;>
      obtain ⟨_, hl, rfl⟩ := h <;>
      have ih := entrySpec (fun _ hw => hargs _ (.tail _ hw)) hl
    case h_4 =>
      have hheld := held_of_refFree _ hv
      exact
        ⟨by simp [ih.len], ih.targets,
          List.forall_mem_cons.mpr
            ⟨fun _ => shapeOk_of_refFree (by cases ty <;> simp_all [paramTyOk]) hv, ih.shapes⟩,
          List.forall_mem_cons.mpr ⟨by simp [hheld, heldApart], ih.apart⟩,
          List.forall_mem_cons.mpr ⟨by simp [hheld], ih.below⟩, .cons (by simp [hheld]) ih.distinct⟩
    all_goals
      exact
        ⟨by simp [ih.len], List.forall_mem_cons.mpr ⟨hv, ih.targets⟩,
          List.forall_mem_cons.mpr ⟨by simp [shapeOk, paramTyOk], ih.shapes⟩,
          List.forall_mem_cons.mpr ⟨by simp [held, heldApart], ih.apart⟩,
          List.forall_mem_cons.mpr ⟨by simp [held], fun _ hw _ hx => by grind [ih.below _ hw _ hx]⟩,
          .cons (fun _ hw _ hx _ hy => by grind [held, ih.below _ hw _ hy]) ih.distinct⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [entryCells] at h

/-! ## The state at entry -/

/-- The store at entry holds the target cells and then the parameters, oldest first. -/
public theorem start_cellAt {e : EntryCells} {world : World} (lvl : Nat) :
    ({ cells := e.params.reverse ++ e.targets.reverse, world, steps := 0 } : State).cellAt lvl =
      (e.targets ++ e.params)[lvl]? := by
  rw [← List.reverse_append]
  simp only [State.cellAt, List.length_reverse]
  grind

/-- The checker ghost state at entry for `run` and `entry`. -/
private def entryGhost (run : FnRun) (entry : EntryCells) : Ghost :=
  Ghost.entry run.ctx.width run.callable run.fn entry.targets.length

/-- The runtime store state at entry for `run` and `entry`. -/
private def entryState (run : FnRun) (entry : EntryCells) : State :=
  { cells := entry.params.reverse ++ entry.targets.reverse, world := run.world, steps := 0 }

/-- Every held reference at function entry comes from an in-bounds parameter cell and points
below the parameter cells. -/
private theorem entry_held_bounds (run : FnRun) {entry : EntryCells}
    (spec : EntrySpec run.fn.sig.params 0 entry) :
    ∀ a ∈ (entryGhost run entry).heldAt (entryState run entry),
      ∃ hlt : a.1 < entry.params.length,
        a.2 ∈ held entry.params[a.1] ∧ a.2.span.path.root < entry.targets.length := by
  rintro ⟨h, x⟩ ha
  have hlt : h < entry.params.length := by
    simpa [entryGhost, Ghost.entry, spec.len] using mem_heldAt_lt ha
  have hx :=
    held_of_mem_heldAt ha (v := entry.params[h])
      (by
        rw [entryState, start_cellAt,
          List.getElem?_append_right (by simp [entryGhost, Ghost.entry])]
        simp [entryGhost, Ghost.entry, List.getElem?_eq_getElem hlt])
  exact ⟨hlt, hx, by simpa using (spec.below _ (List.getElem_mem hlt) x hx).2⟩

/-- The entry store built from `entrySpec` satisfies `Ghost.Inv` at `Ghost.entry`. -/
private theorem entry_inv (run : FnRun) {entry : EntryCells}
    (spec : EntrySpec run.fn.sig.params 0 entry)
    (hparamOk : ∀ ty ∈ run.fn.sig.params, paramTyOk ty = true) :
    (entryGhost run entry).Inv
      ((entryGhost run entry).liveAfter ++ usedLevels (entryGhost run entry).ctx run.fn.body)
      (entryState run entry) := by
  let g := entryGhost run entry
  let st := entryState run entry
  have htarget : ∀ lvl < entry.targets.length, (st.cellAt lvl).all refFree = true := fun lvl hl =>
    by
    rw [show st = entryState run entry from rfl, entryState, start_cellAt,
      List.getElem?_append_left hl]
    rcases hv : entry.targets[lvl]? with _ | v <;>
      first
      | rfl
      | simpa using spec.targets v (List.mem_of_getElem? hv)
  have hparam : ∀ h, st.cellAt (g.base + h) = entry.params[h]? := fun h => by
    rw [show st = entryState run entry from rfl, entryState, start_cellAt,
      List.getElem?_append_right (by simp [g, entryGhost, Ghost.entry])]
    simp [g, entryGhost, Ghost.entry]
  refine
    ⟨by grind [entryGhost, entryState, Ghost.entry, spec.len], ?_, htarget, ?_, ?_, by
      simp [entryGhost, Ghost.entry], ?_, ?_⟩
  · simp only [pointsDown, List.all_eq_true, List.mem_range]
    intro lvl _
    rcases hc : st.cellAt lvl with _ | w
    · rfl
    refine pointsBelow_of_held fun x hx => ?_
    rw [show st = entryState run entry from rfl, entryState, start_cellAt,
      List.getElem?_append] at hc
    split at hc
    · simp [held_of_refFree _ (spec.targets w (List.mem_of_getElem? hc))] at hx
    · have := (spec.below w (List.mem_of_getElem? hc) x hx).2
      omega
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have hw' := List.mem_reverse.mp hw
      exact ⟨spec.apart w hw', fun x hx => htarget _ (by simpa using (spec.below w hw' x hx).2)⟩
    · simp [held_of_refFree _ (spec.targets w (List.mem_reverse.mp hw)), heldApart]
  · intro h ty w hty hw
    have hty' : run.fn.sig.params[h]? = some ty := by
      have := spec.len
      simp [Ghost.varTy, entryGhost, Ghost.entry] at hty
      grind
    exact
      spec.shapes (ty, w)
        (List.mem_iff_getElem?.mpr
          ⟨h, List.getElem?_zip_eq_some.mpr ⟨hty', (hparam h).symm.trans hw⟩⟩)
        (hparamOk ty (List.mem_of_getElem? hty'))
  · intro a ha
    simp [Ghost.covered, entryGhost, Ghost.entry, (entry_held_bounds run spec a ha).choose_spec.2]
  · intro ⟨h1, x⟩ ha ⟨h2, y⟩ hb
    obtain ⟨h1lt, hx, _⟩ := entry_held_bounds run spec _ ha
    obtain ⟨h2lt, hy, _⟩ := entry_held_bounds run spec _ hb
    by_cases heq : h1 = h2
    · simp [Ghost.pairOk, heq]
    have hd := List.pairwise_iff_getElem.mp spec.distinct
    have hroot : x.span.path.root ≠ y.span.path.root :=
      (Nat.lt_or_gt_of_ne heq).elim (fun hlt => hd h1 h2 h1lt h2lt hlt x hx y hy) fun hlt he =>
        hd h2 h1 h2lt h1lt hlt y hy x hx he.symm
    simp [Ghost.pairOk, Span.touches, hroot]

/-- The visit of the body of a function that passes the checks, at its entry, is good. -/
public theorem entry_good (run : FnRun) {entry : EntryCells}
    (hprem : Premises run.ctx run.callable run.fn run.args)
    (hentry : entryCells run.fn.sig.params run.args 0 = some entry) :
    CVisit.good
        { visit :=
            { exp := run.fn.body
              state :=
                { cells := entry.params.reverse ++ entry.targets.reverse
                  world := run.world
                  steps := 0 } }
          ghost := Ghost.entry run.ctx.width run.callable run.fn entry.targets.length } =
      true := by
  have hchecked := hprem.checked
  unfold Check.fn at hchecked
  split at hchecked <;> try cases hchecked
  refine good_iff.mpr ⟨entry_inv run (entrySpec hprem.args hentry) (ofSig_ok ‹_›).1, ?_, ?_⟩
  · dsimp only at hchecked
    split at hchecked <;>
      first
      | exact ⟨_, ‹_›⟩
      | cases hchecked
  · have h := hprem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    repeat' split at h
    all_goals
      first
      | exact ⟨_, ‹_›⟩
      | cases h
      | simp [bind, Except.bind] at h

end Millipede.Borrow.NoAlias

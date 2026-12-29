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
    simp [entryCells] at h
    subst h
    exact ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩
  | ty :: _, v :: _, _, _, hargs, h => by
    have hv := hargs v (by simp)
    simp only [entryCells] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;>
      obtain ⟨_, hl, rfl⟩ := h <;>
      have ih := entrySpec (fun _ hw => hargs _ (by simp [hw])) hl
    case h_4 =>
      have hheld := held_of_refFree _ hv
      refine
        ⟨by simp [ih.len], ih.targets,
          List.forall_mem_cons.mpr
            ⟨fun _ => shapeOk_of_refFree (by cases ty <;> simp_all [paramTyOk]) hv, ih.shapes⟩,
          List.forall_mem_cons.mpr ⟨by simp [hheld, heldApart], ih.apart⟩,
          List.forall_mem_cons.mpr ⟨by simp [hheld], ih.below⟩, .cons (by simp [hheld]) ih.distinct⟩
    all_goals
      refine
        ⟨by simp [ih.len], List.forall_mem_cons.mpr ⟨hv, ih.targets⟩, ?_,
          List.forall_mem_cons.mpr ⟨by simp [held, heldApart], ih.apart⟩,
          List.forall_mem_cons.mpr ⟨by simp [held], fun _ hw _ hx => ?_⟩,
          .cons (fun _ hw _ hx _ hy => ?_) ih.distinct⟩
      · exact List.forall_mem_cons.mpr ⟨by simp [shapeOk, paramTyOk], ih.shapes⟩
      · have hlt := ih.below _ hw _ hx
        simp only [List.length_cons]
        omega
      · simp [held] at hx
        subst hx
        have hlt := ih.below _ hw _ hy
        simp only
        omega
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [entryCells] at h

/-! ## The state at entry -/

/-- The store at entry holds the target cells and then the parameters, oldest first. -/
public theorem start_cellAt {e : EntryCells} {world : World} (lvl : Nat) :
    ({ cells := e.params.reverse ++ e.targets.reverse, world, steps := 0 } : State).cellAt lvl =
      (e.targets ++ e.params)[lvl]? := by
  rw [← List.reverse_append]
  simp only [State.cellAt, List.length_reverse]
  grind

/-- Every held reference at function entry comes from an in-bounds parameter cell and points
below the parameter cells. -/
private theorem entry_held_bounds (run : FnRun) {entry : EntryCells}
    (spec : EntrySpec run.fn.sig.params 0 entry) :
    let g := Ghost.entry run.ctx.width run.callable run.fn entry.targets.length
    let st : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world := run.world, steps := 0 }
    ∀ a ∈ g.heldAt st,
      ∃ hlt : a.1 < entry.params.length,
        a.2 ∈ held entry.params[a.1] ∧ a.2.span.path.root < entry.targets.length := by
  intro g st ⟨h, x⟩ ha
  have hvars : g.ctx.vars.length = entry.params.length := by simp [g, Ghost.entry, spec.len]
  have hlt : h < entry.params.length := by
    rw [← hvars]
    exact mem_heldAt_lt ha
  have hparam : st.cellAt (g.base + h) = entry.params[h]? := by
    rw [start_cellAt, List.getElem?_append_right (by simp [g, Ghost.entry])]
    simp [g, Ghost.entry]
  have hx := held_of_mem_heldAt ha (hparam.trans (List.getElem?_eq_getElem hlt))
  exact ⟨hlt, hx, by simpa using (spec.below _ (List.getElem_mem hlt) x hx).2⟩

/-- Any two references held at function entry are pair-compatible because distinct parameters
point into distinct target cells. -/
private theorem entry_pairs (run : FnRun) {entry : EntryCells}
    (spec : EntrySpec run.fn.sig.params 0 entry) (live : List Nat) :
    let g := Ghost.entry run.ctx.width run.callable run.fn entry.targets.length
    let st : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world := run.world, steps := 0 }
    ∀ a ∈ g.heldAt st, ∀ b ∈ g.heldAt st, g.pairOk live a b = true := by
  intro g st ⟨h1, x⟩ ha ⟨h2, y⟩ hb
  obtain ⟨h1lt, hx, _⟩ := entry_held_bounds run spec _ ha
  obtain ⟨h2lt, hy, _⟩ := entry_held_bounds run spec _ hb
  by_cases heq : h1 = h2
  · subst heq
    simp [Ghost.pairOk]
  have hd := List.pairwise_iff_getElem.mp spec.distinct
  have hroot : x.span.path.root ≠ y.span.path.root := by
    rcases Nat.lt_or_gt_of_ne heq with hlt | hlt
    · exact hd h1 h2 h1lt h2lt hlt x hx y hy
    · exact fun he => hd h2 h1 h2lt h1lt hlt y hy x hx he.symm
  simp [Ghost.pairOk, Span.touches, hroot]

/-- The entry store built from `entrySpec` satisfies `Ghost.Inv` at `Ghost.entry`. -/
private theorem entry_inv (run : FnRun) {entry : EntryCells}
    (spec : EntrySpec run.fn.sig.params 0 entry)
    (hparamOk : ∀ ty ∈ run.fn.sig.params, paramTyOk ty = true) :
    (Ghost.entry run.ctx.width run.callable run.fn entry.targets.length).Inv
      ((Ghost.entry run.ctx.width run.callable run.fn entry.targets.length).liveAfter ++
        usedLevels (Ghost.entry run.ctx.width run.callable run.fn entry.targets.length).ctx
          run.fn.body)
      { cells := entry.params.reverse ++ entry.targets.reverse, world := run.world,
        steps := 0 } := by
  let g := Ghost.entry run.ctx.width run.callable run.fn entry.targets.length
  let st : State :=
    { cells := entry.params.reverse ++ entry.targets.reverse, world := run.world, steps := 0 }
  have hvars : g.ctx.vars.length = entry.params.length := by simp [g, Ghost.entry, spec.len]
  have htarget : ∀ lvl < entry.targets.length, (st.cellAt lvl).all refFree = true := by
    intro lvl hl
    rw [start_cellAt, List.getElem?_append_left hl]
    rcases hv : entry.targets[lvl]? with _ | v <;>
      first
      | rfl
      | simpa using spec.targets v (List.mem_of_getElem? hv)
  have hparam : ∀ h, st.cellAt (g.base + h) = entry.params[h]? := by
    intro h
    rw [start_cellAt, List.getElem?_append_right (by simp [g, Ghost.entry])]
    simp [g, Ghost.entry]
  refine
    ⟨?_, ?_, htarget, ?_, ?_, fun l hl => by simp [Ghost.entry] at hl, ?_, entry_pairs run spec _⟩
  · simp [Ghost.entry, spec.len]
    omega
  · simp only [pointsDown, List.all_eq_true, List.mem_range]
    intro lvl _
    rcases hc : st.cellAt lvl with _ | w
    · rfl
    refine pointsBelow_of_held fun x hx => ?_
    rw [start_cellAt, List.getElem?_append] at hc
    split at hc
    · simp [held_of_refFree _ (spec.targets w (List.mem_of_getElem? hc))] at hx
    · have hlt := (spec.below w (List.mem_of_getElem? hc) x hx).2
      omega
  · intro w hw
    simp only [List.mem_append, List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact ⟨spec.apart w hw, fun x hx => htarget _ (by simpa using (spec.below w hw x hx).2)⟩
    · simp [held_of_refFree _ (spec.targets w hw), heldApart]
  · intro h ty w hty hw
    have hlt : h < entry.params.length := by
      rw [← hvars]
      exact Ghost.varTy_lt hty
    have hty' : run.fn.sig.params[h]? = some ty := by
      have hlen : run.fn.sig.params.length = entry.params.length := spec.len.symm
      simp [Ghost.varTy, Ghost.entry, hlen, hlt] at hty
      grind
    exact
      spec.shapes (ty, w)
        (List.mem_iff_getElem?.mpr
          ⟨h, List.getElem?_zip_eq_some.mpr ⟨hty', (hparam h).symm.trans hw⟩⟩)
        (hparamOk ty (List.mem_of_getElem? hty'))
  · intro a ha
    obtain ⟨_, _, hroot⟩ := entry_held_bounds run spec a ha
    simp [Ghost.covered, Ghost.entry, hroot]

-- readability-allow: binders (public API called by TypeSoundRefFree.lean)
/-- The visit of the body of a function that passes the checks, at its entry, is good. -/
public theorem entry_good (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) {entry : EntryCells} (hprem : Premises ctx callable f args)
    (hentry : entryCells f.sig.params args 0 = some entry) :
    CVisit.good
        { visit :=
            { exp := f.body
              state :=
                { cells := entry.params.reverse ++ entry.targets.reverse
                  world := world
                  steps := 0 } }
          ghost := Ghost.entry ctx.width callable f entry.targets.length } =
      true := by
  have spec := entrySpec hprem.args hentry
  let g := Ghost.entry ctx.width callable f entry.targets.length
  have hchecked := hprem.checked
  unfold Check.fn at hchecked
  split at hchecked <;> try cases hchecked
  have hparamOk := (ofSig_ok ‹_›).1
  have htyped : ∃ t, Check.typeOf g.ctx f.body = .ok t := by
    dsimp only at hchecked
    split at hchecked <;>
      first
      | exact ⟨_, ‹_›⟩
      | cases hchecked
  have hborrowed : ∃ t, borrowExp g.borrowCtx g.loans g.liveAfter f.body = .ok t := by
    have h := hprem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    repeat' split at h
    all_goals
      first
      | exact ⟨_, ‹_›⟩
      | cases h
      | simp [bind, Except.bind] at h
  exact good_iff.mpr ⟨entry_inv ⟨ctx, callable, f, args, world⟩ spec hparamOk, htyped, hborrowed⟩

end Millipede.Borrow.NoAlias

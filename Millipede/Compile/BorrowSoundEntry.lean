module

public import Millipede.Compile.BorrowSoundCall

/-!
# The visit at a function's entry is good

`entry_good` proves that the visit of a checked function's body at its entry is good. The
arguments have encodings, so by `encode_refFree` they hold no reference, and `entrySpec` proves
that `Core.entryCells` gives each reference or slice parameter a reference to its own target
cell, below every parameter. So every reference points down at a target cell without
references, no loan is needed to cover it, and no two parameters' references share a cell.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- Whether a parameter type passes the signature check's rule about references: a reference or
a slice to values without references, or a type without references. -/
def paramTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | t@.unit | t@(.scalar _) | t@(.arr ..) | t@(.struct ..) | t@(.enum ..) | t@(.slots ..) =>
    !Lower.Ty.holdsRef t

/-- A parameter type with a word convention passes the rule about references. -/
theorem paramTyOk_of_class {width : Width} {index : Nat} {ty : Ty} {c : Lower.ParamClass}
    (h : Lower.ParamClass.ofTy width index ty = .ok c) : paramTyOk ty = true := by
  unfold Lower.ParamClass.ofTy at h
  split at h
  · rfl
  · rfl
  · split at h
    · cases h
    · rename_i hr; simp only [paramTyOk]; simpa using hr
  · split at h
    · cases h
    · rename_i hr; simp only [paramTyOk]; simpa using hr
  · split at h
    · cases h
    · rename_i hr
      cases ty <;> simp_all [paramTyOk]

/-- Every parameter type of a signature with a word convention passes the rule about
references. -/
theorem paramTyOk_of_classes {width : Width} :
    ∀ {index : Nat} {tys : List Ty} {cs : List Lower.ParamClass},
      Lower.paramClasses width index tys = .ok cs → ∀ ty ∈ tys, paramTyOk ty = true
  | _, [], _, _, ty, hty => by simp at hty
  | index, t :: ts, cs, h, ty, hty => by
    simp only [Lower.paramClasses] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨cs', hcs, _⟩ := bind_eq_ok h
    rcases List.mem_cons.mp hty with rfl | hty
    · exact paramTyOk_of_class hc
    · exact paramTyOk_of_classes hcs ty hty

/-- What `Core.entryCells` lays out, given the parameter types and the first target level.
This is proof-only evidence. -/
structure EntrySpec (tys : List Ty) (next : Nat) (e : EntryCells) : Prop where
  /-- one cell per parameter -/
  len : e.params.length = tys.length
  /-- the target cells hold no reference -/
  targets : ∀ v ∈ e.targets, refFree v = true
  /-- a parameter of a type that passes the rule about references has its type's shape -/
  shapes : ∀ i (hi : i < e.params.length) ty, tys[i]? = some ty →
    paramTyOk ty = true → shapeOk ty e.params[i] = true
  /-- a parameter holds at most one reference -/
  one : ∀ v ∈ e.params, (held v).length ≤ 1
  /-- the references point at the target cells -/
  below : ∀ v ∈ e.params, ∀ x ∈ held v,
    next ≤ x.span.path.root ∧ x.span.path.root < next + e.targets.length
  /-- no two parameters point at one target cell -/
  distinct : e.params.Pairwise
    (fun a b => ∀ x ∈ held a, ∀ y ∈ held b, x.span.path.root ≠ y.span.path.root)

/-- An argument encoded for a parameter that is passed by value holds no reference. -/
theorem externParam_refFree {width : Width} {ty : Ty} {v : Val}
    (h : (externParam width ty v).isSome = true) : refFree v = true ∨ ty.isByRef = true := by
  unfold externParam at h
  split at h
  · split at h
    · rename_i hv; subst hv; exact .inl rfl
    · cases h
  · rename_i target
    right; rfl
  · right; rfl
  · split at h
    · rename_i bytes hb
      exact .inl (encode_refFree width _ v bytes hb)
    · cases h

/-- The target of a reference or slice argument holds no reference. -/
theorem externParam_target {width : Width} {ty : Ty} {v : Val}
    (h : (externParam width ty v).isSome = true) (hby : ty.isByRef = true) :
    refFree v = true := by
  unfold externParam at h
  split at h
  · simp [Ty.isByRef] at hby
  · simp only [Option.isSome_map] at h
    obtain ⟨bytes, hb⟩ := Option.isSome_iff_exists.mp h
    exact encode_refFree width _ v bytes hb
  · split at h
    · simp only [Option.isSome_map] at h
      obtain ⟨bytes, hb⟩ := Option.isSome_iff_exists.mp h
      exact encode_refFree width _ _ bytes hb
    · cases h
  · rename_i hr hs
    cases ty <;> simp_all [Ty.isByRef]

theorem entrySpec {width : Width} :
    ∀ {tys : List Ty} {vs : List Val} {next : Nat} {e : EntryCells},
      (externParams width tys vs).isSome = true → entryCells tys vs next = some e →
      EntrySpec tys next e
  | [], [], _, e, _, h => by
    simp [entryCells] at h; subst h
    exact ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩
  | ty :: tys, v :: vs, next, e, hx, h => by
    simp only [externParams] at hx
    split at hx
    · rename_i here later hhere hlater
      have hhere' : (externParam width ty v).isSome = true := by simp [hhere]
      have hlater' : (externParams width tys vs).isSome = true := by simp [hlater]
      simp only [entryCells] at h
      split at h
      · -- a reference parameter points at its own target cell `next`
        rename_i excl target
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨later, hl, rfl⟩ := h
        have ih := entrySpec hlater' hl
        have hv := externParam_target hhere' rfl
        refine ⟨by simp [ih.len], ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hv
          · exact ih.targets w hw
        · intro i hi t ht hok
          cases i with
          | zero => simp at ht; subst ht; simpa [shapeOk, paramTyOk] using hok
          | succ i => exact ih.shapes i (by simpa using hi) t (by simpa using ht) hok
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held]
          · exact ih.one w hw
        · intro w hw x hx
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held] at hx; subst hx; simp
          · have := ih.below w hw x hx
            simp only [List.length_cons]; omega
        · refine List.Pairwise.cons (fun w hw x hx y hy => ?_) ih.distinct
          simp [held] at hx; subst hx
          have := ih.below w hw y hy
          simp only; omega
      · -- a slice parameter views all of its own target cell `next`
        rename_i excl elem elems
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨later, hl, rfl⟩ := h
        have ih := entrySpec hlater' hl
        have hv := externParam_target hhere' rfl
        refine ⟨by simp [ih.len], ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hv
          · exact ih.targets w hw
        · intro i hi t ht hok
          cases i with
          | zero => simp at ht; subst ht; simpa [shapeOk, paramTyOk] using hok
          | succ i => exact ih.shapes i (by simpa using hi) t (by simpa using ht) hok
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held]
          · exact ih.one w hw
        · intro w hw x hx
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held] at hx; subst hx; simp
          · have := ih.below w hw x hx
            simp only [List.length_cons]; omega
        · refine List.Pairwise.cons (fun w hw x hx y hy => ?_) ih.distinct
          simp [held] at hx; subst hx
          have := ih.below w hw y hy
          simp only; omega
      · cases h
      · -- a parameter passed by value holds no reference
        rename_i hnref hnslice
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨later, hl, rfl⟩ := h
        have ih := entrySpec hlater' hl
        have hv : refFree v = true := by
          rcases externParam_refFree hhere' with hv | hby
          · exact hv
          · cases ty <;> simp_all [Ty.isByRef]
        refine ⟨by simp [ih.len], ih.targets, ?_, ?_, ?_, ?_⟩
        · intro i hi t ht hok
          cases i with
          | zero =>
            simp at ht; subst ht
            refine shapeOk_of_refFree ?_ hv
            cases ty <;> simp_all [paramTyOk]
          | succ i => exact ih.shapes i (by simpa using hi) t (by simpa using ht) hok
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held_of_refFree _ hv]
          · exact ih.one w hw
        · intro w hw x hx
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [held_of_refFree _ hv] at hx
          · exact ih.below w hw x hx
        · refine List.Pairwise.cons (fun w _ x hx => ?_) ih.distinct
          simp [held_of_refFree _ hv] at hx
    · simp at hx
  | [], _ :: _, _, _, hx, _ | _ :: _, [], _, _, hx, _ => by simp [externParams] at hx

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

theorem heldApart_short {l : List Held} (h : l.length ≤ 1) : heldApart l = true := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

/-- The visit of the body of a function that passes the checks, at its entry, is good. -/
theorem entry_good (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) {entry : EntryCells} (hprem : Premises ctx callable f args)
    (hentry : entryCells f.sig.params args 0 = some entry) :
    CVisit.good { visit := { exp := f.body,
                             state := { cells := entry.params.reverse ++ entry.targets.reverse,
                                        world := world, steps := 0 } },
                  ghost := Ghost.entry ctx.width callable f entry.targets.length } = true := by
  have spec := entrySpec hprem.typed hentry
  let g := Ghost.entry ctx.width callable f entry.targets.length
  let st : State := { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  have hvars : g.ctx.vars.length = entry.params.length := by
    simp [g, Ghost.entry, spec.len]
  -- the checks accept the body, as `Check.fn` and `Borrow.fn` start it
  have htyped : ∃ t, Check.typeOf g.ctx f.body = .ok t := by
    have h := hprem.checked
    unfold Check.fn at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rename_i ht; exact ⟨_, ht⟩
      · rename_i ht; exact ⟨_, ht⟩
  have hborrowed : ∃ t, borrowExp g.borrowCtx g.loans g.liveAfter f.body = .ok t := by
    have h := hprem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    split at h
    · simp [bind, Except.bind] at h
    · split at h
      · cases h
      · rename_i heq; exact ⟨_, heq⟩
    · split at h
      · simp [bind, Except.bind] at h
      · split at h
        · cases h
        · rename_i heq; exact ⟨_, heq⟩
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
  -- every parameter type passes the signature check's rule about references
  have hparamOk : ∀ ty ∈ f.sig.params, paramTyOk ty = true := by
    have h := hprem.checked
    unfold Check.fn at h
    split at h
    · cases h
    · rename_i conv hconv
      simp only [Lower.Convention.ofSig, bind, Except.bind] at hconv
      split at hconv
      · cases hconv
      · rename_i cs hcs
        exact paramTyOk_of_classes hcs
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
    · refine ⟨heldApart_short (spec.one w hw), fun x hx => ?_⟩
      exact htarget _ (by simpa using (spec.below w hw x hx).2)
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
    rw [List.getElem?_eq_getElem hlt] at hw'
    cases hw'
    exact spec.shapes h hlt ty hty' (hparamOk ty (List.mem_of_getElem? hty'))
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
      have hov : x.span.overlaps y.span = false := by
        simp [Span.overlaps, hroot]
      simp [Ghost.pairOk, hov]

end Millipede.Borrow.NoAlias

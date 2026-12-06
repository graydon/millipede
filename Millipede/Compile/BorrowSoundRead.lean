module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Places whose types hold references, and what the checker gives for a read

The only places whose types hold references are variables and the two fields of a pair of
exclusive references, `place_ref_cases`, and every place's type is one a variable may have.
`readChecked_ok` takes apart what the borrow checker computes for a read of a place, and
`access_refuses` says which live loans its access to the place refuses. `read_keeps`, in
`Millipede.Compile.BorrowSoundBorrow`, uses them: a read of a place of a type without
references gives a value without references, a read of a variable is a copy of it, as an atom
is, and a read of a field of a pair is a new reference to that field's place.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The places whose types hold references -/

/-- Every variable's type is one a place may have, by the shape of its cell. -/
theorem Ghost.Inv.varTyOk {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {idx : Nat} {var : Check.Var} (hvar : g.ctx.vars[idx]? = some var) : TyOk var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hcell := cellAt_var h.len hidx
  cases hv : st.cells[idx]? with
  | none => have := List.getElem?_eq_none_iff.mp hv; rw [h.len] at this; omega
  | some v =>
    rw [hv] at hcell
    exact ⟨v, h.shapes _ _ v (Ghost.varTy_level hvar) hcell⟩

/-- A place's type is one a place may have, and when it holds a reference the place is a
variable or a field of a variable that holds a pair of exclusive references. -/
theorem place_ref_cases {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    ∀ {p : Place} {t : Ty}, Check.placeTy g.ctx p = .ok t → TyOk t ∧
      (Lower.Ty.holdsRef t = true → (∃ idx, p = .var idx) ∨
        ∃ idx k var a b, p = .field (.var idx) k ∧ g.ctx.vars[idx]? = some var ∧
          var.ty = .struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false)
  | .var idx, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at ht
    cases hvar : g.ctx.vars[idx]? with
    | none => simp [hvar, bind, Except.bind] at ht
    | some var =>
      simp only [hvar, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
      subst ht
      exact ⟨h.varTyOk hvar, fun _ => .inl ⟨idx, rfl⟩⟩
  | .field base k, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i fs l
      split at ht
      · rename_i t' hk
        rw [pure_eq_ok ht]
        rcases ih.1.struct with ⟨a, b, hpair, ha, hb⟩ | hfree
        · obtain ⟨rfl, rfl⟩ := refPair_eq hpair
          refine ⟨?_, fun _ => .inr ?_⟩
          · rcases pair_get hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, ha]⟩
            · exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, hb]⟩
          · -- the pair is a variable, since a field of a pair is a reference
            rcases ih.2 (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) with
              ⟨idx, rfl⟩ | ⟨idx, j, var, a', b', rfl, hvar, hty⟩
            · simp only [Check.placeWritable.placeTy, Check.Ctx.var] at htb
              cases hvar : g.ctx.vars[idx]? with
              | none => simp [hvar, bind, Except.bind] at htb
              | some var =>
                simp only [hvar, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at htb
                exact ⟨idx, k, var, a, b, rfl, hvar, htb⟩
            · exfalso
              simp only [Check.placeWritable.placeTy, Check.Ctx.var, hvar, bind,
                Except.bind, pure, Except.pure, hty] at htb
              split at htb
              · rename_i t'' hk'
                rcases pair_get hk' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at htb
              · simp [throw, throwThe, MonadExceptOf.throw] at htb
        · have ht' := holdsRef_fieldTy hfree hk
          exact ⟨⟨.unit, shapeOk_of_refFree ht' rfl⟩, fun hr => by rw [ht'] at hr; cases hr⟩
      · exact absurd ht throw_ne_ok
    · exact absurd ht throw_ne_ok
  | .index base a, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    have ht := expectAtom_bind ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i elem n
      rw [pure_eq_ok ht]
      have he : Lower.Ty.holdsRef elem = false := by simpa [Lower.Ty.holdsRef] using ih.1.arr
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · rename_i ex elem
      rw [pure_eq_ok ht]
      have he := ih.1.slice
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · exact absurd ht throw_ne_ok
  | .deref base, t, ht => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht
    obtain ⟨tb, htb, ht⟩ := bind_eq_ok ht
    have ih := place_ref_cases h htb
    split at ht
    · rename_i ex target
      rw [pure_eq_ok ht]
      have he := ih.1.ref
      exact ⟨⟨.unit, shapeOk_of_refFree he rfl⟩, fun hr => by rw [he] at hr; cases hr⟩
    · exact absurd ht throw_ne_ok

/-! ## What the checker gives for a read -/

/-- A read the borrow checker accepts: the place's type, the access it makes, which is exclusive
when the type holds an exclusive reference, and the places the value points at. -/
theorem readChecked_ok {c : Check.Ctx} {loans : List Loan} {live : List Nat} {p : Place}
    {t : List Target} (h : readChecked c loans live p = .ok t) :
    ∃ ty, Check.placeTy c p = .ok ty ∧
      access c loans live (holdsExclusive ty) p = .ok () ∧
      t = if Lower.Ty.holdsRef ty then
        (if holdsExclusive ty then [⟨(rootPath c p).1, (rootPath c p).2, true⟩] else []) ++
          heldBy loans (rootPath c p).1
      else [] := by
  unfold readChecked at h
  obtain ⟨ty, hty, h⟩ := bind_eq_ok h
  obtain ⟨u, hacc, h⟩ := bind_eq_ok h
  cases u
  refine ⟨ty, hty, ?_, ?_⟩
  · unfold accessPlace at hacc
    obtain ⟨u, hacc, _⟩ := bind_eq_ok hacc
    cases u
    exact hacc
  · unfold readTargets at h
    rw [hty] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i hr
      cases h
      simp at hr
      simp [hr]
    · rename_i hr
      cases h
      simp at hr
      simp [hr]

/-- An access that the checker accepts conflicts with no live loan of another holder on its
root at an overlapping place, unless both are shared. -/
theorem access_refuses {c : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {p : Place} (h : access c loans live write p = .ok ()) {l : Loan} (hl : l ∈ loans)
    (hlive : l.holder ∈ live) (hne : l.holder ≠ (rootPath c p).1)
    (hroot : l.target.root = (rootPath c p).1) (hov : overlap l.target.path (rootPath c p).2 = true) :
    l.target.exclusive = false ∧ write = false := by
  have := access_ok h l hl
  simp [hlive, hne, hroot, hov] at this
  exact this

end Millipede.Borrow.NoAlias

module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Places whose types hold references, and what the checker gives for a read

`placeTy_var`, `placeTy_field`, `placeTy_index` and `placeTy_deref` take apart the type check of
a place. The only places whose types hold references are variables and the two fields of a pair
of exclusive references, `place_ref_cases`, and every place's type is one a variable may have.
`readChecked_ok` takes apart what the borrow checker computes for a read of a place, and
`access_refuses` says which live loans its access to the place refuses. `read_keeps`, in
`Millipede.Compile.BorrowSoundBorrow`, uses them.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The type check of a place, taken apart -/

public theorem placeTy_var {c : Check.Ctx} {idx : Nat} {t : Ty} :
    Check.placeTy c (.var idx) = .ok t ↔ ∃ var, c.vars[idx]? = some var ∧ var.ty = t := by
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var]
  cases c.vars[idx]? <;> simp [bind, Except.bind, pure, Except.pure]

public theorem placeTy_field {c : Check.Ctx} {base : Place} {k : Nat} {t : Ty}
    (h : Check.placeTy c (.field base k) = .ok t) :
    ∃ fs l, Check.placeTy c base = .ok (.struct fs l) ∧ fs.get? k = some t := by
  simp only [Check.placeTy, Check.placeWritable.placeTy] at h ⊢; obtain ⟨_, htb, h⟩ := bind_eq_ok h
  split at h <;> (try split at h) <;> try exact absurd h throw_ne_ok
  exact ⟨_, _, htb, pure_eq_ok h ▸ by assumption⟩

public theorem placeTy_index {c : Check.Ctx} {base : Place} {a : Atom} {t : Ty}
    (h : Check.placeTy c (.index base a) = .ok t) :
    (∃ n, Check.placeTy c base = .ok (.arr t n)) ∨
      ∃ ex, Check.placeTy c base = .ok (.slice ex t) := by
  simp only [Check.placeTy, Check.placeWritable.placeTy] at h ⊢
  obtain ⟨_, htb, h⟩ := bind_eq_ok (expectAtom_bind h); split at h
  · exact .inl ⟨_, pure_eq_ok h ▸ htb⟩
  · exact .inr ⟨_, pure_eq_ok h ▸ htb⟩
  · exact absurd h throw_ne_ok

public theorem placeTy_deref {c : Check.Ctx} {base : Place} {t : Ty}
    (h : Check.placeTy c (.deref base) = .ok t) : ∃ ex, Check.placeTy c base = .ok (.ref ex t) := by
  simp only [Check.placeTy, Check.placeWritable.placeTy] at h ⊢; obtain ⟨_, htb, h⟩ := bind_eq_ok h
  split at h
  · exact ⟨_, pure_eq_ok h ▸ htb⟩
  · exact absurd h throw_ne_ok

/-! ## The places whose types hold references -/

/-- A variable's cell exists and has the shape of the variable's type. -/
public theorem Ghost.Inv.varCell {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) {idx : Nat}
    {var : Check.Var} (hvar : g.ctx.vars[idx]? = some var) :
    ∃ v, st.cellAt (g.base + level g.ctx idx) = some v ∧ shapeOk var.ty v = true := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  have hcell := cellAt_var h.len hidx
  cases hv : st.cells[idx]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hv; rw [h.len] at this; omega
  | some v => exact ⟨v, hcell.trans hv, h.shapes _ _ v (Ghost.varTy_level hvar) (hcell.trans hv)⟩

/-- A variable in scope resolves to the start of its cell. -/
public theorem Ghost.Inv.resolve_var {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {width : Width} {idx : Nat} {bp : Path} (hidx : idx < g.ctx.vars.length)
    (hr : (Place.var idx).resolve width st = some bp) : bp = ⟨g.base + level g.ctx idx, []⟩ := by
  have := h.len; simp only [Place.resolve] at hr; split at hr <;> cases hr
  simp only [level, Path.mk.injEq, and_true]; omega

/-- A place's type is one a place may have, and when it holds a reference the place is a
variable or a field of a variable that holds a pair of exclusive references. -/
public theorem place_ref_cases {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    ∀ {p : Place} {t : Ty},
      Check.placeTy g.ctx p = .ok t →
        TyOk t ∧
          (Lower.Ty.holdsRef t = true →
            (∃ idx, p = .var idx) ∨
              ∃ idx k var a b,
                p = .field (.var idx) k ∧
                  g.ctx.vars[idx]? = some var ∧
                  var.ty = .struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false ∧
                  ((k = 0 ∧ t = .ref true a) ∨ (k = 1 ∧ t = .ref true b)))
  | .var idx, _, ht => by
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht; obtain ⟨v, _, hv⟩ := h.varCell hvar
    exact ⟨⟨v, hv⟩, fun _ => .inl ⟨idx, rfl⟩⟩
  | .field base k, _, ht => by
    obtain ⟨_, _, htb, hk⟩ := placeTy_field ht; obtain ⟨hok, ih⟩ := place_ref_cases h htb
    rcases hok.struct with ⟨a, b, hpair, _⟩ | hfree
    · obtain ⟨rfl, rfl⟩ := refPair_eq hpair; have hk' := pair_get hk
      refine
        ⟨by rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, *]⟩,
          fun _ => .inr ?_⟩
      rcases ih (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) with ⟨idx, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩⟩
      obtain ⟨var, hvar, hty⟩ := placeTy_var.mp htb; exact ⟨idx, k, var, a, b, rfl, hvar, hty, hk'⟩
    · have ht' := holdsRef_fieldTy hfree hk;
      exact ⟨⟨.unit, shapeOk_of_refFree ht' rfl⟩, by simp [ht']⟩
  | .index base _, t, ht => by
    have hfree : Lower.Ty.holdsRef t = false := by
      rcases placeTy_index ht with ⟨_, htb⟩ | ⟨_, htb⟩
      · simpa [Lower.Ty.holdsRef] using (place_ref_cases h htb).1.arr
      · exact (place_ref_cases h htb).1.slice
    exact ⟨⟨.unit, shapeOk_of_refFree hfree rfl⟩, by simp [hfree]⟩
  | .deref _, _, ht =>
    have hfree := (place_ref_cases h (placeTy_deref ht).choose_spec).1.ref
    ⟨⟨.unit, shapeOk_of_refFree hfree rfl⟩, by simp [hfree]⟩

/-! ## What the checker gives for a read -/

public theorem accessPlace_access {c : Check.Ctx} {loans : List Loan} {live : List Nat} {w : Bool}
    {p : Place} (h : accessPlace c loans live w p = .ok ()) : access c loans live w p = .ok () := by
  unfold accessPlace at h; obtain ⟨⟨⟩, h, _⟩ := bind_eq_ok h; exact h

/-- A read the borrow checker accepts: the place's type, the access it makes, which is exclusive
when the type holds an exclusive reference, and the places the value points at. -/
public theorem readChecked_ok {c : Check.Ctx} {loans : List Loan} {live : List Nat} {p : Place}
    {t : List Target} (h : readChecked c loans live p = .ok t) :
    ∃ ty,
      Check.placeTy c p = .ok ty ∧
        access c loans live (holdsExclusive ty) p = .ok () ∧
        t =
          if Lower.Ty.holdsRef ty then
            (if holdsExclusive ty then [⟨(rootPath c p).1, (rootPath c p).2, true⟩] else []) ++
              heldBy loans (rootPath c p).1
          else [] := by
  unfold readChecked at h; obtain ⟨ty, hty, h⟩ := bind_eq_ok h; obtain ⟨⟨⟩, hacc, h⟩ := bind_eq_ok h
  refine ⟨ty, hty, accessPlace_access hacc, ?_⟩
  simp only [readTargets, hty, bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h <;> simp_all

/-- An access that the checker accepts conflicts with no live loan of another holder on its
root at an overlapping place, unless both are shared. -/
public theorem access_refuses {c : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {p : Place} (h : access c loans live write p = .ok ()) {l : Loan} (hl : l ∈ loans)
    (hlive : l.holder ∈ live) (hne : l.holder ≠ (rootPath c p).1)
    (hroot : l.target.root = (rootPath c p).1)
    (hov : overlap l.target.path (rootPath c p).2 = true) :
    l.target.exclusive = false ∧ write = false := by
  simpa [hlive, hne, hroot, hov] using access_ok h l hl

end Millipede.Borrow.NoAlias

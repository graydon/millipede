module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Places whose types hold references, and what the checker gives for a read

`placeTy_var`, `placeTy_field`, `placeTy_index` and `placeTy_deref` take apart the type check of
a place. The only places whose types hold references are variables and the two fields of a pair
of exclusive references, `place_ref_cases`, and every place's type is one a variable may have.
`readChecked_ok` takes apart what the borrow checker computes for a read of a place. `read_keeps`,
in `Millipede.Compile.BorrowSoundBorrow`, uses them.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The type check of a place, taken apart -/

/-- Type-checking a variable place succeeds iff the variable exists in `c.vars` with that type. -/
public theorem placeTy_var {c : Check.Ctx} {idx : Nat} {t : Ty} :
    Check.placeTy c (.var idx) = .ok t ↔ ∃ var, c.vars[idx]? = some var ∧ var.ty = t := by
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var]
  cases c.vars[idx]? <;> simp [bind, Except.bind, pure, Except.pure]

/-- Type-checking a field projection yields the base structure type and matching field type. -/
public theorem placeTy_field {c : Check.Ctx} {base : Place} {k : Nat} {t : Ty}
    (h : Check.placeTy c (.field base k) = .ok t) :
    ∃ fs l, Check.placeTy c base = .ok (.struct fs l) ∧ fs.get? k = some t := by
  obtain ⟨_, htb, h⟩ :=
    bind_eq_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using h)
  split at h <;> (try split at h) <;> try exact absurd h throw_ne_ok
  exact ⟨_, _, htb, by simpa [pure_eq_ok h] using ‹_›⟩

/-- Type-checking an index place yields an array or slice type for the base place. -/
public theorem placeTy_index {c : Check.Ctx} {base : Place} {a : Atom} {t : Ty}
    (h : Check.placeTy c (.index base a) = .ok t) :
    (∃ n, Check.placeTy c base = .ok (.arr t n)) ∨
      ∃ ex, Check.placeTy c base = .ok (.slice ex t) := by
  obtain ⟨_, htb, h⟩ :=
    bind_eq_ok (bind_unit_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using h))
  split at h
  · exact .inl ⟨_, by simpa [pure_eq_ok h] using htb⟩
  · exact .inr ⟨_, by simpa [pure_eq_ok h] using htb⟩
  · exact absurd h throw_ne_ok

/-- Type-checking a dereference place yields a reference type for the base place. -/
public theorem placeTy_deref {c : Check.Ctx} {base : Place} {t : Ty}
    (h : Check.placeTy c (.deref base) = .ok t) : ∃ ex, Check.placeTy c base = .ok (.ref ex t) := by
  obtain ⟨_, htb, h⟩ :=
    bind_eq_ok (by simpa only [Check.placeTy, Check.placeWritable.placeTy] using h)
  split at h
  · exact ⟨_, by simpa [pure_eq_ok h] using htb⟩
  · exact absurd h throw_ne_ok

/-! ## The places whose types hold references -/

/-- A variable's cell exists and has the shape of the variable's type. -/
public theorem Ghost.Inv.varCell {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    ∀ {idx : Nat} {var : Check.Var},
      g.ctx.vars[idx]? = some var →
        ∃ v, st.cellAt (g.base + level g.ctx idx) = some v ∧ shapeOk var.ty v = true := by
  intro idx var hvar
  have hidx := (List.getElem?_eq_some_iff.mp hvar).1
  have hcell := cellAt_var h.len hidx
  cases hv : st.cells[idx]? with
  | none => grind [h.len, List.getElem?_eq_none_iff]
  | some v => exact ⟨v, hcell.trans hv, h.shapes _ _ v (Ghost.varTy_level hvar) (hcell.trans hv)⟩

/-- A variable in scope resolves to the start of its cell. -/
public theorem resolve_var {g : Ghost} {st : State}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) :
    ∀ {width : Width} {idx : Nat} {path : Path},
      idx < g.ctx.vars.length →
        (Place.var idx).resolve width st = some path → path = ⟨g.base + level g.ctx idx, []⟩ := by
  intro width idx path hidx hr
  simp only [Place.resolve] at hr
  split at hr <;> grind [level]

/-- Data identifying a field of a variable holding a pair of exclusive references. This is data. -/
public structure PairField where
  /-- the De Bruijn index of the pair variable -/
  idx : Nat
  /-- the selected field index, either 0 or 1 -/
  field : Nat
  /-- the context entry of the pair variable -/
  var : Check.Var
  /-- the target type of the first reference in the pair -/
  first : Ty
  /-- the target type of the second reference in the pair -/
  second : Ty

/-- Proof-only evidence that place `p` of type `t` selects a field of a pair-of-references
variable described by `pf`. -/
public structure PairFieldPlace (c : Check.Ctx) (p : Place) (t : Ty) (pf : PairField) : Prop where
  /-- the place is a field projection of variable `pf.idx` -/
  isField : p = .field (.var pf.idx) pf.field
  /-- `pf.var` is the context entry at `pf.idx` -/
  varAt : c.vars[pf.idx]? = some pf.var
  /-- the variable's type is the pair of exclusive references to `pf.first` and `pf.second` -/
  pairTy : pf.var.ty = .struct (.cons (.ref true pf.first) (.cons (.ref true pf.second) .nil)) false
  /-- field `pf.field` selects the first or second reference type as `t` -/
  selected : (pf.field = 0 ∧ t = .ref true pf.first) ∨ (pf.field = 1 ∧ t = .ref true pf.second)

/-- A place's type is one a place may have, and when it holds a reference the place is a
variable or a field of a variable that holds a pair of exclusive references. -/
public theorem place_ref_cases {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    ∀ {p : Place} {t : Ty},
      Check.placeTy g.ctx p = .ok t →
        TyOk t ∧
          (Lower.Ty.holdsRef t = true →
            (∃ idx, p = .var idx) ∨ ∃ pf : PairField, PairFieldPlace g.ctx p t pf)
  | .var idx, _, ht => by
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
    obtain ⟨v, _, hv⟩ := h.varCell hvar
    exact ⟨⟨v, hv⟩, fun _ => .inl ⟨idx, rfl⟩⟩
  | .field base k, _, ht => by
    obtain ⟨_, _, hfld⟩ := placeTy_field ht
    obtain ⟨hok, ih⟩ := place_ref_cases h hfld.1
    rcases hok.struct with ⟨a, b, rpt⟩ | hfree
    · obtain ⟨rfl, rfl⟩ := refPair_eq rpt.isPair
      have hk' := pair_get hfld.2
      refine ⟨?_, fun _ => .inr ?_⟩
      · rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨.ref ⟨0, []⟩, by simp [shapeOk, rpt.firstNoRef, rpt.secondNoRef]⟩
      · rcases ih (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) with ⟨idx, rfl⟩ |
          ⟨pf, hpf⟩
        · obtain ⟨var, hvar, hty⟩ := placeTy_var.mp hfld.1
          exact ⟨⟨idx, k, var, a, b⟩, ⟨rfl, hvar, hty, hk'⟩⟩
        · rcases hpf.selected with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩
    · have ht' := holdsRef_fieldTy hfree hfld.2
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

/-- Passing `accessPlace` implies passing the underlying `access` check. -/
public theorem accessPlace_access {c : Check.Ctx} {loans : List Loan} {live : List Nat} {w : Bool}
    {p : Place} (h : accessPlace c loans live w p = .ok ()) : access c loans live w p = .ok () := by
  unfold accessPlace at h
  exact (bind_eq_ok h).choose_spec.1

/-- Proof-only evidence extracted from an accepted `readChecked` call, holding the place's type,
the access check at exclusiveness `holdsExclusive ty`, and the computed borrow targets. -/
public structure ReadCheckedOk (c : Check.Ctx) (loans : List Loan) (live : List Nat) (p : Place)
    (t : List Target) (ty : Ty) : Prop where
  /-- the place has type `ty` -/
  placeTy : Check.placeTy c p = .ok ty
  /-- the borrow checker's access to `p` succeeds -/
  access : access c loans live (holdsExclusive ty) p = .ok ()
  /-- the targets equal the checker's read-target formula -/
  targets :
    t =
      if Lower.Ty.holdsRef ty then
        (if holdsExclusive ty then [⟨(rootPath c p).1, (rootPath c p).2, true⟩] else []) ++
          heldBy loans (rootPath c p).1
      else []

/-- A read the borrow checker accepts: the place's type, the access it makes, which is exclusive
when the type holds an exclusive reference, and the places the value points at. -/
public theorem readChecked_ok {c : Check.Ctx} {loans : List Loan} {live : List Nat} {p : Place}
    {t : List Target} (h : readChecked c loans live p = .ok t) :
    ∃ ty, ReadCheckedOk c loans live p t ty := by
  unfold readChecked at h
  obtain ⟨ty, hty, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟩, hacc, h⟩ := bind_eq_ok h
  refine ⟨ty, hty, accessPlace_access hacc, ?_⟩
  simp only [readTargets, hty, bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h <;> simp_all

end Millipede.Borrow.NoAlias

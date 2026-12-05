module

public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Call sites that agree with a table, over callee signatures

A term over callee signatures `fnSigs` may hold a call with a body (`callB`) whose body is a term
over the same signatures, while a function of a table (`FnDef`) holds a closed body. A call site
carries a table's function (`FnDef.Carries`) only when the term is closed and the bodies are equal,
and `Exp.CohS` is `Exp.Coh` with that test at every call with a body, so a call site of a term that
calls by signature never names a table function. A call by signature, with or without references, is coherent, because the
table lowering emits it as the inline lowering does.

## Theorem map
`Exp.cohS_of_coh` gives `Exp.CohS` of a closed term from `Exp.Coh`, through `FnDef.carries_iff`.
-/

namespace Millipede

variable {fnSigs : List FSig}

/-- The table function `f` is the function that a call site with name `name` and body `body`
carries: the body's term is closed and `f` has that name and body. -/
def FnDef.Carries (f : FnDef) : {fnSigs : List FSig} → (name : String) → {ps : List Ty} → {r : Ty} →
    Exp fnSigs ps r → Prop
  | [], name, ps, r, body => f = ⟨name, ps, r, body⟩
  | _ :: _, _, _, _, _ => False

theorem FnDef.carries_iff {f : FnDef} {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r} :
    f.Carries name body ↔ f = ⟨name, ps, r, body⟩ := Iff.rfl

/-- Every call site with a body whose name is in the table carries the table's function of that
name, and a call site whose name is not in the table has a body that satisfies this in turn. A
call by signature satisfies it. -/
def Exp.CohS (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Prop
  | _, _, .atom _ => True
  | _, _, .let_ e₁ e₂ => e₁.CohS T ∧ e₂.CohS T
  | _, _, .ite _ e₁ e₂ => e₁.CohS T ∧ e₂.CohS T
  | _, _, .prim _ _ => True
  | _, _, .callB name body _ =>
    match T.get? name with
    | some f => f.Carries name body
    | none => body.CohS T
  | _, _, .ok _ => True
  | _, _, .err _ => True
  | _, _, .match_ _ eE eO => eE.CohS T ∧ eO.CohS T
  | _, _, .ext _ _ => True
  | _, _, .extMut _ _ k => k.CohS T
  | _, _, .mk _ _ => True
  | _, _, .read _ => True
  | _, _, .assign _ _ k => k.CohS T
  | _, _, .case _ _ eP eQ => eP.CohS T ∧ eQ.CohS T
  | _, _, .put _ _ _ k => k.CohS T
  | _, _, .take (dflt := _) _ _ k => k.CohS T
  | _, _, .borrowShr _ body k => body.CohS T ∧ k.CohS T
  | _, _, .borrowMut _ body k => body.CohS T ∧ k.CohS T
  | _, _, .borrowMut2 _ body k => body.CohS T ∧ k.CohS T
  | _, _, .callRefB name _ body _ k =>
    (match T.get? name with
     | some f => f.Carries name body
     | none => body.CohS T) ∧ k.CohS T
  | _, _, .guard _ => True
  | _, _, .call _ _ => True
  | _, _, .callRef _ _ _ => True
  | _, _, .loop _ _ _ c body k => c.CohS T ∧ body.CohS T ∧ k.CohS T

/-- A closed term that satisfies `Exp.Coh` satisfies `Exp.CohS`. -/
theorem Exp.cohS_of_coh {T : FnTable} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : e.Coh T) : e.CohS T := by
  induction e with
  | call m _ => exact nomatch m
  | callRef m _ _ _ => exact nomatch m
  | callB name body _ ih =>
    simp only [Exp.Coh] at h; simp only [Exp.CohS]
    split at h <;> rename_i hf <;> simp only [hf]
    · exact h
    · exact ih h
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.Coh] at h; simp only [Exp.CohS]
    refine ⟨?_, ihk h.2⟩
    have h1 := h.1
    split at h1 <;> rename_i hf <;> simp only [hf]
    · exact h1
    · exact ihb h1
  | _ => simp_all [Exp.Coh, Exp.CohS]

end Millipede

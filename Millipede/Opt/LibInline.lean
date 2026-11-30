module

public import Millipede.Opt.Steps
public import Millipede.Core.LibMap

@[expose] public section

/-!
# Inlining calls by signature

A call by signature names a member of the callee list, and its body comes from the library
`FLib.body`, which has no body for an import, so a call into another module is never inlined.
`inlineCall L m args` moves the callee's body into the caller's callee list, substitutes the
argument atoms for its parameters and keeps the result when `inlFits` admits its frame slots and
`Exp.mkOk` admits its tail constructors, as the inlining of a call that carries its body does.
`Exp.inlineL L e` replaces every call site of `e` this way, bottom-up.

Under the meaning of the library, the inlined term has the denotation of the call, and it meets its
obligations when the call's precondition holds and every body of the library meets its own. Under
the library's static cost environment `FLib.cost`, which charges a call its callee's bound, the
inlined term takes no more steps than the call. `FLib.inline` inlines inside every body of a
library, and the library keeps its meaning and its safety by `FLib.map_sem` and `FLib.map_safe`.

## Theorem map

`inlineCall_spec` states one inlined call, from which `inlineCall_denote`, `inlineCall_safe` and
`inlineCall_steps` follow. `Exp.inlineL_denote`, `Exp.inlineL_safe` and `Exp.inlineL_steps` lift
them to every call site of a term through `inlineRuleL_denote` and its kin, and
`FLib.inline_sem` and `FLib.inline_safe` to every body of a library.
-/

namespace Millipede.Opt

open Millipede

variable {Δi Δ : List FSig}

/-- The body of the member `m` with the arguments substituted, when it fits. -/
def inlineCall (L : FLib Δi Δ) {Γ ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ Δ) (args : Args Γ ps) : Option (Exp Δ Γ r) :=
  (L.body m).bind fun B =>
    if B.term.mkOk then
      (B.term.subst (Sub.args args)).bind fun b => if inlFits b B.term then some b else none
    else none

/-- The inlining rule at one node, which replaces a call by signature by its callee's body. -/
def inlineRuleL (L : FLib Δi Δ) : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Exp Δ Γ t
  | _, _, .call m args => (inlineCall L m args).getD (.call m args)
  | _, _, e => e

/-- Inlines every call by signature of `e` whose callee's body is in `L`. -/
def _root_.Millipede.Exp.inlineL (L : FLib Δi Δ) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) : Exp Δ Γ t :=
  e.bu (inlineRuleL L)

/-- The parts of a successful `inlineCall`. -/
theorem inlineCall_spec {L : FLib Δi Δ} {Γ ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {m : FMem ⟨ps, r, req⟩ Δ} {args : Args Γ ps} {e : Exp Δ Γ r} (h : inlineCall L m args = some e) :
    ∃ B, L.body m = some B ∧ B.term.mkOk = true ∧ B.term.subst (Sub.args args) = some e := by
  simp only [inlineCall, Option.bind_eq_some_iff] at h
  obtain ⟨B, hB, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · cases h; exact ⟨B, hB, by assumption, hb⟩
    · cases h
  · cases h

section
variable (ω : Oracle) (S : FEnv Δi) (L : FLib Δi Δ)

theorem inlineCall_denote {Γ ps : List Ty} {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ Δ)
    (args : Args Γ ps) (e : Exp Δ Γ r) (h : inlineCall L m args = some e) (env : Env Γ) (w : World) :
    e.denote ω (L.sem ω S) env w = (Exp.call m args).denote ω (L.sem ω S) env w := by
  obtain ⟨B, hB, -, hs⟩ := inlineCall_spec h
  rw [Exp.subst_denote ω _ _ e (Sub.args_inj args) hs _ _ (Sub.args_rel args env) w, BodyAt.term,
    Exp.rename_denote, Exp.denote, FLib.body_sem ω L m S B hB]
  rfl

theorem inlineCall_safe (hL : L.Safe ω S) {Γ ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ Δ) (args : Args Γ ps) (e : Exp Δ Γ r) (h : inlineCall L m args = some e)
    (env : Env Γ) (w : World) (hs : (Exp.call m args).safe ω (L.sem ω S) env w) :
    e.safe ω (L.sem ω S) env w := by
  obtain ⟨B, hB, -, hsub⟩ := inlineCall_spec h
  refine Exp.subst_safe ω _ _ e (Sub.args_inj args) hsub _ _ (Sub.args_rel args env) w ?_
  rw [BodyAt.term, Exp.rename_safe]
  exact FLib.body_safe ω S L hL m B hB _ w hs

/-- Under the library's static cost environment, the inlined body takes no more steps than the
call, which is charged its callee's bound. -/
theorem inlineCall_steps (κ : CostModel) (C₀ : CostEnv Δi) {Γ ps : List Ty} {r : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ Δ) (args : Args Γ ps) (e : Exp Δ Γ r)
    (h : inlineCall L m args = some e) (hb : Hb) (env : Env Γ) (w : World) :
    (e.exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps ≤
      ((Exp.call m args).exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps := by
  obtain ⟨B, hB, hok, hsub⟩ := inlineCall_spec h
  rw [Exp.subst_steps ω κ _ _ e (Sub.args_inj args) hsub hb _ _ (Sub.args_rel args env) w]
  refine Nat.le_trans (B.term.exec_steps_le_copy ω κ hb (fun _ => hok) _ w) ?_
  rw [BodyAt.term, Exp.rename_exec]
  refine Nat.le_trans (Exp.exec_steps_le ω κ _ _ _) ?_
  simp only [Exp.exec]
  rw [FLib.body_cost κ L m C₀ B hB]
  omega

theorem inlineRuleL_denote {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (env : Env Γ) (w : World) :
    (inlineRuleL L e).denote ω (L.sem ω S) env w = e.denote ω (L.sem ω S) env w := by
  cases e <;> simp only [inlineRuleL]
  rename_i args m
  cases h : inlineCall L m args with
  | none => rfl
  | some e => exact inlineCall_denote ω S L m args e h env w

theorem inlineRuleL_safe (hL : L.Safe ω S) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (env : Env Γ)
    (w : World) (hs : e.safe ω (L.sem ω S) env w) : (inlineRuleL L e).safe ω (L.sem ω S) env w := by
  cases e <;> simp only [inlineRuleL] <;> try exact hs
  rename_i args m
  cases h : inlineCall L m args with
  | none => exact hs
  | some e => exact inlineCall_safe ω S L hL m args e h env w hs

theorem inlineRuleL_steps (κ : CostModel) (C₀ : CostEnv Δi) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t)
    (hb : Hb) (env : Env Γ) (w : World) :
    ((inlineRuleL L e).exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps ≤
      (e.exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps := by
  cases e <;> simp only [inlineRuleL] <;> try exact Nat.le_refl _
  rename_i args m
  cases h : inlineCall L m args with
  | none => exact Nat.le_refl _
  | some e => exact inlineCall_steps ω S L κ C₀ m args e h hb env w

/-- Inlining keeps the denotation under the meaning of the library. -/
theorem Exp.inlineL_denote {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (env : Env Γ) (w : World) :
    (e.inlineL L).denote ω (L.sem ω S) env w = e.denote ω (L.sem ω S) env w :=
  bu_denote_of ω (inlineRuleL L) (inlineRuleL_denote ω S L) e env w

/-- Inlining keeps the obligations of a term over a library whose bodies meet theirs. -/
theorem Exp.inlineL_safe (hL : L.Safe ω S) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (env : Env Γ)
    (w : World) (hs : e.safe ω (L.sem ω S) env w) : (e.inlineL L).safe ω (L.sem ω S) env w :=
  bu_safe_of ω (inlineRuleL L) (inlineRuleL_denote ω S L) (inlineRuleL_safe ω S L hL) e env w hs

/-- Inlining never adds steps under the library's static cost environment. -/
theorem Exp.inlineL_steps (κ : CostModel) (C₀ : CostEnv Δi) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t)
    (hb : Hb) (env : Env Γ) (w : World) :
    ((e.inlineL L).exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps ≤
      (e.exec ω (L.sem ω S) κ (L.cost κ C₀) hb env w).steps :=
  bu_stepsLe_of ω κ (inlineRuleL L) (inlineRuleL_denote ω S L) (inlineRuleL_steps ω S L κ C₀) e hb
    env w

end

/-! ## Inlining in a library -/

/-- The body moved into the list it is placed in, with its calls inlined from the library before
it. -/
def inlineBody {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (B : BodyAt Δ s) : BodyAt Δ s :=
  ⟨Δ, FRen.id Δ, B.term.inlineL L⟩

/-- Inlines the calls of every body of a library from the bodies before it. -/
def _root_.Millipede.FLib.inline (L : FLib Δi Δ) : FLib Δi Δ := L.map inlineBody

theorem inlineBody_sem (ω : Oracle) (S : FEnv Δi) {Δ : List FSig} {s : FSig} (L : FLib Δi Δ)
    (B : BodyAt Δ s) : (inlineBody L B).sem ω (L.sem ω S) = B.sem ω (L.sem ω S) := by
  funext env w
  simp only [BodyAt.sem, inlineBody, FEnv.pull_id, Exp.inlineL_denote, BodyAt.term, Exp.rename_denote]

/-- Inlining keeps the meaning of a library. -/
theorem FLib.inline_sem (ω : Oracle) (S : FEnv Δi) (L : FLib Δi Δ) :
    L.inline.sem ω S = L.sem ω S :=
  FLib.map_sem ω S _ (inlineBody_sem ω S) L

/-- Inlining keeps the safety of a library. -/
theorem FLib.inline_safe (ω : Oracle) (S : FEnv Δi) (L : FLib Δi Δ) (hL : L.Safe ω S) :
    L.inline.Safe ω S :=
  FLib.map_safe ω S _ (inlineBody_sem ω S) (fun Lp B hLp hB env w hr => by
    simp only [inlineBody, FEnv.pull_id]
    refine Exp.inlineL_safe ω S Lp hLp _ env w ?_
    rw [BodyAt.term, Exp.rename_safe]
    exact hB env w hr) L hL

/-- Each inlined body takes no more steps than the original under the meaning and static cost
environment of the library before it. -/
theorem inlineBody_steps (ω : Oracle) (S : FEnv Δi) (κ : CostModel) (C₀ : CostEnv Δi) {Δ : List FSig}
    {s : FSig} (L : FLib Δi Δ) (B : BodyAt Δ s) (hb : Hb) (env : Env s.ps) (w : World) :
    ((inlineBody L B).body.exec ω ((L.sem ω S).pull (inlineBody L B).ρ) κ
        ((L.cost κ C₀).pull (inlineBody L B).ρ) hb env w).steps ≤
      (B.body.exec ω ((L.sem ω S).pull B.ρ) κ ((L.cost κ C₀).pull B.ρ) hb env w).steps := by
  simp only [inlineBody, FEnv.pull_id, CostEnv.pull_id]
  rw [← Exp.rename_exec]
  exact Exp.inlineL_steps ω S L κ C₀ _ hb env w

end Millipede.Opt

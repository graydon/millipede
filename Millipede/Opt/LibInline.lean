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

variable {importSigs fnSigs : List FSig}

/-- The body of the member `m` with the arguments substituted, when it fits. -/
def inlineCall (L : FLib importSigs fnSigs) {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) : Option (Exp fnSigs varTypes r) :=
  (L.body m).bind fun B =>
    if B.term.mkOk then
      (B.term.subst (Sub.args args)).bind fun b => if inlFits b B.term then some b else none
    else none

/-- The inlining rule at one node, which replaces a call by signature by its callee's body. -/
def inlineRuleL (L : FLib importSigs fnSigs) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .call m args => (inlineCall L m args).getD (.call m args)
  | _, _, e => e

/-- Inlines every call by signature of `e` whose callee's body is in `L`. -/
def _root_.Millipede.Exp.inlineL (L : FLib importSigs fnSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Exp fnSigs varTypes t :=
  e.bu (inlineRuleL L)

/-- The parts of a successful `inlineCall`. -/
theorem inlineCall_spec {L : FLib importSigs fnSigs} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {m : FMem ⟨ps, r, req⟩ fnSigs} {args : Args varTypes ps} {e : Exp fnSigs varTypes r} (h : inlineCall L m args = some e) :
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
variable (oracle : Oracle) (calleeSems : FEnv importSigs) (L : FLib importSigs fnSigs)

theorem inlineCall_denote {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs)
    (args : Args varTypes ps) (e : Exp fnSigs varTypes r) (h : inlineCall L m args = some e) (env : Env varTypes) (w : World) :
    e.denote oracle (L.sem oracle calleeSems) env w = (Exp.call m args).denote oracle (L.sem oracle calleeSems) env w := by
  obtain ⟨B, hB, -, hs⟩ := inlineCall_spec h
  rw [Exp.subst_denote oracle _ _ e (Sub.args_inj args) hs _ _ (Sub.args_rel args env) w, BodyAt.term,
    Exp.rename_denote, Exp.denote, FLib.body_sem oracle L m calleeSems B hB]
  rfl

theorem inlineCall_safe (hL : L.Safe oracle calleeSems) {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) (e : Exp fnSigs varTypes r) (h : inlineCall L m args = some e)
    (env : Env varTypes) (w : World) (hs : (Exp.call m args).safe oracle (L.sem oracle calleeSems) env w) :
    e.safe oracle (L.sem oracle calleeSems) env w := by
  obtain ⟨B, hB, -, hsub⟩ := inlineCall_spec h
  refine Exp.subst_safe oracle _ _ e (Sub.args_inj args) hsub _ _ (Sub.args_rel args env) w ?_
  rw [BodyAt.term, Exp.rename_safe]
  exact FLib.body_safe oracle calleeSems L hL m B hB _ w hs

/-- Under the library's static cost environment, the inlined body takes no more steps than the
call, which is charged its callee's bound. -/
theorem inlineCall_steps (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {varTypes ps : List Ty} {r : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) (e : Exp fnSigs varTypes r)
    (h : inlineCall L m args = some e) (hb : Hb) (env : Env varTypes) (w : World) :
    (e.exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps ≤
      ((Exp.call m args).exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps := by
  obtain ⟨B, hB, hok, hsub⟩ := inlineCall_spec h
  rw [Exp.subst_steps oracle costModel _ _ e (Sub.args_inj args) hsub hb _ _ (Sub.args_rel args env) w]
  refine Nat.le_trans (B.term.exec_steps_le_copy oracle costModel hb (fun _ => hok) _ w) ?_
  rw [BodyAt.term, Exp.rename_exec]
  refine Nat.le_trans (Exp.exec_steps_le oracle costModel _ _ _) ?_
  simp only [Exp.exec]
  rw [FLib.body_cost costModel L m calleeCosts₀ B hB]
  simp only [CallCost.const, Nat.min_self]
  omega

theorem inlineRuleL_denote {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) :
    (inlineRuleL L e).denote oracle (L.sem oracle calleeSems) env w = e.denote oracle (L.sem oracle calleeSems) env w := by
  cases e <;> simp only [inlineRuleL]
  rename_i args m
  cases h : inlineCall L m args with
  | none => rfl
  | some e => exact inlineCall_denote oracle calleeSems L m args e h env w

theorem inlineRuleL_safe (hL : L.Safe oracle calleeSems) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes)
    (w : World) (hs : e.safe oracle (L.sem oracle calleeSems) env w) : (inlineRuleL L e).safe oracle (L.sem oracle calleeSems) env w := by
  cases e <;> simp only [inlineRuleL] <;> try exact hs
  rename_i args m
  cases h : inlineCall L m args with
  | none => exact hs
  | some e => exact inlineCall_safe oracle calleeSems L hL m args e h env w hs

theorem inlineRuleL_steps (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hb : Hb) (env : Env varTypes) (w : World) :
    ((inlineRuleL L e).exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps ≤
      (e.exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps := by
  cases e <;> simp only [inlineRuleL] <;> try exact Nat.le_refl _
  rename_i args m
  cases h : inlineCall L m args with
  | none => exact Nat.le_refl _
  | some e => exact inlineCall_steps oracle calleeSems L costModel calleeCosts₀ m args e h hb env w

/-- Inlining keeps the denotation under the meaning of the library. -/
theorem Exp.inlineL_denote {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) :
    (e.inlineL L).denote oracle (L.sem oracle calleeSems) env w = e.denote oracle (L.sem oracle calleeSems) env w :=
  bu_denote_of oracle (inlineRuleL L) (inlineRuleL_denote oracle calleeSems L) e env w

/-- Inlining keeps the obligations of a term over a library whose bodies meet theirs. -/
theorem Exp.inlineL_safe (hL : L.Safe oracle calleeSems) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes)
    (w : World) (hs : e.safe oracle (L.sem oracle calleeSems) env w) : (e.inlineL L).safe oracle (L.sem oracle calleeSems) env w :=
  bu_safe_of oracle (inlineRuleL L) (inlineRuleL_denote oracle calleeSems L) (inlineRuleL_safe oracle calleeSems L hL) e env w hs

/-- Inlining never adds steps under the library's static cost environment. -/
theorem Exp.inlineL_steps (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hb : Hb) (env : Env varTypes) (w : World) :
    ((e.inlineL L).exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps ≤
      (e.exec oracle (L.sem oracle calleeSems) costModel (L.cost costModel calleeCosts₀) hb env w).steps :=
  bu_stepsLe_of oracle costModel (inlineRuleL L) (inlineRuleL_denote oracle calleeSems L) (inlineRuleL_steps oracle calleeSems L costModel calleeCosts₀) e hb
    env w

end

/-! ## Inlining in a library -/

/-- The body moved into the list it is placed in, with its calls inlined from the library before
it. -/
def inlineBody {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) : BodyAt fnSigs s :=
  ⟨fnSigs, FRen.id fnSigs, B.term.inlineL L⟩

/-- Inlines the calls of every body of a library from the bodies before it. -/
def _root_.Millipede.FLib.inline (L : FLib importSigs fnSigs) : FLib importSigs fnSigs := L.map inlineBody

theorem inlineBody_sem (oracle : Oracle) (calleeSems : FEnv importSigs) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs)
    (B : BodyAt fnSigs s) : (inlineBody L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems) := by
  funext env w
  simp only [BodyAt.sem, inlineBody, FEnv.pull_id, Exp.inlineL_denote, BodyAt.term, Exp.rename_denote]

/-- Inlining keeps the meaning of a library. -/
theorem FLib.inline_sem (oracle : Oracle) (calleeSems : FEnv importSigs) (L : FLib importSigs fnSigs) :
    L.inline.sem oracle calleeSems = L.sem oracle calleeSems :=
  FLib.map_sem oracle calleeSems _ (inlineBody_sem oracle calleeSems) L

/-- Inlining keeps the safety of a library. -/
theorem FLib.inline_safe (oracle : Oracle) (calleeSems : FEnv importSigs) (L : FLib importSigs fnSigs) (hL : L.Safe oracle calleeSems) :
    L.inline.Safe oracle calleeSems :=
  FLib.map_safe oracle calleeSems _ (inlineBody_sem oracle calleeSems) (fun Lp B hLp hB env w hr => by
    simp only [inlineBody, FEnv.pull_id]
    refine Exp.inlineL_safe oracle calleeSems Lp hLp _ env w ?_
    rw [BodyAt.term, Exp.rename_safe]
    exact hB env w hr) L hL

/-- Each inlined body takes no more steps than the original under the meaning and static cost
environment of the library before it. -/
theorem inlineBody_steps (oracle : Oracle) (calleeSems : FEnv importSigs) (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {fnSigs : List FSig}
    {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) (hb : Hb) (env : Env s.params) (w : World) :
    ((inlineBody L B).body.exec oracle ((L.sem oracle calleeSems).pull (inlineBody L B).fnRen) costModel
        ((L.cost costModel calleeCosts₀).pull (inlineBody L B).fnRen) hb env w).steps ≤
      (B.body.exec oracle ((L.sem oracle calleeSems).pull B.fnRen) costModel ((L.cost costModel calleeCosts₀).pull B.fnRen) hb env w).steps := by
  simp only [inlineBody, FEnv.pull_id, CostEnv.pull_id]
  rw [← Exp.rename_exec]
  exact Exp.inlineL_steps oracle calleeSems L costModel calleeCosts₀ _ hb env w

end Millipede.Opt

module

public import Millipede.Opt.Steps
public import Millipede.Core.LibMap

@[expose] public section

/-!
# Inlining calls by signature

A call by signature names a member of the callee list. An inline table (`InlTable`) gives some
members a body, which is the body that a function declared `inline` carries in its interface, and a
call of any other member stays a call. `inlineCall T m args` moves the callee's body into the
caller's callee list, substitutes the argument atoms for its parameters and keeps the result when
`inlFits` admits its frame slots and `Exp.mkOk` admits its tail constructors. `Exp.inlineL T e`
replaces every call site of `e` this way, bottom-up. A library inlines only calls of its imports
(`FLib.inlTable`), since a module calls its own functions through the interfaces of its parts.

The laws hold at every callee list and every meaning of it that the table describes. When each body
of the table has the meaning of its function (`InlTable.Means`), the inlined term has the
denotation of the call. When each body also meets its obligations under its function's
precondition (`InlTable.Safe`), the inlined term meets its obligations where the call does. When
each function is charged at least its body's static bound (`InlTable.Charged`), the inlined term
takes no more steps than the call.

## Theorem map

`inlineCall_spec` states one inlined call, from which `inlineCall_denote`, `inlineCall_safe` and
`inlineCall_steps` follow. `Exp.inlineL_denote`, `Exp.inlineL_safe` and `Exp.inlineL_steps` lift
them to every call site of a term through `inlineRuleL_denote` and its kin. `FLib.inlTable_means`,
`FLib.inlTable_safe` and `FLib.inlTable_charged` give a library's table its properties from the
imports'.
-/

namespace Millipede.Opt

open Millipede

section
variable {fnSigs : List FSig}

/-- Every body of the table has the meaning of its function. This is proof-only. -/
def InlTable.Means (oracle : Oracle) (T : InlTable fnSigs) (calleeSems : FEnv fnSigs) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs) (B : BodyAt fnSigs s), T m = some B → calleeSems.get m = B.sem oracle calleeSems

/-- Every body of the table meets its obligations when called with its function's precondition.
This is proof-only. -/
def InlTable.Safe (oracle : Oracle) (T : InlTable fnSigs) (calleeSems : FEnv fnSigs) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs) (B : BodyAt fnSigs s), T m = some B →
    ∀ env w, s.req env → B.body.safe oracle (calleeSems.pull B.fnRen) env w

/-- Every function with a body in the table is charged at least that body's static bound, at every
argument and in its ceiling. This is proof-only. -/
def InlTable.Charged (costModel : CostModel) (T : InlTable fnSigs) (calleeCosts : CostEnv fnSigs) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs) (B : BodyAt fnSigs s), T m = some B →
    B.body.cost costModel (calleeCosts.pull B.fnRen) .copy ≤ (calleeCosts.get m).ceil ∧
      ∀ env, B.body.cost costModel (calleeCosts.pull B.fnRen) .copy ≤ (calleeCosts.get m).atArgs env

end

variable {fnSigs : List FSig}

/-- The body of the member `m` with the arguments substituted, when the table holds one and it
fits. -/
def inlineCall (T : InlTable fnSigs) {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) : Option (Exp fnSigs varTypes r) :=
  (T m).bind fun B =>
    if B.term.mkOk then
      (B.term.subst (Sub.args args)).bind fun b => if inlFits b B.term then some b else Option.none
    else Option.none

/-- The inlining rule at one node, which replaces a call by signature by its callee's body. -/
def inlineRuleL (T : InlTable fnSigs) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .call m args => (inlineCall T m args).getD (.call m args)
  | _, _, e => e

/-- Inlines every call by signature of `e` whose callee has a body in `T`. -/
def _root_.Millipede.Exp.inlineL (T : InlTable fnSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    Exp fnSigs varTypes t :=
  e.bu (inlineRuleL T)

/-- The parts of a successful `inlineCall`. -/
theorem inlineCall_spec {T : InlTable fnSigs} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {m : FMem ⟨ps, r, req⟩ fnSigs} {args : Args varTypes ps} {e : Exp fnSigs varTypes r} (h : inlineCall T m args = some e) :
    ∃ B, T m = some B ∧ B.term.mkOk = true ∧ B.term.subst (Sub.args args) = some e := by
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
variable (oracle : Oracle) (calleeSems : FEnv fnSigs) (T : InlTable fnSigs)

theorem inlineCall_denote (hT : InlTable.Means oracle T calleeSems) {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) (e : Exp fnSigs varTypes r) (h : inlineCall T m args = some e)
    (env : Env varTypes) (w : World) :
    e.denote oracle calleeSems env w = (Exp.call m args).denote oracle calleeSems env w := by
  obtain ⟨B, hB, -, hs⟩ := inlineCall_spec h
  rw [Exp.subst_denote oracle _ _ e (Sub.args_inj args) hs _ _ (Sub.args_rel args env) w, BodyAt.term,
    Exp.rename_denote, Exp.denote, hT m B hB]
  rfl

theorem inlineCall_safe (hS : InlTable.Safe oracle T calleeSems) {varTypes ps : List Ty}
    {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) (e : Exp fnSigs varTypes r)
    (h : inlineCall T m args = some e) (env : Env varTypes) (w : World)
    (hs : (Exp.call m args).safe oracle calleeSems env w) : e.safe oracle calleeSems env w := by
  obtain ⟨B, hB, -, hsub⟩ := inlineCall_spec h
  refine Exp.subst_safe oracle _ _ e (Sub.args_inj args) hsub _ _ (Sub.args_rel args env) w ?_
  rw [BodyAt.term, Exp.rename_safe]
  exact hS m B hB _ w hs

/-- Under a cost environment that charges each function with a body its body's static bound, the
inlined body takes no more steps than the call. -/
theorem inlineCall_steps (costModel : CostModel) (calleeCosts : CostEnv fnSigs) (hC : InlTable.Charged costModel T calleeCosts)
    {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps)
    (e : Exp fnSigs varTypes r) (h : inlineCall T m args = some e) (hb : Hb) (env : Env varTypes) (w : World) :
    (e.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      ((Exp.call m args).exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  obtain ⟨B, hB, hok, hsub⟩ := inlineCall_spec h
  rw [Exp.subst_steps oracle costModel _ _ e (Sub.args_inj args) hsub hb _ _ (Sub.args_rel args env) w]
  refine Nat.le_trans (B.term.exec_steps_le_copy oracle costModel hb (fun _ => hok) _ w) ?_
  rw [BodyAt.term, Exp.rename_exec]
  refine Nat.le_trans (Exp.exec_steps_le oracle costModel _ _ _) ?_
  simp only [Exp.exec]
  have hc := hC m B hB
  exact Nat.le_trans (Nat.le_min.2 ⟨hc.2 (args.denote env), hc.1⟩) (by omega)

theorem inlineRuleL_denote (hT : InlTable.Means oracle T calleeSems) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) :
    (inlineRuleL T e).denote oracle calleeSems env w = e.denote oracle calleeSems env w := by
  cases e <;> simp only [inlineRuleL]
  rename_i args m
  cases h : inlineCall T m args with
  | none => rfl
  | some e => exact inlineCall_denote oracle calleeSems T hT m args e h env w

theorem inlineRuleL_safe (hS : InlTable.Safe oracle T calleeSems) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) (hs : e.safe oracle calleeSems env w) :
    (inlineRuleL T e).safe oracle calleeSems env w := by
  cases e <;> simp only [inlineRuleL] <;> try exact hs
  rename_i args m
  cases h : inlineCall T m args with
  | none => exact hs
  | some e => exact inlineCall_safe oracle calleeSems T hS m args e h env w hs

theorem inlineRuleL_steps (costModel : CostModel) (calleeCosts : CostEnv fnSigs) (hC : InlTable.Charged costModel T calleeCosts)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World) :
    ((inlineRuleL T e).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      (e.exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  cases e <;> simp only [inlineRuleL] <;> try exact Nat.le_refl _
  rename_i args m
  cases h : inlineCall T m args with
  | none => exact Nat.le_refl _
  | some e => exact inlineCall_steps oracle calleeSems T costModel calleeCosts hC m args e h hb env w

/-- Inlining keeps the denotation under a meaning of the callees that the table's bodies have. -/
theorem Exp.inlineL_denote (hT : InlTable.Means oracle T calleeSems) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) : (e.inlineL T).denote oracle calleeSems env w = e.denote oracle calleeSems env w :=
  bu_denote_of oracle (inlineRuleL T) (inlineRuleL_denote oracle calleeSems T hT) e env w

/-- Inlining keeps the obligations of a term when the table's bodies meet theirs. -/
theorem Exp.inlineL_safe (hT : InlTable.Means oracle T calleeSems) (hS : InlTable.Safe oracle T calleeSems) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) (hs : e.safe oracle calleeSems env w) :
    (e.inlineL T).safe oracle calleeSems env w :=
  bu_safe_of oracle (inlineRuleL T) (inlineRuleL_denote oracle calleeSems T hT) (inlineRuleL_safe oracle calleeSems T hS)
    e env w hs

/-- Inlining never adds steps under a cost environment that charges each function with a body its
body's static bound. -/
theorem Exp.inlineL_steps (hT : InlTable.Means oracle T calleeSems) (costModel : CostModel) (calleeCosts : CostEnv fnSigs) (hC : InlTable.Charged costModel T calleeCosts)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World) :
    ((e.inlineL T).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      (e.exec oracle calleeSems costModel calleeCosts hb env w).steps :=
  bu_stepsLe_of oracle costModel (inlineRuleL T) (inlineRuleL_denote oracle calleeSems T hT)
    (inlineRuleL_steps oracle calleeSems T costModel calleeCosts hC) e hb env w

end

/-! ## The table of a library -/

variable {importSigs : List FSig}

/-- The table `T₀` of the imports of library `L`, placed among all of `L`'s functions. An own
function has no body in it, because a module calls its own functions through the interfaces of
its parts, as it calls an import. -/
def _root_.Millipede.FLib.inlTable (T₀ : InlTable importSigs) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → InlTable fnSigs
  | _, .nil, _, m => T₀ m
  | _, .cons _ _ _ _ _, _, .here => Option.none
  | _, .cons L _ _ _ _, _, .there m => (L.inlTable T₀ m).map BodyAt.weaken

section
variable (oracle : Oracle) (calleeSems : FEnv importSigs) (T₀ : InlTable importSigs)

/-- The bodies of a library's table have their functions' meanings under the library's meaning,
when the imports' bodies have theirs under the imports' meaning. -/
theorem _root_.Millipede.FLib.inlTable_means (hT : InlTable.Means oracle T₀ calleeSems) {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) : InlTable.Means oracle (L.inlTable T₀) (L.sem oracle calleeSems) := by
  intro s m B h
  induction L with
  | nil => exact hT m B h
  | cons L n s' fnRen b ih =>
    cases m with
    | here => cases h
    | there m =>
      simp only [FLib.inlTable, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.sem, FEnv.get]
      rw [ih m B' h1]
      funext env w
      simp only [BodyAt.sem, BodyAt.weaken, FEnv.pull_weaken]

/-- The bodies of a library's table meet their obligations under the library's meaning, when the
imports' bodies meet theirs under the imports' meaning. -/
theorem _root_.Millipede.FLib.inlTable_safe (hS : InlTable.Safe oracle T₀ calleeSems) {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) : InlTable.Safe oracle (L.inlTable T₀) (L.sem oracle calleeSems) := by
  intro s m B h
  induction L with
  | nil => exact hS m B h
  | cons L n s' fnRen b ih =>
    cases m with
    | here => cases h
    | there m =>
      simp only [FLib.inlTable, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.sem, BodyAt.weaken, FEnv.pull_weaken]
      exact ih m B' h1

/-- A library's static costs charge each function with a body in its table at least that body's
static bound, when the imports' costs do so for the imports' bodies. -/
theorem _root_.Millipede.FLib.inlTable_charged (costModel : CostModel) (calleeCosts : CostEnv importSigs)
    (hC : InlTable.Charged costModel T₀ calleeCosts) {fnSigs : List FSig} (L : FLib importSigs fnSigs) :
    InlTable.Charged costModel (L.inlTable T₀) (L.cost costModel calleeCosts) := by
  intro s m B h
  induction L with
  | nil => exact hC m B h
  | cons L n s' fnRen b ih =>
    cases m with
    | here => cases h
    | there m =>
      simp only [FLib.inlTable, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.cost, CostEnv.get, BodyAt.weaken, CostEnv.pull_weaken]
      exact ih m B' h1

end

end Millipede.Opt

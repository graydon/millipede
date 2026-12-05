module

public import Millipede.Opt.Steps

@[expose] public section

/-!
# The Core passes keep the static step bound

The static step bound of a term, `Exp.cost`, charges each branch of a conditional the larger arm and
each call its callee's ceiling, so it bounds every run of the term. `Exp.CostLe costModel e' e` says
that the bound of `e'` is at most that of `e` under every cost environment and in every mode, and a
pass is `Pass.CostOk` when every result is `CostLe` its input. This file proves it of every
registered pass that a cost model admits, when a division costs at least another primitive, which
is what the library optimiser needs to show that no member's charge grows.

The bound depends on the variables of a term only through the mode that hands its value back, so
substitution keeps it, and it grows with the callees' charges (`CostEnv.Le`), as the steps of a
run do.

## Theorem map

`registry_costOk` and `Config.passesAt_costOk` are the headlines, with `Config.passesAt_stepsOk`
beside them for the steps. They rest on the rule lemmas `foldRule_costLe`, `dceRule_costLe`,
`strengthRule_costLe`, `inlineRuleWith_costLe` and `scRule_costLe`, lifted by `buO_cost_of` and
`Pass.iter_costOk`. The rules use `Exp.subst_cost`, `Exp.retail_cost`, `Exp.cost_up` and
`Exp.cost_le_copy`, the static forms of the step lemmas of Steps.lean. `Exp.cost_mono` and
`Exp.exec_steps_mono` say that the bound and the steps of a run do not grow when the callees'
charges do not.
-/

namespace Millipede.Opt

open Millipede

variable {fnSigs : List FSig}

/-! ## Modes -/

/-- The static bound of a term in mode `whole x` does not depend on `x`. -/
theorem _root_.Millipede.Exp.cost_whole (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (x y : Nat), e.cost costModel calleeCosts (.whole x) = e.cost costModel calleeCosts (.whole y) := by
  induction e
  all_goals intro x y
  all_goals simp only [Exp.cost, Hb.up, Hb.atomW, Hb.mkW]
  all_goals grind

/-- The static bound of a term does not depend on the mode's variable under one more binder. -/
theorem _root_.Millipede.Exp.cost_up (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) :
    e.cost costModel calleeCosts hb.up = e.cost costModel calleeCosts hb := by
  cases hb <;> simp only [Hb.up]
  exact e.cost_whole costModel calleeCosts _ _

/-- The static bound of a term in mode `whole x`, or in mode `split` when its tail constructors
allow it, is at most its bound in the mode that copies its value. -/
theorem _root_.Millipede.Exp.cost_le_copy (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) : ∀ (hb : Hb), (hb = .split → e.mkOk = true) →
      e.cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts .copy := by
  induction e
  all_goals intro hb hok
  case mk ps t c args =>
    simp only [Exp.cost]
    cases hb with
    | copy => exact Nat.le_refl _
    | whole x => simp [Hb.mkW]
    | split =>
      have := hok rfl
      cases ps with
      | nil => simp [Hb.mkW]
      | cons p ps =>
        simp only [Exp.mkOk, decide_eq_true_eq] at this
        simp only [Hb.mkW]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  case atom =>
    simp only [Exp.cost]
    cases hb <;> simp [Hb.atomW]
  all_goals simp only [Exp.mkOk, Bool.and_eq_true] at hok
  all_goals simp only [Exp.cost, Hb.up]
  all_goals (try cases hb) <;> simp_all <;> grind

/-! ## Substitution keeps the static bound -/

/-- A substituted term has the static bound of the original, in every mode. -/
theorem _root_.Millipede.Exp.subst_cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (e' : Exp fnSigs scopeTypes t),
      e.subst substMap = some e' → ∀ (hb : Hb), e'.cost costModel calleeCosts hb = e.cost costModel calleeCosts hb := by
  induction e
  all_goals intro scopeTypes substMap e' h hb
  all_goals simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  all_goals grind [Exp.cost, Place.subst_depth, Guard.subst_depth, RArgs.subst_cost, EArgs.subst_cost]

/-- Replacing the tail constructors keeps the static bound in mode `split`. -/
theorem _root_.Millipede.Exp.retail_cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {r m : Ty}
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : ∀ (h : t = .pair r (.tup [m])) {e' : Exp fnSigs varTypes (.pair r m)},
      e.retail h = some e' → e'.cost costModel calleeCosts .split = e.cost costModel calleeCosts .split := by
  induction e <;> intro h e' he <;> simp only [Exp.retail, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at he
  case mk c args =>
    split at he
    · cases he; subst h; rfl
    · cases he
  all_goals first
    | (cases he; done)
    | (obtain ⟨k', hk, rfl⟩ := he; subst h; simp only [Exp.cost, Hb.up_split, *]; done)
    | (rename_i ih₁ ih₂; obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
       simp only [Exp.cost, Hb.up_split, ih₁ _ ha, ih₂ _ hb]; done)

/-- A scope with its binder substituted by `Sub.under` has the static bound of the scope. -/
theorem subst_under_cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty} {s t : Ty}
    {h : Option (Atom varTypes s)} {k : Exp fnSigs (s :: varTypes) t} {k' : Exp fnSigs varTypes t}
    (hk : k.subst (Sub.under h) = some k') (hb : Hb) :
    k'.cost costModel calleeCosts hb = k.cost costModel calleeCosts hb.up := by
  rw [Exp.cost_up]; exact k.subst_cost costModel calleeCosts _ _ hk hb

/-! ## Monotonicity in the charges of the callees -/

/-- Every member's charge in `C'` is at most its charge in `C`, both its ceiling and its bound at
every argument. -/
def _root_.Millipede.CostEnv.Le {fnSigs : List FSig} (C' C : CostEnv fnSigs) : Prop :=
  ∀ {s : FSig} (m : FMem s fnSigs), (C'.get m).ceil ≤ (C.get m).ceil ∧
    ∀ args, (C'.get m).atArgs args ≤ (C.get m).atArgs args

theorem _root_.Millipede.CostEnv.Le.refl {fnSigs : List FSig} (C : CostEnv fnSigs) : C.Le C :=
  fun _ => ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem _root_.Millipede.CostEnv.Le.pull {fnSigs fnSigs' : List FSig} {C' C : CostEnv fnSigs'} (h : C'.Le C)
    (fnRen : FRen fnSigs fnSigs') : (C'.pull fnRen).Le (C.pull fnRen) := by
  intro s m; simp only [CostEnv.pull_get]; exact h _

theorem _root_.Millipede.CostEnv.Le.consts {s : FSig} {fnSigs : List FSig} {C' C : CostEnv fnSigs} {a b : Nat}
    (hab : a ≤ b) (h : C'.Le C) : (CostEnv.consts (s := s) a C').Le (CostEnv.consts b C) := by
  intro s m
  cases m with
  | here => exact ⟨hab, fun _ => hab⟩
  | there m => exact h m

/-- The static bound of a term does not grow when every callee's charge does not. -/
theorem _root_.Millipede.Exp.cost_mono (costModel : CostModel) {C' C : CostEnv fnSigs} (hC : C'.Le C)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb), e.cost costModel C' hb ≤ e.cost costModel C hb := by
  induction e
  all_goals intro hb
  case loop n _ _ _ _ _ ihc ihb ihk =>
    simp only [Exp.cost]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n
      (Nat.add_le_add (Nat.add_le_add_left (ihc _) _) (ihb _))) _) (ihk _)
  case call m _ => simp only [Exp.cost]; have := (hC m).1; omega
  case callRef m _ _ ih => simp only [Exp.cost]; have := (hC m).1; have := ih hb.up; omega
  all_goals simp only [Exp.cost]
  all_goals grind

/-- A run takes no more steps when every callee's charge does not grow. -/
theorem _root_.Millipede.Exp.exec_steps_mono (oracle : Oracle) (calleeSems : FEnv fnSigs) (costModel : CostModel)
    {C' C : CostEnv fnSigs} (hC : C'.Le C) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb) (env : Env varTypes) (w : World),
      (e.exec oracle calleeSems costModel C' hb env w).steps ≤ (e.exec oracle calleeSems costModel C hb env w).steps := by
  induction e
  all_goals intro hb env w
  case loop varTypes₀ ts₀ s₀ u₀ n cs init c b k ihc ihb ihk =>
    have hl := loopExec_steps_mono { costModel with iter := costModel.iter + s₀.words * costModel.word }
      (fun i st w => c.exec oracle calleeSems costModel C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => c.exec oracle calleeSems costModel C' .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => b.exec oracle calleeSems costModel C (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => b.exec oracle calleeSems costModel C' (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i a w => ⟨by simp only [Exp.exec_val], by simp only [Exp.exec_world], ihc _ _ _⟩)
      (fun i a w => ⟨by simp only [Exp.exec_val], by simp only [Exp.exec_world], ihb _ _ _⟩) n 0 (init.denote env, cs.get env) w
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [Exp.exec, h1, h2]
    exact Nat.add_le_add (Nat.add_le_add_left h3 _) (ihk _ _ _)
  case call m args =>
    simp only [Exp.exec]
    have := (hC m).1; have := (hC m).2 (args.denote env); omega
  case callRef m args _ ih =>
    simp only [Exp.exec]
    have := (hC m).1; have := (hC m).2 (args.denote env)
    have := ih hb.up (.cons (calleeSems.get m (args.denote env) w).1.1 (args.writeBack env (calleeSems.get m (args.denote env) w).1.2))
      (calleeSems.get m (args.denote env) w).2
    omega
  all_goals simp only [Exp.exec, Exp.exec_val, Exp.exec_world]
  all_goals (try split) <;> grind

/-! ## Rewrites that keep the static bound -/

/-- The static bound of `e'` is at most that of `e`, under every cost environment and in every
mode. -/
def _root_.Millipede.Exp.CostLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e' e : Exp fnSigs varTypes t) : Prop :=
  ∀ (calleeCosts : CostEnv fnSigs) (hb : Hb), e'.cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts hb

theorem _root_.Millipede.Exp.CostLe.refl (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    e.CostLe costModel e := fun _ _ => Nat.le_refl _

theorem _root_.Millipede.Exp.CostLe.trans {costModel : CostModel} {varTypes : List Ty} {t : Ty}
    {e'' e' e : Exp fnSigs varTypes t} (h₁ : e''.CostLe costModel e') (h₂ : e'.CostLe costModel e) : e''.CostLe costModel e :=
  fun C hb => Nat.le_trans (h₁ C hb) (h₂ C hb)

/-- A rule that never raises the static bound under the cost environment `calleeCosts`, applied
everywhere bottom-up outside the bodies of the callees `imports`, never raises it. -/
theorem buO_cost_of (costModel : CostModel) (calleeCosts : CostEnv fnSigs) (imports : List String)
    (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb),
      (f e).cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts hb)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb), (e.buO imports f).cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts hb := by
  induction e
  all_goals intro hb
  all_goals rw [Exp.buO]
  all_goals refine Nat.le_trans (hR _ hb) ?_
  case loop n _ _ _ _ _ ihc ihb ihk =>
    simp only [Exp.cost]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n
      (Nat.add_le_add (Nat.add_le_add_left (ihc _) _) (ihb _))) _) (ihk _)
  all_goals (try split)
  all_goals simp only [Exp.cost]
  all_goals grind

/-- A rule that keeps the static bound, applied everywhere bottom-up, keeps it. -/
theorem bu_cost_of (costModel : CostModel) (calleeCosts : CostEnv fnSigs)
    (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb),
      (f e).cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts hb)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb), (e.bu f).cost costModel calleeCosts hb ≤ e.cost costModel calleeCosts hb :=
  Exp.buO_nil f e ▸ buO_cost_of costModel calleeCosts [] f hR e

/-- The static bound of every result of the pass is at most that of its input. -/
def Pass.CostOk (costModel : CostModel) (P : Pass) : Prop :=
  ∀ {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t), (P.run e).CostLe costModel e

theorem Pass.bu_costOk {costModel : CostModel} {R : Pass} (h : R.CostOk costModel) : (Pass.bu R).CostOk costModel :=
  fun e C => bu_cost_of costModel C R.run (fun e => h e C) e

theorem Pass.buO_costOk {costModel : CostModel} {R : Pass} (h : R.CostOk costModel) (imports : List String) :
    (Pass.buO imports R).CostOk costModel :=
  fun e C => buO_cost_of costModel C imports R.run (fun e => h e C) e

theorem Pass.comp_costOk {costModel : CostModel} {P Q : Pass} (hP : P.CostOk costModel) (hQ : Q.CostOk costModel) :
    (P.comp Q).CostOk costModel := fun e => (hQ _).trans (hP e)

theorem Pass.iter_costOk {costModel : CostModel} {P : Pass} (hP : P.CostOk costModel) :
    ∀ n, (P.iter n).CostOk costModel
  | 0 => hP
  | n + 1 => Pass.comp_costOk hP (Pass.iter_costOk hP n)

/-! ## The rules -/

/-- `dce` never raises the static bound. -/
theorem dceRule_costLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    (dceRule e).CostLe costModel e := by
  intro calleeCosts hb
  cases e <;> simp only [dceRule] <;> try exact Nat.le_refl _
  rename_i e₁ e₂
  split
  · cases h : e₂.subst (Sub.under none) with
    | none => exact Nat.le_refl _
    | some k =>
      simp only [Option.getD_some, Exp.cost, subst_under_cost costModel calleeCosts h hb]
      omega
  · exact Nat.le_refl _

/-- `strength` never raises the static bound when a division costs at least another primitive. -/
theorem strengthRule_costLe (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) : (strengthRule e).CostLe costModel e := by
  intro calleeCosts hb
  cases e with
  | prim p args =>
    cases p <;> simp only [strengthRule, strengthPrim] <;> try exact Nat.le_refl _
    all_goals split <;> simp [Exp.cost, Prim.cost, hcostModel]
  | _ => exact Nat.le_refl _

/-- The arm `instOr v k d` has at most the static bound of `d` when `k` does. -/
theorem instOr_cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs) {varTypes : List Ty} {s t : Ty} (v : s.carrier)
    (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t) (hb : Hb)
    (hd : k.cost costModel calleeCosts hb.up ≤ d.cost costModel calleeCosts hb) :
    (instOr v k d).cost costModel calleeCosts hb ≤ d.cost costModel calleeCosts hb := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact Nat.le_refl _
  | some k' => rw [Option.getD_some, subst_under_cost costModel calleeCosts h hb]; exact hd

/-- `fold` never raises the static bound. -/
theorem foldRule_costLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    (foldRule e).CostLe costModel e := by
  intro calleeCosts hb
  unfold foldRule; split
  · rename_i b _ _; cases b <;> simp only [Exp.cost, Bool.false_eq_true, ↓reduceIte] <;> omega
  · split
    · exact instOr_cost costModel calleeCosts _ _ _ hb (by simp only [Exp.cost]; omega)
    · exact Nat.le_refl _
  · rename_i r _ _
    cases r <;> exact instOr_cost costModel calleeCosts _ _ _ hb (by simp only [Exp.cost]; omega)
  · split <;> exact instOr_cost costModel calleeCosts _ _ _ hb (by simp only [Exp.cost]; omega)
  · exact Nat.le_refl _

theorem foldPass_costOk (costModel : CostModel) : foldPass.CostOk costModel :=
  Pass.iter_costOk (Pass.bu_costOk (fun e => foldRule_costLe costModel e)) 2

theorem foldPassO_costOk (costModel : CostModel) (imports : List String) : (foldPassO imports).CostOk costModel :=
  Pass.iter_costOk (Pass.buO_costOk (fun e => foldRule_costLe costModel e) imports) 2

theorem dcePass_costOk (costModel : CostModel) : dcePass.CostOk costModel :=
  Pass.bu_costOk (fun e => dceRule_costLe costModel e)

theorem strengthPass_costOk (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) :
    strengthPass.CostOk costModel :=
  Pass.bu_costOk (fun e => strengthRule_costLe costModel hcostModel e)

/-- A borrow that replaces a call with one `&mut` argument has at most the call's static bound. -/
theorem refBody_costLe (costModel : CostModel) {varTypes ps os : List Ty} {r u : Ty}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {rb : RefBody fnSigs varTypes r}
    (h : refBody body args = some rb) (n : String) (req : Env ps → Prop) (k : Exp fnSigs (r :: varTypes) u) :
    (rb.borrow k).CostLe costModel (.callRefB n req body args k) := by
  intro calleeCosts hb
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, hom, b, hsb, b', hb', h⟩ := h
  split at h
  · cases h
    have g := args.oneMut?_good om hom
    obtain ⟨t, hos, p, substMap⟩ := om
    subst hos
    simp only [RefBody.borrow, Exp.cost, List.isEmpty_cons, Bool.not_false, Hb.of, ite_true]
    rw [Exp.retail_cost costModel calleeCosts b _ hb', Exp.subst_cost costModel calleeCosts body substMap b hsb .split]
    have hc : costModel.ref + p.depth * costModel.place ≤ costModel.call + args.cost costModel := by
      have h1 := Nat.mul_le_mul_right costModel.place (show p.depth ≤ args.depth from g.depth)
      have h2 := Nat.mul_le_mul_right costModel.ref g.refs
      simp only [RArgs.cost]; omega
    omega
  · cases h

/-- `inline` never raises the static bound when its fold never does. -/
theorem inlineRuleWith_costLe (costModel : CostModel) {fold : Pass} (hfold : fold.CostOk costModel)
    (nl : List String) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : (inlineRuleWith fold nl e).CostLe costModel e := by
  intro calleeCosts hb
  cases e <;> simp only [inlineRuleWith] <;> try exact Nat.le_refl _
  case callRefB n req body args k =>
    split; · exact Nat.le_refl _
    split
    · rename_i h; exact refBody_costLe costModel h n req k calleeCosts hb
    · exact Nat.le_refl _
  rename_i n args body
  split; · exact Nat.le_refl _
  cases h : body.subst (Sub.args args) with
  | none => exact Nat.le_refl _
  | some b =>
    simp only
    split
    · rename_i hc
      refine Nat.le_trans (hfold b calleeCosts hb) ?_
      rw [Exp.subst_cost costModel calleeCosts body _ _ h hb]
      have := body.cost_le_copy costModel calleeCosts hb (fun _ => by simp only [Bool.and_eq_true] at hc; exact hc.2)
      simp only [Exp.cost]
      omega
    · exact Nat.le_refl _

theorem inlinePass_costOk (costModel : CostModel) (nl : List String) : (inlinePass nl).CostOk costModel :=
  Pass.bu_costOk (fun e => inlineRuleWith_costLe costModel (foldPass_costOk costModel) nl e)

/-! ## `shortc` -/

section
variable {varTypes : List Ty}

/-- The hypotheses on the bound term `b` of a short circuit: its static bound in any mode is at
most its bound in the mode that copies its value, and a conditional and a literal cost at most a
`let`, a primitive and the bound of `b`. -/
def ScLowCost (calleeCosts : CostEnv fnSigs) (costModel : CostModel) {s : Ty} (b : Exp fnSigs varTypes s) : Prop :=
  (∀ hb, b.cost costModel calleeCosts hb ≤ b.cost costModel calleeCosts .copy) ∧
    costModel.ite + costModel.atom + costModel.word ≤ costModel.let_ + costModel.prim + b.cost costModel calleeCosts .copy

section
variable (calleeCosts : CostEnv fnSigs) (costModel : CostModel) {s : Ty} {b : Exp fnSigs varTypes s}
  (hl : ScLowCost calleeCosts costModel b) (h₁ : costModel.ite ≤ costModel.let_ + costModel.prim)
include hl h₁

theorem scPrim?_cost {ps : List Ty} {r : Ty} {p : Prim ps r} {args : Args (s :: varTypes) ps}
    {h : Exp fnSigs varTypes r} (hh : scPrim? b p args = some h) (hb : Hb) :
    h.cost costModel calleeCosts hb ≤ costModel.let_ + b.cost costModel calleeCosts .copy + p.cost costModel := by
  have hw := Nat.mul_le_mul_right costModel.word (atomW_bool_le hb)
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLowCost calleeCosts costModel b →
      (Exp.ite ab.1 (.atom (.lit true)) ab.2).cost costModel calleeCosts hb ≤
        costModel.let_ + b.cost costModel calleeCosts .copy + Prim.or.cost costModel) ?_
    intro b a a' ha hl
    have := hl.1 hb
    have := hl.2
    simp only [Exp.cost, Prim.cost]
    omega
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLowCost calleeCosts costModel b →
      (Exp.ite ab.1 ab.2 (.atom (.lit false))).cost costModel calleeCosts hb ≤
        costModel.let_ + b.cost costModel calleeCosts .copy + Prim.and.cost costModel) ?_
    intro b a a' ha hl
    have := hl.1 hb
    have := hl.2
    simp only [Exp.cost, Prim.cost]
    omega
  · cases hh

theorem scBody_cost {t : Ty} {e₂ : Exp fnSigs (s :: varTypes) t} {e' : Exp fnSigs varTypes t}
    (he : scBody b e₂ = some e') (hb : Hb) :
    e'.cost costModel calleeCosts hb ≤ (Exp.let_ b e₂).cost costModel calleeCosts hb := by
  unfold scBody at he
  split at he
  · have := scPrim?_cost calleeCosts costModel hl h₁ he hb
    simp only [Exp.cost]
    omega
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    have := scPrim?_cost calleeCosts costModel hl h₁ hh .copy
    simp only [Exp.cost, Exp.subst_cost costModel calleeCosts _ _ _ hk, Exp.cost_up]
    omega
  · split at he
    · rename_i c' k' hc' hk
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.cost, Exp.subst_cost costModel calleeCosts _ _ _ hk, Exp.cost_up,
          subst_under_cost costModel calleeCosts hx]
        omega
    · cases he
  · split at he
    · split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.cost, Exp.cost_up, subst_under_cost costModel calleeCosts hx]
        omega
    · cases he
  · cases he

end

/-- The static bound of a term that `Exp.scOp` admits is at least a primitive's or a
conditional's and an atom's. -/
theorem scOp_cost (calleeCosts : CostEnv fnSigs) (costModel : CostModel) (hd : costModel.prim ≤ costModel.div) {t : Ty} (e : Exp fnSigs varTypes t)
    (h : e.scOp = true) : min costModel.prim (costModel.ite + costModel.atom) ≤ e.cost costModel calleeCosts .copy := by
  induction e <;> simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h
  case prim p args => simp only [Exp.cost]; cases p <;> simp [Prim.cost] <;> omega
  case let_ e₁ e₂ ih₁ ih₂ => have := ih₂ h.2; simp only [Exp.cost, Hb.up]; omega
  case ite c e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.cost]
    rcases h.1 with h₁ | h₁
    · cases e₁ <;> simp_all [Exp.isAtom, Exp.cost] <;> omega
    · have := ih₁ h₁; omega

/-- `shortc` never raises the static bound under a cost model that `scCostOk` admits. -/
theorem scRule_costLe (costModel : CostModel) (hcostModel : scCostOk costModel = true) {t : Ty} (e : Exp fnSigs varTypes t) :
    (scRule e).CostLe costModel e := by
  simp only [scCostOk, Bool.and_eq_true, decide_eq_true_eq] at hcostModel
  obtain ⟨⟨⟨hd, h₁⟩, _⟩, _⟩ := hcostModel
  intro calleeCosts hb
  unfold scRule; split
  · rename_i e₁ e₂
    split
    · rename_i ho
      cases h : scBody e₁ e₂ with
      | none => exact Nat.le_refl _
      | some e' =>
        refine scBody_cost calleeCosts costModel ⟨fun hb => ?_, ?_⟩ h₁ h hb
        · exact e₁.cost_le_copy costModel calleeCosts hb (fun _ => scOp_mkOk e₁ ho)
        · have := scOp_cost calleeCosts costModel hd e₁ ho
          omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem scPass_costOk (costModel : CostModel) (hcostModel : scCostOk costModel = true) : scPass.CostOk costModel :=
  Pass.iter_costOk (Pass.bu_costOk (fun e => scRule_costLe costModel hcostModel e)) 1

end

/-! ## The registered passes -/

/-- Every registered pass that a cost model admits never raises a static bound, when a division
costs at least another primitive. Each is its node rule applied by `Exp.bu` or `Exp.buO`, so its
law is the node rule's. -/
theorem registry_costOk (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) :
    ∀ (nl imports : List String), ∀ P ∈ registry nl imports, P.costOk costModel = true → P.CostOk costModel := by
  intro nl imports P hP hc
  cases imports with
  | nil =>
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact inlinePass_costOk costModel nl
    · exact foldPass_costOk costModel
    · exact dcePass_costOk costModel
    · exact strengthPass_costOk costModel hcostModel
    · exact scPass_costOk costModel hc
  | cons i is =>
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact Pass.buO_costOk (fun e => inlineRuleWith_costLe costModel (foldPassO_costOk costModel _) nl e) _
    · exact foldPassO_costOk costModel _
    · exact Pass.buO_costOk (fun e => dceRule_costLe costModel e) _
    · exact Pass.buO_costOk (fun e => strengthRule_costLe costModel hcostModel e) _
    · exact Pass.iter_costOk (Pass.buO_costOk (fun e => scRule_costLe costModel hc e) _) 1

/-- Every pass that a configuration runs under a cost model never raises a static bound, when a
division costs at least another primitive. -/
theorem Config.passesAt_costOk (o : Config) (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div)
    (imports : List String) : ∀ P ∈ o.passesAt costModel imports, P.CostOk costModel := by
  intro P hP
  obtain ⟨hP, hc⟩ := List.mem_filter.mp hP
  exact registry_costOk costModel hcostModel o.noInline imports P (List.mem_filter.mp hP).1 hc

/-- Every pass that a configuration runs under a cost model never adds steps, when a division
costs at least another primitive. -/
theorem Config.passesAt_stepsOk (o : Config) (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div)
    (imports : List String) : ∀ P ∈ o.passesAt costModel imports, P.StepsOk costModel := by
  intro P hP
  obtain ⟨hP, hc⟩ := List.mem_filter.mp hP
  exact (registry_pathOk costModel hcostModel o.noInline imports P (List.mem_filter.mp hP).1 hc).1

end Millipede.Opt

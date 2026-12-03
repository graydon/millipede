module

public import Millipede.Opt.Imports

@[expose] public section

/-!
# Call sites that refine a table

A program's call sites refine a table `R` when every call site, in the program and, in turn, in
the bodies it calls, whose name `R` defines carries `R`'s function of that name with a body that
keeps its meaning (`BodyLe`): the same value and world, safe wherever `R`'s body is, and at most
its steps. A program that calls each function of `R` with that function's body refines `R`, and
every Core pass keeps this, because a pass rewrites a callee body at its call site into one with
the same laws and moves call sites only out of a body it inlines. So the functions that the
optimised program calls keep the meaning of the source program's functions of the same names.

## Theorem map

`Config.optimize_sitesLe` is the headline: the optimiser keeps a program's call sites refining
`R`. It rests on `registry_sitesOk`, one case per pass, which comes from `Pass.buO_sitesOk` for a
rule applied bottom-up, `Exp.sitesLe_of_keeps` for a rule that moves no call site and
`inlineNode_sitesOk` for `inline`; `Exp.sitesLe_iff_calls` reads the property off the call sites.
`Exp.sitesLe_of_coh` starts it from coherence.
-/

namespace Millipede.Opt

open Millipede

/-- The body `b` keeps the meaning of the body `b0`: it gives `b0`'s value and world, is safe
wherever `b0` is and takes at most `b0`'s steps under `costModel`. This is proof-only evidence. -/
structure BodyLe (costModel : CostModel) {ps : List Ty} {r : Ty} (b0 b : Exp [] ps r) : Prop where
  /-- `b` gives `b0`'s value and world -/
  denote : ∀ oracle env w, b.denote oracle .nil env w = b0.denote oracle .nil env w
  /-- `b` is safe wherever `b0` is -/
  safe : ∀ oracle env w, b0.safe oracle .nil env w → b.safe oracle .nil env w
  /-- `b` takes at most `b0`'s steps -/
  steps : b.StepsLe costModel b0

theorem BodyLe.refl (costModel : CostModel) {ps : List Ty} {r : Ty} (b : Exp [] ps r) :
    BodyLe costModel b b :=
  ⟨fun _ _ _ => rfl, fun _ _ _ h => h, Exp.StepsLe.refl _ _⟩

theorem BodyLe.trans {costModel : CostModel} {ps : List Ty} {r : Ty} {b₀ b₁ b₂ : Exp [] ps r}
    (h₁ : BodyLe costModel b₀ b₁) (h₂ : BodyLe costModel b₁ b₂) : BodyLe costModel b₀ b₂ :=
  ⟨fun o e w => (h₂.denote o e w).trans (h₁.denote o e w), fun o e w h => h₂.safe o e w (h₁.safe o e w h),
    h₂.steps.trans h₁.steps⟩

/-- A pass that never adds steps rewrites a body into one that keeps its meaning. -/
theorem BodyLe.of_pass {costModel : CostModel} {P : Pass} (hP : P.StepsOk costModel) {ps : List Ty}
    {r : Ty} (b : Exp [] ps r) : BodyLe costModel b (P.run b) :=
  ⟨fun o e w => P.denote o b e w, fun o e w h => P.safe o b e w h, hP b⟩

/-- The call site `f` refines table `R`: when `R` defines `f`'s name, `R`'s function has `f`'s
name, parameters and result, and `f`'s body keeps the meaning of `R`'s body. -/
def _root_.Millipede.FnDef.SiteLe (costModel : CostModel) (R : FnTable) (f : FnDef) : Prop :=
  ∀ g, R.get? f.name = some g →
    ∃ b0 : Exp [] f.params f.ret, g = ⟨f.name, f.params, f.ret, b0⟩ ∧ BodyLe costModel b0 f.body

/-- Every call site of the term, and in turn of the bodies it calls, refines table `R`
(`FnDef.SiteLe`). -/
def _root_.Millipede.Exp.SitesLe (costModel : CostModel) (R : FnTable) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.SitesLe costModel R ∧ e₂.SitesLe costModel R
  | _, _, .ite _ e₁ e₂ => e₁.SitesLe costModel R ∧ e₂.SitesLe costModel R
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    FnDef.SiteLe costModel R ⟨name, ps, r, body⟩ ∧ body.SitesLe costModel R
  | _, _, .match_ _ eE eO => eE.SitesLe costModel R ∧ eO.SitesLe costModel R
  | _, _, .extMut _ _ k => k.SitesLe costModel R
  | _, _, .assign _ _ k => k.SitesLe costModel R
  | _, _, .case _ _ eP eQ => eP.SitesLe costModel R ∧ eQ.SitesLe costModel R
  | _, _, .put _ _ _ k => k.SitesLe costModel R
  | _, _, .take (dflt := _) _ _ k => k.SitesLe costModel R
  | _, _, .borrowShr _ body k => body.SitesLe costModel R ∧ k.SitesLe costModel R
  | _, _, .borrowMut _ body k => body.SitesLe costModel R ∧ k.SitesLe costModel R
  | _, _, .borrowMut2 _ body k => body.SitesLe costModel R ∧ k.SitesLe costModel R
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name _ body _ k =>
    (FnDef.SiteLe costModel R ⟨name, ps, .pair r (.tup os), body⟩ ∧ body.SitesLe costModel R) ∧
      k.SitesLe costModel R
  | _, _, .call m _ => nomatch m
  | _, _, .callRef m _ _ => nomatch m
  | _, _, .loop _ _ _ c body k => c.SitesLe costModel R ∧ body.SitesLe costModel R ∧ k.SitesLe costModel R
  | _, _, _ => True

variable {costModel : CostModel} {R : FnTable}

/-- A term's call sites refine `R` exactly when each of its call sites does and so do the call
sites of its body. -/
theorem _root_.Millipede.Exp.sitesLe_iff_calls {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.SitesLe costModel R ↔ ∀ f ∈ e.calls, f.SiteLe costModel R ∧ f.body.SitesLe costModel R := by
  induction e
  fmem_nil
  case callB => simp only [Exp.SitesLe, Exp.calls, List.mem_singleton, forall_eq]
  case callRefB ihk =>
    simp only [Exp.SitesLe, Exp.calls, List.mem_cons, or_imp, forall_and, forall_eq, ihk]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  all_goals simp only [Exp.SitesLe, Exp.calls, List.mem_append, List.not_mem_nil, or_imp, forall_and,
    List.append_assoc, *]
  all_goals try simp
  all_goals grind

/-- A rule that makes no call site keeps a term's call sites refining `R`. -/
theorem _root_.Millipede.Exp.sitesLe_of_keeps {Rl : TermMap} (hR : KeepsCalls Rl) {varTypes : List Ty}
    {t : Ty} (e : Exp [] varTypes t) (h : e.SitesLe costModel R) : (Rl e).SitesLe costModel R := by
  rw [Exp.sitesLe_iff_calls] at h ⊢
  exact fun f hf => h f (hR e f hf)

/-- A term that calls each function of a coherent table `R` with that function's body refines
`R`, each body refining itself. -/
theorem _root_.Millipede.Exp.sitesLe_of_coh (hT : R.Coh) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.Coh R → e.SitesLe costModel R := by
  induction e
  fmem_nil
  all_goals intro h
  case callB ih =>
    simp only [Exp.Coh, Exp.SitesLe, FnDef.SiteLe] at h ⊢
    split at h
    · rename_i g hg
      subst h
      exact ⟨fun g' hg' => ⟨_, by rw [hg] at hg'; cases hg'; rfl, BodyLe.refl _ _⟩, ih (hT _ _ hg)⟩
    · rename_i hg
      exact ⟨fun g' hg' => by simp_all, ih h⟩
  case callRefB ihb ihk =>
    simp only [Exp.Coh, Exp.SitesLe, FnDef.SiteLe] at h ⊢
    refine ⟨?_, ihk h.2⟩
    obtain ⟨h, -⟩ := h
    split at h
    · rename_i g hg
      subst h
      exact ⟨fun g' hg' => ⟨_, by rw [hg] at hg'; cases hg'; rfl, BodyLe.refl _ _⟩, ihb (hT _ _ hg)⟩
    · rename_i hg
      exact ⟨fun g' hg' => by simp_all, ihb h⟩
  all_goals simp only [Exp.Coh, Exp.SitesLe] at h ⊢
  all_goals grind

/-- The pass keeps every term's call sites refining `R`. -/
def Pass.SitesOk (costModel : CostModel) (R : FnTable) (P : Pass) : Prop :=
  ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.SitesLe costModel R → (P.run e).SitesLe costModel R

theorem Pass.comp_sitesOk {P Q : Pass} (hP : P.SitesOk costModel R) (hQ : Q.SitesOk costModel R) :
    (P.comp Q).SitesOk costModel R :=
  fun e h => hQ _ (hP e h)

theorem Pass.iter_sitesOk {P : Pass} (hP : P.SitesOk costModel R) : ∀ n, (P.iter n).SitesOk costModel R
  | 0 => hP
  | n + 1 => Pass.comp_sitesOk hP (Pass.iter_sitesOk hP n)

/-- A rule that keeps call sites refining `R` at one node and never adds steps keeps them refining
`R` when applied by `Exp.buO`: a callee body that the rule rewrites keeps its meaning, and the
meaning is transitive. -/
theorem Pass.buO_sitesOk {Rp : Pass} (hR : Rp.SitesOk costModel R) (hs : Rp.StepsOk costModel)
    (imports : List String) : (Pass.buO imports Rp).SitesOk costModel R := by
  intro varTypes t e
  show e.SitesLe costModel R → (e.buO imports Rp.run).SitesLe costModel R
  induction e
  fmem_nil
  all_goals intro h
  all_goals rw [Exp.buO]
  all_goals apply hR
  case callB n body args ih =>
    by_cases hc : imports.contains n = true
    · simpa only [hc, ↓reduceIte] using h
    · simp only [Exp.SitesLe, FnDef.SiteLe, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine ⟨fun g hg => ?_, ih h.2⟩
      obtain ⟨b0, rfl, hb⟩ := h.1 g hg
      exact ⟨b0, rfl, hb.trans (BodyLe.of_pass (Pass.buO_stepsOk hs imports) body)⟩
  case callRefB n req body args k ihb ihk =>
    by_cases hc : imports.contains n = true
    · simp only [Exp.SitesLe, hc, ↓reduceIte] at h ⊢
      exact ⟨h.1, ihk h.2⟩
    · simp only [Exp.SitesLe, FnDef.SiteLe, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine ⟨⟨fun g hg => ?_, ihb h.1.2⟩, ihk h.2⟩
      obtain ⟨b0, rfl, hb⟩ := h.1.1 g hg
      exact ⟨b0, rfl, hb.trans (BodyLe.of_pass (Pass.buO_stepsOk hs imports) body)⟩
  all_goals simp only [Exp.SitesLe] at h ⊢
  all_goals grind

theorem Pass.bu_sitesOk {Rp : Pass} (hR : Rp.SitesOk costModel R) (hs : Rp.StepsOk costModel) :
    (Pass.bu Rp).SitesOk costModel R :=
  fun e h => by
    have := Pass.buO_sitesOk hR hs [] e h
    simp only [Pass.buO, Exp.buO_nil] at this
    exact this

/-- `inline` keeps call sites refining `R` when its fold does: an inlined body has the call sites
of the callee body at the inlined site, which refine `R`. -/
theorem inlineNode_sitesOk {fold : Pass} (hfold : fold.SitesOk costModel R) (nl : List String) :
    (inlineNode fold nl).SitesOk costModel R := by
  intro varTypes t e h
  have hs := (Exp.sitesLe_iff_calls e).1 h
  cases e <;> try exact h
  fmem_nil
  case callB ps n args body =>
    have hb : body.SitesLe costModel R := (hs ⟨n, ps, t, body⟩ (by simp [Exp.calls])).2
    show (inlineRuleWith fold nl (.callB n body args)).SitesLe costModel R
    simp only [inlineRuleWith]
    split; · exact h
    split
    · rename_i b hsub
      split
      · refine hfold _ ((Exp.sitesLe_iff_calls b).2 fun f hf => ?_)
        rw [Exp.calls_subst _ _ hsub] at hf
        exact (Exp.sitesLe_iff_calls body).1 hb f hf
      · exact h
    · exact h
  case callRefB ps os r n req body args k =>
    have hb : body.SitesLe costModel R := (hs ⟨n, ps, .pair r (.tup os), body⟩ (by simp [Exp.calls])).2
    show (inlineRuleWith fold nl (.callRefB n req body args k)).SitesLe costModel R
    simp only [inlineRuleWith]
    split; · exact h
    split
    · rename_i rb hrb
      refine (Exp.sitesLe_iff_calls _).2 fun f hf => ?_
      rw [RefBody.borrow_calls, refBody_calls hrb, List.mem_append] at hf
      rcases hf with hf | hf
      · exact (Exp.sitesLe_iff_calls body).1 hb f hf
      · exact hs f (by simp [Exp.calls, hf])
    · exact h

/-- Every pass of the registry that `costModel` admits keeps call sites refining `R`, when a
division costs at least another primitive. -/
theorem registry_sitesOk (hcostModel : costModel.prim ≤ costModel.div) (nl imports : List String) :
    ∀ P ∈ registry nl imports, P.costOk costModel = true → P.SitesOk costModel R := by
  intro P hP hc
  -- the node rules other than `inline` move no call site
  have hfoldN : foldNode.SitesOk costModel R := fun e h => Exp.sitesLe_of_keeps foldRule_keeps e h
  have hdceN : dceNode.SitesOk costModel R := fun e h => Exp.sitesLe_of_keeps dceRule_keeps e h
  have hstrN : strengthNode.SitesOk costModel R := fun e h => Exp.sitesLe_of_keeps strengthRule_keeps e h
  have hscN : scNode.SitesOk costModel R := fun e h => Exp.sitesLe_of_keeps scRule_keeps e h
  cases imports with
  | nil =>
    have hfold : foldPass.SitesOk costModel R :=
      Pass.iter_sitesOk (Pass.bu_sitesOk hfoldN (Rp := foldNode) (fun e => foldRule_stepsLe costModel e)) 2
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> intro _ _
    · exact Pass.bu_sitesOk (inlineNode_sitesOk hfold nl)
        (fun e => inlineRuleWith_stepsLe costModel (foldPass_stepsOk costModel) nl e)
    · exact hfold
    · exact Pass.bu_sitesOk hdceN (Rp := dceNode) (fun e => dceRule_stepsLe costModel e)
    · exact Pass.bu_sitesOk hstrN (Rp := strengthNode) (fun e => strengthRule_stepsLe costModel hcostModel e)
    · exact Pass.iter_sitesOk (Pass.bu_sitesOk hscN (Rp := scNode) (fun e => scRule_stepsLe costModel hc e)) 1
  | cons i is =>
    have hfold : (foldPassO (i :: is)).SitesOk costModel R :=
      Pass.iter_sitesOk (Pass.buO_sitesOk hfoldN (Rp := foldNode) (fun e => foldRule_stepsLe costModel e) _) 2
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> intro _ _
    · exact Pass.buO_sitesOk (inlineNode_sitesOk hfold nl)
        (fun e => inlineRuleWith_stepsLe costModel (foldPassO_stepsOk costModel _) nl e) _
    · exact hfold
    · exact Pass.buO_sitesOk hdceN (Rp := dceNode) (fun e => dceRule_stepsLe costModel e) _
    · exact Pass.buO_sitesOk hstrN (Rp := strengthNode) (fun e => strengthRule_stepsLe costModel hcostModel e) _
    · exact Pass.iter_sitesOk (Pass.buO_sitesOk hscN (Rp := scNode) (fun e => scRule_stepsLe costModel hc e) _) 1

/-- The program's `init` and `step` have call sites that refine `R` (`Exp.SitesLe`). -/
def _root_.Millipede.Program.SitesLe (costModel : CostModel) (R : FnTable) (p : Program) : Prop :=
  p.init.SitesLe costModel R ∧ p.step.SitesLe costModel R

theorem rounds_sitesLe (frameModel : FrameModel) (Ps : List Pass) (hPs : ∀ P ∈ Ps, P.SitesOk costModel R) :
    ∀ (n : Nat) (p : Program), p.SitesLe costModel R → (rounds costModel frameModel Ps n p).SitesLe costModel R := by
  -- each pass, applied or not under the resource guard, keeps both bodies refining `R`
  have happly : ∀ P ∈ Ps, ∀ p : Program, p.SitesLe costModel R →
      (P.apply costModel frameModel p).SitesLe costModel R := fun P hP p h => by
    unfold Pass.apply; split
    · exact ⟨hPs P hP _ h.1, hPs P hP _ h.2⟩
    · exact h
  have hall : ∀ Qs : List Pass, (∀ P ∈ Qs, P ∈ Ps) → ∀ p : Program, p.SitesLe costModel R →
      (applyAll costModel frameModel Qs p).SitesLe costModel R := by
    intro Qs
    induction Qs with
    | nil => exact fun _ _ h => h
    | cons Q Qs ih => exact fun hQ p h => ih (fun P hP => hQ P (.tail _ hP)) _ (happly Q (hQ Q (.head _)) p h)
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun p h => ih _ (hall Ps (fun _ h => h) p h)

/-- The optimiser keeps a program's call sites refining `R`, when a division costs at least another
primitive. -/
theorem Config.optimize_sitesLe (o : Config) (frameModel : FrameModel) (hcostModel : costModel.prim ≤ costModel.div)
    {p : Program} {imports : List String} (h : p.SitesLe costModel R) :
    (o.optimize costModel frameModel p imports).SitesLe costModel R := by
  unfold Config.optimize; split
  · exact h
  · refine rounds_sitesLe frameModel _ (fun P hP => ?_) _ p h
    obtain ⟨hP, hc⟩ := List.mem_filter.mp hP
    exact registry_sitesOk hcostModel o.noInline imports P (List.mem_filter.mp hP).1 hc

end Millipede.Opt

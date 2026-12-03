module

public import Millipede.Opt.TabOpt
public import Millipede.Opt.Steps

@[expose] public section

/-!
# Imported callees under the optimiser

A module that imports a function calls it with the body that the exporting module was compiled
from, and `Program.Coh T` says that every call site of a function of the table `T` carries that
function. The optimiser given the names of `T` as its `imports` leaves the bodies at those call
sites as they are, so a program coherent with `T` stays coherent with `T` after it.

## Theorem map

`Config.optimize_coh` is the headline. It rests on `Exp.coh_iff_calls`, which reads coherence off
the call sites of a term, so that a rule that makes no call site keeps it (`Exp.coh_of_keeps`), on
`Exp.coh_buO`, which lifts a rule that keeps it at one node to `Exp.buO`, and on
`inlineNode_cohOk` for `inline`, which may put a callee's body in place of its call.

`Config.optimizeT_fnRefines` says that each function of the table optimiser's final table has a
body that refines the source function's body. It rests on `Config.optimizeT_table_map`, which finds
the final table as the source table with each body run through enabled passes in order, carried
through each state transition by `OptSt.TabFrom`, and on `Pass.runs_denote`, `Pass.runs_safe` and
`Pass.runs_stepsLe` for such a run of passes.
-/

namespace Millipede.Opt

open Millipede

/-! ## Coherence read off the call sites -/

/-- A call site is coherent with table `T`: it carries the table's function of its name, or its
name is not in the table and its body is coherent. -/
def _root_.Millipede.FnDef.SiteCoh (T : FnTable) (f : FnDef) : Prop :=
  match T.get? f.name with
  | some g => g = f
  | none => f.body.Coh T

/-- A term is coherent with `T` exactly when each of its call sites is. -/
theorem _root_.Millipede.Exp.coh_iff_calls (T : FnTable) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.Coh T ↔ ∀ f ∈ e.calls, f.SiteCoh T := by
  induction e
  fmem_nil
  case callB => simp only [Exp.Coh, Exp.calls, List.mem_singleton, forall_eq]; exact Iff.rfl
  case callRefB ihk =>
    simp only [Exp.Coh, Exp.calls, List.mem_cons, or_imp, forall_and, forall_eq, ihk]; exact Iff.rfl
  all_goals simp only [Exp.Coh, Exp.calls, List.mem_append, List.not_mem_nil, or_imp, forall_and,
    List.append_assoc, *]
  all_goals simp

/-- A rule that makes no call site keeps a term coherent. -/
theorem _root_.Millipede.Exp.coh_of_keeps {T : FnTable} {R : TermMap} (hR : KeepsCalls R) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) (h : e.Coh T) : (R e).Coh T := by
  rw [Exp.coh_iff_calls] at h ⊢
  exact fun f hf => h f (hR e f hf)

/-- A term in which no call site names a function of `T` is coherent with `T`. -/
theorem _root_.Millipede.Exp.coh_of_none {T : FnTable} (hT : ∀ n, T.get? n = none) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.Coh T := by
  induction e
  fmem_nil
  all_goals simp_all [Exp.Coh]

/-- The pass keeps every term coherent with `T`. -/
def Pass.CohOk (T : FnTable) (P : Pass) : Prop :=
  ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T → (P.run e).Coh T

theorem Pass.comp_cohOk {T : FnTable} {P Q : Pass} (hP : P.CohOk T) (hQ : Q.CohOk T) : (P.comp Q).CohOk T :=
  fun e h => hQ _ (hP e h)

theorem Pass.iter_cohOk {T : FnTable} {P : Pass} (hP : P.CohOk T) : ∀ n, (P.iter n).CohOk T
  | 0 => hP
  | n + 1 => Pass.comp_cohOk hP (Pass.iter_cohOk hP n)

/-- A rule that keeps terms coherent with `T` at one node keeps them coherent when applied by
`Exp.buO` with every name of `T` among the imports. A call of an import keeps its body, and a call
of another name has a body that is not the table's, which the rule rewrites coherently. -/
theorem _root_.Millipede.Exp.coh_buO {T : FnTable} {imports : List String}
    (hT : ∀ n f, T.get? n = some f → imports.contains n = true) {R : Pass} (hR : R.CohOk T) :
    (Pass.buO imports R).CohOk T := by
  intro varTypes t e
  show e.Coh T → (e.buO imports R.run).Coh T
  induction e
  fmem_nil
  all_goals intro h
  all_goals rw [Exp.buO]
  all_goals apply hR
  case callB n body args ih =>
    by_cases hc : imports.contains n = true
    · simpa only [hc, ↓reduceIte] using h
    · have hn : T.get? n = none := by
        cases hg : T.get? n with
        | none => rfl
        | some f => exact absurd (hT n f hg) hc
      simp only [Exp.Coh, hn, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
  case callRefB n req body args k ihb ihk =>
    by_cases hc : imports.contains n = true
    · simp only [Exp.Coh, hc, ↓reduceIte] at h ⊢
      exact ⟨h.1, ihk h.2⟩
    · have hn : T.get? n = none := by
        cases hg : T.get? n with
        | none => rfl
        | some f => exact absurd (hT n f hg) hc
      simp only [Exp.Coh, hn, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨ihb h.1, ihk h.2⟩
  all_goals simp only [Exp.Coh] at h ⊢
  all_goals grind

/-! ## The passes keep coherence -/

theorem dceRule_keeps : KeepsCalls dceRule := by
  intro varTypes t e f hf
  cases e <;> try exact hf
  fmem_nil
  rename_i e₁ e₂
  simp only [dceRule] at hf
  split at hf
  · cases h : e₂.subst (Sub.under none) with
    | none => simp_all
    | some k => simp only [h, Option.getD_some, Exp.calls_subst _ _ h] at hf; simp [Exp.calls, hf]
  · exact hf

/-- The body at a call site coherent with a coherent table `T` is coherent. -/
theorem _root_.Millipede.FnDef.SiteCoh.body {T : FnTable} (hT : T.Coh) {f : FnDef} (h : f.SiteCoh T) :
    f.body.Coh T := by
  unfold FnDef.SiteCoh at h
  split at h
  · rename_i g hg; subst h; exact hT _ _ hg
  · exact h

/-- `inline` keeps terms coherent with a coherent table `T` when its fold does: an inlined body is
a coherent callee body with its arguments substituted, which moves no call site. -/
theorem inlineNode_cohOk {T : FnTable} (hT : T.Coh) {fold : Pass} (hfold : fold.CohOk T) (nl : List String) :
    (inlineNode fold nl).CohOk T := by
  intro varTypes t e h
  have hs := (Exp.coh_iff_calls T e).1 h
  cases e <;> try exact h
  fmem_nil
  case callB ps n args body =>
    have hb : body.Coh T := FnDef.SiteCoh.body (f := ⟨n, ps, t, body⟩) hT (hs _ (by simp [Exp.calls]))
    show (inlineRuleWith fold nl (.callB n body args)).Coh T
    simp only [inlineRuleWith]
    split; · exact h
    split
    · rename_i b hsub
      split
      · refine hfold _ ((Exp.coh_iff_calls T b).2 fun f hf => ?_)
        rw [Exp.calls_subst _ _ hsub] at hf
        exact (Exp.coh_iff_calls T body).1 hb f hf
      · exact h
    · exact h
  case callRefB ps os r n req body args k =>
    have hb : body.Coh T :=
      FnDef.SiteCoh.body (f := ⟨n, ps, .pair r (.tup os), body⟩) hT (hs _ (by simp [Exp.calls]))
    show (inlineRuleWith fold nl (.callRefB n req body args k)).Coh T
    simp only [inlineRuleWith]
    split; · exact h
    split
    · rename_i rb hrb
      refine (Exp.coh_iff_calls T _).2 fun f hf => ?_
      rw [RefBody.borrow_calls, refBody_calls hrb, List.mem_append] at hf
      rcases hf with hf | hf
      · exact (Exp.coh_iff_calls T body).1 hb f hf
      · exact hs f (by simp [Exp.calls, hf])
    · exact h

/-- Every pass of the registry with imports `imports` keeps terms coherent with a coherent table
`T` whose names are all imports. -/
theorem registryO_cohOk {T : FnTable} (hT : T.Coh) {imports : List String}
    (hI : ∀ n f, T.get? n = some f → imports.contains n = true) (nl : List String) :
    ∀ P ∈ registry nl imports, P.CohOk T := by
  intro P hP
  cases imports with
  | nil => exact fun e _ => Exp.coh_of_none (fun n => by
      cases hg : T.get? n with
      | none => rfl
      | some f => simpa using hI n f hg) _
  | cons i is =>
    have hfold : (foldPassO (i :: is)).CohOk T :=
      Pass.iter_cohOk (Exp.coh_buO hI (fun e => Exp.coh_of_keeps foldRule_keeps e)) 2
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl <;> intro _ _
    · exact Exp.coh_buO hI (inlineNode_cohOk hT hfold nl)
    · exact hfold
    · exact Exp.coh_buO hI (fun e => Exp.coh_of_keeps dceRule_keeps e)
    · exact Exp.coh_buO hI (fun e => Exp.coh_of_keeps strengthRule_keeps e)
    · exact Pass.iter_cohOk (Exp.coh_buO hI (fun e => Exp.coh_of_keeps scRule_keeps e)) 1

/-! ## The optimiser keeps coherence -/

theorem Pass.apply_coh {T : FnTable} {P : Pass} (hP : P.CohOk T) (costModel : CostModel)
    (frameModel : FrameModel) {p : Program} (h : p.Coh T) : (P.apply costModel frameModel p).Coh T := by
  unfold Pass.apply; split
  · exact ⟨h.1, hP _ h.2.1, hP _ h.2.2⟩
  · exact h

theorem applyAll_coh {T : FnTable} (costModel : CostModel) (frameModel : FrameModel) :
    ∀ (Ps : List Pass), (∀ P ∈ Ps, P.CohOk T) → ∀ p : Program, p.Coh T → (applyAll costModel frameModel Ps p).Coh T
  | [], _, _, h => h
  | P :: Ps, hPs, _, h => applyAll_coh costModel frameModel Ps (fun Q hQ => hPs Q (.tail _ hQ)) _
      (Pass.apply_coh (hPs P (.head _)) costModel frameModel h)

theorem rounds_coh {T : FnTable} (costModel : CostModel) (frameModel : FrameModel) (Ps : List Pass)
    (hPs : ∀ P ∈ Ps, P.CohOk T) : ∀ (n : Nat) (p : Program), p.Coh T → (rounds costModel frameModel Ps n p).Coh T
  | 0, _, h => h
  | n + 1, _, h => rounds_coh costModel frameModel Ps hPs n _ (applyAll_coh costModel frameModel Ps hPs _ h)

/-- A program that calls each function of table `T` with that function's body still does so after
the optimiser, when every name of `T` is among the optimiser's imports, because no pass rewrites
the body at a call of an import. -/
theorem Config.optimize_coh (o : Config) (costModel : CostModel) (frameModel : FrameModel) {p : Program}
    {T : FnTable} {imports : List String} (hI : ∀ n f, T.get? n = some f → imports.contains n = true)
    (h : p.Coh T) : (o.optimize costModel frameModel p imports).Coh T := by
  unfold Config.optimize; split
  · exact h
  · refine rounds_coh costModel frameModel _ (fun P hP => ?_) _ p h
    exact registryO_cohOk h.1 hI o.noInline P (List.mem_filter.mp (List.mem_filter.mp hP).1).1

/-! ## The table of the optimised program -/

/-- Runs the passes `Qs` in order on a callee body. -/
def Pass.runs (Qs : List Pass) : BodyMap := fun b => Qs.foldl (fun b Q => Q.run b) b

theorem Pass.runs_append (Qs Rs : List Pass) {ps : List Ty} {r : Ty} (b : Exp [] ps r) :
    Pass.runs (Qs ++ Rs) b = Pass.runs Rs (Pass.runs Qs b) := List.foldl_append ..

/-- Passes run in order keep a body's denotation. -/
theorem Pass.runs_denote (oracle : Oracle) : ∀ (Qs : List Pass) {ps : List Ty} {r : Ty} (b : Exp [] ps r) (env : Env ps)
    (w : World), (Pass.runs Qs b).denote oracle .nil env w = b.denote oracle .nil env w
  | [], _, _, _, _, _ => rfl
  | Q :: Qs, _, _, b, env, w => (Pass.runs_denote oracle Qs (Q.run b) env w).trans (Q.denote oracle b env w)

/-- Passes run in order keep a body safe. -/
theorem Pass.runs_safe (oracle : Oracle) : ∀ (Qs : List Pass) {ps : List Ty} {r : Ty} (b : Exp [] ps r) (env : Env ps)
    (w : World), b.safe oracle .nil env w → (Pass.runs Qs b).safe oracle .nil env w
  | [], _, _, _, _, _, h => h
  | Q :: Qs, _, _, b, env, w, h => Pass.runs_safe oracle Qs (Q.run b) env w (Q.safe oracle b env w h)

/-- Passes run in order, each of which never adds steps, never add steps to a body. -/
theorem Pass.runs_stepsLe {costModel : CostModel} : ∀ (Qs : List Pass), (∀ Q ∈ Qs, Q.StepsOk costModel) →
    ∀ {ps : List Ty} {r : Ty} (b : Exp [] ps r), (Pass.runs Qs b).StepsLe costModel b
  | [], _, _, _, b => Exp.StepsLe.refl costModel b
  | Q :: Qs, h, _, _, b => (Pass.runs_stepsLe Qs (fun R hR => h R (.tail _ hR)) (Q.run b)).trans (h Q (.head _) b)

theorem _root_.Millipede.FnTable.mapDefs_mapDefs (g h : BodyMap) (T : FnTable) :
    (T.mapDefs g).mapDefs h = T.mapDefs (fun b => h (g b)) := by
  simp only [FnTable.mapDefs, List.map_map]; rfl

theorem _root_.Millipede.FnTable.mapDefs_congr {g h : BodyMap}
    (hg : ∀ {ps : List Ty} {r : Ty} (b : Exp [] ps r), g b = h b) (T : FnTable) : T.mapDefs g = T.mapDefs h := by
  simp only [FnTable.mapDefs]
  exact List.map_congr_left fun f _ => by simp only [FnDef.map, hg]

theorem _root_.Millipede.FnTable.mapDefs_id (T : FnTable) : T.mapDefs (fun b => b) = T := by
  simp only [FnTable.mapDefs]
  conv => rhs; rw [← List.map_id T]
  exact List.map_congr_left fun f _ => rfl

/-- Table `T'` is the source table `T` with each body run through passes taken from `Ps`. -/
def TabFrom (T : FnTable) (Ps : List Pass) (T' : FnTable) : Prop :=
  ∃ Qs : List Pass, (∀ Q ∈ Qs, Q ∈ Ps) ∧ T' = T.mapDefs (Pass.runs Qs)

theorem TabFrom.refl (T : FnTable) (Ps : List Pass) : TabFrom T Ps T :=
  ⟨[], by simp, (FnTable.mapDefs_id T).symm⟩

theorem TabFrom.step {T T' : FnTable} {Ps : List Pass} (h : TabFrom T Ps T') {P : Pass} (hP : P ∈ Ps) {g : BodyMap}
    (hg : ∀ {ps : List Ty} {r : Ty} (b : Exp [] ps r), P.run b = g b) : TabFrom T Ps (T'.mapDefs g) := by
  obtain ⟨Qs, hQs, rfl⟩ := h
  refine ⟨Qs ++ [P], fun Q hQ => ?_, ?_⟩
  · rcases List.mem_append.1 hQ with hQ | hQ
    · exact hQs Q hQ
    · rw [List.mem_singleton.1 hQ]; exact hP
  · rw [FnTable.mapDefs_mapDefs]
    exact FnTable.mapDefs_congr (fun b => by simp [Pass.runs, hg]) T

theorem TabProg.sweeps_table : ∀ (l : List Sweep) (tp : TabProg),
    (tp.sweeps l).1.table = tp.table.mapDefs (fun b => Sweep.runs l b)
  | [], tp => (FnTable.mapDefs_id _).symm
  | S :: l, tp => by
    simp only [TabProg.sweeps]
    rw [TabProg.sweeps_table l, show (tp.sweep S).1.table = tp.table.mapDefs S.G from (S.table tp.distinct _).2,
      FnTable.mapDefs_mapDefs]
    rfl

theorem InlProg.tab0_table {costModel : CostModel} {frameModel : FrameModel} {ip : InlProg costModel frameModel}
    {tp : {tp : TabProg // tp.prog = inlProg ip.nl ip.tp.prog}} (h : ip.tab0 = some tp) :
    tp.1.table = ip.tp.table.mapDefs (BI ip.nl) := by
  simp only [InlProg.tab0] at h
  split at h
  · cases h
    simp only [FnTable.mapDefs]
    conv => rhs; rw [← List.attach_map_subtype_val ip.tp.table]
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, (ILook.inlDef _ _ _ _).2]
    rfl
  · cases h

namespace OptSt

variable {costModel : CostModel} {frameModel : FrameModel}

/-- The table that the lowering reads off a state, when the state's program is in a table. -/
def table? : OptSt costModel frameModel → Option FnTable
  | .tab tp _ => some tp.table
  | .inl ip => ip.tab0.map (·.1.table)
  | .plain _ => none

/-- The tables of a state come from the source table `T` by passes of `Ps`, and a state after
`inline` waits with a pass of `Ps` that computes that `inline`. This is proof-only. -/
def TabFrom (T : FnTable) (Ps : List Pass) : OptSt costModel frameModel → Prop
  | .tab tp _ => Opt.TabFrom T Ps tp.table
  | .inl ip => Opt.TabFrom T Ps ip.tp.table ∧
      ∃ P ∈ Ps, ∀ {ps : List Ty} {r : Ty} (b : Exp [] ps r), P.run b = BI ip.nl b
  | .plain _ => True

theorem stepTab_tabFrom {T : FnTable} {Ps : List Pass} (P : PassT) (hP : P.pass ∈ Ps) (tp : TabProg)
    (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) (h : Opt.TabFrom T Ps tp.table) :
    (stepTab P tp b).TabFrom T Ps := by
  obtain ⟨pass, kind, hrun⟩ := P
  cases kind with
  | sweeps l =>
    simp only [stepTab, sweepStep]; split
    · show Opt.TabFrom T Ps (tp.sweeps l).1.table
      rw [TabProg.sweeps_table]; exact h.step hP (fun b => hrun b)
    · exact h
  | fold =>
    simp only [stepTab, sweepStep]; split
    · show Opt.TabFrom T Ps (tp.sweeps _).1.table
      rw [TabProg.sweeps_table]; exact h.step hP (fun b => (hrun b).trans (foldPass_run b))
    · exact h
  | inline nl =>
    simp only [stepTab, inlStep, inlNext]; split
    · split
      · exact ⟨h, pass, hP, fun b => hrun b⟩
      · trivial
    · exact h

theorem step_tabFrom {T : FnTable} {Ps : List Pass} (P : PassT) (hP : P.pass ∈ Ps)
    (s : OptSt costModel frameModel) (h : s.TabFrom T Ps) : (step P s).TabFrom T Ps := by
  cases s with
  | plain q => trivial
  | tab tp b => exact stepTab_tabFrom P hP tp b h
  | inl ip =>
    obtain ⟨pass, kind, hrun⟩ := P
    obtain ⟨h, Pi, hPi, hi⟩ := h
    have hother : (match ip.tab0 with
        | some tp => stepTab ⟨pass, kind, hrun⟩ tp.1 ⟨ip.bounds.1, by rw [ip.bounds.2, tp.2]⟩
        | none => .plain (pass.apply costModel frameModel (inlProg ip.nl ip.tp.prog))).TabFrom T Ps := by
      split
      · rename_i tp htp
        refine stepTab_tabFrom _ hP _ _ ?_
        rw [InlProg.tab0_table htp]; exact h.step hPi hi
      · trivial
    cases kind with
    | fold =>
      show (foldStep ip).TabFrom T Ps
      simp only [foldStep]; split
      · show Opt.TabFrom T Ps ip.fold.1.table
        have ht : ip.fold.1.table = (ip.tp.table.mapDefs (BI ip.nl)).mapDefs F3 := by
          rw [FnTable.mapDefs_mapDefs]; exact ip.table.2
        rw [ht]; exact (h.step hPi hi).step hP (fun b => hrun b)
      · trivial
    | sweeps l => exact hother
    | inline _ => exact hother

theorem applyAll_tabFrom {T : FnTable} {Ps : List Pass} :
    ∀ (Qs : List PassT), (∀ Q ∈ Qs, Q.pass ∈ Ps) → ∀ s : OptSt costModel frameModel, s.TabFrom T Ps →
      (applyAll Qs s).TabFrom T Ps
  | [], _, _, h => h
  | Q :: Qs, hQ, s, h => applyAll_tabFrom Qs (fun R hR => hQ R (.tail _ hR)) _
      (step_tabFrom Q (hQ Q (.head _)) s h)

theorem rounds_tabFrom {T : FnTable} {Ps : List Pass} (Qs : List PassT) (hQ : ∀ Q ∈ Qs, Q.pass ∈ Ps) :
    ∀ (n : Nat) (s : OptSt costModel frameModel), s.TabFrom T Ps → (rounds Qs n s).TabFrom T Ps
  | 0, _, h => h
  | n + 1, s, h => rounds_tabFrom Qs hQ n _ (applyAll_tabFrom Qs hQ s h)

theorem start_tabFrom (p : Program) (T : FnTable) (h : p.Coh T) (hd : T.Distinct) (Ps : List Pass) :
    (start costModel frameModel p T h hd).TabFrom T Ps := by
  unfold start; simp only
  repeat (first | exact TabFrom.refl T Ps | trivial | split)

theorem table?_tabFrom {T T' : FnTable} {Ps : List Pass} {s : OptSt costModel frameModel} (h : s.TabFrom T Ps)
    (hs : s.table? = some T') : Opt.TabFrom T Ps T' := by
  cases s with
  | plain q => cases hs
  | tab tp b => cases hs; exact h
  | inl ip =>
    simp only [table?, Option.map_eq_some_iff] at hs
    obtain ⟨tp, htp, rfl⟩ := hs
    rw [InlProg.tab0_table htp]; exact h.1.step h.2.choose_spec.1 h.2.choose_spec.2

end OptSt

/-- Each table that the lowering reads off the table optimiser's final state is the source table
with each body run through the same enabled passes in order, so a law of the passes on one term
holds between each source function and its optimised function: the optimised function `f.map
(Pass.runs Qs)` of `f` has `f`'s denotation (`Pass.runs_denote`), is safe where `f` is
(`Pass.runs_safe`) and takes at most `f`'s steps (`Pass.runs_stepsLe` with `registry_pathOk`).
The proof carries this through every transition of the optimiser's state. -/
theorem Config.optimizeT_table_map (o : Config) (costModel : CostModel) (frameModel : FrameModel) (p : Program)
    (T : FnTable) (h : p.Coh T) (hd : T.Distinct) {T' : FnTable}
    (hT : (o.optimizeT costModel frameModel p T h hd).table? = some T') :
    ∃ Qs : List Pass, (∀ Q ∈ Qs, Q ∈ o.passesAt costModel) ∧ T' = T.mapDefs (Pass.runs Qs) := by
  refine OptSt.table?_tabFrom ?_ hT
  unfold Config.optimizeT; split
  · exact OptSt.start_tabFrom p T h hd _
  · refine OptSt.rounds_tabFrom _ (fun Q hQ => ?_) _ _ (OptSt.start_tabFrom p T h hd _)
    rw [← Config.passesTAt_map]; exact List.mem_map_of_mem hQ

/-- A body map refines every body: the new body has the old one's denotation, is safe where the
old one is and takes at most its steps from every environment. This is proof-only evidence. -/
structure BodyMap.Refines (costModel : CostModel) (g : BodyMap) : Prop where
  /-- the new body has the old body's denotation -/
  denote : ∀ (oracle : Oracle) {ps : List Ty} {r : Ty} (b : Exp [] ps r) (env : Env ps) (w : World),
    (g b).denote oracle .nil env w = b.denote oracle .nil env w
  /-- the new body is safe where the old body is -/
  safe : ∀ (oracle : Oracle) {ps : List Ty} {r : Ty} (b : Exp [] ps r) (env : Env ps) (w : World),
    b.safe oracle .nil env w → (g b).safe oracle .nil env w
  /-- the new body takes at most the old body's steps -/
  steps : ∀ {ps : List Ty} {r : Ty} (b : Exp [] ps r), (g b).StepsLe costModel b

/-- Each function of a table that the lowering reads off the table optimiser's final state is the
source table's function of the same name, with the same parameters and result, and a body that
refines the source body, when a division costs at least another primitive. The body map is the
enabled passes run in order (`Config.optimizeT_table_map`), and each of them keeps denotation and
safety and never adds steps (`registry_pathOk`). -/
theorem Config.optimizeT_fnRefines (o : Config) (costModel : CostModel) (frameModel : FrameModel)
    (hcostModel : costModel.prim ≤ costModel.div) (p : Program) (T : FnTable) (h : p.Coh T) (hd : T.Distinct)
    {T' : FnTable} (hT : (o.optimizeT costModel frameModel p T h hd).table? = some T') :
    ∃ g : BodyMap, BodyMap.Refines costModel g ∧ ∀ n : String, T'.get? n = (T.get? n).map (FnDef.map g) := by
  obtain ⟨Qs, hQs, rfl⟩ := o.optimizeT_table_map costModel frameModel p T h hd hT
  -- every enabled pass that the cost model admits never adds steps
  have hok : ∀ Q ∈ Qs, Q.StepsOk costModel := fun Q hQ => by
    obtain ⟨hQ, hc⟩ := List.mem_filter.mp (hQs Q hQ)
    exact (registry_pathOk costModel hcostModel o.noInline [] Q (List.mem_filter.mp hQ).1 hc).1
  exact ⟨Pass.runs Qs, ⟨fun oracle _ _ b => Pass.runs_denote oracle Qs b,
    fun oracle _ _ b => Pass.runs_safe oracle Qs b, Pass.runs_stepsLe Qs hok⟩,
    FnTable.get?_mapDefs _ T⟩

end Millipede.Opt

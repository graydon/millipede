module

public import Millipede.Opt.Config

@[expose] public section

/-!
# The steps of a rewritten term

`Exp.StepsLe costModel e' e` says that every run of `e'` takes at most the steps that the run of `e`
from the same environment takes in the instrumented semantics, in every mode. A pass whose rewrite
at one node has this property keeps it when applied everywhere bottom-up, by `bu_stepsLe`, since a
node's steps are its own constant plus its children's steps, and a child's value, which the rest of
the node runs with, is unchanged. `Exp.subst_steps` says that a substituted term takes exactly the
steps of the original, because substitution keeps every construct and every place selector.

Each pass has this property, `strength` when a division costs at least another primitive and
`shortc` under the cost models that `scCostOk` admits, which are the only ones it runs under. A
program's step runs in a mode that depends on whether its tails are all the root variable, and every
pass keeps such a tail variable. So an applied pass, and the optimiser as a whole, gives a program
each of whose reactor steps takes at most the steps of the source's (`Config.optimize_pathLe`).

## Theorem map

`Config.optimize_pathLe` is the headline: the optimised program's reactor steps take no more
steps than the source's. It rests on `rounds_pathLe`, `applyAll_pathLe` and `Pass.apply_pathLe`,
and those on `registry_pathOk`, which collects for each pass that it keeps a tail variable
(`foldPass_keepsTail` and its kin) and that its rule takes no more steps (`foldPass_stepsOk`
and its kin), and `registryO_pathOk` does the same for the passes that leave imported callee
bodies as they are. The rule lemmas rest on `bu_stepsLe`, which lifts a rule's bound to `Exp.bu`, and
on `Exp.subst_steps`, which says that substitution keeps the steps.
-/

namespace Millipede.Opt

open Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}

/-- Every run of `e'` takes at most the steps of the run of `e` from the same environment and world,
in every mode. -/
def _root_.Millipede.Exp.StepsLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e' e : Exp fnSigs varTypes t) : Prop :=
  ∀ (oracle : Oracle) (calleeSems : FEnv fnSigs) (calleeCosts : CostEnv fnSigs) (hb : Hb) (env : Env varTypes) (w : World),
    (e'.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts hb env w).steps

theorem _root_.Millipede.Exp.StepsLe.refl (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    e.StepsLe costModel e := fun _ _ _ _ _ _ => Nat.le_refl _

theorem _root_.Millipede.Exp.StepsLe.trans {costModel : CostModel} {varTypes : List Ty} {t : Ty}
    {e'' e' e : Exp fnSigs varTypes t} (h₁ : e''.StepsLe costModel e') (h₂ : e'.StepsLe costModel e) : e''.StepsLe costModel e :=
  fun oracle sems costs hb env w => Nat.le_trans (h₁ oracle sems costs hb env w) (h₂ oracle sems costs hb env w)

theorem _root_.Millipede.Out.ext' {α : Type} {a b : Out α} (h₁ : a.val = b.val)
    (h₂ : a.world = b.world) (h₃ : a.steps = b.steps) : a = b := by
  cases a; cases b; simp_all

/-! ## Substitution keeps the steps -/

section
variable {varTypes scopeTypes : List Ty} {substMap : Sub varTypes scopeTypes}

theorem _root_.Millipede.Place.subst_depth {t : Ty} {p : Place varTypes t} {p' : Place scopeTypes t}
    (h : p.subst substMap = some p') : p'.depth = p.depth := by
  induction p <;>
    simp only [Place.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Place.depth]

theorem _root_.Millipede.Guard.subst_depth {g : Guard varTypes} {g' : Guard scopeTypes} (h : g.subst substMap = some g') :
    g'.depth = g.depth := by
  cases g with
  | valid p hc =>
    simp only [Guard.subst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p', hp, h⟩ := h
    split at h
    · cases h; simp only [Guard.depth]; exact Place.subst_depth hp
    · cases h

theorem _root_.Millipede.RArgs.subst_cost (costModel : CostModel) {ps os : List Ty} {as : RArgs varTypes ps os}
    {as' : RArgs scopeTypes ps os} (h : as.subst substMap = some as') : as'.cost costModel = as.cost costModel := by
  have : as'.depth = as.depth ∧ as'.refs = as.refs ∧ as'.ownWords = as.ownWords := by
    induction as <;>
      simp only [RArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
      grind [RArgs.depth, RArgs.refs, RArgs.ownWords, Place.subst_depth]
  simp only [RArgs.cost, this]

theorem _root_.Millipede.EArgs.subst_cost (costModel : CostModel) {ps : List ExtParam} {as : EArgs varTypes ps}
    {as' : EArgs scopeTypes ps} (h : as.subst substMap = some as') : as'.cost costModel = as.cost costModel := by
  have : as'.depth = as.depth ∧ as'.slices = as.slices := by
    induction as with
    | nil => simp [EArgs.subst] at h; subst h; simp [EArgs.depth, EArgs.slices]
    | word a as ih =>
      simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, _, h', rfl⟩ := h
      simpa [EArgs.depth, EArgs.slices] using ih h'
    | bufIn b as ih =>
      simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b', hb, _, h', rfl⟩ := h
      cases b with
      | const => simp only [Buf.subst, Option.some.injEq] at hb; subst hb
                 simpa [EArgs.depth, EArgs.slices] using ih h'
      | slice a lo len =>
        simp only [Buf.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hb
        obtain ⟨a', ha, _, _, _, _, rfl⟩ := hb
        have := ih h'
        simp only [EArgs.depth, EArgs.slices, Place.subst_depth ha]; omega
    | bufOut as ih =>
      simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, h', rfl⟩ := h
      simpa [EArgs.depth, EArgs.slices] using ih h'
    | sliceOut a lo cap as ih =>
      simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a', ha, _, _, _, _, _, h', rfl⟩ := h
      have := ih h'
      simp only [EArgs.depth, EArgs.slices, Place.subst_depth ha]; omega
    | wordOut p as ih =>
      simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨p', hp, _, h', rfl⟩ := h
      have := ih h'
      simp only [EArgs.depth, EArgs.slices, Place.subst_depth hp]; omega
  simp only [EArgs.cost, this]

end

/-- A substituted term takes exactly the steps of the original, in every mode, when the
environments are related by the substitution. -/
theorem _root_.Millipede.Exp.subst_steps {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} (oracle : Oracle)
    (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (e' : Exp fnSigs scopeTypes t), substMap.Inj → e.subst substMap = some e' →
      ∀ (hb : Hb) (env : Env varTypes) (env' : Env scopeTypes), substMap.Rel env env' → ∀ w,
        (e'.exec oracle calleeSems costModel calleeCosts hb env' w).steps = (e.exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  induction e
  all_goals intro scopeTypes substMap e' hσ h hb env env' hr w
  all_goals simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  case atom => obtain ⟨a, ha, rfl⟩ := h; rfl
  case let_ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, ih₁ _ _ hσ ha _ _ _ hr,
      Exp.subst_denote oracle _ _ _ hσ ha _ _ hr]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case ite ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Atom.subst_denote hc hr]
    split <;> simp only [ih₁ _ _ hσ ha _ _ _ hr, ih₂ _ _ hσ hb' _ _ _ hr]
  case prim => obtain ⟨a, ha, rfl⟩ := h; rfl
  case callB => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Args.subst_denote ha hr]
  case call => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Args.subst_denote ha hr]
  case callRef ih =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, RArgs.subst_cost costModel ha, RArgs.subst_denote ha hr]
    rw [ih _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _)]
  case ok => obtain ⟨a, ha, rfl⟩ := h; rfl
  case err => obtain ⟨a, ha, rfl⟩ := h; rfl
  case match_ ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Atom.subst_denote hc hr]
    split <;> simp only [ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case ext => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, EArgs.subst_cost costModel ha]
  case extMut ih =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, EArgs.subst_cost costModel ha, EArgs.subst_call ha hr]
    rw [ih _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (EArgs.subst_fill hσ ha hr hr _ _) _)]
  case mk => obtain ⟨a, ha, rfl⟩ := h; rfl
  case read => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Place.subst_depth ha]
  case assign ih =>
    obtain ⟨p, hp, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.exec, Place.subst_depth hp, ← Atom.subst_denote ha hr]
    rw [ih _ _ hσ hk _ _ _ (Place.subst_set hσ hp hr _)]
  case case ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Atom.subst_denote hc hr]
    split <;> simp only [ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case put ih =>
    obtain ⟨p, hp, i, hi, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.exec, Place.subst_depth hp, ← Atom.subst_denote ha hr,
      ← Atom.subst_denote hi hr, ← Place.subst_get hp hr]
    rw [ih _ _ hσ hk _ _ _ (Place.subst_set hσ hp hr _)]
  case take ih =>
    obtain ⟨p, hp, i, hi, k, hk, rfl⟩ := h
    simp only [Exp.exec, Place.subst_depth hp, ← Atom.subst_denote hi hr, ← Place.subst_get hp hr]
    rw [ih _ _ (hσ.lift _) hk _ _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _)]
  case borrowShr ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Place.subst_depth hp, Place.subst_get hp hr,
      ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), Exp.subst_denote oracle _ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case borrowMut ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Place.subst_depth hp, Place.subst_get hp hr,
      ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), Exp.subst_denote oracle _ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _)]
  case borrowMut2 ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Place.subst_depth hp, Place.subst_get hp hr,
      ih₁ _ _ (Sub.Inj.lift (hσ.lift _) _) ha _ _ _ (Sub.Rel.lift (hr.lift _) _), Exp.subst_denote oracle _ _ _ (Sub.Inj.lift (hσ.lift _) _) ha _ _ (Sub.Rel.lift (hr.lift _) _)]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _)]
  case callRefB ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, RArgs.subst_cost costModel ha, RArgs.subst_denote ha hr]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _)]
  case guard => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Guard.subst_depth ha]
  case loop varTypes₀ ts₀ s₀ u₀ n cs₀ a₀ c₀ b₀ k₀ ihc ihb ihk =>
    obtain ⟨cs, hcs, a, ha, c, hc, b, hb', k, hk, rfl⟩ := h
    have hr2 : ∀ (i : UInt64) (st : s₀.carrier × (Ty.tup ts₀).carrier), ((substMap.lift s₀).lift Ty.usize).Rel (.cons i (.cons st.1 (cs₀.set env st.2)))
        (.cons i (.cons st.1 (cs.set env' st.2))) := fun i st =>
      Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _
    have hcf : (fun i (st : _ × _) w => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => c₀.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w
      refine Out.ext' ?_ ?_ (ihc _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ _ (hr2 i st) _)
      · rw [Exp.exec_val, Exp.exec_val, Exp.subst_denote oracle _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
      · rw [Exp.exec_world, Exp.exec_world, Exp.subst_denote oracle _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
    have hbf : ∀ hb₀, (fun i (st : _ × _) w => b.exec oracle calleeSems costModel calleeCosts hb₀ (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => b₀.exec oracle calleeSems costModel calleeCosts hb₀ (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      intro hb₀
      funext i st w
      refine Out.ext' ?_ ?_ (ihb _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ _ (hr2 i st) _)
      · rw [Exp.exec_val, Exp.exec_val, Exp.subst_denote oracle _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ (hr2 i st)]
      · rw [Exp.exec_world, Exp.exec_world, Exp.subst_denote oracle _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ (hr2 i st)]
    simp only [Exp.exec, hcf, hbf, Atom.subst_denote ha hr, Carry.subst_get hcs hr]
    rw [ihk _ _ (hσ.lift _) hk _ _ _ (Sub.Rel.lift (Carry.subst_set hσ hcs hr _) _)]

/-! ## Bottom-up rewriting keeps a bound on the steps -/

/-- A loop whose condition and body give the same values and worlds in at most the same steps
takes at most the same steps. -/
theorem loopExec_steps_mono {σ : Type} (costModel : CostModel) (c c' : UInt64 → σ → World → Out Bool)
    (b b' : UInt64 → σ → World → Out σ)
    (hc : ∀ i a w, (c' i a w).val = (c i a w).val ∧ (c' i a w).world = (c i a w).world ∧
      (c' i a w).steps ≤ (c i a w).steps)
    (hb : ∀ i a w, (b' i a w).val = (b i a w).val ∧ (b' i a w).world = (b i a w).world ∧
      (b' i a w).steps ≤ (b i a w).steps) :
    ∀ n i acc w, (loopExec costModel c' b' n i acc w).val = (loopExec costModel c b n i acc w).val ∧
      (loopExec costModel c' b' n i acc w).world = (loopExec costModel c b n i acc w).world ∧
      (loopExec costModel c' b' n i acc w).steps ≤ (loopExec costModel c b n i acc w).steps := by
  intro n
  induction n with
  | zero => intro i acc w; simp [loopExec]
  | succ n ih =>
    intro i acc w
    obtain ⟨hc1, hc2, hc3⟩ := hc (UInt64.ofNat i) acc w
    simp only [loopExec, hc1]
    split
    · exact ⟨rfl, hc2, by simp only; omega⟩
    · obtain ⟨hb1, hb2, hb3⟩ := hb (UInt64.ofNat i) acc (c (UInt64.ofNat i) acc w).world
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (b (UInt64.ofNat i) acc (c (UInt64.ofNat i) acc w).world).val
        (b (UInt64.ofNat i) acc (c (UInt64.ofNat i) acc w).world).world
      simp only [hc2, hb1, hb2]
      exact ⟨h1, h2, by omega⟩

/-- A rule that keeps the denotation and never takes more steps than its input, applied everywhere
bottom-up outside the bodies of the callees `imports`, gives a term that never takes more steps than the original, under one function and
cost environment. -/
theorem buO_stepsLe_of {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} (oracle : Oracle) (costModel : CostModel)
    (imports : List String) (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
    (hf : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
      (f e).denote oracle calleeSems env w = e.denote oracle calleeSems env w)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World),
      ((f e).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts hb env w).steps)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : ∀ (hb : Hb) (env : Env varTypes) (w : World),
      ((e.buO imports f).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  induction e
  all_goals intro hb env w
  all_goals rw [Exp.buO]
  all_goals refine Nat.le_trans (hR _ hb env w) ?_
  all_goals (try split)
  case loop varTypes₀ ts₀ s₀ u₀ n cs init c b k ihc ihb ihk =>
    have hl := loopExec_steps_mono { costModel with iter := costModel.iter + s₀.words * costModel.word }
      (fun i st w => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (c.buO imports f).exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => b.exec oracle calleeSems costModel calleeCosts (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (b.buO imports f).exec oracle calleeSems costModel calleeCosts (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i a w => ⟨by simp only [Exp.exec_val, buO_denote_of oracle imports f hf],
        by simp only [Exp.exec_world, buO_denote_of oracle imports f hf], ihc _ _ _⟩)
      (fun i a w => ⟨by simp only [Exp.exec_val, buO_denote_of oracle imports f hf],
        by simp only [Exp.exec_world, buO_denote_of oracle imports f hf], ihb _ _ _⟩) n 0 (init.denote env, cs.get env) w
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [Exp.exec, h1, h2]
    exact Nat.add_le_add (Nat.add_le_add_left h3 _) (ihk _ _ _)
  all_goals simp only [Exp.exec, Exp.exec_val, Exp.exec_world, buO_denote_of oracle imports f hf]
  all_goals (try split) <;> grind

/-- A rule that keeps the denotation and never takes more steps than its input, applied everywhere
bottom-up, gives a term that never takes more steps than the original. -/
theorem bu_stepsLe_of {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} (oracle : Oracle) (costModel : CostModel)
    (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
    (hf : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
      (f e).denote oracle calleeSems env w = e.denote oracle calleeSems env w)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World),
      ((f e).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts hb env w).steps)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : ∀ (hb : Hb) (env : Env varTypes) (w : World),
      ((e.bu f).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts hb env w).steps :=
  Exp.buO_nil f e ▸ buO_stepsLe_of oracle costModel [] f hf hR e

/-- A rule whose result never takes more steps than its input, applied everywhere bottom-up,
gives a term that never takes more steps than the original. -/
theorem bu_stepsLe (R : Pass) (costModel : CostModel)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t), (R.run e).StepsLe costModel e) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : (e.bu R.run).StepsLe costModel e :=
  fun oracle _ _ => bu_stepsLe_of oracle costModel R.run (R.denote oracle) (fun e => hR e oracle _ _) e

/-! ## Modes -/

/-- The steps of a run in mode `whole x` do not depend on `x`. -/
theorem _root_.Millipede.Exp.exec_steps_whole {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}
    (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : ∀ (x y : Nat) (env : Env varTypes) (w : World),
      (e.exec oracle calleeSems costModel calleeCosts (.whole x) env w).steps = (e.exec oracle calleeSems costModel calleeCosts (.whole y) env w).steps := by
  induction e
  all_goals intro x y env w
  all_goals simp only [Exp.exec, Hb.up, Hb.atomW, Hb.mkW]
  all_goals (try split) <;> grind

/-- A run in mode `whole x`, or in mode `split` when the term's tail constructors allow it, takes
at most the steps of a run that copies its value. -/
theorem _root_.Millipede.Exp.exec_steps_le_copy {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}
    (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : ∀ (hb : Hb), (hb = .split → e.mkOk = true) → ∀ (env : Env varTypes) (w : World),
      (e.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (e.exec oracle calleeSems costModel calleeCosts .copy env w).steps := by
  induction e
  all_goals intro hb hok env w
  case mk ps t c args =>
    simp only [Exp.exec]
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
    simp only [Exp.exec]
    cases hb <;> simp [Hb.atomW]
  all_goals simp only [Exp.mkOk, Bool.and_eq_true] at hok
  all_goals simp only [Exp.exec, Hb.up]
  all_goals (try split) <;> (try cases hb) <;> simp_all <;> grind

/-- The steps of a run do not depend on the mode's variable under one more binder. -/
theorem _root_.Millipede.Exp.exec_steps_up {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}
    (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World) :
    (e.exec oracle calleeSems costModel calleeCosts hb.up env w).steps = (e.exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  cases hb <;> simp only [Hb.up]
  exact e.exec_steps_whole oracle costModel _ _ env w

/-- A scope with its binder substituted by `Sub.under` takes the steps of the scope run with the
binder's value. -/
theorem subst_under_steps (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {s t : Ty}
    {h : Option (Atom varTypes s)} (hh : ∀ y, h ≠ some (.var y)) {k : Exp fnSigs (s :: varTypes) t} {k' : Exp fnSigs varTypes t}
    (hk : k.subst (Sub.under h) = some k') (env : Env varTypes) (v : s.carrier)
    (hv : ∀ a, h = some a → a.denote env = v) (hb : Hb) (w : World) :
    (k'.exec oracle calleeSems costModel calleeCosts hb env w).steps = (k.exec oracle calleeSems costModel calleeCosts hb.up (.cons v env) w).steps := by
  rw [Exp.exec_steps_up]
  exact Exp.subst_steps oracle costModel k _ _ (Sub.under_inj hh) hk hb _ _ (Sub.under_rel hv) w

/-! ## The rules -/

/-- `dce` never adds steps. -/
theorem dceRule_stepsLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    (dceRule e).StepsLe costModel e := by
  intro oracle calleeSems calleeCosts hb env w
  cases e <;> simp only [dceRule] <;> try exact Nat.le_refl _
  rename_i e₁ e₂
  split
  · rename_i hp
    cases h : e₂.subst (Sub.under none) with
    | none => exact Nat.le_refl _
    | some k =>
      simp only [Option.getD_some, Exp.exec, Exp.exec_val, Exp.exec_world, Exp.pure_world oracle e₁ hp]
      rw [subst_under_steps oracle costModel (by simp) h env (e₁.denote oracle calleeSems env w).1 (by simp) hb w]
      omega
  · exact Nat.le_refl _

/-- `strength` never adds steps when a division costs at least another primitive. -/
theorem strengthRule_stepsLe (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : (strengthRule e).StepsLe costModel e := by
  intro oracle calleeSems calleeCosts hb env w
  cases e with
  | prim p args =>
    cases p <;> simp only [strengthRule, strengthPrim] <;> try exact Nat.le_refl _
    all_goals split <;> simp [Exp.exec, Prim.cost, hcostModel]
  | _ => exact Nat.le_refl _

/-! ## Passes and programs -/

/-- Every result of the pass takes at most the steps of its input, from every environment. -/
def Pass.StepsOk (costModel : CostModel) (P : Pass) : Prop :=
  ∀ {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t), (P.run e).StepsLe costModel e

theorem Pass.bu_stepsOk {costModel : CostModel} {R : Pass} (h : R.StepsOk costModel) : (Pass.bu R).StepsOk costModel :=
  fun e => bu_stepsLe R costModel h e

theorem Pass.buO_stepsOk {costModel : CostModel} {R : Pass} (h : R.StepsOk costModel) (imports : List String) :
    (Pass.buO imports R).StepsOk costModel :=
  fun e oracle _ _ => buO_stepsLe_of oracle costModel imports R.run (R.denote oracle) (fun e => h e oracle _ _) e

theorem Pass.comp_stepsOk {costModel : CostModel} {P Q : Pass} (hP : P.StepsOk costModel) (hQ : Q.StepsOk costModel) :
    (P.comp Q).StepsOk costModel := fun e => (hQ _).trans (hP e)

theorem Pass.iter_stepsOk {costModel : CostModel} {P : Pass} (hP : P.StepsOk costModel) :
    ∀ n, (P.iter n).StepsOk costModel
  | 0 => hP
  | n + 1 => Pass.comp_stepsOk hP (Pass.iter_stepsOk hP n)

/-! ## `fold` and `inline` -/

/-- The arm `instOr v k d` takes at most the steps of `d` when `k` run with the binder's value
does. -/
theorem instOr_steps (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {s t : Ty} (v : s.carrier)
    (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t) (hb : Hb) (env : Env varTypes) (w : World)
    (hd : (k.exec oracle calleeSems costModel calleeCosts hb.up (.cons v env) w).steps ≤ (d.exec oracle calleeSems costModel calleeCosts hb env w).steps) :
    ((instOr v k d).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (d.exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact Nat.le_refl _
  | some k' =>
    rw [Option.getD_some, subst_under_steps oracle costModel (by simp) h env v (by intro a ha; cases ha; rfl) hb w]
    exact hd

/-- `fold` never adds steps. -/
theorem foldRule_stepsLe (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    (foldRule e).StepsLe costModel e := by
  intro oracle calleeSems calleeCosts hb env w
  unfold foldRule; split
  · rename_i b _ _; cases b <;> simp [Exp.exec, Atom.denote]
  · rename_i e₁ e₂
    split
    · rename_i v hv
      refine instOr_steps oracle costModel _ _ _ hb env w ?_
      simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Exp.litVal?_denote hv]
      omega
    · exact Nat.le_refl _
  · rename_i r _ _
    cases r <;> refine instOr_steps oracle costModel _ _ _ hb env w ?_ <;> simp only [Exp.exec, Atom.denote] <;>
      omega
  · rename_i v sp _ _
    split <;> rename_i h <;> refine instOr_steps oracle costModel _ _ _ hb env w ?_ <;>
      simp only [Exp.exec, Atom.denote, h] <;> omega
  · exact Nat.le_refl _

theorem foldPass_stepsOk (costModel : CostModel) : foldPass.StepsOk costModel :=
  Pass.iter_stepsOk (Pass.bu_stepsOk (fun e => foldRule_stepsLe costModel e)) 2

theorem foldPassO_stepsOk (costModel : CostModel) (imports : List String) : (foldPassO imports).StepsOk costModel :=
  Pass.iter_stepsOk (Pass.buO_stepsOk (fun e => foldRule_stepsLe costModel e) imports) 2

/-- A borrow that replaces a call with one `&mut` argument never takes more steps than the call.
Its body takes the steps of the callee's body, which runs in mode `split` in both, and the borrow
costs `costModel.ref` and the selectors of its place, which the call's arguments also cost. -/
theorem refBody_stepsLe (costModel : CostModel) {varTypes ps os : List Ty} {r u : Ty}
    {body : Exp fnSigs ps (.pair r (.tup os))} {args : RArgs varTypes ps os} {rb : RefBody fnSigs varTypes r}
    (h : refBody body args = some rb) (n : String) (req : Env ps → Prop) (k : Exp fnSigs (r :: varTypes) u) :
    (rb.borrow k).StepsLe costModel (.callRefB n req body args k) := by
  intro oracle calleeSems calleeCosts hb env w
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, hom, b, hsb, b', hb', h⟩ := h
  split at h
  · cases h
    have g := args.oneMut?_good om hom
    obtain ⟨t, hos, p, substMap⟩ := om
    subst hos
    simp only [RefBody.borrow, Exp.exec, List.isEmpty_cons, Bool.not_false, Hb.of, ite_true]
    rw [Exp.retail_steps oracle costModel b _ hb', Exp.subst_steps oracle costModel body substMap b g.inj hsb .split _ _ (g.rel env)]
    have hv := Exp.retail_denote (calleeSems := calleeSems) oracle b _ hb' (.cons (p.get env) env) w
    rw [Exp.subst_denote oracle body substMap b g.inj hsb _ _ (g.rel env)] at hv
    simp only [Exp.exec_val, Exp.exec_world, hv, g.back, untupV, cast_eq]
    have hc : costModel.ref + p.depth * costModel.place ≤ costModel.call + args.cost costModel := by
      have h1 := Nat.mul_le_mul_right costModel.place (show p.depth ≤ args.depth from g.depth)
      have h2 := Nat.mul_le_mul_right costModel.ref g.refs
      simp only [RArgs.cost]; omega
    omega
  · cases h

/-- `inline` never adds steps when its fold never does. The inlined body takes the steps of the
callee's body run in the call's mode, which are at most those of the body run in the mode that
copies, by `Exp.mkOk`. -/
theorem inlineRuleWith_stepsLe (costModel : CostModel) {fold : Pass} (hfold : fold.StepsOk costModel)
    (nl : List String) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : (inlineRuleWith fold nl e).StepsLe costModel e := by
  intro oracle calleeSems calleeCosts hb env w
  cases e <;> simp only [inlineRuleWith] <;> try exact Nat.le_refl _
  case callRefB n req body args k =>
    split; · exact Nat.le_refl _
    split
    · rename_i h; exact refBody_stepsLe costModel h n req k oracle _ _ hb env w
    · exact Nat.le_refl _
  rename_i n args body
  split; · exact Nat.le_refl _
  cases h : body.subst (Sub.args args) with
  | none => exact Nat.le_refl _
  | some b =>
    simp only
    split
    · rename_i hc
      refine Nat.le_trans (hfold b oracle _ _ hb env w) ?_
      rw [Exp.subst_steps oracle costModel body _ _ (Sub.args_inj args) h hb _ _ (Sub.args_rel args env) w]
      have := body.exec_steps_le_copy (calleeSems := calleeSems) (calleeCosts := calleeCosts) oracle costModel hb (fun _ => by simp only [Bool.and_eq_true] at hc; exact hc.2) (args.denote env) w
      simp only [Exp.exec]
      omega
    · exact Nat.le_refl _

/-- Every reactor step of `q` takes at most the steps of the same reactor step of `p`. -/
def _root_.Millipede.Program.PathLe (costModel : CostModel) (q p : Program) : Prop :=
  ∀ oracle k, q.stepSteps oracle costModel k ≤ p.stepSteps oracle costModel k

theorem _root_.Millipede.Program.PathLe.refl (costModel : CostModel) (p : Program) : p.PathLe costModel p :=
  fun _ _ => Nat.le_refl _

theorem _root_.Millipede.Program.PathLe.trans {costModel : CostModel} {r q p : Program}
    (h₁ : r.PathLe costModel q) (h₂ : q.PathLe costModel p) : r.PathLe costModel p :=
  fun oracle k => Nat.le_trans (h₁ oracle k) (h₂ oracle k)

/-- The mode of the step is never `split`. -/
theorem _root_.Millipede.Program.stepHb_ne_split (p : Program) : p.stepHb ≠ .split := by
  unfold Program.stepHb; split <;> simp

/-- A pass that never adds steps, applied to both bodies of a program, gives a program whose
reactor steps take at most the steps of the original's, when the step keeps its mode or the
original copies its root. -/
theorem Pass.onProg_pathLe {costModel : CostModel} {P : Pass} (hP : P.StepsOk costModel) (p : Program)
    (hhb : (P.onProg p).stepHb = p.stepHb ∨ p.stepHb = .copy) : (P.onProg p).PathLe costModel p := by
  intro oracle k
  cases k with
  | zero => exact hP p.init oracle .nil .nil .copy .nil World.init
  | succ j =>
    have hrun : (P.onProg p).run oracle j = p.run oracle j :=
      Sim.run_with (fun oracle => P.denote oracle _) (fun oracle => P.denote oracle _) oracle j
    simp only [Program.stepSteps, hrun]
    rcases hhb with h | h
    · rw [h]; exact hP p.step oracle _ _ _ _ _
    · rw [h]
      refine Nat.le_trans (Exp.exec_steps_le_copy oracle costModel _ _ (fun hs => absurd hs ((P.onProg p).stepHb_ne_split)) _ _) ?_
      exact hP p.step oracle _ _ _ _ _

/-! ## The mode of the step

A program's step runs in mode `whole 0` when every tail of it is the root variable, and otherwise
in the mode that copies its value. Every pass keeps a tail variable, so an optimised step runs in
the mode of the original or the original copies its value. -/

/-- `substMap` maps variable `x` to variable `y`. -/
def Sub.TailTo {varTypes scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (x y : Nat) : Prop :=
  ∀ {u : Ty} (m : Mem u varTypes), m.idx = x → ∃ m' : Mem u scopeTypes, substMap.atomOf m = some (.var m') ∧ m'.idx = y

theorem Sub.TailTo.lift {varTypes scopeTypes : List Ty} {substMap : Sub varTypes scopeTypes} {x y : Nat} (h : substMap.TailTo x y) (s : Ty) :
    (substMap.lift s).TailTo (x + 1) (y + 1) := by
  intro u m hm
  cases m with
  | here => simp [Mem.idx] at hm
  | there m =>
    obtain ⟨m', h1, h2⟩ := h m (by simpa [Mem.idx] using hm)
    exact ⟨.there m', by simp [Sub.lift, h1, Atom.shift], by simp [Mem.idx, h2]⟩

theorem Sub.under_tailTo {varTypes : List Ty} {s : Ty} (h : Option (Atom varTypes s)) (x : Nat) :
    (Sub.under h).TailTo (x + 1) x := by
  intro u m hm
  cases m with
  | here => simp [Mem.idx] at hm
  | there m => exact ⟨m, rfl, by simpa [Mem.idx] using hm⟩

theorem _root_.Millipede.Exp.subst_tailVar {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (e' : Exp fnSigs scopeTypes t) (x y : Nat), substMap.TailTo x y →
      e.subst substMap = some e' → e.tailVar x = true → e'.tailVar y = true := by
  induction e <;> intro scopeTypes substMap e' x y hσ h ht <;>
    simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    (try simp only [Exp.tailVar, Bool.and_eq_true, reduceCtorEq] at ht)
  case atom a =>
    cases a with
    | lit => simp [Exp.tailVar] at ht
    | var m =>
      obtain ⟨a', ha, rfl⟩ := h
      obtain ⟨m', h1, h2⟩ := hσ m (by simpa [Exp.tailVar] using ht)
      simp only [Atom.subst, h1, Option.some.injEq] at ha
      subst ha; simp [Exp.tailVar, h2]
  all_goals first
    | (simp [Exp.tailVar] at ht; done)
    | grind [Exp.tailVar, Sub.TailTo.lift]

/-- The pass keeps every tail variable: when every tail of a term is variable `x`, every tail of
the result is. -/
def Pass.KeepsTail (P : Pass) : Prop :=
  ∀ {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (x : Nat), e.tailVar x = true → (P.run e).tailVar x = true

theorem Pass.buO_keepsTail {R : Pass} (h : R.KeepsTail) (imports : List String) :
    (Pass.buO imports R).KeepsTail := by
  intro fnSigs varTypes t e
  show ∀ x, e.tailVar x = true → (e.buO imports R.run).tailVar x = true
  induction e
  all_goals intro x hx
  all_goals rw [Exp.buO]
  all_goals apply h
  all_goals (try simp only [Exp.tailVar, Bool.and_eq_true] at hx ⊢)
  all_goals grind

theorem Pass.bu_keepsTail {R : Pass} (h : R.KeepsTail) : (Pass.bu R).KeepsTail := fun e x hx => by
  have := Pass.buO_keepsTail h [] e x hx
  simp only [Pass.buO, Exp.buO_nil] at this
  exact this

theorem Pass.comp_keepsTail {P Q : Pass} (hP : P.KeepsTail) (hQ : Q.KeepsTail) :
    (P.comp Q).KeepsTail := fun e x hx => hQ _ x (hP e x hx)

theorem Pass.iter_keepsTail {P : Pass} (hP : P.KeepsTail) : ∀ n, (P.iter n).KeepsTail
  | 0 => hP
  | n + 1 => Pass.comp_keepsTail hP (Pass.iter_keepsTail hP n)

theorem instOr_tailVar {varTypes : List Ty} {s t : Ty} (v : s.carrier) (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t)
    (x : Nat) (hk : k.tailVar (x + 1) = true) (hd : d.tailVar x = true) :
    (instOr v k d).tailVar x = true := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact hd
  | some k' => exact Exp.subst_tailVar k _ _ _ _ (Sub.under_tailTo _ x) h hk

theorem foldNode_keepsTail : foldNode.KeepsTail := by
  intro fnSigs varTypes t e x hx
  show (foldRule e).tailVar x = true
  unfold foldRule; split
  · rename_i b _ _; simp only [Exp.tailVar, Bool.and_eq_true] at hx; cases b <;> simp [hx]
  · split
    · exact instOr_tailVar _ _ _ x (by simpa [Exp.tailVar] using hx) hx
    · exact hx
  · rename_i r _ _
    simp only [Exp.tailVar, Bool.and_eq_true] at hx
    cases r <;> exact instOr_tailVar _ _ _ x (by simp [hx]) (by simp [Exp.tailVar, hx])
  · simp only [Exp.tailVar, Bool.and_eq_true] at hx
    split <;> exact instOr_tailVar _ _ _ x (by simp [hx]) (by simp [Exp.tailVar, hx])
  · exact hx

theorem dceNode_keepsTail : dceNode.KeepsTail := by
  intro fnSigs varTypes t e x hx
  show (dceRule e).tailVar x = true
  cases e <;> simp only [dceRule] <;> try exact hx
  split
  · cases h : Exp.subst (Sub.under none) _ with
    | none => exact hx
    | some k => exact Exp.subst_tailVar _ _ _ _ _ (Sub.under_tailTo _ x) h hx
  · exact hx

theorem strengthNode_keepsTail : strengthNode.KeepsTail := by
  intro fnSigs varTypes t e x hx
  cases e <;> first | exact hx | simp [Exp.tailVar] at hx

theorem inlineNode_keepsTail (fold : Pass) (nl : List String) : (inlineNode fold nl).KeepsTail := by
  intro fnSigs varTypes t e x hx
  cases e <;> first | exact hx | simp [Exp.tailVar] at hx
  simp only [inlineNode, inlineRuleWith]
  split; · exact hx
  split
  · rename_i rb _; obtain ⟨_, _, _⟩ := rb; exact hx
  · exact hx

/-- The step of a program rewritten by a pass that keeps tail variables runs in the original's
mode, or the original copies its value. -/
theorem Pass.onProg_stepHb {P : Pass} (hP : P.KeepsTail) (p : Program) :
    (P.onProg p).stepHb = p.stepHb ∨ p.stepHb = .copy := by
  unfold Program.stepHb
  cases h : p.step.tailVar 0
  · exact .inr rfl
  · exact .inl (by simp [Pass.onProg, hP _ 0 h])

/-! ## The optimiser -/

/-- A pass whose results never take more steps and keep tail variables. -/
def Pass.PathOk (costModel : CostModel) (P : Pass) : Prop := P.StepsOk costModel ∧ P.KeepsTail

/-- An applied pass gives a program whose reactor steps take at most the original's steps. -/
theorem Pass.apply_pathLe {costModel : CostModel} {frameModel : FrameModel} {P : Pass} (hP : P.PathOk costModel)
    (p : Program) : (P.apply costModel frameModel p).PathLe costModel p := by
  unfold Pass.apply; split
  · exact Pass.onProg_pathLe hP.1 p (Pass.onProg_stepHb hP.2 p)
  · exact Program.PathLe.refl costModel p

theorem applyAll_pathLe (costModel : CostModel) (frameModel : FrameModel) :
    ∀ (Ps : List Pass), (∀ P ∈ Ps, P.PathOk costModel) → ∀ p, (applyAll costModel frameModel Ps p).PathLe costModel p
  | [], _, p => Program.PathLe.refl costModel p
  | P :: Ps, h, p => (applyAll_pathLe costModel frameModel Ps (fun Q hQ => h Q (.tail _ hQ)) _).trans
      (Pass.apply_pathLe (h P (.head _)) p)

theorem rounds_pathLe (costModel : CostModel) (frameModel : FrameModel) (Ps : List Pass) (h : ∀ P ∈ Ps, P.PathOk costModel) :
    ∀ (n : Nat) (p : Program), (rounds costModel frameModel Ps n p).PathLe costModel p
  | 0, p => Program.PathLe.refl costModel p
  | n + 1, p => (rounds_pathLe costModel frameModel Ps h n _).trans (applyAll_pathLe costModel frameModel Ps h p)

theorem dcePass_stepsOk (costModel : CostModel) : dcePass.StepsOk costModel :=
  Pass.bu_stepsOk (fun e => dceRule_stepsLe costModel e)

theorem strengthPass_stepsOk (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) : strengthPass.StepsOk costModel :=
  Pass.bu_stepsOk (fun e => strengthRule_stepsLe costModel hcostModel e)

theorem inlinePass_stepsOk (costModel : CostModel) (nl : List String) : (inlinePass nl).StepsOk costModel :=
  Pass.bu_stepsOk (fun e => inlineRuleWith_stepsLe costModel (foldPass_stepsOk costModel) nl e)

/-! ## `shortc` -/

section
variable {varTypes : List Ty}

theorem atomW_bool_le (hb : Hb) : hb.atomW Ty.bool ≤ 1 := by
  cases hb <;> simp [Hb.atomW]

/-- The hypotheses on the bound term `b` of a short circuit: a run in any mode takes at most the
steps of a run that copies its value, and a conditional and a literal take at most a `let`, a
primitive and the steps of `b`. -/
def ScLow (oracle : Oracle) (calleeSems : FEnv fnSigs) (calleeCosts : CostEnv fnSigs) (costModel : CostModel) {s : Ty} (b : Exp fnSigs varTypes s) : Prop :=
  (∀ hb env w, (b.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (b.exec oracle calleeSems costModel calleeCosts .copy env w).steps) ∧
    ∀ env w, costModel.ite + costModel.atom + costModel.word ≤ costModel.let_ + costModel.prim + (b.exec oracle calleeSems costModel calleeCosts .copy env w).steps

section
variable (oracle : Oracle) (costModel : CostModel) {s : Ty} {b : Exp fnSigs varTypes s} (hl : ScLow oracle calleeSems calleeCosts costModel b)
  (h₁ : costModel.ite ≤ costModel.let_ + costModel.prim)
include hl h₁

theorem scPrim?_steps {ps : List Ty} {r : Ty} {p : Prim ps r} {args : Args (s :: varTypes) ps}
    {h : Exp fnSigs varTypes r} (hh : scPrim? b p args = some h) (hb : Hb) (env : Env varTypes) (w : World) :
    (h.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ costModel.let_ + (b.exec oracle calleeSems costModel calleeCosts .copy env w).steps + p.cost costModel := by
  have hw := Nat.mul_le_mul_right costModel.word (atomW_bool_le hb)
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLow oracle calleeSems calleeCosts costModel b →
      ((Exp.ite ab.1 (.atom (.lit true)) ab.2).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
        costModel.let_ + (b.exec oracle calleeSems costModel calleeCosts .copy env w).steps + Prim.or.cost costModel) ?_
    intro b a a' ha hl
    have := hl.1 hb env w
    have := hl.2 env w
    simp only [Exp.exec, Prim.cost]
    split <;> dsimp only <;> omega
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLow oracle calleeSems calleeCosts costModel b →
      ((Exp.ite ab.1 ab.2 (.atom (.lit false))).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
        costModel.let_ + (b.exec oracle calleeSems costModel calleeCosts .copy env w).steps + Prim.and.cost costModel) ?_
    intro b a a' ha hl
    have := hl.1 hb env w
    have := hl.2 env w
    simp only [Exp.exec, Prim.cost]
    split <;> dsimp only <;> omega
  · cases hh

theorem scBody_steps (hbw : ∀ env w, (b.denote oracle calleeSems env w).2 = w) {t : Ty} {e₂ : Exp fnSigs (s :: varTypes) t}
    {e' : Exp fnSigs varTypes t} (he : scBody b e₂ = some e') (hb : Hb) (env : Env varTypes) (w : World) :
    (e'.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ ((Exp.let_ b e₂).exec oracle calleeSems costModel calleeCosts hb env w).steps := by
  have hw := hbw env w
  have hr : (Sub.under (none : Option (Atom varTypes s))).Rel (.cons (b.denote oracle calleeSems env w).1 env) env :=
    under_rel_none _ _
  unfold scBody at he
  split at he
  · have := scPrim?_steps oracle costModel hl h₁ he hb env w
    simp only [Exp.exec]
    omega
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    have := scPrim?_steps oracle costModel hl h₁ hh .copy env w
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, scPrim?_denote oracle hh hbw]
    rw [Exp.subst_steps oracle costModel _ _ _ (Sub.skip_inj _ _) hk _ _ _ (Sub.skip_rel _ (b.denote oracle calleeSems env w).1 _), hw,
      Exp.exec_steps_up oracle costModel _ hb.up]
    omega
  · split at he
    · rename_i c' k' hc' hk
      have hcd := Atom.subst_denote hc' hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.exec, Exp.exec_val, Exp.exec_world, hcd]
        rw [Exp.subst_steps oracle costModel _ _ _ (Sub.skip_inj _ _) hk _ _ _ (Sub.skip_rel _ (b.denote oracle calleeSems env w).1 _),
          Exp.exec_steps_up oracle costModel _ hb.up]
        simp only [hw]
        split <;> (try simp only [Hb.up]) <;>
          (try rw [Exp.subst_steps oracle costModel _ _ _ under_inj_none hx _ _ _ hr]) <;>
          (try rw [Exp.subst_denote oracle _ _ _ under_inj_none hx _ _ hr]) <;> omega
    · cases he
  · split at he
    · rename_i c' hc'
      have hcd := Atom.subst_denote hc' hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.exec, Exp.exec_val, Exp.exec_world, hcd, hw]
        split <;> (try rw [Exp.subst_steps oracle costModel _ _ _ under_inj_none hx _ _ _ hr]) <;>
          (try rw [Exp.exec_steps_up oracle costModel _ hb]) <;> dsimp only <;> omega
    · cases he
  · cases he

end

theorem scOp_mkOk {t : Ty} (e : Exp fnSigs varTypes t) (h : e.scOp = true) : e.mkOk = true := by
  induction e <;> simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h <;>
    simp only [Exp.mkOk, Bool.and_eq_true]
  case let_ ih₁ ih₂ => exact ih₂ h.2
  case ite e₁ e₂ ih₁ ih₂ =>
    exact ⟨h.1.elim (fun h => by cases e₁ <;> simp_all [Exp.isAtom, Exp.mkOk]) ih₁,
      h.2.elim (fun h => by cases e₂ <;> simp_all [Exp.isAtom, Exp.mkOk]) ih₂⟩

/-- A run of a term that `Exp.scOp` admits takes at least a primitive's steps or a conditional's
and an atom's. -/
theorem scOp_steps (oracle : Oracle) (costModel : CostModel) (hd : costModel.prim ≤ costModel.div) {t : Ty} (e : Exp fnSigs varTypes t)
    (h : e.scOp = true) : ∀ env w, min costModel.prim (costModel.ite + costModel.atom) ≤ (e.exec oracle calleeSems costModel calleeCosts .copy env w).steps := by
  induction e <;> intro env w <;>
    simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h
  case prim p args => simp only [Exp.exec]; cases p <;> simp [Prim.cost] <;> omega
  case let_ e₁ e₂ ih₁ ih₂ =>
    have := ih₂ h.2 (.cons (e₁.exec oracle calleeSems costModel calleeCosts .copy env w).val env) (e₁.exec oracle calleeSems costModel calleeCosts .copy env w).world
    simp only [Exp.exec, Hb.up]; omega
  case ite c e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.exec]
    split
    · rcases h.1 with h₁ | h₁
      · cases e₁ <;> simp_all [Exp.isAtom, Exp.exec] <;> omega
      · have := ih₁ h₁ env w; dsimp only; omega
    · rcases h.2 with h₂ | h₂
      · cases e₂ <;> simp_all [Exp.isAtom, Exp.exec] <;> omega
      · have := ih₂ h₂ env w; dsimp only; omega

/-- `shortc` never adds steps under a cost model that `scCostOk` admits. -/
theorem scRule_stepsLe (costModel : CostModel) (hcostModel : scCostOk costModel = true) {t : Ty} (e : Exp fnSigs varTypes t) :
    (scRule e).StepsLe costModel e := by
  simp only [scCostOk, Bool.and_eq_true, decide_eq_true_eq] at hcostModel
  obtain ⟨⟨⟨hd, h₁⟩, h₂⟩, h₃⟩ := hcostModel
  intro oracle calleeSems calleeCosts hb env w
  unfold scRule; split
  · rename_i e₁ e₂
    split
    · rename_i ho
      cases h : scBody e₁ e₂ with
      | none => exact Nat.le_refl _
      | some e' =>
        refine scBody_steps oracle costModel ⟨fun hb env w => ?_, fun env w => ?_⟩ h₁ (e₁.scOp_world oracle ho) h hb
          env w
        · exact e₁.exec_steps_le_copy oracle costModel hb (fun _ => scOp_mkOk e₁ ho) env w
        · have := scOp_steps (calleeSems := calleeSems) (calleeCosts := calleeCosts) oracle costModel hd e₁ ho env w
          omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem scBody_tailVar {s t : Ty} {b : Exp fnSigs varTypes s} {e₂ : Exp fnSigs (s :: varTypes) t} {e' : Exp fnSigs varTypes t}
    (he : scBody b e₂ = some e') (x : Nat) (ht : e₂.tailVar (x + 1) = true) :
    e'.tailVar x = true := by
  have hσ := Sub.TailTo.lift (Sub.under_tailTo (varTypes := varTypes) (s := s) none x)
  unfold scBody at he
  split at he
  · simp [Exp.tailVar] at ht
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    simp only [Exp.tailVar] at ht ⊢; exact Exp.subst_tailVar _ _ _ _ _ (hσ _) hk ht
  · split at he
    · rename_i c' k' hc hk
      split at he <;> cases he <;> (simp only [Exp.tailVar] at ht ⊢; exact Exp.subst_tailVar _ _ _ _ _ (hσ _) hk ht)
    · cases he
  · split at he
    · split at he <;> cases he <;> rename_i hsub <;>
        simp only [Exp.tailVar, Bool.and_eq_true] at ht ⊢ <;>
        exact ⟨by first | exact Exp.subst_tailVar _ _ _ _ _ (Sub.under_tailTo none x) hsub ht.1 | exact ht.1,
          by first | exact Exp.subst_tailVar _ _ _ _ _ (Sub.under_tailTo none x) hsub ht.2 | exact ht.2⟩
    · cases he
  · cases he

theorem scNode_keepsTail : scNode.KeepsTail := by
  intro fnSigs varTypes t e x hx
  show (scRule e).tailVar x = true
  unfold scRule; split
  · rename_i e₁ e₂
    split
    · cases h : scBody e₁ e₂ with
      | none => exact hx
      | some e' => exact scBody_tailVar h x hx
    · exact hx
  · exact hx

theorem scPass_stepsOk (costModel : CostModel) (hcostModel : scCostOk costModel = true) : scPass.StepsOk costModel :=
  Pass.iter_stepsOk (Pass.bu_stepsOk (fun e => scRule_stepsLe costModel hcostModel e)) 1

/-- Every registered pass that leaves the bodies of the callees `imports` as they are never adds
steps and keeps tail variables, when a division costs at least another primitive. Each is its
node rule applied by `Exp.buO`, so its laws are the node rule's. -/
theorem registryO_pathOk (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div)
    (nl imports : List String) :
    (inlinePassO imports nl).PathOk costModel ∧ (foldPassO imports).PathOk costModel ∧
      (dcePassO imports).PathOk costModel ∧ (strengthPassO imports).PathOk costModel ∧
      (scCostOk costModel = true → (scPassO imports).PathOk costModel) :=
  ⟨⟨Pass.buO_stepsOk (fun e => inlineRuleWith_stepsLe costModel (foldPassO_stepsOk costModel imports) nl e) imports,
      Pass.buO_keepsTail (inlineNode_keepsTail _ nl) imports⟩,
    ⟨foldPassO_stepsOk costModel imports, Pass.iter_keepsTail (Pass.buO_keepsTail foldNode_keepsTail imports) 2⟩,
    ⟨Pass.buO_stepsOk (fun e => dceRule_stepsLe costModel e) imports, Pass.buO_keepsTail dceNode_keepsTail imports⟩,
    ⟨Pass.buO_stepsOk (fun e => strengthRule_stepsLe costModel hcostModel e) imports,
      Pass.buO_keepsTail strengthNode_keepsTail imports⟩,
    fun hc => ⟨Pass.iter_stepsOk (Pass.buO_stepsOk (fun e => scRule_stepsLe costModel hc e) imports) 1,
      Pass.iter_keepsTail (Pass.buO_keepsTail scNode_keepsTail imports) 1⟩⟩

end

/-- Every registered pass never adds steps and keeps tail variables, when a division costs at
least another primitive. -/
theorem registry_pathOk (costModel : CostModel) (hcostModel : costModel.prim ≤ costModel.div) :
    ∀ (nl imports : List String), ∀ P ∈ registry nl imports, P.costOk costModel = true → P.PathOk costModel := by
  intro nl imports P hP hc
  cases imports with
  | nil =>
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact ⟨inlinePass_stepsOk costModel nl, Pass.bu_keepsTail (inlineNode_keepsTail _ nl)⟩
    · exact ⟨foldPass_stepsOk costModel, Pass.iter_keepsTail (Pass.bu_keepsTail foldNode_keepsTail) 2⟩
    · exact ⟨dcePass_stepsOk costModel, Pass.bu_keepsTail dceNode_keepsTail⟩
    · exact ⟨strengthPass_stepsOk costModel hcostModel, Pass.bu_keepsTail strengthNode_keepsTail⟩
    · exact ⟨scPass_stepsOk costModel hc, Pass.iter_keepsTail (Pass.bu_keepsTail scNode_keepsTail) 1⟩
  | cons i is =>
    have h := registryO_pathOk costModel hcostModel nl (i :: is)
    simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2 hc

/-- The optimised program's reactor steps take at most the source's steps, when a division costs
at least another primitive. -/
theorem Config.optimize_pathLe (o : Config) (costModel : CostModel) (frameModel : FrameModel) (hcostModel : costModel.prim ≤ costModel.div)
    (p : Program) {imports : List String} : (o.optimize costModel frameModel p imports).PathLe costModel p := by
  unfold Config.optimize; split
  · exact Program.PathLe.refl costModel p
  · refine rounds_pathLe costModel frameModel _ (fun P hP => ?_) _ p
    obtain ⟨hP, hc⟩ := List.mem_filter.mp hP
    exact registry_pathOk costModel hcostModel o.noInline imports P (List.mem_filter.mp hP).1 hc

end Millipede.Opt

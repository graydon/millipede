module

public import Millipede.Opt.Config

@[expose] public section

/-!
# The steps of a rewritten term

`Exp.StepsLe κ e' e` says that every run of `e'` takes at most the steps that the run of `e` from
the same environment takes in the instrumented semantics, in every mode. A pass whose rewrite at
one node has this property keeps it when applied everywhere bottom-up, by `bu_stepsLe`,
since a node's steps are its own constant plus its children's steps, and a child's value, which
the rest of the node runs with, is unchanged. `Exp.subst_steps` says that a substituted term takes
exactly the steps of the original, because substitution keeps every construct and every place
selector.

Each pass has this property, `strength` when a division costs at least another primitive and
`shortc` under the cost models that `scCostOk` admits, which are the only ones it runs under. A program's step runs in a mode that depends on whether its tails are all the root
variable, and every pass keeps such a tail variable. So an applied pass, and the optimiser as a
whole, gives a program each of whose reactor steps takes at most the steps of the source's
(`Config.optimize_pathLe`).

## Theorem map

`Config.optimize_pathLe` is the headline: the optimised program's reactor steps take no more
steps than the source's. It rests on `rounds_pathLe`, `applyAll_pathLe` and `Pass.apply_pathLe`,
and those on `registry_pathOk`, which collects for each pass that it keeps a tail variable
(`foldPass_keepsTail` and its kin) and that its rule takes no more steps (`foldPass_stepsOk`
and its kin). The rule lemmas rest on `bu_stepsLe`, which lifts a rule's bound to `Exp.bu`, and
on `Exp.subst_steps`, which says that substitution keeps the steps.
-/

namespace Millipede.Opt

open Millipede

/-- Every run of `e'` takes at most the steps of the run of `e` from the same environment and world,
in every mode. -/
def _root_.Millipede.Exp.StepsLe (κ : CostModel) {Γ : List Ty} {t : Ty} (e' e : Exp [] Γ t) : Prop :=
  ∀ (ω : Oracle) (hb : Hb) (env : Env Γ) (w : World),
    (e'.exec ω .nil κ .nil hb env w).steps ≤ (e.exec ω .nil κ .nil hb env w).steps

theorem _root_.Millipede.Exp.StepsLe.refl (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp [] Γ t) :
    e.StepsLe κ e := fun _ _ _ _ => Nat.le_refl _

theorem _root_.Millipede.Exp.StepsLe.trans {κ : CostModel} {Γ : List Ty} {t : Ty}
    {e'' e' e : Exp [] Γ t} (h₁ : e''.StepsLe κ e') (h₂ : e'.StepsLe κ e) : e''.StepsLe κ e :=
  fun ω hb env w => Nat.le_trans (h₁ ω hb env w) (h₂ ω hb env w)

theorem _root_.Millipede.Out.ext' {α : Type} {a b : Out α} (h₁ : a.val = b.val)
    (h₂ : a.world = b.world) (h₃ : a.steps = b.steps) : a = b := by
  cases a; cases b; simp_all

/-! ## Substitution keeps the steps -/

section
variable {Γ Δ : List Ty} {σ : Sub Γ Δ}

theorem _root_.Millipede.Place.subst_depth {t : Ty} {p : Place Γ t} {p' : Place Δ t}
    (h : p.subst σ = some p') : p'.depth = p.depth := by
  induction p <;>
    simp only [Place.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Place.depth]

theorem _root_.Millipede.Guard.subst_depth {g : Guard Γ} {g' : Guard Δ} (h : g.subst σ = some g') :
    g'.depth = g.depth := by
  cases g with
  | valid p hc =>
    simp only [Guard.subst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p', hp, h⟩ := h
    split at h
    · cases h; simp only [Guard.depth]; exact Place.subst_depth hp
    · cases h

theorem _root_.Millipede.RArgs.subst_cost (κ : CostModel) {ps os : List Ty} {as : RArgs Γ ps os}
    {as' : RArgs Δ ps os} (h : as.subst σ = some as') : as'.cost κ = as.cost κ := by
  have : as'.depth = as.depth ∧ as'.refs = as.refs ∧ as'.ownWords = as.ownWords := by
    induction as <;>
      simp only [RArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
      grind [RArgs.depth, RArgs.refs, RArgs.ownWords, Place.subst_depth]
  simp only [RArgs.cost, this]

theorem _root_.Millipede.EArgs.subst_cost (κ : CostModel) {ps : List ExtParam} {as : EArgs Γ ps}
    {as' : EArgs Δ ps} (h : as.subst σ = some as') : as'.cost κ = as.cost κ := by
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
  simp only [EArgs.cost, this]

end

/-- A substituted term takes exactly the steps of the original, in every mode, when the
environments are related by the substitution. -/
theorem _root_.Millipede.Exp.subst_steps {Φ : List FSig} {S : FEnv Φ} {C : CostEnv Φ} (ω : Oracle)
    (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp Φ Γ t) :
    ∀ {Δ : List Ty} (σ : Sub Γ Δ) (e' : Exp Φ Δ t), σ.Inj → e.subst σ = some e' →
      ∀ (hb : Hb) (env : Env Γ) (env' : Env Δ), σ.Rel env env' → ∀ w,
        (e'.exec ω S κ C hb env' w).steps = (e.exec ω S κ C hb env w).steps := by
  induction e
  all_goals intro Δ σ e' hσ h hb env env' hr w
  all_goals simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  case atom => obtain ⟨a, ha, rfl⟩ := h; rfl
  case let_ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, ih₁ _ _ hσ ha _ _ _ hr,
      Exp.subst_denote ω _ _ _ hσ ha _ _ hr]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case ite ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Atom.subst_denote hc hr]
    split <;> simp only [ih₁ _ _ hσ ha _ _ _ hr, ih₂ _ _ hσ hb' _ _ _ hr]
  case prim => obtain ⟨a, ha, rfl⟩ := h; rfl
  case callB => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Args.subst_denote ha hr]
  case call => obtain ⟨a, ha, rfl⟩ := h; rfl
  case callRef ih =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, RArgs.subst_cost κ ha, RArgs.subst_denote ha hr]
    rw [ih _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _)]
  case ok => obtain ⟨a, ha, rfl⟩ := h; rfl
  case err => obtain ⟨a, ha, rfl⟩ := h; rfl
  case match_ ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Atom.subst_denote hc hr]
    split <;> simp only [ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case ext => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, EArgs.subst_cost κ ha]
  case extMut ih =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, EArgs.subst_cost κ ha, EArgs.subst_call ha hr]
    rw [ih _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (EArgs.subst_fill hσ ha hr hr _) _)]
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
      ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), Exp.subst_denote ω _ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (hr.lift _)]
  case borrowMut ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Place.subst_depth hp, Place.subst_get hp hr,
      ih₁ _ _ (hσ.lift _) ha _ _ _ (hr.lift _), Exp.subst_denote ω _ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _)]
  case callRefB ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, RArgs.subst_cost κ ha, RArgs.subst_denote ha hr]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _)]
  case guard => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Guard.subst_depth ha]
  case loop Γ₀ ts₀ s₀ u₀ n cs₀ a₀ c₀ b₀ k₀ ihc ihb ihk =>
    obtain ⟨cs, hcs, a, ha, c, hc, b, hb', k, hk, rfl⟩ := h
    have hr2 : ∀ (i : UInt64) (st : s₀.carrier × (Ty.tup ts₀).carrier), ((σ.lift s₀).lift Ty.usize).Rel (.cons i (.cons st.1 (cs₀.set env st.2)))
        (.cons i (.cons st.1 (cs.set env' st.2))) := fun i st =>
      Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _
    have hcf : (fun i (st : _ × _) w => c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => c₀.exec ω S κ C .copy (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w
      refine Out.ext' ?_ ?_ (ihc _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ _ (hr2 i st) _)
      · rw [Exp.exec_val, Exp.exec_val, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
      · rw [Exp.exec_world, Exp.exec_world, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
    have hbf : ∀ hb₀, (fun i (st : _ × _) w => b.exec ω S κ C hb₀ (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => b₀.exec ω S κ C hb₀ (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      intro hb₀
      funext i st w
      refine Out.ext' ?_ ?_ (ihb _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ _ (hr2 i st) _)
      · rw [Exp.exec_val, Exp.exec_val, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ (hr2 i st)]
      · rw [Exp.exec_world, Exp.exec_world, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb' _ _ (hr2 i st)]
    simp only [Exp.exec, hcf, hbf, Atom.subst_denote ha hr, Carry.subst_get hcs hr]
    rw [ihk _ _ (hσ.lift _) hk _ _ _ (Sub.Rel.lift (Carry.subst_set hσ hcs hr _) _)]

/-! ## Bottom-up rewriting keeps a bound on the steps -/

/-- A loop whose condition and body give the same values and worlds in at most the same steps
takes at most the same steps. -/
theorem loopExec_steps_mono {σ : Type} (κ : CostModel) (c c' : UInt64 → σ → World → Out Bool)
    (b b' : UInt64 → σ → World → Out σ)
    (hc : ∀ i a w, (c' i a w).val = (c i a w).val ∧ (c' i a w).world = (c i a w).world ∧
      (c' i a w).steps ≤ (c i a w).steps)
    (hb : ∀ i a w, (b' i a w).val = (b i a w).val ∧ (b' i a w).world = (b i a w).world ∧
      (b' i a w).steps ≤ (b i a w).steps) :
    ∀ n i acc w, (loopExec κ c' b' n i acc w).val = (loopExec κ c b n i acc w).val ∧
      (loopExec κ c' b' n i acc w).world = (loopExec κ c b n i acc w).world ∧
      (loopExec κ c' b' n i acc w).steps ≤ (loopExec κ c b n i acc w).steps := by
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
bottom-up, gives a term that never takes more steps than the original, under one function and
cost environment. -/
theorem bu_stepsLe_of {Φ : List FSig} {S : FEnv Φ} {C : CostEnv Φ} (ω : Oracle) (κ : CostModel)
    (f : ∀ {Γ : List Ty} {t : Ty}, Exp Φ Γ t → Exp Φ Γ t)
    (hf : ∀ {Γ : List Ty} {t : Ty} (e : Exp Φ Γ t) (env : Env Γ) (w : World),
      (f e).denote ω S env w = e.denote ω S env w)
    (hR : ∀ {Γ : List Ty} {t : Ty} (e : Exp Φ Γ t) (hb : Hb) (env : Env Γ) (w : World),
      ((f e).exec ω S κ C hb env w).steps ≤ (e.exec ω S κ C hb env w).steps)
    {Γ : List Ty} {t : Ty} (e : Exp Φ Γ t) : ∀ (hb : Hb) (env : Env Γ) (w : World),
      ((e.bu f).exec ω S κ C hb env w).steps ≤ (e.exec ω S κ C hb env w).steps := by
  induction e
  all_goals intro hb env w
  all_goals rw [Exp.bu]
  all_goals refine Nat.le_trans (hR _ hb env w) ?_
  case loop Γ₀ ts₀ s₀ u₀ n cs init c b k ihc ihb ihk =>
    have hl := loopExec_steps_mono { κ with iter := κ.iter + s₀.words * κ.word }
      (fun i st w => c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (c.bu f).exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => b.exec ω S κ C (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (b.bu f).exec ω S κ C (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i a w => ⟨by simp only [Exp.exec_val, bu_denote_of ω f hf],
        by simp only [Exp.exec_world, bu_denote_of ω f hf], ihc _ _ _⟩)
      (fun i a w => ⟨by simp only [Exp.exec_val, bu_denote_of ω f hf],
        by simp only [Exp.exec_world, bu_denote_of ω f hf], ihb _ _ _⟩) n 0 (init.denote env, cs.get env) w
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [Exp.exec, h1, h2]
    exact Nat.add_le_add (Nat.add_le_add_left h3 _) (ihk _ _ _)
  all_goals simp only [Exp.exec, Exp.exec_val, Exp.exec_world, bu_denote_of ω f hf]
  all_goals (try split) <;> grind

/-- A rule whose result never takes more steps than its input, applied everywhere bottom-up,
gives a term that never takes more steps than the original. -/
theorem bu_stepsLe (R : Pass) (κ : CostModel)
    (hR : ∀ {Γ : List Ty} {t : Ty} (e : Exp [] Γ t), (R.run e).StepsLe κ e) {Γ : List Ty} {t : Ty}
    (e : Exp [] Γ t) : (e.bu R.run).StepsLe κ e :=
  fun ω => bu_stepsLe_of ω κ R.run (R.denote ω) (fun e => hR e ω) e

/-! ## Modes -/

/-- The steps of a run in mode `whole x` do not depend on `x`. -/
theorem _root_.Millipede.Exp.exec_steps_whole {Φ : List FSig} {S : FEnv Φ} {C : CostEnv Φ}
    (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Φ Γ t) : ∀ (x y : Nat) (env : Env Γ) (w : World),
      (e.exec ω S κ C (.whole x) env w).steps = (e.exec ω S κ C (.whole y) env w).steps := by
  induction e
  all_goals intro x y env w
  all_goals simp only [Exp.exec, Hb.up, Hb.atomW, Hb.mkW]
  all_goals (try split) <;> grind

/-- A run in mode `whole x`, or in mode `split` when the term's tail constructors allow it, takes
at most the steps of a run that copies its value. -/
theorem _root_.Millipede.Exp.exec_steps_le_copy {Φ : List FSig} {S : FEnv Φ} {C : CostEnv Φ}
    (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Φ Γ t) : ∀ (hb : Hb), (hb = .split → e.mkOk = true) → ∀ (env : Env Γ) (w : World),
      (e.exec ω S κ C hb env w).steps ≤ (e.exec ω S κ C .copy env w).steps := by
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
theorem _root_.Millipede.Exp.exec_steps_up {Φ : List FSig} {S : FEnv Φ} {C : CostEnv Φ}
    (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Φ Γ t) (hb : Hb) (env : Env Γ) (w : World) :
    (e.exec ω S κ C hb.up env w).steps = (e.exec ω S κ C hb env w).steps := by
  cases hb <;> simp only [Hb.up]
  exact e.exec_steps_whole ω κ _ _ env w

/-- A scope with its binder substituted by `Sub.under` takes the steps of the scope run with the
binder's value. -/
theorem subst_under_steps (ω : Oracle) (κ : CostModel) {Γ : List Ty} {s t : Ty}
    {h : Option (Atom Γ s)} (hh : ∀ y, h ≠ some (.var y)) {k : Exp [] (s :: Γ) t} {k' : Exp [] Γ t}
    (hk : k.subst (Sub.under h) = some k') (env : Env Γ) (v : s.carrier)
    (hv : ∀ a, h = some a → a.denote env = v) (hb : Hb) (w : World) :
    (k'.exec ω .nil κ .nil hb env w).steps = (k.exec ω .nil κ .nil hb.up (.cons v env) w).steps := by
  rw [Exp.exec_steps_up]
  exact Exp.subst_steps ω κ k _ _ (Sub.under_inj hh) hk hb _ _ (Sub.under_rel hv) w

/-! ## The rules -/

/-- `dce` never adds steps. -/
theorem dceRule_stepsLe (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp [] Γ t) :
    (dceRule e).StepsLe κ e := by
  intro ω hb env w
  cases e <;> simp only [dceRule] <;> try exact Nat.le_refl _
  rename_i e₁ e₂
  split
  · rename_i hp
    cases h : e₂.subst (Sub.under none) with
    | none => exact Nat.le_refl _
    | some k =>
      simp only [Option.getD_some, Exp.exec, Exp.exec_val, Exp.exec_world, Exp.pure_world ω e₁ hp]
      rw [subst_under_steps ω κ (by simp) h env (e₁.denote ω .nil env w).1 (by simp) hb w]
      omega
  · exact Nat.le_refl _

/-- `strength` never adds steps when a division costs at least another primitive. -/
theorem strengthRule_stepsLe (κ : CostModel) (hκ : κ.prim ≤ κ.div) {Γ : List Ty} {t : Ty}
    (e : Exp [] Γ t) : (strengthRule e).StepsLe κ e := by
  intro ω hb env w
  cases e with
  | prim p args =>
    cases p <;> simp only [strengthRule, strengthPrim] <;> try exact Nat.le_refl _
    all_goals split <;> simp [Exp.exec, Prim.cost, hκ]
  | _ => exact Nat.le_refl _

/-! ## Passes and programs -/

/-- Every result of the pass takes at most the steps of its input, from every environment. -/
def Pass.StepsOk (κ : CostModel) (P : Pass) : Prop :=
  ∀ {Γ : List Ty} {t : Ty} (e : Exp [] Γ t), (P.run e).StepsLe κ e

theorem Pass.bu_stepsOk {κ : CostModel} {R : Pass} (h : R.StepsOk κ) : (Pass.bu R).StepsOk κ :=
  fun e => bu_stepsLe R κ h e

theorem Pass.comp_stepsOk {κ : CostModel} {P Q : Pass} (hP : P.StepsOk κ) (hQ : Q.StepsOk κ) :
    (P.comp Q).StepsOk κ := fun e => (hQ _).trans (hP e)

theorem Pass.iter_stepsOk {κ : CostModel} {P : Pass} (hP : P.StepsOk κ) :
    ∀ n, (P.iter n).StepsOk κ
  | 0 => hP
  | n + 1 => Pass.comp_stepsOk hP (Pass.iter_stepsOk hP n)

/-! ## `fold` and `inline` -/

/-- The arm `instOr v k d` takes at most the steps of `d` when `k` run with the binder's value
does. -/
theorem instOr_steps (ω : Oracle) (κ : CostModel) {Γ : List Ty} {s t : Ty} (v : s.carrier)
    (k : Exp [] (s :: Γ) t) (d : Exp [] Γ t) (hb : Hb) (env : Env Γ) (w : World)
    (hd : (k.exec ω .nil κ .nil hb.up (.cons v env) w).steps ≤ (d.exec ω .nil κ .nil hb env w).steps) :
    ((instOr v k d).exec ω .nil κ .nil hb env w).steps ≤ (d.exec ω .nil κ .nil hb env w).steps := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact Nat.le_refl _
  | some k' =>
    rw [Option.getD_some, subst_under_steps ω κ (by simp) h env v (by intro a ha; cases ha; rfl) hb w]
    exact hd

/-- `fold` never adds steps. -/
theorem foldRule_stepsLe (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp [] Γ t) :
    (foldRule e).StepsLe κ e := by
  intro ω hb env w
  unfold foldRule; split
  · rename_i b _ _; cases b <;> simp [Exp.exec, Atom.denote]
  · rename_i e₁ e₂
    split
    · rename_i v hv
      refine instOr_steps ω κ _ _ _ hb env w ?_
      simp only [Exp.exec, Exp.exec_val, Exp.exec_world, Exp.litVal?_denote hv]
      omega
    · exact Nat.le_refl _
  · rename_i r _ _
    cases r <;> refine instOr_steps ω κ _ _ _ hb env w ?_ <;> simp only [Exp.exec, Atom.denote] <;>
      omega
  · rename_i v sp _ _
    split <;> rename_i h <;> refine instOr_steps ω κ _ _ _ hb env w ?_ <;>
      simp only [Exp.exec, Atom.denote, h] <;> omega
  · exact Nat.le_refl _

theorem foldPass_stepsOk (κ : CostModel) : foldPass.StepsOk κ :=
  Pass.iter_stepsOk (Pass.bu_stepsOk (fun e => foldRule_stepsLe κ e)) 2

/-- A borrow that replaces a call with one `&mut` argument never takes more steps than the call.
Its body takes the steps of the callee's body, which runs in mode `split` in both, and the borrow
costs `κ.ref` and the selectors of its place, which the call's arguments also cost. -/
theorem refBody_stepsLe (κ : CostModel) {Γ ps os : List Ty} {r u : Ty}
    {body : Exp [] ps (.pair r (.tup os))} {args : RArgs Γ ps os} {rb : RefBody Γ r}
    (h : refBody body args = some rb) (n : String) (req : Env ps → Prop) (k : Exp [] (r :: Γ) u) :
    (rb.borrow k).StepsLe κ (.callRefB n req body args k) := by
  intro ω hb env w
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, hom, b, hsb, b', hb', h⟩ := h
  split at h
  · cases h
    have g := args.oneMut?_good om hom
    obtain ⟨t, hos, p, σ⟩ := om
    subst hos
    simp only [RefBody.borrow, Exp.exec, List.isEmpty_cons, Bool.not_false, Hb.of, ite_true]
    rw [Exp.retail_steps ω κ b _ hb', Exp.subst_steps ω κ body σ b g.inj hsb .split _ _ (g.rel env)]
    have hv := Exp.retail_denote ω b _ hb' (.cons (p.get env) env) w
    rw [Exp.subst_denote ω body σ b g.inj hsb _ _ (g.rel env)] at hv
    simp only [Exp.exec_val, Exp.exec_world, hv, g.back, untupV, cast_eq]
    have hc : κ.ref + p.depth * κ.place ≤ κ.call + args.cost κ := by
      have h1 := Nat.mul_le_mul_right κ.place (show p.depth ≤ args.depth from g.depth)
      have h2 := Nat.mul_le_mul_right κ.ref g.refs
      simp only [RArgs.cost]; omega
    omega
  · cases h

/-- `inline` never adds steps. The inlined body takes the steps of the callee's body run in the
call's mode, which are at most those of the body run in the mode that copies, by `Exp.mkOk`. -/
theorem inlineRule_stepsLe (κ : CostModel) (nl : List String) {Γ : List Ty} {t : Ty}
    (e : Exp [] Γ t) : (inlineRule nl e).StepsLe κ e := by
  intro ω hb env w
  cases e <;> simp only [inlineRule] <;> try exact Nat.le_refl _
  case callRefB n req body args k =>
    split; · exact Nat.le_refl _
    split
    · rename_i h; exact refBody_stepsLe κ h n req k ω hb env w
    · exact Nat.le_refl _
  rename_i n args body
  split; · exact Nat.le_refl _
  cases h : body.subst (Sub.args args) with
  | none => exact Nat.le_refl _
  | some b =>
    simp only
    split
    · rename_i hc
      refine Nat.le_trans (foldPass_stepsOk κ b ω hb env w) ?_
      rw [Exp.subst_steps ω κ body _ _ (Sub.args_inj args) h hb _ _ (Sub.args_rel args env) w]
      have := body.exec_steps_le_copy (S := .nil) (C := .nil) ω κ hb (fun _ => by simp only [Bool.and_eq_true] at hc; exact hc.2) (args.denote env) w
      simp only [Exp.exec]
      omega
    · exact Nat.le_refl _

/-- Every reactor step of `q` takes at most the steps of the same reactor step of `p`. -/
def _root_.Millipede.Program.PathLe (κ : CostModel) (q p : Program) : Prop :=
  ∀ ω k, q.stepSteps ω κ k ≤ p.stepSteps ω κ k

theorem _root_.Millipede.Program.PathLe.refl (κ : CostModel) (p : Program) : p.PathLe κ p :=
  fun _ _ => Nat.le_refl _

theorem _root_.Millipede.Program.PathLe.trans {κ : CostModel} {r q p : Program}
    (h₁ : r.PathLe κ q) (h₂ : q.PathLe κ p) : r.PathLe κ p :=
  fun ω k => Nat.le_trans (h₁ ω k) (h₂ ω k)

/-- The mode of the step is never `split`. -/
theorem _root_.Millipede.Program.stepHb_ne_split (p : Program) : p.stepHb ≠ .split := by
  unfold Program.stepHb; split <;> simp

/-- A pass that never adds steps, applied to both bodies of a program, gives a program whose
reactor steps take at most the steps of the original's, when the step keeps its mode or the
original copies its root. -/
theorem Pass.onProg_pathLe {κ : CostModel} {P : Pass} (hP : P.StepsOk κ) (p : Program)
    (hhb : (P.onProg p).stepHb = p.stepHb ∨ p.stepHb = .copy) : (P.onProg p).PathLe κ p := by
  intro ω k
  cases k with
  | zero => exact hP p.init ω .copy .nil World.init
  | succ j =>
    have hrun : (P.onProg p).run ω j = p.run ω j :=
      Sim.run_with (fun ω => P.denote ω _) (fun ω => P.denote ω _) ω j
    simp only [Program.stepSteps, hrun]
    rcases hhb with h | h
    · rw [h]; exact hP p.step ω _ _ _
    · rw [h]
      refine Nat.le_trans (Exp.exec_steps_le_copy ω κ _ _ (fun hs => absurd hs ((P.onProg p).stepHb_ne_split)) _ _) ?_
      exact hP p.step ω _ _ _

/-! ## The mode of the step

A program's step runs in mode `whole 0` when every tail of it is the root variable, and otherwise
in the mode that copies its value. Every pass keeps a tail variable, so an optimised step runs in
the mode of the original or the original copies its value. -/

/-- `σ` maps variable `x` to variable `y`. -/
def Sub.TailTo {Γ Δ : List Ty} (σ : Sub Γ Δ) (x y : Nat) : Prop :=
  ∀ {u : Ty} (m : Mem u Γ), m.idx = x → ∃ m' : Mem u Δ, σ.f m = some (.var m') ∧ m'.idx = y

theorem Sub.TailTo.lift {Γ Δ : List Ty} {σ : Sub Γ Δ} {x y : Nat} (h : σ.TailTo x y) (s : Ty) :
    (σ.lift s).TailTo (x + 1) (y + 1) := by
  intro u m hm
  cases m with
  | here => simp [Mem.idx] at hm
  | there m =>
    obtain ⟨m', h1, h2⟩ := h m (by simpa [Mem.idx] using hm)
    exact ⟨.there m', by simp [Sub.lift, h1, Atom.shift], by simp [Mem.idx, h2]⟩

theorem Sub.under_tailTo {Γ : List Ty} {s : Ty} (h : Option (Atom Γ s)) (x : Nat) :
    (Sub.under h).TailTo (x + 1) x := by
  intro u m hm
  cases m with
  | here => simp [Mem.idx] at hm
  | there m => exact ⟨m, rfl, by simpa [Mem.idx] using hm⟩

theorem _root_.Millipede.Exp.subst_tailVar {Γ : List Ty} {t : Ty} (e : Exp [] Γ t) :
    ∀ {Δ : List Ty} (σ : Sub Γ Δ) (e' : Exp [] Δ t) (x y : Nat), σ.TailTo x y →
      e.subst σ = some e' → e.tailVar x = true → e'.tailVar y = true := by
  induction e <;> intro Δ σ e' x y hσ h ht <;>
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
  ∀ {Γ : List Ty} {t : Ty} (e : Exp [] Γ t) (x : Nat), e.tailVar x = true → (P.run e).tailVar x = true

theorem Pass.bu_keepsTail {R : Pass} (h : R.KeepsTail) : (Pass.bu R).KeepsTail := by
  intro Γ t e
  show ∀ x, e.tailVar x = true → (e.bu R.run).tailVar x = true
  induction e
  fmem_nil
  all_goals intro x hx
  all_goals rw [Exp.bu]
  all_goals apply h
  all_goals (try simp only [Exp.tailVar, Bool.and_eq_true] at hx ⊢)
  all_goals grind

theorem Pass.comp_keepsTail {P Q : Pass} (hP : P.KeepsTail) (hQ : Q.KeepsTail) :
    (P.comp Q).KeepsTail := fun e x hx => hQ _ x (hP e x hx)

theorem Pass.iter_keepsTail {P : Pass} (hP : P.KeepsTail) : ∀ n, (P.iter n).KeepsTail
  | 0 => hP
  | n + 1 => Pass.comp_keepsTail hP (Pass.iter_keepsTail hP n)

theorem instOr_tailVar {Γ : List Ty} {s t : Ty} (v : s.carrier) (k : Exp [] (s :: Γ) t) (d : Exp [] Γ t)
    (x : Nat) (hk : k.tailVar (x + 1) = true) (hd : d.tailVar x = true) :
    (instOr v k d).tailVar x = true := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact hd
  | some k' => exact Exp.subst_tailVar k _ _ _ _ (Sub.under_tailTo _ x) h hk

theorem foldPass_keepsTail : foldPass.KeepsTail := by
  refine Pass.iter_keepsTail (Pass.bu_keepsTail ?_) 2
  intro Γ t e x hx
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

theorem dcePass_keepsTail : dcePass.KeepsTail := by
  refine Pass.bu_keepsTail ?_
  intro Γ t e x hx
  show (dceRule e).tailVar x = true
  cases e <;> simp only [dceRule] <;> try exact hx
  split
  · cases h : Exp.subst (Sub.under none) _ with
    | none => exact hx
    | some k => exact Exp.subst_tailVar _ _ _ _ _ (Sub.under_tailTo _ x) h hx
  · exact hx

theorem strengthPass_keepsTail : strengthPass.KeepsTail := by
  refine Pass.bu_keepsTail ?_
  intro Γ t e x hx
  cases e <;> first | exact hx | simp [Exp.tailVar] at hx

theorem inlinePass_keepsTail (nl : List String) : (inlinePass nl).KeepsTail := by
  refine Pass.bu_keepsTail ?_
  intro Γ t e x hx
  cases e <;> first | exact hx | simp [Exp.tailVar] at hx
  dsimp only
  simp only [inlineRule]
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
def Pass.PathOk (κ : CostModel) (P : Pass) : Prop := P.StepsOk κ ∧ P.KeepsTail

/-- An applied pass gives a program whose reactor steps take at most the original's steps. -/
theorem Pass.apply_pathLe {κ : CostModel} {φ : FrameModel} {P : Pass} (hP : P.PathOk κ)
    (p : Program) : (P.apply κ φ p).PathLe κ p := by
  unfold Pass.apply; split
  · exact Pass.onProg_pathLe hP.1 p (Pass.onProg_stepHb hP.2 p)
  · exact Program.PathLe.refl κ p

theorem applyAll_pathLe (κ : CostModel) (φ : FrameModel) :
    ∀ (Ps : List Pass), (∀ P ∈ Ps, P.PathOk κ) → ∀ p, (applyAll κ φ Ps p).PathLe κ p
  | [], _, p => Program.PathLe.refl κ p
  | P :: Ps, h, p => (applyAll_pathLe κ φ Ps (fun Q hQ => h Q (.tail _ hQ)) _).trans
      (Pass.apply_pathLe (h P (.head _)) p)

theorem rounds_pathLe (κ : CostModel) (φ : FrameModel) (Ps : List Pass) (h : ∀ P ∈ Ps, P.PathOk κ) :
    ∀ (n : Nat) (p : Program), (rounds κ φ Ps n p).PathLe κ p
  | 0, p => Program.PathLe.refl κ p
  | n + 1, p => (rounds_pathLe κ φ Ps h n _).trans (applyAll_pathLe κ φ Ps h p)

theorem dcePass_stepsOk (κ : CostModel) : dcePass.StepsOk κ :=
  Pass.bu_stepsOk (fun e => dceRule_stepsLe κ e)

theorem strengthPass_stepsOk (κ : CostModel) (hκ : κ.prim ≤ κ.div) : strengthPass.StepsOk κ :=
  Pass.bu_stepsOk (fun e => strengthRule_stepsLe κ hκ e)

theorem inlinePass_stepsOk (κ : CostModel) (nl : List String) : (inlinePass nl).StepsOk κ :=
  Pass.bu_stepsOk (fun e => inlineRule_stepsLe κ nl e)

/-! ## `shortc` -/

section
variable {Γ : List Ty}

theorem atomW_bool_le (hb : Hb) : hb.atomW Ty.bool ≤ 1 := by
  cases hb <;> simp [Hb.atomW]

/-- The hypotheses on the bound term `b` of a short circuit: a run in any mode takes at most the
steps of a run that copies its value, and a conditional and a literal take at most a `let`, a
primitive and the steps of `b`. -/
def ScLow (ω : Oracle) (κ : CostModel) {s : Ty} (b : Exp [] Γ s) : Prop :=
  (∀ hb env w, (b.exec ω .nil κ .nil hb env w).steps ≤ (b.exec ω .nil κ .nil .copy env w).steps) ∧
    ∀ env w, κ.ite + κ.atom + κ.word ≤ κ.let_ + κ.prim + (b.exec ω .nil κ .nil .copy env w).steps

section
variable (ω : Oracle) (κ : CostModel) {s : Ty} {b : Exp [] Γ s} (hl : ScLow ω κ b)
  (h₁ : κ.ite ≤ κ.let_ + κ.prim)
include hl h₁

theorem scPrim?_steps {ps : List Ty} {r : Ty} {p : Prim ps r} {args : Args (s :: Γ) ps}
    {h : Exp [] Γ r} (hh : scPrim? b p args = some h) (hb : Hb) (env : Env Γ) (w : World) :
    (h.exec ω .nil κ .nil hb env w).steps ≤ κ.let_ + (b.exec ω .nil κ .nil .copy env w).steps + p.cost κ := by
  have hw := Nat.mul_le_mul_right κ.word (atomW_bool_le hb)
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLow ω κ b →
      ((Exp.ite ab.1 (.atom (.lit true)) ab.2).exec ω .nil κ .nil hb env w).steps ≤
        κ.let_ + (b.exec ω .nil κ .nil .copy env w).steps + Prim.or.cost κ) ?_
    intro b a a' ha hl
    have := hl.1 hb env w
    have := hl.2 env w
    simp only [Exp.exec, Prim.cost]
    split <;> dsimp only <;> omega
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hl
    refine scArgs?_elim hab (fun b _ ab => ScLow ω κ b →
      ((Exp.ite ab.1 ab.2 (.atom (.lit false))).exec ω .nil κ .nil hb env w).steps ≤
        κ.let_ + (b.exec ω .nil κ .nil .copy env w).steps + Prim.and.cost κ) ?_
    intro b a a' ha hl
    have := hl.1 hb env w
    have := hl.2 env w
    simp only [Exp.exec, Prim.cost]
    split <;> dsimp only <;> omega
  · cases hh

theorem scBody_steps (hbw : ∀ env w, (b.denote ω .nil env w).2 = w) {t : Ty} {e₂ : Exp [] (s :: Γ) t}
    {e' : Exp [] Γ t} (he : scBody b e₂ = some e') (hb : Hb) (env : Env Γ) (w : World) :
    (e'.exec ω .nil κ .nil hb env w).steps ≤ ((Exp.let_ b e₂).exec ω .nil κ .nil hb env w).steps := by
  have hw := hbw env w
  have hr : (Sub.under (none : Option (Atom Γ s))).Rel (.cons (b.denote ω .nil env w).1 env) env :=
    under_rel_none _ _
  unfold scBody at he
  split at he
  · have := scPrim?_steps ω κ hl h₁ he hb env w
    simp only [Exp.exec]
    omega
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    have := scPrim?_steps ω κ hl h₁ hh .copy env w
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, scPrim?_denote ω hh hbw]
    rw [Exp.subst_steps ω κ _ _ _ (Sub.skip_inj _ _) hk _ _ _ (Sub.skip_rel _ (b.denote ω .nil env w).1 _), hw,
      Exp.exec_steps_up ω κ _ hb.up]
    omega
  · split at he
    · rename_i c' k' hc' hk
      have hcd := Atom.subst_denote hc' hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.exec, Exp.exec_val, Exp.exec_world, hcd]
        rw [Exp.subst_steps ω κ _ _ _ (Sub.skip_inj _ _) hk _ _ _ (Sub.skip_rel _ (b.denote ω .nil env w).1 _),
          Exp.exec_steps_up ω κ _ hb.up]
        simp only [hw]
        split <;> (try simp only [Hb.up]) <;>
          (try rw [Exp.subst_steps ω κ _ _ _ under_inj_none hx _ _ _ hr]) <;>
          (try rw [Exp.subst_denote ω _ _ _ under_inj_none hx _ _ hr]) <;> omega
    · cases he
  · split at he
    · rename_i c' hc'
      have hcd := Atom.subst_denote hc' hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.exec, Exp.exec_val, Exp.exec_world, hcd, hw]
        split <;> (try rw [Exp.subst_steps ω κ _ _ _ under_inj_none hx _ _ _ hr]) <;>
          (try rw [Exp.exec_steps_up ω κ _ hb]) <;> dsimp only <;> omega
    · cases he
  · cases he

end

theorem scOp_mkOk {t : Ty} (e : Exp [] Γ t) (h : e.scOp = true) : e.mkOk = true := by
  induction e <;> simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h <;>
    simp only [Exp.mkOk, Bool.and_eq_true]
  case let_ ih₁ ih₂ => exact ih₂ h.2
  case ite e₁ e₂ ih₁ ih₂ =>
    exact ⟨h.1.elim (fun h => by cases e₁ <;> simp_all [Exp.isAtom, Exp.mkOk]) ih₁,
      h.2.elim (fun h => by cases e₂ <;> simp_all [Exp.isAtom, Exp.mkOk]) ih₂⟩

/-- A run of a term that `Exp.scOp` admits takes at least a primitive's steps or a conditional's
and an atom's. -/
theorem scOp_steps (ω : Oracle) (κ : CostModel) (hd : κ.prim ≤ κ.div) {t : Ty} (e : Exp [] Γ t)
    (h : e.scOp = true) : ∀ env w, min κ.prim (κ.ite + κ.atom) ≤ (e.exec ω .nil κ .nil .copy env w).steps := by
  induction e <;> intro env w <;>
    simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h
  case prim p args => simp only [Exp.exec]; cases p <;> simp [Prim.cost] <;> omega
  case let_ e₁ e₂ ih₁ ih₂ =>
    have := ih₂ h.2 (.cons (e₁.exec ω .nil κ .nil .copy env w).val env) (e₁.exec ω .nil κ .nil .copy env w).world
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
theorem scRule_stepsLe (κ : CostModel) (hκ : scCostOk κ = true) {t : Ty} (e : Exp [] Γ t) :
    (scRule e).StepsLe κ e := by
  simp only [scCostOk, Bool.and_eq_true, decide_eq_true_eq] at hκ
  obtain ⟨⟨⟨hd, h₁⟩, h₂⟩, h₃⟩ := hκ
  intro ω hb env w
  unfold scRule; split
  · rename_i e₁ e₂
    split
    · rename_i ho
      cases h : scBody e₁ e₂ with
      | none => exact Nat.le_refl _
      | some e' =>
        refine scBody_steps ω κ ⟨fun hb env w => ?_, fun env w => ?_⟩ h₁ (e₁.scOp_world ω ho) h hb
          env w
        · exact e₁.exec_steps_le_copy ω κ hb (fun _ => scOp_mkOk e₁ ho) env w
        · have := scOp_steps ω κ hd e₁ ho env w
          omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem scBody_tailVar {s t : Ty} {b : Exp [] Γ s} {e₂ : Exp [] (s :: Γ) t} {e' : Exp [] Γ t}
    (he : scBody b e₂ = some e') (x : Nat) (ht : e₂.tailVar (x + 1) = true) :
    e'.tailVar x = true := by
  have hσ := Sub.TailTo.lift (Sub.under_tailTo (Γ := Γ) (s := s) none x)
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

theorem scPass_keepsTail : scPass.KeepsTail := by
  refine Pass.iter_keepsTail (Pass.bu_keepsTail ?_) 1
  intro Γ t e x hx
  show (scRule e).tailVar x = true
  unfold scRule; split
  · rename_i e₁ e₂
    split
    · cases h : scBody e₁ e₂ with
      | none => exact hx
      | some e' => exact scBody_tailVar h x hx
    · exact hx
  · exact hx

theorem scPass_stepsOk (κ : CostModel) (hκ : scCostOk κ = true) : scPass.StepsOk κ :=
  Pass.iter_stepsOk (Pass.bu_stepsOk (fun e => scRule_stepsLe κ hκ e)) 1

end

/-- Every registered pass never adds steps and keeps tail variables, when a division costs at
least another primitive. -/
theorem registry_pathOk (κ : CostModel) (hκ : κ.prim ≤ κ.div) :
    ∀ (nl : List String), ∀ P ∈ registry nl, P.costOk κ = true → P.PathOk κ := by
  intro nl
  intro P hP hc
  simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact ⟨inlinePass_stepsOk κ nl, inlinePass_keepsTail nl⟩
  · exact ⟨foldPass_stepsOk κ, foldPass_keepsTail⟩
  · exact ⟨dcePass_stepsOk κ, dcePass_keepsTail⟩
  · exact ⟨strengthPass_stepsOk κ hκ, strengthPass_keepsTail⟩
  · exact ⟨scPass_stepsOk κ hc, scPass_keepsTail⟩

/-- The optimised program's reactor steps take at most the source's steps, when a division costs
at least another primitive. -/
theorem Config.optimize_pathLe (o : Config) (κ : CostModel) (φ : FrameModel) (hκ : κ.prim ≤ κ.div)
    (p : Program) : (o.optimize κ φ p).PathLe κ p := by
  unfold Config.optimize; split
  · exact Program.PathLe.refl κ p
  · refine rounds_pathLe κ φ _ (fun P hP => ?_) _ p
    obtain ⟨hP, hc⟩ := List.mem_filter.mp hP
    exact registry_pathOk κ hκ o.noInline P (List.mem_filter.mp hP).1 hc

end Millipede.Opt

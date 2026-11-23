import Millipede.Opt.Rules

/-!
# The steps of a rewritten term

`Exp.StepsLe κ e' e` says that every run of `e'` takes at most the steps that the run of `e` from
the same environment takes in the instrumented semantics, in every mode. A pass whose rewrite at
one node has this property keeps it when applied everywhere bottom-up, by `Exp.bu_stepsLe`,
since a node's steps are its own constant plus its children's steps, and a child's value, which
the rest of the node runs with, is unchanged. `Exp.subst_steps` says that a substituted term takes
exactly the steps of the original, because substitution keeps every construct and every place
selector.
-/

namespace Millipede.Opt

open Millipede

/-- Every run of `e'` takes at most the steps of the run of `e` from the same environment and world,
in every mode. -/
def _root_.Millipede.Exp.StepsLe (κ : CostModel) {Γ : List Ty} {t : Ty} (e' e : Exp Γ t) : Prop :=
  ∀ (ω : Oracle) (hb : Hb) (env : Env Γ) (w : World),
    (e'.exec ω κ hb env w).steps ≤ (e.exec ω κ hb env w).steps

theorem _root_.Millipede.Exp.StepsLe.refl (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    e.StepsLe κ e := fun _ _ _ _ => Nat.le_refl _

theorem _root_.Millipede.Exp.StepsLe.trans {κ : CostModel} {Γ : List Ty} {t : Ty}
    {e'' e' e : Exp Γ t} (h₁ : e''.StepsLe κ e') (h₂ : e'.StepsLe κ e) : e''.StepsLe κ e :=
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
theorem _root_.Millipede.Exp.subst_steps (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) :
    ∀ {Δ : List Ty} (σ : Sub Γ Δ) (e' : Exp Δ t), σ.Inj → e.subst σ = some e' →
      ∀ (hb : Hb) (env : Env Γ) (env' : Env Δ), σ.Rel env env' → ∀ w,
        (e'.exec ω κ hb env' w).steps = (e.exec ω κ hb env w).steps := by
  induction e <;> intro Δ σ e' hσ h hb env env' hr w <;>
    simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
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
  case call => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Args.subst_denote ha hr]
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
  case callRef ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    simp only [Exp.exec, Exp.exec_val, Exp.exec_world, RArgs.subst_cost κ ha, RArgs.subst_denote ha hr]
    rw [ih₂ _ _ (hσ.lift _) hb' _ _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _)]
  case guard => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.exec, Guard.subst_depth ha]
  case loop Γ₀ ts₀ s₀ u₀ n cs₀ a₀ c₀ b₀ k₀ ihc ihb ihk =>
    obtain ⟨cs, hcs, a, ha, c, hc, b, hb', k, hk, rfl⟩ := h
    have hr2 : ∀ (i : UInt64) (st : s₀.carrier × (Ty.tup ts₀).carrier), ((σ.lift s₀).lift Ty.u64).Rel (.cons i (.cons st.1 (cs₀.set env st.2)))
        (.cons i (.cons st.1 (cs.set env' st.2))) := fun i st =>
      Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _
    have hcf : (fun i (st : _ × _) w => c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => c₀.exec ω κ .copy (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w
      refine Out.ext' ?_ ?_ (ihc _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ _ (hr2 i st) _)
      · rw [Exp.exec_val, Exp.exec_val, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
      · rw [Exp.exec_world, Exp.exec_world, Exp.subst_denote ω _ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (hr2 i st)]
    have hbf : ∀ hb₀, (fun i (st : _ × _) w => b.exec ω κ hb₀ (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => b₀.exec ω κ hb₀ (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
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

/-- A rule whose result never takes more steps than its input, applied everywhere bottom-up,
gives a term that never takes more steps than the original. -/
theorem bu_stepsLe (R : Pass) (κ : CostModel)
    (hR : ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), (R.run e).StepsLe κ e) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : (e.bu R.run).StepsLe κ e := by
  induction e <;> rw [Exp.bu] <;> refine Exp.StepsLe.trans (hR _) ?_ <;> intro ω hb env w
  case loop Γ₀ ts₀ s₀ u₀ n cs init c b k ihc ihb ihk =>
    have hl := loopExec_steps_mono { κ with iter := κ.iter + s₀.words * κ.word }
      (fun i st w => c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (c.bu R.run).exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => b.exec ω κ (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => (b.bu R.run).exec ω κ (Hb.of !ts₀.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i a w => ⟨by simp only [Exp.exec_val, bu_denote], by simp only [Exp.exec_world, bu_denote],
        ihc _ _ _ _⟩)
      (fun i a w => ⟨by simp only [Exp.exec_val, bu_denote], by simp only [Exp.exec_world, bu_denote],
        ihb _ _ _ _⟩) n 0 (init.denote env, cs.get env) w
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [Exp.exec, h1, h2]
    exact Nat.add_le_add (Nat.add_le_add_left h3 _) (ihk _ _ _ _)
  all_goals simp only [Exp.StepsLe] at *
  all_goals simp only [Exp.exec, Exp.exec_val, Exp.exec_world, bu_denote]
  all_goals (try split) <;> grind

/-! ## Modes -/

/-- Every constructor in a tail position of the term, where the term's mode reaches it, has a
first argument no wider than its value, so that handing back the other components in place never
costs more than writing the whole value. -/
def _root_.Millipede.Exp.mkOk : {Γ : List Ty} → {t : Ty} → Exp Γ t → Bool
  | _, _, .mk (ps := ps) (t := t) _ _ => match ps with
    | p :: _ => decide (p.words ≤ t.words)
    | [] => true
  | _, _, .let_ _ e₂ => e₂.mkOk
  | _, _, .ite _ e₁ e₂ => e₁.mkOk && e₂.mkOk
  | _, _, .match_ _ eE eO => eE.mkOk && eO.mkOk
  | _, _, .extMut _ _ k => k.mkOk
  | _, _, .assign _ _ k => k.mkOk
  | _, _, .case _ _ eP eQ => eP.mkOk && eQ.mkOk
  | _, _, .put _ _ _ k => k.mkOk
  | _, _, .take (dflt := _) _ _ k => k.mkOk
  | _, _, .borrowShr _ _ k => k.mkOk
  | _, _, .borrowMut _ _ k => k.mkOk
  | _, _, .callRef _ _ _ _ k => k.mkOk
  | _, _, .loop _ _ _ _ _ k => k.mkOk
  | _, _, _ => true

/-- The steps of a run in mode `whole x` do not depend on `x`. -/
theorem _root_.Millipede.Exp.exec_steps_whole (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ (x y : Nat) (env : Env Γ) (w : World),
      (e.exec ω κ (.whole x) env w).steps = (e.exec ω κ (.whole y) env w).steps := by
  induction e <;> intro x y env w
  all_goals simp only [Exp.exec, Hb.up, Hb.atomW, Hb.mkW]
  all_goals (try split) <;> grind

/-- A run in mode `whole x`, or in mode `split` when the term's tail constructors allow it, takes
at most the steps of a run that copies its value. -/
theorem _root_.Millipede.Exp.exec_steps_le_copy (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ (hb : Hb), (hb = .split → e.mkOk = true) → ∀ (env : Env Γ) (w : World),
      (e.exec ω κ hb env w).steps ≤ (e.exec ω κ .copy env w).steps := by
  induction e <;> intro hb hok env w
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
theorem _root_.Millipede.Exp.exec_steps_up (ω : Oracle) (κ : CostModel) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) (hb : Hb) (env : Env Γ) (w : World) :
    (e.exec ω κ hb.up env w).steps = (e.exec ω κ hb env w).steps := by
  cases hb <;> simp only [Hb.up]
  exact e.exec_steps_whole ω κ _ _ env w

/-- A scope with its binder substituted by `Sub.under` takes the steps of the scope run with the
binder's value. -/
theorem subst_under_steps (ω : Oracle) (κ : CostModel) {Γ : List Ty} {s t : Ty}
    {h : Option (Atom Γ s)} (hh : ∀ y, h ≠ some (.var y)) {k : Exp (s :: Γ) t} {k' : Exp Γ t}
    (hk : k.subst (Sub.under h) = some k') (env : Env Γ) (v : s.carrier)
    (hv : ∀ a, h = some a → a.denote env = v) (hb : Hb) (w : World) :
    (k'.exec ω κ hb env w).steps = (k.exec ω κ hb.up (.cons v env) w).steps := by
  rw [Exp.exec_steps_up]
  exact Exp.subst_steps ω κ k _ _ (Sub.under_inj hh) hk hb _ _ (Sub.under_rel hv) w

/-! ## The rules -/

/-- `dce` never adds steps. -/
theorem dceRule_stepsLe (κ : CostModel) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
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
      rw [subst_under_steps ω κ (by simp) h env (e₁.denote ω env w).1 (by simp) hb w]
      omega
  · exact Nat.le_refl _

/-- `strength` never adds steps when a division costs at least another primitive. -/
theorem strengthRule_stepsLe (κ : CostModel) (hκ : κ.prim ≤ κ.div) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : (strengthRule e).StepsLe κ e := by
  intro ω hb env w
  cases e with
  | prim p args =>
    cases p <;> simp only [strengthRule, strengthPrim] <;> try exact Nat.le_refl _
    all_goals split <;> simp [Exp.exec, Prim.cost, hκ]
  | _ => exact Nat.le_refl _

/-! ## Passes and programs -/

/-- Every result of the pass takes at most the steps of its input, from every environment. -/
def Pass.StepsOk (κ : CostModel) (P : Pass) : Prop :=
  ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), (P.run e).StepsLe κ e

theorem Pass.bu_stepsOk {κ : CostModel} {R : Pass} (h : R.StepsOk κ) : (Pass.bu R).StepsOk κ :=
  fun e => bu_stepsLe R κ h e

theorem Pass.comp_stepsOk {κ : CostModel} {P Q : Pass} (hP : P.StepsOk κ) (hQ : Q.StepsOk κ) :
    (P.comp Q).StepsOk κ := fun e => (hQ _).trans (hP e)

theorem Pass.iter_stepsOk {κ : CostModel} {P : Pass} (hP : P.StepsOk κ) :
    ∀ n, (P.iter n).StepsOk κ
  | 0 => hP
  | n + 1 => Pass.comp_stepsOk hP (Pass.iter_stepsOk hP n)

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

theorem dcePass_stepsOk (κ : CostModel) : dcePass.StepsOk κ :=
  Pass.bu_stepsOk (fun e => dceRule_stepsLe κ e)

theorem strengthPass_stepsOk (κ : CostModel) (hκ : κ.prim ≤ κ.div) : strengthPass.StepsOk κ :=
  Pass.bu_stepsOk (fun e => strengthRule_stepsLe κ hκ e)

end Millipede.Opt

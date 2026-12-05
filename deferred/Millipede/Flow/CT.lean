module

public import Millipede.Flow.Sound

@[expose] public section

/-!
# Constant time at the source

A flow derivation with the ceiling `some b` has every test, `match` and loop condition labelled at
most `b`. When the observer at `o` sees `b`, two runs therefore take the same path through the
term, and `Flows.steps` proves that the instrumented semantics `Exp.exec` (Millipede/Core/Cost.lean)
counts the same number of steps in both: either the endorsers returned different values to the two
runs, or the step counts are equal, for every cost model.

The statement is about the source. A step of `Exp.exec` charges each construct a constant of the
cost model whatever its operands are, so the count depends only on the path taken. The machine
code that the compiler emits is not covered: carrying the statement there needs a proof that the
compiled code's instruction count and memory addresses depend only on the source path and on
public indices, and a machine model that charges a division and a memory access a fixed time.
The checker of `mp flow … constant_time` also refuses secret indices and divisors, which that
proof would need, but no theorem covers them yet.

## Theorem map

`Flows.steps` is proved by induction on the derivation, like `Flows.sound`, whose agreement
lemmas it reuses. Its loop case rests on `loop_steps`, which compares the step counts of two
loop runs that take the same path, through `loopExec_eq`, `loopExec_val` and `loopExec_world`.
`Outcome.and` combines two outcomes about the same pair of endorse logs, and `Exp.exec_val` and
`Exp.exec_world` say that `Exp.exec` computes the value and world of `Exp.denote`.
-/

namespace Millipede.Flow

variable {L : Type} [Lat L] {o : L} {pol : Policy L}

/-- Two outcomes about the same endorse logs combine: either the logs diverged, or they are equal
and both properties hold. -/
theorem Outcome.and {l₁ l₂ : List Entry} {P Q : Prop} (h₁ : Outcome l₁ l₂ P)
    (h₂ : Outcome l₁ l₂ Q) : Outcome l₁ l₂ (P ∧ Q) := by
  rcases h₁ with hd | ⟨he, hp⟩
  · exact .inl hd
  · rcases h₂ with hd | ⟨_, hq⟩
    · exact .inl hd
    · exact .inr ⟨he, hp, hq⟩

@[simp] theorem Exp.exec_val (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hb : Hb) (env : Env varTypes) (w : World) : (e.exec oracle .nil costModel .nil hb env w).val = (e.denote oracle .nil env w).1 :=
  (e.exec_sound oracle costModel hb env w).val

@[simp] theorem Exp.exec_world (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hb : Hb) (env : Env varTypes) (w : World) : (e.exec oracle .nil costModel .nil hb env w).world = (e.denote oracle .nil env w).2 :=
  (e.exec_sound oracle costModel hb env w).world

theorem lo_of_cap {b ℓ : L} (hb : lo o b) (h : capOk (some b) ℓ = true) : lo o ℓ :=
  lo_of_le h hb

/-- Two runs of the instrumented loop driver, in step, count the same steps. -/
theorem loop_steps {σ : Type} (R : σ → σ → Prop) (costModel : CostModel)
    (cE₁ cE₂ : UInt64 → σ → World → Out Bool) (bE₁ bE₂ : UInt64 → σ → World → Out σ)
    (cl₁ cl₂ bl₁ bl₂ : UInt64 → σ → World → List Entry)
    (hc : ∀ i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome (cl₁ i a₁ w₁) (cl₂ i a₂ w₂)
        ((cE₁ i a₁ w₁).val = (cE₂ i a₂ w₂).val ∧ (cE₁ i a₁ w₁).steps = (cE₂ i a₂ w₂).steps ∧
          WAgree o pol (cE₁ i a₁ w₁).world (cE₂ i a₂ w₂).world))
    (hb : ∀ i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome (bl₁ i a₁ w₁) (bl₂ i a₂ w₂)
        (R (bE₁ i a₁ w₁).val (bE₂ i a₂ w₂).val ∧ (bE₁ i a₁ w₁).steps = (bE₂ i a₂ w₂).steps ∧
          WAgree o pol (bE₁ i a₁ w₁).world (bE₂ i a₂ w₂).world)) :
    ∀ n i a₁ a₂ w₁ w₂, R a₁ a₂ → WAgree o pol w₁ w₂ →
      Outcome
        (loopLog (fun i a w => ((cE₁ i a w).val, (cE₁ i a w).world))
          (fun i a w => ((bE₁ i a w).val, (bE₁ i a w).world)) cl₁ bl₁ n i a₁ w₁)
        (loopLog (fun i a w => ((cE₂ i a w).val, (cE₂ i a w).world))
          (fun i a w => ((bE₂ i a w).val, (bE₂ i a w).world)) cl₂ bl₂ n i a₂ w₂)
        ((loopExec costModel cE₁ bE₁ n i a₁ w₁).steps = (loopExec costModel cE₂ bE₂ n i a₂ w₂).steps) := by
  intro n
  induction n with
  | zero => intro i a₁ a₂ w₁ w₂ _ _; exact .of _ rfl
  | succ n ih =>
    intro i a₁ a₂ w₁ w₂ hR hw
    simp only [loopExec, loopLog]
    refine (hc _ _ _ _ _ hR hw).bind fun ⟨hcv, hcs, hcw⟩ => ?_
    rw [hcv]
    cases (cE₂ (UInt64.ofNat i) a₂ w₂).val
    · exact .of _ (by simp only [hcs])
    · refine (hb _ _ _ _ _ hR hcw).bind fun ⟨hbR, hbs, hbw⟩ => ?_
      refine (ih _ _ _ _ _ hbR hbw).mono fun h => ?_
      simp only [hcs, hbs, h]

/-- Two runs of the instrumented loop driver in step agree with the plain driver on the values
and worlds. -/
theorem loopExec_eq {σ : Type} (costModel : CostModel) (cE : UInt64 → σ → World → Out Bool)
    (bE : UInt64 → σ → World → Out σ) :
    ∀ n i a w, ((loopExec costModel cE bE n i a w).val, (loopExec costModel cE bE n i a w).world) =
      loopDenote (fun i a w => ((cE i a w).val, (cE i a w).world))
        (fun i a w => ((bE i a w).val, (bE i a w).world)) n i a w := by
  intro n
  induction n with
  | zero => intro i a w; rfl
  | succ n ih =>
    intro i a w
    simp only [loopExec, loopDenote]
    cases (cE (UInt64.ofNat i) a w).val
    · rfl
    · exact ih _ _ _

theorem loopExec_val {σ : Type} (costModel : CostModel) (cE : UInt64 → σ → World → Out Bool)
    (bE : UInt64 → σ → World → Out σ) (n i : Nat) (a : σ) (w : World) :
    (loopExec costModel cE bE n i a w).val =
      (loopDenote (fun i a w => ((cE i a w).val, (cE i a w).world))
        (fun i a w => ((bE i a w).val, (bE i a w).world)) n i a w).1 :=
  congrArg Prod.fst (loopExec_eq costModel cE bE n i a w)

theorem loopExec_world {σ : Type} (costModel : CostModel) (cE : UInt64 → σ → World → Out Bool)
    (bE : UInt64 → σ → World → Out σ) (n i : Nat) (a : σ) (w : World) :
    (loopExec costModel cE bE n i a w).world =
      (loopDenote (fun i a w => ((cE i a w).val, (cE i a w).world))
        (fun i a w => ((bE i a w).val, (bE i a w).world)) n i a w).2 :=
  congrArg Prod.snd (loopExec_eq costModel cE bE n i a w)

/-- The constant-time claim of `Flows.steps` for the term `e` run in label environment `Λ`: two
runs from agreeing environments and worlds either receive different values from an endorser at
the same position of their endorse logs, or count the same steps. -/
def Flows.StepsCT (oracle₁ oracle₂ : Oracle) (o : L) (pol : Policy L) (costModel : CostModel)
    {varTypes : List Ty} {t : Ty} (Λ : LEnv L varTypes) (e : Exp [] varTypes t) : Prop :=
  ∀ (m : Hb) {e₁ e₂ : Env varTypes} {w₁ w₂ : World}, EnvAgree o Λ e₁ e₂ → WAgree o pol w₁ w₂ →
    Outcome (e.elog pol.endorsers oracle₁ e₁ w₁) (e.elog pol.endorsers oracle₂ e₂ w₂)
      ((e.exec oracle₁ .nil costModel .nil m e₁ w₁).steps = (e.exec oracle₂ .nil costModel .nil m e₂ w₂).steps)

/-- The loop case of `Flows.steps`: a loop whose condition, body and continuation are constant time
is constant time, because the condition and body steps of each iteration are related by
`loop_steps` and the carried state agrees by `loop_agree`. -/
theorem Flows.steps_loop {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂) {b : L}
    (hob : lo o b) (costModel : CostModel) {varTypes ts : List Ty} {s u : Ty} {pc : L}
    {Λ Λi : LEnv L varTypes} {n : Nat} {cs : Carry varTypes ts} {init : Atom varTypes s}
    {c : Exp [] (.usize :: s :: varTypes) .bool}
    {body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))} {k : Exp [] (s :: varTypes) u}
    {ra : RL L s} {rc0 rc : RL L (Ty.tup ts)} {ℓ : L}
    (hinit : ALab Λ init ra) (hcr : CarryRead Λ cs rc0) (hle : RL.Le rc0 rc)
    (hcw : CarryWB Λ cs rc Λi) (hcap : capOk (some b) ℓ = true)
    (hc : Flows pol (some b) (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) c (.whole ℓ))
    (hb : Flows pol (some b) (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) body (.pair ra rc))
    (hra : RL.Le (.whole ℓ) ra) (hrc : RL.Le (.whole ℓ) rc)
    (ihc : Flows.StepsCT oracle₁ oracle₂ o pol costModel (.cons (.whole Lat.bot) (.cons ra Λi)) c)
    (ihb : Flows.StepsCT oracle₁ oracle₂ o pol costModel (.cons (.whole Lat.bot) (.cons ra Λi)) body)
    (ihk : Flows.StepsCT oracle₁ oracle₂ o pol costModel (.cons ra Λi) k) :
    Flows.StepsCT oracle₁ oracle₂ o pol costModel Λ (.loop n cs init c body k) := by
  intro m e₁ e₂ w₁ w₂ he hw
  have hR : ∀ st₁ st₂, RL.Agree o (.pair ra rc) st₁ st₂ →
      ∀ i : UInt64, EnvAgree o (.cons (t := Ty.usize) (.whole Lat.bot) (.cons ra Λi))
        (.cons i (.cons st₁.1 (cs.set e₁ st₁.2))) (.cons i (.cons st₂.1 (cs.set e₂ st₂.2))) :=
    fun st₁ st₂ h i => .cons (RL.Agree.refl _ _) (.cons h.1 (hcw.agree he h.2))
  have hl := lo_of_cap hob hcap
  have hst := loop_steps (o := o) (pol := pol) (RL.Agree o (.pair ra rc))
    { costModel with iter := costModel.iter + s.words * costModel.word }
    (fun i st w => c.exec oracle₁ .nil costModel .nil .copy (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
    (fun i st w => c.exec oracle₂ .nil costModel .nil .copy (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
    (fun i st w => body.exec oracle₁ .nil costModel .nil (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
    (fun i st w => body.exec oracle₂ .nil costModel .nil (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
    (fun i st w => c.elog pol.endorsers oracle₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
    (fun i st w => c.elog pol.endorsers oracle₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
    (fun i st w => body.elog pol.endorsers oracle₁ (.cons i (.cons st.1 (cs.set e₁ st.2))) w)
    (fun i st w => body.elog pol.endorsers oracle₂ (.cons i (.cons st.1 (cs.set e₂ st.2))) w)
    (fun i _ _ _ _ hR' hw' => ((ihc .copy (hR _ _ hR' i) hw').and
      (hc.sound horacle (hR _ _ hR' i) hw')).mono fun ⟨hs, hv, hw''⟩ =>
        ⟨by simpa using hv hl, hs, by simpa using hw''⟩)
    (fun i _ _ _ _ hR' hw' => ((ihb _ (hR _ _ hR' i) hw').and
      (hb.sound horacle (hR _ _ hR' i) hw')).mono fun ⟨hs, hv, hw''⟩ =>
        ⟨by simpa using hv, hs, by simpa using hw''⟩)
    n 0 (init.denote e₁, cs.get e₁) (init.denote e₂, cs.get e₂) w₁ w₂
    ⟨hinit.agree he, hle.agree (hcr.agree he)⟩ hw
  have hag := loop_agree (n := n) horacle hinit hcr hle hcw hc hb hra hrc
    (fun h h' => hc.sound horacle h h')
    (fun h h' => hb.sound horacle h h') he hw
  simp only [Exp.exec_val, Exp.exec_world, Prod.eta] at hst
  simp only [Exp.exec, Exp.elog, loopExec_val, loopExec_world, Exp.exec_val, Exp.exec_world,
    Prod.eta]
  exact (hst.and hag).bind fun ⟨hs, hR', hw'⟩ =>
    (ihk m.up (.cons hR'.1 (hcw.agree he hR'.2)) hw').mono fun h => by
      rw [hs]; exact congrArg _ h

/-- Constant time at the source. For a term with a flow derivation whose tests and loop conditions
are labelled at most `b`, and an observer at `o` who sees `b`, two runs from environments and worlds
that agree for the observer, under oracles that agree for the observer, either receive different
values from an endorser at the same position of their endorse logs, or count the same steps of
`Exp.exec`, for every cost model and mode. -/
theorem Flows.steps {oracle₁ oracle₂ : Oracle} (horacle : OAgree o pol oracle₁ oracle₂) {b : L}
    (hob : lo o b) (costModel : CostModel) {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes}
    {e : Exp [] varTypes t} {r : RL L t} (h : Flows pol (some b) pc Λ e r) :
    ∀ (m : Hb) {e₁ e₂ : Env varTypes} {w₁ w₂ : World}, EnvAgree o Λ e₁ e₂ → WAgree o pol w₁ w₂ →
      Outcome (e.elog pol.endorsers oracle₁ e₁ w₁) (e.elog pol.endorsers oracle₂ e₂ w₂)
        ((e.exec oracle₁ .nil costModel .nil m e₁ w₁).steps = (e.exec oracle₂ .nil costModel .nil m e₂ w₂).steps) := by
  induction h with
  | atom | prim | ok | err | mk | mkFields | mkTup | mkPair | read | guard | ext =>
    intro m e₁ e₂ w₁ w₂ _ _; exact .of _ rfl
  | let_ h₁ _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world]
    exact ((ih₁ .copy he hw).and (h₁.sound horacle he hw)).bind fun ⟨hs, hr, hw'⟩ =>
      (ih₂ m.up (.cons hr he) hw').mono fun h => by omega
  | @ite _ _ _ _ c _ _ _ _ hc hcap _ _ _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    have hce := hc.eq he (lo_of_cap hob hcap)
    simp only [Exp.exec, Exp.elog, hce]
    cases c.denote e₂ <;> dsimp only
    · exact (ih₂ m he hw).mono fun h => by omega
    · exact (ih₁ m he hw).mono fun h => by omega
  | callB hn ha _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, find_none hn, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    exact (ih .copy (ha.agree he) hw).mono fun h => by omega
  | callE hs _ ha _ _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, find_some hs, ↓reduceIte]
    exact (ih .copy (ha.agree he) hw).bind fun h => (Outcome.entry _ _).mono fun _ => by omega
  | @match_ _ _ _ _ _ _ s _ _ _ _ hs hcap _ _ _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    have hse := hs.eq he (lo_of_cap hob hcap)
    simp only [Exp.exec, Exp.elog, hse]
    cases s.denote e₂ <;> dsimp only
    · exact (ih₁ m.up (.cons (fun _ => rfl) he) hw).mono fun h => by omega
    · exact (ih₂ m.up (.cons (fun _ => rfl) he) hw).mono fun h => by omega
  | @case _ _ _ _ _ _ _ s sp _ _ _ _ hs hcap _ _ _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    have hse := hs.eq he (lo_of_cap hob hcap)
    simp only [Exp.exec, Exp.elog, hse]
    cases sp.split (s.denote e₂) <;> dsimp only
    · exact (ih₁ m.up (.cons (fun _ => rfl) he) hw).mono fun h => by omega
    · exact (ih₂ m.up (.cons (fun _ => rfl) he) hw).mono fun h => by omega
  | @extMut _ _ _ _ _ sig args _ _ _ hin hl _ _ hf _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog]
    obtain ⟨h1, h2⟩ := extMut_agree horacle (sig := sig) (args := args) hin hl hf he hw
    exact (ih m.up h1 h2).mono fun h => by omega
  | assign ha hp _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog]
    exact (ih m (hp.agree he (ha.agree he)) hw).mono fun h => by omega
  | put hp hi ha hw' _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog]
    exact (ih m (hw'.agree he fun hl => by
      simp only [hp.agree he hl, hi.eq he hl, ha.eq he hl]) hw).mono fun h => by omega
  | take hp hi hw' _ ih =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog]
    exact (ih m.up (.cons (fun hl => by simp only [hp.agree he hl, hi.eq he hl])
      (hw'.agree he fun hl => by simp only [hp.agree he hl, hi.eq he hl])) hw).mono
      fun h => by omega
  | @borrowShr _ _ _ _ _ _ p _ _ _ _ _ hp hb _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world]
    have he' : EnvAgree o (.cons _ _) (.cons (p.get e₁) e₁) (.cons (p.get e₂) e₂) :=
      .cons (hp.agree he) he
    exact ((ih₁ .copy he' hw).and (hb.sound horacle he' hw)).bind fun ⟨hs, hr, hw'⟩ =>
      (ih₂ m.up (.cons hr he) hw').mono fun h => by omega
  | @borrowMut _ _ _ _ _ _ _ p _ _ _ _ _ _ hp hb hpw _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world]
    have he' : EnvAgree o (.cons _ _) (.cons (p.get e₁) e₁) (.cons (p.get e₂) e₂) :=
      .cons (hp.agree he) he
    exact ((ih₁ .split he' hw).and (hb.sound horacle he' hw)).bind fun ⟨hs, hr, hw'⟩ =>
      (ih₂ m.up (.cons hr.1 (hpw.agree he hr.2)) hw').mono fun h => by omega
  | @borrowMut2 _ _ _ _ _ _ _ p _ _ _ _ _ _ _ _ hp hle hb hpw _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world]
    have hc := hle.agree (hp.agree he)
    have he' : EnvAgree o (.cons _ (.cons _ _)) (.cons (p.get e₁).2 (.cons (p.get e₁).1 e₁))
        (.cons (p.get e₂).2 (.cons (p.get e₂).1 e₂)) := .cons hc.2 (.cons hc.1 he)
    exact ((ih₁ .split he' hw).and (hb.sound horacle he' hw)).bind fun ⟨hs, hr, hw'⟩ =>
      (ih₂ m.up (.cons hr.1 (hpw.agree he hr.2)) hw').mono fun h => by omega
  | @callRefB _ _ os _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn ha hb hwb _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world, find_none hn,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact ((ih₁ (Hb.of !os.isEmpty) (ha.agree he) hw).and (hb.sound horacle (ha.agree he) hw)).bind
      fun ⟨hs, hr, hw'⟩ => (ih₂ m.up (.cons hr.1 (hwb.agree he hr.2)) hw').mono fun h => by omega
  | @callRefE _ _ os _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ ha _ hb hwb _ ih₁ ih₂ =>
    intro m e₁ e₂ w₁ w₂ he hw
    simp only [Exp.exec, Exp.elog, Exp.exec_val, Exp.exec_world, find_some hs, ↓reduceIte]
    refine ((ih₁ (Hb.of !os.isEmpty) (ha.agree he) hw).and (hb.sound horacle (ha.agree he) hw)).bind
      fun ⟨hs, _, hw'⟩ => (Outcome.entry _ _).bind fun heq => ?_
    have hv := eq_of_heq (Sigma.mk.inj heq).2
    exact (ih₂ m.up (.cons (fun _ => by rw [hv]) (hwb.agree he fun _ => by rw [hv])) hw').mono
      fun h => by omega
  | @loop _ ts s _ _ _ Λi n cs init c body _ ra _ rc ℓ _ hinit hcr hle hcw hcap hc hb hra hrc _
      ihc ihb ihk =>
    exact Flows.steps_loop horacle hob costModel hinit hcr hle hcw hcap hc hb hra hrc ihc ihb ihk
  | sub _ _ ih => exact ih

end Millipede.Flow

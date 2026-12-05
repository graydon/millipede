module

public import Millipede.Opt.LibInline
public import Millipede.Opt.Config
public import Millipede.Opt.CostLe

@[expose] public section

/-!
# The Core passes over a library

A module's own functions form a library `FLib importSigs fnSigs`, whose bodies call the imports and
the functions before them by signature. `LibOpt` is the optimiser of such a library: it inlines the
calls of each body whose callee's body the library holds, and then runs its local passes on the
body for a number of rounds. A call of an import names no body in the library, so it is never
inlined, and every local pass treats a call by signature as opaque: `fold` does not evaluate it and
`dce` never drops it, because `Exp.pure` of a call is false. The optimiser therefore reads nothing
of another module's code, and its laws hold at every meaning of the imports.

`FLib.optimize lo L` rewrites the bodies in order, each against the library before it as already
optimised, so a body inlines the optimised bodies of its callees. The optimised library has the
meaning of the source library and is safe where the source is, at every meaning of the imports.
When no local pass adds steps or raises a static bound, each optimised member has at most the
static step bound of its source member, and its body takes at most the source body's steps, each
under its own library's meaning and bounds, at any meaning and bounds of the imports.

## Theorem map

`FLib.optimize_sem`, `FLib.optimize_safe`, `FLib.optimize_cost` and `FLib.optimize_body_steps` are
the headlines. They rest on `FLib.mapP_sem` and
`FLib.mapP_safe`, which lift a body rewrite that sees the rewritten library before the body, and on
`LibOpt.body_sem` and `LibOpt.body_safe`, which combine `inlineBody_sem` and `Exp.inlineL_safe` of
LibInline.lean with `LibOpt.run_denote` and `LibOpt.run_safe`, the laws of the local passes from
`Opt.Pass`. `LibOpt.body_steps` bounds a body's steps from `Exp.inlineL_steps` and
`LibOpt.run_stepsLe`, which rests on `Pass.StepsOk` of each pass (Steps.lean).
`FLib.optimize_cost` bounds each member's charge from `LibOpt.body_cost`, which combines
`Exp.inlineL_cost` with `LibOpt.run_costLe` over `Pass.CostOk` of each pass (CostLe.lean), and
`Exp.cost_mono`. `FLib.optimize_body_steps` combines `LibOpt.body_steps`, `FLib.optimize_sem` and
`FLib.optimize_cost` into a bound on each member's steps against the source library.
-/

namespace Millipede.Opt

open Millipede

/-! ## Passes run in order -/

/-- Runs the passes `Ps` in order on a term. -/
def runPasses (Ps : List Pass) {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    Exp fnSigs varTypes t :=
  Ps.foldl (fun e P => P.run e) e

section
variable (oracle : Oracle) {fnSigs : List FSig} (calleeSems : FEnv fnSigs)

theorem runPasses_denote : ∀ (Ps : List Pass) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World), (runPasses Ps e).denote oracle calleeSems env w = e.denote oracle calleeSems env w
  | [], _, _, _, _, _ => rfl
  | P :: Ps, _, _, e, env, w => (runPasses_denote Ps (P.run e) env w).trans (P.denote oracle e env w)

theorem runPasses_safe : ∀ (Ps : List Pass) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → (runPasses Ps e).safe oracle calleeSems env w
  | [], _, _, _, _, _, h => h
  | P :: Ps, _, _, e, env, w, h => runPasses_safe Ps (P.run e) env w (P.safe oracle e env w h)

end

theorem runPasses_costLe {costModel : CostModel} {fnSigs : List FSig} :
    ∀ (Ps : List Pass), (∀ P ∈ Ps, P.CostOk costModel) →
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t), (runPasses Ps e).CostLe costModel e
  | [], _, _, _, e => Exp.CostLe.refl costModel e
  | P :: Ps, h, _, _, e => (runPasses_costLe Ps (fun Q hQ => h Q (.tail _ hQ)) (P.run e)).trans (h P (.head _) e)

theorem runPasses_stepsLe {costModel : CostModel} {fnSigs : List FSig} :
    ∀ (Ps : List Pass), (∀ P ∈ Ps, P.StepsOk costModel) →
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t), (runPasses Ps e).StepsLe costModel e
  | [], _, _, _, e => Exp.StepsLe.refl costModel e
  | P :: Ps, h, _, _, e => (runPasses_stepsLe Ps (fun Q hQ => h Q (.tail _ hQ)) (P.run e)).trans (h P (.head _) e)

/-! ## The optimiser of one body -/

/-- The optimiser of a library. This is data: the local passes, the number of rounds they run
and whether calls of the library's own functions are inlined. -/
structure LibOpt where
  /-- the local passes, run in order in each round -/
  passes : List Pass
  /-- the number of rounds of the local passes -/
  rounds : Nat
  /-- whether a call of a function whose body the library holds is inlined -/
  inline : Bool

namespace LibOpt

/-- The local passes of `lo`, run `lo.rounds` times. -/
def run (lo : LibOpt) {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    Exp fnSigs varTypes t :=
  lo.rounds.repeat (runPasses lo.passes) e

theorem run_denote (lo : LibOpt) (oracle : Oracle) {fnSigs : List FSig} (calleeSems : FEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) :
    (lo.run e).denote oracle calleeSems env w = e.denote oracle calleeSems env w := by
  unfold run
  induction lo.rounds generalizing e with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, runPasses_denote, ih]

theorem run_safe (lo : LibOpt) (oracle : Oracle) {fnSigs : List FSig} (calleeSems : FEnv fnSigs) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) (h : e.safe oracle calleeSems env w) :
    (lo.run e).safe oracle calleeSems env w := by
  unfold run
  induction lo.rounds generalizing e env w with
  | zero => exact h
  | succ n ih => exact runPasses_safe oracle calleeSems _ _ env w (ih e env w h)

theorem run_stepsLe (lo : LibOpt) {costModel : CostModel} (hP : ∀ P ∈ lo.passes, P.StepsOk costModel)
    {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : (lo.run e).StepsLe costModel e := by
  unfold run
  induction lo.rounds generalizing e with
  | zero => exact Exp.StepsLe.refl costModel e
  | succ n ih => exact (runPasses_stepsLe _ hP _).trans (ih e)

theorem run_costLe (lo : LibOpt) {costModel : CostModel} (hP : ∀ P ∈ lo.passes, P.CostOk costModel)
    {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : (lo.run e).CostLe costModel e := by
  unfold run
  induction lo.rounds generalizing e with
  | zero => exact Exp.CostLe.refl costModel e
  | succ n ih => exact (runPasses_costLe _ hP _).trans (ih e)

variable {importSigs : List FSig}

/-- The body `B` optimised against the library `L` before it: its calls of `L`'s functions inlined
when `lo.inline` holds, and then the local passes run. -/
def body (lo : LibOpt) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) :
    BodyAt fnSigs s :=
  if lo.inline then ⟨fnSigs, FRen.id fnSigs, lo.run (B.term.inlineL L)⟩ else ⟨B.bodySigs, B.fnRen, lo.run B.body⟩

theorem body_true (lo : LibOpt) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s)
    (h : lo.inline = true) : lo.body L B = ⟨fnSigs, FRen.id fnSigs, lo.run (B.term.inlineL L)⟩ := by
  simp [body, h]

theorem body_false (lo : LibOpt) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s)
    (h : lo.inline = false) : lo.body L B = ⟨B.bodySigs, B.fnRen, lo.run B.body⟩ := by
  simp [body, h]

theorem body_sem (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs) {fnSigs : List FSig} {s : FSig}
    (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) :
    (lo.body L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems) := by
  funext env w
  unfold body; split
  · simp only [BodyAt.sem, run_denote, FEnv.pull_id, Exp.inlineL_denote, BodyAt.term, Exp.rename_denote]
  · simp only [BodyAt.sem, run_denote]

theorem body_safe (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs) {fnSigs : List FSig} {s : FSig}
    (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) (hL : L.Safe oracle calleeSems)
    (hB : ∀ env w, s.req env → B.body.safe oracle ((L.sem oracle calleeSems).pull B.fnRen) env w) :
    ∀ env w, s.req env → (lo.body L B).body.safe oracle ((L.sem oracle calleeSems).pull (lo.body L B).fnRen) env w := by
  intro env w hr
  cases hi : lo.inline
  · rw [body_false lo L B hi]; exact run_safe lo oracle _ _ env w (hB env w hr)
  · rw [body_true lo L B hi]
    -- the inlined body, placed in `fnSigs` by the identity renaming
    refine run_safe lo oracle _ _ env w ?_
    simp only [FEnv.pull_id]
    refine Exp.inlineL_safe oracle calleeSems L hL _ env w ?_
    rw [BodyAt.term, Exp.rename_safe]
    exact hB env w hr

/-- An optimised body takes at most the steps of the source body, both run under the meaning and
the static costs of the library before it, when every local pass never adds steps. -/
theorem body_steps (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs) (costModel : CostModel)
    (hP : ∀ P ∈ lo.passes, P.StepsOk costModel) (calleeCosts₀ : CostEnv importSigs) {fnSigs : List FSig} {s : FSig}
    (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s) (hb : Hb) (env : Env s.params) (w : World) :
    ((lo.body L B).body.exec oracle ((L.sem oracle calleeSems).pull (lo.body L B).fnRen) costModel
        ((L.cost costModel calleeCosts₀).pull (lo.body L B).fnRen) hb env w).steps ≤
      (B.body.exec oracle ((L.sem oracle calleeSems).pull B.fnRen) costModel
        ((L.cost costModel calleeCosts₀).pull B.fnRen) hb env w).steps := by
  cases hi : lo.inline
  · rw [body_false lo L B hi]; exact run_stepsLe lo hP _ oracle _ _ hb env w
  · rw [body_true lo L B hi]
    exact Nat.le_trans (run_stepsLe lo hP _ oracle _ _ hb env w)
      (inlineBody_steps oracle calleeSems costModel calleeCosts₀ L B hb env w)

/-- Under the library's static cost environment, the inlined body of a call has at most the
call's static bound, which charges the callee's bound. -/
theorem inlineCall_cost (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs)
    (args : Args varTypes ps) (e : Exp fnSigs varTypes r) (h : inlineCall L m args = some e) (hb : Hb) :
    e.cost costModel (L.cost costModel calleeCosts₀) hb ≤ (Exp.call m args).cost costModel (L.cost costModel calleeCosts₀) hb := by
  obtain ⟨B, hB, hok, hsub⟩ := inlineCall_spec h
  rw [Exp.subst_cost costModel _ _ _ e hsub hb]
  refine Nat.le_trans (B.term.cost_le_copy costModel _ hb (fun _ => hok)) ?_
  rw [BodyAt.term, Exp.rename_cost]
  simp only [Exp.cost, FLib.body_cost costModel L m calleeCosts₀ B hB, CallCost.const]
  omega

/-- Inlining the calls of the library's own functions never raises the static bound under the
library's static cost environment. -/
theorem _root_.Millipede.Exp.inlineL_cost (costModel : CostModel) (calleeCosts₀ : CostEnv importSigs) {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (hb : Hb) :
    (e.inlineL L).cost costModel (L.cost costModel calleeCosts₀) hb ≤ e.cost costModel (L.cost costModel calleeCosts₀) hb := by
  refine bu_cost_of costModel _ (inlineRuleL L) (fun e hb => ?_) e hb
  cases e <;> simp only [inlineRuleL] <;> try exact Nat.le_refl _
  rename_i args m
  cases h : inlineCall L m args with
  | none => exact Nat.le_refl _
  | some e => exact inlineCall_cost costModel calleeCosts₀ L m args e h hb

/-- An optimised body has at most the static bound of the source body, both under the static
costs of the library before it, when every local pass never raises a static bound. -/
theorem body_cost (lo : LibOpt) (costModel : CostModel) (hP : ∀ P ∈ lo.passes, P.CostOk costModel)
    (calleeCosts₀ : CostEnv importSigs) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s)
    (hb : Hb) :
    (lo.body L B).body.cost costModel ((L.cost costModel calleeCosts₀).pull (lo.body L B).fnRen) hb ≤
      B.body.cost costModel ((L.cost costModel calleeCosts₀).pull B.fnRen) hb := by
  cases hi : lo.inline
  · rw [LibOpt.body_false lo L B hi]; exact lo.run_costLe hP _ _ hb
  · rw [LibOpt.body_true lo L B hi]
    -- the inlined body sits in `fnSigs` under the identity renaming
    simp only [CostEnv.pull_id]
    refine Nat.le_trans (lo.run_costLe hP _ _ hb) (Nat.le_trans (Exp.inlineL_cost costModel calleeCosts₀ L _ hb) ?_)
    rw [BodyAt.term, Exp.rename_cost]
    exact Nat.le_refl _

/-- A term over the library `L`, such as a root program's step, optimised by `lo`: its calls of
`L`'s functions inlined when `lo.inline` holds, and then the local passes run. -/
def term (lo : LibOpt) {fnSigs : List FSig} (L : FLib importSigs fnSigs) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : Exp fnSigs varTypes t :=
  lo.run (if lo.inline then e.inlineL L else e)

theorem term_denote (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs) {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) :
    (lo.term L e).denote oracle (L.sem oracle calleeSems) env w = e.denote oracle (L.sem oracle calleeSems) env w := by
  unfold term; rw [run_denote]; split
  · exact Exp.inlineL_denote oracle calleeSems L e env w
  · rfl

end LibOpt

/-! ## The optimiser of a library -/

variable {importSigs : List FSig}

/-- Rewrites every body with `f`, which sees the library before the body as already rewritten. -/
def _root_.Millipede.FLib.mapP
    (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → FLib importSigs fnSigs
  | _, .nil => .nil
  | _, .cons L n s fnRen b => .cons (L.mapP f) n s (f (L.mapP f) ⟨_, fnRen, b⟩).fnRen (f (L.mapP f) ⟨_, fnRen, b⟩).body

/-- A rewrite that keeps each body's meaning under the meaning of the library before it keeps the
meaning of the library. -/
theorem _root_.Millipede.FLib.mapP_sem (oracle : Oracle) (calleeSems : FEnv importSigs)
    (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s)
    (hf : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s),
      (f L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems))
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) : (L.mapP f).sem oracle calleeSems = L.sem oracle calleeSems := by
  induction L with
  | nil => rfl
  | cons L n s fnRen b ih =>
    have h := hf (L.mapP f) ⟨_, fnRen, b⟩
    rw [ih] at h
    simp only [FLib.mapP, FLib.sem, ih]
    exact congrArg (FEnv.cons · (L.sem oracle calleeSems)) h

/-- A rewrite that keeps each body's meaning and, under its precondition, its obligations keeps the
safety of the library. -/
theorem _root_.Millipede.FLib.mapP_safe (oracle : Oracle) (calleeSems : FEnv importSigs)
    (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s)
    (hf : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s),
      (f L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems))
    (hs : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s), L.Safe oracle calleeSems →
      (∀ env w, s.req env → B.body.safe oracle ((L.sem oracle calleeSems).pull B.fnRen) env w) →
      ∀ env w, s.req env → (f L B).body.safe oracle ((L.sem oracle calleeSems).pull (f L B).fnRen) env w)
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) (hL : L.Safe oracle calleeSems) : (L.mapP f).Safe oracle calleeSems := by
  induction L with
  | nil => trivial
  | cons L n s fnRen b ih =>
    have hm := FLib.mapP_sem oracle calleeSems f hf L
    refine ⟨ih hL.1, ?_⟩
    have := hs (L.mapP f) ⟨_, fnRen, b⟩ (ih hL.1) (by rw [hm]; exact hL.2)
    exact this

/-- The library with every body optimised by `lo`, in order, each against the optimised library
before it. -/
def _root_.Millipede.FLib.optimize (lo : LibOpt) {fnSigs : List FSig} (L : FLib importSigs fnSigs) :
    FLib importSigs fnSigs :=
  L.mapP lo.body

/-- The optimised library has the meaning of the source library, at every meaning of the imports. -/
theorem _root_.Millipede.FLib.optimize_sem (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs)
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) : (L.optimize lo).sem oracle calleeSems = L.sem oracle calleeSems :=
  FLib.mapP_sem oracle calleeSems _ (lo.body_sem oracle calleeSems) L

/-- The optimised library meets its obligations wherever the source library does, at every meaning
of the imports. -/
theorem _root_.Millipede.FLib.optimize_safe (lo : LibOpt) (oracle : Oracle) (calleeSems : FEnv importSigs)
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) (hL : L.Safe oracle calleeSems) :
    (L.optimize lo).Safe oracle calleeSems :=
  FLib.mapP_safe oracle calleeSems _ (lo.body_sem oracle calleeSems)
    (fun L B hL hB => lo.body_safe oracle calleeSems L B hL hB) L hL

/-- The optimiser never raises the charge of a library member, at any charges of the imports,
when every local pass never raises a static bound. The proof goes member by member: an optimised
body has at most the source body's bound under the optimised library before it
(`LibOpt.body_cost`), and that library's charges are at most the source library's by induction,
so the source body's bound does not grow under them (`Exp.cost_mono`). -/
theorem _root_.Millipede.FLib.optimize_cost (lo : LibOpt) (costModel : CostModel) (hP : ∀ P ∈ lo.passes, P.CostOk costModel)
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) (calleeCosts : CostEnv importSigs) :
    ((L.optimize lo).cost costModel calleeCosts).Le (L.cost costModel calleeCosts) := by
  induction L with
  | nil => exact CostEnv.Le.refl _
  | cons L n s fnRen b ih =>
    simp only [FLib.optimize, FLib.mapP, FLib.cost] at ih ⊢
    exact CostEnv.Le.consts (Nat.le_trans (lo.body_cost costModel hP calleeCosts (L.mapP lo.body) ⟨_, fnRen, b⟩ .copy)
      (b.cost_mono costModel (ih.pull fnRen) .copy)) ih

/-- Each optimised member's body takes at most the steps of its source body, each run under the
meaning and the static charges of its own library, at any meaning and charges of the imports,
when every local pass never adds steps and never raises a static bound. The optimised body takes
at most the source body's steps under the optimised library (`LibOpt.body_steps`), which has the
source's meaning (`FLib.optimize_sem`) and no larger charges (`FLib.optimize_cost`). -/
theorem _root_.Millipede.FLib.optimize_body_steps (lo : LibOpt) (costModel : CostModel)
    (hS : ∀ P ∈ lo.passes, P.StepsOk costModel) (hC : ∀ P ∈ lo.passes, P.CostOk costModel)
    {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (m : FMem s fnSigs) (B : BodyAt fnSigs s)
    (hB : L.body m = some B) :
    ∃ B', (L.optimize lo).body m = some B' ∧ ∀ (oracle : Oracle) (calleeSems : FEnv importSigs)
      (calleeCosts : CostEnv importSigs) (hb : Hb) (env : Env s.params) (w : World),
      (B'.body.exec oracle (((L.optimize lo).sem oracle calleeSems).pull B'.fnRen) costModel
          (((L.optimize lo).cost costModel calleeCosts).pull B'.fnRen) hb env w).steps ≤
        (B.body.exec oracle ((L.sem oracle calleeSems).pull B.fnRen) costModel
          ((L.cost costModel calleeCosts).pull B.fnRen) hb env w).steps := by
  induction L with
  | nil => cases hB
  | cons L n s' fnRen b ih =>
    cases m with
    | here =>
      -- the member's own body, against the optimised library before it
      simp only [FLib.body, Option.some.injEq] at hB; subst hB
      refine ⟨_, rfl, fun oracle calleeSems calleeCosts hb env w => ?_⟩
      simp only [FLib.optimize, FLib.mapP, FLib.sem, FLib.cost, FEnv.pull_weaken, CostEnv.pull_weaken]
      have hsem := FLib.optimize_sem lo oracle calleeSems L
      simp only [FLib.optimize] at hsem
      refine Nat.le_trans (lo.body_steps oracle calleeSems costModel hS calleeCosts (L.mapP lo.body) ⟨_, fnRen, b⟩ hb env w) ?_
      rw [hsem]
      exact b.exec_steps_mono oracle _ costModel (CostEnv.Le.pull (FLib.optimize_cost lo costModel hC L calleeCosts) fnRen) hb env w
    | there m =>
      -- a member before it, whose body is weakened past the new member
      simp only [FLib.body, Option.map_eq_some_iff] at hB
      obtain ⟨B₀, h₀, rfl⟩ := hB
      obtain ⟨B₀', h₀', hle⟩ := ih m B₀ h₀
      refine ⟨B₀'.weaken, ?_, fun oracle calleeSems calleeCosts hb env w => ?_⟩
      · simp only [FLib.optimize, FLib.mapP, FLib.body] at h₀' ⊢; rw [h₀']; rfl
      · simp only [FLib.optimize, FLib.mapP, BodyAt.weaken, FLib.sem, FLib.cost, FEnv.pull_weaken, CostEnv.pull_weaken]
        exact hle oracle calleeSems calleeCosts hb env w

/-! ## The optimiser that a configuration selects -/

/-- The library optimiser of configuration `o` at cost model `costModel`: the enabled passes that
`costModel` admits, with calls of the library's own functions inlined when `inline` is enabled. -/
def _root_.Millipede.Opt.Config.libOpt (o : Config) (costModel : CostModel) : LibOpt where
  passes := o.passesAt costModel
  rounds := o.rounds
  inline := o.on.contains "inline"

end Millipede.Opt

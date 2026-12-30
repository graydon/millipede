module

public import Millipede.Compile.LowerCtAtoms
import Millipede.Meta.ProofTactics

/-!
# Relational `CtStep` Hoare calculus for constant-time expression lowering

Provides the compositional relational Hoare calculus shared by `Millipede.Compile.LowerCtExpr` and
`Millipede.Compile.LowerCt`. Every expression lowering proof composes primitive steps through this
calculus instead of repeating operational `SameLeak`, `Reaches`, `Finish`, and `LabelSound.Lock`
plumbing.

## Theorem map

* Relational Hoare triples: `CtRel`, `CtStep` (`skip`, `seq`, `withTick`, `of_safeFlat`,
  `then_sameLeak`, `then_tail`), and `CtTail.runTick`.
* Ambient expression contexts: `PairEnv`, `CtRunCtx`, `DestNotCell`, `RunSpec`, `OneRun`,
  `ExpCtx`, `ExpCtx.Ok`, `ExpCtx.Goal`, `SameLeakHyp`, `SameLeakArmsHyp`, `FinishNormal`,
  `CtInv.update`, `destAgree_of_keeps`, `destNotCell_push`.
* Leaf, atom, and place steps: `sameLeak_of_safeFlat`, `of_safeFlat`, `safe_atomSrc_copy`,
  `twoAtom_pub_reaches`, `resolve_pub_frame`.
* Fresh-home and pushed-variable steps: `HomePrep`, `homeShape_sameLeak`, `PrepHomeOut`,
  `prepIntoHome`, `runPushedBody`.
* Subexpression sequencing (`of_subExp`): `SubExpNormal`, `subExp_seq_sameLeak`.
* Public branches and branch chains (`of_publicBranch`, `of_publicBranchList`): `runBranch`,
  `publicTestEq_ite`, `cases_sameLeak`, `arms_sameLeak`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Relational Hoare triples `CtStep` and `CtTail` -/

/-- A relational assertion over paired 64-bit Flat states. -/
public abbrev CtRel :=
  Flat.State 64 → Flat.State 64 → Prop

/-- Relational Hoare triple: from paired Flat states satisfying `pre`, executing `stmt` reaches
paired post-states satisfying `post` with equal leakage traces. -/
@[expose]
public def CtStep (lctx₁ lctx₂ : Flat.LeakCtx 64) (pre : CtRel) (stmt : Flat.Stmt) (post : CtRel) :
    Prop :=
  ∀ fst₁ fst₂,
    pre fst₁ fst₂ → ∃ mid₁ mid₂, StepSameLeak lctx₁ lctx₂ stmt fst₁ fst₂ mid₁ mid₂ ∧ post mid₁ mid₂

/-- Lifting a `SafeFlat` statement with paired reaching derivations to `CtStep`. -/
public theorem CtStep.of_safeFlat {lctx₁ lctx₂ pub post stmt} (hs : SafeFlat pub stmt post) :
    CtStep lctx₁ lctx₂
      (fun s₁ s₂ =>
        FrameAgree pub s₁ s₂ ∧
          (∃ m₁, Reaches lctx₁.ctx stmt s₁ m₁) ∧ ∃ m₂, Reaches lctx₂.ctx stmt s₂ m₂)
      stmt (FrameAgree post) := by
  rintro fst₁ fst₂ ⟨hag, ⟨m₁, r₁⟩, ⟨m₂, r₂⟩⟩
  obtain ⟨sl, hag'⟩ := hs.reaches hag ⟨r₁, r₂⟩
  exact ⟨m₁, m₂, ⟨r₁, r₂, sl⟩, hag'⟩

/-- Reflexive `CtStep` rule for `.skip`. -/
public theorem CtStep.skip {lctx₁ lctx₂ : Flat.LeakCtx 64} {pre : CtRel} :
    CtStep lctx₁ lctx₂ pre .skip pre := fun fst₁ fst₂ hp =>
  ⟨fst₁, fst₂, ⟨⟨1, rfl⟩, ⟨1, rfl⟩, ⟨1, 1, rfl, rfl⟩⟩, hp⟩

/-- Sequential composition for `CtStep`. -/
public theorem CtStep.seq {lctx₁ lctx₂ s₁ s₂ pre mid post} (h₁ : CtStep lctx₁ lctx₂ pre s₁ mid)
    (h₂ : CtStep lctx₁ lctx₂ mid s₂ post) : CtStep lctx₁ lctx₂ pre (.seq s₁ s₂) post := by
  intro fst₁ fst₂ hp
  obtain ⟨m₁, m₂, hm⟩ := h₁ fst₁ fst₂ hp
  obtain ⟨e₁, e₂, he⟩ := h₂ m₁ m₂ hm.2
  exact ⟨e₁, e₂, hm.1.trans he.1, he.2⟩

/-- Prepending `.tick 1` shifts both input costs by one unit in `CtStep`. -/
public theorem CtStep.withTick {lctx₁ lctx₂ body pre post} (h : CtStep lctx₁ lctx₂ pre body post) :
    CtStep lctx₁ lctx₂
      (fun s₁ s₂ => pre { s₁ with cost := s₁.cost + 1 } { s₂ with cost := s₂.cost + 1 })
      (.seq (.tick 1) body) post :=
  CtStep.seq (fun _ _ hp => ⟨_, _, StepSameLeak.tick, hp⟩) h

/-- Composing a `CtStep` prefix with a `SameLeak` continuation yields `SameLeak`. -/
public theorem CtStep.then_sameLeak {lctx₁ lctx₂ s₁ s₂ fst₁ fst₂ pre mid}
    (h₁ : CtStep lctx₁ lctx₂ pre s₁ mid) (hp : pre fst₁ fst₂)
    (h₂ : ∀ m₁ m₂, mid m₁ m₂ → SameLeak lctx₁ lctx₂ s₂ m₁ m₂) :
    SameLeak lctx₁ lctx₂ (.seq s₁ s₂) fst₁ fst₂ := by
  obtain ⟨m₁, m₂, hm⟩ := h₁ fst₁ fst₂ hp
  exact SameLeak.seq_normal hm.1 (h₂ m₁ m₂ hm.2)

/-- Composing a `CtStep` prefix with a `CtTail` continuation yields `CtTail`. -/
public theorem CtStep.then_tail {lctx₁ lctx₂ s₁ s₂ fst₁ fst₂ final₁ final₂ pre mid}
    (h₁ : CtStep lctx₁ lctx₂ pre s₁ mid) (hp : pre fst₁ fst₂)
    (h₂ : ∀ m₁ m₂, mid m₁ m₂ → CtTail lctx₁ lctx₂ s₂ m₁ m₂ final₁ final₂) :
    CtTail lctx₁ lctx₂ (.seq s₁ s₂) fst₁ fst₂ final₁ final₂ := by
  obtain ⟨m₁, m₂, hm⟩ := h₁ fst₁ fst₂ hp
  exact CtTail.seq_step hm.1 (h₂ m₁ m₂ hm.2)

/-- Running a `CtTail` over a ticked statement from two reaching derivations closes `SameLeak`. -/
public theorem CtTail.runTick {lctx₁ lctx₂ code body fst₁ fst₂} (hcode : code = .seq (.tick 1) body)
    (hr₁ : ∃ f₁, Reaches lctx₁.ctx code fst₁ f₁) (hr₂ : ∃ f₂, Reaches lctx₂.ctx code fst₂ f₂)
    (hbody :
      ∀ f₁ f₂,
        CtTail lctx₁ lctx₂ body { fst₁ with cost := fst₁.cost + 1 }
          { fst₂ with cost := fst₂.cost + 1 } f₁ f₂) :
    SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  obtain ⟨f₁, r₁⟩ := hr₁
  obtain ⟨f₂, r₂⟩ := hr₂
  subst hcode
  exact (CtTail.withTick (hbody f₁ f₂)) ⟨r₁, r₂⟩

/-! ## Ambient expression contexts and simulation helpers -/

/-- Ambient pair of Core and Flat runs extended with the shared Core environment family and both
oracles. This is data, fixed across an expression or function proof. -/
public structure PairEnv extends PairRuns where
  /-- oracle-indexed Core callee environment -/
  env : Oracle → Core.Env
  /-- oracle for the first run -/
  o₁ : Oracle
  /-- oracle for the second run -/
  o₂ : Oracle

/-- Environment, oracle, and callee-leakage assumptions shared across an expression proof.
This is proof-only evidence. -/
public structure CtRunCtx (pe : PairEnv) (e : Exp) : Prop where
  /-- first simulation run uses `pe.env pe.o₁` and `pe.o₁` -/
  env₁ : pe.run₁.core = ⟨.w64, pe.env pe.o₁, pe.o₁⟩
  /-- second simulation run uses `pe.env pe.o₂` and `pe.o₂` -/
  env₂ : pe.run₂.core = ⟨.w64, pe.env pe.o₂, pe.o₂⟩
  /-- all Core callees in `pe.env` respect `pe.lctx₁.labels` -/
  envOk : EnvLabelled pe.lctx₁.labels pe.env
  /-- externs are noninterfering with respect to `pe.lctx₁.labels` -/
  ext : ExternsNoninterfere .w64 pe.lctx₁.labels
  /-- both oracles agree on public observations -/
  agree : Noninterference.OraclesAgree pe.lctx₁.labels pe.o₁ pe.o₂
  /-- all Millipede callees in `e` have equal, defined Flat leakage traces -/
  fcallees : FlatCalleesLeak pe.lctx₁ pe.lctx₂ e
  /-- every Core callee in `e` is noninterfering at every label instantiation -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites e →
        ∀ own inst,
          pe.lctx₁.labels (.fn sym) = some own →
            Noninterferes pe.lctx₁.labels sig.params (own.at inst) (fun o => pe.env o sym) .w64

/-- A memory destination's address slot does not belong to any live cell in either run. -/
@[expose]
public def DestNotCell (pr : PairRuns) (scope : Lower.Scope) (dest : Dest) : Prop :=
  ∀ a o,
    dest = .mem a o →
      (∀ c ∈ cellsOf pr.run₁ scope, a ∉ c.slots) ∧ (∀ c ∈ cellsOf pr.run₂ scope, a ∉ c.slots)

/-- Data specifying one Core and Flat expression run. This is data. -/
public structure RunSpec where
  /-- 64-bit simulation run -/
  run : Run .w64
  /-- lowered scope, destination, allocators, and statement -/
  low : Lowered
  /-- type-checked and borrow-checked metadata -/
  chk : Checked
  /-- Core expression under evaluation -/
  exp : Exp
  /-- initial Core state -/
  st : Core.State
  /-- initial Flat state -/
  fst : Flat.State 64
  /-- resulting Core outcome -/
  out : Core.Outcome

/-- Simulation, evaluation, and visit-typing evidence for one Core and Flat run. This is
proof-only evidence. -/
public structure OneRun (rs : RunSpec) : Prop where
  /-- lowering simulation precondition -/
  before : Before rs.run rs.low rs.chk rs.exp rs.st rs.fst
  /-- Core evaluation of `rs.exp` succeeds with `rs.out` -/
  eval : rs.exp.eval rs.run.core rs.st = some rs.out
  /-- every visit along the evaluation is well-typed -/
  typed : ∀ x ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st, TypeSound.Typed rs.run.core x

/-- Shared per-expression context for `lowerExp_sameLeak` and its helpers. This is data. -/
public structure ExpCtx (pe : PairEnv) (e : Exp) where
  /-- return label tree of the enclosing function -/
  retTree : LabelTree
  /-- label cells before evaluating `e` -/
  cells : List LabelCheck.Cell
  /-- constant-time label check output -/
  ctOut : LabelCheck.Out
  /-- lowered scope, destination, allocators, and code -/
  low : Lowered
  /-- type-checked and borrow-checked metadata -/
  chk : Checked
  /-- first Core state before `e` -/
  st₁ : Core.State
  /-- second Core state before `e` -/
  st₂ : Core.State
  /-- first Flat state before `e` -/
  fst₁ : Flat.State 64
  /-- second Flat state before `e` -/
  fst₂ : Flat.State 64
  /-- first Core outcome of `e` -/
  out₁ : Core.Outcome
  /-- second Core outcome of `e` -/
  out₂ : Core.Outcome

/-- Paired Core and Flat state extracted from `ExpCtx`. -/
public abbrev ExpCtx.ctState {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : CtState :=
  ⟨pe.toPairRuns, g.cells, g.low.scope, g.low.before, g.st₁, g.st₂, g.fst₁, g.fst₂⟩

/-- First `RunSpec` extracted from `ExpCtx`. -/
public abbrev ExpCtx.spec₁ {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : RunSpec :=
  ⟨pe.run₁, g.low, g.chk, e, g.st₁, g.fst₁, g.out₁⟩

/-- Second `RunSpec` extracted from `ExpCtx`. -/
public abbrev ExpCtx.spec₂ {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : RunSpec :=
  ⟨pe.run₂, g.low, g.chk, e, g.st₂, g.fst₂, g.out₂⟩

/-- Proof-only invariant and evaluation assumptions for `ExpCtx`. -/
public structure ExpCtx.Ok {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop where
  /-- paired Core and Flat invariant before `e` -/
  ct : CtInv g.ctState
  /-- ambient environment and callee assumptions -/
  rctx : CtRunCtx pe e
  /-- first Core and Flat run of `e` -/
  r₁ : OneRun g.spec₁
  /-- second Core and Flat run of `e` -/
  r₂ : OneRun g.spec₂
  /-- constant-time label check succeeds -/
  hchk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e = .ok g.ctOut
  /-- extra constant-time lowering check succeeds -/
  hlow : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e = true
  /-- destination address agrees across both runs -/
  hd : DestAgree g.low.before g.low.dest g.fst₁ g.fst₂
  /-- destination does not alias any live cell slot -/
  hnc : DestNotCell pe.toPairRuns g.low.scope g.low.dest

/-- Postcondition proved by `lowerExp_sameLeak` for `g : ExpCtx pe e`. -/
public abbrev ExpCtx.Goal {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop :=
  RefAgree g.cells g.out₁.state g.out₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂

/-- First Core run width in `ExpCtx.Ok`. -/
public theorem ExpCtx.Ok.width₁ {pe e} {g : ExpCtx pe e} (hg : g.Ok) : pe.run₁.core.width = .w64 :=
  hg.ct.inv₁.runOk.coreWidth

/-- Second Core run width in `ExpCtx.Ok`. -/
public theorem ExpCtx.Ok.width₂ {pe e} {g : ExpCtx pe e} (hg : g.Ok) : pe.run₂.core.width = .w64 :=
  hg.ct.inv₂.runOk.coreWidth

/-- Induction hypothesis for `lowerExp_sameLeak`. -/
@[expose]
public def SameLeakHyp (pe : PairEnv) (e : Exp) : Prop :=
  ∀ (g : ExpCtx pe e), g.Ok → g.Goal

/-- Structural induction hypothesis for `ExpList` arms in `switch` and `matchEnum`. -/
@[expose]
public def SameLeakArmsHyp (pe : PairEnv) : ExpList → Prop
  | .nil => True
  | .cons a rest => SameLeakHyp pe a ∧ SameLeakArmsHyp pe rest

/-- `SameLeakArmsHyp` projects to the `k`-th arm. -/
public theorem sameLeakArmsHyp_at {pe : PairEnv} {arms : ExpList} {k : Nat} {arm : Exp}
    (h : SameLeakArmsHyp pe arms) (a : armAt arms k = some arm) : SameLeakHyp pe arm := by
  cases arms with
  | nil => cases a
  | cons hd tl =>
    cases k with
    | zero =>
      cases a
      exact h.1
    | succ k' => exact sameLeakArmsHyp_at h.2 a

/-- `LabelCheck.ctCheckArms` projects to the `k`-th arm. -/
public theorem ctCheckArms_at {lscope cells arms k arm oa}
    (hok : LabelCheck.ctCheckArms lscope cells false arms = .ok oa)
    (hat : armAt arms k = some arm) : ∃ o, LabelCheck.ctCheck lscope cells false arm = .ok o := by
  cases arms with
  | nil => cases hat
  | cons hd tl =>
    cases k with
    | zero =>
      cases hat
      obtain ⟨o, ho, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheckArms] using hok)
      exact ⟨o, ho⟩
    | succ
      k' =>
      obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheckArms] using hok)
      obtain ⟨_, hr, _⟩ := exBind_ok h1
      exact ctCheckArms_at hr hat

/-- `ctLowerOkArms` projects to the `k`-th arm. -/
public theorem ctLowerOkArms_at {lscope cells arms k arm}
    (hok : ctLowerOkArms lscope cells false arms = true) (hat : armAt arms k = some arm) :
    ctLowerOk lscope cells false arm = true := by
  cases arms with
  | nil => cases hat
  | cons hd tl =>
    cases k with
    | zero =>
      cases hat
      simp only [ctLowerOkArms, Bool.and_eq_true] at hok
      exact hok.1
    | succ k' =>
      simp only [ctLowerOkArms, Bool.and_eq_true] at hok
      exact ctLowerOkArms_at hok.2 hat

/-- Unpacked normal-termination evidence from `Finish`. This is proof-only evidence. -/
public structure FinishNormal (run : Run .w64) (scope : Lower.Scope) (alloc : Alloc)
    (ty : Option Ty) (dest : Dest) (fst fst' : Flat.State 64) (v : Val) (st' : Core.State)
    (fo : Flat.Outcome 64) : Prop where
  /-- the Flat outcome is `.normal fst'` -/
  eq : fo = .normal fst'
  /-- untouched slots and bytes are preserved -/
  keeps : Keeps run scope alloc ty dest fst fst'
  /-- the Core and Flat invariant holds in the resulting state -/
  inv : Inv run scope alloc st' fst'
  /-- the destination cell holds the Core result value `v` -/
  holds :
    ∀ t cell,
      ty = some t → destCell fst' t dest = some cell → Holds .w64 (homeIn run scope) fst' cell v

/-- A `Finish` proof for a `.normal` Core outcome unpacks into `FinishNormal`. -/
public theorem finish_normal_inv {run scope alloc ty dest fst v st' fo}
    (fin : Finish run scope alloc ty dest fst ⟨.normal v, st'⟩ fo) :
    ∃ fst', FinishNormal run scope alloc ty dest fst fst' v st' fo := by
  cases fo with
  | normal fst' => exact ⟨fst', rfl, fin.1, fin.2.2.1, fin.2.2.2⟩
  | _ => simp [Finish] at fin

/-- A `Finish` proof over `Flat.exec` drops any pre-charged cost offset `d`. -/
public theorem finish_uncharge_exec {run : Run .w64} {scope alloc ty dest fst d f s out}
    (h :
      Finish run scope alloc ty dest { fst with cost := fst.cost + d } out
        (Flat.exec run.flat f s { fst with cost := fst.cost + d })) :
    Finish run scope alloc ty dest fst out (Flat.exec run.flat f s fst) := by
  rw [exec_addCost (width := Width.w64.bits) run.flat d f s fst] at h
  exact h.uncharge.restart rfl rfl

/-- Applying `Lower.Sim.expSim` to a `OneRun` bundle yields a finishing Flat execution. -/
public theorem OneRun.finish {rs : RunSpec} (r : OneRun rs) :
    ∃ f,
      Finish rs.run rs.low.scope rs.low.before rs.chk.ty rs.low.dest rs.fst rs.out
        (Flat.exec rs.run.flat f rs.low.code rs.fst) :=
  Lower.Sim.expSim .w64 rs.exp rs.run rs.low rs.chk rs.st rs.fst rs.out r.before r.eval

/-- `CtRunCtx` restricts to any subexpression whose call sites are contained in those of `e₀`. -/
public theorem CtRunCtx.sub {pe : PairEnv} {e e₀ : Exp} (rctx : CtRunCtx pe e₀)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) :
    CtRunCtx pe e :=
  { rctx with
    fcallees := ⟨fun s sg hm => rctx.fcallees.fns s sg (hsub s sg hm)⟩
    calls := fun s sg hm => rctx.calls s sg (hsub s sg hm) }

/-- Core evaluation transports across an equality of `Core.Ctx`. -/
public theorem eval_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State} {out : Core.Outcome}
    (h : c₁ = c₂) (hev : e.eval c₁ st = some out) : e.eval c₂ st = some out := by rwa [← h]

/-- Visit-typing evidence transports across an equality of `Core.Ctx`. -/
public theorem typed_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State} (h : c₁ = c₂)
    (ht : ∀ x ∈ Borrow.NoAlias.visits c₁ e st, TypeSound.Typed c₁ x) :
    ∀ x ∈ Borrow.NoAlias.visits c₂ e st, TypeSound.Typed c₂ x := by rwa [← h]

/-- `LabelSound.lock` applies using the environment and callee assumptions in `CtRunCtx`. -/
public theorem CtRunCtx.lock {pe e e₀ retTree cells out st₁ st₂ r₁ r₂} (rctx : CtRunCtx pe e₀)
    (hchk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, retTree⟩ cells false e = .ok out)
    (hrel : LabelSound.Rel ⟨pe.lctx₁.labels, cells⟩ st₁ st₂)
    (hrun :
      (∀ x ∈ Borrow.NoAlias.visits pe.run₁.core e st₁, TypeSound.Typed pe.run₁.core x) ∧
        (∀ x ∈ Borrow.NoAlias.visits pe.run₂.core e st₂, TypeSound.Typed pe.run₂.core x) ∧
        (∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) ∧
        e.eval pe.run₁.core st₁ = some r₁ ∧ e.eval pe.run₂.core st₂ = some r₂) :
    LabelSound.Lock ⟨pe.lctx₁.labels, retTree⟩ cells out r₁ r₂ :=
  LabelSound.lock (s :=
    ⟨⟨⟨pe.lctx₁.labels, retTree⟩, pe.env, .w64, pe.o₁, pe.o₂⟩, e, cells, out, st₁, st₂, r₁, r₂⟩)
    (ctCheck_implies_check' hchk) hrel
    ⟨rctx.envOk, rctx.ext, rctx.agree, typed_of_coreEq rctx.env₁ hrun.1,
      typed_of_coreEq rctx.env₂ hrun.2.1, fun s sg hs => rctx.calls s sg (hrun.2.2.1 s sg hs),
      eval_of_coreEq rctx.env₁ hrun.2.2.2.1, eval_of_coreEq rctx.env₂ hrun.2.2.2.2⟩

/-- A `OneRun` bundle guarantees a non-stuck, fuel-bounded Flat execution. -/
public theorem OneRun.execOk {rs : RunSpec} {lctx : Flat.LeakCtx 64} (r : OneRun rs)
    (hctx : rs.run.flat = lctx.ctx) : ∃ f, ExecOk lctx.ctx f rs.low.code rs.fst := by
  obtain ⟨f, fin⟩ := r.finish
  have hne :
    Flat.exec rs.run.flat f rs.low.code rs.fst ≠ .outOfFuel ∧
      Flat.exec rs.run.flat f rs.low.code rs.fst ≠ .stuck := by
    cases h : Flat.exec rs.run.flat f rs.low.code rs.fst <;> simp_all [Finish]
  rw [hctx] at hne
  exact ⟨f, hne.1, hne.2⟩

/-- A normal-terminating `OneRun` reaches some final Flat state. -/
public theorem OneRun.reachesNormal {rs : RunSpec} {lctx : Flat.LeakCtx 64} {v st'} (r : OneRun rs)
    (hout : rs.out = ⟨.normal v, st'⟩) (hctx : rs.run.flat = lctx.ctx) :
    ∃ fst', Reaches lctx.ctx rs.low.code rs.fst fst' := by
  obtain ⟨f, fin⟩ := r.finish
  rw [hout] at fin
  obtain ⟨fst', fn⟩ := finish_normal_inv fin
  have heq := fn.eq
  rw [hctx] at heq
  exact ⟨fst', f, heq⟩

/-- Leaf expressions that leave `state.cells` unchanged preserve `RefAgree`. -/
public theorem leaf_refAgree {cs : CtState} {out₁ out₂ : Core.Outcome} (ct : CtInv cs)
    (h₁ : out₁.state.cells = cs.st₁.cells) (h₂ : out₂.state.cells = cs.st₂.cells) :
    RefAgree cs.cells out₁.state out₂.state := by
  intro i c hc hr
  rw [h₁, h₂]
  exact ct.refAgree i c hc hr

/-- Pushing a non-reference value preserves `RefAgree`. -/
public theorem refAgree_push_nonref {cells : List LabelCheck.Cell} {st₁ st₂ : Core.State}
    {tr : LabelTree} {v₁ v₂ : Val} (h : RefAgree cells st₁ st₂) :
    RefAgree (⟨tr, false⟩ :: cells) (st₁.push v₁) (st₂.push v₂) := by
  intro idx c hc hr
  cases idx with
  | zero =>
    simp at hc
    subst hc
    simp at hr
  | succ k => exact h k c hc hr

/-- Replacing the invariants and Core relation in a `CtInv` preserves ambient run equalities. -/
public theorem CtInv.update {cs cs' : CtState} (ct : CtInv cs) (hpr : cs'.pr = cs.pr)
    (hinv :
      Inv cs'.pr.run₁ cs'.scope cs'.alloc cs'.st₁ cs'.fst₁ ∧
        Inv cs'.pr.run₂ cs'.scope cs'.alloc cs'.st₂ cs'.fst₂)
    (hrel :
      LabelSound.Rel ⟨cs'.pr.lctx₁.labels, cs'.cells⟩ cs'.st₁ cs'.st₂ ∧
        RefAgree cs'.cells cs'.st₁ cs'.st₂) :
    CtInv cs' := by
  have hda : cs'.fst₁.frame.dataAddr = cs'.fst₂.frame.dataAddr := by
    have h₁ := ct.inv₁.dataAddr
    have h₂ := ct.inv₂.dataAddr
    rw [← hpr] at h₁ h₂
    exact
      hinv.1.dataAddr.trans ((h₁.symm.trans (ct.dataAddrEq.trans h₂)).trans hinv.2.dataAddr.symm)
  exact
    ⟨hinv.1, hinv.2, hrel.1, hrel.2, by simpa [← hpr] using ct.hsl, by simpa [← hpr] using ct.ctx₁,
      by simpa [← hpr] using ct.ctx₂, hda, by simpa [← hpr] using ct.hiddenEq, by
      simpa [← hpr] using ct.targetsEq, by simpa [← hpr] using ct.freeEq⟩

/-- `DestAgree` is preserved across `Keeps` when the tracked destination aliases no live cell and
is disjoint from destination writes. -/
public theorem destAgree_of_keeps {pr scope a₀ a₁ ty written tracked fst₁ fst₂ fst₁' fst₂'}
    (hd : DestAgree a₀ tracked fst₁ fst₂) (hnc : DestNotCell pr scope tracked)
    (hk :
      Alloc.Grows a₀ a₁ ∧
        Keeps pr.run₁ scope a₀ ty written fst₁ fst₁' ∧ Keeps pr.run₂ scope a₀ ty written fst₂ fst₂')
    (hdisj : ∀ a o, tracked = .mem a o → a ∉ destWrites written) :
    DestAgree a₁ tracked fst₁' fst₂' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hk.1.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  exact
    ⟨by
      rw [hk.2.1.slots a hlt (fun c hc ha => absurd ha (nc₁ c hc)) (hdisj a o heq),
        hk.2.2.slots a hlt (fun c hc ha => absurd ha (nc₂ c hc)) (hdisj a o heq), heq_s],
      Nat.lt_of_lt_of_le hlt hk.1.slots⟩

/-- Pushing a fresh variable preserves `DestNotCell` for any earlier `DestAgree` destination. -/
public theorem destNotCell_push {pr scope a₀ a₁ nv dest}
    (hag : ∃ fst₁ fst₂, DestAgree a₀ dest fst₁ fst₂) (hnc : DestNotCell pr scope dest)
    (hf₁ : FreshHome pr.run₁ a₀ a₁ nv) (hf₂ : FreshHome pr.run₂ a₀ a₁ nv) :
    DestNotCell pr (scope.push nv) dest := by
  obtain ⟨_, _, hd⟩ := hag
  intro a o heq
  obtain ⟨_, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  have one :
    ∀ {rn : Run .w64},
      FreshHome rn a₀ a₁ nv →
        (∀ c ∈ cellsOf rn scope, a ∉ c.slots) → ∀ c ∈ cellsOf rn (scope.push nv), a ∉ c.slots :=
    fun hf nc c hc ha => by
    rw [cellsOf_push] at hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · have := (hf.slots a ha).1
      omega
    · exact nc c hc' ha
  exact ⟨one hf₁ nc₁, one hf₂ nc₂⟩

/-- A `OneRun` restricts to any subexpression with valid lowering, typing, borrow, and visit
evidence. -/
public theorem OneRun.sub {rs rs' : RunSpec} (r : OneRun rs)
    (h :
      rs'.run = rs.run ∧
        lowerExp rs'.low.scope rs'.exp rs'.low.dest rs'.low.before =
          .ok (rs'.low.code, rs'.low.after) ∧
        rs'.low.after.dataMax ≤ rs'.run.dataBytes ∧
        rs'.low.after.work ≤ rs'.run.work ∧
        Check.typeOf rs'.chk.ctx rs'.exp = .ok rs'.chk.ty ∧
        (∃ x, Borrow.borrowExp rs'.chk.ctx rs'.chk.loans rs'.chk.liveAfter rs'.exp = .ok x) ∧
        Agrees rs'.low.scope rs'.chk.ctx ∧
        SitesWithin rs'.exp rs.exp ∧
        Inv rs'.run rs'.low.scope rs'.low.before rs'.st rs'.fst ∧
        (∀ t,
          rs'.chk.ty = some t →
            DestOk rs'.run rs'.low.scope rs'.low.before rs'.fst t rs'.low.dest) ∧
        rs'.exp.eval rs'.run.core rs'.st = some rs'.out ∧
        ∀ v ∈ Borrow.NoAlias.visits rs'.run.core rs'.exp rs'.st,
          v ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st) :
    OneRun rs' := by
  have hcal := r.before.callees
  have hsound := r.before.sound
  have htyp := r.typed
  have hvis := h.2.2.2.2.2.2.2.2.2.2.2
  rw [← h.1] at hcal hsound htyp hvis
  exact
    ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        hcal.mono h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun v mv => hsound v (hvis v mv),
        h.2.2.2.2.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2.2.2.2.2.1, fun x mx => htyp x (hvis x mx)⟩

/-- `.none` is trivially a valid `DestOk` for any type. -/
public theorem destOk_none {run : Run .w64} {scope : Lower.Scope} {a : Alloc} {fst : Flat.State 64}
    {t : Ty} : DestOk run scope a fst t .none :=
  ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩

/-! ## Leaf `SafeFlat`, two-atom, and resolved-place combinators -/

/-- A `SafeFlat` proof and two non-failing executions imply `SameLeak`. -/
public theorem sameLeak_of_safeFlat {cs dest code post} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst₁ cs.fst₂)
    (hex :
      (∃ f, ExecOk cs.pr.lctx₁.ctx f code cs.fst₁) ∧ ∃ f, ExecOk cs.pr.lctx₂.ctx f code cs.fst₂)
    (hs : SafeFlat (ctPub cs.scope dest) code post) :
    SameLeak cs.pr.lctx₁ cs.pr.lctx₂ code cs.fst₁ cs.fst₂ := by
  obtain ⟨f₁, h₁⟩ := hex.1
  obtain ⟨f₂, h₂⟩ := hex.2
  exact
    (SafeFlatBr.sound hs (ct.frameAgree hd) (f₁ := f₁) rfl h₁.notOutOfFuel h₁.notStuck (f₂ := f₂)
        rfl h₂.notOutOfFuel h₂.notStuck).1

/-- `of_safeFlat` rule for `ExpCtx`: a `SafeFlat` proof on `g.low.code` yields `SameLeak`. -/
public theorem of_safeFlat {pe e post} {g : ExpCtx pe e} (hg : g.Ok)
    (hs : SafeFlat (ctPub g.low.scope g.low.dest) g.low.code post) :
    SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂ :=
  sameLeak_of_safeFlat hg.ct hg.hd ⟨hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩ hs

/-- Lowering an atom via `atomSrc` followed by `copy` into a public memory destination is
`SafeFlat` and preserves `pub`. -/
public theorem safe_atomSrc_copy {pub scope a₀ a₁ a₂ atom c₁ src ty c₂ pty dst off}
    (hs : scope.width = .w64 ∧ pub.Bounded a₀.nextSlot ∧ pub dst)
    (hsrc : Lower.atomSrc scope atom a₀ = .ok ((c₁, src, ty), a₁))
    (hcp : Lower.copy scope.width pty src (.mem dst off) a₁ = .ok (c₂, a₂)) :
    SafeFlat pub (.seq c₁ c₂) pub ∧ a₀.nextSlot ≤ a₂.nextSlot := by
  have hso := safe_atomSrc_step (pub := pub) hs.2.1 hsrc
  have hcp64 : Lower.copy .w64 pty src (.mem dst off) a₁ = .ok (c₂, a₂) := by
    rw [← hs.1]
    exact hcp
  refine
    ⟨(SafeFlatBr.seq hso.safe
            (safe_copy
              ⟨hso.bounded, fun _ _ h' => by
                cases h'
                simp, fun _ _ hdp => by
                cases hdp
                exact hso.le _ hs.2.2, by rintro _a _o _g _h ⟨⟩⟩
              hcp64)).weaken_post
        fun k hk => ⟨hso.le k hk, by simp [destWrites]⟩,
      ((grows_atomSrc' hsrc).trans (grows_copy' hcp64)).slots⟩

/-- Combined public slot set for a destination and two lowered scalar operands. -/
public abbrev twoAtomPub (dest : Dest) (a b : Flat.Operand) : SlotSet :=
  ((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)

/-- Paired result of lowering two public scalar atoms sequentially. This is proof-only evidence
returned by `twoAtom_pub_reaches`. -/
public structure TwoAtomOut (pr : PairRuns) (before a₂ : Alloc) (dest : Dest) (c1 c2 : Flat.Stmt)
    (a b : Flat.Operand) (fst₁ fst₂ m₁₁ m₂₁ m₁₂ m₂₂ : Flat.State 64) : Prop where
  /-- first atom `StepSameLeak` -/
  step₁ : StepSameLeak pr.lctx₁ pr.lctx₂ c1 fst₁ fst₂ m₁₁ m₂₁
  /-- second atom `StepSameLeak` -/
  step₂ : StepSameLeak pr.lctx₁ pr.lctx₂ c2 m₁₁ m₂₁ m₁₂ m₂₂
  /-- first run writes only fresh slots above `before` -/
  of₁ : OnlyFresh before fst₁ m₁₂
  /-- second run writes only fresh slots above `before` -/
  of₂ : OnlyFresh before fst₂ m₂₂
  /-- destination and both operand slots are bounded by `a₂.nextSlot` -/
  bounded : (twoAtomPub dest a b).Bounded a₂.nextSlot
  /-- destination and both operands agree in `m₁₂` and `m₂₂` -/
  agree : FrameAgree (twoAtomPub dest a b) m₁₂ m₂₂
  /-- operand `a` reads only from the combined public slot set -/
  readsA : Operand.readsIn (twoAtomPub dest a b) a
  /-- operand `b` reads only from the combined public slot set -/
  readsB : Operand.readsIn (twoAtomPub dest a b) b

/-- Lowering two public scalar atoms sequentially yields reaching, leakage, and agreement evidence
in `TwoAtomOut`. -/
public theorem twoAtom_pub_reaches {cs a₁ a₂ dest lhs rhs c1 c2 a b ty ll lr v₁ v₂} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst₁ cs.fst₂)
    (hlow :
      Lower.atomOperand cs.scope lhs cs.alloc = .ok ((c1, a), a₁) ∧
        Lower.atomOperand cs.scope rhs a₁ = .ok ((c2, b), a₂))
    (hpub :
      atomLabel cs.cells lhs = .ok ll ∧
        atomLabel cs.cells rhs = .ok lr ∧
        ll.isSecret = false ∧
        lr.isSecret = false ∧
        lhs.evalScalar .w64 cs.st₁.cells ty = some v₁ ∧
        rhs.evalScalar .w64 cs.st₁.cells ty = some v₂) :
    ∃ m₁₁ m₂₁ m₁₂ m₂₂,
      TwoAtomOut cs.pr cs.alloc a₂ dest c1 c2 a b cs.fst₁ cs.fst₂ m₁₁ m₂₁ m₁₂ m₂₂ := by
  have hg₁ := grows_atomOperand' hlow.1
  have hg₂ := grows_atomOperand' hlow.2
  obtain ⟨m₁₁, m₂₁, out₁⟩ :=
    atomOperand_pub_eq (req := ⟨lhs, c1, a, a₁, ll, ty, v₁⟩) ct
      ⟨hlow.1, hpub.1, hpub.2.2.1, Atom.evalScalar_eval hpub.2.2.2.2.1⟩
  have ct₁ := ct.ofFresh hg₁ out₁.fresh₁ out₁.fresh₂
  obtain ⟨m₁₂, m₂₂, out₂⟩ :=
    atomOperand_pub_eq (req := ⟨rhs, c2, b, a₂, lr, ty, v₂⟩) ct₁
      ⟨hlow.2, hpub.2.1, hpub.2.2.2.1, Atom.evalScalar_eval hpub.2.2.2.2.2⟩
  have ha_lt : ∀ k, a = .slot k → k < a₁.nextSlot := fun k hk =>
    atomOperand_below (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁
      ⟨lhs, c1, k, a₁⟩ (by simpa [hk] using hlow.1)
  have hd₂ := (hd.of_onlyFresh hg₁ out₁.fresh₁ out₁.fresh₂).of_onlyFresh hg₂ out₂.fresh₁ out₂.fresh₂
  have hda := out₂.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans out₂.fresh₂.dataAddr.symm)
  refine
    ⟨m₁₁, m₂₁, m₁₂, m₂₂, out₁.step, out₂.step, out₁.fresh₁.trans (out₂.fresh₁.mono hg₁.slots),
      out₁.fresh₂.trans (out₂.fresh₂.mono hg₁.slots), ?_, ?_, by cases a <;> simp, by
      cases b <;> simp⟩
  · intro k hk
    rcases hk with (h' | h') | h'
    · exact hd₂.bounded k h'
    · cases ha : a <;> simp [ha] at h'
      subst h'
      exact Nat.lt_of_lt_of_le (ha_lt _ ha) hg₂.slots
    · cases hb : b <;> simp [hb] at h'
      subst h'
      exact
        atomOperand_below (c := ⟨cs.pr.run₁, cs.scope, a₁, cs.st₁, m₁₁⟩) ct₁.inv₁ ⟨rhs, c2, k, a₂⟩
          (by simpa [hb] using hlow.2)
  · refine
      ((hd₂.frameAgree hda).or (FrameAgree.ofOp hda ?_)).or
        (FrameAgree.ofOp hda (out₂.word₁.trans out₂.word₂.symm))
    cases ha : a with
    | imm _ => rfl
    | slot
      s =>
      simp only [Flat.Operand.eval, out₂.fresh₁.slots s (ha_lt s ha),
        out₂.fresh₂.slots s (ha_lt s ha)]
      have hw := out₁.word₁.trans out₁.word₂.symm
      simpa [ha, Flat.Operand.eval, CtState.withFresh] using hw

/-- `DestAgree` and a resolved place's base slot combine into a bounded `FrameAgree`. -/
public theorem resolve_pub_frame {cs pq dest m₁ m₂} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst₁ cs.fst₂) (hg : Alloc.Grows cs.alloc pq.mid)
    (pok : PlaceOk cs.tick pq m₁ m₂) :
    let pub := (SlotSet.ofDest dest).or (.ofLoc pq.res.loc)
    pub.Bounded pq.mid.nextSlot ∧ FrameAgree pub m₁ m₂ := by
  have hd₁ :=
    DestAgree.of_onlyFresh (fst₁ := { cs.fst₁ with cost := cs.fst₁.cost + 1 }) (fst₂ :=
      { cs.fst₂ with cost := cs.fst₂.cost + 1 }) hd hg pok.found₁.fresh pok.found₂.fresh
  have hda := pok.found₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pok.found₂.fresh.dataAddr.symm)
  refine
    ⟨fun k hk => hk.elim (hd₁.bounded k) fun hk' => ?_,
      (hd₁.frameAgree hda).or ⟨hda, fun k hk => ?_⟩⟩
  · cases hloc : pq.res.loc <;> simp [hloc] at hk'
    subst hk'
    exact (pok.found₁.below _ (by simp [hloc, locSlots])).1
  · cases hloc : pq.res.loc <;> simp [hloc] at hk
    subst hk
    exact pok.memEq _ _ hloc

/-! ## Fresh-home preparation and pushed-variable steps -/

/-- Paired outcome of allocating a fresh variable's home before evaluating its initializer.
This is proof-only evidence returned by `homeShape_sameLeak`. -/
public structure HomePrep (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (nv : Var)
    (hc : Flat.Stmt) (hd : Dest) (fst₁ fst₂ fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- home setup `StepSameLeak` -/
  step : StepSameLeak pr.lctx₁ pr.lctx₂ hc fst₁ fst₂ fstH₁ fstH₂
  /-- first run modifies only fresh slots above `a₀` -/
  of₁ : OnlyFresh a₀ fst₁ fstH₁
  /-- second run modifies only fresh slots above `a₀` -/
  of₂ : OnlyFresh a₀ fst₂ fstH₂
  /-- first run's `LetHome` evidence for `nv` -/
  lh₁ : LetHome pr.run₁ scope a₀ a₁ nv hd fstH₁
  /-- second run's `LetHome` evidence for `nv` -/
  lh₂ : LetHome pr.run₂ scope a₀ a₁ nv hd fstH₂
  /-- the new home's destination satisfies `DestAgree` -/
  hdA : DestAgree a₁ hd fstH₁ fstH₂
  /-- the new home's destination is not occupied by any live cell -/
  hnc : DestNotCell pr scope hd

/-- Lowering a `HomeShape` preserves leakage and builds `HomePrep` across both runs. -/
public theorem homeShape_sameLeak {cs a₁ nv hc hd} (ct : CtInv cs)
    (shape : HomeShape cs.scope.width nv.ty cs.alloc nv.home hc hd a₁)
    (hfits : a₁.dataMax ≤ cs.pr.run₁.dataBytes ∧ a₁.dataMax ≤ cs.pr.run₂.dataBytes) :
    ∃ fstH₁ fstH₂, HomePrep cs.pr cs.scope cs.alloc a₁ nv hc hd cs.fst₁ cs.fst₂ fstH₁ fstH₂ := by
  rcases nv with ⟨nty, nhome, nw⟩
  dsimp only at shape ⊢
  obtain ⟨fstH₁, hr₁, hof₁⟩ :=
    letHome (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁
      ⟨⟨nty, nhome, nw⟩, hc, hd, a₁⟩ shape hfits.1
  obtain ⟨fstH₂, hr₂, hof₂⟩ :=
    letHome (c := ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂⟩) ct.inv₂
      ⟨⟨nty, nhome, nw⟩, hc, hd, a₁⟩ shape hfits.2
  have r₁' := ct.reach₁ hr₁
  have r₂' := ct.reach₂ hr₂
  have skipSl : hc = .skip → SameLeak cs.pr.lctx₁ cs.pr.lctx₂ hc cs.fst₁ cs.fst₂ := fun hskip => by
    subst hskip
    exact
      ((SafeFlatBr.skip (pub := fun _ => False) (brs := noBr)).reaches
          ⟨ct.dataAddrEq, fun _ => False.elim⟩ ⟨r₁', r₂'⟩).1
  have hsd : SameLeak cs.pr.lctx₁ cs.pr.lctx₂ hc cs.fst₁ cs.fst₂ ∧ DestAgree a₁ hd fstH₁ fstH₂ := by
    cases shape with
    | none _
    | slot _ _ => exact ⟨skipSl rfl, DestAgree.nonMem (by simp) (by simp)⟩
    | wide hwide =>
      rw [ct.inv₁.scopeWidth] at hwide
      exact absurd hwide (by simp [not_isWide_w64])
    | pair _ _ _ =>
      exact
        ⟨skipSl rfl,
          ⟨by rintro _ _ ⟨⟩, fun _ hg => by
            cases hg
            dsimp only
            omega⟩⟩
    | frame _ a _ _
      _ =>
      obtain ⟨sl, hag⟩ :=
        (SafeFlatBr.frameAddr (pub := fun _ => False) (brs := noBr)).reaches
          ⟨ct.dataAddrEq, fun _ => False.elim⟩ ⟨r₁', r₂'⟩
      exact
        ⟨sl,
          ⟨fun _ _ heq => by
            cases heq
            exact ⟨hag.2 a.nextSlot (by simp), Nat.lt_succ_self _⟩, by rintro _ ⟨⟩⟩⟩
  exact
    ⟨fstH₁, fstH₂, ⟨r₁', r₂', hsd.1⟩, hof₁.1, hof₂.1, hof₁.2, hof₂.2, hsd.2, fun a o heq =>
      ⟨hof₁.2.dest.fresh.1 a (by simp [heq, destSlots]),
        hof₂.2.dest.fresh.1 a (by simp [heq, destSlots])⟩⟩

/-- Paired result of preparing a fresh home and pre-charging `run.work` for an initializer `part`.
This is proof-only evidence returned by `prepIntoHome`. -/
public structure PrepHomeOut {pe e} (g : ExpCtx pe e) (part : Exp) (a₀ aPart aEnd : Alloc)
    (nv : Var) (hc partCode : Flat.Stmt) (hdH : Dest) (tyP : Option Ty) (liveP : List Nat)
    (outP₁ outP₂ : Core.Outcome) (fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns g.low.scope a₀ aPart nv hc hdH { g.fst₁ with cost := g.fst₁.cost + 1 }
      { g.fst₂ with cost := g.fst₂.cost + 1 } fstH₁ fstH₂
  /-- paired invariant ready to run `part` -/
  ctP :
    CtInv
      ⟨pe.toPairRuns, g.cells, g.low.scope, aPart, g.st₁.tick, g.st₂.tick,
        { fstH₁ with cost := fstH₁.cost + pe.run₁.work },
        { fstH₂ with cost := fstH₂.cost + pe.run₂.work }⟩
  /-- first `OneRun` for `part` -/
  rP₁ :
    OneRun
      ⟨pe.run₁, ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩, ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩,
        part, g.st₁.tick, { fstH₁ with cost := fstH₁.cost + pe.run₁.work }, outP₁⟩
  /-- second `OneRun` for `part` -/
  rP₂ :
    OneRun
      ⟨pe.run₂, ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩, ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩,
        part, g.st₂.tick, { fstH₂ with cost := fstH₂.cost + pe.run₂.work }, outP₂⟩

/-- Preparing a fresh home for `nv` yields both `OneRun`s for `part`. -/
public theorem prepIntoHome {pe e part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂}
    {g : ExpCtx pe e} (hg : g.Ok)
    (hhome :
      Alloc.Grows g.low.before a₀ ∧
        Alloc.Grows a₀ aPart ∧
        aPart.dataMax ≤ pe.run₁.dataBytes ∧
        aPart.dataMax ≤ pe.run₂.dataBytes ∧
        aEnd.dataMax ≤ pe.run₁.dataBytes ∧
        aEnd.dataMax ≤ pe.run₂.dataBytes ∧
        aEnd.work ≤ pe.run₁.work ∧
        aEnd.work ≤ pe.run₂.work ∧ HomeShape g.low.scope.width nv.ty a₀ nv.home hc hdH aPart)
    (hpart :
      lowerExp g.low.scope part hdH aPart = .ok (partCode, aEnd) ∧
        Check.typeOf g.chk.ctx part = .ok tyP ∧
        (∀ t', tyP = some t' → t' = nv.ty) ∧
        (∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans liveP part = .ok x) ∧
        SitesWithin part e ∧
        part.eval pe.run₁.core g.st₁.tick = some outP₁ ∧
        part.eval pe.run₂.core g.st₂.tick = some outP₂ ∧
        ∀ {run : Run .w64} {st : Core.State} v,
          v ∈ Borrow.NoAlias.visits run.core part st.tick →
            v ∈ Borrow.NoAlias.visits run.core e st) :
    ∃ fstH₁ fstH₂,
      PrepHomeOut g part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂ fstH₁ fstH₂ := by
  have ct₀ := hg.ct.tick.ofFresh hhome.1 (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fstH₁, fstH₂, hp⟩ :=
    homeShape_sameLeak ct₀ hhome.2.2.2.2.2.2.2.2 ⟨hhome.2.2.1, hhome.2.2.2.1⟩
  have mkInv :
    ∀ {rn : Run .w64} {st : Core.State} {fst fstH : Flat.State 64},
      Inv rn g.low.scope g.low.before st fst →
        Inv rn g.low.scope a₀ st.tick { fst with cost := fst.cost + 1 } →
        OnlyFresh a₀ { fst with cost := fst.cost + 1 } fstH →
        Inv rn g.low.scope aPart st.tick { fstH with cost := fstH.cost + rn.work } :=
    fun hinv hi0 hof =>
    ((hof.inv hi0).realloc (hi0.allocated.grow hhome.2.1)).withCost
      (by
        rw [hof.cost]
        exact charge_le hinv.cost (Nat.le_refl _))
  have ctP :=
    hg.ct.tick.update (cs' :=
      ⟨pe.toPairRuns, g.cells, g.low.scope, aPart, g.st₁.tick, g.st₂.tick,
        { fstH₁ with cost := fstH₁.cost + pe.run₁.work },
        { fstH₂ with cost := fstH₂.cost + pe.run₂.work }⟩)
      rfl ⟨mkInv hg.r₁.before.inv ct₀.inv₁ hp.of₁, mkInv hg.r₂.before.inv ct₀.inv₂ hp.of₂⟩
      ⟨hg.ct.rel.tick, hg.ct.tick.refAgree⟩
  have mkRun :
    ∀ {rn : Run .w64} {st : Core.State} {fst fstH : Flat.State 64} {out outP : Core.Outcome},
      OneRun ⟨rn, g.low, g.chk, e, st, fst, out⟩ →
        aEnd.dataMax ≤ rn.dataBytes →
        aEnd.work ≤ rn.work →
        Inv rn g.low.scope aPart st.tick { fstH with cost := fstH.cost + rn.work } →
        LetHome rn g.low.scope a₀ aPart nv hdH fstH →
        part.eval rn.core st.tick = some outP →
        OneRun
          ⟨rn, ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩, ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩,
            part, st.tick, { fstH with cost := fstH.cost + rn.work }, outP⟩ :=
    fun hr hf hw hi hlh hev =>
    hr.sub
      ⟨rfl, hpart.1, hf, hw, hpart.2.1, hpart.2.2.2.1, hr.before.agrees, hpart.2.2.2.2.1, hi,
        fun t' ht => by
        rw [hpart.2.2.1 t' ht]
        exact ⟨hlh.dest.1, hlh.dest.2, hlh.dest.3, hlh.dest.4⟩, hev, hpart.2.2.2.2.2.2.2⟩
  exact
    ⟨fstH₁, fstH₂, hp, ctP,
      mkRun hg.r₁ hhome.2.2.2.2.1 hhome.2.2.2.2.2.2.1 ctP.inv₁ hp.lh₁ hpart.2.2.2.2.2.1,
      mkRun hg.r₂ hhome.2.2.2.2.2.1 hhome.2.2.2.2.2.2.2.1 ctP.inv₂ hp.lh₂ hpart.2.2.2.2.2.2.1⟩

/-- Evaluating a body expression under one newly pushed variable yields `RefAgree` on the popped
outer cells and `SameLeak` on `bodyCode`. Shared by `letIn` and `matchEnum`. -/
public theorem runPushedBody
    {pe e body cell nv binder loans tyBody oB aBind aBody bodyCode st₁' st₂' v₁ v₂ fstB₁ fstB₂ outB₁
      outB₂}
    {g : ExpCtx pe e} (hg : g.Ok) (ihBody : SameLeakHyp pe body)
    (hpush :
      FreshHome pe.run₁ g.low.before aBind nv ∧
        FreshHome pe.run₂ g.low.before aBind nv ∧
        Keeps pe.run₁ g.low.scope g.low.before none .none g.fst₁ fstB₁ ∧
        Keeps pe.run₂ g.low.scope g.low.before none .none g.fst₂ fstB₂ ∧
        Inv pe.run₁ (g.low.scope.push nv) aBind (Core.State.push st₁' v₁) fstB₁ ∧
        Inv pe.run₂ (g.low.scope.push nv) aBind (Core.State.push st₂' v₂) fstB₂ ∧
        LabelSound.Rel ⟨pe.lctx₁.labels, cell :: g.cells⟩ (Core.State.push st₁' v₁)
          (Core.State.push st₂' v₂) ∧
        RefAgree (cell :: g.cells) (Core.State.push st₁' v₁) (Core.State.push st₂' v₂) ∧
        aBody.dataMax ≤ pe.run₁.dataBytes ∧
        aBody.dataMax ≤ pe.run₂.dataBytes ∧
        aBody.work ≤ pe.run₁.work ∧ aBody.work ≤ pe.run₂.work ∧ (binder == .local) = nv.writable)
    (hbody :
      lowerExp (g.low.scope.push nv) body g.low.dest aBind = .ok (bodyCode, aBody) ∧
        Check.typeOf (g.chk.ctx.push nv.ty binder) body = .ok tyBody ∧
        (∀ t, tyBody = some t → g.chk.ty = some t) ∧
        (∃ x, Borrow.borrowExp (g.chk.ctx.push nv.ty binder) loans g.chk.liveAfter body = .ok x) ∧
        SitesWithin body e ∧
        body.eval pe.run₁.core (Core.State.push st₁' v₁) = some outB₁ ∧
        body.eval pe.run₂.core (Core.State.push st₂' v₂) = some outB₂ ∧
        (∀ x ∈ Borrow.NoAlias.visits pe.run₁.core body (Core.State.push st₁' v₁),
          x ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁) ∧
        (∀ x ∈ Borrow.NoAlias.visits pe.run₂.core body (Core.State.push st₂' v₂),
          x ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂) ∧
        LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = .ok oB ∧
        ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = true) :
    RefAgree g.cells outB₁.state.pop outB₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ bodyCode fstB₁ fstB₂ := by
  have h1 := hpush.2.2.2.2
  have h2 := hbody.2.2.2.2
  have mkRun :
    ∀ {rn : Run .w64} {st st' : Core.State} {v : Val} {fst fstB : Flat.State 64}
      {out outB : Core.Outcome},
      OneRun ⟨rn, g.low, g.chk, e, st, fst, out⟩ →
        FreshHome rn g.low.before aBind nv →
        Keeps rn g.low.scope g.low.before none .none fst fstB →
        Inv rn (g.low.scope.push nv) aBind (Core.State.push st' v) fstB →
        aBody.dataMax ≤ rn.dataBytes →
        aBody.work ≤ rn.work →
        body.eval rn.core (Core.State.push st' v) = some outB →
        (∀ x ∈ Borrow.NoAlias.visits rn.core body (Core.State.push st' v),
          x ∈ Borrow.NoAlias.visits rn.core e st) →
        OneRun
          ⟨rn, ⟨g.low.scope.push nv, g.low.dest, aBind, aBody, bodyCode⟩,
            ⟨g.chk.ctx.push nv.ty binder, tyBody, loans, g.chk.liveAfter⟩, body,
            Core.State.push st' v, fstB, outB⟩ :=
    fun hr hfh hk hi hf hw hev hvis =>
    hr.sub
      ⟨rfl, hbody.1, hf, hw, hbody.2.1, hbody.2.2.2.1, hr.before.agrees.push nv h1.2.2.2.2.2.2.2.2,
        h2.1, hi, fun t ht =>
        ((((hr.before.dest t (hbody.2.2.1 t ht)).keep hk (Alloc.Grows.refl _)).1.push hfh).keep
            ((OnlyFresh.refl _ _).keeps (ty := none)) hfh.grows).1,
        hev, hvis⟩
  obtain ⟨hrefBody, slBody⟩ :=
    ihBody
      ⟨g.retTree, cell :: g.cells, oB, ⟨g.low.scope.push nv, g.low.dest, aBind, aBody, bodyCode⟩,
        ⟨g.chk.ctx.push nv.ty binder, tyBody, loans, g.chk.liveAfter⟩, Core.State.push st₁' v₁,
        Core.State.push st₂' v₂, fstB₁, fstB₂, outB₁, outB₂⟩
      ⟨hg.ct.update rfl ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2.1⟩,
        hg.rctx.sub fun s sg m => h2.1.1 (s, sg) m,
        mkRun hg.r₁ hpush.1 hpush.2.2.1 h1.1 h1.2.2.2.2.1 h1.2.2.2.2.2.2.1 h2.2.1 h2.2.2.2.1,
        mkRun hg.r₂ hpush.2.1 hpush.2.2.2.1 h1.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1 h2.2.2.1
          h2.2.2.2.2.1,
        h2.2.2.2.2.2.1, h2.2.2.2.2.2.2,
        destAgree_of_keeps hg.hd hg.hnc ⟨hpush.1.grows, hpush.2.2.1, hpush.2.2.2.1⟩
          (by simp [destWrites]),
        destNotCell_push ⟨_, _, hg.hd⟩ hg.hnc hpush.1 hpush.2.1⟩
  exact ⟨hrefBody.pop, slBody⟩

/-! ## Subexpression sequencing rule (`of_subExp`) -/

/-- Normal-termination outcome handed to the continuation of `subExp_seq_sameLeak`. This mixes data
and proof evidence. -/
public structure SubExpNormal (pe : PairEnv) (cells : List LabelCheck.Cell) (oSub : LabelCheck.Out)
    (low : Lowered) (chk : Checked) (fst₁ fst₂ : Flat.State 64) (charge₁ charge₂ : Nat)
    (out₁ out₂ : Core.Outcome) where
  /-- first Core result value -/
  v₁ : Val
  /-- second Core result value -/
  v₂ : Val
  /-- first Core post-state -/
  st₁' : Core.State
  /-- second Core post-state -/
  st₂' : Core.State
  /-- first uncharged post-subexpression Flat state -/
  fst₁' : Flat.State 64
  /-- second uncharged post-subexpression Flat state -/
  fst₂' : Flat.State 64
  /-- first fuel witness for `low.code` -/
  f₁ : Nat
  /-- second fuel witness for `low.code` -/
  f₂ : Nat
  /-- first Core outcome equals `⟨.normal v₁, st₁'⟩` -/
  eq₁ : out₁ = ⟨.normal v₁, st₁'⟩
  /-- second Core outcome equals `⟨.normal v₂, st₂'⟩` -/
  eq₂ : out₂ = ⟨.normal v₂, st₂'⟩
  /-- first uncharged `FinishNormal` evidence -/
  fn₁ :
    FinishNormal pe.run₁ low.scope low.before chk.ty low.dest fst₁ fst₁' v₁ st₁'
      (Flat.exec pe.run₁.flat f₁ low.code fst₁)
  /-- second uncharged `FinishNormal` evidence -/
  fn₂ :
    FinishNormal pe.run₂ low.scope low.before chk.ty low.dest fst₂ fst₂' v₂ st₂'
      (Flat.exec pe.run₂.flat f₂ low.code fst₂)
  /-- first charged `Finish` evidence -/
  finC₁ :
    Finish pe.run₁ low.scope low.before chk.ty low.dest { fst₁ with cost := fst₁.cost + charge₁ }
      ⟨.normal v₁, st₁'⟩
      (Flat.exec pe.run₁.flat f₁ low.code { fst₁ with cost := fst₁.cost + charge₁ })
  /-- second charged `Finish` evidence -/
  finC₂ :
    Finish pe.run₂ low.scope low.before chk.ty low.dest { fst₂ with cost := fst₂.cost + charge₂ }
      ⟨.normal v₂, st₂'⟩
      (Flat.exec pe.run₂.flat f₂ low.code { fst₂ with cost := fst₂.cost + charge₂ })
  /-- uncharged `StepSameLeak` for `low.code` -/
  step : StepSameLeak pe.lctx₁ pe.lctx₂ low.code fst₁ fst₂ fst₁' fst₂'
  /-- Core `LabelSound.Rel` after `sub` -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, cells⟩ st₁' st₂'
  /-- normal result values agree under `oSub.tree` -/
  valAgree : ValAgree oSub.tree v₁ v₂
  /-- reference cells agree after `sub` -/
  refAgree : RefAgree cells st₁' st₂'

/-- Any locked non-normal signal propagates `IsSeqStop` across `.seq`. -/
private theorem finish_nonNormal_stop {run : Run .w64} {scope alloc ty dest fst sig st' fo}
    (fin : Finish run scope alloc ty dest fst ⟨sig, st'⟩ fo) (hnn : ∀ v, sig ≠ .normal v) :
    IsSeqStop fo := by
  cases fo with
  | normal _ =>
    cases sig <;> simp [Finish] at fin
    exact absurd rfl (hnn _)
  | branch _ _ => exact .inl ⟨_, _, rfl⟩
  | ret _ _ => exact .inr ⟨_, _, rfl⟩
  | _ => simp [Finish] at fin

/-- Early-exit Core outcome state preservation when a subexpression's non-normal signal propagates
unchanged out of a `match` on `some out`. -/
public theorem stopStates_of_match {f₁ f₂ : Val → Core.State → Option Core.Outcome}
    {out₁ out₂ gOut₁ gOut₂ : Core.Outcome}
    (ev₁ :
      (match some out₁ with
        | some ⟨.normal v, s⟩ => f₁ v s
        | some ⟨sig, s⟩ => some ⟨sig, s⟩
        | none => none) =
        some gOut₁)
    (ev₂ :
      (match some out₂ with
        | some ⟨.normal v, s⟩ => f₂ v s
        | some ⟨sig, s⟩ => some ⟨sig, s⟩
        | none => none) =
        some gOut₂) :
    ∀ sig₁ sig₂ st₁' st₂',
      out₁ = ⟨sig₁, st₁'⟩ →
        out₂ = ⟨sig₂, st₂'⟩ →
        (∀ v, sig₁ ≠ .normal v) →
        (∀ v, sig₂ ≠ .normal v) → gOut₁.state = st₁' ∧ gOut₂.state = st₂' := by
  intro sig₁ sig₂ st₁' st₂' ho₁ ho₂ hnn₁ hnn₂
  rw [ho₁] at ev₁
  rw [ho₂] at ev₂
  cases sig₁ <;> cases sig₂ <;>
    first
    | exact (hnn₁ _ rfl).elim
    | exact (hnn₂ _ rfl).elim
    |
      exact
        ⟨congrArg Core.Outcome.state (Option.some.inj ev₁).symm,
          congrArg Core.Outcome.state (Option.some.inj ev₂).symm⟩

/-- Relational Hoare sequencing rule (`of_subExp`): runs subexpression `sub` via `ih`,
automatically closes early exits (`brk`/`cont`/`ret`) via `LabelSound.Lock` and `SameLeak.seq_stop`,
and hands unpacked normal outcomes in `SubExpNormal` to `hNorm`. -/
public theorem subExp_seq_sameLeak {pe e sub oSub low chk rest fst₁ fst₂ charge₁ charge₂ out₁ out₂}
    {g : ExpCtx pe e} (hg : g.Ok) (ih : SameLeakHyp pe sub)
    (hsub :
      CtInv
          ⟨pe.toPairRuns, g.cells, low.scope, low.before, g.st₁.tick, g.st₂.tick,
            { fst₁ with cost := fst₁.cost + charge₁ }, { fst₂ with cost := fst₂.cost + charge₂ }⟩ ∧
        OneRun
          ⟨pe.run₁, low, chk, sub, g.st₁.tick, { fst₁ with cost := fst₁.cost + charge₁ }, out₁⟩ ∧
        OneRun
          ⟨pe.run₂, low, chk, sub, g.st₂.tick, { fst₂ with cost := fst₂.cost + charge₂ }, out₂⟩ ∧
        (∀ s sg, (s, sg) ∈ Lower.callSites sub → (s, sg) ∈ Lower.callSites e) ∧
        LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oSub ∧
        ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true ∧
        DestAgree low.before low.dest { fst₁ with cost := fst₁.cost + charge₁ }
          { fst₂ with cost := fst₂.cost + charge₂ } ∧
        DestNotCell pe.toPairRuns low.scope low.dest ∧
        ∀ sig₁ sig₂ st₁' st₂',
          out₁ = ⟨sig₁, st₁'⟩ →
            out₂ = ⟨sig₂, st₂'⟩ →
            (∀ v, sig₁ ≠ .normal v) →
            (∀ v, sig₂ ≠ .normal v) → g.out₁.state = st₁' ∧ g.out₂.state = st₂')
    (hNorm :
      ∀ n : SubExpNormal pe g.cells oSub low chk fst₁ fst₂ charge₁ charge₂ out₁ out₂,
        RefAgree g.cells g.out₁.state g.out₂.state ∧
          SameLeak pe.lctx₁ pe.lctx₂ rest n.fst₁' n.fst₂') :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.seq low.code rest) fst₁ fst₂ := by
  let gSub : ExpCtx pe sub :=
    ⟨g.retTree, g.cells, oSub, low, chk, g.st₁.tick, g.st₂.tick,
      { fst₁ with cost := fst₁.cost + charge₁ }, { fst₂ with cost := fst₂.cost + charge₂ }, out₁,
      out₂⟩
  obtain ⟨href, slC⟩ :=
    ih gSub
      ⟨hsub.1, hg.rctx.sub hsub.2.2.2.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.1⟩
  have sl := slC.uncharge
  obtain ⟨f₁, finC₁⟩ := hsub.2.1.finish
  obtain ⟨f₂, finC₂⟩ := hsub.2.2.1.finish
  have fin₁ := finish_uncharge_exec finC₁
  have fin₂ := finish_uncharge_exec finC₂
  have hlk :=
    hg.rctx.lock hsub.2.2.2.2.1 hg.ct.rel.tick
      ⟨hsub.2.1.typed, hsub.2.2.1.typed, hsub.2.2.2.1, hsub.2.1.eval, hsub.2.2.1.eval⟩
  have hag := hlk.agree (ctCheck_exit_false' hsub.2.2.2.2.1)
  dsimp only [gSub] at hag href
  cases ho₁ : out₁ with
  | mk sig₁ st₁' =>
    cases ho₂ : out₂ with
    | mk sig₂ st₂' =>
      rw [ho₁, ho₂] at hag href
      rw [ho₁] at fin₁ finC₁
      rw [ho₂] at fin₂ finC₂
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ =>
          obtain ⟨fst₁', fn₁⟩ := finish_normal_inv fin₁
          obtain ⟨fst₂', fn₂⟩ := finish_normal_inv fin₂
          have step : StepSameLeak pe.lctx₁ pe.lctx₂ low.code fst₁ fst₂ fst₁' fst₂' :=
            ⟨hg.ct.reach₁ ⟨f₁, fn₁.eq⟩, hg.ct.reach₂ ⟨f₂, fn₂.eq⟩, sl⟩
          obtain ⟨hrefEnd, slRest⟩ :=
            hNorm
              ⟨v₁, v₂, st₁', st₂', fst₁', fst₂', f₁, f₂, ho₁, ho₂, fn₁, fn₂, finC₁, finC₂, step, by
                simpa [ho₁, ho₂] using hlk.rel, hag, href⟩
          exact ⟨hrefEnd, SameLeak.seq_normal step slRest⟩
        | _ => simp [LabelSound.Agree] at hag
      | brk
      | cont
      | ret
        _ =>
        have hnn₂ : ∀ v, sig₂ ≠ Signal.normal v := fun _ heq => by
          rw [heq] at hag
          simp [LabelSound.Agree] at hag
        obtain ⟨hs₁, hs₂⟩ := hsub.2.2.2.2.2.2.2.2 _ sig₂ st₁' st₂' ho₁ ho₂ (by simp) hnn₂
        have is₁ : IsSeqStop (Flat.exec pe.lctx₁.ctx f₁ low.code fst₁) := by
          rw [← hg.ct.ctx₁]
          exact finish_nonNormal_stop fin₁ (by simp)
        have is₂ : IsSeqStop (Flat.exec pe.lctx₂.ctx f₂ low.code fst₂) := by
          rw [← hg.ct.ctx₂]
          exact finish_nonNormal_stop fin₂ hnn₂
        exact ⟨by simpa [hs₁, hs₂] using href, SameLeak.seq_stop ⟨⟨f₁, is₁⟩, ⟨f₂, is₂⟩⟩ sl⟩

/-- An induction hypothesis applies to any branch subexpression after fresh-slot setup. -/
public theorem runBranch {pe e oS sub a₀ a₁ sc tyS m₁ m₂ outS₁ outS₂} {g : ExpCtx pe e} (hg : g.Ok)
    (ih : SameLeakHyp pe sub)
    (hsetup :
      Alloc.Grows g.low.before a₀ ∧
        Alloc.Grows a₁ g.low.after ∧
        OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } m₁ ∧
        OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } m₂ ∧
        LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oS ∧
        ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true)
    (hsub :
      lowerExp g.low.scope sub g.low.dest a₀ = .ok (sc, a₁) ∧
        Check.typeOf g.chk.ctx sub = .ok tyS ∧
        (∀ t, tyS = some t → g.chk.ty = some t) ∧
        (∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter sub = .ok x) ∧
        SitesWithin sub e ∧
        sub.eval pe.run₁.core g.st₁.tick = some outS₁ ∧
        sub.eval pe.run₂.core g.st₂.tick = some outS₂ ∧
        (∀ v ∈ Borrow.NoAlias.visits pe.run₁.core sub g.st₁.tick,
          v ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁) ∧
        ∀ v ∈ Borrow.NoAlias.visits pe.run₂.core sub g.st₂.tick,
          v ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂) :
    RefAgree g.cells outS₁.state outS₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ sc m₁ m₂ := by
  have ctS := hg.ct.tick.ofFresh hsetup.1 hsetup.2.2.1 hsetup.2.2.2.1
  have mkRun :
    ∀ {rn : Run .w64} {st : Core.State} {fst m : Flat.State 64} {out outS : Core.Outcome},
      OneRun ⟨rn, g.low, g.chk, e, st, fst, out⟩ →
        OnlyFresh g.low.before { fst with cost := fst.cost + 1 } m →
        Inv rn g.low.scope a₀ st.tick m →
        sub.eval rn.core st.tick = some outS →
        (∀ v ∈ Borrow.NoAlias.visits rn.core sub st.tick, v ∈ Borrow.NoAlias.visits rn.core e st) →
        OneRun
          ⟨rn, ⟨g.low.scope, g.low.dest, a₀, a₁, sc⟩,
            ⟨g.chk.ctx, tyS, g.chk.loans, g.chk.liveAfter⟩, sub, st.tick, m, outS⟩ :=
    fun hr hof hi hev hvis =>
    hr.sub
      ⟨rfl, hsub.1, Nat.le_trans hsetup.2.1.size hr.before.fits,
        Nat.le_trans hsetup.2.1.work hr.before.workFits, hsub.2.1, hsub.2.2.2.1, hr.before.agrees,
        hsub.2.2.2.2.1, hi, fun t ht =>
        ((hr.before.dest t (hsub.2.2.1 t ht)).keep (Keeps.tick.then hof.keeps) hsetup.1).1, hev,
        hvis⟩
  exact
    ih
      ⟨g.retTree, g.cells, oS, ⟨g.low.scope, g.low.dest, a₀, a₁, sc⟩,
        ⟨g.chk.ctx, tyS, g.chk.loans, g.chk.liveAfter⟩, g.st₁.tick, g.st₂.tick, m₁, m₂, outS₁,
        outS₂⟩
      ⟨ctS, hg.rctx.sub fun s sg m => hsub.2.2.2.2.1.1 (s, sg) m,
        mkRun hg.r₁ hsetup.2.2.1 ctS.inv₁ hsub.2.2.2.2.2.1 hsub.2.2.2.2.2.2.2.1,
        mkRun hg.r₂ hsetup.2.2.2.1 ctS.inv₂ hsub.2.2.2.2.2.2.1 hsub.2.2.2.2.2.2.2.2,
        hsetup.2.2.2.2.1, hsetup.2.2.2.2.2,
        DestAgree.of_onlyFresh (fst₁ := { g.fst₁ with cost := g.fst₁.cost + 1 }) (fst₂ :=
          { g.fst₂ with cost := g.fst₂.cost + 1 }) hg.hd hsetup.1 hsetup.2.2.1 hsetup.2.2.2.1,
        hg.hnc⟩

/-- Stepping across a `testEq` comparison and `.ite (.slot dst) thenBr elseBr` on equal public
operands reduces to the matching branch. -/
public theorem publicTestEq_ite {lctx₁ lctx₂ fst₁ fst₂ P dst n c op thenBr elseBr}
    (hw :
      op.eval fst₁.frame = BitVec.ofNat 64 n ∧
        op.eval fst₂.frame = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧ c < 2 ^ 64)
    (hT :
      n = c →
        P ∧
          SameLeak lctx₁ lctx₂ thenBr
            { fst₁ with
              frame :=
                fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }
            { fst₂ with
              frame :=
                fst₂.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) })
    (hF :
      n ≠ c →
        P ∧
          SameLeak lctx₁ lctx₂ elseBr
            { fst₁ with
              frame :=
                fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }
            { fst₂ with
              frame :=
                fst₂.frame.set dst
                  (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }) :
    P ∧
      SameLeak lctx₁ lctx₂ (.seq (.bin dst .eq op (.imm c)) (.ite (.slot dst) thenBr elseBr)) fst₁
        fst₂ := by
  by_cases same : n = c
  · obtain ⟨hp, slT⟩ := hT same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [hw.1, hw.2.1]
    have hs : BitVec.ofNat 64 n = BitVec.ofNat 64 c := congrArg (BitVec.ofNat 64) same
    exact
      SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs])
        (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs]) slT
  · obtain ⟨hp, slF⟩ := hF same
    have hv0 : Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c) = 0#64 :=
      ite_eq_right_iff.2 fun heq => absurd ((ofNat_eq_iff n c hw.2.2.1 hw.2.2.2).1 heq) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [hw.1, hw.2.1]
    exact
      SameLeak.ite_false (by simpa [Flat.Operand.eval, Flat.Frame.set] using hv0)
        (by simpa [Flat.Operand.eval, Flat.Frame.set] using hv0) slF

/-- `ChainReady` advances across writing a fresh test slot and monotonic allocator growth. -/
private theorem chainReady_step {m m' f op cases cases' n dst val}
    (hr : ChainReady (w := 64) m f op cases n) (hle : m.nextSlot ≤ dst) (hg : Alloc.Grows m m')
    (hsub : ∀ c ∈ cases', c ∈ cases) :
    ChainReady (w := 64) m' { f with frame := f.frame.set dst val } op cases' n :=
  ⟨hr.w_pos, by rw [(OnlyFresh.set (fst := f) hle val).operand hr.below, hr.word], fun j hj =>
    Nat.lt_of_lt_of_le (hr.below j hj) hg.slots, hr.small, fun c' hc' =>
    hr.casesSmall c' (hsub c' hc')⟩

/-- Walking a lowered `switch` case chain on equal public scrutinees preserves `SameLeak`. -/
public theorem cases_sameLeak {lctx₁ lctx₂ scope dflt op dest n P m m' code fst₁ fst₂}
    (cases : List Nat) (arms : ExpList)
    (hready :
      lowerCases scope cases arms dflt op dest m = .ok (code, m') ∧
        ChainReady m fst₁ op cases n ∧ ChainReady m fst₂ op cases n)
    (hbr :
      (firstCase cases n = none →
          ∀ fst₁' fst₂',
            OnlyFresh m fst₁ fst₁' →
              OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ dflt fst₁' fst₂') ∧
        ∀ k arm m₀ m₀' armCode fst₁' fst₂',
          firstCase cases n = some k →
            armAt arms k = some arm →
            lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            OnlyFresh m fst₁ fst₁' →
            OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') :
    P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  induction cases generalizing arms m m' code fst₁ fst₂ with
  | nil =>
    cases arms with
    | nil =>
      obtain ⟨hcode, _⟩ := M.pure_ok.1 hready.1
      rw [← hcode]
      exact hbr.1 rfl fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
    | cons _ _ =>
      have hl := hready.1
      simp [lowerCases_nil_cons] at hl
  | cons c cs ih =>
    cases arms with
    | nil =>
      have hl := hready.1
      simp [lowerCases_cons_nil] at hl
    | cons arm
      rest =>
      obtain ⟨_, a₁, htest⟩ :=
        mBind_ok (by simpa only [lowerCases_cons_cons, testEq] using hready.1)
      obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok htest.1
      obtain ⟨armCode, a₂, armLow⟩ := mBind_ok htest.2
      obtain ⟨others, a₃, othersLow⟩ := mBind_ok armLow.2
      obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
      have g₁ : Alloc.Grows m a₂ := (Alloc.Grows.bump m 1).trans (grows_lowerExp' armLow.1)
      have fr₁ := OnlyFresh.set (fst := fst₁) (Nat.le_refl m.nextSlot)
      have fr₂ := OnlyFresh.set (fst := fst₂) (Nat.le_refl m.nextSlot)
      rw [← hcode]
      exact
        publicTestEq_ite
          ⟨hready.2.1.word, hready.2.2.word, hready.2.1.small, hready.2.1.casesSmall c (by simp)⟩
          (fun same =>
            hbr.2 0 arm _ _ armCode _ _ (by simp [firstCase, same]) rfl armLow.1
              (Alloc.Grows.bump m 1)
              (by
                rw [← hm']
                exact lowerCases_grows rest scope cs dflt op dest a₂ others a₃ othersLow.1)
              (fr₁ _) (fr₂ _))
          fun same => by
          have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
            simp [firstCase, Ne.symm same]
          exact
            ih rest
              ⟨by simpa [hm'] using othersLow.1,
                chainReady_step hready.2.1 (Nat.le_refl _) g₁ fun _ hc => by simp [hc],
                chainReady_step hready.2.2 (Nat.le_refl _) g₁ fun _ hc => by simp [hc]⟩
              ⟨fun hnone f1 f2 of1 of2 =>
                hbr.1 (by simp [rest', hnone]) f1 f2 ((fr₁ _).trans (of1.mono g₁.slots))
                  ((fr₂ _).trans (of2.mono g₁.slots)),
                fun k' arm' m₀ m₀' ac f1 f2 hf hat hl g₀ g₁' of1 of2 =>
                hbr.2 (k' + 1) arm' m₀ m₀' ac f1 f2 (by simp [rest', hf])
                  (by simpa [armAt] using hat) hl (g₁.trans g₀) g₁'
                  ((fr₁ _).trans (of1.mono g₁.slots)) ((fr₂ _).trans (of2.mono g₁.slots))⟩

/-- Walking a lowered `matchEnum` arm chain on equal public tags preserves `SameLeak`. -/
public theorem arms_sameLeak {lctx₁ lctx₂ scope payloads op payload dest n P k m m' code fst₁ fst₂}
    (arms : ExpList)
    (hready :
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') ∧
        ChainReady m fst₁ op [] n ∧ ChainReady m fst₂ op [] n ∧ k ≤ n ∧ (armAt arms (n - k)).isSome)
    (harm :
      ∀ arm m₀ m₀' armCode fst₁' fst₂',
        armAt arms (n - k) = some arm →
          lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
          Alloc.Grows m m₀ →
          Alloc.Grows m₀' m' →
          OnlyFresh m fst₁ fst₁' →
          OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') :
    P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  cases arms with
  | nil => exact absurd hready.1 (by simp [lowerArms])
  | cons arm rest =>
    cases rest with
    | nil =>
      have hnk : n = k := by
        have := hready.2.2.2.1
        cases hd : n - k <;> simp_all [armAt]
        omega
      exact
        harm arm m m' code fst₁ fst₂ (by simp [hnk, armAt]) (by simpa [hnk] using hready.1)
          (Alloc.Grows.refl _) (Alloc.Grows.refl _) (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
    | cons arm' rest' =>
      have whole := hready.1
      rw [lowerArms_cons] at whole
      cases hk : payloads.get? k with
      | none => simp [hk, M.bind_ok] at whole
      | some pty =>
        rw [hk] at whole
        obtain ⟨armCode, a₁, armLow⟩ := mBind_ok (mPure_bind_ok whole)
        obtain ⟨_, a₂, htest⟩ := mBind_ok (by simpa only [testEq] using armLow.2)
        obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok htest.1
        obtain ⟨others, a₃, othersLow⟩ := mBind_ok htest.2
        obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
        have gArm :=
          lowerArms_grows (.cons arm .nil) scope payloads k op payload dest m armCode a₁
            (by simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1)
        have g₁ := gArm.trans (Alloc.Grows.bump a₁ 1)
        have fr₁ := OnlyFresh.set (fst := fst₁) gArm.slots
        have fr₂ := OnlyFresh.set (fst := fst₂) gArm.slots
        rw [← hcode]
        exact
          publicTestEq_ite
            ⟨hready.2.1.word, hready.2.2.1.word, hready.2.1.small,
              Nat.lt_of_le_of_lt hready.2.2.2.1 hready.2.1.small⟩
            (fun same =>
              harm arm m a₁ armCode _ _ (by simp [same, armAt])
                (by simpa [same, lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1)
                (Alloc.Grows.refl _)
                ((Alloc.Grows.bump a₁ 1).trans
                  (by
                    rw [← hm']
                    exact
                      lowerArms_grows (.cons arm' rest') scope payloads (k + 1) op payload dest
                        { a₁ with nextSlot := a₁.nextSlot + 1 } others a₃ othersLow.1))
                (fr₁ _) (fr₂ _))
            fun same => by
            have hsub : n - k = n - (k + 1) + 1 := by
              have := hready.2.2.2.1
              omega
            exact
              arms_sameLeak (.cons arm' rest')
                ⟨by simpa [hm'] using othersLow.1,
                  chainReady_step hready.2.1 gArm.slots g₁ fun _ hc => hc,
                  chainReady_step hready.2.2.1 gArm.slots g₁ fun _ hc => hc,
                  Nat.lt_of_le_of_ne hready.2.2.2.1 (Ne.symm same), by
                  simpa [hsub, armAt] using hready.2.2.2.2⟩
                fun arm₀ m₀ m₀' ac f1 f2 hat hl g₀ g₁' of1 of2 =>
                harm arm₀ m₀ m₀' ac f1 f2 (by simpa [hsub, armAt] using hat) hl (g₁.trans g₀) g₁'
                  ((fr₁ _).trans (of1.mono g₁.slots)) ((fr₂ _).trans (of2.mono g₁.slots))

end Millipede.LowerCt

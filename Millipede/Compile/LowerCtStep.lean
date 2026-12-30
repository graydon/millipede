module

public import Millipede.Compile.LowerCtAtoms
import Millipede.Meta.ProofTactics

/-!
# Expression-level step combinators for constant-time lowering

Provides the compositional relational step calculus shared across the expression cases in
`Millipede.Compile.LowerCtExpr`. Each expression proof composes primitive steps through `CtTail`,
`StepSameLeak`, and the step combinators here instead of repeating operational `SameLeak`,
`Reaches`, `Finish`, and `LabelSound.Lock` plumbing.

## Theorem map

* Ticked continuation runner: `CtTail.runTick`.
* Ambient expression contexts: `PairEnv`, `CtRunCtx`, `DestNotCell`, `RunSpec`, `OneRun`,
  `ExpCtx`, `ExpCtx.Ok`, `ExpCtx.Goal`, `SameLeakHyp`, `SameLeakArmsHyp`, `FinishNormal`,
  `CtInv.update`, `destAgree_of_keeps`.
* Leaf, atom, and place steps: `sameLeak_of_safeFlat`, `of_safeFlat`, `safe_atomSrc_copy`,
  `twoAtom_pub_reaches`, `resolve_pub_frame`.
* Fresh-home and pushed-variable steps: `HomePrep`, `homeShape_sameLeak`, `PrepHomeOut`,
  `prepIntoHome`, `runPushedBody`.
* Subexpression sequencing: `SubExpNormal`, `stopStates_of_match`, `subExp_seq_sameLeak`.
* Public branches and branch chains: `runBranch`, `cases_sameLeak`, `arms_sameLeak`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Ticked continuation runner -/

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
  | normal fst' =>
    obtain ⟨hk, hrest⟩ := fin
    exact ⟨fst', rfl, hk, hrest.2.1, hrest.2.2⟩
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

/-- Proof-only evaluation and typing premises for `CtRunCtx.lock`. -/
public structure LockRunIn (pe : PairEnv) (e e₀ : Exp) (st₁ st₂ : Core.State)
    (r₁ r₂ : Core.Outcome) : Prop where
  /-- every visited subexpression in the first run is typed -/
  typed₁ : ∀ x ∈ Borrow.NoAlias.visits pe.run₁.core e st₁, TypeSound.Typed pe.run₁.core x
  /-- every visited subexpression in the second run is typed -/
  typed₂ : ∀ x ∈ Borrow.NoAlias.visits pe.run₂.core e st₂, TypeSound.Typed pe.run₂.core x
  /-- every call site of `e` appears in `e₀` -/
  calls : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀
  /-- first Core run evaluates `e` to `r₁` -/
  eval₁ : e.eval pe.run₁.core st₁ = some r₁
  /-- second Core run evaluates `e` to `r₂` -/
  eval₂ : e.eval pe.run₂.core st₂ = some r₂

/-- `LabelSound.lock` applies using the environment and callee assumptions in `CtRunCtx`. -/
public theorem CtRunCtx.lock {pe e e₀ retTree cells out st₁ st₂ r₁ r₂} (rctx : CtRunCtx pe e₀)
    (hchk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, retTree⟩ cells false e = .ok out)
    (hrel : LabelSound.Rel ⟨pe.lctx₁.labels, cells⟩ st₁ st₂)
    (hrun : LockRunIn pe e e₀ st₁ st₂ r₁ r₂) :
    LabelSound.Lock ⟨pe.lctx₁.labels, retTree⟩ cells out r₁ r₂ :=
  LabelSound.lock (s :=
    ⟨⟨⟨pe.lctx₁.labels, retTree⟩, pe.env, .w64, pe.o₁, pe.o₂⟩, e, cells, out, st₁, st₂, r₁, r₂⟩)
    (ctCheck_implies_check' hchk) hrel
    ⟨rctx.envOk, rctx.ext, rctx.agree, typed_of_coreEq rctx.env₁ hrun.typed₁,
      typed_of_coreEq rctx.env₂ hrun.typed₂, fun s sg hs => rctx.calls s sg (hrun.calls s sg hs),
      eval_of_coreEq rctx.env₁ hrun.eval₁, eval_of_coreEq rctx.env₂ hrun.eval₂⟩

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

/-- Proof-only paired `Keeps` and allocator growth evidence for `destAgree_of_keeps`. -/
public structure KeepsPair (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (ty : Option Ty)
    (written : Dest) (fst₁ fst₂ fst₁' fst₂' : Flat.State 64) : Prop where
  /-- allocator grows monotonically from `a₀` to `a₁` -/
  grows : Alloc.Grows a₀ a₁
  /-- first run preserves untouched slots and memory -/
  keeps₁ : Keeps pr.run₁ scope a₀ ty written fst₁ fst₁'
  /-- second run preserves untouched slots and memory -/
  keeps₂ : Keeps pr.run₂ scope a₀ ty written fst₂ fst₂'

/-- `DestAgree` is preserved across `Keeps` when the tracked destination aliases no live cell and
is disjoint from destination writes. -/
public theorem destAgree_of_keeps {pr scope a₀ a₁ ty written tracked fst₁ fst₂ fst₁' fst₂'}
    (hd : DestAgree a₀ tracked fst₁ fst₂) (hnc : DestNotCell pr scope tracked)
    (hk : KeepsPair pr scope a₀ a₁ ty written fst₁ fst₂ fst₁' fst₂')
    (hdisj : ∀ a o, tracked = .mem a o → a ∉ destWrites written) :
    DestAgree a₁ tracked fst₁' fst₂' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hk.grows.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  exact
    ⟨by
      rw [hk.keeps₁.slots a hlt (fun c hc ha => absurd ha (nc₁ c hc)) (hdisj a o heq),
        hk.keeps₂.slots a hlt (fun c hc ha => absurd ha (nc₂ c hc)) (hdisj a o heq), heq_s],
      Nat.lt_of_lt_of_le hlt hk.grows.slots⟩

/-- Pushing a fresh variable preserves `DestNotCell` for any earlier `DestAgree` destination. -/
private theorem destNotCell_push {pr scope a₀ a₁ nv dest}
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

/-- Proof-only premises to restrict a `OneRun` from `rs` to a subexpression `rs'`. -/
public structure SubRunIn (rs rs' : RunSpec) : Prop where
  /-- subexpression runs under the same `Run` -/
  runEq : rs'.run = rs.run
  /-- lowering `rs'.exp` yields `(rs'.low.code, rs'.low.after)` -/
  lowered :
    lowerExp rs'.low.scope rs'.exp rs'.low.dest rs'.low.before = .ok (rs'.low.code, rs'.low.after)
  /-- lowered data usage fits in `rs'.run.dataBytes` -/
  fits : rs'.low.after.dataMax ≤ rs'.run.dataBytes
  /-- lowered work fits in `rs'.run.work` -/
  workFits : rs'.low.after.work ≤ rs'.run.work
  /-- `rs'.exp` type-checks to `rs'.chk.ty` -/
  typed : Check.typeOf rs'.chk.ctx rs'.exp = .ok rs'.chk.ty
  /-- `rs'.exp` passes borrow checking -/
  borrowed : ∃ x, Borrow.borrowExp rs'.chk.ctx rs'.chk.loans rs'.chk.liveAfter rs'.exp = .ok x
  /-- scope agrees with typing context -/
  agrees : Agrees rs'.low.scope rs'.chk.ctx
  /-- every call, extern, and syscall site in `rs'.exp` appears in `rs.exp` -/
  sites : SitesWithin rs'.exp rs.exp
  /-- Core and Flat invariant holds before `rs'.exp` -/
  inv : Inv rs'.run rs'.low.scope rs'.low.before rs'.st rs'.fst
  /-- destination is valid whenever `rs'.chk.ty` is `some t` -/
  dest :
    ∀ t, rs'.chk.ty = some t → DestOk rs'.run rs'.low.scope rs'.low.before rs'.fst t rs'.low.dest
  /-- Core evaluation of `rs'.exp` yields `rs'.out` -/
  eval : rs'.exp.eval rs'.run.core rs'.st = some rs'.out
  /-- every visited Core node of `rs'.exp` is visited during `rs.exp` -/
  visits :
    ∀ v ∈ Borrow.NoAlias.visits rs'.run.core rs'.exp rs'.st,
      v ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st

/-- A `OneRun` restricts to any subexpression with valid lowering, typing, borrow, and visit
evidence. -/
public theorem OneRun.sub {rs rs' : RunSpec} (r : OneRun rs) (h : SubRunIn rs rs') :
    OneRun rs' := by
  have hcal := r.before.callees
  have hsound := r.before.sound
  have htyp := r.typed
  have hvis := h.visits
  rw [← h.runEq] at hcal hsound htyp hvis
  exact
    ⟨⟨h.lowered, h.fits, h.workFits, h.typed, h.borrowed, h.agrees, hcal.mono h.sites, h.inv,
        fun v mv => hsound v (hvis v mv), h.dest⟩,
      h.eval, fun x mx => htyp x (hvis x mx)⟩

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

/-- Proof-only publicity premises for `safe_atomSrc_copy`. -/
public structure AtomSrcCopyPub (pub : SlotSet) (scope : Lower.Scope) (a₀ : Alloc) (dst : Nat) :
    Prop where
  /-- scope targets 64-bit lowering -/
  width : scope.width = .w64
  /-- public slots lie below `a₀.nextSlot` -/
  bounded : pub.Bounded a₀.nextSlot
  /-- destination base slot is public -/
  dstPub : pub dst

/-- Lowering an atom via `atomSrc` followed by `copy` into a public memory destination is
`SafeFlat` and preserves `pub`. -/
public theorem safe_atomSrc_copy {pub scope a₀ a₁ a₂ atom c₁ src ty c₂ pty dst off}
    (hs : AtomSrcCopyPub pub scope a₀ dst)
    (hsrc : Lower.atomSrc scope atom a₀ = .ok ((c₁, src, ty), a₁))
    (hcp : Lower.copy scope.width pty src (.mem dst off) a₁ = .ok (c₂, a₂)) :
    SafeFlat pub (.seq c₁ c₂) pub ∧ a₀.nextSlot ≤ a₂.nextSlot := by
  have hso := safe_atomSrc_step (pub := pub) hs.bounded hsrc
  have hcp64 : Lower.copy .w64 pty src (.mem dst off) a₁ = .ok (c₂, a₂) := by
    rw [← hs.width]
    exact hcp
  refine
    ⟨(SafeFlatBr.seq hso.safe
            (safe_copy
              ⟨hso.bounded, fun _ _ h' => by
                cases h'
                simp, fun _ _ hdp => by
                cases hdp
                exact hso.le _ hs.dstPub, by rintro _a _o _g _h ⟨⟩⟩
              hcp64)).weaken_post
        fun k hk => ⟨hso.le k hk, by simp [destWrites]⟩,
      ((grows_atomSrc' hsrc).trans (grows_copy' hcp64)).slots⟩

/-- Combined public slot set for a destination and two lowered scalar operands. -/
public abbrev twoAtomPub (dest : Dest) (a b : Flat.Operand) : SlotSet :=
  ((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)

/-- Proof-only publicity and evaluation premises for `twoAtom_pub_reaches`. -/
public structure TwoAtomPubIn (cs : CtState) (lhs rhs : Atom) (ty : Core.Scalar) (ll lr : LabelTree)
    (v₁ v₂ : Nat) : Prop where
  /-- left atom has label `ll` -/
  labelL : atomLabel cs.cells lhs = .ok ll
  /-- right atom has label `lr` -/
  labelR : atomLabel cs.cells rhs = .ok lr
  /-- left label is public -/
  pubL : ll.isSecret = false
  /-- right label is public -/
  pubR : lr.isSecret = false
  /-- left atom evaluates to scalar `v₁` in the first state -/
  evalL : lhs.evalScalar .w64 cs.st₁.cells ty = some v₁
  /-- right atom evaluates to scalar `v₂` in the first state -/
  evalR : rhs.evalScalar .w64 cs.st₁.cells ty = some v₂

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

/-- Paired states and proof evidence returned by `twoAtom_pub_reaches`. This mixes data and proof
evidence. -/
public structure TwoAtomReaches (pr : PairRuns) (before a₂ : Alloc) (dest : Dest)
    (c1 c2 : Flat.Stmt) (a b : Flat.Operand) (fst₁ fst₂ : Flat.State 64) where
  /-- first run state after lowering the first atom -/
  m₁₁ : Flat.State 64
  /-- second run state after lowering the first atom -/
  m₂₁ : Flat.State 64
  /-- first run state after lowering both atoms -/
  m₁₂ : Flat.State 64
  /-- second run state after lowering both atoms -/
  m₂₂ : Flat.State 64
  /-- relational safety and agreement evidence -/
  out : TwoAtomOut pr before a₂ dest c1 c2 a b fst₁ fst₂ m₁₁ m₂₁ m₁₂ m₂₂

/-- Lowering two public scalar atoms sequentially yields reaching, leakage, and agreement evidence
in `TwoAtomReaches`. -/
public theorem twoAtom_pub_reaches {cs a₁ a₂ dest lhs rhs c1 c2 a b ty ll lr v₁ v₂} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst₁ cs.fst₂)
    (hlow :
      Lower.atomOperand cs.scope lhs cs.alloc = .ok ((c1, a), a₁) ∧
        Lower.atomOperand cs.scope rhs a₁ = .ok ((c2, b), a₂))
    (hpub : TwoAtomPubIn cs lhs rhs ty ll lr v₁ v₂) :
    Nonempty (TwoAtomReaches cs.pr cs.alloc a₂ dest c1 c2 a b cs.fst₁ cs.fst₂) := by
  have hg₁ := grows_atomOperand' hlow.1
  have hg₂ := grows_atomOperand' hlow.2
  obtain ⟨m₁₁, m₂₁, out₁⟩ :=
    atomOperand_pub_eq (req := ⟨lhs, c1, a, a₁, ll, ty, v₁⟩) ct
      ⟨hlow.1, hpub.labelL, hpub.pubL, Atom.evalScalar_eval hpub.evalL⟩
  have ct₁ := ct.ofFresh hg₁ out₁.fresh₁ out₁.fresh₂
  obtain ⟨m₁₂, m₂₂, out₂⟩ :=
    atomOperand_pub_eq (req := ⟨rhs, c2, b, a₂, lr, ty, v₂⟩) ct₁
      ⟨hlow.2, hpub.labelR, hpub.pubR, Atom.evalScalar_eval hpub.evalR⟩
  have ha_lt : ∀ k, a = .slot k → k < a₁.nextSlot := fun k hk =>
    atomOperand_below (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁
      ⟨lhs, c1, k, a₁⟩ (by simpa [hk] using hlow.1)
  have hd₂ := (hd.of_onlyFresh hg₁ out₁.fresh₁ out₁.fresh₂).of_onlyFresh hg₂ out₂.fresh₁ out₂.fresh₂
  have hda := out₂.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans out₂.fresh₂.dataAddr.symm)
  refine
    ⟨⟨m₁₁, m₂₁, m₁₂, m₂₂, out₁.step, out₂.step, out₁.fresh₁.trans (out₂.fresh₁.mono hg₁.slots),
        out₁.fresh₂.trans (out₂.fresh₂.mono hg₁.slots), ?_, ?_, by cases a <;> simp, by
        cases b <;> simp⟩⟩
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

/-- Proof-only allocator growth and `HomeShape` premises for `prepIntoHome`. -/
public structure PrepHomeIn {pe e} (g : ExpCtx pe e) (a₀ aPart aEnd : Alloc) (nv : Var)
    (hc : Flat.Stmt) (hdH : Dest) : Prop where
  /-- allocator grows from `g.low.before` to `a₀` -/
  grows₀ : Alloc.Grows g.low.before a₀
  /-- allocator grows from `a₀` to `aPart` -/
  growsPart : Alloc.Grows a₀ aPart
  /-- `aPart.dataMax` fits in the first run's frame -/
  fitsPart₁ : aPart.dataMax ≤ pe.run₁.dataBytes
  /-- `aPart.dataMax` fits in the second run's frame -/
  fitsPart₂ : aPart.dataMax ≤ pe.run₂.dataBytes
  /-- `aEnd.dataMax` fits in the first run's frame -/
  fitsEnd₁ : aEnd.dataMax ≤ pe.run₁.dataBytes
  /-- `aEnd.dataMax` fits in the second run's frame -/
  fitsEnd₂ : aEnd.dataMax ≤ pe.run₂.dataBytes
  /-- `aEnd.work` fits in the first run's work budget -/
  workEnd₁ : aEnd.work ≤ pe.run₁.work
  /-- `aEnd.work` fits in the second run's work budget -/
  workEnd₂ : aEnd.work ≤ pe.run₂.work
  /-- home-allocation shape for `nv` -/
  shape : HomeShape g.low.scope.width nv.ty a₀ nv.home hc hdH aPart

/-- Proof-only initializer lowering, typing, borrow, and evaluation premises for `prepIntoHome`. -/
public structure PrepPartIn {pe e} (g : ExpCtx pe e) (part : Exp) (aPart aEnd : Alloc) (nv : Var)
    (partCode : Flat.Stmt) (hdH : Dest) (tyP : Option Ty) (liveP : List Nat)
    (outP₁ outP₂ : Core.Outcome) : Prop where
  /-- lowering `part` into `hdH` produces `(partCode, aEnd)` -/
  lowered : lowerExp g.low.scope part hdH aPart = .ok (partCode, aEnd)
  /-- `part` type-checks to `tyP` -/
  typed : Check.typeOf g.chk.ctx part = .ok tyP
  /-- any normal result type of `part` matches `nv.ty` -/
  tyEq : ∀ t', tyP = some t' → t' = nv.ty
  /-- `part` passes borrow checking -/
  borrowed : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans liveP part = .ok x
  /-- every site in `part` appears in `e` -/
  sites : SitesWithin part e
  /-- first Core run evaluates `part` to `outP₁` -/
  eval₁ : part.eval pe.run₁.core g.st₁.tick = some outP₁
  /-- second Core run evaluates `part` to `outP₂` -/
  eval₂ : part.eval pe.run₂.core g.st₂.tick = some outP₂
  /-- every Core node visited by `part` is visited by `e` -/
  visits :
    ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core part st.tick → v ∈ Borrow.NoAlias.visits run.core e st

/-- Preparing a fresh home for `nv` yields both `OneRun`s for `part`. -/
public theorem prepIntoHome {pe e part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂}
    {g : ExpCtx pe e} (hg : g.Ok) (hhome : PrepHomeIn g a₀ aPart aEnd nv hc hdH)
    (hpart : PrepPartIn g part aPart aEnd nv partCode hdH tyP liveP outP₁ outP₂) :
    ∃ fstH₁ fstH₂,
      PrepHomeOut g part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂ fstH₁ fstH₂ := by
  have ct₀ := hg.ct.tick.ofFresh hhome.grows₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fstH₁, fstH₂, hp⟩ := homeShape_sameLeak ct₀ hhome.shape ⟨hhome.fitsPart₁, hhome.fitsPart₂⟩
  have mkInv :
    ∀ {rn : Run .w64} {st : Core.State} {fst fstH : Flat.State 64},
      Inv rn g.low.scope g.low.before st fst →
        Inv rn g.low.scope a₀ st.tick { fst with cost := fst.cost + 1 } →
        OnlyFresh a₀ { fst with cost := fst.cost + 1 } fstH →
        Inv rn g.low.scope aPart st.tick { fstH with cost := fstH.cost + rn.work } :=
    fun hinv hi0 hof =>
    ((hof.inv hi0).realloc (hi0.allocated.grow hhome.growsPart)).withCost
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
      ⟨rfl, hpart.lowered, hf, hw, hpart.typed, hpart.borrowed, hr.before.agrees, hpart.sites, hi,
        fun t' ht => by
        rw [hpart.tyEq t' ht]
        exact ⟨hlh.dest.1, hlh.dest.2, hlh.dest.3, hlh.dest.4⟩, hev, hpart.visits⟩
  exact
    ⟨fstH₁, fstH₂, hp, ctP, mkRun hg.r₁ hhome.fitsEnd₁ hhome.workEnd₁ ctP.inv₁ hp.lh₁ hpart.eval₁,
      mkRun hg.r₂ hhome.fitsEnd₂ hhome.workEnd₂ ctP.inv₂ hp.lh₂ hpart.eval₂⟩

/-- Proof-only state, invariant, and frame-preservation premises for pushing a variable in
`runPushedBody`. -/
public structure PushedHomeIn {pe e} (g : ExpCtx pe e) (cell : LabelCheck.Cell) (nv : Var)
    (binder : Check.Binder) (aBind aBody : Alloc) (st₁' st₂' : Core.State) (v₁ v₂ : Val)
    (fstB₁ fstB₂ : Flat.State 64) : Prop where
  /-- first run's fresh home for `nv` -/
  fresh₁ : FreshHome pe.run₁ g.low.before aBind nv
  /-- second run's fresh home for `nv` -/
  fresh₂ : FreshHome pe.run₂ g.low.before aBind nv
  /-- first run preserves untouched outer state -/
  keeps₁ : Keeps pe.run₁ g.low.scope g.low.before none .none g.fst₁ fstB₁
  /-- second run preserves untouched outer state -/
  keeps₂ : Keeps pe.run₂ g.low.scope g.low.before none .none g.fst₂ fstB₂
  /-- first run's invariant in the extended scope -/
  inv₁ : Inv pe.run₁ (g.low.scope.push nv) aBind (Core.State.push st₁' v₁) fstB₁
  /-- second run's invariant in the extended scope -/
  inv₂ : Inv pe.run₂ (g.low.scope.push nv) aBind (Core.State.push st₂' v₂) fstB₂
  /-- relational label invariant in the extended cell stack -/
  rel :
    LabelSound.Rel ⟨pe.lctx₁.labels, cell :: g.cells⟩ (Core.State.push st₁' v₁)
      (Core.State.push st₂' v₂)
  /-- reference cells agree in the extended cell stack -/
  refAgree : RefAgree (cell :: g.cells) (Core.State.push st₁' v₁) (Core.State.push st₂' v₂)
  /-- `aBody.dataMax` fits in the first run's frame -/
  fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes
  /-- `aBody.dataMax` fits in the second run's frame -/
  fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes
  /-- `aBody.work` fits in the first run's work budget -/
  work₁ : aBody.work ≤ pe.run₁.work
  /-- `aBody.work` fits in the second run's work budget -/
  work₂ : aBody.work ≤ pe.run₂.work
  /-- binder mutability agrees with `nv.writable` -/
  writable : (binder == .local) = nv.writable

/-- Proof-only body lowering, typing, borrow, evaluation, and CT-check premises for
`runPushedBody`. -/
public structure PushedBodyIn {pe e} (g : ExpCtx pe e) (body : Exp) (cell : LabelCheck.Cell)
    (nv : Var) (binder : Check.Binder) (loans : List Borrow.Loan) (tyBody : Option Ty)
    (oB : LabelCheck.Out) (aBind aBody : Alloc) (bodyCode : Flat.Stmt) (st₁' st₂' : Core.State)
    (v₁ v₂ : Val) (outB₁ outB₂ : Core.Outcome) : Prop where
  /-- lowering `body` in the pushed scope produces `(bodyCode, aBody)` -/
  lowered : lowerExp (g.low.scope.push nv) body g.low.dest aBind = .ok (bodyCode, aBody)
  /-- `body` type-checks to `tyBody` -/
  typed : Check.typeOf (g.chk.ctx.push nv.ty binder) body = .ok tyBody
  /-- any normal result type of `body` matches `g.chk.ty` -/
  tyEq : ∀ t, tyBody = some t → g.chk.ty = some t
  /-- `body` passes borrow checking -/
  borrowed : ∃ x, Borrow.borrowExp (g.chk.ctx.push nv.ty binder) loans g.chk.liveAfter body = .ok x
  /-- every site in `body` appears in `e` -/
  sites : SitesWithin body e
  /-- first Core run evaluates `body` to `outB₁` -/
  eval₁ : body.eval pe.run₁.core (Core.State.push st₁' v₁) = some outB₁
  /-- second Core run evaluates `body` to `outB₂` -/
  eval₂ : body.eval pe.run₂.core (Core.State.push st₂' v₂) = some outB₂
  /-- visited nodes of `body` in the first run are visited by `e` -/
  visits₁ :
    ∀ x ∈ Borrow.NoAlias.visits pe.run₁.core body (Core.State.push st₁' v₁),
      x ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁
  /-- visited nodes of `body` in the second run are visited by `e` -/
  visits₂ :
    ∀ x ∈ Borrow.NoAlias.visits pe.run₂.core body (Core.State.push st₂' v₂),
      x ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂
  /-- `body` passes `LabelCheck.ctCheck` in the extended cell stack -/
  chk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = .ok oB
  /-- `body` passes `ctLowerOk` in the extended cell stack -/
  low : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = true

/-- Evaluating a body expression under one newly pushed variable yields `RefAgree` on the popped
outer cells and `SameLeak` on `bodyCode`. Shared by `letIn` and `matchEnum`. -/
public theorem runPushedBody
    {pe e body cell nv binder loans tyBody oB aBind aBody bodyCode st₁' st₂' v₁ v₂ fstB₁ fstB₂ outB₁
      outB₂}
    {g : ExpCtx pe e} (hg : g.Ok) (ihBody : SameLeakHyp pe body)
    (hpush : PushedHomeIn g cell nv binder aBind aBody st₁' st₂' v₁ v₂ fstB₁ fstB₂)
    (hbody :
      PushedBodyIn g body cell nv binder loans tyBody oB aBind aBody bodyCode st₁' st₂' v₁ v₂ outB₁
        outB₂) :
    RefAgree g.cells outB₁.state.pop outB₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ bodyCode fstB₁ fstB₂ := by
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
      ⟨rfl, hbody.lowered, hf, hw, hbody.typed, hbody.borrowed,
        hr.before.agrees.push nv hpush.writable, hbody.sites, hi, fun t ht =>
        ((((hr.before.dest t (hbody.tyEq t ht)).keep hk (Alloc.Grows.refl _)).1.push hfh).keep
            ((OnlyFresh.refl _ _).keeps (ty := none)) hfh.grows).1,
        hev, hvis⟩
  obtain ⟨hrefBody, slBody⟩ :=
    ihBody
      ⟨g.retTree, cell :: g.cells, oB, ⟨g.low.scope.push nv, g.low.dest, aBind, aBody, bodyCode⟩,
        ⟨g.chk.ctx.push nv.ty binder, tyBody, loans, g.chk.liveAfter⟩, Core.State.push st₁' v₁,
        Core.State.push st₂' v₂, fstB₁, fstB₂, outB₁, outB₂⟩
      ⟨hg.ct.update rfl ⟨hpush.inv₁, hpush.inv₂⟩ ⟨hpush.rel, hpush.refAgree⟩,
        hg.rctx.sub fun s sg m => hbody.sites.1 (s, sg) m,
        mkRun hg.r₁ hpush.fresh₁ hpush.keeps₁ hpush.inv₁ hpush.fits₁ hpush.work₁ hbody.eval₁
          hbody.visits₁,
        mkRun hg.r₂ hpush.fresh₂ hpush.keeps₂ hpush.inv₂ hpush.fits₂ hpush.work₂ hbody.eval₂
          hbody.visits₂,
        hbody.chk, hbody.low,
        destAgree_of_keeps hg.hd hg.hnc ⟨hpush.fresh₁.grows, hpush.keeps₁, hpush.keeps₂⟩
          (by simp [destWrites]),
        destNotCell_push ⟨_, _, hg.hd⟩ hg.hnc hpush.fresh₁ hpush.fresh₂⟩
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

/-- Proof-only predicate stating that whenever two subexpression outcomes stop with non-normal
signals, the enclosing expression's output states equal the subexpression's post-states. -/
public abbrev StopStatesEq (out₁ out₂ gOut₁ gOut₂ : Core.Outcome) : Prop :=
  ∀ sig₁ sig₂ st₁' st₂',
    out₁ = ⟨sig₁, st₁'⟩ →
      out₂ = ⟨sig₂, st₂'⟩ →
      (∀ v, sig₁ ≠ .normal v) → (∀ v, sig₂ ≠ .normal v) → gOut₁.state = st₁' ∧ gOut₂.state = st₂'

/-- Single-side early-exit state propagation out of a `match` on `some out`. -/
private theorem stopState_of_match_one {f out gOut sig st'}
    (ev :
      (match some (out : Core.Outcome) with
        | some ⟨.normal v, s⟩ => (f : Val → Core.State → Option Core.Outcome) v s
        | some ⟨sig, s⟩ => some ⟨sig, s⟩
        | none => none) =
        some gOut)
    (ho : out = ⟨sig, st'⟩) (hnn : ∀ v, sig ≠ .normal v) : gOut.state = st' := by
  rw [ho] at ev
  cases sig with
  | normal v => exact (hnn v rfl).elim
  | brk
  | cont
  | ret _ => exact congrArg Core.Outcome.state (Option.some.inj ev).symm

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
    StopStatesEq out₁ out₂ gOut₁ gOut₂ := fun _sig₁ _sig₂ _st₁' _st₂' ho₁ ho₂ hnn₁ hnn₂ =>
  ⟨stopState_of_match_one ev₁ ho₁ hnn₁, stopState_of_match_one ev₂ ho₂ hnn₂⟩

/-- Proof-only premises for running a subexpression prefix in `subExp_seq_sameLeak`. -/
public structure SubExpSeqIn {pe e} (g : ExpCtx pe e) (sub : Exp) (oSub : LabelCheck.Out)
    (low : Lowered) (chk : Checked) (fst₁ fst₂ : Flat.State 64) (charge₁ charge₂ : Nat)
    (out₁ out₂ : Core.Outcome) : Prop where
  /-- paired invariant for `sub` with pre-charged costs -/
  ct :
    CtInv
      ⟨pe.toPairRuns, g.cells, low.scope, low.before, g.st₁.tick, g.st₂.tick,
        { fst₁ with cost := fst₁.cost + charge₁ }, { fst₂ with cost := fst₂.cost + charge₂ }⟩
  /-- first `OneRun` for `sub` -/
  r₁ : OneRun ⟨pe.run₁, low, chk, sub, g.st₁.tick, { fst₁ with cost := fst₁.cost + charge₁ }, out₁⟩
  /-- second `OneRun` for `sub` -/
  r₂ : OneRun ⟨pe.run₂, low, chk, sub, g.st₂.tick, { fst₂ with cost := fst₂.cost + charge₂ }, out₂⟩
  /-- every call site of `sub` appears in `e` -/
  calls : ∀ s sg, (s, sg) ∈ Lower.callSites sub → (s, sg) ∈ Lower.callSites e
  /-- `sub` passes `LabelCheck.ctCheck` -/
  chk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oSub
  /-- `sub` passes `ctLowerOk` -/
  lowOk : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true
  /-- subexpression destination satisfies `DestAgree` -/
  hd :
    DestAgree low.before low.dest { fst₁ with cost := fst₁.cost + charge₁ }
      { fst₂ with cost := fst₂.cost + charge₂ }
  /-- subexpression destination aliases no live cell -/
  hnc : DestNotCell pe.toPairRuns low.scope low.dest
  /-- non-normal outcomes of `sub` propagate their post-states to `g.out₁`/`g.out₂` -/
  stopStates : StopStatesEq out₁ out₂ g.out₁ g.out₂

/-- Relational Hoare sequencing rule: runs subexpression `sub` via `ih`, automatically closes
early exits (`brk`/`cont`/`ret`) via `LabelSound.Lock` and `SameLeak.seq_stop`, and hands unpacked
normal outcomes in `SubExpNormal` to `hNorm`. -/
public theorem subExp_seq_sameLeak {pe e sub oSub low chk rest fst₁ fst₂ charge₁ charge₂ out₁ out₂}
    {g : ExpCtx pe e} (hg : g.Ok) (ih : SameLeakHyp pe sub)
    (hsub : SubExpSeqIn g sub oSub low chk fst₁ fst₂ charge₁ charge₂ out₁ out₂)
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
      ⟨hsub.ct, hg.rctx.sub hsub.calls, hsub.r₁, hsub.r₂, hsub.chk, hsub.lowOk, hsub.hd, hsub.hnc⟩
  have sl := slC.uncharge
  obtain ⟨f₁, finC₁⟩ := hsub.r₁.finish
  obtain ⟨f₂, finC₂⟩ := hsub.r₂.finish
  have fin₁ := finish_uncharge_exec finC₁
  have fin₂ := finish_uncharge_exec finC₂
  have hlk :=
    hg.rctx.lock hsub.chk hg.ct.rel.tick
      ⟨hsub.r₁.typed, hsub.r₂.typed, hsub.calls, hsub.r₁.eval, hsub.r₂.eval⟩
  have hag := hlk.agree (ctCheck_exit_false' hsub.chk)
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
        obtain ⟨hs₁, hs₂⟩ := hsub.stopStates _ sig₂ st₁' st₂' ho₁ ho₂ (by simp) hnn₂
        have is₁ : IsSeqStop (Flat.exec pe.lctx₁.ctx f₁ low.code fst₁) := by
          rw [← hg.ct.ctx₁]
          exact finish_nonNormal_stop fin₁ (by simp)
        have is₂ : IsSeqStop (Flat.exec pe.lctx₂.ctx f₂ low.code fst₂) := by
          rw [← hg.ct.ctx₂]
          exact finish_nonNormal_stop fin₂ hnn₂
        exact ⟨by simpa [hs₁, hs₂] using href, SameLeak.seq_stop ⟨⟨f₁, is₁⟩, ⟨f₂, is₂⟩⟩ sl⟩

/-! ## Public branch and branch-chain dispatch -/

/-- Proof-only allocator, fresh-slot, and CT-check setup premises for `runBranch`. -/
public structure BranchSetupIn {pe e} (g : ExpCtx pe e) (oS : LabelCheck.Out) (sub : Exp)
    (a₀ a₁ : Alloc) (m₁ m₂ : Flat.State 64) : Prop where
  /-- allocator grows from `g.low.before` to `a₀` -/
  grows₀ : Alloc.Grows g.low.before a₀
  /-- allocator grows from `a₁` to `g.low.after` -/
  growsEnd : Alloc.Grows a₁ g.low.after
  /-- first branch entry state modifies only fresh slots above `g.low.before` -/
  fresh₁ : OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } m₁
  /-- second branch entry state modifies only fresh slots above `g.low.before` -/
  fresh₂ : OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } m₂
  /-- branch passes `LabelCheck.ctCheck` -/
  chk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oS
  /-- branch passes `ctLowerOk` -/
  low : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true

/-- Proof-only lowering, typing, borrow, and evaluation premises for `runBranch`. -/
public structure BranchSubIn {pe e} (g : ExpCtx pe e) (sub : Exp) (a₀ a₁ : Alloc) (sc : Flat.Stmt)
    (tyS : Option Ty) (outS₁ outS₂ : Core.Outcome) : Prop where
  /-- lowering `sub` into `g.low.dest` yields `(sc, a₁)` -/
  lowered : lowerExp g.low.scope sub g.low.dest a₀ = .ok (sc, a₁)
  /-- `sub` type-checks to `tyS` -/
  typed : Check.typeOf g.chk.ctx sub = .ok tyS
  /-- any normal result type of `sub` matches `g.chk.ty` -/
  tyEq : ∀ t, tyS = some t → g.chk.ty = some t
  /-- `sub` passes borrow checking -/
  borrowed : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter sub = .ok x
  /-- every site in `sub` appears in `e` -/
  sites : SitesWithin sub e
  /-- first Core run evaluates `sub` to `outS₁` -/
  eval₁ : sub.eval pe.run₁.core g.st₁.tick = some outS₁
  /-- second Core run evaluates `sub` to `outS₂` -/
  eval₂ : sub.eval pe.run₂.core g.st₂.tick = some outS₂
  /-- visited nodes of `sub` in the first run are visited by `e` -/
  visits₁ :
    ∀ v ∈ Borrow.NoAlias.visits pe.run₁.core sub g.st₁.tick,
      v ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁
  /-- visited nodes of `sub` in the second run are visited by `e` -/
  visits₂ :
    ∀ v ∈ Borrow.NoAlias.visits pe.run₂.core sub g.st₂.tick,
      v ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂

/-- An induction hypothesis applies to any branch subexpression after fresh-slot setup. -/
public theorem runBranch {pe e oS sub a₀ a₁ sc tyS m₁ m₂ outS₁ outS₂} {g : ExpCtx pe e} (hg : g.Ok)
    (ih : SameLeakHyp pe sub) (hsetup : BranchSetupIn g oS sub a₀ a₁ m₁ m₂)
    (hsub : BranchSubIn g sub a₀ a₁ sc tyS outS₁ outS₂) :
    RefAgree g.cells outS₁.state outS₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ sc m₁ m₂ := by
  have ctS := hg.ct.tick.ofFresh hsetup.grows₀ hsetup.fresh₁ hsetup.fresh₂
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
      ⟨rfl, hsub.lowered, Nat.le_trans hsetup.growsEnd.size hr.before.fits,
        Nat.le_trans hsetup.growsEnd.work hr.before.workFits, hsub.typed, hsub.borrowed,
        hr.before.agrees, hsub.sites, hi, fun t ht =>
        ((hr.before.dest t (hsub.tyEq t ht)).keep (Keeps.tick.then hof.keeps) hsetup.grows₀).1, hev,
        hvis⟩
  exact
    ih
      ⟨g.retTree, g.cells, oS, ⟨g.low.scope, g.low.dest, a₀, a₁, sc⟩,
        ⟨g.chk.ctx, tyS, g.chk.loans, g.chk.liveAfter⟩, g.st₁.tick, g.st₂.tick, m₁, m₂, outS₁,
        outS₂⟩
      ⟨ctS, hg.rctx.sub fun s sg m => hsub.sites.1 (s, sg) m,
        mkRun hg.r₁ hsetup.fresh₁ ctS.inv₁ hsub.eval₁ hsub.visits₁,
        mkRun hg.r₂ hsetup.fresh₂ ctS.inv₂ hsub.eval₂ hsub.visits₂, hsetup.chk, hsetup.low,
        DestAgree.of_onlyFresh (fst₁ := { g.fst₁ with cost := g.fst₁.cost + 1 }) (fst₂ :=
          { g.fst₂ with cost := g.fst₂.cost + 1 }) hg.hd hsetup.grows₀ hsetup.fresh₁ hsetup.fresh₂,
        hg.hnc⟩

/-- Proof-only operand agreement and bounds for `publicTestEq_ite`. -/
private structure TestEqReady (fst₁ fst₂ : Flat.State 64) (op : Flat.Operand) (n c : Nat) :
    Prop where
  /-- `op` evaluates to `n` in the first frame -/
  word₁ : op.eval fst₁.frame = BitVec.ofNat 64 n
  /-- `op` evaluates to `n` in the second frame -/
  word₂ : op.eval fst₂.frame = BitVec.ofNat 64 n
  /-- `n` fits in 64 bits -/
  nLt : n < 2 ^ 64
  /-- constant `c` fits in 64 bits -/
  cLt : c < 2 ^ 64

/-- Stepping across a `testEq` comparison and `.ite (.slot dst) thenBr elseBr` on equal public
operands reduces to the matching branch. -/
private theorem publicTestEq_ite {lctx₁ lctx₂ fst₁ fst₂ P dst n c op thenBr elseBr}
    (hw : TestEqReady fst₁ fst₂ op n c)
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
    rw [hw.word₁, hw.word₂]
    have hs : BitVec.ofNat 64 n = BitVec.ofNat 64 c := congrArg (BitVec.ofNat 64) same
    exact
      SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs])
        (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs]) slT
  · obtain ⟨hp, slF⟩ := hF same
    have hv0 : Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c) = 0#64 :=
      ite_eq_right_iff.2 fun heq => absurd ((ofNat_eq_iff n c hw.nLt hw.cLt).1 heq) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [hw.word₁, hw.word₂]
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

/-- Proof-only lowering and `ChainReady` premises for `cases_sameLeak`. -/
public structure CasesReady (scope : Lower.Scope) (cases : List Nat) (arms : ExpList)
    (dflt : Flat.Stmt) (op : Flat.Operand) (dest : Dest) (n : Nat) (m m' : Alloc) (code : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- lowering the case chain yields `(code, m')` -/
  lowered : lowerCases scope cases arms dflt op dest m = .ok (code, m')
  /-- first state satisfies `ChainReady` -/
  ready₁ : ChainReady m fst₁ op cases n
  /-- second state satisfies `ChainReady` -/
  ready₂ : ChainReady m fst₂ op cases n

/-- Proof-only default and arm branch handlers for `cases_sameLeak`. -/
public structure CasesHandlers (lctx₁ lctx₂ : Flat.LeakCtx 64) (scope : Lower.Scope)
    (cases : List Nat) (arms : ExpList) (dflt : Flat.Stmt) (dest : Dest) (n : Nat) (P : Prop)
    (m m' : Alloc) (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- handler when no case matches and control falls through to `dflt` -/
  onDflt :
    firstCase cases n = none →
      ∀ fst₁' fst₂',
        OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ dflt fst₁' fst₂'
  /-- handler when case `k` matches and control enters `arm` -/
  onArm :
    ∀ k arm m₀ m₀' armCode fst₁' fst₂',
      firstCase cases n = some k →
        armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ →
        Alloc.Grows m₀' m' →
        OnlyFresh m fst₁ fst₁' →
        OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂'

/-- Walking a lowered `switch` case chain on equal public scrutinees preserves `SameLeak`. -/
public theorem cases_sameLeak {lctx₁ lctx₂ scope dflt op dest n P m m' code fst₁ fst₂}
    (cases : List Nat) (arms : ExpList)
    (hready : CasesReady scope cases arms dflt op dest n m m' code fst₁ fst₂)
    (hbr : CasesHandlers lctx₁ lctx₂ scope cases arms dflt dest n P m m' fst₁ fst₂) :
    P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  induction cases generalizing arms m m' code fst₁ fst₂ with
  | nil =>
    cases arms with
    | nil =>
      obtain ⟨hcode, _⟩ := M.pure_ok.1 hready.lowered
      rw [← hcode]
      exact hbr.onDflt rfl fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
    | cons _ _ =>
      have hl := hready.lowered
      simp [lowerCases_nil_cons] at hl
  | cons c cs ih =>
    cases arms with
    | nil =>
      have hl := hready.lowered
      simp [lowerCases_cons_nil] at hl
    | cons arm
      rest =>
      obtain ⟨_, a₁, htest⟩ :=
        mBind_ok (by simpa only [lowerCases_cons_cons, testEq] using hready.lowered)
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
          ⟨hready.ready₁.word, hready.ready₂.word, hready.ready₁.small,
            hready.ready₁.casesSmall c (by simp)⟩
          (fun same =>
            hbr.onArm 0 arm _ _ armCode _ _ (by simp [firstCase, same]) rfl armLow.1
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
                chainReady_step hready.ready₁ (Nat.le_refl _) g₁ fun _ hc => by simp [hc],
                chainReady_step hready.ready₂ (Nat.le_refl _) g₁ fun _ hc => by simp [hc]⟩
              ⟨fun hnone f1 f2 of1 of2 =>
                hbr.onDflt (by simp [rest', hnone]) f1 f2 ((fr₁ _).trans (of1.mono g₁.slots))
                  ((fr₂ _).trans (of2.mono g₁.slots)),
                fun k' arm' m₀ m₀' ac f1 f2 hf hat hl g₀ g₁' of1 of2 =>
                hbr.onArm (k' + 1) arm' m₀ m₀' ac f1 f2 (by simp [rest', hf])
                  (by simpa [armAt] using hat) hl (g₁.trans g₀) g₁'
                  ((fr₁ _).trans (of1.mono g₁.slots)) ((fr₂ _).trans (of2.mono g₁.slots))⟩

/-- Proof-only lowering, `ChainReady`, and tag-index premises for `arms_sameLeak`. -/
public structure ArmsReady (scope : Lower.Scope) (payloads : TyList) (arms : ExpList) (k : Nat)
    (op : Flat.Operand) (payload : Src) (dest : Dest) (n : Nat) (m m' : Alloc) (code : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- lowering the arm chain yields `(code, m')` -/
  lowered : lowerArms scope payloads arms k op payload dest m = .ok (code, m')
  /-- first state satisfies `ChainReady` -/
  ready₁ : ChainReady m fst₁ op [] n
  /-- second state satisfies `ChainReady` -/
  ready₂ : ChainReady m fst₂ op [] n
  /-- current arm index is at most the target tag `n` -/
  le : k ≤ n
  /-- target arm `n - k` exists in `arms` -/
  inBounds : (armAt arms (n - k)).isSome

/-- One-arm tail case of `arms_sameLeak` when only one arm remains. -/
private theorem arms_sameLeak_last
    {lctx₁ lctx₂ scope payloads op payload dest n P k m m' code fst₁ fst₂ arm}
    (hready : ArmsReady scope payloads (.cons arm .nil) k op payload dest n m m' code fst₁ fst₂)
    (harm :
      ∀ arm₁ m₀ m₀' armCode fst₁' fst₂',
        armAt (.cons arm .nil) (n - k) = some arm₁ →
          lowerArms scope payloads (.cons arm₁ .nil) n op payload dest m₀ = .ok (armCode, m₀') →
          Alloc.Grows m m₀ →
          Alloc.Grows m₀' m' →
          OnlyFresh m fst₁ fst₁' →
          OnlyFresh m fst₂ fst₂' → P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') :
    P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  have hnk : n = k := by
    have := hready.le
    have := hready.inBounds
    cases hd : n - k <;> simp_all [armAt]
    omega
  exact
    harm arm m m' code fst₁ fst₂ (by simp [hnk, armAt]) (by simpa [hnk] using hready.lowered)
      (Alloc.Grows.refl _) (Alloc.Grows.refl _) (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)

/-- Walking a lowered `matchEnum` arm chain on equal public tags preserves `SameLeak`. -/
public theorem arms_sameLeak {lctx₁ lctx₂ scope payloads op payload dest n P k m m' code fst₁ fst₂}
    (arms : ExpList)
    (hready : ArmsReady scope payloads arms k op payload dest n m m' code fst₁ fst₂)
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
  | nil => exact absurd hready.lowered (by simp [lowerArms])
  | cons arm rest =>
    cases rest with
    | nil => exact arms_sameLeak_last hready harm
    | cons arm' rest' =>
      have whole := hready.lowered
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
        have hsingle :
          lowerArms scope payloads (.cons arm .nil) k op payload dest m = .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1
        have gArm :=
          lowerArms_grows (.cons arm .nil) scope payloads k op payload dest m armCode a₁ hsingle
        have g₁ := gArm.trans (Alloc.Grows.bump a₁ 1)
        have gRest : Alloc.Grows { a₁ with nextSlot := a₁.nextSlot + 1 } m' := by
          rw [← hm']
          exact
            lowerArms_grows (.cons arm' rest') scope payloads (k + 1) op payload dest _ others a₃
              othersLow.1
        rw [← hcode]
        refine
          publicTestEq_ite
            ⟨hready.ready₁.word, hready.ready₂.word, hready.ready₁.small,
              Nat.lt_of_le_of_lt hready.le hready.ready₁.small⟩
            (fun same =>
              harm arm m a₁ armCode _ _ (by simp [same, armAt]) (by simpa [same] using hsingle)
                (Alloc.Grows.refl _) ((Alloc.Grows.bump a₁ 1).trans gRest)
                (OnlyFresh.set gArm.slots _) (OnlyFresh.set gArm.slots _))
            fun same => ?_
        have hsub : n - k = n - (k + 1) + 1 := by
          have := hready.le
          omega
        exact
          arms_sameLeak (.cons arm' rest')
            ⟨by simpa [hm'] using othersLow.1,
              chainReady_step hready.ready₁ gArm.slots g₁ fun _ hc => hc,
              chainReady_step hready.ready₂ gArm.slots g₁ fun _ hc => hc,
              Nat.lt_of_le_of_ne hready.le (Ne.symm same), by
              simpa [hsub, armAt] using hready.inBounds⟩
            fun arm₀ m₀ m₀' ac f1 f2 hat hl g₀ g₁' of1 of2 =>
            harm arm₀ m₀ m₀' ac f1 f2 (by simpa [hsub, armAt] using hat) hl (g₁.trans g₀) g₁'
              ((OnlyFresh.set gArm.slots _).trans (of1.mono g₁.slots))
              ((OnlyFresh.set gArm.slots _).trans (of2.mono g₁.slots))

end Millipede.LowerCt

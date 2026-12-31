module

public import Millipede.Compile.LowerCtAtoms
import Millipede.Meta.ProofTactics

/-!
# Expression-level step combinators and `CtTagChain` for constant-time lowering

Provides the symmetric `Side`-indexed relational step calculus shared across the expression cases
in `Millipede.Compile.LowerCtExpr`. Each expression proof composes primitive steps through `CtTail`,
`StepSameLeak`, `ExpCtx`/`OneRun`, `prepIntoHome`, `runPushedBody`, `subExp_seq_sameLeak`,
`runBranch`, and the unified `CtTagChain` induction.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Ticked continuation runner -/

/-- Running a `CtTail` over a ticked statement from two reaching derivations closes `SameLeak`. -/
public theorem CtTail.runTick {lctx code body fst} (hcode : code = .seq (.tick 1) body)
    (hr : ∀ s, ∃ f, Reaches (lctx s).ctx code (fst s) f)
    (hbody : ∀ final, CtTail lctx body (fun s => { fst s with cost := (fst s).cost + 1 }) final) :
    SameLeak lctx code fst := by
  obtain ⟨final, hfin⟩ := Side.choose hr
  subst hcode
  exact (CtTail.withTick (hbody final)) hfin

/-! ## Ambient expression contexts and simulation helpers -/

/-- Ambient pair of Core and Flat runs extended with the shared Core environment family and both
oracles. This is data, fixed across an expression or function proof. -/
public structure PairEnv extends PairRuns where
  /-- oracle-indexed Core callee environment -/
  env : Oracle → Core.Env
  /-- oracle on each side -/
  oracle : Side → Oracle

/-- Environment, oracle, and callee-leakage assumptions shared across an expression proof.
This is proof-only evidence. -/
public structure CtRunCtx (pe : PairEnv) (e : Exp) : Prop where
  /-- each simulation run uses `pe.env (pe.oracle s)` and `pe.oracle s` -/
  envEq : ∀ s, (pe.run s).core = ⟨.w64, pe.env (pe.oracle s), pe.oracle s⟩
  /-- all Core callees in `pe.env` respect `(pe.lctx .left).labels` -/
  envOk : EnvLabelled (pe.lctx .left).labels pe.env
  /-- externs are noninterfering with respect to `(pe.lctx .left).labels` -/
  ext : ExternsNoninterfere .w64 (pe.lctx .left).labels
  /-- both oracles agree on public observations -/
  agree : Noninterference.OraclesAgree (pe.lctx .left).labels (pe.oracle .left) (pe.oracle .right)
  /-- all Millipede callees in `e` have equal, defined Flat leakage traces -/
  fcallees : FlatCalleesLeak (pe.lctx .left) (pe.lctx .right) e
  /-- every Core callee in `e` is noninterfering at every label instantiation -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites e →
        ∀ own inst,
          (pe.lctx .left).labels (.fn sym) = some own →
            Noninterferes (pe.lctx .left).labels sig.params (own.at inst) (fun o => pe.env o sym)
              .w64

/-- A memory destination's address slot does not belong to any live cell in either run. -/
@[expose]
public def DestNotCell (pr : PairRuns) (scope : Lower.Scope) (dest : Dest) : Prop :=
  ∀ a o, dest = .mem a o → ∀ s, ∀ c ∈ cellsOf (pr.run s) scope, a ∉ c.slots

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
  /-- Core state before `e` on each side -/
  st : Side → Core.State
  /-- Flat state before `e` on each side -/
  fst : Side → Flat.State 64
  /-- Core outcome of `e` on each side -/
  out : Side → Core.Outcome

/-- Paired Core and Flat state extracted from `ExpCtx`. -/
public abbrev ExpCtx.ctState {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : CtState :=
  ⟨pe.toPairRuns, g.cells, g.low.scope, g.low.before, g.st, g.fst⟩

/-- Single-side `RunSpec` extracted from `ExpCtx`. -/
public abbrev ExpCtx.spec {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) (s : Side) : RunSpec :=
  ⟨pe.run s, g.low, g.chk, e, g.st s, g.fst s, g.out s⟩

/-- Proof-only invariant and evaluation assumptions for `ExpCtx`. -/
public structure ExpCtx.Ok {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop where
  /-- paired Core and Flat invariant before `e` -/
  ct : CtInv g.ctState
  /-- ambient environment and callee assumptions -/
  rctx : CtRunCtx pe e
  /-- Core and Flat simulation run on each side -/
  run : ∀ s, OneRun (g.spec s)
  /-- constant-time label check succeeds -/
  hchk : LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false e = .ok g.ctOut
  /-- extra constant-time lowering check succeeds -/
  hlow : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false e = true
  /-- destination address agrees across both runs -/
  hd : DestAgree g.low.before g.low.dest g.fst
  /-- destination does not alias any live cell slot -/
  hnc : DestNotCell pe.toPairRuns g.low.scope g.low.dest

/-- Postcondition proved by `lowerExp_sameLeak` for `g : ExpCtx pe e`. -/
public abbrev ExpCtx.Goal {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop :=
  RefAgree g.cells (g.out .left).state (g.out .right).state ∧ SameLeak pe.lctx g.low.code g.fst

/-- Core run width on each side in `ExpCtx.Ok`, projected from `(hg.ct.inv s).runOk`. -/
public theorem ExpCtx.Ok.width {pe e} {g : ExpCtx pe e} (hg : g.Ok) (s : Side) :
    (pe.run s).core.width = .w64 :=
  (hg.ct.inv s).runOk.coreWidth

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
  | cons _ _ =>
    cases k with
    | zero =>
      cases a
      exact h.1
    | succ _ => exact sameLeakArmsHyp_at h.2 a

/-- `LabelCheck.ctCheckArms` projects to the `k`-th arm. -/
public theorem ctCheckArms_at {lscope cells arms k arm oa}
    (hok : LabelCheck.ctCheckArms lscope cells false arms = .ok oa)
    (hat : armAt arms k = some arm) : ∃ o, LabelCheck.ctCheck lscope cells false arm = .ok o := by
  cases arms with
  | nil => cases hat
  | cons _
    _ =>
    obtain ⟨o, ho, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheckArms] using hok)
    cases k with
    | zero =>
      cases hat
      exact ⟨o, ho⟩
    | succ _ =>
      obtain ⟨_, hr, _⟩ := exBind_ok h1
      exact ctCheckArms_at hr hat

/-- `ctLowerOkArms` projects to the `k`-th arm. -/
public theorem ctLowerOkArms_at {lscope cells arms k arm}
    (hok : ctLowerOkArms lscope cells false arms = true) (hat : armAt arms k = some arm) :
    ctLowerOk lscope cells false arm = true := by
  cases arms with
  | nil => cases hat
  | cons _ _ =>
    simp only [ctLowerOkArms, Bool.and_eq_true] at hok
    cases k with
    | zero =>
      cases hat
      exact hok.1
    | succ _ => exact ctLowerOkArms_at hok.2 hat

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
    obtain ⟨hk, _, hinv⟩ := fin
    exact ⟨fst', rfl, hk, hinv.1, hinv.2⟩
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

/-- `LabelSound.lock` applies directly to any `ExpCtx.Ok` bundle by transporting typing and
evaluation along `hg.rctx.envEq`. -/
public theorem ExpCtx.Ok.lock {pe e} {g : ExpCtx pe e} (hg : g.Ok) :
    LabelSound.Lock ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells g.ctOut (g.out .left)
      (g.out .right) :=
  LabelSound.lock (s :=
    ⟨⟨⟨(pe.lctx .left).labels, g.retTree⟩, pe.env, .w64, pe.oracle .left, pe.oracle .right⟩, e,
      g.cells, g.ctOut, g.st .left, g.st .right, g.out .left, g.out .right⟩)
    (ctCheck_implies_check' hg.hchk) hg.ct.rel
    ⟨hg.rctx.envOk, hg.rctx.ext, hg.rctx.agree,
      typed_of_coreEq (hg.rctx.envEq .left) (hg.run .left).typed,
      typed_of_coreEq (hg.rctx.envEq .right) (hg.run .right).typed, hg.rctx.calls,
      eval_of_coreEq (hg.rctx.envEq .left) (hg.run .left).eval,
      eval_of_coreEq (hg.rctx.envEq .right) (hg.run .right).eval⟩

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
public theorem leaf_refAgree {cs : CtState} {out : Side → Core.Outcome} (ct : CtInv cs)
    (h : ∀ s, (out s).state.cells = (cs.st s).cells) :
    RefAgree cs.cells (out .left).state (out .right).state := fun i c hc hr => by
  rw [h .left, h .right]
  exact ct.refAgree i c hc hr

/-- Pushing a non-reference value preserves `RefAgree`. -/
public theorem refAgree_push_nonref {cells : List LabelCheck.Cell} {st₁ st₂ : Core.State}
    {tr : LabelTree} {v₁ v₂ : Val} (h : RefAgree cells st₁ st₂) :
    RefAgree (⟨tr, false⟩ :: cells) (st₁.push v₁) (st₂.push v₂) := fun idx c hc hr => by
  cases idx with
  | zero =>
    simp at hc
    subst hc
    simp at hr
  | succ k => exact h k c hc hr

/-- Replacing the invariants and Core relation in a `CtInv` preserves ambient run equalities. -/
public theorem CtInv.update {cs cs' : CtState} (ct : CtInv cs) (hpr : cs'.pr = cs.pr)
    (hinv : ∀ s, Inv (cs'.pr.run s) cs'.scope cs'.alloc (cs'.st s) (cs'.fst s))
    (hrel :
      LabelSound.Rel ⟨(cs'.pr.lctx .left).labels, cs'.cells⟩ (cs'.st .left) (cs'.st .right) ∧
        RefAgree cs'.cells (cs'.st .left) (cs'.st .right)) :
    CtInv cs' := by
  have hda : (cs'.fst .left).frame.dataAddr = (cs'.fst .right).frame.dataAddr := by
    have h₁ := (ct.inv .left).dataAddr
    have h₂ := (ct.inv .right).dataAddr
    rw [← hpr] at h₁ h₂
    exact
      (hinv .left).dataAddr.trans
        ((h₁.symm.trans (ct.dataAddrEq.trans h₂)).trans (hinv .right).dataAddr.symm)
  exact
    ⟨hinv, hrel.1, hrel.2, by simpa [← hpr] using ct.hsl, fun s => by simpa [← hpr] using ct.ctx s,
      hda, by simpa [← hpr] using ct.hiddenEq, by simpa [← hpr] using ct.targetsEq, by
      simpa [← hpr] using ct.freeEq⟩

/-- Proof-only paired `Keeps` and allocator growth evidence for `destAgree_of_keeps`. -/
public structure KeepsPair (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (ty : Option Ty)
    (written : Dest) (fst fst' : Side → Flat.State 64) : Prop where
  /-- allocator grows monotonically from `a₀` to `a₁` -/
  grows : Alloc.Grows a₀ a₁
  /-- each run preserves untouched slots and memory -/
  keeps : ∀ s, Keeps (pr.run s) scope a₀ ty written (fst s) (fst' s)

/-- `DestAgree` is preserved across `Keeps` when the tracked destination aliases no live cell and
is disjoint from destination writes. -/
public theorem destAgree_of_keeps {pr scope a₀ a₁ ty written tracked fst fst'}
    (hd : DestAgree a₀ tracked fst) (hnc : DestNotCell pr scope tracked)
    (hk : KeepsPair pr scope a₀ a₁ ty written fst fst')
    (hdisj : ∀ a o, tracked = .mem a o → a ∉ destWrites written) : DestAgree a₁ tracked fst' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hk.grows.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  have keepS : ∀ s, (fst' s).frame.slots a = (fst s).frame.slots a := fun s =>
    (hk.keeps s).slots a hlt (fun c hc ha => absurd ha (hnc a o heq s c hc)) (hdisj a o heq)
  exact ⟨by rw [keepS .left, keepS .right, heq_s], Nat.lt_of_lt_of_le hlt hk.grows.slots⟩

/-- Pushing a fresh variable preserves `DestNotCell` for any earlier `DestAgree` destination. -/
private theorem destNotCell_push {pr scope a₀ a₁ nv dest} (hag : ∃ fst, DestAgree a₀ dest fst)
    (hnc : DestNotCell pr scope dest) (hf : ∀ s, FreshHome (pr.run s) a₀ a₁ nv) :
    DestNotCell pr (scope.push nv) dest := by
  obtain ⟨_, hd⟩ := hag
  intro a o heq s c hc ha
  obtain ⟨_, hlt⟩ := hd.1 a o heq
  rw [cellsOf_push] at hc
  rcases List.mem_cons.1 hc with rfl | hc'
  · have := ((hf s).slots a ha).1
    omega
  · exact hnc a o heq s c hc' ha

/-- Proof-only premises to restrict a `OneRun` from `rs` to a subexpression `rs'` on the same
`Run`. -/
public structure SubRunIn (rs : RunSpec) (low' : Lowered) (chk' : Checked) (exp' : Exp)
    (st' : Core.State) (fst' : Flat.State 64) (out' : Core.Outcome) : Prop where
  /-- lowering `exp'` yields `(low'.code, low'.after)` -/
  lowered : lowerExp low'.scope exp' low'.dest low'.before = .ok (low'.code, low'.after)
  /-- lowered data usage fits in `rs.run.dataBytes` -/
  fits : low'.after.dataMax ≤ rs.run.dataBytes
  /-- lowered work fits in `rs.run.work` -/
  workFits : low'.after.work ≤ rs.run.work
  /-- `exp'` type-checks to `chk'.ty` -/
  typed : Check.typeOf chk'.ctx exp' = .ok chk'.ty
  /-- `exp'` passes borrow checking -/
  borrowed : ∃ x, Borrow.borrowExp chk'.ctx chk'.loans chk'.liveAfter exp' = .ok x
  /-- scope agrees with typing context -/
  agrees : Agrees low'.scope chk'.ctx
  /-- every call, extern, and syscall site in `exp'` appears in `rs.exp` -/
  sites : SitesWithin exp' rs.exp
  /-- Core and Flat invariant holds before `exp'` -/
  inv : Inv rs.run low'.scope low'.before st' fst'
  /-- destination is valid whenever `chk'.ty` is `some t` -/
  dest : ∀ t, chk'.ty = some t → DestOk rs.run low'.scope low'.before fst' t low'.dest
  /-- Core evaluation of `exp'` yields `out'` -/
  eval : exp'.eval rs.run.core st' = some out'
  /-- every visited Core node of `exp'` is visited during `rs.exp` -/
  visits :
    ∀ v ∈ Borrow.NoAlias.visits rs.run.core exp' st',
      v ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st

/-- A `OneRun` restricts to any subexpression with valid lowering, typing, borrow, and visit
evidence. -/
public theorem OneRun.sub {rs low' chk' exp' st' fst' out'} (r : OneRun rs)
    (h : SubRunIn rs low' chk' exp' st' fst' out') :
    OneRun ⟨rs.run, low', chk', exp', st', fst', out'⟩ :=
  ⟨⟨h.lowered, h.fits, h.workFits, h.typed, h.borrowed, h.agrees, r.before.callees.mono h.sites,
      h.inv, fun v mv => r.before.sound v (h.visits v mv), h.dest⟩,
    h.eval, fun x mx => r.typed x (h.visits x mx)⟩

/-- `.none` is trivially a valid `DestOk` for any type. -/
public theorem destOk_none {run : Run .w64} {scope : Lower.Scope} {a : Alloc} {fst : Flat.State 64}
    {t : Ty} : DestOk run scope a fst t .none :=
  ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩

/-! ## Leaf `SafeFlat`, two-atom, and resolved-place combinators -/

/-- A `SafeFlat` proof and two non-failing executions imply `SameLeak`. -/
public theorem sameLeak_of_safeFlat {cs dest code post} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst)
    (hex : ∀ s, ∃ f, ExecOk (cs.pr.lctx s).ctx f code (cs.fst s))
    (hs : SafeFlat (ctPub cs.scope dest) code post) : SameLeak cs.pr.lctx code cs.fst := by
  obtain ⟨f, hok⟩ := Side.choose hex
  exact (hs.sound (f := f) (ct.frameAgree hd) hok).1

/-- `of_safeFlat` rule for `ExpCtx`: a `SafeFlat` proof on `g.low.code` yields `SameLeak`. -/
public theorem of_safeFlat {pe e post} {g : ExpCtx pe e} (hg : g.Ok)
    (hs : SafeFlat (ctPub g.low.scope g.low.dest) g.low.code post) :
    SameLeak pe.lctx g.low.code g.fst :=
  sameLeak_of_safeFlat hg.ct hg.hd (fun s => (hg.run s).execOk (hg.ct.ctx s)) hs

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
  evalL : lhs.evalScalar .w64 (cs.st .left).cells ty = some v₁
  /-- right atom evaluates to scalar `v₂` in the first state -/
  evalR : rhs.evalScalar .w64 (cs.st .left).cells ty = some v₂

/-- Paired result of lowering two public scalar atoms sequentially. This is proof-only evidence
returned by `twoAtom_pub_reaches`. -/
public structure TwoAtomOut (pr : PairRuns) (before a₂ : Alloc) (dest : Dest) (c1 c2 : Flat.Stmt)
    (a b : Flat.Operand) (fst m1 m2 : Side → Flat.State 64) : Prop where
  /-- first atom `StepSameLeak` -/
  step₁ : StepSameLeak pr.lctx c1 fst m1
  /-- second atom `StepSameLeak` -/
  step₂ : StepSameLeak pr.lctx c2 m1 m2
  /-- each run writes only fresh slots above `before` -/
  fresh : ∀ s, OnlyFresh before (fst s) (m2 s)
  /-- destination and both operand slots are bounded by `a₂.nextSlot` -/
  bounded : (twoAtomPub dest a b).Bounded a₂.nextSlot
  /-- destination and both operands agree in `m2` -/
  agree : FrameAgree (twoAtomPub dest a b) m2
  /-- operand `a` reads only from the combined public slot set -/
  readsA : Operand.readsIn (twoAtomPub dest a b) a
  /-- operand `b` reads only from the combined public slot set -/
  readsB : Operand.readsIn (twoAtomPub dest a b) b

/-- Lowering two public scalar atoms sequentially yields reaching, leakage, and agreement evidence
in `TwoAtomOut`. -/
public theorem twoAtom_pub_reaches {cs a₁ a₂ dest lhs rhs c1 c2 a b ty ll lr v₁ v₂} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst)
    (hlow :
      Lower.atomOperand cs.scope lhs cs.alloc = .ok ((c1, a), a₁) ∧
        Lower.atomOperand cs.scope rhs a₁ = .ok ((c2, b), a₂))
    (hpub : TwoAtomPubIn cs lhs rhs ty ll lr v₁ v₂) :
    ∃ m1 m2, TwoAtomOut cs.pr cs.alloc a₂ dest c1 c2 a b cs.fst m1 m2 := by
  have hg₁ := grows_atomOperand' hlow.1
  have hg₂ := grows_atomOperand' hlow.2
  obtain ⟨m1, out₁⟩ :=
    atomOperand_pub_eq (req := ⟨lhs, c1, a, a₁, ll, ty, v₁⟩) ct
      ⟨hlow.1, hpub.labelL, hpub.pubL, Atom.evalScalar_eval hpub.evalL⟩
  have ct₁ := ct.ofFresh hg₁ out₁.fresh
  obtain ⟨m2, out₂⟩ :=
    atomOperand_pub_eq (req := ⟨rhs, c2, b, a₂, lr, ty, v₂⟩) ct₁
      ⟨hlow.2, hpub.labelR, hpub.pubR, Atom.evalScalar_eval hpub.evalR⟩
  have ha_lt : ∀ k, a = .slot k → k < a₁.nextSlot := fun k hk =>
    atomOperand_below (c := ⟨cs.pr.run .left, cs.scope, cs.alloc, cs.st .left, cs.fst .left⟩)
      (ct.inv .left) ⟨lhs, c1, k, a₁⟩ (by simpa [hk] using hlow.1)
  have hd₂ := (hd.of_onlyFresh hg₁ out₁.fresh).of_onlyFresh hg₂ out₂.fresh
  have hda :=
    (out₂.fresh .left).dataAddr.trans (ct₁.dataAddrEq.trans (out₂.fresh .right).dataAddr.symm)
  refine
    ⟨m1, m2, out₁.step, out₂.step, fun s => (out₁.fresh s).trans ((out₂.fresh s).mono hg₁.slots),
      fun k hk => ?_,
      ((hd₂.frameAgree hda).or (FrameAgree.ofOp hda ?_)).or
        (FrameAgree.ofOp hda ((out₂.word .left).trans (out₂.word .right).symm)),
      by cases a <;> simp, by cases b <;> simp⟩
  · rcases hk with (h' | h') | h'
    · exact hd₂.bounded k h'
    · cases ha : a <;> simp [ha] at h'
      subst h'
      exact Nat.lt_of_lt_of_le (ha_lt _ ha) hg₂.slots
    · cases hb : b <;> simp [hb] at h'
      subst h'
      exact
        atomOperand_below (c := ⟨cs.pr.run .left, cs.scope, a₁, cs.st .left, m1 .left⟩)
          (ct₁.inv .left) ⟨rhs, c2, k, a₂⟩ (by simpa [hb] using hlow.2)
  · cases ha : a with
    | imm _ => rfl
    | slot
      s =>
      simp only [Flat.Operand.eval, (out₂.fresh .left).slots s (ha_lt s ha),
        (out₂.fresh .right).slots s (ha_lt s ha)]
      simpa [ha, Flat.Operand.eval, CtState.withFresh] using
        (out₁.word .left).trans (out₁.word .right).symm

/-- `DestAgree` and a resolved place's base slot combine into a bounded `FrameAgree`. -/
public theorem resolve_pub_frame {cs pq dest m} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst) (hg : Alloc.Grows cs.alloc pq.mid)
    (pok : PlaceOk cs.tick pq m) :
    let pub := (SlotSet.ofDest dest).or (.ofLoc pq.res.loc)
    pub.Bounded pq.mid.nextSlot ∧ FrameAgree pub m := by
  have hd₁ :=
    DestAgree.of_onlyFresh (fst := fun s => { cs.fst s with cost := (cs.fst s).cost + 1 }) hd hg
      fun s => (pok.found s).fresh
  have hda :=
    (pok.found .left).fresh.dataAddr.trans
      (ct.dataAddrEq.trans (pok.found .right).fresh.dataAddr.symm)
  refine
    ⟨fun k hk => hk.elim (hd₁.bounded k) fun hk' => ?_,
      (hd₁.frameAgree hda).or ⟨hda, fun k hk => ?_⟩⟩
  · cases hloc : pq.res.loc <;> simp [hloc] at hk'
    subst hk'
    exact ((pok.found .left).below _ (by simp [hloc, locSlots])).1
  · cases hloc : pq.res.loc <;> simp [hloc] at hk
    subst hk
    exact pok.memEq _ _ hloc

/-! ## Fresh-home preparation and paired scope brackets -/

/-- Paired outcome of allocating a fresh variable's home before evaluating its initializer.
This is proof-only evidence returned by `homeShape_sameLeak`. -/
public structure HomePrep (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (nv : Var)
    (hc : Flat.Stmt) (hd : Dest) (fst fstH : Side → Flat.State 64) : Prop where
  /-- home setup `StepSameLeak` -/
  step : StepSameLeak pr.lctx hc fst fstH
  /-- each run modifies only fresh slots above `a₀` -/
  fresh : ∀ s, OnlyFresh a₀ (fst s) (fstH s)
  /-- `LetHome` evidence for `nv` on each side -/
  lh : ∀ s, LetHome (pr.run s) scope a₀ a₁ nv hd (fstH s)
  /-- the new home's destination satisfies `DestAgree` -/
  hdA : DestAgree a₁ hd fstH
  /-- the new home's destination is not occupied by any live cell -/
  hnc : DestNotCell pr scope hd

/-- Lowering a `HomeShape` preserves leakage and builds `HomePrep` across both runs. -/
public theorem homeShape_sameLeak {cs a₁ nv hc hd} (ct : CtInv cs)
    (shape : HomeShape cs.scope.width nv.ty cs.alloc nv.home hc hd a₁)
    (hfits : ∀ s, a₁.dataMax ≤ (cs.pr.run s).dataBytes) :
    ∃ fstH, HomePrep cs.pr cs.scope cs.alloc a₁ nv hc hd cs.fst fstH := by
  rcases nv with ⟨nty, nhome, nw⟩
  dsimp only at shape ⊢
  obtain ⟨fstH, hlet⟩ :=
    Side.choose fun s =>
      let ⟨stH, hr, hof⟩ :=
        letHome (c := ⟨cs.pr.run s, cs.scope, cs.alloc, cs.st s, cs.fst s⟩) (ct.inv s)
          ⟨⟨nty, nhome, nw⟩, hc, hd, a₁⟩ shape (hfits s)
      ⟨stH, And.intro (ct.reach s hr) hof⟩
  have hr : PairReaches (fun s => (cs.pr.lctx s).ctx) hc cs.fst fstH := fun s => (hlet s).1
  have skipSl : hc = .skip → SameLeak cs.pr.lctx hc cs.fst := fun hskip => by
    subst hskip
    exact
      (SafeFlatBr.skip.reaches (pub := fun _ => False) (brs := noBr)
          ⟨ct.dataAddrEq, fun _ => False.elim⟩ hr).1
  have hsd : SameLeak cs.pr.lctx hc cs.fst ∧ DestAgree a₁ hd fstH := by
    cases shape with
    | none _
    | slot _ _ => exact ⟨skipSl rfl, DestAgree.nonMem (by simp) (by simp)⟩
    | wide hwide =>
      rw [(ct.inv .left).scopeWidth] at hwide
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
        SafeFlatBr.frameAddr.reaches (pub := fun _ => False) (brs := noBr)
          ⟨ct.dataAddrEq, fun _ => False.elim⟩ hr
      exact
        ⟨sl,
          ⟨fun _ _ heq => by
            cases heq
            exact ⟨hag.2 a.nextSlot (by simp), Nat.lt_succ_self _⟩, by rintro _ ⟨⟩⟩⟩
  exact
    ⟨fstH, ⟨hr, hsd.1⟩, fun s => (hlet s).2.1, fun s => (hlet s).2.2, hsd.2, fun a o heq s =>
      (hlet s).2.2.dest.fresh.1 a (by simp [heq, destSlots])⟩

/-- Paired result of preparing a fresh home and pre-charging `run.work` for an initializer `part`.
This is proof-only evidence returned by `prepIntoHome`. -/
public structure PrepHomeOut {pe e} (g : ExpCtx pe e) (part : Exp) (a₀ aPart aEnd : Alloc)
    (nv : Var) (hc partCode : Flat.Stmt) (hdH : Dest) (tyP : Option Ty) (liveP : List Nat)
    (outP : Side → Core.Outcome) (fstH : Side → Flat.State 64) : Prop where
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns g.low.scope a₀ aPart nv hc hdH
      (fun s => { g.fst s with cost := (g.fst s).cost + 1 }) fstH
  /-- paired invariant ready to run `part` -/
  ctP :
    CtInv
      ⟨pe.toPairRuns, g.cells, g.low.scope, aPart, fun s => (g.st s).tick, fun s =>
        { fstH s with cost := (fstH s).cost + (pe.run s).work }⟩
  /-- `OneRun` for `part` on each side -/
  rP :
    ∀ s,
      OneRun
        ⟨pe.run s, ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩, ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩,
          part, (g.st s).tick, { fstH s with cost := (fstH s).cost + (pe.run s).work }, outP s⟩

/-- Proof-only home-allocation and initializer premises for `prepIntoHome`. -/
public structure PrepIn {pe e} (g : ExpCtx pe e) (part : Exp) (a₀ aPart aEnd : Alloc) (nv : Var)
    (hc partCode : Flat.Stmt) (hdH : Dest) (tyP : Option Ty) (liveP : List Nat)
    (outP : Side → Core.Outcome) : Prop where
  /-- allocator grows from `g.low.before` to `a₀` -/
  grows₀ : Alloc.Grows g.low.before a₀
  /-- allocator grows from `a₀` to `aPart` -/
  growsPart : Alloc.Grows a₀ aPart
  /-- `aEnd.dataMax` fits in each run's frame -/
  fitsEnd : ∀ s, aEnd.dataMax ≤ (pe.run s).dataBytes
  /-- `aEnd.work` fits in each run's work budget -/
  workEnd : ∀ s, aEnd.work ≤ (pe.run s).work
  /-- home-allocation shape for `nv` -/
  shape : HomeShape g.low.scope.width nv.ty a₀ nv.home hc hdH aPart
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
  /-- Core run evaluates `part` to `outP s` on each side -/
  eval : ∀ s, part.eval (pe.run s).core (g.st s).tick = some (outP s)
  /-- every Core node visited by `part` is visited by `e` -/
  visits :
    ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core part st.tick → v ∈ Borrow.NoAlias.visits run.core e st

/-- Preparing a fresh home for `nv` yields both `OneRun`s for `part`. -/
public theorem prepIntoHome {pe e part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP}
    {g : ExpCtx pe e} (hg : g.Ok)
    (hi : PrepIn g part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP) :
    ∃ fstH, PrepHomeOut g part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP fstH := by
  have ct₀ := hg.ct.tick.ofFresh hi.grows₀ fun _ => OnlyFresh.refl _ _
  have gPart := grows_lowerExp' hi.lowered
  obtain ⟨fstH, hp⟩ :=
    homeShape_sameLeak ct₀ hi.shape fun s => Nat.le_trans gPart.size (hi.fitsEnd s)
  have ctP :=
    hg.ct.tick.update (cs' :=
      ⟨pe.toPairRuns, g.cells, g.low.scope, aPart, fun s => (g.st s).tick, fun s =>
        { fstH s with cost := (fstH s).cost + (pe.run s).work }⟩)
      rfl
      (fun s =>
        (((hp.fresh s).inv (ct₀.inv s)).realloc ((ct₀.inv s).allocated.grow hi.growsPart)).withCost
          (by
            rw [(hp.fresh s).cost]
            exact charge_le (hg.run s).before.inv.cost (Nat.le_refl _)))
      ⟨hg.ct.rel.tick, hg.ct.tick.refAgree⟩
  exact
    ⟨fstH, hp, ctP, fun s =>
      (hg.run s).sub
        ⟨hi.lowered, hi.fitsEnd s, hi.workEnd s, hi.typed, hi.borrowed, (hg.run s).before.agrees,
          hi.sites, ctP.inv s, fun t' ht => by
          rw [hi.tyEq t' ht]
          exact ⟨(hp.lh s).dest.1, (hp.lh s).dest.2, (hp.lh s).dest.3, (hp.lh s).dest.4⟩, hi.eval s,
          hi.visits⟩⟩

/-- Proof-only premises for running a body expression under one newly pushed variable in
`runPushedBody`. -/
public structure PushedIn {pe e} (g : ExpCtx pe e) (body : Exp) (cell : LabelCheck.Cell) (nv : Var)
    (binder : Check.Binder) (loans : List Borrow.Loan) (tyBody : Option Ty) (oB : LabelCheck.Out)
    (aBind aBody : Alloc) (bodyCode : Flat.Stmt) (st' : Side → Core.State) (v : Side → Val)
    (fstB : Side → Flat.State 64) (outB : Side → Core.Outcome) : Prop where
  /-- fresh home for `nv` on each side -/
  fresh : ∀ s, FreshHome (pe.run s) g.low.before aBind nv
  /-- untouched outer state preserved on each side -/
  keeps : ∀ s, Keeps (pe.run s) g.low.scope g.low.before none .none (g.fst s) (fstB s)
  /-- invariant in the extended scope on each side -/
  inv : ∀ s, Inv (pe.run s) (g.low.scope.push nv) aBind (Core.State.push (st' s) (v s)) (fstB s)
  /-- relational label invariant in the extended cell stack -/
  rel :
    LabelSound.Rel ⟨(pe.lctx .left).labels, cell :: g.cells⟩ (Core.State.push (st' .left) (v .left))
      (Core.State.push (st' .right) (v .right))
  /-- reference cells agree in the extended cell stack -/
  refAgree :
    RefAgree (cell :: g.cells) (Core.State.push (st' .left) (v .left))
      (Core.State.push (st' .right) (v .right))
  /-- `aBody.dataMax` fits in each run's frame -/
  fits : ∀ s, aBody.dataMax ≤ (pe.run s).dataBytes
  /-- `aBody.work` fits in each run's work budget -/
  work : ∀ s, aBody.work ≤ (pe.run s).work
  /-- binder mutability agrees with `nv.writable` -/
  writable : (binder == .local) = nv.writable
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
  /-- Core evaluation of `body` produces `outB s` on each side -/
  eval : ∀ s, body.eval (pe.run s).core (Core.State.push (st' s) (v s)) = some (outB s)
  /-- visited nodes of `body` on each side are visited by `e` -/
  visits :
    ∀ s,
      ∀ x ∈ Borrow.NoAlias.visits (pe.run s).core body (Core.State.push (st' s) (v s)),
        x ∈ Borrow.NoAlias.visits (pe.run s).core e (g.st s)
  /-- `body` passes `LabelCheck.ctCheck` in the extended cell stack -/
  chk : LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ (cell :: g.cells) false body = .ok oB
  /-- `body` passes `ctLowerOk` in the extended cell stack -/
  low : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ (cell :: g.cells) false body = true

/-- Evaluating a body expression under one newly pushed variable yields `RefAgree` on the popped
outer cells and `SameLeak` on `bodyCode`. Shared by `letIn` and `matchEnum`. -/
public theorem runPushedBody
    {pe e body cell nv binder loans tyBody oB aBind aBody bodyCode st' v fstB outB}
    {g : ExpCtx pe e} (hg : g.Ok) (ihBody : SameLeakHyp pe body)
    (hi : PushedIn g body cell nv binder loans tyBody oB aBind aBody bodyCode st' v fstB outB) :
    RefAgree g.cells (outB .left).state.pop (outB .right).state.pop ∧
      SameLeak pe.lctx bodyCode fstB := by
  obtain ⟨hrefBody, slBody⟩ :=
    ihBody
      ⟨g.retTree, cell :: g.cells, oB, ⟨g.low.scope.push nv, g.low.dest, aBind, aBody, bodyCode⟩,
        ⟨g.chk.ctx.push nv.ty binder, tyBody, loans, g.chk.liveAfter⟩, fun s =>
        Core.State.push (st' s) (v s), fstB, outB⟩
      ⟨hg.ct.update rfl hi.inv ⟨hi.rel, hi.refAgree⟩,
        hg.rctx.sub fun s sg m => hi.sites.1 (s, sg) m, fun s =>
        (hg.run s).sub
          ⟨hi.lowered, hi.fits s, hi.work s, hi.typed, hi.borrowed,
            (hg.run s).before.agrees.push nv hi.writable, hi.sites, hi.inv s, fun t ht =>
            ((DestOk.push (d := ⟨(g.spec s).run, g.low.scope, g.low.before, fstB s, t, g.low.dest⟩)
                    (((hg.run s).before.dest t (hi.tyEq t ht)).keep (hi.keeps s)
                        (Alloc.Grows.refl _)).1
                    (hi.fresh s)).keep
                ((OnlyFresh.refl _ _).keeps (ty := none)) (hi.fresh s).grows).1,
            hi.eval s, hi.visits s⟩,
        hi.chk, hi.low,
        destAgree_of_keeps hg.hd hg.hnc ⟨(hi.fresh .left).grows, hi.keeps⟩ (by simp [destWrites]),
        destNotCell_push ⟨_, hg.hd⟩ hg.hnc hi.fresh⟩
  exact ⟨hrefBody.pop, slBody⟩

/-! ## Subexpression sequencing rule -/

/-- Normal-termination outcome handed to the continuation of `subExp_seq_sameLeak`. This mixes data
and proof evidence. -/
public structure SubExpNormal (pe : PairEnv) (cells : List LabelCheck.Cell) (oSub : LabelCheck.Out)
    (low : Lowered) (chk : Checked) (fst : Side → Flat.State 64) (charge : Side → Nat)
    (out : Side → Core.Outcome) where
  /-- Core result value on each side -/
  v : Side → Val
  /-- Core post-state on each side -/
  st' : Side → Core.State
  /-- uncharged post-subexpression Flat state on each side -/
  fst' : Side → Flat.State 64
  /-- fuel witness for `low.code` on each side -/
  f : Side → Nat
  /-- Core outcome equals `⟨.normal (v s), st' s⟩` on each side -/
  eq : ∀ s, out s = ⟨.normal (v s), st' s⟩
  /-- uncharged `FinishNormal` evidence on each side -/
  fn :
    ∀ s,
      FinishNormal (pe.run s) low.scope low.before chk.ty low.dest (fst s) (fst' s) (v s) (st' s)
        (Flat.exec (pe.run s).flat (f s) low.code (fst s))
  /-- charged `Finish` evidence on each side -/
  finC :
    ∀ s,
      Finish (pe.run s) low.scope low.before chk.ty low.dest
        { fst s with cost := (fst s).cost + charge s } ⟨.normal (v s), st' s⟩
        (Flat.exec (pe.run s).flat (f s) low.code { fst s with cost := (fst s).cost + charge s })
  /-- uncharged `StepSameLeak` for `low.code` -/
  step : StepSameLeak pe.lctx low.code fst fst'
  /-- Core `LabelSound.Rel` after `sub` -/
  rel : LabelSound.Rel ⟨(pe.lctx .left).labels, cells⟩ (st' .left) (st' .right)
  /-- normal result values agree under `oSub.tree` -/
  valAgree : ValAgree oSub.tree (v .left) (v .right)
  /-- reference cells agree after `sub` -/
  refAgree : RefAgree cells (st' .left) (st' .right)

/-- Transports `Finish` across an equality of Core outcomes. -/
private theorem finish_of_out {run : Run .w64} {scope alloc ty dest fst out out' fo}
    (h : out = out') (fin : Finish run scope alloc ty dest fst out fo) :
    Finish run scope alloc ty dest fst out' fo := by rwa [← h]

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
public abbrev StopStatesEq (out gOut : Side → Core.Outcome) : Prop :=
  ∀ sig₁ sig₂ st₁' st₂',
    out .left = ⟨sig₁, st₁'⟩ →
      out .right = ⟨sig₂, st₂'⟩ →
      (∀ v, sig₁ ≠ .normal v) →
      (∀ v, sig₂ ≠ .normal v) → (gOut .left).state = st₁' ∧ (gOut .right).state = st₂'

/-- Early-exit Core outcome state preservation when a subexpression's non-normal signal propagates
unchanged out of a `match` on `some (out s)`. -/
public theorem stopStates_of_match {f : Side → Val → Core.State → Option Core.Outcome}
    {out gOut : Side → Core.Outcome}
    (ev :
      ∀ s,
        (match some (out s) with
          | some ⟨.normal v, st⟩ => f s v st
          | some ⟨sig, st⟩ => some ⟨sig, st⟩
          | none => none) =
          some (gOut s)) :
    StopStatesEq out gOut := by
  have one : ∀ s sig st', out s = ⟨sig, st'⟩ → (∀ v, sig ≠ .normal v) → (gOut s).state = st' :=
    fun s sig st' ho hnn => by
    have h := ev s
    rw [ho] at h
    cases sig with
    | normal v => exact (hnn v rfl).elim
    | brk
    | cont
    | ret _ => exact congrArg Core.Outcome.state (Option.some.inj h).symm
  exact fun _sig₁ _sig₂ _st₁' _st₂' ho₁ ho₂ hnn₁ hnn₂ =>
    ⟨one .left _ _ ho₁ hnn₁, one .right _ _ ho₂ hnn₂⟩

/-- Proof-only premises for running a subexpression prefix in `subExp_seq_sameLeak`. -/
public structure SubExpSeqIn {pe e} (g : ExpCtx pe e) (sub : Exp) (oSub : LabelCheck.Out)
    (low : Lowered) (chk : Checked) (fst : Side → Flat.State 64) (charge : Side → Nat)
    (out : Side → Core.Outcome) : Prop where
  /-- paired invariant for `sub` with pre-charged costs -/
  ct :
    CtInv
      ⟨pe.toPairRuns, g.cells, low.scope, low.before, fun s => (g.st s).tick, fun s =>
        { fst s with cost := (fst s).cost + charge s }⟩
  /-- `OneRun` for `sub` on each side -/
  run :
    ∀ s,
      OneRun
        ⟨pe.run s, low, chk, sub, (g.st s).tick, { fst s with cost := (fst s).cost + charge s },
          out s⟩
  /-- every call site of `sub` appears in `e` -/
  calls : ∀ s sg, (s, sg) ∈ Lower.callSites sub → (s, sg) ∈ Lower.callSites e
  /-- `sub` passes `LabelCheck.ctCheck` -/
  chk : LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false sub = .ok oSub
  /-- `sub` passes `ctLowerOk` -/
  lowOk : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false sub = true
  /-- subexpression destination satisfies `DestAgree` -/
  hd : DestAgree low.before low.dest fun s => { fst s with cost := (fst s).cost + charge s }
  /-- subexpression destination aliases no live cell -/
  hnc : DestNotCell pe.toPairRuns low.scope low.dest
  /-- non-normal outcomes of `sub` propagate their post-states to `g.out` -/
  stopStates : StopStatesEq out g.out

/-- Relational Hoare sequencing rule that runs subexpression `sub` via `ih`, closes early exits
via `LabelSound.Lock` and `SameLeak.seq_stop`, and hands unpacked normal outcomes in `SubExpNormal`
to `hNorm`. -/
public theorem subExp_seq_sameLeak {pe e sub oSub low chk rest fst charge out} {g : ExpCtx pe e}
    (hg : g.Ok) (ih : SameLeakHyp pe sub) (hsub : SubExpSeqIn g sub oSub low chk fst charge out)
    (hNorm :
      ∀ n : SubExpNormal pe g.cells oSub low chk fst charge out,
        RefAgree g.cells (g.out .left).state (g.out .right).state ∧ SameLeak pe.lctx rest n.fst') :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (.seq low.code rest) fst := by
  let gSub : ExpCtx pe sub :=
    ⟨g.retTree, g.cells, oSub, low, chk, fun s => (g.st s).tick, fun s =>
      { fst s with cost := (fst s).cost + charge s }, out⟩
  have hgSub : gSub.Ok :=
    ⟨hsub.ct, hg.rctx.sub hsub.calls, hsub.run, hsub.chk, hsub.lowOk, hsub.hd, hsub.hnc⟩
  obtain ⟨href, slC⟩ := ih gSub hgSub
  have sl := slC.uncharge
  obtain ⟨f, finC⟩ := Side.choose fun s => (hsub.run s).finish
  have fin := fun s => finish_uncharge_exec (finC s)
  have hlk := hgSub.lock
  have hag := hlk.agree (ctCheck_exit_false' hsub.chk)
  dsimp only [gSub] at hag href
  cases ho₁ : out .left with
  | mk sig₁ st₁' =>
    cases ho₂ : out .right with
    | mk sig₂ st₂' =>
      rw [ho₁, ho₂] at hag href
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal
          v₂ =>
          have ho : ∀ s, out s = ⟨.normal (Side.pair v₁ v₂ s), Side.pair st₁' st₂' s⟩ :=
            Side.both ho₁ ho₂
          obtain ⟨fst', hfn⟩ :=
            Side.choose fun s => finish_normal_inv (finish_of_out (ho s) (fin s))
          have step : StepSameLeak pe.lctx low.code fst fst' :=
            ⟨fun s => hg.ct.reach s ⟨f s, (hfn s).eq⟩, sl⟩
          obtain ⟨hrefEnd, slRest⟩ :=
            hNorm
              ⟨Side.pair v₁ v₂, Side.pair st₁' st₂', fst', f, ho, hfn, fun s =>
                finish_of_out (ho s) (finC s), step, by simpa [gSub, ho₁, ho₂] using hlk.rel, hag,
                href⟩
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
        have hstop : ∀ s, ∃ fl, IsSeqStop (Flat.exec (pe.lctx s).ctx fl low.code (fst s)) :=
          Side.both
            ⟨f .left, by
              rw [← hg.ct.ctx .left]
              exact finish_nonNormal_stop (finish_of_out ho₁ (fin .left)) (by simp)⟩
            ⟨f .right, by
              rw [← hg.ct.ctx .right]
              exact finish_nonNormal_stop (finish_of_out ho₂ (fin .right)) hnn₂⟩
        exact ⟨by simpa [hs₁, hs₂] using href, SameLeak.seq_stop hstop sl⟩

/-! ## Public branch and unified `CtTagChain` dispatch -/

/-- Proof-only premises for executing a branch subexpression in `runBranch`. -/
public structure BranchIn {pe e} (g : ExpCtx pe e) (oS : LabelCheck.Out) (sub : Exp) (a₀ a₁ : Alloc)
    (sc : Flat.Stmt) (tyS : Option Ty) (m : Side → Flat.State 64) (outS : Side → Core.Outcome) :
    Prop where
  /-- allocator grows from `g.low.before` to `a₀` -/
  grows₀ : Alloc.Grows g.low.before a₀
  /-- allocator grows from `a₁` to `g.low.after` -/
  growsEnd : Alloc.Grows a₁ g.low.after
  /-- branch entry state modifies only fresh slots above `g.low.before` on each side -/
  fresh : ∀ s, OnlyFresh g.low.before { g.fst s with cost := (g.fst s).cost + 1 } (m s)
  /-- branch passes `LabelCheck.ctCheck` -/
  chk : LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false sub = .ok oS
  /-- branch passes `ctLowerOk` -/
  low : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false sub = true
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
  /-- Core evaluation of `sub` yields `outS s` on each side -/
  eval : ∀ s, sub.eval (pe.run s).core (g.st s).tick = some (outS s)
  /-- visited nodes of `sub` on each side are visited by `e` -/
  visits :
    ∀ s,
      ∀ v ∈ Borrow.NoAlias.visits (pe.run s).core sub (g.st s).tick,
        v ∈ Borrow.NoAlias.visits (pe.run s).core e (g.st s)

/-- An induction hypothesis applies to any branch subexpression after fresh-slot setup. -/
public theorem runBranch {pe e oS sub a₀ a₁ sc tyS m outS} {g : ExpCtx pe e} (hg : g.Ok)
    (ih : SameLeakHyp pe sub) (hi : BranchIn g oS sub a₀ a₁ sc tyS m outS) :
    RefAgree g.cells (outS .left).state (outS .right).state ∧ SameLeak pe.lctx sc m := by
  have ctS := hg.ct.tick.ofFresh hi.grows₀ hi.fresh
  exact
    ih
      ⟨g.retTree, g.cells, oS, ⟨g.low.scope, g.low.dest, a₀, a₁, sc⟩,
        ⟨g.chk.ctx, tyS, g.chk.loans, g.chk.liveAfter⟩, fun s => (g.st s).tick, m, outS⟩
      ⟨ctS, hg.rctx.sub fun s sg hm => hi.sites.1 (s, sg) hm, fun s =>
        (hg.run s).sub
          ⟨hi.lowered, Nat.le_trans hi.growsEnd.size (hg.run s).before.fits,
            Nat.le_trans hi.growsEnd.work (hg.run s).before.workFits, hi.typed, hi.borrowed,
            (hg.run s).before.agrees, hi.sites, ctS.inv s, fun t ht =>
            (((hg.run s).before.dest t (hi.tyEq t ht)).keep
                (Keeps.then (env := ⟨(g.spec s).run, g.low.scope, g.low.before⟩) Keeps.tick
                  (hi.fresh s).keeps)
                hi.grows₀).1,
            hi.eval s, hi.visits s⟩,
        hi.chk, hi.low,
        DestAgree.of_onlyFresh (fst := fun s => { g.fst s with cost := (g.fst s).cost + 1 }) hg.hd
          hi.grows₀ hi.fresh,
        hg.hnc⟩

/-- Active position inside a paired constant-time tag-test chain. This is data. -/
private structure CtChainAt (Cursor : Type) where
  /-- tag cursor: remaining case numerals for `switch`, or next tag index for `matchEnum` -/
  cursor : Cursor
  /-- remaining arm expressions -/
  arms : ExpList
  /-- allocator state before this chain segment -/
  before : Alloc
  /-- allocator state after this chain segment -/
  after : Alloc
  /-- lowered Flat statement for this chain segment -/
  code : Flat.Stmt
  /-- paired Flat states at entry to this chain segment -/
  fst : Side → Flat.State 64

/-- Specification of a paired tag-test chain over `ExpList`, mirroring `Lower.Sim.TagChain`.
This is a mix of data and specifications. -/
private structure CtTagChain (Cursor : Type) where
  /-- paired Flat leakage contexts -/
  lctx : Side → Flat.LeakCtx 64
  /-- postcondition established alongside `SameLeak` -/
  goal : Prop
  /-- lowering relation at a chain position -/
  lowers : CtChainAt Cursor → Prop
  /-- chain-entry invariant at a chain position -/
  ready : CtChainAt Cursor → Prop
  /-- base case when no arms remain -/
  onNil :
    ∀ {pos : CtChainAt Cursor},
      pos.arms = .nil → lowers pos → ready pos → goal ∧ SameLeak lctx pos.code pos.fst
  /-- step case when an arm and tail remain, given the inductive handler for the tail -/
  onCons :
    ∀ {arm : Exp} {rest : ExpList} {pos : CtChainAt Cursor},
      pos.arms = .cons arm rest →
        lowers pos →
        ready pos →
        (∀ (cur' : Cursor) (mNext : Alloc) (elseCode : Flat.Stmt) (fst₁ : Side → Flat.State 64),
          lowers ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ →
            ready ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ →
            goal ∧ SameLeak lctx elseCode fst₁) →
        goal ∧ SameLeak lctx pos.code pos.fst

/-- Length of an `ExpList`, used for induction over the mutually inductive `ExpList`. -/
private def ctExpListLen : ExpList → Nat
  | .nil => 0
  | .cons _ rest => ctExpListLen rest + 1

/-- Walks any paired tag-test chain by induction on the number of remaining arms in `pos.arms`. -/
private theorem CtTagChain.sameLeak {Cursor : Type} (chain : CtTagChain Cursor)
    (pos : CtChainAt Cursor) (hLow : chain.lowers pos) (hReady : chain.ready pos) :
    chain.goal ∧ SameLeak chain.lctx pos.code pos.fst := by
  generalize hLen : ctExpListLen pos.arms = n
  induction n generalizing pos with
  | zero =>
    cases hA : pos.arms with
    | nil => exact chain.onNil hA hLow hReady
    | cons _ _ => simp [hA, ctExpListLen] at hLen
  | succ _ ih =>
    cases hA : pos.arms with
    | nil => simp [hA, ctExpListLen] at hLen
    | cons arm rest =>
      simp only [hA, ctExpListLen, Nat.add_right_cancel_iff] at hLen
      exact
        chain.onCons hA hLow hReady fun cur' mNext elseCode fst₁ hTail hReady' =>
          ih ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ hTail hReady' hLen

/-- Shared per-position invariant carried by `CtTagChain` for `cases_sameLeak` and
`arms_sameLeak`. This is proof-only evidence. -/
private structure CtChainInv {Cursor : Type} (m : Alloc) (fst : Side → Flat.State 64)
    (op : Flat.Operand) (cases : List Nat) (n : Nat) (extra : Prop) (p : CtChainAt Cursor) :
    Prop where
  /-- each side satisfies `ChainReady` at `p.before` -/
  chain : ∀ s, ChainReady p.before (p.fst s) op cases n
  /-- allocator grows monotonically from `m` to `p.before` -/
  grows : Alloc.Grows m p.before
  /-- each side modifies only fresh slots above `m` -/
  fresh : ∀ s, OnlyFresh m (fst s) (p.fst s)
  /-- cursor-specific matching invariant -/
  extra : extra

/-- Proof-only slot-freshness, growth, and numeral-bound premises for `CtChainInv.testStep`. -/
private structure CtTestBounds (before mNext : Alloc) (dst c : Nat) : Prop where
  /-- test slot `dst` is fresh above `before.nextSlot` -/
  slotLe : before.nextSlot ≤ dst
  /-- allocator grows monotonically from `before` to `mNext` -/
  grows : Alloc.Grows before mNext
  /-- compared numeral fits in 64 bits -/
  small : c < 2 ^ 64

/-- Shared test-and-dispatch step for `CtChainInv`, stepping across `.bin dst .eq op (.imm c)`
and `.ite (.slot dst) thenBr elseBr` while threading `OnlyFresh` and `ChainReady`. -/
private theorem CtChainInv.testStep {Cursor lctx m fst op cases n extra P dst c thenBr elseBr mNext}
    {p : CtChainAt Cursor} (hR : CtChainInv m fst op cases n extra p)
    (hb : CtTestBounds p.before mNext dst c)
    (hT : ∀ fst', n = c → (∀ s, OnlyFresh m (fst s) (fst' s)) → P ∧ SameLeak lctx thenBr fst')
    (hF :
      ∀ fst',
        n ≠ c →
          (∀ s, ChainReady mNext (fst' s) op cases n) →
          Alloc.Grows m mNext →
          (∀ s, OnlyFresh m (fst s) (fst' s)) → P ∧ SameLeak lctx elseBr fst') :
    P ∧ SameLeak lctx (.seq (.bin dst .eq op (.imm c)) (.ite (.slot dst) thenBr elseBr)) p.fst := by
  let v := Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)
  let fst' : Side → Flat.State 64 := fun s => { p.fst s with frame := (p.fst s).frame.set dst v }
  have hfn :
    (fun s =>
        { p.fst s with
          frame :=
            (p.fst s).frame.set dst
              (Flat.BinOp.eval .eq (op.eval (p.fst s).frame)
                (Flat.Operand.eval (p.fst s).frame (.imm c))) }) =
      fst' := by
    funext s
    rw [(hR.chain s).word]
    rfl
  have hfr : ∀ s, OnlyFresh m (fst s) (fst' s) := fun s =>
    (hR.fresh s).trans ((OnlyFresh.set hb.slotLe _).mono hR.grows.slots)
  by_cases same : n = c
  · obtain ⟨hp, slT⟩ := hT fst' same hfr
    have hs : BitVec.ofNat 64 n = BitVec.ofNat 64 c := congrArg (BitVec.ofNat 64) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [hfn]
    exact
      SameLeak.ite_true
        (fun _ => by simp [fst', v, Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs]) slT
  · have hch : ∀ s, ChainReady mNext (fst' s) op cases n := fun s =>
      ⟨(hR.chain s).w_pos, by
        rw [(OnlyFresh.set (fst := p.fst s) hb.slotLe v).operand (hR.chain s).below,
          (hR.chain s).word],
        fun j hj => Nat.lt_of_lt_of_le ((hR.chain s).below j hj) hb.grows.slots, (hR.chain s).small,
        (hR.chain s).casesSmall⟩
    obtain ⟨hp, slF⟩ := hF fst' same hch (hR.grows.trans hb.grows) hfr
    have hv0 : v = 0#64 :=
      ite_eq_right_iff.2 fun heq =>
        absurd ((ofNat_eq_iff n c (hR.chain .left).small hb.small).1 heq) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [hfn]
    exact
      SameLeak.ite_false (fun _ => by simpa [fst', Flat.Operand.eval, Flat.Frame.set] using hv0) slF

/-- Proof-only lowering, `ChainReady`, and branch-handler premises for `cases_sameLeak`. -/
public structure CasesIn (lctx : Side → Flat.LeakCtx 64) (scope : Lower.Scope) (cases : List Nat)
    (arms : ExpList) (dflt : Flat.Stmt) (op : Flat.Operand) (dest : Dest) (n : Nat) (P : Prop)
    (m m' : Alloc) (code : Flat.Stmt) (fst : Side → Flat.State 64) : Prop where
  /-- lowering the case chain yields `(code, m')` -/
  lowered : lowerCases scope cases arms dflt op dest m = .ok (code, m')
  /-- each side satisfies `ChainReady` -/
  ready : ∀ s, ChainReady m (fst s) op cases n
  /-- handler when no case matches and control falls through to `dflt` -/
  onDflt :
    firstCase cases n = none →
      ∀ fst', (∀ s, OnlyFresh m (fst s) (fst' s)) → P ∧ SameLeak lctx dflt fst'
  /-- handler when case `k` matches and control enters `arm` -/
  onArm :
    ∀ k arm m₀ m₀' armCode fst',
      firstCase cases n = some k →
        armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ →
        Alloc.Grows m₀' m' → (∀ s, OnlyFresh m (fst s) (fst' s)) → P ∧ SameLeak lctx armCode fst'

/-- Unpacks one multi-case `lowerCases` step and hands the head arm, tail, and test-branch
equality to `k`. -/
private theorem cases_cons_ok {scope c cs arm rest dflt op dest a m' code} {P : Prop}
    (hL : lowerCases scope (c :: cs) (.cons arm rest) dflt op dest a = .ok (code, m'))
    (k :
      ∀ armCode others a₂,
        lowerExp scope arm dest { a with nextSlot := a.nextSlot + 1 } = .ok (armCode, a₂) →
          lowerCases scope cs rest dflt op dest a₂ = .ok (others, m') →
          code = .seq (.bin a.nextSlot .eq op (.imm c)) (.ite (.slot a.nextSlot) armCode others) →
          P) :
    P := by
  obtain ⟨_, _, htest⟩ := mBind_ok (by simpa only [lowerCases_cons_cons, testEq] using hL)
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok htest.1
  obtain ⟨armCode, a₂, armLow⟩ := mBind_ok htest.2
  obtain ⟨others, _, othersLow⟩ := mBind_ok armLow.2
  obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
  exact k armCode others a₂ armLow.1 (by simpa [hm'] using othersLow.1) hcode.symm

/-- Walking a lowered `switch` case chain on equal public scrutinees preserves `SameLeak`,
instantiating `CtTagChain.sameLeak`. -/
public theorem cases_sameLeak {lctx scope dflt op dest n P m m' code fst} (cases : List Nat)
    (arms : ExpList) (hi : CasesIn lctx scope cases arms dflt op dest n P m m' code fst) :
    P ∧ SameLeak lctx code fst := by
  let inv : CtChainAt (List Nat × Nat) → Prop := fun p =>
    (firstCase p.cursor.1 n = none → firstCase cases n = none) ∧
      ∀ k arm,
        firstCase p.cursor.1 n = some k →
          armAt p.arms k = some arm →
          firstCase cases n = some (p.cursor.2 + k) ∧ armAt arms (p.cursor.2 + k) = some arm
  refine
    CtTagChain.sameLeak
      { lctx := lctx, goal := P
        lowers := fun p =>
          lowerCases scope p.cursor.1 p.arms dflt op dest p.before = .ok (p.code, m')
        ready := fun p => CtChainInv m fst op p.cursor.1 n (inv p) p
        onNil := fun {p} hNil hL hR => by
          rw [hNil] at hL
          cases hc : p.cursor.1 with
          | nil =>
            obtain ⟨hcode, _⟩ := M.pure_ok.1 (by simpa [hc, lowerCases] using hL)
            rw [← hcode]
            exact hi.onDflt (hR.extra.1 (by simp [hc, firstCase])) p.fst hR.fresh
          | cons _ _ => simp [hc, lowerCases_cons_nil] at hL
        onCons := fun {arm rest p} hCons hL hR ih => by
          rw [hCons] at hL
          cases hc : p.cursor.1 with
          | nil => simp [hc, lowerCases_nil_cons] at hL
          | cons c cs =>
            rw [hc] at hL
            refine cases_cons_ok hL fun armCode others a₂ hArm hTail hcode => ?_
            rw [hcode]
            exact
              hR.testStep
                ⟨Nat.le_refl _, (Alloc.Grows.bump p.before 1).trans (grows_lowerExp' hArm),
                  (hR.chain .left).casesSmall c (by simp [hc])⟩
                (fun _ same hfr =>
                  have hhit :=
                    hR.extra.2 0 arm (by simp [hc, firstCase, same]) (by simp [hCons, armAt])
                  hi.onArm (p.cursor.2 + 0) arm _ _ armCode _ hhit.1 hhit.2 hArm
                    (hR.grows.trans (Alloc.Grows.bump _ 1))
                    (lowerCases_grows rest scope cs dflt op dest a₂ others m' hTail) hfr)
                fun _ same hch hgr hfr => by
                have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
                  simp [firstCase, Ne.symm same]
                exact
                  ih (cs, p.cursor.2 + 1) a₂ others _ hTail
                    ⟨fun s =>
                      ⟨(hch s).w_pos, (hch s).word, (hch s).below, (hch s).small, fun c' hm =>
                        (hch s).casesSmall c' (by simp [hc, hm])⟩,
                      hgr, hfr,
                      ⟨fun hnone => hR.extra.1 (by simp [hc, rest', hnone]), fun k' arm' hf hat =>
                        by
                        have hhit :=
                          hR.extra.2 (k' + 1) arm' (by simp [hc, rest', hf])
                            (by simpa [hCons, armAt] using hat)
                        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hhit⟩⟩ }
      ⟨(cases, 0), arms, m, m', code, fst⟩ hi.lowered
      ⟨hi.ready, Alloc.Grows.refl _, fun _ => OnlyFresh.refl _ _,
        ⟨id, fun k arm hf hat => by simpa using And.intro hf hat⟩⟩

/-- Proof-only lowering, `ChainReady`, and tag-index premises for `arms_sameLeak`. -/
public structure ArmsReady (scope : Lower.Scope) (payloads : TyList) (arms : ExpList) (k : Nat)
    (op : Flat.Operand) (payload : Src) (dest : Dest) (n : Nat) (m m' : Alloc) (code : Flat.Stmt)
    (fst : Side → Flat.State 64) : Prop where
  /-- lowering the arm chain yields `(code, m')` -/
  lowered : lowerArms scope payloads arms k op payload dest m = .ok (code, m')
  /-- each side satisfies `ChainReady` -/
  ready : ∀ s, ChainReady m (fst s) op [] n
  /-- current arm index is at most the target tag `n` -/
  le : k ≤ n
  /-- target arm `n - k` exists in `arms` -/
  inBounds : (armAt arms (n - k)).isSome

/-- Unpacks one multi-arm `lowerArms` step and hands the head, tail, and test-branch equality to `k`. -/
private theorem arms_cons_ok {scope payloads arm arm' rest' cur op payload dest a m' code}
    {P : Prop}
    (hL :
      lowerArms scope payloads (.cons arm (.cons arm' rest')) cur op payload dest a =
        .ok (code, m'))
    (k :
      ∀ armCode others a₁,
        lowerArms scope payloads (.cons arm .nil) cur op payload dest a = .ok (armCode, a₁) →
          lowerArms scope payloads (.cons arm' rest') (cur + 1) op payload dest
              { a₁ with nextSlot := a₁.nextSlot + 1 } =
            .ok (others, m') →
          code =
            seqs [.bin a₁.nextSlot .eq op (.imm cur), .ite (.slot a₁.nextSlot) armCode others] →
          P) :
    P := by
  rw [lowerArms_cons] at hL
  cases hk : payloads.get? cur with
  | none => simp [hk, M.bind_ok] at hL
  | some _ =>
    rw [hk] at hL
    obtain ⟨armCode, a₁, armLow⟩ := mBind_ok (mPure_bind_ok hL)
    obtain ⟨_, _, htest⟩ := mBind_ok (by simpa only [testEq] using armLow.2)
    obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok htest.1
    obtain ⟨others, _, othersLow⟩ := mBind_ok htest.2
    obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
    exact
      k armCode others a₁ (by simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1)
        (by simpa [hm'] using othersLow.1) hcode.symm

/-- Walking a lowered `matchEnum` arm chain on equal public tags preserves `SameLeak`,
instantiating `CtTagChain.sameLeak`. -/
public theorem arms_sameLeak {lctx scope payloads op payload dest n P k m m' code fst}
    (arms : ExpList) (hready : ArmsReady scope payloads arms k op payload dest n m m' code fst)
    (harm :
      ∀ arm m₀ m₀' armCode fst',
        armAt arms (n - k) = some arm →
          lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
          Alloc.Grows m m₀ →
          Alloc.Grows m₀' m' →
          (∀ s, OnlyFresh m (fst s) (fst' s)) → P ∧ SameLeak lctx armCode fst') :
    P ∧ SameLeak lctx code fst := by
  let inv : CtChainAt Nat → Prop := fun p =>
    p.cursor ≤ n ∧
      (armAt p.arms (n - p.cursor)).isSome ∧
      ∀ arm, armAt p.arms (n - p.cursor) = some arm → armAt arms (n - k) = some arm
  refine
    CtTagChain.sameLeak
      { lctx := lctx, goal := P
        lowers := fun p =>
          lowerArms scope payloads p.arms p.cursor op payload dest p.before = .ok (p.code, m')
        ready := fun p => CtChainInv m fst op [] n (inv p) p
        onNil := fun {p} hNil hL _ => by simp [hNil, lowerArms] at hL
        onCons := fun {arm rest p} hCons hL hR ih => by
          rw [hCons] at hL
          cases rest with
          | nil =>
            have hnk : n = p.cursor := by
              have := hR.extra.1
              have hb := hR.extra.2.1
              rw [hCons] at hb
              cases hd : n - p.cursor <;> simp_all [armAt]
              omega
            exact
              harm arm p.before m' p.code p.fst (hR.extra.2.2 arm (by simp [hCons, hnk, armAt]))
                (by simpa [hnk] using hL) hR.grows (Alloc.Grows.refl _) hR.fresh
          | cons arm'
            rest' =>
            refine arms_cons_ok hL fun armCode others a₁ hsingle htail hcode => ?_
            have gArm :=
              lowerArms_grows (.cons arm .nil) scope payloads p.cursor op payload dest p.before
                armCode a₁ hsingle
            have gRest :=
              lowerArms_grows (.cons arm' rest') scope payloads (p.cursor + 1) op payload dest _
                others m' htail
            rw [hcode]
            exact
              hR.testStep
                ⟨gArm.slots, gArm.trans (Alloc.Grows.bump a₁ 1),
                  Nat.lt_of_le_of_lt hR.extra.1 (hR.chain .left).small⟩
                (fun _ same hfr =>
                  harm arm p.before a₁ armCode _ (hR.extra.2.2 arm (by simp [hCons, same, armAt]))
                    (by simpa [same] using hsingle) hR.grows ((Alloc.Grows.bump a₁ 1).trans gRest)
                    hfr)
                fun _ same hch hgr hfr => by
                have hsub : n - p.cursor = n - (p.cursor + 1) + 1 := by
                  have := hR.extra.1
                  omega
                have hb := hR.extra.2.1
                rw [hCons] at hb
                exact
                  ih (p.cursor + 1) _ others _ htail
                    ⟨hch, hgr, hfr, Nat.lt_of_le_of_ne hR.extra.1 (Ne.symm same), by
                      simpa [hsub, armAt] using hb, fun arm₀ hat =>
                      hR.extra.2.2 arm₀ (by simpa [hCons, hsub, armAt] using hat)⟩ }
      ⟨k, arms, m, m', code, fst⟩ hready.lowered
      ⟨hready.ready, Alloc.Grows.refl _, fun _ => OnlyFresh.refl _ _, hready.le, hready.inBounds,
        fun _ h => h⟩

end Millipede.LowerCt

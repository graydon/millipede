module

public import Millipede.Compile.LowerCtAtoms
import Millipede.Meta.ProofTactics

/-!
# Constant-time leakage-equivalence lemmas for Core expressions

This module proves `lowerExp_sameLeak` by structural induction over Core expressions, building on
`SameLeak`, `SafeFlat`, and `CtInv` in `LowerCtBase` and `resolvePlace_sameLeak` in
`LowerCtAtoms`.

## Theorem map

* Core bundles and helpers: `PairEnv`, `CtRunCtx`, `RunSpec`, `OneRun`, `ExpCtx`,
  `SameLeakHyp`, `FinishCtx`, `FinishNormal`, `TwoAtomOut`, `HomePrep`, `PrepHomeOut`.
* Pure `SafeFlat` leaves: `safeFlat_leaf_sameLeak`, `mk_sameLeak`, `ctor_sameLeak`.
* Operations, reads, and `refBound`: `bin_sameLeak`, `checked_sameLeak`, `read_sameLeak`,
  `refBound_slice_sameLeak`, `refBound_sameLeak`.
* Structured control flow: `seq_sameLeak`, `ite_sameLeak`, `assign_sameLeak`,
  `letIn_sameLeak`.
* Multi-way branches: `switch_sameLeak`, `matchEnum_sameLeak`.
* Loops: `loop_iter_sameLeak`, `loop_sameLeak` using `Lower.Sim.LoopRun`.
* Calls and dispatch: `callStmt_sameLeak`, `call_sameLeak`, `lowerExp_sameLeak`.
-/

namespace Millipede.LowerCt

open Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Core bundles and helpers -/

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
private theorem ExpCtx.Ok.width₁ {pe e} {g : ExpCtx pe e} (hg : g.Ok) : pe.run₁.core.width = .w64 :=
  hg.ct.inv₁.runOk.coreWidth

/-- Second Core run width in `ExpCtx.Ok`. -/
private theorem ExpCtx.Ok.width₂ {pe e} {g : ExpCtx pe e} (hg : g.Ok) : pe.run₂.core.width = .w64 :=
  hg.ct.inv₂.runOk.coreWidth

/-- Induction hypothesis for `lowerExp_sameLeak`. -/
@[expose]
public def SameLeakHyp (pe : PairEnv) (e : Exp) : Prop :=
  ∀ (g : ExpCtx pe e), g.Ok → g.Goal

/-- Ambient context for a single `Finish` relation. This is data. -/
public structure FinishCtx where
  /-- 64-bit simulation run -/
  run : Run .w64
  /-- lowering variable scope -/
  scope : Lower.Scope
  /-- allocator state before the statement -/
  alloc : Alloc
  /-- checked result type of the expression -/
  ty : Option Ty
  /-- destination receiving the result value -/
  dest : Dest
  /-- initial Flat state -/
  fst : Flat.State 64

/-- Unpacked normal-termination evidence from `Finish`. This is proof-only evidence. -/
public structure FinishNormal (fc : FinishCtx) (fst' : Flat.State 64) (v : Val) (st' : Core.State)
    (fo : Flat.Outcome 64) : Prop where
  /-- the Flat outcome is `.normal fst'` -/
  eq : fo = .normal fst'
  /-- untouched slots and bytes are preserved -/
  keeps : Keeps fc.run fc.scope fc.alloc fc.ty fc.dest fc.fst fst'
  /-- the Core and Flat invariant holds in the resulting state -/
  inv : Inv fc.run fc.scope fc.alloc st' fst'
  /-- the destination cell holds the Core result value `v` -/
  holds :
    ∀ t cell,
      fc.ty = some t →
        destCell fst' t fc.dest = some cell → Holds .w64 (homeIn fc.run fc.scope) fst' cell v

/-- A `Finish` proof for a `.normal` Core outcome unpacks into `FinishNormal`. -/
public theorem finish_normal_inv (fc : FinishCtx) {v : Val} {st' : Core.State}
    {fo : Flat.Outcome 64}
    (fin : Finish fc.run fc.scope fc.alloc fc.ty fc.dest fc.fst ⟨.normal v, st'⟩ fo) :
    ∃ fst', FinishNormal fc fst' v st' fo := by
  cases fo with
  | normal fst' => exact ⟨fst', rfl, fin.1, fin.2.2.1, fin.2.2.2⟩
  | _ => simp [Finish] at fin

/-- Applying `Lower.Sim.expSim` to a `OneRun` bundle yields a finishing Flat execution. -/
private theorem OneRun.finish {rs : RunSpec} (r : OneRun rs) :
    ∃ f,
      Finish rs.run rs.low.scope rs.low.before rs.chk.ty rs.low.dest rs.fst rs.out
        (Flat.exec rs.run.flat f rs.low.code rs.fst) :=
  Lower.Sim.expSim .w64 rs.exp rs.run rs.low rs.chk rs.st rs.fst rs.out r.before r.eval

/-- `CtRunCtx` restricts to any subexpression whose call sites are contained in those of `e₀`. -/
private theorem CtRunCtx.sub {pe : PairEnv} {e e₀ : Exp} (rctx : CtRunCtx pe e₀)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) :
    CtRunCtx pe e :=
  { rctx with
    fcallees := ⟨fun s sg hm => rctx.fcallees.fns s sg (hsub s sg hm)⟩
    calls := fun s sg hm => rctx.calls s sg (hsub s sg hm) }

/-- Core evaluation transports across an equality of `Core.Ctx`. -/
private theorem eval_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State} {out : Core.Outcome}
    (h : c₁ = c₂) (hev : e.eval c₁ st = some out) : e.eval c₂ st = some out := by rwa [← h]

/-- Visit-typing evidence transports across an equality of `Core.Ctx`. -/
private theorem typed_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State} (h : c₁ = c₂)
    (ht : ∀ x ∈ Borrow.NoAlias.visits c₁ e st, TypeSound.Typed c₁ x) :
    ∀ x ∈ Borrow.NoAlias.visits c₂ e st, TypeSound.Typed c₂ x := by rwa [← h]

/-- Data and proof premises for invoking `LabelSound.lock` from `CtRunCtx`. This is data and
proof. -/
private structure LockQuery (pe : PairEnv) (e e₀ : Exp) where
  /-- return label tree of the enclosing function -/
  retTree : LabelTree
  /-- label cells before `e` -/
  cells : List LabelCheck.Cell
  /-- constant-time label check output -/
  out : LabelCheck.Out
  /-- first Core state before `e` -/
  st₁ : Core.State
  /-- second Core state before `e` -/
  st₂ : Core.State
  /-- first Core outcome -/
  r₁ : Core.Outcome
  /-- second Core outcome -/
  r₂ : Core.Outcome
  /-- constant-time label check succeeds -/
  chk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, retTree⟩ cells false e = .ok out
  /-- Core states satisfy `LabelSound.Rel` -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, cells⟩ st₁ st₂
  /-- visits in the first run are well-typed -/
  typed₁ : ∀ x ∈ Borrow.NoAlias.visits pe.run₁.core e st₁, TypeSound.Typed pe.run₁.core x
  /-- visits in the second run are well-typed -/
  typed₂ : ∀ x ∈ Borrow.NoAlias.visits pe.run₂.core e st₂, TypeSound.Typed pe.run₂.core x
  /-- call sites of `e` are contained in those of `e₀` -/
  sub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀
  /-- first Core evaluation produces `r₁` -/
  eval₁ : e.eval pe.run₁.core st₁ = some r₁
  /-- second Core evaluation produces `r₂` -/
  eval₂ : e.eval pe.run₂.core st₂ = some r₂

/-- `LabelSound.lock` applies using the environment and callee assumptions in `CtRunCtx`. -/
private theorem CtRunCtx.lock {pe : PairEnv} {e e₀ : Exp} (rctx : CtRunCtx pe e₀)
    (q : LockQuery pe e e₀) :
    LabelSound.Lock ⟨pe.lctx₁.labels, q.retTree⟩ q.cells q.out q.r₁ q.r₂ :=
  LabelSound.lock (s :=
    ⟨⟨⟨pe.lctx₁.labels, q.retTree⟩, pe.env, .w64, pe.o₁, pe.o₂⟩, e, q.cells, q.out, q.st₁, q.st₂,
      q.r₁, q.r₂⟩)
    (ctCheck_implies_check' q.chk) q.rel
    ⟨rctx.envOk, rctx.ext, rctx.agree, typed_of_coreEq rctx.env₁ q.typed₁,
      typed_of_coreEq rctx.env₂ q.typed₂, fun s sg hs => rctx.calls s sg (q.sub s sg hs),
      eval_of_coreEq rctx.env₁ q.eval₁, eval_of_coreEq rctx.env₂ q.eval₂⟩

/-- A finishing Flat outcome is neither `.outOfFuel` nor `.stuck`. -/
private theorem finish_ne (fc : FinishCtx) {out : Core.Outcome} {fo : Flat.Outcome 64}
    (fin : Finish fc.run fc.scope fc.alloc fc.ty fc.dest fc.fst out fo) :
    fo ≠ .outOfFuel ∧ fo ≠ .stuck := by cases fo <;> simp_all [Finish]

/-- A `OneRun` bundle guarantees a non-stuck, fuel-bounded Flat execution. -/
private theorem OneRun.execOk {rs : RunSpec} {lctx : Flat.LeakCtx 64} (r : OneRun rs)
    (hctx : rs.run.flat = lctx.ctx) : ∃ f, ExecOk lctx.ctx f rs.low.code rs.fst := by
  obtain ⟨f, fin⟩ := r.finish
  have hne := finish_ne ⟨rs.run, rs.low.scope, rs.low.before, rs.chk.ty, rs.low.dest, rs.fst⟩ fin
  rw [hctx] at hne
  exact ⟨f, hne.1, hne.2⟩

/-- A normal-terminating `OneRun` reaches some final Flat state. -/
private theorem OneRun.reachesNormal {rs : RunSpec} {lctx : Flat.LeakCtx 64} {v st'} (r : OneRun rs)
    (hout : rs.out = ⟨.normal v, st'⟩) (hctx : rs.run.flat = lctx.ctx) :
    ∃ fst', Reaches lctx.ctx rs.low.code rs.fst fst' := by
  obtain ⟨f, fin⟩ := r.finish
  rw [hout] at fin
  obtain ⟨fst', fn⟩ :=
    finish_normal_inv ⟨rs.run, rs.low.scope, rs.low.before, rs.chk.ty, rs.low.dest, rs.fst⟩ fin
  have heq := fn.eq
  rw [hctx] at heq
  exact ⟨fst', f, heq⟩

/-- Leaf expressions that leave `state.cells` unchanged preserve `RefAgree`. -/
private theorem leaf_refAgree {cs : CtState} {out₁ out₂ : Core.Outcome} (ct : CtInv cs)
    (h₁ : out₁.state.cells = cs.st₁.cells) (h₂ : out₂.state.cells = cs.st₂.cells) :
    RefAgree cs.cells out₁.state out₂.state := by
  intro i c hc hr
  rw [h₁, h₂]
  exact ct.refAgree i c hc hr

/-- Paired non-stuck execution assumptions for deriving `SameLeak` from `SafeFlat`. This is
proof-only evidence. -/
private structure LeafExec (cs : CtState) (dest : Dest) (code : Flat.Stmt) : Prop where
  /-- paired Core and Flat invariant before `code` -/
  ct : CtInv cs
  /-- destination address agrees across both runs -/
  destAgree : DestAgree cs.alloc dest cs.fst₁ cs.fst₂
  /-- first run executes `code` without failing -/
  exec₁ : ∃ f, ExecOk cs.pr.lctx₁.ctx f code cs.fst₁
  /-- second run executes `code` without failing -/
  exec₂ : ∃ f, ExecOk cs.pr.lctx₂.ctx f code cs.fst₂

/-- A `SafeFlat` proof and two non-failing executions imply `SameLeak`. -/
private theorem sameLeak_of_safeFlat {cs : CtState} {dest : Dest} {code : Flat.Stmt}
    {post : SlotSet} (h : LeafExec cs dest code) (hs : SafeFlat (ctPub cs.scope dest) code post) :
    SameLeak cs.pr.lctx₁ cs.pr.lctx₂ code cs.fst₁ cs.fst₂ := by
  obtain ⟨f₁, h₁⟩ := h.exec₁
  obtain ⟨f₂, h₂⟩ := h.exec₂
  exact
    (SafeFlatBr.sound hs (h.ct.frameAgree h.destAgree) (f₁ := f₁) rfl h₁.notOutOfFuel h₁.notStuck
        (f₂ := f₂) rfl h₂.notOutOfFuel h₂.notStuck).1

/-- A `Finish` proof over `Flat.exec` drops any pre-charged cost offset `d`. -/
private theorem finish_uncharge_exec (fc : FinishCtx) {d f : Nat} {s : Flat.Stmt}
    {out : Core.Outcome}
    (h :
      Finish fc.run fc.scope fc.alloc fc.ty fc.dest { fc.fst with cost := fc.fst.cost + d } out
        (Flat.exec fc.run.flat f s { fc.fst with cost := fc.fst.cost + d })) :
    Finish fc.run fc.scope fc.alloc fc.ty fc.dest fc.fst out
      (Flat.exec fc.run.flat f s fc.fst) := by
  rw [exec_addCost (width := Width.w64.bits) fc.run.flat d f s fc.fst] at h
  exact h.uncharge.restart rfl rfl

/-- Replacement invariants for `CtInv.update`. This is proof-only evidence. -/
private structure CtUpdateOk (cs cs' : CtState) : Prop where
  /-- both states share the same ambient runs -/
  prEq : cs'.pr = cs.pr
  /-- first simulation invariant holds in `cs'` -/
  inv₁ : Inv cs'.pr.run₁ cs'.scope cs'.alloc cs'.st₁ cs'.fst₁
  /-- second simulation invariant holds in `cs'` -/
  inv₂ : Inv cs'.pr.run₂ cs'.scope cs'.alloc cs'.st₂ cs'.fst₂
  /-- Core security relation holds in `cs'` -/
  rel : LabelSound.Rel ⟨cs'.pr.lctx₁.labels, cs'.cells⟩ cs'.st₁ cs'.st₂
  /-- reference cells agree in `cs'` -/
  refAgree : RefAgree cs'.cells cs'.st₁ cs'.st₂

/-- Replacing the invariants and Core relation in a `CtInv` preserves ambient run equalities. -/
private theorem CtInv.update {cs cs' : CtState} (ct : CtInv cs) (hu : CtUpdateOk cs cs') :
    CtInv cs' := by
  have hda : cs'.fst₁.frame.dataAddr = cs'.fst₂.frame.dataAddr := by
    have h₁ := ct.inv₁.dataAddr
    have h₂ := ct.inv₂.dataAddr
    rw [← hu.prEq] at h₁ h₂
    exact
      hu.inv₁.dataAddr.trans ((h₁.symm.trans (ct.dataAddrEq.trans h₂)).trans hu.inv₂.dataAddr.symm)
  exact
    ⟨hu.inv₁, hu.inv₂, hu.rel, hu.refAgree, by simpa [← hu.prEq] using ct.hsl, by
      simpa [← hu.prEq] using ct.ctx₁, by simpa [← hu.prEq] using ct.ctx₂, hda, by
      simpa [← hu.prEq] using ct.hiddenEq, by simpa [← hu.prEq] using ct.targetsEq, by
      simpa [← hu.prEq] using ct.freeEq⟩

/-- Peeling `.tick 1` off two reaching runs reduces `SameLeak` to the ticked body. -/
private theorem sameLeak_tick_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} {code body fst₁ fst₂}
    (hcode : code = .seq (.tick 1) body) (hr₁ : ∃ f₁, Reaches lctx₁.ctx code fst₁ f₁)
    (hr₂ : ∃ f₂, Reaches lctx₂.ctx code fst₂ f₂)
    (hbody :
      ∀ f₁ f₂,
        PairReaches lctx₁.ctx lctx₂.ctx body { fst₁ with cost := fst₁.cost + 1 }
            { fst₂ with cost := fst₂.cost + 1 } f₁ f₂ →
          SameLeak lctx₁ lctx₂ body { fst₁ with cost := fst₁.cost + 1 }
            { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ code fst₁ fst₂ := by
  obtain ⟨f₁, r₁⟩ := hr₁
  obtain ⟨f₂, r₂⟩ := hr₂
  subst hcode
  exact SameLeak.tick_tail ⟨r₁, r₂⟩ (hbody f₁ f₂)

/-- Data and proof premises for preserving `DestAgree` across `Keeps`. This is data and proof. -/
private structure DestKeepsIn (pr : PairRuns) (scope : Lower.Scope) where
  /-- allocator state before the statement -/
  a₀ : Alloc
  /-- allocator state after the statement -/
  a₁ : Alloc
  /-- checked result type of the statement -/
  ty : Option Ty
  /-- destination written by the statement -/
  written : Dest
  /-- destination tracked across the statement -/
  tracked : Dest
  /-- first initial Flat state -/
  fst₁ : Flat.State 64
  /-- second initial Flat state -/
  fst₂ : Flat.State 64
  /-- first resulting Flat state -/
  fst₁' : Flat.State 64
  /-- second resulting Flat state -/
  fst₂' : Flat.State 64
  /-- tracked destination agrees initially -/
  agree : DestAgree a₀ tracked fst₁ fst₂
  /-- tracked destination aliases no live cell slot -/
  notCell : DestNotCell pr scope tracked
  /-- allocator grows from `a₀` to `a₁` -/
  grows : Alloc.Grows a₀ a₁
  /-- first run preserves untouched slots and bytes -/
  keeps₁ : Keeps pr.run₁ scope a₀ ty written fst₁ fst₁'
  /-- second run preserves untouched slots and bytes -/
  keeps₂ : Keeps pr.run₂ scope a₀ ty written fst₂ fst₂'
  /-- tracked destination's address slot is disjoint from `destWrites written` -/
  disj : ∀ a o, tracked = .mem a o → a ∉ destWrites written

/-- `DestAgree` is preserved across `Keeps` when the tracked destination aliases no live cell and
is disjoint from destination writes. -/
private theorem destAgree_of_keeps {pr : PairRuns} {scope : Lower.Scope}
    (req : DestKeepsIn pr scope) : DestAgree req.a₁ req.tracked req.fst₁' req.fst₂' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (req.agree.2 g hg') req.grows.slots⟩
  obtain ⟨heq_s, hlt⟩ := req.agree.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := req.notCell a o heq
  exact
    ⟨by
      rw [req.keeps₁.slots a hlt (fun c hc ha => absurd ha (nc₁ c hc)) (req.disj a o heq),
        req.keeps₂.slots a hlt (fun c hc ha => absurd ha (nc₂ c hc)) (req.disj a o heq), heq_s],
      Nat.lt_of_lt_of_le hlt req.grows.slots⟩

/-- Premises for preserving `DestNotCell` when pushing a fresh variable. This is proof-only
evidence. -/
private structure PushDestOk (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (nv : Var)
    (dest : Dest) : Prop where
  /-- destination agrees at `a₀` in some pair of Flat states -/
  agree : ∃ fst₁ fst₂, DestAgree a₀ dest fst₁ fst₂
  /-- destination aliases no live cell in `scope` -/
  notCell : DestNotCell pr scope dest
  /-- `nv` occupies a fresh home above `a₀` in the first run -/
  fresh₁ : FreshHome pr.run₁ a₀ a₁ nv
  /-- `nv` occupies a fresh home above `a₀` in the second run -/
  fresh₂ : FreshHome pr.run₂ a₀ a₁ nv

/-- Pushing a fresh variable preserves `DestNotCell` for any earlier `DestAgree` destination. -/
private theorem destNotCell_push {pr : PairRuns} {scope : Lower.Scope} {a₀ a₁ : Alloc} {nv : Var}
    {dest : Dest} (h : PushDestOk pr scope a₀ a₁ nv dest) :
    DestNotCell pr (scope.push nv) dest := by
  obtain ⟨_, _, hd⟩ := h.agree
  intro a o heq
  obtain ⟨_, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := h.notCell a o heq
  refine ⟨fun c hc ha => ?_, fun c hc ha => ?_⟩
  · rw [cellsOf_push] at hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · have := (h.fresh₁.slots a ha).1
      omega
    · exact nc₁ c hc' ha
  · rw [cellsOf_push] at hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · have := (h.fresh₂.slots a ha).1
      omega
    · exact nc₂ c hc' ha

/-- Premises for restricting `OneRun rs` to a subexpression `rs'`. This is proof-only evidence. -/
private structure SubRunOk (rs rs' : RunSpec) : Prop where
  /-- both specs share the same simulation run -/
  runEq : rs'.run = rs.run
  /-- subexpression lowering succeeds -/
  lowered :
    lowerExp rs'.low.scope rs'.exp rs'.low.dest rs'.low.before = .ok (rs'.low.code, rs'.low.after)
  /-- subexpression data fits in the run's stack block -/
  fits : rs'.low.after.dataMax ≤ rs'.run.dataBytes
  /-- subexpression work fits in the run's work budget -/
  workFits : rs'.low.after.work ≤ rs'.run.work
  /-- subexpression type-checks to `rs'.chk.ty` -/
  typed : Check.typeOf rs'.chk.ctx rs'.exp = .ok rs'.chk.ty
  /-- subexpression borrow-checks -/
  borrowed : ∃ x, Borrow.borrowExp rs'.chk.ctx rs'.chk.loans rs'.chk.liveAfter rs'.exp = .ok x
  /-- subexpression lowering scope agrees with its typing context -/
  agrees : Agrees rs'.low.scope rs'.chk.ctx
  /-- subexpression call, extern, and syscall sites are contained in `rs.exp` -/
  sites : SitesWithin rs'.exp rs.exp
  /-- Core and Flat invariant holds before the subexpression -/
  inv : Inv rs'.run rs'.low.scope rs'.low.before rs'.st rs'.fst
  /-- destination is valid for the subexpression's result type -/
  dest :
    ∀ t, rs'.chk.ty = some t → DestOk rs'.run rs'.low.scope rs'.low.before rs'.fst t rs'.low.dest
  /-- subexpression evaluates to `rs'.out` -/
  eval : rs'.exp.eval rs'.run.core rs'.st = some rs'.out
  /-- every visit during `rs'.exp` also occurs during `rs.exp` -/
  visits :
    ∀ v ∈ Borrow.NoAlias.visits rs'.run.core rs'.exp rs'.st,
      v ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st

/-- A `OneRun` restricts to any subexpression satisfying `SubRunOk`. -/
private theorem OneRun.sub {rs rs' : RunSpec} (r : OneRun rs) (h : SubRunOk rs rs') :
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
private theorem destOk_none {run : Run .w64} {scope : Lower.Scope} {a : Alloc} {fst : Flat.State 64}
    {t : Ty} : DestOk run scope a fst t .none :=
  ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩

/-- Intermediate and final Flat states produced by `twoAtom_pub_reaches`. This is data. -/
private structure TwoAtomStates where
  /-- first run's state after the first atom -/
  m₁₁ : Flat.State 64
  /-- second run's state after the first atom -/
  m₂₁ : Flat.State 64
  /-- first run's state after both atoms -/
  m₁₂ : Flat.State 64
  /-- second run's state after both atoms -/
  m₂₂ : Flat.State 64

/-- Combined public slot set for a destination and two lowered scalar operands. -/
private abbrev twoAtomPub (dest : Dest) (a b : Flat.Operand) : SlotSet :=
  ((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)

/-- Paired result of lowering two public scalar atoms sequentially. This is proof-only evidence
returned by `twoAtom_pub_reaches`. -/
private structure TwoAtomOut (pr : PairRuns) (before a₂ : Alloc) (dest : Dest) (c1 c2 : Flat.Stmt)
    (a b : Flat.Operand) (fst₁ fst₂ : Flat.State 64) (s : TwoAtomStates) : Prop where
  /-- first run executes `c1` to `s.m₁₁` -/
  r₁₁ : Reaches pr.lctx₁.ctx c1 fst₁ s.m₁₁
  /-- second run executes `c1` to `s.m₂₁` -/
  r₂₁ : Reaches pr.lctx₂.ctx c1 fst₂ s.m₂₁
  /-- `c1` produces equal leakage traces -/
  sl₁ : SameLeak pr.lctx₁ pr.lctx₂ c1 fst₁ fst₂
  /-- first run executes `c2` from `s.m₁₁` to `s.m₁₂` -/
  r₁₂ : Reaches pr.lctx₁.ctx c2 s.m₁₁ s.m₁₂
  /-- second run executes `c2` from `s.m₂₁` to `s.m₂₂` -/
  r₂₂ : Reaches pr.lctx₂.ctx c2 s.m₂₁ s.m₂₂
  /-- `c2` produces equal leakage traces -/
  sl₂ : SameLeak pr.lctx₁ pr.lctx₂ c2 s.m₁₁ s.m₂₁
  /-- first run writes only fresh slots above `before` -/
  of₁ : OnlyFresh before fst₁ s.m₁₂
  /-- second run writes only fresh slots above `before` -/
  of₂ : OnlyFresh before fst₂ s.m₂₂
  /-- destination and both operand slots are bounded by `a₂.nextSlot` -/
  bounded : (twoAtomPub dest a b).Bounded a₂.nextSlot
  /-- destination and both operands agree in `s.m₁₂` and `s.m₂₂` -/
  agree : FrameAgree (twoAtomPub dest a b) s.m₁₂ s.m₂₂
  /-- operand `a` reads only from the combined public slot set -/
  readsA : Operand.readsIn (twoAtomPub dest a b) a
  /-- operand `b` reads only from the combined public slot set -/
  readsB : Operand.readsIn (twoAtomPub dest a b) b

/-- Data and proof premises for lowering two public scalar atoms sequentially. This is data and
proof. -/
private structure TwoAtomIn (cs : CtState) where
  /-- allocator state after the first atom -/
  a₁ : Alloc
  /-- allocator state after both atoms -/
  a₂ : Alloc
  /-- destination preserved across both atoms -/
  dest : Dest
  /-- first Core atom -/
  lhs : Atom
  /-- second Core atom -/
  rhs : Atom
  /-- lowered code for the first atom -/
  c1 : Flat.Stmt
  /-- lowered code for the second atom -/
  c2 : Flat.Stmt
  /-- lowered operand for the first atom -/
  a : Flat.Operand
  /-- lowered operand for the second atom -/
  b : Flat.Operand
  /-- shared scalar type -/
  ty : Core.Scalar
  /-- label tree of the first atom -/
  ll : LabelTree
  /-- label tree of the second atom -/
  lr : LabelTree
  /-- evaluated scalar value of the first atom -/
  v₁ : Nat
  /-- evaluated scalar value of the second atom -/
  v₂ : Nat
  /-- destination agrees before lowering both atoms -/
  destAgree : DestAgree cs.alloc dest cs.fst₁ cs.fst₂
  /-- lowering the first atom succeeds -/
  low₁ : Lower.atomOperand cs.scope lhs cs.alloc = .ok ((c1, a), a₁)
  /-- lowering the second atom succeeds -/
  low₂ : Lower.atomOperand cs.scope rhs a₁ = .ok ((c2, b), a₂)
  /-- first atom label check succeeds -/
  lab₁ : atomLabel cs.cells lhs = .ok ll
  /-- second atom label check succeeds -/
  lab₂ : atomLabel cs.cells rhs = .ok lr
  /-- first atom is public -/
  pub₁ : ll.isSecret = false
  /-- second atom is public -/
  pub₂ : lr.isSecret = false
  /-- first atom evaluates to `v₁` -/
  eval₁ : lhs.evalScalar .w64 cs.st₁.cells ty = some v₁
  /-- second atom evaluates to `v₂` -/
  eval₂ : rhs.evalScalar .w64 cs.st₁.cells ty = some v₂

/-- Lowering two public scalar atoms sequentially yields reaching, leakage, and agreement evidence
in `TwoAtomOut`. -/
private theorem twoAtom_pub_reaches {cs : CtState} (ct : CtInv cs) (req : TwoAtomIn cs) :
    ∃ s : TwoAtomStates,
      TwoAtomOut cs.pr cs.alloc req.a₂ req.dest req.c1 req.c2 req.a req.b cs.fst₁ cs.fst₂ s := by
  have hg₁ := grows_atomOperand' req.low₁
  have hg₂ := grows_atomOperand' req.low₂
  let r₁ : AtomPubReq := ⟨req.lhs, req.c1, req.a, req.a₁, req.ll, req.ty, req.v₁⟩
  obtain ⟨m₁₁, m₂₁, out₁⟩ :=
    atomOperand_pub_eq (req := r₁) ct ⟨req.low₁, req.lab₁, req.pub₁, Atom.evalScalar_eval req.eval₁⟩
  have ct₁ := ct.ofFresh hg₁ out₁.fresh₁ out₁.fresh₂
  let r₂ : AtomPubReq := ⟨req.rhs, req.c2, req.b, req.a₂, req.lr, req.ty, req.v₂⟩
  obtain ⟨m₁₂, m₂₂, out₂⟩ :=
    atomOperand_pub_eq (req := r₂) ct₁
      ⟨req.low₂, req.lab₂, req.pub₂, Atom.evalScalar_eval req.eval₂⟩
  have ha_lt : ∀ k, req.a = .slot k → k < req.a₁.nextSlot := fun k hk => by
    have hlow := req.low₁
    rw [hk] at hlow
    exact
      atomOperand_below (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁
        ⟨req.lhs, req.c1, k, req.a₁⟩ hlow
  have hd₂ :=
    (req.destAgree.of_onlyFresh hg₁ out₁.fresh₁ out₁.fresh₂).of_onlyFresh hg₂ out₂.fresh₁
      out₂.fresh₂
  have hda := out₂.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans out₂.fresh₂.dataAddr.symm)
  refine
    ⟨⟨m₁₁, m₂₁, m₁₂, m₂₂⟩, out₁.reach₁, out₁.reach₂, out₁.sameLeak, out₂.reach₁, out₂.reach₂,
      out₂.sameLeak, out₁.fresh₁.trans (out₂.fresh₁.mono hg₁.slots),
      out₁.fresh₂.trans (out₂.fresh₂.mono hg₁.slots), ?_, ?_, by cases req.a <;> simp, by
      cases req.b <;> simp⟩
  · intro k hk
    rcases hk with (h' | h') | h'
    · exact hd₂.bounded k h'
    · cases ha : req.a <;> simp [ha] at h'
      subst h'
      exact Nat.lt_of_lt_of_le (ha_lt _ ha) hg₂.slots
    · cases hb : req.b <;> simp [hb] at h'
      subst h'
      have hlow := req.low₂
      rw [hb] at hlow
      exact
        atomOperand_below (c := ⟨cs.pr.run₁, cs.scope, req.a₁, cs.st₁, m₁₁⟩) ct₁.inv₁
          ⟨req.rhs, req.c2, k, req.a₂⟩ hlow
  · refine
      ((hd₂.frameAgree hda).or (FrameAgree.ofOp hda ?_)).or
        (FrameAgree.ofOp hda (out₂.word₁.trans out₂.word₂.symm))
    cases ha : req.a with
    | imm _ => rfl
    | slot
      s =>
      simp only [Flat.Operand.eval, out₂.fresh₁.slots s (ha_lt s ha),
        out₂.fresh₂.slots s (ha_lt s ha)]
      have hw := out₁.word₁.trans out₁.word₂.symm
      dsimp only [r₁, CtState.withFresh] at hw ⊢
      simpa [ha, Flat.Operand.eval] using hw

/-- Proof-only premises for `resolve_pub_frame`. -/
private structure ResolveFrameIn (cs : CtState) (dest : Dest) (pq : PlaceQuery)
    (m₁ m₂ : Flat.State 64) : Prop where
  /-- destination agrees before resolving `pq` -/
  destAgree : DestAgree cs.alloc dest cs.fst₁ cs.fst₂
  /-- allocator grows across `resolvePlace` -/
  grows : Alloc.Grows cs.alloc pq.mid
  /-- paired place-resolution outcome -/
  pok : PlaceOk cs.tick pq m₁ m₂

/-- `DestAgree` and a resolved place's base slot combine into a bounded `FrameAgree`. -/
private theorem resolve_pub_frame {cs : CtState} {pq : PlaceQuery} {dest m₁ m₂} (ct : CtInv cs)
    (h : ResolveFrameIn cs dest pq m₁ m₂) :
    let pub := (SlotSet.ofDest dest).or (.ofLoc pq.res.loc)
    pub.Bounded pq.mid.nextSlot ∧ FrameAgree pub m₁ m₂ := by
  have hd₁ :=
    DestAgree.of_onlyFresh (fst₁ := { cs.fst₁ with cost := cs.fst₁.cost + 1 }) (fst₂ :=
      { cs.fst₂ with cost := cs.fst₂.cost + 1 }) h.destAgree h.grows h.pok.found₁.fresh
      h.pok.found₂.fresh
  have hda :=
    h.pok.found₁.fresh.dataAddr.trans (ct.dataAddrEq.trans h.pok.found₂.fresh.dataAddr.symm)
  refine
    ⟨fun k hk => hk.elim (hd₁.bounded k) fun hk' => ?_,
      (hd₁.frameAgree hda).or ⟨hda, fun k hk => ?_⟩⟩
  · cases hloc : pq.res.loc <;> simp [hloc] at hk'
    subst hk'
    exact (h.pok.found₁.below _ (by simp [hloc, locSlots])).1
  · cases hloc : pq.res.loc <;> simp [hloc] at hk
    subst hk
    exact h.pok.memEq _ _ hloc

/-- Data and proof premises for stop propagation from a `LabelSound.Agree` signal relation. This
is data and proof. -/
private structure StopLockIn (pr : PairRuns) (scope : Lower.Scope) (cells : List LabelCheck.Cell)
    (out₁ out₂ : Core.Outcome) where
  /-- allocator state before `c₁` -/
  alloc : Alloc
  /-- checked type of the first statement -/
  ty : Option Ty
  /-- destination of the first statement -/
  dest : Dest
  /-- first statement in the sequence -/
  c₁ : Flat.Stmt
  /-- second statement in the sequence -/
  c₂ : Flat.Stmt
  /-- first Core state after `c₁` -/
  st₁' : Core.State
  /-- second Core state after `c₁` -/
  st₂' : Core.State
  /-- first initial Flat state -/
  fst₁ : Flat.State 64
  /-- second initial Flat state -/
  fst₂ : Flat.State 64
  /-- first Core exit signal -/
  sig₁ : Signal
  /-- second Core exit signal -/
  sig₂ : Signal
  /-- fuel for the first Flat execution of `c₁` -/
  f₁ : Nat
  /-- fuel for the second Flat execution of `c₁` -/
  f₂ : Nat
  /-- first run's Flat context matches `pr.lctx₁.ctx` -/
  ctx₁ : pr.run₁.flat = pr.lctx₁.ctx
  /-- second run's Flat context matches `pr.lctx₂.ctx` -/
  ctx₂ : pr.run₂.flat = pr.lctx₂.ctx
  /-- exit signals agree under some label scope and tree -/
  agree : ∃ lscope tr, LabelSound.Agree lscope tr sig₁ sig₂
  /-- first signal is not `.normal` -/
  nonNorm₁ : ∀ v, sig₁ ≠ .normal v
  /-- first Core outcome state equals `st₁'` -/
  st₁Eq : out₁.state = st₁'
  /-- second Core outcome state equals `st₂'` -/
  st₂Eq : out₂.state = st₂'
  /-- first run finishes `c₁` with `sig₁` -/
  fin₁ : Finish pr.run₁ scope alloc ty dest fst₁ ⟨sig₁, st₁'⟩ (Flat.exec pr.run₁.flat f₁ c₁ fst₁)
  /-- second run finishes `c₁` with `sig₂` -/
  fin₂ : Finish pr.run₂ scope alloc ty dest fst₂ ⟨sig₂, st₂'⟩ (Flat.exec pr.run₂.flat f₂ c₁ fst₂)
  /-- reference cells agree after `c₁` -/
  refAgree : RefAgree cells st₁' st₂'
  /-- prefix `c₁` has equal Flat leakage traces -/
  sameLeak : SameLeak pr.lctx₁ pr.lctx₂ c₁ fst₁ fst₂

/-- An early exit from the first subexpression of a sequence propagates `RefAgree` and
`SameLeak`. -/
private theorem stop_sameLeak_of_lock {pr : PairRuns} {scope : Lower.Scope}
    {cells : List LabelCheck.Cell} {out₁ out₂ : Core.Outcome}
    (h : StopLockIn pr scope cells out₁ out₂) :
    RefAgree cells out₁.state out₂.state ∧
      SameLeak pr.lctx₁ pr.lctx₂ (.seq h.c₁ h.c₂) h.fst₁ h.fst₂ := by
  obtain ⟨_, _, hag⟩ := h.agree
  have hnn₂ : ∀ v, h.sig₂ ≠ .normal v := fun _ heq => by
    rw [heq] at hag
    cases hs : h.sig₁ with
    | normal _ => exact h.nonNorm₁ _ hs
    | brk
    | cont
    | ret _ => simp [hs, LabelSound.Agree] at hag
  have shp :
    ∀ {run : Run .w64} {fst : Flat.State 64} {sig : Signal} {st' : Core.State}
      {fo : Flat.Outcome 64},
      Finish run scope h.alloc h.ty h.dest fst ⟨sig, st'⟩ fo →
        (∀ v, sig ≠ .normal v) → IsSeqStop fo := by
    intro _ _ sig _ fo fin hnn
    cases fo with
    | normal _ =>
      cases sig <;> simp [Finish] at fin
      exact absurd rfl (hnn _)
    | branch _ _ => exact .inl ⟨_, _, rfl⟩
    | ret _ _ => exact .inr ⟨_, _, rfl⟩
    | _ => simp [Finish] at fin
  have is₁ : IsSeqStop (Flat.exec pr.lctx₁.ctx h.f₁ h.c₁ h.fst₁) := by
    rw [← h.ctx₁]
    exact shp h.fin₁ h.nonNorm₁
  have is₂ : IsSeqStop (Flat.exec pr.lctx₂.ctx h.f₂ h.c₁ h.fst₂) := by
    rw [← h.ctx₂]
    exact shp h.fin₂ hnn₂
  exact
    ⟨by simpa [h.st₁Eq, h.st₂Eq] using h.refAgree,
      SameLeak.seq_stop ⟨⟨h.f₁, ⟨is₁⟩⟩, ⟨h.f₂, ⟨is₂⟩⟩⟩ h.sameLeak⟩

/-- Data and proof premises for invoking an induction hypothesis on a branch subexpression after
fresh-slot setup. This is data and proof. -/
private structure BranchIn {pe e} (g : ExpCtx pe e) where
  /-- constant-time check output for the branch -/
  oS : LabelCheck.Out
  /-- selected branch subexpression -/
  sub : Exp
  /-- allocator state before lowering `sub` -/
  a₀ : Alloc
  /-- allocator state after lowering `sub` -/
  a₁ : Alloc
  /-- lowered code for `sub` -/
  sc : Flat.Stmt
  /-- checked type of `sub` -/
  tyS : Option Ty
  /-- first Flat state before `sub` -/
  m₁ : Flat.State 64
  /-- second Flat state before `sub` -/
  m₂ : Flat.State 64
  /-- first Core outcome of `sub` -/
  outS₁ : Core.Outcome
  /-- second Core outcome of `sub` -/
  outS₂ : Core.Outcome
  /-- allocator grows from `g.low.before` to `a₀` -/
  gA : Alloc.Grows g.low.before a₀
  /-- allocator grows from `a₁` to `g.low.after` -/
  gB : Alloc.Grows a₁ g.low.after
  /-- first setup modifies only fresh slots above `g.low.before` -/
  of₁ : OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } m₁
  /-- second setup modifies only fresh slots above `g.low.before` -/
  of₂ : OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } m₂
  /-- induction hypothesis for `sub` -/
  ih : SameLeakHyp pe sub
  /-- lowering `sub` succeeds -/
  hlowS : lowerExp g.low.scope sub g.low.dest a₀ = .ok (sc, a₁)
  /-- typing `sub` succeeds -/
  htyS : Check.typeOf g.chk.ctx sub = .ok tyS
  /-- branch type agrees with the enclosing expression's type -/
  hsame : ∀ t, tyS = some t → g.chk.ty = some t
  /-- borrow-checking `sub` succeeds -/
  hborS : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter sub = .ok x
  /-- call, extern, and syscall sites of `sub` lie within `e` -/
  swS : SitesWithin sub e
  /-- first Core evaluation of `sub` -/
  e1 : sub.eval pe.run₁.core g.st₁.tick = some outS₁
  /-- second Core evaluation of `sub` -/
  e2 : sub.eval pe.run₂.core g.st₂.tick = some outS₂
  /-- visits of `sub` in the first run are visits of `e` -/
  hv1 :
    ∀ v ∈ Borrow.NoAlias.visits pe.run₁.core sub g.st₁.tick,
      v ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁
  /-- visits of `sub` in the second run are visits of `e` -/
  hv2 :
    ∀ v ∈ Borrow.NoAlias.visits pe.run₂.core sub g.st₂.tick,
      v ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂
  /-- constant-time label check succeeds for `sub` -/
  hoS : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oS
  /-- constant-time lowering check succeeds for `sub` -/
  hlS : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true

/-- An induction hypothesis applies to any branch subexpression after fresh-slot setup. -/
private theorem runBranch {pe e} {g : ExpCtx pe e} (hg : g.Ok) (b : BranchIn g) :
    RefAgree g.cells b.outS₁.state b.outS₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ b.sc b.m₁ b.m₂ := by
  have ctS := hg.ct.tick.ofFresh b.gA b.of₁ b.of₂
  let gS : ExpCtx pe b.sub :=
    ⟨g.retTree, g.cells, b.oS, ⟨g.low.scope, g.low.dest, b.a₀, b.a₁, b.sc⟩,
      ⟨g.chk.ctx, b.tyS, g.chk.loans, g.chk.liveAfter⟩, g.st₁.tick, g.st₂.tick, b.m₁, b.m₂, b.outS₁,
      b.outS₂⟩
  exact
    b.ih gS
      ⟨ctS, hg.rctx.sub fun s sg m => b.swS.1 (s, sg) m,
        hg.r₁.sub
          ⟨rfl, b.hlowS, Nat.le_trans b.gB.size hg.r₁.before.fits,
            Nat.le_trans b.gB.work hg.r₁.before.workFits, b.htyS, b.hborS, hg.r₁.before.agrees,
            b.swS, ctS.inv₁, fun t ht =>
            ((hg.r₁.before.dest t (b.hsame t ht)).keep (Keeps.tick.then b.of₁.keeps) b.gA).1, b.e1,
            b.hv1⟩,
        hg.r₂.sub
          ⟨rfl, b.hlowS, Nat.le_trans b.gB.size hg.r₂.before.fits,
            Nat.le_trans b.gB.work hg.r₂.before.workFits, b.htyS, b.hborS, hg.r₂.before.agrees,
            b.swS, ctS.inv₂, fun t ht =>
            ((hg.r₂.before.dest t (b.hsame t ht)).keep (Keeps.tick.then b.of₂.keeps) b.gA).1, b.e2,
            b.hv2⟩,
        b.hoS, b.hlS,
        DestAgree.of_onlyFresh (fst₁ := { g.fst₁ with cost := g.fst₁.cost + 1 }) (fst₂ :=
          { g.fst₂ with cost := g.fst₂.cost + 1 }) hg.hd b.gA b.of₁ b.of₂,
        hg.hnc⟩

/-- Data and proof premises for building a `OneRun` under one newly pushed variable. This is data
and proof. -/
private structure PushVarIn (rs : RunSpec) where
  /-- body expression evaluated under the new variable -/
  body : Exp
  /-- newly pushed variable descriptor -/
  nv : Var
  /-- allocator state after binding `nv` -/
  aBind : Alloc
  /-- allocator state after lowering `body` -/
  aBody : Alloc
  /-- lowered code for `body` -/
  bodyCode : Flat.Stmt
  /-- checked type of `body` -/
  tyBody : Option Ty
  /-- typing binder kind of `nv` -/
  binder : Check.Binder
  /-- active borrow loans inside `body` -/
  loans : List Borrow.Loan
  /-- Core state before pushing `val` -/
  st' : Core.State
  /-- Flat state before running `body` -/
  fstB : Flat.State 64
  /-- Core value bound to `nv` -/
  val : Val
  /-- Core outcome of `body` -/
  outBody : Core.Outcome
  /-- new variable occupies a fresh home above `rs.low.before` -/
  fh : FreshHome rs.run rs.low.before aBind nv
  /-- setup preserves outer live slots and bytes -/
  keeps : Keeps rs.run rs.low.scope rs.low.before none .none rs.fst fstB
  /-- pushed-scope invariant holds before `body` -/
  invPush : Inv rs.run (rs.low.scope.push nv) aBind (st'.push val) fstB
  /-- pushed scope agrees with the pushed typing context -/
  agreesP : Agrees (rs.low.scope.push nv) (rs.chk.ctx.push nv.ty binder)
  /-- body data fits in the run's stack block -/
  fitsAll : aBody.dataMax ≤ rs.run.dataBytes
  /-- body work fits in the run's work budget -/
  workAll : aBody.work ≤ rs.run.work
  /-- lowering `body` succeeds -/
  bodyOk : lowerExp (rs.low.scope.push nv) body rs.low.dest aBind = .ok (bodyCode, aBody)
  /-- typing `body` succeeds -/
  typedBody : Check.typeOf (rs.chk.ctx.push nv.ty binder) body = .ok tyBody
  /-- body type matches the enclosing expression's type -/
  same : ∀ t, tyBody = some t → rs.chk.ty = some t
  /-- borrow-checking `body` succeeds -/
  borrowBody :
    ∃ x, Borrow.borrowExp (rs.chk.ctx.push nv.ty binder) loans rs.chk.liveAfter body = .ok x
  /-- call, extern, and syscall sites of `body` lie within `rs.exp` -/
  swBody : SitesWithin body rs.exp
  /-- Core evaluation of `body` produces `outBody` -/
  evBody : body.eval rs.run.core (st'.push val) = some outBody
  /-- visits during `body` are visits during `rs.exp` -/
  hvB :
    ∀ x ∈ Borrow.NoAlias.visits rs.run.core body (st'.push val),
      x ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st

/-- Subexpression `RunSpec` constructed by `PushVarIn`. -/
private abbrev PushVarIn.bodySpec {rs : RunSpec} (req : PushVarIn rs) : RunSpec :=
  ⟨rs.run, ⟨rs.low.scope.push req.nv, rs.low.dest, req.aBind, req.aBody, req.bodyCode⟩,
    ⟨rs.chk.ctx.push req.nv.ty req.binder, req.tyBody, req.loans, rs.chk.liveAfter⟩, req.body,
    req.st'.push req.val, req.fstB, req.outBody⟩

/-- A `OneRun` lifts into a body expression evaluated under one newly pushed variable. -/
private theorem pushVar_oneRun {rs : RunSpec} (r : OneRun rs) (req : PushVarIn rs) :
    OneRun req.bodySpec :=
  r.sub
    ⟨rfl, req.bodyOk, req.fitsAll, req.workAll, req.typedBody, req.borrowBody, req.agreesP,
      req.swBody, req.invPush, fun t ht =>
      ((((r.before.dest t (req.same t ht)).keep req.keeps (Alloc.Grows.refl _)).1.push req.fh).keep
          ((OnlyFresh.refl _ _).keeps (ty := none)) req.fh.grows).1,
      req.evBody, req.hvB⟩

/-! ## Pure `SafeFlat` leaf cases -/

/-- Lowered code of `.atom a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_atom_code {cs : CtState} {low : Lowered} {a : Atom} (ct : CtInv cs)
    (hlow : lowerExp cs.scope (.atom a) low.dest cs.alloc = .ok (low.code, low.after))
    (hd : DestAgree cs.alloc low.dest cs.fst₁ cs.fst₂) :
    SafeFlat (ctPub cs.scope low.dest) low.code
      ((ctPub cs.scope low.dest).clear (destWrites low.dest)) := by
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨resS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_atom] using hlow)
  rcases resS with ⟨c₁, src, ty⟩
  obtain ⟨c₂, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  have hso :=
    safe_atomSrc_step (s := ⟨⟨ctPub cs.scope low.dest, cs.alloc, a₁⟩, cs.scope⟩)
      (ctPub_bounded ct.inv₁.allocated hd) hsrc.1
  have hcp64 : Lower.copy .w64 ty src low.dest a₁ = .ok (c₂, a₂) := by
    rw [← hsw]
    exact hcp.1
  rw [← hcode]
  exact
    (SafeFlatBr.seq .tick
          (.seq hso.safe
            (safe_copy (s := ⟨srcPost (ctPub cs.scope low.dest) src, a₁, a₂⟩) (req :=
              ⟨ty, src, low.dest⟩)
              ⟨hso.bounded, fun _ _ hs => by
                subst hs
                simp, fun _ _ hdp =>
                hso.le _
                  (by
                    dsimp only at hdp
                    simp [hdp]),
                fun _ _ g hs hdg => by
                subst hs
                dsimp only at hdg
                have ha := hso.memSlot _ _ rfl
                have hg := hd.2 g hdg
                dsimp only at ha
                omega⟩
              hcp64))).weaken_post
      fun k ⟨hk, hne⟩ => ⟨hso.le k hk, hne⟩

/-- Data and proof premises for `safe_un_toDest`. This is data and proof. -/
private structure SafeUnStep (s : SafeScopeIn) (dest : Dest) (outTy : Core.Scalar)
    (code : Flat.Stmt) where
  /-- lowered operand setup statement -/
  c : Flat.Stmt
  /-- per-slot unary operation emitter -/
  make : Nat → Flat.Stmt
  /-- intermediate allocator after operand setup -/
  mid : Alloc
  /-- per-slot unary operation is `SafeFlat` -/
  makeSafe : ∀ t, SafeFlat s.pub (make t) (s.pub.set t False)
  /-- operand setup preserves `s.pub` -/
  cSafe : SafeFlat s.pub c s.pub
  /-- operand setup does not decrease `nextSlot` -/
  slotsLe : s.alloc.nextSlot ≤ mid.nextSlot
  /-- destination emission produces `code` -/
  tailOk :
    (do
          return seqs [.tick 1, c, ← toDest s.scope.width (.scalar outTy) dest make] : M Flat.Stmt)
        mid =
      .ok (code, s.after)

/-- Helper combining `atomOperand` safety with `toDest` safety for `safe_un_code`. -/
private theorem safe_un_toDest {s : SafeScopeIn} {dest outTy code} (hs : s.Ok)
    (hpub : s.pub = ctPub s.scope dest) (u : SafeUnStep s dest outTy code) :
    SafeFlat s.pub code (s.pub.clear (destWrites dest)) := by
  obtain ⟨td, a₂, htd⟩ := mBind_ok u.tailOk
  obtain ⟨hcd, _⟩ := M.pure_ok.1 htd.2
  have htd64 : Lower.toDest .w64 (.scalar outTy) dest u.make u.mid = .ok (td, a₂) := by
    rw [← hs.width]
    exact htd.1
  rw [← hcd]
  exact
    .seq .tick
      (.seq u.cSafe
        (safe_toDest (s := ⟨s.pub, u.mid, a₂⟩) (req := ⟨.scalar outTy, dest, u.make⟩)
          ⟨SlotSet.bounded_mono hs.bounded u.slotsLe, fun _ _ hd => by
            dsimp only at hd
            simp [hpub, hd], u.makeSafe⟩
          htd64))

/-- Lowered code of `.un op ty a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_un_code {s : SafeScopeIn} {dest code op ty atom} (hs : s.Ok)
    (hpub : s.pub = ctPub s.scope dest)
    (hlow : lowerExp s.scope (.un op ty atom) dest s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites dest)) := by
  have hsw := hs.width
  have hnw : ∀ sc : Core.Scalar, ¬(s.scope.width.bytes < sc.bytes s.scope.width) := fun sc => by
    rw [hsw]
    cases sc <;> decide
  obtain ⟨res, mid, hop⟩ :=
    mBind_ok (by simpa only [lowerExp_un, lowerUn, hnw ty, ↓reduceIte] using hlow)
  rcases res with ⟨c, opA⟩
  have htail := hop.2
  simp only [hnw, ↓reduceIte] at htail
  have hcsf := safe_atomOperand (s := ⟨⟨s.pub, s.alloc, mid⟩, s.scope⟩) ⟨hs.width, hs.bounded⟩ hop.1
  have hle := (grows_atomOperand' hop.1).slots
  have hrun :
    ∀ {outTy : Core.Scalar} {make : Nat → Flat.Stmt},
      (∀ t, SafeFlat s.pub (make t) (s.pub.set t False)) →
        (do
              return seqs [.tick 1, c, ← toDest s.scope.width (.scalar outTy) dest make] :
              M Flat.Stmt)
            mid =
          .ok (code, s.after) →
        SafeFlat s.pub code (s.pub.clear (destWrites dest)) :=
    fun hmake hl => safe_un_toDest hs hpub ⟨c, _, mid, hmake, hcsf, hle, hl⟩
  have hmov : ∀ t, SafeFlat s.pub (.mov t opA) (s.pub.set t False) := fun t =>
    SafeFlatBr.mov.weaken_post fun k hk => by
      by_cases h : k = t <;> simp [h] at hk ⊢
      exact hk
  cases op with
  | not => cases ty <;> exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8W => exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8
  | conv _ => exact hrun hmov htail
  | convW target =>
    exact
      hrun
        (fun t => by
          rw [hsw]
          exact
            (safe_convWNarrow target t opA).weaken_post fun k hk => by
              by_cases h : k = t <;> simp [h] at hk ⊢
              exact hk)
        htail
  | toU64
  | toUsize =>
    cases ty <;>
      first
      | exact hrun hmov htail
      |
        exact
          hrun
            (fun _ => by
              simp only [hsw, show Width.w64.bits = 64 from rfl, ↓reduceIte]
              exact SafeFlatBr.bin_nvl rfl)
            htail

/-- Lowered code of `.len p` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_len_code {s : SafeScopeIn} {dest code p} (hs : s.Ok)
    (hpub : s.pub = ctPub s.scope dest)
    (hlow : lowerExp s.scope (.len p) dest s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites dest)) := by
  have hsw := hs.width
  have hb := hs.bounded
  rw [hpub] at hb ⊢
  let pub := ctPub s.scope dest
  have hdest : DestPub pub dest := fun _ _ h => by simp [pub, h]
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_len, lowerLen] using hlow)
  rcases r with ⟨_, rloc, rty⟩
  have hg := grows_resolvePlace' hres.1
  have htail := hres.2
  dsimp only at htail
  have hcopy :
    ∀ {src : Src} {a' : Alloc},
      (do
              return seqs [.tick 1, ← copy s.scope.width (.scalar .usize) src dest] : M Flat.Stmt)
            a' =
          .ok (code, s.after) →
        s.alloc.nextSlot ≤ a'.nextSlot →
        (∀ a o, src ≠ .mem a o) → SafeFlat pub code (pub.clear (destWrites dest)) := by
    intro src a' h hle hnm
    obtain ⟨cp, a₂, hcp⟩ := mBind_ok h
    obtain ⟨hcd, _⟩ := M.pure_ok.1 hcp.2
    have hcp64 : Lower.copy .w64 (.scalar .usize) src dest a' = .ok (cp, a₂) := by
      rw [← hsw]
      exact hcp.1
    rw [← hcd]
    exact
      .seq .tick
        (safe_copy (s := ⟨pub, a', a₂⟩) (req := ⟨.scalar .usize, src, dest⟩)
          ⟨SlotSet.bounded_mono hb hle, fun a o hs => absurd hs (hnm a o), hdest, fun a o _ hs _ =>
            absurd hs (hnm a o)⟩
          hcp64)
  cases rty with
  | slice _ _ =>
    cases rloc with
    | pair _ => exact hcopy htail hg.slots (by rintro _ _ ⟨⟩)
    | _ => exact (M.refuse_ok.1 htail).elim
  | arr _ n =>
    by_cases hbig : 2 ^ s.scope.width.bits ≤ n
    · simp only [hbig, ↓reduceIte] at htail
      exact (mRefuse_bind_ok htail).elim
    · exact hcopy (by simpa only [hbig, ↓reduceIte] using htail) hg.slots (by rintro _ _ ⟨⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

/-- All pure `SafeFlat` leaf expressions preserve `RefAgree` and `SameLeak`. -/
private theorem safeFlat_leaf_sameLeak {pe : PairEnv} {e : Exp}
    (hcase :
      e = .brk ∨
        e = .cont ∨
        (∃ a, e = .atom a) ∨ (∃ a, e = .ret a) ∨ (∃ op ty a, e = .un op ty a) ∨ (∃ p, e = .len p)) :
    SameLeakHyp pe e := fun g hg => by
  refine
    ⟨by
      rcases hcase with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
        exact
          leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1
            (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  let pub := ctPub g.low.scope g.low.dest
  have hsw := hg.ct.inv₁.scopeWidth
  have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
  have hlow := hg.r₁.before.lowered
  have hle : LeafExec g.ctState g.low.dest g.low.code :=
    ⟨hg.ct, hg.hd, hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩
  rcases hcase with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨op, ty, a, rfl⟩ | ⟨p, rfl⟩
  · simp only [lowerExp_brk] at hlow
    split at hlow
    · obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
      have hsf : SafeFlat pub g.low.code pub := by
        rw [← hcode]
        exact .seq .tick (.br fun _ => False.elim)
      exact sameLeak_of_safeFlat hle hsf
    · exact (M.refuse_ok.1 hlow).elim
  · simp only [lowerExp_cont] at hlow
    split at hlow
    · obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
      have hsf : SafeFlat pub g.low.code pub := by
        rw [← hcode]
        exact .seq .tick (.br fun _ => False.elim)
      exact sameLeak_of_safeFlat hle hsf
    · exact (M.refuse_ok.1 hlow).elim
  · exact sameLeak_of_safeFlat hle (safe_atom_code hg.ct hlow hg.hd)
  · obtain ⟨resS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_ret] using hlow)
    rcases resS with ⟨_, src, _⟩
    obtain ⟨rc, a₂, hret⟩ := mBind_ok hsrc.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hret.2
    have hso := safe_atomSrc_step (s := ⟨⟨pub, g.low.before, a₁⟩, g.low.scope⟩) hb hsrc.1
    have hsf : SafeFlat pub g.low.code pub := by
      rw [← hcode]
      exact
        .seq .tick
          (.seq hso.safe
            (safe_emitReturn (s := ⟨⟨srcPost pub src, a₁, a₂⟩, g.low.scope⟩) (post := pub)
              ⟨⟨hsw, hso.bounded⟩, fun _ hr => by
                dsimp only at hr
                exact hso.le _ (by simp [pub, hr]), fun _ _ hs => by
                dsimp only at hs
                subst hs
                simp⟩
              hret.1))
    exact sameLeak_of_safeFlat hle hsf
  · exact
      sameLeak_of_safeFlat hle
        (safe_un_code (s := ⟨⟨pub, g.low.before, g.low.after⟩, g.low.scope⟩) ⟨hsw, hb⟩ rfl hlow)
  · exact
      sameLeak_of_safeFlat hle
        (safe_len_code (s := ⟨⟨pub, g.low.before, g.low.after⟩, g.low.scope⟩) ⟨hsw, hb⟩ rfl hlow)

/-- One field write inside `.mk` preserves `s.pub` and grows `nextSlot`. -/
private theorem safe_mk_field {s : SafeScopeIn} {pty addr off arg code} (hs : s.Ok)
    (ha : s.pub addr)
    (hw :
      (do
            let (c, src, _) ← atomSrc s.scope arg
            return Flat.Stmt.seq c (← copy s.scope.width pty src (.mem addr off)))
          s.alloc =
        .ok (code, s.after)) :
    SafeFlat s.pub code s.pub ∧ s.alloc.nextSlot ≤ s.after.nextSlot := by
  obtain ⟨resS, a₁, hsrc⟩ := mBind_ok hw
  rcases resS with ⟨_, src, _⟩
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨hcode, ha₂⟩ := M.pure_ok.1 hcp.2
  have hso := safe_atomSrc_step (s := ⟨⟨s.pub, s.alloc, a₁⟩, s.scope⟩) hs.bounded hsrc.1
  have hcp64 : Lower.copy .w64 pty src (.mem addr off) a₁ = .ok (cp, a₂) := by
    rw [← hs.width]
    exact hcp.1
  rw [← hcode, ← ha₂]
  refine
    ⟨(SafeFlatBr.seq hso.safe
            (safe_copy (s := ⟨srcPost s.pub src, a₁, a₂⟩) (req := ⟨pty, src, .mem addr off⟩)
              ⟨hso.bounded, fun _ _ h' => by
                subst h'
                simp, fun _ _ hdp => by
                cases hdp
                exact hso.le _ ha, by rintro _a _o _g _h ⟨⟩⟩
              hcp64)).weaken_post
        fun k hk => ⟨hso.le k hk, by simp [destWrites]⟩,
      ((grows_atomSrc' hsrc.1).trans (grows_copy' hcp64)).slots⟩

/-- Aggregate construction `.mk ty args` preserves `RefAgree` and `SameLeak`. -/
private theorem mk_sameLeak {pe : PairEnv} {ty : Ty} {args : List Atom} :
    SameLeakHyp pe (.mk ty args) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  let pub := ctPub g.low.scope g.low.dest
  have hsw := hg.ct.inv₁.scopeWidth
  have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
  have hlow := hg.r₁.before.lowered
  have hle : LeafExec g.ctState g.low.dest g.low.code :=
    ⟨hg.ct, hg.hd, hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩
  simp only [lowerExp_mk, lowerMk] at hlow
  cases hdest : g.low.dest with
  | none =>
    simp only [hdest] at hlow
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
    exact
      sameLeak_of_safeFlat hle
        (by
          rw [← hcode]
          exact .tick)
  | mem a o =>
    simp only [hdest] at hlow
    have ha_pub : pub a := by simp [pub, hdest]
    obtain ⟨ao, a₁, hmd⟩ := mBind_ok (by simpa only [memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    have ⟨parts, hrest⟩ :
      ∃ parts : List (Ty × Nat),
        (do
              let zero ← zeroBytes g.low.scope.width.bytes (ty.size g.low.scope.width) a o
              let writes ←
                (parts.zip args).mapM fun ((pty, poff), arg) => do
                    let (c, src, _) ← atomSrc g.low.scope arg
                    return Flat.Stmt.seq c (← copy g.low.scope.width pty src (.mem a (o + poff)))
              return seqs ([Flat.Stmt.tick 1, zero] ++ writes))
            g.low.before =
          .ok (g.low.code, g.low.after) :=
      by
      have hr := hmd.2
      cases ty <;> try exact (mRefuse_bind_ok hr).elim
      all_goals
        have hp2 := mPure_bind_ok hr
        split at hp2
        · exact (mRefuse_bind_ok hp2).elim
        · exact ⟨_, hp2⟩
    obtain ⟨zero, a₂, hzero⟩ := mBind_ok hrest
    obtain ⟨writes, a₃, hwrites⟩ := mBind_ok hzero.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hwrites.2
    have hsf : SafeFlat pub g.low.code pub := by
      rw [← hcode]
      exact
        SafeFlatBr.seqs_cons .tick
          (SafeFlatBr.seqs_cons
            (safe_zeroBytes (s := ⟨pub, g.low.before, a₂⟩) ha_pub
              (by
                have hz := hzero.1
                rw [hsw] at hz
                exact hz))
            (safe_mapM (s := ⟨pub, a₂, a₃⟩)
              ⟨SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots, fun elem ai w ao hbi hw =>
                safe_mk_field (s := ⟨⟨pub, ai, ao⟩, g.low.scope⟩) ⟨hsw, hbi⟩ ha_pub hw, hwrites.1⟩))
    exact sameLeak_of_safeFlat hle hsf
  | _ =>
    simp only [hdest] at hlow
    exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-- Enum constructor `.ctor ty tag pay` preserves `RefAgree` and `SameLeak`. -/
private theorem ctor_sameLeak {pe : PairEnv} {ty : Ty} {tag : Nat} {pay : Atom} :
    SameLeakHyp pe (.ctor ty tag pay) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  let pub := ctPub g.low.scope g.low.dest
  have hsw := hg.ct.inv₁.scopeWidth
  have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
  have hlow := hg.r₁.before.lowered
  have hle : LeafExec g.ctState g.low.dest g.low.code :=
    ⟨hg.ct, hg.hd, hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩
  simp only [lowerExp_ctor, lowerCtor] at hlow
  cases hdest : g.low.dest with
  | none =>
    simp only [hdest] at hlow
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
    exact
      sameLeak_of_safeFlat hle
        (by
          rw [← hcode]
          exact .tick)
  | mem a o =>
    simp only [hdest] at hlow
    have ha_pub : pub a := by simp [pub, hdest]
    obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    cases ty with
    | enum payloads _ =>
      have hr := mPure_bind_ok hmd.2
      cases hget : payloads.get? tag with
      | none =>
        simp only [hget] at hr
        exact (mRefuse_bind_ok hr).elim
      | some pty =>
        have hr2 := mPure_bind_ok (by simpa only [hget] using hr)
        split at hr2
        · exact (mRefuse_bind_ok hr2).elim
        · obtain ⟨zero, a₂, hzero⟩ := mBind_ok hr2
          obtain ⟨tw, a₃, hacc⟩ := mBind_ok hzero.2
          obtain ⟨resS, a₄, hsrc⟩ := mBind_ok hacc.2
          rcases resS with ⟨_, src, _⟩
          obtain ⟨wr, a₅, hwr⟩ := mBind_ok hsrc.2
          obtain ⟨hcode, _⟩ := M.pure_ok.1 hwr.2
          obtain ⟨_, ha₃⟩ := accessOf_ok hacc.1
          rw [ha₃] at hsrc
          have hso :=
            safe_atomSrc_step (s := ⟨⟨pub, a₂, a₄⟩, g.low.scope⟩)
              (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots) hsrc.1
          have hwr64 :
            Lower.copy .w64 pty src
                (.mem a
                  (o + Layout.payloadOffset g.low.scope.width (payloads.shapes g.low.scope.width)))
                a₄ =
              .ok (wr, a₅) := by
            rw [← hsw]
            exact hwr.1
          have hsf : SafeFlat pub g.low.code ((srcPost pub src).clear (destWrites (.mem a o))) := by
            rw [← hcode]
            exact
              .seq .tick
                (.seq
                  (safe_zeroBytes (s := ⟨pub, g.low.before, a₂⟩) ha_pub
                    (by
                      have hz := hzero.1
                      rw [hsw] at hz
                      exact hz))
                  (.seq (.store ha_pub)
                    (.seq hso.safe
                      (safe_copy (s := ⟨srcPost pub src, a₄, a₅⟩) (req :=
                        ⟨pty, src,
                          .mem a
                            (o +
                              Layout.payloadOffset g.low.scope.width
                                (payloads.shapes g.low.scope.width))⟩)
                        ⟨hso.bounded, fun _ _ hs => by
                          subst hs
                          simp, fun _ _ hdp => by
                          cases hdp
                          exact hso.le a ha_pub, by rintro _a _o _g _h ⟨⟩⟩
                        hwr64))))
          exact sameLeak_of_safeFlat hle hsf
    | _ => exact (mRefuse_bind_ok hmd.2).elim
  | _ =>
    simp only [hdest] at hlow
    exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-! ## Binary, checked, read, and `refBound` expressions -/

/-- Binary scalar operations `.bin op ty lhs rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem bin_sameLeak {pe : PairEnv} {op : Core.BinOp} {ty : Core.Scalar} {lhs rhs : Atom} :
    SameLeakHyp pe (.bin op ty lhs rhs) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  have hsw := hg.ct.inv₁.scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok (by simpa only [lowerExp_bin, lowerBin, hnw, ↓reduceIte] using hg.r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  obtain ⟨c3, a₃, h3⟩ := mBind_ok h2.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 h3.2
  have h3_64 := h3.1
  rw [hsw] at h3_64
  by_cases hvl : LabelCheck.isVarLatencyOp op = true
  · obtain ⟨ll, hll, hchk⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
    obtain ⟨lr, hlr, hchk⟩ := exBind_ok hchk
    simp only [hvl, Bool.true_and] at hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    rename_i hns
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
    have hw₁ : pe.run₁.core.width = .w64 := hg.ct.inv₁.runOk.coreWidth
    have hw₂ : pe.run₂.core.width = .w64 := hg.ct.inv₂.runOk.coreWidth
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hw₁, hw₂] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 g.st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 g.st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 g.st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 g.st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, hout₁⟩ := ev₁
    obtain ⟨_, _, hout₂⟩ := ev₂
    obtain ⟨_, ta⟩ :=
      twoAtom_pub_reaches hg.ct.tick
        ⟨a₁, a₂, g.low.dest, lhs, rhs, c1, c2, a, b, ty, ll, lr, _, _, hg.hd, h1.1, h2.1, hll, hlr,
          hns.1, hns.2, ha₁, hb₁⟩
    let pub := ((SlotSet.ofDest g.low.dest).or (.ofOp a)).or (.ofOp b)
    have hsf :=
      safe_toDest (s := ⟨pub, a₂, a₃⟩) (req := ⟨_, g.low.dest, fun t => binCode .w64 op ty t a b⟩)
        ⟨ta.bounded, fun _ _ h => by
          dsimp only at h
          simp [pub, h], fun t =>
          (safe_binCode (op := op) (ty := ty) (t := t) a b (fun _ => ta.readsA)
                (fun _ => ta.readsB)).weaken_post
            fun k hk => by
            by_cases h : k = t <;> simp [h] at hk ⊢
            exact hk⟩
        h3_64
    exact
      sameLeak_tick_tail hcode.symm (hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁)
        (hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂) fun _ _ hr =>
        SameLeak.seq_tail ⟨ta.r₁₁, ta.r₂₁, ta.sl₁⟩ hr fun hr =>
          SameLeak.seq_tail ⟨ta.r₁₂, ta.r₂₂, ta.sl₂⟩ hr fun hr =>
            (hsf.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) ⟨ta.agree, hr.run₁, hr.run₂⟩).1
  · let pub := ctPub g.low.scope g.low.dest
    have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
    have hb₁ := SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots
    have hsf : SafeFlat pub g.low.code (pub.clear (destWrites g.low.dest)) := by
      rw [← hcode]
      exact
        .seq .tick
          (.seq (safe_atomOperand (s := ⟨⟨pub, g.low.before, a₁⟩, g.low.scope⟩) ⟨hsw, hb⟩ h1.1)
            (.seq (safe_atomOperand (s := ⟨⟨pub, a₁, a₂⟩, g.low.scope⟩) ⟨hsw, hb₁⟩ h2.1)
              (safe_toDest (s := ⟨pub, a₂, a₃⟩) (req :=
                ⟨_, g.low.dest, fun t => binCode .w64 op ty t a b⟩)
                ⟨SlotSet.bounded_mono hb₁ (grows_atomOperand' h2.1).slots, fun _ _ h => by
                  dsimp only at h
                  simp [pub, h], fun t =>
                  (safe_binCode (op := op) (ty := ty) (t := t) a b (fun hv => absurd hv hvl)
                        (fun hv => absurd hv hvl)).weaken_post
                    fun k hk => by
                    by_cases h : k = t <;> simp [h] at hk ⊢
                    exact hk⟩
                h3_64)))
    exact sameLeak_of_safeFlat ⟨hg.ct, hg.hd, hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩ hsf

/-- Outcome of `checked_comp_safe`. This is proof-only evidence. -/
private structure CheckedCompOut (a b : Flat.Operand) (addr off : Nat) (a₂ after : Alloc)
    (code : Flat.Stmt) (cont : Flat.Stmt → M Flat.Stmt) (comp : Flat.Stmt) (a₆ : Alloc) : Prop where
  /-- computation block is `SafeFlat` into `twoAtomPub` plus the two result slots -/
  safe :
    SafeFlat (twoAtomPub (.mem addr off) a b) comp
      (((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1))
  /-- allocator advances by at least two slots -/
  slotsGe : a₂.nextSlot + 2 ≤ a₆.nextSlot
  /-- continuation succeeds from `a₆` -/
  contOk : cont comp a₆ = .ok (code, after)

/-- The checked-arithmetic computation block is `SafeFlat` when both operands are public. -/
private theorem checked_comp_safe {op : CheckedOp} {ty : Core.Scalar}
    {a b addr off a₂ after code cont} (ha : Operand.readsIn (twoAtomPub (.mem addr off) a b) a)
    (hb : Operand.readsIn (twoAtomPub (.mem addr off) a b) b)
    (hlow :
      (match op with
          | .add =>
            let limit := ty.size .w64 - 1
            pure
                (seqs
                  [.bin (a₂ : Alloc).nextSlot .add a b,
                    if limit + 1 = 2 ^ Width.w64.bits then
                      .bin (a₂.nextSlot + 1) .ult (.slot a₂.nextSlot) a
                    else .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>=
              (cont : Flat.Stmt → M Flat.Stmt)
          | .sub =>
            pure (seqs [.bin a₂.nextSlot .sub a b, .bin (a₂.nextSlot + 1) .ult a b]) >>= cont
          | .mul =>
            let limit := ty.size .w64 - 1
            if limit + 1 = 2 ^ Width.w64.bits then do
              let q ← freshSlot
              let nz ← freshSlot
              pure
                    (seqs
                      [.bin a₂.nextSlot .mul a b, .bin q .udiv (.slot a₂.nextSlot) a,
                        .bin (a₂.nextSlot + 1) .ne (.slot q) b, .bin nz .ne a (.imm 0),
                        .bin (a₂.nextSlot + 1) .band (.slot (a₂.nextSlot + 1)) (.slot nz)]) >>=
                  cont
            else
              pure
                  (seqs
                    [.bin a₂.nextSlot .mul a b,
                      .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>=
                cont)
          { a₂ with nextSlot := a₂.nextSlot + 2 } =
        Except.ok ((code : Flat.Stmt), (after : Alloc))) :
    ∃ comp a₆, CheckedCompOut a b addr off a₂ after code cont comp a₆ := by
  have ha1 := Operand.readsIn_add a₂.nextSlot ha
  have hb1 := Operand.readsIn_add a₂.nextSlot hb
  cases op with
  | add =>
    refine
      ⟨_, _, .seq (SafeFlatBr.bin_pub ha hb) ?_, by
        dsimp only
        omega, mPure_bind_ok hlow⟩
    split
    · exact SafeFlatBr.bin_pub (by simp) ha1
    · exact SafeFlatBr.bin_pub (by simp) (by simp)
  | sub =>
    exact
      ⟨_, _, .seq (SafeFlatBr.bin_pub ha hb) (SafeFlatBr.bin_pub ha1 hb1), by
        dsimp only
        omega, mPure_bind_ok hlow⟩
  | mul =>
    dsimp only at hlow
    split at hlow
    · have hq := freshSlot_bind_ok hlow
      have hnz := freshSlot_bind_ok hq
      refine
        ⟨_, _,
          (SafeFlatBr.seq (SafeFlatBr.bin_pub ha hb)
                (.seq (SafeFlatBr.bin_pub (by simp) ha1)
                  (.seq (SafeFlatBr.bin_pub (by simp) (Operand.readsIn_add _ hb1))
                    (.seq
                      (SafeFlatBr.bin_pub (Operand.readsIn_add _ (Operand.readsIn_add _ ha1))
                        (by simp))
                      (SafeFlatBr.bin_pub (by simp) (by simp)))))).weaken_post
            fun k hk =>
            hk.elim (fun h => .inl h) fun h =>
              h.elim (fun h => .inr (.inr (.inr (.inr (.inl h))))) fun h =>
                .inr (.inr (.inr (.inr (.inr h)))),
          by
          dsimp only
          omega, mPure_bind_ok hnz⟩
    · exact
        ⟨_, _, .seq (SafeFlatBr.bin_pub ha hb) (SafeFlatBr.bin_pub (by simp) (by simp)), by
          dsimp only
          omega, mPure_bind_ok hlow⟩

/-- The checked-arithmetic memory-result tail is `SafeFlat`. -/
private theorem checked_mem_tail_safe {a₂ : Alloc}
    {ty a b addr off a₆ a₇ a₉ comp zero cp tw after code cont}
    (hb : (twoAtomPub (.mem addr off) a b).Bounded a₂.nextSlot)
    (hco : CheckedCompOut a b addr off a₂ after code cont comp a₆)
    (hzero :
      zeroBytes Width.w64.bytes ((Ty.result .unit (.scalar ty)).size .w64) addr off a₆ =
        .ok (zero, (a₇ : Alloc)))
    (hcp :
      copy .w64 (.scalar ty) (.word (.slot a₂.nextSlot))
          (.mem addr
            (off +
              Layout.payloadOffset .w64
                (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil)))))
          a₇ =
        .ok (cp, (a₉ : Alloc))) :
    SafeFlat (twoAtomPub (.mem addr off) a b)
      (seqs
        [comp, zero,
          .ite (.slot (a₂.nextSlot + 1)) (.store (tw : Flat.Width) (.slot addr) off (.imm 1))
            (seqs [.store tw (.slot addr) off (.imm 0), cp])])
      ((((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)).clear
        (destWrites (.mem addr off))) := by
  let pub' := ((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)
  have hb_pub' : pub'.Bounded a₆.nextSlot :=
    SlotSet.bounded_mono
      (SlotSet.bounded_add (SlotSet.bounded_add hb (Nat.le_refl _)) (Nat.le_refl _)) hco.slotsGe
  have haddr' : pub' addr := by simp [pub', twoAtomPub]
  have hcp_sf :=
    safe_copy (s := ⟨pub', a₇, a₉⟩) (req :=
      ⟨.scalar ty, .word (.slot a₂.nextSlot),
        .mem addr
          (off +
            Layout.payloadOffset .w64
              (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil))))⟩)
      ⟨SlotSet.bounded_mono hb_pub' (grows_zeroBytes' hzero).slots, by rintro _ _ ⟨⟩, fun _ _ heq =>
        by
        cases heq
        exact haddr', fun _ _ _ heq _ => nomatch heq⟩
      hcp
  exact
    .seq hco.safe
      (.seq
        (safe_zeroBytes (s := ⟨pub', a₆, a₇⟩) haddr'
          (by simpa [show Width.w64.bytes = 8 by rfl] using hzero))
        (.ite (by simp [pub'])
          ((SafeFlatBr.store (show Operand.readsIn pub' (.slot addr) from haddr')).weaken_post
            fun _ h' => h'.1)
          (.seq (.store (show Operand.readsIn pub' (.slot addr) from haddr')) hcp_sf)))

/-- Checked arithmetic `.checked op ty lhs rhs` preserves `RefAgree` and `SameLeak`. -/
private theorem checked_sameLeak {pe : PairEnv} {op : CheckedOp} {ty : Core.Scalar}
    {lhs rhs : Atom} : SameLeakHyp pe (.checked op ty lhs rhs) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  have hsw := hg.ct.inv₁.scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨ll, hll, hlr_ex⟩ :
    ∃ ll,
      atomLabel g.cells lhs = .ok ll ∧
        ∃ lr, atomLabel g.cells rhs = .ok lr ∧ ll.isSecret = false ∧ lr.isSecret = false :=
    by
    have hlowOk := hg.hlow
    simp only [ctLowerOk] at hlowOk
    cases h1 : atomLabel g.cells lhs <;> cases h2 : atomLabel g.cells rhs <;>
      simp [h1, h2] at hlowOk
    exact ⟨_, rfl, _, rfl, hlowOk⟩
  obtain ⟨lr, hlr, hns⟩ := hlr_ex
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok
      (by simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using hg.r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  cases hdest : g.low.dest with
  | none =>
    simp only [hdest] at h2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 h2.2
    let pub := ctPub g.low.scope g.low.dest
    have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
    have hsf : SafeFlat pub g.low.code pub := by
      rw [← hcode]
      exact
        .seq .tick
          (.seq (safe_atomOperand (s := ⟨⟨pub, g.low.before, a₁⟩, g.low.scope⟩) ⟨hsw, hb⟩ h1.1)
            (safe_atomOperand (s := ⟨⟨pub, a₁, a₂⟩, g.low.scope⟩)
              ⟨hsw, SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots⟩ h2.1))
    exact sameLeak_of_safeFlat ⟨hg.ct, hg.hd, hg.r₁.execOk hg.ct.ctx₁, hg.r₂.execOk hg.ct.ctx₂⟩ hsf
  | mem addr off =>
    simp only [hdest] at h2
    obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [memDest, hsw] using h2.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    have hlow1 := freshSlot_bind_ok hmd.2
    have hlow := freshSlot_bind_ok hlow1
    rw [hsw] at hlow
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 g.st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 g.st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 g.st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 g.st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, hout₁⟩ := ev₁
    obtain ⟨_, _, hout₂⟩ := ev₂
    have hdM : DestAgree g.low.before (.mem addr off) g.fst₁ g.fst₂ := by
      rw [← hdest]
      exact hg.hd
    obtain ⟨_, ta⟩ :=
      twoAtom_pub_reaches hg.ct.tick
        ⟨a₁, a₂, .mem addr off, lhs, rhs, c1, c2, a, b, ty, ll, lr, _, _, hdM, h1.1, h2.1, hll, hlr,
          hns.1, hns.2, ha₁, hb₁⟩
    obtain ⟨comp, a₆, hco⟩ :=
      checked_comp_safe (op := op) (ty := ty) (a₂ := a₂) (cont := _) ta.readsA ta.readsB hlow
    obtain ⟨zero, a₇, hzero⟩ := mBind_ok hco.contOk
    obtain ⟨tw, a₈, hacc⟩ := mBind_ok hzero.2
    obtain ⟨cp, a₉, hcp⟩ := mBind_ok hacc.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    have hrest_sf := checked_mem_tail_safe (tw := tw) ta.bounded hco hzero.1 hcp.1
    exact
      sameLeak_tick_tail hcode.symm (hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁)
        (hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂) fun _ _ hr =>
        SameLeak.seq_tail ⟨ta.r₁₁, ta.r₂₁, ta.sl₁⟩ hr fun hr =>
          SameLeak.seq_tail ⟨ta.r₁₂, ta.r₂₂, ta.sl₂⟩ hr fun hr =>
            (hrest_sf.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩)
                ⟨ta.agree, hr.run₁, hr.run₂⟩).1
  | _ =>
    simp only [hdest] at h2
    exact (mRefuse_bind_ok (by simpa only [memDest] using h2.2)).elim

/-- Data and proof premises for `read_core_sameLeak`. This is data and proof. -/
private structure ReadCoreIn (cs : CtState) where
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-check and borrow-check metadata -/
  chk : Checked
  /-- place being read -/
  place : Core.Place
  /-- label view of `place` -/
  pl : PlaceLabel
  /-- resolved Core path -/
  path : Path
  /-- first result value -/
  v₁ : Val
  /-- second result value -/
  v₂ : Val
  /-- scope matches `cs.scope` -/
  scopeEq : low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : low.before = cs.alloc
  /-- first run evaluates `.read place` normally -/
  r₁ : OneRun ⟨cs.pr.run₁, low, chk, .read place, cs.st₁, cs.fst₁, ⟨.normal v₁, cs.st₁.tick⟩⟩
  /-- second run evaluates `.read place` normally -/
  r₂ : OneRun ⟨cs.pr.run₂, low, chk, .read place, cs.st₂, cs.fst₂, ⟨.normal v₂, cs.st₂.tick⟩⟩
  /-- `viewPlace` succeeds with `pl` -/
  viewOk : viewPlace cs.cells place = .ok pl
  /-- place index path is public -/
  idxPub : pl.index = false
  /-- place resolves to `path` in the first state -/
  resolve₁ : place.resolve .w64 cs.st₁ = some path
  /-- destination agrees before the read -/
  destAgree : DestAgree cs.alloc low.dest cs.fst₁ cs.fst₂
  /-- any resolved memory base slot is distinct from a `.pair` destination slot -/
  pairDisj :
    ∀ {r mid a o g fst₁'},
      resolvePlace cs.scope place cs.alloc = .ok (r, mid) →
        PlaceFound cs.pr.run₁ cs.scope cs.alloc mid r { cs.fst₁ with cost := cs.fst₁.cost + 1 }
          fst₁' path →
        r.loc = .mem a o → low.dest = .pair g → a ≠ g

/-- Reading a place with a public index path emits equal leakage traces. -/
private theorem read_core_sameLeak {cs : CtState} (ct : CtInv cs) (req : ReadCoreIn cs) :
    SameLeak cs.pr.lctx₁ cs.pr.lctx₂ req.low.code cs.fst₁ cs.fst₂ := by
  have hsw := ct.inv₁.scopeWidth
  have hlow := req.r₁.before.lowered
  rw [req.scopeEq, req.beforeEq] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_read] using hlow)
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hres.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using req.r₁.before.typed)
  have hag_s : Agrees cs.scope req.chk.ctx := by
    rw [← req.scopeEq]
    exact req.r₁.before.agrees
  let pq : PlaceQuery := ⟨req.chk.ctx, req.place, r, mid, pty, req.path⟩
  obtain ⟨m₁, m₂, pok⟩ :=
    resolvePlace_sameLeak (q := pq) req.place ct.tick
      ⟨⟨hag_s, hres.1, hpty, (Core.Place.resolve_addSteps _ cs.st₁ 1 req.place).trans req.resolve₁⟩,
        rfl, req.viewOk, req.idxPub⟩
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct ⟨req.destAgree, grows_resolvePlace' hres.1, pok⟩
  have hcp64 : Lower.copy .w64 r.ty r.loc.src req.low.dest mid = .ok (cp, a₂) := by
    have hc := hcp.1
    rw [hsw] at hc
    cases hloc : r.loc <;> simpa [hloc, Loc.src, not_isWide_w64] using hc
  let pub := (SlotSet.ofDest req.low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_copy (s := ⟨pub, mid, a₂⟩) (req := ⟨r.ty, r.loc.src, req.low.dest⟩)
      ⟨hb_pub, fun a o hs => by
        dsimp only at hs
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        simp [pub, hloc, hs.1], fun _ _ h' => by
        dsimp only at h'
        simp [pub, h'], fun a o g hs hdg => by
        dsimp only at hs hdg
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        rw [hs.1] at hloc
        exact req.pairDisj hres.1 pok.found₁ hloc hdg⟩
      hcp64
  exact
    sameLeak_tick_tail hcode.symm (req.r₁.reachesNormal rfl ct.ctx₁)
      (req.r₂.reachesNormal rfl ct.ctx₂) fun _ _ hr =>
      SameLeak.seq_tail ⟨ct.reach₁ pok.found₁.reach, ct.reach₂ pok.found₂.reach, pok.sameLeak⟩ hr
        fun hr =>
        (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, _, _, _, _⟩) ⟨hag, hr.run₁, hr.run₂⟩).1

/-- Place reads `.read p` preserve `RefAgree` and `SameLeak`. -/
private theorem read_sameLeak {pe : PairEnv} {p : Core.Place} : SameLeakHyp pe (.read p) :=
  fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hpl_idx
  have hw₁ : pe.run₁.core.width = .w64 := hg.ct.inv₁.runOk.coreWidth
  have hw₂ : pe.run₂.core.width = .w64 := hg.ct.inv₂.runOk.coreWidth
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hw₁, hw₂] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 g.st₁ <;> simp [hp₁] at ev₁
  rename_i path₁
  cases hg₁ : g.st₁.get path₁ <;> simp [hg₁] at ev₁
  rename_i v₁
  cases hp₂ : p.resolve .w64 g.st₂ <;> simp [hp₂] at ev₂
  rename_i path₂
  cases hg₂ : g.st₂.get path₂ <;> simp [hg₂] at ev₂
  rename_i v₂
  have r₁' : OneRun ⟨pe.run₁, g.low, g.chk, .read p, g.st₁, g.fst₁, ⟨.normal v₁, g.st₁.tick⟩⟩ := by
    have hr := hg.r₁
    dsimp only [ExpCtx.spec₁] at hr
    rwa [← ev₁] at hr
  have r₂' : OneRun ⟨pe.run₂, g.low, g.chk, .read p, g.st₂, g.fst₂, ⟨.normal v₂, g.st₂.tick⟩⟩ := by
    have hr := hg.r₂
    dsimp only [ExpCtx.spec₂] at hr
    rwa [← ev₂] at hr
  exact
    read_core_sameLeak hg.ct
      ⟨g.low, g.chk, p, pl, path₁, v₁, v₂, rfl, rfl, r₁', r₂', viewPlace_of_placeLabel' hpl, by
        simpa using hpl_idx, hp₁, hg.hd, fun {r _ _ _ g' _} hres pf₁ hloc hdg => by
        obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
        have hty_eq := resolvePlace_ty hg.r₁.before.agrees p hres hpty
        have hfits :=
          (hg.r₁.before.dest pty
              (by
                have ht := hg.r₁.before.typed
                simp only [Check.typeOf, hpty, bind, Except.bind, pure, Except.pure,
                  Except.ok.injEq] at ht
                exact ht.symm)).fits
        rw [hdg] at hfits
        have ⟨ex, el, hsp⟩ : ∃ ex el, pty = .slice ex el := by
          cases pty <;>
            first
            | exact ⟨_, _, rfl⟩
            | simp [destFits, not_isWide_w64] at hfits
        subst hsp
        have hat := pf₁.at_
        rw [hloc] at hat
        obtain ⟨_, hh, hty_h⟩ := hat
        obtain ⟨_, v, hv⟩ := hg.ct.inv₁.pathValue hh
        obtain ⟨bytes, enc, _⟩ := hv.2
        have henc :
          Ty.encodeIn .w64 (homeIn g.ctState.pr.run₁ g.ctState.scope) (.slice ex el) v =
            some bytes := by
          simpa [hty_h.1, hty_eq] using enc
        simp [Ty.encodeIn] at henc⟩

/-- Shared inputs for reference-bound initializer lemmas. This is data. -/
private structure RefBoundReq where
  /-- reference-bound initializer expression -/
  bound : Exp
  /-- lowered initializer metadata -/
  low : Lowered
  /-- type-check and borrow-check metadata -/
  chk : Checked
  /-- first Core outcome -/
  out₁ : Core.Outcome
  /-- second Core outcome -/
  out₂ : Core.Outcome

/-- Common execution assumptions for `RefBoundReq`. This is proof-only evidence. -/
private structure RefBoundReq.Ok (cs : CtState) (req : RefBoundReq) : Prop where
  /-- scope matches `cs.scope` -/
  scopeEq : req.low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : req.low.before = cs.alloc
  /-- first run executes `req.bound` -/
  r₁ : OneRun ⟨cs.pr.run₁, req.low, req.chk, req.bound, cs.st₁, cs.fst₁, req.out₁⟩
  /-- second run executes `req.bound` -/
  r₂ : OneRun ⟨cs.pr.run₂, req.low, req.chk, req.bound, cs.st₂, cs.fst₂, req.out₂⟩
  /-- destination agrees before `req.bound` -/
  destAgree : DestAgree cs.alloc req.low.dest cs.fst₁ cs.fst₂

/-- Outcome of `refBound_sameLeak` carrying equal leakage traces and the shared value.
This is proof-only evidence. -/
private structure RefBoundOut (cs : CtState) (req : RefBoundReq) (v : Val) : Prop where
  /-- initializer emits equal Flat leakage traces -/
  sameLeak : SameLeak cs.pr.lctx₁ cs.pr.lctx₂ req.low.code cs.fst₁ cs.fst₂
  /-- first Core outcome produces `v` -/
  val₁ : req.out₁ = .value v cs.st₁.tick
  /-- second Core outcome produces `v` -/
  val₂ : req.out₂ = .value v cs.st₂.tick

/-- Shared slice-tail lowering continuation used by `SliceDispReq` and `SliceTailIn`. -/
private def sliceTailM (w : Core.Width) (rCode c1 c2 : Flat.Stmt) (l h : Flat.Operand) (dest : Dest)
    (base : Flat.Stmt × Nat × Ty) : M Flat.Stmt := do
  let (ac, ptr) ← indexAddr (.slot base.2.1) l (base.2.2.size w)
  let len ← freshSlot
  let pair ← freshSlot
  let _ ← freshSlot
  let c3 ← copy w (.slice false base.2.2) (.pair pair) dest
  return seqs
      [.tick 1, rCode, c1, c2, base.1, ac, .bin len .sub h l, .mov pair (.slot ptr),
        .mov (pair + 1) (.slot len), c3]

/-- Core slice evaluation at a resolved `path` with evaluated bounds `lv` and `hv`. -/
private def sliceEvalAt (st : Core.State) (path : Path) (lv hv : Nat) : Option Core.Outcome :=
  match st.get path with
  | some (.agg es) =>
    if lv ≤ hv ∧ hv ≤ es.length then some (.value (.slice path lv (hv - lv)) st.tick) else none
  | some (.slice arr s₀ len₀) =>
    if lv ≤ hv ∧ hv ≤ len₀ then some (.value (.slice arr (s₀ + lv) (hv - lv)) st.tick) else none
  | _ => none

/-- Inputs for `refBound_slice_dispatch` and `refBound_slice_tail`. This is data. -/
private structure SliceDispReq (cs : CtState) where
  /-- base reference-bound request -/
  req : RefBoundReq
  /-- exclusivity flag of the slice -/
  ex : Bool
  /-- base place -/
  place : Core.Place
  /-- lower bound atom -/
  lo : Atom
  /-- upper bound atom -/
  hi : Atom
  /-- first Flat state after `resolvePlace` -/
  m₁₀ : Flat.State 64
  /-- second Flat state after `resolvePlace` -/
  m₂₀ : Flat.State 64
  /-- intermediate Flat states from lowering `lo` and `hi` -/
  states : TwoAtomStates
  /-- resolved base place -/
  res : Resolved
  /-- allocator state after `resolvePlace` -/
  a₁ : Alloc
  /-- allocator state after `lo` and `hi` -/
  a₃ : Alloc
  /-- lowered code for `lo` -/
  c1 : Flat.Stmt
  /-- lowered code for `hi` -/
  c2 : Flat.Stmt
  /-- lowered operand for `lo` -/
  l : Flat.Operand
  /-- lowered operand for `hi` -/
  h : Flat.Operand
  /-- evaluated lower bound -/
  lv : Nat
  /-- evaluated upper bound -/
  hv : Nat
  /-- resolved Core path -/
  path : Path

/-- Proof-only premises for `refBound_slice_dispatch`. -/
private structure SliceDispReq.Ok {cs : CtState} (q : SliceDispReq cs) : Prop where
  /-- base reference-bound execution assumptions -/
  base : q.req.Ok cs
  /-- initializer expression is `.slice q.ex q.place q.lo q.hi` -/
  boundEq : q.req.bound = .slice q.ex q.place q.lo q.hi
  /-- base place resolution evidence -/
  pok : PlaceOk cs.tick ⟨q.req.chk.ctx, q.place, q.res, q.a₁, q.res.ty, q.path⟩ q.m₁₀ q.m₂₀
  /-- lowering evidence for `lo` and `hi` -/
  ta : TwoAtomOut cs.pr q.a₁ q.a₃ q.req.low.dest q.c1 q.c2 q.l q.h q.m₁₀ q.m₂₀ q.states
  /-- allocator grows across `resolvePlace` -/
  gR : Alloc.Grows cs.alloc q.a₁
  /-- allocator grows across `lo` and `hi` -/
  g12 : Alloc.Grows q.a₁ q.a₃
  /-- lowered dispatch continuation -/
  tail :
    (let cont := sliceTailM cs.scope.width q.res.code q.c1 q.c2 q.l q.h q.req.low.dest
      match q.res.ty, q.res.loc with
        | .arr elem _, .mem a o => do
          let b ← freshSlot
          pure (Flat.Stmt.bin b .add (.slot a) (.imm o), b, elem) >>= cont
        | .slice _ elem, .pair f => pure (Flat.Stmt.skip, f, elem) >>= cont
        | _, _ => Lower.refuse "a slice of a value that is not an array or a slice" >>= cont)
        q.a₃ =
      .ok (q.req.low.code, q.req.low.after)
  /-- first Core slice evaluation -/
  ev₁ : sliceEvalAt cs.st₁ q.path q.lv q.hv = some q.req.out₁
  /-- second Core slice evaluation -/
  ev₂ : sliceEvalAt cs.st₂ q.path q.lv q.hv = some q.req.out₂

/-- Tail inputs and premises extending `SliceDispReq` for `refBound_slice_tail`. This is data and
proof. -/
private structure SliceTailIn {cs : CtState} (d : SliceDispReq cs) where
  /-- allocator state after base pointer setup -/
  a₄ : Alloc
  /-- base pointer setup code -/
  bc : Flat.Stmt
  /-- public base slot known before `bc` -/
  bSlot : Nat
  /-- base pointer slot read by `indexAddr` -/
  bs : Nat
  /-- slice element type -/
  el : Ty
  /-- shared slice result value -/
  val : Val
  /-- postcondition slot set of `bc` -/
  pub₄ : SlotSet
  /-- public base slot lies below `d.a₃.nextSlot` -/
  bLt : bSlot < d.a₃.nextSlot
  /-- public base slot agrees in both post-atom states -/
  bEq : d.states.m₁₂.frame.slots bSlot = d.states.m₂₂.frame.slots bSlot
  /-- lowered slice tail continuation -/
  tail :
    sliceTailM cs.scope.width d.res.code d.c1 d.c2 d.l d.h d.req.low.dest (bc, bs, el) a₄ =
      .ok (d.req.low.code, d.req.low.after)
  /-- base pointer setup code is `SafeFlat` into `pub₄` -/
  bcSafe : SafeFlat ((twoAtomPub d.req.low.dest d.l d.h).or (.ofSlot bSlot)) bc pub₄
  /-- `pub₄` extends the prior public slot set -/
  pubLe : pub₄.Le ((twoAtomPub d.req.low.dest d.l d.h).or (.ofSlot bSlot))
  /-- base pointer slot `bs` is in `pub₄` -/
  bsPub : pub₄ bs
  /-- allocator grows from `d.a₃` to `a₄` -/
  le34 : d.a₃.nextSlot ≤ a₄.nextSlot
  /-- first Core outcome produces `val` -/
  val₁ : d.req.out₁ = .value val cs.st₁.tick
  /-- second Core outcome produces `val` -/
  val₂ : d.req.out₂ = .value val cs.st₂.tick

/-- Once the slice base pointer is established public, the shared slice tail emits equal leakage
traces and identical values. -/
private theorem refBound_slice_tail {cs : CtState} {d : SliceDispReq cs} (ct : CtInv cs) (hd : d.Ok)
    (t : SliceTailIn d) : ∃ v', RefBoundOut cs d.req v' := by
  obtain ⟨rA, a₅, hac⟩ := mBind_ok (by simpa only [sliceTailM] using t.tail)
  rcases rA with ⟨ac, ptr⟩
  have hs1 := freshSlot_bind_ok hac.2
  have hs2 := freshSlot_bind_ok hs1
  have hs3 := freshSlot_bind_ok hs2
  obtain ⟨c3, a₉, hc3⟩ := mBind_ok hs3
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hc3.2
  let pub₃ := (twoAtomPub d.req.low.dest d.l d.h).or (.ofSlot t.bSlot)
  have hb₃ : pub₃.Bounded d.a₃.nextSlot := fun k hk =>
    hk.elim (hd.ta.bounded k) fun heq => by
      subst heq
      exact t.bLt
  obtain ⟨hac_sf, _⟩ :=
    safe_indexAddr (s := ⟨t.pub₄, t.a₄, a₅⟩) (by simpa using t.bsPub)
      (by
        cases hlo : d.l with
        | imm _ => trivial
        | slot sl => exact t.pubLe sl (by simp [twoAtomPub, hlo]))
      hac.1
  have hc3_64 :
    copy .w64 (.slice false t.el) (.pair (a₅.nextSlot + 1)) d.req.low.dest
        { a₅ with nextSlot := a₅.nextSlot + 3 } =
      .ok (c3, a₉) := by
    rw [← ct.inv₁.scopeWidth]
    simpa [Nat.add_assoc] using hc3.1
  have hle5 : d.a₃.nextSlot ≤ a₅.nextSlot := Nat.le_trans t.le34 (grows_indexAddr' hac.1).slots
  have hsf :
    SafeFlat pub₃
      (seqs
        [t.bc, ac, .bin a₅.nextSlot .sub d.h d.l, .mov (a₅.nextSlot + 1) (.slot ptr),
          .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3])
      (pub₃.clear (destWrites d.req.low.dest)) :=
    .seq t.bcSafe
      (.seq (hac_sf.drop_add.weaken_post t.pubLe)
        (.seq ((SafeFlatBr.bin_nvl rfl).drop_noBr hb₃ hle5)
          (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
            (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
              (safe_copy (s := ⟨pub₃, { a₅ with nextSlot := a₅.nextSlot + 3 }, a₉⟩) (req :=
                ⟨.slice false t.el, .pair (a₅.nextSlot + 1), d.req.low.dest⟩)
                ⟨SlotSet.bounded_mono hb₃ (Nat.le_trans hle5 (Nat.le_add_right _ 3)), by
                  rintro _ _ ⟨⟩, fun _ _ h' => by
                  dsimp only at h'
                  simp [pub₃, twoAtomPub, h'], by rintro _a _o _g ⟨⟩ _⟩
                hc3_64)))))
  exact
    ⟨t.val,
      sameLeak_tick_tail hcode.symm (hd.base.r₁.reachesNormal t.val₁ ct.ctx₁)
        (hd.base.r₂.reachesNormal t.val₂ ct.ctx₂) fun _ _ hr =>
        SameLeak.seq_tail
          ⟨ct.reach₁ hd.pok.found₁.reach, ct.reach₂ hd.pok.found₂.reach, hd.pok.sameLeak⟩ hr
          fun hr =>
          SameLeak.seq_tail ⟨hd.ta.r₁₁, hd.ta.r₂₁, hd.ta.sl₁⟩ hr fun hr =>
            SameLeak.seq_tail ⟨hd.ta.r₁₂, hd.ta.r₂₂, hd.ta.sl₂⟩ hr fun hr =>
              (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, _, _, _, _⟩)
                  ⟨hd.ta.agree.or (FrameAgree.ofSlot hd.ta.agree.1 t.bEq), hr.run₁, hr.run₂⟩).1,
      t.val₁, t.val₂⟩

/-- Slice value fields unpacked from `slice_place_holds`. This is data. -/
private structure SliceValData where
  /-- underlying array path -/
  arr : Path
  /-- slice start offset -/
  start : Nat
  /-- slice length -/
  len : Nat

/-- Adapter unpacking `slice_place_holds` into `SliceValData` and `SlicePlaceOut`. -/
private theorem slice_place_res {cs : CtState} {req : SlicePlaceReq} (ct : CtInv cs)
    (h : req.Ok cs) : ∃ sd : SliceValData, SlicePlaceOut cs req sd.arr sd.start sd.len := by
  have ⟨arr, s₀, len₀, spo⟩ := slice_place_holds ct h
  exact ⟨⟨arr, s₀, len₀⟩, spo⟩

/-- Array-base witness for `refBound_slice_arr`. This is data and proof. -/
private structure ArrBase (res : Resolved) where
  /-- array element type -/
  elem : Ty
  /-- array element count -/
  len : Nat
  /-- base address slot -/
  addr : Nat
  /-- byte offset -/
  off : Nat
  /-- resolved place type is the array type -/
  tyEq : res.ty = .arr elem len
  /-- resolved place location is the memory slot and offset -/
  locEq : res.loc = .mem addr off

/-- Slice-base witness for `refBound_slice_slice`. This is data and proof. -/
private structure SliceBase (res : Resolved) where
  /-- exclusivity flag of source slice -/
  ex : Bool
  /-- slice element type -/
  elem : Ty
  /-- pair base slot -/
  slot : Nat
  /-- resolved place type is the slice type -/
  tyEq : res.ty = .slice ex elem
  /-- resolved place location is the pair slot -/
  locEq : res.loc = .pair slot

/-- Array-base branch of `refBound_slice_dispatch`. -/
private theorem refBound_slice_arr {cs : CtState} {q : SliceDispReq cs} (ct : CtInv cs) (hq : q.Ok)
    (b : ArrBase q.res) : ∃ v, RefBoundOut cs q.req v := by
  have htail := hq.tail
  have ev₁ := hq.ev₁
  have ev₂ := hq.ev₂
  have hat₁ := hq.pok.found₁.at_
  have hat₂ := hq.pok.found₂.at_
  rw [b.locEq] at hat₁ hat₂
  obtain ⟨eh₁, hh₁, h1⟩ := hat₁
  obtain ⟨eh₂, hh₂, h2⟩ := hat₂
  obtain ⟨_, gv₁, hl₁⟩ :=
    arr_len_eq (q := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁, q.path, eh₁, b.elem, b.len⟩)
      ⟨ct.inv₁, hh₁, h1.1.trans b.tyEq⟩
  obtain ⟨_, gv₂, hl₂⟩ :=
    arr_len_eq (q := ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂, q.path, eh₂, b.elem, b.len⟩)
      ⟨ct.inv₂, hh₂, h2.1.trans b.tyEq⟩
  simp only [sliceEvalAt, gv₁, hl₁] at ev₁
  simp only [sliceEvalAt, gv₂, hl₂] at ev₂
  split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
  rename_i hcond
  simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
  have ha_lt : b.addr < q.a₁.nextSlot :=
    (hq.pok.found₁.below b.addr (by simp [b.locEq, locSlots])).1
  simp only [b.tyEq, b.locEq] at htail
  have h2' := mPure_bind_ok (freshSlot_bind_ok htail)
  let pub₃ := (((SlotSet.ofDest q.req.low.dest).or (.ofOp q.l)).or (.ofOp q.h)).or (.ofSlot b.addr)
  exact
    refBound_slice_tail ct hq
      ⟨{ q.a₃ with nextSlot := q.a₃.nextSlot + 1 },
        Flat.Stmt.bin q.a₃.nextSlot .add (.slot b.addr) (.imm b.off), b.addr, q.a₃.nextSlot, b.elem,
        _, pub₃.add q.a₃.nextSlot, Nat.lt_of_lt_of_le ha_lt hq.g12.slots, by
        rw [hq.ta.of₁.slots _ ha_lt, hq.ta.of₂.slots _ ha_lt]
        exact hq.pok.memEq _ b.off b.locEq, h2',
        SafeFlatBr.bin_pub (pub := pub₃) (by simp [pub₃]) (by simp), SlotSet.le_add _, by simp,
        Nat.le_succ _, ev₁.symm, ev₂.symm⟩

/-- Slice-base branch of `refBound_slice_dispatch`. -/
private theorem refBound_slice_slice {cs : CtState} {q : SliceDispReq cs} (ct : CtInv cs)
    (hq : q.Ok) (b : SliceBase q.res) : ∃ v, RefBoundOut cs q.req v := by
  have htail := hq.tail
  have ev₁ := hq.ev₁
  have ev₂ := hq.ev₂
  have hat₁ := hq.pok.found₁.at_
  rw [b.locEq] at hat₁
  obtain ⟨hsel, c, hrest⟩ := hat₁
  obtain ⟨hc₁, cplace, cty⟩ := hrest
  simp only [cellPlaceOf, Option.some.injEq] at cplace
  cases hg₁' : cs.st₁.get q.path with
  | none => simp [sliceEvalAt, hg₁'] at ev₁
  | some
    v₁ =>
    obtain ⟨_, spo⟩ :=
      slice_place_res (req := ⟨q.path, c, b.ex, b.elem, b.slot, v₁⟩) ct
        ⟨hsel, hc₁, cplace.symm, cty.trans b.tyEq, hg₁'⟩
    have hv₁ := spo.val₁
    dsimp only at hv₁
    rw [hv₁] at hg₁'
    simp only [sliceEvalAt, hg₁'] at ev₁
    simp only [sliceEvalAt, spo.get₂] at ev₂
    split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
    rename_i hcond
    simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
    have hf_lt : b.slot < cs.alloc.nextSlot :=
      (ct.inv₁.allocated.slots b.slot
          (List.mem_flatMap.2
            ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2, by
              simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
    simp only [b.tyEq, b.locEq] at htail
    let pub₃ :=
      (((SlotSet.ofDest q.req.low.dest).or (.ofOp q.l)).or (.ofOp q.h)).or (.ofSlot b.slot)
    exact
      refBound_slice_tail ct hq
        ⟨q.a₃, Flat.Stmt.skip, b.slot, b.slot, b.elem, _, pub₃,
          Nat.lt_of_lt_of_le hf_lt (hq.gR.trans hq.g12).slots, by
          rw [hq.ta.of₁.slots _ (Nat.lt_of_lt_of_le hf_lt hq.gR.slots),
            hq.ta.of₂.slots _ (Nat.lt_of_lt_of_le hf_lt hq.gR.slots),
            hq.pok.found₁.fresh.slots _ hf_lt, hq.pok.found₂.fresh.slots _ hf_lt]
          exact spo.slotEq, mPure_bind_ok htail, .skip, fun _ h => h, by simp [pub₃], Nat.le_refl _,
          ev₁.symm, ev₂.symm⟩

/-- Array and slice base dispatch for `refBound_slice_sameLeak`. -/
private theorem refBound_slice_dispatch {cs : CtState} {q : SliceDispReq cs} (ct : CtInv cs)
    (hq : q.Ok) : ∃ v, RefBoundOut cs q.req v := by
  have htail := hq.tail
  cases hty : q.res.ty with
  | arr elem n =>
    cases hloc : q.res.loc with
    | mem a o => exact refBound_slice_arr ct hq ⟨elem, n, a, o, hty, hloc⟩
    | _ =>
      simp only [hty, hloc] at htail
      exact (mRefuse_bind_ok htail).elim
  | slice sx elem =>
    cases hloc : q.res.loc with
    | pair f => exact refBound_slice_slice ct hq ⟨sx, elem, f, hty, hloc⟩
    | _ =>
      simp only [hty, hloc] at htail
      exact (mRefuse_bind_ok htail).elim
  | _ =>
    cases hloc : q.res.loc <;>
      ( simp only [hty, hloc] at htail
        exact (mRefuse_bind_ok htail).elim)

/-- Proof-only premises for `refBound_sameLeak` and its initializer helpers. -/
private structure RefBoundInitOk (cs : CtState) (req : RefBoundReq) : Prop where
  /-- execution premises for `req.bound` -/
  base : req.Ok cs
  /-- `refBound` succeeds on `req.bound` -/
  rb : ∃ cell direct, refBound cs.cells req.bound = some (.ok (cell, direct))
  /-- any borrow or slice initializer has a public index path -/
  idxOk :
    ∀ p,
      (req.bound = .borrow false p ∨
          req.bound = .borrow true p ∨ ∃ ex lo hi, req.bound = .slice ex p lo hi) →
        ∃ pl, placeLabel cs.cells p = .ok pl ∧ pl.index = false

/-- Reference-bound slice initializers emit equal leakage traces and identical slice values. -/
private theorem refBound_slice_sameLeak {cs : CtState} {req : RefBoundReq} {ex place lo hi}
    (ct : CtInv cs) (hreq : RefBoundInitOk cs req) (hb : req.bound = .slice ex place lo hi) :
    ∃ v, RefBoundOut cs req v := by
  have hbase := hreq.base
  obtain ⟨_, _, hrb'⟩ := hreq.rb
  rw [hb] at hrb'
  obtain ⟨pl, hpl', hpi⟩ := hreq.idxOk place (.inr (.inr ⟨ex, lo, hi, hb⟩))
  obtain ⟨_, _, hrb1⟩ := exBind_ok (by simpa only [refBound, Option.some.injEq] using hrb')
  obtain ⟨llo, hllo, hrb2⟩ := exBind_ok hrb1
  obtain ⟨lhi, hlhi, hrb3⟩ := exBind_ok hrb2
  split at hrb3
  · simp [LabelCheck.refuse] at hrb3
  rename_i hnb
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnb
  have hlow := hbase.r₁.before.lowered
  rw [hbase.scopeEq, hbase.beforeEq, hb] at hlow
  obtain ⟨r, a₁, hres⟩ := mBind_ok (by simpa only [lowerExp_slice, lowerSlice] using hlow)
  obtain ⟨rl, a₂, hl_ok⟩ := mBind_ok hres.2
  obtain ⟨rh, a₃, hh_ok⟩ := mBind_ok hl_ok.2
  have htyped := hbase.r₁.before.typed
  rw [hb] at htyped
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  obtain ⟨_, _, ht2⟩ := exBind_ok ht1
  obtain ⟨pty, hpty, _⟩ := exBind_ok ht2
  have ev₁ := hbase.r₁.eval
  have ev₂ := hbase.r₂.eval
  simp only [hb, Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : place.resolve .w64 cs.st₁ <;> simp [hp₁] at ev₁
  rename_i path
  cases hlo₁ : lo.evalScalar .w64 cs.st₁.cells .usize <;> simp [hlo₁] at ev₁
  rename_i lv
  cases hhi₁ : hi.evalScalar .w64 cs.st₁.cells .usize <;> simp [hhi₁] at ev₁
  rename_i hv
  have hag : Agrees cs.scope req.chk.ctx := by
    rw [← hbase.scopeEq]
    exact hbase.r₁.before.agrees
  have hrty := resolvePlace_ty hag place hres.1 hpty
  obtain ⟨m₁₀, m₂₀, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨req.chk.ctx, place, r, a₁, r.ty, path⟩) place ct.tick
      ⟨⟨hag, hres.1, by rwa [hrty], (Core.Place.resolve_addSteps _ cs.st₁ 1 place).trans hp₁⟩, rfl,
        viewPlace_of_placeLabel' hpl', hpi⟩
  have hp₂' : place.resolve .w64 cs.st₂ = some path :=
    (Core.Place.resolve_addSteps _ cs.st₂ 1 place).symm.trans pok.resolve₂
  have hlo₂ : lo.evalScalar .w64 cs.st₂.cells .usize = some lv := by
    rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) ct.rel ⟨hllo, hnb.1⟩, hlo₁]
  have hhi₂ : hi.evalScalar .w64 cs.st₂.cells .usize = some hv := by
    rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) ct.rel ⟨hlhi, hnb.2⟩, hhi₁]
  have hg_r := grows_resolvePlace' hres.1
  obtain ⟨states, ta⟩ :=
    twoAtom_pub_reaches (ct.tick.ofFresh hg_r pok.found₁.fresh pok.found₂.fresh)
      ⟨a₂, a₃, req.low.dest, lo, hi, rl.1, rh.1, rl.2, rh.2, .usize, llo, lhi, lv, hv,
        DestAgree.of_onlyFresh (fst₁ := { cs.fst₁ with cost := cs.fst₁.cost + 1 }) (fst₂ :=
          { cs.fst₂ with cost := cs.fst₂.cost + 1 }) hbase.destAgree hg_r pok.found₁.fresh
          pok.found₂.fresh,
        hl_ok.1, hh_ok.1, hllo, hlhi, hnb.1, hnb.2, hlo₁, hhi₁⟩
  simp only [hp₂', hlo₂, hhi₂] at ev₂
  exact
    refBound_slice_dispatch ct (q :=
      ⟨req, ex, place, lo, hi, m₁₀, m₂₀, states, r, a₁, a₃, rl.1, rh.1, rl.2, rh.2, lv, hv, path⟩)
      ⟨hbase, hb, pok, ta, hg_r, (grows_atomOperand' hl_ok.1).trans (grows_atomOperand' hh_ok.1),
        hh_ok.2, ev₁, ev₂⟩

/-- Resolving `.var idx` never produces a memory base slot equal to a `.pair` destination below
`cs.alloc.nextSlot`. -/
private theorem resolvePlace_var_pairDisj {cs : CtState} {idx r mid a o g}
    (hsw : cs.scope.width = .w64) (hres : resolvePlace cs.scope (.var idx) cs.alloc = .ok (r, mid))
    (hloc : r.loc = .mem a o) (hglt : g < cs.alloc.nextSlot) : a ≠ g := by
  simp only [resolvePlace] at hres
  cases hv' : cs.scope.vars[idx]? with
  | none => simp [hv', M.refuse_ok] at hres
  | some vr =>
    simp only [hv'] at hres
    cases hh : vr.home with
    | none =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 (by simpa only [hh] using hres)
      simp at hloc
    | slot _ =>
      rw [hh, hsw] at hres
      simp only [not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hres
      cases hvt : vr.ty <;>
        ( obtain ⟨rfl, _⟩ := M.pure_ok.1 (by simpa only [hvt] using hres)
          simp at hloc)
    | frame
      _ =>
      have h1 :=
        freshSlot_bind_ok (by simpa only [hh, Functor.map, Functor.mapConst, StateT.map] using hres)
      obtain ⟨rfl, _⟩ := M.pure_ok.1 h1
      simp at hloc
      omega

/-- Reference-bound variable reads emit equal leakage traces and identical values. -/
private theorem refBound_read_sameLeak {cs : CtState} {req : RefBoundReq} {idx} (ct : CtInv cs)
    (hreq : RefBoundInitOk cs req) (hb : req.bound = .read (.var idx)) :
    ∃ v, RefBoundOut cs req v := by
  have hbase := hreq.base
  obtain ⟨_, _, hrb'⟩ := hreq.rb
  simp only [hb, refBound] at hrb'
  cases hc' : cs.cells[idx]? with
  | none => simp [hc'] at hrb'
  | some c =>
    simp only [hc'] at hrb'
    split at hrb' <;> simp at hrb'
    rename_i href
    have hlt := (List.getElem?_eq_some_iff.1 hc').1
    have hlt₁ : idx < cs.st₁.cells.length := by
      rw [ct.rel.holds₁.length]
      exact hlt
    have hlt₂ : idx < cs.st₂.cells.length := by
      rw [ct.rel.holds₂.length]
      exact hlt
    have ev₁ := hbase.r₁.eval
    have ev₂ := hbase.r₂.eval
    simp only [hb, Exp.eval, Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
      ct.refAgree idx c hc' href] at ev₁ ev₂
    cases hv : cs.st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
    rename_i v
    have r₁' :
      OneRun
        ⟨cs.pr.run₁, req.low, req.chk, .read (.var idx), cs.st₁, cs.fst₁,
          ⟨.normal v, cs.st₁.tick⟩⟩ := by
      have hr := hbase.r₁
      rwa [hb, ← ev₁] at hr
    have r₂' :
      OneRun
        ⟨cs.pr.run₂, req.low, req.chk, .read (.var idx), cs.st₂, cs.fst₂,
          ⟨.normal v, cs.st₂.tick⟩⟩ := by
      have hr := hbase.r₂
      rwa [hb, ← ev₂] at hr
    refine
      ⟨v,
        read_core_sameLeak ct
          ⟨req.low, req.chk, .var idx, ⟨c.label, false, some (idx, [])⟩,
            ⟨cs.st₁.cells.length - 1 - idx, []⟩, v, v, hbase.scopeEq, hbase.beforeEq, r₁', r₂', by
            simp [viewPlace, viewLabel, hc'], rfl, by simp [Core.Place.resolve, hlt₁],
            hbase.destAgree, fun hres _ hloc hdg =>
            resolvePlace_var_pairDisj ct.inv₁.scopeWidth hres hloc (hbase.destAgree.2 _ hdg)⟩,
        ev₁.symm, ev₂.symm⟩

/-- Reference-bound borrows emit equal leakage traces and identical pointer values. -/
private theorem refBound_borrow_sameLeak {cs : CtState} {req : RefBoundReq} {ex place}
    (ct : CtInv cs) (hreq : RefBoundInitOk cs req) (hb : req.bound = .borrow ex place) :
    ∃ v, RefBoundOut cs req v := by
  have hbase := hreq.base
  obtain ⟨pl, hpl', hpi⟩ := hreq.idxOk place (by cases ex <;> simp [hb])
  have hlow := hbase.r₁.before.lowered
  rw [hbase.scopeEq, hbase.beforeEq, hb] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_borrow, lowerBorrow] using hlow)
  have htail := hres.2
  cases hloc : r.loc <;> try exact (M.refuse_ok.1 (by simpa only [hloc] using htail)).elim
  rename_i a o
  obtain ⟨c, a₂, htd⟩ := mBind_ok (by simpa only [hloc] using htail)
  obtain ⟨hcode, _⟩ := M.pure_ok.1 htd.2
  have htyped := hbase.r₁.before.typed
  rw [hb] at htyped
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  have ev₁ := hbase.r₁.eval
  have ev₂ := hbase.r₂.eval
  simp only [hb, Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : place.resolve .w64 cs.st₁ <;> simp [hp₁] at ev₁
  rename_i path
  have hag_s : Agrees cs.scope req.chk.ctx := by
    rw [← hbase.scopeEq]
    exact hbase.r₁.before.agrees
  let pq : PlaceQuery := ⟨req.chk.ctx, place, r, mid, pty, path⟩
  obtain ⟨m₁, m₂, pok⟩ :=
    resolvePlace_sameLeak (q := pq) place ct.tick
      ⟨⟨hag_s, hres.1, hpty, (Core.Place.resolve_addSteps _ cs.st₁ 1 place).trans hp₁⟩, rfl,
        viewPlace_of_placeLabel' hpl', hpi⟩
  simp only [(Core.Place.resolve_addSteps _ cs.st₂ 1 place).symm.trans pok.resolve₂,
    Option.map_some, Option.some.injEq] at ev₂
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct ⟨hbase.destAgree, grows_resolvePlace' hres.1, pok⟩
  have htd64 :
    Lower.toDest .w64 (.ref ex r.ty) req.low.dest (fun t => .bin t .add (.slot a) (.imm o)) mid =
      .ok (c, a₂) := by
    rw [← ct.inv₁.scopeWidth]
    exact htd.1
  let pub := (SlotSet.ofDest req.low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_toDest (s := ⟨pub, mid, a₂⟩) (req :=
      ⟨.ref ex r.ty, req.low.dest, fun t => .bin t .add (.slot a) (.imm o)⟩)
      ⟨hb_pub, fun _ _ h => by
        dsimp only at h
        simp [pub, h], fun _ => SafeFlatBr.bin_nvl rfl⟩
      htd64
  exact
    ⟨.ref path,
      sameLeak_tick_tail hcode.symm (hbase.r₁.reachesNormal ev₁.symm ct.ctx₁)
        (hbase.r₂.reachesNormal ev₂.symm ct.ctx₂) fun _ _ hr =>
        SameLeak.seq_tail ⟨ct.reach₁ pok.found₁.reach, ct.reach₂ pok.found₂.reach, pok.sameLeak⟩ hr
          fun hr =>
          (hsf.reaches (r := ⟨cs.pr.lctx₁, cs.pr.lctx₂, _, _, _, _⟩) ⟨hag, hr.run₁, hr.run₂⟩).1,
      ev₁.symm, ev₂.symm⟩

/-- Any reference-bound initializer produces equal leakage traces and identical values. -/
private theorem refBound_sameLeak {cs : CtState} {req : RefBoundReq} (ct : CtInv cs)
    (hreq : RefBoundInitOk cs req) : ∃ v, RefBoundOut cs req v := by
  cases hbound : req.bound with
  | atom a =>
    obtain ⟨_, _, hrb'⟩ := hreq.rb
    rw [hbound] at hrb'
    cases a with
    | unit
    | lit _ _ => simp [refBound] at hrb'
    | var idx =>
      simp only [refBound] at hrb'
      cases hc : cs.cells[idx]? with
      | none => simp [hc] at hrb'
      | some c =>
        simp only [hc] at hrb'
        split at hrb' <;> simp at hrb'
        rename_i href
        have hbase := hreq.base
        have ev₁ := hbase.r₁.eval
        have ev₂ := hbase.r₂.eval
        simp only [hbound, Exp.eval, Atom.eval, ct.refAgree idx c hc href] at ev₁ ev₂
        cases hv : cs.st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
        have hlow := hbase.r₁.before.lowered
        rw [hbase.scopeEq, hbase.beforeEq, hbound] at hlow
        exact
          ⟨_,
            sameLeak_of_safeFlat
              ⟨ct, hbase.destAgree, hbase.r₁.execOk ct.ctx₁, hbase.r₂.execOk ct.ctx₂⟩
              (safe_atom_code ct hlow hbase.destAgree),
            ev₁.symm, ev₂.symm⟩
  | read p =>
    cases p with
    | var idx => exact refBound_read_sameLeak ct hreq hbound
    | field _ _
    | index _ _
    | deref _ =>
      obtain ⟨_, _, hrb'⟩ := hreq.rb
      rw [hbound] at hrb'
      simp [refBound] at hrb'
  | borrow ex p => exact refBound_borrow_sameLeak ct hreq hbound
  | slice ex p lo hi => exact refBound_slice_sameLeak ct hreq hbound
  | _ =>
    obtain ⟨_, _, hrb'⟩ := hreq.rb
    rw [hbound] at hrb'
    simp [refBound] at hrb'

/-! ## Structured control flow: `seq`, `ite`, `assign`, `letIn` -/

/-- Paired outcome of allocating a fresh variable's home before evaluating its initializer.
This is proof-only evidence returned by `homeShape_sameLeak`. -/
private structure HomePrep (pr : PairRuns) (scope : Lower.Scope) (a₀ a₁ : Alloc) (nv : Var)
    (hc : Flat.Stmt) (hd : Dest) (fst₁ fst₂ fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- first run executes home setup `hc` to `fstH₁` -/
  r₁ : Reaches pr.lctx₁.ctx hc fst₁ fstH₁
  /-- second run executes home setup `hc` to `fstH₂` -/
  r₂ : Reaches pr.lctx₂.ctx hc fst₂ fstH₂
  /-- home setup produces equal leakage traces -/
  sl : SameLeak pr.lctx₁ pr.lctx₂ hc fst₁ fst₂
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

/-- Data and proof premises for `homeShape_sameLeak`. This is data and proof. -/
private structure HomeShapeIn (cs : CtState) where
  /-- allocator state after allocating the home -/
  a₁ : Alloc
  /-- newly allocated variable descriptor -/
  nv : Var
  /-- home setup statement -/
  hc : Flat.Stmt
  /-- destination into the new home -/
  hd : Dest
  /-- `HomeShape` relation describing the new variable's home -/
  shape : HomeShape cs.scope.width nv.ty cs.alloc nv.home hc hd a₁
  /-- first run's stack block accommodates `a₁` -/
  fits₁ : a₁.dataMax ≤ cs.pr.run₁.dataBytes
  /-- second run's stack block accommodates `a₁` -/
  fits₂ : a₁.dataMax ≤ cs.pr.run₂.dataBytes

/-- Lowering a `HomeShape` preserves leakage and builds `HomePrep` across both runs. -/
private theorem homeShape_sameLeak {cs : CtState} (ct : CtInv cs) (req : HomeShapeIn cs) :
    ∃ fstH₁ fstH₂,
      HomePrep cs.pr cs.scope cs.alloc req.a₁ req.nv req.hc req.hd cs.fst₁ cs.fst₂ fstH₁ fstH₂ := by
  obtain ⟨fstH₁, hr₁, hof₁⟩ :=
    letHome (c := ⟨cs.pr.run₁, cs.scope, cs.alloc, cs.st₁, cs.fst₁⟩) ct.inv₁
      ⟨req.nv, req.hc, req.hd, req.a₁⟩ req.shape req.fits₁
  obtain ⟨fstH₂, hr₂, hof₂⟩ :=
    letHome (c := ⟨cs.pr.run₂, cs.scope, cs.alloc, cs.st₂, cs.fst₂⟩) ct.inv₂
      ⟨req.nv, req.hc, req.hd, req.a₁⟩ req.shape req.fits₂
  have hnc : DestNotCell cs.pr cs.scope req.hd := fun a o heq =>
    ⟨hof₁.2.dest.fresh.1 a (by simp [heq, destSlots]),
      hof₂.2.dest.fresh.1 a (by simp [heq, destSlots])⟩
  have r₁' := ct.reach₁ hr₁
  have r₂' := ct.reach₂ hr₂
  have aux :
    ∀ {ty home hc hd a₁},
      HomeShape cs.scope.width ty cs.alloc home hc hd a₁ →
        Reaches cs.pr.lctx₁.ctx hc cs.fst₁ fstH₁ →
        Reaches cs.pr.lctx₂.ctx hc cs.fst₂ fstH₂ →
        SameLeak cs.pr.lctx₁ cs.pr.lctx₂ hc cs.fst₁ cs.fst₂ ∧ DestAgree a₁ hd fstH₁ fstH₂ := by
    intro ty home hc hd a₁ shape hr₁' hr₂'
    have skipSl : hc = .skip → SameLeak cs.pr.lctx₁ cs.pr.lctx₂ hc cs.fst₁ cs.fst₂ := fun hskip =>
      by
      subst hskip
      exact
        (SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) (r :=
            ⟨cs.pr.lctx₁, cs.pr.lctx₂, _, _, _, _⟩) .skip
            ⟨⟨ct.dataAddrEq, fun _ => False.elim⟩, hr₁', hr₂'⟩).1
    cases shape with
    | none _
    | slot _ _ => exact ⟨skipSl rfl, DestAgree.nonMem (by simp) (by simp)⟩
    | wide hwide =>
      exfalso
      rw [ct.inv₁.scopeWidth] at hwide
      exact absurd hwide (by simp [not_isWide_w64])
    | pair _ _ _ =>
      exact
        ⟨skipSl rfl,
          ⟨by rintro _ _ ⟨⟩, fun g hg => by
            cases hg
            dsimp only
            omega⟩⟩
    | frame _ a _ _
      _ =>
      obtain ⟨sl, hag⟩ :=
        SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) (r :=
          ⟨cs.pr.lctx₁, cs.pr.lctx₂, _, _, _, _⟩) .frameAddr
          ⟨⟨ct.dataAddrEq, fun _ => False.elim⟩, hr₁', hr₂'⟩
      exact
        ⟨sl,
          ⟨fun _ _ heq => by
            cases heq
            exact
              ⟨hag.2 a.nextSlot (by simp), by
                dsimp only
                omega⟩,
            by rintro _ ⟨⟩⟩⟩
  obtain ⟨sl, hdA⟩ := aux req.shape r₁' r₂'
  exact ⟨fstH₁, fstH₂, r₁', r₂', sl, hof₁.1, hof₂.1, hof₁.2, hof₂.2, hdA, hnc⟩

/-- Paired Flat states and fuel witnesses produced by `prepIntoHome`. This is data. -/
private structure PrepHomeStates where
  /-- first Flat state after running home setup -/
  fstH₁ : Flat.State 64
  /-- second Flat state after running home setup -/
  fstH₂ : Flat.State 64
  /-- fuel witness for first initializer execution -/
  f₁P : Nat
  /-- fuel witness for second initializer execution -/
  f₂P : Nat

/-- Inputs for `prepIntoHome`. This is data. -/
private structure PrepHomeReq where
  /-- initializer expression evaluated into the fresh home -/
  part : Exp
  /-- allocator state before home setup -/
  a₀ : Alloc
  /-- allocator state after home setup -/
  aPart : Alloc
  /-- allocator state after lowering `part` -/
  aEnd : Alloc
  /-- fresh variable descriptor -/
  nv : Var
  /-- home setup statement -/
  hc : Flat.Stmt
  /-- lowered initializer statement -/
  partCode : Flat.Stmt
  /-- destination into the fresh home -/
  hdH : Dest
  /-- checked type of `part` -/
  tyP : Option Ty
  /-- live variable levels after `part` -/
  liveP : List Nat
  /-- first Core outcome of `part` -/
  outP₁ : Core.Outcome
  /-- second Core outcome of `part` -/
  outP₂ : Core.Outcome

/-- Proof-only premises for `prepIntoHome`. -/
private structure PrepHomeReq.Ok {pe e} (g : ExpCtx pe e) (q : PrepHomeReq) : Prop where
  /-- allocator grows from `g.low.before` to `q.a₀` -/
  g₀ : Alloc.Grows g.low.before q.a₀
  /-- allocator grows across home setup -/
  gH : Alloc.Grows q.a₀ q.aPart
  /-- first run fits `q.aPart` -/
  fitsH₁ : q.aPart.dataMax ≤ pe.run₁.dataBytes
  /-- second run fits `q.aPart` -/
  fitsH₂ : q.aPart.dataMax ≤ pe.run₂.dataBytes
  /-- first run fits `q.aEnd` -/
  fitsP₁ : q.aEnd.dataMax ≤ pe.run₁.dataBytes
  /-- second run fits `q.aEnd` -/
  fitsP₂ : q.aEnd.dataMax ≤ pe.run₂.dataBytes
  /-- first run work fits `q.aEnd` -/
  workP₁ : q.aEnd.work ≤ pe.run₁.work
  /-- second run work fits `q.aEnd` -/
  workP₂ : q.aEnd.work ≤ pe.run₂.work
  /-- home shape for `q.nv` -/
  shape : HomeShape g.low.scope.width q.nv.ty q.a₀ q.nv.home q.hc q.hdH q.aPart
  /-- lowering `q.part` succeeds -/
  partOk : lowerExp g.low.scope q.part q.hdH q.aPart = .ok (q.partCode, q.aEnd)
  /-- typing `q.part` succeeds -/
  typedP : Check.typeOf g.chk.ctx q.part = .ok q.tyP
  /-- initializer type matches `q.nv.ty` -/
  tyIs : ∀ t', q.tyP = some t' → t' = q.nv.ty
  /-- borrow-checking `q.part` succeeds -/
  borrowP : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans q.liveP q.part = .ok x
  /-- call, extern, and syscall sites of `q.part` lie within `e` -/
  swP : SitesWithin q.part e
  /-- first Core evaluation of `q.part` -/
  hev₁ : q.part.eval pe.run₁.core g.st₁.tick = some q.outP₁
  /-- second Core evaluation of `q.part` -/
  hev₂ : q.part.eval pe.run₂.core g.st₂.tick = some q.outP₂
  /-- visits during `q.part` are visits during `e` -/
  hv :
    ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core q.part st.tick → v ∈ Borrow.NoAlias.visits run.core e st

/-- Paired result of preparing a fresh home and pre-charging `run.work` for an initializer `part`.
This is proof-only evidence returned by `prepIntoHome`. -/
private structure PrepHomeOut {pe e} (g : ExpCtx pe e) (q : PrepHomeReq) (s : PrepHomeStates) :
    Prop where
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns g.low.scope q.a₀ q.aPart q.nv q.hc q.hdH
      { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } s.fstH₁
      s.fstH₂
  /-- paired invariant ready to run `q.part` -/
  ctP :
    CtInv
      ⟨pe.toPairRuns, g.cells, g.low.scope, q.aPart, g.st₁.tick, g.st₂.tick,
        { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work },
        { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work }⟩
  /-- first `OneRun` for `q.part` -/
  rP₁ :
    OneRun
      ⟨pe.run₁, ⟨g.low.scope, q.hdH, q.aPart, q.aEnd, q.partCode⟩,
        ⟨g.chk.ctx, q.tyP, g.chk.loans, q.liveP⟩, q.part, g.st₁.tick,
        { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work }, q.outP₁⟩
  /-- second `OneRun` for `q.part` -/
  rP₂ :
    OneRun
      ⟨pe.run₂, ⟨g.low.scope, q.hdH, q.aPart, q.aEnd, q.partCode⟩,
        ⟨g.chk.ctx, q.tyP, g.chk.loans, q.liveP⟩, q.part, g.st₂.tick,
        { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work }, q.outP₂⟩
  /-- first simulation finish for `q.part` -/
  fin₁ :
    Finish pe.run₁ g.low.scope q.aPart q.tyP q.hdH
      { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work } q.outP₁
      (Flat.exec pe.run₁.flat s.f₁P q.partCode { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work })
  /-- second simulation finish for `q.part` -/
  fin₂ :
    Finish pe.run₂ g.low.scope q.aPart q.tyP q.hdH
      { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work } q.outP₂
      (Flat.exec pe.run₂.flat s.f₂P q.partCode { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work })

/-- Preparing a fresh home for `q.nv` yields both `OneRun`s and `Finish`es for `q.part`. -/
private theorem prepIntoHome {pe e} {g : ExpCtx pe e} {q : PrepHomeReq} (hg : g.Ok) (hq : q.Ok g) :
    ∃ s : PrepHomeStates, PrepHomeOut g q s := by
  have ct₀ := hg.ct.tick.ofFresh hq.g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fstH₁, fstH₂, hp⟩ :=
    homeShape_sameLeak ct₀ ⟨q.aPart, q.nv, q.hc, q.hdH, hq.shape, hq.fitsH₁, hq.fitsH₂⟩
  have ctP :=
    hg.ct.tick.update (cs' :=
      ⟨pe.toPairRuns, g.cells, g.low.scope, q.aPart, g.st₁.tick, g.st₂.tick,
        { fstH₁ with cost := fstH₁.cost + pe.run₁.work },
        { fstH₂ with cost := fstH₂.cost + pe.run₂.work }⟩)
      ⟨rfl,
        ((hp.of₁.inv ct₀.inv₁).realloc (ct₀.inv₁.allocated.grow hq.gH)).withCost (cost :=
          fstH₁.cost + pe.run₁.work)
          (by
            have hc1 := hp.of₁.cost
            rw [hc1]
            exact charge_le hg.r₁.before.inv.cost (Nat.le_refl _)),
        ((hp.of₂.inv ct₀.inv₂).realloc (ct₀.inv₂.allocated.grow hq.gH)).withCost (cost :=
          fstH₂.cost + pe.run₂.work)
          (by
            have hc2 := hp.of₂.cost
            rw [hc2]
            exact charge_le hg.r₂.before.inv.cost (Nat.le_refl _)),
        hg.ct.rel.tick, hg.ct.tick.refAgree⟩
  have rP₁ :=
    hg.r₁.sub (rs' :=
      ⟨pe.run₁, ⟨g.low.scope, q.hdH, q.aPart, q.aEnd, q.partCode⟩,
        ⟨g.chk.ctx, q.tyP, g.chk.loans, q.liveP⟩, q.part, g.st₁.tick,
        { fstH₁ with cost := fstH₁.cost + pe.run₁.work }, q.outP₁⟩)
      ⟨rfl, hq.partOk, hq.fitsP₁, hq.workP₁, hq.typedP, hq.borrowP, hg.r₁.before.agrees, hq.swP,
        ctP.inv₁, fun t' ht => by
        rw [hq.tyIs t' ht]
        exact ⟨hp.lh₁.dest.1, hp.lh₁.dest.2, hp.lh₁.dest.3, hp.lh₁.dest.4⟩, hq.hev₁, hq.hv⟩
  have rP₂ :=
    hg.r₂.sub (rs' :=
      ⟨pe.run₂, ⟨g.low.scope, q.hdH, q.aPart, q.aEnd, q.partCode⟩,
        ⟨g.chk.ctx, q.tyP, g.chk.loans, q.liveP⟩, q.part, g.st₂.tick,
        { fstH₂ with cost := fstH₂.cost + pe.run₂.work }, q.outP₂⟩)
      ⟨rfl, hq.partOk, hq.fitsP₂, hq.workP₂, hq.typedP, hq.borrowP, hg.r₂.before.agrees, hq.swP,
        ctP.inv₂, fun t' ht => by
        rw [hq.tyIs t' ht]
        exact ⟨hp.lh₂.dest.1, hp.lh₂.dest.2, hp.lh₂.dest.3, hp.lh₂.dest.4⟩, hq.hev₂, hq.hv⟩
  obtain ⟨f₁P, fin₁P⟩ := rP₁.finish
  obtain ⟨f₂P, fin₂P⟩ := rP₂.finish
  exact ⟨⟨fstH₁, fstH₂, f₁P, f₂P⟩, hp, ctP, rP₁, rP₂, fin₁P, fin₂P⟩

/-- Shared stage data for `.seq e₁ e₂` after `e₁` finishes. This is data. -/
private structure SeqStage where
  /-- constant-time check output for `e₁` -/
  o₁' : LabelCheck.Out
  /-- constant-time check output for `e₂` -/
  o₂' : LabelCheck.Out
  /-- allocator state between `e₁` and `e₂` -/
  m₁ : Alloc
  /-- lowered code for `e₁` -/
  c₁ : Flat.Stmt
  /-- lowered code for `e₂` -/
  c₂ : Flat.Stmt
  /-- checked type of `e₁` -/
  ty₁ : Option Ty
  /-- first Core outcome of `e₁` -/
  out₁' : Core.Outcome
  /-- second Core outcome of `e₁` -/
  out₂' : Core.Outcome
  /-- first fuel witness for `c₁` -/
  f₁ : Nat
  /-- second fuel witness for `c₁` -/
  f₂ : Nat
  /-- borrow-check result for `e₂` -/
  rb : List Borrow.Target

/-- Proof-only premises for `seq_after_fst` and `seq_normal_sameLeak`. -/
private structure SeqStage.Ok {pe e₁ e₂} (g : ExpCtx pe (.seq e₁ e₂)) (sq : SeqStage) : Prop where
  /-- induction hypothesis for `e₂` -/
  ih₂ : SameLeakHyp pe e₂
  /-- allocator grows across `e₁` -/
  g₁ : Alloc.Grows g.low.before sq.m₁
  /-- lowering `e₂` succeeds -/
  h2 : lowerExp g.low.scope e₂ g.low.dest sq.m₁ = .ok (sq.c₂, g.low.after)
  /-- lowered code decomposes as `[tick 1, c₁, c₂]` -/
  hcode : seqs [.tick 1, sq.c₁, sq.c₂] = g.low.code
  /-- typing `e₁` succeeds -/
  typed₁ : Check.typeOf g.chk.ctx e₁ = .ok sq.ty₁
  /-- borrow-checking `e₂` succeeds -/
  borrow₂ : Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter e₂ = .ok sq.rb
  /-- first Core evaluation of `e₁` -/
  hev₁ : e₁.eval pe.run₁.core g.st₁.tick = some sq.out₁'
  /-- second Core evaluation of `e₁` -/
  hev₂ : e₁.eval pe.run₂.core g.st₂.tick = some sq.out₂'
  /-- first Flat finish of `c₁` -/
  fin₁ :
    Finish pe.run₁ g.low.scope g.low.before sq.ty₁ .none { g.fst₁ with cost := g.fst₁.cost + 1 }
      sq.out₁' (Flat.exec pe.run₁.flat sq.f₁ sq.c₁ { g.fst₁ with cost := g.fst₁.cost + 1 })
  /-- second Flat finish of `c₁` -/
  fin₂ :
    Finish pe.run₂ g.low.scope g.low.before sq.ty₁ .none { g.fst₂ with cost := g.fst₂.cost + 1 }
      sq.out₂' (Flat.exec pe.run₂.flat sq.f₂ sq.c₁ { g.fst₂ with cost := g.fst₂.cost + 1 })
  /-- Core lockstep relation on `e₁` -/
  hlk : LabelSound.Lock ⟨pe.lctx₁.labels, g.retTree⟩ g.cells sq.o₁' sq.out₁' sq.out₂'
  /-- constant-time label check succeeds on `e₁` -/
  ho₁ : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₁ = .ok sq.o₁'
  /-- reference cells agree after `e₁` -/
  href₁ : RefAgree g.cells sq.out₁'.state sq.out₂'.state
  /-- `c₁` emits equal Flat leakage traces -/
  sl₁ :
    SameLeak pe.lctx₁ pe.lctx₂ sq.c₁ { g.fst₁ with cost := g.fst₁.cost + 1 }
      { g.fst₂ with cost := g.fst₂.cost + 1 }
  /-- constant-time label check succeeds on `e₂` -/
  ho₂ : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = .ok sq.o₂'
  /-- constant-time lowering check succeeds on `e₂` -/
  hl₂ : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = true

/-- Paired normal Core outcomes unpacked with named fields. This mixes data and proof evidence. -/
private structure NormalPair (o₁ o₂ : Core.Outcome) where
  /-- first result value -/
  v₁ : Val
  /-- first resulting Core state -/
  st₁ : Core.State
  /-- second result value -/
  v₂ : Val
  /-- second resulting Core state -/
  st₂ : Core.State
  /-- first outcome equals `.normal v₁, st₁` -/
  eq₁ : o₁ = ⟨.normal v₁, st₁⟩
  /-- second outcome equals `.normal v₂, st₂` -/
  eq₂ : o₂ = ⟨.normal v₂, st₂⟩

/-- Normal termination of `e₁` in `.seq e₁ e₂` implies `Check.typeOf ctx e₂ = .ok ty`. -/
private theorem seq_snd_typed {pe e₁ e₂} {g : ExpCtx pe (.seq e₁ e₂)} {sq : SeqStage} (hg : g.Ok)
    (hsq : sq.Ok g) (np : NormalPair sq.out₁' sq.out₂') :
    Check.typeOf g.chk.ctx e₂ = .ok g.chk.ty := by
  have fin₁ := hsq.fin₁
  rw [np.eq₁] at fin₁
  obtain ⟨ty₁', typed₁', hseq_ty⟩ :=
    exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  rw [hsq.typed₁, Except.ok.injEq] at typed₁'
  subst typed₁'
  obtain ⟨_, fn₁⟩ :=
    finish_normal_inv
      ⟨pe.run₁, g.low.scope, g.low.before, sq.ty₁, .none, { g.fst₁ with cost := g.fst₁.cost + 1 }⟩
      fin₁
  have fin₁' := fin₁
  rw [fn₁.eq] at fin₁'
  obtain ⟨t₁, ht₁, _⟩ := fin₁'.2.1
  rw [ht₁] at hseq_ty
  dsimp only at hseq_ty
  split at hseq_ty
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hseq_ty
  exact hseq_ty

/-- Visits during `e₂` after `e₁` finishes normally are visits during `.seq e₁ e₂`. -/
private theorem seq_snd_visits {run : Run .w64} {e₁ e₂ : Exp} {st st' : Core.State} {v : Val}
    (he : e₁.eval run.core st.tick = some ⟨.normal v, st'⟩) :
    ∀ x ∈ Borrow.NoAlias.visits run.core e₂ st',
      x ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st :=
  fun _ mv => by
  rw [Borrow.NoAlias.visits.eq_def]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))

/-- Normal continuation of `.seq e₁ e₂` once `e₁` evaluates normally. -/
private theorem seq_normal_sameLeak {pe e₁ e₂} {g : ExpCtx pe (.seq e₁ e₂)} {sq : SeqStage}
    (hg : g.Ok) (hsq : sq.Ok g) (np : NormalPair sq.out₁' sq.out₂') : g.Goal := by
  have hev₁ := hsq.hev₁
  have hev₂ := hsq.hev₂
  have fin₁ := hsq.fin₁
  have fin₂ := hsq.fin₂
  rw [np.eq₁] at hev₁ fin₁
  rw [np.eq₂] at hev₂ fin₂
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  obtain ⟨fst₁', fn₁⟩ :=
    finish_normal_inv
      ⟨pe.run₁, g.low.scope, g.low.before, sq.ty₁, .none, { g.fst₁ with cost := g.fst₁.cost + 1 }⟩
      fin₁
  obtain ⟨fst₂', fn₂⟩ :=
    finish_normal_inv
      ⟨pe.run₂, g.low.scope, g.low.before, sq.ty₁, .none, { g.fst₂ with cost := g.fst₂.cost + 1 }⟩
      fin₂
  have hty₂ := seq_snd_typed hg hsq np
  have sw₂ : SitesWithin e₂ (.seq e₁ e₂) := by sites_within
  have ct₂ :=
    hg.ct.update (cs' := ⟨pe.toPairRuns, g.cells, g.low.scope, sq.m₁, np.st₁, np.st₂, fst₁', fst₂'⟩)
      ⟨rfl, fn₁.inv.realloc (hg.ct.inv₁.allocated.grow hsq.g₁),
        fn₂.inv.realloc (hg.ct.inv₂.allocated.grow hsq.g₁), by
        simpa [np.eq₁, np.eq₂] using hsq.hlk.rel, by simpa [np.eq₁, np.eq₂] using hsq.href₁⟩
  obtain ⟨href₂, sl₂⟩ :=
    hsq.ih₂
      ⟨g.retTree, g.cells, sq.o₂', ⟨g.low.scope, g.low.dest, sq.m₁, g.low.after, sq.c₂⟩, g.chk,
        np.st₁, np.st₂, fst₁', fst₂', g.out₁, g.out₂⟩
      ⟨ct₂, hg.rctx.sub fun s sg m => sw₂.1 (s, sg) m,
        hg.r₁.sub
          ⟨rfl, hsq.h2, hg.r₁.before.fits, hg.r₁.before.workFits, hty₂, ⟨_, hsq.borrow₂⟩,
            hg.r₁.before.agrees, sw₂, ct₂.inv₁, fun t ht =>
            ((hg.r₁.before.dest t ht).keep (Keeps.tick.then fn₁.keeps.weaken) hsq.g₁).1, ev₁,
            seq_snd_visits hev₁⟩,
        hg.r₂.sub
          ⟨rfl, hsq.h2, hg.r₂.before.fits, hg.r₂.before.workFits, hty₂, ⟨_, hsq.borrow₂⟩,
            hg.r₂.before.agrees, sw₂, ct₂.inv₂, fun t ht =>
            ((hg.r₂.before.dest t ht).keep (Keeps.tick.then fn₂.keeps.weaken) hsq.g₁).1, ev₂,
            seq_snd_visits hev₂⟩,
        hsq.ho₂, hsq.hl₂,
        destAgree_of_keeps
          ⟨g.low.before, sq.m₁, none, .none, g.low.dest, g.fst₁, g.fst₂, fst₁', fst₂', hg.hd,
            hg.hnc, hsq.g₁, Keeps.tick.then fn₁.keeps.weaken, Keeps.tick.then fn₂.keeps.weaken, by
            simp [destWrites]⟩,
        hg.hnc⟩
  exact
    ⟨href₂, by
      rw [← hsq.hcode]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal ⟨hg.ct.reach₁ ⟨sq.f₁, fn₁.eq⟩, hg.ct.reach₂ ⟨sq.f₂, fn₂.eq⟩, hsq.sl₁⟩
            sl₂)⟩

/-- After `e₁` finishes in `.seq e₁ e₂`, control either continues to `e₂` or stops early. -/
private theorem seq_after_fst {pe e₁ e₂} {g : ExpCtx pe (.seq e₁ e₂)} {sq : SeqStage} (hg : g.Ok)
    (hsq : sq.Ok g) : g.Goal := by
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hsq.hev₁, hsq.hev₂] at ev₁ ev₂
  have hag := hsq.hlk.agree (ctCheck_exit_false' hsq.ho₁)
  cases ho₁ : sq.out₁' with
  | mk sig₁ st₁' =>
    cases ho₂ : sq.out₂' with
    | mk sig₂ st₂' =>
      rw [ho₁] at ev₁ hag
      rw [ho₂] at ev₂ hag
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ => exact seq_normal_sameLeak hg hsq ⟨v₁, st₁', v₂, st₂', ho₁, ho₂⟩
        | _ => simp [LabelSound.Agree] at hag
      | brk
      | cont
      | ret _ =>
        have fin₁ := hsq.fin₁
        have fin₂ := hsq.fin₂
        have href₁ := hsq.href₁
        rw [ho₁] at fin₁ href₁
        rw [ho₂] at fin₂ href₁
        have hst :=
          stop_sameLeak_of_lock
            ⟨g.low.before, sq.ty₁, .none, sq.c₁, sq.c₂, st₁', st₂',
              { g.fst₁ with cost := g.fst₁.cost + 1 }, { g.fst₂ with cost := g.fst₂.cost + 1 }, _,
              sig₂, sq.f₁, sq.f₂, hg.ct.ctx₁, hg.ct.ctx₂, ⟨_, _, hag⟩, fun _ => by simp, by
              simp only [Option.some.injEq] at ev₁
              exact congrArg Core.Outcome.state ev₁.symm, by
              cases sig₂ with
              | normal _ => simp [LabelSound.Agree] at hag
              | brk
              | cont
              | ret _ =>
                simp only [Option.some.injEq] at ev₂
                exact congrArg Core.Outcome.state ev₂.symm,
              fin₁, fin₂, href₁, hsq.sl₁⟩
        exact
          ⟨hst.1, by
            rw [← hsq.hcode]
            exact SameLeak.tick_seq hst.2⟩

/-- Sequencing `.seq e₁ e₂` preserves `RefAgree` and `SameLeak`. -/
private theorem seq_sameLeak {pe : PairEnv} {e₁ e₂ : Exp} (ih₁ : SameLeakHyp pe e₁)
    (ih₂ : SameLeakHyp pe e₂) : SameLeakHyp pe (.seq e₁ e₂) := fun g hg => by
  obtain ⟨c₁, m₁, h1⟩ := mBind_ok (by simpa only [lowerExp_seq] using hg.r₁.before.lowered)
  obtain ⟨c₂, a₂, h2⟩ := mBind_ok h1.2
  obtain ⟨hcode, ha₂⟩ := M.pure_ok.1 h2.2
  have h2' : lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after) := by
    rw [← ha₂]
    exact h2.1
  have g₁ := grows_lowerExp' h1.1
  have g₂ := grows_lowerExp' h2'
  obtain ⟨ty₁, typed₁, _⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, borrow₁, borrow₂⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨o₁', ho₁, hrest⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  simp only [ctCheck_exit_false' ho₁, Bool.or_false] at hrest
  obtain ⟨o₂', ho₂, _⟩ := bind_eq_ok hrest
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : e₁.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  rename_i out₁'
  cases hev₂ : e₁.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i out₂'
  have sw₁ : SitesWithin e₁ (.seq e₁ e₂) := by sites_within
  have hv₁ :
    ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core e₁ st.tick →
        v ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st :=
    fun _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)
  let low₁ : Lowered := ⟨g.low.scope, .none, g.low.before, m₁, c₁⟩
  let chk₁ : Checked :=
    ⟨g.chk.ctx, ty₁, g.chk.loans, g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx e₂⟩
  have r1₁ :=
    hg.r₁.sub (rs' :=
      ⟨pe.run₁, low₁, chk₁, e₁, g.st₁.tick, { g.fst₁ with cost := g.fst₁.cost + 1 }, out₁'⟩)
      ⟨rfl, h1.1, Nat.le_trans g₂.size hg.r₁.before.fits,
        Nat.le_trans g₂.work hg.r₁.before.workFits, typed₁, ⟨_, borrow₁⟩, hg.r₁.before.agrees, sw₁,
        hg.r₁.before.inv.tick, fun _ _ => destOk_none, hev₁, hv₁⟩
  have r1₂ :=
    hg.r₂.sub (rs' :=
      ⟨pe.run₂, low₁, chk₁, e₁, g.st₂.tick, { g.fst₂ with cost := g.fst₂.cost + 1 }, out₂'⟩)
      ⟨rfl, h1.1, Nat.le_trans g₂.size hg.r₂.before.fits,
        Nat.le_trans g₂.work hg.r₂.before.workFits, typed₁, ⟨_, borrow₁⟩, hg.r₂.before.agrees, sw₁,
        hg.r₂.before.inv.tick, fun _ _ => destOk_none, hev₂, hv₁⟩
  let g₁ctx : ExpCtx pe e₁ :=
    ⟨g.retTree, g.cells, o₁', low₁, chk₁, g.st₁.tick, g.st₂.tick,
      { g.fst₁ with cost := g.fst₁.cost + 1 }, { g.fst₂ with cost := g.fst₂.cost + 1 }, out₁',
      out₂'⟩
  obtain ⟨href₁, sl₁⟩ :=
    ih₁ g₁ctx
      ⟨hg.ct.tick, hg.rctx.sub fun s sg m => sw₁.1 (s, sg) m, r1₁, r1₂, ho₁, hlowOk.1,
        DestAgree.nonMem (by simp) (by simp), fun _ _ h => by cases h⟩
  obtain ⟨f₁, fin₁⟩ := r1₁.finish
  obtain ⟨f₂, fin₂⟩ := r1₂.finish
  have hlk :=
    hg.rctx.lock
      ⟨g.retTree, g.cells, o₁', g.st₁.tick, g.st₂.tick, out₁', out₂', ho₁, hg.ct.rel.tick,
        r1₁.typed, r1₂.typed, fun s sg m => sw₁.1 (s, sg) m, hev₁, hev₂⟩
  exact
    seq_after_fst (sq := ⟨o₁', o₂', m₁, c₁, c₂, ty₁, out₁', out₂', f₁, f₂, _⟩) hg
      ⟨ih₂, g₁, h2', hcode, typed₁, borrow₂, hev₁, hev₂, fin₁, fin₂, hlk, ho₁, href₁, sl₁, ho₂,
        hlowOk.2⟩

/-- Visits during either selected branch of `.ite cond tExp eExp` are visits of the conditional. -/
private theorem ite_branch_visits {run : Run .w64} {cond tExp eExp branch st b}
    (hw : run.core.width = .w64) (hc : cond.evalScalar .w64 st.cells .bool = some b)
    (hbool : b = 0 ∨ b = 1) (hbr : branch = if b = 0 then eExp else tExp) :
    ∀ v ∈ Borrow.NoAlias.visits run.core branch st.tick,
      v ∈ Borrow.NoAlias.visits run.core (.ite cond tExp eExp) st := by
  intro _ mv
  rw [Borrow.NoAlias.visits.eq_def]
  rcases hbool with rfl | rfl <;>
    ( simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hbr
      subst hbr
      exact List.mem_cons_of_mem _ (by simp [hw, hc, mv]))

/-- Data and proof premises for `ite_branch_sameLeak`. This is data and proof. -/
private structure IteBranchIn {pe cond tExp eExp} (g : ExpCtx pe (.ite cond tExp eExp)) where
  /-- evaluated boolean condition value -/
  b : Nat
  /-- allocator state after condition -/
  m₁ : Alloc
  /-- allocator state after `tExp` -/
  m₂ : Alloc
  /-- lowered condition code -/
  cC : Flat.Stmt
  /-- lowered then-branch code -/
  tc : Flat.Stmt
  /-- lowered else-branch code -/
  ec : Flat.Stmt
  /-- lowered condition operand -/
  op : Flat.Operand
  /-- condition label tree -/
  lc : LabelTree
  /-- checked type of `tExp` -/
  tyT : Option Ty
  /-- checked type of `eExp` -/
  tyE : Option Ty
  /-- first Flat state after condition -/
  fst₁' : Flat.State 64
  /-- second Flat state after condition -/
  fst₂' : Flat.State 64
  /-- constant-time check output for `tExp` -/
  oT : LabelCheck.Out
  /-- constant-time check output for `eExp` -/
  oE : LabelCheck.Out
  /-- induction hypothesis for `tExp` -/
  ihT : SameLeakHyp pe tExp
  /-- induction hypothesis for `eExp` -/
  ihE : SameLeakHyp pe eExp
  /-- allocator grows across condition -/
  gC : Alloc.Grows g.low.before m₁
  /-- lowering `tExp` succeeds -/
  hT : lowerExp g.low.scope tExp g.low.dest m₁ = .ok (tc, m₂)
  /-- lowering `eExp` succeeds -/
  hE : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after)
  /-- lowered code decomposes as `[tick 1, cC, ite op tc ec]` -/
  hcode : seqs [.tick 1, cC, .ite op tc ec] = g.low.code
  /-- typing `tExp` succeeds -/
  typedT : Check.typeOf g.chk.ctx tExp = .ok tyT
  /-- typing `eExp` succeeds -/
  typedE : Check.typeOf g.chk.ctx eExp = .ok tyE
  /-- `tExp` type agrees with `g.chk.ty` -/
  bothT : ∀ t, tyT = some t → g.chk.ty = some t
  /-- `eExp` type agrees with `g.chk.ty` -/
  bothE : ∀ t, tyE = some t → g.chk.ty = some t
  /-- borrow-checking `tExp` succeeds -/
  bT : ∃ rT, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter tExp = .ok rT
  /-- borrow-checking `eExp` succeeds -/
  bE : ∃ rE, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter eExp = .ok rE
  /-- constant-time check succeeds for `tExp` -/
  hoT : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false tExp = .ok oT
  /-- constant-time check succeeds for `eExp` -/
  hoE : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false eExp = .ok oE
  /-- first condition evaluation produces `b` -/
  hc₁ : cond.evalScalar .w64 g.st₁.cells .bool = some b
  /-- second condition evaluation produces `b` -/
  hc₂ : cond.evalScalar .w64 g.st₂.cells .bool = some b
  /-- public condition lowering output -/
  aout : AtomPubOut g.ctState.tick ⟨cond, cC, op, m₁, lc, .bool, b⟩ fst₁' fst₂'

/-- Branch dispatch for `.ite cond tExp eExp` once the public boolean `q.b` is evaluated. -/
private theorem ite_branch_sameLeak {pe cond tExp eExp} {g : ExpCtx pe (.ite cond tExp eExp)}
    (hg : g.Ok) (q : IteBranchIn g) : g.Goal := by
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂, q.hc₁, q.hc₂] at ev₁ ev₂
  by_cases hb0 : q.b = 0
  · simp only [hb0] at ev₁ ev₂
    obtain ⟨href, slE⟩ :=
      runBranch hg
        ⟨q.oE, eExp, q.m₂, g.low.after, q.ec, q.tyE, q.fst₁', q.fst₂', g.out₁, g.out₂,
          q.gC.trans (grows_lowerExp' q.hT), Alloc.Grows.refl _, q.aout.fresh₁, q.aout.fresh₂,
          q.ihE, q.hE, q.typedE, q.bothE, q.bE, by sites_within, ev₁, ev₂,
          ite_branch_visits hg.ct.inv₁.runOk.coreWidth q.hc₁ (.inl hb0) (by simp [hb0]),
          ite_branch_visits hg.ct.inv₂.runOk.coreWidth q.hc₂ (.inl hb0) (by simp [hb0]), q.hoE,
          hlowOk.2⟩
    exact
      ⟨href, by
        rw [← q.hcode]
        exact
          SameLeak.tick_seq
            (SameLeak.seq_normal ⟨q.aout.reach₁, q.aout.reach₂, q.aout.sameLeak⟩
              (SameLeak.ite_false
                (by
                  rw [q.aout.word₁, hb0]
                  dsimp only
                  decide)
                (by
                  rw [q.aout.word₂, hb0]
                  dsimp only
                  decide)
                slE))⟩
  · have hb1 : q.b = 1 := by
      have := hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval q.hc₁)
      simp [Scalar.size] at this
      omega
    simp only [hb1] at ev₁ ev₂
    obtain ⟨href, slT⟩ :=
      runBranch hg
        ⟨q.oT, tExp, q.m₁, q.m₂, q.tc, q.tyT, q.fst₁', q.fst₂', g.out₁, g.out₂, q.gC,
          grows_lowerExp' q.hE, q.aout.fresh₁, q.aout.fresh₂, q.ihT, q.hT, q.typedT, q.bothT, q.bT,
          by sites_within, ev₁, ev₂,
          ite_branch_visits hg.ct.inv₁.runOk.coreWidth q.hc₁ (.inr hb1) (by simp [hb1]),
          ite_branch_visits hg.ct.inv₂.runOk.coreWidth q.hc₂ (.inr hb1) (by simp [hb1]), q.hoT,
          hlowOk.1⟩
    exact
      ⟨href, by
        rw [← q.hcode]
        exact
          SameLeak.tick_seq
            (SameLeak.seq_normal ⟨q.aout.reach₁, q.aout.reach₂, q.aout.sameLeak⟩
              (SameLeak.ite_true
                (by
                  rw [q.aout.word₁, hb1]
                  dsimp only
                  decide)
                (by
                  rw [q.aout.word₂, hb1]
                  dsimp only
                  decide)
                slT))⟩

/-- Conditionals `.ite cond tExp eExp` preserve `RefAgree` and `SameLeak`. -/
private theorem ite_sameLeak {pe : PairEnv} {cond : Atom} {tExp eExp : Exp}
    (ihT : SameLeakHyp pe tExp) (ihE : SameLeakHyp pe eExp) :
    SameLeakHyp pe (.ite cond tExp eExp) := fun g hg => by
  obtain ⟨rC, m₁, hC⟩ := mBind_ok (by simpa only [lowerExp_ite] using hg.r₁.before.lowered)
  rcases rC with ⟨cC, op⟩
  obtain ⟨tc, m₂, hT⟩ := mBind_ok hC.2
  obtain ⟨ec, aE, hE⟩ := mBind_ok hT.2
  obtain ⟨hcode, haE⟩ := M.pure_ok.1 hE.2
  have hE' : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after) := by
    rw [← haE]
    exact hE.1
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨tyT, typedT, ht2⟩ := exBind_ok ht1
  obtain ⟨tyE, typedE, joined⟩ := exBind_ok ht2
  have both := join_some joined
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨rT, bT, hb2⟩ := exBind_ok hb1
  obtain ⟨rE, bE, _⟩ := exBind_ok hb2
  obtain ⟨lc, hlc, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨oT, hoT, hchk2⟩ := exBind_ok hchk
  obtain ⟨oE, hoE, _⟩ := exBind_ok hchk2
  have ev₁ := hg.r₁.eval
  simp only [Exp.eval, hg.width₁] at ev₁
  cases hc₁ : cond.evalScalar .w64 g.st₁.cells .bool <;> simp [hc₁] at ev₁
  rename_i b
  have hlc0 : lc.isSecret = false := Bool.eq_false_iff.2 hns
  have hc₂ : cond.evalScalar .w64 g.st₂.cells .bool = some b := by
    rw [← Rel.atom_scalar (q := ⟨.w64, cond, lc⟩) hg.ct.rel ⟨hlc, hlc0⟩, hc₁]
  obtain ⟨fst₁', fst₂', aout⟩ :=
    atomOperand_pub_eq (req := ⟨cond, cC, op, m₁, lc, .bool, b⟩) hg.ct.tick
      ⟨hC.1, hlc, hlc0, Atom.evalScalar_eval hc₁⟩
  exact
    ite_branch_sameLeak hg
      ⟨b, m₁, m₂, cC, tc, ec, op, lc, tyT, tyE, fst₁', fst₂', oT, oE, ihT, ihE,
        grows_atomOperand' hC.1, hT.1, hE', hcode, typedT, typedE, both.1, both.2, ⟨rT, bT⟩,
        ⟨rE, bE⟩, hoT, hoE, hc₁, hc₂, aout⟩

/-- Shared post-RHS stage data for `.assign p rhs`. This is data. -/
private structure AssignStage where
  /-- constant-time check output for `rhs` -/
  oR : LabelCheck.Out
  /-- checked type of place `p` -/
  tyP : Ty
  /-- home of temporary holding `rhs` -/
  home : Home
  /-- checked type of `rhs` -/
  tyR : Option Ty
  /-- allocator state after initial place check -/
  a₁ : Alloc
  /-- allocator state after temporary home setup -/
  a₂ : Alloc
  /-- allocator state after lowering `rhs` -/
  a₃ : Alloc
  /-- allocator state after resolving target place `p` -/
  a₄ : Alloc
  /-- temporary home setup statement -/
  tc : Flat.Stmt
  /-- lowered `rhs` statement -/
  c : Flat.Stmt
  /-- final copy statement -/
  cc : Flat.Stmt
  /-- temporary destination -/
  td : Dest
  /-- temporary source -/
  ts : Src
  /-- resolved target place -/
  res : Resolved
  /-- label of target place `p` -/
  pl : PlaceLabel
  /-- first Core outcome of `rhs` -/
  outR₁ : Core.Outcome
  /-- second Core outcome of `rhs` -/
  outR₂ : Core.Outcome
  /-- intermediate Flat states and fuels from `prepIntoHome` -/
  ps : PrepHomeStates
  /-- live variable levels after `rhs` -/
  liveR : List Nat

/-- Proof-only premises for `assign_after_rhs` and `assign_normal_sameLeak`. -/
private structure AssignStage.Ok {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (asg : AssignStage) :
    Prop where
  /-- allocator grows across initial place check -/
  g₁ : Alloc.Grows g.low.before asg.a₁
  /-- allocator grows across temporary home setup -/
  g₂ : Alloc.Grows asg.a₁ asg.a₂
  /-- allocator grows across `rhs` -/
  g₃ : Alloc.Grows asg.a₂ asg.a₃
  /-- allocator grows across target place resolution -/
  g₄ : Alloc.Grows asg.a₃ asg.a₄
  /-- lowered code decomposes as `[tick 1, tc, c, res.code, cc]` -/
  hcode : seqs [.tick 1, asg.tc, asg.c, asg.res.code, asg.cc] = g.low.code
  /-- place type-checks to `asg.tyP` -/
  typedP : Check.placeTy g.chk.ctx p = .ok asg.tyP
  /-- temporary source matches temporary destination -/
  srcIs : TempSrc g.low.scope.width asg.tyP asg.td asg.ts
  /-- target place resolution lowering equation -/
  rOk : resolvePlace g.low.scope p asg.a₃ = .ok (asg.res, asg.a₄)
  /-- final copy lowering equation -/
  ccOk :
    copy g.low.scope.width asg.res.ty asg.ts asg.res.loc.dest asg.a₄ = .ok (asg.cc, g.low.after)
  /-- target place label succeeds -/
  hpl : placeLabel g.cells p = .ok asg.pl
  /-- target place index path is public -/
  hpi : asg.pl.index = false
  /-- first Core evaluation of `rhs` -/
  hev₁ : rhs.eval pe.run₁.core g.st₁.tick = some asg.outR₁
  /-- second Core evaluation of `rhs` -/
  hev₂ : rhs.eval pe.run₂.core g.st₂.tick = some asg.outR₂
  /-- prepared home and `rhs` runs from `prepIntoHome` -/
  po :
    PrepHomeOut g
      ⟨rhs, asg.a₁, asg.a₂, asg.a₃, ⟨asg.tyP, asg.home, true⟩, asg.tc, asg.c, asg.td, asg.tyR,
        asg.liveR, asg.outR₁, asg.outR₂⟩
      asg.ps
  /-- constant-time label check succeeds for `rhs` -/
  hoR : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false rhs = .ok asg.oR
  /-- Core lockstep relation on `rhs` -/
  hlk : LabelSound.Lock ⟨pe.lctx₁.labels, g.retTree⟩ g.cells asg.oR asg.outR₁ asg.outR₂
  /-- reference cells agree after `rhs` -/
  hrefR : RefAgree g.cells asg.outR₁.state asg.outR₂.state
  /-- `rhs` emits equal Flat leakage traces -/
  slR :
    SameLeak pe.lctx₁ pe.lctx₂ asg.c { asg.ps.fstH₁ with cost := asg.ps.fstH₁.cost + pe.run₁.work }
      { asg.ps.fstH₂ with cost := asg.ps.fstH₂.cost + pe.run₂.work }

/-- Normal `rhs` outcome paired with the resolved target path for `assign_post_rhs`. This is
data and proof. -/
private structure AssignNormTarget (p : Core.Place) (asg : AssignStage) where
  /-- paired normal `rhs` outcomes -/
  np : NormalPair asg.outR₁ asg.outR₂
  /-- resolved target Core path -/
  path : Path
  /-- `p` resolves to `path` in `np.st₁` -/
  hp₁ : p.resolve .w64 np.st₁ = some path

/-- Paired post-`rhs` states and place-resolution evidence for `assign_normal_sameLeak`. This is
data and proof. -/
private structure AssignPostRhs {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (asg : AssignStage)
    (nt : AssignNormTarget p asg) where
  /-- first Flat state after `rhs` -/
  fstR₁ : Flat.State 64
  /-- second Flat state after `rhs` -/
  fstR₂ : Flat.State 64
  /-- first Flat state after `resolvePlace` -/
  fstP₁ : Flat.State 64
  /-- second Flat state after `resolvePlace` -/
  fstP₂ : Flat.State 64
  /-- first `rhs` normal finish evidence -/
  fn₁ :
    FinishNormal ⟨pe.run₁, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₁⟩ fstR₁ nt.np.v₁
      nt.np.st₁ (Flat.exec pe.run₁.flat asg.ps.f₁P asg.c asg.ps.fstH₁)
  /-- second `rhs` normal finish evidence -/
  fn₂ :
    FinishNormal ⟨pe.run₂, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₂⟩ fstR₂ nt.np.v₂
      nt.np.st₂ (Flat.exec pe.run₂.flat asg.ps.f₂P asg.c asg.ps.fstH₂)
  /-- place-resolution leakage equivalence -/
  pok :
    PlaceOk ⟨pe.toPairRuns, g.cells, g.low.scope, asg.a₃, nt.np.st₁, nt.np.st₂, fstR₁, fstR₂⟩
      ⟨g.chk.ctx, p, asg.res, asg.a₄, asg.tyP, nt.path⟩ fstP₁ fstP₂
  /-- `FrameAgree` on temporary destination and resolved place before the copy -/
  hagP : FrameAgree ((SlotSet.ofDest asg.td).or (.ofLoc asg.res.loc)) fstP₁ fstP₂
  /-- destination agreement on `asg.td` after `resolvePlace` -/
  hdP : DestAgree asg.a₄ asg.td fstP₁ fstP₂

/-- A normal `rhs` outcome and resolved target path yield `AssignPostRhs`. -/
private theorem assign_post_rhs {pe p rhs} {g : ExpCtx pe (.assign p rhs)} {asg : AssignStage}
    (hg : g.Ok) (ha : asg.Ok g) (nt : AssignNormTarget p asg) :
    Nonempty (AssignPostRhs g asg nt) := by
  have fin₁R' :=
    finish_uncharge_exec ⟨pe.run₁, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₁⟩ ha.po.fin₁
  have fin₂R' :=
    finish_uncharge_exec ⟨pe.run₂, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₂⟩ ha.po.fin₂
  rw [nt.np.eq₁] at fin₁R'
  rw [nt.np.eq₂] at fin₂R'
  obtain ⟨fstR₁, fn₁⟩ :=
    finish_normal_inv ⟨pe.run₁, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₁⟩ fin₁R'
  obtain ⟨fstR₂, fn₂⟩ :=
    finish_normal_inv ⟨pe.run₂, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₂⟩ fin₂R'
  have g13 := ha.g₁.trans (ha.g₂.trans ha.g₃)
  have ctR' :=
    hg.ct.update (cs' :=
      ⟨pe.toPairRuns, g.cells, g.low.scope, asg.a₃, nt.np.st₁, nt.np.st₂, fstR₁, fstR₂⟩)
      ⟨rfl, fn₁.inv.realloc (hg.ct.inv₁.allocated.grow g13),
        fn₂.inv.realloc (hg.ct.inv₂.allocated.grow g13), by
        simpa [nt.np.eq₁, nt.np.eq₂] using ha.hlk.rel, by
        simpa [nt.np.eq₁, nt.np.eq₂] using ha.hrefR⟩
  obtain ⟨fstP₁, fstP₂, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨g.chk.ctx, p, asg.res, asg.a₄, asg.tyP, nt.path⟩) p ctR'
      ⟨⟨hg.r₁.before.agrees, ha.rOk, ha.typedP, nt.hp₁⟩, rfl, viewPlace_of_placeLabel' ha.hpl,
        ha.hpi⟩
  have hdP :=
    (destAgree_of_keeps
          ⟨asg.a₂, asg.a₃, asg.tyR, asg.td, asg.td, asg.ps.fstH₁, asg.ps.fstH₂, fstR₁, fstR₂,
            ha.po.hp.hdA, ha.po.hp.hnc, ha.g₃, fn₁.keeps, fn₂.keeps, fun a o heq => by
            simp [heq, destWrites]⟩).of_onlyFresh
      ha.g₄ pok.found₁.fresh pok.found₂.fresh
  have hdaP :=
    pok.found₁.fresh.dataAddr.trans (ctR'.dataAddrEq.trans pok.found₂.fresh.dataAddr.symm)
  have hagP : FrameAgree ((SlotSet.ofDest asg.td).or (.ofLoc asg.res.loc)) fstP₁ fstP₂ :=
    (hdP.frameAgree hdaP).or
      ⟨hdaP, fun _ hk => by
        cases hloc : asg.res.loc <;> simp [hloc] at hk
        subst hk
        exact pok.memEq _ _ hloc⟩
  exact ⟨⟨fstR₁, fstR₂, fstP₁, fstP₂, fn₁, fn₂, pok, hagP, hdP⟩⟩

/-- The final copy statement in an assignment `.assign p rhs` is `SafeFlat`. -/
private theorem assign_copy_safe {pe p rhs g asg nt}
    (post : AssignPostRhs (pe := pe) (p := p) (rhs := rhs) g asg nt) (hg : g.Ok) (ha : asg.Ok g) :
    ∃ postSet, SafeFlat ((SlotSet.ofDest asg.td).or (.ofLoc asg.res.loc)) asg.cc postSet := by
  have hts_mem : ∀ a o, asg.ts = .mem a o → asg.td = .mem a o := fun a o hs => by
    rcases ha.srcIs with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      rw [h2] at hs <;>
      cases hs
    exact h1
  let pub := (SlotSet.ofDest asg.td).or (.ofLoc asg.res.loc)
  have hbP : pub.Bounded asg.a₄.nextSlot := fun k hk =>
    hk.elim (post.hdP.bounded k) fun hk' => by
      cases hloc : asg.res.loc <;> simp [hloc] at hk'
      subst hk'
      exact (post.pok.found₁.below _ (by simp [hloc, locSlots])).1
  have hcc := ha.ccOk
  rw [hg.ct.inv₁.scopeWidth] at hcc
  exact
    ⟨_,
      safe_copy (s := ⟨pub, asg.a₄, g.low.after⟩) (req := ⟨asg.res.ty, asg.ts, asg.res.loc.dest⟩)
        ⟨hbP, fun a o hs => by
          dsimp only at hs
          simp [pub, hts_mem a o hs], fun _ _ hdp => by
          dsimp only at hdp
          cases hloc : asg.res.loc <;> simp [hloc, Loc.dest] at hdp
          simp [pub, hloc, hdp.1], fun a o g' hs hdp => by
          dsimp only at hs hdp
          have ha_ge := ha.po.hp.lh₁.slotsAbove a (by simp [hts_mem a o hs, destSlots])
          cases hloc : asg.res.loc <;> simp [hloc, Loc.dest] at hdp
          cases hdp
          have hat := post.pok.found₁.at_
          rw [hloc] at hat
          obtain ⟨_, c', hrest⟩ := hat
          have hc' := hrest.1
          have cplace := hrest.2.1
          simp only [cellPlaceOf, Option.some.injEq] at cplace
          have hslot :=
            (hg.ct.inv₁.allocated.slots g'
                (List.mem_flatMap.2
                  ⟨c', List.mem_of_getElem? (cellAt_index hc').2, by
                    simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
          dsimp only [ExpCtx.ctState] at ha_ge hslot
          have := ha.g₁.slots
          omega⟩
        hcc⟩

/-- Normal continuation of `.assign p rhs` once the right-hand side finishes normally. -/
private theorem assign_normal_sameLeak {pe p rhs} {g : ExpCtx pe (.assign p rhs)}
    {asg : AssignStage} (hg : g.Ok) (ha : asg.Ok g) (np : NormalPair asg.outR₁ asg.outR₂) :
    g.Goal := by
  have hw₁ : pe.run₁.core.width = .w64 := hg.ct.inv₁.runOk.coreWidth
  have hw₂ : pe.run₂.core.width = .w64 := hg.ct.inv₂.runOk.coreWidth
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, ha.hev₁, ha.hev₂, np.eq₁, np.eq₂, hw₁, hw₂] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 np.st₁ <;> simp [hp₁] at ev₁
  rename_i path
  obtain ⟨post⟩ := assign_post_rhs hg ha ⟨np, path, hp₁⟩
  obtain ⟨_, hcc_sf⟩ := assign_copy_safe post hg ha
  obtain ⟨st₁', hset₁, hout₁⟩ := ev₁
  simp only [post.pok.resolve₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨st₂', hset₂, hout₂⟩ := ev₂
  have hrefR : RefAgree g.cells np.st₁ np.st₂ := by simpa [np.eq₁, np.eq₂] using ha.hrefR
  have hrelR : LabelSound.Rel ⟨pe.lctx₁.labels, g.cells⟩ np.st₁ np.st₂ := by
    simpa [np.eq₁, np.eq₂] using ha.hlk.rel
  refine
    ⟨by
      rw [← hout₁, ← hout₂]
      exact
        hrefR.of_keepsRefs
          (set_keeps_refs
            ⟨hrelR.holds₁, ⟨_, hrelR.holds₁.resolve (q := ⟨.w64, p, _, path⟩) ⟨ha.hpl, hp₁⟩⟩⟩ hset₁)
          (set_keeps_refs
            ⟨hrelR.holds₂,
              ⟨_, hrelR.holds₂.resolve (q := ⟨.w64, p, _, path⟩) ⟨ha.hpl, post.pok.resolve₂⟩⟩⟩
            hset₂),
      sameLeak_tick_tail ha.hcode.symm (hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁)
        (hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂) fun _ _ hr =>
        SameLeak.seq_tail ⟨ha.po.hp.r₁, ha.po.hp.r₂, ha.po.hp.sl⟩ hr fun hr =>
          SameLeak.seq_tail
            ⟨hg.ct.reach₁ ⟨asg.ps.f₁P, post.fn₁.eq⟩, hg.ct.reach₂ ⟨asg.ps.f₂P, post.fn₂.eq⟩,
              ha.slR.uncharge⟩
            hr fun hr =>
            SameLeak.seq_tail
              ⟨hg.ct.reach₁ post.pok.found₁.reach, hg.ct.reach₂ post.pok.found₂.reach,
                post.pok.sameLeak⟩
              hr fun hr =>
              (hcc_sf.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩)
                  ⟨post.hagP, hr.run₁, hr.run₂⟩).1⟩

/-- After `rhs` finishes in `.assign p rhs`, execution either stores to `p` or propagates early
exit. -/
private theorem assign_after_rhs {pe p rhs} {g : ExpCtx pe (.assign p rhs)} {asg : AssignStage}
    (hg : g.Ok) (ha : asg.Ok g) : g.Goal := by
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, ha.hev₁, ha.hev₂] at ev₁ ev₂
  have hag := ha.hlk.agree (ctCheck_exit_false' ha.hoR)
  cases ho₁ : asg.outR₁ with
  | mk sig₁ stR₁ =>
    cases ho₂ : asg.outR₂ with
    | mk sig₂ stR₂ =>
      rw [ho₁] at ev₁ hag
      rw [ho₂] at ev₂ hag
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ => exact assign_normal_sameLeak hg ha ⟨v₁, stR₁, v₂, stR₂, ho₁, ho₂⟩
        | _ => simp [LabelSound.Agree] at hag
      | brk
      | cont
      | ret
        _ =>
        have fin₁R' :=
          finish_uncharge_exec ⟨pe.run₁, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₁⟩
            ha.po.fin₁
        have fin₂R' :=
          finish_uncharge_exec ⟨pe.run₂, g.low.scope, asg.a₂, asg.tyR, asg.td, asg.ps.fstH₂⟩
            ha.po.fin₂
        have hrefR := ha.hrefR
        rw [ho₁] at fin₁R' hrefR
        rw [ho₂] at fin₂R' hrefR
        have hst :=
          stop_sameLeak_of_lock
            ⟨asg.a₂, asg.tyR, asg.td, asg.c, seqs [asg.res.code, asg.cc], stR₁, stR₂, asg.ps.fstH₁,
              asg.ps.fstH₂, _, sig₂, asg.ps.f₁P, asg.ps.f₂P, hg.ct.ctx₁, hg.ct.ctx₂, ⟨_, _, hag⟩,
              fun _ => by simp, by
              simp only [Option.some.injEq] at ev₁
              exact congrArg Core.Outcome.state ev₁.symm, by
              cases sig₂ with
              | normal _ => simp [LabelSound.Agree] at hag
              | brk
              | cont
              | ret _ =>
                simp only [Option.some.injEq] at ev₂
                exact congrArg Core.Outcome.state ev₂.symm,
              fin₁R', fin₂R', hrefR, ha.slR.uncharge⟩
        exact
          ⟨hst.1, by
            rw [← ha.hcode]
            exact
              SameLeak.tick_seq (SameLeak.seq_normal ⟨ha.po.hp.r₁, ha.po.hp.r₂, ha.po.hp.sl⟩ hst.2)⟩

/-- Named bundle wrapping `typed_assign`'s existential output. This is proof-only evidence. -/
private structure AssignTypedOut (ctx : Check.Ctx) (p : Core.Place) (rhs : Exp) (ty : Option Ty)
    (t : Ty) (tyR : Option Ty) : Prop where
  /-- place type-checks to `t` -/
  typedP : Check.placeTy ctx p = .ok t
  /-- right-hand side type-checks to `tyR` -/
  typedR : Check.typeOf ctx rhs = .ok tyR
  /-- a normal right-hand side has type `t` and gives unit type -/
  someR : ∀ t', tyR = some t' → t' = t ∧ ty = some .unit

/-- Adapter unpacking `typed_assign` into `AssignTypedOut`. -/
private theorem typed_assign_out {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    ∃ t tyR, AssignTypedOut ctx p rhs ty t tyR := by
  have ⟨_, t, tyR, typedP, _, typedR, _, someR⟩ := typed_assign h
  exact ⟨t, tyR, typedP, typedR, someR⟩

/-- Assignments `.assign p rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem assign_sameLeak {pe : PairEnv} {p : Core.Place} {rhs : Exp}
    (ihR : SameLeakHyp pe rhs) : SameLeakHyp pe (.assign p rhs) := fun g hg => by
  obtain ⟨r₀, a₁, r₀Ok⟩ := mBind_ok (by simpa only [lowerExp_assign] using hg.r₁.before.lowered)
  obtain ⟨rt, a₂, tempOk⟩ := mBind_ok r₀Ok.2
  rcases rt with ⟨tc, td, ts⟩
  obtain ⟨c, a₃, cOk⟩ := mBind_ok tempOk.2
  obtain ⟨r, a₄, rOk⟩ := mBind_ok cOk.2
  obtain ⟨cc, a₅, ccOk⟩ := mBind_ok rOk.2
  obtain ⟨hcode, ha₅⟩ := M.pure_ok.1 ccOk.2
  have ccOk' : copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after) := by
    rw [← ha₅]
    exact ccOk.1
  obtain ⟨t, tyR, hta⟩ := typed_assign_out hg.r₁.before.typed
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, borrowR, _⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨oR, hoR, hchk1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨pl, hpl, hchk2⟩ := exBind_ok hchk1
  split at hchk2
  · simp [LabelCheck.refuse] at hchk2
  rename_i hi
  have g₁ := grows_resolvePlace' r₀Ok.1
  have g₂ := grows_tempFor' tempOk.1
  have g₃ := grows_lowerExp' cOk.1
  have g₄ := grows_resolvePlace' rOk.1
  have g₅ :=
    grows_copy'
      (by
        rw [← hg.ct.inv₁.scopeWidth]
        exact ccOk')
  obtain ⟨home, shape, srcIs⟩ :=
    tempFor_shape (ty := t) ⟨tc, td, ts, a₂⟩
      (by
        rw [← resolvePlace_ty hg.r₁.before.agrees p r₀Ok.1 hta.typedP]
        exact tempOk.1)
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : rhs.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  rename_i outR₁
  cases hev₂ : rhs.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i outR₂
  have swR : SitesWithin rhs (.assign p rhs) := by sites_within
  let preq : PrepHomeReq :=
    ⟨rhs, a₁, a₂, a₃, ⟨t, home, true⟩, tc, c, td, tyR,
      g.chk.liveAfter ++ Borrow.placeLevels g.chk.ctx p, outR₁, outR₂⟩
  obtain ⟨ps, po⟩ :=
    prepIntoHome (q := preq) hg
      ⟨g₁, g₂, Nat.le_trans (g₃.trans (g₄.trans g₅)).size hg.r₁.before.fits,
        Nat.le_trans (g₃.trans (g₄.trans g₅)).size hg.r₂.before.fits,
        Nat.le_trans (g₄.trans g₅).size hg.r₁.before.fits,
        Nat.le_trans (g₄.trans g₅).size hg.r₂.before.fits,
        Nat.le_trans (g₄.trans g₅).work hg.r₁.before.workFits,
        Nat.le_trans (g₄.trans g₅).work hg.r₂.before.workFits, shape, cOk.1, hta.typedR,
        fun t' ht => (hta.someR t' ht).1, ⟨_, borrowR⟩, swR, hev₁, hev₂, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ mv⟩
  let gR : ExpCtx pe rhs :=
    ⟨g.retTree, g.cells, oR, ⟨g.low.scope, td, a₂, a₃, c⟩,
      ⟨g.chk.ctx, tyR, g.chk.loans, g.chk.liveAfter ++ Borrow.placeLevels g.chk.ctx p⟩, g.st₁.tick,
      g.st₂.tick, { ps.fstH₁ with cost := ps.fstH₁.cost + pe.run₁.work },
      { ps.fstH₂ with cost := ps.fstH₂.cost + pe.run₂.work }, outR₁, outR₂⟩
  obtain ⟨hrefR, slR_c⟩ :=
    ihR gR
      ⟨po.ctP, hg.rctx.sub fun s sg m => swR.1 (s, sg) m, po.rP₁, po.rP₂, hoR, hg.hlow, po.hp.hdA,
        po.hp.hnc⟩
  have hlk :=
    hg.rctx.lock
      ⟨g.retTree, g.cells, oR, g.st₁.tick, g.st₂.tick, outR₁, outR₂, hoR, hg.ct.rel.tick,
        po.rP₁.typed, po.rP₂.typed, fun s sg m => swR.1 (s, sg) m, hev₁, hev₂⟩
  exact
    assign_after_rhs (asg :=
      ⟨oR, t, home, tyR, a₁, a₂, a₃, a₄, tc, c, cc, td, ts, r, pl, outR₁, outR₂, ps,
        g.chk.liveAfter ++ Borrow.placeLevels g.chk.ctx p⟩)
      hg
      ⟨g₁, g₂, g₃, g₄, hcode, hta.typedP, srcIs, rOk.1, ccOk', hpl, Bool.eq_false_iff.2 hi, hev₁,
        hev₂, po, hoR, hlk, hrefR, slR_c⟩

/-- `retryLetTree` only raises labels, so `ValAgree` is preserved across retries. -/
private theorem letIn_retry_mono {f : LabelTree → LabelCheck.Result Out} {n : Nat} {tr : LabelTree}
    {u₁ u₂ : Val} (h : ValAgree tr u₁ u₂) : ValAgree (retryLetTree f n tr) u₁ u₂ := by
  induction n generalizing tr with
  | zero => exact h
  | succ _ ih =>
    simp only [retryLetTree]
    cases hf : f tr with
    | ok _ => exact h
    | error e =>
      cases e with
      | refuse _ => exact h
      | raise i sel need =>
        cases i with
        | succ _ => exact h
        | zero =>
          by_cases heq : tr.raiseAt sel need = tr <;> simp only [heq, ↓reduceIte]
          · exact h
          · exact ih (ValAgree.mono (LabelTree.le_raiseAt _ _ _) h)

/-- Constant-time check facts unpacked for a reference-bound `.letIn`. This is proof-only
evidence. -/
private structure LetRefBoundOut (lscope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (bound body : Exp) (cell : LabelCheck.Cell) (ctOut : Out) : Prop where
  /-- body passes `ctCheck` with `cell` pushed -/
  chkBody : LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut
  /-- any borrow or slice initializer has a public index path -/
  idxOk :
    ∀ p,
      (bound = .borrow false p ∨ bound = .borrow true p ∨ ∃ ex lo hi, bound = .slice ex p lo hi) →
        ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false
  /-- body passes `ctLowerOk` with `cell` pushed -/
  lowBody : ctLowerOk lscope (cell :: cells) false body = true

/-- Constant-time check premises for a reference-bound `.letIn` unpack into `LetRefBoundOut`. -/
private theorem letIn_refBound_ok {lscope cells ty bound body cell ctOut}
    (hrb : ∃ direct, refBound cells bound = some (.ok (cell, direct)))
    (hchk : LabelCheck.ctCheck lscope cells false (.letIn ty bound body) = .ok ctOut)
    (hlowOk : ctLowerOk lscope cells false (.letIn ty bound body) = true) :
    LetRefBoundOut lscope cells bound body cell ctOut := by
  obtain ⟨direct, hrb⟩ := hrb
  have hchkBody : LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut := by
    simp only [LabelCheck.ctCheck, LabelCheck.checkLetRef, hrb, bind, Except.bind] at hchk
    cases hbd : LabelCheck.ctCheck lscope (cell :: cells) false body with
    | ok _ =>
      simp [unbind, hbd] at hchk
      rw [hchk]
    | error e =>
      cases e with
      | refuse _ => simp [unbind, hbd] at hchk
      | raise idx _ _ =>
        cases idx <;> (try cases direct) <;> simp [unbind, hbd, LabelCheck.refuse] at hchk
  refine ⟨hchkBody, ?_, ?_⟩
  · cases bound with
    | borrow ex p
    | slice ex p _ _ =>
      cases ex <;>
        ( dsimp only [ctLowerOk] at hlowOk
          rw [hrb] at hlowOk
          cases hpl : placeLabel cells p with
          | error _ => simp [hpl] at hlowOk
          | ok pl =>
            simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
            intro _ hp
            rcases hp with h' | h' | ⟨_, _, _, h'⟩ <;> cases h' <;> exact ⟨pl, hpl, hlowOk.1⟩)
    | _ => rintro _ (h' | h' | ⟨_, _, _, h'⟩) <;> cases h'
  · cases bound with
    | borrow ex p
    | slice ex p _ _ =>
      cases ex <;>
        ( dsimp only [ctLowerOk] at hlowOk
          rw [hrb] at hlowOk
          cases hpl : placeLabel cells p with
          | error _ => simp [hpl] at hlowOk
          | ok pl =>
            simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
            exact hlowOk.2)
    | _ =>
      dsimp only [ctLowerOk] at hlowOk
      rw [hrb] at hlowOk
      exact hlowOk

/-- Shared `letIn` lowering and evaluation data for `letIn_runBody`, `letIn_free_branch`, and
`letIn_refBound_branch`. This is data. -/
private structure LetCtx (pe : PairEnv) (ty : Ty) (bound body : Exp) where
  /-- ambient expression context for the `letIn` expression -/
  g : ExpCtx pe (.letIn ty bound body)
  /-- allocator state after home setup -/
  aBound : Alloc
  /-- allocator state after lowering `bound` -/
  aBody : Alloc
  /-- allocator state after lowering `body` -/
  aAfter : Alloc
  /-- home setup statement -/
  hc : Flat.Stmt
  /-- lowered initializer statement -/
  boundCode : Flat.Stmt
  /-- lowered body statement -/
  bodyCode : Flat.Stmt
  /-- allocated home of the new local variable -/
  vhome : Home
  /-- destination into the new local variable's home -/
  hdH : Dest
  /-- checked type of `bound` -/
  tyB : Option Ty
  /-- first Core outcome of `bound` -/
  outB₁ : Core.Outcome
  /-- second Core outcome of `bound` -/
  outB₂ : Core.Outcome
  /-- intermediate Flat states and fuels from `prepIntoHome` -/
  ps : PrepHomeStates
  /-- borrow-checker loan list after `bound` -/
  loansB : List Borrow.Loan

/-- Proof-only lowering and evaluation invariants for `LetCtx`. -/
private structure LetCtx.Ok {pe ty bound body} (lc : LetCtx pe ty bound body) : Prop where
  /-- ambient expression context is valid -/
  gok : lc.g.Ok
  /-- induction hypothesis for `body` -/
  ihBody : SameLeakHyp pe body
  /-- `g.low.code` decomposes into `[tick 1, hc, boundCode, bodyCode]` -/
  hcode : seqs [.tick 1, lc.hc, lc.boundCode, lc.bodyCode] = lc.g.low.code
  /-- allocator grows across home setup -/
  gH : Alloc.Grows lc.g.low.before lc.aBound
  /-- allocator grows across `bound` -/
  gB : Alloc.Grows lc.aBound lc.aBody
  /-- first run's data fits `aAfter` -/
  fits₁ : lc.aAfter.dataMax ≤ pe.run₁.dataBytes
  /-- second run's data fits `aAfter` -/
  fits₂ : lc.aAfter.dataMax ≤ pe.run₂.dataBytes
  /-- first run's work fits `aAfter` -/
  work₁ : lc.aAfter.work ≤ pe.run₁.work
  /-- second run's work fits `aAfter` -/
  work₂ : lc.aAfter.work ≤ pe.run₂.work
  /-- typing of `body` once `bound` produces a value -/
  someB :
    ∀ t',
      lc.tyB = some t' → t' = ty ∧ Check.typeOf (lc.g.chk.ctx.push ty .local) body = .ok lc.g.chk.ty
  /-- borrow-checking succeeds for `body` -/
  borrowBody :
    ∃ rB, Borrow.borrowExp (lc.g.chk.ctx.push ty .local) lc.loansB lc.g.chk.liveAfter body = .ok rB
  /-- lowered `body` code -/
  bodyOk :
    lowerExp (lc.g.low.scope.push ⟨ty, lc.vhome, true⟩) body lc.g.low.dest lc.aBody =
      .ok (lc.bodyCode, lc.aAfter)
  /-- first Core evaluation of `bound` -/
  hev₁ : bound.eval pe.run₁.core lc.g.st₁.tick = some lc.outB₁
  /-- second Core evaluation of `bound` -/
  hev₂ : bound.eval pe.run₂.core lc.g.st₂.tick = some lc.outB₂
  /-- prepared home and initializer runs from `prepIntoHome` -/
  po :
    PrepHomeOut lc.g
      ⟨bound, lc.g.low.before, lc.aBound, lc.aBody, ⟨ty, lc.vhome, true⟩, lc.hc, lc.boundCode,
        lc.hdH, lc.tyB, lc.g.chk.liveAfter ++ Borrow.usedLevels (lc.g.chk.ctx.push ty .local) body,
        lc.outB₁, lc.outB₂⟩
      lc.ps

/-- Per-run initializer completion data and proofs extending `LetCtx`. This is data and proof. -/
private structure LetBoundRun {pe ty bound body} (lc : LetCtx pe ty bound body) (rs : RunSpec) where
  /-- Core state after initializer -/
  stB : Core.State
  /-- Flat state after home setup -/
  fstH : Flat.State 64
  /-- Flat state after initializer -/
  fstB : Flat.State 64
  /-- Core value produced by initializer -/
  val : Val
  /-- fuel witness for initializer -/
  fB : Nat
  /-- run lowers `lc.g.low` -/
  lowEq : rs.low = lc.g.low
  /-- run checks `lc.g.chk` -/
  chkEq : rs.chk = lc.g.chk
  /-- final allocation fits in `rs.run.dataBytes` -/
  fitsAll : lc.aAfter.dataMax ≤ rs.run.dataBytes
  /-- home setup modifies only fresh slots -/
  ofH : OnlyFresh lc.g.low.before { rs.fst with cost := rs.fst.cost + 1 } fstH
  /-- `LetHome` evidence for the bound variable -/
  lh : LetHome rs.run lc.g.low.scope lc.g.low.before lc.aBound ⟨ty, lc.vhome, true⟩ lc.hdH fstH
  /-- visits during `body` are visits during `rs.exp` -/
  hvB :
    ∀ x ∈ Borrow.NoAlias.visits rs.run.core body (stB.push val),
      x ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st
  /-- uncharged initializer reaches `fstB` -/
  hfe : Flat.exec rs.run.flat fB lc.boundCode fstH = .normal fstB
  /-- charged initializer satisfies `Finish` -/
  finB :
    Finish rs.run lc.g.low.scope lc.aBound lc.tyB lc.hdH
      { fstH with cost := fstH.cost + rs.run.work } ⟨.normal val, stB⟩
      (Flat.exec rs.run.flat fB lc.boundCode { fstH with cost := fstH.cost + rs.run.work })

/-- Post-bound invariant and outer `Keeps` produced by `letIn_bound_inv`. This is proof-only
evidence. -/
private structure LetBoundInvOut {pe ty bound body} {lc : LetCtx pe ty bound body} {rs : RunSpec}
    (h : LetBoundRun lc rs) : Prop where
  /-- body type-checks under the pushed variable -/
  typedBody : Check.typeOf (lc.g.chk.ctx.push ty .local) body = .ok lc.g.chk.ty
  /-- pushed-scope invariant holds at `h.stB.push h.val, h.fstB` -/
  invPush : Inv rs.run (lc.g.low.scope.push ⟨ty, lc.vhome, true⟩) lc.aBody (h.stB.push h.val) h.fstB
  /-- outer live slots and bytes are preserved -/
  keeps : Keeps rs.run lc.g.low.scope lc.g.low.before none .none rs.fst h.fstB

/-- A normally finishing initializer establishes the pushed-scope `Inv` and outer `Keeps`. -/
private theorem letIn_bound_inv {pe ty bound body lc rs} (hlc : lc.Ok) (r : OneRun rs)
    (h : LetBoundRun (pe := pe) (ty := ty) (bound := bound) (body := body) lc rs) :
    LetBoundInvOut h := by
  have finU :=
    finish_uncharge_exec ⟨rs.run, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, h.fstH⟩ h.finB
  rw [h.hfe] at finU
  obtain ⟨_, fn⟩ :=
    finish_normal_inv ⟨rs.run, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, h.fstH⟩ finU
  obtain rfl := Flat.Outcome.normal.inj fn.eq
  have hfin_c :
    Finish rs.run lc.g.low.scope lc.aBound lc.tyB lc.hdH
      { h.fstH with cost := h.fstH.cost + rs.run.work } ⟨.normal h.val, h.stB⟩
      ((Flat.Outcome.normal h.fstB).addCost rs.run.work) := by
    have heq :=
      (exec_addCost (width := Width.w64.bits) rs.run.flat rs.run.work h.fB lc.boundCode
            h.fstH).trans
        (congrArg (Flat.Outcome.addCost rs.run.work) h.hfe)
    have hfin := h.finB
    rw [heq] at hfin
    exact hfin
  obtain ⟨hval, invAhead, _⟩ := hfin_c.2
  obtain ⟨t', ht', unitOk⟩ := hval
  obtain ⟨ht_eq, typedBody⟩ := hlc.someB t' ht'
  rw [ht_eq] at ht' unitOk
  have keeps : Keeps rs.run lc.g.low.scope lc.g.low.before none .none rs.fst h.fstB :=
    (Keeps.tick.then h.ofH.keeps).then
      (fn.keeps.fromFresh hlc.gH (fun n hn => h.lh.slotsAbove n hn) fun t cell ht hc s hs pos => by
        rw [ht'] at ht
        cases ht
        exact h.lh.bytesAbove cell (by simpa [destCell] using hc) s hs pos)
  have fh := h.lh.fresh lc.aBody hlc.gB (Nat.le_trans (grows_lowerExp' hlc.bodyOk).size h.fitsAll)
  have hinvBefore := r.before.inv
  rw [h.lowEq] at hinvBefore
  exact
    ⟨typedBody,
      ((fn.inv.realloc hinvBefore.allocated).push (nv := ⟨ty, lc.vhome, true⟩) fh
            (h.lh.holds _ _ _ (fn.keeps.reads h.lh.dest) unitOk (fn.holds _ · ht'))
            ((Bool.and_eq_true _ _).mp
                (r.before.sound _ (h.hvB _ (visits_self _ _ _))).1).1).withCost
        (Nat.le_trans (Nat.le_add_right h.fstB.cost rs.run.work) invAhead.cost),
      keeps⟩

/-- Post-initializer data and proofs for executing the body of `.letIn ty bound body`. This is
data and proof. -/
private structure LetBodyIn {pe ty bound body} (lc : LetCtx pe ty bound body) where
  /-- label cell pushed for the new binding -/
  cell : LabelCheck.Cell
  /-- first Core state after initializer -/
  stB₁ : Core.State
  /-- second Core state after initializer -/
  stB₂ : Core.State
  /-- first initializer value -/
  v₁ : Val
  /-- second initializer value -/
  v₂ : Val
  /-- first Flat state after initializer -/
  fstB₁ : Flat.State 64
  /-- second Flat state after initializer -/
  fstB₂ : Flat.State 64
  /-- constant-time check output for `body` -/
  ctOutBody : LabelCheck.Out
  /-- first initializer outcome is `.normal v₁` -/
  ho₁ : lc.outB₁ = ⟨.normal v₁, stB₁⟩
  /-- second initializer outcome is `.normal v₂` -/
  ho₂ : lc.outB₂ = ⟨.normal v₂, stB₂⟩
  /-- first Flat initializer reaches `fstB₁` -/
  hfe₁ : Flat.exec pe.run₁.flat lc.ps.f₁P lc.boundCode lc.ps.fstH₁ = .normal fstB₁
  /-- second Flat initializer reaches `fstB₂` -/
  hfe₂ : Flat.exec pe.run₂.flat lc.ps.f₂P lc.boundCode lc.ps.fstH₂ = .normal fstB₂
  /-- initializer emits equal Flat leakage traces -/
  slB : SameLeak pe.lctx₁ pe.lctx₂ lc.boundCode lc.ps.fstH₁ lc.ps.fstH₂
  /-- pushed Core states satisfy `LabelSound.Rel` -/
  hrel' : LabelSound.Rel ⟨pe.lctx₁.labels, cell :: lc.g.cells⟩ (stB₁.push v₁) (stB₂.push v₂)
  /-- pushed Core states satisfy `RefAgree` -/
  href' : RefAgree (cell :: lc.g.cells) (stB₁.push v₁) (stB₂.push v₂)
  /-- body passes `ctCheck` -/
  hchkBody :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (cell :: lc.g.cells) false body =
      .ok ctOutBody
  /-- body passes `ctLowerOk` -/
  hlowBody : ctLowerOk ⟨pe.lctx₁.labels, lc.g.retTree⟩ (cell :: lc.g.cells) false body = true

/-- Visits during the `letIn` body after a normal initializer are visits during `.letIn`. -/
private theorem letIn_body_visits {run : Run .w64} {ty : Ty} {bound body : Exp}
    {st stB : Core.State} {v : Val} (he : bound.eval run.core st.tick = some ⟨.normal v, stB⟩) :
    ∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
      x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st :=
  fun _ mv => by
  rw [Borrow.NoAlias.visits.eq_def]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))

/-- Executing the body of `.letIn ty bound body` after a normal initializer yields `lc.g.Goal`. -/
private theorem letIn_runBody {pe ty bound body} {lc : LetCtx pe ty bound body} (hlc : lc.Ok)
    (b : LetBodyIn lc) : lc.g.Goal := by
  let nv : Var := ⟨ty, lc.vhome, true⟩
  have hev₁ := hlc.hev₁
  have hev₂ := hlc.hev₂
  have fin₁B := hlc.po.fin₁
  have fin₂B := hlc.po.fin₂
  rw [b.ho₁] at hev₁ fin₁B
  rw [b.ho₂] at hev₂ fin₂B
  have ev₁ := hlc.gok.r₁.eval
  have ev₂ := hlc.gok.r₂.eval
  simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  obtain ⟨outBody₁, evBody₁, hout₁⟩ := Option.map_eq_some_iff.1 ev₁
  obtain ⟨outBody₂, evBody₂, hout₂⟩ := Option.map_eq_some_iff.1 ev₂
  have swBody : SitesWithin body (.letIn ty bound body) := by sites_within
  have bi₁ :=
    letIn_bound_inv hlc hlc.gok.r₁
      ⟨b.stB₁, lc.ps.fstH₁, b.fstB₁, b.v₁, lc.ps.f₁P, rfl, rfl, hlc.fits₁, hlc.po.hp.of₁,
        hlc.po.hp.lh₁, letIn_body_visits hev₁, b.hfe₁, fin₁B⟩
  have bi₂ :=
    letIn_bound_inv hlc hlc.gok.r₂
      ⟨b.stB₂, lc.ps.fstH₂, b.fstB₂, b.v₂, lc.ps.f₂P, rfl, rfl, hlc.fits₂, hlc.po.hp.of₂,
        hlc.po.hp.lh₂, letIn_body_visits hev₂, b.hfe₂, fin₂B⟩
  have gBody := grows_lowerExp' hlc.bodyOk
  have fh₁ := hlc.po.hp.lh₁.fresh lc.aBody hlc.gB (Nat.le_trans gBody.size hlc.fits₁)
  have fh₂ := hlc.po.hp.lh₂.fresh lc.aBody hlc.gB (Nat.le_trans gBody.size hlc.fits₂)
  obtain ⟨hrefBody, slBody⟩ :=
    hlc.ihBody
      ⟨lc.g.retTree, b.cell :: lc.g.cells, b.ctOutBody,
        ⟨lc.g.low.scope.push nv, lc.g.low.dest, lc.aBody, lc.aAfter, lc.bodyCode⟩,
        ⟨lc.g.chk.ctx.push ty .local, lc.g.chk.ty, lc.loansB, lc.g.chk.liveAfter⟩, b.stB₁.push b.v₁,
        b.stB₂.push b.v₂, b.fstB₁, b.fstB₂, outBody₁, outBody₂⟩
      ⟨hlc.gok.ct.update ⟨rfl, bi₁.invPush, bi₂.invPush, b.hrel', b.href'⟩,
        hlc.gok.rctx.sub fun _ _ m => by simp [Lower.callSites, m],
        pushVar_oneRun hlc.gok.r₁
          ⟨body, nv, lc.aBody, lc.aAfter, lc.bodyCode, lc.g.chk.ty, .local, lc.loansB, b.stB₁,
            b.fstB₁, b.v₁, outBody₁, fh₁, bi₁.keeps, bi₁.invPush,
            hlc.gok.r₁.before.agrees.push nv rfl, hlc.fits₁, hlc.work₁, hlc.bodyOk, bi₁.typedBody,
            fun _ h => h, hlc.borrowBody, swBody, evBody₁, letIn_body_visits hev₁⟩,
        pushVar_oneRun hlc.gok.r₂
          ⟨body, nv, lc.aBody, lc.aAfter, lc.bodyCode, lc.g.chk.ty, .local, lc.loansB, b.stB₂,
            b.fstB₂, b.v₂, outBody₂, fh₂, bi₂.keeps, bi₂.invPush,
            hlc.gok.r₂.before.agrees.push nv rfl, hlc.fits₂, hlc.work₂, hlc.bodyOk, bi₂.typedBody,
            fun _ h => h, hlc.borrowBody, swBody, evBody₂, letIn_body_visits hev₂⟩,
        b.hchkBody, b.hlowBody,
        destAgree_of_keeps
          ⟨lc.g.low.before, lc.aBody, none, .none, lc.g.low.dest, lc.g.fst₁, lc.g.fst₂, b.fstB₁,
            b.fstB₂, hlc.gok.hd, hlc.gok.hnc, fh₁.grows, bi₁.keeps, bi₂.keeps, by
            simp [destWrites]⟩,
        destNotCell_push ⟨⟨_, _, hlc.gok.hd⟩, hlc.gok.hnc, fh₁, fh₂⟩⟩
  exact
    ⟨by
      rw [← hout₁, ← hout₂]
      exact hrefBody.pop, by
      rw [← hlc.hcode]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal ⟨hlc.po.hp.r₁, hlc.po.hp.r₂, hlc.po.hp.sl⟩
            (SameLeak.seq_normal
              ⟨hlc.gok.ct.reach₁ ⟨lc.ps.f₁P, b.hfe₁⟩, hlc.gok.ct.reach₂ ⟨lc.ps.f₂P, b.hfe₂⟩, b.slB⟩
              slBody))⟩

/-- Pushing a non-reference value preserves `RefAgree`. -/
private theorem refAgree_push_nonref {cells : List LabelCheck.Cell} {st₁ st₂ : Core.State}
    {tr : LabelTree} {v₁ v₂ : Val} (h : RefAgree cells st₁ st₂) :
    RefAgree (⟨tr, false⟩ :: cells) (st₁.push v₁) (st₂.push v₂) := by
  intro idx c hc hr
  cases idx with
  | zero =>
    simp at hc
    subst hc
    simp at hr
  | succ k => exact h k c hc hr

/-- Early-exit data and proofs for `letIn_free_stop`. This is data and proof. -/
private structure LetFreeStop {pe ty bound body} (lc : LetCtx pe ty bound body) where
  /-- first early-exit signal -/
  sig₁ : Signal
  /-- second early-exit signal -/
  sig₂ : Signal
  /-- first Core state after `bound` -/
  stB₁ : Core.State
  /-- second Core state after `bound` -/
  stB₂ : Core.State
  /-- first `bound` outcome equals `⟨sig₁, stB₁⟩` -/
  eq₁ : lc.outB₁ = ⟨sig₁, stB₁⟩
  /-- second `bound` outcome equals `⟨sig₂, stB₂⟩` -/
  eq₂ : lc.outB₂ = ⟨sig₂, stB₂⟩
  /-- first signal is non-normal -/
  nonNormal : ∀ v, sig₁ ≠ .normal v
  /-- signals agree under some label tree -/
  agree : ∃ tr, LabelSound.Agree ⟨pe.lctx₁.labels, lc.g.retTree⟩ tr sig₁ sig₂
  /-- reference cells agree after `bound` -/
  href : RefAgree lc.g.cells stB₁ stB₂
  /-- uncharged `SameLeak` for `bound` -/
  slB : SameLeak pe.lctx₁ pe.lctx₂ lc.boundCode lc.ps.fstH₁ lc.ps.fstH₂

/-- Early-exit branch of `letIn_free_branch`. -/
private theorem letIn_free_stop {pe ty bound body} (lc : LetCtx pe ty bound body) (hlc : lc.Ok)
    (fs : LetFreeStop lc) : lc.g.Goal := by
  have ev₁ := hlc.gok.r₁.eval
  have ev₂ := hlc.gok.r₂.eval
  have fin₁ :=
    finish_uncharge_exec ⟨pe.run₁, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₁⟩
      hlc.po.fin₁
  have fin₂ :=
    finish_uncharge_exec ⟨pe.run₂, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₂⟩
      hlc.po.fin₂
  rw [fs.eq₁] at fin₁
  rw [fs.eq₂] at fin₂
  simp only [Exp.eval, hlc.hev₁, hlc.hev₂, fs.eq₁, fs.eq₂] at ev₁ ev₂
  obtain ⟨tr, hag⟩ := fs.agree
  have hst :=
    stop_sameLeak_of_lock
      ⟨lc.aBound, lc.tyB, lc.hdH, lc.boundCode, lc.bodyCode, fs.stB₁, fs.stB₂, lc.ps.fstH₁,
        lc.ps.fstH₂, fs.sig₁, fs.sig₂, lc.ps.f₁P, lc.ps.f₂P, hlc.gok.ct.ctx₁, hlc.gok.ct.ctx₂,
        ⟨_, tr, hag⟩, fs.nonNormal, by
        cases hs : fs.sig₁ with
        | normal v => exact (fs.nonNormal v hs).elim
        | brk
        | cont
        | ret _ =>
          simp only [hs, Option.some.injEq] at ev₁
          exact congrArg Core.Outcome.state ev₁.symm,
        by
        cases h2 : fs.sig₂ with
        | normal _ =>
          cases hs : fs.sig₁ with
          | normal v => exact (fs.nonNormal v hs).elim
          | brk
          | cont
          | ret _ =>
            rw [hs, h2] at hag
            simp [LabelSound.Agree] at hag
        | brk
        | cont
        | ret _ =>
          simp only [h2, Option.some.injEq] at ev₂
          exact congrArg Core.Outcome.state ev₂.symm,
        fin₁, fin₂, fs.href, fs.slB⟩
  exact
    ⟨hst.1, by
      rw [← hlc.hcode]
      exact
        SameLeak.tick_seq (SameLeak.seq_normal ⟨hlc.po.hp.r₁, hlc.po.hp.r₂, hlc.po.hp.sl⟩ hst.2)⟩

/-- Normal-initializer data and proofs for `letIn_free_normal`. This is data and proof. -/
private structure LetFreeNormal {pe ty bound body} (lc : LetCtx pe ty bound body) where
  /-- label check output of `bound` -/
  ob : LabelCheck.Out
  /-- retry body label check output -/
  outBody : LabelCheck.Out
  /-- paired normal outcomes of `bound` -/
  np : NormalPair lc.outB₁ lc.outB₂
  /-- `bound` passes `ctCheck` -/
  hob : LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ lc.g.cells false bound = .ok ob
  /-- `retryBody` succeeds on `body` -/
  hretry :
    retryBody
        (fun t =>
          LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨t, false⟩ :: lc.g.cells) false body)
        (tyLeafCount ty + 1) ob.tree =
      .ok outBody
  /-- `body` passes `ctLowerOk` at the settled retry tree -/
  hlowBody :
    ctLowerOk ⟨pe.lctx₁.labels, lc.g.retTree⟩
        (⟨retryLetTree
              (fun t =>
                LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨t, false⟩ :: lc.g.cells) false
                  body)
              (tyLeafCount ty + 1) ob.tree,
            false⟩ ::
          lc.g.cells)
        false body =
      true
  /-- post-initializer `LabelSound.Rel` -/
  hrel : LabelSound.Rel ⟨pe.lctx₁.labels, lc.g.cells⟩ np.st₁ np.st₂
  /-- normal result values agree under `ob.tree` -/
  hag : LabelSound.Agree ⟨pe.lctx₁.labels, lc.g.retTree⟩ ob.tree (.normal np.v₁) (.normal np.v₂)
  /-- post-initializer `RefAgree` -/
  href : RefAgree lc.g.cells np.st₁ np.st₂
  /-- uncharged initializer `SameLeak` -/
  slB : SameLeak pe.lctx₁ pe.lctx₂ lc.boundCode lc.ps.fstH₁ lc.ps.fstH₂

/-- Normal-initializer branch of `letIn_free_branch`. -/
private theorem letIn_free_normal {pe ty bound body} (lc : LetCtx pe ty bound body) (hlc : lc.Ok)
    (fn : LetFreeNormal lc) : lc.g.Goal := by
  have fin₁ :=
    finish_uncharge_exec ⟨pe.run₁, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₁⟩
      hlc.po.fin₁
  have fin₂ :=
    finish_uncharge_exec ⟨pe.run₂, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₂⟩
      hlc.po.fin₂
  have hev₁ := hlc.hev₁
  have hev₂ := hlc.hev₂
  rw [fn.np.eq₁] at fin₁ hev₁
  rw [fn.np.eq₂] at fin₂ hev₂
  obtain ⟨fstB₁, fn₁⟩ :=
    finish_normal_inv ⟨pe.run₁, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₁⟩ fin₁
  obtain ⟨fstB₂, fn₂⟩ :=
    finish_normal_inv ⟨pe.run₂, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₂⟩ fin₂
  have hrf₁ : Borrow.NoAlias.refFree fn.np.v₁ = true := by
    simpa [Signal.free] using
      (LabelSound.runMode (env := pe.env) (s :=
          ⟨.w64, pe.o₁, ⟨⟨pe.lctx₁.labels, lc.g.retTree⟩, lc.g.cells, none, false⟩, bound, fn.ob,
            lc.g.st₁.tick, ⟨.normal fn.np.v₁, fn.np.st₁⟩⟩)
          hlc.gok.rctx.envOk (ctCheck_implies_check' fn.hob) hlc.gok.ct.rel.tick.holds₁
          (eval_of_coreEq hlc.gok.rctx.env₁ hev₁)).free
  have hrf₂ : Borrow.NoAlias.refFree fn.np.v₂ = true := by
    simpa [Signal.free] using
      (LabelSound.runMode (env := pe.env) (s :=
          ⟨.w64, pe.o₂, ⟨⟨pe.lctx₁.labels, lc.g.retTree⟩, lc.g.cells, none, false⟩, bound, fn.ob,
            lc.g.st₂.tick, ⟨.normal fn.np.v₂, fn.np.st₂⟩⟩)
          hlc.gok.rctx.envOk (ctCheck_implies_check' fn.hob) hlc.gok.ct.rel.tick.holds₂
          (eval_of_coreEq hlc.gok.rctx.env₂ hev₂)).free
  let tLet :=
    retryLetTree
      (fun t =>
        LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨t, false⟩ :: lc.g.cells) false body)
      (tyLeafCount ty + 1) fn.ob.tree
  exact
    letIn_runBody hlc
      ⟨⟨tLet, false⟩, fn.np.st₁, fn.np.st₂, fn.np.v₁, fn.np.v₂, fstB₁, fstB₂, _, fn.np.eq₁,
        fn.np.eq₂, fn₁.eq, fn₂.eq, fn.slB,
        LabelSound.Rel.push_free (p := ⟨tLet, fn.np.v₁, fn.np.v₂⟩) fn.hrel
          ⟨hrf₁, hrf₂, letIn_retry_mono fn.hag⟩,
        refAgree_push_nonref fn.href, retryLetTree_ok fn.hretry, fn.hlowBody⟩

/-- The `refBound = none` branch of `.letIn ty bound body` preserves `RefAgree` and `SameLeak`. -/
private theorem letIn_free_branch {pe ty bound body} (lc : LetCtx pe ty bound body) (hlc : lc.Ok)
    (ihB : SameLeakHyp pe bound) (hrb : refBound lc.g.cells bound = none) : lc.g.Goal := by
  have hchk := hlc.gok.hchk
  have hlowOk := hlc.gok.hlow
  simp only [LabelCheck.ctCheck, hrb, ctLowerOk] at hchk hlowOk
  obtain ⟨ob, hob, hretry⟩ := bind_eq_ok hchk
  have hexit : ob.exit = false := ctCheck_exit_false' hob
  simp only [hob, hexit, Bool.or_false, Bool.and_eq_true] at hretry hlowOk
  obtain ⟨_, hretry', _⟩ := bind_eq_ok hretry
  have hswB :
    ∀ s sg, (s, sg) ∈ Lower.callSites bound → (s, sg) ∈ Lower.callSites (.letIn ty bound body) :=
    fun _ _ m => by simp [callSites, m]
  let gB : ExpCtx pe bound :=
    ⟨lc.g.retTree, lc.g.cells, ob, ⟨lc.g.low.scope, lc.hdH, lc.aBound, lc.aBody, lc.boundCode⟩,
      ⟨lc.g.chk.ctx, lc.tyB, lc.g.chk.loans,
        lc.g.chk.liveAfter ++ Borrow.usedLevels (lc.g.chk.ctx.push ty .local) body⟩,
      lc.g.st₁.tick, lc.g.st₂.tick, { lc.ps.fstH₁ with cost := lc.ps.fstH₁.cost + pe.run₁.work },
      { lc.ps.fstH₂ with cost := lc.ps.fstH₂.cost + pe.run₂.work }, lc.outB₁, lc.outB₂⟩
  obtain ⟨hrefB, slB_c⟩ :=
    ihB gB
      ⟨hlc.po.ctP, hlc.gok.rctx.sub hswB, hlc.po.rP₁, hlc.po.rP₂, hob, hlowOk.1, hlc.po.hp.hdA,
        hlc.po.hp.hnc⟩
  have hlk :=
    hlc.gok.rctx.lock
      ⟨lc.g.retTree, lc.g.cells, ob, lc.g.st₁.tick, lc.g.st₂.tick, lc.outB₁, lc.outB₂, hob,
        hlc.gok.ct.rel.tick, hlc.po.rP₁.typed, hlc.po.rP₂.typed, hswB, hlc.hev₁, hlc.hev₂⟩
  have hag := hlk.agree hexit
  dsimp only [gB] at hrefB
  cases ho₁ : lc.outB₁ with
  | mk sig₁ stB₁ =>
    cases ho₂ : lc.outB₂ with
    | mk sig₂
      stB₂ =>
      have hag' : LabelSound.Agree ⟨pe.lctx₁.labels, lc.g.retTree⟩ ob.tree sig₁ sig₂ := by
        simpa [ho₁, ho₂] using hag
      have hrefB' : RefAgree lc.g.cells stB₁ stB₂ := by simpa [ho₁, ho₂] using hrefB
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ =>
          exact
            letIn_free_normal lc hlc
              ⟨ob, _, ⟨v₁, stB₁, v₂, stB₂, ho₁, ho₂⟩, hob, hretry', hlowOk.2, by
                simpa [ho₁, ho₂] using hlk.rel, hag', hrefB', slB_c.uncharge⟩
        | _ => simp [LabelSound.Agree] at hag'
      | brk
      | cont
      | ret _ =>
        exact
          letIn_free_stop lc hlc
            ⟨_, sig₂, stB₁, stB₂, ho₁, ho₂, fun _ => by simp, ⟨_, hag'⟩, hrefB', slB_c.uncharge⟩

/-- The `refBound = some (.ok ...)` branch of `.letIn ty bound body` preserves `RefAgree` and
`SameLeak`. -/
private theorem letIn_refBound_branch {pe ty bound body} (lc : LetCtx pe ty bound body)
    (hlc : lc.Ok) {cell direct} (hrb : refBound lc.g.cells bound = some (.ok (cell, direct))) :
    lc.g.Goal := by
  have lrb := letIn_refBound_ok ⟨direct, hrb⟩ hlc.gok.hchk hlc.gok.hlow
  obtain ⟨v, rbo⟩ :=
    refBound_sameLeak (req :=
      ⟨bound, ⟨lc.g.low.scope, lc.hdH, lc.aBound, lc.aBody, lc.boundCode⟩,
        ⟨lc.g.chk.ctx, lc.tyB, lc.g.chk.loans,
          lc.g.chk.liveAfter ++ Borrow.usedLevels (lc.g.chk.ctx.push ty .local) body⟩,
        lc.outB₁, lc.outB₂⟩)
      hlc.po.ctP ⟨⟨rfl, rfl, hlc.po.rP₁, hlc.po.rP₂, hlc.po.hp.hdA⟩, ⟨cell, direct, hrb⟩, lrb.idxOk⟩
  have hv₁ := rbo.val₁
  have hv₂ := rbo.val₂
  dsimp only at hv₁ hv₂
  have fin₁ :=
    finish_uncharge_exec ⟨pe.run₁, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₁⟩
      hlc.po.fin₁
  have fin₂ :=
    finish_uncharge_exec ⟨pe.run₂, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₂⟩
      hlc.po.fin₂
  have hev₁ := hlc.hev₁
  have hev₂ := hlc.hev₂
  rw [hv₁] at fin₁ hev₁
  rw [hv₂] at fin₂ hev₂
  obtain ⟨fstB₁, fn₁⟩ :=
    finish_normal_inv ⟨pe.run₁, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₁⟩ fin₁
  obtain ⟨fstB₂, fn₂⟩ :=
    finish_normal_inv ⟨pe.run₂, lc.g.low.scope, lc.aBound, lc.tyB, lc.hdH, lc.ps.fstH₂⟩ fin₂
  obtain ⟨_, h1, top₁⟩ :=
    LabelSound.refBound_run (s :=
      ⟨lc.g.cells, bound, cell, direct, pe.run₁.core, lc.g.st₁.tick, .value v lc.g.st₁.tick.tick⟩)
      hrb hlc.gok.ct.tick.rel.holds₁ hev₁
  obtain ⟨_, h2, top₂⟩ :=
    LabelSound.refBound_run (s :=
      ⟨lc.g.cells, bound, cell, direct, pe.run₂.core, lc.g.st₂.tick, .value v lc.g.st₂.tick.tick⟩)
      hrb hlc.gok.ct.tick.rel.holds₂ hev₂
  cases h1
  cases h2
  exact
    letIn_runBody hlc
      ⟨cell, lc.g.st₁.tick.tick, lc.g.st₂.tick.tick, v, v, fstB₁, fstB₂, lc.g.ctOut, hv₁, hv₂,
        fn₁.eq, fn₂.eq, rbo.sameLeak.uncharge,
        LabelSound.Rel.push (p := ⟨cell, v, v⟩) hlc.gok.ct.tick.tick.rel
          ⟨top₁, top₂, fun _ _ => rfl, fun _ => ValAgree.refl _ _, fun _a _b _c _d _e _f h1 h2 => by
            dsimp only at h1 h2
            rw [h1] at h2
            cases h2
            rfl⟩,
        fun idx c hc href => by
        cases idx with
        | zero => simp [Core.State.push]
        | succ k => exact hlc.gok.ct.refAgree k c hc href,
        lrb.chkBody, lrb.lowBody⟩

/-- Named bundle wrapping `typed_let`'s existential output. This is proof-only evidence. -/
private structure LetTypedOut (ctx : Check.Ctx) (ty : Ty) (bound body : Exp) (t tyB : Option Ty) :
    Prop where
  /-- initializer type-checks to `tyB` -/
  typedB : Check.typeOf ctx bound = .ok tyB
  /-- a normal initializer has type `ty` and types `body` to `t` -/
  someB : ∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (ctx.push ty .local) body = .ok t

/-- Adapter unpacking `typed_let` into `LetTypedOut`. -/
private theorem typed_let_out {ctx : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf ctx (.letIn ty bound body) = .ok t) :
    ∃ tyB, LetTypedOut ctx ty bound body t tyB := by
  have ⟨tyB, typedB, _, someB⟩ := typed_let h
  exact ⟨tyB, typedB, someB⟩

/-- Local bindings `.letIn ty bound body` preserve `RefAgree` and `SameLeak`. -/
private theorem letIn_sameLeak {pe : PairEnv} {ty : Ty} {bound body : Exp}
    (ihB : SameLeakHyp pe bound) (ihBody : SameLeakHyp pe body) :
    SameLeakHyp pe (.letIn ty bound body) := fun g hg => by
  obtain ⟨_, inner, hafter⟩ :=
    withinScope_ok (by simpa only [lowerExp_letIn] using hg.r₁.before.lowered)
  obtain ⟨vhome, aHome, homeOk⟩ := mBind_ok inner
  obtain ⟨hdPair, aBound, destOk⟩ := mBind_ok homeOk.2
  rcases hdPair with ⟨hc, hdH⟩
  obtain ⟨boundCode, aBody, boundOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aAfter, bodyOk⟩ := mBind_ok boundOk.2
  obtain ⟨hcode, haAfter⟩ := M.pure_ok.1 bodyOk.2
  have fitsAll₁ : aAfter.dataMax ≤ pe.run₁.dataBytes := by
    rw [haAfter]
    simpa [hafter] using hg.r₁.before.fits
  have fitsAll₂ : aAfter.dataMax ≤ pe.run₂.dataBytes := by
    rw [haAfter]
    simpa [hafter] using hg.r₂.before.fits
  have workAll₁ : aAfter.work ≤ pe.run₁.work := by
    rw [haAfter]
    simpa [hafter] using hg.r₁.before.workFits
  have workAll₂ : aAfter.work ≤ pe.run₂.work := by
    rw [haAfter]
    simpa [hafter] using hg.r₂.before.workFits
  obtain ⟨tyB, htl⟩ := typed_let_out hg.r₁.before.typed
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨loansB, borrowB, hb2⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, borrowBody, _⟩ := exBind_ok hb2
  have gH := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have gB := grows_lowerExp' boundOk.1
  have gBody := grows_lowerExp' bodyOk.1
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : bound.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  rename_i outB₁
  cases hev₂ : bound.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i outB₂
  have swB : SitesWithin bound (.letIn ty bound body) := by sites_within
  let preq : PrepHomeReq :=
    ⟨bound, g.low.before, aBound, aBody, ⟨ty, vhome, true⟩, hc, boundCode, hdH, tyB,
      g.chk.liveAfter ++ Borrow.usedLevels (g.chk.ctx.push ty .local) body, outB₁, outB₂⟩
  obtain ⟨ps, po⟩ :=
    prepIntoHome (q := preq) hg
      ⟨Alloc.Grows.refl _, gH, Nat.le_trans (gB.trans gBody).size fitsAll₁,
        Nat.le_trans (gB.trans gBody).size fitsAll₂, Nat.le_trans gBody.size fitsAll₁,
        Nat.le_trans gBody.size fitsAll₂, Nat.le_trans gBody.work workAll₁,
        Nat.le_trans gBody.work workAll₂,
        homeShape ⟨g.low.scope.width, ty, g.low.before, aHome, aBound, vhome, hc, hdH⟩ homeOk.1
          destOk.1,
        boundOk.1, htl.typedB, fun t' ht => (htl.someB t' ht).1, ⟨_, borrowB⟩, swB, hev₁, hev₂,
        fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)⟩
  let lc : LetCtx pe ty bound body :=
    ⟨g, aBound, aBody, aAfter, hc, boundCode, bodyCode, vhome, hdH, tyB, outB₁, outB₂, ps,
      loansB.map (fun x => { holder := (g.chk.ctx.push ty .local).vars.length - 1, target := x }) ++
        g.chk.loans⟩
  have hlc : lc.Ok :=
    ⟨hg, ihBody, hcode, gH, gB, fitsAll₁, fitsAll₂, workAll₁, workAll₂, htl.someB, ⟨_, borrowBody⟩,
      bodyOk.1, hev₁, hev₂, po⟩
  cases hrb : refBound g.cells bound with
  | some label =>
    cases label with
    | error _ =>
      have hk := hg.hchk
      simp [LabelCheck.ctCheck, LabelCheck.checkLetRef, hrb, bind, Except.bind] at hk
    | ok cd =>
      rcases cd with ⟨_, _⟩
      exact letIn_refBound_branch lc hlc hrb
  | none => exact letIn_free_branch lc hlc ihB hrb

/-! ## Multi-way branches: `switch` and `matchEnum` -/

/-- Structural induction hypothesis for `ExpList` arms in `switch` and `matchEnum`. -/
private def SameLeakArmsHyp (pe : PairEnv) : ExpList → Prop
  | .nil => True
  | .cons a rest => SameLeakHyp pe a ∧ SameLeakArmsHyp pe rest

/-- `SameLeakArmsHyp` projects to the `k`-th arm. -/
private theorem sameLeakArmsHyp_at {pe : PairEnv} {arms : ExpList} {k : Nat} {arm : Exp}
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
private theorem ctCheckArms_at {lscope cells arms k arm oa}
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
private theorem ctLowerOkArms_at {lscope cells arms k arm}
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

/-- Data and proof premises for `sameLeak_testEq_ite`. This is data and proof. -/
private structure TestEqIn (lctx₁ lctx₂ : Flat.LeakCtx 64) (fst₁ fst₂ : Flat.State 64)
    (P : Prop) where
  /-- destination slot receiving the comparison result -/
  dst : Nat
  /-- shared public scrutinee value -/
  n : Nat
  /-- case constant compared against `n` -/
  c : Nat
  /-- lowered scrutinee operand -/
  op : Flat.Operand
  /-- then-branch statement -/
  thenBr : Flat.Stmt
  /-- else-branch statement -/
  elseBr : Flat.Stmt
  /-- first operand evaluates to `n` -/
  w₁ : op.eval fst₁.frame = BitVec.ofNat 64 n
  /-- second operand evaluates to `n` -/
  w₂ : op.eval fst₂.frame = BitVec.ofNat 64 n
  /-- `n` fits in 64 bits -/
  hn : n < 2 ^ 64
  /-- `c` fits in 64 bits -/
  hc : c < 2 ^ 64
  /-- branch proof when `n = c` -/
  hT :
    n = c →
      P ∧
        SameLeak lctx₁ lctx₂ thenBr
          { fst₁ with
            frame :=
              (fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }
          { fst₂ with
            frame :=
              (fst₂.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }
  /-- branch proof when `n ≠ c` -/
  hF :
    n ≠ c →
      P ∧
        SameLeak lctx₁ lctx₂ elseBr
          { fst₁ with
            frame :=
              (fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }
          { fst₂ with
            frame :=
              (fst₂.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }

/-- Stepping across a `testEq` comparison and `.ite (.slot dst) t e` on equal public operands
reduces to the matching branch. -/
private theorem sameLeak_testEq_ite {lctx₁ lctx₂ : Flat.LeakCtx 64} {fst₁ fst₂ : Flat.State 64}
    {P : Prop} (q : TestEqIn lctx₁ lctx₂ fst₁ fst₂ P) :
    P ∧
      SameLeak lctx₁ lctx₂
        (.seq (.bin q.dst .eq q.op (.imm q.c)) (.ite (.slot q.dst) q.thenBr q.elseBr)) fst₁
        fst₂ := by
  by_cases same : q.n = q.c
  · obtain ⟨hp, slT⟩ := q.hT same
    refine ⟨hp, SameLeak.bin_nvl_seq (b := ⟨q.dst, .eq, q.op, .imm q.c⟩) rfl ?_⟩
    rw [q.w₁, q.w₂]
    have hs : BitVec.ofNat 64 q.n = BitVec.ofNat 64 q.c := congrArg (BitVec.ofNat 64) same
    exact
      SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs])
        (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval, hs]) slT
  · obtain ⟨hp, slF⟩ := q.hF same
    have hv0 : Flat.BinOp.eval .eq (BitVec.ofNat 64 q.n) (BitVec.ofNat 64 q.c) = 0#64 :=
      ite_eq_right_iff.2 fun heq => absurd ((ofNat_eq_iff q.n q.c q.hn q.hc).1 heq) same
    refine ⟨hp, SameLeak.bin_nvl_seq (b := ⟨q.dst, .eq, q.op, .imm q.c⟩) rfl ?_⟩
    rw [q.w₁, q.w₂]
    exact
      SameLeak.ite_false
        (by
          simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]
          exact hv0)
        (by
          simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]
          exact hv0)
        slF

/-- Static parameters fixed across a `cases_sameLeak` walk. This is data. -/
private structure CasesWalkEnv where
  /-- first Flat leakage context -/
  lctx₁ : Flat.LeakCtx 64
  /-- second Flat leakage context -/
  lctx₂ : Flat.LeakCtx 64
  /-- lowering variable scope -/
  scope : Lower.Scope
  /-- lowered default-branch statement -/
  dflt : Flat.Stmt
  /-- lowered scrutinee operand -/
  op : Flat.Operand
  /-- target destination -/
  dest : Dest
  /-- shared public scrutinee value -/
  n : Nat

/-- Per-step state for walking a lowered `switch` case chain. This is data. -/
private structure CasesWalkState where
  /-- allocator state before the remaining chain -/
  m : Alloc
  /-- allocator state after the chain -/
  m' : Alloc
  /-- lowered chain statement -/
  code : Flat.Stmt
  /-- first Flat state before the remaining chain -/
  fst₁ : Flat.State 64
  /-- second Flat state before the remaining chain -/
  fst₂ : Flat.State 64

/-- Matched case-arm request passed to `CasesWalkOk.armOk`. This is data and proof. -/
private structure CasesArmMatch (env : CasesWalkEnv) (cases : List Nat) (arms : ExpList)
    (st : CasesWalkState) where
  /-- index of the matched case -/
  k : Nat
  /-- matched arm expression -/
  arm : Exp
  /-- allocator state before lowering `arm` -/
  m₀ : Alloc
  /-- allocator state after lowering `arm` -/
  m₀' : Alloc
  /-- lowered arm statement -/
  armCode : Flat.Stmt
  /-- first Flat state before executing `armCode` -/
  fst₁' : Flat.State 64
  /-- second Flat state before executing `armCode` -/
  fst₂' : Flat.State 64
  /-- `firstCase` selects index `k` -/
  hfirst : firstCase cases env.n = some k
  /-- `armAt` yields `arm` at index `k` -/
  hat : armAt arms k = some arm
  /-- arm lowering equation -/
  hlow : lowerExp env.scope arm env.dest m₀ = .ok (armCode, m₀')
  /-- allocator grows from `st.m` to `m₀` -/
  g₀ : Alloc.Grows st.m m₀
  /-- allocator grows from `m₀'` to `st.m'` -/
  g₁ : Alloc.Grows m₀' st.m'
  /-- first state only modified fresh slots above `st.m` -/
  of₁ : OnlyFresh st.m st.fst₁ fst₁'
  /-- second state only modified fresh slots above `st.m` -/
  of₂ : OnlyFresh st.m st.fst₂ fst₂'

/-- Proof-only invariants for `cases_sameLeak`. -/
private structure CasesWalkOk (env : CasesWalkEnv) (cases : List Nat) (arms : ExpList)
    (st : CasesWalkState) (P : Prop) : Prop where
  /-- chain lowering equation -/
  lowered : lowerCases env.scope cases arms env.dflt env.op env.dest st.m = .ok (st.code, st.m')
  /-- first run satisfies `ChainReady` -/
  r₁ : ChainReady st.m st.fst₁ env.op cases env.n
  /-- second run satisfies `ChainReady` -/
  r₂ : ChainReady st.m st.fst₂ env.op cases env.n
  /-- default branch proof when no case matches -/
  dfltOk :
    firstCase cases env.n = none →
      ∀ fst₁' fst₂',
        OnlyFresh st.m st.fst₁ fst₁' →
          OnlyFresh st.m st.fst₂ fst₂' → P ∧ SameLeak env.lctx₁ env.lctx₂ env.dflt fst₁' fst₂'
  /-- matching arm proof when a case matches -/
  armOk :
    ∀ a : CasesArmMatch env cases arms st,
      P ∧ SameLeak env.lctx₁ env.lctx₂ a.armCode a.fst₁' a.fst₂'

/-- Non-empty step inputs for `cases_sameLeak_step`. This is data. -/
private structure CasesStep where
  /-- head case tag -/
  c : Nat
  /-- remaining case tags -/
  cs : List Nat
  /-- head arm expression -/
  arm : Exp
  /-- remaining arm expressions -/
  rest : ExpList
  /-- current chain walk state -/
  st : CasesWalkState

/-- One inductive step of `cases_sameLeak` for a non-empty case list. -/
private theorem cases_sameLeak_step {env : CasesWalkEnv} {P : Prop} {s : CasesStep}
    (h : CasesWalkOk env (s.c :: s.cs) (.cons s.arm s.rest) s.st P)
    (ih :
      ∀ st',
        CasesWalkOk env s.cs s.rest st' P →
          P ∧ SameLeak env.lctx₁ env.lctx₂ st'.code st'.fst₁ st'.fst₂) :
    P ∧ SameLeak env.lctx₁ env.lctx₂ s.st.code s.st.fst₁ s.st.fst₂ := by
  obtain ⟨_, a₁, htest⟩ := mBind_ok (by simpa only [lowerCases_cons_cons, testEq] using h.lowered)
  have h1 := freshSlot_bind_ok htest.1
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1
  obtain ⟨armCode, a₂, armLow⟩ := mBind_ok htest.2
  obtain ⟨others, a₃, othersLow⟩ := mBind_ok armLow.2
  obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
  have gArm := grows_lowerExp' armLow.1
  have gOthers :=
    lowerCases_grows s.rest env.scope s.cs env.dflt env.op env.dest a₂ others a₃ othersLow.1
  have grows₁ : Alloc.Grows s.st.m a₂ :=
    ⟨by
      have := gArm.slots
      simp only at this
      omega, gArm.top, gArm.size, gArm.fit, gArm.align, gArm.work⟩
  have fresh₁ := OnlyFresh.set (fst := s.st.fst₁) (Nat.le_refl s.st.m.nextSlot)
  have fresh₂ := OnlyFresh.set (fst := s.st.fst₂) (Nat.le_refl s.st.m.nextSlot)
  rw [← hcode]
  exact
    sameLeak_testEq_ite
      ⟨s.st.m.nextSlot, env.n, s.c, env.op, armCode, others, h.r₁.word, h.r₂.word, h.r₁.small,
        h.r₁.casesSmall s.c (by simp), fun same =>
        h.armOk
          ⟨0, s.arm, _, _, armCode, _, _, by simp [firstCase, same], rfl, armLow.1,
            Alloc.Grows.bump s.st.m 1, by rwa [← hm'], fresh₁ _, fresh₂ _⟩,
        fun same => by
        have rest' : firstCase (s.c :: s.cs) env.n = (firstCase s.cs env.n).map (· + 1) := by
          simp [firstCase, Ne.symm same]
        exact
          ih ⟨a₂, s.st.m', others, _, _⟩
            ⟨by
              have ho := othersLow.1
              rw [hm'] at ho
              exact ho,
              ⟨h.r₁.w_pos, by rw [(fresh₁ _).operand h.r₁.below, h.r₁.word], fun j hj =>
                Nat.lt_of_lt_of_le (h.r₁.below j hj) grows₁.slots, h.r₁.small, fun c' hc' =>
                h.r₁.casesSmall c' (by simp [hc'])⟩,
              ⟨h.r₂.w_pos, by rw [(fresh₂ _).operand h.r₂.below, h.r₂.word], fun j hj =>
                Nat.lt_of_lt_of_le (h.r₂.below j hj) grows₁.slots, h.r₂.small, fun c' hc' =>
                h.r₂.casesSmall c' (by simp [hc'])⟩,
              fun hnone f1 f2 of1 of2 =>
              h.dfltOk (by simp [rest', hnone]) f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
                ((fresh₂ _).trans (of2.mono grows₁.slots)),
              fun a =>
              h.armOk
                ⟨a.k + 1, a.arm, a.m₀, a.m₀', a.armCode, a.fst₁', a.fst₂', by
                  simp [rest', a.hfirst], by simpa [armAt] using a.hat, a.hlow, grows₁.trans a.g₀,
                  a.g₁, (fresh₁ _).trans (a.of₁.mono grows₁.slots),
                  (fresh₂ _).trans (a.of₂.mono grows₁.slots)⟩⟩⟩

/-- Walking a lowered `switch` case chain on equal public scrutinees preserves `SameLeak`. -/
private theorem cases_sameLeak {env : CasesWalkEnv} {P : Prop} (cases : List Nat) (arms : ExpList)
    {st : CasesWalkState} (h : CasesWalkOk env cases arms st P) :
    P ∧ SameLeak env.lctx₁ env.lctx₂ st.code st.fst₁ st.fst₂ := by
  induction cases generalizing arms st with
  | nil =>
    cases arms with
    | nil =>
      obtain ⟨hcode, _⟩ := M.pure_ok.1 h.lowered
      rw [← hcode]
      exact h.dfltOk rfl st.fst₁ st.fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
    | cons _ _ =>
      have hl := h.lowered
      simp [lowerCases_nil_cons] at hl
  | cons c cs ih =>
    cases arms with
    | nil =>
      have hl := h.lowered
      simp [lowerCases_cons_nil] at hl
    | cons arm rest =>
      exact cases_sameLeak_step (s := ⟨c, cs, arm, rest, st⟩) h fun st' h' => ih rest h'

/-- Witness data unpacked from `typed_switch`. This is data. -/
private structure SwitchTypedData where
  /-- scrutinee scalar type -/
  scalar : Core.Scalar
  /-- checked type of `arms` -/
  armsTy : Option Ty
  /-- checked type of `dflt` -/
  dfltTy : Option Ty

/-- Named bundle wrapping `typed_switch`'s existential output. This is proof-only evidence. -/
private structure SwitchTypedOut (ctx : Check.Ctx) (scrut : Atom) (cases : List Nat)
    (arms : ExpList) (dflt : Exp) (ty : Option Ty) (d : SwitchTypedData) : Prop where
  /-- scrutinee atom type-checks to `d.scalar` -/
  scrutTy : Check.atomTy ctx scrut = .ok (.scalar d.scalar)
  /-- scrutinee scalar type is unsigned -/
  notI32 : d.scalar ≠ .i32
  /-- every case constant fits in `d.scalar` -/
  fits : ∀ c ∈ cases, c < d.scalar.size ctx.width
  /-- arms type-check to `d.armsTy` -/
  armsTyped : Check.casesTy ctx cases.length arms = .ok d.armsTy
  /-- default branch type-checks to `d.dfltTy` -/
  dfltTyped : Check.typeOf ctx dflt = .ok d.dfltTy
  /-- joined arm and default types equal `ty` -/
  joined : Check.join d.armsTy d.dfltTy "the arms of a `match`" = .ok ty

/-- Adapter unpacking `typed_switch` into `SwitchTypedOut`. -/
private theorem typed_switch_out {ctx scrut cases arms dflt ty}
    (h : Check.typeOf ctx (.switch scrut cases arms dflt) = .ok ty) :
    ∃ d : SwitchTypedData, SwitchTypedOut ctx scrut cases arms dflt ty d := by
  have ⟨s, aTy, dTy, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch ⟨scrut, cases, arms, dflt⟩ h
  exact ⟨⟨s, aTy, dTy⟩, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩

/-- Data and proof premises for `switch_chain_sameLeak`. This is data and proof. -/
private structure SwitchChainIn {pe scrut cases arms dflt}
    (g : ExpCtx pe (.switch scrut cases arms dflt)) where
  /-- unpacked switch typing data -/
  sd : SwitchTypedData
  /-- shared public scrutinee value -/
  n : Nat
  /-- scrutinee label tree -/
  la : LabelTree
  /-- allocator state after `atomSrc` width check -/
  m₀ : Alloc
  /-- allocator state after `atomOperand` -/
  m₁ : Alloc
  /-- allocator state after lowering `dflt` -/
  m₂ : Alloc
  /-- lowered scrutinee code -/
  c₁ : Flat.Stmt
  /-- lowered default-branch code -/
  dfltCode : Flat.Stmt
  /-- lowered case chain code -/
  chain : Flat.Stmt
  /-- lowered scrutinee operand -/
  op : Flat.Operand
  /-- first Flat state after scrutinee -/
  fst₁' : Flat.State 64
  /-- second Flat state after scrutinee -/
  fst₂' : Flat.State 64
  /-- constant-time check output for `dflt` -/
  hod_out : LabelCheck.Out
  /-- induction hypothesis for `arms` -/
  ihArms : SameLeakArmsHyp pe arms
  /-- induction hypothesis for `dflt` -/
  ihDflt : SameLeakHyp pe dflt
  /-- allocator grows to `m₀` -/
  g₀ : Alloc.Grows g.low.before m₀
  /-- scrutinee lowering equation -/
  h₁ : atomOperand g.low.scope scrut m₀ = .ok ((c₁, op), m₁)
  /-- default branch lowering equation -/
  h₂ : lowerExp g.low.scope dflt g.low.dest m₁ = .ok (dfltCode, m₂)
  /-- case chain lowering equation -/
  h₃ : lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ = .ok (chain, g.low.after)
  /-- switch typing evidence -/
  ts : SwitchTypedOut g.chk.ctx scrut cases arms dflt g.chk.ty sd
  /-- `arms` borrow-check -/
  borrowArms : ∃ rB, Borrow.borrowCases g.chk.ctx g.chk.loans g.chk.liveAfter arms = .ok rB
  /-- `dflt` borrow-checks -/
  borrowDflt : ∃ rB, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter dflt = .ok rB
  /-- `arms` pass `ctCheckArms` -/
  hoa : ∃ oa, LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false arms = .ok oa
  /-- `dflt` passes `ctCheck` -/
  hod : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false dflt = .ok hod_out
  /-- first scrutinee scalar evaluation -/
  vScrut₁ : scrut.eval .w64 g.st₁.cells = some (.scalar sd.scalar n)
  /-- second scrutinee scalar evaluation -/
  vScrut₂ : scrut.eval .w64 g.st₂.cells = some (.scalar sd.scalar n)
  /-- public scrutinee lowering output -/
  aout :
    AtomPubOut
      (g.ctState.tick.withFresh m₀ { g.fst₁ with cost := g.fst₁.cost + 1 }
        { g.fst₂ with cost := g.fst₂.cost + 1 })
      ⟨scrut, c₁, op, m₁, la, sd.scalar, n⟩ fst₁' fst₂'

/-- Matching-arm callback for `switch_chain_sameLeak`. -/
private theorem switch_chain_arm {pe scrut cases arms dflt}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok) (q : SwitchChainIn g)
    (a :
      CasesArmMatch ⟨pe.lctx₁, pe.lctx₂, g.low.scope, q.dfltCode, q.op, g.low.dest, q.n⟩ cases arms
        ⟨q.m₂, g.low.after, q.chain, q.fst₁', q.fst₂'⟩) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ a.armCode a.fst₁' a.fst₂' := by
  have hn₁ : scrut.evalNat .w64 g.st₁.cells = some q.n := by simp [Atom.evalNat, q.vScrut₁]
  have hn₂ : scrut.evalNat .w64 g.st₂.cells = some q.n := by simp [Atom.evalNat, q.vScrut₂]
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ar := armAt_some a.hat
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂, hn₁, hn₂, a.hfirst, ar.eval] at ev₁ ev₂
  obtain ⟨tyArm, armTyped, same⟩ := casesTy_at q.ts.armsTyped a.hat
  obtain ⟨_, hoa⟩ := q.hoa
  obtain ⟨oArm, hoA⟩ := ctCheckArms_at hoa a.hat
  obtain ⟨_, hba⟩ := q.borrowArms
  have g12 := q.g₀.trans ((grows_atomOperand' q.h₁).trans (grows_lowerExp' q.h₂))
  exact
    runBranch hg
      ⟨oArm, a.arm, a.m₀, a.m₀', a.armCode, tyArm, a.fst₁', a.fst₂', g.out₁, g.out₂, g12.trans a.g₀,
        a.g₁, (q.aout.fresh₁.mono q.g₀.slots).trans (a.of₁.mono g12.slots),
        (q.aout.fresh₂.mono q.g₀.slots).trans (a.of₂.mono g12.slots),
        sameLeakArmsHyp_at q.ihArms a.hat, a.hlow, armTyped, fun t ht =>
        (join_some q.ts.joined).1 t (same t ht),
        borrowCases_at_ok ⟨g.chk.ctx, g.chk.loans, g.chk.liveAfter, arms, a.k, a.arm⟩ hba a.hat,
        ⟨fun _ m => by simp [callSites, ar.calls _ m], fun _ m => by
          simp [externSites, ar.externs _ m], fun _ m => by simp [syscallSites, ar.syscalls _ m]⟩,
        ev₁, ev₂, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [hg.width₁, hn₁, a.hfirst, ar.visit, mv]), fun _ mv =>
        by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [hg.width₂, hn₂, a.hfirst, ar.visit, mv]), hoA,
        ctLowerOkArms_at hlowOk.1 a.hat⟩

/-- Dispatching the lowered `switch` case chain on a public scrutinee preserves `RefAgree` and
`SameLeak`. -/
private theorem switch_chain_sameLeak {pe scrut cases arms dflt}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok) (q : SwitchChainIn g) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ q.chain q.fst₁' q.fst₂' := by
  have g₁ := grows_atomOperand' q.h₁
  have g₂ := grows_lowerExp' q.h₂
  have g₃ :=
    lowerCases_grows arms g.low.scope cases q.dfltCode q.op g.low.dest q.m₂ q.chain g.low.after q.h₃
  have ct₀ := hg.ct.tick.ofFresh q.g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  have ew₁ := q.aout.word₁
  have ew₂ := q.aout.word₂
  rw [Scalar.word_of_ne .w64 q.ts.notI32] at ew₁ ew₂
  have hle : q.sd.scalar.size .w64 ≤ 2 ^ 64 := by cases q.sd.scalar <;> decide
  have mkReady :
    ∀ {run : Run .w64} {fst0 fst' : Flat.State 64} {st : Core.State},
      Inv run g.low.scope q.m₀ st.tick fst0 →
        q.op.eval fst'.frame = BitVec.ofNat 64 q.n →
        scrut.eval .w64 st.cells = some (.scalar q.sd.scalar q.n) →
        ChainReady q.m₂ fst' q.op cases q.n :=
    @fun run fst0 fst' st inv₀ ew vs =>
      ⟨by decide, ew, fun j hj =>
        Nat.lt_of_lt_of_le
          (atomOperand_below (c := ⟨run, g.low.scope, q.m₀, st.tick, fst0⟩) inv₀
            ⟨scrut, q.c₁, j, q.m₁⟩
            (by
              have h₁ := q.h₁
              rw [hj] at h₁
              exact h₁))
          g₂.slots,
        Nat.lt_of_lt_of_le (inv₀.atom_lt vs) hle, fun c' hc' =>
        Nat.lt_of_lt_of_le (q.ts.fits c' hc')
          (by
            rw [hg.r₁.before.agrees.width, hg.ct.inv₁.scopeWidth]
            exact hle)⟩
  exact
    cases_sameLeak (env := ⟨pe.lctx₁, pe.lctx₂, g.low.scope, q.dfltCode, q.op, g.low.dest, q.n⟩)
      cases arms (st := ⟨q.m₂, g.low.after, q.chain, q.fst₁', q.fst₂'⟩)
      ⟨q.h₃, mkReady ct₀.inv₁ ew₁ q.vScrut₁, mkReady ct₀.inv₂ ew₂ q.vScrut₂,
        fun hnone f1 f2 of1 of2 => by
        dsimp only at hnone
        have hn₁ : scrut.evalNat .w64 g.st₁.cells = some q.n := by simp [Atom.evalNat, q.vScrut₁]
        have hn₂ : scrut.evalNat .w64 g.st₂.cells = some q.n := by simp [Atom.evalNat, q.vScrut₂]
        have hlowOk := hg.hlow
        simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
        have ev₁ := hg.r₁.eval
        have ev₂ := hg.r₂.eval
        simp only [Exp.eval, hg.width₁, hg.width₂, hn₁, hn₂, hnone] at ev₁ ev₂
        exact
          runBranch hg
            ⟨q.hod_out, dflt, q.m₁, q.m₂, q.dfltCode, q.sd.dfltTy, f1, f2, g.out₁, g.out₂,
              q.g₀.trans g₁, g₃,
              (q.aout.fresh₁.mono q.g₀.slots).trans (of1.mono (q.g₀.trans (g₁.trans g₂)).slots),
              (q.aout.fresh₂.mono q.g₀.slots).trans (of2.mono (q.g₀.trans (g₁.trans g₂)).slots),
              q.ihDflt, q.h₂, q.ts.dfltTyped, (join_some q.ts.joined).2, q.borrowDflt, by
              sites_within, ev₁, ev₂, fun _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₁, hn₁, hnone, mv]), fun _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₂, hn₂, hnone, mv]), q.hod, hlowOk.2⟩,
        switch_chain_arm hg q⟩

/-- Switches `.switch scrut cases arms dflt` preserve `RefAgree` and `SameLeak`. -/
private theorem switch_sameLeak {pe scrut cases arms dflt} (ihArms : SameLeakArmsHyp pe arms)
    (ihDflt : SameLeakHyp pe dflt) : SameLeakHyp pe (.switch scrut cases arms dflt) := fun g hg =>
  by
  obtain ⟨r0, m₀, h₀⟩ := mBind_ok (by simpa only [lowerExp_switch] using hg.r₁.before.lowered)
  rcases r0 with ⟨_, _, scrutTyL⟩
  have hnw : Ty.isWide g.low.scope.width scrutTyL = false := by
    rw [hg.ct.inv₁.scopeWidth]
    exact not_isWide_w64 scrutTyL
  obtain ⟨r1, m₁, h₁⟩ := mBind_ok (by simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using h₀.2)
  rcases r1 with ⟨c₁, op⟩
  obtain ⟨dfltCode, m₂, h₂⟩ := mBind_ok h₁.2
  obtain ⟨chain, a₃, h₃⟩ := mBind_ok h₂.2
  obtain ⟨hcode, ha₃⟩ := M.pure_ok.1 h₃.2
  have h₃' :
    lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ = .ok (chain, g.low.after) := by
    rw [← ha₃]
    exact h₃.1
  obtain ⟨sd, hts⟩ := typed_switch_out hg.r₁.before.typed
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨rB_arms, borrowArms, hb2⟩ := exBind_ok hb1
  obtain ⟨rB_dflt, borrowDflt, _⟩ := exBind_ok hb2
  obtain ⟨la, hla, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨hoa_out, hoa, hchk2⟩ := exBind_ok hchk
  obtain ⟨hod_out, hod, _⟩ := exBind_ok hchk2
  have hla0 : la.isSecret = false := Bool.eq_false_iff.2 hns
  have ev₁ := hg.r₁.eval
  simp only [Exp.eval, hg.width₁] at ev₁
  cases hn₁ : scrut.evalNat .w64 g.st₁.cells <;> simp [hn₁] at ev₁
  rename_i n
  obtain ⟨s', vScrut₁⟩ : ∃ s', scrut.eval .w64 g.st₁.cells = some (.scalar s' n) := by
    cases h : Atom.eval .w64 g.st₁.cells scrut <;> simp only [Atom.evalNat, h] at hn₁
    · cases hn₁
    cases ‹Val› <;> cases hn₁
    exact ⟨_, rfl⟩
  have hseq := hg.ct.inv₁.tick.atom_scalar hg.r₁.before.agrees hts.scrutTy vScrut₁
  rw [hseq] at vScrut₁
  have vScrut₂ : scrut.eval .w64 g.st₂.cells = some (.scalar sd.scalar n) := by
    rw [← Rel.atom_eq (q := ⟨.w64, scrut, la⟩) hg.ct.rel ⟨hla, hla0⟩, vScrut₁]
  have g₀ := grows_atomSrc' h₀.1
  have ct₀ := hg.ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fst₁', fst₂', aout⟩ :=
    atomOperand_pub_eq (req := ⟨scrut, c₁, op, m₁, la, sd.scalar, n⟩) ct₀ ⟨h₁.1, hla, hla0, vScrut₁⟩
  obtain ⟨href, slChain⟩ :=
    switch_chain_sameLeak hg
      ⟨sd, n, la, m₀, m₁, m₂, c₁, dfltCode, chain, op, fst₁', fst₂', hod_out, ihArms, ihDflt, g₀,
        h₁.1, h₂.1, h₃', hts, ⟨rB_arms, borrowArms⟩, ⟨rB_dflt, borrowDflt⟩, ⟨hoa_out, hoa⟩, hod,
        vScrut₁, vScrut₂, aout⟩
  exact
    ⟨href, by
      rw [← hcode]
      exact
        SameLeak.tick_seq (SameLeak.seq_normal ⟨aout.reach₁, aout.reach₂, aout.sameLeak⟩ slChain)⟩

/-- Static parameters fixed across an `arms_sameLeak` walk. This is data. -/
private structure ArmsWalkEnv where
  /-- first Flat leakage context -/
  lctx₁ : Flat.LeakCtx 64
  /-- second Flat leakage context -/
  lctx₂ : Flat.LeakCtx 64
  /-- lowering variable scope -/
  scope : Lower.Scope
  /-- enum payload types -/
  payloads : TyList
  /-- lowered tag operand -/
  op : Flat.Operand
  /-- enum payload source -/
  payload : Src
  /-- target destination -/
  dest : Dest
  /-- shared public enum tag -/
  n : Nat

/-- Per-step state for walking a lowered `matchEnum` arm chain. This is data. -/
private structure ArmsWalkState where
  /-- current variant index -/
  k : Nat
  /-- allocator state before the remaining chain -/
  m : Alloc
  /-- allocator state after the chain -/
  m' : Alloc
  /-- lowered chain statement -/
  code : Flat.Stmt
  /-- first Flat state before the remaining chain -/
  fst₁ : Flat.State 64
  /-- second Flat state before the remaining chain -/
  fst₂ : Flat.State 64

/-- Proof-only invariants for `arms_sameLeak`. -/
private structure ArmsWalkOk (env : ArmsWalkEnv) (arms : ExpList) (st : ArmsWalkState) (P : Prop) :
    Prop where
  /-- arm chain lowering equation -/
  lowered :
    lowerArms env.scope env.payloads arms st.k env.op env.payload env.dest st.m =
      .ok (st.code, st.m')
  /-- first run satisfies `ChainReady` -/
  r₁ : ChainReady st.m st.fst₁ env.op [] env.n
  /-- second run satisfies `ChainReady` -/
  r₂ : ChainReady st.m st.fst₂ env.op [] env.n
  /-- current variant index is at most `env.n` -/
  le : st.k ≤ env.n
  /-- remaining arms contain index `env.n - st.k` -/
  hsome : (armAt arms (env.n - st.k)).isSome
  /-- proof for the matching arm at tag `env.n` -/
  armOk :
    ∀ arm m₀ m₀' armCode,
      armAt arms (env.n - st.k) = some arm →
        lowerArms env.scope env.payloads (.cons arm .nil) env.n env.op env.payload env.dest m₀ =
          .ok (armCode, m₀') →
        Alloc.Grows st.m m₀ →
        Alloc.Grows m₀' st.m' →
        ∀ fst₁' fst₂',
          OnlyFresh st.m st.fst₁ fst₁' →
            OnlyFresh st.m st.fst₂ fst₂' → P ∧ SameLeak env.lctx₁ env.lctx₂ armCode fst₁' fst₂'

/-- Multi-arm step inputs for `arms_sameLeak_step`. This is data. -/
private structure ArmsStep where
  /-- head arm expression -/
  arm : Exp
  /-- second arm expression -/
  arm' : Exp
  /-- remaining arm expressions after `arm'` -/
  rest' : ExpList
  /-- current arm walk state -/
  st : ArmsWalkState

/-- One inductive step of `arms_sameLeak` when at least two arms remain. -/
private theorem arms_sameLeak_step {env : ArmsWalkEnv} {P : Prop} {s : ArmsStep}
    (h : ArmsWalkOk env (.cons s.arm (.cons s.arm' s.rest')) s.st P)
    (ih :
      ∀ st',
        ArmsWalkOk env (.cons s.arm' s.rest') st' P →
          P ∧ SameLeak env.lctx₁ env.lctx₂ st'.code st'.fst₁ st'.fst₂) :
    P ∧ SameLeak env.lctx₁ env.lctx₂ s.st.code s.st.fst₁ s.st.fst₂ := by
  have whole := h.lowered
  rw [lowerArms_cons] at whole
  cases hk : env.payloads.get? s.st.k with
  | none => simp [hk, M.bind_ok] at whole
  | some pty =>
    rw [hk] at whole
    obtain ⟨armCode, a₁, armLow⟩ := mBind_ok (mPure_bind_ok whole)
    obtain ⟨_, a₂, htest⟩ := mBind_ok (by simpa only [testEq] using armLow.2)
    obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok htest.1
    obtain ⟨others, a₃, othersLow⟩ := mBind_ok htest.2
    obtain ⟨hcode, hm'⟩ := M.pure_ok.1 othersLow.2
    have single :
      lowerArms env.scope env.payloads (.cons s.arm .nil) s.st.k env.op env.payload env.dest
          s.st.m =
        .ok (armCode, a₁) := by
      simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1
    have gArm :=
      lowerArms_grows (.cons s.arm .nil) env.scope env.payloads s.st.k env.op env.payload env.dest
        s.st.m armCode a₁ single
    have gOthers :=
      lowerArms_grows (.cons s.arm' s.rest') env.scope env.payloads (s.st.k + 1) env.op env.payload
        env.dest { a₁ with nextSlot := a₁.nextSlot + 1 } others a₃ othersLow.1
    have grows₁ := gArm.trans (Alloc.Grows.bump a₁ 1)
    have fresh₁ := OnlyFresh.set (fst := s.st.fst₁) gArm.slots
    have fresh₂ := OnlyFresh.set (fst := s.st.fst₂) gArm.slots
    have stepRun {f : Flat.State 64} {val : Word 64} (hr : ChainReady s.st.m f env.op [] env.n) :
      ChainReady { a₁ with nextSlot := a₁.nextSlot + 1 }
        { f with frame := f.frame.set a₁.nextSlot val } env.op [] env.n :=
      ⟨hr.w_pos, by rw [(OnlyFresh.set (fst := f) gArm.slots val).operand hr.below, hr.word],
        fun j hj => Nat.lt_of_lt_of_le (hr.below j hj) grows₁.slots, hr.small, by simp⟩
    rw [← hcode]
    exact
      sameLeak_testEq_ite
        ⟨a₁.nextSlot, env.n, s.st.k, env.op, armCode, others, h.r₁.word, h.r₂.word, h.r₁.small,
          Nat.lt_of_le_of_lt h.le h.r₁.small, fun same =>
          h.armOk s.arm s.st.m a₁ armCode (by simp [same, armAt]) (by rwa [same])
            (Alloc.Grows.refl _) ((Alloc.Grows.bump a₁ 1).trans (by rwa [← hm'])) _ _ (fresh₁ _)
            (fresh₂ _),
          fun same => by
          have hsub : env.n - s.st.k = env.n - (s.st.k + 1) + 1 := by
            have := h.le
            omega
          exact
            ih ⟨s.st.k + 1, { a₁ with nextSlot := a₁.nextSlot + 1 }, s.st.m', others, _, _⟩
              ⟨by simpa [hm'] using othersLow.1, stepRun h.r₁, stepRun h.r₂,
                Nat.lt_of_le_of_ne h.le (Ne.symm same), by simpa [hsub, armAt] using h.hsome,
                fun arm₀ m₀ m₀' code' hat hlow g₀ g₁ f1 f2 of1 of2 =>
                h.armOk arm₀ m₀ m₀' code' (by simpa [hsub, armAt] using hat) hlow (grows₁.trans g₀)
                  g₁ f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
                  ((fresh₂ _).trans (of2.mono grows₁.slots))⟩⟩

/-- Walking a lowered `matchEnum` arm chain on equal public tags preserves `SameLeak`. -/
private theorem arms_sameLeak {env : ArmsWalkEnv} {P : Prop} (arms : ExpList) {st : ArmsWalkState}
    (h : ArmsWalkOk env arms st P) : P ∧ SameLeak env.lctx₁ env.lctx₂ st.code st.fst₁ st.fst₂ := by
  cases arms with
  | nil =>
    have hl := h.lowered
    simp [lowerArms] at hl
  | cons arm rest =>
    cases rest with
    | nil =>
      have hnk : env.n = st.k := by
        have hs := h.hsome
        have hle := h.le
        cases hd : env.n - st.k <;>
          simp only [hd, armAt, Option.isSome_none, Bool.false_eq_true] at hs
        omega
      exact
        h.armOk arm st.m st.m' st.code (by simp [hnk, armAt])
          (by
            rw [hnk]
            exact h.lowered)
          (Alloc.Grows.refl _) (Alloc.Grows.refl _) st.fst₁ st.fst₂ (OnlyFresh.refl _ _)
          (OnlyFresh.refl _ _)
    | cons arm' rest' =>
      exact
        arms_sameLeak_step (s := ⟨arm, arm', rest', st⟩) h fun st' h' =>
          arms_sameLeak (.cons arm' rest') h'

/-- Data witnessing the memory home and encoded payload bytes of an enum. This is data. -/
private structure EnumAtData where
  /-- resolved memory home of the scrutinee enum -/
  eh : PathHome
  /-- encoded bytes of the active payload -/
  pb : List UInt8

/-- Bundled enum layout and address evidence for copying the payload in `matchEnum`. This is
proof-only evidence. -/
private structure EnumAt (rn : Run .w64) (scope : Lower.Scope) (payloads : TyList) (lin : Bool)
    (pty : Ty) (path : Path) (a o : Nat) (payload : Val) (fst fstP : Flat.State Width.w64.bits)
    (ed : EnumAtData) : Prop where
  /-- `homeIn` maps `path` to `ed.eh` -/
  hh : homeIn rn scope path = some ed.eh
  /-- `ed.eh` has the enum type -/
  homeTy : ed.eh.ty = .enum payloads lin
  /-- `ed.pb` is the encoding of `payload` -/
  penc : Ty.encodeIn .w64 (homeIn rn scope) pty payload = some ed.pb
  /-- payload bytes fit within the enum size -/
  payIn : Layout.payloadOffset .w64 (payloads.shapes .w64) + ed.pb.length ≤ ed.eh.ty.size .w64
  /-- memory in `fst` at the payload offset reads back `ed.pb` -/
  payRead :
    fst.mem.readBytes (ed.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) ed.pb.length =
      ed.pb
  /-- memory in `fst` at the payload offset is readable -/
  payRd :
    fst.mem.readable (ed.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) ed.pb.length =
      true
  /-- slot `a` plus offset `o` equals `ed.eh.addr` whenever the enum has positive size -/
  addr : 0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = ed.eh.addr

/-- Outcome of copying the active enum payload into a fresh local binding's home. This is
proof-only evidence returned by `matchEnum_copy_payload`. -/
private structure MatchCopyOut (rn : Run .w64) (low : Lowered) (aBind : Alloc) (nv : Var)
    (bindCode : Flat.Stmt) (st : Core.State) (payload : Val) (fst fstH fstB : Flat.State 64) :
    Prop where
  /-- Flat reaches `fstB` after running the payload copy -/
  reach : Reaches rn.flat bindCode fstH fstB
  /-- pushed-scope `Inv` holds after the payload copy -/
  inv : Inv rn (low.scope.push nv) aBind (st.tick.push payload) fstB
  /-- outer live slots and cells are preserved -/
  keeps : Keeps rn low.scope low.before none .none fst fstB

/-- Shared `matchEnum` context after resolving the scrutinee enum. This is data. -/
private structure MatchCtx (pe : PairEnv) (scrut : Core.Place) (arms : ExpList) where
  /-- ambient expression context for the `matchEnum` expression -/
  g : ExpCtx pe (.matchEnum scrut arms)
  /-- active arm expression selected by `tag` -/
  arm : Exp
  /-- enum payload types -/
  payloads : TyList
  /-- linearity flag of the enum type -/
  lin : Bool
  /-- resolved Core path of the scrutinee -/
  path : Path
  /-- active enum variant tag -/
  tag : Nat
  /-- base address slot of the resolved scrutinee -/
  a : Nat
  /-- byte offset of the resolved scrutinee -/
  o : Nat
  /-- active enum payload value -/
  payload : Val
  /-- scrutinee place label -/
  pl : PlaceLabel
  /-- constant-time check output for the arms -/
  oa : Out
  /-- first arm Core outcome before popping the payload -/
  outArm₁ : Core.Outcome
  /-- second arm Core outcome before popping the payload -/
  outArm₂ : Core.Outcome

/-- Proof-only invariants for `MatchCtx`. -/
private structure MatchCtx.Ok {pe scrut arms} (mc : MatchCtx pe scrut arms) : Prop where
  /-- ambient expression context is valid -/
  gok : mc.g.Ok
  /-- first expression outcome is `outArm₁.pop` -/
  hout₁ : mc.g.out₁ = mc.outArm₁.pop
  /-- second expression outcome is `outArm₂.pop` -/
  hout₂ : mc.g.out₂ = mc.outArm₂.pop
  /-- scrutinee place label -/
  hpl : placeLabel mc.g.cells scrut = .ok mc.pl
  /-- first Core scrutinee resolution -/
  hres₁ : scrut.resolve .w64 mc.g.st₁ = some mc.path
  /-- second Core scrutinee resolution -/
  hres₂ : scrut.resolve .w64 mc.g.st₂ = some mc.path
  /-- first Core scrutinee value -/
  hget₁ : mc.g.st₁.get mc.path = some (.enum mc.tag mc.payload)
  /-- second Core scrutinee value -/
  hget₂ : mc.g.st₂.get mc.path = some (.enum mc.tag mc.payload)
  /-- `mc.arm` is the `mc.tag`-th arm -/
  hat : armAt arms mc.tag = some mc.arm
  /-- first Core arm evaluation -/
  evalA₁ : mc.arm.eval pe.run₁.core (mc.g.st₁.tick.push mc.payload) = some mc.outArm₁
  /-- second Core arm evaluation -/
  evalA₂ : mc.arm.eval pe.run₂.core (mc.g.st₂.tick.push mc.payload) = some mc.outArm₂
  /-- arms type-check to `g.chk.ty` -/
  armsTyOk : Check.armsTy mc.g.chk.ctx mc.payloads arms = .ok mc.g.chk.ty
  /-- arms borrow-check -/
  borrowedArms :
    ∃ brRes,
      Borrow.borrowArms mc.g.chk.ctx mc.g.chk.loans mc.g.chk.liveAfter mc.payloads arms = .ok brRes
  /-- arms pass `ctCheckArms` -/
  hoa :
    LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, mc.g.retTree⟩ (⟨.leaf false, false⟩ :: mc.g.cells)
        false arms =
      .ok mc.oa
  /-- arms pass `ctLowerOkArms` -/
  hlowOk :
    ctLowerOkArms ⟨pe.lctx₁.labels, mc.g.retTree⟩ (⟨.leaf false, false⟩ :: mc.g.cells) false arms =
      true

/-- Data and proof premises for `matchEnum_arm_body`. This is data and proof. -/
private structure MatchArmBodyIn {pe scrut arms} (mc : MatchCtx pe scrut arms) where
  /-- active payload type -/
  pty : Ty
  /-- allocator state at arm entry -/
  m₀ : Alloc
  /-- allocator state after home setup -/
  aHome : Alloc
  /-- allocator state after payload copy -/
  aBind : Alloc
  /-- allocator state after arm body -/
  aBody : Alloc
  /-- home of payload binding -/
  nvH : Home
  /-- destination into payload home -/
  hdH : Dest
  /-- home setup statement -/
  hc : Flat.Stmt
  /-- payload copy statement -/
  bindCode : Flat.Stmt
  /-- lowered arm body statement -/
  bodyCode : Flat.Stmt
  /-- first Flat state after `resolvePlace` -/
  fstP₁ : Flat.State 64
  /-- second Flat state after `resolvePlace` -/
  fstP₂ : Flat.State 64
  /-- first Flat state at arm entry -/
  fstA₁ : Flat.State 64
  /-- second Flat state at arm entry -/
  fstA₂ : Flat.State 64
  /-- first Flat state after home setup -/
  fstH₁ : Flat.State 64
  /-- second Flat state after home setup -/
  fstH₂ : Flat.State 64
  /-- first enum memory home and encoded payload bytes -/
  ed₁ : EnumAtData
  /-- second enum memory home and encoded payload bytes -/
  ed₂ : EnumAtData
  /-- induction hypothesis for `mc.arm` -/
  ihArm : SameLeakHyp pe mc.arm
  /-- active payload type lookup -/
  hk : mc.payloads.get? mc.tag = some pty
  /-- allocator grows to arm entry -/
  gM₀ : Alloc.Grows mc.g.low.before m₀
  /-- allocator grows across home setup -/
  gHome : Alloc.Grows m₀ aHome
  /-- first run fits `aBody` -/
  fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes
  /-- second run fits `aBody` -/
  fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes
  /-- first run work fits `aBody` -/
  work₁ : aBody.work ≤ pe.run₁.work
  /-- second run work fits `aBody` -/
  work₂ : aBody.work ≤ pe.run₂.work
  /-- scrutinee base slot lies below `m₀.nextSlot` -/
  haM0 : mc.a < m₀.nextSlot
  /-- scrutinee base slot agrees after `resolvePlace` -/
  hmemP : fstP₁.frame.slots mc.a = fstP₂.frame.slots mc.a
  /-- first scrutinee base slot preserved into `fstH₁` -/
  aEq₁ : fstH₁.frame.slots mc.a = fstP₁.frame.slots mc.a
  /-- second scrutinee base slot preserved into `fstH₂` -/
  aEq₂ : fstH₂.frame.slots mc.a = fstP₂.frame.slots mc.a
  /-- first arm-entry state modifies only fresh slots -/
  freshA₁ : OnlyFresh mc.g.low.before { mc.g.fst₁ with cost := mc.g.fst₁.cost + 1 } fstA₁
  /-- second arm-entry state modifies only fresh slots -/
  freshA₂ : OnlyFresh mc.g.low.before { mc.g.fst₂ with cost := mc.g.fst₂.cost + 1 } fstA₂
  /-- paired invariant at arm entry -/
  ctA :
    CtInv
      ⟨pe.toPairRuns, mc.g.cells, mc.g.low.scope, m₀, mc.g.st₁.tick, mc.g.st₂.tick, fstA₁, fstA₂⟩
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns mc.g.low.scope m₀ aHome ⟨pty, nvH, false⟩ hc hdH fstA₁ fstA₂ fstH₁ fstH₂
  /-- payload copy lowering equation -/
  bindOk :
    copy .w64 pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
        aHome =
      .ok (bindCode, aBind)
  /-- arm body lowering equation -/
  bodyOk :
    lowerExp (mc.g.low.scope.push ⟨pty, nvH, false⟩) mc.arm mc.g.low.dest aBind =
      .ok (bodyCode, aBody)
  /-- first enum layout evidence -/
  ea₁ :
    EnumAt pe.run₁ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload mc.g.fst₁
      fstP₁ ed₁
  /-- second enum layout evidence -/
  ea₂ :
    EnumAt pe.run₂ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload mc.g.fst₂
      fstP₂ ed₂

/-- Per-run data and proof premises for copying an enum payload in `matchEnum`. This is data and
proof. -/
private structure MatchCopySide {pe scrut arms} {mc : MatchCtx pe scrut arms}
    (q : MatchArmBodyIn mc) (rs : RunSpec) where
  /-- Flat state right after `resolvePlace` -/
  fstP : Flat.State Width.w64.bits
  /-- Flat state at arm entry -/
  fstA : Flat.State Width.w64.bits
  /-- Flat state after home setup -/
  fstH : Flat.State Width.w64.bits
  /-- memory home and encoded payload bytes of the enum -/
  ed : EnumAtData
  /-- run lowers `mc.g.low` -/
  lowEq : rs.low = mc.g.low
  /-- run evaluates `.matchEnum scrut arms` -/
  expEq : rs.exp = .matchEnum scrut arms
  /-- final allocation fits in `rs.run.dataBytes` -/
  fitsAll : q.aBody.dataMax ≤ rs.run.dataBytes
  /-- body work fits in `rs.run.work` -/
  workAll : q.aBody.work ≤ rs.run.work
  /-- invariant holds at arm entry -/
  invA : Inv rs.run mc.g.low.scope q.m₀ rs.st.tick fstA
  /-- `LetHome` evidence for the fresh payload variable -/
  lh : LetHome rs.run mc.g.low.scope q.m₀ q.aHome ⟨q.pty, q.nvH, false⟩ q.hdH fstH
  /-- home setup modifies only fresh slots -/
  ofH : OnlyFresh q.m₀ fstA fstH
  /-- scrutinee enum layout evidence -/
  ea :
    EnumAt rs.run mc.g.low.scope mc.payloads mc.lin q.pty mc.path mc.a mc.o mc.payload rs.fst fstP
      ed
  /-- base address slot is unchanged from `fstP` to `fstH` -/
  aEq : fstH.frame.slots mc.a = fstP.frame.slots mc.a
  /-- arm-entry state modifies only fresh slots -/
  freshA : OnlyFresh mc.g.low.before { rs.fst with cost := rs.fst.cost + 1 } fstA
  /-- visits during `mc.arm` are visits during `rs.exp` -/
  hv :
    ∀ x ∈ Borrow.NoAlias.visits rs.run.core mc.arm (rs.st.tick.push mc.payload),
      x ∈ Borrow.NoAlias.visits rs.run.core rs.exp rs.st

/-- `CopyReady` holds for copying an enum payload from memory into a fresh local home. -/
private theorem matchEnum_copy_ready {pe scrut arms} {mc : MatchCtx pe scrut arms}
    {q : MatchArmBodyIn mc} {rs : RunSpec} (h : MatchCopySide q rs) :
    CopyReady (homeIn rs.run mc.g.low.scope) q.aHome q.aHome h.fstH q.pty mc.payload
      (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) q.hdH := by
  have hdest := h.lh.dest
  let readyH : StoreReady rs.run mc.g.low.scope q.aHome rs.st.tick h.fstH q.pty q.hdH :=
    ⟨(h.ofH.inv h.invA).realloc (h.invA.allocated.grow q.gHome), hdest,
      Nat.le_trans ((grows_copy' q.bindOk).trans (grows_lowerExp' q.bodyOk)).size h.fitsAll⟩
  have hpos : 0 < (Ty.enum mc.payloads mc.lin).size .w64 := by
    rw [← h.ea.homeTy]
    have :=
      Layout.roundUp_ge Width.w64.bytes (Layout.maxAlign (mc.payloads.shapes .w64))
        (Layout.maxAlign_pos _)
    have := h.ea.payIn
    simp only [Layout.payloadOffset] at this
    have : Width.w64.bytes = 8 := rfl
    omega
  have srcAt :
    (h.fstH.frame.slots mc.a).toNat + (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)) =
      h.ed.eh.addr + Layout.payloadOffset .w64 (mc.payloads.shapes .w64) := by
    rw [h.aEq, ← h.ea.addr hpos]
    omega
  have hmem : h.fstH.mem = rs.fst.mem := h.ofH.mem.trans h.freshA.mem
  refine
    ⟨Nat.le_refl _,
      ⟨h.ed.pb, h.ea.penc, fun _ => by
        rw [srcAt]
        have := (h.invA.pathValue h.ea.hh).1
        have := h.ea.payIn
        omega, by
        rw [srcAt, hmem]
        exact h.ea.payRd, by
        rw [srcAt, hmem]
        exact h.ea.payRead⟩,
      fun n hn => by
      simp only [srcSlots, List.mem_singleton] at hn
      rw [hn]
      exact Nat.lt_of_lt_of_le q.haM0 q.gHome.slots, hdest.reads, hdest.fits, fun b p h' pos => by
      rw [h'] at readyH
      exact DestOk.room readyH pos,
      ⟨nofun, nofun, fun _ _ _ ha hhd heq => by
        cases ha
        have hlt :=
          h.lh.slotsAbove mc.a
            (by
              rw [heq]
              simp [destSlots, hhd])
        have haM0 := q.haM0
        omega⟩,
      fun _a _b _c _d hs hd' => by
      cases hs
      rw [srcAt]
      rw [hd'] at hdest
      dsimp only at hdest
      have hlen := Ty.encodeIn_length .w64 (homeIn rs.run mc.g.low.scope) _ _ _ h.ea.penc
      have hpay := h.ea.payIn
      have hap :=
        hdest.freshApart h.ea.hh (y :=
          h.ed.eh.addr + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)) ⟨by omega, by omega⟩
      omega⟩

/-- Copying the active enum payload into a fresh local home pushes it onto `Inv`. -/
private theorem matchEnum_copy_payload {pe scrut arms} {mc : MatchCtx pe scrut arms}
    {q : MatchArmBodyIn mc} {rs : RunSpec} (r : OneRun rs) (h : MatchCopySide q rs) :
    ∃ fstB : Flat.State 64,
      MatchCopyOut rs.run mc.g.low q.aBind ⟨q.pty, q.nvH, false⟩ q.bindCode rs.st mc.payload rs.fst
        h.fstH fstB := by
  have gBind := grows_copy' q.bindOk
  have gBody := grows_lowerExp' q.bodyOk
  have hcr := matchEnum_copy_ready h
  obtain ⟨fstB, ch, hcs⟩ := copy_stored (ctx := rs.run.flat) hcr q.bindOk
  have unitImp : q.pty = .unit → mc.payload = .unit := fun h' => by
    have hp := h.ea.penc
    rw [h'] at hp
    cases hpay : mc.payload <;> simp only [hpay, Ty.encodeIn, Option.some.injEq, reduceCtorEq] at hp
    rfl
  let readyH : StoreReady rs.run mc.g.low.scope q.aHome rs.st.tick h.fstH q.pty q.hdH :=
    ⟨(h.ofH.inv h.invA).realloc (h.invA.allocated.grow q.gHome), h.lh.dest,
      Nat.le_trans (gBind.trans gBody).size h.fitsAll⟩
  obtain ⟨kB, invB, holdsB⟩ := stored_fresh readyH hcs.2.2
  have fh := (h.lh.fresh q.aBind gBind (Nat.le_trans gBody.size h.fitsAll)).mono q.gM₀
  have kB' :
    Keeps rs.run mc.g.low.scope q.aHome (some q.pty) q.hdH h.fstH
      { fstB with cost := fstB.cost + ch } :=
    ⟨kB.slots, kB.bytes⟩
  have hcost : ch ≤ rs.run.work := by
    have := hcs.1
    have := gBody.work
    have := h.workAll
    omega
  have hv_self := ((Bool.and_eq_true _ _).mp (r.before.sound _ (h.hv _ (visits_self _ _ _))).1).1
  have hcb : fstB.cost + ch ≤ (rs.run.work + 1) * rs.st.tick.steps := by
    have hsc := hcs.2.2.cost
    have hofc := h.ofH.cost
    have hinvC := r.before.inv.cost
    simpa [hsc, hofc, h.freshA.cost, Core.State.tick] using charge_le hinvC hcost
  have hinvBefore := r.before.inv
  rw [h.lowEq] at hinvBefore
  have hinvPush :
    Inv rs.run (mc.g.low.scope.push ⟨q.pty, q.nvH, false⟩) q.aBind (rs.st.tick.push mc.payload)
      { fstB with cost := fstB.cost + ch } :=
    ((invB.realloc hinvBefore.allocated).withCost (cost := fstB.cost + ch) hcb).push fh
      (h.lh.holds _ _ _ (kB.reads h.lh.dest) unitImp holdsB) hv_self
  exact
    ⟨{ fstB with cost := fstB.cost + ch }, hcs.2.1, hinvPush,
      (Keeps.tick.then (h.freshA.trans (h.ofH.mono q.gM₀.slots)).keeps).then
        (Keeps.fromFresh kB' (q.gM₀.trans q.gHome)
          (fun n hn => Nat.le_trans q.gM₀.slots (h.lh.slotsAbove n hn)) fun _ cell ht hc s hs pos =>
          by
          cases ht
          have := h.lh.bytesAbove cell (by simpa [destCell] using hc) s hs pos
          have := q.gM₀.top
          omega)⟩

/-- Copying an enum payload into a fresh local binding's home is `SafeFlat`. -/
private theorem matchEnum_arm_copy_safe {pe scrut arms} {mc : MatchCtx pe scrut arms}
    (q : MatchArmBodyIn mc) :
    ∃ post, SafeFlat ((SlotSet.ofSlot mc.a).or (.ofDest q.hdH)) q.bindCode post :=
  ⟨_,
    safe_copy (s := ⟨(SlotSet.ofSlot mc.a).or (.ofDest q.hdH), q.aHome, q.aBind⟩) (req :=
      ⟨q.pty, .mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)), q.hdH⟩)
      ⟨fun k hk =>
        hk.elim
          (fun h' => by
            subst h'
            exact Nat.lt_of_lt_of_le q.haM0 q.gHome.slots)
          (q.hp.hdA.bounded k),
        fun _ _ hs => by
        dsimp only at hs
        cases hs
        simp, fun _ _ hdp => by
        dsimp only at hdp
        simp [hdp], fun _ _ g hs hdp => by
        dsimp only at hs hdp
        obtain ⟨h1, _⟩ := Src.mem.inj hs
        rw [← h1]
        have hs := q.hp.lh₁.slotsAbove g (by simp [hdp, destSlots])
        have hm := q.haM0
        omega⟩
      q.bindOk⟩

/-- Paired payload-copy result for `matchEnum_arm_body`. This is proof-only evidence. -/
private structure MatchArmCopyPair {pe scrut arms} {mc : MatchCtx pe scrut arms}
    (q : MatchArmBodyIn mc) (fstB₁ fstB₂ : Flat.State 64) : Prop where
  /-- first run payload copy evidence -/
  mc₁ :
    MatchCopyOut pe.run₁ mc.g.low q.aBind ⟨q.pty, q.nvH, false⟩ q.bindCode mc.g.st₁ mc.payload
      mc.g.fst₁ q.fstH₁ fstB₁
  /-- second run payload copy evidence -/
  mc₂ :
    MatchCopyOut pe.run₂ mc.g.low q.aBind ⟨q.pty, q.nvH, false⟩ q.bindCode mc.g.st₂ mc.payload
      mc.g.fst₂ q.fstH₂ fstB₂
  /-- payload copy emits equal Flat leakage traces -/
  slBind : SameLeak pe.lctx₁ pe.lctx₂ q.bindCode q.fstH₁ q.fstH₂

/-- Proof-only premises for `matchEnum_arm_visits`. -/
private structure MatchVisitIn {pe scrut arms} (mc : MatchCtx pe scrut arms) (run : Run .w64)
    (st : Core.State) : Prop where
  /-- selected arm matches `mc.tag` -/
  hat : armAt arms mc.tag = some mc.arm
  /-- scrutinee resolves to `mc.path` in `st` -/
  hres : scrut.resolve .w64 st = some mc.path
  /-- `mc.path` holds the matched enum value in `st` -/
  hget : st.get mc.path = some (.enum mc.tag mc.payload)
  /-- Core run width is 64-bit -/
  hw : run.core.width = .w64

/-- Visits during the selected `matchEnum` arm are visits during `.matchEnum scrut arms`. -/
private theorem matchEnum_arm_visits {pe scrut arms} {mc : MatchCtx pe scrut arms} {run : Run .w64}
    {st : Core.State} (h : MatchVisitIn mc run st) :
    ∀ v ∈ Borrow.NoAlias.visits run.core mc.arm (st.tick.push mc.payload),
      v ∈ Borrow.NoAlias.visits run.core (.matchEnum scrut arms) st :=
  fun _ mv => by
  have ar := armAt_some h.hat
  rw [Borrow.NoAlias.visits.eq_def]
  exact List.mem_cons_of_mem _ (by simp [h.hw, h.hres, h.hget, ar.visit, mv])

/-- Copying the active enum payload across both runs produces `MatchArmCopyPair`. -/
private theorem matchEnum_arm_copy_pair {pe scrut arms} {mc : MatchCtx pe scrut arms} (hmc : mc.Ok)
    (q : MatchArmBodyIn mc) : ∃ fstB₁ fstB₂, MatchArmCopyPair q fstB₁ fstB₂ := by
  have hdaH := q.hp.of₁.dataAddr.trans (q.ctA.dataAddrEq.trans q.hp.of₂.dataAddr.symm)
  obtain ⟨_, hbind_sf⟩ := matchEnum_arm_copy_safe q
  obtain ⟨fstB₁, mc₁⟩ :=
    matchEnum_copy_payload hmc.gok.r₁
      ⟨q.fstP₁, q.fstA₁, q.fstH₁, q.ed₁, rfl, rfl, q.fits₁, q.work₁, q.ctA.inv₁, q.hp.lh₁, q.hp.of₁,
        q.ea₁, q.aEq₁, q.freshA₁,
        matchEnum_arm_visits (mc := mc)
          ⟨hmc.hat, hmc.hres₁, hmc.hget₁, hmc.gok.ct.inv₁.runOk.coreWidth⟩⟩
  obtain ⟨fstB₂, mc₂⟩ :=
    matchEnum_copy_payload hmc.gok.r₂
      ⟨q.fstP₂, q.fstA₂, q.fstH₂, q.ed₂, rfl, rfl, q.fits₂, q.work₂, q.ctA.inv₂, q.hp.lh₂, q.hp.of₂,
        q.ea₂, q.aEq₂, q.freshA₂,
        matchEnum_arm_visits (mc := mc)
          ⟨hmc.hat, hmc.hres₂, hmc.hget₂, hmc.gok.ct.inv₂.runOk.coreWidth⟩⟩
  have slBind :=
    (SafeFlatBr.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) hbind_sf
        ⟨(FrameAgree.ofSlot hdaH (q.aEq₁.trans (q.hmemP.trans q.aEq₂.symm))).or
            (q.hp.hdA.frameAgree hdaH),
          hmc.gok.ct.reach₁ mc₁.reach, hmc.gok.ct.reach₂ mc₂.reach⟩).1
  exact ⟨fstB₁, fstB₂, mc₁, mc₂, slBind⟩

/-- Copying the active enum payload and running the selected `matchEnum` arm body preserves
`RefAgree` and `SameLeak`. -/
private theorem matchEnum_arm_body {pe scrut arms} {mc : MatchCtx pe scrut arms} (hmc : mc.Ok)
    (q : MatchArmBodyIn mc) :
    RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [q.hc, q.bindCode, q.bodyCode]) q.fstA₁ q.fstA₂ := by
  have ar := armAt_some hmc.hat
  obtain ⟨tyArm, typedArm, same⟩ := armsTy_at hmc.armsTyOk hmc.hat q.hk
  obtain ⟨_, br⟩ := hmc.borrowedArms
  obtain ⟨_, borrowArm⟩ :=
    borrowArms_at_ok
      ⟨mc.g.chk.ctx, mc.g.chk.loans, mc.g.chk.liveAfter, mc.payloads, arms, mc.tag, mc.arm, q.pty⟩
      br hmc.hat q.hk
  obtain ⟨oArm, hoArm⟩ := ctCheckArms_at hmc.hoa hmc.hat
  obtain ⟨fstB₁, fstB₂, cp⟩ := matchEnum_arm_copy_pair hmc q
  have swArm : SitesWithin mc.arm (.matchEnum scrut arms) :=
    ⟨fun _ m => by simpa [callSites] using ar.calls _ m, fun _ m => by
      simpa [externSites] using ar.externs _ m, fun _ m => by
      simpa [syscallSites] using ar.syscalls _ m⟩
  have hrf : Borrow.NoAlias.refFree mc.payload = true := by
    simpa [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] using
      hmc.gok.ct.rel.holds₁.get_free (pr := ⟨mc.path, mc.pl.tree, .enum mc.tag mc.payload⟩)
        (hmc.gok.ct.rel.holds₁.resolve (q := ⟨.w64, scrut, mc.pl, mc.path⟩) ⟨hmc.hpl, hmc.hres₁⟩)
        hmc.hget₁
  have gBind := grows_copy' q.bindOk
  have gBody := grows_lowerExp' q.bodyOk
  have fh₁ := (q.hp.lh₁.fresh q.aBind gBind (Nat.le_trans gBody.size q.fits₁)).mono q.gM₀
  have fh₂ := (q.hp.lh₂.fresh q.aBind gBind (Nat.le_trans gBody.size q.fits₂)).mono q.gM₀
  let nv : Var := ⟨q.pty, q.nvH, false⟩
  obtain ⟨hrefBody, slBody⟩ :=
    q.ihArm
      ⟨mc.g.retTree, ⟨.leaf false, false⟩ :: mc.g.cells, oArm,
        ⟨mc.g.low.scope.push nv, mc.g.low.dest, q.aBind, q.aBody, q.bodyCode⟩,
        ⟨mc.g.chk.ctx.push q.pty .payload, tyArm, mc.g.chk.loans, mc.g.chk.liveAfter⟩,
        mc.g.st₁.tick.push mc.payload, mc.g.st₂.tick.push mc.payload, fstB₁, fstB₂, mc.outArm₁,
        mc.outArm₂⟩
      ⟨hmc.gok.ct.update
          ⟨rfl, cp.mc₁.inv, cp.mc₂.inv,
            LabelSound.Rel.push_free (p := ⟨.leaf false, mc.payload, mc.payload⟩)
              hmc.gok.ct.rel.tick ⟨hrf, hrf, ValAgree.refl (.leaf false) _⟩,
            refAgree_push_nonref hmc.gok.ct.tick.refAgree⟩,
        hmc.gok.rctx.sub fun s sg m => swArm.1 (s, sg) m,
        pushVar_oneRun hmc.gok.r₁
          ⟨mc.arm, nv, q.aBind, q.aBody, q.bodyCode, tyArm, .payload, mc.g.chk.loans, mc.g.st₁.tick,
            fstB₁, mc.payload, mc.outArm₁, fh₁, cp.mc₁.keeps, cp.mc₁.inv,
            hmc.gok.r₁.before.agrees.push nv (binder := .payload) rfl, q.fits₁, q.work₁, q.bodyOk,
            typedArm, same, ⟨_, borrowArm⟩, swArm, hmc.evalA₁,
            matchEnum_arm_visits (mc := mc)
              ⟨hmc.hat, hmc.hres₁, hmc.hget₁, hmc.gok.ct.inv₁.runOk.coreWidth⟩⟩,
        pushVar_oneRun hmc.gok.r₂
          ⟨mc.arm, nv, q.aBind, q.aBody, q.bodyCode, tyArm, .payload, mc.g.chk.loans, mc.g.st₂.tick,
            fstB₂, mc.payload, mc.outArm₂, fh₂, cp.mc₂.keeps, cp.mc₂.inv,
            hmc.gok.r₂.before.agrees.push nv (binder := .payload) rfl, q.fits₂, q.work₂, q.bodyOk,
            typedArm, same, ⟨_, borrowArm⟩, swArm, hmc.evalA₂,
            matchEnum_arm_visits (mc := mc)
              ⟨hmc.hat, hmc.hres₂, hmc.hget₂, hmc.gok.ct.inv₂.runOk.coreWidth⟩⟩,
        hoArm, ctLowerOkArms_at hmc.hlowOk hmc.hat,
        destAgree_of_keeps
          ⟨mc.g.low.before, q.aBind, none, .none, mc.g.low.dest, mc.g.fst₁, mc.g.fst₂, fstB₁, fstB₂,
            hmc.gok.hd, hmc.gok.hnc, fh₁.grows, cp.mc₁.keeps, cp.mc₂.keeps, by simp [destWrites]⟩,
        destNotCell_push ⟨⟨_, _, hmc.gok.hd⟩, hmc.gok.hnc, fh₁, fh₂⟩⟩
  exact
    ⟨hrefBody.pop,
      SameLeak.seq_normal ⟨q.hp.r₁, q.hp.r₂, q.hp.sl⟩
        (SameLeak.seq_normal
          ⟨hmc.gok.ct.reach₁ cp.mc₁.reach, hmc.gok.ct.reach₂ cp.mc₂.reach, cp.slBind⟩ slBody)⟩

/-- Data and proof premises for `matchEnum_dispatch`. This is data and proof. -/
private structure MatchDispIn {pe scrut arms} (mc : MatchCtx pe scrut arms) where
  /-- allocator state after `resolvePlace` -/
  m₁ : Alloc
  /-- lowered scrutinee resolution code -/
  rcode : Flat.Stmt
  /-- Flat load width for enum tag -/
  tagW : Flat.Width
  /-- lowered arm dispatch chain -/
  chain : Flat.Stmt
  /-- first Flat state after `resolvePlace` -/
  fstP₁ : Flat.State 64
  /-- second Flat state after `resolvePlace` -/
  fstP₂ : Flat.State 64
  /-- induction hypothesis for all arms -/
  ihArms : SameLeakArmsHyp pe arms
  /-- allocator grows across `resolvePlace` -/
  g₁ : Alloc.Grows mc.g.low.before m₁
  /-- tag load width matches 64-bit word bytes -/
  tagBytes : tagW.bytes = Width.w64.bytes
  /-- arm chain lowering equation -/
  chainOk :
    lowerArms mc.g.low.scope mc.payloads arms 0 (.slot m₁.nextSlot)
        (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) mc.g.low.dest
        { m₁ with nextSlot := m₁.nextSlot + 1 } =
      .ok (chain, mc.g.low.after)
  /-- lowered code decomposes as `[tick 1, rcode, load tag, chain]` -/
  hcode : seqs [.tick 1, rcode, .load m₁.nextSlot tagW (.slot mc.a) mc.o, chain] = mc.g.low.code
  /-- scrutinee place resolution evidence -/
  pok :
    PlaceOk mc.g.ctState.tick
      ⟨mc.g.chk.ctx, scrut, ⟨rcode, .mem mc.a mc.o, .enum mc.payloads mc.lin⟩, m₁,
        .enum mc.payloads mc.lin, mc.path⟩
      fstP₁ fstP₂

/-- Witness data returned by `matchEnum_load_pair`. This is data. -/
private structure MatchLoadData where
  /-- active payload type -/
  pty : Ty
  /-- first enum memory home and encoded payload bytes -/
  ed₁ : EnumAtData
  /-- second enum memory home and encoded payload bytes -/
  ed₂ : EnumAtData

/-- Paired tag-load and enum-layout evidence produced by `matchEnum_load_pair`. This is
proof-only evidence. -/
private structure MatchLoadOut {pe scrut arms} (mc : MatchCtx pe scrut arms) (q : MatchDispIn mc)
    (d : MatchLoadData) : Prop where
  /-- active payload type lookup -/
  getTy : mc.payloads.get? mc.tag = some d.pty
  /-- tag fits in a 64-bit word -/
  small : mc.tag < 2 ^ Width.w64.bits
  /-- first tag load reaches the updated frame -/
  r₁L :
    Reaches pe.lctx₁.ctx (.load q.m₁.nextSlot q.tagW (.slot mc.a) mc.o) q.fstP₁
      { q.fstP₁ with frame := q.fstP₁.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  /-- second tag load reaches the updated frame -/
  r₂L :
    Reaches pe.lctx₂.ctx (.load q.m₁.nextSlot q.tagW (.slot mc.a) mc.o) q.fstP₂
      { q.fstP₂ with frame := q.fstP₂.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  /-- tag load emits equal leakage traces -/
  slL : SameLeak pe.lctx₁ pe.lctx₂ (.load q.m₁.nextSlot q.tagW (.slot mc.a) mc.o) q.fstP₁ q.fstP₂
  /-- first enum layout evidence -/
  ea₁ :
    EnumAt pe.run₁ mc.g.low.scope mc.payloads mc.lin d.pty mc.path mc.a mc.o mc.payload mc.g.fst₁
      q.fstP₁ d.ed₁
  /-- second enum layout evidence -/
  ea₂ :
    EnumAt pe.run₂ mc.g.low.scope mc.payloads mc.lin d.pty mc.path mc.a mc.o mc.payload mc.g.fst₂
      q.fstP₂ d.ed₂

/-- Per-arm lowering and fresh-slot premises for `matchEnum_arm_sameLeak`. This is data and
proof. -/
private structure MatchArmIn {pe scrut arms} (mc : MatchCtx pe scrut arms) (q : MatchDispIn mc)
    (md : MatchLoadData) where
  /-- allocator state at arm entry -/
  m₀ : Alloc
  /-- allocator state after arm lowering -/
  m₀' : Alloc
  /-- lowered single-arm statement -/
  armCode : Flat.Stmt
  /-- first Flat state at arm entry -/
  fstA₁ : Flat.State 64
  /-- second Flat state at arm entry -/
  fstA₂ : Flat.State 64
  /-- single-arm lowering equation -/
  lowA :
    lowerArms mc.g.low.scope mc.payloads (.cons mc.arm .nil) mc.tag (.slot q.m₁.nextSlot)
        (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) mc.g.low.dest m₀ =
      .ok (armCode, m₀')
  /-- allocator grows across preceding tag tests -/
  g₀ : Alloc.Grows { q.m₁ with nextSlot := q.m₁.nextSlot + 1 } m₀
  /-- allocator grows after this arm -/
  g₁' : Alloc.Grows m₀' mc.g.low.after
  /-- first tag tests modify only fresh slots -/
  freshT₁ :
    OnlyFresh { q.m₁ with nextSlot := q.m₁.nextSlot + 1 }
      { q.fstP₁ with frame := q.fstP₁.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₁
  /-- second tag tests modify only fresh slots -/
  freshT₂ :
    OnlyFresh { q.m₁ with nextSlot := q.m₁.nextSlot + 1 }
      { q.fstP₂ with frame := q.fstP₂.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₂
  /-- paired tag-load and enum-layout evidence -/
  lo : MatchLoadOut mc q md

/-- A single selected `matchEnum` arm after tag dispatch preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_arm_sameLeak {pe scrut arms} {mc : MatchCtx pe scrut arms}
    {q : MatchDispIn mc} {md : MatchLoadData} (hmc : mc.Ok) (a : MatchArmIn mc q md) :
    RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ a.armCode a.fstA₁ a.fstA₂ := by
  have hlowA := mPure_bind_ok (by simpa only [lowerArms, a.lo.getTy] using a.lowA)
  obtain ⟨_, _, hwithin⟩ := mBind_ok hlowA
  obtain ⟨hcodeA, htopA⟩ := M.pure_ok.1 hwithin.2
  obtain ⟨_, inner, hwithin_top⟩ := withinScope_ok hwithin.1
  obtain ⟨vhome, aFor, homeOk⟩ := mBind_ok inner
  obtain ⟨hdPair, aHome, destOk⟩ := mBind_ok homeOk.2
  rcases hdPair with ⟨hc, hdH⟩
  obtain ⟨bindCode, aBind, bindOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aBody, bodyOk⟩ := mBind_ok bindOk.2
  obtain ⟨codeEq, haBody⟩ := M.pure_ok.1 bodyOk.2
  have gM := q.g₁.trans (Alloc.Grows.bump _ 1)
  have gM₀ := gM.trans a.g₀
  have bindOk64 :
    copy .w64 md.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
        aHome =
      .ok (bindCode, aBind) := by
    have hb := bindOk.1
    dsimp only at hb
    rwa [hmc.gok.ct.inv₁.scopeWidth] at hb
  have freshA₁ :=
    (q.pok.found₁.fresh.trans (OnlyFresh.set q.g₁.slots (BitVec.ofNat 64 mc.tag))).trans
      (a.freshT₁.mono gM.slots)
  have freshA₂ :=
    (q.pok.found₂.fresh.trans (OnlyFresh.set q.g₁.slots (BitVec.ofNat 64 mc.tag))).trans
      (a.freshT₂.mono gM.slots)
  have ctA := hmc.gok.ct.tick.ofFresh gM₀ freshA₁ freshA₂
  have fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes := by
    simpa [haBody, ← htopA, hwithin_top] using Nat.le_trans a.g₁'.size hmc.gok.r₁.before.fits
  have fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes := by
    simpa [haBody, ← htopA, hwithin_top] using Nat.le_trans a.g₁'.size hmc.gok.r₂.before.fits
  have gTail := (grows_copy' bindOk64).trans (grows_lowerExp' bodyOk.1)
  obtain ⟨fstH₁, fstH₂, hp⟩ :=
    homeShape_sameLeak ctA
      ⟨aHome, ⟨md.pty, vhome, false⟩, hc, hdH,
        homeShape ⟨mc.g.low.scope.width, md.pty, a.m₀, aFor, aHome, vhome, hc, hdH⟩ homeOk.1
          destOk.1,
        Nat.le_trans gTail.size fits₁, Nat.le_trans gTail.size fits₂⟩
  have aBelow : mc.a < q.m₁.nextSlot := (q.pok.found₁.below mc.a (by simp [locSlots])).1
  have ha_m1 : mc.a < ({ q.m₁ with nextSlot := q.m₁.nextSlot + 1 } : Alloc).nextSlot :=
    Nat.lt_of_lt_of_le aBelow (Nat.le_succ _)
  have ha_m0 : mc.a < a.m₀.nextSlot := Nat.lt_of_lt_of_le ha_m1 a.g₀.slots
  rw [← hcodeA, ← codeEq]
  exact
    matchEnum_arm_body hmc
      ⟨md.pty, a.m₀, aHome, aBind, aBody, vhome, hdH, hc, bindCode, bodyCode, q.fstP₁, q.fstP₂,
        a.fstA₁, a.fstA₂, fstH₁, fstH₂, md.ed₁, md.ed₂, sameLeakArmsHyp_at q.ihArms hmc.hat,
        a.lo.getTy, gM₀, (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1), fits₁, fits₂,
        by
        simpa [haBody, ← htopA, hwithin_top] using
          Nat.le_trans a.g₁'.work hmc.gok.r₁.before.workFits,
        by
        simpa [haBody, ← htopA, hwithin_top] using
          Nat.le_trans a.g₁'.work hmc.gok.r₂.before.workFits,
        ha_m0, q.pok.memEq mc.a mc.o rfl, by
        simpa [CtState.tick, CtState.withFresh, a.freshT₁.slots mc.a ha_m1, Flat.Frame.set,
          Nat.ne_of_lt aBelow] using hp.of₁.slots mc.a ha_m0,
        by
        simpa [CtState.tick, CtState.withFresh, a.freshT₂.slots mc.a ha_m1, Flat.Frame.set,
          Nat.ne_of_lt aBelow] using hp.of₂.slots mc.a ha_m0,
        freshA₁, freshA₂, ctA, hp, bindOk64, bodyOk.1, a.lo.ea₁, a.lo.ea₂⟩

/-- Per-run enum-tag load premises extending `MatchDispIn`. This is data and proof. -/
private structure MatchTagSide {pe scrut arms} {mc : MatchCtx pe scrut arms}
    (q : MatchDispIn mc) where
  /-- 64-bit simulation run -/
  rn : Run .w64
  /-- Core state before `matchEnum` -/
  st : Core.State
  /-- initial Flat state -/
  fst : Flat.State Width.w64.bits
  /-- post-resolution Flat state -/
  fstP : Flat.State Width.w64.bits
  /-- resolved memory home -/
  eh : PathHome
  /-- ticked simulation invariant holds -/
  inv : Inv rn mc.g.low.scope mc.g.low.before st.tick { fst with cost := fst.cost + 1 }
  /-- `homeIn` maps `mc.path` to `eh` -/
  hh : homeIn rn mc.g.low.scope mc.path = some eh
  /-- `eh` has the enum type -/
  hty : eh.ty = .enum mc.payloads mc.lin
  /-- tag fits in a 64-bit word -/
  small : mc.tag < 2 ^ Width.w64.bits
  /-- enum size is at least one target word -/
  sge : Width.w64.bytes ≤ eh.ty.size .w64
  /-- tag bytes in memory match `mc.tag` -/
  tr : fst.mem.readBytes eh.addr Width.w64.bytes = Memory.natBytes mc.tag Width.w64.bytes
  /-- base slot plus offset equals `eh.addr` when size is positive -/
  ad : 0 < (Ty.enum mc.payloads mc.lin).size .w64 → (fstP.frame.slots mc.a).toNat + mc.o = eh.addr
  /-- resolution modified only fresh slots -/
  fr : OnlyFresh mc.g.low.before { fst with cost := fst.cost + 1 } fstP

/-- Loading an enum tag from memory reaches a frame with `q.m₁.nextSlot = BitVec.ofNat 64 mc.tag`. -/
private theorem matchEnum_load_tag {pe scrut arms} {mc : MatchCtx pe scrut arms}
    {q : MatchDispIn mc} (s : MatchTagSide q) :
    Reaches s.rn.flat (.load q.m₁.nextSlot q.tagW (.slot mc.a) mc.o) s.fstP
      { s.fstP with
        frame := s.fstP.frame.set q.m₁.nextSlot (BitVec.ofNat Width.w64.bits mc.tag) } := by
  have hpos : 0 < (Ty.enum mc.payloads mc.lin).size .w64 := by
    rw [← s.hty]
    have : Width.w64.bytes = 8 := rfl
    have := s.sge
    omega
  have r :=
    Reaches.load (ctx := s.rn.flat) (st := s.fstP) (dst := q.m₁.nextSlot) (width := q.tagW) (base :=
      .slot mc.a) (offset := mc.o)
      (by
        rw [Operand.eval_slot,
          effectiveAddr_of_fits (size := Width.w64.bytes) (by decide)
            (by
              have := (s.inv.pathValue s.hh).1
              have : Width.w64.bits = 64 := rfl
              have := s.sge
              rw [s.ad hpos]
              omega),
          s.ad hpos])
      (by
        rw [q.tagBytes, s.fr.mem]
        simpa using
          readable_within (s.inv.homeReadable s.hh) (start := 0) (len := Width.w64.bytes) s.sge)
  rwa [show
      BitVec.ofNat Width.w64.bits (s.fstP.mem.readNat s.eh.addr q.tagW.bytes) =
        BitVec.ofNat Width.w64.bits mc.tag
      by
      rw [readNat_eq_bytesToNat, q.tagBytes, s.fr.mem, s.tr, Layout.bytesToNat_natBytes,
        Width.pow_bytes, Nat.mod_eq_of_lt s.small]] at
    r

/-- Named bundle wrapping `LabelSound.Holds.resolve`'s existential output. This is proof-only
evidence. -/
private structure CellResolveOut (cells : List LabelCheck.Cell) (pl : PlaceLabel) (path : Path)
    (tc : LabelCheck.Cell) : Prop where
  /-- resolved root lies in bounds -/
  lt : path.root < cells.length
  /-- target cell lookup in `cells` -/
  atCell : cells[cells.length - 1 - path.root]? = some tc
  /-- target cell is not itself a reference -/
  nonRef : tc.ref = false
  /-- selector projection equals `pl.tree` -/
  treeEq : tc.label.atPath path.sel = pl.tree

/-- Adapter unpacking `LabelSound.Holds.resolve` into `CellResolveOut`. -/
private theorem holds_resolve_out {cells st place pl path} (h : LabelSound.Holds cells st)
    (hpl : placeLabel cells place = .ok pl) (hres : place.resolve .w64 st = some path) :
    ∃ tc, CellResolveOut cells pl path tc := by
  obtain ⟨tc, hli⟩ := h.resolve (q := ⟨.w64, place, pl, path⟩) ⟨hpl, hres⟩
  exact ⟨tc, hli.rootLt, hli.cell, hli.noRef, hli.labelEq⟩

/-- Proof-only premises for `matchEnum_get_eq`. -/
private structure MatchGetIn (cells : List LabelCheck.Cell) (st₁ : Core.State) (scrut : Core.Place)
    (path : Path) (tag : Nat) (payload : Val) (pl : PlaceLabel) : Prop where
  /-- scrutinee place label succeeds -/
  hpl : placeLabel cells scrut = .ok pl
  /-- scrutinee enum tag and payload are public -/
  hpub : pl.tree.isSecret = false
  /-- scrutinee resolves to `path` in `st₁` -/
  hres₁ : scrut.resolve .w64 st₁ = some path
  /-- `path` holds `.enum tag payload` in `st₁` -/
  hget₁ : st₁.get path = some (.enum tag payload)

/-- In `matchEnum`, a public scrutinee evaluates to the same enum value in both states. -/
private theorem matchEnum_get_eq {labels cells st₁ st₂ scrut path tag payload pl}
    (rel : LabelSound.Rel ⟨labels, cells⟩ st₁ st₂)
    (h : MatchGetIn cells st₁ scrut path tag payload pl) :
    st₂.get path = some (.enum tag payload) := by
  obtain ⟨tc, hres⟩ := holds_resolve_out rel.holds₁ h.hpl h.hres₁
  have hgt₁ :=
    LabelSound.get_eq (st := st₁)
      (by
        rw [rel.holds₁.length]
        exact hres.lt)
  have hgt₂ :=
    LabelSound.get_eq (st := st₂)
      (by
        rw [rel.holds₂.length]
        exact hres.lt)
  rw [rel.holds₁.length] at hgt₁
  rw [rel.holds₂.length] at hgt₂
  have hget₁ := h.hget₁
  rw [hgt₁] at hget₁
  rw [hgt₂]
  cases hc₁ : st₁.cells[cells.length - 1 - path.root]? <;> simp [hc₁] at hget₁
  rename_i c₁
  cases hc₂ : st₂.cells[cells.length - 1 - path.root]? with
  | none =>
    have hlen₂ : st₂.cells.length = cells.length := rel.holds₂.length
    have hlt : path.root < cells.length := hres.lt
    exact absurd (List.getElem?_eq_none_iff.1 hc₂) (by omega)
  | some c₂ =>
    simp only [Option.bind_some]
    rw [←
      ValAgree.get_eq_of_not_isSecret ((rel.same _ _ hres.atCell).2 hres.nonRef c₁ c₂ hc₁ hc₂)
        (by
          rw [hres.treeEq]
          exact h.hpub),
      hget₁]

/-- Unpacked constant-time check evidence for `.matchEnum scrut arms`. This is proof-only
evidence returned by `matchEnum_ctCheck_ok`. -/
private structure MatchCtOut (lscope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (scrut : Core.Place) (arms : ExpList) (pl : PlaceLabel) : Prop where
  /-- scrutinee place label -/
  plOk : placeLabel cells scrut = .ok pl
  /-- scrutinee tag and payload are public -/
  pub : pl.tree.isSecret = false
  /-- scrutinee index path is public -/
  idx : pl.index = false
  /-- arms pass `ctCheckArms` with a public payload cell -/
  armsOk : ∃ oa, LabelCheck.ctCheckArms lscope (⟨.leaf false, false⟩ :: cells) false arms = .ok oa

/-- Constant-time checking of `.matchEnum scrut arms` unpacks into `MatchCtOut`. -/
private theorem matchEnum_ctCheck_ok {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell}
    {scrut : Core.Place} {arms : ExpList} {out : Out}
    (hchk : LabelCheck.ctCheck lscope cells false (.matchEnum scrut arms) = .ok out) :
    ∃ pl, MatchCtOut lscope cells scrut arms pl := by
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  cases hca : LabelCheck.ctCheckArms lscope (⟨.leaf false, false⟩ :: cells) false arms with
  | ok oa => exact ⟨pl, hpl, hns.1, hns.2, ⟨oa, hca⟩⟩
  | error e =>
    cases e with
    | refuse _ => simp [hca, unbind, bind, Except.bind] at hchk
    | raise idx _ _ =>
      cases idx <;> simp [hca, unbind, bind, Except.bind, LabelCheck.refuse] at hchk

/-- Loading the enum tag across both runs establishes `MatchLoadOut`. -/
private theorem matchEnum_load_pair {pe scrut arms} {mc : MatchCtx pe scrut arms} (hmc : mc.Ok)
    (q : MatchDispIn mc) : ∃ d : MatchLoadData, MatchLoadOut mc q d := by
  obtain ⟨eh₁, hhh₁, heh₁⟩ := q.pok.found₁.at_
  obtain ⟨eh₂, hhh₂, heh₂⟩ := q.pok.found₂.at_
  obtain ⟨pty, pb₁, eo₁⟩ :=
    Inv.enumAtInfo
      ⟨mc.g.low.before, mc.g.st₁.tick, { mc.g.fst₁ with cost := mc.g.fst₁.cost + 1 }, mc.path, eh₁,
        mc.payloads, mc.lin, mc.tag, mc.payload⟩
      ⟨hmc.gok.ct.inv₁.tick, hhh₁, heh₁.1, hmc.hget₁⟩
  obtain ⟨_, pb₂, eo₂⟩ :=
    Inv.enumAtInfo
      ⟨mc.g.low.before, mc.g.st₂.tick, { mc.g.fst₂ with cost := mc.g.fst₂.cost + 1 }, mc.path, eh₂,
        mc.payloads, mc.lin, mc.tag, mc.payload⟩
      ⟨hmc.gok.ct.inv₂.tick, hhh₂, heh₂.1, hmc.hget₂⟩
  have hk₂ := eo₂.getTy
  rw [eo₁.getTy, Option.some.injEq] at hk₂
  subst hk₂
  have r₁L :=
    hmc.gok.ct.reach₁
      (matchEnum_load_tag (q := q)
        ⟨pe.run₁, mc.g.st₁, mc.g.fst₁, q.fstP₁, eh₁, hmc.gok.ct.inv₁.tick, hhh₁, heh₁.1, eo₁.small,
          eo₁.sizeGe, eo₁.tagRead, heh₁.2.1, q.pok.found₁.fresh⟩)
  have r₂L :=
    hmc.gok.ct.reach₂
      (matchEnum_load_tag (q := q)
        ⟨pe.run₂, mc.g.st₂, mc.g.fst₂, q.fstP₂, eh₂, hmc.gok.ct.inv₂.tick, hhh₂, heh₂.1, eo₁.small,
          eo₂.sizeGe, eo₂.tagRead, heh₂.2.1, q.pok.found₂.fresh⟩)
  have slL :=
    (SafeFlatBr.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩)
        (SafeFlatBr.load (pub := .ofSlot mc.a) (brs := noBr) (by simp))
        ⟨FrameAgree.ofSlot
            (q.pok.found₁.fresh.dataAddr.trans
              (hmc.gok.ct.dataAddrEq.trans q.pok.found₂.fresh.dataAddr.symm))
            (q.pok.memEq mc.a mc.o rfl),
          r₁L, r₂L⟩).1
  exact
    ⟨⟨pty, ⟨eh₁, pb₁⟩, ⟨eh₂, pb₂⟩⟩, eo₁.getTy, eo₁.small, r₁L, r₂L, slL,
      ⟨hhh₁, heh₁.1, eo₁.penc, eo₁.payIn, eo₁.payRead, eo₁.payRd, heh₁.2.1⟩,
      ⟨hhh₂, heh₂.1, eo₂.penc, eo₂.payIn, eo₂.payRead, eo₂.payRd, heh₂.2.1⟩⟩

/-- Loading the enum tag and dispatching the lowered `matchEnum` arm chain yields `mc.g.Goal`. -/
private theorem matchEnum_dispatch {pe scrut arms} {mc : MatchCtx pe scrut arms} (hmc : mc.Ok)
    (q : MatchDispIn mc) : mc.g.Goal := by
  obtain ⟨md, lo⟩ := matchEnum_load_pair hmc q
  let fstL₁ : Flat.State 64 :=
    { q.fstP₁ with frame := q.fstP₁.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  let fstL₂ : Flat.State 64 :=
    { q.fstP₂ with frame := q.fstP₂.frame.set q.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  have mkCR :
    ∀ fstL : Flat.State 64,
      fstL.frame.slots q.m₁.nextSlot = BitVec.ofNat 64 mc.tag →
        ChainReady { q.m₁ with nextSlot := q.m₁.nextSlot + 1 } fstL (.slot q.m₁.nextSlot) []
          mc.tag :=
    fun _ hs =>
    ⟨by decide, by simp [hs], by
      rintro _ ⟨⟩
      dsimp only
      omega, lo.small, by simp⟩
  obtain ⟨href, slChain⟩ :=
    arms_sameLeak (env :=
      ⟨pe.lctx₁, pe.lctx₂, mc.g.low.scope, mc.payloads, .slot q.m₁.nextSlot,
        .mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)), mc.g.low.dest,
        mc.tag⟩)
      (P := RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop) arms (st :=
      ⟨0, { q.m₁ with nextSlot := q.m₁.nextSlot + 1 }, mc.g.low.after, q.chain, fstL₁, fstL₂⟩)
      ⟨q.chainOk, mkCR fstL₁ (by simp [fstL₁, Flat.Frame.set]),
        mkCR fstL₂ (by simp [fstL₂, Flat.Frame.set]), Nat.zero_le _, by simp [hmc.hat],
        fun arm₀ m₀ m₀' armCode hat₀ lowA g₀ g₁' fstA₁ fstA₂ freshT₁ freshT₂ => by
        simp only [Nat.sub_zero, hmc.hat, Option.some.injEq] at hat₀
        subst hat₀
        exact
          matchEnum_arm_sameLeak (q := q) (md := md) hmc
            ⟨m₀, m₀', armCode, fstA₁, fstA₂, lowA, g₀, g₁', freshT₁, freshT₂, lo⟩⟩
  exact
    ⟨by
      rw [hmc.hout₁, hmc.hout₂]
      exact href, by
      rw [← q.hcode]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal
            ⟨hmc.gok.ct.reach₁ q.pok.found₁.reach, hmc.gok.ct.reach₂ q.pok.found₂.reach,
              q.pok.sameLeak⟩
            (SameLeak.seq_normal ⟨lo.r₁L, lo.r₂L, lo.slL⟩ slChain))⟩

/-- Enum pattern matching `.matchEnum scrut arms` preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_sameLeak {pe : PairEnv} {scrut : Core.Place} {arms : ExpList}
    (ihArms : SameLeakArmsHyp pe arms) : SameLeakHyp pe (.matchEnum scrut arms) := fun g hg => by
  have hsw := hg.ct.inv₁.scopeWidth
  obtain ⟨r, m₁, rOk⟩ := mBind_ok (by simpa only [lowerExp_matchEnum] using hg.r₁.before.lowered)
  obtain ⟨_, typedP, armsTyOk⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, -, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, typedP', borrowedArms⟩ := exBind_ok hb1
  rw [typedP', Except.ok.injEq] at typedP
  subst typedP
  obtain ⟨pl, mct⟩ := matchEnum_ctCheck_ok hg.hchk
  obtain ⟨oa, hoa⟩ := mct.armsOk
  have hlowOk := hg.hlow
  simp only [ctLowerOk] at hlowOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hres₁ : scrut.resolve .w64 g.st₁ <;> simp [hres₁] at ev₁
  rename_i path
  have hres₂ : scrut.resolve .w64 g.st₂ = some path := by
    rw [←
      Rel.resolve_eq (pc := ⟨.w64, scrut, pl⟩) hg.ct.rel
        ⟨mct.plOk, LabelTree.not_allSecret_of_not_isSecret mct.pub, mct.idx⟩,
      hres₁]
  cases hget₁ : g.st₁.get path <;> simp [hget₁] at ev₁
  rename_i v₁
  cases v₁ <;> simp only [reduceCtorEq, Option.map_eq_some_iff] at ev₁
  rename_i tag payload
  obtain ⟨outArm₁, evalArms₁, hout₁⟩ := ev₁
  have hget₂ := matchEnum_get_eq hg.ct.rel ⟨mct.plOk, mct.pub, hres₁, hget₁⟩
  simp only [hres₂, hget₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨outArm₂, evalArms₂, hout₂⟩ := ev₂
  obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁
  have evalA₂ : arm.eval pe.run₂.core (g.st₂.tick.push payload) = some outArm₂ := by
    rwa [← (armAt_some hat).eval]
  have hrty := resolvePlace_ty hg.r₁.before.agrees scrut rOk.1 typedP'
  let pq : PlaceQuery := ⟨g.chk.ctx, scrut, r, m₁, r.ty, path⟩
  obtain ⟨fstP₁, fstP₂, pok⟩ :=
    resolvePlace_sameLeak (q := pq) scrut hg.ct.tick
      ⟨⟨hg.r₁.before.agrees, rOk.1, by
          dsimp only [pq]
          rw [hrty]
          exact typedP', (Core.Place.resolve_addSteps .w64 g.st₁ 1 scrut).trans hres₁⟩,
        rfl, viewPlace_of_placeLabel' mct.plOk, mct.idx⟩
  have g₁ := grows_resolvePlace' rOk.1
  have rest := rOk.2
  rcases r with ⟨rcode, loc, rty⟩
  simp only at hrty rest pok armsTyOk borrowedArms
  subst hrty
  cases rty with
  | enum payloads lin =>
    cases loc with
    | mem a o =>
      obtain ⟨tagW, _, tagOk⟩ := mBind_ok (freshSlot_bind_ok rest)
      obtain ⟨chain, aC, chainOk⟩ := mBind_ok tagOk.2
      obtain ⟨hcode, haC⟩ := M.pure_ok.1 chainOk.2
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk.1
      rw [hsw] at chainOk tagBytes
      have hchain :
        lowerArms g.low.scope payloads arms 0 (.slot m₁.nextSlot)
            (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) g.low.dest
            { m₁ with nextSlot := m₁.nextSlot + 1 } =
          .ok (chain, g.low.after) := by
        rw [← haC]
        exact chainOk.1
      exact
        matchEnum_dispatch (mc :=
          ⟨g, arm, payloads, lin, path, tag, a, o, payload, pl, oa, outArm₁, outArm₂⟩)
          ⟨hg, hout₁.symm, hout₂.symm, mct.plOk, hres₁, hres₂, hget₁, hget₂, hat, evalA₁, evalA₂,
            armsTyOk, ⟨_, borrowedArms⟩, hoa, hlowOk⟩
          ⟨m₁, rcode, tagW, chain, fstP₁, fstP₂, ihArms, g₁, tagBytes, hchain, hcode, pok⟩
    | _ => exact (M.refuse_ok.1 rest).elim
  | _ => cases loc <;> exact (M.refuse_ok.1 rest).elim

/-! ## Loops using `Lower.Sim.LoopRun` -/

/-- Lowering `.loop` succeeds with a `LoopCode` satisfying `LoopCode.Ok`. -/
private theorem loop_lowered_ok {low : Lowered} {ty lo hi limit body}
    (hnw : ¬(low.scope.width.bytes < ty.bytes low.scope.width))
    (hlow :
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  obtain ⟨rlo, afterLo, loOk⟩ :=
    mBind_ok (by simpa only [lowerExp_loop, hnw, ↓reduceIte] using hlow)
  rcases rlo with ⟨loCode, loOp⟩
  obtain ⟨rhi, afterHi, hiOk⟩ := mBind_ok loOk.2
  rcases rhi with ⟨hiCode, hiOp⟩
  have h3 := freshSlot_bind_ok (freshSlot_bind_ok (freshSlot_bind_ok hiOk.2))
  obtain ⟨_, inner, after⟩ := withinScope_ok h3
  cases hb : borrowsAt 0 body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨innerCode, _, innerOk⟩ := mBind_ok (mPure_bind_ok inner)
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 innerOk.2
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1, hiOk.1,
        by simp [CounterHome, LoopCode.afterSlots, hb], innerOk.1, after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, _, offOk⟩ := mBind_ok inner
    obtain ⟨w, _, wOk⟩ := mBind_ok (freshSlot_bind_ok offOk.2)
    obtain ⟨innerCode, _, innerOk⟩ := mBind_ok (mPure_bind_ok wOk.2)
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 innerOk.2
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk.1
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1, hiOk.1,
        by
        simp only [CounterHome, hb, ite_true]
        exact ⟨off, _, _, w, offOk.1, rfl, rfl, wBytes, rfl, rfl⟩, innerOk.1, after, codeEq.symm⟩

/-- The counter-store preamble of a lowered loop is `SafeFlat` given a public counter slot. -/
private theorem loop_store_safe {lr : LoopRun .w64} (ok : lr.Ok) :
    ∃ postS, SafeFlat (.ofSlot lr.code.counter) lr.code.store postS := by
  have home := ok.code.home
  unfold CounterHome at home
  split at home
  · rcases home with ⟨off, a, t, w, h⟩
    rw [h.2.2.2.2.2]
    exact ⟨_, SafeFlatBr.seq .frameAddr (.store (by simp))⟩
  · rw [home.2.1]
    exact ⟨_, .skip⟩

/-- Proof-only premises for `loop_iter_exit`. -/
private structure LoopExitOk (c : LoopCode) (i h : Nat) (f₁ f₂ : Flat.State 64) : Prop where
  /-- counter fits in 64 bits -/
  small : i < 2 ^ 64
  /-- upper bound fits in 64 bits -/
  upper : h < 2 ^ 64
  /-- loop condition `i < h` is false -/
  done : h ≤ i
  /-- first frame holds `i` in `c.counter` -/
  c₁ : f₁.frame.slots c.counter = BitVec.ofNat 64 i
  /-- first frame holds `h` in `c.bound` -/
  b₁ : f₁.frame.slots c.bound = BitVec.ofNat 64 h
  /-- second frame holds `i` in `c.counter` -/
  c₂ : f₂.frame.slots c.counter = BitVec.ofNat 64 i
  /-- second frame holds `h` in `c.bound` -/
  b₂ : f₂.frame.slots c.bound = BitVec.ofNat 64 h

/-- When `c.counter < c.bound` evaluates to zero, `c.iteration` immediately branches out with depth
1. -/
private theorem loop_iter_exit_exec {ctx : Flat.Ctx 64} {c : LoopCode} {f : Flat.State 64}
    (hult : Flat.BinOp.eval .ult (f.frame.slots c.counter) (f.frame.slots c.bound) = 0#64) :
    ∃ fe, Flat.exec ctx fe c.iteration f = .branch 1 { f with frame := f.frame.set c.test 0#64 } :=
  ⟨_,
    exec_seq_normal
      ⟨⟨ctx, .bin c.test .ult (.slot c.counter) (.slot c.bound), f⟩,
        .seq (.ite (.slot c.test) .skip (.br 1))
          (seqs [c.store, .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0]),
        1, 3, { f with frame := f.frame.set c.test 0#64 },
        .branch 1 { f with frame := f.frame.set c.test 0#64 }⟩
      (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, hult] :
        Flat.exec ctx 1 (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f =
          .normal { f with frame := f.frame.set c.test 0#64 })
      (exec_seq_stop
        ⟨⟨ctx, .ite (.slot c.test) .skip (.br 1), { f with frame := f.frame.set c.test 0#64 }⟩,
          seqs [c.store, .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0], 2,
          .branch 1 { f with frame := f.frame.set c.test 0#64 }⟩
        (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots] :
          Flat.exec ctx 2 (.ite (.slot c.test) .skip (.br 1))
              { f with frame := f.frame.set c.test 0#64 } =
            .branch 1 { f with frame := f.frame.set c.test 0#64 })
        (by simp))
      (by simp)⟩

/-- When `h ≤ i`, a loop iteration immediately exits via `br 1` with equal leakage traces. -/
private theorem loop_iter_exit {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : LoopCode} {i h : Nat}
    {f₁ f₂ : Flat.State 64} (hok : LoopExitOk c i h f₁ f₂) :
    SameLeak lctx₁ lctx₂ (.loop c.iteration) f₁ f₂ := by
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 h) = 0#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.small,
      Nat.mod_eq_of_lt hok.upper, Nat.not_lt.2 hok.done]
  obtain ⟨fe₁, he₁⟩ := loop_iter_exit_exec (c := c) (f := f₁) (by simpa [hok.c₁, hok.b₁] using hult)
  obtain ⟨fe₂, he₂⟩ := loop_iter_exit_exec (c := c) (f := f₂) (by simpa [hok.c₂, hok.b₂] using hult)
  refine
    SameLeak.loop_stop
      ⟨⟨fe₁,
          ⟨by
            rw [he₁]
            exact .inr (.inl ⟨0, _, rfl⟩)⟩⟩,
        ⟨fe₂,
          ⟨by
            rw [he₂]
            exact .inr (.inl ⟨0, _, rfl⟩)⟩⟩⟩
      ?_
  simp only [LoopCode.iteration, seqs]
  refine SameLeak.bin_nvl_seq (b := ⟨c.test, .ult, .slot c.counter, .slot c.bound⟩) rfl ?_
  simp only [Flat.Operand.eval, hok.c₁, hok.b₁, hok.c₂, hok.b₂, hult]
  have hs₁ :
    IsSeqStop
      (Flat.exec lctx₁.ctx 2 (.ite (.slot c.test) .skip (.br 1))
        { f₁ with frame := f₁.frame.set c.test 0#64 }) := by
    simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots, IsSeqStop]
  have hs₂ :
    IsSeqStop
      (Flat.exec lctx₂.ctx 2 (.ite (.slot c.test) .skip (.br 1))
        { f₂ with frame := f₂.frame.set c.test 0#64 }) := by
    simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots, IsSeqStop]
  exact
    SameLeak.seq_stop ⟨⟨2, ⟨hs₁⟩⟩, ⟨2, ⟨hs₂⟩⟩⟩
      (SameLeak.ite_false (by simp [Flat.Operand.eval, Frame.set_slots])
        (by simp [Flat.Operand.eval, Frame.set_slots])
        ⟨1, 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩)

/-- Data and proof premises for `loop_body_cont`. This is data and proof. -/
private structure LoopContIn where
  /-- loop run bundle -/
  lr : LoopRun .w64
  /-- checked type of loop body -/
  tyBody : Option Ty
  /-- Flat state after counter store -/
  fstS : Flat.State 64
  /-- loop body exit signal -/
  sig : Signal
  /-- Core state after loop body -/
  stB : Core.State
  /-- fuel witness for loop body -/
  fB : Nat
  /-- loop body finishes in Flat -/
  fin :
    Finish lr.run (lr.code.bodyScope lr.low.scope lr.ty) lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec lr.run.flat fB lr.code.inner fstS)
  /-- body signal is `.cont` or `.normal` -/
  hs : sig = .cont ∨ ∃ v, sig = .normal v

/-- Outcome of a continuing or normal loop-body execution. This is proof-only evidence
returned by `loop_body_cont`. -/
private structure LoopContOut (q : LoopContIn) (m : Flat.State 64) : Prop where
  /-- `.block q.lr.code.inner` reaches `m` -/
  reach : Reaches q.lr.run.flat (.block q.lr.code.inner) q.fstS m
  /-- outer live slots and cells are preserved -/
  keeps :
    Keeps q.lr.run (q.lr.code.bodyScope q.lr.low.scope q.lr.ty) q.lr.code.inBody q.tyBody .none
      q.fstS m
  /-- body-scope invariant holds at `q.stB, m` -/
  inv : Inv q.lr.run (q.lr.code.bodyScope q.lr.low.scope q.lr.ty) q.lr.code.inBody q.stB m

/-- A continuing or normal loop-body `Finish` unpacks into `LoopContOut`. -/
private theorem loop_body_cont (q : LoopContIn) : ∃ m, LoopContOut q m := by
  have fin := q.fin
  cases h' : Flat.exec q.lr.run.flat q.fB q.lr.code.inner q.fstS with
  | normal m =>
    rcases q.hs with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      simp [Finish] at fin
    rw [h', hsig] at fin
    exact ⟨m, ⟨q.fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2.1⟩
  | branch d m =>
    rcases q.hs with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
      · cases hbad
      exact ⟨m, ⟨q.fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2⟩
    · rw [h', hsig] at fin
      simp [Finish] at fin
  | _ => rcases q.hs with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- Outcome of a `brk` or `ret` loop-body execution stopping `c.iteration`. This is proof-only
evidence returned by `loop_body_stop`. -/
private structure LoopStopOut (lr : LoopRun .w64) (ctx : Flat.Ctx 64) (f fstS : Flat.State 64)
    (fb : Nat) (o : Flat.Outcome 64) : Prop where
  /-- `.block lr.code.inner` evaluates to `o` -/
  execBlk : Flat.exec ctx fb (.block lr.code.inner) fstS = o
  /-- `o` is either a loop-exiting branch or a function return -/
  stop : (∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')
  /-- `lr.code.iteration` stops with the same outcome `o` -/
  execIter : ∃ fi, Flat.exec ctx fi lr.code.iteration f = o

/-- Shared per-run loop-body premises for `loop_body_stop` and `loop_step_next`. This is data
and proof. -/
private structure LoopSideIn (lr : LoopRun .w64) (ctx : Flat.Ctx 64) where
  /-- checked type of loop body -/
  tyBody : Option Ty
  /-- current loop index -/
  idx : Nat
  /-- Core state at loop head -/
  st : Core.State
  /-- Core state after loop body -/
  stB : Core.State
  /-- Flat state at loop head -/
  f : Flat.State 64
  /-- Flat state after counter store -/
  fstS : Flat.State 64
  /-- fuel witness for loop body -/
  fB : Nat
  /-- loop body exit signal -/
  sig : Signal
  /-- Flat execution context matches `ctx` -/
  hctx : lr.run.flat = ctx
  /-- `LoopRun` invariant holds -/
  ok : lr.Ok
  /-- loop head invariant holds at `idx` -/
  head : lr.Head idx st f
  /-- counter store reaches `fstS` -/
  store : Reaches lr.run.flat lr.code.store { f with frame := f.frame.set lr.code.test 1 } fstS
  /-- body finishes with `sig` -/
  fin :
    Finish lr.run lr.bodyScope lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec lr.run.flat fB lr.code.inner fstS)

/-- A `brk` or `ret` loop-body `Finish` unpacks into `LoopStopOut` via `LoopRun.Head.prefix`. -/
private theorem loop_body_stop {lr : LoopRun .w64} {ctx} (q : LoopSideIn lr ctx)
    (hbelow : q.idx < lr.upper) (hsig : q.sig = .brk ∨ ∃ v, q.sig = .ret v) :
    ∃ fb o, LoopStopOut lr ctx q.f q.fstS fb o := by
  have wrap :
    ∀ {o},
      Flat.exec lr.run.flat (q.fB + 1) (.block lr.code.inner) q.fstS = o →
        ((∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')) →
        ∃ fi, Flat.exec ctx fi lr.code.iteration q.f = o := by
    intro o eb ho
    have hno : o ≠ .outOfFuel := by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hstop : ∀ mid, o ≠ .normal mid := by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hends :=
      q.head.prefix q.ok hbelow q.store (rest :=
        [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
        (Ends.seqs_stop ⟨hno, q.fB + 1, eb⟩ hstop)
    obtain ⟨fi, hfi⟩ := hends.2
    rw [q.hctx] at hfi
    exact ⟨fi, hfi⟩
  have fin := q.fin
  cases h' : Flat.exec lr.run.flat q.fB lr.code.inner q.fstS with
  | branch d m =>
    rcases hsig with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · have eb : Flat.exec lr.run.flat (q.fB + 1) (.block lr.code.inner) q.fstS = .branch 1 m := by
          simp only [Flat.exec, h']
        exact
          ⟨q.fB + 1, .branch 1 m, by
            have hctx := q.hctx
            rw [hctx] at eb
            exact eb, .inl ⟨0, m, rfl⟩, wrap eb (.inl ⟨0, m, rfl⟩)⟩
      · cases hbad
    · rw [h', hsig] at fin
      simp [Finish] at fin
  | ret vs m =>
    rcases hsig with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      simp [Finish] at fin
    have eb : Flat.exec lr.run.flat (q.fB + 1) (.block lr.code.inner) q.fstS = .ret vs m := by
      simp only [Flat.exec, h']
    exact
      ⟨q.fB + 1, .ret vs m, by
        have hctx := q.hctx
        rw [hctx] at eb
        exact eb, .inr ⟨vs, m, rfl⟩, wrap eb (.inr ⟨vs, m, rfl⟩)⟩
  | _ => rcases hsig with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- Shared paired loop context built on `ExpCtx` and two `Lower.Sim.LoopRun`s. This is data. -/
private structure LoopCtx (pe : PairEnv) (ty : Core.Scalar) (lo hi : Atom) (limit : Nat)
    (body : Exp) where
  /-- ambient expression context for the loop -/
  g : ExpCtx pe (.loop ty lo hi limit body)
  /-- lowered loop pieces -/
  c : LoopCode
  /-- evaluated upper bound -/
  upper : Nat
  /-- checked type of the loop body -/
  tyBody : Option Ty
  /-- constant-time label check output for the body -/
  oB : Out

/-- First `LoopRun` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr₁ {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body) :
    LoopRun .w64 :=
  ⟨pe.run₁, lc.g.low, lc.g.chk, lc.c, ty, lo, hi, limit, body, lc.g.fst₁, lc.g.out₁, lc.upper⟩

/-- Second `LoopRun` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr₂ {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body) :
    LoopRun .w64 :=
  ⟨pe.run₂, lc.g.low, lc.g.chk, lc.c, ty, lo, hi, limit, body, lc.g.fst₂, lc.g.out₂, lc.upper⟩

/-- Proof-only invariants and induction hypothesis for `LoopCtx`. -/
private structure LoopCtx.Ok {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body) :
    Prop where
  /-- ambient expression context is valid -/
  gok : lc.g.Ok
  /-- first `LoopRun.Ok` bundle -/
  ok₁ : lc.lr₁.Ok
  /-- second `LoopRun.Ok` bundle -/
  ok₂ : lc.lr₂.Ok
  /-- induction hypothesis for the loop body -/
  ihBody : SameLeakHyp pe body
  /-- body typing evidence -/
  typedBody :
    Check.typeOf ((lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok lc.tyBody
  /-- body constant-time label check -/
  hoB :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨.leaf false, false⟩ :: lc.g.cells) false
        body =
      .ok lc.oB
  /-- body constant-time lowering check -/
  hlowB :
    ctLowerOk ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨.leaf false, false⟩ :: lc.g.cells) false body = true

/-- State at the head of a loop iteration for `loop_iter_sameLeak`. This is data. -/
private structure LoopHeadState where
  /-- current counter value -/
  idx : Nat
  /-- first Core state at loop head -/
  s₁ : Core.State
  /-- second Core state at loop head -/
  s₂ : Core.State
  /-- first Flat state at loop head -/
  f₁ : Flat.State 64
  /-- second Flat state at loop head -/
  f₂ : Flat.State 64

/-- Proof-only loop-head invariant for `loop_iter_sameLeak` at remaining iteration count `k`. -/
private structure LoopHeadState.Ok {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (k : Nat) (hs : LoopHeadState) : Prop where
  /-- remaining iterations equal `k` -/
  rem : lc.upper - hs.idx = k
  /-- first `LoopRun.Head` invariant -/
  head₁ : lc.lr₁.Head hs.idx hs.s₁ hs.f₁
  /-- second `LoopRun.Head` invariant -/
  head₂ : lc.lr₂.Head hs.idx hs.s₂ hs.f₂
  /-- Core states satisfy `LabelSound.Rel` -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, lc.g.cells⟩ hs.s₁ hs.s₂
  /-- reference cells agree at the loop head -/
  href : RefAgree lc.g.cells hs.s₁ hs.s₂
  /-- remaining visits in the first run are well-typed -/
  typ₁ :
    ∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₁.visitStep lc.lr₁.step k hs.idx hs.s₁,
      TypeSound.Typed pe.run₁.core x
  /-- remaining visits in the second run are well-typed -/
  typ₂ :
    ∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₂.visitStep lc.lr₂.step k hs.idx hs.s₂,
      TypeSound.Typed pe.run₂.core x

/-- Paired counter-store and body-evaluation state for one loop iteration. This is data and
proof. -/
private structure LoopStepState {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (hs : LoopHeadState) where
  /-- first Flat state after counter store -/
  fstS₁ : Flat.State 64
  /-- second Flat state after counter store -/
  fstS₂ : Flat.State 64
  /-- first body Core outcome -/
  oBody₁ : Core.Outcome
  /-- second body Core outcome -/
  oBody₂ : Core.Outcome
  /-- first counter store reaches `fstS₁` -/
  store₁ : Reaches pe.run₁.flat lc.c.store { hs.f₁ with frame := hs.f₁.frame.set lc.c.test 1 } fstS₁
  /-- second counter store reaches `fstS₂` -/
  store₂ : Reaches pe.run₂.flat lc.c.store { hs.f₂ with frame := hs.f₂.frame.set lc.c.test 1 } fstS₂
  /-- first body entry invariant -/
  ent₁ : lc.lr₁.Entered hs.idx hs.s₁ fstS₁
  /-- second body entry invariant -/
  ent₂ : lc.lr₂.Entered hs.idx hs.s₂ fstS₂
  /-- first body Core evaluation -/
  hev₁ : body.eval pe.run₁.core (hs.s₁.push (.scalar ty hs.idx)) = some oBody₁
  /-- second body Core evaluation -/
  hev₂ : body.eval pe.run₂.core (hs.s₂.push (.scalar ty hs.idx)) = some oBody₂

/-- Outcome of one loop body execution across both runs. This is proof-only evidence returned by
`loop_iter_body`. -/
private structure LoopBodyOut {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (fstS₁ fstS₂ : Flat.State 64) (oBody₁ oBody₂ : Core.Outcome) : Prop where
  /-- reference agreement after the body -/
  href : RefAgree (⟨.leaf false, false⟩ :: lc.g.cells) oBody₁.state oBody₂.state
  /-- equal Flat leakage traces on `lc.c.inner` -/
  sl : SameLeak pe.lctx₁ pe.lctx₂ lc.c.inner fstS₁ fstS₂
  /-- first body finishes in Flat -/
  fin₁ :
    ∃ f₁B,
      Finish pe.run₁ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₁ oBody₁
        (Flat.exec pe.run₁.flat f₁B lc.c.inner fstS₁)
  /-- second body finishes in Flat -/
  fin₂ :
    ∃ f₂B,
      Finish pe.run₂ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₂ oBody₂
        (Flat.exec pe.run₂.flat f₂B lc.c.inner fstS₂)
  /-- Core label-soundness lockstep relation on the body outcomes -/
  lock :
    LabelSound.Lock ⟨pe.lctx₁.labels, lc.g.retTree⟩ (⟨.leaf false, false⟩ :: lc.g.cells) lc.oB
      oBody₁ oBody₂

/-- Applying the body induction hypothesis on one loop iteration produces `LoopBodyOut`. -/
private theorem loop_iter_body {pe ty lo hi limit body lc rem hs} (hlc : lc.Ok)
    (hok :
      hs.Ok (pe := pe) (ty := ty) (lo := lo) (hi := hi) (limit := limit) (body := body) lc
        (rem + 1))
    (s : LoopStepState lc hs) : LoopBodyOut lc s.fstS₁ s.fstS₂ s.oBody₁ s.oBody₂ := by
  have hsd₁ := hok.head₁.sound
  have hsd₂ := hok.head₂.sound
  rw [show lc.lr₁.upper - hs.idx = rem + 1 from hok.rem] at hsd₁
  rw [show lc.lr₂.upper - hs.idx = rem + 1 from hok.rem] at hsd₂
  have htyp₁ := hok.typ₁
  have htyp₂ := hok.typ₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step] at hsd₁ hsd₂ htyp₁ htyp₂
  have hrf : Borrow.NoAlias.refFree (.scalar ty hs.idx) = true := rfl
  have hrelB :=
    LabelSound.Rel.push_free (p := ⟨.leaf false, .scalar ty hs.idx, .scalar ty hs.idx⟩) hok.rel
      ⟨hrf, hrf, ValAgree.refl (.leaf false) _⟩
  have hagB :
    Agrees (lc.c.bodyScope lc.g.low.scope ty)
      ((lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true) :=
    { hlc.ok₁.agrees.push ⟨.scalar ty, lc.c.home, false⟩ (binder := .counter) rfl with
      inLoop := rfl }
  let bodyLow : Lowered :=
    ⟨lc.c.bodyScope lc.g.low.scope ty, .none, lc.c.inBody, lc.c.afterBody, lc.c.inner⟩
  let bodyChk : Checked :=
    ⟨(lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true, lc.tyBody, lc.g.chk.loans,
      lc.g.chk.liveAfter ++ Borrow.usedLevels lc.g.chk.ctx (.loop ty lo hi limit body)⟩
  have hafter : lc.g.low.after = { lc.c.afterBody with dataTop := lc.c.afterHi.dataTop } :=
    hlc.ok₁.code.after
  have rB₁ :
    OneRun ⟨pe.run₁, bodyLow, bodyChk, body, hs.s₁.push (.scalar ty hs.idx), s.fstS₁, s.oBody₁⟩ :=
    ⟨⟨hlc.ok₁.code.body, by simpa [bodyLow, hafter] using hlc.ok₁.fits, by
        simpa [bodyLow, hafter] using hlc.ok₁.workFits, hlc.typedBody, hlc.ok₁.borrowed, hagB,
        hlc.ok₁.callees, s.ent₁.inv, fun _ mv => hsd₁ _ (List.mem_append_left _ mv), fun _ _ =>
        destOk_none⟩,
      s.hev₁, fun _ mx => htyp₁ _ (List.mem_append_left _ mx)⟩
  have rB₂ :
    OneRun ⟨pe.run₂, bodyLow, bodyChk, body, hs.s₂.push (.scalar ty hs.idx), s.fstS₂, s.oBody₂⟩ :=
    ⟨⟨hlc.ok₂.code.body, by simpa [bodyLow, hafter] using hlc.ok₂.fits, by
        simpa [bodyLow, hafter] using hlc.ok₂.workFits, hlc.typedBody, hlc.ok₂.borrowed, hagB,
        hlc.ok₂.callees, s.ent₂.inv, fun _ mv => hsd₂ _ (List.mem_append_left _ mv), fun _ _ =>
        destOk_none⟩,
      s.hev₂, fun _ mx => htyp₂ _ (List.mem_append_left _ mx)⟩
  have rctxB := hlc.gok.rctx.sub fun _ _ m => by simpa [Lower.callSites] using m
  let gB : ExpCtx pe body :=
    ⟨lc.g.retTree, ⟨.leaf false, false⟩ :: lc.g.cells, lc.oB, bodyLow, bodyChk,
      hs.s₁.push (.scalar ty hs.idx), hs.s₂.push (.scalar ty hs.idx), s.fstS₁, s.fstS₂, s.oBody₁,
      s.oBody₂⟩
  have ctB :=
    hlc.gok.ct.update (cs' := gB.ctState)
      ⟨rfl, s.ent₁.inv, s.ent₂.inv, hrelB, refAgree_push_nonref hok.href⟩
  obtain ⟨hrefAfter, slB⟩ :=
    hlc.ihBody gB
      ⟨ctB, rctxB, rB₁, rB₂, hlc.hoB, hlc.hlowB,
        DestAgree.nonMem (by simp [bodyLow]) (by simp [bodyLow]), fun _ _ h => by cases h⟩
  exact
    ⟨hrefAfter, slB, rB₁.finish, rB₂.finish,
      rctxB.lock
        ⟨lc.g.retTree, ⟨.leaf false, false⟩ :: lc.g.cells, lc.oB, hs.s₁.push (.scalar ty hs.idx),
          hs.s₂.push (.scalar ty hs.idx), s.oBody₁, s.oBody₂, hlc.hoB, hrelB, rB₁.typed, rB₂.typed,
          fun _ _ m => m, s.hev₁, s.hev₂⟩⟩

/-- Outcome of advancing one continuing iteration of a lowered loop. This is proof-only
evidence returned by `loop_step_next`. -/
private structure LoopNextOut (lr : LoopRun .w64) (ctx : Flat.Ctx 64) (i : Nat) (stB : Core.State)
    (f fstS fstB : Flat.State 64) : Prop where
  /-- `.block lr.code.inner` reaches `fstB` -/
  reachBlk : Reaches ctx (.block lr.code.inner) fstS fstB
  /-- `lr.code.iteration` branches back to the loop head with incremented counter -/
  execIter :
    ∃ fe,
      Flat.exec ctx fe lr.code.iteration f =
        .branch 0 { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1)) }
  /-- `LoopRun.Head` holds for iteration `i + 1` -/
  headNext :
    lr.Head (i + 1) stB.pop
      { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1)) }

/-- Proof-only premises for `loop_step_next`. -/
private structure LoopStepNextIn {lr : LoopRun .w64} {ctx : Flat.Ctx 64} (q : LoopSideIn lr ctx)
    (rem : Nat) : Prop where
  /-- remaining iterations equal `rem + 1` -/
  remEq : lr.upper - q.idx = rem + 1
  /-- body entry invariant holds at `q.fstS` -/
  ent : lr.Entered q.idx q.st q.fstS
  /-- body evaluation produces `⟨q.sig, q.stB⟩` -/
  eval : lr.body.eval lr.run.core (q.st.push (.scalar lr.ty q.idx)) = some ⟨q.sig, q.stB⟩
  /-- body signal continues the loop -/
  sigOk : q.sig = .cont ∨ ∃ v, q.sig = .normal v

/-- One continuing iteration advances `LoopRun.Head` from `q.idx` to `q.idx + 1`. -/
private theorem loop_step_next {lr : LoopRun .w64} {ctx rem} (q : LoopSideIn lr ctx)
    (h : LoopStepNextIn q rem) : ∃ fstB, LoopNextOut lr ctx q.idx q.stB q.f q.fstS fstB := by
  have below : q.idx < lr.upper := by
    have := h.remEq
    omega
  obtain ⟨fstB, lco⟩ := loop_body_cont ⟨lr, q.tyBody, q.fstS, q.sig, q.stB, q.fB, q.fin, h.sigOk⟩
  have atL := h.ent.leave q.ok q.head ⟨lco.keeps, lco.inv⟩
  let fstN : Flat.State 64 :=
    { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (q.idx + 1)) }
  have rInc :
    Reaches lr.run.flat (.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1)) fstB fstN :=
    ⟨1, by
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, atL.counter, Flat.BinOp.eval,
        BitVec.ofNat_add, fstN]
      rfl⟩
  have hends :=
    q.head.prefix q.ok below q.store (rest :=
      [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
      (Ends.seqs_cons lco.reach (Ends.seqs_cons rInc (Ends.br fstN 0)))
  obtain ⟨fe, hfe⟩ := hends.2
  have hrem : lr.upper - (q.idx + 1) = rem := by
    have := h.remEq
    omega
  have hiter :
    Exp.iterate lr.step (lr.upper - (q.idx + 1)) (q.idx + 1) q.stB.pop = some lr.out := by
    have hit := q.head.iterate
    rw [h.remEq] at hit
    simp only [Exp.iterate, LoopRun.step, h.eval, Option.map_some, Outcome.pop] at hit
    rw [hrem]
    rcases h.sigOk with hsig | ⟨_, hsig⟩ <;> simp [hsig] at hit ⊢ <;> exact hit
  have hsd :
    ∀
      v ∈
        Borrow.NoAlias.visitIterate lr.visitStep lr.step (lr.upper - (q.idx + 1)) (q.idx + 1)
          q.stB.pop,
      VisitOk .w64 lr.run.core v := by
    intro v mv
    apply q.head.sound v
    rw [h.remEq]
    simp only [Borrow.NoAlias.visitIterate, LoopRun.step, h.eval, Option.map_some, Outcome.pop,
      List.mem_append]
    rw [hrem] at mv
    rcases h.sigOk with hsig | ⟨_, hsig⟩ <;> simp [hsig, mv]
  exact
    ⟨fstB, Reaches.of_ctx q.hctx lco.reach,
      ⟨fe, by
        have hctx := q.hctx
        rw [hctx] at hfe
        exact hfe⟩,
      ⟨⟨(OnlyFresh.set q.ok.grows.1.slots _).inv atL.inv,
          atL.keeps.then (OnlyFresh.set q.ok.grows.1.slots _).keeps, by
          simp
          rfl, by
          change
            (fstB.frame.set lr.code.counter (BitVec.ofNat 64 (q.idx + 1))).slots lr.code.bound = _
          simp [Frame.set_slots, atL.bound]
          rfl⟩,
        by
        have := q.ok.upper
        omega, hiter, hsd⟩⟩

/-- Inductive hypothesis for `loop_iter_sameLeak` at remaining iteration count `k`. -/
private abbrev LoopIH {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body) (k : Nat) :
    Prop :=
  ∀ (hs : LoopHeadState),
    hs.Ok lc k →
      RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
        SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) hs.f₁ hs.f₂

/-- Post-body stage data and proofs inside one loop iteration. This is data and proof. -/
private structure LoopAfterBodyIn {pe ty lo hi limit body}
    (lc : LoopCtx pe ty lo hi limit body) where
  /-- remaining iterations after this one -/
  rem : Nat
  /-- loop head state -/
  hs : LoopHeadState
  /-- loop head invariant holds at `rem + 1` -/
  headOk : hs.Ok lc (rem + 1)
  /-- paired counter-store and body-evaluation state -/
  step : LoopStepState lc hs
  /-- body execution output -/
  bo : LoopBodyOut lc step.fstS₁ step.fstS₂ step.oBody₁ step.oBody₂
  /-- counter store emits equal Flat leakage traces -/
  slS :
    SameLeak pe.lctx₁ pe.lctx₂ lc.c.store { hs.f₁ with frame := hs.f₁.frame.set lc.c.test 1 }
      { hs.f₂ with frame := hs.f₂.frame.set lc.c.test 1 }

/-- Wrapping one loop iteration's tail with the comparison, branch, and store preserves
`SameLeak`. -/
private theorem loop_iter_prefix {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    {tail} (hlc : lc.Ok) (q : LoopAfterBodyIn lc)
    (hslTail : SameLeak pe.lctx₁ pe.lctx₂ tail q.step.fstS₁ q.step.fstS₂) :
    SameLeak pe.lctx₁ pe.lctx₂
      (.seq (.bin lc.c.test .ult (.slot lc.c.counter) (.slot lc.c.bound))
        (.seq (.ite (.slot lc.c.test) .skip (.br 1)) (.seq lc.c.store tail)))
      q.hs.f₁ q.hs.f₂ := by
  have below : q.hs.idx < lc.upper := by
    have := q.headOk.rem
    omega
  have hsm : q.hs.idx < 2 ^ 64 := q.headOk.head₁.small
  have hup : lc.upper < 2 ^ 64 := hlc.ok₁.upper
  have hult :
    Flat.BinOp.eval .ult (BitVec.ofNat 64 q.hs.idx) (BitVec.ofNat 64 lc.upper) = 1#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsm, Nat.mod_eq_of_lt hup, below]
  refine SameLeak.bin_nvl_seq (b := ⟨lc.c.test, .ult, .slot lc.c.counter, .slot lc.c.bound⟩) rfl ?_
  have hc₁ : q.hs.f₁.frame.slots lc.c.counter = BitVec.ofNat 64 q.hs.idx := q.headOk.head₁.counter
  have hb₁ : q.hs.f₁.frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := q.headOk.head₁.bound
  have hc₂ : q.hs.f₂.frame.slots lc.c.counter = BitVec.ofNat 64 q.hs.idx := q.headOk.head₂.counter
  have hb₂ : q.hs.f₂.frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := q.headOk.head₂.bound
  simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
  have rIte :
    ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64),
      Reaches ctx (.ite (.slot lc.c.test) .skip (.br 1))
        { f with frame := f.frame.set lc.c.test 1#64 }
        { f with frame := f.frame.set lc.c.test 1#64 } :=
    fun _ _ => ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
  exact
    SameLeak.seq_normal
      ⟨rIte _ _, rIte _ _,
        SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots])
          (by simp [Flat.Operand.eval, Frame.set_slots])
          ⟨1, 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩⟩
      (SameLeak.seq_normal ⟨hlc.gok.ct.reach₁ q.step.store₁, hlc.gok.ct.reach₂ q.step.store₂, q.slS⟩
        hslTail)

/-- Paired loop body outcomes whose signals satisfy `P`. This is data and proof. -/
private structure LoopSigPair (P : Core.Signal → Prop) (o₁ o₂ : Core.Outcome) where
  /-- first body signal -/
  sig₁ : Core.Signal
  /-- second body signal -/
  sig₂ : Core.Signal
  /-- first body post-state -/
  stB₁ : Core.State
  /-- second body post-state -/
  stB₂ : Core.State
  /-- first outcome decomposes as `⟨sig₁, stB₁⟩` -/
  eq₁ : o₁ = ⟨sig₁, stB₁⟩
  /-- second outcome decomposes as `⟨sig₂, stB₂⟩` -/
  eq₂ : o₂ = ⟨sig₂, stB₂⟩
  /-- first signal satisfies `P` -/
  ok₁ : P sig₁
  /-- second signal satisfies `P` -/
  ok₂ : P sig₂

/-- The `brk` and `ret` branch of `loop_iter_after_body`. -/
private theorem loop_iter_stop_branch {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    (hlc : lc.Ok) (q : LoopAfterBodyIn lc)
    (hstop : LoopSigPair (fun s => s = .brk ∨ ∃ v, s = .ret v) q.step.oBody₁ q.step.oBody₂) :
    RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) q.hs.f₁ q.hs.f₂ := by
  have hct := hlc.gok.ct
  have below : q.hs.idx < lc.upper := by
    have := q.headOk.rem
    omega
  have hit₁ := q.headOk.head₁.iterate
  have hit₂ := q.headOk.head₂.iterate
  rw [show lc.lr₁.upper - q.hs.idx = q.rem + 1 from q.headOk.rem] at hit₁
  rw [show lc.lr₂.upper - q.hs.idx = q.rem + 1 from q.headOk.rem] at hit₂
  simp only [Exp.iterate, LoopRun.step, q.step.hev₁, q.step.hev₂, Option.map_some, hstop.eq₁,
    hstop.eq₂] at hit₁ hit₂
  have hout : lc.g.out₁.state = hstop.stB₁.pop ∧ lc.g.out₂.state = hstop.stB₂.pop := by
    rcases hstop.ok₁ with h1 | ⟨_, h1⟩ <;> rcases hstop.ok₂ with h2 | ⟨_, h2⟩ <;>
      ( simp only [h1, h2, Outcome.pop, Option.some.injEq] at hit₁ hit₂
        exact ⟨congrArg Core.Outcome.state hit₁.symm, congrArg Core.Outcome.state hit₂.symm⟩)
  obtain ⟨f₁B, fin₁B⟩ := q.bo.fin₁
  obtain ⟨f₂B, fin₂B⟩ := q.bo.fin₂
  have hrefB :
    RefAgree ({ label := .leaf false, ref := false } :: lc.g.cells) hstop.stB₁ hstop.stB₂ := by
    simpa [hstop.eq₁, hstop.eq₂] using q.bo.href
  obtain ⟨fb₁, o₁, ls₁⟩ :=
    loop_body_stop
      ⟨lc.tyBody, q.hs.idx, q.hs.s₁, hstop.stB₁, q.hs.f₁, q.step.fstS₁, f₁B, hstop.sig₁, hct.ctx₁,
        hlc.ok₁, q.headOk.head₁, q.step.store₁, by simpa [hstop.eq₁] using fin₁B⟩
      below hstop.ok₁
  obtain ⟨fb₂, o₂, ls₂⟩ :=
    loop_body_stop
      ⟨lc.tyBody, q.hs.idx, q.hs.s₂, hstop.stB₂, q.hs.f₂, q.step.fstS₂, f₂B, hstop.sig₂, hct.ctx₂,
        hlc.ok₂, q.headOk.head₂, q.step.store₂, by simpa [hstop.eq₂] using fin₂B⟩
      below hstop.ok₂
  obtain ⟨fi₁, ei₁⟩ := ls₁.execIter
  obtain ⟨fi₂, ei₂⟩ := ls₂.execIter
  exact
    ⟨by simpa [hout.1, hout.2] using hrefB.pop,
      SameLeak.loop_stop
        ⟨⟨fi₁,
            ⟨by
              rw [ei₁]
              exact .inr ls₁.stop⟩⟩,
          ⟨fi₂,
            ⟨by
              rw [ei₂]
              exact .inr ls₂.stop⟩⟩⟩
        (loop_iter_prefix hlc q
          (SameLeak.seq_stop
            ⟨⟨fb₁,
                ⟨by
                  rw [ls₁.execBlk]
                  exact ls₁.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr⟩⟩,
              ⟨fb₂,
                ⟨by
                  rw [ls₂.execBlk]
                  exact ls₂.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr⟩⟩⟩
            q.bo.sl.block))⟩

/-- The `normal` and `cont` branch of `loop_iter_after_body`. -/
private theorem loop_iter_cont_branch {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    (hlc : lc.Ok) (q : LoopAfterBodyIn lc) (ih : LoopIH lc q.rem)
    (hc : LoopSigPair (fun s => s = .cont ∨ ∃ v, s = .normal v) q.step.oBody₁ q.step.oBody₂) :
    RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) q.hs.f₁ q.hs.f₂ := by
  have hct := hlc.gok.ct
  have htyp₁ := q.headOk.typ₁
  have htyp₂ := q.headOk.typ₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step] at htyp₁ htyp₂
  obtain ⟨f₁B, fin₁B⟩ := q.bo.fin₁
  obtain ⟨f₂B, fin₂B⟩ := q.bo.fin₂
  have hev₁ :
    body.eval pe.run₁.core (q.hs.s₁.push (.scalar ty q.hs.idx)) = some ⟨hc.sig₁, hc.stB₁⟩ := by
    simpa [hc.eq₁] using q.step.hev₁
  have hev₂ :
    body.eval pe.run₂.core (q.hs.s₂.push (.scalar ty q.hs.idx)) = some ⟨hc.sig₂, hc.stB₂⟩ := by
    simpa [hc.eq₂] using q.step.hev₂
  obtain ⟨fstB₁, ln₁⟩ :=
    loop_step_next
      ⟨lc.tyBody, q.hs.idx, q.hs.s₁, hc.stB₁, q.hs.f₁, q.step.fstS₁, f₁B, hc.sig₁, hct.ctx₁,
        hlc.ok₁, q.headOk.head₁, q.step.store₁, by simpa [hc.eq₁] using fin₁B⟩
      ⟨q.headOk.rem, q.step.ent₁, hev₁, hc.ok₁⟩
  obtain ⟨fstB₂, ln₂⟩ :=
    loop_step_next
      ⟨lc.tyBody, q.hs.idx, q.hs.s₂, hc.stB₂, q.hs.f₂, q.step.fstS₂, f₂B, hc.sig₂, hct.ctx₂,
        hlc.ok₂, q.headOk.head₂, q.step.store₂, by simpa [hc.eq₂] using fin₂B⟩
      ⟨q.headOk.rem, q.step.ent₂, hev₂, hc.ok₂⟩
  have hrelB :
    LabelSound.Rel ⟨pe.lctx₁.labels, { label := .leaf false, ref := false } :: lc.g.cells⟩ hc.stB₁
      hc.stB₂ := by
    simpa [hc.eq₁, hc.eq₂] using q.bo.lock.rel
  have hrefB : RefAgree ({ label := .leaf false, ref := false } :: lc.g.cells) hc.stB₁ hc.stB₂ := by
    simpa [hc.eq₁, hc.eq₂] using q.bo.href
  obtain ⟨hrefRest, slRest⟩ :=
    ih ⟨q.hs.idx + 1, hc.stB₁.pop, hc.stB₂.pop, _, _⟩
      ⟨by
        have := q.headOk.rem
        dsimp only at this ⊢
        omega, ln₁.headNext, ln₂.headNext, hrelB.pop, hrefB.pop, fun _ mx =>
        htyp₁ _ (by rcases hc.ok₁ with h1 | ⟨_, h1⟩ <;> simp [hev₁, h1, Outcome.pop, mx]),
        fun _ mx =>
        htyp₂ _ (by rcases hc.ok₂ with h2 | ⟨_, h2⟩ <;> simp [hev₂, h2, Outcome.pop, mx])⟩
  exact
    ⟨hrefRest,
      SameLeak.loop_step ⟨ln₁.execIter, ln₂.execIter⟩
        (loop_iter_prefix hlc q (tail :=
          .seq (.block lc.c.inner)
            (.seq (.bin lc.c.counter .add (.slot lc.c.counter) (.imm 1)) (.br 0)))
          (SameLeak.seq_normal ⟨ln₁.reachBlk, ln₂.reachBlk, q.bo.sl.block⟩
            (SameLeak.bin_nvl_seq (b := ⟨lc.c.counter, .add, .slot lc.c.counter, .imm 1⟩) rfl
              ⟨1, 1, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple], by
                simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩)))
        slRest⟩

/-- Dispatching the body outcome inside one loop iteration preserves `RefAgree` and `SameLeak`. -/
private theorem loop_iter_after_body {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    (hlc : lc.Ok) (q : LoopAfterBodyIn lc) (ih : LoopIH lc q.rem) :
    RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) q.hs.f₁ q.hs.f₂ := by
  have hag := q.bo.lock.agree (ctCheck_exit_false' hlc.hoB)
  cases ho₁ : q.step.oBody₁ with
  | mk sig₁ stB₁ =>
    cases ho₂ : q.step.oBody₂ with
    | mk sig₂ stB₂ =>
      rw [ho₁, ho₂] at hag
      cases sig₁ with
      | normal _
      | cont =>
        have hsig₂ : sig₂ = .cont ∨ ∃ v, sig₂ = .normal v := by
          cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
        exact
          loop_iter_cont_branch hlc q ih
            ⟨_, sig₂, stB₁, stB₂, ho₁, ho₂, by
              first
              | exact .inl rfl
              | exact .inr ⟨_, rfl⟩,
              hsig₂⟩
      | brk
      | ret
        _ =>
        have hsig₂ : sig₂ = .brk ∨ ∃ v, sig₂ = .ret v := by
          cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
        exact
          loop_iter_stop_branch hlc q
            ⟨_, sig₂, stB₁, stB₂, ho₁, ho₂, by
              first
              | exact .inl rfl
              | exact .inr ⟨_, rfl⟩,
              hsig₂⟩

/-- One inductive step of `loop_iter_sameLeak` when `lc.upper - i = k + 1`. -/
private theorem loop_iter_step {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    {k : Nat} (hlc : lc.Ok) (ih : LoopIH lc k) : LoopIH lc (k + 1) := by
  intro hs hok
  obtain ⟨_, hstore_sf⟩ := loop_store_safe hlc.ok₁
  have hct := hlc.gok.ct
  have hdaEq : pe.run₁.dataAddr = pe.run₂.dataAddr :=
    hct.inv₁.dataAddr.symm.trans (hct.dataAddrEq.trans hct.inv₂.dataAddr)
  have below : hs.idx < lc.upper := by
    have := hok.rem
    omega
  have hit₁ := hok.head₁.iterate
  have hit₂ := hok.head₂.iterate
  rw [show lc.lr₁.upper - hs.idx = k + 1 from hok.rem] at hit₁
  rw [show lc.lr₂.upper - hs.idx = k + 1 from hok.rem] at hit₂
  simp only [Exp.iterate, LoopRun.step] at hit₁ hit₂
  cases hev₁ : body.eval pe.run₁.core (hs.s₁.push (.scalar ty hs.idx)) <;> simp [hev₁] at hit₁
  rename_i oBody₁
  cases hev₂ : body.eval pe.run₂.core (hs.s₂.push (.scalar ty hs.idx)) <;> simp [hev₂] at hit₂
  rename_i oBody₂
  obtain ⟨fstS₁, store₁, ent₁⟩ := hok.head₁.enter hlc.ok₁ below
  obtain ⟨fstS₂, store₂, ent₂⟩ := hok.head₂.enter hlc.ok₂ below
  have slS :=
    (SafeFlatBr.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) hstore_sf
        ⟨FrameAgree.ofSlot (fst₁ := { hs.f₁ with frame := hs.f₁.frame.set lc.c.test 1 }) (fst₂ :=
            { hs.f₂ with frame := hs.f₂.frame.set lc.c.test 1 })
            (hok.head₁.inv.dataAddr.trans (hdaEq.trans hok.head₂.inv.dataAddr.symm))
            (by
              simp [Flat.Frame.set, hok.head₁.counter, hok.head₂.counter]
              rfl),
          hct.reach₁ store₁, hct.reach₂ store₂⟩).1
  let s : LoopStepState lc hs :=
    ⟨fstS₁, fstS₂, oBody₁, oBody₂, store₁, store₂, ent₁, ent₂, hev₁, hev₂⟩
  exact loop_iter_after_body hlc ⟨k, hs, hok, s, loop_iter_body hlc hok s, slS⟩ ih

/-- Induction over remaining loop iterations `n = upper - i` yields `LoopIH lc n`. -/
private theorem loop_iter_sameLeak {pe ty lo hi limit body} {lc : LoopCtx pe ty lo hi limit body}
    (hlc : lc.Ok) (n : Nat) : LoopIH lc n := by
  induction n with
  | zero =>
    intro hs hok
    have hit₁ := hok.head₁.iterate
    have hit₂ := hok.head₂.iterate
    rw [show lc.lr₁.upper - hs.idx = 0 from hok.rem] at hit₁
    rw [show lc.lr₂.upper - hs.idx = 0 from hok.rem] at hit₂
    simp only [Exp.iterate, Option.some.injEq] at hit₁ hit₂
    exact
      ⟨by simpa [← hit₁, ← hit₂] using hok.href,
        loop_iter_exit
          ⟨hok.head₁.small, hlc.ok₁.upper, by
            have := hok.rem
            change lc.upper ≤ hs.idx
            omega, hok.head₁.counter, hok.head₁.bound, hok.head₂.counter, hok.head₂.bound⟩⟩
  | succ k ih => exact loop_iter_step hlc ih

/-- Data and proof premises for `loop_mkInit`. This is data and proof. -/
private structure LoopInitIn where
  /-- loop run bundle -/
  lr : LoopRun .w64
  /-- evaluated lower bound -/
  loVal : Nat
  /-- Core state before loop -/
  st : Core.State
  /-- Flat state after lowering `lo` -/
  fst₁' : Flat.State 64
  /-- Flat state after lowering `hi` -/
  fst₂' : Flat.State 64
  /-- loop code decomposition holds -/
  codeOk : lr.code.Ok lr.low.scope lr.ty lr.lo lr.hi lr.body lr.low
  /-- initial simulation invariant holds -/
  inv : Inv lr.run lr.low.scope lr.low.before st lr.fst
  /-- lowering `lo` modifies only fresh slots -/
  ofL : OnlyFresh lr.low.before { lr.fst with cost := lr.fst.cost + 1 } fst₁'
  /-- lowering `hi` modifies only fresh slots -/
  ofH : OnlyFresh lr.code.afterLo fst₁' fst₂'
  /-- `loOp` evaluates to `loVal` -/
  eL : lr.code.loOp.eval fst₁'.frame = BitVec.ofNat 64 loVal
  /-- `hiOp` evaluates to `lr.upper` -/
  eH : lr.code.hiOp.eval fst₂'.frame = BitVec.ofNat 64 lr.upper
  /-- lower bound fits in 64 bits -/
  hlSmall : loVal < 2 ^ 64
  /-- Core loop iteration evaluates to `lr.out` -/
  hit : Exp.iterate lr.step (lr.upper - loVal) loVal st.tick = some lr.out
  /-- all loop visits satisfy `VisitOk` -/
  hsd :
    ∀ v ∈ Borrow.NoAlias.visitIterate lr.visitStep lr.step (lr.upper - loVal) loVal st.tick,
      VisitOk .w64 lr.run.core v

/-- Loading `lo` and `hi` into `counter` and `bound` establishes the initial `LoopRun.Head`. -/
private theorem loop_mkInit (q : LoopInitIn) :
    let s₁ : Flat.State 64 :=
      { q.fst₂' with
        frame := q.fst₂'.frame.set q.lr.code.bound (q.lr.code.hiOp.eval q.fst₂'.frame) }
    let s₂ : Flat.State 64 :=
      { s₁ with frame := s₁.frame.set q.lr.code.counter (q.lr.code.loOp.eval s₁.frame) }
    q.lr.Head q.loVal q.st.tick s₂ := by
  have gLo := grows_atomOperand' q.codeOk.lo
  have gHi := grows_atomOperand' q.codeOk.hi
  have hbc : q.lr.code.bound ≠ q.lr.code.counter := by simp [LoopCode.bound, LoopCode.counter]
  have hleBnd : q.lr.low.before.nextSlot ≤ q.lr.code.bound := by
    show _ ≤ q.lr.code.afterHi.nextSlot + 1
    have := gLo.slots
    have := gHi.slots
    omega
  let s₁ : Flat.State 64 :=
    { q.fst₂' with frame := q.fst₂'.frame.set q.lr.code.bound (q.lr.code.hiOp.eval q.fst₂'.frame) }
  have ofAll :
    OnlyFresh q.lr.low.before { q.lr.fst with cost := q.lr.fst.cost + 1 }
      { s₁ with frame := s₁.frame.set q.lr.code.counter (q.lr.code.loOp.eval s₁.frame) } :=
    ((q.ofL.trans (q.ofH.mono gLo.slots)).trans (OnlyFresh.set (fst := q.fst₂') hleBnd _)).trans
      (OnlyFresh.set (fst := s₁) (gLo.trans gHi).slots _)
  refine ⟨⟨ofAll.inv q.inv.tick, Keeps.tick.then ofAll.keeps, ?_, ?_⟩, q.hlSmall, q.hit, q.hsd⟩
  · simp only [Frame.set_slots, ↓reduceIte]
    show q.lr.code.loOp.eval s₁.frame = BitVec.ofNat 64 q.loVal
    rw [← q.eL,
      (q.ofH.trans
            (OnlyFresh.set (n := q.lr.code.afterHi.nextSlot + 1)
              (by
                have := gHi.slots
                omega)
              _)).operand
        fun k hk => by
        have hlo := q.codeOk.lo
        rw [hk] at hlo
        exact
          atomOperand_below (c :=
            ⟨q.lr.run, q.lr.low.scope, q.lr.low.before, q.st.tick,
              { q.lr.fst with cost := q.lr.fst.cost + 1 }⟩)
            q.inv.tick ⟨q.lr.lo, q.lr.code.loCode, k, q.lr.code.afterLo⟩ hlo]
  · simp only [Frame.set_slots, hbc, ↓reduceIte]
    exact q.eH

/-- Unpacked constant-time check evidence for `.loop ty lo hi limit body`. This is proof-only
evidence returned by `loop_ctCheck_ok`. -/
private structure LoopCtOut (lscope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (lo hi : Atom) (body : Exp) (llo lhi : LabelTree) : Prop where
  /-- lower-bound atom label -/
  loOk : atomLabel cells lo = .ok llo
  /-- upper-bound atom label -/
  hiOk : atomLabel cells hi = .ok lhi
  /-- lower bound is public -/
  loPub : llo.isSecret = false
  /-- upper bound is public -/
  hiPub : lhi.isSecret = false
  /-- loop body passes `ctCheck` with a public counter cell -/
  bodyOk : ∃ oB, LabelCheck.ctCheck lscope (⟨.leaf false, false⟩ :: cells) false body = .ok oB

/-- Constant-time checking of `.loop ty lo hi limit body` unpacks into `LoopCtOut`. -/
private theorem loop_ctCheck_ok {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (hchk :
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false (.loop ty lo hi limit body) =
        .ok g.ctOut) :
    ∃ llo lhi, LoopCtOut ⟨pe.lctx₁.labels, g.retTree⟩ g.cells lo hi body llo lhi := by
  obtain ⟨llo, hllo, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  obtain ⟨lhi, hlhi, h2⟩ := exBind_ok h1
  split at h2
  · simp [LabelCheck.refuse] at h2
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  cases hcb :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false
      body with
  | ok oB => exact ⟨llo, lhi, hllo, hlhi, hns.1, hns.2, ⟨oB, hcb⟩⟩
  | error e =>
    cases e with
    | refuse _ => simp [hcb, unbind, bind, Except.bind] at h2
    | raise idx _ _ => cases idx <;> simp [hcb, unbind, bind, Except.bind, LabelCheck.refuse] at h2

/-- Data and proof premises for `loop_bounds_sameLeak`. This is data and proof. -/
private structure LoopBoundsIn {pe ty lo hi limit body}
    (g : ExpCtx pe (.loop ty lo hi limit body)) where
  /-- lowered loop pieces -/
  c : LoopCode
  /-- evaluated lower bound -/
  l : Nat
  /-- evaluated upper bound -/
  h : Nat
  /-- checked type of loop body -/
  tyBody : Option Ty
  /-- lower-bound label tree -/
  llo : LabelTree
  /-- upper-bound label tree -/
  lhi : LabelTree
  /-- body constant-time check output -/
  oB : LabelCheck.Out
  /-- induction hypothesis for the loop body -/
  ihBody : SameLeakHyp pe body
  /-- lowered loop decomposition -/
  codeOk : c.Ok g.low.scope ty lo hi body g.low
  /-- loop body type-checks -/
  typedBody : Check.typeOf ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody
  /-- loop body borrow-checks -/
  borrowBody :
    ∃ xB,
      Borrow.borrowExp ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) g.chk.loans
          (g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)) body =
        .ok xB
  /-- unpacked constant-time check evidence -/
  lct : LoopCtOut ⟨pe.lctx₁.labels, g.retTree⟩ g.cells lo hi body llo lhi
  /-- loop body passes `ctCheck` -/
  hoB :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body =
      .ok oB
  /-- first lower-bound evaluation -/
  hlo₁ : lo.evalScalar .w64 g.st₁.cells ty = some l
  /-- first upper-bound evaluation -/
  hhi₁ : hi.evalScalar .w64 g.st₁.cells ty = some h
  /-- second lower-bound evaluation -/
  hlo₂ : lo.evalScalar .w64 g.st₂.cells ty = some l
  /-- second upper-bound evaluation -/
  hhi₂ : hi.evalScalar .w64 g.st₂.cells ty = some h
  /-- iteration count fits within `limit` -/
  within : h - l ≤ limit
  /-- first Core loop iteration -/
  ev₁ :
    Exp.iterate (LoopRun.mk pe.run₁ g.low g.chk c ty lo hi limit body g.fst₁ g.out₁ h).step (h - l)
        l g.st₁.tick =
      some g.out₁
  /-- second Core loop iteration -/
  ev₂ :
    Exp.iterate (LoopRun.mk pe.run₂ g.low g.chk c ty lo hi limit body g.fst₂ g.out₂ h).step (h - l)
        l g.st₂.tick =
      some g.out₂

/-- Proof-only premises for `loop_visits_mem`. -/
private structure LoopBoundsOk (ty : Core.Scalar) (lo hi : Atom) (limit : Nat) (run : Run .w64)
    (st : Core.State) (l h : Nat) : Prop where
  /-- Core run width is 64-bit -/
  width : run.core.width = .w64
  /-- lower bound evaluates to `l` -/
  hlo : lo.evalScalar .w64 st.cells ty = some l
  /-- upper bound evaluates to `h` -/
  hhi : hi.evalScalar .w64 st.cells ty = some h
  /-- trip count `h - l` is within `limit` -/
  within : h - l ≤ limit

/-- Visits generated during `Exp.iterate` of a loop body are visits of the enclosing `.loop`. -/
private theorem loop_visits_mem {ty lo hi limit body run st l h}
    (hb : LoopBoundsOk ty lo hi limit run st l h) :
    ∀
      x ∈
        Borrow.NoAlias.visitIterate
          (fun i s => Borrow.NoAlias.visits run.core body (s.push (.scalar ty i)))
          (fun i s => (body.eval run.core (s.push (.scalar ty i))).map Outcome.pop) (h - l) l
          st.tick,
      x ∈ Borrow.NoAlias.visits run.core (.loop ty lo hi limit body) st :=
  fun _ mx => by
  rw [Borrow.NoAlias.visits.eq_def]
  simp only [hb.width, hb.hlo, hb.hhi, hb.within, ↓reduceIte]
  exact List.mem_cons_of_mem _ mx

/-- Running the lowered loop once both public bounds are evaluated yields `g.Goal`. -/
private theorem loop_bounds_sameLeak {pe ty lo hi limit body}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (q : LoopBoundsIn g) : g.Goal := by
  have htl := typed_loop ⟨ty, lo, hi, limit, body⟩ hg.r₁.before.typed
  obtain ⟨fstL₁, fstL₂, aLo⟩ :=
    atomOperand_pub_eq (req := ⟨lo, q.c.loCode, q.c.loOp, q.c.afterLo, q.llo, ty, q.l⟩) hg.ct.tick
      ⟨q.codeOk.lo, q.lct.loOk, q.lct.loPub, Atom.evalScalar_eval q.hlo₁⟩
  have ctLo := hg.ct.tick.ofFresh (grows_atomOperand' q.codeOk.lo) aLo.fresh₁ aLo.fresh₂
  obtain ⟨fstH₁, fstH₂, aHi⟩ :=
    atomOperand_pub_eq (req := ⟨hi, q.c.hiCode, q.c.hiOp, q.c.afterHi, q.lhi, ty, q.h⟩) ctLo
      ⟨q.codeOk.hi, q.lct.hiOk, q.lct.hiPub, Atom.evalScalar_eval q.hhi₁⟩
  have notI32 : ty ≠ .i32 := by rcases htl.2.1 with rfl | rfl <;> decide
  have cSize : ty.size .w64 = 2 ^ 64 := by rcases htl.2.1 with rfl | rfl <;> decide
  have hUpper : q.h < 2 ^ 64 := by
    simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval q.hhi₁)
  have hlSmall : q.l < 2 ^ 64 := by
    simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval q.hlo₁)
  have swB : SitesWithin body (.loop ty lo hi limit body) := by sites_within
  let lc : LoopCtx pe ty lo hi limit body := ⟨g, q.c, q.h, q.tyBody, q.oB⟩
  have mkRunOk :
    ∀ {rn st fst out},
      Before rn g.low g.chk (.loop ty lo hi limit body) st fst →
        LoopRun.Ok ⟨rn, g.low, g.chk, q.c, ty, lo, hi, limit, body, fst, out, q.h⟩ :=
    fun hb =>
    ⟨q.codeOk, Lower.Sim.expSim .w64 body, hb.fits, hb.workFits, ⟨q.tyBody, q.typedBody⟩,
      q.borrowBody, hb.agrees, hb.callees.mono swB, hb.dest .unit htl.1, hb.inv.scopeWidth, notI32,
      cSize, hUpper⟩
  have hlc : lc.Ok :=
    ⟨hg, mkRunOk hg.r₁.before, mkRunOk hg.r₂.before, q.ihBody, q.typedBody, q.hoB, by
      have hl := hg.hlow
      simp only [ctLowerOk, q.hoB, Bool.and_eq_true] at hl
      exact hl.1⟩
  have hv₁ :=
    loop_visits_mem (body := body) (run := pe.run₁) (st := g.st₁)
      ⟨hg.width₁, q.hlo₁, q.hhi₁, q.within⟩
  have hv₂ :=
    loop_visits_mem (body := body) (run := pe.run₂) (st := g.st₂)
      ⟨hg.width₂, q.hlo₂, q.hhi₂, q.within⟩
  have hsc := Scalar.word_of_ne .w64 notI32
  have head₁ :=
    loop_mkInit
      ⟨lc.lr₁, q.l, g.st₁, fstL₁, fstH₁, q.codeOk, hg.ct.inv₁, aLo.fresh₁, aHi.fresh₁, by
        simpa [hsc] using aLo.word₁, by simpa [hsc] using aHi.word₁, hlSmall, q.ev₁, fun _ mx =>
        hg.r₁.before.sound _ (hv₁ _ mx)⟩
  have head₂ :=
    loop_mkInit
      ⟨lc.lr₂, q.l, g.st₂, fstL₂, fstH₂, q.codeOk, hg.ct.inv₂, aLo.fresh₂, aHi.fresh₂, by
        simpa [hsc] using aLo.word₂, by simpa [hsc] using aHi.word₂, hlSmall, q.ev₂, fun _ mx =>
        hg.r₂.before.sound _ (hv₂ _ mx)⟩
  obtain ⟨href, slLoop⟩ :=
    loop_iter_sameLeak hlc (q.h - q.l) ⟨q.l, g.st₁.tick, g.st₂.tick, _, _⟩
      ⟨rfl, head₁, head₂, hg.ct.rel.tick, hg.ct.tick.refAgree, fun _ mx => hg.r₁.typed _ (hv₁ _ mx),
        fun _ mx => hg.r₂.typed _ (hv₂ _ mx)⟩
  exact
    ⟨href, by
      rw [q.codeOk.code]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal ⟨aLo.reach₁, aLo.reach₂, aLo.sameLeak⟩
            (SameLeak.seq_normal ⟨aHi.reach₁, aHi.reach₂, aHi.sameLeak⟩
              (SameLeak.mov_seq (SameLeak.mov_seq slLoop.block))))⟩

/-- Bounded loops `.loop ty lo hi limit body` preserve `RefAgree` and `SameLeak`. -/
private theorem loop_sameLeak {pe : PairEnv} {ty : Core.Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (ihBody : SameLeakHyp pe body) : SameLeakHyp pe (.loop ty lo hi limit body) :=
  fun g hg => by
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hg.ct.inv₁.scopeWidth]
    cases ty <;> decide
  obtain ⟨c, codeOk⟩ := loop_lowered_ok hnw hg.r₁.before.lowered
  have htl := typed_loop ⟨ty, lo, hi, limit, body⟩ hg.r₁.before.typed
  obtain ⟨tyBody, typedBody⟩ := htl.2.2
  obtain ⟨_, borrowBody⟩ :
    ∃ xB,
      Borrow.borrowExp ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) g.chk.loans
          (g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)) body =
        .ok xB :=
    by
    obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
    obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
    obtain ⟨_, _, h2⟩ := exBind_ok h1
    obtain ⟨xB, hB, _⟩ := exBind_ok h2
    exact
      ⟨xB, by
        rw [Borrow.borrowExp_inLoop (ctx := g.chk.ctx.push (.scalar ty) .counter)
            ⟨true, (g.chk.ctx.push (.scalar ty) .counter).callable⟩]
        exact hB⟩
  obtain ⟨llo, lhi, lct⟩ := loop_ctCheck_ok (g := g) hg.hchk
  obtain ⟨oB, hoB⟩ := lct.bodyOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hlo₁ : lo.evalScalar .w64 g.st₁.cells ty with
  | none => simp [hlo₁] at ev₁
  | some l =>
    cases hhi₁ : hi.evalScalar .w64 g.st₁.cells ty with
    | none => simp [hlo₁, hhi₁] at ev₁
    | some
      h =>
      have hlo₂ : lo.evalScalar .w64 g.st₂.cells ty = some l := by
        rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) hg.ct.rel ⟨lct.loOk, lct.loPub⟩, hlo₁]
      have hhi₂ : hi.evalScalar .w64 g.st₂.cells ty = some h := by
        rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) hg.ct.rel ⟨lct.hiOk, lct.hiPub⟩, hhi₁]
      simp only [hlo₁, hhi₁] at ev₁
      simp only [hlo₂, hhi₂] at ev₂
      have within : h - l ≤ limit := Classical.byContradiction fun h' => by simp [h'] at ev₁
      simp only [within, ↓reduceIte] at ev₁ ev₂
      exact
        loop_bounds_sameLeak hg
          ⟨c, l, h, tyBody, llo, lhi, oB, ihBody, codeOk, typedBody, ⟨_, borrowBody⟩, lct, hoB,
            hlo₁, hhi₁, hlo₂, hhi₂, within, ev₁, ev₂⟩

/-! ## Calls and top-level dispatch -/

/-- Equal public traces before and after appending one event imply equal public events. -/
private theorem extern_world_eq {labels w₁ w₂ w₁' w₂' ev₁ ev₂}
    (hpre : publicTrace labels w₁ = publicTrace labels w₂)
    (hpost : publicTrace labels w₁' = publicTrace labels w₂') (ha₁ : w₁' = w₁ ++ [ev₁])
    (ha₂ : w₂' = w₂ ++ [ev₂]) : publicEvent labels ev₁ = publicEvent labels ev₂ := by
  subst ha₁ ha₂
  simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hpre hpost
  rw [hpre] at hpost
  exact (List.cons.inj (List.append_cancel_left hpost)).1

/-- Every successful `Core.Ctx.callExtern` appends exactly one event to the world. -/
private theorem callExtern_world_append {ctx : Core.Ctx} {name sig passed world res}
    (h : ctx.callExtern name sig passed world = some res) : ∃ ev, res.world = world ++ [ev] := by
  cases name <;> simp only [Core.Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals
    cases h
    try exact ⟨_, rfl⟩

/-- `argLabels` returns a label list of the same length as `tys`. -/
private theorem argLabels_length {cells : List LabelCheck.Cell} {tys : List Ty} {args : List Atom}
    {ls : List LabelTree} (h : argLabels cells tys args = .ok ls) : ls.length = tys.length := by
  induction tys generalizing args ls with
  | nil =>
    cases args with
    | nil =>
      simp [argLabels] at h
      subst h
      rfl
    | cons _ _ => simp [argLabels, LabelCheck.refuse] at h
  | cons _ _ ih =>
    cases args with
    | nil => simp [argLabels, LabelCheck.refuse] at h
    | cons _ _ =>
      obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [argLabels] using h)
      obtain ⟨_, hrest, rfl⟩ := by
        simpa only [except_bind_ok, pure, Except.pure, Except.ok.injEq] using h1
      simp [ih hrest]

/-- `flowsAll` implies both label-tree lists have the same length. -/
private theorem flowsAll_length {as bs : List LabelTree} (h : flowsAll as bs = true) :
    as.length = bs.length := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp [flowsAll] at h
  | cons _ _ ih =>
    cases bs with
    | nil => simp [flowsAll] at h
    | cons _ _ =>
      simp only [flowsAll, Bool.and_eq_true] at h
      simp [ih h.2]

/-- Consequences of `Flat.finishCall st dsts (some out) = .normal st'`. This is proof-only
evidence returned by `finishCall_normal_eq`. -/
private structure FinishCallOut {w : Nat} (st st' : Flat.State w) (dsts : List Nat)
    (out : CallOutcome w) : Prop where
  /-- returned result count matches `dsts.length` -/
  len : out.results.length = dsts.length
  /-- output world comes from `out` -/
  world : st'.world = out.world
  /-- stack data-block base address is unchanged -/
  dataAddr : st'.frame.dataAddr = st.frame.dataAddr
  /-- slots outside `dsts` are unchanged -/
  slots : ∀ k, k ∉ dsts → st'.frame.slots k = st.frame.slots k

/-- A `.normal` result of `Flat.finishCall` unpacks into `FinishCallOut`. -/
private theorem finishCall_normal_eq {w : Nat} {st st' : Flat.State w} {dsts : List Nat}
    {out : CallOutcome w} (h : Flat.finishCall st dsts (some out) = .normal st') :
    FinishCallOut st st' dsts out := by
  rcases out with ⟨rs, m, wr⟩
  by_cases hlen : rs.length = dsts.length
  · simp only [Flat.finishCall, hlen, ↓reduceIte, Flat.Outcome.normal.injEq] at h
    subst h
    have auxD : ∀ ds vs (fr : Flat.Frame w), (fr.setAll ds vs).dataAddr = fr.dataAddr := fun ds =>
      by
      induction ds with
      | nil =>
        intro _ _
        rfl
      | cons _ _ ih =>
        intro vs _
        cases vs <;>
          first
          | rfl
          | exact ih _ _
    have auxS : ∀ ds vs (fr : Flat.Frame w) k, k ∉ ds → (fr.setAll ds vs).slots k = fr.slots k :=
      fun ds => by
      induction ds with
      | nil =>
        intro _vs _fr _k _hn
        rfl
      | cons _ _ ih =>
        intro vs _ k hnot
        cases vs with
        | nil => rfl
        | cons _ _ =>
          simp only [List.mem_cons, not_or] at hnot
          rw [Flat.Frame.setAll, ih _ _ k hnot.2]
          simp [Flat.Frame.set, hnot.1]
    exact ⟨hlen, rfl, auxD dsts rs st.frame, fun k hk => auxS dsts rs st.frame k hk⟩
  · simp [Flat.finishCall, hlen] at h

/-- `hiddenOf` modifies only fresh slots above `a₁` and prepends hidden words dropped by
`paramWords`. -/
private theorem hidden_onlyFresh {ctx scope a₁ a₂ sig conv dest hidden fst fst'}
    (hsw : (scope : Lower.Scope).width = .w64)
    (lowered : hiddenOf scope sig (conv : Convention).result dest a₁ = .ok ((hidden : Hidden), a₂))
    (reach : Reaches (ctx : Flat.Ctx 64) hidden.code fst fst') :
    OnlyFresh a₁ fst fst' ∧
      ∀ ws : List Nat,
        Lower.paramWords conv (hidden.words.map (fun op => (op.eval fst'.frame).toNat) ++ ws) =
          ws := by
  cases hr : conv.result with
  | hidden
    _ =>
    obtain ⟨rt, a', ht⟩ := mBind_ok (by simpa only [hiddenOf, hr, hsw] using lowered)
    rcases rt with ⟨_, d, _⟩
    obtain ⟨ao, a₂', hm⟩ := mBind_ok ht.2
    rcases ao with ⟨a, o⟩
    obtain ⟨_, _, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    obtain ⟨hd_eq, rfl⟩ : d = .mem a o ∧ a' = a₂' := by
      cases d <;> simp [memDest, M.pure_ok, M.refuse_ok] at hm
      exact ⟨by rw [hm.1.1.1, hm.1.1.2], hm.1.2⟩
    subst hd_eq
    obtain ⟨_, shape, _⟩ := tempFor_shape ⟨_, .mem a o, _, a'⟩ ht.1
    cases shape with
    | frame _ a_d _ _ _ =>
      have hns := (allocData_ok (by assumption)).2.2
      obtain rfl :=
        reaches_det rfl reach
          ((Reaches.frameAddr (ctx := ctx) fst a_d.nextSlot _).seq
            (Reaches.bin _ (a_d.nextSlot + 1) .add _ _))
      exact
        ⟨(OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _), fun ws => by
          simp [Lower.paramWords, hr]⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hiddenOf, hr] using lowered)
    rw [Reaches.skip_inv reach]
    exact ⟨OnlyFresh.refl _ _, fun ws => by simp [Lower.paramWords, hr]⟩

/-- Inputs for lowering and executing a call expression. This is data. -/
private structure CallExecReq where
  /-- calling convention -/
  conv : Convention
  /-- whether callee uses C calling convention -/
  cCall : Bool
  /-- lowered argument preparation code -/
  argCode : Flat.Stmt
  /-- lowered call statement -/
  callStmt : Flat.Stmt
  /-- lowered result-copying statement -/
  resultCode : Flat.Stmt
  /-- lowered call sequence without leading tick -/
  callCode : Flat.Stmt
  /-- lowered argument words -/
  words : List Flat.Operand
  /-- hidden return-pointer descriptor -/
  hidden : Hidden
  /-- destination slots written by the call -/
  dsts : List Nat
  /-- allocator state after `argsWords` -/
  a₃ : Alloc
  /-- allocator state after `hiddenOf` -/
  a₄ : Alloc
  /-- allocator state after destination slots -/
  a₅ : Alloc
  /-- allocator state after `callStmtOf` -/
  a₆ : Alloc
  /-- allocator state after `resultCodeOf` -/
  a₇ : Alloc
  /-- first post-writeback Core state -/
  st₁' : Core.State
  /-- second post-writeback Core state -/
  st₂' : Core.State
  /-- first evaluated Core argument values -/
  vals₁ : List Val
  /-- second evaluated Core argument values -/
  vals₂ : List Val
  /-- first passed Core argument values -/
  passed₁ : List Val
  /-- second passed Core argument values -/
  passed₂ : List Val
  /-- first Core call result -/
  rc₁ : CallResult
  /-- second Core call result -/
  rc₂ : CallResult

/-- Proof-only premises for `CallExecReq`. -/
private structure CallExecReq.Ok {pe callee sig args} (g : ExpCtx pe (.call callee sig args))
    (q : CallExecReq) : Prop where
  /-- first Core call outcome -/
  hout₁ :
    g.out₁ =
      Outcome.value q.rc₁.result
        { q.st₁' with
          world := q.rc₁.world, steps := g.st₁.steps + 1 }
  /-- second Core call outcome -/
  hout₂ :
    g.out₂ =
      Outcome.value q.rc₂.result
        { q.st₂' with
          world := q.rc₂.world, steps := g.st₂.steps + 1 }
  /-- checked type matches `sig.result` -/
  tyEq : g.chk.ty = some sig.result
  /-- arguments type-check against `sig.params` -/
  checked : Check.checkArgs g.chk.ctx sig.params args = .ok ()
  /-- calling convention for `sig` -/
  convOk : Convention.ofSig .w64 sig = .ok q.conv
  /-- `argsWords` lowering equation -/
  argsOk :
    argsWords g.low.scope q.cCall q.conv.params args g.low.before = .ok ((q.argCode, q.words), q.a₃)
  /-- `hiddenOf` lowering equation -/
  hidOk : hiddenOf g.low.scope sig q.conv.result g.low.dest q.a₃ = .ok (q.hidden, q.a₄)
  /-- all destination slots lie at or above `q.a₄.nextSlot` -/
  dstsGe : ∀ d ∈ q.dsts, q.a₄.nextSlot ≤ d
  /-- allocator does not shrink from `q.a₄` to `q.a₅` -/
  le45 : q.a₄.nextSlot ≤ q.a₅.nextSlot
  /-- `callStmtOf` lowering equation -/
  stmtOk : callStmtOf g.low.scope callee q.hidden.words q.words q.dsts q.a₅ = .ok (q.callStmt, q.a₆)
  /-- `resultCodeOf` lowering equation -/
  resOk :
    resultCodeOf .w64 sig.result q.conv.result q.dsts q.hidden.dest q.a₆ = .ok (q.resultCode, q.a₇)
  /-- `q.callCode` decomposes into the 6-stage call sequence -/
  callEq :
    seqs
        [q.argCode, q.hidden.code, q.callStmt, maskOf .w64 sig.result q.dsts, q.resultCode,
          q.hidden.copyOut] =
      q.callCode
  /-- `g.low.code` is `.seq (.tick 1) q.callCode` -/
  codeEq : Flat.Stmt.seq (.tick 1) q.callCode = g.low.code
  /-- first argument evaluation -/
  hv₁ : args.mapM (Atom.eval .w64 g.st₁.cells) = some q.vals₁
  /-- second argument evaluation -/
  hv₂ : args.mapM (Atom.eval .w64 g.st₂.cells) = some q.vals₂
  /-- first `passArgs` -/
  hp₁ : g.st₁.passArgs sig.params q.vals₁ = some q.passed₁
  /-- second `passArgs` -/
  hp₂ : g.st₂.passArgs sig.params q.vals₂ = some q.passed₂
  /-- first Core call step -/
  hc₁ : pe.run₁.core.call callee sig q.passed₁ g.st₁.world = some q.rc₁
  /-- second Core call step -/
  hc₂ : pe.run₂.core.call callee sig q.passed₂ g.st₂.world = some q.rc₂
  /-- first write-back -/
  hwb₁ : g.st₁.writeBack sig.params q.vals₁ q.rc₁.finals = some q.st₁'
  /-- second write-back -/
  hwb₂ : g.st₂.writeBack sig.params q.vals₂ q.rc₂.finals = some q.st₂'

/-- Call-statement execution data and proofs for `callStmt_sameLeak`. This is data and proof. -/
private structure CallStmtIn {pe callee sig args} (g : ExpCtx pe (.call callee sig args))
    (q : CallExecReq) where
  /-- first Flat state before `q.callStmt` -/
  f₁ : Flat.State 64
  /-- second Flat state before `q.callStmt` -/
  f₂ : Flat.State 64
  /-- first Flat state after `q.callStmt` -/
  f₁' : Flat.State 64
  /-- second Flat state after `q.callStmt` -/
  f₂' : Flat.State 64
  /-- first pre-call Flat world matches `st₁.world` -/
  hw₁_pre : f₁.world = g.st₁.world
  /-- second pre-call Flat world matches `st₂.world` -/
  hw₂_pre : f₂.world = g.st₂.world
  /-- first post-call Flat world matches `rc₁.world` -/
  hw₁_out : f₁'.world = q.rc₁.world
  /-- second post-call Flat world matches `rc₂.world` -/
  hw₂_out : f₂'.world = q.rc₂.world
  /-- first Flat call arguments represent `passed₁` -/
  hview₁ :
    (argsView .w64 f₁.mem q.conv.params sig.params q.passed₁
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval f₁.frame).toNat))).represents =
      true
  /-- second Flat call arguments represent `passed₂` -/
  hview₂ :
    (argsView .w64 f₂.mem q.conv.params sig.params q.passed₂
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval f₂.frame).toNat))).represents =
      true
  /-- first Flat call reaches `f₁'` -/
  r₁ : Reaches pe.lctx₁.ctx q.callStmt f₁ f₁'
  /-- second Flat call reaches `f₂'` -/
  r₂ : Reaches pe.lctx₂.ctx q.callStmt f₂ f₂'

/-- Callee `fnLeak` equality yields `SameLeak` for `.call sym args dsts`. -/
private theorem callStmt_fn_leak {r : FlatPairRun} {sym : String} {args : List Flat.Operand}
    {dsts : List Nat}
    (hr : PairReaches r.lctx₁.ctx r.lctx₂.ctx (.call sym args dsts) r.fst₁ r.fst₂ r.fst₁' r.fst₂')
    (hfn :
      let argW₁ := args.map (·.eval r.fst₁.frame)
      let argW₂ := args.map (·.eval r.fst₂.frame)
      r.lctx₁.fnLeak sym r.fst₁.world argW₁ r.fst₁.mem =
          r.lctx₂.fnLeak sym r.fst₂.world argW₂ r.fst₂.mem ∧
        r.lctx₁.fnLeak sym r.fst₁.world argW₁ r.fst₁.mem ≠ none) :
    SameLeak r.lctx₁ r.lctx₂ (.call sym args dsts) r.fst₁ r.fst₂ := by
  obtain ⟨n₁, hf₁⟩ := hr.run₁
  obtain ⟨n₂, hf₂⟩ := hr.run₂
  cases n₁ with
  | zero => simp [Flat.exec] at hf₁
  | succ n₁ =>
    cases n₂ with
    | zero => simp [Flat.exec] at hf₂
    | succ n₂ =>
      simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
      cases he₁ : r.lctx₁.ctx.env sym r.fst₁.world (args.map (·.eval r.fst₁.frame)) r.fst₁.mem with
      | none =>
        rw [he₁] at hf₁
        cases hf₁
      | some out₁ =>
        cases he₂ :
          r.lctx₂.ctx.env sym r.fst₂.world (args.map (·.eval r.fst₂.frame)) r.fst₂.mem with
        | none =>
          rw [he₂] at hf₂
          cases hf₂
        | some
          out₂ =>
          have fc₁ :=
            finishCall_normal_eq (st := r.fst₁) (dsts := dsts) (out := out₁) (by rwa [he₁] at hf₁)
          have fc₂ :=
            finishCall_normal_eq (st := r.fst₂) (dsts := dsts) (out := out₂) (by rwa [he₂] at hf₂)
          cases hl₁ :
            r.lctx₁.fnLeak sym r.fst₁.world (args.map (·.eval r.fst₁.frame)) r.fst₁.mem with
          | none => exact absurd hl₁ hfn.2
          | some sub =>
            exact
              ⟨n₁ + 1, n₂ + 1, by
                simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, he₂, fc₁.len, fc₂.len, hl₁,
                  hfn.1.symm.trans hl₁, ↓reduceIte, Bool.false_eq_true, Option.map_some],
                by
                simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, fc₁.len, hl₁, ↓reduceIte,
                  Bool.false_eq_true, Option.map_some, Option.isSome_some]⟩

/-- Direct Millipede function calls emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_fn {pe sym sig args} {g : ExpCtx pe (.call (.fn sym) sig args)}
    {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g) (ci : CallStmtIn g q) :
    SameLeak pe.lctx₁ pe.lctx₂ q.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨hstmt, _⟩ := M.pure_ok.1 hq.stmtOk
  have t₁ := typed_of_coreEq hg.rctx.env₁ hg.r₁.typed _ (visits_self _ _ _)
  have t₂ := typed_of_coreEq hg.rctx.env₂ hg.r₂.typed _ (visits_self _ _ _)
  obtain ⟨_, hcl, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  simp only [callLabel] at hcl
  cases hown : pe.lctx₁.labels (.fn sym) with
  | none => simp [hown, LabelCheck.refuse] at hcl
  | some own =>
    obtain ⟨ls, hls, hcl⟩ := exBind_ok (by simpa only [hown] using hcl)
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    rename_i hslices
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    rename_i hflows
    let inst := instOf own.paramTreesList ls
    have hsfit : slicesFit own.slices sig.params = true := by simpa using hslices
    have hflows' : flowsAll ls (own.paramTreesList.map (·.at inst)) = true := by simpa using hflows
    let argW₁ := (q.hidden.words ++ q.words).map (·.eval ci.f₁.frame)
    let argW₂ := (q.hidden.words ++ q.words).map (·.eval ci.f₂.frame)
    have hfn :=
      hg.rctx.fcallees.fns sym sig (by simp [Lower.callSites]) ci.f₁.world ci.f₂.world q.passed₁
        q.passed₂ argW₁ argW₂ ci.f₁.mem ci.f₂.mem q.conv (own.paramTreesList.map (·.at inst))
        own.slices hq.convOk
        (by
          rw [← flowsAll_length hflows']
          exact argLabels_length hls)
        (by
          simp only [slicesFit, Bool.and_eq_true] at hsfit
          exact of_decide_eq_true hsfit.1)
        (fun _ h' => by
          rw [hown] at h'
          cases h'
          exact ⟨inst, rfl, rfl⟩)
        (fun h' => by
          rw [hown] at h'
          cases h')
        (hg.ct.rel.passed_agree (s :=
          ⟨.w64, .fn sym, sig, args, q.vals₁, q.vals₂, q.passed₁, q.passed₂, ls,
            own.paramTreesList.map (·.at inst)⟩)
          ⟨t₂, rfl, hls, hflows', hq.hv₁, hq.hv₂, hq.hp₁, hq.hp₂⟩)
        (ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
          (hg.ct.rel.passed_shape (s :=
            ⟨.w64, .fn sym, sig, args, q.vals₁, q.vals₂, q.passed₁, q.passed₂, ls⟩)
            ⟨t₁, t₂, hls, hq.hv₁, hq.hv₂, hq.hp₁, hq.hp₂⟩))
        (by
          rw [ci.hw₁_pre, ci.hw₂_pre]
          exact hg.ct.rel.world)
        (by simpa [argW₁, List.map_map, Function.comp_def] using ci.hview₁)
        (by simpa [argW₂, List.map_map, Function.comp_def] using ci.hview₂)
    have hr₁ := ci.r₁
    have hr₂ := ci.r₂
    rw [← hstmt] at hr₁ hr₂ ⊢
    exact callStmt_fn_leak (r := ⟨pe.lctx₁, pe.lctx₂, ci.f₁, ci.f₂, ci.f₁', ci.f₂'⟩) ⟨hr₁, hr₂⟩ hfn

/-- Matching public events extracted from an extern or syscall step. This is proof-only evidence
returned by `callStmt_extEvent`. -/
private structure ExtEventOut (pe : PairEnv) (w1' w2' : World) (ev₁' ev₂' : Event) : Prop where
  /-- `ev₁'` is the last event of `w1'` -/
  head₁ : w1'.reverse.head? = some ev₁'
  /-- `ev₂'` is the last event of `w2'` -/
  head₂ : w2'.reverse.head? = some ev₂'
  /-- both events project to the same public event -/
  pubEq : publicEvent pe.lctx₂.labels ev₂' = publicEvent pe.lctx₁.labels ev₁'

/-- Paired one-event world-append evidence for `callStmt_extEvent`. This is proof-only
evidence. -/
private structure WorldAppendPair (w₁ w₂ rc₁w rc₂w w1' w2' : World) : Prop where
  /-- first output world equals `rc₁w` -/
  hw₁ : w1' = rc₁w
  /-- second output world equals `rc₂w` -/
  hw₂ : w2' = rc₂w
  /-- first world appends one event -/
  app₁ : ∃ ev, rc₁w = w₁ ++ [ev]
  /-- second world appends one event -/
  app₂ : ∃ ev, rc₂w = w₂ ++ [ev]

/-- Extern and syscall steps that append one event produce matching public events. -/
private theorem callStmt_extEvent {pe callee sig args w1' w2'}
    {g : ExpCtx pe (.call callee sig args)} {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g)
    (happ : WorldAppendPair g.st₁.world g.st₂.world q.rc₁.world q.rc₂.world w1' w2') :
    ∃ ev₁' ev₂', ExtEventOut pe w1' w2' ev₁' ev₂' := by
  obtain ⟨ev₁', hev₁⟩ := happ.app₁
  obtain ⟨ev₂', hev₂⟩ := happ.app₂
  have houtW₁ : g.out₁.state.world = q.rc₁.world := by
    have h1 := hg.r₁.eval
    simp [Exp.eval, hg.width₁, hq.hv₁, hq.hp₁, hq.hc₁, hq.hwb₁] at h1
    rw [← h1]
    rfl
  have houtW₂ : g.out₂.state.world = q.rc₂.world := by
    have h2 := hg.r₂.eval
    simp [Exp.eval, hg.width₂, hq.hv₂, hq.hp₂, hq.hc₂, hq.hwb₂] at h2
    rw [← h2]
    rfl
  have lkk :=
    hg.rctx.lock
      ⟨g.retTree, g.cells, g.ctOut, g.st₁, g.st₂, g.out₁, g.out₂, hg.hchk, hg.ct.rel, hg.r₁.typed,
        hg.r₂.typed, fun _ _ m => m, hg.r₁.eval, hg.r₂.eval⟩
  have hw_eq :=
    extern_world_eq hg.ct.rel.world (by simpa [houtW₁, houtW₂] using lkk.rel.world) hev₁ hev₂
  exact ⟨ev₁', ev₂', by simp [happ.hw₁, hev₁], by simp [happ.hw₂, hev₂], by rw [← hg.ct.hsl, hw_eq]⟩

/-- Extern or syscall statement data and proofs for `callStmt_sameLeak_ext`. This is data and
proof. -/
private structure CallExtIn {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (ci : CallStmtIn g q) where
  /-- lowered extern or syscall statement -/
  stmt : Flat.Stmt
  /-- destination slots written by the call -/
  dsts : List Nat
  /-- Flat leakage event tag -/
  ev : Flat.LeakEvent
  /-- first Flat call outcome option -/
  eval₁ : Option (CallOutcome 64)
  /-- second Flat call outcome option -/
  eval₂ : Option (CallOutcome 64)
  /-- `q.callStmt` equals `stmt` -/
  hstmt : q.callStmt = stmt
  /-- first execution reduces to `Flat.finishCall` -/
  hfc₁ :
    ∀ n₁,
      Flat.exec pe.lctx₁.ctx (n₁ + 1) stmt ci.f₁ = .normal ci.f₁' →
        Flat.finishCall ci.f₁ dsts eval₁ = .normal ci.f₁'
  /-- second execution reduces to `Flat.finishCall` -/
  hfc₂ :
    ∀ n₂,
      Flat.exec pe.lctx₂.ctx (n₂ + 1) stmt ci.f₂ = .normal ci.f₂' →
        Flat.finishCall ci.f₂ dsts eval₂ = .normal ci.f₂'
  /-- first leakage formula -/
  hlk₁ :
    ∀ n₁ out₁ ev₁',
      eval₁ = some out₁ →
        out₁.results.length = dsts.length →
        out₁.world.reverse.head? = some ev₁' →
        Flat.Stmt.leak pe.lctx₁ (n₁ + 1) stmt ci.f₁ =
          some [ev, .extern (publicEvent pe.lctx₁.labels ev₁')]
  /-- second leakage formula -/
  hlk₂ :
    ∀ n₂ out₂ ev₂',
      eval₂ = some out₂ →
        out₂.results.length = dsts.length →
        out₂.world.reverse.head? = some ev₂' →
        Flat.Stmt.leak pe.lctx₂ (n₂ + 1) stmt ci.f₂ =
          some [ev, .extern (publicEvent pe.lctx₂.labels ev₂')]
  /-- first Core call appends one event -/
  ha₁ : ∃ ev', q.rc₁.world = g.st₁.world ++ [ev']
  /-- second Core call appends one event -/
  ha₂ : ∃ ev', q.rc₂.world = g.st₂.world ++ [ev']

/-- Extern and syscall statements that append a public event emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_ext {pe callee sig args g q ci}
    (e : CallExtIn (pe := pe) (callee := callee) (sig := sig) (args := args) (g := g) (q := q) ci)
    (hg : g.Ok) (hq : q.Ok g) : SameLeak pe.lctx₁ pe.lctx₂ q.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨n₁, hf₁⟩ := ci.r₁
  obtain ⟨n₂, hf₂⟩ := ci.r₂
  rw [e.hstmt] at hf₁ hf₂ ⊢
  cases n₁ with
  | zero => simp [Flat.exec] at hf₁
  | succ n₁ =>
    cases n₂ with
    | zero => simp [Flat.exec] at hf₂
    | succ n₂ =>
      have h1 := e.hfc₁ n₁ hf₁
      have h2 := e.hfc₂ n₂ hf₂
      cases he₁ : e.eval₁ with
      | none => simp [he₁, Flat.finishCall] at h1
      | some out₁ =>
        cases he₂ : e.eval₂ with
        | none => simp [he₂, Flat.finishCall] at h2
        | some out₂ =>
          have fc₁ := finishCall_normal_eq (by rwa [he₁] at h1)
          have fc₂ := finishCall_normal_eq (by rwa [he₂] at h2)
          obtain ⟨ev₁', ev₂', eo⟩ :=
            callStmt_extEvent hg hq
              ⟨fc₁.world.symm.trans ci.hw₁_out, fc₂.world.symm.trans ci.hw₂_out, e.ha₁, e.ha₂⟩
          have lk₁ := e.hlk₁ n₁ out₁ ev₁' he₁ fc₁.len eo.head₁
          have lk₂ := e.hlk₂ n₂ out₂ ev₂' he₂ fc₂.len eo.head₂
          rw [eo.pubEq] at lk₂
          exact ⟨n₁ + 1, n₂ + 1, lk₁.trans lk₂.symm, by simp [lk₁]⟩

/-- Extern C calls emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_extern {pe sym sig args}
    {g : ExpCtx pe (.call (.externC sym) sig args)} {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g)
    (ci : CallStmtIn g q) : SameLeak pe.lctx₁ pe.lctx₂ q.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨hstmt, _⟩ := M.pure_ok.1 hq.stmtOk
  exact
    callStmt_sameLeak_ext
      ⟨.call sym (q.hidden.words ++ q.words) q.dsts true, q.dsts, .call sym,
        pe.lctx₁.ctx.env sym ci.f₁.world ((q.hidden.words ++ q.words).map (·.eval ci.f₁.frame))
          ci.f₁.mem,
        pe.lctx₂.ctx.env sym ci.f₂.world ((q.hidden.words ++ q.words).map (·.eval ci.f₂.frame))
          ci.f₂.mem,
        hstmt.symm, fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf, fun _ hf => by
        simpa [Flat.exec, Flat.execSimple] using hf, fun _ _ _ he hl hh => by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, hl, ↓reduceIte, hh],
        fun _ _ _ he hl hh => by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, hl, ↓reduceIte, hh],
        callExtern_world_append (by simpa [Core.Ctx.call] using hq.hc₁),
        callExtern_world_append (by simpa [Core.Ctx.call] using hq.hc₂)⟩
      hg hq

/-- A lowered syscall statement writes a single destination slot at or above `q.a₄.nextSlot`. -/
private theorem callStmt_syscall_dst {pe number sig args}
    {g : ExpCtx pe (.call (.syscall number) sig args)} {q : CallExecReq} (hq : q.Ok g) :
    ∃ d, q.a₄.nextSlot ≤ d ∧ q.callStmt = .syscall (.imm number :: q.words) d := by
  have stmtOk := hq.stmtOk
  simp only [callStmtOf] at stmtOk
  split at stmtOk
  · exact (M.refuse_ok.1 stmtOk).elim
  cases hds : q.dsts with
  | nil =>
    obtain ⟨h2, _⟩ := freshSlot_pure_ok (by simpa only [hds] using stmtOk)
    exact ⟨q.a₅.nextSlot, hq.le45, h2.symm⟩
  | cons d tl =>
    cases tl with
    | nil =>
      obtain ⟨h2, _⟩ := M.pure_ok.1 (by simpa only [hds] using stmtOk)
      exact ⟨d, hq.dstsGe d (by simp [hds]), h2.symm⟩
    | cons _ _ => exact (M.refuse_ok.1 (by simpa only [hds] using stmtOk)).elim

/-- Syscall statements emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_syscall {pe number sig args}
    {g : ExpCtx pe (.call (.syscall number) sig args)} {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g)
    (ci : CallStmtIn g q) : SameLeak pe.lctx₁ pe.lctx₂ q.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨d, _, hsc⟩ := callStmt_syscall_dst hq
  exact
    callStmt_sameLeak_ext
      ⟨.syscall (.imm number :: q.words) d, [d], .syscall,
        pe.lctx₁.ctx.syscalls.perform pe.lctx₁.ctx.oracle ci.f₁.world ci.f₁.mem
          ((Flat.Operand.imm number :: q.words).map (·.eval ci.f₁.frame)),
        pe.lctx₂.ctx.syscalls.perform pe.lctx₂.ctx.oracle ci.f₂.world ci.f₂.mem
          ((Flat.Operand.imm number :: q.words).map (·.eval ci.f₂.frame)),
        hsc, fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf, fun _ hf => by
        simpa [Flat.exec, Flat.execSimple] using hf, fun _ _ _ he hl hh => by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, show _ = 1 from hl, ↓reduceIte, hh],
        fun _ _ _ he hl hh => by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, show _ = 1 from hl, ↓reduceIte, hh],
        callExtern_world_append (by simpa [Core.Ctx.call] using hq.hc₁),
        callExtern_world_append (by simpa [Core.Ctx.call] using hq.hc₂)⟩
      hg hq

/-- Any lowered call statement emits equal Flat leakage traces. -/
private theorem callStmt_sameLeak {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g) (ci : CallStmtIn g q) :
    SameLeak pe.lctx₁ pe.lctx₂ q.callStmt ci.f₁ ci.f₂ := by
  cases callee with
  | fn _ => exact callStmt_sameLeak_fn hg hq ci
  | externC _ => exact callStmt_sameLeak_extern hg hq ci
  | syscall _ => exact callStmt_sameLeak_syscall hg hq ci

/-- One run of a lowered call statement preserves `dataAddr` and every slot below `q.a₄.nextSlot`. -/
private theorem callStmt_step_frame {pe callee sig args ctx f f'}
    {g : ExpCtx pe (.call callee sig args)} {q : CallExecReq} (hq : q.Ok g)
    (hreach : Reaches (w := 64) ctx q.callStmt f f') :
    f'.frame.dataAddr = f.frame.dataAddr ∧
      ∀ k < q.a₄.nextSlot, f'.frame.slots k = f.frame.slots k := by
  obtain ⟨n, hn⟩ := hreach
  cases n with
  | zero => simp [Flat.exec] at hn
  | succ _ =>
    cases callee with
    | fn sym
    | externC sym =>
      obtain ⟨hstmt, _⟩ := M.pure_ok.1 hq.stmtOk
      rw [← hstmt] at hn
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.env sym f.world ((q.hidden.words ++ q.words).map (·.eval f.frame)) f.mem with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact
          ⟨fc.dataAddr, fun k hk =>
            fc.slots k fun hm => by
              have := hq.dstsGe k hm
              omega⟩
    | syscall number =>
      obtain ⟨d, hd, hsc⟩ := callStmt_syscall_dst hq
      rw [hsc] at hn
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he :
        ctx.syscalls.perform ctx.oracle f.world f.mem
          ((Flat.Operand.imm number :: q.words).map (·.eval f.frame)) with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact
          ⟨fc.dataAddr, fun k hk =>
            fc.slots k fun hm => by
              simp only [List.mem_singleton] at hm
              subst hm
              omega⟩

/-- A lowered call statement preserves `FrameAgree` on every public slot below `q.a₄.nextSlot`. -/
private theorem callStmt_frameAgree {pe callee sig args pub r}
    {g : ExpCtx pe (.call callee sig args)} {q : CallExecReq} (hq : q.Ok g)
    (hb : pub.Bounded q.a₄.nextSlot) (hr : FlatPairRun.SafeReaches r pub q.callStmt) :
    FrameAgree pub r.fst₁' r.fst₂' := by
  obtain ⟨hda₁, hsl₁⟩ := callStmt_step_frame hq hr.reach₁
  obtain ⟨hda₂, hsl₂⟩ := callStmt_step_frame hq hr.reach₂
  exact
    ⟨hda₁.trans (hr.agree.1.trans hda₂.symm), fun k hk =>
      (hsl₁ k (hb k hk)).trans ((hr.agree.2 k hk).trans (hsl₂ k (hb k hk)).symm)⟩

/-- Allocating `n` fresh slots yields `[a.nextSlot, ..., a.nextSlot + n - 1]`. -/
private theorem freshSlots_range (n : Nat) {a a' : Alloc} {ds : List Nat}
    (h : ((List.range n).mapM fun _ => freshSlot) a = .ok (ds, a')) :
    ds = (List.range n).map (a.nextSlot + ·) ∧ a' = { a with nextSlot := a.nextSlot + n } := by
  induction n generalizing ds a' with
  | zero =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
    exact ⟨rfl, by simp⟩
  | succ k ih =>
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨ds1, a1, h1⟩ := mBind_ok h
    obtain ⟨ds2, a2, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    obtain ⟨rfl, rfl⟩ := ih h1.1
    have h3 := freshSlot_bind_ok (by simpa only [List.mapM_cons, List.mapM_nil] using h2.1)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (mPure_bind_ok h3)
    exact ⟨by simp [List.range_succ], by simp [Nat.add_assoc]⟩

/-- Per-run write-back premises for `call_keepsRefs`. This is data and proof. -/
private structure CallKeepsIn {pe callee sig args} (g : ExpCtx pe (.call callee sig args)) where
  /-- oracle for the run -/
  o : Oracle
  /-- pre-call Core state -/
  st : Core.State
  /-- post-writeback Core state -/
  st' : Core.State
  /-- evaluated Core argument values -/
  vals : List Val
  /-- passed Core argument values -/
  passed : List Val
  /-- Core call result -/
  rc : CallResult
  /-- pre-call state satisfies `LabelSound.Holds` -/
  holds : LabelSound.Holds g.cells st
  /-- argument evaluation yields `vals` -/
  hv : args.mapM (Atom.eval .w64 st.cells) = some vals
  /-- `passArgs` yields `passed` -/
  hp : st.passArgs sig.params vals = some passed
  /-- Core call yields `rc` -/
  hc :
    ({ width := .w64, env := pe.env o, oracle := o } : Core.Ctx).call callee sig passed st.world =
      some rc
  /-- write-back yields `st'` -/
  hwb : st.writeBack sig.params vals rc.finals = some st'

/-- Call write-back finals are reference-free for any callee kind. -/
private theorem call_finals_refFree {labels env o callee sig passed w rc}
    (envOk : EnvLabelled labels env) (passedFree : ∀ v ∈ passed, Borrow.NoAlias.refFree v = true)
    (hc :
      ({ width := .w64, env := env o, oracle := o } : Core.Ctx).call callee sig passed w =
        some rc) :
    ∀ f ∈ rc.finals, Borrow.NoAlias.refFree f = true := by
  cases callee with
  | fn sym => exact (envOk.refFree sym _ _ _ rc passedFree hc).2
  | externC _
  | syscall _ =>
    exact
      (Borrow.NoAlias.callExtern_refFree ⟨⟨.w64, env o, o⟩, _, sig, passed, w⟩
          (by simpa only [Core.Ctx.call] using hc)).2

/-- A Core call followed by write-back preserves every reference cell. -/
private theorem call_keepsRefs {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (hg : g.Ok) (q : CallKeepsIn g) : KeepsRefs g.cells q.st q.st' := by
  obtain ⟨value, hcl, _⟩ :=
    checkMode_call (ce := ⟨⟨pe.lctx₁.labels, g.retTree⟩, g.cells, none, false⟩) (hd :=
      ⟨callee, sig, args⟩) (ctCheck_implies_check' hg.hchk)
  obtain ⟨info, ok⟩ :=
    callLabel_ok (s := ⟨pe.lctx₁.labels, g.cells, false, callee, sig, args, value⟩) hcl
  have each :=
    q.holds.args (d := ⟨g.cells, q.st, .w64, sig.params, args, q.vals, info.argTrees⟩) q.hv
      ok.argsOk
  have toLies :
    ∀ i (ty : Ty) (v : Val),
      sig.params[i]? = some ty →
        q.vals[i]? = some v →
        ty.isByRef = true → ∃ path tree, v.target = some path ∧ LiesIn g.cells path tree :=
    fun i ty v hty hv' e => by
    obtain ⟨res, argOk⟩ := each i ty v hty hv'
    obtain ⟨p, pts, lies⟩ := argOk.byRef e
    exact ⟨p, res.label, pts, lies⟩
  have toByVal :
    ∀ i (ty : Ty) (v : Val),
      sig.params[i]? = some ty →
        q.vals[i]? = some v → ty.isByRef = false → Borrow.NoAlias.refFree v = true :=
    fun i ty v hty hv' e => by
    obtain ⟨_, argOk⟩ := each i ty v hty hv'
    exact argOk.byVal e
  have passedFree :=
    q.holds.passArgs (d := ⟨sig.params, q.vals, q.passed⟩)
      (fun i ty v hty hv' =>
        ⟨fun e =>
          let ⟨p, t, pts, lies⟩ := toLies i ty v hty hv' e
          ⟨⟨p, t⟩, pts, lies⟩,
          toByVal i ty v hty hv'⟩)
      q.hp
  exact
    writeBack_keeps_refs (req := ⟨sig.params, q.vals, q.rc.finals, q.st, q.st'⟩)
      ⟨q.holds, fun i ty v hty ex hv' => toLies i ty v hty hv' (isByRef_of_isExclusive ex),
        call_finals_refFree hg.rctx.envOk passedFree q.hc, q.hwb⟩

/-- Per-run argument view inputs and proofs extending `CallExecReq`. This is data and proof. -/
private structure CallViewIn {pe callee sig args} (g : ExpCtx pe (.call callee sig args))
    (q : CallExecReq) where
  /-- 64-bit simulation run -/
  run : Run .w64
  /-- Core state before the call -/
  st : Core.State
  /-- Flat state before the call -/
  fst : Flat.State 64
  /-- Flat state after `q.argCode` -/
  fstA : Flat.State 64
  /-- Flat state after `q.hidden.code` -/
  fstH : Flat.State 64
  /-- evaluated Core argument values -/
  vals : List Val
  /-- passed Core argument values -/
  passed : List Val
  /-- lowering simulation precondition holds -/
  before : Before run g.low g.chk (.call callee sig args) st fst
  /-- Core argument evaluation yields `vals` -/
  hv : args.mapM (Atom.eval .w64 st.cells) = some vals
  /-- `passArgs` yields `passed` -/
  hp : st.passArgs sig.params vals = some passed
  /-- `argCode` reaches `fstA` -/
  rA : Reaches run.flat q.argCode { fst with cost := fst.cost + 1 } fstA
  /-- `hidden.code` reaches `fstH` -/
  rH : Reaches run.flat q.hidden.code fstA fstH

/-- Named bundle wrapping `argsWords_holds`'s existential output. This is proof-only evidence. -/
private structure ArgsHoldsOut {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (v : CallViewIn g q) (fstA' : Flat.State 64) : Prop where
  /-- argument setup reaches `fstA'` -/
  reach : Reaches v.run.flat q.argCode { v.fst with cost := v.fst.cost + 1 } fstA'
  /-- argument setup modifies only fresh slots -/
  fresh : OnlyFresh g.low.before { v.fst with cost := v.fst.cost + 1 } fstA'
  /-- every operand slot lies below `q.a₃.nextSlot` -/
  below : ∀ op ∈ q.words, ∀ n, op = .slot n → n < q.a₃.nextSlot
  /-- lowered argument words represent `v.vals` -/
  holds :
    ArgsHold .w64 (homeIn v.run g.low.scope) q.cCall q.conv.params sig.params v.vals
      (q.words.map fun op => (op.eval fstA'.frame).toNat)

/-- After executing `argCode` and `hidden.code`, the Flat argument words represent `v.passed`. -/
private theorem call_mkView {pe callee sig args g q}
    (hg : (g : ExpCtx pe (.call callee sig args)).Ok) (hq : (q : CallExecReq).Ok g)
    (v : CallViewIn g q) :
    (argsView .w64 v.fstH.mem q.conv.params sig.params v.passed
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval v.fstH.frame).toNat))).represents =
      true := by
  obtain ⟨paramsOk, _⟩ := ofSig_parts hq.convOk
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      hq.argsOk
  have gHid := grows_hiddenOf g.low.scope sig q.conv.result g.low.dest q.a₃ q.hidden q.a₄ hq.hidOk
  have hawo : ∃ fstA', ArgsHoldsOut v fstA' := by
    have ⟨fstA', rA', freshA, belowA, holdsA⟩ :=
      argsWords_holds
        ⟨(v.before.start hq.tyEq).inv, ⟨g.chk.ctx, v.before.agrees, hq.checked⟩, ⟨0, paramsOk⟩,
          v.hv⟩
        hq.argsOk
    exact ⟨fstA', rA', freshA, belowA, holdsA⟩
  obtain ⟨fstA', awo⟩ := hawo
  have hfstA : v.fstA = fstA' := reaches_det rfl v.rA awo.reach
  have invA :=
    (awo.fresh.inv (v.before.start hq.tyEq).inv).realloc
      ((v.before.start hq.tyEq).inv.allocated.grow gArgs)
  have hrH' : Reaches v.run.flat q.hidden.code fstA' v.fstH := by
    rw [← hfstA]
    exact v.rH
  obtain ⟨freshH, hpw⟩ := hidden_onlyFresh hg.ct.inv₁.scopeWidth hq.hidOk hrH'
  have sound := (v.before.sound _ (visits_self _ _ _)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, v.hv] at sound
  have hwords :
    q.words.map (fun op => (op.eval v.fstH.frame).toNat) =
      q.words.map (fun op => (op.eval fstA'.frame).toNat) :=
    freshH.operands awo.below
  have holdsH := awo.holds
  rw [← hwords] at holdsH
  obtain ⟨w', hp', hcv⟩ :=
    callView_holds (c := ⟨v.run, g.low.scope, q.a₄, v.st.tick, v.fstH⟩)
      ((freshH.inv invA).realloc (invA.allocated.grow gHid)) (call :=
      ⟨q.cCall, ⟨sig.params, .unit⟩, ⟨q.conv.params, .none⟩, v.vals,
        q.words.map fun op => (op.eval v.fstH.frame).toNat, []⟩)
      ⟨by
        simp [Convention.ofSig, paramsOk, ResultClass.ofTy, Ty.holdsRef, bind, Except.bind, pure,
          Except.pure],
        holdsH, by simp [HiddenWords], sound.2⟩
  obtain rfl : v.passed = w' := by
    have hp_eq : v.st.tick.passArgs sig.params v.vals = v.st.passArgs sig.params v.vals := by
      simpa [Core.State.tick, Core.State.addSteps] using
        Core.State.addSteps_passArgs (st := v.st) (d := 1) sig.params v.vals
    rw [hp_eq, v.hp] at hp'
    exact Option.some.inj hp'
  have hcv' := congrArg CallView.represents hcv
  simp only [callView, List.nil_append, Lower.paramWords, Bool.and_eq_true] at hcv'
  have hpw' :
    Lower.paramWords q.conv
        ((q.hidden.words.map fun op => (op.eval v.fstH.frame).toNat) ++
          (q.words.map fun op => (op.eval v.fstH.frame).toNat)) =
      q.words.map fun op => (op.eval v.fstH.frame).toNat :=
    hpw _
  simpa only [List.map_append, hpw'] using hcv'.1.1.2

/-- The post-call mask, result-store, and hidden copy-out tail is `SafeFlat`. -/
private theorem call_tail_safe {pe callee sig args pub pub'} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (hq : q.Ok g) (sho : SafeHiddenOut pub pub' q.a₄ g.low.dest q.hidden)
    (hle : q.a₅.nextSlot ≤ q.a₆.nextSlot) :
    SafeFlat pub' (seqs [maskOf .w64 sig.result q.dsts, q.resultCode, q.hidden.copyOut])
      (pub'.clear (destWrites g.low.dest)) := by
  refine
    (safe_maskOf (ty := sig.result) sho.bounded hq.dstsGe).seq
      ((safe_resultCodeOf (s := ⟨pub', q.a₆, q.a₇⟩) (req :=
            ⟨sig.result, q.conv.result, q.dsts, q.hidden.dest⟩)
            (SlotSet.bounded_mono sho.bounded (Nat.le_trans hq.le45 hle)) sho.destPub hq.resOk).seq
        ?_)
  have hidOk := hq.hidOk
  cases hcr : q.conv.result with
  | hidden
    _ =>
    have hhd : q.hidden.dest = .none := by
      obtain ⟨_, _, ht⟩ := mBind_ok (by simpa only [hiddenOf, hcr] using hidOk)
      obtain ⟨_, _, hm⟩ := mBind_ok ht.2
      obtain ⟨_, _, hc⟩ := mBind_ok (freshSlot_bind_ok hm.2)
      obtain ⟨hh, _⟩ := M.pure_ok.1 hc.2
      rw [← hh]
    exact
      sho.safeCopyOut.weaken (fun k hk => ⟨hk, by simp [hhd, destWrites]⟩) (fun _ _ h' => h')
        fun _ h' => h'
  | none
  | words _ _ =>
    obtain ⟨hh, _⟩ := M.pure_ok.1 (by simpa [hiddenOf, hcr] using hidOk)
    rw [← hh]
    exact .skip

/-- Reference agreement for a Core call followed by write-back. -/
private theorem call_exec_refAgree {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g) : RefAgree g.cells g.out₁.state g.out₂.state := by
  rw [hq.hout₁, hq.hout₂]
  simpa [RefAgree, Outcome.value] using
    hg.ct.refAgree.of_keepsRefs
      (call_keepsRefs hg
        ⟨pe.o₁, g.st₁, q.st₁', q.vals₁, q.passed₁, q.rc₁, hg.ct.rel.holds₁, hq.hv₁, hq.hp₁, by
          rw [← hg.rctx.env₁]
          exact hq.hc₁, hq.hwb₁⟩)
      (call_keepsRefs hg
        ⟨pe.o₂, g.st₂, q.st₂', q.vals₂, q.passed₂, q.rc₂, hg.ct.rel.holds₂, hq.hv₂, hq.hp₂, by
          rw [← hg.rctx.env₂]
          exact hq.hc₂, hq.hwb₂⟩)

/-- Assembled safety and reaching witnesses for `call_exec_leak_chain`. This is data and proof. -/
private structure CallLeakChain {pe callee sig args} (g : ExpCtx pe (.call callee sig args))
    (q : CallExecReq) where
  /-- public slot set after `hiddenOf` -/
  pubH : SlotSet
  /-- first final Flat state after the call -/
  fstEnd₁ : Flat.State 64
  /-- second final Flat state after the call -/
  fstEnd₂ : Flat.State 64
  /-- argument preparation is `SafeFlat` -/
  sfArgs : SafeFlat (.ofDest g.low.dest) q.argCode (.ofDest g.low.dest)
  /-- hidden return-pointer safety bundle -/
  sho : SafeHiddenOut (.ofDest g.low.dest) pubH q.a₄ g.low.dest q.hidden
  /-- post-call mask, result-store, and copy-out tail is `SafeFlat` -/
  sfTail :
    SafeFlat pubH (seqs [maskOf .w64 sig.result q.dsts, q.resultCode, q.hidden.copyOut])
      (pubH.clear (destWrites g.low.dest))
  /-- first final Flat world equals `q.rc₁.world` -/
  hwEnd₁ : fstEnd₁.world = q.rc₁.world
  /-- second final Flat world equals `q.rc₂.world` -/
  hwEnd₂ : fstEnd₂.world = q.rc₂.world
  /-- first run reaches `fstEnd₁` -/
  rE₁ : Reaches pe.lctx₁.ctx g.low.code g.fst₁ fstEnd₁
  /-- second run reaches `fstEnd₂` -/
  rE₂ : Reaches pe.lctx₂.ctx g.low.code g.fst₂ fstEnd₂

/-- Rewriting a call's reaching derivation along `q.codeEq` and `q.callEq` exposes the 7-stage
sequence. -/
private theorem call_exec_reaches_seqs {pe callee sig args ctx fst fstEnd}
    {g : ExpCtx pe (.call callee sig args)} {q : CallExecReq} (hq : q.Ok g)
    (hreach : Reaches (w := 64) ctx g.low.code fst fstEnd) :
    Reaches ctx
      (seqs
        [.tick 1, q.argCode, q.hidden.code, q.callStmt, maskOf .w64 sig.result q.dsts, q.resultCode,
          q.hidden.copyOut])
      fst fstEnd := by
  have hce := hq.callEq
  simp only [seqs] at hce ⊢
  rw [hce, hq.codeEq]
  exact hreach

/-- Chained Flat leakage equivalence across the 6-stage call body once argument, hidden, and
tail safety proofs are assembled. -/
private theorem call_exec_leak_chain {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g) (ch : CallLeakChain g q) :
    SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂ := by
  have rAll₁ := call_exec_reaches_seqs hq ch.rE₁
  have rAll₂ := call_exec_reaches_seqs hq ch.rE₂
  rw [← hq.codeEq, ← hq.callEq]
  simp only [seqs] at rAll₁ rAll₂ ⊢
  exact
    SameLeak.tick_tail ⟨rAll₁, rAll₂⟩ fun hr =>
      SameLeak.seq_safe (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) ch.sfArgs
        ⟨hg.hd.frameAgree hg.ct.dataAddrEq, hr.run₁, hr.run₂⟩ fun fstA₁ fstA₂ rA hagA hr =>
        SameLeak.seq_safe (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) ch.sho.safeCode
          ⟨hagA, hr.run₁, hr.run₂⟩ fun fstH₁ fstH₂ rH hagH hr => by
          obtain ⟨fstC₁, rC₁, rTail₁⟩ := Reaches.seq_inv hr.run₁
          obtain ⟨fstC₂, rC₂, rTail₂⟩ := Reaches.seq_inv hr.run₂
          exact
            SameLeak.seq_normal
              ⟨rC₁, rC₂,
                callStmt_sameLeak hg hq
                  ⟨fstH₁, fstH₂, fstC₁, fstC₂,
                    (SafeFlat.reaches_world ch.sho.safeCode rH.run₁).trans
                      ((SafeFlat.reaches_world ch.sfArgs rA.run₁).trans hg.ct.inv₁.tick.world),
                    (SafeFlat.reaches_world ch.sho.safeCode rH.run₂).trans
                      ((SafeFlat.reaches_world ch.sfArgs rA.run₂).trans hg.ct.inv₂.tick.world),
                    (SafeFlat.reaches_world ch.sfTail rTail₁).symm.trans ch.hwEnd₁,
                    (SafeFlat.reaches_world ch.sfTail rTail₂).symm.trans ch.hwEnd₂,
                    call_mkView hg hq
                      ⟨pe.run₁, g.st₁, g.fst₁, fstA₁, fstH₁, q.vals₁, q.passed₁, hg.r₁.before,
                        hq.hv₁, hq.hp₁, hg.ct.unreach₁ rA.run₁, hg.ct.unreach₁ rH.run₁⟩,
                    call_mkView hg hq
                      ⟨pe.run₂, g.st₂, g.fst₂, fstA₂, fstH₂, q.vals₂, q.passed₂, hg.r₂.before,
                        hq.hv₂, hq.hp₂, hg.ct.unreach₂ rA.run₂, hg.ct.unreach₂ rH.run₂⟩,
                    rC₁, rC₂⟩⟩
              (SafeFlatBr.reaches (r := ⟨pe.lctx₁, pe.lctx₂, _, _, _, _⟩) ch.sfTail
                  ⟨callStmt_frameAgree (g := g) (q := q) (r :=
                      ⟨pe.lctx₁, pe.lctx₂, fstH₁, fstH₂, fstC₁, fstC₂⟩) hq ch.sho.bounded
                      ⟨hagH, rC₁, rC₂⟩,
                    rTail₁, rTail₂⟩).1

/-- Executing the lowered call sequence once Core arguments, call, and write-back succeed yields
`g.Goal`. -/
private theorem call_exec_sameLeak {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    {q : CallExecReq} (hg : g.Ok) (hq : q.Ok g) : g.Goal := by
  have hsw := hg.ct.inv₁.scopeWidth
  obtain ⟨fuel₁, fin₁⟩ := hg.r₁.finish
  obtain ⟨fuel₂, fin₂⟩ := hg.r₂.finish
  dsimp only [ExpCtx.spec₁, ExpCtx.spec₂] at fin₁ fin₂
  rw [hq.hout₁] at fin₁
  rw [hq.hout₂] at fin₂
  obtain ⟨fstEnd₁, fn₁⟩ :=
    finish_normal_inv ⟨pe.run₁, g.low.scope, g.low.before, g.chk.ty, g.low.dest, g.fst₁⟩ fin₁
  obtain ⟨fstEnd₂, fn₂⟩ :=
    finish_normal_inv ⟨pe.run₂, g.low.scope, g.low.before, g.chk.ty, g.low.dest, g.fst₂⟩ fin₂
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      hq.argsOk
  have gStmt :=
    grows_callStmtOf g.low.scope callee q.hidden.words q.words q.dsts q.a₅ q.callStmt q.a₆ hq.stmtOk
  have sfArgs :=
    safe_argsWords (s := ⟨⟨.ofDest g.low.dest, g.low.before, q.a₃⟩, g.low.scope⟩) (req :=
      ⟨q.cCall, q.conv.params, args⟩) ⟨hsw, hg.hd.bounded⟩ hq.argsOk
  obtain ⟨pubH, sho⟩ :=
    safe_hiddenOf (s := ⟨⟨.ofDest g.low.dest, q.a₃, q.a₄⟩, g.low.scope⟩) (req :=
      ⟨sig, q.conv.result, g.low.dest⟩)
      ⟨⟨hsw, SlotSet.bounded_mono hg.hd.bounded gArgs.slots⟩, fun _ _ hdp => by
        dsimp only at hdp
        simp [hdp], fun x hdp => Nat.lt_of_lt_of_le (hg.hd.2 x hdp) gArgs.slots⟩
      hq.hidOk
  have sfTail := call_tail_safe hq sho gStmt.slots
  exact
    ⟨call_exec_refAgree hg hq,
      call_exec_leak_chain hg hq
        ⟨pubH, fstEnd₁, fstEnd₂, sfArgs, sho, sfTail, fn₁.inv.world, fn₂.inv.world,
          hg.ct.reach₁ ⟨fuel₁, fn₁.eq⟩, hg.ct.reach₂ ⟨fuel₂, fn₂.eq⟩⟩⟩

/-- Function, extern, and syscall invocations preserve `RefAgree` and `SameLeak`. -/
private theorem call_sameLeak {pe : PairEnv} {callee : Callee} {sig : Sig} {args : List Atom} :
    SameLeakHyp pe (.call callee sig args) := fun g hg => by
  obtain ⟨tyEq, checked⟩ := typed_call hg.r₁.before.typed
  obtain ⟨callCode, _, callOk⟩ :=
    mBind_ok (by simpa only [lowerExp_call] using hg.r₁.before.lowered)
  obtain ⟨codeEq, _⟩ := M.pure_ok.1 callOk.2
  have hcLow := callOk.1
  unfold Millipede.Lower.lowerCall at hcLow
  rw [hg.ct.inv₁.scopeWidth] at hcLow
  cases convOk : Convention.ofSig .w64 sig with
  | error _ => simp [convOk, M.bind_ok, M.refuse_ok] at hcLow
  | ok conv =>
    have hc1 := mPure_bind_ok (by simpa only [convOk] using hcLow)
    obtain ⟨rA, a₃, argsOk⟩ := mBind_ok hc1
    rcases rA with ⟨argCode, words⟩
    obtain ⟨hidden, a₄, hidOk⟩ := mBind_ok argsOk.2
    obtain ⟨dsts, a₅, dstsM⟩ := mBind_ok hidOk.2
    obtain ⟨callStmt, a₆, stmtOk⟩ := mBind_ok dstsM.2
    obtain ⟨resultCode, a₇, resOk⟩ := mBind_ok stmtOk.2
    obtain ⟨callEq, _⟩ := M.pure_ok.1 resOk.2
    obtain ⟨dstsEq, a5Eq⟩ := freshSlots_range conv.resultWords dstsM.1
    have hw₁ : pe.run₁.core.width = .w64 := hg.ct.inv₁.runOk.coreWidth
    have hw₂ : pe.run₂.core.width = .w64 := hg.ct.inv₂.runOk.coreWidth
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hw₁, hw₂] at ev₁ ev₂
    cases hv₁ : List.mapM (Atom.eval .w64 g.st₁.cells) args <;> simp [hv₁] at ev₁
    rename_i vals₁
    cases hv₂ : List.mapM (Atom.eval .w64 g.st₂.cells) args <;> simp [hv₂] at ev₂
    rename_i vals₂
    cases hp₁ : g.st₁.passArgs sig.params vals₁ <;> simp [hp₁] at ev₁
    rename_i passed₁
    cases hp₂ : g.st₂.passArgs sig.params vals₂ <;> simp [hp₂] at ev₂
    rename_i passed₂
    cases hc₁ : pe.run₁.core.call callee sig passed₁ g.st₁.world <;> simp [hc₁] at ev₁
    rename_i rc₁
    cases hc₂ : pe.run₂.core.call callee sig passed₂ g.st₂.world <;> simp [hc₂] at ev₂
    rename_i rc₂
    obtain ⟨st₁', hwb₁, hout₁⟩ := ev₁
    obtain ⟨st₂', hwb₂, hout₂⟩ := ev₂
    have hdsts_ge : ∀ d ∈ dsts, a₄.nextSlot ≤ d := fun d hm => by
      rw [dstsEq] at hm
      simp at hm
      omega
    exact
      call_exec_sameLeak (q :=
        ⟨conv,
          match callee with
          | .externC _ => true
          | _ => false,
          argCode, callStmt, resultCode, callCode, words, hidden, dsts, a₃, a₄, a₅, a₆, a₇, st₁',
          st₂', vals₁, vals₂, passed₁, passed₂, rc₁, rc₂⟩)
        hg
        ⟨hout₁.symm, hout₂.symm, tyEq, checked, convOk, by cases callee <;> exact argsOk.1, hidOk.1,
          hdsts_ge, by simp [a5Eq], stmtOk.1, resOk.1, callEq, codeEq, hv₁, hv₂, hp₁, hp₂, hc₁, hc₂,
          hwb₁, hwb₂⟩

mutual
/-- Structural induction establishes `SameLeakHyp pe e` for every Core expression `e`. -/
private theorem exp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e := by
  cases e with
  | brk => exact safeFlat_leaf_sameLeak (.inl rfl)
  | cont => exact safeFlat_leaf_sameLeak (.inr (.inl rfl))
  | atom a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inl ⟨a, rfl⟩)))
  | ret a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
  | un op ty a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inl ⟨op, ty, a, rfl⟩)))))
  | len p => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inr ⟨p, rfl⟩)))))
  | mk _ty _args => exact mk_sameLeak
  | ctor _ty _tag _pay => exact ctor_sameLeak
  | bin _op _ty _lhs _rhs => exact bin_sameLeak
  | checked _op _ty _lhs _rhs => exact checked_sameLeak
  | read _p => exact read_sameLeak
  | call _callee _sig _args => exact call_sameLeak
  | seq a b => exact seq_sameLeak (exp_sameLeak a) (exp_sameLeak b)
  | ite _cond t e => exact ite_sameLeak (exp_sameLeak t) (exp_sameLeak e)
  | assign _p rhs => exact assign_sameLeak (exp_sameLeak rhs)
  | borrow _ex _p
  | borrow2 _ex _p
  | slice _ex _p _lo _hi =>
    intro g hg
    have hchk := hg.hchk
    simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | letIn _ty bound body => exact letIn_sameLeak (exp_sameLeak bound) (exp_sameLeak body)
  | matchEnum _scrut arms => exact matchEnum_sameLeak (arms_sameLeak_all arms)
  | switch _scrut _cases arms dflt =>
    exact switch_sameLeak (arms_sameLeak_all arms) (exp_sameLeak dflt)
  | loop _ty _lo _hi _lim body => exact loop_sameLeak (exp_sameLeak body)
/-- Structural induction lifts `exp_sameLeak` over `ExpList` arms. -/
private theorem arms_sameLeak_all {pe : PairEnv} : (arms : ExpList) → SameLeakArmsHyp pe arms
  | .nil => trivial
  | .cons a rest => ⟨exp_sameLeak a, arms_sameLeak_all rest⟩
end

/-- Constant-time lowering leakage equivalence holds for any Core expression `e`. -/
public theorem lowerExp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e :=
  exp_sameLeak e

end Millipede.LowerCt

module

public import Millipede.Compile.LowerCtAtoms
import Millipede.Meta.ProofTactics

/-!
# Constant-time leakage-equivalence lemmas for Core expressions

Proves `lowerExp_sameLeak` by structural induction over Core expressions, building on
`SameLeak`, `SafeFlat`, and `CtInv` (`LowerCtBase`) and `resolvePlace_sameLeak` (`LowerCtAtoms`).

## Theorem map

* **Core bundles and helpers**: `PairEnv`, `CtRunCtx`, `OneRun`, `SameLeakHyp`, `FinishNormal`,
  `TwoAtomOut`, `HomePrep`, `PrepHomeOut`.
* **Pure `SafeFlat` leaves**: `safeFlat_leaf_sameLeak`, `mk_sameLeak`, `ctor_sameLeak`.
* **Operations, reads, and `refBound`**: `bin_sameLeak`, `checked_sameLeak`, `read_sameLeak`,
  `refBound_slice_sameLeak`, `refBound_sameLeak`.
* **Structured control flow**: `seq_sameLeak`, `ite_sameLeak`, `assign_sameLeak`,
  `letIn_sameLeak`.
* **Multi-way branches**: `switch_sameLeak`, `matchEnum_sameLeak`.
* **Loops**: `loop_iter_sameLeak`, `loop_sameLeak` (reusing `Lower.Sim.LoopRun`).
* **Calls and dispatch**: `callStmt_sameLeak`, `call_sameLeak`, `lowerExp_sameLeak`.
-/

namespace Millipede.LowerCt

open Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Core bundles and helpers -/

/-- Ambient pair of Core/Flat runs extended with the shared Core environment family and both
oracles. This is data, fixed across an expression or function proof. -/
public structure PairEnv extends PairRuns where
  /-- oracle-indexed Core callee environment -/
  env : Oracle → Core.Env
  /-- oracle for the first run -/
  o₁ : Oracle
  /-- oracle for the second run -/
  o₂ : Oracle

/-- Environment, oracle, and callee-leakage assumptions shared across an expression's proof.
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
  calls : ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
    ∀ own inst, pe.lctx₁.labels (.fn sym) = some own →
      Noninterferes pe.lctx₁.labels sig.params (own.at inst) (fun o => pe.env o sym) .w64

/-- A memory destination's address slot does not belong to any live cell in either run. -/
@[expose] public def DestNotCell (pr : PairRuns) (scope : Lower.Scope) (dest : Dest) : Prop :=
  ∀ a o, dest = .mem a o →
    (∀ c ∈ cellsOf pr.run₁ scope, a ∉ c.slots) ∧ (∀ c ∈ cellsOf pr.run₂ scope, a ∉ c.slots)

/-- Simulation, evaluation, and visit-typing evidence for one Core/Flat run of `e`. This is
proof-only evidence. -/
public structure OneRun (run : Run .w64) (low : Lowered) (chk : Checked) (e : Exp)
    (st : Core.State) (fst : Flat.State 64) (out : Core.Outcome) : Prop where
  /-- lowering simulation precondition -/
  before : Before run low chk e st fst
  /-- Core evaluation of `e` succeeds with `out` -/
  eval : e.eval run.core st = some out
  /-- every visit along the evaluation is well-typed -/
  typed : ∀ x ∈ Borrow.NoAlias.visits run.core e st, TypeSound.Typed run.core x

/-- Induction hypothesis for `lowerExp_sameLeak`. -/
@[expose] public def SameLeakHyp (pe : PairEnv) (e : Exp) : Prop :=
  ∀ {retTree : LabelTree} {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome},
    CtInv pe.toPairRuns cells low.scope low.before st₁ st₂ fst₁ fst₂ →
    CtRunCtx pe e →
    OneRun pe.run₁ low chk e st₁ fst₁ out₁ → OneRun pe.run₂ low chk e st₂ fst₂ out₂ →
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, retTree⟩ cells false e = .ok ctOut →
    ctLowerOk ⟨pe.lctx₁.labels, retTree⟩ cells false e = true →
    DestAgree low.before low.dest fst₁ fst₂ → DestNotCell pe.toPairRuns low.scope low.dest →
    RefAgree cells out₁.state out₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ low.code fst₁ fst₂

/-- Shared per-expression context for `lowerExp_sameLeak` helpers. This is data. -/
private structure ExpCtx (pe : PairEnv) (e : Exp) where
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

/-- Proof-only invariant and evaluation assumptions for `ExpCtx`. -/
private structure ExpCtx.Ok {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop where
  /-- paired Core/Flat invariant before `e` -/
  ct : CtInv pe.toPairRuns g.cells g.low.scope g.low.before g.st₁ g.st₂ g.fst₁ g.fst₂
  /-- ambient environment and callee assumptions -/
  rctx : CtRunCtx pe e
  /-- first Core/Flat run of `e` -/
  r₁ : OneRun pe.run₁ g.low g.chk e g.st₁ g.fst₁ g.out₁
  /-- second Core/Flat run of `e` -/
  r₂ : OneRun pe.run₂ g.low g.chk e g.st₂ g.fst₂ g.out₂
  /-- constant-time label check succeeds -/
  hchk : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e = .ok g.ctOut
  /-- extra constant-time lowering check succeeds -/
  hlow : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e = true
  /-- destination address agrees across both runs -/
  hd : DestAgree g.low.before g.low.dest g.fst₁ g.fst₂
  /-- destination does not alias any live cell slot -/
  hnc : DestNotCell pe.toPairRuns g.low.scope g.low.dest

/-- Postcondition proved by `lowerExp_sameLeak` for `g : ExpCtx pe e`. -/
private abbrev ExpCtx.Goal {pe : PairEnv} {e : Exp} (g : ExpCtx pe e) : Prop :=
  RefAgree g.cells g.out₁.state g.out₂.state ∧
    SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂

/-- Convert a bundled `ExpCtx` proof into `SameLeakHyp`. -/
private theorem SameLeakHyp.ofCtx {pe : PairEnv} {e : Exp}
    (h : ∀ g : ExpCtx pe e, g.Ok → g.Goal) : SameLeakHyp pe e :=
  fun {rt cells ctOut low chk st₁ st₂ fst₁ fst₂ out₁ out₂} ct rctx r₁ r₂ hchk hlow hd hnc =>
    h ⟨rt, cells, ctOut, low, chk, st₁, st₂, fst₁, fst₂, out₁, out₂⟩
      ⟨ct, rctx, r₁, r₂, hchk, hlow, hd, hnc⟩

/-- Unpacked normal-termination evidence from `Finish`. This is proof-only evidence. -/
public structure FinishNormal (run : Run .w64) (scope : Lower.Scope) (alloc : Alloc)
    (ty : Option Ty) (dest : Dest) (fst fst' : Flat.State 64) (v : Val)
    (st' : Core.State) (fo : Flat.Outcome 64) : Prop where
  /-- the Flat outcome is `.normal fst'` -/
  eq : fo = .normal fst'
  /-- untouched slots and bytes are preserved -/
  keeps : Keeps run scope alloc ty dest fst fst'
  /-- the Core/Flat invariant holds in the resulting state -/
  inv : Inv run scope alloc st' fst'
  /-- the destination cell holds the Core result value `v` -/
  holds : ∀ t cell, ty = some t → destCell fst' t dest = some cell →
    Holds .w64 (homeIn run scope) fst' cell v

/-- Unpack a `Finish` proof for a `.normal` Core outcome into `FinishNormal`. -/
public theorem finish_normal_inv {run : Run .w64} {scope : Lower.Scope} :
    ∀ {alloc ty dest fst v st' fo}, Finish run scope alloc ty dest fst ⟨.normal v, st'⟩ fo →
      ∃ fst', FinishNormal run scope alloc ty dest fst fst' v st' fo := by
  intro alloc ty dest fst v st' fo fin
  cases fo with
  | normal fst' => exact ⟨fst', rfl, fin.1, fin.2.2.1, fin.2.2.2⟩
  | _ => simp [Finish] at fin

/-- Run `Lower.Sim.expSim` on a `OneRun` bundle to obtain a finishing Flat execution. -/
private theorem OneRun.finish {run : Run .w64} :
    ∀ {low chk e st fst out}, OneRun run low chk e st fst out →
      ∃ f, Finish run low.scope low.before chk.ty low.dest fst out
        (Flat.exec run.flat f low.code fst) :=
  fun {low chk e st fst out} r => Lower.Sim.expSim .w64 e run low chk st fst out r.before r.eval

/-- Restrict `CtRunCtx` to any subexpression whose call sites are a subset of `e₀`'s. -/
private theorem CtRunCtx.sub {pe : PairEnv} {e e₀ : Exp} (rctx : CtRunCtx pe e₀)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) :
    CtRunCtx pe e :=
  { rctx with
    fcallees := ⟨fun s sg hm => rctx.fcallees.fns s sg (hsub s sg hm)⟩
    calls := fun s sg hm => rctx.calls s sg (hsub s sg hm) }

/-- Transport a Core evaluation across an equality of `Core.Ctx`. -/
private theorem eval_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State}
    {out : Core.Outcome} (h : c₁ = c₂) (hev : e.eval c₁ st = some out) :
    e.eval c₂ st = some out := by rwa [← h]

/-- Transport visit-typing evidence across an equality of `Core.Ctx`. -/
private theorem typed_of_coreEq {c₁ c₂ : Core.Ctx} {e : Exp} {st : Core.State} (h : c₁ = c₂)
    (ht : ∀ x ∈ Borrow.NoAlias.visits c₁ e st, TypeSound.Typed c₁ x) :
    ∀ x ∈ Borrow.NoAlias.visits c₂ e st, TypeSound.Typed c₂ x := by rwa [← h]

/-- Apply `LabelSound.lock` using the environment and callee assumptions in `CtRunCtx`. -/
private theorem CtRunCtx.lock {pe : PairEnv} {e e₀ : Exp} (rctx : CtRunCtx pe e₀) :
    ∀ {retTree cells out st₁ st₂ r₁ r₂},
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, retTree⟩ cells false e = .ok out →
      LabelSound.Rel pe.lctx₁.labels cells st₁ st₂ →
      (∀ x ∈ Borrow.NoAlias.visits pe.run₁.core e st₁, TypeSound.Typed pe.run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits pe.run₂.core e st₂, TypeSound.Typed pe.run₂.core x) →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) →
      e.eval pe.run₁.core st₁ = some r₁ → e.eval pe.run₂.core st₂ = some r₂ →
      LabelSound.Lock ⟨pe.lctx₁.labels, retTree⟩ cells out r₁ r₂ :=
  fun hchk hrel ht₁ ht₂ hsub ev₁ ev₂ =>
    LabelSound.lock rctx.envOk rctx.ext rctx.agree (ctCheck_implies_check' hchk) hrel
      (typed_of_coreEq rctx.env₁ ht₁) (typed_of_coreEq rctx.env₂ ht₂)
      (fun s sg hs => rctx.calls s sg (hsub s sg hs))
      (eval_of_coreEq rctx.env₁ ev₁) (eval_of_coreEq rctx.env₂ ev₂)

/-- A finishing Flat outcome is neither `.outOfFuel` nor `.stuck`. -/
private theorem finish_ne {run : Run .w64} :
    ∀ {scope alloc ty dest fst out fo}, Finish run scope alloc ty dest fst out fo →
      fo ≠ .outOfFuel ∧ fo ≠ .stuck := by
  intro scope alloc ty dest fst out fo fin
  cases fo <;> simp_all [Finish]

/-- Leaf expressions that leave `state.cells` unchanged preserve `RefAgree`. -/
private theorem leaf_refAgree {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂} {out₁ out₂ : Core.Outcome},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      out₁.state.cells = st₁.cells → out₂.state.cells = st₂.cells →
      RefAgree cells out₁.state out₂.state := by
  intro scope alloc st₁ st₂ fst₁ fst₂ out₁ out₂ ct h₁ h₂ i c hc hr
  rw [h₁, h₂]
  exact ct.refAgree i c hc hr

/-- Derive `SameLeak` from a `SafeFlat` proof and both `OneRun`s. -/
private theorem sameLeak_of_safeFlat {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk e post st₁ st₂ fst₁ fst₂ out₁ out₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk e st₁ fst₁ out₁ → OneRun pr.run₂ low chk e st₂ fst₂ out₂ →
      DestAgree low.before low.dest fst₁ fst₂ → SafeFlat (ctPub low.scope low.dest) low.code post →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ := by
  intro low chk e post st₁ st₂ fst₁ fst₂ out₁ out₂ ct r₁ r₂ hd hs
  obtain ⟨f₁, fin₁⟩ := r₁.finish
  obtain ⟨f₂, fin₂⟩ := r₂.finish
  exact (SafeFlatBr.sound hs (ct.frameAgree hd)
    (f₁ := f₁) (congrArg (fun c => Flat.exec c f₁ low.code fst₁) ct.ctx₁.symm)
    (finish_ne fin₁).1 (finish_ne fin₁).2
    (f₂ := f₂) (congrArg (fun c => Flat.exec c f₂ low.code fst₂) ct.ctx₂.symm)
    (finish_ne fin₂).1 (finish_ne fin₂).2).1

/-- Remove a pre-charged cost offset `d` from a `Finish` proof over `Flat.exec`. -/
private theorem finish_uncharge_exec {run : Run .w64} :
    ∀ {scope a ty dest fst d out f s},
      Finish run scope a ty dest { fst with cost := fst.cost + d } out
        (Flat.exec run.flat f s { fst with cost := fst.cost + d }) →
      Finish run scope a ty dest fst out (Flat.exec run.flat f s fst) := by
  intro scope a ty dest fst d out f s h
  rw [exec_addCost (width := Width.w64.bits) run.flat d f s fst] at h
  exact h.uncharge.restart rfl rfl

/-- Replace the invariants and Core relation in a `CtInv` while keeping ambient run equalities. -/
private theorem CtInv.update {pr : PairRuns} {cells cells' : List LabelCheck.Cell} :
    ∀ {scope scope' a a' st₁ st₂ st₁' st₂' fst₁ fst₂ fst₁' fst₂'},
      CtInv pr cells scope a st₁ st₂ fst₁ fst₂ →
      Inv pr.run₁ scope' a' st₁' fst₁' → Inv pr.run₂ scope' a' st₂' fst₂' →
      LabelSound.Rel pr.lctx₁.labels cells' st₁' st₂' → RefAgree cells' st₁' st₂' →
      CtInv pr cells' scope' a' st₁' st₂' fst₁' fst₂' :=
  fun ct inv₁ inv₂ rel refAgree =>
    { inv₁, inv₂, rel, refAgree, hsl := ct.hsl, ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂,
      dataAddrEq := inv₁.dataAddr.trans ((ct.inv₁.dataAddr.symm.trans
        (ct.dataAddrEq.trans ct.inv₂.dataAddr)).trans inv₂.dataAddr.symm),
      hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }

/-- Peel `.tick 1` off two normal-terminating `OneRun`s and prove `SameLeak` on the body. -/
private theorem sameLeak_tick_tail {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk e body st₁ st₂ s₁ s₂ fst₁ fst₂ v₁ v₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk e st₁ fst₁ ⟨.normal v₁, s₁⟩ →
      OneRun pr.run₂ low chk e st₂ fst₂ ⟨.normal v₂, s₂⟩ → low.code = .seq (.tick 1) body →
      (∀ f₁ f₂, Reaches pr.lctx₁.ctx body { fst₁ with cost := fst₁.cost + 1 } f₁ →
        Reaches pr.lctx₂.ctx body { fst₂ with cost := fst₂.cost + 1 } f₂ →
        SameLeak pr.lctx₁ pr.lctx₂ body
          { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 }) →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ := by
  intro low chk e body st₁ st₂ s₁ s₂ fst₁ fst₂ v₁ v₂ ct r₁ r₂ hcode hbody
  obtain ⟨n₁, fin₁⟩ := r₁.finish
  obtain ⟨n₂, fin₂⟩ := r₂.finish
  obtain ⟨f₁, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨f₂, fn₂⟩ := finish_normal_inv fin₂
  have r₁' : Reaches pr.lctx₁.ctx (.seq (.tick 1) body) fst₁ f₁ := by
    rw [← hcode]
    exact ct.reach₁ ⟨n₁, fn₁.eq⟩
  have r₂' : Reaches pr.lctx₂.ctx (.seq (.tick 1) body) fst₂ f₂ := by
    rw [← hcode]
    exact ct.reach₂ ⟨n₂, fn₂.eq⟩
  rw [hcode]
  exact SameLeak.tick_tail r₁' r₂' (hbody f₁ f₂)

/-- Preserve `DestAgree` across `Keeps` when `d` is not a cell slot and disjoint from writes. -/
private theorem destAgree_of_keeps {pr : PairRuns} {scope : Lower.Scope} :
    ∀ {a₀ a₁ ty dest d fst₁ fst₂ fst₁' fst₂'}, DestAgree a₀ d fst₁ fst₂ → DestNotCell pr scope d →
      Alloc.Grows a₀ a₁ → Keeps pr.run₁ scope a₀ ty dest fst₁ fst₁' →
      Keeps pr.run₂ scope a₀ ty dest fst₂ fst₂' →
      (∀ a o, d = .mem a o → a ∉ destWrites dest) → DestAgree a₁ d fst₁' fst₂' := by
  intro a₀ a₁ ty dest d fst₁ fst₂ fst₁' fst₂' hd hnc hg k₁ k₂ hdisj
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  exact ⟨by
    rw [k₁.slots a hlt (fun c hc ha => absurd ha (nc₁ c hc)) (hdisj a o heq),
      k₂.slots a hlt (fun c hc ha => absurd ha (nc₂ c hc)) (hdisj a o heq), heq_s],
    Nat.lt_of_lt_of_le hlt hg.slots⟩

/-- Pushing a fresh variable preserves `DestNotCell` for any earlier `DestAgree` destination. -/
private theorem destNotCell_push {pr : PairRuns} {scope : Lower.Scope} :
    ∀ {a₀ a₁ nv dest fst₁ fst₂}, DestAgree a₀ dest fst₁ fst₂ → DestNotCell pr scope dest →
      FreshHome pr.run₁ a₀ a₁ nv → FreshHome pr.run₂ a₀ a₁ nv →
      DestNotCell pr (scope.push nv) dest := by
  intro a₀ a₁ nv dest fst₁ fst₂ hd hnc fh₁ fh₂ a o heq
  obtain ⟨_, hlt⟩ := hd.1 a o heq
  obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  refine ⟨fun c hc ha => ?_, fun c hc ha => ?_⟩
  · rw [cellsOf_push] at hc
    rcases List.mem_cons.1 hc with rfl | h
    · have := (fh₁.slots a ha).1
      omega
    · exact nc₁ c h ha
  · rw [cellsOf_push] at hc
    rcases List.mem_cons.1 hc with rfl | h
    · have := (fh₂.slots a ha).1
      omega
    · exact nc₂ c h ha

/-- Restrict a `OneRun` to a subexpression `sub` of `e`. -/
private theorem OneRun.sub {run : Run .w64} :
    ∀ {low low' chk chk' e sub st st' fst fst' out out'}, OneRun run low chk e st fst out →
      lowerExp low'.scope sub low'.dest low'.before = .ok (low'.code, low'.after) →
      low'.after.dataMax ≤ run.dataBytes → low'.after.work ≤ run.work →
      Check.typeOf chk'.ctx sub = .ok chk'.ty →
      (∃ x, Borrow.borrowExp chk'.ctx chk'.loans chk'.liveAfter sub = .ok x) →
      Agrees low'.scope chk'.ctx → SitesWithin sub e → Inv run low'.scope low'.before st' fst' →
      (∀ t, chk'.ty = some t → DestOk run low'.scope low'.before fst' t low'.dest) →
      sub.eval run.core st' = some out' →
      (∀ v ∈ Borrow.NoAlias.visits run.core sub st', v ∈ Borrow.NoAlias.visits run.core e st) →
      OneRun run low' chk' sub st' fst' out' :=
  fun r hlow fits workFits typed borrowed agrees sites inv dest ev hvis =>
    ⟨⟨hlow, fits, workFits, typed, borrowed, agrees, r.before.callees.mono sites, inv,
      fun v mv => r.before.sound v (hvis v mv), dest⟩, ev, fun x mx => r.typed x (hvis x mx)⟩

/-- `.none` is trivially a valid `DestOk` for any type. -/
private theorem destOk_none {run : Run .w64} {scope : Lower.Scope} {a : Alloc}
    {fst : Flat.State 64} {t : Ty} : DestOk run scope a fst t .none :=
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

/-- Paired result of lowering two public scalar atoms sequentially. This is proof-only evidence
returned by `twoAtom_pub_reaches`. -/
private structure TwoAtomOut (pr : PairRuns) (before a₂ : Alloc) (dest : Dest)
    (c1 c2 : Flat.Stmt) (a b : Flat.Operand) (fst₁ fst₂ : Flat.State 64)
    (s : TwoAtomStates) : Prop where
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
  bounded : (((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)).Bounded a₂.nextSlot
  /-- destination and both operands agree in `s.m₁₂` and `s.m₂₂` -/
  agree : FrameAgree (((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)) s.m₁₂ s.m₂₂
  /-- operand `a` reads only from the combined public slot set -/
  readsA : Operand.readsIn (((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)) a
  /-- operand `b` reads only from the combined public slot set -/
  readsB : Operand.readsIn (((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)) b

/-- Lower two public scalar atoms in sequence and bundle their reaching, leakage, and agreement
evidence into `TwoAtomOut`. -/
private theorem twoAtom_pub_reaches {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope before a₁ a₂ dest lhs rhs c1 c2 a b ty ll lr v₁ v₂ st₁ st₂ fst₁ fst₂},
      CtInv pr cells scope before st₁ st₂ fst₁ fst₂ → DestAgree before dest fst₁ fst₂ →
      Lower.atomOperand scope lhs before = .ok ((c1, a), a₁) →
      Lower.atomOperand scope rhs a₁ = .ok ((c2, b), a₂) →
      atomLabel cells lhs = .ok ll → atomLabel cells rhs = .ok lr →
      ll.isSecret = false → lr.isSecret = false →
      lhs.evalScalar .w64 st₁.cells ty = some v₁ → rhs.evalScalar .w64 st₁.cells ty = some v₂ →
      ∃ s : TwoAtomStates, TwoAtomOut pr before a₂ dest c1 c2 a b fst₁ fst₂ s := by
  intro scope before a₁ a₂ dest lhs rhs c1 c2 a b ty ll lr v₁ v₂ st₁ st₂ fst₁ fst₂
    ct hd h1 h2 hll hlr hns₁ hns₂ ha₁ hb₁
  have hg₁ := grows_atomOperand' h1
  have hg₂ := grows_atomOperand' h2
  obtain ⟨m₁₁, m₂₁, out₁⟩ := atomOperand_pub_eq ct h1 hll hns₁ (Atom.evalScalar_eval ha₁)
  have ct₁ := ct.ofFresh hg₁ out₁.fresh₁ out₁.fresh₂
  obtain ⟨m₁₂, m₂₂, out₂⟩ := atomOperand_pub_eq ct₁ h2 hlr hns₂ (Atom.evalScalar_eval hb₁)
  have ha_lt : ∀ k, a = .slot k → k < a₁.nextSlot := fun k hk => by
    subst hk
    exact atomOperand_below ct.inv₁ h1
  have hd₂ := (hd.of_onlyFresh hg₁ out₁.fresh₁ out₁.fresh₂).of_onlyFresh hg₂ out₂.fresh₁ out₂.fresh₂
  have hda := out₂.fresh₁.dataAddr.trans (ct₁.dataAddrEq.trans out₂.fresh₂.dataAddr.symm)
  refine ⟨⟨m₁₁, m₂₁, m₁₂, m₂₂⟩, out₁.reach₁, out₁.reach₂, out₁.sameLeak,
    out₂.reach₁, out₂.reach₂, out₂.sameLeak,
    out₁.fresh₁.trans (out₂.fresh₁.mono hg₁.slots),
    out₁.fresh₂.trans (out₂.fresh₂.mono hg₁.slots), ?_, ?_, by cases a <;> simp, by cases b <;> simp⟩
  · intro k hk
    rcases hk with (h | h) | h
    · exact hd₂.bounded k h
    · cases a <;> simp at h
      subst h
      exact Nat.lt_of_lt_of_le (ha_lt _ rfl) hg₂.slots
    · cases b <;> simp at h
      subst h
      exact atomOperand_below ct₁.inv₁ h2
  · refine ((hd₂.frameAgree hda).or (FrameAgree.ofOp hda ?_)).or
      (FrameAgree.ofOp hda (out₂.word₁.trans out₂.word₂.symm))
    cases a with
    | imm _ => rfl
    | slot s =>
      simp only [Flat.Operand.eval, out₂.fresh₁.slots s (ha_lt s rfl),
        out₂.fresh₂.slots s (ha_lt s rfl)]
      exact out₁.word₁.trans out₁.word₂.symm

/-- Combine `DestAgree` and a resolved place's base slot into a bounded `FrameAgree`. -/
private theorem resolve_pub_frame {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope before mid dest r path st₁ st₂ fst₁ fst₂ m₁ m₂},
      CtInv pr cells scope before st₁ st₂ fst₁ fst₂ → DestAgree before dest fst₁ fst₂ →
      Alloc.Grows before mid →
      PlaceFound pr.run₁ scope before mid r { fst₁ with cost := fst₁.cost + 1 } m₁ path →
      PlaceFound pr.run₂ scope before mid r { fst₂ with cost := fst₂.cost + 1 } m₂ path →
      (∀ a o, r.loc = .mem a o → m₁.frame.slots a = m₂.frame.slots a) →
      let pub := (SlotSet.ofDest dest).or (.ofLoc r.loc)
      pub.Bounded mid.nextSlot ∧ FrameAgree pub m₁ m₂ := by
  intro scope before mid dest r path st₁ st₂ fst₁ fst₂ m₁ m₂ ct hd hg pf₁ pf₂ hmem
  have hd₁ := DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
    (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hd hg pf₁.fresh pf₂.fresh
  have hda := pf₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pf₂.fresh.dataAddr.symm)
  refine ⟨fun k hk => hk.elim (hd₁.bounded k) fun h => ?_,
    (hd₁.frameAgree hda).or ⟨hda, fun k hk => ?_⟩⟩
  · cases hloc : r.loc <;> simp [hloc] at h
    subst h
    exact (pf₁.below _ (by simp [hloc, locSlots])).1
  · cases hloc : r.loc <;> simp [hloc] at hk
    subst hk
    exact hmem _ _ hloc

/-- Lift `SameLeak` across a sequence whose first statement terminates with a non-normal signal. -/
private theorem seq_stop_sameLeak {pr : PairRuns} {scope : Lower.Scope} :
    ∀ {a ty dest c₁ c₂ st₁' st₂' fst₁ fst₂ sig₁ sig₂ f₁ f₂},
      pr.run₁.flat = pr.lctx₁.ctx → pr.run₂.flat = pr.lctx₂.ctx →
      Finish pr.run₁ scope a ty dest fst₁ ⟨sig₁, st₁'⟩ (Flat.exec pr.run₁.flat f₁ c₁ fst₁) →
      Finish pr.run₂ scope a ty dest fst₂ ⟨sig₂, st₂'⟩ (Flat.exec pr.run₂.flat f₂ c₁ fst₂) →
      (∀ v, sig₁ ≠ .normal v) → (∀ v, sig₂ ≠ .normal v) →
      SameLeak pr.lctx₁ pr.lctx₂ c₁ fst₁ fst₂ →
      SameLeak pr.lctx₁ pr.lctx₂ (.seq c₁ c₂) fst₁ fst₂ := by
  intro a ty dest c₁ c₂ st₁' st₂' fst₁ fst₂ sig₁ sig₂ f₁ f₂ ctx₁ ctx₂ fin₁ fin₂ hnn₁ hnn₂ sl
  have shp : ∀ {run : Run .w64} {fst : Flat.State 64} {sig : Signal} {st' : Core.State}
      {fo : Flat.Outcome 64},
      Finish run scope a ty dest fst ⟨sig, st'⟩ fo → (∀ v, sig ≠ .normal v) → IsSeqStop fo := by
    intro run fst sig st' fo fin hnn
    cases fo with
    | normal _ =>
      cases sig <;> simp [Finish] at fin
      exact absurd rfl (hnn _)
    | branch _ _ => exact .inl ⟨_, _, rfl⟩
    | ret _ _ => exact .inr ⟨_, _, rfl⟩
    | _ => simp [Finish] at fin
  exact SameLeak.seq_stop
    (congrArg (fun c => Flat.exec c f₁ c₁ fst₁) ctx₁.symm)
    (congrArg (fun c => Flat.exec c f₂ c₁ fst₂) ctx₂.symm)
    (shp fin₁ hnn₁) (shp fin₂ hnn₂) sl

/-- Shared stop-propagation helper when the first subexpression of a sequence exits early
(`brk`, `cont`, or `ret`). -/
private theorem stop_sameLeak_of_lock {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope lscope a ty dest c₁ c₂ tr sig₁ sig₂ st₁' st₂'} {out₁ out₂ : Core.Outcome}
      {fst₁ fst₂ f₁ f₂},
      pr.run₁.flat = pr.lctx₁.ctx → pr.run₂.flat = pr.lctx₂.ctx →
      LabelSound.Agree lscope tr sig₁ sig₂ → (∀ v, sig₁ ≠ .normal v) →
      (match sig₁ with | .normal _ => none | _ => some ⟨sig₁, st₁'⟩) = some out₁ →
      (match sig₂ with | .normal _ => none | _ => some ⟨sig₂, st₂'⟩) = some out₂ →
      Finish pr.run₁ scope a ty dest fst₁ ⟨sig₁, st₁'⟩ (Flat.exec pr.run₁.flat f₁ c₁ fst₁) →
      Finish pr.run₂ scope a ty dest fst₂ ⟨sig₂, st₂'⟩ (Flat.exec pr.run₂.flat f₂ c₁ fst₂) →
      RefAgree cells st₁' st₂' → SameLeak pr.lctx₁ pr.lctx₂ c₁ fst₁ fst₂ →
      RefAgree cells out₁.state out₂.state ∧ SameLeak pr.lctx₁ pr.lctx₂ (.seq c₁ c₂) fst₁ fst₂ := by
  intro scope lscope a ty dest c₁ c₂ tr sig₁ sig₂ st₁' st₂' out₁ out₂ fst₁ fst₂ f₁ f₂
    ctx₁ ctx₂ hag hnn₁ ev₁ ev₂ fin₁ fin₂ href sl
  have hnn₂ : ∀ v, sig₂ ≠ .normal v := fun _ h => by
    rw [h] at hag
    cases sig₁ with
    | normal _ => exact hnn₁ _ rfl
    | brk | cont | ret _ => simp [LabelSound.Agree] at hag
  have hs₁ : out₁.state = st₁' := by
    cases sig₁ with
    | normal _ => exact (hnn₁ _ rfl).elim
    | brk | cont | ret _ =>
      simp only [Option.some.injEq] at ev₁
      exact congrArg Core.Outcome.state ev₁.symm
  have hs₂ : out₂.state = st₂' := by
    cases sig₂ with
    | normal _ => exact (hnn₂ _ rfl).elim
    | brk | cont | ret _ =>
      simp only [Option.some.injEq] at ev₂
      exact congrArg Core.Outcome.state ev₂.symm
  exact ⟨by simpa [hs₁, hs₂] using href, seq_stop_sameLeak ctx₁ ctx₂ fin₁ fin₂ hnn₁ hnn₂ sl⟩

/-- Execute an induction hypothesis on a branch subexpression `sub` after fresh-slot setup. -/
private theorem runBranch {pe e} (g : ExpCtx pe e) (hg : g.Ok) :
    ∀ {oS sub a₀ a₁ sc tyS m₁ m₂ outS₁ outS₂},
      Alloc.Grows g.low.before a₀ → Alloc.Grows a₁ g.low.after →
      OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } m₁ →
      OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } m₂ →
      SameLeakHyp pe sub → lowerExp g.low.scope sub g.low.dest a₀ = .ok (sc, a₁) →
      Check.typeOf g.chk.ctx sub = .ok tyS → (∀ t, tyS = some t → g.chk.ty = some t) →
      (∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter sub = .ok x) →
      SitesWithin sub e →
      sub.eval pe.run₁.core g.st₁.tick = some outS₁ →
      sub.eval pe.run₂.core g.st₂.tick = some outS₂ →
      (∀ v ∈ Borrow.NoAlias.visits pe.run₁.core sub g.st₁.tick,
        v ∈ Borrow.NoAlias.visits pe.run₁.core e g.st₁) →
      (∀ v ∈ Borrow.NoAlias.visits pe.run₂.core sub g.st₂.tick,
        v ∈ Borrow.NoAlias.visits pe.run₂.core e g.st₂) →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = .ok oS →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false sub = true →
      RefAgree g.cells outS₁.state outS₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ sc m₁ m₂ := by
  intro oS sub a₀ a₁ sc tyS m₁ m₂ outS₁ outS₂ gA gB of₁ of₂ ih hlowS htyS hsame hborS swS
    e1 e2 hv1 hv2 hoS hlS
  have ctS := hg.ct.tick.ofFresh gA of₁ of₂
  exact ih (low := ⟨g.low.scope, g.low.dest, a₀, a₁, sc⟩)
    (chk := ⟨g.chk.ctx, tyS, g.chk.loans, g.chk.liveAfter⟩)
    ctS (hg.rctx.sub fun s sg m => swS.1 (s, sg) m)
    (hg.r₁.sub hlowS (Nat.le_trans gB.size hg.r₁.before.fits)
      (Nat.le_trans gB.work hg.r₁.before.workFits) htyS hborS hg.r₁.before.agrees swS ctS.inv₁
      (fun t ht => ((hg.r₁.before.dest t (hsame t ht)).keep (Keeps.tick.then of₁.keeps) gA).1) e1 hv1)
    (hg.r₂.sub hlowS (Nat.le_trans gB.size hg.r₂.before.fits)
      (Nat.le_trans gB.work hg.r₂.before.workFits) htyS hborS hg.r₂.before.agrees swS ctS.inv₂
      (fun t ht => ((hg.r₂.before.dest t (hsame t ht)).keep (Keeps.tick.then of₂.keeps) gA).1) e2 hv2)
    hoS hlS (DestAgree.of_onlyFresh (fst₁ := { g.fst₁ with cost := g.fst₁.cost + 1 })
      (fst₂ := { g.fst₂ with cost := g.fst₂.cost + 1 }) hg.hd gA of₁ of₂) hg.hnc

/-- Build a `OneRun` for a body expression evaluated under one newly pushed variable `nv`. -/
private theorem pushVar_oneRun {run : Run .w64} {low : Lowered} {chk : Checked} :
    ∀ {e body : Exp} {nv : Var} {aBind aBody : Alloc} {bodyCode : Flat.Stmt}
      {tyBody : Option Ty} {binder : Check.Binder} {loans : List Borrow.Loan}
      {st st' : Core.State} {fst fstB : Flat.State 64} {v : Val} {out outBody : Core.Outcome},
      OneRun run low chk e st fst out → FreshHome run low.before aBind nv →
      Keeps run low.scope low.before none .none fst fstB →
      Inv run (low.scope.push nv) aBind (st'.push v) fstB →
      Agrees (low.scope.push nv) (chk.ctx.push nv.ty binder) →
      aBody.dataMax ≤ run.dataBytes → aBody.work ≤ run.work →
      lowerExp (low.scope.push nv) body low.dest aBind = .ok (bodyCode, aBody) →
      Check.typeOf (chk.ctx.push nv.ty binder) body = .ok tyBody →
      (∀ t, tyBody = some t → chk.ty = some t) →
      (∃ x, Borrow.borrowExp (chk.ctx.push nv.ty binder) loans chk.liveAfter body = .ok x) →
      SitesWithin body e → body.eval run.core (st'.push v) = some outBody →
      (∀ x ∈ Borrow.NoAlias.visits run.core body (st'.push v),
        x ∈ Borrow.NoAlias.visits run.core e st) →
      OneRun run ⟨low.scope.push nv, low.dest, aBind, aBody, bodyCode⟩
        ⟨chk.ctx.push nv.ty binder, tyBody, loans, chk.liveAfter⟩ body (st'.push v) fstB outBody :=
  fun r fh keeps invPush agreesP fitsAll workAll bodyOk typedBody same borrowBody swBody evBody hvB =>
    r.sub bodyOk fitsAll workAll typedBody borrowBody agreesP swBody invPush
      (fun t ht => ((((r.before.dest t (same t ht)).keep keeps (Alloc.Grows.refl _)).1.push fh).keep
        ((OnlyFresh.refl _ _).keeps (ty := none)) fh.grows).1) evBody hvB

/-! ## Pure `SafeFlat` leaf cases -/

/-- Lowered code of `.atom a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_atom_code {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk a st₁ st₂ fst₁ fst₂ out₁}, CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.atom a) st₁ fst₁ out₁ → DestAgree low.before low.dest fst₁ fst₂ →
      SafeFlat (ctPub low.scope low.dest) low.code
        ((ctPub low.scope low.dest).clear (destWrites low.dest)) := by
  intro low chk a st₁ st₂ fst₁ fst₂ out₁ ct r₁ hd
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨resS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_atom] using r₁.before.lowered)
  rcases resS with ⟨c₁, src, ty⟩
  obtain ⟨c₂, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
  have hso := safe_atomSrc_step (ctPub_bounded ct.inv₁.allocated hd) hsrc.1
  have hcp64 : Lower.copy .w64 ty src dest a₁ = .ok (c₂, a₂) := by
    rw [← hsw]
    exact hcp.1
  exact (SafeFlatBr.seq .tick (.seq hso.safe (safe_copy hso.bounded
    (fun _ _ hs => by
      subst hs
      simp)
    (fun _ _ hdp => hso.le _ (by simp [hdp]))
    (fun _ _ g hs hdg => by
      subst hs
      have ha := (hso.memSlot _ _ rfl).1
      have hg := hd.2 g hdg
      omega)
    hcp64))).weaken_post fun k ⟨hk, hne⟩ => ⟨hso.le k hk, hne⟩

/-- Lowered code of `.un op ty a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_un_code :
    ∀ {scope dest before after code op ty a}, scope.width = .w64 →
      (ctPub scope dest).Bounded before.nextSlot →
      lowerExp scope (.un op ty a) dest before = .ok (code, after) →
      SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
  intro scope dest before after code op ty a hsw hb hlow
  let pub := ctPub scope dest
  have hdest : ∀ b p, dest = .mem b p → pub b := fun _ _ h => by simp [pub, h]
  have hnw : ∀ s : Core.Scalar, ¬ (scope.width.bytes < s.bytes scope.width) := fun s => by
    rw [hsw]
    cases s <;> decide
  obtain ⟨res, mid, hop⟩ := mBind_ok (by
    simpa only [lowerExp_un, lowerUn, hnw ty, ↓reduceIte] using hlow)
  rcases res with ⟨c, opA⟩
  have htail := hop.2
  simp only [hnw, ↓reduceIte] at htail
  have hrun : ∀ {outTy : Core.Scalar} {make : Nat → Flat.Stmt},
      (∀ t, SafeFlat pub (make t) (pub.set t False)) →
      (do return seqs [.tick 1, c, ← toDest scope.width (.scalar outTy) dest make] : M Flat.Stmt)
        mid = .ok (code, after) → SafeFlat pub code (pub.clear (destWrites dest)) := by
    intro outTy make hmake hl
    obtain ⟨td, a₂, htd⟩ := mBind_ok hl
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htd.2
    have htd64 : Lower.toDest .w64 (.scalar outTy) dest make mid = .ok (td, a₂) := by
      rw [← hsw]
      exact htd.1
    exact .seq .tick (.seq (safe_atomOperand hsw hb hop.1)
      (safe_toDest (SlotSet.bounded_mono hb (grows_atomOperand' hop.1).slots) hdest hmake htd64))
  have hmov : ∀ t, SafeFlat pub (.mov t opA) (pub.set t False) := fun t =>
    SafeFlatBr.mov.weaken_post fun k hk => by
      by_cases h : k = t <;> simp [h] at hk ⊢
      exact hk
  cases op with
  | not => cases ty <;> exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8W => exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8 | conv _ => exact hrun hmov htail
  | convW target =>
    exact hrun (fun t => by
      rw [hsw]
      exact (safe_convWNarrow target t opA).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢
        exact hk) htail
  | toU64 | toUsize =>
    cases ty <;>
      first
      | exact hrun hmov htail
      | exact hrun (fun _ => by
          simp only [hsw, show Width.w64.bits = 64 from rfl, ↓reduceIte]
          exact SafeFlatBr.bin_nvl rfl) htail

/-- Lowered code of `.len p` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_len_code :
    ∀ {scope dest before after code p}, scope.width = .w64 →
      (ctPub scope dest).Bounded before.nextSlot →
      lowerExp scope (.len p) dest before = .ok (code, after) →
      SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
  intro scope dest before after code p hsw hb hlow
  let pub := ctPub scope dest
  have hdest : ∀ b p, dest = .mem b p → pub b := fun _ _ h => by simp [pub, h]
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_len, lowerLen] using hlow)
  rcases r with ⟨_, rloc, rty⟩
  have hg := grows_resolvePlace' hres.1
  have htail := hres.2
  dsimp only at htail
  have hcopy : ∀ {src : Src} {a' : Alloc},
      (do return seqs [.tick 1, ← copy scope.width (.scalar .usize) src dest] : M Flat.Stmt)
        a' = .ok (code, after) → before.nextSlot ≤ a'.nextSlot → (∀ a o, src ≠ .mem a o) →
      SafeFlat pub code (pub.clear (destWrites dest)) := by
    intro src a' h hle hnm
    obtain ⟨cp, a₂, hcp⟩ := mBind_ok h
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
    have hcp64 : Lower.copy .w64 (.scalar .usize) src dest a' = .ok (cp, a₂) := by
      rw [← hsw]
      exact hcp.1
    exact .seq .tick (safe_copy (SlotSet.bounded_mono hb hle) (fun a o hs => absurd hs (hnm a o))
      hdest (fun a o _ hs _ => absurd hs (hnm a o)) hcp64)
  cases rty with
  | slice _ _ =>
    cases rloc with
    | pair _ => exact hcopy htail hg.slots (by rintro _ _ ⟨⟩)
    | _ => exact (M.refuse_ok.1 htail).elim
  | arr _ n =>
    by_cases hbig : 2 ^ scope.width.bits ≤ n
    · simp only [hbig, ↓reduceIte] at htail
      exact (mRefuse_bind_ok htail).elim
    · exact hcopy (by simpa only [hbig, ↓reduceIte] using htail) hg.slots (by rintro _ _ ⟨⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

/-- Shared leakage proof for all pure `SafeFlat` leaf expressions (`brk`, `cont`, `atom`, `ret`,
`un`, `len`). -/
private theorem safeFlat_leaf_sameLeak {pe : PairEnv} {e : Exp}
    (hcase : e = .brk ∨ e = .cont ∨ (∃ a, e = .atom a) ∨ (∃ a, e = .ret a) ∨
      (∃ op ty a, e = .un op ty a) ∨ (∃ p, e = .len p)) :
    SameLeakHyp pe e := by
  intro _rt _cells _ctOut low _chk _st₁ _st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂
    _hchk _hl hd _hnc
  refine ⟨by
    rcases hcase with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ r₂ hd ⊢
  let pub := ctPub scope dest
  have hsw := ct.inv₁.scopeWidth
  have hb : pub.Bounded before.nextSlot := ctPub_bounded ct.inv₁.allocated hd
  have hlow := r₁.before.lowered
  dsimp only at hlow
  rcases hcase with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨op, ty, a, rfl⟩ | ⟨p, rfl⟩
  · simp only [lowerExp_brk] at hlow
    split at hlow
    · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.br (post := pub) fun _ => False.elim))
    · exact (M.refuse_ok.1 hlow).elim
  · simp only [lowerExp_cont] at hlow
    split at hlow
    · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.br (post := pub) fun _ => False.elim))
    · exact (M.refuse_ok.1 hlow).elim
  · exact sameLeak_of_safeFlat ct r₁ r₂ hd (safe_atom_code ct r₁ hd)
  · obtain ⟨resS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_ret] using hlow)
    rcases resS with ⟨_, src, _⟩
    obtain ⟨rc, a₂, hret⟩ := mBind_ok hsrc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hret.2
    have hso := safe_atomSrc_step hb hsrc.1
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq hso.safe (safe_emitReturn (post := pub)
      hsw hso.bounded (fun _ hr => hso.le _ (by simp [pub, hr]))
      (fun _ _ hs => by
        subst hs
        simp)
      hret.1)))
  · exact sameLeak_of_safeFlat ct r₁ r₂ hd (safe_un_code hsw hb hlow)
  · exact sameLeak_of_safeFlat ct r₁ r₂ hd (safe_len_code hsw hb hlow)

/-- One field write inside `.mk` preserves `pub` and grows `nextSlot`. -/
private theorem safe_mk_field {scope : Lower.Scope} {pub : SlotSet} :
    ∀ {a_in a_out pty addr off arg w}, scope.width = .w64 → pub.Bounded a_in.nextSlot → pub addr →
      (do let (c, src, _) ← atomSrc scope arg
          return Flat.Stmt.seq c (← copy scope.width pty src (.mem addr off))) a_in =
        .ok (w, a_out) →
      SafeFlat pub w pub ∧ a_in.nextSlot ≤ a_out.nextSlot := by
  intro a_in a_out pty addr off arg w hsw hb_in ha hw
  obtain ⟨resS, a₁, hsrc⟩ := mBind_ok hw
  rcases resS with ⟨_, src, _⟩
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
  have hso := safe_atomSrc_step hb_in hsrc.1
  have hcp64 : Lower.copy .w64 pty src (.mem addr off) a₁ = .ok (cp, a₂) := by
    rw [← hsw]
    exact hcp.1
  refine ⟨(SafeFlatBr.seq hso.safe (safe_copy hso.bounded
    (fun _ _ hs => by
      subst hs
      simp)
    (fun _ _ hdp => by
      cases hdp
      exact hso.le _ ha)
    (by rintro _a _o _g _h ⟨⟩) hcp64)).weaken_post fun k hk => ⟨hso.le k hk, by simp [destWrites]⟩,
    ((grows_atomSrc' hsrc.1).trans (grows_copy' hcp.1)).slots⟩

/-- Leakage proof for aggregate construction `.mk ty args`. -/
private theorem mk_sameLeak {pe : PairEnv} {ty : Ty} {args : List Atom} :
    SameLeakHyp pe (.mk ty args) := by
  intro _rt _cells _ctOut low _chk _st₁ _st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂
    _hchk _hl hd _hnc
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ r₂ hd ⊢
  let pub := ctPub scope dest
  have hsw := ct.inv₁.scopeWidth
  have hb : pub.Bounded before.nextSlot := ctPub_bounded ct.inv₁.allocated hd
  have hlow := r₁.before.lowered
  simp only [lowerExp_mk, lowerMk] at hlow
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact sameLeak_of_safeFlat ct r₁ r₂ hd .tick
  | mem a o =>
    have ha_pub : pub a := by simp [pub]
    obtain ⟨ao, a₁, hmd⟩ := mBind_ok (by simpa only [memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    have ⟨parts, hrest⟩ : ∃ parts : List (Ty × Nat), (do
        let zero ← zeroBytes scope.width.bytes (ty.size scope.width) a o
        let writes ← (parts.zip args).mapM fun ((pty, poff), arg) => do
          let (c, src, _) ← atomSrc scope arg
          return Flat.Stmt.seq c (← copy scope.width pty src (.mem a (o + poff)))
        return seqs ([Flat.Stmt.tick 1, zero] ++ writes)) before = .ok (code, after) := by
      have hr := hmd.2
      cases ty <;> try exact (mRefuse_bind_ok hr).elim
      all_goals
        have hp2 := mPure_bind_ok hr
        split at hp2
        · exact (mRefuse_bind_ok hp2).elim
        · exact ⟨_, hp2⟩
    obtain ⟨zero, a₂, hzero⟩ := mBind_ok hrest
    obtain ⟨writes, a₃, hwrites⟩ := mBind_ok hzero.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hwrites.2
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (SafeFlatBr.seqs_cons .tick (SafeFlatBr.seqs_cons
      (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
      (safe_mapM (fun _elem _w _a _a' hbi hw => safe_mk_field hsw hbi ha_pub hw)
        (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots) hwrites.1)
      (fun _ _ h => h)) nofun)
  | _ => exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-- Leakage proof for enum constructor `.ctor ty tag pay`. -/
private theorem ctor_sameLeak {pe : PairEnv} {ty : Ty} {tag : Nat} {pay : Atom} :
    SameLeakHyp pe (.ctor ty tag pay) := by
  intro _rt _cells _ctOut low _chk _st₁ _st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂
    _hchk _hl hd _hnc
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ r₂ hd ⊢
  let pub := ctPub scope dest
  have hsw := ct.inv₁.scopeWidth
  have hb : pub.Bounded before.nextSlot := ctPub_bounded ct.inv₁.allocated hd
  have hlow := r₁.before.lowered
  simp only [lowerExp_ctor, lowerCtor] at hlow
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact sameLeak_of_safeFlat ct r₁ r₂ hd .tick
  | mem a o =>
    have ha_pub : pub a := by simp [pub]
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
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hwr.2
          obtain ⟨_, ha₃⟩ := accessOf_ok hacc.1
          rw [ha₃] at hsrc
          have hso := safe_atomSrc_step
            (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots) hsrc.1
          have hwr64 : Lower.copy .w64 pty src
              (.mem a (o + Layout.payloadOffset scope.width (payloads.shapes scope.width))) a₄ =
              .ok (wr, a₅) := by
            rw [← hsw]
            exact hwr.1
          exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq
            (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
            (.seq (.store ha_pub) (.seq hso.safe (safe_copy hso.bounded
              (fun _ _ hs => by
                subst hs
                simp)
              (fun _ _ hdp => by
                cases hdp
                exact hso.le a ha_pub)
              (by rintro _a _o _g _h ⟨⟩) hwr64)))))
    | _ => exact (mRefuse_bind_ok hmd.2).elim
  | _ => exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-! ## Binary, checked, read, and `refBound` expressions -/

/-- Leakage proof for binary scalar operations `.bin op ty lhs rhs`. -/
private theorem bin_sameLeak {pe : PairEnv} {op : Core.BinOp} {ty : Core.Scalar} {lhs rhs : Atom} :
    SameLeakHyp pe (.bin op ty lhs rhs) := by
  intro _rt cells _ctOut low _chk st₁ st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂ hchk _hl hd _hnc
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ r₂ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  have hnw : ¬ (scope.width.bytes < ty.bytes scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ := mBind_ok (by
    simpa only [lowerExp_bin, lowerBin, hnw, ↓reduceIte] using r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  obtain ⟨c3, a₃, h3⟩ := mBind_ok h2.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h3.2
  have h3_64 := h3.1
  rw [hsw] at h3_64
  by_cases hvl : LabelCheck.isVarLatencyOp op = true
  · obtain ⟨ll, hll, hchk⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hchk)
    obtain ⟨lr, hlr, hchk⟩ := exBind_ok hchk
    simp only [hvl, Bool.true_and] at hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    rename_i hns
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
    have ev₁ := r₁.eval
    have ev₂ := r₂.eval
    simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, rfl⟩ := ev₁
    obtain ⟨_, _, rfl⟩ := ev₂
    obtain ⟨_, ta⟩ := twoAtom_pub_reaches ct.tick hd h1.1 h2.1 hll hlr hns.1 hns.2 ha₁ hb₁
    have hsf := safe_toDest ta.bounded (fun _ _ h => by simp [h])
      (fun t => (safe_binCode (op := op) (ty := ty) (t := t) a b fun _ =>
        ⟨ta.readsA, ta.readsB⟩).weaken_post fun k hk => by
          by_cases h : k = t <;> simp [h] at hk ⊢
          exact hk) h3_64
    exact sameLeak_tick_tail ct r₁ r₂ rfl fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail ta.r₁₁ ta.r₂₁ hr₁ hr₂ ta.sl₁ fun hr₁ hr₂ =>
        SameLeak.seq_tail ta.r₁₂ ta.r₂₂ hr₁ hr₂ ta.sl₂ fun hr₁ hr₂ =>
          (hsf.reaches ta.agree hr₁ hr₂).1
  · have hb := ctPub_bounded ct.inv₁.allocated hd
    have hb₁ := SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq (safe_atomOperand hsw hb h1.1)
      (.seq (safe_atomOperand hsw hb₁ h2.1)
        (safe_toDest (SlotSet.bounded_mono hb₁ (grows_atomOperand' h2.1).slots)
          (fun _ _ h => by simp [h])
          (fun t => (safe_binCode (op := op) (ty := ty) (t := t) a b fun hv =>
            absurd hv hvl).weaken_post fun k hk => by
              by_cases h : k = t <;> simp [h] at hk ⊢
              exact hk) h3_64))))

/-- Safety of the checked-arithmetic computation block (`add`/`sub`/`mul`) when both operands
are public. -/
private theorem checked_comp_safe {op : CheckedOp} {ty : Core.Scalar} {a b : Flat.Operand} :
    ∀ {addr off : Nat} {a₂ after : Alloc} {code : Flat.Stmt} {cont : Flat.Stmt → M Flat.Stmt},
      let pub := ((SlotSet.ofDest (.mem addr off)).or (.ofOp a)).or (.ofOp b)
      let pub' := (pub.add a₂.nextSlot).add (a₂.nextSlot + 1)
      let limit := ty.size .w64 - 1
      Operand.readsIn pub a → Operand.readsIn pub b →
      (match op with
        | .add =>
          pure (seqs [.bin a₂.nextSlot .add a b,
            if limit + 1 = 2 ^ Width.w64.bits then .bin (a₂.nextSlot + 1) .ult (.slot a₂.nextSlot) a
            else .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>= cont
        | .sub =>
          pure (seqs [.bin a₂.nextSlot .sub a b, .bin (a₂.nextSlot + 1) .ult a b]) >>= cont
        | .mul =>
          if limit + 1 = 2 ^ Width.w64.bits then do
            let q ← freshSlot
            let nz ← freshSlot
            pure (seqs [.bin a₂.nextSlot .mul a b, .bin q .udiv (.slot a₂.nextSlot) a,
              .bin (a₂.nextSlot + 1) .ne (.slot q) b, .bin nz .ne a (.imm 0),
              .bin (a₂.nextSlot + 1) .band (.slot (a₂.nextSlot + 1)) (.slot nz)]) >>= cont
          else
            pure (seqs [.bin a₂.nextSlot .mul a b,
              .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>= cont)
        { a₂ with nextSlot := a₂.nextSlot + 2 } = .ok (code, after) →
      ∃ comp a₆, SafeFlat pub comp pub' ∧ a₂.nextSlot + 2 ≤ a₆.nextSlot ∧
        cont comp a₆ = .ok (code, after) := by
  intro addr off a₂ after code cont pub pub' limit ha_r hb_r hlow
  have ha1 := Operand.readsIn_add a₂.nextSlot ha_r
  have hb1 := Operand.readsIn_add a₂.nextSlot hb_r
  cases op with
  | add =>
    refine ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) ?_, by
        dsimp only
        omega, mPure_bind_ok hlow⟩
    split
    · exact SafeFlatBr.bin_pub (by simp) ha1
    · exact SafeFlatBr.bin_pub (by simp) (by simp)
  | sub =>
    exact ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) (SafeFlatBr.bin_pub ha1 hb1),
      by
        dsimp only
        omega, mPure_bind_ok hlow⟩
  | mul =>
    dsimp only at hlow
    split at hlow
    · have hq := freshSlot_bind_ok hlow
      have hnz := freshSlot_bind_ok hq
      refine ⟨_, _, (SafeFlatBr.seq (SafeFlatBr.bin_pub ha_r hb_r)
        (.seq (SafeFlatBr.bin_pub (by simp) ha1)
          (.seq (SafeFlatBr.bin_pub (by simp) (Operand.readsIn_add _ hb1))
            (.seq (SafeFlatBr.bin_pub (Operand.readsIn_add _ (Operand.readsIn_add _ ha1)) (by simp))
              (SafeFlatBr.bin_pub (by simp) (by simp)))))).weaken_post fun k hk =>
                hk.elim (fun h => .inl h) fun h =>
                  h.elim (fun h => .inr (.inr (.inr (.inr (.inl h)))))
                    fun h => .inr (.inr (.inr (.inr (.inr h)))), by
        dsimp only
        omega, mPure_bind_ok hnz⟩
    · exact ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) (SafeFlatBr.bin_pub (by simp) (by simp)),
        by
          dsimp only
          omega, mPure_bind_ok hlow⟩

/-- Safety of the checked-arithmetic memory-result tail (zero, branch on overflow, store/copy). -/
private theorem checked_mem_tail_safe {ty : Core.Scalar} {a b : Flat.Operand} {addr off : Nat} :
    ∀ {a₂ a₆ a₇ a₈ a₉ : Alloc} {comp zero cp : Flat.Stmt} {tw : Flat.Width},
      let pub := ((SlotSet.ofDest (.mem addr off)).or (.ofOp a)).or (.ofOp b)
      let pub' := (pub.add a₂.nextSlot).add (a₂.nextSlot + 1)
      pub.Bounded a₂.nextSlot → a₂.nextSlot + 2 ≤ a₆.nextSlot → SafeFlat pub comp pub' →
      zeroBytes Width.w64.bytes ((Ty.result .unit (.scalar ty)).size .w64) addr off a₆ =
        .ok (zero, a₇) →
      copy .w64 (.scalar ty) (.word (.slot a₂.nextSlot))
        (.mem addr (off + Layout.payloadOffset .w64
          (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil))))) a₈ = .ok (cp, a₉) →
      a₇ = a₈ →
      SafeFlat pub (seqs [comp, zero, .ite (.slot (a₂.nextSlot + 1))
        (.store tw (.slot addr) off (.imm 1)) (seqs [.store tw (.slot addr) off (.imm 0), cp])])
        ((pub'.clear (destWrites (.mem addr off)))) := by
  intro a₂ a₆ a₇ a₈ a₉ comp zero cp tw pub pub' hb ha₆_ge hcomp_sf hzero hcp ha78
  subst ha78
  have hb_pub' : pub'.Bounded a₆.nextSlot := SlotSet.bounded_mono
    (SlotSet.bounded_add (SlotSet.bounded_add hb (Nat.le_refl _)) (Nat.le_refl _)) ha₆_ge
  have haddr' : pub' addr := by simp [pub', pub]
  have hcp_sf := safe_copy (src := .word (.slot a₂.nextSlot))
    (SlotSet.bounded_mono hb_pub' (grows_zeroBytes' hzero).slots)
    (by rintro _ _ ⟨⟩) (fun _ _ h => by
      cases h
      exact haddr')
    (fun _ _ _ h _ => nomatch h) hcp
  exact .seq hcomp_sf (.seq (safe_zeroBytes haddr' (by simpa [show Width.w64.bytes = 8 by rfl] using hzero))
    (.ite (by simp [pub'])
      ((SafeFlatBr.store (show Operand.readsIn pub' (.slot addr) from haddr')).weaken_post
        fun _ h => h.1)
      (.seq (.store (show Operand.readsIn pub' (.slot addr) from haddr')) hcp_sf)))

/-- Leakage proof for checked arithmetic `.checked op ty lhs rhs`. -/
private theorem checked_sameLeak {pe : PairEnv} {op : CheckedOp} {ty : Core.Scalar} {lhs rhs : Atom} :
    SameLeakHyp pe (.checked op ty lhs rhs) := by
  intro _rt cells _ctOut low _chk st₁ st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂
    _hchk hlowOk hd _hnc
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩
  dsimp only at ct r₁ r₂ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  have hnw : ¬ (scope.width.bytes < ty.bytes scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨ll, hll, hlr_ex⟩ : ∃ ll, atomLabel cells lhs = .ok ll ∧
      ∃ lr, atomLabel cells rhs = .ok lr ∧ ll.isSecret = false ∧ lr.isSecret = false := by
    simp only [ctLowerOk] at hlowOk
    cases h1 : atomLabel cells lhs <;> cases h2 : atomLabel cells rhs <;> simp [h1, h2] at hlowOk
    exact ⟨_, rfl, _, rfl, hlowOk⟩
  obtain ⟨lr, hlr, hns⟩ := hlr_ex
  obtain ⟨r1, a₁, h1⟩ := mBind_ok (by
    simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    have hb := ctPub_bounded ct.inv₁.allocated hd
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq (safe_atomOperand hsw hb h1.1)
      (safe_atomOperand hsw (SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots) h2.1)))
  | mem addr off =>
    obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [memDest, hsw] using h2.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    have hlow₁ := freshSlot_bind_ok hmd.2
    have hlow := freshSlot_bind_ok hlow₁
    have ev₁ := r₁.eval
    have ev₂ := r₂.eval
    simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, rfl⟩ := ev₁
    obtain ⟨_, _, rfl⟩ := ev₂
    obtain ⟨_, ta⟩ := twoAtom_pub_reaches ct.tick hd h1.1 h2.1 hll hlr hns.1 hns.2 ha₁ hb₁
    obtain ⟨comp, a₆, hcompRest⟩ := checked_comp_safe ta.readsA ta.readsB hlow
    obtain ⟨hcomp_sf, ha₆_ge, hrest⟩ := hcompRest
    obtain ⟨zero, a₇, hzero⟩ := mBind_ok hrest
    obtain ⟨tw, a₈, hacc⟩ := mBind_ok hzero.2
    obtain ⟨cp, a₉, hcp⟩ := mBind_ok hacc.2
    obtain ⟨hcode, rfl⟩ := M.pure_ok.1 hcp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    have hrest_sf := checked_mem_tail_safe (tw := tw) ta.bounded ha₆_ge hcomp_sf hzero.1 hcp.1 rfl
    exact sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail ta.r₁₁ ta.r₂₁ hr₁ hr₂ ta.sl₁ fun hr₁ hr₂ =>
        SameLeak.seq_tail ta.r₁₂ ta.r₂₂ hr₁ hr₂ ta.sl₂ fun hr₁ hr₂ =>
          (hrest_sf.reaches ta.agree hr₁ hr₂).1
  | _ => exact (mRefuse_bind_ok (by simpa only [memDest] using h2.2)).elim

/-- Shared leakage core for `.read p`, used by both `read_sameLeak` and `refBound_sameLeak`. -/
private theorem read_core_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk p pl path st₁ st₂ fst₁ fst₂ v₁ v₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.read p) st₁ fst₁ ⟨.normal v₁, st₁.tick⟩ →
      OneRun pr.run₂ low chk (.read p) st₂ fst₂ ⟨.normal v₂, st₂.tick⟩ →
      viewPlace cells p = .ok pl → pl.index = false → p.resolve .w64 st₁ = some path →
      DestAgree low.before low.dest fst₁ fst₂ →
      (∀ {r mid a o g fst₁'}, resolvePlace low.scope p low.before = .ok (r, mid) →
        PlaceFound pr.run₁ low.scope low.before mid r { fst₁ with cost := fst₁.cost + 1 } fst₁' path →
        r.loc = .mem a o → low.dest = .pair g → a ≠ g) →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ := by
  intro low chk p pl path st₁ st₂ fst₁ fst₂ v₁ v₂ ct r₁ r₂ hvp hidx hp₁ hd hpair
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_read] using r₁.before.lowered)
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hres.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using r₁.before.typed)
  obtain ⟨_, _, pok⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres.1 hpty hvp hidx
    ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hd (grows_resolvePlace' hres.1)
    pok.found₁ pok.found₂ pok.memEq
  have hcp64 := hcp.1
  rw [hsw] at hcp64
  have hsf := safe_copy hb_pub
    (fun a o hs => by
      cases hloc : r.loc <;> simp [hloc, Loc.src, not_isWide_w64] at hs
      simp [hs.1])
    (fun _ _ h => by simp [h])
    (fun a o g hs hdg => by
      cases hloc : r.loc <;> simp [hloc, Loc.src, not_isWide_w64] at hs
      rw [hs.1] at hloc
      exact hpair hres.1 pok.found₁ hloc hdg)
    hcp64
  exact sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
    SameLeak.seq_tail (ct.reach₁ pok.found₁.reach) (ct.reach₂ pok.found₂.reach) hr₁ hr₂ pok.sameLeak
      fun hr₁ hr₂ => (hsf.reaches hag hr₁ hr₂).1

/-- Leakage proof for `.read p`. -/
private theorem read_sameLeak {pe : PairEnv} {p : Core.Place} : SameLeakHyp pe (.read p) := by
  intro _rt cells _ctOut low chk st₁ st₂ _fst₁ _fst₂ _out₁ _out₂ ct _rctx r₁ r₂ hchk _hl hd _hnc
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hpl_idx
  have ev₁ := r₁.eval
  have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁
  rename_i path₁
  cases hg₁ : st₁.get path₁ <;> simp [hg₁] at ev₁
  cases hp₂ : p.resolve .w64 st₂ <;> simp [hp₂] at ev₂
  rename_i path₂
  cases hg₂ : st₂.get path₂ <;> simp [hg₂] at ev₂
  subst ev₁ ev₂
  exact read_core_sameLeak ct r₁ r₂ (viewPlace_of_placeLabel' hpl) (by simpa using hpl_idx) hp₁ hd
    fun {r _ _ _ g _} hres pf₁ hloc hdg => by
      obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using r₁.before.typed)
      have hty_eq := resolvePlace_ty r₁.before.agrees p hres hpty
      have hfits := (r₁.before.dest pty (by
        have ht := r₁.before.typed
        simp only [Check.typeOf, hpty, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
        exact ht.symm)).fits
      rw [hdg] at hfits
      have ⟨_, _, hsp⟩ : ∃ ex el, pty = .slice ex el := by
        cases pty <;> first | exact ⟨_, _, rfl⟩ | simp [destFits, not_isWide_w64] at hfits
      subst hsp
      have hat := pf₁.at_
      rw [hloc] at hat
      obtain ⟨_, hh, hty_h⟩ := hat
      obtain ⟨_, _, hrest⟩ := ct.inv₁.pathValue hh
      obtain ⟨_, _, hrest2⟩ := hrest
      have enc := hrest2.1
      rw [hty_h.1, hty_eq] at enc
      simp [Ty.encodeIn] at enc

/-- Shared array-and-slice tail for `refBound_slice_sameLeak` once the base pointer slot is
established public. -/
private theorem refBound_slice_tail {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk ex p lo hi st₁ st₂ fst₁ fst₂ m₁₀ m₂₀ s out₁ out₂ r} {a₁ a₃ a₄ : Alloc}
      {c1 c2 bc l h bSlot bs} {el : Ty} {path v pub₄},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.slice ex p lo hi) st₁ fst₁ out₁ →
      OneRun pr.run₂ low chk (.slice ex p lo hi) st₂ fst₂ out₂ →
      PlaceOk pr low.scope low.before a₁ r p st₂.tick
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } m₁₀ m₂₀ path →
      TwoAtomOut pr a₁ a₃ low.dest c1 c2 l h m₁₀ m₂₀ s →
      bSlot < a₃.nextSlot → s.m₁₂.frame.slots bSlot = s.m₂₂.frame.slots bSlot →
      (do
        let (ac, ptr) ← indexAddr (.slot bs) l (el.size low.scope.width)
        let len ← freshSlot
        let pair ← freshSlot
        let _ ← freshSlot
        let c3 ← copy low.scope.width (.slice false el) (.pair pair) low.dest
        return seqs [.tick 1, r.code, c1, c2, bc, ac, .bin len .sub h l,
          .mov pair (.slot ptr), .mov (pair + 1) (.slot len), c3]) a₄ =
        .ok (low.code, low.after) →
      SafeFlat ((((SlotSet.ofDest low.dest).or (.ofOp l)).or (.ofOp h)).or (.ofSlot bSlot)) bc pub₄ →
      pub₄.Le ((((SlotSet.ofDest low.dest).or (.ofOp l)).or (.ofOp h)).or (.ofSlot bSlot)) →
      pub₄ bs → a₃.nextSlot ≤ a₄.nextSlot →
      out₁ = .value v st₁.tick → out₂ = .value v st₂.tick →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v', out₁ = .value v' st₁.tick ∧ out₂ = .value v' st₂.tick := by
  intro low chk ex p lo hi st₁ st₂ fst₁ fst₂ m₁₀ m₂₀ s out₁ out₂ r a₁ a₃ a₄ c1 c2 bc
    l h bSlot bs el path v pub₄ ct r₁ r₂ pok ta hb_lt hb_eq htail hbc hle_p34 hbs_p hle₃₄ hv₁ hv₂
  obtain ⟨rA, a₅, hac⟩ := mBind_ok htail
  rcases rA with ⟨ac, ptr⟩
  have hs1 := freshSlot_bind_ok hac.2
  have hs2 := freshSlot_bind_ok hs1
  obtain ⟨c3, a₉, hc3⟩ := mBind_ok (freshSlot_bind_ok hs2)
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hc3.2
  let pub₃ := (((SlotSet.ofDest low.dest).or (.ofOp l)).or (.ofOp h)).or (.ofSlot bSlot)
  have hb₃ : pub₃.Bounded a₃.nextSlot := fun k hk => hk.elim (ta.bounded k) fun heq => by
    subst heq
    exact hb_lt
  obtain ⟨hac_sf, _⟩ := safe_indexAddr (by simpa using hbs_p)
    (by cases l with | imm _ => trivial | slot sl => exact hle_p34 sl (by simp)) hac.1
  have hc3_64 : copy .w64 (.slice false el) (.pair (a₅.nextSlot + 1)) low.dest
      { a₅ with nextSlot := a₅.nextSlot + 3 } = .ok (c3, a₉) := by
    rw [← ct.inv₁.scopeWidth]
    simpa [Nat.add_assoc] using hc3.1
  have hle5 : a₃.nextSlot ≤ a₅.nextSlot := Nat.le_trans hle₃₄ (grows_indexAddr' hac.1).slots
  have hsf : SafeFlat pub₃ (seqs [bc, ac, .bin a₅.nextSlot .sub h l,
      .mov (a₅.nextSlot + 1) (.slot ptr), .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3])
      (pub₃.clear (destWrites low.dest)) :=
    .seq hbc (.seq (hac_sf.drop_add.weaken_post hle_p34)
      (.seq ((SafeFlatBr.bin_nvl rfl).drop hb₃ hle5)
        (.seq (SafeFlatBr.mov.drop hb₃ (by omega))
          (.seq (SafeFlatBr.mov.drop hb₃ (by omega))
            (safe_copy (SlotSet.bounded_mono hb₃ (by
                dsimp only
                omega))
              (by rintro _ _ ⟨⟩) (fun _ _ h' => by simp [h'])
              (by rintro _a _o _g ⟨⟩ _) hc3_64)))))
  have r₁v : OneRun pr.run₁ low chk (.slice ex p lo hi) st₁ fst₁ (.value v st₁.tick) := by
    rwa [← hv₁]
  have r₂v : OneRun pr.run₂ low chk (.slice ex p lo hi) st₂ fst₂ (.value v st₂.tick) := by
    rwa [← hv₂]
  refine ⟨sameLeak_tick_tail ct r₁v r₂v hcode.symm fun _ _ hr₁ hr₂ =>
    SameLeak.seq_tail (ct.reach₁ pok.found₁.reach) (ct.reach₂ pok.found₂.reach) hr₁ hr₂ pok.sameLeak
      fun hr₁ hr₂ =>
        SameLeak.seq_tail ta.r₁₁ ta.r₂₁ hr₁ hr₂ ta.sl₁ fun hr₁ hr₂ =>
          SameLeak.seq_tail ta.r₁₂ ta.r₂₂ hr₁ hr₂ ta.sl₂ fun hr₁ hr₂ =>
            (hsf.reaches (ta.agree.or (FrameAgree.ofSlot ta.agree.1 hb_eq)) hr₁ hr₂).1, v, hv₁, hv₂⟩

/-- Dispatch array vs slice base for `refBound_slice_sameLeak` after evaluating `p`, `lo`, `hi`. -/
private theorem refBound_slice_dispatch {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk ex p lo hi st₁ st₂ fst₁ fst₂ m₁₀ m₂₀ s out₁ out₂} {r : Resolved} {a₁ a₃ : Alloc}
      {c1 c2 l h lv hv path},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.slice ex p lo hi) st₁ fst₁ out₁ →
      OneRun pr.run₂ low chk (.slice ex p lo hi) st₂ fst₂ out₂ →
      PlaceOk pr low.scope low.before a₁ r p st₂.tick
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } m₁₀ m₂₀ path →
      TwoAtomOut pr a₁ a₃ low.dest c1 c2 l h m₁₀ m₂₀ s →
      Alloc.Grows low.before a₁ → Alloc.Grows a₁ a₃ →
      let cont : Flat.Stmt × Nat × Ty → M Flat.Stmt := fun base => do
        let (ac, ptr) ← indexAddr (.slot base.2.1) l (base.2.2.size low.scope.width)
        let len ← freshSlot
        let pair ← freshSlot
        let _ ← freshSlot
        let c3 ← copy low.scope.width (.slice false base.2.2) (.pair pair) low.dest
        return seqs [.tick 1, r.code, c1, c2, base.1, ac, .bin len .sub h l,
          .mov pair (.slot ptr), .mov (pair + 1) (.slot len), c3]
      (match r.ty, r.loc with
        | .arr elem _, .mem a o => do
          let b ← freshSlot
          pure (Flat.Stmt.bin b .add (.slot a) (.imm o), b, elem) >>= cont
        | .slice _ elem, .pair f => pure (Flat.Stmt.skip, f, elem) >>= cont
        | _, _ => Lower.refuse "a slice of a value that is not an array or a slice" >>= cont) a₃ =
        .ok (low.code, low.after) →
      (match st₁.get path with
       | some (.agg es) =>
         if lv ≤ hv ∧ hv ≤ es.length then some (.value (.slice path lv (hv - lv)) st₁.tick) else none
       | some (.slice arr s₀ len₀) =>
         if lv ≤ hv ∧ hv ≤ len₀ then some (.value (.slice arr (s₀ + lv) (hv - lv)) st₁.tick) else none
       | _ => none) = some out₁ →
      (match st₂.get path with
       | some (.agg es) =>
         if lv ≤ hv ∧ hv ≤ es.length then some (.value (.slice path lv (hv - lv)) st₂.tick) else none
       | some (.slice arr s₀ len₀) =>
         if lv ≤ hv ∧ hv ≤ len₀ then some (.value (.slice arr (s₀ + lv) (hv - lv)) st₂.tick) else none
       | _ => none) = some out₂ →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  intro low chk ex p lo hi st₁ st₂ fst₁ fst₂ m₁₀ m₂₀ s out₁ out₂ r a₁ a₃ c1 c2 l h lv hv path
    ct r₁ r₂ pok ta hg_r hg₁₂ cont htail ev₁ ev₂
  rcases r with ⟨rc, rloc, rty⟩
  cases rty with
  | arr elem n =>
    cases rloc with
    | mem a o =>
      obtain ⟨_, hh₁, hat₁⟩ := pok.found₁.at_
      obtain ⟨_, hh₂, hat₂⟩ := pok.found₂.at_
      obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ hat₁.1
      obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ hat₂.1
      simp only [gv₁, hl₁] at ev₁
      simp only [gv₂, hl₂] at ev₂
      split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
      rename_i hcond
      simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
      have ha_lt : a < a₁.nextSlot := (pok.found₁.below a (by simp [locSlots])).1
      have h1 := freshSlot_bind_ok htail
      have h2 := mPure_bind_ok h1
      exact refBound_slice_tail ct r₁ r₂ pok ta (bSlot := a)
        (Nat.lt_of_lt_of_le ha_lt hg₁₂.slots)
        (by
          rw [ta.of₁.slots _ ha_lt, ta.of₂.slots _ ha_lt]
          exact pok.memEq _ o rfl)
        h2 (SafeFlatBr.bin_pub (by simp) (by simp)) (SlotSet.le_add _) (by simp)
        (Nat.le_succ _) ev₁.symm ev₂.symm
    | _ => exact (mRefuse_bind_ok htail).elim
  | slice _ elem =>
    cases rloc with
    | pair f =>
      obtain ⟨hsel, c, hrest⟩ := pok.found₁.at_
      obtain ⟨hc₁, cplace, cty⟩ := hrest
      simp only [cellPlaceOf, Option.some.injEq] at cplace
      cases hg₁' : st₁.get path with
      | none => simp [hg₁'] at ev₁
      | some v₁ =>
        obtain ⟨_, _, hspo⟩ := slice_place_holds ct hsel hc₁ cplace.symm cty hg₁'
        obtain ⟨_, spo⟩ := hspo
        rw [spo.val₁] at hg₁'
        simp only [hg₁'] at ev₁
        simp only [spo.get₂] at ev₂
        split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
        rename_i hcond
        simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
        have hf_lt : f < low.before.nextSlot := (ct.inv₁.allocated.slots f (List.mem_flatMap.2
          ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2,
            by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
        exact refBound_slice_tail ct r₁ r₂ pok ta (bSlot := f)
          (Nat.lt_of_lt_of_le hf_lt (hg_r.trans hg₁₂).slots)
          (by
            rw [ta.of₁.slots _ (Nat.lt_of_lt_of_le hf_lt hg_r.slots),
              ta.of₂.slots _ (Nat.lt_of_lt_of_le hf_lt hg_r.slots),
              pok.found₁.fresh.slots _ hf_lt, pok.found₂.fresh.slots _ hf_lt]
            exact spo.slotEq)
          (mPure_bind_ok htail) .skip (fun _ h => h) (by simp)
          (Nat.le_refl _) ev₁.symm ev₂.symm
    | _ => exact (mRefuse_bind_ok htail).elim
  | _ => cases rloc <;> exact (mRefuse_bind_ok htail).elim

/-- Leakage proof for `.slice` bound in a `let`-binding (`refBound`). -/
private theorem refBound_slice_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk cell direct ex p lo hi pl st₁ st₂ fst₁ fst₂ out₁ out₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.slice ex p lo hi) st₁ fst₁ out₁ →
      OneRun pr.run₂ low chk (.slice ex p lo hi) st₂ fst₂ out₂ →
      refBound cells (.slice ex p lo hi) = some (.ok (cell, direct)) →
      placeLabel cells p = .ok pl → pl.index = false → DestAgree low.before low.dest fst₁ fst₂ →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  intro low chk cell direct ex p lo hi pl st₁ st₂ fst₁ fst₂ out₁ out₂
    ct r₁ r₂ hrb hpl hpi hd
  obtain ⟨_, _, hrb1⟩ := exBind_ok (by simpa only [refBound, Option.some.injEq] using hrb)
  obtain ⟨llo, hllo, hrb2⟩ := exBind_ok hrb1
  obtain ⟨lhi, hlhi, hrb3⟩ := exBind_ok hrb2
  split at hrb3
  · simp [LabelCheck.refuse] at hrb3
  rename_i hnb
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnb
  obtain ⟨r, a₁, hres⟩ := mBind_ok (by
    simpa only [lowerExp_slice, lowerSlice] using r₁.before.lowered)
  obtain ⟨rl, a₂, hl_ok⟩ := mBind_ok hres.2
  rcases rl with ⟨c1, l⟩
  obtain ⟨rh, a₃, hh_ok⟩ := mBind_ok hl_ok.2
  rcases rh with ⟨c2, h⟩
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using r₁.before.typed)
  obtain ⟨_, _, ht2⟩ := exBind_ok ht1
  obtain ⟨pty, hpty, _⟩ := exBind_ok ht2
  have ev₁ := r₁.eval
  have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁
  rename_i path
  cases hlo₁ : lo.evalScalar .w64 st₁.cells .usize <;> simp [hlo₁] at ev₁
  rename_i lv
  cases hhi₁ : hi.evalScalar .w64 st₁.cells .usize <;> simp [hhi₁] at ev₁
  rename_i hv
  obtain ⟨_, _, pok⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres.1 hpty
    (viewPlace_of_placeLabel' hpl) hpi ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
  have hp₂' : p.resolve .w64 st₂ = some path :=
    (Core.Place.resolve_addSteps _ st₂ 1 p).symm.trans pok.resolve₂
  have hlo₂ : lo.evalScalar .w64 st₂.cells .usize = some lv := by
    rw [← Rel.atom_scalar ct.rel hllo hnb.1, hlo₁]
  have hhi₂ : hi.evalScalar .w64 st₂.cells .usize = some hv := by
    rw [← Rel.atom_scalar ct.rel hlhi hnb.2, hhi₁]
  have hg_r := grows_resolvePlace' hres.1
  have hg₁₂ := (grows_atomOperand' hl_ok.1).trans (grows_atomOperand' hh_ok.1)
  obtain ⟨_, ta⟩ := twoAtom_pub_reaches
    (ct.tick.ofFresh hg_r pok.found₁.fresh pok.found₂.fresh)
    (DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
      (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hd hg_r pok.found₁.fresh pok.found₂.fresh)
    hl_ok.1 hh_ok.1 hllo hlhi hnb.1 hnb.2 hlo₁ hhi₁
  simp only [hp₂', hlo₂, hhi₂] at ev₂
  exact refBound_slice_dispatch ct r₁ r₂ pok ta hg_r hg₁₂ hh_ok.2 ev₁ ev₂

/-- Leakage proof for a `.read (.var idx)` reference binding in `refBound_sameLeak`. -/
private theorem refBound_read_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk idx c st₁ st₂ fst₁ fst₂ out₁ out₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.read (.var idx)) st₁ fst₁ out₁ →
      OneRun pr.run₂ low chk (.read (.var idx)) st₂ fst₂ out₂ →
      cells[idx]? = some c → c.ref = true → DestAgree low.before low.dest fst₁ fst₂ →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  intro low chk idx c st₁ st₂ fst₁ fst₂ out₁ out₂ ct r₁ r₂ hc href hd
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have hlt₁ : idx < st₁.cells.length := by
    rw [ct.rel.holds₁.length]
    exact hlt
  have hlt₂ : idx < st₂.cells.length := by
    rw [ct.rel.holds₂.length]
    exact hlt
  have ev₁ := r₁.eval
  have ev₂ := r₂.eval
  simp only [Exp.eval, Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
    ct.refAgree idx c hc href] at ev₁ ev₂
  cases hv : st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
  subst ev₁ ev₂
  refine ⟨read_core_sameLeak ct r₁ r₂ (pl := ⟨c.label, false, some (idx, [])⟩)
    (by simp [viewPlace, viewLabel, hc]) rfl (path := ⟨st₁.cells.length - 1 - idx, []⟩)
    (by simp [Core.Place.resolve, hlt₁]) hd fun {r _ a _ g _} hres _ hloc hdg => ?_, _, rfl, rfl⟩
  have hglt := hd.2 g hdg
  simp only [resolvePlace] at hres
  cases hv' : low.scope.vars[idx]? with
  | none => simp [hv', M.refuse_ok] at hres
  | some v =>
    simp only [hv'] at hres
    cases hh : v.home with
    | none =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 (by simpa only [hh] using hres)
      simp at hloc
    | slot _ =>
      rw [hh, ct.inv₁.scopeWidth] at hres
      simp only [not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hres
      cases hvt : v.ty <;>
        (obtain ⟨rfl, _⟩ := M.pure_ok.1 (by simpa only [hvt] using hres)
         simp at hloc)
    | frame _ =>
      have h1 := freshSlot_bind_ok (by
        simpa only [hh, Functor.map, Functor.mapConst, StateT.map] using hres)
      obtain ⟨rfl, _⟩ := M.pure_ok.1 h1
      simp at hloc
      omega

/-- Leakage proof for a `.borrow ex p` reference binding in `refBound_sameLeak`. -/
private theorem refBound_borrow_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk ex p pl st₁ st₂ fst₁ fst₂ out₁ out₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk (.borrow ex p) st₁ fst₁ out₁ →
      OneRun pr.run₂ low chk (.borrow ex p) st₂ fst₂ out₂ →
      placeLabel cells p = .ok pl → pl.index = false → DestAgree low.before low.dest fst₁ fst₂ →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  intro low chk ex p pl st₁ st₂ fst₁ fst₂ out₁ out₂ ct r₁ r₂ hpl hpi hd
  obtain ⟨r, mid, hres⟩ := mBind_ok (by
    simpa only [lowerExp_borrow, lowerBorrow] using r₁.before.lowered)
  have htail := hres.2
  cases hloc : r.loc <;> try exact (M.refuse_ok.1 (by simpa only [hloc] using htail)).elim
  rename_i a o
  obtain ⟨c, a₂, htd⟩ := mBind_ok (by simpa only [hloc] using htail)
  obtain ⟨hcode, _⟩ := M.pure_ok.1 htd.2
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using r₁.before.typed)
  have ev₁ := r₁.eval
  have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁
  rename_i path
  subst ev₁
  obtain ⟨_, _, pok⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres.1 hpty
    (viewPlace_of_placeLabel' hpl) hpi ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
  simp only [(Core.Place.resolve_addSteps _ st₂ 1 p).symm.trans pok.resolve₂,
    Option.map_some, Option.some.injEq] at ev₂
  subst ev₂
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hd (grows_resolvePlace' hres.1)
    pok.found₁ pok.found₂ pok.memEq
  have htd64 : Lower.toDest .w64 (.ref ex r.ty) low.dest
      (fun t => .bin t .add (.slot a) (.imm o)) mid = .ok (c, a₂) := by
    rw [← ct.inv₁.scopeWidth]
    exact htd.1
  have hsf := safe_toDest hb_pub (fun _ _ h => by simp [h]) (fun _ => SafeFlatBr.bin_nvl rfl) htd64
  exact ⟨sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
    SameLeak.seq_tail (ct.reach₁ pok.found₁.reach) (ct.reach₂ pok.found₂.reach) hr₁ hr₂ pok.sameLeak
      fun hr₁ hr₂ => (hsf.reaches hag hr₁ hr₂).1, _, rfl, rfl⟩

/-- Leakage proof for any reference-bound initializer (`refBound cells bound = some (.ok ...)`). -/
private theorem refBound_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {low chk cell direct bound st₁ st₂ fst₁ fst₂ out₁ out₂},
      CtInv pr cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      OneRun pr.run₁ low chk bound st₁ fst₁ out₁ → OneRun pr.run₂ low chk bound st₂ fst₂ out₂ →
      refBound cells bound = some (.ok (cell, direct)) →
      (∀ p, (bound = .borrow false p ∨ bound = .borrow true p ∨
        ∃ ex lo hi, bound = .slice ex p lo hi) →
        ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false) →
      DestAgree low.before low.dest fst₁ fst₂ →
      SameLeak pr.lctx₁ pr.lctx₂ low.code fst₁ fst₂ ∧
        ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  intro low chk cell direct bound st₁ st₂ fst₁ fst₂ out₁ out₂ ct r₁ r₂ hrb hidx_ok hd
  cases bound with
  | atom a =>
    cases a with
    | unit | lit _ _ => simp [refBound] at hrb
    | var idx =>
      simp only [refBound] at hrb
      cases hc : cells[idx]? with
      | none => simp [hc] at hrb
      | some c =>
        simp only [hc] at hrb
        split at hrb <;> simp at hrb
        rename_i href
        have ev₁ := r₁.eval
        have ev₂ := r₂.eval
        simp only [Exp.eval, Atom.eval, ct.refAgree idx c hc href] at ev₁ ev₂
        cases hv : st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
        subst ev₁ ev₂
        exact ⟨sameLeak_of_safeFlat ct r₁ r₂ hd (safe_atom_code ct r₁ hd), _, rfl, rfl⟩
  | read p =>
    cases p with
    | field _ _ | index _ _ | deref _ => simp [refBound] at hrb
    | var idx =>
      simp only [refBound] at hrb
      cases hc : cells[idx]? with
      | none => simp [hc] at hrb
      | some c =>
        simp only [hc] at hrb
        split at hrb <;> simp at hrb
        rename_i href
        exact refBound_read_sameLeak ct r₁ r₂ hc href hd
  | borrow ex p =>
    obtain ⟨pl, hpl, hpi⟩ := hidx_ok p (by cases ex <;> simp)
    exact refBound_borrow_sameLeak ct r₁ r₂ hpl hpi hd
  | slice ex p lo hi =>
    obtain ⟨pl, hpl, hpi⟩ := hidx_ok p (.inr (.inr ⟨ex, lo, hi, rfl⟩))
    exact refBound_slice_sameLeak ct r₁ r₂ hrb hpl hpi hd
  | _ => simp [refBound] at hrb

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

/-- Lowering a `HomeShape` preserves leakage and builds `HomePrep` across both runs. -/
private theorem homeShape_sameLeak {pr : PairRuns} {cells : List LabelCheck.Cell} :
    ∀ {scope a₀ a₁ nv hc hd st₁ st₂ fst₁ fst₂}, CtInv pr cells scope a₀ st₁ st₂ fst₁ fst₂ →
      HomeShape scope.width nv.ty a₀ nv.home hc hd a₁ →
      a₁.dataMax ≤ pr.run₁.dataBytes → a₁.dataMax ≤ pr.run₂.dataBytes →
      ∃ fstH₁ fstH₂, HomePrep pr scope a₀ a₁ nv hc hd fst₁ fst₂ fstH₁ fstH₂ := by
  intro scope a₀ a₁ nv hc hd st₁ st₂ fst₁ fst₂ ct shape fits₁ fits₂
  obtain ⟨fstH₁, h1⟩ := letHome ct.inv₁ shape fits₁
  obtain ⟨r₁, of₁, lh₁⟩ := h1
  obtain ⟨fstH₂, h2⟩ := letHome ct.inv₂ shape fits₂
  obtain ⟨r₂, of₂, lh₂⟩ := h2
  have hnc : DestNotCell pr scope hd := fun a o heq =>
    ⟨lh₁.dest.fresh.1 a (by simp [heq, destSlots]), lh₂.dest.fresh.1 a (by simp [heq, destSlots])⟩
  have r₁' := ct.reach₁ r₁
  have r₂' := ct.reach₂ r₂
  rcases nv with ⟨_, _, _⟩
  dsimp only at shape lh₁ lh₂
  cases shape with
  | none _ | slot _ _ =>
    exact ⟨fstH₁, fstH₂, r₁', r₂', (SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .skip
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂').1, of₁, of₂, lh₁, lh₂,
      DestAgree.nonMem (by simp) (by simp), hnc⟩
  | wide hwide =>
    exfalso
    rw [ct.inv₁.scopeWidth] at hwide
    exact absurd hwide (by simp [not_isWide_w64])
  | pair _ _ _ =>
    exact ⟨fstH₁, fstH₂, r₁', r₂', (SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .skip
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂').1,
      of₁, of₂, lh₁, lh₂, ⟨by rintro _ _ ⟨⟩, fun g hg => by
        cases hg
        dsimp only
        omega⟩, hnc⟩
  | frame _ a _ _ _ =>
    obtain ⟨sl, hag⟩ := SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .frameAddr
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂'
    exact ⟨fstH₁, fstH₂, r₁', r₂', sl, of₁, of₂, lh₁, lh₂,
      ⟨fun _ _ heq => by
        cases heq
        exact ⟨hag.2 a.nextSlot (by simp), by
          dsimp only
          omega⟩, by rintro _ ⟨⟩⟩, hnc⟩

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

/-- Paired result of preparing a fresh home and pre-charging `run.work` for an initializer `part`.
This is proof-only evidence returned by `prepIntoHome`. -/
private structure PrepHomeOut {pe e} (g : ExpCtx pe e) (part : Exp) (a₀ aPart aEnd : Alloc)
    (nv : Var) (hc partCode : Flat.Stmt) (hdH : Dest) (tyP : Option Ty) (liveP : List Nat)
    (outP₁ outP₂ : Core.Outcome) (s : PrepHomeStates) : Prop where
  /-- home setup evidence -/
  hp : HomePrep pe.toPairRuns g.low.scope a₀ aPart nv hc hdH
    { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } s.fstH₁ s.fstH₂
  /-- paired invariant ready to run `part` -/
  ctP : CtInv pe.toPairRuns g.cells g.low.scope aPart g.st₁.tick g.st₂.tick
    { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work }
    { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work }
  /-- first `OneRun` for `part` -/
  rP₁ : OneRun pe.run₁ ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩
    ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩ part g.st₁.tick
    { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work } outP₁
  /-- second `OneRun` for `part` -/
  rP₂ : OneRun pe.run₂ ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩
    ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩ part g.st₂.tick
    { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work } outP₂
  /-- first simulation finish for `part` -/
  fin₁ : Finish pe.run₁ g.low.scope aPart tyP hdH
    { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work } outP₁
    (Flat.exec pe.run₁.flat s.f₁P partCode { s.fstH₁ with cost := s.fstH₁.cost + pe.run₁.work })
  /-- second simulation finish for `part` -/
  fin₂ : Finish pe.run₂ g.low.scope aPart tyP hdH
    { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work } outP₂
    (Flat.exec pe.run₂.flat s.f₂P partCode { s.fstH₂ with cost := s.fstH₂.cost + pe.run₂.work })

/-- Set up a fresh home for `nv` and construct both `OneRun`s and `Finish`es for `part`. -/
private theorem prepIntoHome {pe e} (g : ExpCtx pe e) (hg : g.Ok) :
    ∀ {part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂},
      Alloc.Grows g.low.before a₀ → Alloc.Grows a₀ aPart →
      aPart.dataMax ≤ pe.run₁.dataBytes → aPart.dataMax ≤ pe.run₂.dataBytes →
      aEnd.dataMax ≤ pe.run₁.dataBytes → aEnd.dataMax ≤ pe.run₂.dataBytes →
      aEnd.work ≤ pe.run₁.work → aEnd.work ≤ pe.run₂.work →
      HomeShape g.low.scope.width nv.ty a₀ nv.home hc hdH aPart →
      lowerExp g.low.scope part hdH aPart = .ok (partCode, aEnd) →
      Check.typeOf g.chk.ctx part = .ok tyP → (∀ t', tyP = some t' → t' = nv.ty) →
      (∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans liveP part = .ok x) → SitesWithin part e →
      part.eval pe.run₁.core g.st₁.tick = some outP₁ →
      part.eval pe.run₂.core g.st₂.tick = some outP₂ →
      (∀ {run : Run .w64} {st : Core.State} v,
        v ∈ Borrow.NoAlias.visits run.core part st.tick →
        v ∈ Borrow.NoAlias.visits run.core e st) →
      ∃ s : PrepHomeStates,
        PrepHomeOut g part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂ s := by
  intro part a₀ aPart aEnd nv hc partCode hdH tyP liveP outP₁ outP₂
    g₀ gH fitsH₁ fitsH₂ fitsP₁ fitsP₂ workP₁ workP₂
    shape partOk typedP tyIs borrowP swP hev₁ hev₂ hv
  have ct₀ := hg.ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fstH₁, fstH₂, hp⟩ := homeShape_sameLeak ct₀ shape fitsH₁ fitsH₂
  have ctP := hg.ct.tick.update
    (((hp.of₁.inv ct₀.inv₁).realloc (ct₀.inv₁.allocated.grow gH)).withCost
      (cost := fstH₁.cost + pe.run₁.work)
      (by simpa [hp.of₁.cost, Core.State.tick] using charge_le hg.r₁.before.inv.cost (Nat.le_refl _)))
    (((hp.of₂.inv ct₀.inv₂).realloc (ct₀.inv₂.allocated.grow gH)).withCost
      (cost := fstH₂.cost + pe.run₂.work)
      (by simpa [hp.of₂.cost, Core.State.tick] using charge_le hg.r₂.before.inv.cost (Nat.le_refl _)))
    hg.ct.rel.tick hg.ct.tick.refAgree
  have rP₁ := hg.r₁.sub (low' := ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩)
    (chk' := ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩)
    partOk fitsP₁ workP₁ typedP borrowP hg.r₁.before.agrees swP ctP.inv₁
    (fun t' ht => by
      rw [tyIs t' ht]
      exact ⟨hp.lh₁.dest.1, hp.lh₁.dest.2, hp.lh₁.dest.3, hp.lh₁.dest.4⟩)
    hev₁ hv
  have rP₂ := hg.r₂.sub (low' := ⟨g.low.scope, hdH, aPart, aEnd, partCode⟩)
    (chk' := ⟨g.chk.ctx, tyP, g.chk.loans, liveP⟩)
    partOk fitsP₂ workP₂ typedP borrowP hg.r₂.before.agrees swP ctP.inv₂
    (fun t' ht => by
      rw [tyIs t' ht]
      exact ⟨hp.lh₂.dest.1, hp.lh₂.dest.2, hp.lh₂.dest.3, hp.lh₂.dest.4⟩)
    hev₂ hv
  obtain ⟨f₁P, fin₁P⟩ := rP₁.finish
  obtain ⟨f₂P, fin₂P⟩ := rP₂.finish
  exact ⟨⟨fstH₁, fstH₂, f₁P, f₂P⟩, hp, ctP, rP₁, rP₂, fin₁P, fin₂P⟩

/-- Normal-continuation stage of `seq_sameLeak` when `e₁` evaluates normally. -/
private theorem seq_normal_sameLeak {pe e₁ e₂} (g : ExpCtx pe (.seq e₁ e₂)) (hg : g.Ok) :
    ∀ {o₂' m₁ c₁ c₂ ty₁ st₁' st₂' v₁ v₂ f₁ f₂ rb},
      SameLeakHyp pe e₂ → Alloc.Grows g.low.before m₁ →
      lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after) →
      seqs [.tick 1, c₁, c₂] = g.low.code → Check.typeOf g.chk.ctx e₂ = .ok g.chk.ty →
      Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter e₂ = .ok rb →
      e₁.eval pe.run₁.core g.st₁.tick = some ⟨.normal v₁, st₁'⟩ →
      e₁.eval pe.run₂.core g.st₂.tick = some ⟨.normal v₂, st₂'⟩ →
      e₂.eval pe.run₁.core st₁' = some g.out₁ → e₂.eval pe.run₂.core st₂' = some g.out₂ →
      Finish pe.run₁ g.low.scope g.low.before ty₁ .none { g.fst₁ with cost := g.fst₁.cost + 1 }
        ⟨.normal v₁, st₁'⟩ (Flat.exec pe.run₁.flat f₁ c₁ { g.fst₁ with cost := g.fst₁.cost + 1 }) →
      Finish pe.run₂ g.low.scope g.low.before ty₁ .none { g.fst₂ with cost := g.fst₂.cost + 1 }
        ⟨.normal v₂, st₂'⟩ (Flat.exec pe.run₂.flat f₂ c₁ { g.fst₂ with cost := g.fst₂.cost + 1 }) →
      LabelSound.Rel pe.lctx₁.labels g.cells st₁' st₂' → RefAgree g.cells st₁' st₂' →
      SameLeak pe.lctx₁ pe.lctx₂ c₁
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = .ok o₂' →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = true → g.Goal := by
  intro o₂' m₁ c₁ c₂ ty₁ st₁' st₂' v₁ v₂ f₁ f₂ rb ih₂ g₁ h2 hcode hty₂ borrow₂ hev₁ hev₂
    ev₁ ev₂ fin₁ fin₂ hrel' href₁ sl₁ ho₂ hl₂
  obtain ⟨_, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨_, fn₂⟩ := finish_normal_inv fin₂
  have sw₂ : SitesWithin e₂ (.seq e₁ e₂) := by sites_within
  have hv₂ : ∀ {run : Run .w64} {st st' : Core.State} {v : Val},
      e₁.eval run.core st.tick = some ⟨.normal v, st'⟩ →
      ∀ x ∈ Borrow.NoAlias.visits run.core e₂ st',
        x ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st :=
    fun he _ mv => by
      rw [Borrow.NoAlias.visits.eq_def]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))
  have ct₂ := hg.ct.update (fn₁.inv.realloc (hg.ct.inv₁.allocated.grow g₁))
    (fn₂.inv.realloc (hg.ct.inv₂.allocated.grow g₁)) hrel' href₁
  obtain ⟨href₂, sl₂⟩ := ih₂ (low := ⟨g.low.scope, g.low.dest, m₁, g.low.after, c₂⟩) ct₂
    (hg.rctx.sub fun s sg m => sw₂.1 (s, sg) m)
    (hg.r₁.sub h2 hg.r₁.before.fits hg.r₁.before.workFits hty₂ ⟨_, borrow₂⟩ hg.r₁.before.agrees sw₂
      ct₂.inv₁ (fun t ht => ((hg.r₁.before.dest t ht).keep (Keeps.tick.then fn₁.keeps.weaken) g₁).1)
      ev₁ (hv₂ hev₁))
    (hg.r₂.sub h2 hg.r₂.before.fits hg.r₂.before.workFits hty₂ ⟨_, borrow₂⟩ hg.r₂.before.agrees sw₂
      ct₂.inv₂ (fun t ht => ((hg.r₂.before.dest t ht).keep (Keeps.tick.then fn₂.keeps.weaken) g₁).1)
      ev₂ (hv₂ hev₂))
    ho₂ hl₂ (destAgree_of_keeps hg.hd hg.hnc g₁ (Keeps.tick.then fn₁.keeps.weaken)
      (Keeps.tick.then fn₂.keeps.weaken) (by simp [destWrites])) hg.hnc
  exact ⟨href₂, by
    rw [← hcode]
    exact SameLeak.tick_seq (SameLeak.seq_normal (hg.ct.reach₁ ⟨f₁, fn₁.eq⟩)
      (hg.ct.reach₂ ⟨f₂, fn₂.eq⟩) sl₁ sl₂)⟩

/-- Extract `Check.typeOf ctx e₂ = .ok ty` from a normal `Finish` of `e₁` in `.seq e₁ e₂`. -/
private theorem seq_snd_typed {run : Run .w64} {scope : Lower.Scope} {before : Alloc} :
    ∀ {ctx e₁ e₂ ty₁ ty fst v₁ st₁' f₁ c₁},
      Check.typeOf ctx (.seq e₁ e₂) = .ok ty → Check.typeOf ctx e₁ = .ok ty₁ →
      Finish run scope before ty₁ .none fst ⟨.normal v₁, st₁'⟩ (Flat.exec run.flat f₁ c₁ fst) →
      Check.typeOf ctx e₂ = .ok ty := by
  intro ctx e₁ e₂ ty₁ ty fst v₁ st₁' f₁ c₁ hseq typed₁ fin₁
  obtain ⟨ty₁', typed₁', hseq_ty⟩ := exBind_ok (by simpa only [Check.typeOf] using hseq)
  rw [typed₁, Except.ok.injEq] at typed₁'
  subst typed₁'
  obtain ⟨_, fn₁⟩ := finish_normal_inv fin₁
  have fin₁' := fin₁
  rw [fn₁.eq] at fin₁'
  obtain ⟨t₁, ht₁, _⟩ := fin₁'.2.1
  rw [ht₁] at hseq_ty
  dsimp only at hseq_ty
  split at hseq_ty
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hseq_ty
  exact hseq_ty

/-- Dispatch after `e₁` finishes in `.seq e₁ e₂` (either continuing to `e₂` or stopping). -/
private theorem seq_after_fst {pe e₁ e₂} (g : ExpCtx pe (.seq e₁ e₂)) (hg : g.Ok) :
    ∀ {o₁' o₂' m₁ c₁ c₂ ty₁ out₁' out₂' f₁ f₂ rb},
      SameLeakHyp pe e₂ → Alloc.Grows g.low.before m₁ →
      lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after) →
      seqs [.tick 1, c₁, c₂] = g.low.code → Check.typeOf g.chk.ctx e₁ = .ok ty₁ →
      Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter e₂ = .ok rb →
      e₁.eval pe.run₁.core g.st₁.tick = some out₁' →
      e₁.eval pe.run₂.core g.st₂.tick = some out₂' →
      Finish pe.run₁ g.low.scope g.low.before ty₁ .none { g.fst₁ with cost := g.fst₁.cost + 1 } out₁'
        (Flat.exec pe.run₁.flat f₁ c₁ { g.fst₁ with cost := g.fst₁.cost + 1 }) →
      Finish pe.run₂ g.low.scope g.low.before ty₁ .none { g.fst₂ with cost := g.fst₂.cost + 1 } out₂'
        (Flat.exec pe.run₂.flat f₂ c₁ { g.fst₂ with cost := g.fst₂.cost + 1 }) →
      LabelSound.Lock ⟨pe.lctx₁.labels, g.retTree⟩ g.cells o₁' out₁' out₂' →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₁ = .ok o₁' →
      RefAgree g.cells out₁'.state out₂'.state →
      SameLeak pe.lctx₁ pe.lctx₂ c₁
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = .ok o₂' →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = true → g.Goal := by
  intro o₁' o₂' m₁ c₁ c₂ ty₁ out₁' out₂' f₁ f₂ rb ih₂ g₁ h2 hcode typed₁ borrow₂ hev₁ hev₂
    fin₁ fin₂ hlk ho₁ href₁ sl₁ ho₂ hl₂
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  have hag := hlk.agree (ctCheck_exit_false' ho₁)
  rcases out₁' with ⟨sig₁, st₁'⟩
  rcases out₂' with ⟨sig₂, st₂'⟩
  cases sig₁ with
  | normal _ =>
    cases sig₂ with
    | normal _ =>
      exact seq_normal_sameLeak g hg ih₂ g₁ h2 hcode
        (seq_snd_typed hg.r₁.before.typed typed₁ fin₁) borrow₂ hev₁ hev₂ ev₁ ev₂ fin₁ fin₂
        hlk.rel href₁ sl₁ ho₂ hl₂
    | _ => simp [LabelSound.Agree] at hag
  | brk | cont | ret _ =>
    have hst := stop_sameLeak_of_lock (c₂ := c₂) hg.ct.ctx₁ hg.ct.ctx₂ hag (fun _ => by simp)
      ev₁ (by
        cases sig₂ with
        | normal _ => simp [LabelSound.Agree] at hag
        | brk | cont | ret _ => exact ev₂)
      fin₁ fin₂ href₁ sl₁
    exact ⟨hst.1, by
      rw [← hcode]
      exact SameLeak.tick_seq hst.2⟩

/-- Leakage proof for sequencing `.seq e₁ e₂`. -/
private theorem seq_sameLeak {pe : PairEnv} {e₁ e₂ : Exp}
    (ih₁ : SameLeakHyp pe e₁) (ih₂ : SameLeakHyp pe e₂) :
    SameLeakHyp pe (.seq e₁ e₂) := SameLeakHyp.ofCtx fun g hg => by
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
  have hv₁ : ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core e₁ st.tick →
      v ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st := fun _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)
  let low₁ : Lowered := ⟨g.low.scope, .none, g.low.before, m₁, c₁⟩
  let chk₁ : Checked :=
    ⟨g.chk.ctx, ty₁, g.chk.loans, g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx e₂⟩
  have r1₁ := hg.r₁.sub (low' := low₁) (chk' := chk₁) h1.1 (Nat.le_trans g₂.size hg.r₁.before.fits)
    (Nat.le_trans g₂.work hg.r₁.before.workFits) typed₁ ⟨_, borrow₁⟩ hg.r₁.before.agrees sw₁
    hg.r₁.before.inv.tick (fun _ _ => destOk_none) hev₁ hv₁
  have r1₂ := hg.r₂.sub (low' := low₁) (chk' := chk₁) h1.1 (Nat.le_trans g₂.size hg.r₂.before.fits)
    (Nat.le_trans g₂.work hg.r₂.before.workFits) typed₁ ⟨_, borrow₁⟩ hg.r₂.before.agrees sw₁
    hg.r₂.before.inv.tick (fun _ _ => destOk_none) hev₂ hv₁
  obtain ⟨href₁, sl₁⟩ := ih₁ (low := low₁) (chk := chk₁) hg.ct.tick
    (hg.rctx.sub fun s sg m => sw₁.1 (s, sg) m) r1₁ r1₂ ho₁ hlowOk.1
    (DestAgree.nonMem (by simp) (by simp)) (fun _ _ h => by cases h)
  obtain ⟨_, fin₁⟩ := r1₁.finish
  obtain ⟨_, fin₂⟩ := r1₂.finish
  have hlk := hg.rctx.lock ho₁ hg.ct.rel.tick r1₁.typed r1₂.typed
    (fun s sg m => sw₁.1 (s, sg) m) hev₁ hev₂
  exact seq_after_fst g hg ih₂ g₁ h2' hcode typed₁ borrow₂ hev₁ hev₂ fin₁ fin₂ hlk ho₁ href₁ sl₁
    ho₂ hlowOk.2

/-- Helper proving visit inclusion for either branch of `.ite cond tExp eExp`. -/
private theorem ite_branch_visits {run : Run .w64} {cond : Atom} {tExp eExp branch : Exp} :
    ∀ {st : Core.State} {b : Nat},
      run.core.width = .w64 → cond.evalScalar .w64 st.cells .bool = some b →
      (b = 0 ∧ branch = eExp ∨ b = 1 ∧ branch = tExp) →
      ∀ v ∈ Borrow.NoAlias.visits run.core branch st.tick,
        v ∈ Borrow.NoAlias.visits run.core (.ite cond tExp eExp) st := by
  intro st b hw hc hb _ mv
  rw [Borrow.NoAlias.visits.eq_def]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact List.mem_cons_of_mem _ (by simp [hw, hc, mv])

/-- Branch dispatch for `.ite cond tExp eExp` once the public boolean `b` is evaluated. -/
private theorem ite_branch_sameLeak {pe cond tExp eExp}
    (g : ExpCtx pe (.ite cond tExp eExp)) (hg : g.Ok) :
    ∀ {b m₁ m₂ cC tc ec op tyT tyE fst₁' fst₂' oT oE rT rE},
      SameLeakHyp pe tExp → SameLeakHyp pe eExp →
      Alloc.Grows g.low.before m₁ → Alloc.Grows m₁ m₂ → Alloc.Grows m₂ g.low.after →
      lowerExp g.low.scope tExp g.low.dest m₁ = .ok (tc, m₂) →
      lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after) →
      seqs [.tick 1, cC, .ite op tc ec] = g.low.code →
      Check.typeOf g.chk.ctx tExp = .ok tyT → Check.typeOf g.chk.ctx eExp = .ok tyE →
      (∀ t, tyT = some t → g.chk.ty = some t) → (∀ t, tyE = some t → g.chk.ty = some t) →
      Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter tExp = .ok rT →
      Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter eExp = .ok rE →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false tExp = .ok oT →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false eExp = .ok oE →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false tExp = true →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false eExp = true →
      cond.evalScalar .w64 g.st₁.cells .bool = some b →
      cond.evalScalar .w64 g.st₂.cells .bool = some b →
      AtomPubOut pe.toPairRuns g.low.before cond cC op .bool b g.st₂.tick
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 }
        fst₁' fst₂' → g.Goal := by
  intro b m₁ m₂ cC tc ec op tyT tyE fst₁' fst₂' oT oE rT rE ihT ihE gC gT gE hT hE hcode
    typedT typedE bothT bothE bT bE hoT hoE hlT hlE hc₁ hc₂ aout
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth, hg.ct.inv₂.runOk.coreWidth, hc₁, hc₂] at ev₁ ev₂
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨href, slE⟩ := runBranch g hg (gC.trans gT) (Alloc.Grows.refl _)
      aout.fresh₁ aout.fresh₂ ihE hE typedE bothE ⟨_, bE⟩ (by sites_within)
      ev₁ ev₂ (ite_branch_visits hg.ct.inv₁.runOk.coreWidth hc₁ (.inl ⟨rfl, rfl⟩))
      (ite_branch_visits hg.ct.inv₂.runOk.coreWidth hc₂ (.inl ⟨rfl, rfl⟩)) hoE hlE
    exact ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.reach₁ aout.reach₂ aout.sameLeak
        (SameLeak.ite_false (by
            rw [aout.word₁]
            decide)
          (by
            rw [aout.word₂]
            decide) slE))⟩
  · have hb1 : b = 1 := by
      have := hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hc₁)
      simp [Scalar.size] at this
      omega
    subst hb1
    obtain ⟨href, slT⟩ := runBranch g hg gC gE aout.fresh₁ aout.fresh₂
      ihT hT typedT bothT ⟨_, bT⟩ (by sites_within)
      ev₁ ev₂ (ite_branch_visits hg.ct.inv₁.runOk.coreWidth hc₁ (.inr ⟨rfl, rfl⟩))
      (ite_branch_visits hg.ct.inv₂.runOk.coreWidth hc₂ (.inr ⟨rfl, rfl⟩)) hoT hlT
    exact ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.reach₁ aout.reach₂ aout.sameLeak
        (SameLeak.ite_true (by
            rw [aout.word₁]
            decide)
          (by
            rw [aout.word₂]
            decide) slT))⟩

/-- Leakage proof for conditionals `.ite cond tExp eExp`. -/
private theorem ite_sameLeak {pe : PairEnv} {cond : Atom} {tExp eExp : Exp}
    (ihT : SameLeakHyp pe tExp) (ihE : SameLeakHyp pe eExp) :
    SameLeakHyp pe (.ite cond tExp eExp) := SameLeakHyp.ofCtx fun g hg => by
  obtain ⟨rC, m₁, hC⟩ := mBind_ok (by simpa only [lowerExp_ite] using hg.r₁.before.lowered)
  rcases rC with ⟨_, op⟩
  obtain ⟨tc, m₂, hT⟩ := mBind_ok hC.2
  obtain ⟨ec, aE, hE⟩ := mBind_ok hT.2
  obtain ⟨hcode, haE⟩ := M.pure_ok.1 hE.2
  have hE' : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after) := by
    rw [← haE]
    exact hE.1
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨_, typedT, ht2⟩ := exBind_ok ht1
  obtain ⟨_, typedE, joined⟩ := exBind_ok ht2
  have both := join_some joined
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, bT, hb2⟩ := exBind_ok hb1
  obtain ⟨_, bE, _⟩ := exBind_ok hb2
  obtain ⟨lc, hlc, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨_, hoT, hchk2⟩ := exBind_ok hchk
  obtain ⟨_, hoE, _⟩ := exBind_ok hchk2
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := hg.r₁.eval
  simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth] at ev₁
  cases hc₁ : cond.evalScalar .w64 g.st₁.cells .bool <;> simp [hc₁] at ev₁
  rename_i b
  have hlc0 : lc.isSecret = false := Bool.eq_false_iff.2 hns
  have hc₂ : cond.evalScalar .w64 g.st₂.cells .bool = some b := by
    rw [← Rel.atom_scalar hg.ct.rel hlc hlc0, hc₁]
  obtain ⟨_, _, aout⟩ := atomOperand_pub_eq hg.ct.tick hC.1 hlc hlc0 (Atom.evalScalar_eval hc₁)
  exact ite_branch_sameLeak g hg ihT ihE (grows_atomOperand' hC.1) (grows_lowerExp' hT.1)
    (grows_lowerExp' hE') hT.1 hE' hcode typedT typedE both.1 both.2 bT bE hoT hoE
    hlowOk.1 hlowOk.2 hc₁ hc₂ aout

/-- `SafeFlat` for the final copy statement `cc` in an assignment `.assign p rhs`. -/
private theorem assign_copy_safe {pr : PairRuns} {scope : Lower.Scope} :
    ∀ {a₀ a₁ a₂ a₃ a₄ a₅ t home cc td ts r st₁ fst₁ fstH₁ fstR₁ fstP₁ fstP₂ path},
      Inv pr.run₁ scope a₀ st₁ fst₁ → Alloc.Grows a₀ a₁ →
      TempSrc scope.width t td ts →
      LetHome pr.run₁ scope a₁ a₂ ⟨t, home, true⟩ td fstH₁ →
      PlaceFound pr.run₁ scope a₃ a₄ r fstR₁ fstP₁ path →
      DestAgree a₄ td fstP₁ fstP₂ →
      copy .w64 r.ty ts r.loc.dest a₄ = .ok (cc, a₅) →
      ∃ post, SafeFlat ((SlotSet.ofDest td).or (.ofLoc r.loc)) cc post := by
  intro a₀ a₁ a₂ a₃ a₄ a₅ t home cc td ts r st₁ fst₁ fstH₁ fstR₁ fstP₁ fstP₂ path
    inv₁ g₁ srcIs lh₁ found₁ hdP hcc64
  have hts_mem : ∀ a o, ts = .mem a o → td = .mem a o := fun a o hs => by
    rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
    rfl
  have hbP : ((SlotSet.ofDest td).or (.ofLoc r.loc)).Bounded a₄.nextSlot := fun k hk =>
    hk.elim (hdP.bounded k) fun h => by
      cases hloc : r.loc <;> simp [hloc] at h
      subst h
      exact (found₁.below _ (by simp [hloc, locSlots])).1
  exact ⟨_, safe_copy hbP (fun a o hs => by simp [hts_mem a o hs])
    (fun _ _ hdp => by
      cases hloc : r.loc <;> simp [hloc, Loc.dest] at hdp
      simp [hdp.1])
    (fun a o g hs hdp => by
      have ha_ge := lh₁.slotsAbove a (by simp [hts_mem a o hs, destSlots])
      cases hloc : r.loc <;> simp [hloc, Loc.dest] at hdp
      cases hdp
      have hat := found₁.at_
      rw [hloc] at hat
      obtain ⟨_, h1⟩ := hat
      obtain ⟨c', hc', h2⟩ := h1
      obtain ⟨cplace, _⟩ := h2
      simp only [cellPlaceOf, Option.some.injEq] at cplace
      have := (inv₁.allocated.slots g (List.mem_flatMap.2
        ⟨c', List.mem_of_getElem? (cellAt_index hc').2,
          by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
      have := g₁.slots
      omega) hcc64⟩

/-- Normal-continuation stage of `assign_sameLeak` once the right-hand side finishes normally. -/
private theorem assign_normal_sameLeak {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (hg : g.Ok) :
    ∀ {t home tyR a₁ a₂ a₃ a₄ tc c cc td ts r pl stR₁ stR₂ fstH₁ fstH₂ v₁ v₂ f₁R f₂R},
      Alloc.Grows g.low.before a₁ → Alloc.Grows a₁ a₂ → Alloc.Grows a₂ a₃ → Alloc.Grows a₃ a₄ →
      seqs [.tick 1, tc, c, r.code, cc] = g.low.code → Check.placeTy g.chk.ctx p = .ok t →
      TempSrc g.low.scope.width t td ts → resolvePlace g.low.scope p a₃ = .ok (r, a₄) →
      copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after) →
      placeLabel g.cells p = .ok pl → pl.index = false →
      HomePrep pe.toPairRuns g.low.scope a₁ a₂ ⟨t, home, true⟩ tc td
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } fstH₁ fstH₂ →
      Finish pe.run₁ g.low.scope a₂ tyR td fstH₁ ⟨.normal v₁, stR₁⟩
        (Flat.exec pe.run₁.flat f₁R c fstH₁) →
      Finish pe.run₂ g.low.scope a₂ tyR td fstH₂ ⟨.normal v₂, stR₂⟩
        (Flat.exec pe.run₂.flat f₂R c fstH₂) →
      LabelSound.Rel pe.lctx₁.labels g.cells stR₁ stR₂ → RefAgree g.cells stR₁ stR₂ →
      SameLeak pe.lctx₁ pe.lctx₂ c fstH₁ fstH₂ →
      (match p.resolve pe.run₁.core.width stR₁ with
       | some path => (stR₁.set path v₁).map (Outcome.value .unit)
       | none => none) = some g.out₁ →
      (match p.resolve pe.run₂.core.width stR₂ with
       | some path => (stR₂.set path v₂).map (Outcome.value .unit)
       | none => none) = some g.out₂ → g.Goal := by
  intro t home tyR a₁ a₂ a₃ a₄ tc c cc td ts r pl stR₁ stR₂ fstH₁ fstH₂ v₁ v₂ f₁R f₂R
    g₁ g₂ g₃ g₄ hcode typedP srcIs rOk ccOk hpl hpi hp fin₁R' fin₂R' hrelR hrefR slR ev₁ ev₂
  cases hp₁ : p.resolve pe.run₁.core.width stR₁ <;> simp [hp₁] at ev₁
  rename_i path
  obtain ⟨_, fn₁⟩ := finish_normal_inv fin₁R'
  obtain ⟨_, fn₂⟩ := finish_normal_inv fin₂R'
  have ctR' := hg.ct.update (fn₁.inv.realloc (hg.ct.inv₁.allocated.grow (g₁.trans (g₂.trans g₃))))
    (fn₂.inv.realloc (hg.ct.inv₂.allocated.grow (g₁.trans (g₂.trans g₃)))) hrelR hrefR
  have hp₁_w64 : p.resolve .w64 stR₁ = some path := by rwa [← hg.ct.inv₁.runOk.coreWidth]
  obtain ⟨fstP₁, fstP₂, pok⟩ := resolvePlace_sameLeak ctR' hg.r₁.before.agrees p rOk
    typedP (viewPlace_of_placeLabel' hpl) hpi hp₁_w64
  have hdP := (destAgree_of_keeps hp.hdA hp.hnc g₃ fn₁.keeps fn₂.keeps
    fun a o heq => by simp [heq, destWrites]).of_onlyFresh g₄ pok.found₁.fresh pok.found₂.fresh
  have hdaP := pok.found₁.fresh.dataAddr.trans (ctR'.dataAddrEq.trans pok.found₂.fresh.dataAddr.symm)
  have hagP : FrameAgree ((SlotSet.ofDest td).or (.ofLoc r.loc)) fstP₁ fstP₂ :=
    (hdP.frameAgree hdaP).or ⟨hdaP, fun _ hk => by
      cases hloc : r.loc <;> simp [hloc] at hk
      subst hk
      exact pok.memEq _ _ hloc⟩
  have hcc64 := ccOk
  rw [hg.ct.inv₁.scopeWidth] at hcc64
  obtain ⟨_, hcc_sf⟩ := assign_copy_safe hg.ct.inv₁ g₁ srcIs hp.lh₁ pok.found₁ hdP hcc64
  obtain ⟨st₁', hset₁, hout₁⟩ := ev₁
  have hp₂ : p.resolve pe.run₂.core.width stR₂ = some path := by
    rw [hg.ct.inv₂.runOk.coreWidth]
    exact pok.resolve₂
  simp only [hp₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨st₂', hset₂, hout₂⟩ := ev₂
  have r₁v : OneRun pe.run₁ g.low g.chk (.assign p rhs) g.st₁ g.fst₁ (.value .unit st₁') := by
    rw [hout₁]
    exact hg.r₁
  have r₂v : OneRun pe.run₂ g.low g.chk (.assign p rhs) g.st₂ g.fst₂ (.value .unit st₂') := by
    rw [hout₂]
    exact hg.r₂
  refine ⟨by
      rw [← hout₁, ← hout₂]
      exact hrefR.of_keepsRefs
        (set_keeps_refs hrelR.holds₁ (hrelR.holds₁.resolve hpl hp₁_w64) hset₁)
        (set_keeps_refs hrelR.holds₂ (hrelR.holds₂.resolve hpl pok.resolve₂) hset₂),
    sameLeak_tick_tail hg.ct r₁v r₂v hcode.symm fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail hp.r₁ hp.r₂ hr₁ hr₂ hp.sl fun hr₁ hr₂ =>
        SameLeak.seq_tail (hg.ct.reach₁ ⟨f₁R, fn₁.eq⟩) (hg.ct.reach₂ ⟨f₂R, fn₂.eq⟩)
          hr₁ hr₂ slR fun hr₁ hr₂ =>
            SameLeak.seq_tail (hg.ct.reach₁ pok.found₁.reach) (hg.ct.reach₂ pok.found₂.reach)
              hr₁ hr₂ pok.sameLeak fun hr₁ hr₂ => (hcc_sf.reaches hagP hr₁ hr₂).1⟩

/-- Dispatch after `rhs` finishes in `.assign p rhs` (normal store or early stop). -/
private theorem assign_after_rhs {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (hg : g.Ok) :
    ∀ {oR t home tyR a₁ a₂ a₃ a₄ tc c cc td ts r pl outR₁ outR₂ ps liveR},
      Alloc.Grows g.low.before a₁ → Alloc.Grows a₁ a₂ → Alloc.Grows a₂ a₃ → Alloc.Grows a₃ a₄ →
      seqs [.tick 1, tc, c, r.code, cc] = g.low.code → Check.placeTy g.chk.ctx p = .ok t →
      TempSrc g.low.scope.width t td ts → resolvePlace g.low.scope p a₃ = .ok (r, a₄) →
      copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after) →
      placeLabel g.cells p = .ok pl → pl.index = false →
      rhs.eval pe.run₁.core g.st₁.tick = some outR₁ →
      rhs.eval pe.run₂.core g.st₂.tick = some outR₂ →
      PrepHomeOut g rhs a₁ a₂ a₃ ⟨t, home, true⟩ tc c td tyR liveR outR₁ outR₂ ps →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false rhs = .ok oR →
      LabelSound.Lock ⟨pe.lctx₁.labels, g.retTree⟩ g.cells oR outR₁ outR₂ →
      RefAgree g.cells outR₁.state outR₂.state →
      SameLeak pe.lctx₁ pe.lctx₂ c
        { ps.fstH₁ with cost := ps.fstH₁.cost + pe.run₁.work }
        { ps.fstH₂ with cost := ps.fstH₂.cost + pe.run₂.work } → g.Goal := by
  intro oR t home tyR a₁ a₂ a₃ a₄ tc c cc td ts r pl outR₁ outR₂ ps liveR
    g₁ g₂ g₃ g₄ hcode typedP srcIs rOk ccOk hpl hpi hev₁ hev₂ po hoR hlk hrefR slR_c
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  have fin₁R' := finish_uncharge_exec po.fin₁
  have fin₂R' := finish_uncharge_exec po.fin₂
  have hag := hlk.agree (ctCheck_exit_false' hoR)
  rcases outR₁ with ⟨sig₁, stR₁⟩
  rcases outR₂ with ⟨sig₂, stR₂⟩
  cases sig₁ with
  | normal _ =>
    cases sig₂ with
    | normal _ =>
      exact assign_normal_sameLeak g hg g₁ g₂ g₃ g₄ hcode typedP srcIs rOk ccOk
        hpl hpi po.hp fin₁R' fin₂R' hlk.rel hrefR slR_c.uncharge ev₁ ev₂
    | _ => simp [LabelSound.Agree] at hag
  | brk | cont | ret _ =>
    have hst := stop_sameLeak_of_lock (c₂ := seqs [r.code, cc]) hg.ct.ctx₁ hg.ct.ctx₂ hag
      (fun _ => by simp) ev₁ (by
        cases sig₂ with
        | normal _ => simp [LabelSound.Agree] at hag
        | brk | cont | ret _ => exact ev₂)
      fin₁R' fin₂R' hrefR slR_c.uncharge
    exact ⟨hst.1, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal po.hp.r₁ po.hp.r₂ po.hp.sl hst.2)⟩

/-- Leakage proof for assignment `.assign p rhs`. -/
private theorem assign_sameLeak {pe : PairEnv} {p : Core.Place} {rhs : Exp}
    (ihR : SameLeakHyp pe rhs) : SameLeakHyp pe (.assign p rhs) := SameLeakHyp.ofCtx fun g hg => by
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
  obtain ⟨_, t, hta⟩ := typed_assign hg.r₁.before.typed
  obtain ⟨tyR, typedP, htb⟩ := hta
  obtain ⟨_, typedR, htc⟩ := htb
  obtain ⟨_, someR⟩ := htc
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
  have g₅ := grows_copy' ccOk'
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape (ty := t) (by
    rw [← resolvePlace_ty hg.r₁.before.agrees p r₀Ok.1 typedP]
    exact tempOk.1)
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : rhs.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  rename_i outR₁
  cases hev₂ : rhs.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i outR₂
  have swR : SitesWithin rhs (.assign p rhs) := by sites_within
  obtain ⟨_, po⟩ := prepIntoHome g hg g₁ g₂
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size hg.r₁.before.fits)
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size hg.r₂.before.fits)
    (Nat.le_trans (g₄.trans g₅).size hg.r₁.before.fits)
    (Nat.le_trans (g₄.trans g₅).size hg.r₂.before.fits)
    (Nat.le_trans (g₄.trans g₅).work hg.r₁.before.workFits)
    (Nat.le_trans (g₄.trans g₅).work hg.r₂.before.workFits)
    (nv := ⟨t, home, true⟩) shape cOk.1 typedR (fun t' ht => (someR t' ht).1) ⟨_, borrowR⟩ swR
    hev₁ hev₂ (fun _ mv => by
      rw [Borrow.NoAlias.visits.eq_def]
      exact List.mem_cons_of_mem _ mv)
  obtain ⟨hrefR, slR_c⟩ := ihR po.ctP (hg.rctx.sub fun s sg m => swR.1 (s, sg) m)
    po.rP₁ po.rP₂ hoR hg.hlow po.hp.hdA po.hp.hnc
  have hlk := hg.rctx.lock hoR hg.ct.rel.tick po.rP₁.typed po.rP₂.typed
    (fun s sg m => swR.1 (s, sg) m) hev₁ hev₂
  exact assign_after_rhs g hg g₁ g₂ g₃ g₄ hcode typedP srcIs rOk.1 ccOk'
    hpl (Bool.eq_false_iff.2 hi) hev₁ hev₂ po hoR hlk hrefR slR_c

/-- `retryLetTree` only raises labels, so `ValAgree` is preserved across retries. -/
private theorem letIn_retry_mono {f : LabelTree → LabelCheck.Result Out} :
    ∀ {n : Nat} {tr : LabelTree} {u₁ u₂ : Val},
      ValAgree tr u₁ u₂ → ValAgree (retryLetTree f n tr) u₁ u₂
  | 0, _, _, _, h => h
  | n + 1, tr, _, _, h => by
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
          · exact letIn_retry_mono (ValAgree.mono (LabelTree.le_raiseAt _ _ _) h)

/-- Unpack `ctCheck` and `ctLowerOk` for `.letIn ty bound body` when `refBound` succeeds. -/
private theorem letIn_refBound_ok {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell} :
    ∀ {ty bound body cell direct ctOut},
      refBound cells bound = some (.ok (cell, direct)) →
      LabelCheck.ctCheck lscope cells false (.letIn ty bound body) = .ok ctOut →
      ctLowerOk lscope cells false (.letIn ty bound body) = true →
      LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut ∧
        (∀ p, (bound = .borrow false p ∨ bound = .borrow true p ∨
          ∃ ex lo hi, bound = .slice ex p lo hi) →
          ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false) ∧
        ctLowerOk lscope (cell :: cells) false body = true := by
  intro ty bound body cell direct ctOut hrb hchk hlowOk
  have hchkBody : LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut := by
    simp only [LabelCheck.ctCheck, hrb, bind, Except.bind] at hchk
    cases hbd : LabelCheck.ctCheck lscope (cell :: cells) false body with
    | ok _ =>
      simp [unbind, hbd] at hchk
      rw [hchk]
    | error e =>
      cases e with
      | refuse _ => simp [unbind, hbd] at hchk
      | raise idx _ _ =>
        cases idx <;> (try cases direct) <;> simp [unbind, hbd, LabelCheck.refuse] at hchk
  refine ⟨hchkBody, ?_⟩
  cases bound with
  | borrow ex p | slice ex p _ _ =>
    cases ex <;> (
      dsimp only [ctLowerOk] at hlowOk
      rw [hrb] at hlowOk
      cases hpl : placeLabel cells p with
      | error _ => simp [hpl] at hlowOk
      | ok pl =>
        simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
        exact ⟨fun _ hp => by
          rcases hp with h | h | ⟨_, _, _, h⟩ <;> cases h <;> exact ⟨pl, hpl, hlowOk.1⟩, hlowOk.2⟩)
  | _ =>
    dsimp only [ctLowerOk] at hlowOk
    rw [hrb] at hlowOk
    exact ⟨(by rintro _ (h | h | ⟨_, _, _, h⟩) <;> cases h), hlowOk⟩

/-- Build the post-bound pushed-scope `Inv` and outer `Keeps` for `.letIn`. -/
private theorem letIn_bound_inv {run : Run .w64} {low : Lowered} {chk : Checked} :
    ∀ {ty bound body st stB fst fstH fstB out v aBound aBody aAfter boundCode bodyCode nv hdH tyB fB},
      OneRun run low chk (.letIn ty bound body) st fst out → nv.ty = ty →
      Alloc.Grows low.before aBound → Alloc.Grows aBound aBody → aAfter.dataMax ≤ run.dataBytes →
      OnlyFresh low.before { fst with cost := fst.cost + 1 } fstH →
      LetHome run low.scope low.before aBound nv hdH fstH →
      (∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (chk.ctx.push ty .local) body = .ok chk.ty) →
      lowerExp (low.scope.push nv) body low.dest aBody = .ok (bodyCode, aAfter) →
      (∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
        x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st) →
      Flat.exec run.flat fB boundCode fstH = .normal fstB →
      Finish run low.scope aBound tyB hdH { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
        (Flat.exec run.flat fB boundCode { fstH with cost := fstH.cost + run.work }) →
      Check.typeOf (chk.ctx.push nv.ty .local) body = .ok chk.ty ∧
        Inv run (low.scope.push nv) aBody (stB.push v) fstB ∧
        Keeps run low.scope low.before none .none fst fstB := by
  intro ty bound body st stB fst fstH fstB out v aBound aBody aAfter boundCode bodyCode nv hdH
    tyB fB r nvEq gH gB fitsAll ofH lh someB bodyOk hvB hfe finB
  have finU := finish_uncharge_exec finB
  rw [hfe] at finU
  obtain ⟨_, fn⟩ := finish_normal_inv finU
  obtain rfl := Flat.Outcome.normal.inj fn.eq
  have hfin_c : Finish run low.scope aBound tyB hdH
      { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
      ((Flat.Outcome.normal fstB).addCost run.work) := by
    have heq := (exec_addCost (width := Width.w64.bits) run.flat run.work fB boundCode fstH).trans
      (congrArg (Flat.Outcome.addCost run.work) hfe)
    rw [heq] at finB
    exact finB
  obtain ⟨hval, invAhead, _⟩ := hfin_c.2
  obtain ⟨t', ht', unitOk⟩ := hval
  obtain ⟨ht_eq, typedBody⟩ := someB t' ht'
  rw [ht_eq] at ht' unitOk
  have keeps : Keeps run low.scope low.before none .none fst fstB :=
    (Keeps.tick.then ofH.keeps).then (fn.keeps.fromFresh gH (fun n hn => lh.slotsAbove n hn)
      fun t cell ht hc s hs pos => by
        rw [ht'] at ht
        cases ht
        exact lh.bytesAbove cell (by simpa [nvEq, destCell] using hc) s hs pos)
  have fh := lh.fresh aBody gB (Nat.le_trans (grows_lowerExp' bodyOk).size fitsAll)
  subst nvEq
  exact ⟨typedBody, ((fn.inv.realloc r.before.inv.allocated).push (nv := nv) fh
    (lh.holds _ fstB v (fn.keeps.reads lh.dest) unitOk (fn.holds _ · ht'))
    ((Bool.and_eq_true _ _).mp (r.before.sound _ (hvB _ (visits_self _ _ _))).1).1).withCost
    (Nat.le_trans (by
      show fstB.cost ≤ fstB.cost + run.work
      omega) invAhead.cost), keeps⟩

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
  /-- allocator grows across `body` -/
  gBody : Alloc.Grows lc.aBody lc.aAfter
  /-- first run's data fits `aAfter` -/
  fits₁ : lc.aAfter.dataMax ≤ pe.run₁.dataBytes
  /-- second run's data fits `aAfter` -/
  fits₂ : lc.aAfter.dataMax ≤ pe.run₂.dataBytes
  /-- first run's work fits `aAfter` -/
  work₁ : lc.aAfter.work ≤ pe.run₁.work
  /-- second run's work fits `aAfter` -/
  work₂ : lc.aAfter.work ≤ pe.run₂.work
  /-- typing of `body` once `bound` produces a value -/
  someB : ∀ t', lc.tyB = some t' →
    t' = ty ∧ Check.typeOf (lc.g.chk.ctx.push ty .local) body = .ok lc.g.chk.ty
  /-- borrow-checking succeeds for `body` -/
  borrowBody : ∃ rB, Borrow.borrowExp (lc.g.chk.ctx.push ty .local) lc.loansB
    lc.g.chk.liveAfter body = .ok rB
  /-- lowered `body` code -/
  bodyOk : lowerExp (lc.g.low.scope.push ⟨ty, lc.vhome, true⟩) body lc.g.low.dest lc.aBody =
    .ok (lc.bodyCode, lc.aAfter)
  /-- first Core evaluation of `bound` -/
  hev₁ : bound.eval pe.run₁.core lc.g.st₁.tick = some lc.outB₁
  /-- second Core evaluation of `bound` -/
  hev₂ : bound.eval pe.run₂.core lc.g.st₂.tick = some lc.outB₂
  /-- prepared home and initializer runs from `prepIntoHome` -/
  po : PrepHomeOut lc.g bound lc.g.low.before lc.aBound lc.aBody ⟨ty, lc.vhome, true⟩
    lc.hc lc.boundCode lc.hdH lc.tyB
    (lc.g.chk.liveAfter ++ Borrow.usedLevels (lc.g.chk.ctx.push ty .local) body)
    lc.outB₁ lc.outB₂ lc.ps

/-- Run the body stage of `.letIn ty bound body` once the initializer has finished normally. -/
private theorem letIn_runBody {pe ty bound body} (lc : LetCtx pe ty bound body) (hlc : lc.Ok) :
    ∀ {cell stB₁ stB₂ v₁ v₂ fstB₁ fstB₂ ctOutBody},
      lc.outB₁ = ⟨.normal v₁, stB₁⟩ → lc.outB₂ = ⟨.normal v₂, stB₂⟩ →
      Flat.exec pe.run₁.flat lc.ps.f₁P lc.boundCode lc.ps.fstH₁ = .normal fstB₁ →
      Flat.exec pe.run₂.flat lc.ps.f₂P lc.boundCode lc.ps.fstH₂ = .normal fstB₂ →
      SameLeak pe.lctx₁ pe.lctx₂ lc.boundCode lc.ps.fstH₁ lc.ps.fstH₂ →
      LabelSound.Rel pe.lctx₁.labels (cell :: lc.g.cells) (stB₁.push v₁) (stB₂.push v₂) →
      RefAgree (cell :: lc.g.cells) (stB₁.push v₁) (stB₂.push v₂) →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩ (cell :: lc.g.cells) false body =
        .ok ctOutBody →
      ctLowerOk ⟨pe.lctx₁.labels, lc.g.retTree⟩ (cell :: lc.g.cells) false body = true →
      lc.g.Goal := by
  intro cell stB₁ stB₂ v₁ v₂ fstB₁ fstB₂ ctOutBody ho₁ ho₂ hfe₁ hfe₂ slB hrel' href'
    hchkBody hlowBody
  let nv : Var := ⟨ty, lc.vhome, true⟩
  have hev₁ := hlc.hev₁
  have hev₂ := hlc.hev₂
  have fin₁B := hlc.po.fin₁
  have fin₂B := hlc.po.fin₂
  rw [ho₁] at hev₁ fin₁B
  rw [ho₂] at hev₂ fin₂B
  have ev₁ := hlc.gok.r₁.eval
  have ev₂ := hlc.gok.r₂.eval
  simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  obtain ⟨outBody₁, evBody₁, hout₁⟩ := Option.map_eq_some_iff.1 ev₁
  obtain ⟨outBody₂, evBody₂, hout₂⟩ := Option.map_eq_some_iff.1 ev₂
  have swBody : SitesWithin body (.letIn ty bound body) := by sites_within
  have hvB : ∀ {run : Run .w64} {st stB : Core.State} {v : Val},
      bound.eval run.core st.tick = some ⟨.normal v, stB⟩ →
      ∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
        x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st :=
    fun he _ mv => by
      rw [Borrow.NoAlias.visits.eq_def]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))
  obtain ⟨typedBody, invPush₁, keeps₁⟩ :=
    letIn_bound_inv hlc.gok.r₁ rfl hlc.gH hlc.gB hlc.fits₁ hlc.po.hp.of₁ hlc.po.hp.lh₁
      hlc.someB hlc.bodyOk (hvB hev₁) hfe₁ fin₁B
  obtain ⟨_, invPush₂, keeps₂⟩ :=
    letIn_bound_inv hlc.gok.r₂ rfl hlc.gH hlc.gB hlc.fits₂ hlc.po.hp.of₂ hlc.po.hp.lh₂
      hlc.someB hlc.bodyOk (hvB hev₂) hfe₂ fin₂B
  have fh₁ := hlc.po.hp.lh₁.fresh lc.aBody hlc.gB (Nat.le_trans hlc.gBody.size hlc.fits₁)
  have fh₂ := hlc.po.hp.lh₂.fresh lc.aBody hlc.gB (Nat.le_trans hlc.gBody.size hlc.fits₂)
  obtain ⟨hrefBody, slBody⟩ := hlc.ihBody
    (low := ⟨lc.g.low.scope.push nv, lc.g.low.dest, lc.aBody, lc.aAfter, lc.bodyCode⟩)
    (hlc.gok.ct.update invPush₁ invPush₂ hrel' href')
    (hlc.gok.rctx.sub fun _ _ m => by simp [Lower.callSites, m])
    (pushVar_oneRun hlc.gok.r₁ fh₁ keeps₁ invPush₁ (hlc.gok.r₁.before.agrees.push nv.ty nv.home (by simp))
      hlc.fits₁ hlc.work₁ hlc.bodyOk typedBody (fun _ h => h) hlc.borrowBody swBody evBody₁ (hvB hev₁))
    (pushVar_oneRun hlc.gok.r₂ fh₂ keeps₂ invPush₂ (hlc.gok.r₂.before.agrees.push nv.ty nv.home (by simp))
      hlc.fits₂ hlc.work₂ hlc.bodyOk typedBody (fun _ h => h) hlc.borrowBody swBody evBody₂ (hvB hev₂))
    hchkBody hlowBody (destAgree_of_keeps hlc.gok.hd hlc.gok.hnc fh₁.grows keeps₁ keeps₂ (by simp [destWrites]))
    (destNotCell_push hlc.gok.hd hlc.gok.hnc fh₁ fh₂)
  exact ⟨by
      rw [← hout₁, ← hout₂]
      exact hrefBody.pop,
    by
      rw [← hlc.hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal hlc.po.hp.r₁ hlc.po.hp.r₂ hlc.po.hp.sl
        (SameLeak.seq_normal (hlc.gok.ct.reach₁ ⟨lc.ps.f₁P, hfe₁⟩)
          (hlc.gok.ct.reach₂ ⟨lc.ps.f₂P, hfe₂⟩) slB slBody))⟩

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

/-- Leakage proof for `.letIn ty bound body` in the `refBound = none` (ref-free) branch. -/
private theorem letIn_free_branch {pe ty bound body} (lc : LetCtx pe ty bound body) (hlc : lc.Ok)
    (ihB : SameLeakHyp pe bound) (hrb : refBound lc.g.cells bound = none) : lc.g.Goal := by
  have hchk := hlc.gok.hchk
  have hlowOk := hlc.gok.hlow
  simp only [LabelCheck.ctCheck, hrb, ctLowerOk] at hchk hlowOk
  obtain ⟨ob, hob, hretry⟩ := bind_eq_ok hchk
  have hexit : ob.exit = false := ctCheck_exit_false' hob
  simp only [hob, hexit, Bool.or_false, Bool.and_eq_true] at hretry hlowOk
  obtain ⟨_, hretry', _⟩ := bind_eq_ok hretry
  have hswB : ∀ s sg, (s, sg) ∈ Lower.callSites bound →
      (s, sg) ∈ Lower.callSites (.letIn ty bound body) := fun _ _ m => by simp [callSites, m]
  obtain ⟨hrefB, slB_c⟩ := ihB hlc.po.ctP (hlc.gok.rctx.sub hswB) hlc.po.rP₁ hlc.po.rP₂
    hob hlowOk.1 hlc.po.hp.hdA hlc.po.hp.hnc
  have hlk := hlc.gok.rctx.lock hob hlc.gok.ct.rel.tick hlc.po.rP₁.typed hlc.po.rP₂.typed
    hswB hlc.hev₁ hlc.hev₂
  have hag := hlk.agree hexit
  cases ho₁ : lc.outB₁ with | mk sig₁ stB₁ =>
  cases ho₂ : lc.outB₂ with | mk sig₂ stB₂ =>
  rw [ho₁, ho₂] at hag hrefB
  cases sig₁ with
  | normal v₁ =>
    cases sig₂ with
    | normal v₂ =>
      have fin₁ := finish_uncharge_exec hlc.po.fin₁
      have fin₂ := finish_uncharge_exec hlc.po.fin₂
      have hev₁ := hlc.hev₁
      have hev₂ := hlc.hev₂
      rw [ho₁] at fin₁ hev₁
      rw [ho₂] at fin₂ hev₂
      obtain ⟨_, fn₁⟩ := finish_normal_inv fin₁
      obtain ⟨_, fn₂⟩ := finish_normal_inv fin₂
      have hrf₁ : Borrow.NoAlias.refFree v₁ = true := by
        simpa [Signal.free] using (LabelSound.run hlc.gok.rctx.envOk (ctCheck_implies_check' hob)
          hlc.gok.ct.rel.tick.holds₁ (eval_of_coreEq hlc.gok.rctx.env₁ hev₁)).free
      have hrf₂ : Borrow.NoAlias.refFree v₂ = true := by
        simpa [Signal.free] using (LabelSound.run hlc.gok.rctx.envOk (ctCheck_implies_check' hob)
          hlc.gok.ct.rel.tick.holds₂ (eval_of_coreEq hlc.gok.rctx.env₂ hev₂)).free
      exact letIn_runBody lc hlc ho₁ ho₂ fn₁.eq fn₂.eq slB_c.uncharge
        (LabelSound.Rel.push_free (by simpa [ho₁, ho₂] using hlk.rel) hrf₁ hrf₂ (letIn_retry_mono hag))
        (refAgree_push_nonref hrefB) (retryLetTree_ok hretry') hlowOk.2
    | _ => simp [LabelSound.Agree] at hag
  | brk | cont | ret _ =>
    have ev₁ := hlc.gok.r₁.eval
    have ev₂ := hlc.gok.r₂.eval
    have fin₁ := finish_uncharge_exec hlc.po.fin₁
    have fin₂ := finish_uncharge_exec hlc.po.fin₂
    rw [ho₁] at fin₁
    rw [ho₂] at fin₂
    simp only [Exp.eval, hlc.hev₁, hlc.hev₂, ho₁, ho₂] at ev₁ ev₂
    have hst := stop_sameLeak_of_lock (c₂ := lc.bodyCode) hlc.gok.ct.ctx₁ hlc.gok.ct.ctx₂ hag
      (fun _ => by simp) ev₁ (by
        cases sig₂ with
        | normal _ => simp [LabelSound.Agree] at hag
        | brk | cont | ret _ => exact ev₂)
      fin₁ fin₂ hrefB slB_c.uncharge
    exact ⟨hst.1, by
      rw [← hlc.hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal hlc.po.hp.r₁ hlc.po.hp.r₂ hlc.po.hp.sl hst.2)⟩

/-- Leakage proof for `.letIn ty bound body` in the `refBound = some (.ok ...)` branch. -/
private theorem letIn_refBound_branch {pe ty bound body} (lc : LetCtx pe ty bound body)
    (hlc : lc.Ok) {cell direct} (hrb : refBound lc.g.cells bound = some (.ok (cell, direct))) :
    lc.g.Goal := by
  obtain ⟨hchkBody, hidx_ok, hlowBody⟩ := letIn_refBound_ok hrb hlc.gok.hchk hlc.gok.hlow
  obtain ⟨slB_c, href_v⟩ := refBound_sameLeak hlc.po.ctP hlc.po.rP₁ hlc.po.rP₂ hrb hidx_ok hlc.po.hp.hdA
  obtain ⟨v, hv₁, hv₂⟩ := href_v
  have fin₁ := finish_uncharge_exec hlc.po.fin₁
  have fin₂ := finish_uncharge_exec hlc.po.fin₂
  have hev₁ := hlc.hev₁
  have hev₂ := hlc.hev₂
  rw [hv₁] at fin₁ hev₁
  rw [hv₂] at fin₂ hev₂
  obtain ⟨_, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨_, fn₂⟩ := finish_normal_inv fin₂
  obtain ⟨_, h1, top₁⟩ := LabelSound.refBound_run hrb hlc.gok.ct.tick.rel.holds₁ hev₁
  obtain ⟨_, h2, top₂⟩ := LabelSound.refBound_run hrb hlc.gok.ct.tick.rel.holds₂ hev₂
  cases h1
  cases h2
  exact letIn_runBody lc hlc hv₁ hv₂ fn₁.eq fn₂.eq slB_c.uncharge
    (LabelSound.Rel.push hlc.gok.ct.tick.tick.rel top₁ top₂ (fun _ _ => rfl)
      (fun _ => ValAgree.refl _ _)
      fun _a _b _c _d _e _f h1 h2 => by
        rw [h1] at h2
        cases h2
        rfl)
    (fun idx c hc href => by
      cases idx with
      | zero => simp [Core.State.push]
      | succ k => exact hlc.gok.ct.refAgree k c hc href)
    hchkBody hlowBody

/-- Leakage proof for `.letIn ty bound body`. -/
private theorem letIn_sameLeak {pe : PairEnv} {ty : Ty} {bound body : Exp}
    (ihB : SameLeakHyp pe bound) (ihBody : SameLeakHyp pe body) :
    SameLeakHyp pe (.letIn ty bound body) := SameLeakHyp.ofCtx fun g hg => by
  obtain ⟨_, inner, hafter⟩ := withinScope_ok (by
    simpa only [lowerExp_letIn] using hg.r₁.before.lowered)
  obtain ⟨vhome, _, homeOk⟩ := mBind_ok inner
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
  obtain ⟨tyB, htl⟩ := typed_let hg.r₁.before.typed
  obtain ⟨typedB, _, someB⟩ := htl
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
  obtain ⟨ps, po⟩ := prepIntoHome g hg (Alloc.Grows.refl _) gH
    (Nat.le_trans (gB.trans gBody).size fitsAll₁) (Nat.le_trans (gB.trans gBody).size fitsAll₂)
    (Nat.le_trans gBody.size fitsAll₁) (Nat.le_trans gBody.size fitsAll₂)
    (Nat.le_trans gBody.work workAll₁) (Nat.le_trans gBody.work workAll₂)
    (nv := ⟨ty, vhome, true⟩) (homeShape homeOk.1 destOk.1) boundOk.1 typedB
    (fun t' ht => (someB t' ht).1) ⟨_, borrowB⟩ swB hev₁ hev₂ (fun _ mv => by
      rw [Borrow.NoAlias.visits.eq_def]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ mv))
  let lc : LetCtx pe ty bound body :=
    ⟨g, aBound, aBody, aAfter, hc, boundCode, bodyCode, vhome, hdH, tyB, outB₁, outB₂, ps,
      loansB.map (fun x => { holder := (g.chk.ctx.push ty .local).vars.length - 1, target := x }) ++
        g.chk.loans⟩
  have hlc : lc.Ok :=
    ⟨hg, ihBody, hcode, gH, gB, gBody, fitsAll₁, fitsAll₂, workAll₁, workAll₂,
      someB, ⟨_, borrowBody⟩, bodyOk.1, hev₁, hev₂, po⟩
  cases hrb : refBound g.cells bound with
  | some label =>
    cases label with
    | error _ =>
      have hk := hg.hchk
      simp [LabelCheck.ctCheck, hrb, bind, Except.bind] at hk
    | ok cd =>
      rcases cd with ⟨_, _⟩
      exact letIn_refBound_branch lc hlc hrb
  | none => exact letIn_free_branch lc hlc ihB hrb

/-! ## Multi-way branches: `switch` and `matchEnum` -/

/-- Structural induction hypothesis for `ExpList` arms in `switch` and `matchEnum`. -/
private def SameLeakArmsHyp (pe : PairEnv) : ExpList → Prop
  | .nil => True
  | .cons a rest => SameLeakHyp pe a ∧ SameLeakArmsHyp pe rest

/-- Project `SameLeakArmsHyp` to the `k`-th arm. -/
private theorem sameLeakArmsHyp_at {pe : PairEnv} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      SameLeakArmsHyp pe arms → armAt arms k = some arm → SameLeakHyp pe arm
  | .cons _ _, 0, _, h, a => by
    cases a
    exact h.1
  | .cons _ _, _ + 1, _, h, a => sameLeakArmsHyp_at h.2 a
  | .nil, _, _, _, a => by cases a

/-- Project `LabelCheck.ctCheckArms` to the `k`-th arm. -/
private theorem ctCheckArms_at {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {oa : Out},
      LabelCheck.ctCheckArms lscope cells false arms = .ok oa → armAt arms k = some arm →
      ∃ o, LabelCheck.ctCheck lscope cells false arm = .ok o
  | .cons _ _, 0, _, _, h, a => by
    cases a
    obtain ⟨o, ho, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheckArms] using h)
    exact ⟨o, ho⟩
  | .cons _ _, _ + 1, _, _, h, a => by
    obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheckArms] using h)
    obtain ⟨_, hr, _⟩ := exBind_ok h1
    exact ctCheckArms_at hr a
  | .nil, _, _, _, _, a => by cases a

/-- Project `ctLowerOkArms` to the `k`-th arm. -/
private theorem ctLowerOkArms_at {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ctLowerOkArms lscope cells false arms = true → armAt arms k = some arm →
      ctLowerOk lscope cells false arm = true
  | .cons _ _, 0, _, h, a => by
    cases a
    simp only [ctLowerOkArms, Bool.and_eq_true] at h
    exact h.1
  | .cons _ _, _ + 1, _, h, a => by
    simp only [ctLowerOkArms, Bool.and_eq_true] at h
    exact ctLowerOkArms_at h.2 a
  | .nil, _, _, _, a => by cases a

/-- Step across a `testEq` comparison followed by `.ite (.slot dst) t e` on equal operands. -/
private theorem sameLeak_testEq_ite {lctx₁ lctx₂ : Flat.LeakCtx 64} {fst₁ fst₂ : Flat.State 64} :
    ∀ {dst n c : Nat} {op : Flat.Operand} {t e : Flat.Stmt} {P : Prop},
      op.eval fst₁.frame = BitVec.ofNat 64 n → op.eval fst₂.frame = BitVec.ofNat 64 n →
      n < 2 ^ 64 → c < 2 ^ 64 →
      (n = c → P ∧ SameLeak lctx₁ lctx₂ t
        { fst₁ with frame := (fst₁.frame.set dst
            (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }
        { fst₂ with frame := (fst₂.frame.set dst
            (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }) →
      (n ≠ c → P ∧ SameLeak lctx₁ lctx₂ e
        { fst₁ with frame := (fst₁.frame.set dst
            (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }
        { fst₂ with frame := (fst₂.frame.set dst
            (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c))) }) →
      P ∧ SameLeak lctx₁ lctx₂ (.seq (.bin dst .eq op (.imm c)) (.ite (.slot dst) t e)) fst₁ fst₂ := by
  intro dst n c op t e P w₁ w₂ hn hc hT hF
  by_cases same : n = c
  · obtain ⟨hp, slT⟩ := hT same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [w₁, w₂]
    subst same
    exact SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval])
      (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval]) slT
  · obtain ⟨hp, slF⟩ := hF same
    have hv0 : Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c) = 0#64 :=
      ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n c hn hc).1 h) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩
    rw [w₁, w₂]
    exact SameLeak.ite_false
      (by
        simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]
        exact hv0)
      (by
        simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]
        exact hv0) slF

/-- Walk a lowered `switch` case chain when both runs hold the same public scrutinee value `n`. -/
private theorem cases_sameLeak {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Lower.Scope} :
    ∀ {dflt : Flat.Stmt} {op : Flat.Operand} {dest : Dest} {n : Nat} {P : Prop}
      (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt)
      (fst₁ fst₂ : Flat.State 64),
      lowerCases scope cases arms dflt op dest m = .ok (code, m') →
      ChainReady m fst₁ op cases n → ChainReady m fst₂ op cases n →
      (firstCase cases n = none →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          P ∧ SameLeak lctx₁ lctx₂ dflt fst₁' fst₂') →
      (∀ k arm m₀ m₀' armCode, firstCase cases n = some k → armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') → Alloc.Grows m m₀ → Alloc.Grows m₀' m' →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') →
      P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂
  | _, _, _, _, _, [], .nil, _, _, _, fst₁, fst₂, lowered, _, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  | dflt, op, dest, n, P, c :: cs, .cons arm rest, m, _, _, fst₁, fst₂, lowered,
      r₁, r₂, dfltOk, armOk => by
    obtain ⟨_, a₁, htest⟩ := mBind_ok (by simpa only [lowerCases_cons_cons, testEq] using lowered)
    have h1 := freshSlot_bind_ok htest.1
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1
    obtain ⟨armCode, a₂, armLow⟩ := mBind_ok htest.2
    obtain ⟨others, _, othersLow⟩ := mBind_ok armLow.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 othersLow.2
    have gArm := grows_lowerExp' armLow.1
    have gOthers := grows_lowerCases' othersLow.1
    have grows₁ : Alloc.Grows m a₂ :=
      ⟨by
          have := gArm.slots
          simp only at this
          omega,
        gArm.top, gArm.size, gArm.fit, gArm.align, gArm.work⟩
    have fresh₁ := OnlyFresh.set (fst := fst₁) (Nat.le_refl m.nextSlot)
    have fresh₂ := OnlyFresh.set (fst := fst₂) (Nat.le_refl m.nextSlot)
    exact sameLeak_testEq_ite r₁.word r₂.word r₁.small (r₁.casesSmall c (by simp))
      (fun same => armOk 0 arm _ _ armCode (by simp [firstCase, same]) rfl armLow.1
        (Alloc.Grows.bump m 1) gOthers _ _ (fresh₁ _) (fresh₂ _))
      (fun same =>
        have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
          simp [firstCase, Ne.symm same]
        cases_sameLeak cs rest a₂ _ others _ _ othersLow.1
          ⟨r₁.w_pos, by rw [(fresh₁ _).operand r₁.below, r₁.word],
            fun j h => Nat.lt_of_lt_of_le (r₁.below j h) grows₁.slots, r₁.small,
            fun c' h => r₁.casesSmall c' (by simp [h])⟩
          ⟨r₂.w_pos, by rw [(fresh₂ _).operand r₂.below, r₂.word],
            fun j h => Nat.lt_of_lt_of_le (r₂.below j h) grows₁.slots, r₂.small,
            fun c' h => r₂.casesSmall c' (by simp [h])⟩
          (fun hnone f1 f2 of1 of2 => dfltOk (by simp [rest', hnone]) f1 f2
            ((fresh₁ _).trans (of1.mono grows₁.slots)) ((fresh₂ _).trans (of2.mono grows₁.slots)))
          (fun k arm₀ m₀ m₀' code' hfirst hat hlow g₀ g₁ f1 f2 of1 of2 =>
            armOk (k + 1) arm₀ m₀ m₀' code' (by simp [rest', hfirst]) (by simpa [armAt] using hat)
              hlow (grows₁.trans g₀) g₁ f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
              ((fresh₂ _).trans (of2.mono grows₁.slots))))
  | _, _, _, _, _, [], .cons _ _, _, _, _, _, _, h, _, _, _, _ => by
    simp [lowerCases_nil_cons] at h
  | _, _, _, _, _, _ :: _, .nil, _, _, _, _, _, h, _, _, _, _ => by
    simp [lowerCases_cons_nil] at h

/-- Dispatch the lowered `switch` case chain once the public scrutinee value `n` is evaluated. -/
private theorem switch_chain_sameLeak {pe scrut cases arms dflt}
    (g : ExpCtx pe (.switch scrut cases arms dflt)) (hg : g.Ok) :
    ∀ {s' n m₀ m₁ m₂ c₁ dfltCode chain op tyA tyD fst₁' fst₂' hoa_out hod_out rB_arms rB_dflt},
      SameLeakArmsHyp pe arms → SameLeakHyp pe dflt →
      Alloc.Grows g.low.before m₀ → Alloc.Grows m₀ m₁ →
      Alloc.Grows m₁ m₂ → Alloc.Grows m₂ g.low.after →
      atomOperand g.low.scope scrut m₀ = .ok ((c₁, op), m₁) →
      lowerExp g.low.scope dflt g.low.dest m₁ = .ok (dfltCode, m₂) →
      lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ = .ok (chain, g.low.after) →
      s' ≠ .i32 → (∀ c ∈ cases, c < s'.size g.chk.ctx.width) →
      Check.casesTy g.chk.ctx cases.length arms = .ok tyA → Check.typeOf g.chk.ctx dflt = .ok tyD →
      (∀ t, tyA = some t → g.chk.ty = some t) → (∀ t, tyD = some t → g.chk.ty = some t) →
      Borrow.borrowCases g.chk.ctx g.chk.loans g.chk.liveAfter arms = .ok rB_arms →
      Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter dflt = .ok rB_dflt →
      LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false arms = .ok hoa_out →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false dflt = .ok hod_out →
      ctLowerOkArms ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false arms = true →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false dflt = true →
      scrut.eval .w64 g.st₁.cells = some (.scalar s' n) →
      scrut.eval .w64 g.st₂.cells = some (.scalar s' n) →
      scrut.evalNat .w64 g.st₁.cells = some n → scrut.evalNat .w64 g.st₂.cells = some n →
      (match firstCase cases n with
       | some k => ExpList.evalArm pe.run₁.core arms k g.st₁.tick
       | none => dflt.eval pe.run₁.core g.st₁.tick) = some g.out₁ →
      (match firstCase cases n with
       | some k => ExpList.evalArm pe.run₂.core arms k g.st₂.tick
       | none => dflt.eval pe.run₂.core g.st₂.tick) = some g.out₂ →
      AtomPubOut pe.toPairRuns m₀ scrut c₁ op s' n g.st₂.tick
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 }
        fst₁' fst₂' →
      RefAgree g.cells g.out₁.state g.out₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ chain fst₁' fst₂' := by
  intro s' n m₀ m₁ m₂ c₁ dfltCode chain op tyA tyD fst₁' fst₂' hoa_out hod_out rB_arms rB_dflt
    ihArms ihDflt g₀ g₁ g₂ g₃ h₁ h₂ h₃ notI32 fits armsTyped dfltTyped bothA bothD
    borrowArms borrowDflt hoa hod hlowA hlowD vScrut₁ vScrut₂ hn₁ hn₂ ev₁ ev₂ aout
  have ct₀ := hg.ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  have ew₁ := aout.word₁
  have ew₂ := aout.word₂
  rw [Scalar.word_of_ne .w64 notI32] at ew₁ ew₂
  have hle : s'.size .w64 ≤ 2 ^ 64 := by cases s' <;> decide
  have mkReady : ∀ {run : Run .w64} {fst0 fst' : Flat.State 64} {st : Core.State},
      Inv run g.low.scope m₀ st.tick fst0 → op.eval fst'.frame = BitVec.ofNat 64 n →
      scrut.eval .w64 st.cells = some (.scalar s' n) → ChainReady m₂ fst' op cases n :=
    fun inv₀ ew vs => ⟨by decide, ew,
      fun j hj => Nat.lt_of_lt_of_le (atomOperand_below inv₀ (by
        subst hj
        exact h₁)) g₂.slots,
      Nat.lt_of_lt_of_le (inv₀.atom_lt vs) hle,
      fun c' hc' => Nat.lt_of_lt_of_le (fits c' hc') (by
        rw [hg.r₁.before.agrees.width, hg.ct.inv₁.scopeWidth]
        exact hle)⟩
  exact cases_sameLeak cases arms m₂ g.low.after chain fst₁' fst₂' h₃
    (mkReady ct₀.inv₁ ew₁ vScrut₁) (mkReady ct₀.inv₂ ew₂ vScrut₂)
    (fun hnone f1 f2 of1 of2 => by
      simp only [hnone] at ev₁ ev₂
      exact runBranch g hg (g₀.trans g₁) g₃
        ((aout.fresh₁.mono g₀.slots).trans (of1.mono (g₀.trans (g₁.trans g₂)).slots))
        ((aout.fresh₂.mono g₀.slots).trans (of2.mono (g₀.trans (g₁.trans g₂)).slots))
        ihDflt h₂ dfltTyped bothD ⟨_, borrowDflt⟩ (by sites_within)
        ev₁ ev₂
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [hg.ct.inv₁.runOk.coreWidth, hn₁, hnone, mv]))
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [hg.ct.inv₂.runOk.coreWidth, hn₂, hnone, mv]))
        hod hlowD)
    (fun k arm mA mB armCode hfirst hat hlowA' gA gB f1 f2 of1 of2 => by
      have ar := armAt_some hat
      simp only [hfirst, ar.eval] at ev₁ ev₂
      obtain ⟨_, armTyped, same⟩ := casesTy_at armsTyped hat
      obtain ⟨_, hoA⟩ := ctCheckArms_at hoa hat
      exact runBranch g hg (g₀.trans (g₁.trans (g₂.trans gA))) gB
        ((aout.fresh₁.mono g₀.slots).trans (of1.mono (g₀.trans (g₁.trans g₂)).slots))
        ((aout.fresh₂.mono g₀.slots).trans (of2.mono (g₀.trans (g₁.trans g₂)).slots))
        (sameLeakArmsHyp_at ihArms hat) hlowA' armTyped (fun t ht => bothA t (same t ht))
        (borrowCases_at_ok borrowArms hat)
        ⟨fun _ m => by simp [callSites, ar.calls _ m],
          fun _ m => by simp [externSites, ar.externs _ m],
          fun _ m => by simp [syscallSites, ar.syscalls _ m]⟩
        ev₁ ev₂
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [hg.ct.inv₁.runOk.coreWidth, hn₁, hfirst, ar.visit, mv]))
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [hg.ct.inv₂.runOk.coreWidth, hn₂, hfirst, ar.visit, mv]))
        hoA (ctLowerOkArms_at hlowA hat))

/-- Leakage proof for `.switch scrut cases arms dflt`. -/
private theorem switch_sameLeak {pe : PairEnv} {arms : ExpList} {dflt : Exp}
    (ihArms : SameLeakArmsHyp pe arms) (ihDflt : SameLeakHyp pe dflt) :
    ∀ {scrut : Atom} {cases : List Nat},
      SameLeakHyp pe (.switch scrut cases arms dflt) := fun {scrut cases} =>
  SameLeakHyp.ofCtx fun g hg => by
    obtain ⟨r0, m₀, h₀⟩ := mBind_ok (by simpa only [lowerExp_switch] using hg.r₁.before.lowered)
    rcases r0 with ⟨_, _, scrutTyL⟩
    have hnw : Ty.isWide g.low.scope.width scrutTyL = false := by
      rw [hg.ct.inv₁.scopeWidth]
      exact not_isWide_w64 scrutTyL
    obtain ⟨r1, m₁, h₁⟩ := mBind_ok (by
      simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using h₀.2)
    rcases r1 with ⟨_, op⟩
    obtain ⟨dfltCode, m₂, h₂⟩ := mBind_ok h₁.2
    obtain ⟨chain, a₃, h₃⟩ := mBind_ok h₂.2
    obtain ⟨hcode, ha₃⟩ := M.pure_ok.1 h₃.2
    have h₃' : lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ =
        .ok (chain, g.low.after) := by
      rw [← ha₃]
      exact h₃.1
    obtain ⟨_, _, hts1⟩ := typed_switch hg.r₁.before.typed
    obtain ⟨_, scrutTy, hts2⟩ := hts1
    obtain ⟨notI32, fits, hts3⟩ := hts2
    obtain ⟨armsTyped, dfltTyped, joined⟩ := hts3
    have both := join_some joined
    obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
    obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
    obtain ⟨_, borrowArms, hb2⟩ := exBind_ok hb1
    obtain ⟨_, borrowDflt, _⟩ := exBind_ok hb2
    obtain ⟨la, hla, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    rename_i hns
    obtain ⟨_, hoa, hchk2⟩ := exBind_ok hchk
    obtain ⟨_, hod, _⟩ := exBind_ok hchk2
    have hla0 : la.isSecret = false := Bool.eq_false_iff.2 hns
    have hlowOk := hg.hlow
    simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth, hg.ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases hn₁ : scrut.evalNat .w64 g.st₁.cells <;> simp [hn₁] at ev₁
    rename_i n
    obtain ⟨s', vScrut₁⟩ : ∃ s', scrut.eval .w64 g.st₁.cells = some (.scalar s' n) := by
      cases h : Atom.eval .w64 g.st₁.cells scrut <;> simp only [Atom.evalNat, h] at hn₁
      · cases hn₁
      cases ‹Val› <;> cases hn₁
      exact ⟨_, rfl⟩
    obtain rfl := hg.ct.inv₁.tick.atom_scalar hg.r₁.before.agrees scrutTy vScrut₁
    have vScrut₂ : scrut.eval .w64 g.st₂.cells = some (.scalar s' n) := by
      rw [← Rel.atom_eq hg.ct.rel hla hla0, vScrut₁]
    have hn₂ : scrut.evalNat .w64 g.st₂.cells = some n := by simp [Atom.evalNat, vScrut₂]
    simp only [hn₂] at ev₂
    have g₀ := grows_atomSrc' h₀.1
    have ct₀ := hg.ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
    obtain ⟨_, _, aout⟩ := atomOperand_pub_eq ct₀ h₁.1 hla hla0 vScrut₁
    obtain ⟨href, slChain⟩ := switch_chain_sameLeak g hg ihArms ihDflt
      g₀ (grows_atomOperand' h₁.1) (grows_lowerExp' h₂.1) (grows_lowerCases' h₃')
      h₁.1 h₂.1 h₃' notI32 fits armsTyped dfltTyped both.1 both.2 borrowArms borrowDflt
      hoa hod hlowOk.1 hlowOk.2 vScrut₁ vScrut₂ hn₁ hn₂ ev₁ ev₂ aout
    exact ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.reach₁ aout.reach₂ aout.sameLeak slChain)⟩

/-- Walk a lowered `matchEnum` arm chain when both runs hold the same public tag `n`. -/
private theorem arms_sameLeak {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Lower.Scope} :
    ∀ {payloads : TyList} {op : Flat.Operand} {payload : Src} {dest : Dest} {n : Nat} {P : Prop}
      (arms : ExpList) (k : Nat) (m m' : Alloc) (code : Flat.Stmt) (fst₁ fst₂ : Flat.State 64),
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') →
      ChainReady m fst₁ op [] n → ChainReady m fst₂ op [] n → k ≤ n → (armAt arms (n - k)).isSome →
      (∀ arm m₀ m₀' armCode, armAt arms (n - k) = some arm →
        lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ → Alloc.Grows m₀' m' →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') →
      P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, lowered, _, _, _, _, _ => by
    simp [lowerArms] at lowered
  | payloads, op, payload, dest, n, P, .cons arm rest, k, m, m', code, fst₁, fst₂,
      lowered, r₁, r₂, le, hsome, armOk => by
    have whole := lowered
    cases hk : payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at lowered
    | some pty =>
      have h1 := mPure_bind_ok (by simpa only [lowerArms, hk] using lowered)
      obtain ⟨armCode, a₁, armLow⟩ := mBind_ok h1
      cases rest with
      | nil =>
        obtain rfl : n = k := by
          cases h : n - k <;> simp only [h, armAt, Option.isSome_none, Bool.false_eq_true] at hsome
          omega
        exact armOk arm m m' code (by simp [armAt]) whole (Alloc.Grows.refl _) (Alloc.Grows.refl _)
          fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
      | cons arm' rest =>
        obtain ⟨_, a₂, htest⟩ := mBind_ok (by simpa only [testEq] using armLow.2)
        have h1 := freshSlot_bind_ok htest.1
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1
        obtain ⟨others, _, othersLow⟩ := mBind_ok htest.2
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 othersLow.2
        have single : lowerArms scope payloads (.cons arm .nil) k op payload dest m =
            .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow.1
        have gArm := grows_lowerArms' single
        have gOthers := grows_lowerArms' othersLow.1
        have grows₁ : Alloc.Grows m { a₁ with nextSlot := a₁.nextSlot + 1 } :=
          gArm.trans (Alloc.Grows.bump a₁ 1)
        have fresh₁ := OnlyFresh.set (fst := fst₁) gArm.slots
        have fresh₂ := OnlyFresh.set (fst := fst₂) gArm.slots
        exact sameLeak_testEq_ite r₁.word r₂.word r₁.small
          (by
            have := r₁.small
            omega)
          (fun same => by
            subst same
            exact armOk arm m a₁ armCode (by simp [armAt]) single (Alloc.Grows.refl _)
              ((Alloc.Grows.bump a₁ 1).trans gOthers) _ _ (fresh₁ _) (fresh₂ _))
          (fun same => arms_sameLeak (.cons arm' rest) (k + 1) _ _ others _ _ othersLow.1
            ⟨r₁.w_pos, by rw [(fresh₁ _).operand r₁.below, r₁.word],
              fun j h => Nat.lt_of_lt_of_le (r₁.below j h) grows₁.slots, r₁.small, by simp⟩
            ⟨r₂.w_pos, by rw [(fresh₂ _).operand r₂.below, r₂.word],
              fun j h => Nat.lt_of_lt_of_le (r₂.below j h) grows₁.slots, r₂.small, by simp⟩
            (by omega) (by
              rw [show n - k = n - (k + 1) + 1 by omega] at hsome
              simpa [armAt] using hsome)
            (fun arm₀ m₀ m₀' code' hat hlow g₀ g₁ f1 f2 of1 of2 => armOk arm₀ m₀ m₀' code'
              (by
                rw [show n - k = n - (k + 1) + 1 by omega]
                simpa [armAt] using hat) hlow
              (grows₁.trans g₀) g₁ f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
              ((fresh₂ _).trans (of2.mono grows₁.slots))))

/-- Bundled enum layout and address evidence for copying the payload in `matchEnum`. This is
proof-only evidence. -/
private structure EnumAt (rn : Run .w64) (scope : Lower.Scope) (payloads : TyList) (lin : Bool)
    (pty : Ty) (path : Path) (a o : Nat) (payload : Val)
    (fst fstP : Flat.State Width.w64.bits) where
  /-- resolved memory home of the scrutinee enum -/
  eh : PathHome
  /-- encoded bytes of the active payload -/
  pb : List UInt8
  /-- `homeIn` maps `path` to `eh` -/
  hh : homeIn rn scope path = some eh
  /-- `eh` has the enum type -/
  homeTy : eh.ty = .enum payloads lin
  /-- `pb` is the encoding of `payload` -/
  penc : Ty.encodeIn .w64 (homeIn rn scope) pty payload = some pb
  /-- payload bytes fit within the enum size -/
  payIn : Layout.payloadOffset .w64 (payloads.shapes .w64) + pb.length ≤ eh.ty.size .w64
  /-- memory in `fst` at the payload offset reads back `pb` -/
  payRead : fst.mem.readBytes (eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
    pb.length = pb
  /-- memory in `fst` at the payload offset is readable -/
  payRd : fst.mem.readable (eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
    pb.length = true
  /-- slot `a` plus offset `o` equals `eh.addr` whenever the enum has positive size -/
  addr : 0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = eh.addr

/-- Outcome of copying the active enum payload into a fresh local binding's home. This is
proof-only evidence returned by `matchEnum_copy_payload`. -/
private structure MatchCopyOut (rn : Run .w64) (low : Lowered) (aBind : Alloc) (nv : Var)
    (bindCode : Flat.Stmt) (st : Core.State) (payload : Val)
    (fst fstH fstB : Flat.State 64) : Prop where
  /-- Flat reaches `fstB` after running the payload copy -/
  reach : Reaches rn.flat bindCode fstH fstB
  /-- pushed-scope `Inv` holds after the payload copy -/
  inv : Inv rn (low.scope.push nv) aBind (st.tick.push payload) fstB
  /-- outer live slots and cells are preserved -/
  keeps : Keeps rn low.scope low.before none .none fst fstB

/-- Build `CopyReady` for copying an enum payload from memory into a fresh local home. -/
private theorem matchEnum_copy_ready {rn : Run .w64} {scope : Lower.Scope} :
    ∀ {payloads : TyList} {lin : Bool} {pty : Ty} {path : Path} {payload : Val} {a o : Nat}
      {m₀ aHome aBind aBody : Alloc} {nvH : Home} {nvW : Bool} {hdH : Dest} {st : Core.State}
      {fst fstP fstA fstH : Flat.State Width.w64.bits},
      Alloc.Grows m₀ aHome → Alloc.Grows aHome aBind → Alloc.Grows aBind aBody →
      aBody.dataMax ≤ rn.dataBytes → a < m₀.nextSlot →
      Inv rn scope m₀ st.tick fstA → LetHome rn scope m₀ aHome ⟨pty, nvH, nvW⟩ hdH fstH →
      OnlyFresh m₀ fstA fstH → fstA.mem = fst.mem →
      EnumAt rn scope payloads lin pty path a o payload fst fstP →
      fstH.frame.slots a = fstP.frame.slots a →
      CopyReady (homeIn rn scope) aHome aHome fstH pty payload
        (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH := by
  intro payloads lin pty path payload a o m₀ aHome aBind aBody nvH nvW hdH st fst fstP fstA fstH
    gHome gBind gBody fitsAll ha_m0 invA lh ofH hmemA ea aEq
  let readyH : StoreReady rn scope aHome st.tick fstH pty hdH :=
    ⟨(ofH.inv invA).realloc (invA.allocated.grow gHome), lh.dest,
      Nat.le_trans (gBind.trans gBody).size fitsAll⟩
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← ea.homeTy]
    have := Layout.roundUp_ge Width.w64.bytes (Layout.maxAlign (payloads.shapes .w64))
      (Layout.maxAlign_pos _)
    have := ea.payIn
    simp only [Layout.payloadOffset] at this
    have : Width.w64.bytes = 8 := rfl
    omega
  have srcAt : (fstH.frame.slots a).toNat + (o + Layout.payloadOffset .w64 (payloads.shapes .w64)) =
      ea.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64) := by
    rw [aEq, ← ea.addr hpos]
    omega
  have hmem : fstH.mem = fst.mem := ofH.mem.trans hmemA
  refine ⟨Nat.le_refl _, ⟨ea.pb, ea.penc,
      fun _ => by
        rw [srcAt]
        have := (invA.pathValue ea.hh).1
        have := ea.payIn
        omega,
      by
        rw [srcAt, hmem]
        exact ea.payRd,
      by
        rw [srcAt, hmem]
        exact ea.payRead⟩,
    fun n hn => by
      simp only [srcSlots, List.mem_singleton] at hn
      subst hn
      exact Nat.lt_of_lt_of_le ha_m0 gHome.slots,
    lh.dest.reads, lh.dest.fits,
    fun _ _ h pos => by
      subst h
      exact DestOk.room readyH pos,
    ⟨nofun, nofun, fun _ _ _ ha hhd heq => by
      cases ha
      subst heq
      have := lh.slotsAbove a (by simp [destSlots, hhd])
      omega⟩,
    fun _a _b _c _d hs hd' => by
      cases hs
      subst hd'
      rw [srcAt]
      have hlen := Ty.encodeIn_length .w64 (homeIn rn scope) _ _ _ ea.penc
      have hpay := ea.payIn
      have hap := lh.dest.freshApart ea.hh
        (y := ea.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
        ⟨by omega, by
          dsimp only
          omega⟩
      dsimp only at hap
      omega⟩

/-- Copy the active enum payload into a fresh local binding's home and push it onto `Inv`. -/
private theorem matchEnum_copy_payload {rn : Run .w64} {low : Lowered} {chk : Checked} :
    ∀ {scrut : Core.Place} {arms : ExpList} {arm : Exp} {payloads : TyList} {lin : Bool}
      {pty : Ty} {path : Path} {payload : Val} {a o : Nat} {m₀ aHome aBind aBody : Alloc}
      {nv : Var} {hdH : Dest} {bindCode : Flat.Stmt} {st : Core.State}
      {fst fstP fstA fstH : Flat.State Width.w64.bits} {out : Core.Outcome},
      OneRun rn low chk (.matchEnum scrut arms) st fst out → nv.ty = pty →
      Alloc.Grows low.before m₀ → Alloc.Grows m₀ aHome → Alloc.Grows aHome aBind →
      Alloc.Grows aBind aBody → aBody.dataMax ≤ rn.dataBytes → aBody.work ≤ rn.work →
      a < m₀.nextSlot → Inv rn low.scope m₀ st.tick fstA →
      LetHome rn low.scope m₀ aHome nv hdH fstH → OnlyFresh m₀ fstA fstH →
      OnlyFresh low.before { fst with cost := fst.cost + 1 } fstA →
      EnumAt rn low.scope payloads lin pty path a o payload fst fstP →
      fstH.frame.slots a = fstP.frame.slots a →
      copy .w64 pty (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH aHome =
        .ok (bindCode, aBind) →
      (∀ x ∈ Borrow.NoAlias.visits rn.core arm (st.tick.push payload),
        x ∈ Borrow.NoAlias.visits rn.core (.matchEnum scrut arms) st) →
      ∃ fstB : Flat.State 64, MatchCopyOut rn low aBind nv bindCode st payload fst fstH fstB := by
  intro scrut arms arm payloads lin pty path payload a o m₀ aHome aBind aBody nv hdH bindCode
    st fst fstP fstA fstH out r nvTy gM₀ gHome gBind gBody fitsAll workAll ha_m0 invA lh ofH
    freshA ea aEq bindOk hv
  rcases nv with ⟨nvT, nvH, nvW⟩
  dsimp only at nvTy
  cases nvTy
  let nv : Var := ⟨pty, nvH, nvW⟩
  let readyH : StoreReady rn low.scope aHome st.tick fstH pty hdH :=
    ⟨(ofH.inv invA).realloc (invA.allocated.grow gHome), lh.dest,
      Nat.le_trans (gBind.trans gBody).size fitsAll⟩
  have hcr := matchEnum_copy_ready (fst := fst) gHome gBind gBody fitsAll ha_m0 invA lh ofH
    freshA.mem ea aEq
  obtain ⟨fstB, ch, hcs⟩ := copy_stored (ctx := rn.flat) (fst := fstH) (v := payload) (ty := pty)
    (src := .mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) (dest := hdH) hcr bindOk
  obtain ⟨hch, reachB, stored⟩ := hcs
  have unitImp : pty = .unit → payload = .unit := fun h => by
    subst h
    have := ea.penc
    cases payload <;> simp only [Ty.encodeIn, Option.some.injEq, reduceCtorEq] at this
    rfl
  obtain ⟨kB, invB, holdsB⟩ := stored_fresh readyH stored
  have fh := (lh.fresh aBind gBind (Nat.le_trans gBody.size fitsAll)).mono gM₀
  have kB' : Keeps rn low.scope aHome (some pty) hdH fstH { fstB with cost := fstB.cost + ch } :=
    ⟨kB.slots, kB.bytes⟩
  have hcost : ch ≤ rn.work := by
    have := gBody.work
    omega
  exact ⟨{ fstB with cost := fstB.cost + ch }, reachB,
    ((invB.realloc r.before.inv.allocated).withCost (cost := fstB.cost + ch) (by
      simpa [stored.cost, ofH.cost, freshA.cost, Core.State.tick] using
        charge_le r.before.inv.cost hcost)).push
      (nv := nv) fh (lh.holds _ _ payload (kB.reads lh.dest) unitImp holdsB)
      ((Bool.and_eq_true _ _).mp (r.before.sound _ (hv _ (visits_self _ _ _))).1).1,
    (Keeps.tick.then (freshA.trans (ofH.mono gM₀.slots)).keeps).then
      (Keeps.fromFresh kB' (gM₀.trans gHome) (fun n hn => Nat.le_trans gM₀.slots (lh.slotsAbove n hn))
        fun _ cell ht hc s hs pos => by
          cases ht
          have := lh.bytesAbove cell (by simpa [destCell] using hc) s hs pos
          have := gM₀.top
          omega)⟩

/-- `SafeFlat` for copying an enum payload into a fresh local binding's home in `matchEnum`. -/
private theorem matchEnum_arm_copy_safe {pr : PairRuns} {scope : Lower.Scope} :
    ∀ {a o : Nat} {payloads : TyList} {pty : Ty} {m₀ aHome aBind : Alloc} {nv : Var}
      {hdH : Dest} {bindCode : Flat.Stmt} {fstH₁ fstH₂ : Flat.State 64},
      a < m₀.nextSlot → Alloc.Grows m₀ aHome →
      LetHome pr.run₁ scope m₀ aHome nv hdH fstH₁ →
      DestAgree aHome hdH fstH₁ fstH₂ →
      copy .w64 pty (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH aHome =
        .ok (bindCode, aBind) →
      ∃ post, SafeFlat ((SlotSet.ofSlot a).or (.ofDest hdH)) bindCode post := by
  intro a o payloads pty m₀ aHome aBind nv hdH bindCode fstH₁ fstH₂ ha_m0 gHome lh₁ hdA bindOk64
  exact ⟨_, safe_copy (pub := (SlotSet.ofSlot a).or (.ofDest hdH))
    (fun k hk => hk.elim (fun h => by
        subst h
        exact Nat.lt_of_lt_of_le ha_m0 gHome.slots)
      (hdA.bounded k))
    (fun _ _ hs => by
      cases hs
      simp)
    (fun _ _ hdp => by
      subst hdp
      simp)
    (fun _ _ g hs hdp => by
      obtain ⟨h1, _⟩ := Src.mem.inj hs
      rw [← h1]
      cases hdp
      have := lh₁.slotsAbove g (by simp [destSlots])
      omega) bindOk64⟩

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
  borrowedArms : ∃ brRes, Borrow.borrowArms mc.g.chk.ctx mc.g.chk.loans mc.g.chk.liveAfter
    mc.payloads arms = .ok brRes
  /-- arms pass `ctCheckArms` -/
  hoa : LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, mc.g.retTree⟩
    (⟨.leaf false, false⟩ :: mc.g.cells) false arms = .ok mc.oa
  /-- arms pass `ctLowerOkArms` -/
  hlowOk : ctLowerOkArms ⟨pe.lctx₁.labels, mc.g.retTree⟩
    (⟨.leaf false, false⟩ :: mc.g.cells) false arms = true

/-- Copy the active enum payload and run the selected `matchEnum` arm body. -/
private theorem matchEnum_arm_body {pe scrut arms} (mc : MatchCtx pe scrut arms) (hmc : mc.Ok) :
    ∀ {pty m₀ aHome aBind aBody nvH hdH hc bindCode bodyCode
       fstP₁ fstP₂ fstA₁ fstA₂ fstH₁ fstH₂},
      SameLeakHyp pe mc.arm → mc.payloads.get? mc.tag = some pty →
      Alloc.Grows mc.g.low.before m₀ → Alloc.Grows m₀ aHome → Alloc.Grows aHome aBind →
      Alloc.Grows aBind aBody → aBody.dataMax ≤ pe.run₁.dataBytes →
      aBody.dataMax ≤ pe.run₂.dataBytes → aBody.work ≤ pe.run₁.work → aBody.work ≤ pe.run₂.work →
      mc.a < m₀.nextSlot → fstP₁.frame.slots mc.a = fstP₂.frame.slots mc.a →
      fstH₁.frame.slots mc.a = fstP₁.frame.slots mc.a →
      fstH₂.frame.slots mc.a = fstP₂.frame.slots mc.a →
      OnlyFresh mc.g.low.before { mc.g.fst₁ with cost := mc.g.fst₁.cost + 1 } fstA₁ →
      OnlyFresh mc.g.low.before { mc.g.fst₂ with cost := mc.g.fst₂.cost + 1 } fstA₂ →
      CtInv pe.toPairRuns mc.g.cells mc.g.low.scope m₀ mc.g.st₁.tick mc.g.st₂.tick fstA₁ fstA₂ →
      HomePrep pe.toPairRuns mc.g.low.scope m₀ aHome ⟨pty, nvH, false⟩ hc hdH
        fstA₁ fstA₂ fstH₁ fstH₂ →
      copy .w64 pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)))
        hdH aHome = .ok (bindCode, aBind) →
      lowerExp (mc.g.low.scope.push ⟨pty, nvH, false⟩) mc.arm mc.g.low.dest aBind =
        .ok (bodyCode, aBody) →
      EnumAt pe.run₁ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload
        mc.g.fst₁ fstP₁ →
      EnumAt pe.run₂ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload
        mc.g.fst₂ fstP₂ →
      RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
        SameLeak pe.lctx₁ pe.lctx₂ (seqs [hc, bindCode, bodyCode]) fstA₁ fstA₂ := by
  intro pty m₀ aHome aBind aBody nvH hdH hc bindCode bodyCode fstP₁ fstP₂ fstA₁ fstA₂ fstH₁ fstH₂
    ihArm hk gM₀ gHome gBind gBody fits₁ fits₂ work₁ work₂ ha_m0 hmemP aEq₁ aEq₂
    freshA₁ freshA₂ ctA hp bindOk64 bodyOk ea₁ ea₂
  have ar := armAt_some hmc.hat
  have hdaH := hp.of₁.dataAddr.trans (ctA.dataAddrEq.trans hp.of₂.dataAddr.symm)
  obtain ⟨_, hbind_sf⟩ := matchEnum_arm_copy_safe ha_m0 gHome hp.lh₁ hp.hdA bindOk64
  obtain ⟨_, typedArm, same⟩ := armsTy_at hmc.armsTyOk hmc.hat hk
  obtain ⟨_, br⟩ := hmc.borrowedArms
  obtain ⟨_, borrowArm⟩ := borrowArms_at_ok br hmc.hat hk
  obtain ⟨_, hoArm⟩ := ctCheckArms_at hmc.hoa hmc.hat
  have swArm : SitesWithin mc.arm (.matchEnum scrut arms) :=
    ⟨fun _ m => by simpa [callSites] using ar.calls _ m,
      fun _ m => by simpa [externSites] using ar.externs _ m,
      fun _ m => by simpa [syscallSites] using ar.syscalls _ m⟩
  have hv : ∀ {run : Run .w64} {st : Core.State}, scrut.resolve .w64 st = some mc.path →
      st.get mc.path = some (.enum mc.tag mc.payload) → run.core.width = .w64 →
      ∀ v ∈ Borrow.NoAlias.visits run.core mc.arm (st.tick.push mc.payload),
        v ∈ Borrow.NoAlias.visits run.core (.matchEnum scrut arms) st := fun hres hget hw _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (by simp [hw, hres, hget, ar.visit, mv])
  obtain ⟨_, mc₁⟩ := matchEnum_copy_payload hmc.gok.r₁ rfl gM₀ gHome gBind gBody fits₁ work₁
    ha_m0 ctA.inv₁ hp.lh₁ hp.of₁ freshA₁ ea₁ aEq₁ bindOk64
    (hv hmc.hres₁ hmc.hget₁ hmc.gok.ct.inv₁.runOk.coreWidth)
  obtain ⟨_, mc₂⟩ := matchEnum_copy_payload hmc.gok.r₂ rfl gM₀ gHome gBind gBody fits₂ work₂
    ha_m0 ctA.inv₂ hp.lh₂ hp.of₂ freshA₂ ea₂ aEq₂ bindOk64
    (hv hmc.hres₂ hmc.hget₂ hmc.gok.ct.inv₂.runOk.coreWidth)
  have hrf : Borrow.NoAlias.refFree mc.payload = true := by
    simpa [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] using
      hmc.gok.ct.rel.holds₁.get_free (hmc.gok.ct.rel.holds₁.resolve hmc.hpl hmc.hres₁) hmc.hget₁
  have slBind := (SafeFlatBr.reaches hbind_sf
    ((FrameAgree.ofSlot hdaH (aEq₁.trans (hmemP.trans aEq₂.symm))).or (hp.hdA.frameAgree hdaH))
    (hmc.gok.ct.reach₁ mc₁.reach) (hmc.gok.ct.reach₂ mc₂.reach)).1
  have fh₁ := (hp.lh₁.fresh aBind gBind (Nat.le_trans gBody.size fits₁)).mono gM₀
  have fh₂ := (hp.lh₂.fresh aBind gBind (Nat.le_trans gBody.size fits₂)).mono gM₀
  obtain ⟨hrefBody, slBody⟩ := ihArm
    (low := ⟨mc.g.low.scope.push ⟨pty, nvH, false⟩, mc.g.low.dest, aBind, aBody, bodyCode⟩)
    (hmc.gok.ct.update mc₁.inv mc₂.inv
      (LabelSound.Rel.push_free (tree := .leaf false) hmc.gok.ct.rel.tick hrf hrf
        (ValAgree.refl (.leaf false) _))
      (refAgree_push_nonref hmc.gok.ct.tick.refAgree))
    (hmc.gok.rctx.sub fun s sg m => swArm.1 (s, sg) m)
    (pushVar_oneRun hmc.gok.r₁ fh₁ mc₁.keeps mc₁.inv
      (hmc.gok.r₁.before.agrees.push pty nvH (binder := .payload) (by simp))
      fits₁ work₁ bodyOk typedArm same ⟨_, borrowArm⟩ swArm hmc.evalA₁
      (hv hmc.hres₁ hmc.hget₁ hmc.gok.ct.inv₁.runOk.coreWidth))
    (pushVar_oneRun hmc.gok.r₂ fh₂ mc₂.keeps mc₂.inv
      (hmc.gok.r₂.before.agrees.push pty nvH (binder := .payload) (by simp))
      fits₂ work₂ bodyOk typedArm same ⟨_, borrowArm⟩ swArm hmc.evalA₂
      (hv hmc.hres₂ hmc.hget₂ hmc.gok.ct.inv₂.runOk.coreWidth))
    hoArm (ctLowerOkArms_at hmc.hlowOk hmc.hat)
    (destAgree_of_keeps hmc.gok.hd hmc.gok.hnc fh₁.grows mc₁.keeps mc₂.keeps (by simp [destWrites]))
    (destNotCell_push hmc.gok.hd hmc.gok.hnc fh₁ fh₂)
  exact ⟨hrefBody.pop, SameLeak.seq_normal hp.r₁ hp.r₂ hp.sl
    (SameLeak.seq_normal (hmc.gok.ct.reach₁ mc₁.reach) (hmc.gok.ct.reach₂ mc₂.reach) slBind slBody)⟩

/-- Leakage proof for a single selected `matchEnum` arm after tag dispatch. -/
private theorem matchEnum_arm_sameLeak {pe scrut arms} (mc : MatchCtx pe scrut arms)
    (hmc : mc.Ok) :
    ∀ {pty} {m₁ m₀ m₀' : Alloc} {armCode op} {fstP₁ fstP₂ fstL₁ fstL₂ fstA₁ fstA₂ : Flat.State 64},
      SameLeakHyp pe mc.arm → mc.payloads.get? mc.tag = some pty →
      lowerArms mc.g.low.scope mc.payloads (.cons mc.arm .nil) mc.tag op
        (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)))
        mc.g.low.dest m₀ = .ok (armCode, m₀') →
      Alloc.Grows mc.g.low.before { m₁ with nextSlot := m₁.nextSlot + 1 } →
      Alloc.Grows { m₁ with nextSlot := m₁.nextSlot + 1 } m₀ →
      Alloc.Grows m₀' mc.g.low.after →
      mc.a < m₁.nextSlot → fstP₁.frame.slots mc.a = fstP₂.frame.slots mc.a →
      OnlyFresh mc.g.low.before { mc.g.fst₁ with cost := mc.g.fst₁.cost + 1 } fstL₁ →
      OnlyFresh mc.g.low.before { mc.g.fst₂ with cost := mc.g.fst₂.cost + 1 } fstL₂ →
      OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₁ fstA₁ →
      OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₂ fstA₂ →
      fstL₁.frame.slots mc.a = fstP₁.frame.slots mc.a →
      fstL₂.frame.slots mc.a = fstP₂.frame.slots mc.a →
      EnumAt pe.run₁ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload
        mc.g.fst₁ fstP₁ →
      EnumAt pe.run₂ mc.g.low.scope mc.payloads mc.lin pty mc.path mc.a mc.o mc.payload
        mc.g.fst₂ fstP₂ →
      RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
        SameLeak pe.lctx₁ pe.lctx₂ armCode fstA₁ fstA₂ := by
  intro pty m₁ m₀ m₀' armCode op fstP₁ fstP₂ fstL₁ fstL₂ fstA₁ fstA₂ ihArm hk lowA gM g₀ g₁'
    aBelow hmemP freshL₁ freshL₂ freshT₁ freshT₂ hl1 hl2 ea₁ ea₂
  have hlowA := mPure_bind_ok (by simpa only [lowerArms, hk] using lowA)
  obtain ⟨_, _, hwithin⟩ := mBind_ok hlowA
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hwithin.2
  obtain ⟨_, inner, rfl⟩ := withinScope_ok hwithin.1
  obtain ⟨vhome, _, homeOk⟩ := mBind_ok inner
  obtain ⟨hdPair, aHome, destOk⟩ := mBind_ok homeOk.2
  rcases hdPair with ⟨hc, hdH⟩
  obtain ⟨bindCode, aBind, bindOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aBody, bodyOk⟩ := mBind_ok bindOk.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 bodyOk.2
  have gM₀ := gM.trans g₀
  have gHome := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have gBind := grows_copy' bindOk.1
  have gBody := grows_lowerExp' bodyOk.1
  have freshA₁ := freshL₁.trans (freshT₁.mono gM.slots)
  have freshA₂ := freshL₂.trans (freshT₂.mono gM.slots)
  have ctA := hmc.gok.ct.tick.ofFresh gM₀ freshA₁ freshA₂
  have fits₁ := Nat.le_trans g₁'.size hmc.gok.r₁.before.fits
  have fits₂ := Nat.le_trans g₁'.size hmc.gok.r₂.before.fits
  obtain ⟨fstH₁, fstH₂, hp⟩ := homeShape_sameLeak ctA (nv := ⟨pty, vhome, false⟩)
    (homeShape homeOk.1 destOk.1) (Nat.le_trans (gBind.trans gBody).size fits₁)
    (Nat.le_trans (gBind.trans gBody).size fits₂)
  have ha_m1 : mc.a < ({ m₁ with nextSlot := m₁.nextSlot + 1 } : Alloc).nextSlot :=
    Nat.lt_of_lt_of_le aBelow (Nat.le_succ _)
  have ha_m0 : mc.a < m₀.nextSlot := Nat.lt_of_lt_of_le ha_m1 g₀.slots
  have bindOk64 : copy .w64 pty
      (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH aHome =
      .ok (bindCode, aBind) := by
    have hb := bindOk.1
    dsimp only at hb
    rwa [hmc.gok.ct.inv₁.scopeWidth] at hb
  rw [← codeEq]
  exact matchEnum_arm_body mc hmc ihArm hk gM₀ gHome gBind gBody fits₁ fits₂
    (Nat.le_trans g₁'.work hmc.gok.r₁.before.workFits)
    (Nat.le_trans g₁'.work hmc.gok.r₂.before.workFits)
    ha_m0 hmemP (by rw [hp.of₁.slots mc.a ha_m0, freshT₁.slots mc.a ha_m1, hl1])
    (by rw [hp.of₂.slots mc.a ha_m0, freshT₂.slots mc.a ha_m1, hl2])
    freshA₁ freshA₂ ctA hp bindOk64 bodyOk.1 ea₁ ea₂

/-- Loading an enum tag from memory reaches a frame with `dst = BitVec.ofNat 64 tag`. -/
private theorem matchEnum_load_tag {rn : Run .w64} {scope : Lower.Scope} {alloc : Alloc} :
    ∀ {st : Core.State} {fst fstP : Flat.State Width.w64.bits} {path eh payloads lin dst a o tag}
      {tagW : Flat.Width},
      Inv rn scope alloc st.tick { fst with cost := fst.cost + 1 } →
      homeIn rn scope path = some eh → eh.ty = .enum payloads lin →
      tagW.bytes = Width.w64.bytes → tag < 2 ^ Width.w64.bits →
      Width.w64.bytes ≤ eh.ty.size .w64 →
      fst.mem.readBytes eh.addr Width.w64.bytes = Memory.natBytes tag Width.w64.bytes →
      (0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = eh.addr) →
      OnlyFresh alloc { fst with cost := fst.cost + 1 } fstP →
      Reaches rn.flat (.load dst tagW (.slot a) o) fstP
        { fstP with frame := fstP.frame.set dst (BitVec.ofNat Width.w64.bits tag) } := by
  intro st fst fstP path eh payloads lin dst a o tag tagW inv hh hty tagBytes small sge tr ad fr
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← hty]
    have : Width.w64.bytes = 8 := rfl
    omega
  have r := Reaches.load (ctx := rn.flat) (st := fstP) (dst := dst) (width := tagW)
    (base := .slot a) (offset := o)
    (by
      rw [Operand.eval_slot, effectiveAddr_of_fits (size := Width.w64.bytes) (by decide)
        (by
          have := (inv.pathValue hh).1
          have : Width.w64.bits = 64 := rfl
          rw [ad hpos]
          omega), ad hpos])
    (by
      rw [tagBytes, fr.mem]
      simpa using readable_within (inv.homeReadable hh) (start := 0) (len := Width.w64.bytes) sge)
  rwa [show BitVec.ofNat Width.w64.bits (fstP.mem.readNat eh.addr tagW.bytes) =
      BitVec.ofNat Width.w64.bits tag by
    rw [readNat_eq_bytesToNat, tagBytes, fr.mem, tr, Layout.bytesToNat_natBytes,
      Width.pow_bytes, Nat.mod_eq_of_lt small]] at r

/-- In `matchEnum`, a public scrutinee evaluates to the same enum value in both states. -/
private theorem matchEnum_get_eq {labels : Callee → Option FnLabels}
    {cells : List LabelCheck.Cell} :
    ∀ {st₁ st₂ scrut pl path tag payload},
      LabelSound.Rel labels cells st₁ st₂ → placeLabel cells scrut = .ok pl →
      pl.tree.isSecret = false → scrut.resolve .w64 st₁ = some path →
      st₁.get path = some (.enum tag payload) → st₂.get path = some (.enum tag payload) := by
  intro st₁ st₂ scrut pl path tag payload hrel hpl hsec hres₁ hget₁
  have ⟨_, lt, htc, tref, htr⟩ := hrel.holds₁.resolve hpl hres₁
  have hgt₁ := LabelSound.get_eq (st := st₁) (by
    rw [hrel.holds₁.length]
    exact lt)
  have hgt₂ := LabelSound.get_eq (st := st₂) (by
    rw [hrel.holds₂.length]
    exact lt)
  rw [hrel.holds₁.length] at hgt₁
  rw [hrel.holds₂.length] at hgt₂
  rw [hgt₁] at hget₁
  rw [hgt₂]
  cases hc₁ : st₁.cells[cells.length - 1 - path.root]? <;> simp [hc₁] at hget₁
  rename_i c₁
  cases hc₂ : st₂.cells[cells.length - 1 - path.root]? with
  | none =>
    have := hrel.holds₂.length
    exact absurd (List.getElem?_eq_none_iff.1 hc₂) (by omega)
  | some c₂ =>
    simp only [Option.bind_some]
    rw [← ValAgree.get_eq_of_not_isSecret ((hrel.same _ _ htc).2 tref c₁ c₂ hc₁ hc₂)
      (by
        rw [htr]
        exact hsec), hget₁]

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

/-- Unpack `ctCheck` for `.matchEnum scrut arms` into `MatchCtOut`. -/
private theorem matchEnum_ctCheck_ok {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell} :
    ∀ {scrut arms out},
      LabelCheck.ctCheck lscope cells false (.matchEnum scrut arms) = .ok out →
      ∃ pl, MatchCtOut lscope cells scrut arms pl := by
  intro scrut arms out hchk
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
    | raise idx _ _ => cases idx <;> simp [hca, unbind, bind, Except.bind, LabelCheck.refuse] at hchk

/-- Load the enum tag and dispatch the lowered `matchEnum` arm chain once resolved to `.mem a o`. -/
private theorem matchEnum_dispatch {pe scrut arms} (mc : MatchCtx pe scrut arms) (hmc : mc.Ok) :
    ∀ {m₁ rcode tagW chain fstP₁ fstP₂},
      SameLeakArmsHyp pe arms → Alloc.Grows mc.g.low.before m₁ → tagW.bytes = Width.w64.bytes →
      lowerArms mc.g.low.scope mc.payloads arms 0 (.slot m₁.nextSlot)
        (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) mc.g.low.dest
        { m₁ with nextSlot := m₁.nextSlot + 1 } = .ok (chain, mc.g.low.after) →
      seqs [.tick 1, rcode, .load m₁.nextSlot tagW (.slot mc.a) mc.o, chain] = mc.g.low.code →
      PlaceOk pe.toPairRuns mc.g.low.scope mc.g.low.before m₁
        ⟨rcode, .mem mc.a mc.o, .enum mc.payloads mc.lin⟩ scrut mc.g.st₂.tick
        { mc.g.fst₁ with cost := mc.g.fst₁.cost + 1 }
        { mc.g.fst₂ with cost := mc.g.fst₂.cost + 1 } fstP₁ fstP₂ mc.path →
      mc.g.Goal := by
  intro m₁ rcode tagW chain fstP₁ fstP₂ ihArms g₁ tagBytes chainOk hcode pok
  obtain ⟨eh₁, hh₁, h1⟩ := pok.found₁.at_
  obtain ⟨homeTy₁, addr₁, _⟩ := h1
  obtain ⟨eh₂, hh₂, h2⟩ := pok.found₂.at_
  obtain ⟨homeTy₂, addr₂, _⟩ := h2
  obtain ⟨pty, pb₁, eo₁⟩ := hmc.gok.ct.inv₁.tick.enumAtInfo hh₁ homeTy₁ hmc.hget₁
  obtain ⟨_, pb₂, eo₂⟩ := hmc.gok.ct.inv₂.tick.enumAtInfo hh₂ homeTy₂ hmc.hget₂
  have hk₂ := eo₂.getTy
  rw [eo₁.getTy, Option.some.injEq] at hk₂
  subst hk₂
  have aBelow : mc.a < m₁.nextSlot := (pok.found₁.below mc.a (by simp [locSlots])).1
  let fstL₁ : Flat.State 64 :=
    { fstP₁ with frame := fstP₁.frame.set m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  let fstL₂ : Flat.State 64 :=
    { fstP₂ with frame := fstP₂.frame.set m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  have r₁L := hmc.gok.ct.reach₁ (matchEnum_load_tag (dst := m₁.nextSlot) hmc.gok.ct.inv₁.tick
    hh₁ homeTy₁ tagBytes eo₁.small eo₁.sizeGe eo₁.tagRead addr₁ pok.found₁.fresh)
  have r₂L := hmc.gok.ct.reach₂ (matchEnum_load_tag (dst := m₁.nextSlot) hmc.gok.ct.inv₂.tick
    hh₂ homeTy₂ tagBytes eo₁.small eo₂.sizeGe eo₂.tagRead addr₂ pok.found₂.fresh)
  have slL := (SafeFlatBr.reaches (SafeFlatBr.load (pub := .ofSlot mc.a) (brs := noBr) (by simp))
    (FrameAgree.ofSlot (pok.found₁.fresh.dataAddr.trans
      (hmc.gok.ct.dataAddrEq.trans pok.found₂.fresh.dataAddr.symm)) (pok.memEq mc.a mc.o rfl))
    r₁L r₂L).1
  have gM : Alloc.Grows mc.g.low.before { m₁ with nextSlot := m₁.nextSlot + 1 } :=
    g₁.trans (Alloc.Grows.bump _ 1)
  have mkCR : ∀ fstL : Flat.State 64, fstL.frame.slots m₁.nextSlot = BitVec.ofNat 64 mc.tag →
      ChainReady { m₁ with nextSlot := m₁.nextSlot + 1 } fstL (.slot m₁.nextSlot) [] mc.tag :=
    fun _ hs => ⟨by decide, by simp [hs], by
      rintro _ ⟨⟩
      dsimp only
      omega, eo₁.small, by simp⟩
  obtain ⟨href, slChain⟩ := arms_sameLeak
    (P := RefAgree mc.g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop)
    arms 0 _ mc.g.low.after chain fstL₁ fstL₂ chainOk
    (mkCR fstL₁ (by simp [fstL₁, Flat.Frame.set]))
    (mkCR fstL₂ (by simp [fstL₂, Flat.Frame.set])) (Nat.zero_le _) (by simp [hmc.hat])
    (fun arm₀ m₀ _ _ hat₀ lowA g₀ g₁' fstA₁ fstA₂ freshT₁ freshT₂ => by
      simp only [Nat.sub_zero, hmc.hat, Option.some.injEq] at hat₀
      subst hat₀
      exact matchEnum_arm_sameLeak mc hmc (sameLeakArmsHyp_at ihArms hmc.hat) eo₁.getTy
        lowA gM g₀ g₁' aBelow (pok.memEq mc.a mc.o rfl)
        (pok.found₁.fresh.trans (OnlyFresh.set g₁.slots (BitVec.ofNat 64 mc.tag)))
        (pok.found₂.fresh.trans (OnlyFresh.set g₁.slots (BitVec.ofNat 64 mc.tag)))
        freshT₁ freshT₂ (by simp [Nat.ne_of_lt aBelow]) (by simp [Nat.ne_of_lt aBelow])
        ⟨eh₁, pb₁, hh₁, homeTy₁, eo₁.penc, eo₁.payIn, eo₁.payRead, eo₁.payRd, addr₁⟩
        ⟨eh₂, pb₂, hh₂, homeTy₂, eo₂.penc, eo₂.payIn, eo₂.payRead, eo₂.payRd, addr₂⟩)
  exact ⟨by
      rw [hmc.hout₁, hmc.hout₂]
      exact href,
    by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal (hmc.gok.ct.reach₁ pok.found₁.reach)
        (hmc.gok.ct.reach₂ pok.found₂.reach) pok.sameLeak (SameLeak.seq_normal r₁L r₂L slL slChain))⟩

/-- Leakage proof for `.matchEnum scrut arms`. -/
private theorem matchEnum_sameLeak {pe : PairEnv} {scrut : Core.Place} {arms : ExpList}
    (ihArms : SameLeakArmsHyp pe arms) :
    SameLeakHyp pe (.matchEnum scrut arms) := SameLeakHyp.ofCtx fun g hg => by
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
  simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth, hg.ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hres₁ : scrut.resolve .w64 g.st₁ <;> simp [hres₁] at ev₁
  rename_i path
  have hres₂ : scrut.resolve .w64 g.st₂ = some path := by
    rw [← Rel.resolve_eq hg.ct.rel mct.plOk (LabelTree.not_allSecret_of_not_isSecret mct.pub)
      mct.idx, hres₁]
  cases hget₁ : g.st₁.get path <;> simp [hget₁] at ev₁
  rename_i v₁
  cases v₁ <;> simp only [reduceCtorEq, Option.map_eq_some_iff] at ev₁
  rename_i tag payload
  obtain ⟨outArm₁, evalArms₁, hout₁⟩ := ev₁
  have hget₂ := matchEnum_get_eq hg.ct.rel mct.plOk mct.pub hres₁ hget₁
  simp only [hres₂, hget₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨outArm₂, evalArms₂, hout₂⟩ := ev₂
  obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁
  have evalA₂ : arm.eval pe.run₂.core (g.st₂.tick.push payload) = some outArm₂ := by
    rwa [← (armAt_some hat).eval]
  obtain ⟨_, _, pok⟩ := resolvePlace_sameLeak hg.ct.tick hg.r₁.before.agrees scrut rOk.1
    typedP' (viewPlace_of_placeLabel' mct.plOk) mct.idx
    ((Core.Place.resolve_addSteps .w64 g.st₁ 1 scrut).trans hres₁)
  have hrty := resolvePlace_ty hg.r₁.before.agrees scrut rOk.1 typedP'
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
      have hchain : lowerArms g.low.scope payloads arms 0 (.slot m₁.nextSlot)
          (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) g.low.dest
          { m₁ with nextSlot := m₁.nextSlot + 1 } = .ok (chain, g.low.after) := by
        rw [← haC]
        exact chainOk.1
      exact matchEnum_dispatch
        ⟨g, arm, payloads, lin, path, tag, a, o, payload, pl, oa, outArm₁, outArm₂⟩
        ⟨hg, hout₁.symm, hout₂.symm, mct.plOk, hres₁, hres₂, hget₁, hget₂, hat, evalA₁, evalA₂,
          armsTyOk, ⟨_, borrowedArms⟩, hoa, hlowOk⟩
        ihArms g₁ tagBytes hchain hcode pok
    | _ => exact (M.refuse_ok.1 rest).elim
  | _ => cases loc <;> exact (M.refuse_ok.1 rest).elim

/-! ## Loops (reusing `Lower.Sim.LoopRun`) -/

/-- Unpack `lowerExp` on `.loop` into `Lower.Sim.LoopCode.Ok`. -/
private theorem loop_lowered_ok {low : Lowered} :
    ∀ {ty : Core.Scalar} {lo hi : Atom} {limit : Nat} {body : Exp},
      ¬ (low.scope.width.bytes < ty.bytes low.scope.width) →
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after) →
      ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  intro ty lo hi limit body hnw h
  obtain ⟨rlo, afterLo, loOk⟩ := mBind_ok (by
    simpa only [lowerExp_loop, hnw, ↓reduceIte] using h)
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
    exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1,
      hiOk.1, by simp [CounterHome, LoopCode.afterSlots, hb], innerOk.1, after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, _, offOk⟩ := mBind_ok inner
    obtain ⟨w, _, wOk⟩ := mBind_ok (freshSlot_bind_ok offOk.2)
    obtain ⟨innerCode, _, innerOk⟩ := mBind_ok (mPure_bind_ok wOk.2)
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 innerOk.2
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk.1
    exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1,
      hiOk.1, by
        simp only [CounterHome, hb, ite_true]
        exact ⟨off, _, _, w, offOk.1, rfl, rfl, wBytes, rfl, rfl⟩,
      innerOk.1, after, codeEq.symm⟩

/-- The counter-store preamble of a lowered loop is `SafeFlat` given a public counter slot. -/
private theorem loop_store_safe {c : LoopCode} {scope : Lower.Scope} :
    ∀ {ty : Core.Scalar} {lo hi : Atom} {body : Exp} {low : Lowered},
      c.Ok scope ty lo hi body low →
      ∃ postS, SafeFlat (.ofSlot c.counter) c.store postS := by
  intro ty lo hi body low codeOk
  have home := codeOk.home
  unfold CounterHome at home
  split at home
  · obtain ⟨_, _, h1⟩ := home
    obtain ⟨_, _, h2⟩ := h1
    obtain ⟨_, rfl, h3⟩ := h2
    obtain ⟨_, h4⟩ := h3
    obtain ⟨_, _, storeEq⟩ := h4
    rw [storeEq]
    exact ⟨_, SafeFlatBr.seq .frameAddr (.store (by simp))⟩
  · rw [home.2.1]
    exact ⟨_, .skip⟩

/-- When `h ≤ i`, a loop iteration immediately exits via `br 1` with equal leakage traces. -/
private theorem loop_iter_exit {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : LoopCode} {i h : Nat}
    {f₁ f₂ : Flat.State 64} :
    i < 2 ^ 64 → h < 2 ^ 64 → h ≤ i →
    f₁.frame.slots c.counter = BitVec.ofNat 64 i → f₁.frame.slots c.bound = BitVec.ofNat 64 h →
    f₂.frame.slots c.counter = BitVec.ofNat 64 i → f₂.frame.slots c.bound = BitVec.ofNat 64 h →
    SameLeak lctx₁ lctx₂ (.loop c.iteration) f₁ f₂ := by
  intro hsmall hUpper hle hc₁ hb₁ hc₂ hb₂
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 h) = 0#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall,
      Nat.mod_eq_of_lt hUpper, Nat.not_lt.2 hle]
  have mkExit : ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64),
      f.frame.slots c.counter = BitVec.ofNat 64 i → f.frame.slots c.bound = BitVec.ofNat 64 h →
      ∃ fe, Flat.exec ctx fe c.iteration f = .branch 1 { f with frame := f.frame.set c.test 0#64 } :=
    fun ctx f hc hb =>
      ⟨_, exec_seq_normal (by
          simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, hc, hb, hult] :
            Flat.exec ctx 1 (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f =
              .normal { f with frame := f.frame.set c.test 0#64 })
        (exec_seq_stop
          (second := seqs [c.store, .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0])
          (by
            simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots] :
              Flat.exec ctx 2 (.ite (.slot c.test) .skip (.br 1))
                { f with frame := f.frame.set c.test 0#64 } =
                .branch 1 { f with frame := f.frame.set c.test 0#64 }) (by simp)) (by simp)⟩
  obtain ⟨_, he₁⟩ := mkExit lctx₁.ctx f₁ hc₁ hb₁
  obtain ⟨_, he₂⟩ := mkExit lctx₂.ctx f₂ hc₂ hb₂
  refine SameLeak.loop_stop he₁ he₂ (.inr (.inl ⟨0, _, rfl⟩)) (.inr (.inl ⟨0, _, rfl⟩)) ?_
  simp only [LoopCode.iteration, seqs]
  refine SameLeak.bin_nvl_seq rfl ?_
  simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
  exact SameLeak.seq_stop (f₁ := 2) (f₂ := 2)
    (o₁ := .branch 1 { f₁ with frame := f₁.frame.set c.test 0#64 })
    (o₂ := .branch 1 { f₂ with frame := f₂.frame.set c.test 0#64 })
    (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots])
    (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots])
    (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩)
    (SameLeak.ite_false (by simp [Flat.Operand.eval, Frame.set_slots])
      (by simp [Flat.Operand.eval, Frame.set_slots]) ⟨1, 1, [], rfl, rfl⟩)

/-- Outcome of a continuing or normal loop-body execution. This is proof-only evidence
returned by `loop_body_cont`. -/
private structure LoopContOut (run : Run .w64) (low : Lowered) (c : LoopCode) (ty : Core.Scalar)
    (tyBody : Option Ty) (fstS m : Flat.State 64) (stB : Core.State) : Prop where
  /-- `.block c.inner` reaches `m` -/
  reach : Reaches run.flat (.block c.inner) fstS m
  /-- outer live slots and cells are preserved -/
  keeps : Keeps run (c.bodyScope low.scope ty) c.inBody tyBody .none fstS m
  /-- body-scope invariant holds at `stB, m` -/
  inv : Inv run (c.bodyScope low.scope ty) c.inBody stB m

/-- Unpack a continuing or normal loop-body `Finish` into `LoopContOut`. -/
private theorem loop_body_cont {run : Run .w64} {low : Lowered} {c : LoopCode} {ty : Core.Scalar} :
    ∀ {tyBody : Option Ty} {fstS : Flat.State 64} {fB : Nat} {sig : Signal} {stB : Core.State},
      Finish run (c.bodyScope low.scope ty) c.inBody tyBody .none fstS ⟨sig, stB⟩
        (Flat.exec run.flat fB c.inner fstS) → (sig = .cont ∨ ∃ v, sig = .normal v) →
      ∃ m, LoopContOut run low c ty tyBody fstS m stB := by
  intro tyBody fstS fB sig stB fin hs
  cases h' : Flat.exec run.flat fB c.inner fstS with
  | normal m =>
    rcases hs with rfl | ⟨_, rfl⟩
    · simp [h', Finish] at fin
    rw [h'] at fin
    exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2.1⟩
  | branch d m =>
    rcases hs with rfl | ⟨_, rfl⟩
    · rw [h'] at fin
      rcases fin.2.1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
      · cases hbad
      exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2⟩
    · simp [h', Finish] at fin
  | _ => rcases hs with rfl | ⟨_, rfl⟩ <;> simp [h', Finish] at fin

/-- Outcome of a `brk` or `ret` loop-body execution stopping `c.iteration`. This is proof-only
evidence returned by `loop_body_stop`. -/
private structure LoopStopOut (lr : LoopRun .w64) (ctx : Flat.Ctx 64)
    (f fstS : Flat.State 64) (fb : Nat) (o : Flat.Outcome 64) : Prop where
  /-- `.block lr.code.inner` evaluates to `o` -/
  execBlk : Flat.exec ctx fb (.block lr.code.inner) fstS = o
  /-- `o` is either a loop-exiting branch (`d + 1`) or a function return -/
  stop : (∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')
  /-- `lr.code.iteration` stops with the same outcome `o` -/
  execIter : ∃ fi, Flat.exec ctx fi lr.code.iteration f = o

/-- Unpack a `brk` or `ret` loop-body `Finish` into `LoopStopOut` via `LoopRun.Head.prefix`. -/
private theorem loop_body_stop {lr : LoopRun .w64} {ctx : Flat.Ctx 64} :
    ∀ {tyBody : Option Ty} {i : Nat} {st stB : Core.State} {f fstS : Flat.State 64}
      {fB : Nat} {sig : Signal},
      lr.run.flat = ctx → lr.Ok → lr.Head i st f → i < lr.upper →
      Reaches lr.run.flat lr.code.store { f with frame := f.frame.set lr.code.test 1 } fstS →
      Finish lr.run lr.bodyScope lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
        (Flat.exec lr.run.flat fB lr.code.inner fstS) →
      (sig = .brk ∨ ∃ v, sig = .ret v) →
      ∃ fb o, LoopStopOut lr ctx f fstS fb o := by
  intro tyBody i st stB f fstS fB sig hctx ok head below store fin hs
  have wrap : ∀ {o}, Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = o →
      ((∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')) →
      ∃ fi, Flat.exec ctx fi lr.code.iteration f = o := by
    intro o eb ho
    have hno : o ≠ .outOfFuel := by
      rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hstop : ∀ mid, o ≠ .normal mid := by
      rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hends := head.prefix ok below store
      (rest := [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
      (Ends.seqs_stop ⟨hno, fB + 1, eb⟩ hstop)
    obtain ⟨fi, hfi⟩ := hends.2
    rw [hctx] at hfi
    exact ⟨fi, hfi⟩
  cases h' : Flat.exec lr.run.flat fB lr.code.inner fstS with
  | branch d m =>
    rcases hs with rfl | ⟨_, rfl⟩
    · rw [h'] at fin
      rcases fin.2.1 with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · have eb : Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = .branch 1 m := by
          simp only [Flat.exec, h']
        exact ⟨fB + 1, .branch 1 m, by
            rw [← hctx]
            exact eb,
          .inl ⟨0, m, rfl⟩, wrap eb (.inl ⟨0, m, rfl⟩)⟩
      · cases hbad
    · simp [h', Finish] at fin
  | ret vs m =>
    rcases hs with rfl | ⟨_, rfl⟩
    · simp [h', Finish] at fin
    have eb : Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = .ret vs m := by
      simp only [Flat.exec, h']
    exact ⟨fB + 1, .ret vs m, by
        rw [← hctx]
        exact eb,
      .inr ⟨vs, m, rfl⟩, wrap eb (.inr ⟨vs, m, rfl⟩)⟩
  | _ => rcases hs with rfl | ⟨_, rfl⟩ <;> simp [h', Finish] at fin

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
private abbrev LoopCtx.lr₁ {pe ty lo hi limit body}
    (lc : LoopCtx pe ty lo hi limit body) : LoopRun .w64 :=
  ⟨pe.run₁, lc.g.low, lc.g.chk, lc.c, ty, lo, hi, limit, body, lc.g.fst₁, lc.g.out₁, lc.upper⟩

/-- Second `LoopRun` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr₂ {pe ty lo hi limit body}
    (lc : LoopCtx pe ty lo hi limit body) : LoopRun .w64 :=
  ⟨pe.run₂, lc.g.low, lc.g.chk, lc.c, ty, lo, hi, limit, body, lc.g.fst₂, lc.g.out₂, lc.upper⟩

/-- Proof-only invariants and induction hypothesis for `LoopCtx`. -/
private structure LoopCtx.Ok {pe ty lo hi limit body}
    (lc : LoopCtx pe ty lo hi limit body) : Prop where
  /-- ambient expression context is valid -/
  gok : lc.g.Ok
  /-- first `LoopRun.Ok` bundle -/
  ok₁ : lc.lr₁.Ok
  /-- second `LoopRun.Ok` bundle -/
  ok₂ : lc.lr₂.Ok
  /-- induction hypothesis for the loop body -/
  ihBody : SameLeakHyp pe body
  /-- body typing evidence -/
  typedBody : Check.typeOf ((lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true) body =
    .ok lc.tyBody
  /-- body constant-time label check -/
  hoB : LabelCheck.ctCheck ⟨pe.lctx₁.labels, lc.g.retTree⟩
    (⟨.leaf false, false⟩ :: lc.g.cells) false body = .ok lc.oB
  /-- body constant-time lowering check -/
  hlowB : ctLowerOk ⟨pe.lctx₁.labels, lc.g.retTree⟩
    (⟨.leaf false, false⟩ :: lc.g.cells) false body = true

/-- Outcome of one loop body execution across both runs. This is proof-only evidence returned by
`loop_iter_body`. -/
private structure LoopBodyOut {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (fstS₁ fstS₂ : Flat.State 64) (oBody₁ oBody₂ : Core.Outcome) : Prop where
  /-- reference agreement after the body -/
  href : RefAgree (⟨.leaf false, false⟩ :: lc.g.cells) oBody₁.state oBody₂.state
  /-- equal Flat leakage traces on `lc.c.inner` -/
  sl : SameLeak pe.lctx₁ pe.lctx₂ lc.c.inner fstS₁ fstS₂
  /-- first body finishes in Flat -/
  fin₁ : ∃ f₁B, Finish pe.run₁ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody lc.tyBody .none
    fstS₁ oBody₁ (Flat.exec pe.run₁.flat f₁B lc.c.inner fstS₁)
  /-- second body finishes in Flat -/
  fin₂ : ∃ f₂B, Finish pe.run₂ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody lc.tyBody .none
    fstS₂ oBody₂ (Flat.exec pe.run₂.flat f₂B lc.c.inner fstS₂)
  /-- Core label-soundness lockstep relation on the body's outcomes -/
  lock : LabelSound.Lock ⟨pe.lctx₁.labels, lc.g.retTree⟩
    (⟨.leaf false, false⟩ :: lc.g.cells) lc.oB oBody₁ oBody₂

/-- Run the induction hypothesis on one loop iteration's body. -/
private theorem loop_iter_body {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (hlc : lc.Ok) :
    ∀ {i s₁ s₂ fstS₁ fstS₂ oBody₁ oBody₂},
      Inv pe.run₁ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody (s₁.push (.scalar ty i)) fstS₁ →
      Inv pe.run₂ (lc.c.bodyScope lc.g.low.scope ty) lc.c.inBody (s₂.push (.scalar ty i)) fstS₂ →
      body.eval pe.run₁.core (s₁.push (.scalar ty i)) = some oBody₁ →
      body.eval pe.run₂.core (s₂.push (.scalar ty i)) = some oBody₂ →
      (∀ v ∈ Borrow.NoAlias.visits pe.run₁.core body (s₁.push (.scalar ty i)),
        VisitOk .w64 pe.run₁.core v) →
      (∀ v ∈ Borrow.NoAlias.visits pe.run₂.core body (s₂.push (.scalar ty i)),
        VisitOk .w64 pe.run₂.core v) →
      LabelSound.Rel pe.lctx₁.labels lc.g.cells s₁ s₂ → RefAgree lc.g.cells s₁ s₂ →
      (∀ x ∈ Borrow.NoAlias.visits pe.run₁.core body (s₁.push (.scalar ty i)),
        TypeSound.Typed pe.run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits pe.run₂.core body (s₂.push (.scalar ty i)),
        TypeSound.Typed pe.run₂.core x) →
      LoopBodyOut lc fstS₁ fstS₂ oBody₁ oBody₂ := by
  intro i s₁ s₂ fstS₁ fstS₂ oBody₁ oBody₂ invS₁ invS₂ hev₁ hev₂ hsd₁ hsd₂ hrel href htyp₁ htyp₂
  have hrf : Borrow.NoAlias.refFree (.scalar ty i) = true := rfl
  have hrelB := LabelSound.Rel.push_free (tree := .leaf false) hrel hrf hrf
    (ValAgree.refl (.leaf false) _)
  have hagB : Agrees (lc.c.bodyScope lc.g.low.scope ty)
      ((lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true) :=
    { hlc.ok₁.agrees.push (.scalar ty) lc.c.home (binder := .counter) (writable := false) rfl with
      inLoop := rfl }
  let bodyLow : Lowered := ⟨lc.c.bodyScope lc.g.low.scope ty, .none, lc.c.inBody, lc.c.afterBody,
    lc.c.inner⟩
  let bodyChk : Checked := ⟨(lc.g.chk.ctx.push (.scalar ty) .counter).withLoop true, lc.tyBody,
    lc.g.chk.loans, lc.g.chk.liveAfter ++ Borrow.usedLevels lc.g.chk.ctx (.loop ty lo hi limit body)⟩
  have hafter : lc.g.low.after = { lc.c.afterBody with dataTop := lc.c.afterHi.dataTop } :=
    hlc.ok₁.code.after
  have hf₁ : bodyLow.after.dataMax ≤ pe.run₁.dataBytes := by
    simpa [bodyLow, hafter] using hlc.ok₁.fits
  have hw₁ : bodyLow.after.work ≤ pe.run₁.work := by
    simpa [bodyLow, hafter] using hlc.ok₁.workFits
  have hf₂ : bodyLow.after.dataMax ≤ pe.run₂.dataBytes := by
    simpa [bodyLow, hafter] using hlc.ok₂.fits
  have hw₂ : bodyLow.after.work ≤ pe.run₂.work := by
    simpa [bodyLow, hafter] using hlc.ok₂.workFits
  have rB₁ : OneRun pe.run₁ bodyLow bodyChk body (s₁.push (.scalar ty i)) fstS₁ oBody₁ :=
    ⟨⟨hlc.ok₁.code.body, hf₁, hw₁, hlc.typedBody, hlc.ok₁.borrowed, hagB,
      hlc.ok₁.callees, invS₁, hsd₁, fun _ _ => destOk_none⟩, hev₁, htyp₁⟩
  have rB₂ : OneRun pe.run₂ bodyLow bodyChk body (s₂.push (.scalar ty i)) fstS₂ oBody₂ :=
    ⟨⟨hlc.ok₂.code.body, hf₂, hw₂, hlc.typedBody, hlc.ok₂.borrowed, hagB,
      hlc.ok₂.callees, invS₂, hsd₂, fun _ _ => destOk_none⟩, hev₂, htyp₂⟩
  have rctxB := hlc.gok.rctx.sub fun _ _ m => by simpa [Lower.callSites] using m
  have ctB := hlc.gok.ct.update invS₁ invS₂ hrelB (refAgree_push_nonref href)
  obtain ⟨hrefAfter, slB⟩ := hlc.ihBody ctB rctxB rB₁ rB₂ hlc.hoB hlc.hlowB
    (DestAgree.nonMem (by simp [bodyLow]) (by simp [bodyLow])) (fun _ _ h => by cases h)
  exact ⟨hrefAfter, slB, rB₁.finish, rB₂.finish,
    rctxB.lock hlc.hoB hrelB rB₁.typed rB₂.typed (fun _ _ m => m) hev₁ hev₂⟩

/-- Outcome of advancing one continuing iteration of a lowered loop. This is proof-only
evidence returned by `loop_step_next`. -/
private structure LoopNextOut (lr : LoopRun .w64) (ctx : Flat.Ctx 64) (i : Nat)
    (stB : Core.State) (f fstS fstB : Flat.State 64) : Prop where
  /-- `.block lr.code.inner` reaches `fstB` -/
  reachBlk : Reaches ctx (.block lr.code.inner) fstS fstB
  /-- `lr.code.iteration` branches back to the loop head with incremented counter -/
  execIter : ∃ fe, Flat.exec ctx fe lr.code.iteration f =
    .branch 0 { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1)) }
  /-- `LoopRun.Head` holds for iteration `i + 1` -/
  headNext : lr.Head (i + 1) stB.pop
    { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1)) }

/-- Advance one continuing iteration (`normal` or `cont`) using `LoopRun.Entered.leave` and
`LoopRun.Head.prefix`. -/
private theorem loop_step_next {lr : LoopRun .w64} {ctx : Flat.Ctx 64} :
    ∀ {tyBody i k st stB f fstS sig fB},
      lr.run.flat = ctx → lr.Ok → lr.Head i st f → lr.upper - i = k + 1 →
      Reaches lr.run.flat lr.code.store { f with frame := f.frame.set lr.code.test 1 } fstS →
      lr.Entered i st fstS →
      lr.body.eval lr.run.core (st.push (.scalar lr.ty i)) = some ⟨sig, stB⟩ →
      (sig = .cont ∨ ∃ v, sig = .normal v) →
      Finish lr.run lr.bodyScope lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
        (Flat.exec lr.run.flat fB lr.code.inner fstS) →
      ∃ fstB, LoopNextOut lr ctx i stB f fstS fstB := by
  intro tyBody i k st stB f fstS sig fB hctx ok head hn store ent hev hsig fin
  have below : i < lr.upper := by omega
  obtain ⟨fstB, lco⟩ := loop_body_cont fin hsig
  have atL := ent.leave ok head ⟨lco.keeps, lco.inv⟩
  let fstN : Flat.State 64 :=
    { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1)) }
  have rInc : Reaches lr.run.flat (.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1))
      fstB fstN :=
    ⟨1, by
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, atL.counter, Flat.BinOp.eval,
        BitVec.ofNat_add, fstN]
      rfl⟩
  have hends := head.prefix ok below store
    (rest := [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
    (Ends.seqs_cons lco.reach (Ends.seqs_cons rInc (Ends.br fstN 0)))
  obtain ⟨fe, hfe⟩ := hends.2
  have hiter : Exp.iterate lr.step (lr.upper - (i + 1)) (i + 1) stB.pop = some lr.out := by
    have hit := head.iterate
    rw [hn] at hit
    simp only [Exp.iterate, LoopRun.step, hev, Option.map_some, Outcome.pop] at hit
    rw [show lr.upper - (i + 1) = k by omega]
    rcases hsig with rfl | ⟨_, rfl⟩ <;> exact hit
  have hsd : ∀ v ∈ Borrow.NoAlias.visitIterate lr.visitStep lr.step (lr.upper - (i + 1))
      (i + 1) stB.pop, VisitOk .w64 lr.run.core v := by
    intro v mv
    apply head.sound v
    rw [hn]
    simp only [Borrow.NoAlias.visitIterate, LoopRun.step, hev, Option.map_some, Outcome.pop,
      List.mem_append]
    rw [show lr.upper - (i + 1) = k by omega] at mv
    rcases hsig with rfl | ⟨_, rfl⟩ <;> exact .inr mv
  exact ⟨fstB, Reaches.of_ctx hctx lco.reach, ⟨fe, by rwa [← hctx]⟩,
    ⟨⟨(OnlyFresh.set ok.grows.1.slots _).inv atL.inv,
      atL.keeps.then (OnlyFresh.set ok.grows.1.slots _).keeps,
      by
        simp
        rfl,
      by
        change (fstB.frame.set lr.code.counter (BitVec.ofNat 64 (i + 1))).slots
          lr.code.bound = _
        simp [Frame.set_slots, atL.bound]
        rfl⟩,
      by
        have := ok.upper
        omega, hiter, hsd⟩⟩

/-- Prefix leakage wrapper for one loop iteration once `i < upper` and `store` executes. -/
private theorem loop_iter_prefix {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : LoopCode} :
    ∀ {i upper f₁ f₂ fstS₁ fstS₂ tail}, i < 2 ^ 64 → upper < 2 ^ 64 → i < upper →
      f₁.frame.slots c.counter = BitVec.ofNat 64 i → f₁.frame.slots c.bound = BitVec.ofNat 64 upper →
      f₂.frame.slots c.counter = BitVec.ofNat 64 i → f₂.frame.slots c.bound = BitVec.ofNat 64 upper →
      Reaches lctx₁.ctx c.store { f₁ with frame := f₁.frame.set c.test 1 } fstS₁ →
      Reaches lctx₂.ctx c.store { f₂ with frame := f₂.frame.set c.test 1 } fstS₂ →
      SameLeak lctx₁ lctx₂ c.store
        { f₁ with frame := f₁.frame.set c.test 1 } { f₂ with frame := f₂.frame.set c.test 1 } →
      SameLeak lctx₁ lctx₂ tail fstS₁ fstS₂ →
      SameLeak lctx₁ lctx₂ (.seq (.bin c.test .ult (.slot c.counter) (.slot c.bound))
        (.seq (.ite (.slot c.test) .skip (.br 1)) (.seq c.store tail))) f₁ f₂ := by
  intro i upper f₁ f₂ fstS₁ fstS₂ tail hsmall hUpper below hc₁ hb₁ hc₂ hb₂ st₁ st₂ slS slTail
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 upper) = 1#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall,
      Nat.mod_eq_of_lt hUpper, below]
  refine SameLeak.bin_nvl_seq rfl ?_
  simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
  have rIte : ∀ {ctx : Flat.Ctx 64} {f : Flat.State 64},
      Reaches ctx (.ite (.slot c.test) .skip (.br 1))
        { f with frame := f.frame.set c.test 1#64 } { f with frame := f.frame.set c.test 1#64 } :=
    ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
  exact SameLeak.seq_normal rIte rIte
    (SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots])
      (by simp [Flat.Operand.eval, Frame.set_slots]) ⟨1, 1, [], rfl, rfl⟩)
    (SameLeak.seq_normal st₁ st₂ slS slTail)

/-- Inductive hypothesis for `loop_iter_sameLeak` at remaining iteration count `k`. -/
private abbrev LoopIH {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (k : Nat) : Prop :=
  ∀ i' (s₁' s₂' : Core.State) (f₁' f₂' : Flat.State 64),
    lc.upper - i' = k → lc.lr₁.Head i' s₁' f₁' → lc.lr₂.Head i' s₂' f₂' →
    LabelSound.Rel pe.lctx₁.labels lc.g.cells s₁' s₂' → RefAgree lc.g.cells s₁' s₂' →
    (∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₁.visitStep lc.lr₁.step k i' s₁',
      TypeSound.Typed pe.run₁.core x) →
    (∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₂.visitStep lc.lr₂.step k i' s₂',
      TypeSound.Typed pe.run₂.core x) →
    RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁' f₂'

/-- Dispatch the body outcome (`normal`/`cont` vs `brk`/`ret`) inside one loop iteration. -/
private theorem loop_iter_after_body {pe ty lo hi limit body}
    (lc : LoopCtx pe ty lo hi limit body) (hlc : lc.Ok) :
    ∀ {k i s₁ s₂ f₁ f₂ fstS₁ fstS₂ oBody₁ oBody₂}, LoopIH lc k →
      lc.upper - i = k + 1 → lc.lr₁.Head i s₁ f₁ → lc.lr₂.Head i s₂ f₂ →
      Reaches pe.run₁.flat lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 } fstS₁ →
      Reaches pe.run₂.flat lc.c.store { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₂ →
      lc.lr₁.Entered i s₁ fstS₁ → lc.lr₂.Entered i s₂ fstS₂ →
      body.eval pe.run₁.core (s₁.push (.scalar ty i)) = some oBody₁ →
      body.eval pe.run₂.core (s₂.push (.scalar ty i)) = some oBody₂ →
      LoopBodyOut lc fstS₁ fstS₂ oBody₁ oBody₂ →
      (∀ {tail}, SameLeak pe.lctx₁ pe.lctx₂ tail fstS₁ fstS₂ →
        SameLeak pe.lctx₁ pe.lctx₂ (.seq (.bin lc.c.test .ult (.slot lc.c.counter) (.slot lc.c.bound))
          (.seq (.ite (.slot lc.c.test) .skip (.br 1)) (.seq lc.c.store tail))) f₁ f₂) →
      (∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₁.visitStep lc.lr₁.step (k + 1) i s₁,
        TypeSound.Typed pe.run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₂.visitStep lc.lr₂.step (k + 1) i s₂,
        TypeSound.Typed pe.run₂.core x) →
      RefAgree lc.g.cells lc.g.out₁.state lc.g.out₂.state ∧
        SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁ f₂ := by
  intro k i s₁ s₂ f₁ f₂ fstS₁ fstS₂ oBody₁ oBody₂ ih hn head₁ head₂ store₁ store₂ ent₁ ent₂
    hev₁ hev₂ bo wrap htyp₁ htyp₂
  have hct := hlc.gok.ct
  have below : i < lc.upper := by omega
  have hit₁ := head₁.iterate
  have hit₂ := head₂.iterate
  rw [show lc.lr₁.upper - i = k + 1 from hn] at hit₁
  rw [show lc.lr₂.upper - i = k + 1 from hn] at hit₂
  simp only [Exp.iterate, LoopRun.step, hev₁, hev₂, Option.map_some] at hit₁ hit₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step] at htyp₁ htyp₂
  obtain ⟨_, fin₁B⟩ := bo.fin₁
  obtain ⟨_, fin₂B⟩ := bo.fin₂
  have hag := bo.lock.agree (ctCheck_exit_false' hlc.hoB)
  rcases oBody₁ with ⟨sig₁, stB₁⟩
  rcases oBody₂ with ⟨sig₂, stB₂⟩
  cases sig₁ with
  | normal _ | cont =>
    have hsig₂ : sig₂ = .cont ∨ ∃ v, sig₂ = .normal v := by
      cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
    obtain ⟨_, ln₁⟩ := loop_step_next hct.ctx₁ hlc.ok₁ head₁ hn store₁ ent₁ hev₁
      (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩) fin₁B
    obtain ⟨_, ln₂⟩ := loop_step_next hct.ctx₂ hlc.ok₂ head₂ hn store₂ ent₂ hev₂ hsig₂ fin₂B
    obtain ⟨_, he₁⟩ := ln₁.execIter
    obtain ⟨_, he₂⟩ := ln₂.execIter
    obtain ⟨hrefRest, slRest⟩ := ih (i + 1) stB₁.pop stB₂.pop _ _ (by omega)
      ln₁.headNext ln₂.headNext bo.lock.rel.pop bo.href.pop
      (fun _ mx => htyp₁ _ (by simp [hev₁, Outcome.pop, mx]))
      (fun _ mx => htyp₂ _ (by
        rcases hsig₂ with rfl | ⟨_, rfl⟩ <;> simp [hev₂, Outcome.pop, mx]))
    exact ⟨hrefRest, SameLeak.loop_step he₁ he₂ (wrap (SameLeak.seq_normal
      ln₁.reachBlk ln₂.reachBlk bo.sl.block
      (SameLeak.bin_nvl_seq rfl ⟨1, 1, [], rfl, rfl⟩))) slRest⟩
  | brk | ret _ =>
    have hsig₂ : sig₂ = .brk ∨ ∃ v, sig₂ = .ret v := by
      cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
    have hout : lc.g.out₁.state = stB₁.pop ∧ lc.g.out₂.state = stB₂.pop := by
      rcases hsig₂ with rfl | ⟨_, rfl⟩ <;>
        (simp only [Outcome.pop, Option.some.injEq] at hit₁ hit₂
         exact ⟨congrArg Core.Outcome.state hit₁.symm, congrArg Core.Outcome.state hit₂.symm⟩)
    obtain ⟨_, _, ls₁⟩ := loop_body_stop hct.ctx₁ hlc.ok₁ head₁ below store₁ fin₁B
      (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
    obtain ⟨_, _, ls₂⟩ := loop_body_stop hct.ctx₂ hlc.ok₂ head₂ below store₂ fin₂B hsig₂
    obtain ⟨_, ei₁⟩ := ls₁.execIter
    obtain ⟨_, ei₂⟩ := ls₂.execIter
    exact ⟨by simpa [hout.1, hout.2] using bo.href.pop,
      SameLeak.loop_stop ei₁ ei₂ (.inr ls₁.stop) (.inr ls₂.stop)
        (wrap (SameLeak.seq_stop ls₁.execBlk ls₂.execBlk
          (ls₁.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr)
          (ls₂.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr) bo.sl.block))⟩

/-- One inductive step of `loop_iter_sameLeak` when `lc.upper - i = k + 1`. -/
private theorem loop_iter_step {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (hlc : lc.Ok) : ∀ {k}, LoopIH lc k → LoopIH lc (k + 1) := by
  intro k ih i s₁ s₂ f₁ f₂ hn head₁ head₂ hrel href htyp₁ htyp₂
  obtain ⟨_, hstore_sf⟩ := loop_store_safe hlc.ok₁.code
  have hct := hlc.gok.ct
  have hdaEq : pe.run₁.dataAddr = pe.run₂.dataAddr :=
    hct.inv₁.dataAddr.symm.trans (hct.dataAddrEq.trans hct.inv₂.dataAddr)
  have below : i < lc.upper := by omega
  have hit₁ := head₁.iterate
  have hit₂ := head₂.iterate
  rw [show lc.lr₁.upper - i = k + 1 from hn] at hit₁
  rw [show lc.lr₂.upper - i = k + 1 from hn] at hit₂
  simp only [Exp.iterate, LoopRun.step] at hit₁ hit₂
  cases hev₁ : body.eval pe.run₁.core (s₁.push (.scalar ty i)) <;> simp [hev₁] at hit₁
  rename_i oBody₁
  cases hev₂ : body.eval pe.run₂.core (s₂.push (.scalar ty i)) <;> simp [hev₂] at hit₂
  rename_i oBody₂
  obtain ⟨fstS₁, store₁, ent₁⟩ := head₁.enter hlc.ok₁ below
  obtain ⟨fstS₂, store₂, ent₂⟩ := head₂.enter hlc.ok₂ below
  have slS := (SafeFlatBr.reaches hstore_sf
    (FrameAgree.ofSlot (fst₁ := { f₁ with frame := f₁.frame.set lc.c.test 1 })
      (fst₂ := { f₂ with frame := f₂.frame.set lc.c.test 1 })
      (head₁.inv.dataAddr.trans (hdaEq.trans head₂.inv.dataAddr.symm))
      (by
        simp [Flat.Frame.set, head₁.counter, head₂.counter]
        rfl))
    (hct.reach₁ store₁) (hct.reach₂ store₂)).1
  have hsd₁ := head₁.sound
  have hsd₂ := head₂.sound
  rw [show lc.lr₁.upper - i = k + 1 from hn] at hsd₁
  rw [show lc.lr₂.upper - i = k + 1 from hn] at hsd₂
  have htyp₁' := htyp₁
  have htyp₂' := htyp₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep,
    LoopRun.step] at hsd₁ hsd₂ htyp₁' htyp₂'
  have bo := loop_iter_body lc hlc ent₁.inv ent₂.inv hev₁ hev₂
    (fun _ mv => hsd₁ _ (List.mem_append_left _ mv))
    (fun _ mv => hsd₂ _ (List.mem_append_left _ mv)) hrel href
    (fun _ mx => htyp₁' _ (List.mem_append_left _ mx))
    (fun _ mx => htyp₂' _ (List.mem_append_left _ mx))
  exact loop_iter_after_body lc hlc ih hn head₁ head₂ store₁ store₂ ent₁ ent₂ hev₁ hev₂ bo
    (fun {tail} slTail => loop_iter_prefix head₁.small hlc.ok₁.upper below head₁.counter
      head₁.bound head₂.counter head₂.bound (hct.reach₁ store₁) (hct.reach₂ store₂)
      slS (tail := tail) slTail)
    htyp₁ htyp₂

/-- Induct over the remaining loop iterations `n = upper - i` using `LoopRun.Head`. -/
private theorem loop_iter_sameLeak {pe ty lo hi limit body} (lc : LoopCtx pe ty lo hi limit body)
    (hlc : lc.Ok) : ∀ n, LoopIH lc n
  | 0 => fun i _ _ f₁ f₂ hn head₁ head₂ _ href _ _ => by
    have hit₁ := head₁.iterate
    have hit₂ := head₂.iterate
    rw [show lc.lr₁.upper - i = 0 from hn] at hit₁
    rw [show lc.lr₂.upper - i = 0 from hn] at hit₂
    simp only [Exp.iterate, Option.some.injEq] at hit₁ hit₂
    exact ⟨by simpa [← hit₁, ← hit₂] using href,
      loop_iter_exit head₁.small hlc.ok₁.upper (by
        change lc.upper ≤ i
        omega)
        head₁.counter head₁.bound head₂.counter head₂.bound⟩
  | n + 1 => loop_iter_step lc hlc (loop_iter_sameLeak lc hlc n)

/-- Build the initial `LoopRun.Head` state after loading `lo` and `hi` into `counter` and `bound`. -/
private theorem loop_mkInit {run : Run .w64} {low : Lowered} {chk : Checked} {c : LoopCode} :
    ∀ {ty lo hi limit l h body st} {fst fst₁' fst₂' : Flat.State 64} {out},
      c.Ok low.scope ty lo hi body low → Inv run low.scope low.before st fst →
      OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁' →
      OnlyFresh c.afterLo fst₁' fst₂' →
      c.loOp.eval fst₁'.frame = BitVec.ofNat 64 l → c.hiOp.eval fst₂'.frame = BitVec.ofNat 64 h →
      l < 2 ^ 64 →
      Exp.iterate (LoopRun.mk run low chk c ty lo hi limit body fst out h).step (h - l) l st.tick =
        some out →
      (∀ v ∈ Borrow.NoAlias.visitIterate
        (LoopRun.mk run low chk c ty lo hi limit body fst out h).visitStep
        (LoopRun.mk run low chk c ty lo hi limit body fst out h).step (h - l) l st.tick,
        VisitOk .w64 run.core v) →
      let s₁ : Flat.State 64 := { fst₂' with frame := fst₂'.frame.set c.bound (c.hiOp.eval fst₂'.frame) }
      let s₂ : Flat.State 64 := { s₁ with frame := s₁.frame.set c.counter (c.loOp.eval s₁.frame) }
      (LoopRun.mk run low chk c ty lo hi limit body fst out h).Head l st.tick s₂ := by
  intro ty lo hi limit l h body st fst fst₁' fst₂' out codeOk inv ofL ofH eL eH hlSmall hit hsd
  have gLo := grows_atomOperand' codeOk.lo
  have gHi := grows_atomOperand' codeOk.hi
  have hbc : c.bound ≠ c.counter := by simp [LoopCode.bound, LoopCode.counter]
  have hleBnd : low.before.nextSlot ≤ c.bound := by
    show _ ≤ c.afterHi.nextSlot + 1
    have := gLo.slots
    have := gHi.slots
    omega
  let s₁ : Flat.State 64 := { fst₂' with frame := fst₂'.frame.set c.bound (c.hiOp.eval fst₂'.frame) }
  have ofAll : OnlyFresh low.before { fst with cost := fst.cost + 1 }
      { s₁ with frame := s₁.frame.set c.counter (c.loOp.eval s₁.frame) } :=
    ((ofL.trans (ofH.mono gLo.slots)).trans (OnlyFresh.set (fst := fst₂') hleBnd _)).trans
      (OnlyFresh.set (fst := s₁) (gLo.trans gHi).slots _)
  refine ⟨⟨ofAll.inv inv.tick, Keeps.tick.then ofAll.keeps, ?_, ?_⟩, hlSmall, hit, hsd⟩
  · simp only [Frame.set_slots, ↓reduceIte]
    show c.loOp.eval s₁.frame = BitVec.ofNat 64 l
    rw [← eL, (ofH.trans (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
      (by
        have := gHi.slots
        omega) _)).operand fun k hk => by
        have hlo := codeOk.lo
        rw [hk] at hlo
        exact atomOperand_below inv.tick hlo]
  · simp only [Frame.set_slots, hbc, ↓reduceIte]
    exact eH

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

/-- Unpack `ctCheck` for `.loop ty lo hi limit body` into `LoopCtOut`. -/
private theorem loop_ctCheck_ok {lscope : LabelCheck.Scope} {cells : List LabelCheck.Cell} :
    ∀ {ty lo hi limit body out},
      LabelCheck.ctCheck lscope cells false (.loop ty lo hi limit body) = .ok out →
      ∃ llo lhi, LoopCtOut lscope cells lo hi body llo lhi := by
  intro ty lo hi limit body out hchk
  obtain ⟨llo, hllo, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  obtain ⟨lhi, hlhi, h2⟩ := exBind_ok h1
  split at h2
  · simp [LabelCheck.refuse] at h2
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  cases hcb : LabelCheck.ctCheck lscope (⟨.leaf false, false⟩ :: cells) false body with
  | ok oB => exact ⟨llo, lhi, hllo, hlhi, hns.1, hns.2, ⟨oB, hcb⟩⟩
  | error e =>
    cases e with
    | refuse _ => simp [hcb, unbind, bind, Except.bind] at h2
    | raise idx _ _ => cases idx <;> simp [hcb, unbind, bind, Except.bind, LabelCheck.refuse] at h2

/-- Run the lowered loop once both public bounds `l` and `h` are evaluated. -/
private theorem loop_bounds_sameLeak {pe ty lo hi limit body}
    (g : ExpCtx pe (.loop ty lo hi limit body)) (hg : g.Ok) :
    ∀ {c l h tyBody llo lhi oB},
      SameLeakHyp pe body → c.Ok g.low.scope ty lo hi body g.low →
      g.chk.ty = some .unit → (ty = .usize ∨ ty = .u64) →
      Check.typeOf ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody →
      (∃ xB, Borrow.borrowExp ((g.chk.ctx.push (.scalar ty) .counter).withLoop true)
        g.chk.loans (g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)) body =
        .ok xB) →
      LoopCtOut ⟨pe.lctx₁.labels, g.retTree⟩ g.cells lo hi body llo lhi →
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body =
        .ok oB →
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body = true →
      lo.evalScalar .w64 g.st₁.cells ty = some l → hi.evalScalar .w64 g.st₁.cells ty = some h →
      lo.evalScalar .w64 g.st₂.cells ty = some l → hi.evalScalar .w64 g.st₂.cells ty = some h →
      h - l ≤ limit →
      Exp.iterate (LoopRun.mk pe.run₁ g.low g.chk c ty lo hi limit body g.fst₁ g.out₁ h).step (h - l)
        l g.st₁.tick = some g.out₁ →
      Exp.iterate (LoopRun.mk pe.run₂ g.low g.chk c ty lo hi limit body g.fst₂ g.out₂ h).step (h - l)
        l g.st₂.tick = some g.out₂ →
      g.Goal := by
  intro c l h tyBody llo lhi oB ihBody codeOk tyLoop counterTy typedBody borrowBody lct hoB hlowB
    hlo₁ hhi₁ hlo₂ hhi₂ within ev₁ ev₂
  obtain ⟨_, _, aLo⟩ := atomOperand_pub_eq hg.ct.tick codeOk.lo lct.loOk lct.loPub
    (Atom.evalScalar_eval hlo₁)
  have ctLo := hg.ct.tick.ofFresh (grows_atomOperand' codeOk.lo) aLo.fresh₁ aLo.fresh₂
  obtain ⟨_, _, aHi⟩ := atomOperand_pub_eq ctLo codeOk.hi lct.hiOk lct.hiPub
    (Atom.evalScalar_eval hhi₁)
  have notI32 : ty ≠ .i32 := by rcases counterTy with rfl | rfl <;> decide
  have cSize : ty.size .w64 = 2 ^ 64 := by rcases counterTy with rfl | rfl <;> decide
  have hUpper : h < 2 ^ 64 := by simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hhi₁)
  have hlSmall : l < 2 ^ 64 := by simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hlo₁)
  have ewLo₁ := aLo.word₁
  have ewLo₂ := aLo.word₂
  have ewHi₁ := aHi.word₁
  have ewHi₂ := aHi.word₂
  rw [Scalar.word_of_ne .w64 notI32] at ewLo₁ ewLo₂ ewHi₁ ewHi₂
  have swB : SitesWithin body (.loop ty lo hi limit body) := by sites_within
  have hvL : ∀ {run : Run .w64} {st : Core.State}, run.core.width = .w64 →
      lo.evalScalar .w64 st.cells ty = some l → hi.evalScalar .w64 st.cells ty = some h →
      ∀ x ∈ Borrow.NoAlias.visitIterate
          (fun i s => Borrow.NoAlias.visits run.core body (s.push (.scalar ty i)))
          (fun i s => (body.eval run.core (s.push (.scalar ty i))).map Outcome.pop)
          (h - l) l st.tick,
        x ∈ Borrow.NoAlias.visits run.core (.loop ty lo hi limit body) st := fun hw hlo hhi _ mx => by
    rw [Borrow.NoAlias.visits.eq_def]
    simp only [hw, hlo, hhi, within, ↓reduceIte]
    exact List.mem_cons_of_mem _ mx
  let lc : LoopCtx pe ty lo hi limit body := ⟨g, c, h, tyBody, oB⟩
  have hlc : lc.Ok :=
    ⟨hg, ⟨codeOk, Lower.Sim.expSim .w64 body, hg.r₁.before.fits, hg.r₁.before.workFits,
        ⟨tyBody, typedBody⟩, borrowBody, hg.r₁.before.agrees, hg.r₁.before.callees.mono swB,
        hg.r₁.before.dest .unit tyLoop, hg.ct.inv₁.scopeWidth, notI32, cSize, hUpper⟩,
      ⟨codeOk, Lower.Sim.expSim .w64 body, hg.r₂.before.fits, hg.r₂.before.workFits,
        ⟨tyBody, typedBody⟩, borrowBody, hg.r₂.before.agrees, hg.r₂.before.callees.mono swB,
        hg.r₂.before.dest .unit tyLoop, hg.ct.inv₂.scopeWidth, notI32, cSize, hUpper⟩,
      ihBody, typedBody, hoB, hlowB⟩
  have head₁ := loop_mkInit (chk := g.chk) (limit := limit) (out := g.out₁) codeOk hg.ct.inv₁
    aLo.fresh₁ aHi.fresh₁ ewLo₁ ewHi₁ hlSmall ev₁
    (fun _ mx => hg.r₁.before.sound _ (hvL hg.ct.inv₁.runOk.coreWidth hlo₁ hhi₁ _ mx))
  have head₂ := loop_mkInit (chk := g.chk) (limit := limit) (out := g.out₂) codeOk hg.ct.inv₂
    aLo.fresh₂ aHi.fresh₂ ewLo₂ ewHi₂ hlSmall ev₂
    (fun _ mx => hg.r₂.before.sound _ (hvL hg.ct.inv₂.runOk.coreWidth hlo₂ hhi₂ _ mx))
  obtain ⟨href, slLoop⟩ := loop_iter_sameLeak lc hlc (h - l) l g.st₁.tick g.st₂.tick _ _ rfl
    head₁ head₂ hg.ct.rel.tick hg.ct.tick.refAgree
    (fun _ mx => hg.r₁.typed _ (hvL hg.ct.inv₁.runOk.coreWidth hlo₁ hhi₁ _ mx))
    (fun _ mx => hg.r₂.typed _ (hvL hg.ct.inv₂.runOk.coreWidth hlo₂ hhi₂ _ mx))
  exact ⟨href, by
    rw [codeOk.code]
    exact SameLeak.tick_seq (SameLeak.seq_normal aLo.reach₁ aLo.reach₂ aLo.sameLeak
      (SameLeak.seq_normal aHi.reach₁ aHi.reach₂ aHi.sameLeak
        (SameLeak.mov_seq (SameLeak.mov_seq slLoop.block))))⟩

/-- Leakage proof for `.loop ty lo hi limit body`. -/
private theorem loop_sameLeak {pe : PairEnv} {ty : Core.Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (ihBody : SameLeakHyp pe body) :
    SameLeakHyp pe (.loop ty lo hi limit body) := SameLeakHyp.ofCtx fun g hg => by
  have hnw : ¬ (g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hg.ct.inv₁.scopeWidth]
    cases ty <;> decide
  obtain ⟨c, codeOk⟩ := loop_lowered_ok hnw hg.r₁.before.lowered
  obtain ⟨tyLoop, htl⟩ := typed_loop hg.r₁.before.typed
  obtain ⟨counterTy, tyBody, typedBody⟩ := htl
  obtain ⟨_, borrowBody⟩ : ∃ xB, Borrow.borrowExp ((g.chk.ctx.push (.scalar ty) .counter).withLoop true)
      g.chk.loans (g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)) body =
      .ok xB := by
    obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
    obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
    obtain ⟨_, _, h2⟩ := exBind_ok h1
    obtain ⟨xB, hB, _⟩ := exBind_ok h2
    exact ⟨xB, by
      rw [Borrow.borrowExp_inLoop (g.chk.ctx.push (.scalar ty) .counter) true]
      exact hB⟩
  obtain ⟨llo, lhi, lct⟩ := loop_ctCheck_ok hg.hchk
  obtain ⟨oB, hoB⟩ := lct.bodyOk
  have hlowB : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩
      (⟨.leaf false, false⟩ :: g.cells) false body = true := by
    have hl := hg.hlow
    simp only [ctLowerOk, hoB, Bool.and_eq_true] at hl
    exact hl.1
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth, hg.ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hlo₁ : lo.evalScalar .w64 g.st₁.cells ty with
  | none => simp [hlo₁] at ev₁
  | some l =>
    cases hhi₁ : hi.evalScalar .w64 g.st₁.cells ty with
    | none => simp [hlo₁, hhi₁] at ev₁
    | some h =>
      have hlo₂ : lo.evalScalar .w64 g.st₂.cells ty = some l := by
        rw [← Rel.atom_scalar hg.ct.rel lct.loOk lct.loPub, hlo₁]
      have hhi₂ : hi.evalScalar .w64 g.st₂.cells ty = some h := by
        rw [← Rel.atom_scalar hg.ct.rel lct.hiOk lct.hiPub, hhi₁]
      simp only [hlo₁, hhi₁] at ev₁
      simp only [hlo₂, hhi₂] at ev₂
      have within : h - l ≤ limit := Classical.byContradiction fun h' => by simp [h'] at ev₁
      simp only [within, ↓reduceIte] at ev₁ ev₂
      exact loop_bounds_sameLeak g hg ihBody codeOk tyLoop counterTy typedBody
        ⟨_, borrowBody⟩ lct hoB hlowB hlo₁ hhi₁ hlo₂ hhi₂ within ev₁ ev₂

/-! ## Calls and top-level dispatch -/

/-- Equal public traces before and after appending one event imply equal public events. -/
private theorem extern_world_eq {labels : Core.Callee → Option Core.FnLabels} :
    ∀ {w₁ w₂ w₁' w₂' : World} {ev₁ ev₂ : Event},
      publicTrace labels w₁ = publicTrace labels w₂ →
      publicTrace labels w₁' = publicTrace labels w₂' →
      w₁' = w₁ ++ [ev₁] → w₂' = w₂ ++ [ev₂] →
      publicEvent labels ev₁ = publicEvent labels ev₂ := by
  intro w₁ w₂ w₁' w₂' ev₁ ev₂ hpre hpost ha₁ ha₂
  subst ha₁ ha₂
  simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hpre hpost
  rw [hpre] at hpost
  exact (List.cons.inj (List.append_cancel_left hpost)).1

/-- Every successful `Core.Ctx.callExtern` appends exactly one event to the world. -/
private theorem callExtern_world_append {ctx : Core.Ctx} :
    ∀ {name : ExternName} {sig : Sig} {passed : List Val} {world : World} {res : CallResult},
      ctx.callExtern name sig passed world = some res → ∃ ev, res.world = world ++ [ev] := by
  intro name sig passed world res h
  cases name <;> simp only [Core.Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals
    cases h
    try exact ⟨_, rfl⟩

/-- `argLabels` returns a label list of the same length as `tys`. -/
private theorem argLabels_length {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by
    simp [argLabels] at h
    subst h
    rfl
  | _ :: _, _ :: _, _, h => by
    obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [argLabels] using h)
    obtain ⟨_, hrest, rfl⟩ := by
      simpa only [except_bind_ok, pure, Except.pure, Except.ok.injEq] using h1
    simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [argLabels, LabelCheck.refuse] at h

/-- `flowsAll` implies both label-tree lists have the same length. -/
private theorem flowsAll_length :
    ∀ {as bs : List LabelTree}, flowsAll as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [flowsAll, Bool.and_eq_true] at h
    simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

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

/-- Unpack a `.normal` result of `Flat.finishCall` into `FinishCallOut`. -/
private theorem finishCall_normal_eq {w : Nat} {st st' : Flat.State w} {dsts : List Nat}
    {out : CallOutcome w} (h : Flat.finishCall st dsts (some out) = .normal st') :
    FinishCallOut st st' dsts out := by
  rcases out with ⟨rs, m, wr⟩
  by_cases hlen : rs.length = dsts.length
  · simp only [Flat.finishCall, hlen, ↓reduceIte, Flat.Outcome.normal.injEq] at h
    subst h
    have auxD : ∀ ds vs (fr : Flat.Frame w), (fr.setAll ds vs).dataAddr = fr.dataAddr := fun ds => by
      induction ds with
      | nil =>
        intro _ _
        rfl
      | cons _ _ ih =>
        intro vs _
        cases vs <;> first | rfl | exact ih _ _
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
private theorem hidden_onlyFresh {ctx : Flat.Ctx 64} {scope : Lower.Scope} {a₁ a₂ : Alloc} :
    ∀ {fst fst' : Flat.State 64} {sig : Sig} {conv : Convention} {dest : Dest} {hidden : Hidden},
      scope.width = .w64 → hiddenOf scope sig conv.result dest a₁ = .ok (hidden, a₂) →
      Reaches ctx hidden.code fst fst' →
      OnlyFresh a₁ fst fst' ∧
        ∀ ws : List Nat,
          Lower.paramWords conv (hidden.words.map (fun op => (op.eval fst'.frame).toNat) ++ ws) =
            ws := by
  intro fst fst' sig conv dest hidden hsw lowered reach
  cases hr : conv.result with
  | hidden _ =>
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
    obtain ⟨_, shape, _⟩ := tempFor_shape ht.1
    cases shape with
    | frame _ a_d _ _ _ =>
      have hns := (allocData_ok (by assumption)).2.2
      obtain rfl := reaches_det rfl reach
        ((Reaches.frameAddr (ctx := ctx) fst a_d.nextSlot _).seq
          (Reaches.bin _ (a_d.nextSlot + 1) .add _ _))
      exact ⟨(OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _),
        fun ws => by simp [Lower.paramWords, hr]⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hiddenOf, hr] using lowered)
    rw [Reaches.skip_inv reach]
    exact ⟨OnlyFresh.refl _ _, fun ws => by simp [Lower.paramWords, hr]⟩

/-- Bundled call-statement execution data for `callStmt_sameLeak`. This is data. -/
private structure CallStmtCtx (pe : PairEnv) (callee : Callee) (sig : Sig)
    (args : List Atom) where
  /-- ambient expression context for the call -/
  g : ExpCtx pe (.call callee sig args)
  /-- allocator state before `callStmtOf` -/
  a₅ : Alloc
  /-- allocator state after `callStmtOf` -/
  a₆ : Alloc
  /-- first Core state after write-back -/
  st₁' : Core.State
  /-- second Core state after write-back -/
  st₂' : Core.State
  /-- first Flat state before `callStmt` -/
  f₁ : Flat.State 64
  /-- second Flat state before `callStmt` -/
  f₂ : Flat.State 64
  /-- first Flat state after `callStmt` -/
  f₁' : Flat.State 64
  /-- second Flat state after `callStmt` -/
  f₂' : Flat.State 64
  /-- calling convention for `sig` -/
  conv : Convention
  /-- lowered call statement -/
  callStmt : Flat.Stmt
  /-- lowered argument words -/
  words : List Flat.Operand
  /-- hidden return-pointer setup -/
  hidden : Hidden
  /-- destination slots for return words -/
  dsts : List Nat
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

/-- Proof-only execution evidence for `CallStmtCtx`. -/
private structure CallStmtCtx.Ok {pe callee sig args}
    (ci : CallStmtCtx pe callee sig args) : Prop where
  /-- ambient expression context is valid -/
  gok : ci.g.Ok
  /-- calling convention for `sig` -/
  convOk : Convention.ofSig .w64 sig = .ok ci.conv
  /-- lowered call statement -/
  stmtOk : callStmtOf ci.g.low.scope callee ci.hidden.words ci.words ci.dsts ci.a₅ =
    .ok (ci.callStmt, ci.a₆)
  /-- first argument evaluation -/
  hv₁ : args.mapM (Atom.eval .w64 ci.g.st₁.cells) = some ci.vals₁
  /-- second argument evaluation -/
  hv₂ : args.mapM (Atom.eval .w64 ci.g.st₂.cells) = some ci.vals₂
  /-- first `passArgs` -/
  hp₁ : ci.g.st₁.passArgs sig.params ci.vals₁ = some ci.passed₁
  /-- second `passArgs` -/
  hp₂ : ci.g.st₂.passArgs sig.params ci.vals₂ = some ci.passed₂
  /-- first Core callee step -/
  hc₁ : pe.run₁.core.call callee sig ci.passed₁ ci.g.st₁.world = some ci.rc₁
  /-- second Core callee step -/
  hc₂ : pe.run₂.core.call callee sig ci.passed₂ ci.g.st₂.world = some ci.rc₂
  /-- first write-back -/
  hwb₁ : ci.g.st₁.writeBack sig.params ci.vals₁ ci.rc₁.finals = some ci.st₁'
  /-- second write-back -/
  hwb₂ : ci.g.st₂.writeBack sig.params ci.vals₂ ci.rc₂.finals = some ci.st₂'
  /-- first pre-call Flat world matches `st₁.world` -/
  hw₁_pre : ci.f₁.world = ci.g.st₁.world
  /-- second pre-call Flat world matches `st₂.world` -/
  hw₂_pre : ci.f₂.world = ci.g.st₂.world
  /-- first post-call Flat world matches `rc₁.world` -/
  hw₁_out : ci.f₁'.world = ci.rc₁.world
  /-- second post-call Flat world matches `rc₂.world` -/
  hw₂_out : ci.f₂'.world = ci.rc₂.world
  /-- first Flat call arguments represent `passed₁` -/
  hview₁ : (argsView .w64 ci.f₁.mem ci.conv.params sig.params ci.passed₁
    (Lower.paramWords ci.conv ((ci.hidden.words ++ ci.words).map
      fun op => (op.eval ci.f₁.frame).toNat))).represents = true
  /-- second Flat call arguments represent `passed₂` -/
  hview₂ : (argsView .w64 ci.f₂.mem ci.conv.params sig.params ci.passed₂
    (Lower.paramWords ci.conv ((ci.hidden.words ++ ci.words).map
      fun op => (op.eval ci.f₂.frame).toNat))).represents = true
  /-- first Flat call reaches `f₁'` -/
  r₁ : Reaches pe.lctx₁.ctx ci.callStmt ci.f₁ ci.f₁'
  /-- second Flat call reaches `f₂'` -/
  r₂ : Reaches pe.lctx₂.ctx ci.callStmt ci.f₂ ci.f₂'

/-- Convert callee `fnLeak` equality into `SameLeak` for `.call sym args dsts`. -/
private theorem callStmt_fn_leak {lctx₁ lctx₂ : Flat.LeakCtx 64} {sym : String}
    {args : List Flat.Operand} {dsts : List Nat} :
    ∀ {f₁ f₂ f₁' f₂' : Flat.State 64},
      Reaches lctx₁.ctx (.call sym args dsts) f₁ f₁' →
      Reaches lctx₂.ctx (.call sym args dsts) f₂ f₂' →
      let argW₁ := args.map (·.eval f₁.frame)
      let argW₂ := args.map (·.eval f₂.frame)
      lctx₁.fnLeak sym f₁.world argW₁ f₁.mem = lctx₂.fnLeak sym f₂.world argW₂ f₂.mem ∧
        lctx₁.fnLeak sym f₁.world argW₁ f₁.mem ≠ none →
      SameLeak lctx₁ lctx₂ (.call sym args dsts) f₁ f₂ := by
  intro f₁ f₂ f₁' f₂' r₁ r₂ argW₁ argW₂ hfn
  obtain ⟨n₁, hf₁⟩ := r₁
  obtain ⟨n₂, hf₂⟩ := r₂
  cases n₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
  cases n₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
  simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
  cases he₁ : lctx₁.ctx.env sym f₁.world argW₁ f₁.mem with
  | none =>
    rw [he₁] at hf₁
    cases hf₁
  | some out₁ =>
    cases he₂ : lctx₂.ctx.env sym f₂.world argW₂ f₂.mem with
    | none =>
      rw [he₂] at hf₂
      cases hf₂
    | some out₂ =>
      have fc₁ := finishCall_normal_eq (st := f₁) (dsts := dsts) (out := out₁) (by rwa [he₁] at hf₁)
      have fc₂ := finishCall_normal_eq (st := f₂) (dsts := dsts) (out := out₂) (by rwa [he₂] at hf₂)
      cases hl₁ : lctx₁.fnLeak sym f₁.world argW₁ f₁.mem with
      | none => exact absurd hl₁ hfn.2
      | some sub =>
        exact ⟨n₁ + 1, n₂ + 1, .call sym :: sub,
          by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, argW₁, he₁, fc₁.len, hl₁,
            ↓reduceIte, Bool.false_eq_true, Option.map_some],
          by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, argW₂, he₂, fc₂.len,
            hfn.1.symm.trans hl₁, ↓reduceIte, Bool.false_eq_true, Option.map_some]⟩

/-- `SameLeak` for a direct Millipede function call statement. -/
private theorem callStmt_sameLeak_fn {pe sym sig args}
    (ci : CallStmtCtx pe (.fn sym) sig args) (hci : ci.Ok) :
    SameLeak pe.lctx₁ pe.lctx₂ ci.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨hstmt, _⟩ := M.pure_ok.1 hci.stmtOk
  have t₁ := typed_of_coreEq hci.gok.rctx.env₁ hci.gok.r₁.typed _ (visits_self _ _ _)
  have t₂ := typed_of_coreEq hci.gok.rctx.env₂ hci.gok.r₂.typed _ (visits_self _ _ _)
  obtain ⟨_, hcl, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hci.gok.hchk)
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
    let argW₁ := (ci.hidden.words ++ ci.words).map (·.eval ci.f₁.frame)
    let argW₂ := (ci.hidden.words ++ ci.words).map (·.eval ci.f₂.frame)
    have hfn := hci.gok.rctx.fcallees.fns sym sig (by simp [Lower.callSites]) ci.f₁.world
      ci.f₂.world ci.passed₁ ci.passed₂ argW₁ argW₂ ci.f₁.mem ci.f₂.mem ci.conv
      (own.paramTreesList.map (·.at inst)) own.slices hci.convOk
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
      (hci.gok.ct.rel.passed_agree t₂ rfl hls hflows' hci.hv₁ hci.hv₂ hci.hp₁ hci.hp₂)
      (ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
        (hci.gok.ct.rel.passed_shape t₁ t₂ hls hci.hv₁ hci.hv₂ hci.hp₁ hci.hp₂))
      (by
        rw [hci.hw₁_pre, hci.hw₂_pre]
        exact hci.gok.ct.rel.world)
      (by simpa [argW₁, List.map_map, Function.comp_def] using hci.hview₁)
      (by simpa [argW₂, List.map_map, Function.comp_def] using hci.hview₂)
    have hr₁ := hci.r₁
    have hr₂ := hci.r₂
    rw [← hstmt] at hr₁ hr₂ ⊢
    exact callStmt_fn_leak hr₁ hr₂ hfn

/-- Matching public events extracted from an extern or syscall step. This is proof-only evidence
returned by `callStmt_extEvent`. -/
private structure ExtEventOut (pe : PairEnv) (w1' w2' : World) (ev₁' ev₂' : Event) : Prop where
  /-- `ev₁'` is the last event of `w1'` -/
  head₁ : w1'.reverse.head? = some ev₁'
  /-- `ev₂'` is the last event of `w2'` -/
  head₂ : w2'.reverse.head? = some ev₂'
  /-- both events project to the same public event -/
  pubEq : publicEvent pe.lctx₂.labels ev₂' = publicEvent pe.lctx₁.labels ev₁'

/-- Extract matching public events from an extern or syscall step in `CallStmtCtx`. -/
private theorem callStmt_extEvent {pe callee sig args}
    (ci : CallStmtCtx pe callee sig args) (hci : ci.Ok) :
    ∀ {w1' w2'}, w1' = ci.rc₁.world → w2' = ci.rc₂.world →
      (∃ ev, ci.rc₁.world = ci.g.st₁.world ++ [ev]) →
      (∃ ev, ci.rc₂.world = ci.g.st₂.world ++ [ev]) →
      ∃ ev₁' ev₂', ExtEventOut pe w1' w2' ev₁' ev₂' := by
  intro w1' w2' hw1 hw2 ⟨ev₁', hev₁⟩ ⟨ev₂', hev₂⟩
  have houtW₁ : ci.g.out₁.state.world = ci.rc₁.world := by
    have h := hci.gok.r₁.eval
    simp [Exp.eval, hci.gok.ct.inv₁.runOk.coreWidth, hci.hv₁, hci.hp₁, hci.hc₁, hci.hwb₁] at h
    rw [← h]
    rfl
  have houtW₂ : ci.g.out₂.state.world = ci.rc₂.world := by
    have h := hci.gok.r₂.eval
    simp [Exp.eval, hci.gok.ct.inv₂.runOk.coreWidth, hci.hv₂, hci.hp₂, hci.hc₂, hci.hwb₂] at h
    rw [← h]
    rfl
  have lkk := hci.gok.rctx.lock hci.gok.hchk hci.gok.ct.rel hci.gok.r₁.typed hci.gok.r₂.typed
    (fun _ _ m => m) hci.gok.r₁.eval hci.gok.r₂.eval
  have hw_eq := extern_world_eq hci.gok.ct.rel.world
    (by simpa [houtW₁, houtW₂] using lkk.rel.world) hev₁ hev₂
  exact ⟨ev₁', ev₂', by simp [hw1, hev₁], by simp [hw2, hev₂], by rw [← hci.gok.ct.hsl, hw_eq]⟩

/-- Shared `SameLeak` helper for extern and syscall statements that append a public event. -/
private theorem callStmt_sameLeak_ext {pe callee sig args}
    (ci : CallStmtCtx pe callee sig args) (hci : ci.Ok) :
    ∀ {stmt : Flat.Stmt} {dsts : List Nat} {ev : Flat.LeakEvent}
      {eval₁ eval₂ : Option (CallOutcome 64)}, ci.callStmt = stmt →
      (∀ n₁, Flat.exec pe.lctx₁.ctx (n₁ + 1) stmt ci.f₁ = .normal ci.f₁' →
        Flat.finishCall ci.f₁ dsts eval₁ = .normal ci.f₁') →
      (∀ n₂, Flat.exec pe.lctx₂.ctx (n₂ + 1) stmt ci.f₂ = .normal ci.f₂' →
        Flat.finishCall ci.f₂ dsts eval₂ = .normal ci.f₂') →
      (∀ n₁ out₁ ev₁', eval₁ = some out₁ → out₁.results.length = dsts.length →
        out₁.world.reverse.head? = some ev₁' →
        Flat.Stmt.leak pe.lctx₁ (n₁ + 1) stmt ci.f₁ =
          some [ev, .extern (publicEvent pe.lctx₁.labels ev₁')]) →
      (∀ n₂ out₂ ev₂', eval₂ = some out₂ → out₂.results.length = dsts.length →
        out₂.world.reverse.head? = some ev₂' →
        Flat.Stmt.leak pe.lctx₂ (n₂ + 1) stmt ci.f₂ =
          some [ev, .extern (publicEvent pe.lctx₂.labels ev₂')]) →
      (∃ ev', ci.rc₁.world = ci.g.st₁.world ++ [ev']) →
      (∃ ev', ci.rc₂.world = ci.g.st₂.world ++ [ev']) →
      SameLeak pe.lctx₁ pe.lctx₂ ci.callStmt ci.f₁ ci.f₂ := by
  intro stmt dsts ev eval₁ eval₂ hstmt hfc₁ hfc₂ hlk₁ hlk₂ ha₁ ha₂
  obtain ⟨n₁, hf₁⟩ := hci.r₁
  obtain ⟨n₂, hf₂⟩ := hci.r₂
  rw [hstmt] at hf₁ hf₂ ⊢
  cases n₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
  cases n₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
  have h1 := hfc₁ n₁ hf₁
  have h2 := hfc₂ n₂ hf₂
  cases he₁ : eval₁ with
  | none => simp [he₁, Flat.finishCall] at h1
  | some out₁ =>
    cases he₂ : eval₂ with
    | none => simp [he₂, Flat.finishCall] at h2
    | some out₂ =>
      have fc₁ := finishCall_normal_eq (by rwa [he₁] at h1)
      have fc₂ := finishCall_normal_eq (by rwa [he₂] at h2)
      obtain ⟨ev₁', ev₂', eo⟩ := callStmt_extEvent ci hci
        (fc₁.world.symm.trans hci.hw₁_out) (fc₂.world.symm.trans hci.hw₂_out) ha₁ ha₂
      refine ⟨n₁ + 1, n₂ + 1, [ev, .extern (publicEvent pe.lctx₁.labels ev₁')],
        hlk₁ n₁ out₁ ev₁' he₁ fc₁.len eo.head₁, ?_⟩
      rw [← eo.pubEq]
      exact hlk₂ n₂ out₂ ev₂' he₂ fc₂.len eo.head₂

/-- `SameLeak` for an `externC` call statement. -/
private theorem callStmt_sameLeak_extern {pe sym sig args}
    (ci : CallStmtCtx pe (.externC sym) sig args) (hci : ci.Ok) :
    SameLeak pe.lctx₁ pe.lctx₂ ci.callStmt ci.f₁ ci.f₂ := by
  obtain ⟨hstmt, _⟩ := M.pure_ok.1 hci.stmtOk
  refine callStmt_sameLeak_ext ci hci (dsts := ci.dsts) (ev := .call sym)
    (eval₁ := pe.lctx₁.ctx.env sym ci.f₁.world
      ((ci.hidden.words ++ ci.words).map (·.eval ci.f₁.frame)) ci.f₁.mem)
    (eval₂ := pe.lctx₂.ctx.env sym ci.f₂.world
      ((ci.hidden.words ++ ci.words).map (·.eval ci.f₂.frame)) ci.f₂.mem) hstmt.symm
    (fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf)
    (fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf)
    (fun _ _ _ he hl hh => by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, hl, ↓reduceIte, hh])
    (fun _ _ _ he hl hh => by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, hl, ↓reduceIte, hh])
    (callExtern_world_append (by simpa [Core.Ctx.call] using hci.hc₁))
    (callExtern_world_append (by simpa [Core.Ctx.call] using hci.hc₂))

/-- `SameLeak` for a `syscall` call statement. -/
private theorem callStmt_sameLeak_syscall {pe number sig args}
    (ci : CallStmtCtx pe (.syscall number) sig args) (hci : ci.Ok) :
    SameLeak pe.lctx₁ pe.lctx₂ ci.callStmt ci.f₁ ci.f₂ := by
  have ⟨d, hsc⟩ : ∃ d, ci.callStmt = .syscall (.imm number :: ci.words) d := by
    have hs := hci.stmtOk
    simp only [callStmtOf] at hs
    split at hs
    · exact (M.refuse_ok.1 hs).elim
    cases hds : ci.dsts with
    | nil =>
      obtain ⟨h2, _⟩ := freshSlot_pure_ok (by simpa only [hds] using hs)
      exact ⟨_, h2.symm⟩
    | cons d tl =>
      cases tl with
      | nil =>
        obtain ⟨h2, _⟩ := M.pure_ok.1 (by simpa only [hds] using hs)
        exact ⟨_, h2.symm⟩
      | cons _ _ => exact (M.refuse_ok.1 (by simpa only [hds] using hs)).elim
  refine callStmt_sameLeak_ext ci hci (dsts := [d]) (ev := .syscall)
    (eval₁ := pe.lctx₁.ctx.syscalls.perform pe.lctx₁.ctx.oracle ci.f₁.world ci.f₁.mem
      ((Flat.Operand.imm number :: ci.words).map (·.eval ci.f₁.frame)))
    (eval₂ := pe.lctx₂.ctx.syscalls.perform pe.lctx₂.ctx.oracle ci.f₂.world ci.f₂.mem
      ((Flat.Operand.imm number :: ci.words).map (·.eval ci.f₂.frame))) hsc
    (fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf)
    (fun _ hf => by simpa [Flat.exec, Flat.execSimple] using hf)
    (fun _ _ _ he hl hh => by
      simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, show _ = 1 from hl, ↓reduceIte, hh])
    (fun _ _ _ he hl hh => by
      simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he, show _ = 1 from hl, ↓reduceIte, hh])
    (callExtern_world_append (by simpa [Core.Ctx.call] using hci.hc₁))
    (callExtern_world_append (by simpa [Core.Ctx.call] using hci.hc₂))

/-- `SameLeak` for any lowered call statement (`fn`, `externC`, or `syscall`). -/
private theorem callStmt_sameLeak {pe callee sig args}
    (ci : CallStmtCtx pe callee sig args) (hci : ci.Ok) :
    SameLeak pe.lctx₁ pe.lctx₂ ci.callStmt ci.f₁ ci.f₂ := by
  cases callee with
  | fn _ => exact callStmt_sameLeak_fn ci hci
  | externC _ => exact callStmt_sameLeak_extern ci hci
  | syscall _ => exact callStmt_sameLeak_syscall ci hci

/-- A lowered call statement preserves `FrameAgree` on every public slot below `a₄.nextSlot`. -/
private theorem callStmt_frameAgree {pub : SlotSet} {ctx₁ ctx₂ : Flat.Ctx 64}
    {scope : Lower.Scope} :
    ∀ {callee hw ws dsts} {a₄ a₅ a₆ : Alloc} {callStmt f₁ f₂ f₁' f₂'},
      pub.Bounded a₄.nextSlot → (∀ d ∈ dsts, a₄.nextSlot ≤ d) → a₄.nextSlot ≤ a₅.nextSlot →
      callStmtOf scope callee hw ws dsts a₅ = .ok (callStmt, a₆) → FrameAgree pub f₁ f₂ →
      Reaches ctx₁ callStmt f₁ f₁' → Reaches ctx₂ callStmt f₂ f₂' →
      FrameAgree pub f₁' f₂' := by
  intro callee hw ws dsts a₄ a₅ a₆ callStmt f₁ f₂ f₁' f₂' hb hdsts ha5 stmtOk hag r₁ r₂
  have step : ∀ {ctx : Flat.Ctx 64} {f f' : Flat.State 64}, Reaches ctx callStmt f f' →
      f'.frame.dataAddr = f.frame.dataAddr ∧ ∀ k, pub k → f'.frame.slots k = f.frame.slots k := by
    intro ctx f f' ⟨n, hn⟩
    cases n with | zero => simp [Flat.exec] at hn | succ _ =>
    cases callee with
    | fn sym | externC sym =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.env sym f.world ((hw ++ ws).map (·.eval f.frame)) f.mem with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact ⟨fc.dataAddr, fun k hk => fc.slots k fun hm => by
          have := hb k hk
          have := hdsts k hm
          omega⟩
    | syscall number =>
      have ⟨d, hd, hsc⟩ : ∃ d, a₄.nextSlot ≤ d ∧ callStmt = .syscall (.imm number :: ws) d := by
        simp only [callStmtOf] at stmtOk
        split at stmtOk
        · exact (M.refuse_ok.1 stmtOk).elim
        split at stmtOk
        · have h1 := freshSlot_bind_ok stmtOk
          obtain ⟨h2, _⟩ := M.pure_ok.1 h1
          exact ⟨a₅.nextSlot, ha5, h2.symm⟩
        · obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
          exact ⟨_, hdsts _ (by simp), rfl⟩
        · exact (M.refuse_ok.1 stmtOk).elim
      subst hsc
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.syscalls.perform ctx.oracle f.world f.mem
          ((Flat.Operand.imm number :: ws).map (·.eval f.frame)) with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact ⟨fc.dataAddr, fun k hk => fc.slots k fun hm => by
          simp only [List.mem_singleton] at hm
          subst hm
          have := hb k hk
          omega⟩
  obtain ⟨hda₁, hsl₁⟩ := step r₁
  obtain ⟨hda₂, hsl₂⟩ := step r₂
  exact ⟨hda₁.trans (hag.1.trans hda₂.symm),
    fun k hk => (hsl₁ k hk).trans ((hag.2 k hk).trans (hsl₂ k hk).symm)⟩

/-- Allocating `n` fresh slots yields `[a.nextSlot, ..., a.nextSlot + n - 1]`. -/
private theorem freshSlots_range :
    ∀ n a ds a', ((List.range n).mapM fun _ => freshSlot) a = .ok (ds, a') →
      ds = (List.range n).map (a.nextSlot + ·) ∧ a' = { a with nextSlot := a.nextSlot + n }
  | 0, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
    exact ⟨rfl, by simp⟩
  | n + 1, a, _, _, h => by
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨ds1, a1, h1⟩ := mBind_ok h
    obtain ⟨ds2, a2, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    obtain ⟨rfl, rfl⟩ := freshSlots_range n a _ _ h1.1
    have h3 := freshSlot_bind_ok (by simpa only [List.mapM_cons, List.mapM_nil] using h2.1)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (mPure_bind_ok h3)
    exact ⟨by simp [List.range_succ], by simp [Nat.add_assoc]⟩

/-- A Core call followed by write-back preserves every reference cell (`KeepsRefs`). -/
private theorem call_keepsRefs {labels : Callee → Option FnLabels} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} :
    ∀ {out env o callee sig args st st' vals passed rc},
      EnvLabelled labels env →
      LabelCheck.ctCheck ⟨labels, retTree⟩ cells false (.call callee sig args) = .ok out →
      LabelSound.Holds cells st → args.mapM (Atom.eval .w64 st.cells) = some vals →
      st.passArgs sig.params vals = some passed →
      ({ width := .w64, env := env o, oracle := o } : Core.Ctx).call callee sig passed st.world =
        some rc →
      st.writeBack sig.params vals rc.finals = some st' → KeepsRefs cells st st' := by
  intro out env o callee sig args st st' vals passed rc envOk hchk holds hv hp hc hwb
  obtain ⟨_, hcl, _⟩ := checkMode_call (mode := none) (ctCheck_implies_check' hchk)
  obtain ⟨_, _, hcl1⟩ := callLabel_ok hcl
  obtain ⟨_, hls, _⟩ := hcl1
  have each := holds.args hv hls
  have toLies : ∀ i (ty : Ty) (v : Val), sig.params[i]? = some ty → vals[i]? = some v →
      ty.isByRef = true → ∃ path tree, v.target = some path ∧ LiesIn cells path tree :=
    fun i ty v hty hv' e => by
      obtain ⟨_, _, h1⟩ := each i ty v hty hv'
      obtain ⟨_, _, h2⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      obtain ⟨_, byRef, _⟩ := h2'
      obtain ⟨p, tc, h3⟩ := byRef e
      obtain ⟨pts, lt, h4⟩ := h3
      obtain ⟨lab, tref, _⟩ := h4
      exact ⟨p, tc.label.atPath p.sel, pts, tc, lt, lab, tref, rfl⟩
  have toByVal : ∀ i (ty : Ty) (v : Val), sig.params[i]? = some ty → vals[i]? = some v →
      ty.isByRef = false → Borrow.NoAlias.refFree v = true :=
    fun i ty v hty hv' e => by
      obtain ⟨_, _, h1⟩ := each i ty v hty hv'
      obtain ⟨_, _, h2⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      obtain ⟨_, _, byVal⟩ := h2'
      exact byVal e
  have passedFree := holds.passArgs (fun i ty v hty hv' =>
    ⟨toLies i ty v hty hv', toByVal i ty v hty hv'⟩) hp
  have hfin : ∀ f ∈ rc.finals, Borrow.NoAlias.refFree f = true := by
    cases callee with
    | fn sym => exact (envOk.refFree sym _ _ _ rc passedFree hc).2
    | externC _ | syscall _ =>
      exact (Borrow.NoAlias.callExtern_refFree (by simpa only [Core.Ctx.call] using hc)).2
  exact writeBack_keeps_refs holds (fun i ty v hty ex hv' =>
    toLies i ty v hty hv' (isByRef_of_isExclusive ex)) hfin hwb

/-- After executing `argCode` and `hidden.code`, the Flat argument words represent `passed`. -/
private theorem call_mkView {run : Run .w64} {low : Lowered} {chk : Checked} :
    ∀ {callee sig args conv cCall argCode words hidden a₃ a₄ st fst fstA fstH vals passed},
      low.scope.width = .w64 → chk.ty = some sig.result →
      Check.checkArgs chk.ctx sig.params args = .ok () → Convention.ofSig .w64 sig = .ok conv →
      argsWords low.scope cCall conv.params args low.before = .ok ((argCode, words), a₃) →
      hiddenOf low.scope sig conv.result low.dest a₃ = .ok (hidden, a₄) →
      Before run low chk (.call callee sig args) st fst →
      args.mapM (Atom.eval .w64 st.cells) = some vals → st.passArgs sig.params vals = some passed →
      Reaches run.flat argCode { fst with cost := fst.cost + 1 } fstA →
      Reaches run.flat hidden.code fstA fstH →
      (argsView .w64 fstH.mem conv.params sig.params passed
        (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval fstH.frame).toNat))).represents =
        true := by
  intro callee sig args conv cCall argCode words hidden a₃ a₄ st fst fstA fstH vals passed
    hsw tyEq checked convOk argsOk hidOk b hv hp rA rH
  obtain ⟨paramsOk, _⟩ := ofSig_parts convOk
  have gArgs := grows_argsWords' argsOk
  have gHid := grows_hiddenOf' hidOk
  obtain ⟨fstA', rA', hargs⟩ :=
    argsWords_holds ⟨(b.start tyEq).inv, ⟨chk.ctx, b.agrees, checked⟩, ⟨0, paramsOk⟩, hv⟩ argsOk
  obtain ⟨freshA, belowA, holdsA⟩ := hargs
  obtain rfl := reaches_det rfl rA rA'
  have invA := (freshA.inv (b.start tyEq).inv).realloc ((b.start tyEq).inv.allocated.grow gArgs)
  obtain ⟨freshH, hpw⟩ := hidden_onlyFresh hsw hidOk rH
  have sound := (b.sound _ (visits_self _ _ _)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hv] at sound
  have hwords : words.map (fun op => (op.eval fstH.frame).toNat) =
      words.map (fun op => (op.eval fstA.frame).toNat) := freshH.operands belowA
  have holdsH := holdsA
  rw [← hwords] at holdsH
  obtain ⟨w', hp', hcv⟩ := callView_holds (sig := ⟨sig.params, .unit⟩) (conv := ⟨conv.params, .none⟩)
    (hw := []) ((freshH.inv invA).realloc (invA.allocated.grow gHid))
    (by simp [Convention.ofSig, paramsOk, ResultClass.ofTy, Ty.holdsRef, bind, Except.bind, pure, Except.pure])
    holdsH (by simp [HiddenWords]) sound.2
  obtain rfl : passed = w' := by
    have hp_eq : st.tick.passArgs sig.params vals = st.passArgs sig.params vals := by
      simpa [Core.State.tick, Core.State.addSteps] using
        Core.State.addSteps_passArgs (st := st) (d := 1) sig.params vals
    rw [hp_eq, hp] at hp'
    exact Option.some.inj hp'
  have hcv' := congrArg CallView.represents hcv
  simp only [callView, List.nil_append, Lower.paramWords, Bool.and_eq_true] at hcv'
  have hpw' : Lower.paramWords conv ((hidden.words.map fun op => (op.eval fstH.frame).toNat) ++
      (words.map fun op => (op.eval fstH.frame).toNat)) =
      words.map fun op => (op.eval fstH.frame).toNat := hpw _
  simpa only [List.map_append, hpw'] using hcv'.1.1.2

/-- Safety of the post-call mask, result-store, and hidden copy-out tail. -/
private theorem call_tail_safe {scope : Lower.Scope} {sig : Sig} {conv : Convention} {dest : Dest} :
    ∀ {pub pub'} {a₃ a₄ a₅ a₆ a₇ : Alloc} {hidden dsts resultCode},
      SafeHiddenOut pub pub' a₄ dest hidden →
      (∀ d ∈ dsts, a₄.nextSlot ≤ d) →
      a₄.nextSlot ≤ a₅.nextSlot → a₅.nextSlot ≤ a₆.nextSlot →
      hiddenOf scope sig conv.result dest a₃ = .ok (hidden, a₄) →
      resultCodeOf .w64 sig.result conv.result dsts hidden.dest a₆ = .ok (resultCode, a₇) →
      SafeFlat pub' (seqs [maskOf .w64 sig.result dsts, resultCode, hidden.copyOut])
        (pub'.clear (destWrites dest)) := by
  intro pub pub' a₃ a₄ a₅ a₆ a₇ hidden dsts resultCode sho hdsts ha45 ha56 hidOk resOk
  refine (safe_maskOf (ty := sig.result) sho.bounded hdsts).seq ((safe_resultCodeOf
    (SlotSet.bounded_mono sho.bounded (Nat.le_trans ha45 ha56)) sho.destPub resOk).seq ?_)
  cases hcr : conv.result with
  | hidden _ =>
    have hhd : hidden.dest = .none := by
      obtain ⟨_, _, ht⟩ := mBind_ok (by simpa only [hiddenOf, hcr] using hidOk)
      obtain ⟨_, _, hm⟩ := mBind_ok ht.2
      obtain ⟨_, _, hc⟩ := mBind_ok (freshSlot_bind_ok hm.2)
      obtain ⟨rfl, _⟩ := M.pure_ok.1 hc.2
      rfl
    exact sho.safeCopyOut.weaken (fun k hk => ⟨hk, by simp [hhd, destWrites]⟩)
      (fun _ _ h => h) (fun _ h => h)
  | none | words _ _ =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 (by simpa [hiddenOf, hcr] using hidOk)
    exact .skip

/-- Execute the lowered call sequence once Core arguments, call, and write-back succeed. -/
private theorem call_exec_sameLeak {pe callee sig args}
    (g : ExpCtx pe (.call callee sig args)) (hg : g.Ok) :
    ∀ {conv cCall argCode callStmt resultCode callCode words hidden dsts
       a₃ a₄ a₅ a₆ a₇ st₁' st₂' vals₁ vals₂ passed₁ passed₂ rc₁ rc₂},
      g.out₁ = Outcome.value rc₁.result { st₁' with world := rc₁.world, steps := g.st₁.steps + 1 } →
      g.out₂ = Outcome.value rc₂.result { st₂' with world := rc₂.world, steps := g.st₂.steps + 1 } →
      g.chk.ty = some sig.result → Check.checkArgs g.chk.ctx sig.params args = .ok () →
      Convention.ofSig .w64 sig = .ok conv →
      argsWords g.low.scope cCall conv.params args g.low.before = .ok ((argCode, words), a₃) →
      hiddenOf g.low.scope sig conv.result g.low.dest a₃ = .ok (hidden, a₄) →
      (∀ d ∈ dsts, a₄.nextSlot ≤ d) → a₄.nextSlot ≤ a₅.nextSlot →
      callStmtOf g.low.scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆) →
      resultCodeOf .w64 sig.result conv.result dsts hidden.dest a₆ = .ok (resultCode, a₇) →
      seqs [argCode, hidden.code, callStmt, maskOf .w64 sig.result dsts, resultCode,
        hidden.copyOut] = callCode →
      Flat.Stmt.seq (.tick 1) callCode = g.low.code →
      args.mapM (Atom.eval .w64 g.st₁.cells) = some vals₁ →
      args.mapM (Atom.eval .w64 g.st₂.cells) = some vals₂ →
      g.st₁.passArgs sig.params vals₁ = some passed₁ →
      g.st₂.passArgs sig.params vals₂ = some passed₂ →
      pe.run₁.core.call callee sig passed₁ g.st₁.world = some rc₁ →
      pe.run₂.core.call callee sig passed₂ g.st₂.world = some rc₂ →
      g.st₁.writeBack sig.params vals₁ rc₁.finals = some st₁' →
      g.st₂.writeBack sig.params vals₂ rc₂.finals = some st₂' → g.Goal := by
  intro conv cCall argCode callStmt resultCode callCode words hidden dsts
    a₃ a₄ a₅ a₆ a₇ st₁' st₂' vals₁ vals₂ passed₁ passed₂ rc₁ rc₂
    hout₁ hout₂ tyEq checked convOk argsOk hidOk hdsts_ge ha45 stmtOk resOk callEq codeEq
    hv₁ hv₂ hp₁ hp₂ hc₁ hc₂ hwb₁ hwb₂
  have hsw := hg.ct.inv₁.scopeWidth
  obtain ⟨fuel₁, fin₁⟩ := hg.r₁.finish
  obtain ⟨fuel₂, fin₂⟩ := hg.r₂.finish
  rw [hout₁] at fin₁
  rw [hout₂] at fin₂
  obtain ⟨fstEnd₁, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨fstEnd₂, fn₂⟩ := finish_normal_inv fin₂
  have gArgs := grows_argsWords' argsOk
  have gStmt := grows_callStmtOf' stmtOk
  have sfArgs := safe_argsWords (pub := .ofDest g.low.dest) hsw hg.hd.bounded argsOk
  obtain ⟨_, sho⟩ := safe_hiddenOf hsw (SlotSet.bounded_mono hg.hd.bounded gArgs.slots)
    (fun _ _ hdp => by simp [hdp]) (fun x hdp => Nat.lt_of_lt_of_le (hg.hd.2 x hdp) gArgs.slots) hidOk
  have sfTail := call_tail_safe sho hdsts_ge ha45 gStmt.slots hidOk resOk
  refine ⟨by
    rw [hout₁, hout₂]
    simpa [RefAgree, Outcome.value] using hg.ct.refAgree.of_keepsRefs
      (call_keepsRefs hg.rctx.envOk hg.hchk hg.ct.rel.holds₁ hv₁ hp₁
        (by rwa [← hg.rctx.env₁]) hwb₁)
      (call_keepsRefs hg.rctx.envOk hg.hchk hg.ct.rel.holds₂ hv₂ hp₂
        (by rwa [← hg.rctx.env₂]) hwb₂), ?_⟩
  have rAll₁ : Reaches pe.lctx₁.ctx (seqs [.tick 1, argCode, hidden.code, callStmt,
      maskOf .w64 sig.result dsts, resultCode, hidden.copyOut]) g.fst₁ fstEnd₁ := by
    simp only [seqs] at callEq ⊢
    rw [callEq, codeEq]
    exact hg.ct.reach₁ ⟨fuel₁, fn₁.eq⟩
  have rAll₂ : Reaches pe.lctx₂.ctx (seqs [.tick 1, argCode, hidden.code, callStmt,
      maskOf .w64 sig.result dsts, resultCode, hidden.copyOut]) g.fst₂ fstEnd₂ := by
    simp only [seqs] at callEq ⊢
    rw [callEq, codeEq]
    exact hg.ct.reach₂ ⟨fuel₂, fn₂.eq⟩
  rw [← codeEq, ← callEq]
  simp only [seqs] at rAll₁ rAll₂ ⊢
  exact SameLeak.tick_tail rAll₁ rAll₂ fun r₁' r₂' =>
    SameLeak.seq_safe sfArgs (hg.hd.frameAgree hg.ct.dataAddrEq) r₁' r₂'
      fun fstA₁ fstA₂ rA₁ rA₂ hagA r₁' r₂' =>
      SameLeak.seq_safe sho.safeCode hagA r₁' r₂' fun fstH₁ fstH₂ rH₁ rH₂ hagH r₁' r₂' => by
        obtain ⟨fstC₁, rC₁, rTail₁⟩ := Reaches.seq_inv r₁'
        obtain ⟨fstC₂, rC₂, rTail₂⟩ := Reaches.seq_inv r₂'
        exact SameLeak.seq_normal rC₁ rC₂
          (callStmt_sameLeak ⟨g, a₅, a₆, st₁', st₂', fstH₁, fstH₂, fstC₁, fstC₂, conv, callStmt,
              words, hidden, dsts, vals₁, vals₂, passed₁, passed₂, rc₁, rc₂⟩
            ⟨hg, convOk, stmtOk, hv₁, hv₂, hp₁, hp₂, hc₁, hc₂, hwb₁, hwb₂,
              (SafeFlatBr.reaches_world sho.safeCode rH₁).trans
                ((SafeFlatBr.reaches_world sfArgs rA₁).trans hg.ct.inv₁.tick.world),
              (SafeFlatBr.reaches_world sho.safeCode rH₂).trans
                ((SafeFlatBr.reaches_world sfArgs rA₂).trans hg.ct.inv₂.tick.world),
              (SafeFlatBr.reaches_world sfTail rTail₁).symm.trans fn₁.inv.world,
              (SafeFlatBr.reaches_world sfTail rTail₂).symm.trans fn₂.inv.world,
              call_mkView hsw tyEq checked convOk argsOk hidOk hg.r₁.before hv₁ hp₁
                (hg.ct.unreach₁ rA₁) (hg.ct.unreach₁ rH₁),
              call_mkView hsw tyEq checked convOk argsOk hidOk hg.r₂.before hv₂ hp₂
                (hg.ct.unreach₂ rA₂) (hg.ct.unreach₂ rH₂), rC₁, rC₂⟩)
          (SafeFlatBr.reaches sfTail
            (callStmt_frameAgree sho.bounded hdsts_ge ha45 stmtOk hagH rC₁ rC₂)
            rTail₁ rTail₂).1

/-- Leakage proof for `.call callee sig args`. -/
private theorem call_sameLeak {pe : PairEnv} {callee : Callee} {sig : Sig} {args : List Atom} :
    SameLeakHyp pe (.call callee sig args) := SameLeakHyp.ofCtx fun g hg => by
  obtain ⟨tyEq, checked⟩ := typed_call hg.r₁.before.typed
  obtain ⟨callCode, _, callOk⟩ := mBind_ok (by simpa only [lowerExp_call] using hg.r₁.before.lowered)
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
    obtain ⟨dstsEq, a5Eq⟩ := freshSlots_range conv.resultWords a₄ dsts a₅ dstsM.1
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hg.ct.inv₁.runOk.coreWidth, hg.ct.inv₂.runOk.coreWidth] at ev₁ ev₂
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
    exact call_exec_sameLeak g hg hout₁.symm hout₂.symm tyEq checked convOk argsOk.1 hidOk.1
      hdsts_ge (by simp [a5Eq]) stmtOk.1 resOk.1 callEq codeEq hv₁ hv₂ hp₁ hp₂ hc₁ hc₂ hwb₁ hwb₂

mutual
/-- Structural induction proving `SameLeakHyp pe e` for every Core expression `e`. -/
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
  | borrow _ex _p | borrow2 _ex _p | slice _ex _p _lo _hi =>
    intro _rt _cells _ctOut _low _chk _st₁ _st₂ _fst₁ _fst₂ _out₁ _out₂ _ct _rctx _r₁ _r₂ hchk
    simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | letIn _ty bound body => exact letIn_sameLeak (exp_sameLeak bound) (exp_sameLeak body)
  | matchEnum _scrut arms => exact matchEnum_sameLeak (arms_sameLeak_all arms)
  | switch _scrut _cases arms dflt =>
    exact switch_sameLeak (arms_sameLeak_all arms) (exp_sameLeak dflt)
  | loop _ty _lo _hi _lim body => exact loop_sameLeak (exp_sameLeak body)

/-- Structural induction lifting `exp_sameLeak` over `ExpList` arms. -/
private theorem arms_sameLeak_all {pe : PairEnv} : (arms : ExpList) → SameLeakArmsHyp pe arms
  | .nil => trivial
  | .cons a rest => ⟨exp_sameLeak a, arms_sameLeak_all rest⟩
end

/-- Constant-time lowering leakage equivalence for any Core expression `e`. -/
public theorem lowerExp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e :=
  exp_sameLeak e

end Millipede.LowerCt

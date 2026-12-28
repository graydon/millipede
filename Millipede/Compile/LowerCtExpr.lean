module

public import Millipede.Compile.LowerCtAtoms
public import Millipede.Compile.CtSound
public import Millipede.Compile.LowerSim

/-!
# Constant-time pair-execution lemmas for Core expressions

This module proves `PairEnds` for `lowerExp` (`exp_leak_pairEnds`) and `lowerArms`
(`arms_leak_pairEnds`), reusing `Lower.Sim`'s per-construct simulation lemmas for `Finish` and
`LabelSound.lock` for label-relation preservation.
-/

namespace Millipede.LowerCt

open Millipede
open Millipede.Core
open Millipede.Lower
open Millipede.Lower.Sim
open Millipede.LabelSound
open Millipede.CtSound

/-- Environment, oracle, and callee-leakage assumptions shared across an expression's
constant-time lowering proof. -/
public structure CtRunCtx (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) (e : Exp) : Prop where
  env₁ : run₁.core = ⟨.w64, env o₁, o₁⟩
  env₂ : run₂.core = ⟨.w64, env o₂, o₂⟩
  envOk : EnvLabelled lctx₁.labels env
  ext : ExternsNoninterfere .w64 lctx₁.labels
  agree : Noninterference.OraclesAgree lctx₁.labels o₁ o₂
  fcallees : FlatCalleesLeak lctx₁ lctx₂ e
  calls : ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
    ∀ own inst, lctx₁.labels (.fn sym) = some own →
      Noninterferes lctx₁.labels sig.params (own.at inst) (fun o => env o sym) .w64

/-- Whether a `Dest` that reads a base slot has matching slot values and is allocated below
`alloc.nextSlot`. -/
@[expose] public def DestAgree (alloc : Alloc) (dest : Dest) (fst₁ fst₂ : Flat.State 64) : Prop :=
  ∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < alloc.nextSlot

public theorem DestAgree.of_onlyFresh {a₀ a₁ : Alloc} {dest : Dest} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hd : DestAgree a₀ dest fst₁ fst₂) (hg : Alloc.Grows a₀ a₁)
    (of₁ : OnlyFresh a₀ fst₁ fst₁') (of₂ : OnlyFresh a₀ fst₂ fst₂') :
    DestAgree a₁ dest fst₁' fst₂' := by
  intro a o heq
  obtain ⟨heq_s, hlt⟩ := hd a o heq
  exact ⟨by rw [of₁.slots a hlt, of₂.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩

/-- `DestAgree` for `Dest.none` and `Dest.slot`. -/
public theorem DestAgree.nonMem {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (h : ∀ a o, dest ≠ .mem a o) : DestAgree alloc dest fst₁ fst₂ :=
  fun a o heq => absurd heq (h a o)

private theorem tick_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} (n : Nat) (fst₁ fst₂ : Flat.State 64) :
    PairReaches lctx₁ lctx₂ (.tick n) fst₁ fst₂
      { fst₁ with cost := fst₁.cost + n } { fst₂ with cost := fst₂.cost + n } :=
  .of_leakFree rfl ⟨1, rfl⟩ ⟨1, rfl⟩

private theorem seqs_tick_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hp : PairEnds lctx₁ lctx₂ s { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 }
      out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.seq (.tick 1) s) fst₁ fst₂ out₁ out₂ :=
  PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂) hp

private theorem PairEnds.of_finish {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {scope : Scope} {alloc : Alloc} {ty : Option Ty} {dest : Dest}
    {fst₁ fst₂ : Flat.State 64} {code : Flat.Stmt} {out₁ out₂ : Core.Outcome}
    {fout₁ fout₂ : Flat.Outcome 64} {fuel₁ fuel₂ : Nat}
    (ctx₁ : lctx₁.ctx = run₁.flat) (ctx₂ : lctx₂.ctx = run₂.flat)
    (p : PairEnds lctx₁ lctx₂ code fst₁ fst₂ fout₁ fout₂)
    (hne₁ : fout₁ ≠ .outOfFuel) (hne₂ : fout₂ ≠ .outOfFuel)
    (fin₁ : Finish run₁ scope alloc ty dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ code fst₁))
    (fin₂ : Finish run₂ scope alloc ty dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ code fst₂)) :
    PairEnds lctx₁ lctx₂ code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ code fst₁) (Flat.exec run₂.flat fuel₂ code fst₂) := by
  have hf₁ : Flat.exec run₁.flat fuel₁ code fst₁ ≠ .outOfFuel := by
    cases h : Flat.exec run₁.flat fuel₁ code fst₁ <;> simp_all [Finish]
  have hf₂ : Flat.exec run₂.flat fuel₂ code fst₂ ≠ .outOfFuel := by
    cases h : Flat.exec run₂.flat fuel₂ code fst₂ <;> simp_all [Finish]
  obtain ⟨hn₁, hns₁, hn₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := p
  have eq₁ := exec_det (by rw [ctx₁]) hf₁ e₁ hne₁
  have eq₂ := exec_det (by rw [ctx₂]) hf₂ e₂ hne₂
  exact eq₁ ▸ eq₂ ▸ ⟨hn₁, hns₁, hn₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩

private theorem PairEnds.of_pairReaches_normal {run₁ run₂ : Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Scope} {alloc : Alloc} {ty : Option Ty}
    {dest : Dest} {fst₁ fst₂ m₁ m₂ : Flat.State 64} {code : Flat.Stmt}
    {v₁ v₂ : Val} {st₁' st₂' : Core.State} {fuel₁ fuel₂ : Nat}
    (ctx₁ : lctx₁.ctx = run₁.flat) (ctx₂ : lctx₂.ctx = run₂.flat)
    (p : PairReaches lctx₁ lctx₂ code fst₁ fst₂ m₁ m₂)
    (fin₁ : Finish run₁ scope alloc ty dest fst₁ ⟨.normal v₁, st₁'⟩ (Flat.exec run₁.flat fuel₁ code fst₁))
    (fin₂ : Finish run₂ scope alloc ty dest fst₂ ⟨.normal v₂, st₂'⟩ (Flat.exec run₂.flat fuel₂ code fst₂)) :
    PairEnds lctx₁ lctx₂ code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ code fst₁)
      (Flat.exec run₂.flat fuel₂ code fst₂) :=
  PairEnds.of_finish ctx₁ ctx₂ p.ends (by simp) (by simp) fin₁ fin₂

private theorem brk_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64} {run₁ run₂ : Run .w64}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ctx₁ : lctx₁.ctx = run₁.flat) (ctx₂ : lctx₂.ctx = run₂.flat)
    (b₁ : Before run₁ low chk .brk st₁ fst₁)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁)
      (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp] at hlow
  split at hlow
  · simp only [M.pure_ok] at hlow; obtain ⟨hcode, _⟩ := hlow; rw [← hcode]
    exact PairEnds.of_finish ctx₁ ctx₂
      (fout₁ := .branch 2 { fst₁ with cost := fst₁.cost + 1 })
      (fout₂ := .branch 2 { fst₂ with cost := fst₂.cost + 1 })
      (.of_leakFree rfl (by simp) (by simp) (by simp) (by simp)
        ⟨2, by simp [seqs, Flat.exec, Flat.execSimple]⟩
        ⟨2, by simp [seqs, Flat.exec, Flat.execSimple]⟩)
      (by simp) (by simp) (hcode ▸ fin₁) (hcode ▸ fin₂)
  · simp [M.refuse_ok] at hlow

private theorem cont_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64} {run₁ run₂ : Run .w64}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ctx₁ : lctx₁.ctx = run₁.flat) (ctx₂ : lctx₂.ctx = run₂.flat)
    (b₁ : Before run₁ low chk .cont st₁ fst₁)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁)
      (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp] at hlow
  split at hlow
  · simp only [M.pure_ok] at hlow; obtain ⟨hcode, _⟩ := hlow; rw [← hcode]
    exact PairEnds.of_finish ctx₁ ctx₂
      (fout₁ := .branch 0 { fst₁ with cost := fst₁.cost + 1 })
      (fout₂ := .branch 0 { fst₂ with cost := fst₂.cost + 1 })
      (.of_leakFree rfl (by simp) (by simp) (by simp) (by simp)
        ⟨2, by simp [seqs, Flat.exec, Flat.execSimple]⟩
        ⟨2, by simp [seqs, Flat.exec, Flat.execSimple]⟩)
      (by simp) (by simp) (hcode ▸ fin₁) (hcode ▸ fin₂)
  · simp [M.refuse_ok] at hlow

private theorem ret_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {a : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.ret a) st₁ fst₁) (b₂ : Before run₂ low chk (.ret a) st₂ fst₂)
    (ev₁ : (Exp.ret a).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.ret a).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁)
      (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
  obtain ⟨⟨c₁, src, ty⟩, mid, hsrc, retCode, after, hret, hcode, _⟩ := hlow
  rw [← hcode]
  simp only [Exp.eval] at ev₁ ev₂
  cases ha₁ : a.eval run₁.core.width st₁.cells with
  | none => simp [ha₁] at ev₁
  | some v₁ =>
    cases ha₂ : a.eval run₂.core.width st₂.cells with
    | none => simp [ha₂] at ev₂
    | some v₂ =>
      simp only [ha₁, Option.map_some, Option.some.injEq] at ev₁; subst ev₁
      simp only [ha₂, Option.map_some, Option.some.injEq] at ev₂; subst ev₂
      rw [ct.inv₁.runOk.coreWidth] at ha₁; rw [ct.inv₂.runOk.coreWidth] at ha₂
      let t₁ : Flat.State 64 := { fst₁ with cost := fst₁.cost + 1 }
      let t₂ : Flat.State 64 := { fst₂ with cost := fst₂.cost + 1 }
      have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
        { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
      obtain ⟨m₁, m₂, p₁, sf₁, sf₂⟩ := atomSrc_pairReaches ct_t hsrc ha₁ ha₂
      have hg_src := grows_atomSrc low.scope a low.before _ _ hsrc
      have ct_m : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick m₁ m₂ :=
        CtInv.fresh ct_t sf₁.fresh sf₂.fresh (Alloc.Grows.refl _)
      have hres_ty : ty = low.scope.resultTy := by
        have ht := b₁.typed
        simp only [Check.typeOf, Check.expectAtom, except_bind_ok] at ht
        obtain ⟨_, ht_a, _⟩ := ht
        obtain ⟨t'', ht'', hreq⟩ := ht_a
        have hty_a := atomSrc_typed b₁.agrees ht'' hsrc
        have hret_ty : t'' = chk.ctx.result := by
          split at hreq <;> simp_all
        rw [hty_a, hret_ty, b₁.agrees.result]
      subst hres_ty
      have rdy₁ := sf₁.returnReady ct_t.inv₁ b₁.agrees.resultClass hg_src.slots
      have rdy₂ := sf₂.returnReady ct_t.inv₂ b₂.agrees.resultClass hg_src.slots
      have hmem : ∀ a' o', src = .mem a' o' → m₁.frame.slots a' = m₂.frame.slots a' ∧ a' < mid.nextSlot := by
        intro a' o' hs; subst hs
        exact ⟨atomOperand_mem_slots_eq ct_t hsrc (ct_t.ctx₁ ▸ sf₁.reach) (ct_t.ctx₂ ▸ sf₂.reach),
          sf₁.below a' (by simp [srcSlots])⟩
      obtain ⟨vals₁, vals₂, fst₁', fst₂', ch₁, ch₂, _, _, _, _, p₂, _, _, _, _⟩ :=
        emitReturn_pairEnds ct_m rdy₁ rdy₂ hret hmem
      exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm (seqs_tick_pairEnds (PairEnds.seq_normal p₁ p₂))
        (by simp) (by simp) (hcode ▸ fin₁) (hcode ▸ fin₂)

private theorem pairApart_atomSrc {run : Run .w64} {scope : Scope} {alloc mid : Alloc}
    {a : Atom} {c₁ : Flat.Stmt} {src : Src} {ty : Ty} {t : Ty} {chk : Checked}
    {low : Lowered} {st : Core.State} {fst : Flat.State 64}
    (b : Before run low chk (.atom a) st fst) (hlow : low.scope = scope) (halloc : low.before = alloc)
    (hsrc : atomSrc scope a alloc = .ok ((c₁, src, ty), mid))
    (hty : chk.ty = some t) :
    (∀ lo hi g, src = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a' o' g, src = .mem a' o' → low.dest = .pair g → a' ≠ g) := by
  have g_lt : ∀ g, low.dest = .pair g → g < low.before.nextSlot := fun g hg =>
    ((b.dest _ hty).below g (by simp [hg, destSlots])).1
  refine ⟨fun lo hi g hs hd => ?_, fun a' o' g hs hd => ?_⟩
  · cases a with
    | unit => simp [atomSrc, M.pure_ok] at hsrc; rw [hs] at hsrc; cases hsrc.1.2.1
    | lit _ _ =>
      simp only [atomSrc] at hsrc
      split at hsrc <;> simp only [M.pure_ok, Prod.mk.injEq] at hsrc <;> rw [hs] at hsrc
      · obtain ⟨⟨_, hsrc', _⟩, _⟩ := hsrc; cases hsrc'; simp
      · cases hsrc.1.2.1
    | var idx =>
      simp only [atomSrc, varSrc] at hsrc
      cases hv : scope.vars[idx]? with
      | none => simp [hv] at hsrc
      | some v =>
        simp only [hv] at hsrc
        cases home : v.home with
        | none => simp [home, M.pure_ok] at hsrc; rw [hs] at hsrc; cases hsrc.1.2.1
        | frame _ =>
          simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨_, _, _, ⟨_, hsrc', _⟩, _⟩ := hsrc; rw [hs] at hsrc'; cases hsrc'
        | slot n =>
          simp only [home, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨⟨_, hsrc', _⟩, _⟩ := hsrc; rw [hs] at hsrc'
          cases hty' : v.ty <;> simp only [hty', Lower.Ty.isWide] at hsrc' <;> (try cases hsrc')
          split at hsrc'
          · cases hsrc'
            have hwideW : Lower.Ty.isWide .w64 v.ty = true := by
              simp [hty', Lower.Ty.isWide, ← b.inv.scopeWidth]
              rw [hlow]; exact of_decide_eq_true ‹_›
            have hnot := (b.dest _ hty).fresh.1 g (by simp [hd, destSlots])
              _ (List.mem_of_getElem? (cellsOf_var (run := run) (hlow ▸ hv)))
            intro heq; cases heq; exact hnot (by simp [varCell, home, hwideW, Cell.slots])
          · cases hsrc'
  · cases a with
    | unit => simp [atomSrc, M.pure_ok] at hsrc; rw [hs] at hsrc; cases hsrc.1.2.1
    | lit _ _ =>
      simp only [atomSrc] at hsrc
      split at hsrc <;> simp only [M.pure_ok, Prod.mk.injEq] at hsrc <;> rw [hs] at hsrc <;> cases hsrc.1.2.1
    | var idx =>
      simp only [atomSrc, varSrc] at hsrc
      cases hv : scope.vars[idx]? with
      | none => simp [hv] at hsrc
      | some v =>
        simp only [hv] at hsrc
        cases home : v.home with
        | none => simp [home, M.pure_ok] at hsrc; rw [hs] at hsrc; cases hsrc.1.2.1
        | slot _ =>
          simp only [home, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨⟨_, hsrc', _⟩, _⟩ := hsrc; rw [hs] at hsrc'
          cases hty' : v.ty <;> simp only [hty', Lower.Ty.isWide] at hsrc' <;> (try cases hsrc')
          split at hsrc' <;> cases hsrc'
        | frame _ =>
          simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨_, _, _, ⟨_, hsrc', _⟩, _⟩ := hsrc; rw [hs] at hsrc'; cases hsrc'
          have := g_lt g hd; rw [halloc] at this; omega

private theorem atom_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {a : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.atom a) st₁ fst₁) (b₂ : Before run₂ low chk (.atom a) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (ev₁ : (Exp.atom a).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.atom a).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
  obtain ⟨⟨c₁, src, ty⟩, mid, hsrc, cp, after, hcopy, hcode, hafter⟩ := hlow
  subst hafter
  obtain ⟨t, typed, hchk_ty⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using b₁.typed
  obtain rfl := atomSrc_typed b₁.agrees typed hsrc
  simp only [Exp.eval, Option.map_eq_some_iff] at ev₁ ev₂
  obtain ⟨v₁, ha₁, rfl⟩ := ev₁; obtain ⟨v₂, ha₂, rfl⟩ := ev₂
  rw [ct.inv₁.runOk.coreWidth] at ha₁; rw [ct.inv₂.runOk.coreWidth] at ha₂
  let t₁ : Flat.State 64 := { fst₁ with cost := fst₁.cost + 1 }
  let t₂ : Flat.State 64 := { fst₂ with cost := fst₂.cost + 1 }
  have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
    { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
  obtain ⟨m₁, m₂, p₁, sf₁, sf₂⟩ := atomSrc_pairReaches ct_t hsrc ha₁ ha₂
  have hg_src := grows_atomSrc low.scope a low.before _ _ hsrc
  have ct_m := CtInv.fresh ct_t sf₁.fresh sf₂.fresh hg_src
  have pa₁ := pairApart_atomSrc b₁ rfl rfl hsrc hchk_ty.symm
  have pa₂ := pairApart_atomSrc b₂ rfl rfl hsrc hchk_ty.symm
  have rd₁ := b₁.dest _ hchk_ty.symm
  have rd₂ := b₂.dest _ hchk_ty.symm
  have rd₁' := rd₁.reframe (fun n hn => sf₁.fresh.slots n (rd₁.below n (destReads_slots hn).1).1)
  have rd₂' := rd₂.reframe (fun n hn => sf₂.fresh.slots n (rd₂.below n (destReads_slots hn).1).1)
  have rdy₁ : StoreReady run₁ low.scope mid st₁.tick m₁ ty low.dest :=
    { inv := ct_m.inv₁
      dest := ⟨fun n hn => ⟨Nat.lt_of_lt_of_le (rd₁'.below n hn).1 hg_src.slots, (rd₁'.below n hn).2⟩,
        rd₁'.fits, ⟨rd₁'.fresh.1, fun c hc s hs pos =>
          let ⟨h1, h2, h3⟩ := rd₁'.fresh.2 c hc s hs pos
          ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left hg_src.top _), h3⟩⟩, rd₁'.noWrap⟩
      fits := Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcopy).size b₁.fits }
  have rdy₂ : StoreReady run₂ low.scope mid st₂.tick m₂ ty low.dest :=
    { inv := ct_m.inv₂
      dest := ⟨fun n hn => ⟨Nat.lt_of_lt_of_le (rd₂'.below n hn).1 hg_src.slots, (rd₂'.below n hn).2⟩,
        rd₂'.fits, ⟨rd₂'.fresh.1, fun c hc s hs pos =>
          let ⟨h1, h2, h3⟩ := rd₂'.fresh.2 c hc s hs pos
          ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left hg_src.top _), h3⟩⟩, rd₂'.noWrap⟩
      fits := Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcopy).size b₂.fits }
  have hcopy' : copy .w64 ty src low.dest mid = .ok (cp, low.after) := by
    rwa [← ct.inv₁.scopeWidth]
  have hsrc_mem : ∀ a' o', src = .mem a' o' → m₁.frame.slots a' = m₂.frame.slots a' := by
    intro a' o' hs; subst hs
    exact atomOperand_mem_slots_eq ct_t hsrc (ct_t.ctx₁ ▸ sf₁.reach) (ct_t.ctx₂ ▸ sf₂.reach)
  have hdest_t : DestAgree low.before low.dest t₁ t₂ := hdest
  have hdest_m : ∀ a' o', low.dest = .mem a' o' → m₁.frame.slots a' = m₂.frame.slots a' := by
    intro a' o' hd
    have h := DestAgree.of_onlyFresh hdest_t hg_src sf₁.fresh sf₂.fresh
    exact (h a' o' hd).1
  obtain ⟨m₁', m₂', _, _, _, _, p₂, _, _⟩ :=
    copy_pairReaches (sf₁.copyReady rdy₁ pa₁) (sf₂.copyReady rdy₂ pa₂) hcopy' hsrc_mem hdest_m
  rw [← hcode] at fin₁ fin₂ ⊢
  exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
    (PairReaches.seq (tick_pairReaches 1 fst₁ fst₂) (PairReaches.seq p₁ p₂)) fin₁ fin₂

private theorem storeReady_of_onlyFresh {run : Run .w64} {scope : Scope} {alloc mid : Alloc}
    {st : Core.State} {fst midFst : Flat.State 64} {ty : Ty} {dest : Dest}
    (rd : DestOk run scope alloc fst ty dest)
    (sf : OnlyFresh alloc fst midFst) (inv : Inv run scope mid st.tick midFst)
    (hg : alloc.Grows mid) (hfits : mid.dataMax ≤ run.dataBytes) :
    StoreReady run scope mid st.tick midFst ty dest :=
  let rd' := rd.reframe (fun n hn => sf.slots n (rd.below n (destReads_slots hn).1).1)
  { inv := inv
    dest := ⟨fun n hn => ⟨Nat.lt_of_lt_of_le (rd'.below n hn).1 hg.slots, (rd'.below n hn).2⟩,
      rd'.fits, ⟨rd'.fresh.1, fun c hc s hs pos =>
        let ⟨h1, h2, h3⟩ := rd'.fresh.2 c hc s hs pos
        ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left hg.top _), h3⟩⟩, rd'.noWrap⟩
    fits := hfits }

private theorem indexAddr_slot' {base idx : Flat.Operand} {sz : Nat} {a a' : Alloc} {c : Flat.Stmt} {t : Nat}
    (h : indexAddr base idx sz a = .ok ((c, t), a')) : a.nextSlot ≤ t := by
  by_cases h1 : sz = 1 <;> simp only [indexAddr, h1, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok,
    Prod.mk.injEq] at h
  · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩ := h; exact Nat.le_refl _
  · obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h; simp at h; omega

private theorem resolvePlace_mem_slot' {run : Run .w64} (scope : Scope)
    (hsw : scope.width = .w64) (p : Core.Place) (alloc mid : Alloc) (r : Resolved)
    (hlow : resolvePlace scope p alloc = .ok (r, mid)) (a : Nat) (ha : a ∈ locSlots r.loc)
    (hlt : a < alloc.nextSlot) : ∃ c ∈ cellsOf run scope, a ∈ c.slots := by
  match p with
  | .var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [resolvePlace, hv] at hlow
    | some var =>
      simp only [resolvePlace, hv] at hlow
      cases home : var.home with
      | none =>
        simp only [home, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨rfl, rfl⟩ := hlow; simp [locSlots] at ha
      | slot s =>
        cases hty : var.ty <;> simp only [home, hty, M.pure_ok, Prod.mk.injEq] at hlow
        all_goals
          first
          | (obtain ⟨rfl, rfl⟩ := hlow
             refine ⟨varCell .w64 run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
             simp only [varCell, home, hty, Cell.slots, locSlots] at ha ⊢; exact ha)
          | (by_cases hw : Lower.Ty.isWide scope.width var.ty = true
             · have hwW : Lower.Ty.isWide .w64 var.ty = true := by rw [← hsw]; exact hw
               simp only [hty] at hw hwW; simp only [hw, ↓reduceIte] at hlow
               obtain ⟨rfl, rfl⟩ := hlow
               refine ⟨varCell .w64 run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
               simp only [varCell, home, hty, hwW, ↓reduceIte, Cell.slots, locSlots] at ha ⊢; exact ha
             · have hw' : Lower.Ty.isWide scope.width var.ty = false := Bool.eq_false_iff.2 hw
               have hwW : Lower.Ty.isWide .w64 var.ty = false := by rw [← hsw]; exact hw'
               simp only [hty] at hw' hwW; simp only [hw', Bool.false_eq_true, ↓reduceIte] at hlow
               obtain ⟨rfl, rfl⟩ := hlow
               refine ⟨varCell .w64 run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
               simp only [varCell, home, hty, hwW, Bool.false_eq_true, ↓reduceIte, Cell.slots, locSlots] at ha ⊢; exact ha)
      | frame _ =>
        simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨_, _, _, rfl, rfl⟩ := hlow
        simp only [locSlots, List.mem_singleton] at ha; subst ha; omega
  | .deref base =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hlow
    have g₁ := grows_resolvePlace _ _ _ _ _ bOk
    cases ty₁ with
    | ref _ _ =>
      cases loc₁ with
      | none | pair _ => simp [M.bind_ok] at rest
      | slot s =>
        simp only [M.pure_ok, Prod.mk.injEq] at rest; obtain ⟨rfl, rfl⟩ := rest
        exact resolvePlace_mem_slot' scope hsw base alloc a₁ _ bOk a (by simpa [locSlots] using ha) hlt
      | mem _ _ =>
        obtain ⟨wAcc, a_w, wOk, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
        obtain ⟨_, rfl⟩ := accessOf_ok wOk
        simp only [locSlots, List.mem_singleton] at ha; subst ha; have := g₁.slots; omega
    | _ => simp [M.bind_ok] at rest
  | .field base k =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hlow
    cases ty₁ with
    | struct fields =>
      cases loc₁ with
      | none | slot _ | pair _ => simp [M.bind_ok] at rest
      | mem addr _ =>
        cases hget : fields.get? k <;> simp only [hget, M.bind_ok, M.refuse_ok] at rest
        cases hoff : (TyList.fieldOffsets scope.width fields)[k]? <;>
          simp only [hoff, M.bind_ok, M.refuse_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl⟩ := rest
        exact resolvePlace_mem_slot' scope hsw base alloc a₁ _ bOk a (by simpa [locSlots] using ha) hlt
    | _ => simp [M.bind_ok] at rest
  | .index base i =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, _, a₂, iOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hlow
    have g₁₂ := (grows_resolvePlace _ _ _ _ _ bOk).trans (grows_atomOperand _ _ _ _ _ iOk)
    cases ty₁ with
    | arr _ _ =>
      cases loc₁ with
      | none | slot _ | pair _ => simp [M.bind_ok] at rest
      | mem _ _ =>
        cases i <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at rest <;>
          first
          | (obtain ⟨rfl, rfl⟩ := rest
             exact resolvePlace_mem_slot' scope hsw base alloc a₁ _ bOk a (by simpa [locSlots] using ha) hlt)
          | (obtain ⟨⟨_, t'⟩, hrest⟩ := rest; obtain ⟨a₃, hIdx, hres, rfl⟩ := hrest
             have hge := indexAddr_slot' hIdx; rw [← hres] at ha
             simp only [locSlots, List.mem_singleton] at ha; subst ha; have := g₁₂.slots; omega)
    | slice _ _ =>
      cases loc₁ with
      | none | slot _ | mem _ _ => simp [M.bind_ok] at rest
      | pair _ =>
        obtain ⟨⟨_, t'⟩, a₃, hIdx, hres, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using rest
        have hge := indexAddr_slot' hIdx; rw [← hres] at ha
        simp only [locSlots, List.mem_singleton] at ha; subst ha; have := g₁₂.slots; omega
    | _ => simp [M.bind_ok] at rest

private theorem pairApart_loc {run : Run .w64} {low : Lowered} {chk : Checked}
    {e : Exp} {st : Core.State} {fst : Flat.State 64} {p : Core.Place} {r : Resolved} {mid : Alloc}
    {t : Ty} (b : Before run low chk e st fst) (hty : chk.ty = some t)
    (rOk : resolvePlace low.scope p low.before = .ok (r, mid)) :
    (∀ lo hi g, r.loc.src = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, r.loc.src = .mem a o → low.dest = .pair g → a ≠ g) := by
  refine ⟨fun lo hi g h _ => by cases hloc : r.loc <;> simp [hloc, Loc.src] at h, fun a o g hs hd => ?_⟩
  have hg_old : g < low.before.nextSlot := ((b.dest _ hty).below g (by simp [hd, destSlots])).1
  have hg_fresh : ∀ c ∈ cellsOf run low.scope, g ∉ c.slots :=
    fun c hc => (b.dest _ hty).fresh.1 g (by simp [hd, destSlots]) c hc
  have ha_in : a ∈ locSlots r.loc := by
    cases hr : r.loc <;> simp [hr, Loc.src] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> simp [locSlots]
  intro heq; subst heq
  obtain ⟨c, hc, hmem⟩ := resolvePlace_mem_slot' low.scope b.inv.scopeWidth p low.before mid r rOk a ha_in hg_old
  exact hg_fresh c hc hmem

private theorem place_resolve_tick (w : Width) (st : Core.State) (p : Core.Place) :
    p.resolve w st.tick = p.resolve w st := by
  match p with
  | .var _ => rfl
  | .field base _ => simp [Place.resolve, place_resolve_tick w st base]
  | .index base _ =>
    dsimp only [Place.resolve]; rw [place_resolve_tick w st base]; rfl
  | .deref base =>
    dsimp only [Place.resolve]; rw [place_resolve_tick w st base]; rfl

private theorem read_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {p : Core.Place}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.read p) st₁ fst₁) (b₂ : Before run₂ low chk (.read p) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (hidx_or : (∃ pl, LabelCheck.placeLabel cells p = .ok pl ∧ pl.index = false) ∨ ∃ idx, p = .var idx)
    (ev₁ : (Exp.read p).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.read p).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp_read, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
  obtain ⟨r, mid, rOk, cp, after, hcopy, hcode, hafter⟩ := hlow; subst hafter
  obtain ⟨t, typedP, hchk_ty⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using b₁.typed
  simp only [Exp.eval] at ev₁ ev₂
  cases hr₁ : p.resolve run₁.core.width st₁ with
  | none => simp [hr₁] at ev₁
  | some path₁ =>
    cases hr₂ : p.resolve run₂.core.width st₂ with
    | none => simp [hr₂] at ev₂
    | some path₂ =>
      simp only [hr₁, hr₂] at ev₁ ev₂
      cases hg₁ : st₁.get path₁ with
      | none => simp [hg₁] at ev₁
      | some v₁ =>
        cases hg₂ : st₂.get path₂ with
        | none => simp [hg₂] at ev₂
        | some v₂ =>
            simp only [hg₁, hg₂, Option.map_some, Option.some.injEq] at ev₁ ev₂; subst ev₁ ev₂
            obtain ⟨rfl, ⟨m₁', found₁⟩, -⟩ := b₁.placeFound rOk typedP hr₁
            obtain ⟨_, ⟨m₂', found₂⟩, -⟩ := b₂.placeFound rOk typedP hr₂
            rw [ct.inv₁.runOk.coreWidth] at hr₁; rw [ct.inv₂.runOk.coreWidth] at hr₂
            let t₁ : Flat.State 64 := { fst₁ with cost := fst₁.cost + 1 }
            let t₂ : Flat.State 64 := { fst₂ with cost := fst₂.cost + 1 }
            have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
              { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
            have hp_res : ∃ m₁ m₂,
                PairReaches lctx₁ lctx₂ r.code t₁ t₂ m₁ m₂ ∧
                LocAt run₁ low.scope m₁ r.ty path₁ r.loc ∧ LocAt run₂ low.scope m₂ r.ty path₂ r.loc ∧
                OnlyFresh low.before t₁ m₁ ∧ OnlyFresh low.before t₂ m₂ ∧
                (∀ a o, r.loc = .mem a o → m₁.frame.slots a = m₂.frame.slots a) := by
              rcases hidx_or with ⟨pl, hpl, hidx⟩ | ⟨idx, rfl⟩
              · exact resolvePlace_pairReaches ct_t hpl hidx rOk b₁.agrees typedP
                  (by rw [place_resolve_tick]; exact hr₁) (by rw [place_resolve_tick]; exact hr₂)
              · exact resolvePlace_var_pairReaches ct_t rOk b₁.agrees typedP
                  (by rw [place_resolve_tick]; exact hr₁) (by rw [place_resolve_tick]; exact hr₂)
            obtain ⟨m₁, m₂, p₁, loc₁, loc₂, sf₁, sf₂, hmem⟩ := hp_res
            have hg_res := grows_resolvePlace _ _ _ _ _ rOk
            have inv₁' := (sf₁.inv ct_t.inv₁).realloc (ct_t.inv₁.allocated.grow hg_res)
            have inv₂' := (sf₂.inv ct_t.inv₂).realloc (ct_t.inv₂.allocated.grow hg_res)
            have hg₁' : st₁.tick.get path₁ = some v₁ := hg₁
            have hg₂' : st₂.tick.get path₂ = some v₂ := hg₂
            have hsrc₁ := loc₁.srcOk inv₁' found₁.below hg₁'
            have hsrc₂ := loc₂.srcOk inv₂' found₂.below hg₂'
            have rd₁ := b₁.dest _ hchk_ty.symm
            have rd₂ := b₂.dest _ hchk_ty.symm
            have rdy₁ := storeReady_of_onlyFresh
              (⟨rd₁.below, rd₁.fits, rd₁.fresh, rd₁.noWrap⟩ : DestOk run₁ low.scope low.before t₁ r.ty low.dest)
              sf₁ inv₁' hg_res (Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcopy).size b₁.fits)
            have rdy₂ := storeReady_of_onlyFresh
              (⟨rd₂.below, rd₂.fits, rd₂.fresh, rd₂.noWrap⟩ : DestOk run₂ low.scope low.before t₂ r.ty low.dest)
              sf₂ inv₂' hg_res (Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcopy).size b₂.fits)
            have hsrc_mem : ∀ a o, r.loc.src = .mem a o → m₁.frame.slots a = m₂.frame.slots a := by
              intro a o hs; cases hr : r.loc <;> simp [hr, Loc.src] at hs
              obtain ⟨rfl, rfl⟩ := hs; exact hmem _ _ hr
            have hdest_t : DestAgree low.before low.dest t₁ t₂ := hdest
            have hdest_m : ∀ a o, low.dest = .mem a o → m₁.frame.slots a = m₂.frame.slots a := fun a o hd =>
              (DestAgree.of_onlyFresh hdest_t hg_res sf₁ sf₂ a o hd).1
            have finish_src : ∀ {src' : Src},
                copy .w64 r.ty src' low.dest mid = .ok (cp, low.after) →
                SrcOk run₁ low.scope mid m₁ r.ty v₁ src' →
                SrcOk run₂ low.scope mid m₂ r.ty v₂ src' →
                (∀ lo hi g, src' = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) →
                (∀ a o g, src' = .mem a o → low.dest = .pair g → a ≠ g) →
                (∀ a o, src' = .mem a o → m₁.frame.slots a = m₂.frame.slots a) →
                PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
                  (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
              intro src' hcp' hs₁ hs₂ hpa₁ hpa₂ hm
              obtain ⟨_, _, _, _, _, _, p₂, _, _⟩ :=
                copy_pairReaches (hs₁.copyReady rdy₁ ⟨hpa₁, hpa₂⟩)
                  (hs₂.copyReady rdy₂ ⟨hpa₁, hpa₂⟩) hcp' hm hdest_m
              rw [← hcode] at fin₁ fin₂ ⊢
              exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
                (PairReaches.seq (tick_pairReaches 1 fst₁ fst₂) (PairReaches.seq p₁ p₂)) fin₁ fin₂
            cases hr : r.loc with
            | pair n =>
              by_cases hw : Lower.Ty.isWide .w64 r.ty = true
              · simp only [hr, hw, ct.inv₁.scopeWidth, ↓reduceIte] at hcopy
                cases hty : r.ty with
                | scalar s =>
                  simp only [hty] at hw hsrc₁ hsrc₂
                  have hw' : Width.w64.bytes < s.bytes .w64 := by simpa [Lower.Ty.isWide] using hw
                  cases hv₁ : v₁ with
                  | scalar s₁' val₁ =>
                    cases hv₂ : v₂ with
                    | scalar s₂' val₂ =>
                      have ho₁ := hsrc₁.holds; have ho₂ := hsrc₂.holds
                      simp only [hr, Loc.src, SrcAt, Sim.Holds, hv₁, hv₂] at ho₁ ho₂
                      obtain ⟨rfl, _, ha₁, hlo₁, hhi₁⟩ := ho₁
                      obtain ⟨rfl, _, ha₂, hlo₂, hhi₂⟩ := ho₂
                      obtain ⟨c, hc, _, hpn1⟩ := hsrc₁.pairCell n (by simp [hr, Loc.src])
                      have pa_w : ∀ lo hi g, Src.wide (.slot n) (.slot (n + 1)) = .wide lo hi →
                          low.dest = .pair g → hi ≠ .slot g := by
                        intro lo hi g hwide hd heq
                        obtain ⟨_, rfl⟩ := Src.wide.inj hwide
                        obtain rfl : g = n + 1 := (Flat.Operand.slot.inj heq).symm
                        exact absurd hpn1 ((b₁.dest _ hchk_ty.symm).fresh.1 (n + 1) (by simp [hd, destSlots]) c hc)
                      exact finish_src (src' := .wide (.slot n) (.slot (n + 1))) hcopy
                        { holds := ⟨s, val₁, hty, hv₁, hw', by simpa [hty, hv₁] using ha₁, hlo₁, hhi₁⟩
                          below := fun k hk => by
                            simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
                            rcases hk with rfl | rfl <;> exact hsrc₁.below _ (by simp [hr, Loc.src, srcSlots])
                          pairCell := fun _ h => nomatch h
                          memHome := fun _ _ h => nomatch h }
                        { holds := ⟨s, val₂, hty, hv₂, hw', by simpa [hty, hv₂] using ha₂, hlo₂, hhi₂⟩
                          below := fun k hk => by
                            simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
                            rcases hk with rfl | rfl <;> exact hsrc₂.below _ (by simp [hr, Loc.src, srcSlots])
                          pairCell := fun _ h => nomatch h
                          memHome := fun _ _ h => nomatch h }
                        pa_w (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
                    | _ => have ho₂ := hsrc₂.holds; simp [hr, Loc.src, SrcAt, Sim.Holds, hv₂] at ho₂
                  | _ => have ho₁ := hsrc₁.holds; simp [hr, Loc.src, SrcAt, Sim.Holds, hv₁] at ho₁
                | _ => simp [hty, Lower.Ty.isWide] at hw
              · simp only [hr, hw, ct.inv₁.scopeWidth, Bool.false_eq_true, ↓reduceIte] at hcopy
                have pa := pairApart_loc b₁ hchk_ty.symm rOk
                rw [hr] at pa hsrc₁ hsrc₂ hsrc_mem
                exact finish_src hcopy hsrc₁ hsrc₂ pa.1 pa.2 hsrc_mem
            | none | slot _ | mem _ _ =>
              have hcopy' : copy .w64 r.ty r.loc.src low.dest mid = .ok (cp, low.after) := by
                simp_all [Loc.src, ← ct.inv₁.scopeWidth]
              have pa := pairApart_loc b₁ hchk_ty.symm rOk
              exact finish_src (src' := r.loc.src) hcopy' hsrc₁ hsrc₂ pa.1 pa.2 hsrc_mem

private theorem len_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {p : Core.Place}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.len p) st₁ fst₁) (b₂ : Before run₂ low chk (.len p) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (ev₁ : (Exp.len p).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.len p).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp_len, lowerLen, M.bind_ok] at hlow
  obtain ⟨r, mid, rOk, rest⟩ := hlow
  obtain ⟨t, typedP, hchk_ty⟩ := by simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  simp only [Exp.eval] at ev₁ ev₂
  cases hr₁ : p.resolve run₁.core.width st₁ with
  | none => simp [hr₁] at ev₁
  | some path₁ =>
    cases hr₂ : p.resolve run₂.core.width st₂ with
    | none => simp [hr₂] at ev₂
    | some path₂ =>
      simp only [hr₁, hr₂] at ev₁ ev₂
      cases hg₁ : st₁.get path₁ with
      | none => simp [hg₁] at ev₁
      | some v₁ =>
        cases hg₂ : st₂.get path₂ with
        | none => simp [hg₂] at ev₂
        | some v₂ =>
          simp only [hg₁, hg₂] at ev₁ ev₂
          obtain ⟨rfl, ⟨m₁, found₁⟩, -⟩ := b₁.placeFound rOk typedP hr₁
          obtain ⟨_, ⟨m₂, found₂⟩, -⟩ := b₂.placeFound rOk typedP hr₂
          obtain ⟨c₁, cty₁, holds₁, pl₁⟩ := found₁.at_.holds b₁.inv hg₁
          obtain ⟨c₂, cty₂, holds₂, pl₂⟩ := found₂.at_.holds b₂.inv hg₂
          have hg_res := grows_resolvePlace _ _ _ _ _ rOk
          have finish_word : ∀ {cp : Flat.Stmt} (op : Flat.Operand) (n₁ n₂ : Nat),
              copy low.scope.width .usize (.word op) low.dest mid = .ok (cp, low.after) →
              seqs [.tick 1, cp] = low.code → chk.ty = some .usize →
              n₁ < 2 ^ 64 → n₂ < 2 ^ 64 → (∀ k, op = .slot k → k < mid.nextSlot) →
              op.eval { fst₁ with cost := fst₁.cost + 1 }.frame = BitVec.ofNat 64 n₁ →
              op.eval { fst₂ with cost := fst₂.cost + 1 }.frame = BitVec.ofNat 64 n₂ →
              out₁ = .value (.usize n₁) st₁.tick → out₂ = .value (.usize n₂) st₂.tick →
              PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
                (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
            intro cp op n₁ n₂ hcp hcode hty lt₁ lt₂ below opEval₁ opEval₂ hout₁ hout₂
            subst hout₁ hout₂
            let t₁ : Flat.State 64 := { fst₁ with cost := fst₁.cost + 1 }
            let t₂ : Flat.State 64 := { fst₂ with cost := fst₂.cost + 1 }
            have rd₁ := b₁.dest _ hty
            have rd₂ := b₂.dest _ hty
            have rdy₁ : StoreReady run₁ low.scope mid st₁.tick t₁ .usize low.dest :=
              { inv := ct.inv₁.tick.realloc (ct.inv₁.allocated.grow hg_res)
                dest := ⟨fun n hn => ⟨Nat.lt_of_lt_of_le (rd₁.below n hn).1 hg_res.slots, (rd₁.below n hn).2⟩,
                  rd₁.fits, ⟨rd₁.fresh.1, fun c hc s hs pos =>
                    let ⟨h1, h2, h3⟩ := rd₁.fresh.2 c hc s hs pos
                    ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left hg_res.top _), h3⟩⟩, rd₁.noWrap⟩
                fits := Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcp).size b₁.fits }
            have rdy₂ : StoreReady run₂ low.scope mid st₂.tick t₂ .usize low.dest :=
              { inv := ct.inv₂.tick.realloc (ct.inv₂.allocated.grow hg_res)
                dest := ⟨fun n hn => ⟨Nat.lt_of_lt_of_le (rd₂.below n hn).1 hg_res.slots, (rd₂.below n hn).2⟩,
                  rd₂.fits, ⟨rd₂.fresh.1, fun c hc s hs pos =>
                    let ⟨h1, h2, h3⟩ := rd₂.fresh.2 c hc s hs pos
                    ⟨h1, Nat.le_trans h2 (Nat.add_le_add_left hg_res.top _), h3⟩⟩, rd₂.noWrap⟩
                fits := Nat.le_trans (grows_copy _ _ _ _ _ _ _ hcp).size b₂.fits }
            have hsrc₁ : SrcOk run₁ low.scope mid t₁ .usize (.usize n₁) (.word op) :=
              ⟨⟨by simp [Ty.admits, Scalar.size]; exact decide_eq_true lt₁, n₁, by simp [wordOf, Scalar.bytes], opEval₁⟩,
                fun k hk => by cases op <;> simp_all [srcSlots], by simp, by simp⟩
            have hsrc₂ : SrcOk run₂ low.scope mid t₂ .usize (.usize n₂) (.word op) :=
              ⟨⟨by simp [Ty.admits, Scalar.size]; exact decide_eq_true lt₂, n₂, by simp [wordOf, Scalar.bytes], opEval₂⟩,
                fun k hk => by cases op <;> simp_all [srcSlots], by simp, by simp⟩
            have hcp' : copy .w64 .usize (.word op) low.dest mid = .ok (cp, low.after) := by
              rwa [← ct.inv₁.scopeWidth]
            have hdest_m : ∀ a o, low.dest = .mem a o →
                ({ fst₁ with cost := fst₁.cost + 1 } : Flat.State 64).frame.slots a =
                ({ fst₂ with cost := fst₂.cost + 1 } : Flat.State 64).frame.slots a :=
              fun a o hd => (hdest a o hd).1
            obtain ⟨_, _, _, _, _, _, p₂, _, _⟩ :=
              copy_pairReaches (hsrc₁.copyReady rdy₁ (by simp)) (hsrc₂.copyReady rdy₂ (by simp))
                hcp' (by simp) hdest_m
            rw [← hcode] at fin₁ fin₂ ⊢
            exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
              (PairReaches.seq (tick_pairReaches 1 fst₁ fst₂) p₂) fin₁ fin₂
          rcases r with ⟨code, loc, ty⟩
          rcases c₁ with ⟨cty₁', place₁, _⟩; rcases c₂ with ⟨cty₂', place₂, _⟩
          simp only at rest cty₁ cty₂ pl₁ pl₂ holds₁ holds₂
          subst cty₁; subst cty₂; cases cty₂' with
          | arr elem n =>
            dsimp only at rest; split at rest
            · simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
            rename_i small
            obtain ⟨cp, after, hcp, hcode, hafter⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
            subst hafter
            obtain ⟨_, rfl, len₁⟩ := holds₁.arr; obtain ⟨_, rfl, len₂⟩ := holds₂.arr
            rw [b₁.inv.scopeWidth] at small
            have hlt : n < 2 ^ 64 := Nat.lt_of_not_le small
            have hty_u : chk.ty = some .usize := by
              rw [b₁.agrees.width, b₁.inv.scopeWidth] at hchk_ty
              simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hchk_ty
              split at hchk_ty <;> simp_all
            exact finish_word (.imm n) n n hcp hcode hty_u hlt hlt
              (by simp) (by simp) (by simp) (by rw [← len₁]; exact Option.some.inj ev₁.symm)
              (by rw [← len₂]; exact Option.some.inj ev₂.symm)
          | slice ex elem =>
            cases loc with
            | pair _ =>
              obtain ⟨cp, after, hcp, hcode, hafter⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
              subst hafter
              simp only [pure, Except.pure, Except.ok.injEq] at hchk_ty
              obtain ⟨g₁, _, _, len₁, p₁', rfl, _, _, _, _, _, _, lt₁, _, slotLen₁⟩ := holds₁.slice
              obtain ⟨g₂, _, _, len₂, p₂', rfl, _, _, _, _, _, _, lt₂, _, slotLen₂⟩ := holds₂.slice
              have hg₁' := (Loc.pair.inj (pl₁ g₁ p₁')).symm
              have hg₂' := (Loc.pair.inj (pl₂ g₂ p₂')).symm
              have hgeq : g₂ = g₁ := by rw [← hg₁'] at hg₂'; cases hg₂'; rfl
              subst hg₁' hgeq
              exact finish_word (.slot (g₂ + 1)) len₁ len₂ hcp hcode hchk_ty.symm lt₁ lt₂
                (fun k hk => by
                  obtain rfl : k = g₂ + 1 := by cases hk; rfl
                  exact (found₁.below (g₂ + 1) (by simp [locSlots])).1)
                slotLen₁ slotLen₂ (Option.some.inj ev₁.symm) (Option.some.inj ev₂.symm)
            | _ => simp only [M.refuse_ok] at rest
          | _ => simp only [M.refuse_ok] at rest

private theorem copy_word_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {s : Scalar} {op : Flat.Operand} {dest : Dest} {mid after : Alloc}
    {cp : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hcp : copy .w64 (.scalar s) (.word op) dest mid = .ok (cp, after))
    (hdest : ∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < mid.nextSlot)
    (r₁ : Reaches lctx₁.ctx cp fst₁ fst₁') (r₂ : Reaches lctx₂.ctx cp fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ cp fst₁ fst₂ fst₁' fst₂' := by
  have hpos : (Ty.size .w64 (.scalar s) == 0) = false := by cases s <;> decide
  simp only [copy, hpos, Bool.false_eq_true, ↓reduceIte] at hcp
  cases dest with
  | none =>
    simp only [M.pure_ok, Prod.mk.injEq] at hcp; obtain ⟨rfl, _⟩ := hcp
    exact .of_leakFree (by simp [stmtLeakFree]) r₁ r₂
  | slot g =>
    simp only [M.pure_ok, Prod.mk.injEq] at hcp; obtain ⟨rfl, _⟩ := hcp
    exact .of_leakFree (by simp [stmtLeakFree]) r₁ r₂
  | pair _ | wide _ _ => simp [M.refuse_ok] at hcp
  | mem a o =>
    obtain ⟨heq, _⟩ := hdest a o rfl
    simp only [M.bind_ok, M.pure_ok, Prod.mk.injEq] at hcp
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hcp
    exact .store_of_reaches (by simp [Flat.Operand.eval, heq]) r₁ r₂

private theorem toDest_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {s : Scalar} {dest : Dest} {make : Nat → Flat.Stmt} {mid after : Alloc}
    {c : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (htd : toDest .w64 (.scalar s) dest make mid = .ok (c, after))
    (hdest : ∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < mid.nextSlot)
    (hmake : ∀ t, (∀ a o, dest = .mem a o → mid.nextSlot ≤ t) → ∀ m₁' m₂',
      Reaches lctx₁.ctx (make t) fst₁ m₁' → Reaches lctx₂.ctx (make t) fst₂ m₂' →
      PairReaches lctx₁ lctx₂ (make t) fst₁ fst₂ m₁' m₂' ∧
        (∀ a o, dest = .mem a o → m₁'.frame.slots a = fst₁.frame.slots a ∧ m₂'.frame.slots a = fst₂.frame.slots a))
    (r₁ : Reaches lctx₁.ctx c fst₁ fst₁') (r₂ : Reaches lctx₂.ctx c fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ c fst₁ fst₂ fst₁' fst₂' := by
  cases dest with
  | none =>
    simp only [toDest, M.pure_ok, Prod.mk.injEq] at htd; obtain ⟨rfl, _⟩ := htd
    exact .of_leakFree (by simp [stmtLeakFree]) r₁ r₂
  | slot g =>
    simp only [toDest, M.pure_ok, Prod.mk.injEq] at htd; obtain ⟨rfl, _⟩ := htd
    exact (hmake g (fun _ _ h => nomatch h) fst₁' fst₂' r₁ r₂).1
  | pair g | wide _ _ =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htd
    obtain ⟨t, mid', ht, cp, _, hcp, rfl, _⟩ := htd
    obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
    obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
    have ⟨pm, _⟩ := hmake t (fun _ _ h => nomatch h) m₁ m₂ r₁a r₂a
    exact PairReaches.seq pm (copy_word_pairReaches hcp (fun _ _ h => nomatch h) r₁b r₂b)
  | mem a o =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htd
    obtain ⟨t, mid', ht, cp, _, hcp, rfl, _⟩ := htd
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
    obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
    have ⟨pm, hm⟩ := hmake mid.nextSlot (fun _ _ _ => Nat.le_refl _) m₁ m₂ r₁a r₂a
    have hdest' : ∀ a' o', Dest.mem a o = .mem a' o' → m₁.frame.slots a' = m₂.frame.slots a' ∧ a' < mid.nextSlot + 1 := by
      intro a' o' hmem; obtain ⟨rfl, rfl⟩ := Dest.mem.inj hmem
      obtain ⟨h1, h2⟩ := hm a o rfl
      obtain ⟨hs, hlt⟩ := hdest a o rfl
      exact ⟨by rw [h1, h2, hs], by omega⟩
    exact PairReaches.seq pm (copy_word_pairReaches hcp hdest' r₁b r₂b)

private theorem reaches_det {ctx₁ ctx₂ : Flat.Ctx 64} (hc : ctx₁ = ctx₂) {s : Flat.Stmt}
    {fst fst₁ fst₂ : Flat.State 64} (r₁ : Reaches ctx₁ s fst fst₁) (r₂ : Reaches ctx₂ s fst fst₂) :
    fst₁ = fst₂ := by
  subst hc
  obtain ⟨f₁, hf₁⟩ := r₁; obtain ⟨f₂, hf₂⟩ := r₂
  have hne : Flat.exec ctx₁ f₁ s fst ≠ .outOfFuel := by rw [hf₁]; simp
  have heq := exec_det rfl hne hf₂ (by simp)
  rw [hf₁] at heq; exact Flat.Outcome.normal.inj heq

private theorem atomOperand_pub_eval {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc after : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ m₁ m₂ : Flat.State 64} {a : Atom} {l : LabelTree}
    {code : Flat.Stmt} {op : Flat.Operand} {ty : Scalar} {x₁ x₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hlab : LabelCheck.atomLabel cells a = .ok l) (hpub : l.isSecret = false)
    (hlow : atomOperand scope a alloc = .ok ((code, op), after))
    (hx₁ : a.evalScalar .w64 st₁.cells ty = some x₁)
    (hx₂ : a.evalScalar .w64 st₂.cells ty = some x₂)
    (r₁ : Reaches lctx₁.ctx code fst₁ m₁) (r₂ : Reaches lctx₂.ctx code fst₂ m₂) :
    x₁ = x₂ ∧ op.eval m₁.frame = op.eval m₂.frame := by
  have heq_ev := ct.rel.atom_eq (width := .w64) hlab hpub
  have heq_sc : a.evalScalar .w64 st₁.cells ty = a.evalScalar .w64 st₂.cells ty := by
    simp only [Atom.evalScalar, heq_ev]
  rw [hx₁, hx₂] at heq_sc; obtain rfl := Option.some.inj heq_sc
  have vx₁ := Atom.evalScalar_eval hx₁
  have vx₂ := Atom.evalScalar_eval hx₂
  have hlow' : atomOperand scope a alloc = .ok ((code, op), after) := hlow
  obtain ⟨f₁, f₁', r₁', _, aw₁⟩ := atomOperand_word ct.inv₁ hlow' vx₁
  obtain ⟨f₂, f₂', r₂', _, aw₂⟩ := atomOperand_word ct.inv₂ hlow' vx₂
  have hm₁ := reaches_det rfl r₁ ⟨f₁, ct.ctx₁.symm ▸ r₁'⟩; subst hm₁
  have hm₂ := reaches_det rfl r₂ ⟨f₂, ct.ctx₂.symm ▸ r₂'⟩; subst hm₂
  exact ⟨rfl, aw₁.trans aw₂.symm⟩

private theorem canonOf_pubAddrs (w : Width) (s : Scalar) (t : Nat) (pub : Nat → Bool)
    (hpub : pub t = false) : stmtPubAddrs pub (canonOf w s t) = true := by
  simp only [canonOf]; split <;> (try split) <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, hpub]

private theorem un_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {op : Core.UnOp} {ty : Scalar} {arg : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.un op ty arg) st₁ fst₁) (b₂ : Before run₂ low chk (.un op ty arg) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (ev₁ : (Exp.un op ty arg).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.un op ty arg).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; rw [lowerExp_un] at hlow; delta Millipede.Lower.lowerUn at hlow
  have hIn : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
    rw [ct.inv₁.scopeWidth]; cases ty <;> decide
  have hOut : ∀ tgt : Scalar, ¬ (low.scope.width.bytes < tgt.bytes low.scope.width) := fun tgt => by
    rw [ct.inv₁.scopeWidth]; cases tgt <;> decide
  dsimp only at hlow; simp only [hIn, ↓reduceIte, M.bind_ok] at hlow
  obtain ⟨⟨c₁, aOp⟩, mid, h₁, rest⟩ := hlow
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hx₁ : arg.evalScalar .w64 st₁.cells ty with
  | none => simp [hx₁] at ev₁
  | some x₁ =>
    cases hx₂ : arg.evalScalar .w64 st₂.cells ty with
    | none => simp [hx₂] at ev₂
    | some x₂ =>
      simp only [hx₁, hx₂, Option.map_eq_some_iff] at ev₁ ev₂
      obtain ⟨v₁, _, rfl⟩ := ev₁; obtain ⟨v₂, _, rfl⟩ := ev₂
      have finish_un : ∀ {resTy : Scalar} {make : Nat → Flat.Stmt} {c₂ : Flat.Stmt},
          toDest low.scope.width (.scalar resTy) low.dest make mid = .ok (c₂, low.after) →
          seqs [.tick 1, c₁, c₂] = low.code →
          (∀ t pub, pub t = false → stmtPubAddrs pub (make t) = true) →
          PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
            (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
        intro resTy make c₂ h₂ hcode hpa
        rw [← hcode] at fin₁ fin₂ ⊢
        cases hf₁ : Flat.exec run₁.flat fuel₁ (seqs [.tick 1, c₁, c₂]) fst₁ with
        | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₁, Finish, Outcome.value] at fin₁
        | normal fst₁' =>
          cases hf₂ : Flat.exec run₂.flat fuel₂ (seqs [.tick 1, c₁, c₂]) fst₂ with
          | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₂, Finish, Outcome.value] at fin₂
          | normal fst₂' =>
            have r₁_all : Reaches lctx₁.ctx (seqs [.tick 1, c₁, c₂]) fst₁ fst₁' :=
              ⟨fuel₁, ct.ctx₁.symm ▸ hf₁⟩
            have r₂_all : Reaches lctx₂.ctx (seqs [.tick 1, c₁, c₂]) fst₂ fst₂' :=
              ⟨fuel₂, ct.ctx₂.symm ▸ hf₂⟩
            obtain ⟨t₁', r₁_tick, r₁_rest⟩ := Reaches.seq_inv r₁_all
            obtain ⟨t₂', r₂_tick, r₂_rest⟩ := Reaches.seq_inv r₂_all
            obtain ⟨m₁', r₁_a, r₁_d⟩ := Reaches.seq_inv r₁_rest
            obtain ⟨m₂', r₂_a, r₂_d⟩ := Reaches.seq_inv r₂_rest
            have pt := PairReaches.of_leakFree (s := .tick 1) (by simp [stmtLeakFree]) r₁_tick r₂_tick
            let t₁ := { fst₁ with cost := fst₁.cost + 1 }
            let t₂ := { fst₂ with cost := fst₂.cost + 1 }
            have ht₁ : t₁' = t₁ := by obtain ⟨f, hf⟩ := r₁_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₁]
            have ht₂ : t₂' = t₂ := by obtain ⟨f, hf⟩ := r₂_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₂]
            subst ht₁ ht₂
            have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
              { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
            obtain ⟨m₁'', m₂'', hpa_op, sf₁, sf₂, _, _⟩ :=
              atomOperand_pairReaches ct_t h₁ (Atom.evalScalar_eval hx₁) (Atom.evalScalar_eval hx₂)
            obtain ⟨paf₁, paf₂, tr_op, pae₁, pae₂, lop₁, lop₂⟩ := hpa_op
            have heqm₁ := reaches_det rfl r₁_a ⟨paf₁, pae₁⟩; subst heqm₁
            have heqm₂ := reaches_det rfl r₂_a ⟨paf₂, pae₂⟩; subst heqm₂
            have hg₁ := grows_atomOperand _ _ _ _ _ h₁
            have hdest_t : DestAgree low.before low.dest t₁ t₂ := hdest
            have hdest_m := DestAgree.of_onlyFresh hdest_t hg₁ sf₁ sf₂
            have h₂' : toDest .w64 (.scalar resTy) low.dest make mid = .ok (c₂, low.after) := by
              rwa [← ct.inv₁.scopeWidth]
            have pd := toDest_pairReaches h₂' hdest_m
              (fun t ht n₁' n₂' rn₁ rn₂ =>
                ⟨PairReaches.of_pubAddrs (fun _ => false) (hpa t (fun _ => false) (by simp))
                    (fun _ h => by simp at h) rn₁ rn₂,
                  fun a o hd =>
                    have hne : a ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hdest_m a o hd).2 (ht a o hd))
                    have hpa' := hpa t (fun k => k == a) (by simpa using hne.symm)
                    ⟨(Reaches.pub_preserved hpa' rn₁).1 a (by simp),
                     (Reaches.pub_preserved hpa' rn₂).1 a (by simp)⟩⟩)
              r₁_d r₂_d
            exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
              (PairReaches.seq pt (PairReaches.seq ⟨paf₁, paf₂, tr_op, pae₁, pae₂, lop₁, lop₂⟩ pd)) fin₁ fin₂
      cases op with
      | not =>
        simp only [hOut, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨c₂, m₂, h₂, hcode, rfl⟩ := rest
        refine finish_un h₂ hcode (fun t pub hpub => ?_)
        cases ty <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, hpub]
      | toU64 | toU8 | toU8W | toUsize =>
        simp only [hOut, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨c₂, m₂, h₂, hcode, rfl⟩ := rest
        refine finish_un h₂ hcode (fun t pub hpub => ?_)
        all_goals (try cases ty <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, hpub])
        all_goals (split <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, hpub])
      | conv tgt =>
        simp only [hOut, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨c₂, m₂, h₂, hcode, rfl⟩ := rest
        refine finish_un h₂ hcode (fun t pub hpub => ?_)
        simp [stmtPubAddrs, hpub]
      | convW tgt =>
        simp only [hOut, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨c₂, m₂, h₂, hcode, rfl⟩ := rest
        refine finish_un h₂ hcode (fun t pub hpub => ?_)
        simp only [convWNarrow]; split <;> (try split) <;>
          simp [stmtPubAddrs, Flat.BinOp.isVarLatency, canonOf_pubAddrs, hpub]

private def pubFrame (agree : Nat → Bool) : Flat.Stmt → Option (Nat → Bool)
  | .skip | .tick _ => some agree
  | .mov dst src =>
    if Operand.readsIn agree src then some (fun k => if k == dst then true else agree k) else none
  | .bin dst _ lhs rhs =>
    if Operand.readsIn agree lhs && Operand.readsIn agree rhs then
      some (fun k => if k == dst then true else agree k)
    else none
  | .store _ base _ src =>
    if Operand.readsIn agree base && Operand.readsIn agree src then some agree else none
  | .seq a b => do let a' ← pubFrame agree a; pubFrame a' b
  | .ite cond t e => do
    if Operand.readsIn agree cond then
      let at_ ← pubFrame agree t
      let ae ← pubFrame agree e
      some (fun k => at_ k && ae k)
    else none
  | _ => none

private theorem PairReaches.of_pubFrame {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {agree agree' : Nat → Bool} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hs : pubFrame agree s = some agree')
    (hagree : ∀ k, agree k = true → fst₁.frame.slots k = fst₂.frame.slots k)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁') (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' ∧
      (∀ k, agree' k = true → fst₁'.frame.slots k = fst₂'.frame.slots k) := by
  induction s generalizing agree agree' fst₁ fst₂ fst₁' fst₂' with
  | skip | tick _ =>
    simp only [pubFrame, Option.some.injEq] at hs; subst hs
    refine ⟨.of_leakFree (by simp [stmtLeakFree]) r₁ r₂, fun k hk => ?_⟩
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁ hf₂; exact hagree k hk
  | mov dst src =>
    simp only [pubFrame] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs; subst hs
    refine ⟨.of_leakFree (by simp [stmtLeakFree]) r₁ r₂, fun k hk => ?_⟩
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁ hf₂
    by_cases hkd : k = dst
    · subst hkd; simp [Flat.Frame.set, Operand.eval_eq_of_readsIn ‹_› hagree]
    · simp only [beq_iff_eq, hkd, ↓reduceIte] at hk; simp [Flat.Frame.set, hkd, hagree k hk]
  | bin dst op lhs rhs =>
    simp only [pubFrame] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs; subst hs
    rename_i hlr; simp only [Bool.and_eq_true] at hlr
    have hl := Operand.eval_eq_of_readsIn hlr.1 hagree
    have hr := Operand.eval_eq_of_readsIn hlr.2 hagree
    refine ⟨.bin_of_reaches (fun _ => ⟨hl, hr⟩) r₁ r₂, fun k hk => ?_⟩
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁ hf₂
    by_cases hkd : k = dst
    · subst hkd; simp [Flat.Frame.set, hl, hr]
    · simp only [beq_iff_eq, hkd, ↓reduceIte] at hk; simp [Flat.Frame.set, hkd, hagree k hk]
  | store w base off src =>
    simp only [pubFrame] at hs
    split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs; subst hs
    rename_i hbs; simp only [Bool.and_eq_true] at hbs
    refine ⟨.store_of_reaches (Operand.eval_eq_of_readsIn hbs.1 hagree) r₁ r₂, fun k hk => ?_⟩
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf₁ hf₂
    split at hf₁ <;> cases hf₁; split at hf₂ <;> cases hf₂
    exact hagree k hk
  | seq a b iha ihb =>
    simp only [pubFrame, Bind.bind, Option.bind] at hs
    cases ha : pubFrame agree a with
    | none => simp [ha] at hs
    | some am =>
      simp only [ha] at hs
      obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
      obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
      obtain ⟨pa, ha'⟩ := iha ha hagree r₁a r₂a
      obtain ⟨pb, hb'⟩ := ihb hs ha' r₁b r₂b
      exact ⟨PairReaches.seq pa pb, hb'⟩
  | ite cond t e iht ihe =>
    simp only [pubFrame] at hs
    split at hs <;> simp only [Bind.bind, Option.bind, reduceCtorEq] at hs
    rename_i hc
    cases ht : pubFrame agree t with
    | none => simp [ht] at hs
    | some at_ =>
      simp only [ht] at hs
      cases he : pubFrame agree e with
      | none => simp [he] at hs
      | some ae =>
        simp only [he, Option.some.injEq] at hs; subst hs
        have hce := Operand.eval_eq_of_readsIn hc hagree
        obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
        obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
        simp only [Flat.exec] at hf₁ hf₂
        by_cases hnz : cond.eval fst₁.frame = 0
        · have hz₂ : cond.eval fst₂.frame = 0 := by rw [← hce]; exact hnz
          simp only [hnz, beq_self_eq_true, ↓reduceIte] at hf₁
          simp only [hz₂, beq_self_eq_true, ↓reduceIte] at hf₂
          obtain ⟨pe, hae⟩ := ihe he hagree ⟨n₁, hf₁⟩ ⟨n₂, hf₂⟩
          obtain ⟨f₁', f₂', tr, e₁, e₂, l₁, l₂⟩ := pe
          refine ⟨⟨f₁' + 1, f₂' + 1, .branch false :: tr,
            by simp [Flat.exec, hnz, e₁], by simp [Flat.exec, hz₂, e₂],
            by simp [Flat.Stmt.leak, hnz, l₁], by simp [Flat.Stmt.leak, hz₂, l₂]⟩,
            fun k hk => hae k (by simp at hk; exact hk.2)⟩
        · have hnz₂ : cond.eval fst₂.frame ≠ 0 := by rw [← hce]; exact hnz
          simp only [hnz, ↓reduceIte] at hf₁
          simp only [hnz₂, ↓reduceIte] at hf₂
          obtain ⟨pt, hat⟩ := iht ht hagree ⟨n₁, hf₁⟩ ⟨n₂, hf₂⟩
          obtain ⟨f₁', f₂', tr, e₁, e₂, l₁, l₂⟩ := pt
          refine ⟨⟨f₁' + 1, f₂' + 1, .branch true :: tr,
            by simp only [Flat.exec, if_neg hnz]; exact e₁,
            by simp only [Flat.exec, if_neg hnz₂]; exact e₂,
            by simp only [Flat.Stmt.leak, if_neg hnz, l₁, Option.map_some],
            by simp only [Flat.Stmt.leak, if_neg hnz₂, l₂, Option.map_some]⟩,
            fun k hk => hat k (by simp at hk; exact hk.1)⟩
  | load _ _ _ _ | frameAddr _ _ | br _ | ret _ | block _ | loop _ | call _ _ _ _ | syscall _ _ =>
    cases hs

private theorem binCode_pubAddrs (w : Width) (op : Core.BinOp) (ty : Scalar) (t : Nat)
    (a b : Flat.Operand) (pub : Nat → Bool) (hpub : pub t = false)
    (hnvl : LabelCheck.isVarLatencyOp op = false) :
    stmtPubAddrs pub (binCode w op ty t a b) = true := by
  by_cases hlt : Scalar.bytes w ty < w.bytes <;>
    simp only [binCode, binOpOf, hlt, ↓reduceIte, Bool.false_eq_true]
  · cases op <;> simp_all [LabelCheck.isVarLatencyOp]
    all_goals (try cases ty.signed) <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, canonOf_pubAddrs, hpub]
  · cases op <;> simp_all [LabelCheck.isVarLatencyOp]
    all_goals (try cases ty.signed) <;> simp [stmtPubAddrs, Flat.BinOp.isVarLatency, canonOf_pubAddrs, hpub]

private theorem binCode_preserves_ne {ctx : Flat.Ctx 64} {w : Width} {op : Core.BinOp} {ty : Scalar}
    {t : Nat} {a b : Flat.Operand} {n n' : Flat.State 64} {k : Nat} (hne : k ≠ t)
    (hr : Reaches ctx (binCode w op ty t a b) n n') : n'.frame.slots k = n.frame.slots k := by
  have h1 : ∀ (fop : Flat.BinOp) (lhs rhs : Flat.Operand) {s s' : Flat.State 64},
      Reaches ctx (.bin t fop lhs rhs) s s' → s'.frame.slots k = s.frame.slots k := by
    intro fop lhs rhs s s' ⟨f, hf⟩
    cases f with | zero => simp [Flat.exec] at hf | succ m =>
    simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Flat.Frame.set, hne]
  have h2 : ∀ {s s' : Flat.State 64}, Reaches ctx (canonOf w ty t) s s' → s'.frame.slots k = s.frame.slots k := by
    intro s s' hs
    simp only [canonOf] at hs
    split at hs
    · split at hs
      · obtain ⟨sm, r1, r2⟩ := Reaches.seq_inv hs; exact (h1 _ _ _ r2).trans (h1 _ _ _ r1)
      · exact h1 _ _ _ hs
    · obtain ⟨f, hf⟩ := hs; cases f <;> simp_all [Flat.exec, Flat.execSimple]
  rcases hbo : binOpOf w op ty with ⟨fop, opt⟩
  simp only [binCode, hbo] at hr
  cases opt with
  | none => exact h1 _ _ _ hr
  | some m =>
    obtain ⟨sm, r1, r2⟩ := Reaches.seq_inv hr
    have hm := h1 _ _ _ r1
    by_cases hs : ty.signed = true
    · rw [if_pos hs] at r2; exact (h2 r2).trans hm
    · rw [if_neg hs] at r2; exact (h1 _ _ _ r2).trans hm

private theorem atomOperand_slot_lt {run : Run .w64} {scope : Scope} {a : Atom} {alloc after : Alloc}
    {c : Flat.Stmt} {n : Nat} (h : atomOperand scope a alloc = .ok ((c, .slot n), after))
    (halloc : Allocated run scope alloc) : n < after.nextSlot := by
  simp only [atomOperand, M.bind_ok] at h
  obtain ⟨⟨_, src, _⟩, mid, hsrc, htail⟩ := h
  have hg := grows_atomSrc scope a alloc _ _ hsrc
  cases src with
  | pair _ | wide _ _ | none =>
    simp [M.refuse_ok] at htail
  | mem _ _ =>
    simp only [M.bind_ok, freshSlot_ok] at htail
    obtain ⟨t, _, ht, load, a2, hcopy, heq⟩ := htail
    simp only [M.pure_ok, Prod.mk.injEq] at heq
    obtain ⟨⟨_, heqn⟩, rfl⟩ := heq
    cases heqn; obtain ⟨rfl, rfl⟩ := ht
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grows_copy _ _ _ _ _ _ _ hcopy).slots
  | word w =>
    simp only [M.pure_ok, Prod.mk.injEq] at htail
    obtain ⟨⟨_, heq⟩, rfl⟩ := htail
    cases a with
    | unit => simp [atomSrc, M.pure_ok] at hsrc
    | lit _ _ =>
      simp only [atomSrc] at hsrc
      split at hsrc <;> simp only [M.pure_ok, Prod.mk.injEq] at hsrc
      · obtain ⟨⟨_, h1, _⟩, _⟩ := hsrc; cases h1
      · obtain ⟨⟨_, h1, _⟩, _⟩ := hsrc; cases h1; cases heq
    | var idx =>
      simp only [atomSrc, varSrc] at hsrc
      cases hv : scope.vars[idx]? with
      | none => simp [hv] at hsrc
      | some v =>
        simp only [hv] at hsrc
        cases hh : v.home with
        | none => simp [hh, M.pure_ok] at hsrc
        | frame _ =>
          simp only [hh, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨_, _, _, ⟨_, h1, _⟩, _⟩ := hsrc; cases h1
        | slot s =>
          simp only [hh, M.pure_ok, Prod.mk.injEq] at hsrc
          obtain ⟨⟨_, h1, _⟩, rfl⟩ := hsrc
          cases hty : v.ty with
          | scalar sc =>
            simp only [hty] at h1
            by_cases hw : Lower.Ty.isWide scope.width (Ty.scalar sc) = true
            · simp [hw] at h1
            · simp only [hw, Bool.false_eq_true, ↓reduceIte, Src.word.injEq] at h1
              subst h1; cases heq
              exact (halloc.slots n (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? (cellsOf_var hv),
                by simp only [varCell, hh, hty, Cell.slots]; cases Lower.Ty.isWide Width.w64 (Ty.scalar sc) <;> simp⟩)).1
          | _ =>
            simp only [hty] at h1; cases h1
            all_goals
              (cases heq
               exact (halloc.slots n (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? (cellsOf_var hv),
                 by simp only [varCell, hh, hty, Cell.slots]; cases Lower.Ty.isWide Width.w64 _ <;> simp⟩)).1)

private theorem bin_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked} {lscope : LabelCheck.Scope}
    {pc : Bool} {ctOut : LabelCheck.Out}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {op : Core.BinOp} {ty : Scalar} {lhs rhs : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.bin op ty lhs rhs) st₁ fst₁)
    (b₂ : Before run₂ low chk (.bin op ty lhs rhs) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (hct : LabelCheck.ctCheck lscope cells pc (.bin op ty lhs rhs) = .ok ctOut)
    (ev₁ : (Exp.bin op ty lhs rhs).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.bin op ty lhs rhs).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp_bin, lowerBin, M.bind_ok] at hlow
  have hSmall : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
    rw [ct.inv₁.scopeWidth]; cases ty <;> decide
  simp only [hSmall, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
  obtain ⟨⟨c₁, aOp⟩, m₁, h₁, ⟨c₂, bOp⟩, m₂, h₂, c₃, m₃, h₃, hcode, rfl⟩ := hlow
  have h₃' : toDest low.scope.width (.scalar (binResult op ty)) low.dest
      (fun t => binCode low.scope.width op ty t aOp bOp) m₂ = .ok (c₃, low.after) := by
    cases op <;> exact h₃
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  obtain ⟨x₁, y₁, hx₁, hy₁, eval₁⟩ := evalScalar_both ev₁
  obtain ⟨x₂, y₂, hx₂, hy₂, eval₂⟩ := evalScalar_both ev₂
  obtain ⟨v₁, _, rfl⟩ := Option.map_eq_some_iff.1 eval₁
  obtain ⟨v₂, _, rfl⟩ := Option.map_eq_some_iff.1 eval₂
  rw [← hcode] at fin₁ fin₂ ⊢; dsimp only at fin₁ fin₂ ⊢
  cases hf₁ : Flat.exec run₁.flat fuel₁ (seqs [.tick 1, c₁, c₂, c₃]) fst₁ with
  | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₁, Finish, Outcome.value] at fin₁
  | normal fst₁' =>
    cases hf₂ : Flat.exec run₂.flat fuel₂ (seqs [.tick 1, c₁, c₂, c₃]) fst₂ with
    | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₂, Finish, Outcome.value] at fin₂
    | normal fst₂' =>
      have r₁_all : Reaches lctx₁.ctx (seqs [.tick 1, c₁, c₂, c₃]) fst₁ fst₁' := ⟨fuel₁, ct.ctx₁.symm ▸ hf₁⟩
      have r₂_all : Reaches lctx₂.ctx (seqs [.tick 1, c₁, c₂, c₃]) fst₂ fst₂' := ⟨fuel₂, ct.ctx₂.symm ▸ hf₂⟩
      obtain ⟨t₁', r₁_tick, r₁_r1⟩ := Reaches.seq_inv r₁_all
      obtain ⟨t₂', r₂_tick, r₂_r1⟩ := Reaches.seq_inv r₂_all
      obtain ⟨m₁a, r₁_a, r₁_r2⟩ := Reaches.seq_inv r₁_r1
      obtain ⟨m₂a, r₂_a, r₂_r2⟩ := Reaches.seq_inv r₂_r1
      obtain ⟨m₁b, r₁_b, r₁_d⟩ := Reaches.seq_inv r₁_r2
      obtain ⟨m₂b, r₂_b, r₂_d⟩ := Reaches.seq_inv r₂_r2
      have pt := PairReaches.of_leakFree (s := .tick 1) (by simp [stmtLeakFree]) r₁_tick r₂_tick
      let t₁ := { fst₁ with cost := fst₁.cost + 1 }
      let t₂ := { fst₂ with cost := fst₂.cost + 1 }
      have ht₁ : t₁' = t₁ := by obtain ⟨f, hf⟩ := r₁_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₁]
      have ht₂ : t₂' = t₂ := by obtain ⟨f, hf⟩ := r₂_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₂]
      subst ht₁ ht₂
      have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
        { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
      obtain ⟨_, _, pa₁, sf₁a, sf₂a, _, _⟩ :=
        atomOperand_pairReaches ct_t h₁ (Atom.evalScalar_eval hx₁) (Atom.evalScalar_eval hx₂)
      obtain ⟨paf₁a, paf₂a, tra, pae₁a, pae₂a, lopa₁, lopa₂⟩ := pa₁
      have ha₁ := reaches_det rfl r₁_a ⟨paf₁a, pae₁a⟩; subst ha₁
      have ha₂ := reaches_det rfl r₂_a ⟨paf₂a, pae₂a⟩; subst ha₂
      have hg₁ := grows_atomOperand _ _ _ _ _ h₁
      have ct_m := CtInv.fresh ct_t sf₁a sf₂a hg₁
      obtain ⟨_, _, pa₂, sf₁b, sf₂b, _, _⟩ :=
        atomOperand_pairReaches ct_m h₂ (Atom.evalScalar_eval hy₁) (Atom.evalScalar_eval hy₂)
      obtain ⟨paf₁b, paf₂b, trb, pae₁b, pae₂b, lopb₁, lopb₂⟩ := pa₂
      have hb₁ := reaches_det rfl r₁_b ⟨paf₁b, pae₁b⟩; subst hb₁
      have hb₂ := reaches_det rfl r₂_b ⟨paf₂b, pae₂b⟩; subst hb₂
      have hg₂ := grows_atomOperand _ _ _ _ _ h₂
      have hdest_t : DestAgree low.before low.dest t₁ t₂ := hdest
      have hdest_m := DestAgree.of_onlyFresh (DestAgree.of_onlyFresh hdest_t hg₁ sf₁a sf₂a) hg₂ sf₁b sf₂b
      have h₃'' : toDest .w64 (.scalar (binResult op ty)) low.dest
          (fun t => binCode low.scope.width op ty t aOp bOp) m₂ = .ok (c₃, low.after) := by
        rwa [← ct.inv₁.scopeWidth]
      have pd : PairReaches lctx₁ lctx₂ c₃ m₁b m₂b fst₁' fst₂' := by
        by_cases hvl : LabelCheck.isVarLatencyOp op = true
        · simp only [LabelCheck.ctCheck, Bind.bind, Except.bind] at hct
          cases hla : LabelCheck.atomLabel cells lhs with
          | error _ => simp [hla] at hct
          | ok la =>
            cases hlb : LabelCheck.atomLabel cells rhs with
            | error _ => simp [hla, hlb] at hct
            | ok lb =>
              simp only [hla, hlb, hvl, Bool.true_and] at hct
              have hpub_a : la.isSecret = false := by
                cases hla_s : la.isSecret <;> simp_all [LabelCheck.refuse]
              have hpub_b : lb.isSecret = false := by
                cases hlb_s : lb.isSecret <;> simp_all [LabelCheck.refuse]
              have ⟨_, heva⟩ := atomOperand_pub_eval ct_t hla hpub_a h₁ hx₁ hx₂ r₁_a r₂_a
              have ⟨_, hevb⟩ := atomOperand_pub_eval ct_m hlb hpub_b h₂ hy₁ hy₂ r₁_b r₂_b
              have heva' : aOp.eval m₁b.frame = aOp.eval m₂b.frame := by
                cases ha_op : aOp with
                | imm _ => simp [ha_op] at heva ⊢
                | slot n =>
                  have hn : n < m₁.nextSlot := atomOperand_slot_lt (ha_op ▸ h₁) ct_t.inv₁.allocated
                  rw [ha_op] at heva
                  simp only [Flat.Operand.eval] at heva ⊢
                  rw [sf₁b.slots n hn, sf₂b.slots n hn]; exact heva
              refine toDest_pairReaches h₃'' hdest_m (fun t ht n₁' n₂' rn₁ rn₂ => ?_) r₁_d r₂_d
              refine ⟨?_, fun a o hd => ?_⟩
              · have hbin_pr : ∀ {s₁ s₂ : Flat.State 64},
                    Reaches lctx₁.ctx (binCode low.scope.width op ty t aOp bOp) m₁b s₁ →
                    Reaches lctx₂.ctx (binCode low.scope.width op ty t aOp bOp) m₂b s₂ →
                    PairReaches lctx₁ lctx₂ (binCode low.scope.width op ty t aOp bOp) m₁b m₂b s₁ s₂ := by
                  intro s₁ s₂ rs₁ rs₂
                  rcases hbo : binOpOf low.scope.width op ty with ⟨fop, opt⟩
                  simp only [binCode, hbo] at rs₁ rs₂ ⊢
                  cases opt with
                  | none => exact .bin_of_reaches (fun _ => ⟨heva', hevb⟩) rs₁ rs₂
                  | some m =>
                    obtain ⟨sm₁, rs₁a, rs₁b⟩ := Reaches.seq_inv rs₁
                    obtain ⟨sm₂, rs₂a, rs₂b⟩ := Reaches.seq_inv rs₂
                    refine PairReaches.seq (.bin_of_reaches (fun _ => ⟨heva', hevb⟩) rs₁a rs₂a) ?_
                    by_cases hs : ty.signed = true
                    · simp only [hs, ↓reduceIte] at rs₁b rs₂b ⊢
                      exact .of_pubAddrs (fun _ => false) (canonOf_pubAddrs _ _ _ _ (by simp))
                        (fun _ h => by simp at h) rs₁b rs₂b
                    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at rs₁b rs₂b ⊢
                      exact .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) rs₁b rs₂b
                exact hbin_pr rn₁ rn₂
              · have hne : a ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hdest_m a o hd).2 (ht a o hd))
                exact ⟨binCode_preserves_ne hne rn₁, binCode_preserves_ne hne rn₂⟩
        · have hnvl : LabelCheck.isVarLatencyOp op = false := Bool.eq_false_iff.mpr hvl
          refine toDest_pairReaches h₃'' hdest_m (fun t ht n₁' n₂' rn₁ rn₂ => ?_) r₁_d r₂_d
          refine ⟨PairReaches.of_pubAddrs (fun _ => false)
              (binCode_pubAddrs low.scope.width op ty t aOp bOp (fun _ => false) (by simp) hnvl)
              (fun _ h => by simp at h) rn₁ rn₂, fun a o hd => ?_⟩
          have hne : a ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hdest_m a o hd).2 (ht a o hd))
          have hpa := binCode_pubAddrs low.scope.width op ty t aOp bOp (fun k => k == a) (by simpa using hne.symm) hnvl
          exact ⟨(Reaches.pub_preserved hpa rn₁).1 a (by simp), (Reaches.pub_preserved hpa rn₂).1 a (by simp)⟩
      exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
        (PairReaches.seq pt (PairReaches.seq ⟨paf₁a, paf₂a, tra, pae₁a, pae₂a, lopa₁, lopa₂⟩
          (PairReaches.seq ⟨paf₁b, paf₂b, trb, pae₁b, pae₂b, lopb₁, lopb₂⟩ pd))) fin₁ fin₂

private theorem zeroBytes_preserves_lt {ctx : Flat.Ctx 64} {alloc after : Alloc}
    {size dst offset : Nat} {code : Flat.Stmt} {fst fst' : Flat.State 64}
    (hlow : zeroBytes 8 size dst offset alloc = .ok (code, after))
    (ready : ZeroReady alloc fst size dst offset) (r : Reaches ctx code fst fst')
    {k : Nat} (hk : k < alloc.nextSlot) : fst'.frame.slots k = fst.frame.slots k := by
  obtain ⟨st', c, _, r', of'⟩ := zeroBytes_reaches (w := 64) (ctx := ctx) hlow ready
  have heq : fst' = { st' with cost := st'.cost + c } := reaches_det rfl r r'
  rw [heq]; exact of'.slots k hk

private theorem eval_of_evalScalar {w : Width} {cells : List Val} {ty : Scalar} {a : Atom} {x : Nat}
    (h : a.evalScalar w cells ty = some x) : ∃ v, a.eval w cells = some v := by
  cases he : a.eval w cells <;> simp [Atom.evalScalar, he] at h; exact ⟨_, rfl⟩

private theorem Operand.readsIn_or {f g : Nat → Bool} {op : Flat.Operand}
    (h : Operand.readsIn f op = true) : Operand.readsIn (fun k => f k || g k) op = true := by
  cases op <;> simp_all [Operand.readsIn]

private theorem bin_noMem_preserves {ctx : Flat.Ctx 64} {dst : Nat} {op : Flat.BinOp}
    {lhs rhs : Flat.Operand} {s s' : Flat.State 64}
    (r : Reaches ctx (.bin dst op lhs rhs) s s') :
    s'.mem = s.mem ∧ ∀ k ≠ dst, s'.frame.slots k = s.frame.slots k := by
  obtain ⟨f, hf⟩ := r; cases f with | zero => simp [Flat.exec] at hf | succ m =>
  simp [Flat.exec, Flat.execSimple] at hf; subst hf; exact ⟨rfl, fun k hk => by simp [Flat.Frame.set, hk]⟩

private theorem checkedCompute_ok {lctx₁ lctx₂ : Flat.LeakCtx 64} {op : CheckedOp}
    {ty : Scalar} {aOp bOp : Flat.Operand} {m₂ m₄ m₅ m₆ : Alloc} {r bad addr : Nat}
    {compute : Flat.Stmt} {fst₁ fst₂ m₁c m₂c : Flat.State 64}
    (hSmall : ¬ (Width.w64.bytes < ty.bytes .w64))
    (hr : freshSlot m₂ = .ok (r, m₄)) (hbad : freshSlot m₄ = .ok (bad, m₅))
    (hcomp : (match op with
      | .add => pure (seqs [.bin r .add aOp bOp,
          if ty.size .w64 - 1 + 1 = 2 ^ Width.w64.bits then .bin bad .ult (.slot r) aOp
          else .bin bad .ult (.imm (ty.size .w64 - 1)) (.slot r)])
      | .sub => pure (seqs [.bin r .sub aOp bOp, .bin bad .ult aOp bOp])
      | .mul =>
        if ty.size .w64 - 1 + 1 = 2 ^ Width.w64.bits then do
          let q ← freshSlot; let nz ← freshSlot
          pure (seqs [.bin r .mul aOp bOp, .bin q .udiv (.slot r) aOp, .bin bad .ne (.slot q) bOp,
            .bin nz .ne aOp (.imm 0), .bin bad .band (.slot bad) (.slot nz)])
        else pure (seqs [.bin r .mul aOp bOp, .bin bad .ult (.imm (ty.size .w64 - 1)) (.slot r)])) m₅ =
      .ok (compute, m₆))
    (haddr_lt : addr < m₂.nextSlot)
    (heva : aOp.eval fst₁.frame = aOp.eval fst₂.frame)
    (hevb : bOp.eval fst₁.frame = bOp.eval fst₂.frame)
    (haddr_eq : fst₁.frame.slots addr = fst₂.frame.slots addr)
    (r₁ : Reaches lctx₁.ctx compute fst₁ m₁c) (r₂ : Reaches lctx₂.ctx compute fst₂ m₂c) :
    PairReaches lctx₁ lctx₂ compute fst₁ fst₂ m₁c m₂c ∧
      m₂.Grows m₆ ∧ r < m₆.nextSlot ∧ bad < m₆.nextSlot ∧
      m₁c.frame.slots r = m₂c.frame.slots r ∧ m₁c.frame.slots bad = m₂c.frame.slots bad ∧
      m₁c.frame.slots addr = fst₁.frame.slots addr ∧ m₂c.frame.slots addr = fst₂.frame.slots addr ∧
      m₁c.mem = fst₁.mem ∧ m₂c.mem = fst₂.mem := by
  have hg₂₄ : m₂.Grows m₄ := grows_freshSlot _ _ _ hr
  have hg₄₅ : m₄.Grows m₅ := grows_freshSlot _ _ _ hbad
  simp only [freshSlot_ok] at hr hbad
  obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hbad
  let agree₀ : Nat → Bool := fun k => decide (aOp = .slot k) || decide (bOp = .slot k) || (k == addr)
  have hagree₀ : ∀ k, agree₀ k = true → fst₁.frame.slots k = fst₂.frame.slots k := by
    intro k hk
    simp only [agree₀, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    rcases hk with (rfl | rfl) | rfl
    · simpa [Flat.Operand.eval] using heva
    · simpa [Flat.Operand.eval] using hevb
    · exact haddr_eq
  have ha_in : Operand.readsIn agree₀ aOp = true := by cases aOp <;> simp [Operand.readsIn, agree₀]
  have hb_in : Operand.readsIn agree₀ bOp = true := by cases bOp <;> simp [Operand.readsIn, agree₀]
  have haddr_ne_r : addr ≠ m₂.nextSlot := by omega
  have haddr_ne_bad : addr ≠ m₂.nextSlot + 1 := by omega
  cases op with
  | add =>
    simp only [M.pure_ok, Prod.mk.injEq] at hcomp
    obtain ⟨rfl, rfl⟩ := hcomp
    by_cases hlim : ty.size .w64 - 1 + 1 = 2 ^ Width.w64.bits
    · simp only [hlim, ↓reduceIte] at r₁ r₂ ⊢
      cases aOp <;> cases bOp <;>
      (have hp := PairReaches.of_pubFrame (agree := agree₀)
        (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; rfl) hagree₀ r₁ r₂
       obtain ⟨s₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
       obtain ⟨s₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
       have m₁a := bin_noMem_preserves r₁a; have m₁b := bin_noMem_preserves r₁b
       have m₂a := bin_noMem_preserves r₂a; have m₂b := bin_noMem_preserves r₂b
       refine ⟨hp.1, hg₂₄.trans hg₄₅, Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         by rw [m₁b.2 addr haddr_ne_bad, m₁a.2 addr haddr_ne_r],
         by rw [m₂b.2 addr haddr_ne_bad, m₂a.2 addr haddr_ne_r],
         m₁b.1.trans m₁a.1, m₂b.1.trans m₂a.1⟩)
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at r₁ r₂ ⊢
      cases aOp <;> cases bOp <;>
      (have hp := PairReaches.of_pubFrame (agree := agree₀)
        (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; rfl) hagree₀ r₁ r₂
       obtain ⟨s₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
       obtain ⟨s₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
       have m₁a := bin_noMem_preserves r₁a; have m₁b := bin_noMem_preserves r₁b
       have m₂a := bin_noMem_preserves r₂a; have m₂b := bin_noMem_preserves r₂b
       refine ⟨hp.1, hg₂₄.trans hg₄₅, Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         by rw [m₁b.2 addr haddr_ne_bad, m₁a.2 addr haddr_ne_r],
         by rw [m₂b.2 addr haddr_ne_bad, m₂a.2 addr haddr_ne_r],
         m₁b.1.trans m₁a.1, m₂b.1.trans m₂a.1⟩)
  | sub =>
    simp only [M.pure_ok, Prod.mk.injEq] at hcomp
    obtain ⟨rfl, rfl⟩ := hcomp
    cases aOp <;> cases bOp <;>
    (have hp := PairReaches.of_pubFrame (agree := agree₀)
      (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; rfl) hagree₀ r₁ r₂
     obtain ⟨s₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
     obtain ⟨s₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
     have m₁a := bin_noMem_preserves r₁a; have m₁b := bin_noMem_preserves r₁b
     have m₂a := bin_noMem_preserves r₂a; have m₂b := bin_noMem_preserves r₂b
     refine ⟨hp.1, hg₂₄.trans hg₄₅, Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
       hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
       hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
       by rw [m₁b.2 addr haddr_ne_bad, m₁a.2 addr haddr_ne_r],
       by rw [m₂b.2 addr haddr_ne_bad, m₂a.2 addr haddr_ne_r],
       m₁b.1.trans m₁a.1, m₂b.1.trans m₂a.1⟩)
  | mul =>
    by_cases hlim : ty.size .w64 - 1 + 1 = 2 ^ Width.w64.bits
    · simp only [hlim, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hcomp
      obtain ⟨q, mq, hq, nz, mnz, hnz, rfl, rfl⟩ := hcomp
      have hg₅₆ : Alloc.Grows _ mnz := (grows_freshSlot _ _ _ hq).trans (grows_freshSlot _ _ _ hnz)
      simp only [freshSlot_ok] at hq hnz
      obtain ⟨rfl, rfl⟩ := hq; obtain ⟨rfl, rfl⟩ := hnz
      cases aOp <;> cases bOp <;>
      (have hp := PairReaches.of_pubFrame (agree := agree₀)
        (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; rfl) hagree₀ r₁ r₂
       obtain ⟨s₁a, r₁a, r₁r1⟩ := Reaches.seq_inv r₁; obtain ⟨s₁b, r₁b, r₁r2⟩ := Reaches.seq_inv r₁r1
       obtain ⟨s₁c, r₁c, r₁r3⟩ := Reaches.seq_inv r₁r2; obtain ⟨s₁d, r₁d, r₁e⟩ := Reaches.seq_inv r₁r3
       obtain ⟨s₂a, r₂a, r₂r1⟩ := Reaches.seq_inv r₂; obtain ⟨s₂b, r₂b, r₂r2⟩ := Reaches.seq_inv r₂r1
       obtain ⟨s₂c, r₂c, r₂r3⟩ := Reaches.seq_inv r₂r2; obtain ⟨s₂d, r₂d, r₂e⟩ := Reaches.seq_inv r₂r3
       have m₁a := bin_noMem_preserves r₁a; have m₁b := bin_noMem_preserves r₁b
       have m₁c := bin_noMem_preserves r₁c; have m₁d := bin_noMem_preserves r₁d; have m₁e := bin_noMem_preserves r₁e
       have m₂a := bin_noMem_preserves r₂a; have m₂b := bin_noMem_preserves r₂b
       have m₂c := bin_noMem_preserves r₂c; have m₂d := bin_noMem_preserves r₂d; have m₂e := bin_noMem_preserves r₂e
       refine ⟨hp.1, (hg₂₄.trans hg₄₅).trans hg₅₆, by simp [Alloc.nextSlot]; try omega, by simp [Alloc.nextSlot]; try omega,
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; try omega),
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; try omega),
         by rw [m₁e.2 addr (by simp; omega), m₁d.2 addr (by simp; omega), m₁c.2 addr haddr_ne_bad, m₁b.2 addr (by simp; omega), m₁a.2 addr haddr_ne_r],
         by rw [m₂e.2 addr (by simp; omega), m₂d.2 addr (by simp; omega), m₂c.2 addr haddr_ne_bad, m₂b.2 addr (by simp; omega), m₂a.2 addr haddr_ne_r],
         m₁e.1.trans (m₁d.1.trans (m₁c.1.trans (m₁b.1.trans m₁a.1))),
         m₂e.1.trans (m₂d.1.trans (m₂c.1.trans (m₂b.1.trans m₂a.1)))⟩)
    · simp only [hlim, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hcomp
      obtain ⟨rfl, rfl⟩ := hcomp
      cases aOp <;> cases bOp <;>
      (have hp := PairReaches.of_pubFrame (agree := agree₀)
        (by simp [pubFrame, seqs, agree₀, Operand.readsIn]; rfl) hagree₀ r₁ r₂
       obtain ⟨s₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
       obtain ⟨s₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
       have m₁a := bin_noMem_preserves r₁a; have m₁b := bin_noMem_preserves r₁b
       have m₂a := bin_noMem_preserves r₂a; have m₂b := bin_noMem_preserves r₂b
       refine ⟨hp.1, hg₂₄.trans hg₄₅, Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         hp.2 _ (by simp [pubFrame, seqs, agree₀, Operand.readsIn]),
         by rw [m₁b.2 addr haddr_ne_bad, m₁a.2 addr haddr_ne_r],
         by rw [m₂b.2 addr haddr_ne_bad, m₂a.2 addr haddr_ne_r],
         m₁b.1.trans m₁a.1, m₂b.1.trans m₂a.1⟩)

private theorem checked_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked} {lscope : LabelCheck.Scope} {pc : Bool}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {op : CheckedOp} {ty : Scalar} {lhs rhs : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.checked op ty lhs rhs) st₁ fst₁)
    (b₂ : Before run₂ low chk (.checked op ty lhs rhs) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (hctOk : ctLowerOk lscope cells pc (.checked op ty lhs rhs) = true)
    (ev₁ : (Exp.checked op ty lhs rhs).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.checked op ty lhs rhs).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp_checked, lowerChecked, M.bind_ok] at hlow
  have hSmall : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
    rw [ct.inv₁.scopeWidth]; cases ty <;> decide
  simp only [hSmall, Bool.false_eq_true, ↓reduceIte, M.bind_ok] at hlow
  obtain ⟨⟨c₁, aOp⟩, m₁, h₁, ⟨c₂, bOp⟩, m₂, h₂, rest⟩ := hlow
  dsimp only at rest
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  obtain ⟨x₁, y₁, hx₁, hy₁, eval₁⟩ := evalScalar_both ev₁
  obtain ⟨x₂, y₂, hx₂, hy₂, eval₂⟩ := evalScalar_both ev₂
  obtain ⟨v₁, _, rfl⟩ := Option.map_eq_some_iff.1 eval₁
  obtain ⟨v₂, _, rfl⟩ := Option.map_eq_some_iff.1 eval₂
  cases hdest_eq : low.dest with
  | none =>
    simp only [hdest_eq, M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨hcode, rfl⟩ := rest; rw [← hcode] at fin₁ fin₂ ⊢
    cases hf₁ : Flat.exec run₁.flat fuel₁ (seqs [.tick 1, c₁, c₂]) fst₁ with
    | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₁, Finish, Outcome.value] at fin₁
    | normal fst₁' =>
      cases hf₂ : Flat.exec run₂.flat fuel₂ (seqs [.tick 1, c₁, c₂]) fst₂ with
      | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₂, Finish, Outcome.value] at fin₂
      | normal fst₂' =>
        have r₁_all : Reaches lctx₁.ctx (seqs [.tick 1, c₁, c₂]) fst₁ fst₁' := ⟨fuel₁, ct.ctx₁.symm ▸ hf₁⟩
        have r₂_all : Reaches lctx₂.ctx (seqs [.tick 1, c₁, c₂]) fst₂ fst₂' := ⟨fuel₂, ct.ctx₂.symm ▸ hf₂⟩
        obtain ⟨t₁', r₁_tick, r₁_r1⟩ := Reaches.seq_inv r₁_all
        obtain ⟨t₂', r₂_tick, r₂_r1⟩ := Reaches.seq_inv r₂_all
        obtain ⟨m₁a, r₁_a, r₁_b⟩ := Reaches.seq_inv r₁_r1
        obtain ⟨m₂a, r₂_a, r₂_b⟩ := Reaches.seq_inv r₂_r1
        have pt := PairReaches.of_leakFree (s := .tick 1) (by simp [stmtLeakFree]) r₁_tick r₂_tick
        let t₁ := { fst₁ with cost := fst₁.cost + 1 }
        let t₂ := { fst₂ with cost := fst₂.cost + 1 }
        have ht₁ : t₁' = t₁ := by obtain ⟨f, hf⟩ := r₁_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₁]
        have ht₂ : t₂' = t₂ := by obtain ⟨f, hf⟩ := r₂_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₂]
        subst ht₁ ht₂
        have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
          { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
        obtain ⟨vl₁, hvl₁⟩ := eval_of_evalScalar hx₁
        obtain ⟨vl₂, hvl₂⟩ := eval_of_evalScalar hx₂
        obtain ⟨m₁a', m₂a', ⟨paf₁a, paf₂a, tra, pae₁a, pae₂a, lopa₁, lopa₂⟩, sf₁a, sf₂a, _⟩ :=
          atomOperand_pairReaches ct_t h₁ hvl₁ hvl₂
        have heq₁a : m₁a = m₁a' := reaches_det rfl r₁_a ⟨paf₁a, pae₁a⟩
        have heq₂a : m₂a = m₂a' := reaches_det rfl r₂_a ⟨paf₂a, pae₂a⟩
        subst heq₁a heq₂a
        have hg₁ := grows_atomOperand _ _ _ _ _ h₁
        have ct_m : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope m₁ st₁.tick st₂.tick m₁a m₂a :=
          CtInv.fresh ct_t sf₁a sf₂a hg₁
        obtain ⟨vr₁, hvr₁⟩ := eval_of_evalScalar hy₁
        obtain ⟨vr₂, hvr₂⟩ := eval_of_evalScalar hy₂
        obtain ⟨m₁b', m₂b', ⟨paf₁b, paf₂b, trb, pae₁b, pae₂b, lopb₁, lopb₂⟩, _⟩ :=
          atomOperand_pairReaches ct_m h₂ hvr₁ hvr₂
        have heq₁b : fst₁' = m₁b' := reaches_det rfl (by simpa [seqs] using r₁_b) ⟨paf₁b, pae₁b⟩
        have heq₂b : fst₂' = m₂b' := reaches_det rfl (by simpa [seqs] using r₂_b) ⟨paf₂b, pae₂b⟩
        subst heq₁b heq₂b
        have pb : PairReaches lctx₁ lctx₂ (seqs [c₂]) m₁a m₂a fst₁' fst₂' :=
          ⟨paf₁b, paf₂b, trb, pae₁b, pae₂b, lopb₁, lopb₂⟩
        exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
          (PairReaches.seq pt (PairReaches.seq ⟨paf₁a, paf₂a, tra, pae₁a, pae₂a, lopa₁, lopa₂⟩ pb)) fin₁ fin₂
  | slot _ | pair _ | wide _ _ => simp [hdest_eq, memDest, M.bind_ok, M.refuse_ok] at rest
  | mem addr off =>
    simp only [hdest_eq, memDest, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, r, m₄, hr, bad, m₅, hbad, rest₂⟩ := rest
    obtain ⟨compute, m₆, hcomp, zero, m₇, hzero, tagW, m₈, htagW, cpy, m₉, hcpy, hcode, hafter⟩ :
        ∃ compute m₆, ((match op with
          | .add => pure (seqs [.bin r .add aOp bOp,
              if Scalar.size low.scope.width ty - 1 + 1 = 2 ^ low.scope.width.bits then .bin bad .ult (.slot r) aOp
              else .bin bad .ult (.imm (Scalar.size low.scope.width ty - 1)) (.slot r)])
          | .sub => pure (seqs [.bin r .sub aOp bOp, .bin bad .ult aOp bOp])
          | .mul =>
            if Scalar.size low.scope.width ty - 1 + 1 = 2 ^ low.scope.width.bits then do
              let q ← freshSlot; let nz ← freshSlot
              pure (seqs [.bin r .mul aOp bOp, .bin q .udiv (.slot r) aOp, .bin bad .ne (.slot q) bOp,
                .bin nz .ne aOp (.imm 0), .bin bad .band (.slot bad) (.slot nz)])
            else pure (seqs [.bin r .mul aOp bOp, .bin bad .ult (.imm (Scalar.size low.scope.width ty - 1)) (.slot r)])) : M Flat.Stmt) m₅ = .ok (compute, m₆) ∧
        ∃ zero m₇, zeroBytes low.scope.width.bytes (Ty.size low.scope.width (.result .unit (.scalar ty))) addr off m₆ = .ok (zero, m₇) ∧
        ∃ tagW m₈, accessOf low.scope.width.bytes m₇ = .ok (tagW, m₈) ∧
        ∃ cpy m₉, copy low.scope.width (.scalar ty) (.word (.slot r)) (.mem addr (off + Layout.payloadOffset low.scope.width (TyList.shapes low.scope.width (.cons (.scalar ty) (.cons .unit .nil))))) m₈ = .ok (cpy, m₉) ∧
        seqs [.tick 1, c₁, c₂, compute, zero, .ite (.slot bad) (.store tagW (.slot addr) off (.imm 1)) (seqs [.store tagW (.slot addr) off (.imm 0), cpy])] = low.code ∧
        m₉ = low.after := by
      cases op with
      | add | sub =>
        simp only [M.bind_ok, M.pure_ok] at rest₂ ⊢
        exact rest₂
      | mul =>
        by_cases hlim : Scalar.size low.scope.width ty - 1 + 1 = 2 ^ low.scope.width.bits
        · simp only [hlim, ↓reduceIte, M.bind_ok, M.pure_ok] at rest₂ ⊢
          obtain ⟨q, m_q, hq, nz, m_nz, hnz, compute, m₆, hcomp, zero, m₇, hzero, tagW, m₈, htagW, cpy, m₉, hcpy, hcode, hafter⟩ := rest₂
          exact ⟨compute, m₆, ⟨q, m_q, hq, nz, m_nz, hnz, hcomp⟩, zero, m₇, hzero, tagW, m₈, htagW, cpy, m₉, hcpy, hcode, hafter⟩
        · simp only [hlim, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok] at rest₂ ⊢
          exact rest₂
    rw [← hcode] at fin₁ fin₂ ⊢
    cases hf₁ : Flat.exec run₁.flat fuel₁ (seqs [.tick 1, c₁, c₂, compute, zero,
        .ite (.slot bad) (.store tagW (.slot addr) off (.imm 1)) (seqs [.store tagW (.slot addr) off (.imm 0), cpy])]) fst₁ with
    | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₁, Finish, Outcome.value] at fin₁
    | normal fst₁' =>
      cases hf₂ : Flat.exec run₂.flat fuel₂ (seqs [.tick 1, c₁, c₂, compute, zero,
          .ite (.slot bad) (.store tagW (.slot addr) off (.imm 1)) (seqs [.store tagW (.slot addr) off (.imm 0), cpy])]) fst₂ with
      | outOfFuel | stuck | branch _ _ | ret _ _ => simp [hf₂, Finish, Outcome.value] at fin₂
      | normal fst₂' =>
        have r₁_all : Reaches lctx₁.ctx _ fst₁ fst₁' := ⟨fuel₁, ct.ctx₁.symm ▸ hf₁⟩
        have r₂_all : Reaches lctx₂.ctx _ fst₂ fst₂' := ⟨fuel₂, ct.ctx₂.symm ▸ hf₂⟩
        obtain ⟨t₁', r₁_tick, r₁_r1⟩ := Reaches.seq_inv r₁_all
        obtain ⟨t₂', r₂_tick, r₂_r1⟩ := Reaches.seq_inv r₂_all
        obtain ⟨m₁a, r₁_a, r₁_r2⟩ := Reaches.seq_inv r₁_r1
        obtain ⟨m₂a, r₂_a, r₂_r2⟩ := Reaches.seq_inv r₂_r1
        obtain ⟨m₁b, r₁_b, r₁_r3⟩ := Reaches.seq_inv r₁_r2
        obtain ⟨m₂b, r₂_b, r₂_r3⟩ := Reaches.seq_inv r₂_r2
        obtain ⟨m₁c, r₁_c, r₁_r4⟩ := Reaches.seq_inv r₁_r3
        obtain ⟨m₂c, r₂_c, r₂_r4⟩ := Reaches.seq_inv r₂_r3
        obtain ⟨m₁d, r₁_d, r₁_e⟩ := Reaches.seq_inv r₁_r4
        obtain ⟨m₂d, r₂_d, r₂_e⟩ := Reaches.seq_inv r₂_r4
        have pt := PairReaches.of_leakFree (s := .tick 1) (by simp [stmtLeakFree]) r₁_tick r₂_tick
        let t₁ := { fst₁ with cost := fst₁.cost + 1 }
        let t₂ := { fst₂ with cost := fst₂.cost + 1 }
        have ht₁ : t₁' = t₁ := by obtain ⟨f, hf⟩ := r₁_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₁]
        have ht₂ : t₂' = t₂ := by obtain ⟨f, hf⟩ := r₂_tick; cases f <;> simp_all [Flat.exec, Flat.execSimple, t₂]
        subst ht₁ ht₂
        have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick t₁ t₂ :=
          { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
        obtain ⟨vl₁, hvl₁⟩ := eval_of_evalScalar hx₁
        obtain ⟨vl₂, hvl₂⟩ := eval_of_evalScalar hx₂
        obtain ⟨m₁a', m₂a', pa, sf₁a, sf₂a, _⟩ := atomOperand_pairReaches ct_t h₁ hvl₁ hvl₂
        have heq₁a : m₁a = m₁a' := reaches_det rfl r₁_a pa.reach₁
        have heq₂a : m₂a = m₂a' := reaches_det rfl r₂_a pa.reach₂
        subst heq₁a heq₂a
        have hg₁ := grows_atomOperand _ _ _ _ _ h₁
        have ct_m : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope m₁ st₁.tick st₂.tick m₁a m₂a :=
          CtInv.fresh ct_t sf₁a sf₂a hg₁
        obtain ⟨vr₁, hvr₁⟩ := eval_of_evalScalar hy₁
        obtain ⟨vr₂, hvr₂⟩ := eval_of_evalScalar hy₂
        obtain ⟨m₁b', m₂b', pb, sf₁b, sf₂b, _⟩ := atomOperand_pairReaches ct_m h₂ hvr₁ hvr₂
        have heq₁b : m₁b = m₁b' := reaches_det rfl r₁_b pb.reach₁
        have heq₂b : m₂b = m₂b' := reaches_det rfl r₂_b pb.reach₂
        subst heq₁b heq₂b
        have hg₂ := grows_atomOperand _ _ _ _ _ h₂
        have hdest_t : DestAgree low.before low.dest t₁ t₂ := hdest
        have hdest_m : DestAgree m₂ low.dest m₁b m₂b :=
          (hdest_t.of_onlyFresh hg₁ sf₁a sf₂a).of_onlyFresh hg₂ sf₁b sf₂b
        simp only [ctLowerOk] at hctOk
        cases hla : LabelCheck.atomLabel cells lhs with
        | error _ => simp [hla] at hctOk
        | ok ll =>
          cases hlb : LabelCheck.atomLabel cells rhs with
          | error _ => simp [hla, hlb] at hctOk
          | ok lr =>
            simp only [hla, hlb, Bool.and_eq_true, Bool.not_eq_true'] at hctOk
            have ⟨_, heva⟩ := atomOperand_pub_eval ct_t hla hctOk.1 h₁ hx₁ hx₂ r₁_a r₂_a
            have ⟨_, hevb⟩ := atomOperand_pub_eval ct_m hlb hctOk.2 h₂ hy₁ hy₂ r₁_b r₂_b
            have heva' : aOp.eval m₁b.frame = aOp.eval m₂b.frame := by
              cases ha_op : aOp with
              | imm _ => simp [ha_op] at heva ⊢
              | slot n =>
                have hn : n < m₁.nextSlot := atomOperand_slot_lt (ha_op ▸ h₁) ct_t.inv₁.allocated
                rw [ha_op] at heva; simp only [Flat.Operand.eval] at heva ⊢
                rw [sf₁b.slots n hn, sf₂b.slots n hn]; exact heva
            have hadr : m₁b.frame.slots addr = m₂b.frame.slots addr ∧ addr < m₂.nextSlot :=
              hdest_m addr off hdest_eq
            have ⟨hcomp_pr, hg₂₆, hr_lt, hbad_lt, hr_eq, hbad_eq, hadr_eq₁, hadr_eq₂, hm₁c, hm₂c⟩ :=
              checkedCompute_ok (ct.inv₁.scopeWidth ▸ hSmall) hr hbad (ct.inv₁.scopeWidth ▸ hcomp) hadr.2 heva' hevb hadr.1 r₁_c r₂_c
            have hadr_eq : m₁c.frame.slots addr = m₂c.frame.slots addr := by rw [hadr_eq₁, hadr_eq₂, hadr.1]
            have tyEq : chk.ty = some (.result .unit (.scalar ty)) := by
              have h := b₁.typed; simp only [Check.typeOf, except_bind_ok] at h
              obtain ⟨_, -, _, -, eq⟩ := h
              split at eq <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
            have ct_m2 : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope m₂ st₁.tick st₂.tick m₁b m₂b :=
              CtInv.fresh ct_m sf₁b sf₂b hg₂
            have hg₁₂ := hg₁.trans hg₂
            have hfits₂ : m₂.dataMax ≤ low.after.dataMax := by
              have h7 : m₆.Grows m₇ := grows_zeroBytes _ _ _ _ _ _ _ hzero
              have h8 : m₇ = m₈ := by
                rw [ct.inv₁.scopeWidth] at htagW
                have hdiv : Width.bytes .w64 = 8 := by decide
                rw [hdiv] at htagW; simp [accessOf, M.pure_ok] at htagW; exact htagW.2
              have h9 : m₈.Grows m₉ := grows_copy _ _ _ _ _ _ _ hcpy
              rw [← hafter]
              exact (hg₂₆.trans (h7.trans (h8 ▸ h9))).size
            have sr₁ : StoreReady run₁ low.scope m₂ st₁.tick m₁b (.result .unit (.scalar ty)) (.mem addr off) := by
              have sr := storeReady_of_onlyFresh
                ({ b₁.dest _ tyEq with } : DestOk run₁ low.scope low.before t₁ (.result .unit (.scalar ty)) low.dest)
                { slots := fun n hn => (sf₁b.slots n (Nat.lt_of_lt_of_le hn hg₁.slots)).trans (sf₁a.slots n hn)
                  dataAddr := (sf₁b.dataAddr).trans (sf₁a.dataAddr)
                  mem := sf₁b.mem.trans sf₁a.mem
                  world := sf₁b.world.trans sf₁a.world
                  cost := by rw [sf₁b.cost, sf₁a.cost] }
                ct_m2.inv₁ hg₁₂ (Nat.le_trans hfits₂ b₁.fits)
              rwa [hdest_eq] at sr
            have sr₂ : StoreReady run₂ low.scope m₂ st₂.tick m₂b (.result .unit (.scalar ty)) (.mem addr off) := by
              have sr := storeReady_of_onlyFresh
                ({ b₂.dest _ tyEq with } : DestOk run₂ low.scope low.before t₂ (.result .unit (.scalar ty)) low.dest)
                { slots := fun n hn => (sf₂b.slots n (Nat.lt_of_lt_of_le hn hg₁.slots)).trans (sf₂a.slots n hn)
                  dataAddr := (sf₂b.dataAddr).trans (sf₂a.dataAddr)
                  mem := sf₂b.mem.trans sf₂a.mem
                  world := sf₂b.world.trans sf₂a.world
                  cost := by rw [sf₂b.cost, sf₂a.cost] }
                ct_m2.inv₂ hg₁₂ (Nat.le_trans hfits₂ b₂.fits)
              rwa [hdest_eq] at sr
            have hroom₁ := fun pos => DestOk.room sr₁ pos
            have hroom₂ := fun pos => DestOk.room sr₂ pos
            have hzr₁ : ZeroReady m₆ m₁c ((Ty.result .unit (.scalar ty)).size .w64) addr off :=
              { bits := Or.inr rfl, below := Nat.lt_of_lt_of_le hadr.2 hg₂₆.slots,
                fits := fun pos => by rw [hadr_eq₁]; exact (hroom₁ pos).1,
                writable := by rcases Nat.eq_zero_or_pos ((Ty.result .unit (.scalar ty)).size .w64) with z | pos
                               · simp [z, Memory.writable]
                               · rw [hm₁c, hadr_eq₁]; exact (hroom₁ pos).2 }
            have hzr₂ : ZeroReady m₆ m₂c ((Ty.result .unit (.scalar ty)).size .w64) addr off :=
              { bits := Or.inr rfl, below := Nat.lt_of_lt_of_le hadr.2 hg₂₆.slots,
                fits := fun pos => by rw [hadr_eq₂]; exact (hroom₂ pos).1,
                writable := by rcases Nat.eq_zero_or_pos ((Ty.result .unit (.scalar ty)).size .w64) with z | pos
                               · simp [z, Memory.writable]
                               · rw [hm₂c, hadr_eq₂]; exact (hroom₂ pos).2 }
            obtain ⟨z₁', z₂', cz₁, cz₂, _, _, pz, oz₁, oz₂⟩ :=
              zeroBytes_pairReaches (ct.inv₁.scopeWidth ▸ hzero) hzr₁ hzr₂ hadr_eq
            have hz_det : PairReaches lctx₁ lctx₂ zero m₁c m₂c m₁d m₂d :=
              (reaches_det rfl r₁_d pz.reach₁) ▸ (reaches_det rfl r₂_d pz.reach₂) ▸ pz
            have hadr_d : m₁d.frame.slots addr = m₂d.frame.slots addr := by
              rw [zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₁ r₁_d (Nat.lt_of_lt_of_le hadr.2 hg₂₆.slots),
                  zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₂ r₂_d (Nat.lt_of_lt_of_le hadr.2 hg₂₆.slots), hadr_eq]
            have hr_d : m₁d.frame.slots r = m₂d.frame.slots r := by
              rw [zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₁ r₁_d hr_lt,
                  zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₂ r₂_d hr_lt, hr_eq]
            have hbad_d : m₁d.frame.slots bad = m₂d.frame.slots bad := by
              rw [zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₁ r₁_d hbad_lt,
                  zeroBytes_preserves_lt (ct.inv₁.scopeWidth ▸ hzero) hzr₂ r₂_d hbad_lt, hbad_eq]
            have hcpy_s : ∃ w, cpy = .store w (.slot addr) (off + Layout.payloadOffset low.scope.width
                (TyList.shapes low.scope.width (.cons (.scalar ty) (.cons .unit .nil)))) (.slot r) := by
              have hsc : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := hSmall
              simp only [copy, hsc, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hcpy
              obtain ⟨_, _, _, w, _, _, hw_cpy, _⟩ := hcpy; exact ⟨w, hw_cpy.symm⟩
            obtain ⟨w_cpy, hw_cpy⟩ := hcpy_s
            let ag₂ : Nat → Bool := fun k => (k == bad) || (k == addr) || (k == r)
            have hag₂ : ∀ k, ag₂ k = true → m₁d.frame.slots k = m₂d.frame.slots k := by
              intro k hk; simp only [ag₂, Bool.or_eq_true, beq_iff_eq] at hk
              rcases hk with (rfl | rfl) | rfl <;> assumption
            have hpe := (PairReaches.of_pubFrame
              (s := .ite (.slot bad) (.store tagW (.slot addr) off (.imm 1)) (seqs [.store tagW (.slot addr) off (.imm 0), cpy]))
              (agree := ag₂) (by simp [pubFrame, seqs, Operand.readsIn, ag₂, hw_cpy]; rfl) hag₂
              (by simpa [seqs] using r₁_e) (by simpa [seqs] using r₂_e)).1
            exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
              (PairReaches.seq pt (PairReaches.seq pa (PairReaches.seq pb
                (PairReaches.seq hcomp_pr (PairReaches.seq hz_det (by simpa [seqs] using hpe)))))) fin₁ fin₂

private theorem ret_sim_w64 (a : Atom) : ExpSim .w64 (.ret a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, ret, after, retOk, lowCode, rfl⟩ := by
    simpa only [lowerExp_ret, M.bind_ok, M.pure_ok, seqs] using before.lowered
  obtain ⟨v, value, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  have inv := before.inv.tick
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk (before.inv.runOk.coreWidth ▸ value)
  obtain rfl := atomSrc_typed (t := low.scope.resultTy) before.agrees
    (by rw [← before.agrees.result]; exact typed_ret before.typed) srcOk
  obtain ⟨vals, fst₂, charged, le, cost, ends, returns, inv₂⟩ :=
    emitReturn_ends (found.returnReady inv before.agrees.resultClass (grows_atomSrc _ _ _ _ _ srcOk).slots) retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach ends)
  have paid := inv₂.withCost (cost := fst₂.cost + charged)
    (by simpa [cost, found.fresh.cost, State.tick] using charge_le before.inv.cost (Nat.le_trans le before.workFits))
  exact ⟨fuel, by rw [← lowCode, ran]; exact ⟨v, rfl, returns, paid⟩⟩

private theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [hx, bind, Except.bind] using h⟩

private theorem iterate_normal_unit {step : Nat → Core.State → Option Core.Outcome} :
    ∀ n i s r, Exp.iterate step n i s = some r → ∀ v, r.signal = .normal v → v = .unit
  | 0, _, s, r, h, v, hv => by simp [Exp.iterate] at h; subst h; cases hv; rfl
  | n + 1, i, s, r, h, v, hv => by
    simp only [Exp.iterate] at h
    cases hs : step i s with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h; cases o with
      | mk sig st =>
        cases sig with
        | normal _ => exact iterate_normal_unit n (i + 1) st r h v hv
        | cont => exact iterate_normal_unit n (i + 1) st r h v hv
        | brk => cases h; cases hv; rfl
        | ret _ => cases h; cases hv

private theorem allPointBelow_of_refFree :
    ∀ (vs : List Val), (∀ v ∈ vs, Borrow.NoAlias.refFree v = true) →
      Borrow.NoAlias.allPointBelow 0 vs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Borrow.NoAlias.allPointBelow, List.all_cons, Bool.and_eq_true]
    exact ⟨h x (by simp), allPointBelow_of_refFree xs (fun u hu => h u (by simp [hu]))⟩

private theorem ex_unbind_ok {x : LabelCheck.Result LabelCheck.Out} {o : LabelCheck.Out}
    (h : LabelCheck.unbind x = .ok o) : x = .ok o := by
  unfold LabelCheck.unbind at h; split at h <;> simp_all [LabelCheck.refuse]

mutual
private theorem expSim_w64 : (e : Exp) → ExpSim .w64 e
  | .atom a => atom_sim .w64 a
  | .bin op ty lhs rhs => bin_sim .w64 op ty lhs rhs
  | .checked op ty lhs rhs => checked_sim .w64 op ty lhs rhs
  | .un op ty arg => un_sim .w64 op ty arg
  | .read p => read_sim .w64 p
  | .borrow exclusive p => borrow_sim .w64 exclusive p
  | .borrow2 p q => borrow2_sim .w64 p q
  | .slice exclusive p lo hi => slice_sim .w64 exclusive p lo hi
  | .len p => len_sim .w64 p
  | .mk ty args => mk_sim .w64 ty args
  | .ctor ty tag payload => ctor_sim .w64 ty tag payload
  | .call callee sig args => call_sim .w64 callee sig args
  | .letIn _ bound body => letIn_sim .w64 (expSim_w64 bound) (expSim_w64 body)
  | .assign p rhs => assign_sim .w64 p rhs (expSim_w64 rhs)
  | .seq first second => seq_sim .w64 (expSim_w64 first) (expSim_w64 second)
  | .ite _ t e => ite_sim .w64 (expSim_w64 t) (expSim_w64 e)
  | .matchEnum _ arms => matchEnum_sim .w64 (armsSim_w64 arms)
  | .switch _ _ arms dflt => switch_sim .w64 (armsSim_w64 arms) (expSim_w64 dflt)
  | .loop _ _ _ _ body => loop_sim .w64 (expSim_w64 body)
  | .brk => brk_sim .w64
  | .cont => cont_sim .w64
  | .ret a => ret_sim_w64 a

private theorem armsSim_w64 : (arms : ExpList) → ArmsSim .w64 arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim_w64 arm, armsSim_w64 rest⟩
end

private theorem CtRunCtx.lock {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {e e₀ : Exp}
    (ct : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₀)
    {retTree : LabelTree} {cells : List LabelCheck.Cell} {out : LabelCheck.Out}
    {st₁ st₂ : Core.State} {r₁ r₂ : Core.Outcome}
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok out)
    (hrel : LabelSound.Rel lctx₁.labels cells st₁ st₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂, TypeSound.Typed run₂.core x)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀)
    (ev₁ : e.eval run₁.core st₁ = some r₁) (ev₂ : e.eval run₂.core st₂ = some r₂) :
    LabelSound.Lock ⟨lctx₁.labels, retTree⟩ cells out r₁ r₂ :=
  LabelSound.lock ct.envOk ct.ext ct.agree (CtSound.ctCheck_implies_check ⟨lctx₁.labels, retTree⟩ cells false e out hchk)
    hrel (by rw [← ct.env₁]; exact htyp₁) (by rw [← ct.env₂]; exact htyp₂)
    (fun sym sig hs => ct.calls sym sig (hsub sym sig hs))
    (by rw [← ct.env₁]; exact ev₁) (by rw [← ct.env₂]; exact ev₂)

private theorem exec_with_cost {ctx : Flat.Ctx 64} :
    ∀ (fuel : Nat) (s : Flat.Stmt) (st : Flat.State 64) (d : Nat),
      Flat.exec ctx fuel s { st with cost := st.cost + d } =
        match Flat.exec ctx fuel s st with
        | .normal st' => .normal { st' with cost := st'.cost + d }
        | .ret vs st' => .ret vs { st' with cost := st'.cost + d }
        | .branch k st' => .branch k { st' with cost := st'.cost + d }
        | .stuck => .stuck
        | .outOfFuel => .outOfFuel
  | 0, _, _, _ => rfl
  | fuel + 1, s, st, d => by
    cases s with
    | skip | mov _ _ | frameAddr _ _ | bin _ _ _ _ | ret _ | br _ =>
      simp [Flat.exec, Flat.execSimple]
    | tick _ =>
      simp [Flat.exec, Flat.execSimple]; omega
    | load _ _ _ _ =>
      dsimp only [Flat.exec, Flat.execSimple]
      cases loadWord .. <;> simp
    | store _ _ _ _ =>
      dsimp only [Flat.exec, Flat.execSimple]
      cases storeWord .. <;> simp
    | call sym args dsts cCall =>
      dsimp only [Flat.exec, Flat.execSimple]
      cases ctx.env sym st.world (args.map (·.eval st.frame)) st.mem <;> simp [Flat.finishCall]
      split <;> simp [Flat.finishCall]
    | syscall args dst =>
      dsimp only [Flat.exec, Flat.execSimple]
      cases ctx.syscalls.perform ctx.oracle st.world st.mem (args.map (·.eval st.frame)) <;> simp [Flat.finishCall]
      split <;> simp [Flat.finishCall]
    | seq a b =>
      simp only [Flat.exec, exec_with_cost fuel a st d]
      cases Flat.exec ctx fuel a st <;> simp [exec_with_cost]
    | ite cond t e =>
      dsimp only [Flat.exec]
      split <;> exact exec_with_cost fuel _ st d
    | block body =>
      simp only [Flat.exec, exec_with_cost fuel body st d]
      cases Flat.exec ctx fuel body st <;> simp
      rename_i k _; cases k <;> simp
    | loop body =>
      simp only [Flat.exec, exec_with_cost fuel body st d]
      cases Flat.exec ctx fuel body st <;> simp [exec_with_cost]
      rename_i k _; cases k <;> simp [exec_with_cost]

private theorem leak_with_cost {lctx : Flat.LeakCtx 64} :
    ∀ (fuel : Nat) (s : Flat.Stmt) (st : Flat.State 64) (d : Nat),
      Flat.Stmt.leak lctx fuel s { st with cost := st.cost + d } = Flat.Stmt.leak lctx fuel s st
  | 0, _, _, _ => rfl
  | fuel + 1, s, st, d => by
    cases s with
    | skip | mov _ _ | frameAddr _ _ | bin _ _ _ _ | load _ _ _ _ | store _ _ _ _ | ret _ | br _ | tick _
    | call _ _ _ _ | syscall _ _ =>
      simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]
    | seq a b =>
      simp only [Flat.Stmt.leak]
      rw [leak_with_cost fuel a st d, exec_with_cost (ctx := lctx.ctx) fuel a st d]
      cases Flat.exec lctx.ctx fuel a st <;> cases Flat.Stmt.leak lctx fuel a st <;> simp [leak_with_cost]
    | ite cond t e =>
      dsimp only [Flat.Stmt.leak]
      split <;> simp [leak_with_cost]
    | block body =>
      simp only [Flat.Stmt.leak]
      rw [leak_with_cost fuel body st d]
    | loop body =>
      simp only [Flat.Stmt.leak]
      rw [leak_with_cost fuel body st d, exec_with_cost (ctx := lctx.ctx) fuel body st d]
      cases Flat.exec lctx.ctx fuel body st with
      | branch k st' => cases k <;> cases Flat.Stmt.leak lctx fuel body st <;> simp [leak_with_cost]
      | _ => cases Flat.Stmt.leak lctx fuel body st <;> simp [leak_with_cost]

private theorem PairReaches.charge {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ dst₁ dst₂ : Flat.State 64} (d₁ d₂ : Nat)
    (h : PairReaches lctx₁ lctx₂ s fst₁ fst₂ dst₁ dst₂) :
    PairReaches lctx₁ lctx₂ s { fst₁ with cost := fst₁.cost + d₁ }
      { fst₂ with cost := fst₂.cost + d₂ } { dst₁ with cost := dst₁.cost + d₁ }
      { dst₂ with cost := dst₂.cost + d₂ } := by
  obtain ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h
  refine ⟨f₁, f₂, tr, ?_, ?_, ?_, ?_⟩
  · rw [exec_with_cost f₁ s fst₁ d₁, e₁]
  · rw [exec_with_cost f₂ s fst₂ d₂, e₂]
  · rw [leak_with_cost f₁ s fst₁ d₁, l₁]
  · rw [leak_with_cost f₂ s fst₂ d₂, l₂]

private theorem OnlyFresh.to_mem_eq {a : Alloc} {fst₀ fst : Flat.State 64} {m : Memory}
    (h : OnlyFresh a { fst₀ with mem := m } fst) :
    OnlyFresh a fst₀ { fst with mem := fst₀.mem } :=
  ⟨h.slots, h.dataAddr, rfl, h.world, h.cost⟩

private theorem atomSrc_mem_slots_eq {scope : Scope} {a : Atom} {alloc after : Alloc}
    {code : Flat.Stmt} {a' o' : Nat} {ty : Ty} {w : Nat} {ctx₁ ctx₂ : Flat.Ctx w}
    {fst₁ fst₂ m₁ m₂ : Flat.State w}
    (hlow : atomSrc scope a alloc = .ok ((code, .mem a' o', ty), after))
    (hdata : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (r₁ : Reaches ctx₁ code fst₁ m₁) (r₂ : Reaches ctx₂ code fst₂ m₂) :
    m₁.frame.slots a' = m₂.frame.slots a' := by
  cases a with
  | lit s_ty _ =>
    simp only [atomSrc] at hlow
    split at hlow <;> simp only [M.pure_ok, Prod.mk.injEq] at hlow <;> cases hlow.1.2.1
  | unit => simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at hlow; cases hlow.1.2.1
  | var idx =>
    simp only [atomSrc, varSrc] at hlow
    cases hvar : scope.vars[idx]? with
    | none => simp [hvar, M.refuse_ok] at hlow
    | some v =>
      simp only [hvar] at hlow
      cases hv : v.home with
      | none => simp only [hv, M.pure_ok, Prod.mk.injEq] at hlow; cases hlow.1.2.1
      | slot _ =>
        simp only [hv] at hlow
        by_cases hw : Lower.Ty.isWide scope.width v.ty = true
        · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨_, ht, _⟩, _⟩ := hlow
          cases hty' : v.ty <;> simp only [hty'] at ht <;> cases ht
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨_, ht, _⟩, _⟩ := hlow
          cases hty' : v.ty <;> simp only [hty'] at ht <;> cases ht
      | frame off =>
        simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨t, _, _, h1, _⟩ := hlow
        obtain ⟨hc, ht, _⟩ := h1
        cases ht; rw [← hc] at r₁ r₂
        obtain ⟨f₁, hf₁⟩ := r₁; obtain ⟨f₂, hf₂⟩ := r₂
        rcases f₁ with _ | f₁ <;> rcases f₂ with _ | f₂ <;>
          simp [Flat.exec, Flat.execSimple] at hf₁ hf₂
        have h1 : m₁.frame.slots a' = BitVec.ofNat w (fst₁.frame.dataAddr + off) := by
          rw [← hf₁]; simp [Frame.set_slots]
        have h2 : m₂.frame.slots a' = BitVec.ofNat w (fst₂.frame.dataAddr + off) := by
          rw [← hf₂]; simp [Frame.set_slots]
        rw [h1, h2, hdata]

private theorem m_map_ok {α β : Type} {f : α → β} {x : M α} {a a' : Alloc} {b : β}
    (h : (f <$> x) a = .ok (b, a')) : ∃ y, x a = .ok (y, a') ∧ f y = b := by
  cases hx : x a with
  | error e => simp [Functor.map, StateT.map, bind, Except.bind, hx] at h
  | ok p =>
    rcases p with ⟨y, a''⟩
    simp only [Functor.map, StateT.map, bind, Except.bind, pure, Except.pure, hx, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact ⟨y, by simp [hx, h.2], h.1⟩

private def ctPartWrite (scope : Scope) (a o : Nat) : (Ty × Nat) × Atom → M Flat.Stmt :=
  fun x => do
  let r ← atomSrc scope x.snd
  r.fst.seq <$> copy scope.width x.1.fst r.2.fst (.mem a (o + x.1.snd))

private theorem partWrite_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {a₀ mid after : Alloc}
    {st₁ st₂ : Core.State} {fst₀₁ fst₀₂ fst₁ fst₂ : Flat.State 64}
    {ty pty : Ty} {a o poff : Nat} {arg : Atom} {code : Flat.Stmt} {v₁ v₂ : Val}
    {L₁ L₂ : List UInt8}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₀₁ fst₀₂)
    (rdy₁ : StoreReady run₁ scope a₀ st₁ fst₀₁ ty (.mem a o))
    (rdy₂ : StoreReady run₂ scope a₀ st₂ fst₀₂ ty (.mem a o))
    (hg : a₀.Grows mid) (hfits₁ : after.dataMax ≤ run₁.dataBytes) (hfits₂ : after.dataMax ≤ run₂.dataBytes)
    (of₁ : OnlyFresh a₀ { fst₀₁ with mem := fst₀₁.mem.writeBytes ((fst₀₁.frame.slots a).toNat + o) L₁ } fst₁)
    (of₂ : OnlyFresh a₀ { fst₀₂ with mem := fst₀₂.mem.writeBytes ((fst₀₂.frame.slots a).toNat + o) L₂ } fst₂)
    (hlen₁ : L₁.length = ty.size .w64) (hlen₂ : L₂.length = ty.size .w64)
    (ha_eq : fst₀₁.frame.slots a = fst₀₂.frame.slots a) (ha_lt : a < a₀.nextSlot)
    (chkCtx : Check.Ctx) (hag : Agrees scope chkCtx)
    (htyp : Check.atomTy chkCtx arg = .ok pty)
    (hin : poff + pty.size .w64 ≤ ty.size .w64) (hnoref : Lower.Ty.holdsRef pty = false)
    (hv₁ : arg.eval .w64 st₁.cells = some v₁) (hv₂ : arg.eval .w64 st₂.cells = some v₂)
    (hlow : ctPartWrite scope a o ((pty, poff), arg) mid = .ok (code, after)) :
    ∃ fst₁' fst₂' c₁ c₂ L₁' L₂',
      mid.work + c₁ ≤ after.work ∧ mid.work + c₂ ≤ after.work ∧
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ { fst₁' with cost := fst₁'.cost + c₁ }
        { fst₂' with cost := fst₂'.cost + c₂ } ∧
      OnlyFresh a₀ { fst₀₁ with mem := fst₀₁.mem.writeBytes ((fst₀₁.frame.slots a).toNat + o) L₁' } fst₁' ∧
      OnlyFresh a₀ { fst₀₂ with mem := fst₀₂.mem.writeBytes ((fst₀₂.frame.slots a).toNat + o) L₂' } fst₂' ∧
      L₁'.length = ty.size .w64 ∧ L₂'.length = ty.size .w64 := by
  simp only [ctPartWrite, M.bind_ok] at hlow
  obtain ⟨⟨c, src, aty⟩, m₁, hsrc, hrest⟩ := hlow
  obtain ⟨cp, hcopy, hceq⟩ := m_map_ok hrest
  subst hceq
  have hty_eq := atomSrc_typed hag htyp hsrc; subst aty
  have hg₁ := grows_atomSrc scope arg mid _ _ hsrc
  have hg₂ := grows_copy scope.width pty src (.mem a (o + poff)) m₁ cp after hcopy
  have ct_v := CtInv.fresh ct (OnlyFresh.to_mem_eq of₁) (OnlyFresh.to_mem_eq of₂) hg
  obtain ⟨v₁', v₂', _, af₁, af₂⟩ := atomSrc_pairReaches ct_v hsrc hv₁ hv₂
  have hmem₁ : { { fst₁ with mem := fst₀₁.mem } with mem := fst₁.mem } = fst₁ := by cases fst₁; rfl
  have hmem₂ : { { fst₂ with mem := fst₀₂.mem } with mem := fst₂.mem } = fst₂ := by cases fst₂; rfl
  have pr_src : PairReaches lctx₁ lctx₂ c fst₁ fst₂
      { v₁' with mem := fst₁.mem } { v₂' with mem := fst₂.mem } :=
    .of_leakFree (atomSrc_leakFree hsrc)
      (hmem₁ ▸ atomSrc_memFree (mem := fst₁.mem) hsrc (ct.ctx₁ ▸ af₁.reach))
      (hmem₂ ▸ atomSrc_memFree (mem := fst₂.mem) hsrc (ct.ctx₂ ▸ af₂.reach))
  have mk_cp : ∀ {run : Run .w64} {fst₀ fst v' : Flat.State 64} {st : Core.State} {v : Val} {L : List UInt8},
      StoreReady run scope a₀ st fst₀ ty (.mem a o) →
      OnlyFresh a₀ { fst₀ with mem := fst₀.mem.writeBytes ((fst₀.frame.slots a).toNat + o) L } fst →
      L.length = ty.size .w64 → AtomFound run scope mid m₁ c { fst with mem := fst₀.mem } v' pty v src →
      CopyReady (width := .w64) (homeIn run scope) a₀ m₁ { v' with mem := fst.mem } pty v src (.mem a (o + poff)) := by
    intro run fst₀ fst v' st v L rdy of hlen af
    have hslots : ∀ n, n < a₀.nextSlot → v'.frame.slots n = fst₀.frame.slots n := fun n lt =>
      (af.fresh.slots n (Nat.lt_of_lt_of_le lt hg.slots)).trans (of.slots n lt)
    have hroom := fun pos => DestOk.room rdy (ty := ty) pos
    have hapart : ∀ t o', src = .mem t o' → 0 < pty.size .w64 →
        (v'.frame.slots t).toNat + o' + pty.size .w64 ≤ (fst₀.frame.slots a).toNat + o ∨
        (fst₀.frame.slots a).toNat + o + ty.size .w64 ≤ (v'.frame.slots t).toNat + o' := by
      intro t o' hs pos
      obtain ⟨j, c', base, cell, hcty, place, at_⟩ := af.memCell t o' hs
      have hat := at_ pos
      have hpos_c : 0 < c'.ty.size .w64 := by rw [hcty]; exact pos
      have hty_pos : 0 < ty.size .w64 := by omega
      erw [hat]
      rw [← hcty]
      exact StoreReady.apart (width := .w64) rdy hty_pos cell place hpos_c
    have hholds : SrcAt (width := .w64) (homeIn run scope) { v' with mem := fst.mem } pty v src := by
      cases src with
      | mem t o' =>
        obtain ⟨bs, enc, fits, readable, read⟩ := af.holds
        refine ⟨bs, enc, fits, by rw [of.mem, readable_writeBytes, ← af.fresh.mem]; exact readable, ?_⟩
        rcases Nat.eq_zero_or_pos bs.length with z | pos
        · rw [List.eq_nil_of_length_eq_zero z]; simp [Memory.readBytes]
        have blen := Ty.encodeIn_length .w64 _ pty v bs enc
        have := hapart t o' rfl (by omega)
        dsimp only
        rw [of.mem]
        dsimp only
        have hdisj : (v'.frame.slots t).toNat + o' + bs.length ≤ (fst₀.frame.slots a).toNat + o ∨
            (fst₀.frame.slots a).toNat + o + L.length ≤ (v'.frame.slots t).toNat + o' := by
          rw [blen, hlen]; exact this
        erw [readBytes_writeBytes_apart fst₀.mem L hdisj, ← af.fresh.mem, read]
      | _ => exact af.holds
    refine ⟨(hg.trans hg₁).slots, hholds, af.below, fun n hn => by
      simp only [destReads, List.mem_singleton] at hn; subst hn
      exact Nat.lt_of_lt_of_le ha_lt (hg.trans hg₁).slots,
      by cases pty <;> simp [destFits] at *; simp [Lower.Ty.holdsRef] at hnoref,
      fun b' p' hd pos => by
        cases hd
        obtain ⟨fits, writable⟩ := hroom (by omega)
        dsimp only
        erw [hslots a ha_lt]
        exact ⟨by omega, by
          show fst.mem.writable _ _ = true
          rw [of.mem, writable_writeBytes]
          rw [← Nat.add_assoc]
          exact writable_within writable hin⟩,
      by simp, fun t o' b' p' hs hd => by
        cases hd; rcases Nat.eq_zero_or_pos (pty.size .w64) with z | pos
        · omega
        have := hapart t o' hs pos
        have ha_eq' : (v'.frame.slots a).toNat = (fst₀.frame.slots a).toNat :=
          congrArg BitVec.toNat (hslots a ha_lt)
        erw [ha_eq']
        let vt := (v'.frame.slots t).toNat; let fa := (fst₀.frame.slots a).toNat
        change vt + o' + pty.size .w64 ≤ fa + o ∨ fa + o + ty.size .w64 ≤ vt + o' at this
        change vt + o' + pty.size .w64 ≤ fa + (o + poff) ∨
          fa + (o + poff) + pty.size .w64 ≤ vt + o' ∨ vt + o' = fa + (o + poff)
        omega⟩
  have cr₁ := mk_cp rdy₁ of₁ hlen₁ af₁
  have cr₂ := mk_cp rdy₂ of₂ hlen₂ af₂
  have hcopy' : copy .w64 pty src (.mem a (o + poff)) m₁ = .ok (cp, after) := by
    rwa [← ct.inv₁.scopeWidth]
  have hsrc_mem : ∀ a' o', src = .mem a' o' → v₁'.frame.slots a' = v₂'.frame.slots a' := fun a' o' hs => by
    subst hs
    have hda : ({ fst₁ with mem := fst₀₁.mem } : Flat.State 64).frame.dataAddr =
        ({ fst₂ with mem := fst₀₂.mem } : Flat.State 64).frame.dataAddr := by
      simp [of₁.dataAddr, of₂.dataAddr, ct.dataAddrEq]
    exact atomSrc_mem_slots_eq hsrc hda (ct.ctx₁ ▸ af₁.reach) (ct.ctx₂ ▸ af₂.reach)
  have hdest_mem : ∀ b' p', Dest.mem a (o + poff) = .mem b' p' → v₁'.frame.slots b' = v₂'.frame.slots b' := by
    intro b' p' hd; cases hd
    rw [af₁.fresh.slots a (Nat.lt_of_lt_of_le ha_lt hg.slots),
        af₂.fresh.slots a (Nat.lt_of_lt_of_le ha_lt hg.slots), of₁.slots a ha_lt, of₂.slots a ha_lt, ha_eq]
  obtain ⟨fst₁', fst₂', c₁, c₂, hc₁, hc₂, pr_cp, st₁', st₂'⟩ :=
    copy_pairReaches cr₁ cr₂ hcopy' hsrc_mem hdest_mem
  have mk_of : ∀ {run : Run .w64} {fst₀ fst v' fst' : Flat.State 64} {st : Core.State}
      {v : Val} {L : List UInt8},
      StoreReady run scope a₀ st fst₀ ty (.mem a o) →
      OnlyFresh a₀ { fst₀ with mem := fst₀.mem.writeBytes ((fst₀.frame.slots a).toNat + o) L } fst →
      L.length = ty.size .w64 →
      AtomFound run scope mid m₁ c { fst with mem := fst₀.mem } v' pty v src →
      Stored (width := .w64) (homeIn run scope) a₀ pty v { v' with mem := fst.mem } fst' (.mem a (o + poff)) →
      ∃ L', L'.length = ty.size .w64 ∧
        OnlyFresh a₀ { fst₀ with mem := fst₀.mem.writeBytes ((fst₀.frame.slots a).toNat + o) L' } fst' := by
    intro run fst₀ fst v' fst' st v L rdy of hlen af stored
    obtain ⟨bs, henc, sf⟩ := stored
    have hblen := Ty.encodeIn_length .w64 _ pty v bs henc
    refine ⟨L.take poff ++ bs ++ L.drop (poff + bs.length), by simp [hlen, hblen]; omega, ?_⟩
    have hslots : ∀ n, n < a₀.nextSlot → fst'.frame.slots n = fst₀.frame.slots n := fun n lt =>
      (sf.slots n lt).trans ((af.fresh.slots n (Nat.lt_of_lt_of_le lt hg.slots)).trans (of.slots n lt))
    refine ⟨hslots, sf.dataAddr.trans (af.fresh.dataAddr.trans of.dataAddr), ?_,
      sf.world.trans (af.fresh.world.trans of.world), sf.cost.trans (af.fresh.cost.trans of.cost)⟩
    rw [sf.mem]; show fst.mem.writeBytes _ bs = _
    rcases Nat.eq_zero_or_pos (pty.size .w64) with pz | ppos
    · have hbsnil : bs = [] := List.eq_nil_of_length_eq_zero (hblen.trans pz)
      rw [hbsnil, writeBytes_nil]; simp [of.mem, List.take_append_drop]
    · obtain ⟨fits, _⟩ := DestOk.room rdy (ty := ty) (by omega)
      have hbe := rdy.inv.runOk.blockEnd
      have ha_v : (v'.frame.slots a).toNat = (fst₀.frame.slots a).toNat := by
        erw [af.fresh.slots a (Nat.lt_of_lt_of_le ha_lt hg.slots), of.slots a ha_lt]
      dsimp only
      have hnoWrap : (v'.frame.slots a).toNat + (o + poff) < 2 ^ 64 := by
        have hfits : (fst₀.frame.slots a).toNat + o + ty.size .w64 ≤ 2 ^ 64 := fits
        rw [← ha_v] at hfits; omega
      erw [effectiveAddr_ofNat hnoWrap rfl, ha_v]
      rw [show (fst₀.frame.slots a).toNat + (o + poff) = ((fst₀.frame.slots a).toNat + o) + poff by omega]
      erw [of.mem]
      exact writeBytes_inside fst₀.mem ((fst₀.frame.slots a).toNat + o) poff L bs (by omega)
  obtain ⟨L₁', hlen₁', of₁'⟩ := mk_of rdy₁ of₁ hlen₁ af₁ st₁'
  obtain ⟨L₂', hlen₂', of₂'⟩ := mk_of rdy₂ of₂ hlen₂ af₂ st₂'
  exact ⟨fst₁', fst₂', c₁, c₂, L₁', L₂', by have := hg₁.work; exact Nat.le_trans (by omega) hc₁,
    by have := hg₁.work; exact Nat.le_trans (by omega) hc₂,
    PairReaches.seq pr_src pr_cp, of₁', of₂', hlen₁', hlen₂'⟩

private theorem grows_partWrites (scope : Scope) (a o : Nat) :
    ∀ (ps : List ((Ty × Nat) × Atom)) (a₀ : Alloc) (ws : List Flat.Stmt) (a₁ : Alloc),
      ps.mapM (ctPartWrite scope a o) a₀ = .ok (ws, a₁) → a₀.Grows a₁
  | [], _, _, _, h => by
    simp only [List.mapM_nil, M.pure_ok] at h; obtain ⟨_, rfl⟩ := h; exact Alloc.Grows.refl _
  | _ :: ps, _, _, _, h => by
    simp only [List.mapM_cons, M.bind_ok, M.pure_ok] at h
    obtain ⟨_, m, hp, _, _, hps, _, rfl⟩ := h
    simp only [ctPartWrite, M.bind_ok] at hp
    obtain ⟨⟨_, _, _⟩, _, hs, hrest⟩ := hp
    obtain ⟨_, hc, _⟩ := m_map_ok hrest
    exact ((grows_atomSrc _ _ _ _ _ hs).trans (grows_copy _ _ _ _ _ _ _ hc)).trans (grows_partWrites scope a o ps m _ _ hps)

private theorem partWrites_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {a₀ : Alloc}
    {st₁ st₂ : Core.State} {fst₀₁ fst₀₂ : Flat.State 64} {ty : Ty} {a o : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₀₁ fst₀₂)
    (rdy₁ : StoreReady run₁ scope a₀ st₁ fst₀₁ ty (.mem a o))
    (rdy₂ : StoreReady run₂ scope a₀ st₂ fst₀₂ ty (.mem a o))
    (ha_eq : fst₀₁.frame.slots a = fst₀₂.frame.slots a) (ha_lt : a < a₀.nextSlot)
    (chkCtx : Check.Ctx) (hag : Agrees scope chkCtx) :
    ∀ (items : List ((Ty × Nat) × Atom)) (vs₁ vs₂ : List Val) {fst₁ fst₂ : Flat.State 64}
      {mid after : Alloc} {codes : List Flat.Stmt} {L₁ L₂ : List UInt8},
      (∀ p ∈ items, Check.atomTy chkCtx p.2 = .ok p.1.1 ∧
        p.1.2 + p.1.1.size .w64 ≤ ty.size .w64 ∧ Lower.Ty.holdsRef p.1.1 = false) →
      (items.map (·.2)).mapM (Atom.eval .w64 st₁.cells) = some vs₁ →
      (items.map (·.2)).mapM (Atom.eval .w64 st₂.cells) = some vs₂ →
      a₀.Grows mid → after.dataMax ≤ run₁.dataBytes → after.dataMax ≤ run₂.dataBytes →
      OnlyFresh a₀ { fst₀₁ with mem := fst₀₁.mem.writeBytes ((fst₀₁.frame.slots a).toNat + o) L₁ } fst₁ →
      OnlyFresh a₀ { fst₀₂ with mem := fst₀₂.mem.writeBytes ((fst₀₂.frame.slots a).toNat + o) L₂ } fst₂ →
      L₁.length = ty.size .w64 → L₂.length = ty.size .w64 →
      items.mapM (ctPartWrite scope a o) mid = .ok (codes, after) →
      ∃ (fst₁' fst₂' : Flat.State 64) (c₁ c₂ : Nat),
        mid.work + c₁ ≤ after.work ∧ mid.work + c₂ ≤ after.work ∧
        PairReaches lctx₁ lctx₂ (seqs codes) fst₁ fst₂
          { fst₁' with cost := fst₁'.cost + c₁ } { fst₂' with cost := fst₂'.cost + c₂ }
  | [], vs₁, vs₂, fst₁, fst₂, mid, after, codes, L₁, L₂, _, _, _, _, _, _, _, _, _, _, hlow => by
    simp only [List.mapM_nil, M.pure_ok, Prod.mk.injEq] at hlow
    obtain ⟨rfl, rfl⟩ := hlow
    exact ⟨fst₁, fst₂, 0, 0, Nat.le_refl _, Nat.le_refl _, PairReaches.skip fst₁ fst₂⟩
  | ((pty, poff), arg) :: items, vs₁, vs₂, fst₁, fst₂, mid, after, codes, L₁, L₂,
      hoks, hvs₁, hvs₂, hg, hf₁, hf₂, of₁, of₂, hlen₁, hlen₂, hlow => by
    cases hv₁ : Atom.eval .w64 st₁.cells arg with
    | none => simp [hv₁] at hvs₁
    | some v₁ =>
    cases hvs₁' : (items.map (·.2)).mapM (Atom.eval .w64 st₁.cells) with
    | none => simp [hv₁, hvs₁'] at hvs₁
    | some vs₁' =>
    have hvs₁_eq : vs₁ = v₁ :: vs₁' := by
      simpa [List.map_cons, List.mapM_cons, hv₁, hvs₁', bind, Option.bind_some, pure] using hvs₁.symm
    subst hvs₁_eq
    cases hv₂ : Atom.eval .w64 st₂.cells arg with
    | none => simp [hv₂] at hvs₂
    | some v₂ =>
    cases hvs₂' : (items.map (·.2)).mapM (Atom.eval .w64 st₂.cells) with
    | none => simp [hv₂, hvs₂'] at hvs₂
    | some vs₂' =>
    have hvs₂_eq : vs₂ = v₂ :: vs₂' := by
      simpa [List.map_cons, List.mapM_cons, hv₂, hvs₂', bind, Option.bind_some, pure] using hvs₂.symm
    subst hvs₂_eq
    simp only [List.mapM_cons, M.bind_ok, M.pure_ok] at hlow
    obtain ⟨hd, m₁, hhd, tl, a₂, htl, hpair⟩ := hlow
    obtain ⟨hcode_eq, ha₂⟩ := hpair
    subst hcode_eq
    obtain ⟨htyp, hin, hnoref⟩ := hoks _ (List.mem_cons_self ..)
    have hg_step : mid.Grows m₁ := by
      simp only [ctPartWrite, M.bind_ok] at hhd
      obtain ⟨⟨_, _, _⟩, m0, hsrc, hrest⟩ := hhd
      obtain ⟨hc, hcopy, _⟩ := m_map_ok hrest
      exact (grows_atomSrc _ _ _ _ _ hsrc).trans (grows_copy _ _ _ _ _ _ _ hcopy)
    have hg_tail : m₁.Grows a₂ := grows_partWrites scope a o items m₁ tl a₂ htl
    obtain ⟨m₁', m₂', c₁, c₂, L₁', L₂', hc₁, hc₂, pr_hd, of₁', of₂', hlen₁', hlen₂'⟩ :=
      partWrite_pairReaches ct rdy₁ rdy₂ hg (Nat.le_trans (ha₂ ▸ hg_tail).size hf₁) (Nat.le_trans (ha₂ ▸ hg_tail).size hf₂)
        of₁ of₂ hlen₁ hlen₂ ha_eq ha_lt chkCtx hag htyp hin hnoref hv₁ hv₂ (by simpa [ctPartWrite] using hhd)
    obtain ⟨fst₁', fst₂', d₁, d₂, hd₁, hd₂, pr_tl⟩ :=
      partWrites_pairReaches ct rdy₁ rdy₂ ha_eq ha_lt chkCtx hag items vs₁' vs₂'
        (fun p hp => hoks p (List.mem_cons_of_mem _ hp)) hvs₁' hvs₂' (hg.trans hg_step)
        hf₁ hf₂ of₁' of₂' hlen₁' hlen₂' (ha₂ ▸ htl)
    refine ⟨fst₁', fst₂', c₁ + d₁, c₂ + d₂, by omega, by omega, ?_⟩
    have pr_hd' : PairReaches lctx₁ lctx₂ hd fst₁ fst₂
        { m₁' with cost := m₁'.cost + c₁ } { m₂' with cost := m₂'.cost + c₂ } := pr_hd
    have pr_tl' := PairReaches.charge c₁ c₂ pr_tl
    have pr_seq := PairReaches.seqs_cons pr_hd' pr_tl'
    rw [show fst₁'.cost + d₁ + c₁ = fst₁'.cost + (c₁ + d₁) by omega,
        show fst₂'.cost + d₂ + c₂ = fst₂'.cost + (c₂ + d₂) by omega] at pr_seq
    exact pr_seq

private theorem mk_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {ty : Ty} {args : List Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.mk ty args) st₁ fst₁) (b₂ : Before run₂ low chk (.mk ty args) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (ev₁ : (Exp.mk ty args).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.mk ty args).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hlow := b₁.lowered; simp only [lowerExp_mk, lowerMk] at hlow
  cases hdm : low.dest with
  | mem a o =>
    obtain ⟨chkTy, noRef, tys, checked, shape⟩ := typed_mk b₁.typed
    obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
    obtain ⟨vs₁, hvs₁, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₁
    obtain ⟨vs₂, hvs₂, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₂
    rw [ct.inv₁.runOk.coreWidth] at hvs₁; rw [ct.inv₂.runOk.coreWidth] at hvs₂
    have vsLen : vs₁.length = args.length := by
      clear hlow hvs₂
      let rec len_aux (xs : List Atom) (vs : List Val) (h : xs.mapM (Atom.eval .w64 st₁.cells) = some vs) :
          vs.length = xs.length := by
        cases xs with
        | nil => simp at h; subst h; rfl
        | cons _ xs =>
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h
          obtain ⟨_, _, _, htl, rfl⟩ := h; simp [len_aux xs _ htl]
      exact len_aux args vs₁ hvs₁
    have rd₁ : DestOk run₁ low.scope low.before fst₁ ty (.mem a o) := hdm ▸ b₁.dest _ chkTy
    have rd₂ : DestOk run₂ low.scope low.before fst₂ ty (.mem a o) := hdm ▸ b₂.dest _ chkTy
    have mk_rdy : ∀ {run : Run .w64} {st : Core.State} {fst : Flat.State 64},
        Inv run low.scope low.before st fst →
        DestOk run low.scope low.before fst ty (.mem a o) →
        low.before.dataMax ≤ run.dataBytes →
        StoreReady run low.scope low.before st.tick { fst with cost := fst.cost + 1 } ty (.mem a o) :=
      fun inv rd hf => { inv := inv.tick, dest := rd.reframe (fun _ _ => rfl), fits := hf }
    have zeroRdy : ∀ {run : Run .w64} {st : Core.State} {fst : Flat.State 64},
        StoreReady run low.scope low.before st.tick fst ty (.mem a o) →
        ZeroReady low.before fst (ty.size .w64) a o := fun rdy =>
      { bits := Width.w64.valid
        below := rdy.dest.reads a (by simp [destReads])
        fits := fun pos => (DestOk.room rdy (ty := ty) pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (ty.size .w64) with z | pos
          · simp [z, Memory.writable]
          · exact (DestOk.room rdy (ty := ty) pos).2 }
    have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
      { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
    have ha_lt : a < low.before.nextSlot := (rd₁.below a (List.mem_singleton.mpr rfl)).1
    have finish_mk : ∀ (parts : List (Ty × Nat)) (zero : Flat.Stmt) (writes : List Flat.Stmt) (a₃ : Alloc),
        parts.length = args.length →
        (∀ p ∈ parts.zip args, Check.atomTy chk.ctx p.2 = .ok p.1.1 ∧
          p.1.2 + p.1.1.size .w64 ≤ ty.size .w64 ∧ Lower.Ty.holdsRef p.1.1 = false) →
        zeroBytes 8 (ty.size .w64) a o low.before = .ok (zero, a₃) →
        (parts.zip args).mapM (ctPartWrite low.scope a o) a₃ = .ok (writes, low.after) →
        low.code = seqs ([.tick 1, zero] ++ writes) →
        PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
          (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
      intro parts zero writes a₃ hplen hoks hzero hwrites hcode
      have hg_z := grows_zeroBytes 8 (ty.size .w64) a o low.before zero a₃ hzero
      have hg_ws : a₃.Grows low.after := grows_partWrites low.scope a o (parts.zip args) a₃ writes low.after hwrites
      have rdy₁ := mk_rdy ct.inv₁ rd₁ (Nat.le_trans (hg_z.trans hg_ws).size b₁.fits)
      have rdy₂ := mk_rdy ct.inv₂ rd₂ (Nat.le_trans (hg_z.trans hg_ws).size b₂.fits)
      obtain ⟨z₁, z₂, cz₁, cz₂, _, _, pr_z, of₁, of₂⟩ :=
        zeroBytes_pairReaches hzero (zeroRdy rdy₁) (zeroRdy rdy₂) (hdest a o hdm).1
      have hvs₁' : ((parts.zip args).map (·.2)).mapM (Atom.eval .w64 st₁.cells) = some vs₁ := by
        change ((parts.zip args).map Prod.snd).mapM (Atom.eval .w64 st₁.cells) = some vs₁
        rw [List.map_snd_zip (Nat.le_of_eq hplen.symm)]; exact hvs₁
      have hvs₂' : ((parts.zip args).map (·.2)).mapM (Atom.eval .w64 st₂.cells) = some vs₂ := by
        change ((parts.zip args).map Prod.snd).mapM (Atom.eval .w64 st₂.cells) = some vs₂
        rw [List.map_snd_zip (Nat.le_of_eq hplen.symm)]; exact hvs₂
      obtain ⟨m₁, m₂, cw₁, cw₂, _, _, pr_w⟩ :=
        partWrites_pairReaches ct_t rdy₁ rdy₂ (hdest a o hdm).1 ha_lt chk.ctx b₁.agrees (parts.zip args) vs₁ vs₂
          hoks hvs₁' hvs₂' hg_z b₁.fits b₂.fits of₁ of₂ (Layout.zeros_length _) (Layout.zeros_length _) hwrites
      rw [hcode] at fin₁ fin₂ ⊢
      exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
        (PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
          (PairReaches.seqs_cons pr_z (PairReaches.charge cz₁ cz₂ pr_w))) fin₁ fin₂
    let rec fieldOffsets_len : ∀ (fs : TyList) (off : Nat), (Layout.fieldOffsets (fs.shapes .w64) off).length = fs.toList.length
      | .nil, _ => rfl
      | .cons _ ts, _ => by simp [TyList.shapes, Layout.fieldOffsets, TyList.toList, fieldOffsets_len ts]
    let rec fieldsEnd_ge (fs : TyList) (off : Nat) : off ≤ Layout.fieldsEnd (fs.shapes .w64) off := by
      cases fs with
      | nil => exact Nat.le_refl _
      | cons t ts =>
        have h1 : off ≤ Layout.roundUp off (t.shape .w64).align :=
          Layout.roundUp_ge _ _ (Ty.align_pos .w64 t)
        exact Nat.le_trans (Nat.le_trans h1 (Nat.le_add_right _ _)) (fieldsEnd_ge ts _)
    let rec fields_inside (fs : TyList) (off : Nat) :
        ∀ p ∈ fs.toList.zip (Layout.fieldOffsets (fs.shapes .w64) off),
          p.2 + p.1.size .w64 ≤ Layout.fieldsEnd (fs.shapes .w64) off := by
      cases fs with
      | nil => simp [TyList.toList]
      | cons t ts =>
        intro p hp
        simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, Layout.fieldsEnd, List.zip_cons_cons, List.mem_cons] at hp ⊢
        rcases hp with rfl | hp
        · exact fieldsEnd_ge ts _
        · exact fields_inside ts _ p hp
    rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
    · simp only [hdm, memDest, M.pure_ok, M.bind_ok] at hlow
      obtain ⟨_, _, ⟨rfl, rfl⟩, parts, _, ⟨rfl, rfl⟩, rest⟩ := hlow
      split at rest; · simp [M.bind_ok] at rest
      obtain ⟨zero, a₃, hzero, writes, a₄, hwrites, hcode, hafter⟩ := by
        simpa only [M.bind_ok, M.pure_ok] using rest
      subst hafter; rw [ct.inv₁.scopeWidth] at hzero
      have hplen : (fields.toList.zip (TyList.fieldOffsets low.scope.width fields)).length = args.length := by
        simp [TyList.fieldOffsets, fieldOffsets_len, ct.inv₁.scopeWidth, tysLen]
      have hmap : (fun x : (Ty × Nat) × Atom => do
          let r ← atomSrc low.scope x.2
          Flat.Stmt.seq r.1 <$> copy low.scope.width x.1.1 r.2.1 (.mem a (o + x.1.2))) =
          ctPartWrite low.scope a o := by
        funext ⟨⟨_, _⟩, _⟩; rfl
      refine finish_mk _ zero writes a₃ hplen (fun p hp => ?_) hzero
        (by rw [← hmap]; exact hwrites)
        (by simpa [seqs] using hcode.symm)
      have hp₁ := (List.of_mem_zip hp).1
      simp only [TyList.fieldOffsets, ct.inv₁.scopeWidth] at hp₁
      have ht := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
      rw [← List.zip_map_left, List.map_fst_zip (by simp [TyList.fieldOffsets, fieldOffsets_len, ct.inv₁.scopeWidth])] at ht
      exact ⟨tysOk _ ht,
        Nat.le_trans (fields_inside fields 0 p.1 hp₁) (Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)),
        Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _ (List.of_mem_zip hp₁).1⟩
    · simp only [hdm, memDest, M.pure_ok, M.bind_ok] at hlow
      obtain ⟨_, _, ⟨rfl, rfl⟩, parts, _, ⟨rfl, rfl⟩, rest⟩ := hlow
      split at rest; · simp [M.bind_ok] at rest
      obtain ⟨zero, a₃, hzero, writes, a₄, hwrites, hcode, hafter⟩ := by
        simpa only [M.bind_ok, M.pure_ok] using rest
      subst hafter; rw [ct.inv₁.scopeWidth] at hzero
      have hplen : ((List.range n).map (fun i => (elem, i * elem.size low.scope.width))).length = args.length := by
        simpa using tysLen
      have hmap : (fun x : (Ty × Nat) × Atom => do
          let r ← atomSrc low.scope x.2
          Flat.Stmt.seq r.1 <$> copy low.scope.width x.1.1 r.2.1 (.mem a (o + x.1.2))) =
          ctPartWrite low.scope a o := by
        funext ⟨⟨_, _⟩, _⟩; rfl
      refine finish_mk _ zero writes a₃ hplen (fun p hp => ?_) hzero
        (by rw [← hmap]; exact hwrites)
        (by simpa [seqs] using hcode.symm)
      have hp₁ := (List.of_mem_zip hp).1
      obtain ⟨i, hi, hpeq⟩ := List.mem_map.1 hp₁
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpeq
      rw [← h1, ← h2]
      have ht := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
      rw [← List.zip_map_left] at ht
      simp only [Prod.map, id_eq, List.map_map, Function.comp_def, List.map_const', List.length_range] at ht
      exact ⟨by rw [← h1] at ht; exact tysOk _ ht, by
        have hlt := List.mem_range.1 hi
        have := Nat.mul_le_mul_right (elem.size .w64) (show i + 1 ≤ n by omega)
        simp only [Ty.size, Ty.shape, Nat.add_mul, Nat.one_mul, ct.inv₁.scopeWidth] at this ⊢
        omega, by simpa [Lower.Ty.holdsRef] using noRef⟩
  | none =>
    obtain ⟨vs₁, -, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₁
    obtain ⟨vs₂, -, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₂
    simp only [hdm, M.pure_ok] at hlow
    obtain ⟨hcode, _⟩ := hlow
    rw [← hcode] at fin₁ fin₂ ⊢
    exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm (tick_pairReaches 1 fst₁ fst₂) fin₁ fin₂
  | slot _ | pair _ | wide _ _ =>
    simp [hdm, memDest, refuse, Bind.bind, StateT.bind, Except.bind] at hlow
    obtain ⟨_, _, ⟨⟩, _⟩ := hlow

private theorem ctor_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {ty : Ty} {tag : Nat} {payload : Atom}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.ctor ty tag payload) st₁ fst₁)
    (b₂ : Before run₂ low chk (.ctor ty tag payload) st₂ fst₂)
    (hdest : DestAgree low.before low.dest fst₁ fst₂)
    (ev₁ : (Exp.ctor ty tag payload).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.ctor ty tag payload).eval run₂.core st₂ = some out₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨chkTy, noRef, payloads, name, pty, rfl, hpty, typed⟩ := typed_ctor b₁.typed
  have hlow := b₁.lowered; simp only [lowerExp_ctor, lowerCtor] at hlow
  cases hdm : low.dest with
  | mem a o =>
    simp only [Exp.eval, Option.map_eq_some_iff] at ev₁ ev₂
    obtain ⟨v₁, hv₁, rfl⟩ := ev₁; obtain ⟨v₂, hv₂, rfl⟩ := ev₂
    rw [ct.inv₁.runOk.coreWidth] at hv₁; rw [ct.inv₂.runOk.coreWidth] at hv₂
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ := by
      simpa only [hdm, memDest, M.pure_ok, M.bind_ok] using hlow
    simp only [hpty, M.pure_ok, M.bind_ok] at rest
    split at rest; · simp [M.bind_ok] at rest
    next tagFits =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, zero, a₃, hzero, tagW, a₄, htag, ⟨c, src, aty⟩, a₅, hsrc, write, a₆, hcopy, hcode, hafter⟩ :=
      by simpa only [M.bind_ok, M.pure_ok] using rest
    subst hafter
    rw [ct.inv₁.scopeWidth] at hzero htag tagFits
    have rd₁ : DestOk run₁ low.scope low.before fst₁ (.enum payloads name) (.mem a o) := hdm ▸ b₁.dest _ chkTy
    have rd₂ : DestOk run₂ low.scope low.before fst₂ (.enum payloads name) (.mem a o) := hdm ▸ b₂.dest _ chkTy
    have hg_z := grows_zeroBytes 8 ((Ty.enum payloads name).size .w64) a o low.before zero a₃ hzero
    obtain ⟨tagBytes, rfl⟩ := accessOf_ok htag
    have tagBytes' : tagW.bytes = 8 := by
      rw [show Width.w64.bytes = 8 from rfl] at tagBytes
      cases tagW <;> simp [Flat.Width.bytes] at tagBytes ⊢
    have hg_rest : a₄.Grows low.after := by
      have hg_s := grows_atomSrc _ _ _ _ _ hsrc
      have hg_c := grows_copy _ _ _ _ _ _ _ hcopy
      exact hg_s.trans hg_c
    have rdy₁ : StoreReady run₁ low.scope low.before st₁.tick { fst₁ with cost := fst₁.cost + 1 }
        (.enum payloads name) (.mem a o) :=
      { inv := ct.inv₁.tick, dest := rd₁.reframe (fun _ _ => rfl),
        fits := Nat.le_trans (hg_z.trans hg_rest).size b₁.fits }
    have rdy₂ : StoreReady run₂ low.scope low.before st₂.tick { fst₂ with cost := fst₂.cost + 1 }
        (.enum payloads name) (.mem a o) :=
      { inv := ct.inv₂.tick, dest := rd₂.reframe (fun _ _ => rfl),
        fits := Nat.le_trans (hg_z.trans hg_rest).size b₂.fits }
    have zeroRdy : ∀ {run : Run .w64} {st : Core.State} {fst : Flat.State 64},
        StoreReady run low.scope low.before st.tick fst (.enum payloads name) (.mem a o) →
        ZeroReady low.before fst ((Ty.enum payloads name).size .w64) a o := fun rdy =>
      { bits := Width.w64.valid
        below := rdy.dest.reads a (by simp [destReads])
        fits := fun pos => (DestOk.room rdy (ty := .enum payloads name) pos).1
        writable := by
          rcases Nat.eq_zero_or_pos ((Ty.enum payloads name).size .w64) with z | pos
          · simp [z, Memory.writable]
          · exact (DestOk.room rdy (ty := .enum payloads name) pos).2 }
    obtain ⟨z₁, z₂, cz₁, cz₂, _, _, pr_z, of₁, of₂⟩ :=
      zeroBytes_pairReaches hzero (zeroRdy rdy₁) (zeroRdy rdy₂) (hdest a o hdm).1
    have payAfter : 8 ≤ Layout.payloadOffset .w64 (payloads.shapes .w64) :=
      Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
    let rec maxSize_ge (ps : TyList) (k : Nat) (pt : Ty) (h : ps.get? k = some pt) :
        pt.size .w64 ≤ Layout.maxSize (ps.shapes .w64) := by
      cases ps with
      | nil => simp [TyList.get?] at h
      | cons hd tl =>
        cases k with
        | zero => simp [TyList.get?, TyList.shapes, Layout.maxSize, Ty.size] at h ⊢; subst h; omega
        | succ k =>
          simp only [TyList.get?, TyList.shapes, Layout.maxSize] at h ⊢
          exact Nat.le_trans (maxSize_ge tl k pt h) (Nat.le_max_right _ _)
    have payInside : Layout.payloadOffset .w64 (payloads.shapes .w64) + pty.size .w64 ≤
        (Ty.enum payloads name).size .w64 := by
      have hms := maxSize_ge payloads tag pty hpty
      have hru := Layout.roundUp_ge (Layout.payloadOffset .w64 (payloads.shapes .w64) + Layout.maxSize (payloads.shapes .w64))
        (max 8 (Layout.maxAlign (payloads.shapes .w64))) (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
      have hb : Width.w64.bytes = 8 := rfl
      simp only [Ty.size, Ty.shape, Layout.enumShape, hb] at hms hru ⊢; omega
    have ha_lt : a < low.before.nextSlot := (rd₁.below a (List.mem_singleton.mpr rfl)).1
    have hz_slot₁ := of₁.slots a ha_lt; have hz_slot₂ := of₂.slots a ha_lt
    have tagFits' : tag < 2 ^ 64 := Nat.lt_of_not_le tagFits
    have htag_le : 8 ≤ (Ty.enum payloads name).size .w64 := by omega
    have mk_tag : ∀ {run : Run .w64} {ctx : Flat.Ctx 64} {st : Core.State} {fst z : Flat.State 64} {cz : Nat},
        StoreReady run low.scope low.before st.tick fst (.enum payloads name) (.mem a o) →
        OnlyFresh low.before { fst with mem := (fst.mem.writeBytes ((fst.frame.slots a).toNat + o)
          (Layout.zeros ((Ty.enum payloads name).size .w64))) } z →
        ∃ z' L', L'.length = (Ty.enum payloads name).size .w64 ∧
          Reaches ctx (.store tagW (.slot a) o (.imm tag)) { z with cost := z.cost + cz }
            { z' with cost := z'.cost + cz } ∧
          OnlyFresh low.before { fst with mem := (fst.mem.writeBytes ((fst.frame.slots a).toNat + o) L') } z' := by
      intro run ctx st fst z cz rdy of
      obtain ⟨fits, writable⟩ := DestOk.room rdy (ty := .enum payloads name) (by omega)
      have ha_z : z.frame.slots a = fst.frame.slots a := of.slots a ha_lt
      have hnw := rdy.dest.noWrap a o rfl (by omega)
      have heff : effectiveAddr (z.frame.slots a) o = (fst.frame.slots a).toNat + o := by
        rw [ha_z]; exact effectiveAddr_ofNat hnw rfl
      have hwr : z.mem.writable ((fst.frame.slots a).toNat + o) tagW.bytes = true := by
        erw [of.mem, writable_writeBytes, tagBytes']
        exact Nat.add_zero _ ▸ writable_within (len := 8) writable htag_le
      let b := Memory.natBytes tag tagW.bytes
      refine ⟨{ z with mem := z.mem.writeNat ((fst.frame.slots a).toNat + o) tagW.bytes tag },
        b ++ (Layout.zeros ((Ty.enum payloads name).size .w64)).drop tagW.bytes,
        by simp [b, Memory.natBytes_length, Layout.zeros]; omega,
        ?_, ?_⟩
      · have hst := Reaches.store (ctx := ctx) (st := { z with cost := z.cost + cz }) (width := tagW)
          (base := .slot a) (offset := o) (src := .imm tag) heff hwr
        simpa [Flat.Operand.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tagFits'] using hst
      · refine ⟨of.slots, of.dataAddr, ?_, of.world, of.cost⟩
        simp only [Memory.writeNat, of.mem, b]
        simpa [List.take_zero] using writeBytes_inside fst.mem ((fst.frame.slots a).toNat + o) 0
          (Layout.zeros ((Ty.enum payloads name).size .w64)) (Memory.natBytes tag tagW.bytes)
          (by simp [Layout.zeros, Memory.natBytes_length]; omega)
    obtain ⟨t₁', L₁', hlen₁', rt₁, oft₁⟩ := mk_tag (ctx := lctx₁.ctx) (cz := cz₁) rdy₁ of₁
    obtain ⟨t₂', L₂', hlen₂', rt₂, oft₂⟩ := mk_tag (ctx := lctx₂.ctx) (cz := cz₂) rdy₂ of₂
    have pr_tag : PairReaches lctx₁ lctx₂ (.store tagW (.slot a) o (.imm tag))
        { z₁ with cost := z₁.cost + cz₁ } { z₂ with cost := z₂.cost + cz₂ }
        { t₁' with cost := t₁'.cost + cz₁ } { t₂' with cost := t₂'.cost + cz₂ } :=
      PairReaches.store_of_reaches (by simp [Flat.Operand.eval, hz_slot₁, hz_slot₂, (hdest a o hdm).1]) rt₁ rt₂
    have ct_t : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
      { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }
    have hpw_low : ctPartWrite low.scope a o
        ((pty, Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)), payload) a₄ =
        .ok (.seq c write, low.after) := by
      dsimp only [ctPartWrite, Bind.bind, StateT.bind, Except.bind, Functor.map, StateT.map, Except.map]
      rw [hsrc]
      dsimp only at hcopy ⊢
      rw [hcopy]; rfl
    let rec get?_mem : ∀ (ps : TyList) (k : Nat) (pt : Ty), ps.get? k = some pt → pt ∈ ps.toList
      | .cons _ _, 0, _, h => by simp [TyList.get?] at h; subst h; simp [TyList.toList]
      | .cons _ tl, k + 1, pt, h => List.mem_cons_of_mem _ (get?_mem tl k pt h)
    obtain ⟨m₁, m₂, cw₁, cw₂, _, _, _, _, pr_pw, _⟩ :=
      partWrite_pairReaches ct_t rdy₁ rdy₂ hg_z b₁.fits b₂.fits
        oft₁ oft₂ hlen₁' hlen₂' (hdest a o hdm).1 ha_lt chk.ctx b₁.agrees typed payInside
        (Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _ (get?_mem payloads tag pty hpty))
        hv₁ hv₂ (by simpa [ct.inv₁.scopeWidth] using hpw_low)
    rw [← hcode] at fin₁ fin₂ ⊢
    exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm
      (PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
        (PairReaches.seqs_cons pr_z (PairReaches.seqs_cons pr_tag (by
          simpa [seqs] using PairReaches.charge cz₁ cz₂ pr_pw)))) fin₁ fin₂
  | none =>
    obtain ⟨v₁, -, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₁
    obtain ⟨v₂, -, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using ev₂
    simp only [hdm, M.pure_ok] at hlow
    obtain ⟨hcode, _⟩ := hlow
    rw [← hcode] at fin₁ fin₂ ⊢
    exact PairEnds.of_pairReaches_normal ct.ctx₁.symm ct.ctx₂.symm (tick_pairReaches 1 fst₁ fst₂) fin₁ fin₂
  | slot _ | pair _ | wide _ _ =>
    simp [hdm, memDest, refuse, Bind.bind, StateT.bind, Except.bind] at hlow
    obtain ⟨_, _, ⟨⟩, _⟩ := hlow

private theorem CtInv.of_onlyFresh {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {a₀ a₁ : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (hg : a₀.Grows a₁) (of₁ : OnlyFresh a₀ fst₁ fst₁') (of₂ : OnlyFresh a₀ fst₂ fst₂') :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₁ st₁ st₂ fst₁' fst₂' :=
  { ct with
    inv₁ := (of₁.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg)
    inv₂ := (of₂.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg)
    dataAddrEq := by rw [of₁.dataAddr, of₂.dataAddr, ct.dataAddrEq] }

private theorem sext32_leakFree (dst : Nat) (src : Flat.Operand) :
    stmtLeakFree (sext32 dst src) = true := by
  simp [sext32, seqs, stmtLeakFree, Flat.BinOp.isVarLatency]

private theorem ctCanonOf_leakFree (width : Width) (ty : Scalar) (s : Nat) :
    stmtLeakFree (canonOf width ty s) = true := by
  unfold canonOf
  split <;> try split
  all_goals simp [stmtLeakFree, Flat.BinOp.isVarLatency]

private theorem argWord_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {a₀ a₁ : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    {cCall : Bool} {p : ParamClass} {arg : Atom} {v₁ v₂ : Val}
    {code : Flat.Stmt} {ops : List Flat.Operand}
    (hv₁ : arg.eval .w64 st₁.cells = some v₁) (hv₂ : arg.eval .w64 st₂.cells = some v₂)
    (hlow : argWords scope cCall p arg a₀ = .ok ((code, ops), a₁))
    (r₁ : Reaches lctx₁.ctx code fst₁ fst₁') (r₂ : Reaches lctx₂.ctx code fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' := by
  cases p with
  | none =>
    simp only [argWords, M.pure_ok, Prod.mk.injEq] at hlow; obtain ⟨⟨rfl, _⟩, _⟩ := hlow
    exact .of_leakFree rfl r₁ r₂
  | word bytes =>
    simp only [argWords, M.bind_ok] at hlow
    obtain ⟨⟨c, src, ty⟩, mid, hsrc, hrest⟩ := hlow
    have hda := ct.dataAddrEq
    have hlf_c := atomSrc_leakFree hsrc
    cases src with
    | none => simp [M.refuse_ok] at hrest
    | word _ =>
      have hw64 : scope.width.bits = 64 := by rw [ct.inv₁.scopeWidth]; rfl
      simp only [hw64, ↓reduceIte] at hrest
      split at hrest
      · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hrest
        obtain ⟨_, _, _, ⟨rfl, _⟩, _⟩ := hrest
        exact .of_leakFree (by simp [hlf_c, sext32_leakFree, stmtLeakFree]) r₁ r₂
      · split at hrest
        · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hrest
          obtain ⟨_, _, _, ⟨rfl, _⟩, _⟩ := hrest
          exact .of_leakFree (by simp [hlf_c, stmtLeakFree, Flat.BinOp.isVarLatency]) r₁ r₂
        · simp only [M.pure_ok, Prod.mk.injEq] at hrest
          obtain ⟨⟨rfl, _⟩, _⟩ := hrest
          exact .of_leakFree hlf_c r₁ r₂
    | mem addr off =>
      simp only [M.bind_ok, freshSlot_ok] at hrest
      obtain ⟨t, m₁', ⟨rfl, rfl⟩, hrest1⟩ := hrest
      obtain ⟨read, m₂, hbtw, hrest2⟩ := hrest1
      obtain ⟨m₁'', m₂'', pr_src, af₁, af₂⟩ := atomSrc_pairReaches ct hsrc hv₁ hv₂
      have hag := atomSrc_mem_slots_eq hsrc hda (ct.ctx₁ ▸ af₁.reach) (ct.ctx₂ ▸ af₂.reach)
      have hlt : addr < mid.nextSlot := af₁.below addr (by simp [srcSlots])
      rw [ct.inv₁.scopeWidth] at hbtw
      have hw64 : scope.width.bits = 64 := by rw [ct.inv₁.scopeWidth]; rfl
      simp only [hw64, decide_true, Bool.true_and] at hrest2
      split at hrest2
      · simp only [M.pure_ok, Prod.mk.injEq] at hrest2
        obtain ⟨⟨rfl, _⟩, _⟩ := hrest2
        obtain ⟨m₁, r₁c, r₁r⟩ := Reaches.seq_inv r₁
        obtain ⟨m₂, r₂c, r₂r⟩ := Reaches.seq_inv r₂
        have hm1 := reaches_det rfl (ct.ctx₁ ▸ r₁c) af₁.reach; subst hm1
        have hm2 := reaches_det rfl (ct.ctx₂ ▸ r₂c) af₂.reach; subst hm2
        obtain ⟨s₁, r₁b, r₁s⟩ := Reaches.seq_inv r₁r
        obtain ⟨s₂, r₂b, r₂s⟩ := Reaches.seq_inv r₂r
        exact PairReaches.seq pr_src (PairReaches.seq
          (bytesToWord_pairReaches hbtw (by simp; omega) (by omega) hag r₁b r₂b)
          (.of_leakFree (sext32_leakFree _ _) r₁s r₂s))
      · simp only [M.pure_ok, Prod.mk.injEq] at hrest2
        obtain ⟨⟨rfl, _⟩, _⟩ := hrest2
        obtain ⟨m₁, r₁c, r₁b⟩ := Reaches.seq_inv r₁
        obtain ⟨m₂, r₂c, r₂b⟩ := Reaches.seq_inv r₂
        have hm1 := reaches_det rfl (ct.ctx₁ ▸ r₁c) af₁.reach; subst hm1
        have hm2 := reaches_det rfl (ct.ctx₂ ▸ r₂c) af₂.reach; subst hm2
        exact PairReaches.seq pr_src (bytesToWord_pairReaches hbtw (by simp; omega) (by omega) hag r₁b r₂b)
    | pair _ | wide _ _ => simp [M.refuse_ok] at hrest
  | ref =>
    simp only [argWords, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
    obtain ⟨⟨c, op⟩, mid, hop, ⟨hc, _⟩, _⟩ := hlow
    dsimp only at hc; subst hc
    obtain ⟨f₁', f₂', pr, _⟩ := atomOperand_pairReaches ct hop hv₁ hv₂
    obtain rfl := reaches_det rfl r₁ pr.reach₁
    obtain rfl := reaches_det rfl r₂ pr.reach₂
    exact pr
  | slice =>
    simp only [argWords, M.bind_ok] at hlow
    obtain ⟨⟨c, src, ty⟩, mid, hsrc, hrest⟩ := hlow
    have hlf_c := atomSrc_leakFree hsrc
    cases src with
    | pair _ =>
      simp only [M.pure_ok, Prod.mk.injEq] at hrest
      obtain ⟨⟨rfl, _⟩, _⟩ := hrest
      exact .of_leakFree hlf_c r₁ r₂
    | none | word _ | mem _ _ | wide _ _ => simp [M.refuse_ok] at hrest
  | wide =>
    simp only [argWords, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hlow
    obtain ⟨⟨c, lo, hi⟩, mid, hwide, ⟨hc, _⟩, _⟩ := hlow
    dsimp only at hc; subst hc
    simp only [atomWide, M.bind_ok] at hwide
    obtain ⟨⟨c', src, ty⟩, m₀, hsrc, hrest⟩ := hwide
    have hlf_c := atomSrc_leakFree hsrc
    cases src with
    | wide _ _ =>
      simp only [M.pure_ok, Prod.mk.injEq] at hrest
      obtain ⟨⟨rfl, _⟩, _⟩ := hrest
      exact .of_leakFree hlf_c r₁ r₂
    | mem addr off =>
      simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hrest
      obtain ⟨t1, m1, ⟨rfl, rfl⟩, t2, m2, ⟨rfl, rfl⟩, w, m3, hw, ⟨hc', _⟩, _⟩ := hrest
      dsimp only [seqs] at hc'; subst hc'
      obtain ⟨m₁', m₂', pr_src, af₁, af₂⟩ := atomSrc_pairReaches ct hsrc hv₁ hv₂
      have hag := atomSrc_mem_slots_eq hsrc ct.dataAddrEq (ct.ctx₁ ▸ af₁.reach) (ct.ctx₂ ▸ af₂.reach)
      have hlt : addr < m₀.nextSlot := af₁.below addr (by simp [srcSlots])
      obtain ⟨m₁, r₁c, r₁r⟩ := Reaches.seq_inv r₁
      obtain ⟨m₂, r₂c, r₂r⟩ := Reaches.seq_inv r₂
      have hm1 := reaches_det rfl (ct.ctx₁ ▸ r₁c) af₁.reach; subst hm1
      have hm2 := reaches_det rfl (ct.ctx₂ ▸ r₂c) af₂.reach; subst hm2
      have hne1 : (m₀.nextSlot == addr) = false := beq_false_of_ne (by omega)
      have hne2 : (m₀.nextSlot + 1 == addr) = false := beq_false_of_ne (by omega)
      exact PairReaches.seq pr_src (.of_pubAddrs (fun k => k == addr)
        (by simp [stmtPubAddrs, hne1, hne2, Operand.readsIn])
        (fun k hk => by simp at hk; subst hk; exact hag) r₁r r₂r)
    | none | word _ | pair _ => simp [M.refuse_ok] at hrest

private theorem argsWords_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} :
    ∀ {ps : List ParamClass} {tys : List Ty} {args : List Atom} {vs₁ vs₂ : List Val}
      {a₀ a₁ : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
      {cCall : Bool} {code : Flat.Stmt} {ops : List Flat.Operand},
      CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂ →
      (∃ ctx, Agrees scope ctx ∧ Check.checkArgs ctx tys args = .ok ()) →
      (∃ i, paramClasses .w64 i tys = .ok ps) →
      args.mapM (Atom.eval .w64 st₁.cells) = some vs₁ →
      args.mapM (Atom.eval .w64 st₂.cells) = some vs₂ →
      argsWords scope cCall ps args a₀ = .ok ((code, ops), a₁) →
      Reaches lctx₁.ctx code fst₁ fst₁' →
      Reaches lctx₂.ctx code fst₂ fst₂' →
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂'
  | [], _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlow, r₁, r₂ => by
    simp only [argsWords, M.pure_ok, Prod.mk.injEq] at hlow
    obtain ⟨⟨rfl, _⟩, _⟩ := hlow
    exact .of_leakFree rfl r₁ r₂
  | p :: ps, tys, a :: as, _, _, a₀, a₁, st₁, st₂, fst₁, fst₂, fst₁', fst₂', cCall, code, ops,
      ct, hchk, hcls, hv₁, hv₂, hlow, r₁, r₂ => by
    cases tys with
    | nil => obtain ⟨_, hc⟩ := hcls; simp [paramClasses] at hc
    | cons t ts =>
      obtain ⟨i, hc⟩ := hcls
      obtain ⟨c', hc', cs', hcs', hpeq, rfl⟩ := by
        simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq, List.cons.injEq] using hc
      obtain ⟨ctx, hag, hca⟩ := hchk
      obtain ⟨_, ⟨t', hta, hteq⟩, hcr⟩ := by
        simpa only [Check.checkArgs, Check.expectAtom, except_bind_ok] using hca
      have htv : t' = t := by
        cases hb : (t' == t) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
          MonadExceptOf.throw, pure, Except.pure, reduceCtorEq] at hteq
        exact beq_iff_eq.1 hb
      subst htv
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv₁ hv₂
      obtain ⟨v₁, ha₁, vs₁', has₁, _⟩ := hv₁
      obtain ⟨v₂, ha₂, vs₂', has₂, _⟩ := hv₂
      simp only [argsWords, M.bind_ok, M.pure_ok] at hlow
      obtain ⟨⟨c₁, ops₁⟩, m, h1, ⟨c₂, ops₂⟩, a', h2, ⟨rfl, _⟩, _⟩ := hlow
      obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
      obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
      dsimp only at r₁a r₂a
      have pr₁ := argWord_pairReaches ct ha₁ ha₂ h1 r₁a r₂a
      have hg₁ := grows_argWords scope cCall p a a₀ (c₁, ops₁) m h1
      have h1' : argsWords scope cCall [p] [a] a₀ = .ok ((c₁.seq .skip, ops₁ ++ []), m) := by
        simp only [argsWords, M.bind_ok, M.pure_ok]
        exact ⟨(c₁, ops₁), m, h1, (.skip, []), m, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hpc' : ∃ i, paramClasses .w64 i [t'] = .ok [p] := by
        refine ⟨i, ?_⟩
        simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq, List.cons.injEq]
        exact ⟨c', hc', [], rfl, hpeq, rfl⟩
      have hca1 : Check.checkArgs ctx [t'] [a] = .ok () := by
        simp [Check.checkArgs, Check.expectAtom, hta, bind, Except.bind, pure, Except.pure]
      have hv1' : List.mapM (Atom.eval .w64 st₁.cells) [a] = some [v₁] := by
        simp [ha₁, Option.pure_def, Option.bind_eq_bind]
      have hv2' : List.mapM (Atom.eval .w64 st₂.cells) [a] = some [v₂] := by
        simp [ha₂, Option.pure_def, Option.bind_eq_bind]
      obtain ⟨f₁, rf₁, of₁, _⟩ := argsWords_holds ⟨ct.inv₁, ⟨ctx, hag, hca1⟩, hpc', hv1'⟩ h1'
      obtain ⟨f₂, rf₂, of₂, _⟩ := argsWords_holds ⟨ct.inv₂, ⟨ctx, hag, hca1⟩, hpc', hv2'⟩ h1'
      obtain ⟨m₁', rf₁', rsk₁⟩ := Reaches.seq_inv rf₁
      obtain ⟨m₂', rf₂', rsk₂⟩ := Reaches.seq_inv rf₂
      have hsk1 := reaches_det rfl rsk₁ (Reaches.skip _); subst hsk1
      have hsk2 := reaches_det rfl rsk₂ (Reaches.skip _); subst hsk2
      have hm1 := reaches_det rfl (ct.ctx₁ ▸ r₁a) rf₁'; subst hm1
      have hm2 := reaches_det rfl (ct.ctx₂ ▸ r₂a) rf₂'; subst hm2
      have ct' := ct.of_onlyFresh hg₁ of₁ of₂
      exact PairReaches.seq pr₁ (argsWords_pairReaches ct' ⟨ctx, hag, hcr⟩ ⟨_, hcs'⟩ has₁ has₂ h2 r₁b r₂b)
  | [], _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlow, _, _ => by
    simp [argsWords, M.refuse_ok] at hlow
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlow, _, _ => by
    simp [argsWords, M.refuse_ok] at hlow

private theorem tempFor_leakFree {width : Width} {ty : Ty} {a₀ a₁ : Alloc} {c : Flat.Stmt} {d : Dest} {s : Src}
    (ok : tempFor width ty a₀ = .ok ((c, d, s), a₁)) : stmtLeakFree c = true := by
  cases ty with
  | unit => simp only [tempFor, M.pure_ok, Prod.mk.injEq] at ok; obtain ⟨⟨rfl, _⟩, _⟩ := ok; rfl
  | scalar sc =>
    simp only [tempFor] at ok
    split at ok
    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at ok
      obtain ⟨_, _, _, _, _, _, ⟨⟨rfl, _⟩, _⟩⟩ := ok; rfl
    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at ok
      obtain ⟨_, _, _, ⟨⟨rfl, _⟩, _⟩⟩ := ok; rfl
  | ref _ _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, ⟨⟨rfl, _⟩, _⟩⟩ := ok; rfl
  | slice _ _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, _, _, _, ⟨⟨rfl, _⟩, _⟩⟩ := ok; rfl
  | slots _ _ | arr _ _ | struct _ _ | enum _ _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, _, _, _, ⟨⟨rfl, _⟩, _⟩⟩ := ok; rfl

private theorem hiddenOf_leakFree {scope : Scope} {sig : Sig} {rk : ResultClass} {dest : Dest}
    {a₀ a₁ : Alloc} {h : Hidden} (ok : hiddenOf scope sig rk dest a₀ = .ok (h, a₁)) :
    stmtLeakFree h.code = true := by
  simp only [hiddenOf] at ok
  cases rk <;> simp only at ok
  · simp only [M.pure_ok, Prod.mk.injEq] at ok; obtain ⟨rfl, _⟩ := ok; rfl
  · simp only [M.pure_ok, Prod.mk.injEq] at ok; obtain ⟨rfl, _⟩ := ok; rfl
  · simp only [M.bind_ok, M.pure_ok] at ok
    obtain ⟨⟨c, d, src⟩, a₂, htf, w, a₃, _, f, a₄, _, _, a₅, _, h_eq, _⟩ := ok
    subst h_eq
    simp only [stmtLeakFree, tempFor_leakFree htf, Bool.true_and]; rfl

private theorem maskOf_leakFree (width : Width) (ty : Ty) (dsts : List Nat) :
    stmtLeakFree (maskOf width ty dsts) = true := by
  unfold maskOf
  split
  · exact ctCanonOf_leakFree width _ _
  · rfl

private theorem wordToBytes_slot_lt {ctx : Flat.Ctx 64} {size : Nat} {word : Flat.Operand}
    {dst offset : Nat} {alloc after : Alloc} {code : Flat.Stmt} {fst fst' : Flat.State 64}
    (hlow : wordToBytes 8 size word dst offset alloc = .ok (code, after))
    (r : Reaches ctx code fst fst') {k : Nat} (hk : k < alloc.nextSlot) :
    fst'.frame.slots k = fst.frame.slots k := by
  simp only [wordToBytes, freshSlot_ok, M.bind_ok, M.pure_ok] at hlow
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := hlow
  have hne : alloc.nextSlot ≠ k := by omega
  have hstep : ∀ s ∈ (pieces 8 size).flatMap (fun p =>
      [Flat.Stmt.bin alloc.nextSlot .shr word (.imm (8 * p.1)), .store p.2 (.slot dst) (offset + p.1) (.slot alloc.nextSlot)]),
      ∀ {a b}, Reaches ctx s a b → b.frame.slots k = a.frame.slots k := by
    intro s hs a b rab
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨p, _, rfl | rfl⟩ := hs
    · obtain ⟨f, hf⟩ := rab; cases f with | zero => simp [Flat.exec] at hf | succ n =>
      simp only [Flat.exec, Flat.execSimple] at hf; cases hf; simp [Frame.set_slots, hne.symm]
    · obtain ⟨f, hf⟩ := rab; cases f with | zero => simp [Flat.exec] at hf | succ n =>
      simp only [Flat.exec, Flat.execSimple] at hf; split at hf <;> cases hf; rfl
  have hseqs : ∀ (ss : List Flat.Stmt) {a b}, (∀ s ∈ ss, ∀ {x y}, Reaches ctx s x y → y.frame.slots k = x.frame.slots k) →
      Reaches ctx (seqs ss) a b → b.frame.slots k = a.frame.slots k := by
    intro ss a b hss rab
    induction ss generalizing a b with
    | nil => obtain rfl := reaches_det rfl rab (Reaches.skip _); rfl
    | cons s ss ih =>
      cases ss with
      | nil => exact hss s (by simp) rab
      | cons s' ss' =>
        obtain ⟨m, r1, r2⟩ := Reaches.seq_inv rab
        rw [ih (fun t ht => hss t (by simp [ht])) r2, hss s (by simp) r1]
  exact hseqs _ hstep r

private theorem resultCode_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {rk : ResultClass} {ty : Ty} {dest : Dest} {dsts : List Nat}
    {a₀ a₁ : Alloc} {s : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (ok : resultCodeOf .w64 ty rk dsts dest a₀ = .ok (s, a₁))
    (hdest : DestAgree a₀ dest fst₁ fst₂)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁') (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' := by
  simp only [resultCodeOf] at ok
  cases rk with
  | none | hidden _ =>
    simp only [M.pure_ok, Prod.mk.injEq] at ok; obtain ⟨rfl, _⟩ := ok
    exact .of_leakFree rfl r₁ r₂
  | words cnt bytes =>
    cases cnt with
    | zero => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
    | succ k =>
      cases k with
      | zero =>
        cases dsts with
        | nil => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
        | cons r0 rs =>
          cases rs with
          | cons _ _ => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
          | nil =>
            by_cases hw : Lower.Ty.isWord .w64 ty = true
            · simp only [hw, ↓reduceIte] at ok
              cases dest with
              | none => simp only [copy, M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
              | slot d =>
                simp only [copy, M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
              | mem a o =>
                simp only [copy, M.bind_ok, M.pure_ok] at ok
                obtain ⟨w, a', _, fw, a'', _, rfl, _⟩ := ok
                exact .store_of_reaches (by simp [Flat.Operand.eval, (hdest a o rfl).1]) r₁ r₂
              | pair _ | wide _ _ => simp [copy, M.refuse_ok] at ok
            · simp only [hw, Bool.false_eq_true, ↓reduceIte] at ok
              cases dest with
              | mem a o => exact wordToBytes_pairReaches ok (hdest a o rfl).2 (hdest a o rfl).1 r₁ r₂
              | none | slot _ | pair _ | wide _ _ =>
                simp only [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
      | succ k' =>
        cases k' with
        | succ _ => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
        | zero =>
          cases dsts with
          | nil => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
          | cons r0 rest =>
            cases rest with
            | nil => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
            | cons r1 rs =>
              cases rs with
              | cons _ _ => simp [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
              | nil =>
                have memCase : ∀ {n1 n2 a o},
                    (fst₁.frame.slots a = fst₂.frame.slots a ∧ a < a₀.nextSlot) →
                    (do let low ← wordToBytes Width.w64.bytes n1 (.slot r0) a o
                        let high ← wordToBytes Width.w64.bytes n2 (.slot r1) a (o + Width.w64.bytes)
                        pure (low.seq high)) a₀ = .ok (s, a₁) →
                    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' := by
                  intro n1 n2 a o ⟨ha, hlt⟩ hmem
                  simp only [M.bind_ok, M.pure_ok] at hmem
                  obtain ⟨w0, a', hw0, w1, a'', hw1, rfl, _⟩ := hmem
                  obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
                  obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
                  have pr1 := wordToBytes_pairReaches hw0 hlt ha r₁a r₂a
                  have hs1 := wordToBytes_slot_lt hw0 r₁a (k := a) hlt
                  have hs2 := wordToBytes_slot_lt hw0 r₂a (k := a) hlt
                  have hlt' : a < a'.nextSlot := by
                    simp only [wordToBytes, freshSlot_ok, M.bind_ok, M.pure_ok] at hw0
                    obtain ⟨_, _, ⟨_, rfl⟩, _, rfl⟩ := hw0; exact Nat.lt_succ_of_lt hlt
                  have hag : m₁.frame.slots a = m₂.frame.slots a := by rw [hs1, hs2, ha]
                  exact PairReaches.seq pr1 (wordToBytes_pairReaches hw1 hlt' hag r₁b r₂b)
                by_cases hw : Lower.Ty.isWide .w64 ty = true
                · simp only [hw, ↓reduceIte] at ok
                  cases dest with
                  | none => simp only [copy, M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
                  | wide lo hi =>
                    cases lo <;> cases hi <;> simp only [copy, M.pure_ok, M.refuse_ok] at ok
                    all_goals (obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂)
                  | pair n =>
                    simp only [copy, M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂
                  | mem a o =>
                    simp only [copy, M.bind_ok, M.pure_ok] at ok
                    obtain ⟨w, a', _, rfl, _⟩ := ok
                    obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
                    obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
                    dsimp only [seqs] at r₁b r₂b
                    have ha := (hdest a o rfl).1
                    have pr1 := PairReaches.store_of_reaches (by simp [Flat.Operand.eval, ha]) r₁a r₂a
                    have hm1 : m₁.frame.slots a = fst₁.frame.slots a := by
                      obtain ⟨f, hf⟩ := r₁a; cases f with | zero => simp [Flat.exec] at hf | succ n =>
                      simp only [Flat.exec, Flat.execSimple] at hf; split at hf <;> cases hf; rfl
                    have hm2 : m₂.frame.slots a = fst₂.frame.slots a := by
                      obtain ⟨f, hf⟩ := r₂a; cases f with | zero => simp [Flat.exec] at hf | succ n =>
                      simp only [Flat.exec, Flat.execSimple] at hf; split at hf <;> cases hf; rfl
                    exact PairReaches.seq pr1 (.store_of_reaches (by simp [Flat.Operand.eval, hm1, hm2, ha]) r₁b r₂b)
                  | slot _ => simp [copy, M.refuse_ok] at ok
                · simp only [hw, Bool.false_eq_true, ↓reduceIte] at ok
                  cases dest with
                  | mem a o => exact memCase (hdest a o rfl) ok
                  | none | slot _ | pair _ | wide _ _ =>
                    simp only [M.pure_ok] at ok; obtain ⟨rfl, _⟩ := ok; exact .of_leakFree rfl r₁ r₂

private theorem extern_world_eq {labels : Callee → Option FnLabels} {w₁ w₂ w₁' w₂' : World}
    {ev₁ ev₂ : Event} (hw : Noninterference.publicTrace labels w₁ = Noninterference.publicTrace labels w₂)
    (hw' : Noninterference.publicTrace labels w₁' = Noninterference.publicTrace labels w₂')
    (h₁ : w₁' = w₁ ++ [ev₁]) (h₂ : w₂' = w₂ ++ [ev₂]) :
    Noninterference.publicEvent labels ev₁ = Noninterference.publicEvent labels ev₂ := by
  rw [h₁, h₂] at hw'
  simp only [Noninterference.publicTrace, List.map_append, List.map_cons, List.map_nil] at hw hw'
  rw [hw] at hw'
  simpa using List.append_cancel_left hw'

private theorem callExtern_world_append {ctx : Core.Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {res : CallResult}
    (h : ctx.callExtern name sig passed world = some res) :
    ∃ ev, res.world = world ++ [ev] := by
  cases name <;> simp only [Core.Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)

private theorem allocData_ok {width : Width} {ty : Ty} {a₀ a₁ : Alloc} {off : Nat}
    (h : allocData width ty a₀ = .ok (off, a₁)) :
    a₀.dataTop ≤ off ∧ off + ty.size width ≤ a₁.dataTop ∧ a₁.nextSlot = a₀.nextSlot := by
  simp only [allocData, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Layout.roundUp_ge _ _ (by omega), Nat.le_refl _, rfl⟩

private theorem tempFor_memDest_ok {width : Width} {ty : Ty} {a₀ a₁ a₂ : Alloc}
    {c : Flat.Stmt} {d : Dest} {src : Src} {w : Nat × Nat}
    (htf : tempFor width ty a₀ = .ok ((c, d, src), a₁))
    (hmd : memDest d "a hidden result" a₁ = .ok (w, a₂)) :
    ∃ off, a₀.dataTop ≤ off ∧ off + ty.size width ≤ a₁.dataTop ∧
      a₁.nextSlot = a₀.nextSlot + 1 ∧ a₂ = a₁ ∧
      c = .frameAddr a₀.nextSlot off ∧ d = .mem a₀.nextSlot 0 ∧ src = .mem a₀.nextSlot 0 := by
  cases ty with
  | unit =>
    simp only [tempFor, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨⟨_, rfl, _⟩, _⟩ := htf; simp [memDest, M.refuse_ok] at hmd
  | scalar _ =>
    simp only [tempFor] at htf
    split at htf <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    · obtain ⟨_, _, _, _, _, _, ⟨⟨_, rfl, _⟩, _⟩⟩ := htf; simp [memDest, M.refuse_ok] at hmd
    · obtain ⟨_, _, _, ⟨⟨_, rfl, _⟩, _⟩⟩ := htf; simp [memDest, M.refuse_ok] at hmd
  | ref _ _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨_, _, _, ⟨⟨_, rfl, _⟩, _⟩⟩ := htf; simp [memDest, M.refuse_ok] at hmd
  | slice _ _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨_, _, _, _, _, _, ⟨⟨_, rfl, _⟩, _⟩⟩ := htf; simp [memDest, M.refuse_ok] at hmd
  | arr _ _ | struct _ _ | enum _ _ | slots _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨off, a_d, hoff, t₀, a_t, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := htf
    obtain ⟨hoff_le, hsz, hns⟩ := allocData_ok hoff
    simp only [memDest, M.pure_ok, Prod.mk.injEq] at hmd
    obtain ⟨_, rfl⟩ := hmd
    refine ⟨off, hoff_le, hsz, by simp [hns], rfl, by simp [hns], by simp [hns], by simp [hns]⟩

private theorem argLabels_length {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      LabelCheck.argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by simp [LabelCheck.argLabels, pure, Except.pure] at h; subst h; rfl
  | _ :: _, _ :: _, _, h => by
    simp only [LabelCheck.argLabels, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    simp [argLabels_length ‹_›]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [LabelCheck.argLabels, LabelCheck.refuse] at h

private theorem flowsAll_length :
    ∀ {as bs : List LabelTree}, LabelCheck.flowsAll as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [LabelCheck.flowsAll, Bool.and_eq_true] at h
    simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LabelCheck.flowsAll] at h

private theorem finishCall_normal_eq {width : Nat} {st st' : Flat.State width} {dsts : List Nat}
    {out : CallOutcome width}
    (h : Flat.finishCall st dsts (some out) = .normal st') :
    out.results.length = dsts.length ∧ st'.world = out.world := by
  by_cases hlen : out.results.length = dsts.length
  · simp only [Flat.finishCall, hlen, ↓reduceIte, Flat.Outcome.normal.injEq] at h
    exact ⟨hlen, h ▸ rfl⟩
  · simp [Flat.finishCall, hlen] at h

private theorem hiddenWords_of_hiddenOf {run : Run .w64} {scope : Scope} {a₀ a₁ : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State 64} {sig : Sig} {ps : List ParamClass}
    {rk : ResultClass} {dest : Dest} {h : Hidden}
    (sig_ok : Convention.ofSig .w64 sig = .ok ⟨ps, rk⟩)
    (inv : Inv run scope a₀ st fst₀) (hfit : a₁.dataTop ≤ run.dataBytes)
    (hidOk : hiddenOf scope sig rk dest a₀ = .ok (h, a₁))
    (r : Reaches run.flat h.code fst₀ fst) (hmem : fst.mem = fst₀.mem) :
    HiddenWords run scope fst.mem rk (h.words.map fun op => (op.eval fst.frame).toNat) := by
  cases rk with
  | none | words _ _ =>
    simp only [hiddenOf, M.pure_ok, Prod.mk.injEq] at hidOk
    obtain ⟨rfl, _⟩ := hidOk; rfl
  | hidden bytes =>
    obtain ⟨noRef, shape⟩ := ofTy_ok (ofSig_parts sig_ok).2
    simp only [hiddenOf, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hidOk
    obtain ⟨⟨c, d, src⟩, a₂, htf, w, a₃, hmd, f, a₄, hfr, cp, a₅, hcpy, rfl, rfl⟩ := hidOk
    obtain ⟨off, ho, hsz, ha2_ns, ha3_eq, hc, hd, hs⟩ := tempFor_memDest_ok htf hmd
    subst hc; subst hd; subst hs; rw [ha3_eq] at hfr; rw [inv.scopeWidth] at hsz
    have ha2_top : a₂.dataTop ≤ a₅.dataTop := by
      have hg2 := grows_freshSlot a₂ f a₄ hfr
      have hg3 := grows_copy scope.width sig.result (.mem a₀.nextSlot 0) dest a₄ cp a₅ hcpy
      have := hg2.top; have := hg3.top; omega
    obtain ⟨rfl, _⟩ := freshSlot_ok.1 hfr
    have hw_eq : w = (a₀.nextSlot, 0) := (M.pure_ok.1 hmd).1.symm
    subst hw_eq
    have ⟨hbytes_le, hsz_pos⟩ : bytes ≤ sig.result.size .w64 ∧ 0 < sig.result.size .w64 := by
      rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hgt⟩ <;> simp at h
      cases h; exact ⟨Nat.le_refl _, by omega⟩
    have hbend : run.dataAddr + run.dataBytes ≤ 2 ^ 64 := inv.runOk.blockEnd
    have hda : fst₀.frame.dataAddr = run.dataAddr := inv.dataAddr
    have hev : (Flat.Operand.slot a₂.nextSlot).eval fst.frame = BitVec.ofNat 64 (run.dataAddr + off) := by
      obtain ⟨m, r1, r2⟩ := Reaches.seq_inv r
      obtain ⟨fa1, hfa1⟩ := r1; obtain ⟨fa2, hfa2⟩ := r2
      cases fa1 with
      | zero => simp [Flat.exec] at hfa1
      | succ fa1 =>
        cases fa2 with
        | zero => simp [Flat.exec] at hfa2
        | succ fa2 =>
          simp only [Flat.exec, Flat.execSimple] at hfa1 hfa2
          cases hfa2; cases hfa1
          simp [Flat.Operand.eval, Frame.set_slots, hda, Flat.BinOp.eval]; rfl
    have hwr_le : run.dataAddr + off + bytes ≤ run.dataAddr + run.dataBytes := by omega
    have hwr := (frame_access inv.regions (addr := run.dataAddr + off) (len := bytes)
      (by omega) hwr_le).2
    have hfree : ∀ a, run.dataAddr + off ≤ a → a < run.dataAddr + off + bytes → run.free a = true :=
      fun a _ _ => inv.runOk.block a (by omega) (by omega)
    have h64 : (2 ^ Width.w64.bits : Nat) = 2 ^ 64 := rfl
    refine ⟨run.dataAddr + off, by simp [hev, Nat.mod_eq_of_lt (by omega : run.dataAddr + off < 2 ^ 64)],
      by rw [h64]; omega, by rwa [hmem], fun c hc s hs => ?_⟩
    simp only [cellsOf, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩ | target
    · obtain ⟨off', hh, hsp⟩ := varCell_span hs
      have hdt := inv.allocated.data w hw off' hh
      rw [hsp]; simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    · cases hnd : s.disjoint ⟨run.dataAddr + off, bytes, true⟩ with
      | true => rfl
      | false =>
        simp only [Span.disjoint, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
          Nat.not_le] at hnd
        let a := max s.addr (run.dataAddr + off)
        have h1 := hfree a (Nat.le_max_right _ _) (by omega)
        have h2 := inv.runOk.targets c target s hs a (by simp [Span.contains]; omega)
        rw [h1] at h2; cases h2

private theorem hiddenCopyOut_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {run₁ run₂ : Run .w64} {scope : Scope} {sig : Sig} {rk : ResultClass} {dest : Dest}
    {a₀ a₄ : Alloc} {h : Hidden} {r₁_core r₂_core : CallResult} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hsw : scope.width = .w64)
    (hidOk : hiddenOf scope sig rk dest a₀ = .ok (h, a₄))
    (hsrc : fst₁.frame.slots a₀.nextSlot = fst₂.frame.slots a₀.nextSlot)
    (hdest : DestAgree a₀ dest fst₁ fst₂)
    (hready : ∀ {bytes : Nat} {a₂ a₂' a₃' : Alloc} {c : Flat.Stmt} {d : Dest} {w : Nat × Nat} {f : Nat},
      rk = .hidden bytes →
      tempFor scope.width sig.result a₀ = .ok ((c, d, .mem a₀.nextSlot 0), a₂) →
      memDest d "a hidden result" a₂ = .ok (w, a₂') →
      freshSlot a₂' = .ok (f, a₃') →
      CopyReady (width := .w64) (homeIn run₁ scope) a₀ a₃' fst₁ sig.result r₁_core.result (.mem a₀.nextSlot 0) dest ∧
      CopyReady (width := .w64) (homeIn run₂ scope) a₀ a₃' fst₂ sig.result r₂_core.result (.mem a₀.nextSlot 0) dest)
    (r₁ : Reaches lctx₁.ctx h.copyOut fst₁ fst₁') (r₂ : Reaches lctx₂.ctx h.copyOut fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ h.copyOut fst₁ fst₂ fst₁' fst₂' := by
  cases rk with
  | none | words _ _ =>
    simp only [hiddenOf, M.pure_ok, Prod.mk.injEq] at hidOk
    obtain ⟨rfl, _⟩ := hidOk; exact .of_leakFree rfl r₁ r₂
  | hidden bytes =>
    simp only [hiddenOf, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hidOk
    obtain ⟨⟨c, d, src⟩, a₂, htf, w, a₂', hmd, f, a₃', hfr, cp, a₅, hcpy, rfl, rfl⟩ := hidOk
    obtain ⟨_, _, _, _, _, _, _, ht₀⟩ := tempFor_memDest_ok htf hmd
    subst ht₀
    obtain ⟨rdy₁, rdy₂⟩ := hready rfl htf hmd hfr
    rw [hsw] at hcpy
    obtain ⟨_, _, _, _, _, _, hp, _, _⟩ := copy_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂)
      rdy₁ rdy₂ hcpy
      (fun a o hmem => by cases hmem; exact hsrc)
      (fun b p hmem => (hdest b p hmem).1)
    dsimp only [PairReaches] at hp
    obtain ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := hp
    obtain ⟨g₁, hg₁⟩ := r₁; obtain ⟨g₂, hg₂⟩ := r₂
    have eq₁ := Flat.Outcome.normal.inj (exec_det e₁ (by simp) hg₁ (by simp))
    have eq₂ := Flat.Outcome.normal.inj (exec_det e₂ (by simp) hg₂ (by simp))
    subst eq₁ eq₂; exact ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩

private theorem callStmt_fn_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {cells : List LabelCheck.Cell}
    {scope : Scope} {a₀ a₅ a₆ : Alloc} {st₁ st₂ : Core.State}
    {fst₁ fst₂ f₁ f₂ f₁' f₂' : Flat.State 64} {sym : String} {sig : Sig} {args : List Atom}
    {conv : Convention} {callStmt : Flat.Stmt} {words : List Flat.Operand}
    {hidden : Hidden} {dsts : List Nat} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {lscope : LabelCheck.Scope} {out : LabelCheck.Out}
    (hctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call (.fn sym) sig args))
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (typed₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ (.call (.fn sym) sig args) st₁,
      TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x)
    (typed₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ (.call (.fn sym) sig args) st₂,
      TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x)
    (hlscope : lscope.labels = lctx₁.labels)
    (hchk : LabelCheck.ctCheck lscope cells false (.call (.fn sym) sig args) = .ok out)
    (convOk : Convention.ofSig .w64 sig = .ok conv)
    (stmtOk : callStmtOf scope (.fn sym) hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (hv₁ : args.mapM (Atom.eval .w64 st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval .w64 st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂)
    (hworld : Noninterference.publicTrace lctx₁.labels f₁.world = Noninterference.publicTrace lctx₁.labels f₂.world)
    (hview₁ : (argsView .w64 f₁.mem conv.params sig.params passed₁
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₁.frame).toNat))).represents = true)
    (hview₂ : (argsView .w64 f₂.mem conv.params sig.params passed₂
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₂.frame).toNat))).represents = true)
    (r_call₁ : Reaches lctx₁.ctx callStmt f₁ f₁') (r_call₂ : Reaches lctx₂.ctx callStmt f₂ f₂') :
    PairReaches lctx₁ lctx₂ callStmt f₁ f₂ f₁' f₂' := by
  obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
  obtain ⟨fuel₁, hf₁⟩ := r_call₁; obtain ⟨fuel₂, hf₂⟩ := r_call₂
  cases fuel₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
  cases fuel₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
  simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf₁ hf₂
  have hfn_leak :
      lctx₁.fnLeak sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem =
        lctx₂.fnLeak sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem ∧
      lctx₁.fnLeak sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem ≠ none := by
    have t₁ := typed₁ ⟨Exp.call (.fn sym) sig args, st₁⟩ (by rw [← hctx.env₁]; exact .head _)
    have t₂ := typed₂ ⟨Exp.call (.fn sym) sig args, st₂⟩ (by rw [← hctx.env₂]; exact .head _)
    simp only [LabelCheck.ctCheck, except_bind_ok] at hchk
    obtain ⟨_, hcl, _⟩ := hchk
    simp only [LabelCheck.callLabel] at hcl
    cases hown : lscope.labels (.fn sym) with
    | none => simp [hown, LabelCheck.refuse] at hcl
    | some own =>
      simp only [hown, except_bind_ok] at hcl
      obtain ⟨ls, hls, hcl⟩ := hcl
      split at hcl; · simp [LabelCheck.refuse] at hcl
      split at hcl; · simp [LabelCheck.refuse] at hcl
      rename_i hslices
      split at hcl; · simp [LabelCheck.refuse] at hcl
      rename_i hflows
      let inst := LabelCheck.instOf own.paramTreesList ls
      have hsfit : LabelCheck.slicesFit own.slices sig.params = true := by simpa using hslices
      have hlen_s : own.slices.length ≤ sig.params.length := by
        simp only [LabelCheck.slicesFit, Bool.and_eq_true] at hsfit; exact of_decide_eq_true hsfit.1
      have hlen_ls : ls.length = sig.params.length := argLabels_length hls
      have hflows' : LabelCheck.flowsAll ls (own.paramTreesList.map (·.at inst)) = true := by
        simpa using hflows
      have hlen_t : (own.paramTreesList.map (·.at inst)).length = sig.params.length := by
        rw [← flowsAll_length hflows']; exact hlen_ls
      have hpag : Noninterference.PublicAgree (own.paramTreesList.map (·.at inst)) passed₁ passed₂ :=
        ct.rel.passed_agree t₂ rfl hls hflows' hv₁ hv₂ hp₁ hp₂
      have hsag : Noninterference.ShapeAgree own.slices passed₁ passed₂ :=
        Noninterference.ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
          (ct.rel.passed_shape t₁ t₂ hls hv₁ hv₂ hp₁ hp₂)
      have hown' : lctx₁.labels (.fn sym) = some own := hlscope ▸ hown
      exact hctx.fcallees.fns sym sig (by simp [Lower.callSites])
        f₁.world f₂.world passed₁ passed₂
        ((hidden.words ++ words).map (·.eval f₁.frame))
        ((hidden.words ++ words).map (·.eval f₂.frame))
        f₁.mem f₂.mem conv (own.paramTreesList.map (·.at inst)) own.slices
        convOk hlen_t hlen_s (fun o' ho' => by rw [hown'] at ho'; cases ho'; exact ⟨inst, rfl, rfl⟩)
        (fun hn => by rw [hown'] at hn; cases hn) hpag hsag hworld
        (by simpa only [List.map_map, Function.comp_def] using hview₁)
        (by simpa only [List.map_map, Function.comp_def] using hview₂)
  cases he₁ : lctx₁.ctx.env sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
  | none => rw [he₁] at hf₁; cases hf₁
  | some out₁ =>
    cases hl₁ : lctx₁.fnLeak sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
    | none => exact absurd hl₁ hfn_leak.2
    | some tr₁ =>
      cases he₂ : lctx₂.ctx.env sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem with
      | none => rw [he₂] at hf₂; cases hf₂
      | some out₂ =>
        cases hl₂ : lctx₂.fnLeak sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem with
        | none => rw [hl₁, hl₂] at hfn_leak; cases hfn_leak.1
        | some tr₂ =>
          have htr_eq : tr₁ = tr₂ := by rw [hl₁, hl₂] at hfn_leak; exact Option.some.inj hfn_leak.1
          subst htr_eq
          obtain ⟨hlen₁, _⟩ := finishCall_normal_eq (st := f₁) (dsts := dsts) (out := out₁) (by
            simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₁] using hf₁)
          obtain ⟨hlen₂, _⟩ := finishCall_normal_eq (st := f₂) (dsts := dsts) (out := out₂) (by
            simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₂] using hf₂)
          refine ⟨n₁ + 1, n₂ + 1, .call sym :: tr₁, hf₁, hf₂, ?_, ?_⟩
          · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, hlen₁, hl₁, ↓reduceIte,
              Bool.false_eq_true, Option.map_some]
          · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, hlen₂, hl₂, ↓reduceIte,
              Bool.false_eq_true, Option.map_some]

private theorem callStmt_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {cells : List LabelCheck.Cell}
    {scope : Scope} {a₀ a₃ a₄ a₅ a₆ : Alloc} {st₁ st₂ st₁' st₂' : Core.State}
    {low : Lowered} {chk : Checked}
    {fst₁ fst₂ f₁ f₂ f₁' f₂' : Flat.State 64} {callee : Callee} {sig : Sig} {args : List Atom}
    {conv : Convention} {argCode callStmt : Flat.Stmt} {words : List Flat.Operand} {cCall : Bool}
    {hidden : Hidden} {dsts : List Nat} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {lscope : LabelCheck.Scope} {r₁_core r₂_core : CallResult} {out : LabelCheck.Out}
    (hctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call callee sig args))
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.call callee sig args) st₁ fst₁)
    (b₂ : Before run₂ low chk (.call callee sig args) st₂ fst₂)
    (typed₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ (.call callee sig args) st₁,
      TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x)
    (typed₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ (.call callee sig args) st₂,
      TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x)
    (hlscope : lscope.labels = lctx₁.labels)
    (hchk : LabelCheck.ctCheck lscope cells false (.call callee sig args) = .ok out)
    (convOk : Convention.ofSig .w64 sig = .ok conv)
    (argsOk : argsWords scope cCall conv.params args a₀ = .ok ((argCode, words), a₃))
    (hidOk : hiddenOf scope sig conv.result low.dest a₃ = .ok (hidden, a₄))
    (stmtOk : callStmtOf scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (hfit₃ : a₄.dataTop ≤ run₁.dataBytes) (hfit₄ : a₄.dataTop ≤ run₂.dataBytes)
    (hv₁ : args.mapM (Atom.eval .w64 st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval .w64 st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂)
    (hc₁ : run₁.core.call callee sig passed₁ st₁.world = some r₁_core)
    (hc₂ : run₂.core.call callee sig passed₂ st₂.world = some r₂_core)
    (hwb₁ : st₁.writeBack sig.params vals₁ r₁_core.finals = some st₁')
    (hwb₂ : st₂.writeBack sig.params vals₂ r₂_core.finals = some st₂')
    (hw₁_pre : f₁.world = st₁.world) (hw₂_pre : f₂.world = st₂.world)
    (hw₁_out : f₁'.world = r₁_core.world) (hw₂_out : f₂'.world = r₂_core.world)
    (hview₁ : (argsView .w64 f₁.mem conv.params sig.params passed₁
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₁.frame).toNat))).represents = true)
    (hview₂ : (argsView .w64 f₂.mem conv.params sig.params passed₂
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₂.frame).toNat))).represents = true)
    (r_call₁ : Reaches lctx₁.ctx callStmt f₁ f₁') (r_call₂ : Reaches lctx₂.ctx callStmt f₂ f₂') :
    PairReaches lctx₁ lctx₂ callStmt f₁ f₂ f₁' f₂' := by
  have hworld : Noninterference.publicTrace lctx₁.labels f₁.world = Noninterference.publicTrace lctx₁.labels f₂.world := by
    rw [hw₁_pre, hw₂_pre]; exact ct.rel.world
  cases callee with
  | fn sym =>
    exact callStmt_fn_pairReaches hctx ct typed₁ typed₂ hlscope hchk convOk stmtOk
      hv₁ hv₂ hp₁ hp₂ hworld hview₁ hview₂ r_call₁ r_call₂
  | externC sym =>
    have hchk0 := ctCheck_implies_check lscope cells false (.call (.externC sym) sig args) out hchk
    have hc₁' : (⟨.w64, env o₁, o₁⟩ : Core.Ctx).call (.externC sym) sig passed₁ st₁.world = some r₁_core := by
      rw [← hctx.env₁]; exact hc₁
    have hc₂' : (⟨.w64, env o₂, o₂⟩ : Core.Ctx).call (.externC sym) sig passed₂ st₂.world = some r₂_core := by
      rw [← hctx.env₂]; exact hc₂
    have lkk := LabelSound.lock (hlscope ▸ hctx.envOk) (hlscope ▸ hctx.ext) (hlscope ▸ hctx.agree)
      hchk0 (hlscope ▸ ct.rel) typed₁ typed₂
      (fun s sig' hmem own inst hl => hlscope ▸ hctx.calls s sig' (by simpa using hmem) own inst (hlscope ▸ hl))
      (by simp [Exp.eval, hv₁, hp₁, hc₁', hwb₁]; rfl)
      (by simp [Exp.eval, hv₂, hp₂, hc₂', hwb₂]; rfl)
    obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
    obtain ⟨fuel₁, hf₁⟩ := r_call₁; obtain ⟨fuel₂, hf₂⟩ := r_call₂
    cases fuel₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    cases fuel₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf₁ hf₂
    cases he₁ : lctx₁.ctx.env sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
    | none => rw [he₁] at hf₁; cases hf₁
    | some out₁ =>
      cases he₂ : lctx₂.ctx.env sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem with
      | none => rw [he₂] at hf₂; cases hf₂
      | some out₂ =>
        have hcw₁ : run₁.core.callExtern (.cfn sym) sig passed₁ st₁.world = some r₁_core := by
          simpa [Core.Ctx.call, hctx.env₁] using hc₁
        have hcw₂ : run₂.core.callExtern (.cfn sym) sig passed₂ st₂.world = some r₂_core := by
          simpa [Core.Ctx.call, hctx.env₂] using hc₂
        obtain ⟨ev₁, hev₁⟩ := callExtern_world_append hcw₁
        obtain ⟨ev₂, hev₂⟩ := callExtern_world_append hcw₂
        have hw_eq := extern_world_eq ct.rel.world (hlscope ▸ lkk.rel.world) hev₁ hev₂
        obtain ⟨hlen₁, hwo₁'⟩ := finishCall_normal_eq (st := f₁) (dsts := dsts) (out := out₁) (by
          simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₁] using hf₁)
        obtain ⟨hlen₂, hwo₂'⟩ := finishCall_normal_eq (st := f₂) (dsts := dsts) (out := out₂) (by
          simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₂] using hf₂)
        have hwo₁ : out₁.world = r₁_core.world := by rw [← hwo₁', hw₁_out]
        have hwo₂ : out₂.world = r₂_core.world := by rw [← hwo₂', hw₂_out]
        refine ⟨n₁ + 1, n₂ + 1, [.call sym, .extern (Noninterference.publicEvent lctx₁.labels ev₁)], hf₁, hf₂, ?_, ?_⟩
        · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, hlen₁, ↓reduceIte, hwo₁, hev₁,
            List.reverse_append, List.reverse_singleton, List.singleton_append, List.head?_cons]
        · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, hlen₂, ↓reduceIte, hwo₂, hev₂,
            List.reverse_append, List.reverse_singleton, List.singleton_append, List.head?_cons,
            ← ct.hsl, hw_eq]
  | syscall number =>
    have hchk0 := ctCheck_implies_check lscope cells false (.call (.syscall number) sig args) out hchk
    have hc₁' : (⟨.w64, env o₁, o₁⟩ : Core.Ctx).call (.syscall number) sig passed₁ st₁.world = some r₁_core := by
      rw [← hctx.env₁]; exact hc₁
    have hc₂' : (⟨.w64, env o₂, o₂⟩ : Core.Ctx).call (.syscall number) sig passed₂ st₂.world = some r₂_core := by
      rw [← hctx.env₂]; exact hc₂
    have lkk := LabelSound.lock (hlscope ▸ hctx.envOk) (hlscope ▸ hctx.ext) (hlscope ▸ hctx.agree)
      hchk0 (hlscope ▸ ct.rel) typed₁ typed₂
      (fun s sig' hmem own inst hl => hlscope ▸ hctx.calls s sig' (by simpa using hmem) own inst (hlscope ▸ hl))
      (by simp [Exp.eval, hv₁, hp₁, hc₁', hwb₁]; rfl)
      (by simp [Exp.eval, hv₂, hp₂, hc₂', hwb₂]; rfl)
    have hsc : ∃ d, callStmt = .syscall (.imm number :: words) d := by
      simp only [callStmtOf] at stmtOk
      split at stmtOk
      · simp [M.refuse_ok] at stmtOk
      · split at stmtOk
        · obtain ⟨_, _, _, rfl, _⟩ := by simpa [M.bind_ok, freshSlot_ok, M.pure_ok] using stmtOk
          exact ⟨_, rfl⟩
        · obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk; exact ⟨_, rfl⟩
        · simp [M.refuse_ok] at stmtOk
    obtain ⟨d, rfl⟩ := hsc
    obtain ⟨fuel₁, hf₁⟩ := r_call₁; obtain ⟨fuel₂, hf₂⟩ := r_call₂
    cases fuel₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    cases fuel₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf₁ hf₂
    cases he₁ : lctx₁.ctx.syscalls.perform lctx₁.ctx.oracle f₁.world f₁.mem ((Flat.Operand.imm number :: words).map (·.eval f₁.frame)) with
    | none => rw [he₁] at hf₁; cases hf₁
    | some out₁ =>
      cases he₂ : lctx₂.ctx.syscalls.perform lctx₂.ctx.oracle f₂.world f₂.mem ((Flat.Operand.imm number :: words).map (·.eval f₂.frame)) with
      | none => rw [he₂] at hf₂; cases hf₂
      | some out₂ =>
        have hcw₁ : run₁.core.callExtern (.syscall number) sig passed₁ st₁.world = some r₁_core := by
          simpa [Core.Ctx.call, hctx.env₁] using hc₁
        have hcw₂ : run₂.core.callExtern (.syscall number) sig passed₂ st₂.world = some r₂_core := by
          simpa [Core.Ctx.call, hctx.env₂] using hc₂
        obtain ⟨ev₁, hev₁⟩ := callExtern_world_append hcw₁
        obtain ⟨ev₂, hev₂⟩ := callExtern_world_append hcw₂
        have hw_eq := extern_world_eq ct.rel.world (hlscope ▸ lkk.rel.world) hev₁ hev₂
        obtain ⟨hlen₁, hwo₁'⟩ := finishCall_normal_eq (st := f₁) (dsts := [d]) (out := out₁) (by
          simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₁] using hf₁)
        obtain ⟨hlen₂, hwo₂'⟩ := finishCall_normal_eq (st := f₂) (dsts := [d]) (out := out₂) (by
          simpa only [Flat.exec, Flat.execSimple, Flat.finishCall, he₂] using hf₂)
        have hwo₁ : out₁.world = r₁_core.world := by rw [← hwo₁', hw₁_out]
        have hwo₂ : out₂.world = r₂_core.world := by rw [← hwo₂', hw₂_out]
        refine ⟨n₁ + 1, n₂ + 1, [.syscall, .extern (Noninterference.publicEvent lctx₁.labels ev₁)], hf₁, hf₂, ?_, ?_⟩
        · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, hlen₁, List.length_singleton, ↓reduceIte,
            hwo₁, hev₁, List.reverse_append, List.reverse_singleton, List.singleton_append, List.head?_cons]
        · simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, hlen₂, List.length_singleton, ↓reduceIte,
            hwo₂, hev₂, List.reverse_append, List.reverse_singleton, List.singleton_append, List.head?_cons,
            ← ct.hsl, hw_eq]

private def stmtNoCalls : Flat.Stmt → Bool
  | .call _ _ _ _ | .syscall _ _ => false
  | .seq a b => stmtNoCalls a && stmtNoCalls b
  | .ite _ t e => stmtNoCalls t && stmtNoCalls e
  | .block b | .loop b => stmtNoCalls b
  | _ => true

private theorem stmtLeakFree_noCalls (s : Flat.Stmt) (h : stmtLeakFree s = true) : stmtNoCalls s = true := by
  cases s with
  | seq a b =>
    simp only [stmtLeakFree, Bool.and_eq_true] at h
    simp [stmtNoCalls, stmtLeakFree_noCalls a h.1, stmtLeakFree_noCalls b h.2]
  | block b => exact stmtLeakFree_noCalls b h
  | call _ _ _ _ | syscall _ _ | ite _ _ _ | loop _ | load _ _ _ _ | store _ _ _ _ =>
    simp [stmtLeakFree] at h
  | skip | tick _ | mov _ _ | bin _ _ _ _ | frameAddr _ _ | br _ | ret _ => rfl

private def outcomeWorld : Flat.Outcome 64 → Option World
  | .normal st | .branch _ st | .ret _ st => some st.world
  | .stuck | .outOfFuel => none

private theorem exec_world_of_noCalls {ctx : Flat.Ctx 64} :
    ∀ {fuel : Nat} {s : Flat.Stmt} {st : Flat.State 64} {w : World},
      stmtNoCalls s = true → outcomeWorld (Flat.exec ctx fuel s st) = some w → w = st.world
  | 0, _, _, _, _, h => by simp [Flat.exec, outcomeWorld] at h
  | fuel + 1, .seq a b, st, w, hnc, h => by
    simp only [stmtNoCalls, Bool.and_eq_true] at hnc
    simp only [Flat.exec] at h
    cases ha : Flat.exec ctx fuel a st with
    | normal m =>
      rw [ha] at h
      have hm := exec_world_of_noCalls hnc.1 (by rw [ha]; rfl)
      exact (exec_world_of_noCalls hnc.2 h).trans hm
    | branch _ m | ret _ m =>
      rw [ha] at h
      simp only [outcomeWorld, Option.some.injEq] at h; subst h
      exact exec_world_of_noCalls hnc.1 (by rw [ha]; rfl)
    | stuck | outOfFuel => simp [ha, outcomeWorld] at h
  | fuel + 1, .ite c t e, st, w, hnc, h => by
    simp only [stmtNoCalls, Bool.and_eq_true] at hnc
    simp only [Flat.exec] at h
    split at h
    · exact exec_world_of_noCalls hnc.2 h
    · exact exec_world_of_noCalls hnc.1 h
  | fuel + 1, .block b, st, w, hnc, h => by
    simp only [stmtNoCalls] at hnc
    simp only [Flat.exec] at h
    cases hb : Flat.exec ctx fuel b st with
    | branch tag m =>
      have hm := exec_world_of_noCalls hnc (by rw [hb]; rfl)
      cases tag with
      | zero => simp [hb, outcomeWorld] at h; subst h; exact hm
      | succ _ => simp [hb, outcomeWorld] at h; subst h; exact hm
    | normal m | ret _ m =>
      have hm := exec_world_of_noCalls hnc (by rw [hb]; rfl)
      simp [hb, outcomeWorld] at h; subst h; exact hm
    | stuck | outOfFuel => simp [hb, outcomeWorld] at h
  | fuel + 1, .loop b, st, w, hnc, h => by
    have hnc_b : stmtNoCalls b = true := hnc
    simp only [Flat.exec] at h
    cases hb : Flat.exec ctx fuel b st with
    | branch tag m =>
      have hm := exec_world_of_noCalls hnc_b (by rw [hb]; rfl)
      cases tag with
      | zero =>
        rw [hb] at h
        exact (exec_world_of_noCalls hnc h).trans hm
      | succ _ => simp [hb, outcomeWorld] at h; subst h; exact hm
    | normal m | ret _ m =>
      have hm := exec_world_of_noCalls hnc_b (by rw [hb]; rfl)
      simp [hb, outcomeWorld] at h; subst h; exact hm
    | stuck | outOfFuel => simp [hb, outcomeWorld] at h
  | _ + 1, .skip, _, _, _, h | _ + 1, .tick _, _, _, _, h | _ + 1, .mov _ _, _, _, _, h
  | _ + 1, .bin _ _ _ _, _, _, _, h | _ + 1, .frameAddr _ _, _, _, _, h | _ + 1, .br _, _, _, _, h
  | _ + 1, .ret _, _, _, _, h => by
    simp [Flat.exec, Flat.execSimple, outcomeWorld] at h; subst h; rfl
  | _ + 1, .load _ _ _ _, _, _, _, h => by
    simp only [Flat.exec, Flat.execSimple] at h
    split at h
    · simp [outcomeWorld] at h
    · simp only [outcomeWorld] at h; cases h; rfl
  | _ + 1, .store _ _ _ _, _, _, _, h => by
    simp only [Flat.exec, Flat.execSimple] at h
    split at h
    · simp [outcomeWorld] at h
    · simp only [outcomeWorld] at h; cases h; rfl

private theorem reaches_world_of_noCalls {ctx : Flat.Ctx 64} {s : Flat.Stmt} {st st' : Flat.State 64}
    (hnc : stmtNoCalls s = true) (r : Reaches ctx s st st') : st'.world = st.world := by
  obtain ⟨fuel, hf⟩ := r
  exact exec_world_of_noCalls hnc (by rw [hf]; rfl)

private theorem seqs_noCalls : ∀ (ss : List Flat.Stmt),
    (∀ s ∈ ss, stmtNoCalls s = true) → stmtNoCalls (seqs ss) = true
  | [], _ => rfl
  | [s], h => h s (by simp)
  | s :: s' :: ss, h => by
    simp only [seqs, stmtNoCalls, Bool.and_eq_true]
    exact ⟨h s (by simp), seqs_noCalls (s' :: ss) (fun t ht => h t (by simp [ht]))⟩

private theorem wordToBytes_noCalls {wb sz : Nat} {op : Flat.Operand} {dst off : Nat}
    {a₀ a₁ : Alloc} {s : Flat.Stmt} (h : wordToBytes wb sz op dst off a₀ = .ok (s, a₁)) :
    stmtNoCalls s = true := by
  simp only [wordToBytes, freshSlot_ok, M.bind_ok, M.pure_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := h
  refine seqs_noCalls _ fun t ht => ?_
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨_, _, rfl | rfl⟩ := ht <;> rfl

private theorem wordLoop_noCalls {wb count : Nat} {ptrs : List Nat} {body : Flat.Stmt}
    {a₀ a₁ : Alloc} {s : Flat.Stmt} (hb : stmtNoCalls body = true)
    (h : wordLoop wb count ptrs body a₀ = .ok (s, a₁)) : stmtNoCalls s = true := by
  simp only [wordLoop, addWork, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, _, _, ⟨⟩, _, ⟨_, _⟩, hs, _⟩ := h; rw [← hs]
  refine seqs_noCalls _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rfl
  · simp only [stmtNoCalls]
    refine seqs_noCalls _ fun u hu => ?_
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hu
    rcases hu with (((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) <;> first | rfl | exact hb

private theorem zeroBytes_noCalls {wb sz dst off : Nat} {a₀ a₁ : Alloc} {s : Flat.Stmt}
    (h : zeroBytes wb sz dst off a₀ = .ok (s, a₁)) : stmtNoCalls s = true := by
  simp only [zeroBytes] at h
  split at h
  · obtain ⟨rfl, _⟩ := M.pure_ok.1 h
    exact seqs_noCalls _ fun t ht => by simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; rfl
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨d, a', ⟨rfl, rfl⟩, w, a'', _, loop, a''', hwl, hs, _⟩ := h; rw [← hs]
    refine seqs_noCalls _ fun t ht => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
    rcases ht with (rfl | rfl) | ⟨_, _, rfl⟩ <;> first | rfl | exact wordLoop_noCalls rfl hwl

private theorem copyBytes_noCalls {wb sz src soff dst doff : Nat} {a₀ a₁ : Alloc} {s : Flat.Stmt}
    (h : copyBytes wb sz src soff dst doff a₀ = .ok (s, a₁)) : stmtNoCalls s = true := by
  simp only [copyBytes, M.bind_ok, freshSlot_ok] at h
  obtain ⟨_, _, _, h⟩ := h
  split at h
  · obtain ⟨rfl, _⟩ := M.pure_ok.1 h
    exact seqs_noCalls _ fun t ht => by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨_, _, rfl | rfl⟩ := ht <;> rfl
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨s', a'', ⟨rfl, rfl⟩, d', a''', ⟨rfl, rfl⟩, w, a4, _, loop, a5, hwl, hs, _⟩ := h
    rw [← hs]
    refine seqs_noCalls _ fun t ht => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
    rcases ht with (rfl | rfl | rfl) | ⟨_, _, rfl | rfl⟩ <;> first | rfl | exact wordLoop_noCalls rfl hwl

private theorem canonOf_noCalls (w : Width) (s : Scalar) (n : Nat) :
    stmtNoCalls (canonOf w s n) = true := by
  unfold canonOf; split <;> (try rfl); split <;> rfl

private theorem copy_noCalls {width : Width} {ty : Ty} {src : Src} {dest : Dest}
    {a₀ a₁ : Alloc} {s : Flat.Stmt} (h : copy width ty src dest a₀ = .ok (s, a₁)) :
    stmtNoCalls s = true := by
  cases src <;> cases dest <;> simp only [copy] at h
  all_goals try (simp [M.refuse_ok] at h)
  all_goals try (obtain ⟨rfl, _⟩ := M.pure_ok.1 h; rfl)
  all_goals try exact zeroBytes_noCalls h
  all_goals try exact copyBytes_noCalls h
  all_goals try (
    simp only [accessOf, M.bind_ok, M.pure_ok, Prod.mk.injEq] at h
    split at h <;> try simp [M.refuse_ok] at h
    all_goals
      obtain ⟨_, _, hs, _⟩ := h; rw [← hs]
      exact seqs_noCalls _ fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> rfl)
  all_goals try (
    cases h1 : accessOf width.bytes a₀ <;>
      simp [Functor.map, StateT.map, Except.map, h1] at h
    obtain ⟨rfl, _⟩ := h; rfl)
  · simp only [M.bind_ok, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨w, a', _, hacc⟩ := h
    cases h1 : accessOf w a' with
    | error e => simp [Functor.map, StateT.map, Except.map, h1] at hacc
    | ok v =>
      obtain ⟨a, s'⟩ := v
      simp only [Functor.map, StateT.map, Except.map, h1, Except.ok.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, _⟩ := hacc; rfl
  · simp only [M.bind_ok, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨w, a', _, y, a'', _, h3⟩ := h
    cases ty with
    | scalar sc =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 h3
      split <;> simp [stmtNoCalls, canonOf_noCalls]
    | _ => obtain ⟨rfl, _⟩ := M.pure_ok.1 h3; rfl

private theorem resultCodeOf_noCalls {width : Width} {ty : Ty} {rk : ResultClass}
    {dsts : List Nat} {dest : Dest} {a₀ a₁ : Alloc} {s : Flat.Stmt}
    (h : resultCodeOf width ty rk dsts dest a₀ = .ok (s, a₁)) : stmtNoCalls s = true := by
  simp only [resultCodeOf] at h
  split at h
  · split at h
    · exact copy_noCalls h
    · split at h
      · exact wordToBytes_noCalls h
      · obtain ⟨rfl, _⟩ := M.pure_ok.1 h; rfl
  · split at h
    · exact copy_noCalls h
    · split at h
      · simp only [M.bind_ok, M.pure_ok, Prod.mk.injEq] at h
        obtain ⟨l, _, hl, r, _, hr, rfl, _⟩ := h
        simp [stmtNoCalls, wordToBytes_noCalls hl, wordToBytes_noCalls hr]
      · obtain ⟨rfl, _⟩ := M.pure_ok.1 h; rfl
  · obtain ⟨rfl, _⟩ := M.pure_ok.1 h; rfl

private theorem hiddenOf_copyOut_noCalls {scope : Scope} {sig : Sig} {rk : ResultClass}
    {dest : Dest} {a₀ a₁ : Alloc} {h : Hidden}
    (ok : hiddenOf scope sig rk dest a₀ = .ok (h, a₁)) : stmtNoCalls h.copyOut = true := by
  cases rk with
  | none | words _ _ => obtain ⟨rfl, _⟩ := M.pure_ok.1 ok; rfl
  | hidden bytes =>
    simp only [hiddenOf, M.bind_ok, M.pure_ok, Prod.mk.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcpy, rfl, _⟩ := ok
    exact copy_noCalls hcpy

private theorem setAll_slots {w : Nat} (frame : Flat.Frame w) :
    ∀ (ns : List Nat) (vs : List (Word w)) (k : Nat),
      k ∉ ns → (frame.setAll ns vs).slots k = frame.slots k
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | n :: ns, v :: vs, k, hk => by
    simp only [List.mem_cons, not_or] at hk
    rw [Flat.Frame.setAll, setAll_slots _ ns vs k hk.2]; simp [Frame.set_slots, hk.1]

private theorem callStmt_slot_lt {ctx : Flat.Ctx 64} {scope : Scope} {callee : Callee}
    {hw ws : List Flat.Operand} {dsts : List Nat} {a₀ a₁ a₂ : Alloc} {s : Flat.Stmt}
    {fst fst' : Flat.State 64} {k : Nat}
    (hdsts : ∀ d ∈ dsts, a₀.nextSlot ≤ d) (hg : a₀.Grows a₁)
    (hstmt : callStmtOf scope callee hw ws dsts a₁ = .ok (s, a₂))
    (hk : k < a₀.nextSlot) (r : Reaches ctx s fst fst') :
    fst'.frame.slots k = fst.frame.slots k := by
  obtain ⟨fuel, hf⟩ := r
  cases fuel with | zero => simp [Flat.exec] at hf | succ n =>
  cases callee with
  | fn sym | externC sym =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 hstmt
    simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf
    split at hf
    · simp at hf
    · split at hf
      · cases hf
        exact setAll_slots _ _ _ _ (fun hk_mem => absurd (hdsts k hk_mem) (by omega))
      · simp at hf
  | syscall number =>
    obtain ⟨d, hd_ge, rfl⟩ : ∃ d, a₀.nextSlot ≤ d ∧ s = .syscall (.imm number :: ws) d := by
      simp only [callStmtOf] at hstmt
      split at hstmt
      · simp [M.refuse_ok] at hstmt
      · rcases dsts with _ | ⟨d, _ | ⟨e, rest⟩⟩
        · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hstmt
          obtain ⟨d, _, ⟨rfl, _⟩, hs, _⟩ := hstmt
          exact ⟨a₁.nextSlot, hg.slots, hs.symm⟩
        · obtain ⟨rfl, _⟩ := M.pure_ok.1 hstmt
          exact ⟨_, hdsts _ (by simp), rfl⟩
        · simp [M.refuse_ok] at hstmt
    simp only [Flat.exec, Flat.execSimple, Flat.finishCall] at hf
    split at hf
    · simp at hf
    · split at hf
      · cases hf
        exact setAll_slots _ _ _ _ (fun hk_mem => by simp at hk_mem; omega)
      · simp at hf

private theorem maskOf_slot_lt {ctx : Flat.Ctx 64} {width : Width} {ty : Ty} {dsts : List Nat}
    {a₀ : Alloc} {fst fst' : Flat.State 64} {k : Nat}
    (hdsts : ∀ d ∈ dsts, a₀.nextSlot ≤ d) (hk : k < a₀.nextSlot)
    (r : Reaches ctx (maskOf width ty dsts) fst fst') :
    fst'.frame.slots k = fst.frame.slots k := by
  simp only [maskOf] at r
  split at r
  · rename_i r0
    have hne : k ≠ r0 := by have := hdsts r0 (by simp); omega
    simp only [canonOf] at r
    split at r
    · split at r
      · obtain ⟨m, r1, r2⟩ := Reaches.seq_inv r
        obtain ⟨n1, hf1⟩ := r1; obtain ⟨n2, hf2⟩ := r2
        cases n1 with | zero => simp [Flat.exec] at hf1 | succ n1 =>
        cases n2 with | zero => simp [Flat.exec] at hf2 | succ n2 =>
        simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf1 hf2
        rw [← hf2, ← hf1]; simp [Frame.set_slots, hne]
      · obtain ⟨n1, hf1⟩ := r
        cases n1 with | zero => simp [Flat.exec] at hf1 | succ n1 =>
        simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf1
        rw [← hf1]; simp [Frame.set_slots, hne]
    · obtain ⟨n1, hf1⟩ := r
      cases n1 with | zero => simp [Flat.exec] at hf1 | succ n1 =>
      simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf1
      rw [← hf1]
  · obtain ⟨n1, hf1⟩ := r
    cases n1 with | zero => simp [Flat.exec] at hf1 | succ n1 =>
    simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf1
    rw [← hf1]

private theorem freshSlots_ok :
    ∀ (xs : List Nat) {a₀ a₁ : Alloc} {ds : List Nat},
      (xs.mapM fun _ => freshSlot) a₀ = .ok (ds, a₁) →
      ds = (List.range xs.length).map (fun k => a₀.nextSlot + k) ∧
        a₁ = { a₀ with nextSlot := a₀.nextSlot + xs.length }
  | [], a₀, a₁, ds, h => by
    simp only [List.mapM_nil, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | _ :: xs, a₀, a₁, ds, h => by
    simp only [List.mapM_cons, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
    obtain ⟨d, a', ⟨rfl, rfl⟩, ds', a'', hrec, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := freshSlots_ok xs hrec
    refine ⟨?_, by simp; omega⟩
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro k _; omega

private theorem reaches_skip {ctx : Flat.Ctx 64} {st st' : Flat.State 64}
    (r : Reaches ctx .skip st st') : st' = st := by
  obtain ⟨fuel, hf⟩ := r
  cases fuel with | zero => simp [Flat.exec] at hf | succ _ =>
  simp [Flat.exec, Flat.execSimple] at hf; exact hf.symm

private theorem hiddenOf_onlyFresh {ctx : Flat.Ctx 64} {scope : Scope} {sig : Sig}
    {rk : ResultClass} {dest : Dest} {a₀ a₁ : Alloc} {h : Hidden}
    {fst fst' : Flat.State 64}
    (ok : hiddenOf scope sig rk dest a₀ = .ok (h, a₁))
    (r : Reaches ctx h.code fst fst') :
    OnlyFresh a₀ fst fst' := by
  cases rk with
  | none | words _ _ =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 ok
    obtain rfl := reaches_skip r
    exact OnlyFresh.refl _ _
  | hidden bytes =>
    simp only [hiddenOf, M.bind_ok, M.pure_ok, Prod.mk.injEq] at ok
    obtain ⟨⟨c, d, src⟩, a₂, htf, w, a₃, hmd, f, a₄, hfr, cp, a₅, hcpy, rfl, rfl⟩ := ok
    obtain ⟨off, _, _, ha2_ns, ha3_eq, hc, hd, hs⟩ := tempFor_memDest_ok htf hmd
    subst hc; subst hd; subst hs; rw [ha3_eq] at hfr
    obtain ⟨rfl, _⟩ := freshSlot_ok.1 hfr
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd
    obtain ⟨m, r1, r2⟩ := Reaches.seq_inv r
    obtain ⟨n1, hn1⟩ := r1; obtain ⟨n2, hn2⟩ := r2
    cases n1 with | zero => simp [Flat.exec] at hn1 | succ _ =>
    cases n2 with | zero => simp [Flat.exec] at hn2 | succ _ =>
    simp only [Flat.exec, Flat.execSimple] at hn1 hn2
    cases hn2; cases hn1
    exact ⟨fun k hk => by
      simp [Frame.set_slots, show k ≠ a₂.nextSlot by omega, show k ≠ a₀.nextSlot by omega],
      rfl, rfl, rfl, rfl⟩

private def isExtern : Callee → Bool
  | .externC _ => true
  | _ => false

private theorem match_extern_eq (callee : Callee) :
    (callee matches .externC _) = isExtern callee := by
  cases callee <;> rfl

private theorem call_hanswers {run : Run .w64} {scope : Scope} {callee : Callee}
    {sig : Sig} {args : List Atom} {conv : Convention} {a₄ a₅ a₆ : Alloc}
    {hidden : Hidden} {words : List Flat.Operand} {dsts : List Nat} {callStmt : Flat.Stmt}
    {fst₂ : Flat.State 64} {bytes : Nat}
    (hcallees : Callees run (.call callee sig args))
    (hconv : Convention.ofSig .w64 sig = .ok conv)
    (hres_cls : conv.result = .hidden bytes)
    (hdstsEq : dsts = (List.range conv.resultWords).map (fun k => a₄.nextSlot + k))
    (hstmt : callStmtOf scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (passed : List Val) (r : CallResult)
    (input : CallInput run sig conv passed
      ((hidden.words.map fun op => (op.eval fst₂.frame).toNat) ++
        words.map fun op => (op.eval fst₂.frame).toNat) fst₂.mem)
    (core : run.core.call callee sig passed fst₂.world = some r) :
    StmtAnswers run sig conv passed
      ((hidden.words.map fun op => (op.eval fst₂.frame).toNat) ++
        words.map fun op => (op.eval fst₂.frame).toNat) callStmt dsts fst₂ r := by
  have opsBV : ∀ ops : List Flat.Operand,
      (ops.map fun op => (op.eval fst₂.frame).toNat).map (BitVec.ofNat Width.w64.bits) =
        ops.map fun x => x.eval fst₂.frame :=
    fun ops => by simp only [List.map_map, Function.comp_def, Width.w64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have dstsLen : dsts.length = conv.resultWords := by rw [hdstsEq, List.length_map, List.length_range]
  cases callee with
  | fn sym =>
    obtain ⟨rfl, -⟩ := M.pure_ok.1 hstmt
    obtain ⟨convOk, bounded, view, free⟩ := input
    obtain ⟨out, env, rep⟩ :=
      hcallees.fns sym sig (by simp [callSites]) conv convOk passed fst₂.world r _ fst₂.mem
        bounded view free core
    have rawLen : out.results.length = conv.resultWords :=
      (List.length_map _).symm.trans (resultRepresents_length rep.result)
    have len : out.results.length = dsts.length := rawLen.trans dstsLen.symm
    have env' : run.flat.env sym fst₂.world
        ((hidden.words.map fun x => x.eval fst₂.frame) ++ words.map fun x => x.eval fst₂.frame) fst₂.mem = some out := by
      rw [List.map_append, opsBV, opsBV] at env; exact env
    have htake : List.take conv.result.wordCount out.results = out.results :=
      List.take_of_length_le (Nat.le_of_eq rawLen)
    exact ⟨out, out, ⟨1, by
      simp only [Flat.exec, Flat.execSimple, Flat.finishCall, List.map_append]
      erw [env']; simp [len]⟩, len,
      rep, rfl, rfl, by
        simpa only [Convention.resultWords, htake] using
          ⟨rfl, fun _ _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩⟩
  | externC sym =>
    obtain ⟨rfl, -⟩ := M.pure_ok.1 hstmt
    obtain ⟨convOk, bounded, view, free⟩ := input
    obtain ⟨out, ⟨raw, env, rfl⟩, rep⟩ :=
      hcallees.externs sym sig (by simp [externSites]) conv convOk passed fst₂.world r _ fst₂.mem
        bounded view free core
    have cut := cutTo_cutResults sig raw.results
    have rawLen : raw.results.length = conv.resultWords :=
      cut.1.trans ((List.length_map _).symm.trans (resultRepresents_length rep.result))
    have len : raw.results.length = dsts.length := rawLen.trans dstsLen.symm
    have env' : run.flat.env sym fst₂.world
        ((hidden.words.map fun x => x.eval fst₂.frame) ++ words.map fun x => x.eval fst₂.frame) fst₂.mem = some raw := by
      rw [List.map_append, opsBV, opsBV] at env; exact env
    exact ⟨raw, _, ⟨1, by
      simp only [Flat.exec, Flat.execSimple, Flat.finishCall, List.map_append]
      erw [env']; simp [len]⟩, len,
      rep, rfl, rfl, by rw [List.take_of_length_le (Nat.le_of_eq rawLen)]; exact cut⟩
  | syscall number =>
    simp only [callStmtOf] at hstmt
    split at hstmt
    · simp [M.refuse_ok] at hstmt
    · have short : dsts.length ≤ 1 := by
        rcases dsts with _ | ⟨d, _ | ⟨e, rest⟩⟩ <;> simp at * <;> simp [M.refuse_ok] at hstmt
      rcases (syscall_result (by simpa [hdstsEq] using short) core hconv).2 with ⟨h, -⟩ | ⟨_, -, h, -⟩ <;>
        simp [h] at hres_cls

private theorem call_hidden_copyReady {run : Run .w64} {scope : Scope} {callee : Callee}
    {sig : Sig} {args : List Atom} {low : Lowered} {chk : Checked} {st st' : Core.State}
    {fst₀ fst₁ fst₂ fst₃ : Flat.State Width.w64.bits} {conv : Convention} {a₃ a₄ a₅ a₆ : Alloc}
    {argCode callStmt : Flat.Stmt} {words : List Flat.Operand} {hidden : Hidden}
    {dsts : List Nat} {vals passed : List Val} {r_core : CallResult} {bytes : Nat}
    {c : Flat.Stmt} {d : Dest} {w : Nat × Nat} {f : Nat} {a₂ a₂' a₃' : Alloc}
    (hbefore : Before run low chk (.call callee sig args) st fst₀)
    (hconv : Convention.ofSig .w64 sig = .ok conv)
    (hres_cls : conv.result = .hidden bytes)
    {cCall : Bool} (hcCall : cCall = isExtern callee)
    (hargs : argsWords scope cCall conv.params args low.before = .ok ((argCode, words), a₃))
    (htf : tempFor .w64 sig.result a₃ = .ok ((c, d, .mem a₃.nextSlot 0), a₂))
    (hmd : memDest d "a hidden result" a₂ = .ok (w, a₂'))
    (hfr : freshSlot a₂' = .ok (f, a₃'))
    (hhid : hiddenOf scope sig conv.result low.dest a₃ = .ok (hidden, a₄))
    (hdstsM : (List.range conv.resultWords).mapM (fun _ => freshSlot) a₄ = .ok (dsts, a₅))
    (hstmt : callStmtOf scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (hfit₄ : a₄.dataMax ≤ run.dataBytes)
    (hlow_scope : low.scope = scope)
    (hvals : args.mapM (Atom.eval .w64 st.cells) = some vals)
    (hpass : st.passArgs sig.params vals = some passed)
    (hcall : run.core.call callee sig passed st.world = some r_core)
    (hwb : st.writeBack sig.params vals r_core.finals = some st')
    (r_arg : Reaches run.flat argCode { fst₀ with cost := fst₀.cost + 1 } fst₁)
    (r_hid : Reaches run.flat hidden.code fst₁ fst₂)
    (r_call : Reaches run.flat callStmt fst₂ fst₃) :
    CopyReady (width := .w64) (homeIn run scope) a₃ a₃' fst₃ sig.result r_core.result (.mem a₃.nextSlot 0) low.dest := by
  subst hlow_scope; subst hcCall
  obtain ⟨tyEq, checked⟩ := typed_call hbefore.typed
  obtain ⟨paramsOk, clsOk⟩ := ofSig_parts hconv
  obtain ⟨noRef, shape⟩ := ofTy_ok clsOk
  have sw := hbefore.inv.scopeWidth
  have growsArgs := grows_argsWords _ _ _ _ _ _ _ hargs
  have growsHid := grows_hiddenOf low.scope sig conv.result low.dest _ _ _ hhid
  have growsStmt := grows_callStmtOf low.scope callee hidden.words words dsts _ _ _ hstmt
  have start := hbefore.start tyEq
  have sound := (hbefore.sound _ (visits_self run.core _ st)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hvals] at sound
  obtain ⟨f₁', ra', fresh₁, below₁, holds₁⟩ :=
    argsWords_holds ⟨start.inv, ⟨chk.ctx, hbefore.agrees, checked⟩, ⟨0, paramsOk⟩, hvals⟩ hargs
  have eq₁ := reaches_det rfl r_arg ra'; subst eq₁
  have inv₁ := (fresh₁.inv start.inv).realloc (start.inv.allocated.grow growsArgs)
  have fresh₂ := hiddenOf_onlyFresh hhid r_hid
  have hiddenW := hiddenWords_of_hiddenOf hconv inv₁
    (by have := growsStmt.size; have := growsHid.size; have := hbefore.fits
        have := growsHid.fit (growsArgs.fit hbefore.inv.allocated.top); simp at *; omega)
    hhid r_hid fresh₂.mem
  obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ hdstsM
  simp only [List.length_range] at dstsEq
  have hdsts_nodup : dsts.Nodup := by
    rw [dstsEq]
    exact List.Pairwise.map (fun x => a₄.nextSlot + x) (fun _ _ h e => h (Nat.add_left_cancel e)) List.nodup_range
  have hdsts_ge : ∀ d ∈ dsts, a₄.nextSlot ≤ d := fun d hd => by
    rw [dstsEq] at hd; simp at hd; omega
  simp only [hiddenOf, sw, hres_cls, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hhid
  obtain ⟨⟨c₁, d₁, src₁⟩, a₂₁, htf₁, w₁, a₂₁', hmd₁, f₁, a₃₁', hfr₁, cp₁, a₅₁, hcpy₁, rfl, ha4_eq⟩ := hhid
  rw [htf] at htf₁; obtain ⟨rfl, rfl⟩ := Except.ok.inj htf₁
  rw [hmd] at hmd₁; obtain ⟨rfl, rfl⟩ := Except.ok.inj hmd₁
  rw [hfr] at hfr₁; obtain ⟨rfl, rfl⟩ := Except.ok.inj hfr₁
  obtain ⟨off, hoff_le, hsz, ha2_ns, ha2'_eq, hc_eq, hd_eq, _⟩ := tempFor_memDest_ok htf hmd
  subst hc_eq; subst hd_eq; rw [ha2'_eq] at hfr
  obtain ⟨rfl, ha3'_eq⟩ := freshSlot_ok.1 hfr
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd
  have ha2_top : a₂.dataTop ≤ a₄.dataTop := by
    have hg2 := grows_freshSlot a₂ a₂.nextSlot a₃' hfr
    dsimp only at hcpy₁
    have hg3 := grows_copy .w64 sig.result (.mem a₃.nextSlot 0) low.dest a₃' cp₁ a₅₁ hcpy₁
    exact Nat.le_trans hg2.top (Nat.le_trans hg3.top (by rw [← ha4_eq]; exact Nat.le_refl _))
  have hfit₃ : a₃.dataMax ≤ run.dataBytes := Nat.le_trans growsHid.size hfit₄
  have hbytes_eq : bytes = sig.result.size .w64 := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hres_cls] at h; exact h
  have hbig : 2 * Width.w64.bytes < sig.result.size .w64 := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | simp [hres_cls] at h | exact h
  have hmod : run.dataAddr + off < 2 ^ 64 := by
    have hbe := inv₁.runOk.blockEnd; simp only [Width.w64] at hbe
    have := growsHid.fit (growsArgs.fit hbefore.inv.allocated.top); omega
  have hw_eval : (Flat.Operand.slot a₂.nextSlot).eval fst₂.frame = BitVec.ofNat Width.w64.bits (run.dataAddr + off) ∧
      (fst₂.frame.slots a₃.nextSlot).toNat = run.dataAddr + off := by
    obtain ⟨m, rm1, rm2⟩ := Reaches.seq_inv r_hid
    obtain ⟨n1, hn1⟩ := rm1; obtain ⟨n2, hn2⟩ := rm2
    cases n1 with | zero => simp [Flat.exec] at hn1 | succ n1 =>
    cases n2 with | zero => simp [Flat.exec] at hn2 | succ n2 =>
    simp only [Flat.exec, Flat.execSimple] at hn1 hn2
    cases hn2; cases hn1
    simp only [Flat.Operand.eval, Frame.set_slots, inv₁.dataAddr, Flat.BinOp.eval, Width.w64,
      show a₂.nextSlot ≠ a₃.nextSlot by omega, ↓reduceIte]
    exact ⟨by erw [BitVec.add_zero],
      by erw [BitVec.add_zero]; simp [Nat.mod_eq_of_lt hmod]⟩
  have hws_eq : List.map (fun op => BitVec.toNat (Flat.Operand.eval fst₂.frame op)) words =
      List.map (fun op => BitVec.toNat (Flat.Operand.eval fst₁.frame op)) words :=
    List.map_congr_left (fun op hop => congrArg BitVec.toNat (fresh₂.operand (below₁ op hop)))
  have holds₁' : ArgsHold .w64 (homeIn run low.scope) (isExtern callee) conv.params sig.params vals
      (List.map (fun op => BitVec.toNat (Flat.Operand.eval fst₂.frame op)) words) := by
    rw [hws_eq]; exact holds₁
  obtain ⟨f₃', rc', inv₃, _, slots₃, bytes₃, _, resRep, cut⟩ :=
    call_step
      ⟨fresh₂.inv inv₁, hfit₃, hconv, holds₁',
        hiddenW, fun S mem a h => by
        simp only [List.map_cons, List.map_nil, List.cons_append, hiddenSpan, hres_cls,
          Option.toList_some, List.mem_singleton] at mem
        have hmem_addr : BitVec.toNat (Flat.Operand.eval fst₂.frame (Flat.Operand.slot a₂.nextSlot)) =
            run.dataAddr + off := by
          erw [hw_eval.1, BitVec.toNat_ofNat]; simp [Width.w64, Nat.mod_eq_of_lt hmod]
        rw [mem] at h; erw [hmem_addr] at h
        simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
        have := hbytes_eq
        have := growsHid.fit (growsArgs.fit hbefore.inv.allocated.top); omega, sound.2⟩
      ⟨⟨passed, (State.addSteps_passArgs (st := st) (d := 1) _ _).trans hpass, hcall⟩,
        (State.addSteps_writeBack (d := 1) st _ _ _).trans (by rw [hwb]; rfl)⟩
      ⟨hdsts_nodup, fun d hd => Nat.le_trans growsHid.slots (hdsts_ge d hd)⟩
      (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw <;>
          (obtain ⟨op, -, rfl⟩ := List.mem_map.1 hw; exact (op.eval _).isLt))
      (fun p input core => call_hanswers hbefore.callees hconv hres_cls dstsEq hstmt p r_core input core)
      (st.steps + 1) rfl
  have eq₃ := reaches_det rfl r_call rc'; subst eq₃
  have keepsT : Sim.Keeps run low.scope low.before none .none { fst₀ with cost := fst₀.cost + 1 } fst₃ :=
    ⟨fun n lt _ _ => by
      have := growsArgs.slots; have := growsHid.slots
      rw [slots₃ n fun h => by have := hdsts_ge n h; omega, fresh₂.slots n (by omega), fresh₁.slots n lt],
      fun a lo hi cells _ => by
      rw [bytes₃ a lo (by have := growsArgs.top; omega) cells, fresh₂.mem, fresh₁.mem]⟩
  obtain ⟨destOk₃, _⟩ := start.dest.keep keepsT growsArgs
  have ready : StoreReady run low.scope a₃ { st' with world := r_core.world, steps := st.steps + 1 } fst₃ sig.result low.dest :=
    ⟨inv₃, destOk₃, by omega⟩
  unfold resultRepresents at resRep
  rw [hres_cls] at resRep
  simp only [List.map_cons, hw_eval.1, Nat.mod_eq_of_lt hmod, List.cons_append] at resRep
  split at resRep; case h_2 => simp at resRep
  next bs addr rest enc eq =>
    obtain ⟨rfl, -⟩ := List.cons.inj eq
    simp only [Bool.and_eq_true, beq_iff_eq] at resRep
    have blen := (Layout.roundTrip .w64 _ _ _ enc).1
    have t₀Same : fst₃.frame.slots a₃.nextSlot = fst₂.frame.slots a₃.nextSlot :=
      slots₃ a₃.nextSlot fun h => by
        have hg := (grows_copy .w64 sig.result (.mem a₃.nextSlot 0) low.dest a₃' cp₁ a₅₁ hcpy₁).slots
        have : a₃'.nextSlot = a₂.nextSlot + 1 := by rw [ha3'_eq]
        have := hdsts_ge a₃.nextSlot h; have := ha2_ns; rw [ha4_eq] at hg; omega
    have blockEnd := inv₃.runOk.blockEnd
    have hread_le : run.dataAddr + off + bs.length ≤ run.dataAddr + run.dataBytes := by
      have := growsStmt.size; have := growsHid.size; have := hbefore.fits
      have := growsHid.fit (growsArgs.fit hbefore.inv.allocated.top); simp at *; omega
    obtain ⟨readable, -⟩ :=
      frame_access inv₃.regions (mem := fst₃.mem) (addr := run.dataAddr + off) (len := bs.length)
        (by omega) hread_le
    exact
      { grows := by rw [ha3'_eq]; simp; omega
        holds := ⟨bs, Ty.encodeIn_eq .w64 _ _ noRef _ ▸ enc,
          fun _ => by
            have hsv : BitVec.toNat (fst₃.frame.slots a₃.nextSlot) = run.dataAddr + off := by
              rw [t₀Same, hw_eval.2]
            rw [hsv]
            have := blockEnd; have := growsHid.fit (growsArgs.fit hbefore.inv.allocated.top)
            simp only [Width.w64] at *; omega,
          by erw [t₀Same, hw_eval.2]; exact readable,
          by
            have hres := resRep.2
            erw [hw_eval.1] at hres
            simp only [Width.w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod] at hres
            erw [t₀Same, hw_eval.2]; exact hres⟩
        srcBelow := by simp [srcSlots, ha3'_eq, ha2_ns]; omega
        destBelow := fun n h => Nat.lt_of_lt_of_le (ready.dest.reads n h) (by rw [ha3'_eq]; simp; omega)
        fits := ready.dest.fits
        room := fun b p h pos => by have r := ready; rw [h] at r; exact DestOk.room r pos
        pairApart := ⟨nofun, nofun, fun _ _ _ _ h₂ _ => by
          have fits := ready.dest.fits; rw [h₂] at fits
          have wide := destFits_pair fits noRef
          cases hty : sig.result with
          | scalar s =>
            simp [hty, Lower.Ty.isWide, Ty.size, Ty.shape, Width.bytes, Width.w64] at wide hbig
            cases s <;> simp [Scalar.bytes, Width.bytes, Width.w64] at wide hbig
          | _ => simp [hty, Lower.Ty.isWide] at wide⟩
        memApart := fun a o b p hs hd => by
          cases hs; have pos : 0 < sig.result.size .w64 := by omega
          obtain ⟨lo', hi', -⟩ := ready.dest.fresh.2 _ (by rw [hd]; rfl) _ rfl pos
          have hea : effectiveAddr (fst₃.frame.slots b) p = (fst₃.frame.slots b).toNat + p :=
            effectiveAddr_ofNat (ready.dest.noWrap b p hd pos) rfl
          dsimp only at lo' hi'
          rw [hea] at lo' hi'; erw [t₀Same, hw_eval.2]; omega }

private theorem call_hidden_out_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {scope : Scope} {a₃ a₄ a₅ a₆ a₇ : Alloc} {st₁ st₂ st₁' st₂' : Core.State}
    {low : Lowered} {chk : Checked} {fst₁ fst₂ : Flat.State 64}
    {callee : Callee} {sig : Sig} {args : List Atom} {conv : Convention}
    {argCode callStmt resultCode : Flat.Stmt} {words : List Flat.Operand}
    {hidden : Hidden} {dsts : List Nat} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {r₁_core r₂_core : CallResult}
    {f₁₁ f₁₂ f₁₃ f₁₄ f₁₅ fst₁_fin f₂₁ f₂₂ f₂₃ f₂₄ f₂₅ fst₂_fin : Flat.State 64}
    (hlow_scope : low.scope = scope)
    (hdata_eq : run₁.dataAddr = run₂.dataAddr)
    (hconv : Convention.ofSig .w64 sig = .ok conv)
    {cCall : Bool} (hcCall : cCall = isExtern callee)
    (hargs : argsWords scope cCall conv.params args low.before = .ok ((argCode, words), a₃))
    (hhid : hiddenOf scope sig conv.result low.dest a₃ = .ok (hidden, a₄))
    (hdstsM : (List.range conv.resultWords).mapM (fun _ => freshSlot) a₄ = .ok (dsts, a₅))
    (hstmt : callStmtOf scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (hres : resultCodeOf .w64 sig.result conv.result dsts hidden.dest a₆ = .ok (resultCode, a₇))
    (ha₇ : a₇ = low.after)
    (b₁ : Before run₁ low chk (.call callee sig args) st₁ fst₁)
    (b₂ : Before run₂ low chk (.call callee sig args) st₂ fst₂)
    (hv₁ : args.mapM (Atom.eval .w64 st₁.cells) = some vals₁)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hc₁ : run₁.core.call callee sig passed₁ st₁.world = some r₁_core)
    (hwb₁ : st₁.writeBack sig.params vals₁ r₁_core.finals = some st₁')
    (hv₂ : args.mapM (Atom.eval .w64 st₂.cells) = some vals₂)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂)
    (hc₂ : run₂.core.call callee sig passed₂ st₂.world = some r₂_core)
    (hwb₂ : st₂.writeBack sig.params vals₂ r₂_core.finals = some st₂')
    (fresh₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } f₁₁)
    (fresh₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } f₂₁)
    (fresh₁' : OnlyFresh a₃ f₁₁ f₁₂) (fresh₂' : OnlyFresh a₃ f₂₁ f₂₂)
    (hdest₃ : DestAgree a₃ low.dest f₁₁ f₂₁)
    (r_arg₁ : Reaches lctx₁.ctx argCode { fst₁ with cost := fst₁.cost + 1 } f₁₁)
    (r_hid₁ : Reaches lctx₁.ctx hidden.code f₁₁ f₁₂)
    (r_call₁ : Reaches lctx₁.ctx callStmt f₁₂ f₁₃)
    (r_mask₁ : Reaches lctx₁.ctx (maskOf .w64 sig.result dsts) f₁₃ f₁₄)
    (r_res₁ : Reaches lctx₁.ctx resultCode f₁₄ f₁₅)
    (r_out₁ : Reaches lctx₁.ctx hidden.copyOut f₁₅ fst₁_fin)
    (r_arg₂ : Reaches lctx₂.ctx argCode { fst₂ with cost := fst₂.cost + 1 } f₂₁)
    (r_hid₂ : Reaches lctx₂.ctx hidden.code f₂₁ f₂₂)
    (r_call₂ : Reaches lctx₂.ctx callStmt f₂₂ f₂₃)
    (r_mask₂ : Reaches lctx₂.ctx (maskOf .w64 sig.result dsts) f₂₃ f₂₄)
    (r_res₂ : Reaches lctx₂.ctx resultCode f₂₄ f₂₅)
    (r_out₂ : Reaches lctx₂.ctx hidden.copyOut f₂₅ fst₂_fin)
    (hctx₁ : lctx₁.ctx = run₁.flat) (hctx₂ : lctx₂.ctx = run₂.flat) :
    PairReaches lctx₁ lctx₂ hidden.copyOut f₁₅ f₂₅ fst₁_fin fst₂_fin := by
  subst hlow_scope; subst hcCall; subst ha₇
  have sw := b₁.inv.scopeWidth
  have growsArgs := grows_argsWords _ _ _ _ _ _ _ hargs
  have growsHid := grows_hiddenOf low.scope sig conv.result low.dest _ _ _ hhid
  obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ hdstsM
  have growsDsts := Alloc.Grows.bump a₄ (List.range conv.resultWords).length
  have hdsts_ge : ∀ d ∈ dsts, a₄.nextSlot ≤ d := fun d hd => by
    rw [dstsEq] at hd; simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨k, _, rfl⟩ := hd; omega
  have growsStmt := grows_callStmtOf low.scope callee hidden.words words dsts _ _ _ hstmt
  have growsRes := grows_resultCodeOf .w64 sig.result conv.result dsts hidden.dest _ _ _ hres
  cases hcr : conv.result with
  | none | words _ _ =>
    simp only [hiddenOf, hcr, M.pure_ok, Prod.mk.injEq] at hhid
    obtain ⟨rfl, rfl⟩ := hhid
    exact PairReaches.of_leakFree rfl r_out₁ r_out₂
  | hidden bytes =>
    have hres_skip : resultCode = .skip := by
      rw [hcr] at hres; exact (M.pure_ok.1 hres).1.symm
    have hmask_skip : maskOf .w64 sig.result dsts = .skip := by
      obtain ⟨_, clsOk⟩ := ofSig_parts hconv
      have hbig : 2 * Width.w64.bytes < sig.result.size .w64 := by
        rcases (ofTy_ok clsOk).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
          first | (rw [hcr] at h; simp at h) | exact h
      cases hty : sig.result <;> simp [maskOf]
      case scalar s =>
        have : s.bytes .w64 ≤ 2 * Width.w64.bytes := by cases s <;> decide
        simp [hty, Ty.size, Ty.shape] at hbig; omega
    have e₁₃₅ : f₁₅ = f₁₃ :=
      (reaches_skip (by rw [hres_skip] at r_res₁; exact r_res₁)).trans
        (reaches_skip (by rw [hmask_skip] at r_mask₁; exact r_mask₁))
    have e₂₃₅ : f₂₅ = f₂₃ :=
      (reaches_skip (by rw [hres_skip] at r_res₂; exact r_res₂)).trans
        (reaches_skip (by rw [hmask_skip] at r_mask₂; exact r_mask₂))
    have hhid' := hhid
    simp only [hiddenOf, sw, hcr, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hhid'
    obtain ⟨⟨c, d, src⟩, a₂, htf, w, a₂', hmd, f, a₃', hfr, cp, a₅', hcpy, rfl, ha4_eq⟩ := hhid'
    obtain ⟨off, _, _, ha2_ns, ha2'_eq, hc_eq, hd_eq, _⟩ := tempFor_memDest_ok htf hmd
    subst hc_eq; subst hd_eq; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd
    have hslot_eq : f₁₅.frame.slots a₃.nextSlot = f₂₅.frame.slots a₃.nextSlot := by
      have hlt4 : a₃.nextSlot < a₄.nextSlot := by
        obtain ⟨_, ha3'_eq⟩ := freshSlot_ok.1 hfr
        dsimp only at hcpy
        have := (grows_copy .w64 sig.result src low.dest a₃' cp a₅' hcpy).slots
        have : a₂.nextSlot < a₃'.nextSlot := by rw [ha3'_eq]; simp
        rw [← ha4_eq]; omega
      rw [e₁₃₅, e₂₃₅, callStmt_slot_lt hdsts_ge growsDsts hstmt hlt4 r_call₁,
        callStmt_slot_lt hdsts_ge growsDsts hstmt hlt4 r_call₂]
      obtain ⟨m₁, rm₁₁, rm₁₂⟩ := Reaches.seq_inv r_hid₁
      obtain ⟨m₂, rm₂₁, rm₂₂⟩ := Reaches.seq_inv r_hid₂
      obtain ⟨n₁₁, hn₁₁⟩ := rm₁₁; obtain ⟨n₁₂, hn₁₂⟩ := rm₁₂
      obtain ⟨n₂₁, hn₂₁⟩ := rm₂₁; obtain ⟨n₂₂, hn₂₂⟩ := rm₂₂
      cases n₁₁ with | zero => simp [Flat.exec] at hn₁₁ | succ _ =>
      cases n₁₂ with | zero => simp [Flat.exec] at hn₁₂ | succ _ =>
      cases n₂₁ with | zero => simp [Flat.exec] at hn₂₁ | succ _ =>
      cases n₂₂ with | zero => simp [Flat.exec] at hn₂₂ | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hn₁₁ hn₁₂ hn₂₁ hn₂₂
      cases hn₁₂; cases hn₁₁; cases hn₂₂; cases hn₂₁
      simp [Frame.set_slots, show a₂.nextSlot ≠ a₃.nextSlot by omega,
        fresh₁.dataAddr, fresh₂.dataAddr, b₁.inv.dataAddr, b₂.inv.dataAddr, hdata_eq]
    have hdest₅ : DestAgree a₃ low.dest f₁₅ f₂₅ := fun a o hmem => by
      obtain ⟨heq, hlt⟩ := hdest₃ a o hmem
      have hlt4 : a < a₄.nextSlot := Nat.lt_of_lt_of_le hlt growsHid.slots
      rw [e₁₃₅, e₂₃₅, callStmt_slot_lt hdsts_ge growsDsts hstmt hlt4 r_call₁,
        callStmt_slot_lt hdsts_ge growsDsts hstmt hlt4 r_call₂,
        fresh₁'.slots a hlt, fresh₂'.slots a hlt, heq]
      exact ⟨rfl, hlt⟩
    refine hiddenCopyOut_pairReaches (run₁ := run₁) (run₂ := run₂) (r₁_core := r₁_core)
      (r₂_core := r₂_core) sw hhid hslot_eq hdest₅ ?_ r_out₁ r_out₂
    intro bytes' a₂_ h₂ a₃'_ c_ d_ w_ f_ hcr' htf_ hmd_ hfr_
    rw [hcr] at hcr'; cases hcr'
    rw [e₁₃₅, e₂₃₅]
    have hfit₁' : a₄.dataMax ≤ run₁.dataBytes := by
      have := growsDsts.size; have := growsStmt.size; have := growsRes.size; have := b₁.fits; omega
    have hfit₂' : a₄.dataMax ≤ run₂.dataBytes := by
      have := growsDsts.size; have := growsStmt.size; have := growsRes.size; have := b₂.fits; omega
    exact ⟨call_hidden_copyReady b₁ hconv hcr (by cases callee <;> rfl) hargs (sw ▸ htf_) hmd_ hfr_ hhid hdstsM hstmt hfit₁'
        rfl hv₁ hp₁ hc₁ hwb₁ (hctx₁ ▸ r_arg₁) (hctx₁ ▸ r_hid₁) (hctx₁ ▸ r_call₁),
      call_hidden_copyReady b₂ hconv hcr (by cases callee <;> rfl) hargs (sw ▸ htf_) hmd_ hfr_ hhid hdstsM hstmt hfit₂'
        rfl hv₂ hp₂ hc₂ hwb₂ (hctx₂ ▸ r_arg₂) (hctx₂ ▸ r_hid₂) (hctx₂ ▸ r_call₂)⟩

private theorem eval_call_some {core : Core.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {st : Core.State} {out : Core.Outcome} (hw : core.width = .w64)
    (ev : Exp.eval core (.call callee sig args) st = some out) :
    ∃ vals passed r st',
      args.mapM (Atom.eval .w64 st.cells) = some vals ∧
      st.passArgs sig.params vals = some passed ∧
      core.call callee sig passed st.world = some r ∧
      st.writeBack sig.params vals r.finals = some st' ∧
      out = .value r.result { st' with world := r.world, steps := st.steps + 1 } := by
  simp only [Exp.eval, hw] at ev
  match h1 : args.mapM (Atom.eval .w64 st.cells) with
  | none => simp [h1] at ev
  | some vals =>
    match h2 : st.passArgs sig.params vals with
    | none => simp [h1, h2] at ev
    | some passed =>
      match h3 : core.call callee sig passed st.world with
      | none => simp [h1, h2, h3] at ev
      | some r =>
        simp only [h1, h2, h3] at ev
        obtain ⟨st', hwb, rfl⟩ := Option.map_eq_some_iff.1 ev
        exact ⟨vals, passed, r, st', by first | rfl | exact h1, by first | rfl | exact h2, by first | rfl | exact h3, hwb, rfl⟩

private theorem call_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {cells : List LabelCheck.Cell}
    {scope : Scope} {a₀ : Alloc} {st₁ st₂ : Core.State} {low : Lowered} {chk : Checked}
    {fst₁ fst₂ : Flat.State 64} {callee : Callee} {sig : Sig} {args : List Atom}
    {lscope : LabelCheck.Scope} {out : LabelCheck.Out} {out₁ out₂ : Core.Outcome}
    {ans₁ ans₂ : Flat.Outcome 64}
    (hscope : low.scope = scope) (ha₀ : low.before = a₀)
    (hctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call callee sig args))
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.call callee sig args) st₁ fst₁)
    (b₂ : Before run₂ low chk (.call callee sig args) st₂ fst₂)
    (hdest : DestAgree a₀ low.dest fst₁ fst₂)
    (typed₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ (.call callee sig args) st₁,
      TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x)
    (typed₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ (.call callee sig args) st₂,
      TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x)
    (hlscope : lscope.labels = lctx₁.labels)
    (hchk : LabelCheck.ctCheck lscope cells false (.call callee sig args) = .ok out)
    (ev₁ : Exp.eval run₁.core (.call callee sig args) st₁ = some out₁)
    (ev₂ : Exp.eval run₂.core (.call callee sig args) st₂ = some out₂)
    (e₁ : Ends lctx₁.ctx low.code fst₁ ans₁) (e₂ : Ends lctx₂.ctx low.code fst₂ ans₂) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂ ans₁ ans₂ := by
  subst hscope; subst ha₀
  have sw := b₁.inv.scopeWidth
  obtain ⟨callCode, a₁, callOk, codeEq, ha₁⟩ := by
    simpa only [lowerExp_call, M.bind_ok, M.pure_ok] using b₁.lowered
  delta Millipede.Lower.lowerCall at callOk; rw [sw] at callOk
  cases convOk : Convention.ofSig .w64 sig with
  | error e => simp [convOk, M.bind_ok, M.refuse_ok] at callOk
  | ok conv =>
    simp only [convOk, M.bind_ok, M.pure_ok] at callOk
    obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨argCode, words⟩, a₃, argsOk, hidden, a₄, hidOk, dsts, a₅, dstsM,
      callStmt, a₆, stmtOk, resultCode, a₇, resOk, rfl, ha₇⟩ := callOk
    obtain ⟨dstsEq, rfl⟩ := freshSlots_ok _ dstsM
    have growsDsts := Alloc.Grows.bump a₄ (List.range conv.resultWords).length
    have hdsts_ge : ∀ d ∈ dsts, a₄.nextSlot ≤ d := fun d hd => by
      rw [dstsEq] at hd; simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨k, _, rfl⟩ := hd; omega
    obtain ⟨vals₁, passed₁, r₁_core, st₁', hv₁, hp₁, hc₁, hwb₁, rfl⟩ :=
      eval_call_some b₁.inv.runOk.coreWidth ev₁
    obtain ⟨vals₂, passed₂, r₂_core, st₂', hv₂, hp₂, hc₂, hwb₂, rfl⟩ :=
      eval_call_some b₂.inv.runOk.coreWidth ev₂
    obtain ⟨f₁_fin, hsim₁⟩ := call_sim .w64 callee sig args run₁ low chk st₁ fst₁ _ b₁ ev₁
    obtain ⟨f₂_fin, hsim₂⟩ := call_sim .w64 callee sig args run₂ low chk st₂ fst₂ _ b₂ ev₂
    cases hfx₁ : Flat.exec run₁.flat f₁_fin low.code fst₁ with
    | stuck | outOfFuel => rw [hfx₁] at hsim₁; cases hsim₁
    | ret _ _ => rw [hfx₁] at hsim₁; obtain ⟨_, hsig, -⟩ := hsim₁; cases hsig
    | branch _ _ => rw [hfx₁] at hsim₁; obtain ⟨_, hsig | hsig, -⟩ := hsim₁ <;> cases hsig.1
    | normal fst₁_fin =>
      cases hfx₂ : Flat.exec run₂.flat f₂_fin low.code fst₂ with
      | stuck | outOfFuel => rw [hfx₂] at hsim₂; cases hsim₂
      | ret _ _ => rw [hfx₂] at hsim₂; obtain ⟨_, hsig, -⟩ := hsim₂; cases hsig
      | branch _ _ => rw [hfx₂] at hsim₂; obtain ⟨_, hsig | hsig, -⟩ := hsim₂ <;> cases hsig.1
      | normal fst₂_fin =>
        rw [hfx₁] at hsim₁; rw [hfx₂] at hsim₂
        simp only [Finish] at hsim₁ hsim₂
        rw [← codeEq] at hfx₁ hfx₂
        obtain ⟨f₁₀, r_tick₁, reach_body₁⟩ := Reaches.seq_inv ⟨f₁_fin, ct.ctx₁ ▸ hfx₁⟩
        obtain ⟨f₂₀, r_tick₂, reach_body₂⟩ := Reaches.seq_inv ⟨f₂_fin, ct.ctx₂ ▸ hfx₂⟩
        have eq₁₀ : f₁₀ = { fst₁ with cost := fst₁.cost + 1 } := by
          obtain ⟨n, hn⟩ := r_tick₁; cases n with | zero => simp [Flat.exec] at hn | succ _ =>
          simp [Flat.exec, Flat.execSimple] at hn; exact hn.symm
        have eq₂₀ : f₂₀ = { fst₂ with cost := fst₂.cost + 1 } := by
          obtain ⟨n, hn⟩ := r_tick₂; cases n with | zero => simp [Flat.exec] at hn | succ _ =>
          simp [Flat.exec, Flat.execSimple] at hn; exact hn.symm
        subst eq₁₀; subst eq₂₀
        obtain ⟨f₁₁, r_arg₁, r_rest₁⟩ := Reaches.seq_inv reach_body₁
        obtain ⟨f₁₂, r_hid₁, r_rest₁⟩ := Reaches.seq_inv r_rest₁
        obtain ⟨f₁₃, r_call₁, r_rest₁⟩ := Reaches.seq_inv r_rest₁
        obtain ⟨f₁₄, r_mask₁, r_rest₁⟩ := Reaches.seq_inv r_rest₁
        obtain ⟨f₁₅, r_res₁, r_out₁⟩ := Reaches.seq_inv r_rest₁
        obtain ⟨f₂₁, r_arg₂, r_rest₂⟩ := Reaches.seq_inv reach_body₂
        obtain ⟨f₂₂, r_hid₂, r_rest₂⟩ := Reaches.seq_inv r_rest₂
        obtain ⟨f₂₃, r_call₂, r_rest₂⟩ := Reaches.seq_inv r_rest₂
        obtain ⟨f₂₄, r_mask₂, r_rest₂⟩ := Reaches.seq_inv r_rest₂
        obtain ⟨f₂₅, r_res₂, r_out₂⟩ := Reaches.seq_inv r_rest₂
        have growsArgs := grows_argsWords _ _ _ _ _ _ _ argsOk
        have growsHid := grows_hiddenOf low.scope sig conv.result low.dest _ _ _ hidOk
        have growsStmt := grows_callStmtOf low.scope callee hidden.words words dsts _ _ _ stmtOk
        have growsRes := grows_resultCodeOf .w64 sig.result conv.result dsts hidden.dest _ _ _ resOk
        have hfit₁ : a₄.dataTop ≤ run₁.dataBytes := by
          have := growsHid.fit (growsArgs.fit b₁.inv.allocated.top)
          have := growsDsts.size; have := growsStmt.size; have := growsRes.size
          have := ha₇ ▸ ha₁ ▸ b₁.fits; omega
        have hfit₂ : a₄.dataTop ≤ run₂.dataBytes := by
          have := growsHid.fit (growsArgs.fit b₂.inv.allocated.top)
          have := growsDsts.size; have := growsStmt.size; have := growsRes.size
          have := ha₇ ▸ ha₁ ▸ b₂.fits; omega
        obtain ⟨tyEq, checked₁⟩ := typed_call b₁.typed
        obtain ⟨_, checked₂⟩ := typed_call b₂.typed
        obtain ⟨paramsOk, clsOk⟩ := ofSig_parts convOk
        have start₁ := b₁.start tyEq; have start₂ := b₂.start tyEq
        have sound₁ := (b₁.sound _ (visits_self run₁.core _ st₁)).1
        have sound₂ := (b₂.sound _ (visits_self run₂.core _ st₂)).1
        simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hv₁] at sound₁
        simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hv₂] at sound₂
        obtain ⟨f₁₁', ra₁', fresh₁, below₁, holds₁⟩ :=
          argsWords_holds ⟨start₁.inv, ⟨chk.ctx, b₁.agrees, checked₁⟩, ⟨0, paramsOk⟩, hv₁⟩ argsOk
        obtain ⟨f₂₁', ra₂', fresh₂, below₂, holds₂⟩ :=
          argsWords_holds ⟨start₂.inv, ⟨chk.ctx, b₂.agrees, checked₂⟩, ⟨0, paramsOk⟩, hv₂⟩ argsOk
        have eq₁₁ : f₁₁ = f₁₁' := reaches_det rfl r_arg₁ (ct.ctx₁ ▸ ra₁')
        have eq₂₁ : f₂₁ = f₂₁' := reaches_det rfl r_arg₂ (ct.ctx₂ ▸ ra₂')
        subst eq₁₁; subst eq₂₁
        have inv₁₁ := (fresh₁.inv start₁.inv).realloc (start₁.inv.allocated.grow growsArgs)
        have inv₂₁ := (fresh₂.inv start₂.inv).realloc (start₂.inv.allocated.grow growsArgs)
        have fresh₁' := hiddenOf_onlyFresh hidOk (ct.ctx₁ ▸ r_hid₁)
        have fresh₂' := hiddenOf_onlyFresh hidOk (ct.ctx₂ ▸ r_hid₂)
        have hiddenW₁ := hiddenWords_of_hiddenOf convOk inv₁₁ hfit₁ hidOk (ct.ctx₁ ▸ r_hid₁) fresh₁'.mem
        have hiddenW₂ := hiddenWords_of_hiddenOf convOk inv₂₁ hfit₂ hidOk (ct.ctx₂ ▸ r_hid₂) fresh₂'.mem
        have hw₁_pre : f₁₂.world = st₁.world := by rw [fresh₁'.world, fresh₁.world, b₁.inv.world]
        have hw₂_pre : f₂₂.world = st₂.world := by rw [fresh₂'.world, fresh₂.world, b₂.inv.world]
        have hnc_mask := stmtLeakFree_noCalls _ (maskOf_leakFree .w64 sig.result dsts)
        have hnc_res := resultCodeOf_noCalls resOk
        have hnc_out := hiddenOf_copyOut_noCalls hidOk
        have hw₁_out : f₁₃.world = r₁_core.world := by
          rw [← reaches_world_of_noCalls hnc_mask r_mask₁, ← reaches_world_of_noCalls hnc_res r_res₁,
            ← reaches_world_of_noCalls hnc_out r_out₁]
          exact hsim₁.2.2.1.world
        have hw₂_out : f₂₃.world = r₂_core.world := by
          rw [← reaches_world_of_noCalls hnc_mask r_mask₂, ← reaches_world_of_noCalls hnc_res r_res₂,
            ← reaches_world_of_noCalls hnc_out r_out₂]
          exact hsim₂.2.2.1.world
        have hws₁_eq : List.map (fun op => BitVec.toNat (Flat.Operand.eval f₁₂.frame op)) words =
            List.map (fun op => BitVec.toNat (Flat.Operand.eval f₁₁.frame op)) words :=
          List.map_congr_left (fun op hop => congrArg BitVec.toNat (fresh₁'.operand (below₁ op hop)))
        have hws₂_eq : List.map (fun op => BitVec.toNat (Flat.Operand.eval f₂₂.frame op)) words =
            List.map (fun op => BitVec.toNat (Flat.Operand.eval f₂₁.frame op)) words :=
          List.map_congr_left (fun op hop => congrArg BitVec.toNat (fresh₂'.operand (below₂ op hop)))
        rw [← hws₁_eq] at holds₁
        rw [← hws₂_eq] at holds₂
        obtain ⟨p₁, hp₁', hcv₁_eq⟩ := callView_holds (fresh₁'.inv inv₁₁)
          (ws := words.map fun op => (op.eval f₁₂.frame).toNat)
          convOk holds₁ hiddenW₁ sound₁.2
        obtain ⟨p₂, hp₂', hcv₂_eq⟩ := callView_holds (fresh₂'.inv inv₂₁)
          (ws := words.map fun op => (op.eval f₂₂.frame).toNat)
          convOk holds₂ hiddenW₂ sound₂.2
        have hp₁'' : st₁.passArgs sig.params vals₁ = some p₁ :=
          (State.addSteps_passArgs (st := st₁) (d := 1) sig.params vals₁).symm.trans hp₁'
        have hp₂'' : st₂.passArgs sig.params vals₂ = some p₂ :=
          (State.addSteps_passArgs (st := st₂) (d := 1) sig.params vals₂).symm.trans hp₂'
        rw [hp₁] at hp₁''; rw [hp₂] at hp₂''
        obtain rfl : passed₁ = p₁ := Option.some.inj hp₁''
        obtain rfl : passed₂ = p₂ := Option.some.inj hp₂''
        simp only [callView, CallView.mk.injEq, Bool.and_eq_true] at hcv₁_eq hcv₂_eq
        have ct_rel : LabelSound.Rel lctx₁.labels cells st₁.tick st₂.tick :=
          ⟨⟨ct.rel.holds₁.length, ct.rel.holds₁.cell⟩,
            ⟨ct.rel.holds₂.length, ct.rel.holds₂.cell⟩,
            ct.rel.same, ct.rel.sliceLen, ct.rel.world⟩
        have ct_tick : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick
            { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
          { ct with inv₁ := start₁.inv, inv₂ := start₂.inv, rel := ct_rel, refAgree := ct.refAgree }
        have hp_arg := argsWords_pairReaches ct_tick ⟨chk.ctx, b₁.agrees, checked₁⟩ ⟨0, paramsOk⟩ hv₁ hv₂ argsOk r_arg₁ r_arg₂
        have hp_hid := PairReaches.of_leakFree (hiddenOf_leakFree hidOk) r_hid₁ r_hid₂
        have hp_call := callStmt_pairReaches hctx ct b₁ b₂ typed₁ typed₂ hlscope hchk convOk argsOk hidOk stmtOk
          hfit₁ hfit₂ hv₁ hv₂ hp₁ hp₂ hc₁ hc₂ hwb₁ hwb₂ hw₁_pre hw₂_pre hw₁_out hw₂_out
          (by rw [List.map_append]; exact hcv₁_eq.1.1.1.2)
          (by rw [List.map_append]; exact hcv₂_eq.1.1.1.2)
          r_call₁ r_call₂
        have hp_mask := PairReaches.of_leakFree (maskOf_leakFree .w64 sig.result dsts) r_mask₁ r_mask₂
        have hdest₃ := DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
          (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hdest growsArgs fresh₁ fresh₂
        have hdest₄ := DestAgree.of_onlyFresh hdest₃ growsHid fresh₁' fresh₂'
        have hdest₆ : DestAgree a₆ hidden.dest f₁₄ f₂₄ := fun a o hmem => by
          cases hcr : conv.result with
          | hidden _ =>
            simp only [hiddenOf, sw, hcr, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hidOk
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hhid_eq, _⟩ := hidOk
            rw [← hhid_eq] at hmem; cases hmem
          | none | words _ _ =>
            simp only [hiddenOf, hcr, M.pure_ok] at hidOk; obtain ⟨rfl, rfl⟩ := hidOk
            obtain ⟨heq, hlt⟩ := hdest₄ a o hmem
            have hs₁ := maskOf_slot_lt hdsts_ge hlt r_mask₁; have hs₂ := maskOf_slot_lt hdsts_ge hlt r_mask₂
            have hc₁s := callStmt_slot_lt hdsts_ge growsDsts stmtOk hlt r_call₁
            have hc₂s := callStmt_slot_lt hdsts_ge growsDsts stmtOk hlt r_call₂
            exact ⟨by rw [hs₁, hs₂, hc₁s, hc₂s, heq],
              Nat.lt_of_lt_of_le hlt (Nat.le_trans growsDsts.slots growsStmt.slots)⟩
        have hp_res := resultCode_pairReaches resOk hdest₆ r_res₁ r_res₂
        have hp_out := call_hidden_out_pairReaches rfl
          (by rw [← b₁.inv.dataAddr, ← b₂.inv.dataAddr, ct.dataAddrEq])
          convOk (by cases callee <;> rfl) argsOk hidOk dstsM stmtOk resOk
          (ha₇ ▸ ha₁) b₁ b₂ hv₁ hp₁ hc₁ hwb₁ hv₂ hp₂ hc₂ hwb₂ fresh₁ fresh₂ fresh₁' fresh₂'
          hdest₃ r_arg₁ r_hid₁ r_call₁ r_mask₁ r_res₁ r_out₁ r_arg₂ r_hid₂ r_call₂ r_mask₂ r_res₂ r_out₂
          ct.ctx₁.symm ct.ctx₂.symm
        have hp_full : PairReaches lctx₁ lctx₂
            ((Flat.Stmt.tick 1).seq (seqs [argCode, hidden.code, callStmt, maskOf .w64 sig.result dsts, resultCode, hidden.copyOut]))
            fst₁ fst₂ fst₁_fin fst₂_fin :=
          PairReaches.seq (PairReaches.of_leakFree rfl r_tick₁ r_tick₂)
            (PairReaches.seqs_cons hp_arg (PairReaches.seqs_cons hp_hid
              (PairReaches.seqs_cons hp_call (PairReaches.seqs_cons hp_mask
                (PairReaches.seq hp_res hp_out)))))
        rw [codeEq] at hp_full
        obtain ⟨hne₁, n₁, hn₁⟩ := e₁; obtain ⟨hne₂, n₂, hn₂⟩ := e₂
        have heq₁ : ans₁ = .normal fst₁_fin :=
          exec_det hn₁ hne₁ (by rw [← ct.ctx₁, ← codeEq]; exact hfx₁) (by simp)
        have heq₂ : ans₂ = .normal fst₂_fin :=
          exec_det hn₂ hne₂ (by rw [← ct.ctx₂, ← codeEq]; exact hfx₂) (by simp)
        rw [heq₁, heq₂]; exact hp_full.ends

/-! ## Control-flow pair-execution lemmas -/

private theorem publicCall_name {labels : Callee → Option FnLabels} (c : ExternCall) :
    (Noninterference.publicCall labels c).name = c.name := by
  unfold Noninterference.publicCall; split <;> (try split) <;> rfl

private theorem oraclesAgree_left {labels : Callee → Option FnLabels} {o₁ o₂ : Oracle}
    (h : Noninterference.OraclesAgree labels o₁ o₂) : Noninterference.OraclesAgree labels o₁ o₁ :=
  fun w₁ w₂ c₁ c₂ hw hc ha =>
    have hname : c₁.name = c₂.name := by
      simpa [publicCall_name] using congrArg ExternCall.name hc
    (h w₁ w₁ c₁ c₁ rfl rfl ha).trans (h w₂ w₁ c₂ c₁ hw.symm hc.symm (hname ▸ ha)).symm

private theorem oraclesAgree_right {labels : Callee → Option FnLabels} {o₁ o₂ : Oracle}
    (h : Noninterference.OraclesAgree labels o₁ o₂) : Noninterference.OraclesAgree labels o₂ o₂ :=
  oraclesAgree_left fun w₁ w₂ c₁ c₂ hw hc ha =>
    have hname : c₁.name = c₂.name := by
      simpa [publicCall_name] using congrArg ExternCall.name hc
    (h w₂ w₁ c₂ c₁ hw.symm hc.symm (hname ▸ ha)).symm

private theorem rel_self {labels : Callee → Option FnLabels} {cells : List LabelCheck.Cell}
    {st : Core.State} (h : LabelSound.Holds cells st) : LabelSound.Rel labels cells st st :=
  ⟨h, h, fun _ c _ => ⟨fun _ _ => rfl, fun _ _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; exact ValAgree.refl _ _⟩,
    fun _ _ _ _ _ _ _ h₁ h₂ => by rw [h₁] at h₂; cases h₂; rfl, rfl⟩

private theorem holds_of_eval_check {labels : Callee → Option FnLabels} {retTree : LabelTree}
    {env : Oracle → Core.Env} {o : Oracle}
    (envOk : EnvLabelled labels env) (ext : ExternsNoninterfere .w64 labels)
    (agree : Noninterference.OraclesAgree labels o o)
    {e : Exp} {cells : List LabelCheck.Cell} {out : LabelCheck.Out}
    {st : Core.State} {r : Core.Outcome}
    (hchk : LabelCheck.check ⟨labels, retTree⟩ cells false e = .ok out)
    (hholds : LabelSound.Holds cells st)
    (htyp : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o, o⟩ e st, TypeSound.Typed ⟨.w64, env o, o⟩ x)
    (hcalls : ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
      ∀ own inst, labels (.fn sym) = some own →
        Noninterferes labels sig.params (own.at inst) (fun o' => env o' sym) .w64)
    (ev : e.eval ⟨.w64, env o, o⟩ st = some r) :
    LabelSound.Holds cells r.state :=
  (LabelSound.lock envOk ext agree hchk (rel_self hholds) htyp htyp hcalls ev ev).rel.holds₁

private theorem state_set_ref_same {cells : List LabelCheck.Cell} {st st' : Core.State}
    {path : Core.Path} {v : Val} (hlen : st.cells.length = cells.length)
    (hset : st.set path v = some st')
    (htc : ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false) :
    (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
      st'.cells[idx]? = st.cells[idx]?) ∧ st'.cells.length = cells.length := by
  obtain ⟨tc, htc, hnref⟩ := htc
  unfold Core.State.set at hset; split at hset <;> try cases hset
  split at hset <;> cases hset
  refine ⟨fun idx c hc hr => ?_, by simp [hlen]⟩
  have hne : st.cells.length - 1 - path.root ≠ idx := by
    intro eq; rw [hlen] at eq; subst eq; rw [htc] at hc; cases hc; simp [hnref] at hr
  simp [List.getElem?_set_ne hne]

private def RefClosed (cells : List LabelCheck.Cell) (st : Core.State) : Prop :=
  st.cells.length = cells.length ∧
  ∀ idx c v, cells[idx]? = some c → st.cells[idx]? = some v →
    (c.ref = false → Borrow.NoAlias.refFree v = true) ∧
    (c.ref = true → ∃ p, v.target = some p ∧
      p.root + idx + 1 < cells.length ∧
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false)

private theorem state_get_slice_nonref {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) {bp array : Core.Path} {start len : Nat}
    (hbp : bp.root < cells.length) (hget : st.get bp = some (.slice array start len)) :
    array.root < cells.length ∧ ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - array.root]? = some tc ∧ tc.ref = false := by
  have ⟨tc0, htc0⟩ : ∃ tc0, cells[cells.length - 1 - bp.root]? = some tc0 :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  by_cases hcr : tc0.ref = true
  · have hlt : st.cells.length - 1 - bp.root < st.cells.length := by rw [rc.1]; omega
    have ⟨cell, hcell⟩ : ∃ cell, st.cells[st.cells.length - 1 - bp.root]? = some cell :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨p, hp, hltp, tc, htc, hnref⟩ := (rc.2 _ tc0 cell htc0 (by simpa [rc.1] using hcell)).2 hcr
    have hca : st.cellAt bp.root = some cell := by
      unfold Core.State.cellAt; split; exact hcell
      have : bp.root < st.cells.length := by rw [rc.1]; exact hbp
      contradiction
    unfold Core.State.get at hget; rw [hca] at hget; dsimp only at hget
    cases hsel : bp.sel with
    | nil => rw [hsel] at hget; simp [Core.Val.get] at hget; subst hget; simp [Val.target] at hp; subst hp; exact ⟨by omega, tc, htc, hnref⟩
    | cons hd tl =>
      rw [hsel] at hget
      cases cell with
      | ref p' =>
        have : (Val.ref p').get (hd :: tl) = none := rfl
        rw [this] at hget; cases hget
      | slice arr' st' len' =>
        simp [Val.target] at hp
        have : (Val.slice arr' st' len').get (hd :: tl) = none := rfl
        rw [this] at hget; cases hget
      | _ => simp [Val.target] at hp
  · have hcf : tc0.ref = false := Bool.eq_false_iff.2 hcr
    have hlt : st.cells.length - 1 - bp.root < st.cells.length := by rw [rc.1]; omega
    have ⟨cell, hcell⟩ : ∃ cell, st.cells[st.cells.length - 1 - bp.root]? = some cell :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    have hrf := (rc.2 _ tc0 cell htc0 (by simpa [rc.1] using hcell)).1 hcf
    have hca : st.cellAt bp.root = some cell := by
      unfold Core.State.cellAt; split; exact hcell
      have : bp.root < st.cells.length := by rw [rc.1]; exact hbp
      contradiction
    unfold Core.State.get at hget; rw [hca] at hget; dsimp only at hget
    have hg := Borrow.NoAlias.get_refFree hrf hget
    simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hg

private theorem place_resolve_nonref {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {p : Core.Place} {pl : LabelCheck.PlaceLabel} {path : Core.Path},
      LabelCheck.placeLabel cells p = .ok pl →
      p.resolve .w64 st = some path →
      path.root < cells.length ∧
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false
  | .var idx, pl, path, hpl, hres => by
    simp only [LabelCheck.placeLabel] at hpl
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at hpl
    | some c =>
      simp only [hc] at hpl
      split at hpl
      · simp [LabelCheck.refuse] at hpl
      · simp only [Core.Place.resolve] at hres
        split at hres
        · cases hres
          have hlt : idx < cells.length := (List.getElem?_eq_some_iff.1 hc).1
          have hlen := rc.1
          have hsub : cells.length - 1 - (st.cells.length - 1 - idx) = idx := by rw [hlen]; omega
          exact ⟨by dsimp only; rw [hlen]; omega, c, by simpa [hsub] using hc, by simp_all⟩
        · cases hres
  | .field base _, pl, path, hpl, hres => by
    simp only [LabelCheck.placeLabel, bind, Except.bind] at hpl
    cases hb : LabelCheck.placeLabel cells base with
    | error _ => simp [hb] at hpl
    | ok bl =>
      simp only [Core.Place.resolve] at hres
      cases hbr : base.resolve .w64 st with
      | none => simp [hbr] at hres
      | some bp =>
        simp only [hbr, Option.some.injEq] at hres; subst hres
        simpa using place_resolve_nonref rc hb hbr
  | .index base i, pl, path, hpl, hres => by
    simp only [Core.Place.resolve] at hres
    cases hbr : base.resolve .w64 st with
    | none => simp [hbr] at hres
    | some bp =>
      cases hiv : i.evalScalar .w64 st.cells .usize with
      | none => simp [hbr, hiv] at hres
      | some iv =>
        simp only [hbr, hiv] at hres
        cases hget : st.get bp with
        | none => simp [hget] at hres
        | some v =>
          simp only [hget] at hres
          have hbp : bp.root < cells.length ∧
              (v.target = none → ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - bp.root]? = some tc ∧ tc.ref = false) := by
            cases hbase : base with
            | var idx =>
              subst hbase
              simp only [Core.Place.resolve] at hbr
              split at hbr <;> cases hbr
              have hlt : st.cells.length - 1 - idx < cells.length := by rw [← rc.1]; omega
              refine ⟨hlt, fun hnt => ?_⟩
              have hidx_c : idx < cells.length := rc.1 ▸ ‹idx < st.cells.length›
              have ⟨c, hc⟩ : ∃ c, cells[idx]? = some c :=
                ⟨_, List.getElem?_eq_getElem hidx_c⟩
              have hsub : cells.length - 1 - (st.cells.length - 1 - idx) = idx := by rw [rc.1]; omega
              by_cases hcr : c.ref = true
              · unfold Core.State.get Core.State.cellAt at hget
                split at hget
                · rename_i cellv hcellv
                  simp only [Core.Val.get, Option.some.injEq] at hget; subst hget
                  dsimp only at hcellv
                  split at hcellv
                  · have hsub_st : st.cells.length - 1 - (st.cells.length - 1 - idx) = idx := by omega
                    rw [hsub_st] at hcellv
                    obtain ⟨p, hp, -⟩ := (rc.2 idx c _ hc hcellv).2 hcr
                    rw [hp] at hnt; cases hnt
                  · cases hcellv
                · cases hget
              · exact ⟨c, by simpa [hsub] using hc, Bool.eq_false_iff.2 hcr⟩
            | field _ _ | index _ _ | deref _ =>
              conv at hpl => lhs; unfold LabelCheck.placeLabel
              simp only [bind, Except.bind] at hpl
              obtain ⟨_, _, hpl⟩ := ex_bind_ok hpl
              simp only [hbase] at hpl hbr
              obtain ⟨_, hb, _⟩ := ex_bind_ok hpl
              have hr := place_resolve_nonref rc hb hbr
              exact ⟨hr.1, fun _ => hr.2⟩
          cases v with
          | agg elems =>
            simp only at hres; split at hres <;> cases hres
            have hnt : (Val.agg elems).target = none := rfl
            exact ⟨hbp.1, hbp.2 hnt⟩
          | slice array start len =>
            simp only at hres; split at hres <;> cases hres
            simpa using state_get_slice_nonref rc hbp.1 hget
          | _ => simp at hres
  | .deref base, pl, path, hpl, hres => by
    cases base with
    | var idx =>
      simp only [LabelCheck.placeLabel, LabelCheck.refLabel, bind, Except.bind] at hpl
      cases hc : cells[idx]? with
      | none => simp [hc, LabelCheck.refuse] at hpl
      | some c =>
        simp only [hc] at hpl
        obtain ⟨_, hrl, hpl⟩ := ex_bind_ok hpl
        split at hrl
        · simp only [Core.Place.resolve, Core.State.get, Core.State.cellAt] at hres
          by_cases hlt : idx < st.cells.length
          · simp only [hlt, ↓reduceIte] at hres
            have hidx : idx < cells.length := (List.getElem?_eq_some_iff.1 hc).1
            have hsub : st.cells.length - 1 - (st.cells.length - 1 - idx) = idx := by rw [rc.1]; omega
            have hlt2 : st.cells.length - 1 - idx < st.cells.length := by omega
            simp only [hlt2, ↓reduceIte, hsub] at hres
            cases hsv : st.cells[idx]? with
            | none => rw [hsv] at hres; cases hres
            | some v =>
              simp only [hsv] at hres
              cases v with
              | ref p =>
                simp only [Core.Val.get, Option.some.injEq] at hres; subst hres
                obtain ⟨p', hp, hltp, tc, htc, hnref⟩ := (rc.2 idx c _ hc hsv).2 ‹_›
                simp [Val.target] at hp; subst hp
                exact ⟨by omega, tc, htc, hnref⟩
              | _ => dsimp [Core.Val.get] at hres; cases hres
          · simp [hlt] at hres
        · simp [LabelCheck.refuse] at hrl
    | field _ _ | index _ _ | deref _ => simp [LabelCheck.placeLabel, LabelCheck.refuse] at hpl

private theorem writeArg_ref_same {cells : List LabelCheck.Cell} {st st' : Core.State}
    {v final : Val} (hlen : st.cells.length = cells.length)
    (htc : ∀ p, v.target = some p →
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false)
    (w : st.writeArg v final = some st') :
    (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
      st'.cells[idx]? = st.cells[idx]?) ∧ st'.cells.length = cells.length := by
  unfold Core.State.writeArg at w
  split at w
  · exact state_set_ref_same hlen w (htc _ rfl)
  · split at w <;> try cases w
    split at w <;> try cases w
    exact state_set_ref_same hlen w (htc _ rfl)
  · cases w

private theorem writeBack_ref_same {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : Core.State},
      st.cells.length = cells.length →
      (∀ v ∈ vals, ∀ p, v.target = some p →
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false) →
      st.writeBack tys vals finals = some st' →
      ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        st'.cells[idx]? = st.cells[idx]?
  | [], [], [], _, _, _, _, w, _, _, _, _ => by cases w; rfl
  | ty :: tys, v :: vs, finals, st, st', hlen, htc, w, idx, c, hc, hr => by
    simp only [Core.State.writeBack] at w
    by_cases hex : ty.isExclusive = true
    · simp only [hex, ↓reduceIte] at w
      cases finals with
      | nil => simp at w
      | cons final rest =>
        simp only at w
        cases hw : st.writeArg v final with
        | none => simp [hw] at w
        | some st1 =>
          simp only [hw, Option.bind_some] at w
          have ⟨h1, hlen1⟩ := writeArg_ref_same hlen (htc v (by simp)) hw
          have h2 := writeBack_ref_same hlen1 (fun u hu => htc u (by simp [hu])) w idx c hc hr
          exact h2.trans (h1 idx c hc hr)
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at w
      exact writeBack_ref_same hlen (fun u hu => htc u (by simp [hu])) w idx c hc hr
  | [], _ :: _, _, _, _, _, _, w, _, _, _, _ => by cases w
  | _ :: _, [], _, _, _, _, _, w, _, _, _, _ => by cases w

private theorem atom_target_nonref {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {a : Atom} {v : Val} {p : Core.Path},
      a.eval .w64 st.cells = some v → v.target = some p →
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false
  | .var idx, v, p, hev, ht => by
    simp only [Atom.eval] at hev
    cases hc : cells[idx]? with
    | none =>
      have hnone : st.cells[idx]? = none := List.getElem?_eq_none_iff.2 (by
        rw [rc.1]; exact (List.getElem?_eq_none_iff.1 hc))
      simp [hnone] at hev
    | some c =>
      have hcell := rc.2 idx c v hc hev
      by_cases href : c.ref = true
      · obtain ⟨p', ht', _, tc, htc, hnref⟩ := hcell.2 href
        rw [ht] at ht'; cases ht'; exact ⟨tc, htc, hnref⟩
      · have hrf : Borrow.NoAlias.refFree v = true := hcell.1 (Bool.eq_false_iff.2 href)
        cases v <;> simp [Val.target, Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at ht hrf
  | .lit _ _, v, p, hev, ht => by simp [Atom.eval] at hev; obtain ⟨_, hev⟩ := hev; subst hev; simp [Val.target] at ht
  | .unit, v, p, hev, ht => by simp [Atom.eval] at hev; subst hev; simp [Val.target] at ht

private theorem args_target_nonref {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {args : List Atom} {vals : List Val},
      args.mapM (Atom.eval .w64 st.cells) = some vals →
      ∀ v ∈ vals, ∀ p, v.target = some p →
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false
  | [], [], _, _, hv, _, _ => by simp at hv
  | a :: as, vals, hm, v, hv, p, ht => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases ha : a.eval .w64 st.cells with
    | none => simp [ha] at hm
    | some va =>
      simp only [ha] at hm
      cases has : as.mapM (Atom.eval .w64 st.cells) with
      | none => simp [has] at hm
      | some vas =>
        simp only [has] at hm; cases hm
        rcases List.mem_cons.1 hv with rfl | hmem
        · exact atom_target_nonref rc ha ht
        · exact args_target_nonref rc has v hmem p ht

private theorem RefClosed.of_holds {cells : List LabelCheck.Cell} {st : Core.State}
    (h : LabelSound.Holds cells st) : RefClosed cells st := by
  refine ⟨h.length, fun idx c v hc hv => ⟨fun hn => (h.cell idx c v hc hv).1 hn, fun hr => ?_⟩⟩
  obtain ⟨p', tc, ht', hlt, htc, hnref, _⟩ := (h.cell idx c v hc hv).2 hr
  exact ⟨p', ht', hlt, tc, htc, hnref⟩

private theorem RefClosed.push {cells : List LabelCheck.Cell} {st : Core.State}
    {new : LabelCheck.Cell} {v : Val} (rc : RefClosed cells st)
    (htop : (new.ref = false → Borrow.NoAlias.refFree v = true) ∧
      (new.ref = true → ∃ p, v.target = some p ∧
        p.root < cells.length ∧
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false)) :
    RefClosed (new :: cells) (st.push v) := by
  refine ⟨by simp [Core.State.push, rc.1], fun idx c u hc hu => ?_⟩
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Core.State.push, Option.some.injEq] at hc hu
    subst hc hu
    refine ⟨htop.1, fun hr => ?_⟩
    obtain ⟨p, hp, hlt, tc, htc, hnref⟩ := htop.2 hr
    have hsub : (new :: cells).length - 1 - p.root = cells.length - 1 - p.root + 1 := by simp; omega
    exact ⟨p, hp, by simp; omega, tc, by rw [hsub]; exact by simpa using htc, hnref⟩
  | succ i =>
    simp only [List.getElem?_cons_succ, Core.State.push] at hc hu
    have ⟨h1, h2⟩ := rc.2 i c u hc hu
    refine ⟨h1, fun hr => ?_⟩
    obtain ⟨p, hp, hlt, tc, htc, hnref⟩ := h2 hr
    have hsub : (new :: cells).length - 1 - p.root = cells.length - 1 - p.root + 1 := by simp; omega
    exact ⟨p, hp, by simp; omega, tc, by rw [hsub]; exact by simpa using htc, hnref⟩

private theorem RefClosed.pop {cells : List LabelCheck.Cell} {st : Core.State}
    {new : LabelCheck.Cell} (rc : RefClosed (new :: cells) st) : RefClosed cells st.pop := by
  have hlen : st.pop.cells.length = cells.length := by
    have := rc.1; cases hst : st.cells <;> simp_all [Core.State.pop]
  refine ⟨hlen, fun idx c u hc hu => ?_⟩
  have hu' : st.cells[idx + 1]? = some u := by
    cases hst : st.cells with
    | nil => simp [hst, Core.State.pop] at hu
    | cons _ tl => simp [hst, Core.State.pop] at hu; simp [hst, hu]
  obtain ⟨h1, h2⟩ := rc.2 (idx + 1) c u (by simpa using hc) hu'
  refine ⟨h1, fun hr => ?_⟩
  obtain ⟨p, hp, hlt, tc, htc, hnref⟩ := h2 hr
  have hlt' : p.root + idx + 1 < cells.length := by simp at hlt; omega
  have hsub : (new :: cells).length - 1 - p.root = cells.length - 1 - p.root + 1 := by simp; omega
  rw [hsub] at htc
  exact ⟨p, hp, hlt', tc, by simpa using htc, hnref⟩

private theorem RefClosed.tick {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) : RefClosed cells st.tick := rc

private theorem refFree_of_allPointBelow : ∀ {vs : List Val} {v : Val},
    Borrow.NoAlias.allPointBelow 0 vs = true → v ∈ vs → Borrow.NoAlias.refFree v = true
  | x :: xs, v, h, hv => by
    simp only [Borrow.NoAlias.allPointBelow, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hv with rfl | hmem
    · exact h.1
    · exact refFree_of_allPointBelow h.2 hmem

private theorem val_set_refFree {new : Val} (hnew : Borrow.NoAlias.refFree new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val},
      Borrow.NoAlias.refFree cell = true → cell.set sel new = some c →
      Borrow.NoAlias.refFree c = true
  | _, [], _, _, h => by cases h; exact hnew
  | .agg elems, k :: rest, c, hc, h => by
    simp only [Core.Val.set] at h
    cases he : elems[k]? with
    | none => simp [he] at h
    | some elem =>
      simp only [he] at h
      cases hs : elem.set rest new with
      | none => simp [hs] at h
      | some elem' =>
        simp only [hs, Option.some.injEq] at h; subst h
        simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hc ⊢
        refine allPointBelow_of_refFree _ (fun x hx => ?_)
        obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.1 hx
        by_cases hjk : j = k
        · subst hjk; simp only [List.getElem_set_self (by
            have : j < elems.length := (List.getElem?_eq_some_iff.1 he).1; omega)] at hxj
          rw [← hxj]
          exact val_set_refFree hnew (refFree_of_allPointBelow hc (List.mem_of_getElem? he)) hs
        · simp only [List.getElem_set_ne (Ne.symm hjk)] at hxj; rw [← hxj]
          have hlen : j < elems.length := by simpa using hj
          exact refFree_of_allPointBelow hc (List.getElem_mem hlen)
  | .unit, _ :: _, _, _, h => by simp [Core.Val.set] at h
  | .scalar _ _, _ :: _, _, _, h => by simp [Core.Val.set] at h
  | .enum _ _, _ :: _, _, _, h => by simp [Core.Val.set] at h
  | .ref _, _ :: _, _, _, h => by simp [Core.Val.set] at h
  | .slice _ _ _, _ :: _, _, _, h => by simp [Core.Val.set] at h

private theorem RefClosed.set {cells : List LabelCheck.Cell} {st st' : Core.State}
    {path : Core.Path} {v : Val} (rc : RefClosed cells st)
    (hv : Borrow.NoAlias.refFree v = true)
    (hset : st.set path v = some st')
    (htc : ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false) :
    RefClosed cells st' ∧
    (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
      st'.cells[idx]? = st.cells[idx]?) := by
  obtain ⟨tc, htc, hnref⟩ := htc
  unfold Core.State.set at hset
  cases hca : st.cellAt path.root with
  | none => simp [hca] at hset
  | some cell =>
    simp only [hca] at hset
    cases hcs : cell.set path.sel v with
    | none => simp [hcs] at hset
    | some cell' =>
      simp only [hcs, Option.some.injEq] at hset; subst hset
      have hne_fn : ∀ idx c, cells[idx]? = some c → c.ref = true →
          st.cells.length - 1 - path.root ≠ idx := by
        intro idx c hc hr eq
        rw [rc.1] at eq; subst eq; rw [htc] at hc; cases hc; simp [hnref] at hr
      have hcellAt : st.cells[st.cells.length - 1 - path.root]? = some cell := by
        unfold Core.State.cellAt at hca; split at hca <;> simp_all
      have hrf_cell : Borrow.NoAlias.refFree cell = true :=
        (rc.2 (cells.length - 1 - path.root) tc cell htc (by rw [← rc.1]; exact hcellAt)).1 hnref
      have hrf_cell' := val_set_refFree hv hrf_cell hcs
      refine ⟨⟨by simp [rc.1], fun idx c u hc hu => ?_⟩, fun idx c hc hr => ?_⟩
      · by_cases heq : st.cells.length - 1 - path.root = idx
        · subst heq
          have hlt_len : st.cells.length - 1 - path.root < st.cells.length :=
            (List.getElem?_eq_some_iff.1 hcellAt).1
          simp [hlt_len] at hu; subst hu
          have hcf : c.ref = false := by rw [← rc.1] at htc; rw [htc] at hc; cases hc; exact hnref
          exact ⟨fun _ => hrf_cell', fun hr => by simp [hcf] at hr⟩
        · simp only [List.getElem?_set_ne heq] at hu
          exact rc.2 idx c u hc hu
      · simp [List.getElem?_set_ne (hne_fn idx c hc hr)]

private theorem val_get_refFree {v : Val} {sel : List Nat} {u : Val}
    (hv : Borrow.NoAlias.refFree v = true) (hg : v.get sel = some u) :
    Borrow.NoAlias.refFree u = true :=
  Borrow.NoAlias.get_refFree hv hg

private theorem state_get_refFree {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) {path : Core.Path} {u : Val}
    (htc : ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false)
    (hg : st.get path = some u) : Borrow.NoAlias.refFree u = true := by
  obtain ⟨tc, htc, hnref⟩ := htc
  unfold Core.State.get at hg
  cases hca : st.cellAt path.root with
  | none => simp [hca] at hg
  | some cell =>
    simp only [hca] at hg
    have hcellAt : st.cells[st.cells.length - 1 - path.root]? = some cell := by
      unfold Core.State.cellAt at hca; split at hca <;> simp_all
    have hrf := (rc.2 (cells.length - 1 - path.root) tc cell htc (by rw [← rc.1]; exact hcellAt)).1 hnref
    exact val_get_refFree hrf hg

private theorem RefClosed.writeArg {cells : List LabelCheck.Cell} {st st' : Core.State}
    {v final : Val} (rc : RefClosed cells st) (hf : Borrow.NoAlias.refFree final = true)
    (htc : ∀ p, v.target = some p →
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false)
    (w : st.writeArg v final = some st') :
    RefClosed cells st' ∧
    (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
      st'.cells[idx]? = st.cells[idx]?) := by
  unfold Core.State.writeArg at w
  cases v with
  | ref path =>
    simp only at w
    exact rc.set hf w (htc _ rfl)
  | slice array start len =>
    cases final with
    | agg new =>
      cases hget : st.get array with
      | none => simp [hget] at w
      | some u =>
        simp only [hget] at w
        cases u <;> simp only at w <;> try cases w
        rename_i elems
        split at w <;> try cases w
        have hrf := state_get_refFree rc (htc array rfl) hget
        exact rc.set (by
          simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf hf ⊢
          exact allPointBelow_of_refFree _ (fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · rcases List.mem_append.1 hx with hx | hx
              · exact refFree_of_allPointBelow hrf (List.mem_of_mem_take hx)
              · exact refFree_of_allPointBelow hf hx
            · exact refFree_of_allPointBelow hrf (List.mem_of_mem_drop hx))) w (htc _ rfl)
    | _ => simp at w
  | _ => simp at w

private theorem RefClosed.writeBack {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : Core.State},
      RefClosed cells st →
      (∀ f ∈ finals, Borrow.NoAlias.refFree f = true) →
      (∀ v ∈ vals, ∀ p, v.target = some p →
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false) →
      st.writeBack tys vals finals = some st' →
      RefClosed cells st' ∧
      (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        st'.cells[idx]? = st.cells[idx]?)
  | [], [], [], _, _, rc, _, _, w => by cases w; exact ⟨rc, fun _ _ _ _ => rfl⟩
  | ty :: tys, v :: vs, finals, st, st', rc, hf, htc, w => by
    simp only [Core.State.writeBack] at w
    by_cases hex : ty.isExclusive = true
    · simp only [hex, ↓reduceIte] at w
      cases finals with
      | nil => simp at w
      | cons final rest =>
        simp only at w
        cases hw : st.writeArg v final with
        | none => simp [hw] at w
        | some st1 =>
          simp only [hw, Option.bind_some] at w
          have ⟨rc1, h1⟩ := rc.writeArg (hf final (by simp)) (htc v (by simp)) hw
          have ⟨rc2, h2⟩ := RefClosed.writeBack rc1 (fun u hu => hf u (by simp [hu]))
            (fun u hu => htc u (by simp [hu])) w
          exact ⟨rc2, fun idx c hc hr => (h2 idx c hc hr).trans (h1 idx c hc hr)⟩
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at w
      exact RefClosed.writeBack rc hf (fun u hu => htc u (by simp [hu])) w
  | [], _ :: _, _, _, _, _, _, _, w => by cases w
  | _ :: _, [], _, _, _, _, _, _, w => by cases w

private theorem atom_refFree_of_label {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {a : Atom} {l : LabelTree} {v : Val},
      LabelCheck.atomLabel cells a = .ok l →
      a.eval .w64 st.cells = some v → Borrow.NoAlias.refFree v = true
  | .var idx, l, v, hl, hev => by
    simp only [LabelCheck.atomLabel] at hl
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at hl
    | some c =>
      simp only [hc] at hl; split at hl
      · simp [LabelCheck.refuse] at hl
      · exact (rc.2 idx c v hc hev).1 (by simp_all)
  | .lit _ _, _, v, _, hev => by simp [Atom.eval] at hev; obtain ⟨_, hev⟩ := hev; subst hev; rfl
  | .unit, _, v, _, hev => by simp [Atom.eval] at hev; subst hev; rfl

private theorem atoms_refFree_of_labels {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {args : List Atom} {ls : List LabelTree} {vals : List Val},
      args.mapM (LabelCheck.atomLabel cells) = .ok ls →
      args.mapM (Atom.eval .w64 st.cells) = some vals →
      ∀ v ∈ vals, Borrow.NoAlias.refFree v = true
  | [], [], [], _, _, _, hv => by simp at hv
  | a :: as, ls, vals, hl, hev, v, hv => by
    simp only [List.mapM_cons, bind, Except.bind, Option.bind] at hl hev
    cases hla : LabelCheck.atomLabel cells a with
    | error _ => simp [hla] at hl
    | ok la =>
      simp only [hla] at hl
      cases hlas : as.mapM (LabelCheck.atomLabel cells) with
      | error _ => simp [hlas] at hl
      | ok las =>
        simp only [hlas] at hl
        cases ha : a.eval .w64 st.cells with
        | none => simp [ha] at hev
        | some va =>
          simp only [ha] at hev
          cases has : as.mapM (Atom.eval .w64 st.cells) with
          | none => simp [has] at hev
          | some vas =>
            simp only [has] at hev; cases hev
            rcases List.mem_cons.1 hv with rfl | hmem
            · exact atom_refFree_of_label rc hla ha
            · exact atoms_refFree_of_labels rc hlas has v hmem

private theorem atom_target_nonref_rc {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {a : Atom} {v : Val} {p : Core.Path},
      a.eval .w64 st.cells = some v → v.target = some p →
      ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false
  | .var idx, v, p, hev, ht => by
    simp only [Atom.eval] at hev
    cases hc : cells[idx]? with
    | none =>
      have hnone : st.cells[idx]? = none := List.getElem?_eq_none_iff.2 (by
        rw [rc.1]; exact (List.getElem?_eq_none_iff.1 hc))
      simp [hnone] at hev
    | some c =>
      have hcell := rc.2 idx c v hc hev
      by_cases href : c.ref = true
      · obtain ⟨p', ht', _, tc, htc, hnref⟩ := hcell.2 href
        rw [ht] at ht'; cases ht'; exact ⟨tc, htc, hnref⟩
      · have hrf : Borrow.NoAlias.refFree v = true := hcell.1 (Bool.eq_false_iff.2 href)
        cases v <;> simp [Val.target, Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at ht hrf
  | .lit _ _, v, p, hev, ht => by simp [Atom.eval] at hev; obtain ⟨_, hev⟩ := hev; subst hev; simp [Val.target] at ht
  | .unit, v, p, hev, ht => by simp [Atom.eval] at hev; subst hev; simp [Val.target] at ht

private theorem args_target_nonref_rc {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {args : List Atom} {vals : List Val},
      args.mapM (Atom.eval .w64 st.cells) = some vals →
      ∀ v ∈ vals, ∀ p, v.target = some p →
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false
  | [], [], _, _, hv, _, _ => by simp at hv
  | a :: as, vals, hm, v, hv, p, ht => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases ha : a.eval .w64 st.cells with
    | none => simp [ha] at hm
    | some va =>
      simp only [ha] at hm
      cases has : as.mapM (Atom.eval .w64 st.cells) with
      | none => simp [has] at hm
      | some vas =>
        simp only [has] at hm; cases hm
        rcases List.mem_cons.1 hv with rfl | hmem
        · exact atom_target_nonref_rc rc ha ht
        · exact args_target_nonref_rc rc has v hmem p ht

private theorem passArg_refFree {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) {ty : Ty} {a : Atom} {l : LabelTree} {v p : Val}
    (harg : LabelCheck.argLabel cells ty a = .ok l)
    (hev : a.eval .w64 st.cells = some v)
    (hp : st.passArg ty v = some p) : Borrow.NoAlias.refFree p = true := by
  unfold Core.State.passArg at hp
  cases hbr : ty.isByRef with
  | false =>
    simp only [hbr] at hp; cases hp
    unfold LabelCheck.argLabel at harg
    cases ty <;> simp_all [Ty.isByRef]
    all_goals exact atom_refFree_of_label rc harg hev
  | true =>
    simp only [hbr] at hp
    have htc : ∀ path, v.target = some path →
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false :=
      fun path ht => atom_target_nonref_rc rc hev ht
    cases v with
    | ref path => exact state_get_refFree rc (htc path rfl) hp
    | slice arr start len =>
      cases hg : st.get arr with
      | none => simp [hg] at hp
      | some u =>
        simp only [hg] at hp
        cases u <;> simp only [Option.some.injEq, reduceCtorEq] at hp
        rename_i elems; subst hp
        have hrf := state_get_refFree rc (htc arr rfl) hg
        simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf ⊢
        exact allPointBelow_of_refFree _ (fun x hx =>
          refFree_of_allPointBelow hrf (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    | _ => simp at hp

private theorem passArgs_refFree {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree} {vals passed : List Val},
      LabelCheck.argLabels cells tys args = .ok ls →
      args.mapM (Atom.eval .w64 st.cells) = some vals →
      st.passArgs tys vals = some passed →
      ∀ p ∈ passed, Borrow.NoAlias.refFree p = true
  | [], [], _, vals, passed, _, hev, hpa, p, hp => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hev; subst hev
    simp only [Core.State.passArgs, Option.some.injEq] at hpa; subst hpa; cases hp
  | ty :: tys, a :: as, ls, vals, passed, hl, hev, hpa, p, hp => by
    simp only [LabelCheck.argLabels, List.mapM_cons, bind, Option.bind, Except.bind] at hl hev
    cases ha_l : LabelCheck.argLabel cells ty a with
    | error _ => simp [ha_l] at hl
    | ok l =>
      simp only [ha_l] at hl
      cases has_l : LabelCheck.argLabels cells tys as with
      | error _ => simp [has_l] at hl
      | ok _ =>
        cases ha : a.eval .w64 st.cells with
        | none => simp [ha] at hev
        | some va =>
          simp only [ha] at hev
          cases has : as.mapM (Atom.eval .w64 st.cells) with
          | none => simp [has] at hev
          | some vas =>
            simp only [has] at hev; cases hev
            simp only [Core.State.passArgs] at hpa
            cases h1 : st.passArg ty va with
            | none => simp [h1] at hpa
            | some pa =>
              cases h2 : st.passArgs tys vas with
              | none => simp [h1, h2] at hpa
              | some pas =>
                simp only [h1, h2, Option.some.injEq] at hpa; subst hpa
                rcases List.mem_cons.1 hp with rfl | hmem
                · exact passArg_refFree rc ha_l ha h1
                · exact passArgs_refFree rc has_l has h2 p hmem
  | ty :: tys, [], _, _, _, hl, _, _, _, _ => by
    simp [LabelCheck.argLabels, LabelCheck.refuse] at hl
  | [], a :: as, _, _, _, hl, _, _, _, _ => by
    simp [LabelCheck.argLabels, LabelCheck.refuse] at hl

private theorem ctCheck_ref_same_call {labels : Callee → Option FnLabels}
    {env : Oracle → Core.Env} {o : Oracle} (envOk : EnvLabelled labels env)
    {retTree : LabelTree} {cells : List LabelCheck.Cell} {out : LabelCheck.Out}
    {callee : Callee} {sig : Sig} {args : List Atom} {st : Core.State} {r : Core.Outcome}
    (hchk : LabelCheck.ctCheck ⟨labels, retTree⟩ cells false (.call callee sig args) = .ok out)
    (rc : RefClosed cells st)
    (ev : (Exp.call callee sig args).eval ⟨.w64, env o, o⟩ st = some r) :
    RefClosed cells r.state ∧
    (∀ v, r.signal = .normal v → Borrow.NoAlias.refFree v = true) ∧
    (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
      r.state.cells[idx]? = st.cells[idx]?) := by
  simp only [LabelCheck.ctCheck] at hchk
  obtain ⟨_, hcallLabel, _⟩ := ex_bind_ok hchk
  unfold LabelCheck.callLabel at hcallLabel
  cases hlab : labels callee with
  | none => simp [hlab, LabelCheck.refuse] at hcallLabel
  | some own =>
    simp only [hlab] at hcallLabel
    obtain ⟨ls, hls, _⟩ := ex_bind_ok hcallLabel
    simp only [Exp.eval] at ev
    cases hargs : args.mapM (Atom.eval .w64 st.cells) with
    | none => simp [hargs] at ev
    | some vals =>
      simp only [hargs] at ev
      cases hpa : st.passArgs sig.params vals with
      | none => simp [hpa] at ev
      | some passed =>
        simp only [hpa] at ev
        cases hcall : (Core.Ctx.call ⟨.w64, env o, o⟩ callee sig passed st.world) with
        | none => simp [hcall] at ev
        | some res =>
          simp only [hcall] at ev
          cases hwb : st.writeBack sig.params vals res.finals with
          | none => simp [hwb] at ev
          | some st' =>
            simp only [hwb, Option.map_some, Option.some.injEq] at ev; subst ev
            have hfree := passArgs_refFree rc hls hargs hpa
            have ⟨hres_rf, hfin_rf⟩ : Borrow.NoAlias.refFree res.result = true ∧
                ∀ f ∈ res.finals, Borrow.NoAlias.refFree f = true := by
              cases callee with
              | fn sym => exact envOk.refFree sym o passed st.world res hfree hcall
              | externC _ | syscall _ =>
                exact Borrow.NoAlias.callExtern_refFree (by simpa only [Core.Ctx.call] using hcall)
            have ⟨rc', href⟩ := rc.writeBack hfin_rf (args_target_nonref_rc rc hargs) hwb
            refine ⟨⟨rc'.1, rc'.2⟩, fun v hv => by cases hv; exact hres_rf, href⟩

private theorem refBound_eval_rc {cells : List LabelCheck.Cell} {st : Core.State}
    (rc : RefClosed cells st) {env : Core.Env} {o : Oracle}
    {bound : Exp} {cell : LabelCheck.Cell} {dir : Option (Nat × List Nat)} {rb : Core.Outcome}
    (hrb : LabelCheck.refBound cells bound = some (.ok (cell, dir)))
    (ev : bound.eval ⟨.w64, env, o⟩ st.tick = some rb) :
    (∃ v, rb.signal = .normal v ∧
      (cell.ref = false → Borrow.NoAlias.refFree v = true) ∧
      (cell.ref = true → ∃ p, v.target = some p ∧ p.root < cells.length ∧
        ∃ tc : LabelCheck.Cell, cells[cells.length - 1 - p.root]? = some tc ∧ tc.ref = false)) ∧
    rb.state.cells = st.cells := by
  unfold LabelCheck.refBound at hrb
  cases bound with
  | borrow _ p =>
    simp only [Option.some.injEq] at hrb
    obtain ⟨pl, hpl, heq⟩ := ex_bind_ok hrb
    split at heq
    · simp [LabelCheck.refuse] at heq
    · cases heq
      simp only [Exp.eval] at ev
      cases hres : p.resolve .w64 st.tick with
      | none => rw [hres] at ev; cases ev
      | some path =>
        simp only [hres, Option.map_some, Option.some.injEq] at ev; subst ev
        obtain ⟨hlt, tc, htc, hnref⟩ := place_resolve_nonref rc.tick hpl hres
        exact ⟨⟨.ref path, rfl, (fun h => by cases h), fun _ => ⟨path, rfl, hlt, tc, htc, hnref⟩⟩, rfl⟩
  | slice _ p lo hi =>
    simp only [Option.some.injEq] at hrb
    obtain ⟨pl, hpl, hrb⟩ := ex_bind_ok hrb
    obtain ⟨_, _, hrb⟩ := ex_bind_ok hrb
    obtain ⟨_, _, heq⟩ := ex_bind_ok hrb
    split at heq
    · cases heq
    · cases htr : pl.tree <;> simp only [htr] at heq
      · split at heq
        · cases heq
        · cases heq
          simp only [Exp.eval] at ev
          cases hlo : lo.evalScalar .w64 st.tick.cells .usize with
          | none => simp [hlo] at ev
          | some _ =>
            cases hhi : hi.evalScalar .w64 st.tick.cells .usize with
            | none => simp [hlo, hhi] at ev
            | some _ =>
              cases hres : p.resolve .w64 st.tick with
              | none => simp [hlo, hhi, hres] at ev
              | some path =>
                rw [hlo, hhi, hres] at ev
                cases hst : st.tick.get path with
                | none => simp [hst] at ev
                | some u =>
                  simp only [hst] at ev
                  cases u <;> simp only [reduceCtorEq] at ev
                  · split at ev
                    · simp only [Option.some.injEq] at ev; subst ev
                      rename_i elems _
                      have hagg : ∃ tc, cells[cells.length - 1 - path.root]? = some tc ∧ tc.ref = false ∧ path.root < cells.length := by
                        cases hp : p with
                        | var idx =>
                          simp only [hp, Core.Place.resolve, Core.State.tick] at hres
                          by_cases hlt_idx : idx < st.cells.length
                          · simp only [hlt_idx, ↓reduceIte, Option.some.injEq] at hres; subst hres
                            have hidx_c : idx < cells.length := rc.1 ▸ hlt_idx
                            have ⟨c, hc⟩ : ∃ c, cells[idx]? = some c := ⟨_, List.getElem?_eq_getElem hidx_c⟩
                            have hsub_st : st.cells.length - 1 - (st.cells.length - 1 - idx) = idx := by omega
                            have hsub_c : cells.length - 1 - (st.cells.length - 1 - idx) = idx := by rw [rc.1]; omega
                            by_cases hcr : c.ref = true
                            · unfold Core.State.get Core.State.cellAt at hst
                              have hlt2 : st.cells.length - 1 - idx < st.cells.length := by omega
                              simp only [Core.State.tick, hlt2, ↓reduceIte, hsub_st] at hst
                              cases hsv : st.cells[idx]? with
                              | none => rw [hsv] at hst; cases hst
                              | some v =>
                                simp only [hsv, Core.Val.get, Option.some.injEq] at hst; subst hst
                                obtain ⟨p', hp', -⟩ := (rc.2 idx c _ hc hsv).2 hcr
                                simp [Val.target] at hp'
                            · exact ⟨c, by simpa [hsub_c] using hc, Bool.eq_false_iff.2 hcr, by dsimp only; rw [← rc.1]; omega⟩
                          · simp [hlt_idx] at hres
                        | field _ _ | index _ _ | deref _ =>
                          have hpl' : LabelCheck.placeLabel cells p = .ok pl := by
                            simpa [hp, LabelCheck.viewPlace] using hpl
                          obtain ⟨hlt, tc, htc, hnref⟩ := place_resolve_nonref rc.tick hpl' hres
                          exact ⟨tc, htc, hnref, hlt⟩
                      obtain ⟨tc, htc, hnref, hlt⟩ := hagg
                      exact ⟨⟨_, rfl, (fun h => by cases h), fun _ => ⟨path, rfl, hlt, tc, htc, hnref⟩⟩, rfl⟩
                    · cases ev
                  · split at ev
                    · simp only [Option.some.injEq] at ev; subst ev
                      rename_i arr start len _
                      have hlt : path.root < st.cells.length := by
                        by_cases hlt_root : path.root < st.cells.length
                        · exact hlt_root
                        · simp [Core.State.get, Core.State.cellAt, Core.State.tick, hlt_root] at hst
                      rw [rc.1] at hlt
                      obtain ⟨hlt_arr, tc, htc, hnref⟩ := state_get_slice_nonref rc.tick hlt hst
                      exact ⟨⟨_, rfl, (fun h => by cases h), fun _ => ⟨arr, rfl, hlt_arr, tc, htc, hnref⟩⟩, rfl⟩
                    · cases ev
      · cases heq
  | atom a =>
    cases a with
    | var idx =>
      cases hc : cells[idx]? with
      | none => simp [hc] at hrb
      | some c =>
        simp only [hc] at hrb; split at hrb
        · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hrb
          obtain ⟨rfl, _⟩ := hrb
          simp only [Exp.eval, Atom.eval, Core.State.tick] at ev
          cases hv : st.cells[idx]? with
          | none => rw [hv] at ev; cases ev
          | some v =>
            rw [hv] at ev; simp only [Option.map_some, Option.some.injEq] at ev; subst ev
            obtain ⟨p, hp, hlt, tc, htc, hnref⟩ := (rc.2 idx c v hc hv).2 ‹_›
            exact ⟨⟨v, rfl, fun h => by simp_all, fun _ => ⟨p, hp, by omega, tc, htc, hnref⟩⟩, rfl⟩
        · cases hrb
    | _ => simp at hrb
  | read p =>
    cases p with
    | var idx =>
      cases hc : cells[idx]? with
      | none => simp [hc] at hrb
      | some c =>
        simp only [hc] at hrb; split at hrb
        · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hrb
          obtain ⟨rfl, _⟩ := hrb
          simp only [Exp.eval, Core.Place.resolve, Core.State.get, Core.State.cellAt, Core.State.tick] at ev
          by_cases hlt : idx < st.cells.length
          · simp only [hlt, ↓reduceIte] at ev
            have hsub : st.cells.length - 1 - (st.cells.length - 1 - idx) = idx := by omega
            have hlt2 : st.cells.length - 1 - idx < st.cells.length := by omega
            simp only [hlt2, ↓reduceIte, hsub] at ev
            cases hv : st.cells[idx]? with
            | none => rw [hv] at ev; cases ev
            | some v =>
              rw [hv] at ev; simp only [Core.Val.get, Option.map_some, Option.some.injEq] at ev; subst ev
              obtain ⟨p, hp, hlt, tc, htc, hnref⟩ := (rc.2 idx c v hc hv).2 ‹_›
              exact ⟨⟨v, rfl, fun h => by simp_all, fun _ => ⟨p, hp, by omega, tc, htc, hnref⟩⟩, rfl⟩
          · simp [hlt] at ev
        · cases hrb
    | _ => simp at hrb
  | _ => simp at hrb

private theorem iterate_ref_same {step : Nat → Core.State → Option Core.Outcome}
    {cells : List LabelCheck.Cell}
    (hstep : ∀ i s r, RefClosed cells s → step i s = some r →
      RefClosed cells r.state ∧
      (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        r.state.cells[idx]? = s.cells[idx]?)) :
    ∀ n i s r, RefClosed cells s → Exp.iterate step n i s = some r →
      RefClosed cells r.state ∧
      (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        r.state.cells[idx]? = s.cells[idx]?)
  | 0, _, s, r, rc, h => by simp [Exp.iterate] at h; subst h; exact ⟨rc, fun _ _ _ _ => rfl⟩
  | n + 1, i, s, r, rc, h => by
    simp only [Exp.iterate] at h
    cases hs : step i s with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h
      have ⟨rc1, h1⟩ := hstep i s o rc hs
      cases o with
      | mk sig st =>
        cases sig with
        | brk | ret _ => cases h; exact ⟨rc1, h1⟩
        | cont | normal _ =>
          have ⟨rc2, h2⟩ := iterate_ref_same hstep n (i + 1) st r rc1 h
          exact ⟨rc2, fun idx c hc hr => (h2 idx c hc hr).trans (h1 idx c hc hr)⟩

mutual
private theorem ctCheck_ref_same {labels : Callee → Option FnLabels}
    {env : Oracle → Core.Env} {o : Oracle} (envOk : EnvLabelled labels env) :
    ∀ (e : Exp) {retTree : LabelTree} {cells : List LabelCheck.Cell} {out : LabelCheck.Out}
      {st : Core.State} {r : Core.Outcome},
      LabelCheck.ctCheck ⟨labels, retTree⟩ cells false e = .ok out →
      RefClosed cells st →
      e.eval ⟨.w64, env o, o⟩ st = some r →
      RefClosed cells r.state ∧
      (∀ v, r.signal = .normal v → Borrow.NoAlias.refFree v = true) ∧
      (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        r.state.cells[idx]? = st.cells[idx]?)
  | .atom a, retTree, cells, out, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk; obtain ⟨_, hl, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev; obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ev
    exact ⟨rc.tick, (fun _ h => by cases h; exact atom_refFree_of_label rc hl hv), fun _ _ _ _ => rfl⟩
  | .bin op ty l r', _, _, _, st, r, _, rc, ev => by
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ev
    refine ⟨rc.tick, (fun _ h => by
      cases h
      have : ∃ s v, w = .scalar s v := by
        simp only [BinOp.apply] at hw
        by_cases hs : (ty.signed && op.isSigned) = true
        · simp only [hs, ↓reduceIte, BinOp.applySigned] at hw
          cases op <;> simp only [Scalar.result] at hw <;>
            (try (split at hw <;> cases hw)) <;> (try cases hw) <;> exact ⟨_, _, rfl⟩
        · simp only [Bool.eq_false_iff.2 hs, Bool.false_eq_true, ↓reduceIte, BinOp.applyNat] at hw
          cases op <;> simp only [Scalar.result] at hw <;>
            (try (split at hw <;> cases hw)) <;> (try cases hw) <;> exact ⟨_, _, rfl⟩
      obtain ⟨s, v, rfl⟩ := this
      simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow]),
      fun _ _ _ _ => rfl⟩
  | .checked op ty l r', _, _, _, st, r, _, rc, ev => by
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ev
    refine ⟨rc.tick, (fun _ h => by
      cases h; simp only [CheckedOp.apply] at hw
      split at hw
      · cases op <;> simp only [Option.some.injEq] at hw <;> subst hw <;>
          split <;> simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow, Val.ok, Val.err]
      · cases hw),
      fun _ _ _ _ => rfl⟩
  | .un op ty a, _, _, _, st, r, _, rc, ev => by
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ev
    refine ⟨rc.tick, (fun _ h => by
      cases h; rcases op <;> simp only [UnOp.apply] at hw <;>
        (try split at hw) <;> (try split at hw) <;> cases hw <;>
        simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow]),
      fun _ _ _ _ => rfl⟩
  | .len p, _, _, _, st, r, _, rc, ev => by
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    split at ev <;> cases ev
    all_goals exact ⟨rc.tick, (fun _ h => by cases h; rfl), fun _ _ _ _ => rfl⟩
  | .brk, _, _, _, st, r, _, rc, ev => by
    simp [Exp.eval] at ev; subst ev; exact ⟨rc.tick, (fun _ h => by cases h), fun _ _ _ _ => rfl⟩
  | .cont, _, _, _, st, r, _, rc, ev => by
    simp [Exp.eval] at ev; subst ev; exact ⟨rc.tick, (fun _ h => by cases h), fun _ _ _ _ => rfl⟩
  | .ret a, _, _, _, st, r, _, rc, ev => by
    simp only [Exp.eval] at ev; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 ev; subst h
    exact ⟨rc.tick, (fun _ h => by cases h), fun _ _ _ _ => rfl⟩
  | .borrow _ _, _, _, _, _, _, hchk, _, _ | .borrow2 _ _, _, _, _, _, _, hchk, _, _
  | .slice _ _ _ _, _, _, _, _, _, hchk, _, _ => by
    simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | .read p, _, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk; obtain ⟨pl, hpl, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev
    cases hres : p.resolve .w64 st with
    | none => simp [hres] at ev
    | some path =>
      simp only [hres] at ev; obtain ⟨v, hg, rfl⟩ := Option.map_eq_some_iff.1 ev
      obtain ⟨_, tc, htc, hnref⟩ := place_resolve_nonref rc hpl hres
      exact ⟨rc.tick, (fun _ h => by cases h; exact state_get_refFree rc ⟨tc, htc, hnref⟩ hg),
        fun _ _ _ _ => rfl⟩
  | .mk _ args, _, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk; obtain ⟨ls, hls, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev; obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 ev
    refine ⟨rc.tick, ?_, fun _ _ _ _ => rfl⟩
    intro _ h; cases h
    exact allPointBelow_of_refFree vs (atoms_refFree_of_labels rc hls hvs)
  | .ctor _ _ payload, _, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk; obtain ⟨l, hl, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev; obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ev
    refine ⟨rc.tick, ?_, fun _ _ _ _ => rfl⟩
    intro _ h; cases h
    simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow]
    exact atom_refFree_of_label rc hl hv
  | .call callee sig args, _, _, _, _, _, hchk, rc, ev =>
    ctCheck_ref_same_call envOk hchk rc ev
  | .seq a b, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨oa, ha, hchk⟩ := ex_bind_ok hchk
    have hae := CtSound.ctCheck_exit_false ⟨labels, retTree⟩ cells a oa ha
    simp only [hae, Bool.false_or] at hchk
    obtain ⟨ob, hb, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev
    cases eva : a.eval ⟨.w64, env o, o⟩ st.tick with
    | none => simp [eva] at ev
    | some ra =>
      have ⟨rc1, _, h1⟩ := ctCheck_ref_same envOk a ha rc.tick eva
      cases hsig : ra.signal with
      | brk | cont | ret _ =>
        rw [eva] at ev; cases ra; simp only at hsig; subst hsig; cases ev
        exact ⟨rc1, (fun _ h => by cases h), h1⟩
      | normal _ =>
        rw [eva] at ev; cases ra; simp only at hsig; subst hsig; simp only at ev
        have ⟨rc2, rf2, h2⟩ := ctCheck_ref_same envOk b hb rc1 ev
        exact ⟨rc2, rf2, fun idx c hc hr => (h2 idx c hc hr).trans (h1 idx c hc hr)⟩
  | .ite cond t e, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨_, _, hchk⟩ := ex_bind_ok hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    · obtain ⟨_, ht, hchk⟩ := ex_bind_ok hchk; obtain ⟨_, he, _⟩ := ex_bind_ok hchk
      simp only [Exp.eval] at ev
      cases hcond : cond.evalScalar .w64 st.cells .bool with
      | none => simp [hcond] at ev
      | some n =>
        simp only [hcond] at ev
        cases n with
        | zero => exact ctCheck_ref_same envOk e he (st := st.tick) rc.tick ev
        | succ m =>
          cases m with
          | zero => exact ctCheck_ref_same envOk t ht (st := st.tick) rc.tick ev
          | succ _ => simp at ev
  | .assign p rhs, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨orhs, hrhs, hchk⟩ := ex_bind_ok hchk; obtain ⟨pl, hpl, _⟩ := ex_bind_ok hchk
    simp only [Exp.eval] at ev
    cases evr : rhs.eval ⟨.w64, env o, o⟩ st.tick with
    | none => simp [evr] at ev
    | some rr =>
      have ⟨rc1, rf1, h1⟩ := ctCheck_ref_same envOk rhs hrhs rc.tick evr
      cases hsig : rr.signal with
      | brk | cont | ret _ =>
        rw [evr] at ev; cases rr; simp only at hsig; subst hsig; cases ev
        exact ⟨rc1, (fun _ h => by cases h), h1⟩
      | normal v =>
        rw [evr] at ev; cases rr; simp only at hsig; subst hsig; dsimp only at ev
        cases hres : p.resolve .w64 _ with
        | none => rw [hres] at ev; cases ev
        | some path =>
          rw [hres] at ev
          obtain ⟨st', hset, rfl⟩ := Option.map_eq_some_iff.1 ev
          have ⟨_, tc, htc, hnref⟩ := place_resolve_nonref rc1 hpl hres
          have ⟨rc2, h2⟩ := rc1.set (rf1 v rfl) hset ⟨tc, htc, hnref⟩
          exact ⟨rc2, (fun _ h => by cases h; rfl), fun idx c hc hr => (h2 idx c hc hr).trans (h1 idx c hc hr)⟩
  | .letIn ty bound body, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    simp only [Exp.eval] at ev
    split at hchk
    · next hrb =>
      obtain ⟨⟨cell, _⟩, heq, hchk⟩ := ex_bind_ok hchk
      split at hchk
      · simp at hchk
      · have hb := ex_unbind_ok hchk
        cases evb : bound.eval ⟨.w64, env o, o⟩ st.tick with
        | none => simp [evb] at ev
        | some rb =>
          subst heq
          have ⟨⟨v, hsig, hrf_b, htarget_b⟩, hc_eq⟩ := refBound_eval_rc rc hrb evb
          rw [evb] at ev; cases rb with | mk rsig rst =>
          simp only at hsig hc_eq; subst hsig
          dsimp only at ev
          obtain ⟨r', evbody, rfl⟩ := Option.map_eq_some_iff.1 ev
          have rc1 : RefClosed cells rst := ⟨by simp [hc_eq, rc.1], fun i ci u hci hu => by simp [hc_eq] at hu; exact rc.2 i ci u hci hu⟩
          have rc2 := rc1.push ⟨hrf_b, htarget_b⟩
          have ⟨rc3, rf3, h3⟩ := ctCheck_ref_same envOk body hb rc2 evbody
          refine ⟨rc3.pop, fun u hu => rf3 u hu, fun idx c hc hr => ?_⟩
          have hpop : r'.pop.state.cells[idx]? = r'.state.cells[idx + 1]? := by
            unfold Core.Outcome.pop Core.State.pop; cases r'.state.cells <;> rfl
          rw [hpop, h3 (idx + 1) c (by simpa using hc) hr]; simp [Core.State.push, hc_eq]
    · obtain ⟨ob, hb, hchk⟩ := ex_bind_ok hchk
      have hbe := CtSound.ctCheck_exit_false ⟨labels, retTree⟩ cells bound ob hb
      simp only [hbe, Bool.false_or] at hchk
      obtain ⟨obody, hbody, _⟩ := ex_bind_ok hchk
      have hbody' := retryLetTree_ok hbody
      cases evb : bound.eval ⟨.w64, env o, o⟩ st.tick with
      | none => simp [evb] at ev
      | some rb =>
        have ⟨rc1, rf1, h1⟩ := ctCheck_ref_same envOk bound hb rc.tick evb
        cases hsig : rb.signal with
        | brk | cont | ret _ =>
          rw [evb] at ev; cases rb; simp only at hsig; subst hsig; cases ev; exact ⟨rc1, (fun _ h => by cases h), h1⟩
        | normal v =>
          rw [evb] at ev; cases rb; simp only at hsig; subst hsig; dsimp only at ev
          obtain ⟨r', evbody, rfl⟩ := Option.map_eq_some_iff.1 ev
          have ⟨rc3, rf3, h3⟩ := ctCheck_ref_same envOk body hbody'
            (rc1.push ⟨fun _ => rf1 v rfl, fun h => by cases h⟩) evbody
          refine ⟨rc3.pop, fun u hu => rf3 u hu, fun idx c hc hr => ?_⟩
          have hpop : r'.pop.state.cells[idx]? = r'.state.cells[idx + 1]? := by
            unfold Core.Outcome.pop Core.State.pop; cases r'.state.cells <;> rfl
          rw [hpop, h3 (idx + 1) c (by simpa using hc) hr]; exact h1 idx c hc hr
  | .matchEnum scrut arms, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨pl, hpl, hchk⟩ := ex_bind_ok hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    · obtain ⟨_, har, _⟩ := ex_bind_ok hchk
      simp only [Exp.eval] at ev
      cases hres : scrut.resolve .w64 st with
      | none => simp [hres] at ev
      | some path =>
        simp only [hres] at ev
        cases hg : st.get path with
        | none => simp [hg] at ev
        | some v =>
          simp only [hg] at ev
          cases v with
          | enum tag payload =>
            simp only at ev
            obtain ⟨r', eva, rfl⟩ := Option.map_eq_some_iff.1 ev
            have ⟨_, tc, htc, hnref⟩ := place_resolve_nonref rc hpl hres
            have hrf := state_get_refFree rc ⟨tc, htc, hnref⟩ hg
            simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf
            have ⟨rc3, rf3, h3⟩ := ctCheckArms_ref_same envOk arms (ex_unbind_ok har)
              (rc.tick.push ⟨fun _ => hrf, fun h => by cases h⟩) eva
            refine ⟨rc3.pop, fun u hu => rf3 u hu, fun idx c hc hr => ?_⟩
            have hpop : r'.pop.state.cells[idx]? = r'.state.cells[idx + 1]? := by
              unfold Core.Outcome.pop Core.State.pop; cases r'.state.cells <;> rfl
            rw [hpop, h3 (idx + 1) c (by simpa using hc) hr]; rfl
          | _ => simp at ev
  | .switch scrut cases_ arms dflt, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨_, _, hchk⟩ := ex_bind_ok hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    · obtain ⟨_, har, hchk⟩ := ex_bind_ok hchk; obtain ⟨_, hd, _⟩ := ex_bind_ok hchk
      simp only [Exp.eval] at ev
      cases hs : scrut.evalNat .w64 st.cells with
      | none => simp [hs] at ev
      | some n =>
        simp only [hs] at ev
        cases hfc : Core.firstCase cases_ n with
        | some k => simp only [hfc] at ev; exact ctCheckArms_ref_same (o := o) (st := st.tick) envOk arms har rc.tick ev
        | none => simp only [hfc] at ev; exact ctCheck_ref_same (o := o) (st := st.tick) envOk dflt hd rc.tick ev
  | .loop ty lo hi limit body, retTree, cells, _, st, r, hchk, rc, ev => by
    simp only [LabelCheck.ctCheck] at hchk
    obtain ⟨_, _, hchk⟩ := ex_bind_ok hchk; obtain ⟨_, _, hchk⟩ := ex_bind_ok hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    · obtain ⟨_, hbody_u, _⟩ := ex_bind_ok hchk
      have hbody := ex_unbind_ok hbody_u
      simp only [Exp.eval] at ev
      cases hlo : lo.evalScalar .w64 st.cells ty with
      | none => simp [hlo] at ev
      | some l =>
        cases hhi : hi.evalScalar .w64 st.cells ty with
        | none => simp [hlo, hhi] at ev
        | some h =>
          simp only [hlo, hhi] at ev
          split at ev
          · have hstep : ∀ i s r', RefClosed cells s →
                (body.eval ⟨.w64, env o, o⟩ (s.push (.scalar ty i))).map Core.Outcome.pop = some r' →
                RefClosed cells r'.state ∧
                (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
                  r'.state.cells[idx]? = s.cells[idx]?) := by
              intro i s r' rcs hs
              obtain ⟨r0, evb, rfl⟩ := Option.map_eq_some_iff.1 hs
              have rc2 := rcs.push (new := ⟨.leaf false, false⟩) (v := .scalar ty i)
                ⟨fun _ => rfl, fun h => by simp at h⟩
              have ⟨rc3, _, h3⟩ := ctCheck_ref_same envOk body hbody rc2 evb
              refine ⟨rc3.pop, fun idx c hc hr => ?_⟩
              have hpop : r0.pop.state.cells[idx]? = r0.state.cells[idx + 1]? := by
                unfold Core.Outcome.pop Core.State.pop; cases r0.state.cells <;> rfl
              rw [hpop, h3 (idx + 1) c (by simpa using hc) hr]; rfl
            have ⟨rc', href⟩ := iterate_ref_same hstep (h - l) l st.tick r rc.tick ev
            exact ⟨rc', fun v hv => by rw [iterate_normal_unit (h - l) l st.tick r ev v hv]; rfl, href⟩
          · simp at ev

private theorem ctCheckArms_ref_same {labels : Callee → Option FnLabels}
    {env : Oracle → Core.Env} {o : Oracle} (envOk : EnvLabelled labels env) :
    ∀ (arms : ExpList) {retTree : LabelTree} {cells : List LabelCheck.Cell}
      {out : LabelCheck.Out} {k : Nat} {st : Core.State} {r : Core.Outcome},
      LabelCheck.ctCheckArms ⟨labels, retTree⟩ cells false arms = .ok out →
      RefClosed cells st →
      arms.evalArm ⟨.w64, env o, o⟩ k st = some r →
      RefClosed cells r.state ∧
      (∀ v, r.signal = .normal v → Borrow.NoAlias.refFree v = true) ∧
      (∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
        r.state.cells[idx]? = st.cells[idx]?)
  | .nil, _, _, _, _, _, _, _, _, ev => by simp [ExpList.evalArm] at ev
  | .cons arm rest, retTree, cells, out, k, st, r, hchk, rc, ev => by
    unfold LabelCheck.ctCheckArms at hchk
    obtain ⟨o1, ha, hchk⟩ := ex_bind_ok hchk; obtain ⟨o2, hr, _⟩ := ex_bind_ok hchk
    cases k with
    | zero => exact ctCheck_ref_same envOk arm ha rc ev
    | succ k' => exact ctCheckArms_ref_same envOk rest hr rc ev
end

public theorem ctCheck_refAgree_of_holds {labels : Callee → Option FnLabels}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {res : LabelTree}
    {cells : List LabelCheck.Cell} {e : Exp} {out : LabelCheck.Out}
    {st₁ st₂ : Core.State} {r₁ r₂ : Core.Outcome}
    (envOk : LabelSound.EnvLabelled labels env)
    (hchk : LabelCheck.ctCheck ⟨labels, res⟩ cells false e = .ok out)
    (rel : LabelSound.Rel labels cells st₁ st₂)
    (hagree : RefAgree cells st₁ st₂)
    (ev₁ : e.eval ⟨.w64, env o₁, o₁⟩ st₁ = some r₁)
    (ev₂ : e.eval ⟨.w64, env o₂, o₂⟩ st₂ = some r₂) :
    RefAgree cells r₁.state r₂.state := by
  have href₁ := (ctCheck_ref_same envOk e hchk (RefClosed.of_holds rel.holds₁) ev₁).2.2
  have href₂ := (ctCheck_ref_same (o := o₂) envOk e hchk (RefClosed.of_holds rel.holds₂) ev₂).2.2
  intro idx c hc hr
  rw [href₁ idx c hc hr, href₂ idx c hc hr]; exact hagree idx c hc hr

/-- `DestAgree` guarded by `ty = some t`. -/
@[expose] public def DestAgreeFor (ty : Option Ty) (alloc : Alloc) (dest : Dest)
    (fst₁ fst₂ : Flat.State 64) : Prop :=
  ∀ t, ty = some t → DestAgree alloc dest fst₁ fst₂

private theorem DestAgreeFor.of_keeps_none {run₁ run₂ : Run .w64} {scope : Scope}
    {a₀ a₁ : Alloc} {ty₁ ty₂ ty : Option Ty} {dest : Dest}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hd : DestAgreeFor ty a₀ dest fst₁ fst₂) (hg : a₀.Grows a₁)
    (hcells : cellsOf run₁ scope = cellsOf run₂ scope)
    (dok₁ : ∀ t, ty = some t → DestOk run₁ scope a₀ fst₁ t dest)
    (k₁ : Keeps run₁ scope a₀ ty₁ .none fst₁ fst₁')
    (k₂ : Keeps run₂ scope a₀ ty₂ .none fst₂ fst₂') :
    DestAgreeFor ty a₁ dest fst₁' fst₂' := by
  intro t ht a o heq
  obtain ⟨heq_s, hlt⟩ := hd t ht a o heq
  have hdo₁ := dok₁ t ht
  have hslot₁ := k₁.slots a hlt (fun c hc hm => absurd hm (hdo₁.fresh.1 a (by simp [heq, destSlots]) c hc))
    (by simp [destWrites])
  have hslot₂ := k₂.slots a hlt (fun c hc hm =>
    absurd hm (hdo₁.fresh.1 a (by simp [heq, destSlots]) c (hcells ▸ hc)))
    (by simp [destWrites])
  exact ⟨by rw [hslot₁, hslot₂, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩

private theorem CtInv.realloc {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {a₀ a₁ : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂) (hg : a₀.Grows a₁) :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₁ st₁ st₂ fst₁ fst₂ :=
  { inv₁ := ct.inv₁.realloc (ct.inv₁.allocated.grow hg),
    inv₂ := ct.inv₂.realloc (ct.inv₂.allocated.grow hg),
    rel := ct.rel, refAgree := ct.refAgree, hsl := ct.hsl,
    ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂, dataAddrEq := ct.dataAddrEq,
    hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }

private theorem visits_seq_right {ctx : Core.Ctx} {first second : Exp} {st st' : Core.State}
    {v : Val} (ev : first.eval ctx st.tick = some ⟨.normal v, st'⟩) :
    ∀ x ∈ Borrow.NoAlias.visits ctx second st', x ∈ Borrow.NoAlias.visits ctx (.seq first second) st := by
  intro x hx; rw [Borrow.NoAlias.visits.eq_def]; simp [ev, hx]

private theorem Finish.ne_outOfFuel {run : Run .w64} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {fst₀ : Flat.State 64} {out : Core.Outcome}
    {fout : Flat.Outcome 64} (h : Finish run scope alloc ty dest fst₀ out fout) :
    fout ≠ .outOfFuel := by
  cases fout <;> simp_all [Finish]

private theorem Finish.stop_or {run : Run .w64} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {fst₀ : Flat.State 64} {out : Core.Outcome}
    {fout : Flat.Outcome 64} (h : Finish run scope alloc ty dest fst₀ out fout)
    (hns : ∀ v, out.signal ≠ .normal v) :
    (∃ d s', fout = .branch d s') ∨ (∃ vs s', fout = .ret vs s') := by
  cases fout with
  | normal _ => exfalso; cases hsig : out.signal <;> simp_all [Finish]
  | branch d s' => exact .inl ⟨d, s', rfl⟩
  | ret vs s' => exact .inr ⟨vs, s', rfl⟩
  | stuck | outOfFuel => simp [Finish] at h

private theorem CtInv.tick {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {alloc : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁.tick st₂.tick
      { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
  { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }

private theorem ctInv_of_finish_normal {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {e₀ e : Exp} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {scope : Scope} {alloc mid : Alloc}
    {ty₁ ty₂ : Option Ty} {dest₁ dest₂ : Dest}
    {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {v₁ v₂ : Val} {st₁' st₂' : Core.State} {ctOut : LabelCheck.Out}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₀)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok ctOut)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂, TypeSound.Typed run₂.core x)
    (ev₁ : e.eval run₁.core st₁ = some ⟨.normal v₁, st₁'⟩)
    (ev₂ : e.eval run₂.core st₂ = some ⟨.normal v₂, st₂'⟩)
    (fin₁ : Finish run₁ scope mid ty₁ dest₁ fst₁ ⟨.normal v₁, st₁'⟩ (.normal fst₁'))
    (fin₂ : Finish run₂ scope mid ty₂ dest₂ fst₂ ⟨.normal v₂, st₂'⟩ (.normal fst₂')) :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope mid st₁' st₂' fst₁' fst₂' := by
  have lk := rctx.lock hchk ct.rel htyp₁ htyp₂ hsub ev₁ ev₂
  have href₁ := (ctCheck_ref_same rctx.envOk e hchk (RefClosed.of_holds ct.rel.holds₁)
    (r := ⟨.normal v₁, st₁'⟩) (by rw [← rctx.env₁]; exact ev₁)).2.2
  have href₂ := (ctCheck_ref_same (o := o₂) rctx.envOk e hchk (RefClosed.of_holds ct.rel.holds₂)
    (r := ⟨.normal v₂, st₂'⟩) (by rw [← rctx.env₂]; exact ev₂)).2.2
  obtain ⟨_, _, hinv₁, _⟩ := fin₁
  obtain ⟨_, _, hinv₂, _⟩ := fin₂
  exact
    { inv₁ := hinv₁
      inv₂ := hinv₂
      rel := lk.rel
      refAgree := fun idx c hc hr => by
        rw [href₁ idx c hc hr, href₂ idx c hc hr]; exact ct.refAgree idx c hc hr
      hsl := ct.hsl
      ctx₁ := ct.ctx₁
      ctx₂ := ct.ctx₂
      dataAddrEq := by rw [hinv₁.dataAddr, hinv₂.dataAddr, ← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
      hiddenEq := ct.hiddenEq
      targetsEq := ct.targetsEq
      freeEq := ct.freeEq }

private theorem CtRunCtx.mono {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {e₁ e₂ : Exp}
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₂)
    (hc : ∀ sym sig, (sym, sig) ∈ Lower.callSites e₁ → (sym, sig) ∈ Lower.callSites e₂) :
    CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₁ :=
  { env₁ := rctx.env₁, env₂ := rctx.env₂, envOk := rctx.envOk, ext := rctx.ext, agree := rctx.agree,
    fcallees := { fns := fun s sg h => rctx.fcallees.fns s sg (hc s sg h) },
    calls := fun s sg h => rctx.calls s sg (hc s sg h) }

private theorem seq_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {first second : Exp} {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihFirst : ∀ {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
      {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat} {ctOut : LabelCheck.Out},
      CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ first →
      Before run₁ low chk first st₁ fst₁ → Before run₂ low chk first st₂ fst₂ →
      first.eval run₁.core st₁ = some out₁ → first.eval run₂.core st₂ = some out₂ →
      (∀ x ∈ Borrow.NoAlias.visits run₁.core first st₁, TypeSound.Typed run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits run₂.core first st₂, TypeSound.Typed run₂.core x) →
      LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false first = .ok ctOut →
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false first = true →
      DestAgreeFor chk.ty low.before low.dest fst₁ fst₂ →
      Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁) →
      Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂) →
      PairEnds lctx₁ lctx₂ low.code fst₁ fst₂ (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (ihSecond : ∀ {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
      {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat} {ctOut : LabelCheck.Out},
      CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ second →
      Before run₁ low chk second st₁ fst₁ → Before run₂ low chk second st₂ fst₂ →
      second.eval run₁.core st₁ = some out₁ → second.eval run₂.core st₂ = some out₂ →
      (∀ x ∈ Borrow.NoAlias.visits run₁.core second st₁, TypeSound.Typed run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits run₂.core second st₂, TypeSound.Typed run₂.core x) →
      LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false second = .ok ctOut →
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false second = true →
      DestAgreeFor chk.ty low.before low.dest fst₁ fst₂ →
      Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁) →
      Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂) →
      PairEnds lctx₁ lctx₂ low.code fst₁ fst₂ (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (simFirst : ExpSim .w64 first) (simSecond : ExpSim .w64 second)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.seq first second))
    (b₁ : Before run₁ low chk (.seq first second) st₁ fst₁)
    (b₂ : Before run₂ low chk (.seq first second) st₂ fst₂)
    (ev₁ : (Exp.seq first second).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.seq first second).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.seq first second) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.seq first second) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.seq first second) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.seq first second) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨codeFirst, mid, lowFirst, codeSecond, _, lowSecond, code, rfl⟩ := by
    simpa only [lowerExp_seq, M.bind_ok, M.pure_ok, seqs] using b₁.lowered
  obtain ⟨tyFirst, typedFirst, typedSecond⟩ := by simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  obtain ⟨_, b₀⟩ := b₁.borrowed; obtain ⟨_, borrowFirst, borrowSecond⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using b₀
  have ⟨hlowF, hlowS⟩ : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false first = true ∧
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false second = true := by
    simpa only [ctLowerOk, Bool.and_eq_true] using hlowOk
  simp only [LabelCheck.ctCheck] at hchk
  obtain ⟨oa, ha, hchk⟩ := ex_bind_ok hchk
  have hae := CtSound.ctCheck_exit_false ⟨lctx₁.labels, retTree⟩ cells first oa ha
  simp only [hae, Bool.false_or] at hchk
  obtain ⟨ob, hb, _⟩ := ex_bind_ok hchk
  have growsFirst := lowerExp_grows first low.scope .none low.before _ _ lowFirst
  have growsSecond := lowerExp_grows second low.scope low.dest mid _ _ lowSecond
  simp only [Exp.eval] at ev₁ ev₂
  cases evF₁ : first.eval run₁.core st₁.tick with
  | none => simp [evF₁] at ev₁
  | some outF₁ =>
    cases evF₂ : first.eval run₂.core st₂.tick with
    | none => simp [evF₂] at ev₂
    | some outF₂ =>
      have mkB : ∀ {run : Run .w64} {st : Core.State} {fst : Flat.State 64},
          Before run low chk (.seq first second) st fst →
          Before run ⟨low.scope, .none, low.before, mid, codeFirst⟩
            ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩
            first st.tick { fst with cost := fst.cost + 1 } := fun b =>
        { lowered := lowFirst, fits := Nat.le_trans growsSecond.size b.fits, typed := typedFirst,
          workFits := Nat.le_trans growsSecond.work b.workFits, borrowed := ⟨_, borrowFirst⟩,
          agrees := b.agrees,
          callees := b.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
          inv := b.inv.tick,
          sound := fun v m => b.sound v (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ m)),
          dest := fun _ _ => DestOk.none }
      have bF₁ := mkB b₁; have bF₂ := mkB b₂
      obtain ⟨fF₁, finF₁⟩ := simFirst run₁ _ _ st₁.tick { fst₁ with cost := fst₁.cost + 1 } outF₁ bF₁ evF₁
      obtain ⟨fF₂, finF₂⟩ := simFirst run₂ _ _ st₂.tick { fst₂ with cost := fst₂.cost + 1 } outF₂ bF₂ evF₂
      have hsubF : ∀ sym sig, (sym, sig) ∈ Lower.callSites first → (sym, sig) ∈ Lower.callSites (.seq first second) :=
        fun _ _ h => List.mem_append_left _ h
      have rctxF := rctx.mono hsubF
      have htF₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core first st₁.tick, TypeSound.Typed run₁.core x :=
        fun x hx => htyp₁ x (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have htF₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core first st₂.tick, TypeSound.Typed run₂.core x :=
        fun x hx => htyp₂ x (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hpF := ihFirst (low := ⟨low.scope, .none, low.before, mid, codeFirst⟩)
        (chk := ⟨chk.ctx, tyFirst, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx second⟩)
        ct.tick rctxF bF₁ bF₂ evF₁ evF₂ htF₁ htF₂ ha hlowF (fun _ _ => DestAgree.nonMem (by simp)) finF₁ finF₂
      have lkF := rctx.lock ha ct.rel.tick htF₁ htF₂ hsubF evF₁ evF₂
      rw [← code]
      have hsig := lkF.agree
      cases hs₁ : outF₁.signal with
      | brk | cont | ret _ =>
        have hs₂ : ∀ v, outF₂.signal ≠ .normal v := by
          cases hs₂' : outF₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
        have hp_stop := PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
          (PairEnds.seq_stop (b := codeSecond) hpF
            (Finish.stop_or finF₁ (fun _ h => by rw [hs₁] at h; cases h))
            (Finish.stop_or finF₂ hs₂))
        exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm hp_stop
          (Finish.ne_outOfFuel finF₁) (Finish.ne_outOfFuel finF₂) (code ▸ fin₁) (code ▸ fin₂)
      | normal v₁ =>
        have ⟨v₂, hs₂⟩ : ∃ v₂, outF₂.signal = .normal v₂ := by
          cases hs₂' : outF₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
          all_goals (exfalso; rw [hae] at hsig; simp at hsig)
        cases outF₁ with | mk sigF₁ stF₁ =>
        cases outF₂ with | mk sigF₂ stF₂ =>
        simp only at hs₁ hs₂; subst hs₁ hs₂
        cases hflat₁ : Flat.exec run₁.flat fF₁ codeFirst { fst₁ with cost := fst₁.cost + 1 } <;>
          rw [hflat₁] at finF₁ <;> simp [Finish] at finF₁
        cases hflat₂ : Flat.exec run₂.flat fF₂ codeFirst { fst₂ with cost := fst₂.cost + 1 } <;>
          rw [hflat₂] at finF₂ <;> simp [Finish] at finF₂
        rename_i fst₁' fst₂'
        have ct' := (ctInv_of_finish_normal ct.tick rctx hsubF ha htF₁ htF₂ evF₁ evF₂ finF₁ finF₂).realloc growsFirst
        obtain ⟨kF₁, ⟨tF, htF, _⟩, _, _⟩ := finF₁
        obtain ⟨kF₂, _, _, _⟩ := finF₂
        have kF₁' := kF₁.restart (fst₀ := fst₁) rfl rfl
        have kF₂' := kF₂.restart (fst₀ := fst₂) rfl rfl
        have hd' := DestAgreeFor.of_keeps_none hd growsFirst ct.cellsOf_eq b₁.dest kF₁' kF₂'
        have evS₁ : second.eval run₁.core stF₁ = some out₁ := by rw [evF₁] at ev₁; exact ev₁
        have evS₂ : second.eval run₂.core stF₂ = some out₂ := by rw [evF₂] at ev₂; exact ev₂
        have htypedS : Check.typeOf chk.ctx second = .ok chk.ty := by
          subst htF; dsimp only at typedSecond; split at typedSecond <;>
            simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        have bS₁ : Before run₁ ⟨low.scope, low.dest, mid, low.after, codeSecond⟩
            ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ second stF₁ fst₁' :=
          { lowered := lowSecond, fits := b₁.fits, workFits := b₁.workFits, typed := htypedS,
            borrowed := ⟨_, borrowSecond⟩, agrees := b₁.agrees,
            callees := b₁.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
            inv := ct'.inv₁, dest := fun t ht => ((b₁.dest t ht).keep kF₁' growsFirst).1,
            sound := fun v m => b₁.sound v (visits_seq_right evF₁ v m) }
        have bS₂ : Before run₂ ⟨low.scope, low.dest, mid, low.after, codeSecond⟩
            ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩ second stF₂ fst₂' :=
          { lowered := lowSecond, fits := b₂.fits, workFits := b₂.workFits, typed := htypedS,
            borrowed := ⟨_, borrowSecond⟩, agrees := b₂.agrees,
            callees := b₂.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
            inv := ct'.inv₂, dest := fun t ht => ((b₂.dest t ht).keep kF₂' growsFirst).1,
            sound := fun v m => b₂.sound v (visits_seq_right evF₂ v m) }
        obtain ⟨fS₁, finS₁⟩ := simSecond run₁ _ _ stF₁ fst₁' out₁ bS₁ evS₁
        obtain ⟨fS₂, finS₂⟩ := simSecond run₂ _ _ stF₂ fst₂' out₂ bS₂ evS₂
        have hsubS : ∀ sym sig, (sym, sig) ∈ Lower.callSites second → (sym, sig) ∈ Lower.callSites (.seq first second) :=
          fun _ _ h => List.mem_append_right _ h
        have rctxS := rctx.mono hsubS
        have htS₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core second stF₁, TypeSound.Typed run₁.core x :=
          fun x hx => htyp₁ x (visits_seq_right evF₁ x hx)
        have htS₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core second stF₂, TypeSound.Typed run₂.core x :=
          fun x hx => htyp₂ x (visits_seq_right evF₂ x hx)
        have hpS := ihSecond (low := ⟨low.scope, low.dest, mid, low.after, codeSecond⟩)
          (chk := ⟨chk.ctx, chk.ty, chk.loans, chk.liveAfter⟩)
          ct' rctxS bS₁ bS₂ evS₁ evS₂ htS₁ htS₂ hb hlowS hd' finS₁ finS₂
        have hpF_r : PairReaches lctx₁ lctx₂ codeFirst { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } fst₁' fst₂' := by
          obtain ⟨hn₁, _, hn₂, _, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := hpF
          exact ⟨f₁, f₂, tr, e₁.trans hflat₁, e₂.trans hflat₂, l₁, l₂⟩
        exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm
          (PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂) (PairEnds.seq_normal hpF_r hpS))
          (Finish.ne_outOfFuel finS₁) (Finish.ne_outOfFuel finS₂) (code ▸ fin₁) (code ▸ fin₂)

@[expose] public def PairEndsHyp (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) (e : Exp) : Prop :=
  ∀ {retTree : LabelTree} {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat},
    CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂ →
    CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e →
    Before run₁ low chk e st₁ fst₁ → Before run₂ low chk e st₂ fst₂ →
    e.eval run₁.core st₁ = some out₁ → e.eval run₂.core st₂ = some out₂ →
    (∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁, TypeSound.Typed run₁.core x) →
    (∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂, TypeSound.Typed run₂.core x) →
    LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok ctOut →
    ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false e = true →
    DestAgreeFor chk.ty low.before low.dest fst₁ fst₂ →
    Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁) →
    Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂) →
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂)

private theorem visits_ite_then {ctx : Core.Ctx} {cond : Atom} {t e : Exp} {st : Core.State}
    (hc : cond.evalScalar ctx.width st.cells .bool = some 1) :
    ∀ x ∈ Borrow.NoAlias.visits ctx t st.tick, x ∈ Borrow.NoAlias.visits ctx (.ite cond t e) st := by
  intro x hx; rw [Borrow.NoAlias.visits.eq_def]; simp [hc, hx]

private theorem visits_ite_else {ctx : Core.Ctx} {cond : Atom} {t e : Exp} {st : Core.State}
    (hc : cond.evalScalar ctx.width st.cells .bool = some 0) :
    ∀ x ∈ Borrow.NoAlias.visits ctx e st.tick, x ∈ Borrow.NoAlias.visits ctx (.ite cond t e) st := by
  intro x hx; rw [Borrow.NoAlias.visits.eq_def]; simp [hc, hx]

private theorem ite_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {cond : Atom} {t e : Exp} {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihT : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ t)
    (ihE : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e)
    (simT : ExpSim .w64 t) (simE : ExpSim .w64 e)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.ite cond t e))
    (b₁ : Before run₁ low chk (.ite cond t e) st₁ fst₁)
    (b₂ : Before run₂ low chk (.ite cond t e) st₂ fst₂)
    (ev₁ : (Exp.ite cond t e).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.ite cond t e).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.ite cond t e) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.ite cond t e) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.ite cond t e) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.ite cond t e) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨⟨condCode, op⟩, afterCond, condOk, thenCode, afterThen, thenOk, elseCode, _, elseOk, code, rfl⟩ := by
    simpa only [lowerExp_ite, M.bind_ok, M.pure_ok, seqs] using b₁.lowered
  dsimp only at code
  obtain ⟨-, -, tyThen, typedThen, tyElse, typedElse, join⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  obtain ⟨sameThen, sameElse⟩ := join_some join
  obtain ⟨_, b₀⟩ := b₁.borrowed
  obtain ⟨-, -, _, borrowThen, _, borrowElse, -⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using b₀
  have ⟨hlowT, hlowE⟩ : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false t = true ∧
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false e = true := by
    simpa only [ctLowerOk, Bool.and_eq_true] using hlowOk
  simp only [LabelCheck.ctCheck] at hchk
  obtain ⟨lc, hlc, hchk⟩ := ex_bind_ok hchk
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  · obtain ⟨_, ht_chk, hchk⟩ := ex_bind_ok hchk; obtain ⟨_, he_chk, _⟩ := ex_bind_ok hchk
    have hc_pub : lc.isSecret = false := by simp_all
    have growsCond := grows_atomOperand low.scope cond low.before _ _ condOk
    have growsThen := lowerExp_grows t low.scope low.dest afterCond _ _ thenOk
    have growsElse := lowerExp_grows e low.scope low.dest afterThen _ _ elseOk
    simp only [Exp.eval, b₁.inv.runOk.coreWidth, b₂.inv.runOk.coreWidth] at ev₁ ev₂
    cases hc₁ : cond.evalScalar .w64 st₁.cells .bool with
    | none => simp [hc₁] at ev₁
    | some n₁ =>
      cases hc₂ : cond.evalScalar .w64 st₂.cells .bool with
      | none => simp [hc₂] at ev₂
      | some n₂ =>
        have condEv₁ := Atom.evalScalar_eval hc₁
        have condEv₂ := Atom.evalScalar_eval hc₂
        have hv_eq : Val.scalar .bool n₁ = Val.scalar .bool n₂ := by
          have heq := (ct.rel.atom_eq (width := .w64) hlc hc_pub).symm.trans condEv₁ |>.symm.trans condEv₂
          cases heq; rfl
        cases hv_eq
        obtain ⟨fstC₁, fstC₂, hpC, fC₁, fC₂, hword₁, hword₂⟩ :=
          atomOperand_pairReaches ct.tick condOk (by simpa [Core.State.tick] using condEv₁) (by simpa [Core.State.tick] using condEv₂)
        have hw₁ : Flat.Operand.eval fstC₁.frame op = BitVec.ofNat 64 (Scalar.word .w64 .bool n₁) := by
          obtain ⟨_, fstC₁', execC₁, _, opW₁⟩ := atomOperand_word b₁.inv.tick condOk condEv₁
          obtain ⟨fC₁', execC₁'⟩ := hpC.reach₁
          have heq : Flat.Outcome.normal (fstC₁' : Flat.State 64) = Flat.Outcome.normal fstC₁ :=
            exec_det (by erw [← ct.ctx₁]; exact execC₁) (by intro h; cases h) execC₁' (by intro h; cases h)
          cases heq; exact opW₁
        have hw₂ : Flat.Operand.eval fstC₂.frame op = BitVec.ofNat 64 (Scalar.word .w64 .bool n₁) := by
          obtain ⟨_, fstC₂', execC₂, _, opW₂⟩ := atomOperand_word b₂.inv.tick condOk condEv₂
          obtain ⟨fC₂', execC₂'⟩ := hpC.reach₂
          have heq : Flat.Outcome.normal (fstC₂' : Flat.State 64) = Flat.Outcome.normal fstC₂ :=
            exec_det (by erw [← ct.ctx₂]; exact execC₂) (by intro h; cases h) execC₂' (by intro h; cases h)
          cases heq; exact opW₂
        have ctC := ct.tick.fresh fC₁ fC₂ growsCond
        have hdC : DestAgreeFor chk.ty afterCond low.dest fstC₁ fstC₂ := fun ty ht a o heq => by
          obtain ⟨heq_s, hlt⟩ := hd ty ht a o heq
          exact ⟨by rw [fC₁.slots a hlt, fC₂.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt growsCond.slots⟩
        rw [hc₁] at ev₁; rw [hc₂] at ev₂
        cases n₁ with
        | zero =>
          have hzero : BitVec.ofNat 64 (Scalar.word .w64 .bool 0) = 0 := by decide
          have mkBE : ∀ {run : Run .w64} {st : Core.State} {fst fstC : Flat.State 64},
              Before run low chk (.ite cond t e) st fst →
              OnlyFresh low.before { fst with cost := fst.cost + 1 } fstC →
              Atom.evalScalar .w64 st.cells .bool cond = some 0 →
              Before run ⟨low.scope, low.dest, afterThen, low.after, elseCode⟩
                ⟨chk.ctx, tyElse, chk.loans, chk.liveAfter⟩ e st.tick fstC := fun b fC hcond =>
            { lowered := elseOk, fits := b.fits, workFits := b.workFits,
              typed := typedElse, borrowed := ⟨_, borrowElse⟩,
              agrees := b.agrees,
              callees := b.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
              inv := (fC.inv b.inv.tick).realloc (b.inv.tick.allocated.grow (growsCond.trans growsThen)),
              dest := fun ty ht => ((b.dest ty (sameElse ty ht)).keep (Keeps.tick.then fC.keeps) (growsCond.trans growsThen)).1,
              sound := fun v m => b.sound v (visits_ite_else (by rw [b.inv.runOk.coreWidth]; exact hcond) v m) }
          have bE₁ := mkBE b₁ fC₁ hc₁; have bE₂ := mkBE b₂ fC₂ hc₂
          obtain ⟨fE₁, finE₁⟩ := simE run₁ _ _ st₁.tick fstC₁ out₁ bE₁ ev₁
          obtain ⟨fE₂, finE₂⟩ := simE run₂ _ _ st₂.tick fstC₂ out₂ bE₂ ev₂
          have hsubE : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites (.ite cond t e) :=
            fun _ _ h => by simp [Lower.callSites, h]
          have rctxE := rctx.mono hsubE
          have htE₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁.tick, TypeSound.Typed run₁.core x :=
            fun x hx => htyp₁ x (visits_ite_else (by rw [b₁.inv.runOk.coreWidth]; exact hc₁) x hx)
          have htE₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂.tick, TypeSound.Typed run₂.core x :=
            fun x hx => htyp₂ x (visits_ite_else (by rw [b₂.inv.runOk.coreWidth]; exact hc₂) x hx)
          have hpE := ihE (low := ⟨low.scope, low.dest, afterThen, low.after, elseCode⟩)
            (chk := ⟨chk.ctx, tyElse, chk.loans, chk.liveAfter⟩)
            (ctC.realloc growsThen) rctxE bE₁ bE₂ ev₁ ev₂ htE₁ htE₂ he_chk hlowE
            (fun ty ht a o heq => ⟨(hdC ty (sameElse ty ht) a o heq).1, Nat.lt_of_lt_of_le (hdC ty (sameElse ty ht) a o heq).2 growsThen.slots⟩)
            finE₁ finE₂
          have hp_ite := PairEnds.ite_false (t := thenCode) (hw₁.trans hzero) (hw₂.trans hzero) hpE
          rw [← code]
          exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm
            (PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂) (PairEnds.seq_normal hpC hp_ite))
            (Finish.ne_outOfFuel finE₁) (Finish.ne_outOfFuel finE₂) (code ▸ fin₁) (code ▸ fin₂)
        | succ m =>
          cases m with
          | succ _ => simp at ev₁
          | zero =>
            rw [show (0 + 1 : Nat) = 1 from rfl] at ev₁ ev₂
            have hne0 : BitVec.ofNat 64 (Scalar.word .w64 .bool 1) ≠ 0 := by decide
            have mkBT : ∀ {run : Run .w64} {st : Core.State} {fst fstC : Flat.State 64},
                Before run low chk (.ite cond t e) st fst →
                OnlyFresh low.before { fst with cost := fst.cost + 1 } fstC →
                Atom.evalScalar .w64 st.cells .bool cond = some 1 →
                Before run ⟨low.scope, low.dest, afterCond, afterThen, thenCode⟩
                  ⟨chk.ctx, tyThen, chk.loans, chk.liveAfter⟩ t st.tick fstC := fun b fC hcond =>
              { lowered := thenOk, fits := Nat.le_trans growsElse.size b.fits,
                workFits := Nat.le_trans growsElse.work b.workFits,
                typed := typedThen, borrowed := ⟨_, borrowThen⟩,
                agrees := b.agrees,
                callees := b.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
                inv := (fC.inv b.inv.tick).realloc (b.inv.tick.allocated.grow growsCond),
                dest := fun ty ht => ((b.dest ty (sameThen ty ht)).keep (Keeps.tick.then fC.keeps) growsCond).1,
                sound := fun v m => b.sound v (visits_ite_then (by rw [b.inv.runOk.coreWidth]; exact hcond) v m) }
            have bT₁ := mkBT b₁ fC₁ hc₁; have bT₂ := mkBT b₂ fC₂ hc₂
            obtain ⟨fT₁, finT₁⟩ := simT run₁ _ _ st₁.tick fstC₁ out₁ bT₁ ev₁
            obtain ⟨fT₂, finT₂⟩ := simT run₂ _ _ st₂.tick fstC₂ out₂ bT₂ ev₂
            have hsubT : ∀ sym sig, (sym, sig) ∈ Lower.callSites t → (sym, sig) ∈ Lower.callSites (.ite cond t e) :=
              fun _ _ h => by simp [Lower.callSites, h]
            have rctxT := rctx.mono hsubT
            have htT₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core t st₁.tick, TypeSound.Typed run₁.core x :=
              fun x hx => htyp₁ x (visits_ite_then (by rw [b₁.inv.runOk.coreWidth]; exact hc₁) x hx)
            have htT₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core t st₂.tick, TypeSound.Typed run₂.core x :=
              fun x hx => htyp₂ x (visits_ite_then (by rw [b₂.inv.runOk.coreWidth]; exact hc₂) x hx)
            have hpT := ihT (low := ⟨low.scope, low.dest, afterCond, afterThen, thenCode⟩)
              (chk := ⟨chk.ctx, tyThen, chk.loans, chk.liveAfter⟩)
              ctC rctxT bT₁ bT₂ ev₁ ev₂ htT₁ htT₂ ht_chk hlowT (fun ty ht => hdC ty (sameThen ty ht)) finT₁ finT₂
            have hp_ite := PairEnds.ite_true (e := elseCode) (by erw [hw₁]; exact hne0) (by erw [hw₂]; exact hne0) hpT
            rw [← code]
            exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm
              (PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂) (PairEnds.seq_normal hpC hp_ite))
              (Finish.ne_outOfFuel finT₁) (Finish.ne_outOfFuel finT₂) (code ▸ fin₁) (code ▸ fin₂)

private theorem tempFor_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Scope} {alloc after : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {ty : Ty} {c : Flat.Stmt} {d : Dest} {s : Src}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (htf : tempFor .w64 ty alloc = .ok ((c, d, s), after)) :
    ∃ fst₁' fst₂', PairReaches lctx₁ lctx₂ c fst₁ fst₂ fst₁' fst₂' ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, d = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) ∧
      (∀ a o, s = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  cases hty : ty with
  | unit =>
    simp only [hty, tempFor, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := htf
    exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, OnlyFresh.refl alloc fst₁, OnlyFresh.refl alloc fst₂, nofun, nofun⟩
  | scalar sc =>
    simp only [hty, tempFor] at htf
    split at htf
    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
      obtain ⟨_, _, _, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ := htf
      exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, OnlyFresh.refl alloc fst₁, OnlyFresh.refl alloc fst₂, nofun, nofun⟩
    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
      obtain ⟨_, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ := htf
      exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, OnlyFresh.refl alloc fst₁, OnlyFresh.refl alloc fst₂, nofun, nofun⟩
  | ref _ _ | slice _ _ =>
    simp only [hty, tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    first
    | (obtain ⟨_, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ := htf
       exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, OnlyFresh.refl alloc fst₁, OnlyFresh.refl alloc fst₂, nofun, nofun⟩)
    | (obtain ⟨_, _, _, _, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩ := htf
       exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, OnlyFresh.refl alloc fst₁, OnlyFresh.refl alloc fst₂, nofun, nofun⟩)
  | slots _ _ | arr _ _ | struct _ _ | enum _ _ =>
    simp only [hty, tempFor, allocData, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htf
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := htf
    let off := Layout.roundUp alloc.dataTop (max 1 (Ty.align .w64 ty))
    refine ⟨{ fst₁ with frame := fst₁.frame.set alloc.nextSlot (BitVec.ofNat 64 (fst₁.frame.dataAddr + off)) },
      { fst₂ with frame := fst₂.frame.set alloc.nextSlot (BitVec.ofNat 64 (fst₂.frame.dataAddr + off)) },
      PairReaches.of_leakFree rfl
        ⟨1, by subst hty; simp [Flat.exec, Flat.execSimple, off]⟩
        ⟨1, by subst hty; simp [Flat.exec, Flat.execSimple, off]⟩,
      OnlyFresh.set (Nat.le_refl _) _, OnlyFresh.set (Nat.le_refl _) _,
      fun a o h => by cases h; simp [Frame.set_slots, ct.dataAddrEq],
      fun a o h => by cases h; simp [Frame.set_slots, ct.dataAddrEq]⟩

private theorem locAt_placeDest {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Core.Path} {loc : Loc} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope)
    (writable : RootWritable run scope path) (noRef : Lower.Ty.holdsRef ty = false) :
    PlaceDest run scope alloc fst ty loc.dest path := by
  refine ⟨fun n hn => below n (by cases loc <;> simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil, List.mem_cons] at hn ⊢ <;> exact hn),
    ?_, ?_, noRef, fun a o hd pos => ?_⟩
  · cases loc with
    | mem _ _ => revert noRef; cases ty <;> intro noRef <;> simp [Loc.dest, destFits, Lower.Ty.holdsRef] at noRef ⊢
    | none => rfl
    | slot _ | pair _ =>
      obtain ⟨sel, c, hc, place, cty⟩ := at_; obtain ⟨lt, idx⟩ := cellAt_index hc
      have hbd : (cellsOf run scope).length - 1 - path.root < st.cells.length := by have := inv.cells.1; omega
      have holds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp only [Lower.Sim.Holds, ← place] at holds; rcases c with ⟨cty', _, _⟩; dsimp only at cty holds; subst cty
      generalize st.cells[(cellsOf run scope).length - 1 - path.root]'hbd = val at holds
      cases cty' <;> cases val <;> simp [wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef, Lower.Ty.isWide] at holds noRef ⊢
      all_goals
        simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
        obtain ⟨rfl, _⟩ := holds.1
        first | exact holds.2.1 | (obtain ⟨_, ⟨h, -⟩, -⟩ := holds.2; exact h)
  · obtain ⟨c, hc, cw⟩ := writable
    cases loc with
    | mem a o =>
      obtain ⟨home, hh, rfl, addr, -, refs⟩ := at_; have fits := (inv.pathValue hh).1
      exact ⟨⟨home.addr, by rw [hh, (RootWritable.home ⟨c, hc, cw⟩ hh : home.writable = true).symm],
        fun pos => by rw [effectiveAddr_of_fits pos (by rw [addr pos]; exact fits), addr pos]⟩, refs⟩
    | _ =>
      obtain ⟨sel, c', hc', place, cty⟩ := at_; rw [hc, Option.some.injEq] at hc'; subst hc'
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp [Loc.dest, sel, hc, Cell.slots, ← place, cty, cw]
  · cases loc <;> simp only [Loc.dest, reduceCtorEq, Dest.mem.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd; obtain ⟨home, hh, rfl, addr, -⟩ := at_; have := (inv.pathValue hh).1
    rw [addr pos]; omega

private theorem tempFor_mem_ge {w : Width} {ty : Ty} {a₀ a₁ : Alloc} {tc : Flat.Stmt} {td : Dest} {ts : Src} {a o : Nat}
    (hw : w = .w64) (h : tempFor w ty a₀ = .ok ((tc, td, ts), a₁)) (hts : ts = .mem a o) :
    a₀.nextSlot ≤ a := by
  subst hw; subst hts
  cases ty with
  | unit => simp [tempFor, pure, StateT.pure, Except.pure] at h
  | ref =>
    simp [tempFor, bind, StateT.bind, Except.bind, freshSlot, StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure, Except.pure] at h
  | scalar sc =>
    have hnot : ¬ (Width.w64.bytes < Scalar.bytes Width.w64 sc) := by cases sc <;> decide
    simp [tempFor, hnot, bind, StateT.bind, Except.bind, freshSlot, StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure, Except.pure] at h
  | slice _ _ =>
    simp [tempFor, bind, StateT.bind, Except.bind, freshSlot, StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure, Except.pure] at h
  | _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok] at h
    obtain ⟨x, a', h1, _, _, ⟨rfl, _⟩, ⟨h2_eq, _⟩⟩ := h
    cases h2_eq
    simp only [allocData, StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, Except.ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _

private theorem tempFor_not_pair {w : Width} {ty : Ty} {a₀ a₁ : Alloc} {tc : Flat.Stmt} {td : Dest} {ts : Src} {f : Nat}
    (hw : w = .w64) (hno : Lower.Ty.holdsRef ty = false) (h : tempFor w ty a₀ = .ok ((tc, td, ts), a₁))
    (hts : ts = .pair f) : False := by
  subst hw; subst hts
  cases ty with
  | unit => simp [tempFor, pure, StateT.pure, Except.pure] at h
  | ref _ _ | slice _ _ => simp [Lower.Ty.holdsRef] at hno
  | scalar sc =>
    have hnot : ¬ (Width.w64.bytes < Scalar.bytes Width.w64 sc) := by cases sc <;> decide
    simp [tempFor, hnot, bind, StateT.bind, Except.bind, freshSlot, StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure, Except.pure] at h
  | _ =>
    simp only [tempFor, M.bind_ok, freshSlot_ok, M.pure_ok] at h
    obtain ⟨x, a', _, _, _, ⟨rfl, _⟩, ⟨h2_eq, _⟩⟩ := h
    cases h2_eq

private theorem assign_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {place : Core.Place} {rhs : Exp}
    (ihRhs : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ rhs)
    : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.assign place rhs) := by
  intro retTree cells ctOut low chk st₁ st₂ fst₁ fst₂ out₁ out₂ _ _ ct rctx b₁ b₂ ev₁ ev₂
    htyp₁ htyp₂ hchk hlowOk hd fin₁ fin₂
  simp only [ctLowerOk] at hlowOk
  have sw₁ := b₁.inv.scopeWidth; have sw₂ := b₂.inv.scopeWidth
  obtain ⟨wr, t, tyRhs, typedP, noRef, typedRhs, -, someR⟩ := typed_assign b₁.typed
  obtain ⟨_, borrowed⟩ := b₁.borrowed
  obtain ⟨_, borrowRhs, -⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  obtain ⟨r₀, a₀, r₀Ok, ⟨tc, td, ts⟩, a₁, tempOk, rhsCode, a₂, rhsOk, r, a₃, rOk, cc, a₄, ccOk, codeEq, rfl⟩ := by
    simpa only [lowerExp_assign, M.bind_ok, M.pure_ok] using b₁.lowered
  have g₀ := grows_resolvePlace _ _ _ _ _ r₀Ok
  have g₁ := grows_tempFor low.scope.width r₀.ty a₀ _ _ tempOk
  have g₂ := lowerExp_grows _ _ _ _ _ _ rhsOk
  have g₃ := grows_resolvePlace _ _ _ _ _ rOk
  have g₄ := grows_copy _ _ _ _ _ _ _ ccOk
  simp only [LabelCheck.ctCheck] at hchk
  obtain ⟨rOut, hr_chk, hchk⟩ := ex_bind_ok hchk
  obtain ⟨pl, hpl, hchk⟩ := ex_bind_ok hchk
  split at hchk; · simp [LabelCheck.refuse] at hchk
  split at hchk
  · split at hchk <;> simp [LabelCheck.refuse] at hchk
  · have hidx : pl.index = false := by cases h : pl.index <;> simp_all
    have hle : LabelTree.le rOut.tree pl.tree = true := by
      cases h : LabelTree.le rOut.tree pl.tree <;> simp_all
    have hre : rOut.exit = false := CtSound.ctCheck_exit_false ⟨lctx₁.labels, retTree⟩ cells rhs rOut hr_chk
    obtain ⟨temp, tempShape, srcIs⟩ := tempFor_shape tempOk
    have ct0 := ct.tick.fresh (OnlyFresh.refl _ _) (OnlyFresh.refl _ _) g₀
    obtain ⟨fstT₁, fstT₂, hpT, fT₁, fT₂, hd_eq, hs_eq⟩ := tempFor_pairReaches ct0 (sw₁ ▸ tempOk)
    have ctT := ct.tick.fresh (fT₁.mono g₀.slots) (fT₂.mono g₀.slots) (g₀.trans g₁)
    obtain ⟨fstH₁, reachH₁, _, home₁⟩ := letHome (nv := ⟨r₀.ty, temp, true⟩)
      (b₁.inv.tick.realloc (b₁.inv.tick.allocated.grow g₀)) tempShape (Nat.le_trans (g₂.trans (g₃.trans g₄)).size b₁.fits)
    obtain ⟨fstH₂, reachH₂, _, home₂⟩ := letHome (nv := ⟨r₀.ty, temp, true⟩)
      (b₂.inv.tick.realloc (b₂.inv.tick.allocated.grow g₀)) tempShape (Nat.le_trans (g₂.trans (g₃.trans g₄)).size b₂.fits)
    have hfst₁ : fstH₁ = fstT₁ := by
      obtain ⟨n1, hn1⟩ := reachH₁; obtain ⟨n2, hn2⟩ := hpT.reach₁
      have heq : Flat.Outcome.normal (fstH₁ : Flat.State 64) = Flat.Outcome.normal fstT₁ :=
        exec_det (by erw [← ct.ctx₁]; exact hn1) (by intro h; cases h) hn2 (by intro h; cases h)
      cases heq; rfl
    have hfst₂ : fstH₂ = fstT₂ := by
      obtain ⟨n1, hn1⟩ := reachH₂; obtain ⟨n2, hn2⟩ := hpT.reach₂
      have heq : Flat.Outcome.normal (fstH₂ : Flat.State 64) = Flat.Outcome.normal fstT₂ :=
        exec_det (by erw [← ct.ctx₂]; exact hn1) (by intro h; cases h) hn2 (by intro h; cases h)
      cases heq; rfl
    subst hfst₁; subst hfst₂
    have hdT : DestAgreeFor tyRhs a₁ td fstH₁ fstH₂ := fun ty ht a o heq => by
      obtain ⟨rfl, _⟩ := someR ty ht
      exact ⟨hd_eq a o heq, (home₁.dest.below a (by simp [heq, destSlots])).1⟩
    have vis₁ : ∀ v ∈ Borrow.NoAlias.visits run₁.core rhs st₁.tick, v ∈ Borrow.NoAlias.visits run₁.core (.assign place rhs) st₁ :=
      fun v hv => by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ hv
    have vis₂ : ∀ v ∈ Borrow.NoAlias.visits run₂.core rhs st₂.tick, v ∈ Borrow.NoAlias.visits run₂.core (.assign place rhs) st₂ :=
      fun v hv => by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ hv
    have mkBR : ∀ {run : Run .w64} {st : Core.State} {fst fstT : Flat.State 64},
        Before run low chk (.assign place rhs) st fst →
        OnlyFresh low.before { fst with cost := fst.cost + 1 } fstT →
        LetHome run low.scope a₀ a₁ ⟨r₀.ty, temp, true⟩ td fstT →
        Before run ⟨low.scope, td, a₁, a₂, rhsCode⟩
          ⟨chk.ctx, tyRhs, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx place⟩ rhs st.tick fstT := fun b fT hm =>
      { lowered := rhsOk, fits := Nat.le_trans (g₃.trans g₄).size b.fits,
        workFits := Nat.le_trans (g₃.trans g₄).work b.workFits,
        typed := typedRhs, borrowed := ⟨_, borrowRhs⟩,
        agrees := b.agrees,
        callees := b.callees.mono ⟨fun _ h => by simp [Lower.callSites, h], fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
        inv := (fT.inv b.inv.tick).realloc (b.inv.tick.allocated.grow (g₀.trans g₁)),
        dest := fun ty ht => by
          obtain ⟨rfl, _⟩ := someR ty ht
          rw [← resolvePlace_ty b.agrees place r₀Ok typedP]; exact hm.dest,
        sound := fun v m => b.sound v (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ m) }
    have bR₁ := mkBR b₁ (fT₁.mono g₀.slots) home₁; have bR₂ := mkBR b₂ (fT₂.mono g₀.slots) home₂
    simp only [Exp.eval, sw₁] at ev₁ ev₂
    cases evalR₁ : rhs.eval run₁.core st₁.tick with
    | none => simp [evalR₁] at ev₁
    | some outR₁ =>
      cases evalR₂ : rhs.eval run₂.core st₂.tick with
      | none => simp [evalR₂] at ev₂
      | some outR₂ =>
        rw [evalR₁] at ev₁; rw [evalR₂] at ev₂
        obtain ⟨fR₁, finR₁⟩ := (expSim_w64 rhs) run₁ _ _ st₁.tick fstH₁ outR₁ bR₁ evalR₁
        obtain ⟨fR₂, finR₂⟩ := (expSim_w64 rhs) run₂ _ _ st₂.tick fstH₂ outR₂ bR₂ evalR₂
        have hsubR : ∀ sym sig, (sym, sig) ∈ Lower.callSites rhs → (sym, sig) ∈ Lower.callSites (.assign place rhs) :=
          fun _ _ h => by simpa [Lower.callSites] using h
        have rctxR : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ rhs := rctx.mono hsubR
        have htR₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core rhs st₁.tick, TypeSound.Typed run₁.core x :=
          fun v m => htyp₁ v (vis₁ v m)
        have htR₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core rhs st₂.tick, TypeSound.Typed run₂.core x :=
          fun v m => htyp₂ v (vis₂ v m)
        have hpR := ihRhs (low := ⟨low.scope, td, a₁, a₂, rhsCode⟩)
          (chk := ⟨chk.ctx, tyRhs, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx place⟩)
          ctT rctxR bR₁ bR₂ evalR₁ evalR₂ htR₁ htR₂ hr_chk hlowOk hdT finR₁ finR₂
        have lkR := rctx.lock hr_chk ctT.rel htR₁ htR₂ hsubR evalR₁ evalR₂
        have hsig := lkR.agree
        cases hs₁ : outR₁.signal with
        | brk | cont | ret _ =>
          have hs₂ : ∀ v, outR₂.signal ≠ .normal v := by
            cases hs₂' : outR₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
          rw [← codeEq]
          exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm
            (PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
              (PairEnds.seq_normal hpT (PairEnds.seq_stop (b := seqs [r.code, cc]) hpR
                (Finish.stop_or finR₁ (fun _ h => by rw [hs₁] at h; cases h))
                (Finish.stop_or finR₂ hs₂))))
            (Finish.ne_outOfFuel finR₁) (Finish.ne_outOfFuel finR₂) (codeEq ▸ fin₁) (codeEq ▸ fin₂)
        | normal v₁ =>
          have ⟨v₂, hs₂⟩ : ∃ v₂, outR₂.signal = .normal v₂ := by
            cases hs₂' : outR₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
            all_goals (exfalso; rw [hre] at hsig; simp at hsig)
          cases outR₁ with | mk sigR₁ stR₁ =>
          cases outR₂ with | mk sigR₂ stR₂ =>
          simp only at hs₁ hs₂; subst hs₁; subst hs₂
          dsimp only at ev₁ ev₂
          cases hres₁ : place.resolve .w64 stR₁ with
          | none => simp [hres₁, b₁.inv.runOk.coreWidth] at ev₁
          | some path₁ =>
            cases hres₂ : place.resolve .w64 stR₂ with
            | none => simp [hres₂, b₂.inv.runOk.coreWidth] at ev₂
            | some path₂ =>
              rw [b₁.inv.runOk.coreWidth, hres₁] at ev₁; rw [b₂.inv.runOk.coreWidth, hres₂] at ev₂
              obtain ⟨st₃₁, hset₁, rfl⟩ := Option.map_eq_some_iff.1 ev₁
              obtain ⟨st₃₂, hset₂, rfl⟩ := Option.map_eq_some_iff.1 ev₂
              cases hflat₁ : Flat.exec run₁.flat fR₁ rhsCode fstH₁ <;>
                rw [hflat₁] at finR₁ <;> simp [Finish] at finR₁
              cases hflat₂ : Flat.exec run₂.flat fR₂ rhsCode fstH₂ <;>
                rw [hflat₂] at finR₂ <;> simp [Finish] at finR₂
              rename_i fstR₁ fstR₂
              have ctR := ctInv_of_finish_normal ctT rctx hsubR hr_chk htR₁ htR₂ evalR₁ evalR₂ finR₁ finR₂
              obtain ⟨kR₁, ⟨tR, htR, unit₁⟩, invR₁, holdsR₁⟩ := finR₁
              obtain ⟨kR₂, ⟨tR₂, htR₂, unit₂⟩, invR₂, holdsR₂⟩ := finR₂
              have invR₁' := invR₁.realloc (b₁.inv.tick.allocated.grow (g₀.trans (g₁.trans g₂)))
              have invR₂' := invR₂.realloc (b₂.inv.tick.allocated.grow (g₀.trans (g₁.trans g₂)))
              have ctR' : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope a₂ stR₁ stR₂ fstR₁ fstR₂ :=
                { ctR with inv₁ := invR₁', inv₂ := invR₂' }
              obtain ⟨fstP₁, fstP₂, hpP, loc₁, loc₂, fP₁, fP₂, hslot_r⟩ :=
                resolvePlace_pairReaches ctR' hpl hidx rOk b₁.agrees typedP hres₁ hres₂
              obtain ⟨rTy₁, ⟨fstP₁', found₁⟩, writ₁⟩ :=
                resolvePlace_found invR₁' b₁.agrees place ⟨rOk, typedP, by rw [sw₁]; exact hres₁⟩
              obtain ⟨rTy₂, ⟨fstP₂', found₂⟩, writ₂⟩ :=
                resolvePlace_found invR₂' b₂.agrees place ⟨rOk, typedP, by rw [sw₂]; exact hres₂⟩
              have hp₁_eq : fstP₁' = fstP₁ := by
                obtain ⟨n1, hn1⟩ := found₁.reach; obtain ⟨n2, hn2⟩ := hpP.reach₁
                have heq : Flat.Outcome.normal (fstP₁' : Flat.State 64) = Flat.Outcome.normal fstP₁ :=
                  exec_det (by erw [← ct.ctx₁]; exact hn1) (by intro h; cases h) hn2 (by intro h; cases h)
                cases heq; rfl
              have hp₂_eq : fstP₂' = fstP₂ := by
                obtain ⟨n1, hn1⟩ := found₂.reach; obtain ⟨n2, hn2⟩ := hpP.reach₂
                have heq : Flat.Outcome.normal (fstP₂' : Flat.State 64) = Flat.Outcome.normal fstP₂ :=
                  exec_det (by erw [← ct.ctx₂]; exact hn1) (by intro h; cases h) hn2 (by intro h; cases h)
                cases heq; rfl
              subst hp₁_eq; subst hp₂_eq
              have invP₁ := (found₁.fresh.inv invR₁').realloc ((found₁.fresh.inv invR₁').allocated.grow g₃)
              have invP₂ := (found₂.fresh.inv invR₂').realloc ((found₂.fresh.inv invR₂').allocated.grow g₃)
              have destP₁ := locAt_placeDest invP₁ found₁.at_ found₁.below (writ₁ wr) (by rw [rTy₁]; exact noRef)
              have destP₂ := locAt_placeDest invP₂ found₂.at_ found₂.below (writ₂ wr) (by rw [rTy₂]; exact noRef)
              have hrt : r.ty = t := resolvePlace_ty b₁.agrees place rOk typedP
              have hr_eq : r.ty = r₀.ty := hrt.trans (resolvePlace_ty b₁.agrees place r₀Ok typedP).symm
              have hnone_t : td = .none → t = .unit := fun h => by
                subst h; cases tempShape <;> simp_all [tempFor]
                all_goals (split at tempOk <;> simp [M.bind_ok, freshSlot_ok, M.pure_ok] at tempOk)
              have srcR₁ := StoreReady.tempSrc (st := stR₁)
                ⟨invR₁, home₁.dest.reframe (kR₁.reads home₁.dest), Nat.le_trans (g₂.trans (g₃.trans g₄)).size b₁.fits⟩
                (sw₁ ▸ srcIs) (fun h => ⟨(resolvePlace_ty b₁.agrees place r₀Ok typedP).trans (hnone_t h),
                  unit₁ ((someR tR htR).1.trans (hnone_t h))⟩)
                (fun cell hc => holdsR₁ tR cell htR (by simpa [(someR _ htR).1, resolvePlace_ty b₁.agrees place r₀Ok typedP] using hc))
              have srcR₂ := StoreReady.tempSrc (st := stR₂)
                ⟨invR₂, home₂.dest.reframe (kR₂.reads home₂.dest), Nat.le_trans (g₂.trans (g₃.trans g₄)).size b₂.fits⟩
                (sw₂ ▸ srcIs) (fun h => ⟨(resolvePlace_ty b₁.agrees place r₀Ok typedP).trans (hnone_t h),
                  unit₂ ((someR tR₂ htR₂).1.trans (hnone_t h))⟩)
                (fun cell hc => holdsR₂ tR₂ cell htR₂ (by simpa [(someR _ htR₂).1, resolvePlace_ty b₁.agrees place r₀Ok typedP] using hc))
              have tempBelow : ∀ n ∈ srcSlots ts, n < a₂.nextSlot := fun n hn =>
                Nat.lt_of_lt_of_le ((home₁.dest.below n (srcR₁.2 n hn)).1) g₂.slots
              have hmem_ge : ∀ a o, ts = .mem a o → a₀.nextSlot ≤ a := fun a o h =>
                tempFor_mem_ge sw₁ tempOk h
              have hsrc_eq : ∀ a o, ts = .mem a o → fstP₁'.frame.slots a = fstP₂'.frame.slots a := fun a o h => by
                have hlt : a < a₂.nextSlot := tempBelow a (by simp [h, srcSlots])
                have hlt₁ : a < a₁.nextSlot := (home₁.dest.below a (srcR₁.2 a (by simp [h, srcSlots]))).1
                have ht : tyRhs = some t := htR.trans (by rw [(someR tR htR).1])
                have hda := hdT t ht a o (by
                  rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases h <;> rfl)
                have ha_ge := hmem_ge a o h
                have := g₀.slots
                have hk1 := kR₁.slots a hlt₁ (fun c hc ha => by
                  have hcb := (b₁.inv.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, ha⟩)).1
                  omega) (by
                  rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases h
                  simp [destWrites])
                have hk2 := kR₂.slots a hlt₁ (fun c hc ha => by
                  have hcb := (b₂.inv.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, ha⟩)).1
                  omega) (by
                  rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases h
                  simp [destWrites])
                rw [fP₁.slots a hlt, fP₂.slots a hlt]
                exact hk1.trans (hda.1.trans hk2.symm)
              rw [hr_eq, sw₁] at ccOk
              obtain ⟨fstC₁, fstC₂, _, _, _, _, hpC, _⟩ := copy_pairReaches
                { grows := Nat.le_refl _, holds := srcR₁.1.fresh found₁.fresh tempBelow
                  srcBelow := fun n hn => Nat.lt_of_lt_of_le (tempBelow n hn) g₃.slots
                  destBelow := fun n hn => (destP₁.below n (destReads_slots hn).1).1
                  fits := by rw [← hr_eq]; exact destP₁.fits
                  room := fun b q h pos => by
                    have hloc : r.loc = .mem b q := by cases hl : r.loc <;> simp_all [Loc.dest]
                    have pos' : 0 < Ty.size Width.w64 r.ty := by rwa [hr_eq]
                    simp only [hloc, Loc.dest] at destP₁
                    have hr := destP₁.room invP₁ pos'
                    simpa [hr_eq] using hr
                  pairApart := ⟨(fun f g hs hd => False.elim (tempFor_not_pair sw₁
                      (by rw [resolvePlace_ty b₁.agrees place r₀Ok typedP]; exact noRef) tempOk hs)),
                    (fun lo hi g hs hd => by
                      rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, wide, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
                      rw [sw₁] at wide; cases hty : r₀.ty <;> simp [hty, Lower.Ty.isWide, Width.bytes, Scalar.bytes] at wide
                      rename_i sc; cases sc <;> simp [Width.bits, Width.w64] at wide),
                    (fun a' o g ha' hd' => by
                      have fits := destP₁.fits; rw [hd', hrt] at fits
                      cases hty : t <;> simp [hty, destFits, Lower.Ty.isWide, Width.bytes, Scalar.bytes] at fits
                      · rename_i sc; cases sc <;> simp [Width.w64] at fits
                      · rw [hty] at noRef; simp [Lower.Ty.holdsRef] at noRef)⟩
                  memApart := fun tSlot o b q hs hd => by
                    rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
                    have hloc : r.loc = .mem b q := by cases hl : r.loc <;> simp_all [Loc.dest]
                    simp only [hloc, Loc.dest] at destP₁
                    obtain ⟨⟨addr, home', at_⟩, -⟩ := destP₁.home
                    have := home₁.dest.freshApart home' (y := addr) ⟨Nat.le_refl _, by dsimp only; rw [hr_eq]; exact Nat.le_refl _⟩
                    rw [← kR₁.reads home₁.dest tSlot (by simp [destReads]),
                      ← found₁.fresh.slots tSlot (tempBelow tSlot (by simp [srcSlots]))] at this
                    dsimp only at this ⊢
                    rcases Nat.eq_zero_or_pos (r₀.ty.size .w64) with zero | pos
                    · omega
                    · have hpos' : 0 < Ty.size Width.w64 r.ty := by rwa [hr_eq]
                      rw [← at_ hpos', effectiveAddr_of_fits hpos' (destP₁.room invP₁ hpos').1] at this
                      omega }
                { grows := Nat.le_refl _, holds := srcR₂.1.fresh found₂.fresh tempBelow
                  srcBelow := fun n hn => Nat.lt_of_lt_of_le (tempBelow n hn) g₃.slots
                  destBelow := fun n hn => (destP₂.below n (destReads_slots hn).1).1
                  fits := by rw [← hr_eq]; exact destP₂.fits
                  room := fun b q h pos => by
                    have hloc : r.loc = .mem b q := by cases hl : r.loc <;> simp_all [Loc.dest]
                    have pos' : 0 < Ty.size Width.w64 r.ty := by rwa [hr_eq]
                    simp only [hloc, Loc.dest] at destP₂
                    have hr := destP₂.room invP₂ pos'
                    simpa [hr_eq] using hr
                  pairApart := ⟨(fun f g hs hd => False.elim (tempFor_not_pair sw₁
                      (by rw [resolvePlace_ty b₁.agrees place r₀Ok typedP]; exact noRef) tempOk hs)),
                    (fun lo hi g hs hd => by
                      rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, wide, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
                      rw [sw₁] at wide; cases hty : r₀.ty <;> simp [hty, Lower.Ty.isWide, Width.bytes, Scalar.bytes] at wide
                      rename_i sc; cases sc <;> simp [Width.bits, Width.w64] at wide),
                    (fun a' o g ha' hd' => by
                      have fits := destP₂.fits; rw [hd', hrt] at fits
                      cases hty : t <;> simp [hty, destFits, Lower.Ty.isWide, Width.bytes, Scalar.bytes] at fits
                      · rename_i sc; cases sc <;> simp [Width.w64] at fits
                      · rw [hty] at noRef; simp [Lower.Ty.holdsRef] at noRef)⟩
                  memApart := fun tSlot o b q hs hd => by
                    rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
                    have hloc : r.loc = .mem b q := by cases hl : r.loc <;> simp_all [Loc.dest]
                    simp only [hloc, Loc.dest] at destP₂
                    obtain ⟨⟨addr, home', at_⟩, -⟩ := destP₂.home
                    have := home₂.dest.freshApart home' (y := addr) ⟨Nat.le_refl _, by dsimp only; rw [hr_eq]; exact Nat.le_refl _⟩
                    rw [← kR₂.reads home₂.dest tSlot (by simp [destReads]),
                      ← found₂.fresh.slots tSlot (tempBelow tSlot (by simp [srcSlots]))] at this
                    dsimp only at this ⊢
                    rcases Nat.eq_zero_or_pos (r₀.ty.size .w64) with zero | pos
                    · omega
                    · have hpos' : 0 < Ty.size Width.w64 r.ty := by rwa [hr_eq]
                      rw [← at_ hpos', effectiveAddr_of_fits hpos' (destP₂.room invP₂ hpos').1] at this
                      omega }
                ccOk hsrc_eq (fun b p h => hslot_r b p (by cases hl : r.loc <;> simp_all [Loc.dest]))
              obtain ⟨_, _, _, _, fR₁', fR₂', trR, eR₁, eR₂, lR₁, lR₂⟩ := hpR
              dsimp only at eR₁ eR₂ lR₁ lR₂
              rw [← codeEq]
              exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm
                (PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
                  (PairEnds.seq_normal hpT (PairEnds.seq_normal
                    ⟨fR₁', fR₂', trR, eR₁.trans hflat₁, eR₂.trans hflat₂, lR₁, lR₂⟩
                    (PairEnds.seq_normal hpP hpC.ends))))
                (by simp) (by simp) (codeEq ▸ fin₁) (codeEq ▸ fin₂)

private theorem Reaches.seqs_cons_inv {w : Nat} {ctx : Flat.Ctx w} {s t : Flat.Stmt} {ss : List Flat.Stmt}
    {a b : Flat.State w} (hr : Reaches ctx (seqs (s :: t :: ss)) a b) :
    ∃ m, Reaches ctx s a m ∧ Reaches ctx (seqs (t :: ss)) m b :=
  Reaches.seq_inv hr

private theorem copy_ref_eq_u64 (ex : Bool) (t : Ty) (op : Flat.Operand) (dest : Dest) :
    copy .w64 (.ref ex t) (.word op) dest = copy .w64 (.scalar .u64) (.word op) dest := by
  funext mid; cases dest <;> simp [copy, wordBytes, accessOf, Scalar.bytes, Width.bytes] <;> rfl

private theorem toDest_ref_eq_u64 (ex : Bool) (t : Ty) (dest : Dest) (make : Nat → Flat.Stmt) (mid : Alloc) :
    toDest .w64 (.ref ex t) dest make mid = toDest .w64 (.scalar .u64) dest make mid := by
  cases dest <;> simp only [toDest, copy_ref_eq_u64]

private theorem borrow_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {fuel₁ fuel₂ : Nat}
    {exclusive : Bool} {p : Core.Place} {pl : LabelCheck.PlaceLabel}
    {out₁ out₂ : Core.Outcome} {fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.borrow exclusive p) st₁ fst₁)
    (b₂ : Before run₂ low chk (.borrow exclusive p) st₂ fst₂)
    (hpl : LabelCheck.placeLabel cells p = .ok pl) (hidx : pl.index = false)
    (ev₁ : (Exp.borrow exclusive p).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.borrow exclusive p).eval run₂.core st₂ = some out₂)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (hn₁ : Flat.exec run₁.flat fuel₁ low.code fst₁ = .normal fst₁')
    (hn₂ : Flat.exec run₂.flat fuel₂ low.code fst₂ = .normal fst₂') :
    PairReaches lctx₁ lctx₂ low.code fst₁ fst₂ fst₁' fst₂' := by
  have sw := b₁.inv.scopeWidth
  obtain ⟨r, m₁, rOk, rest⟩ := by simpa only [lowerExp_borrow, lowerBorrow, M.bind_ok] using b₁.lowered
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  obtain ⟨_, rest'⟩ := expectWritableIf_ok checks
  have chkTy : chk.ty = some (.ref exclusive t) := by
    cases h_ex : exclusive <;> simp only [h_ex] at rest' <;> by_cases hhr : Ty.holdsRef t = true
    · simp [hhr] at rest'; cases rest'
    · simp only [hhr, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest'
      exact rest'.symm
    · simp [hhr] at rest'; cases rest'
    · simp only [hhr, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest'
      exact rest'.symm
  obtain ⟨path₁, hres₁, rfl⟩ := by simpa only [Exp.eval, b₁.inv.runOk.coreWidth, Option.map_eq_some_iff] using ev₁
  obtain ⟨path₂, hres₂, rfl⟩ := by simpa only [Exp.eval, b₂.inv.runOk.coreWidth, Option.map_eq_some_iff] using ev₂
  rcases r with ⟨rcode, rloc, rty⟩; cases rloc <;> simp only [M.refuse_ok] at rest; rename_i a o
  obtain ⟨c, a₂, cOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  obtain ⟨fstP₁, fstP₂, hpP, _, _, fP₁, fP₂, hslot_r⟩ :=
    resolvePlace_pairReaches ct.tick hpl hidx rOk b₁.agrees typedP
      (by rw [place_resolve_tick]; exact hres₁) (by rw [place_resolve_tick]; exact hres₂)
  have r_ex₁ : Reaches lctx₁.ctx (seqs [.tick 1, rcode, c]) fst₁ fst₁' := by
    rw [← lowCode] at hn₁; rw [← ct.ctx₁]; exact ⟨fuel₁, hn₁⟩
  have r_ex₂ : Reaches lctx₂.ctx (seqs [.tick 1, rcode, c]) fst₂ fst₂' := by
    rw [← lowCode] at hn₂; rw [← ct.ctx₂]; exact ⟨fuel₂, hn₂⟩
  obtain ⟨mT₁, rT₁, rRest₁⟩ := Reaches.seqs_cons_inv r_ex₁
  obtain ⟨mT₂, rT₂, rRest₂⟩ := Reaches.seqs_cons_inv r_ex₂
  obtain ⟨mP₁, rP₁, rC₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mP₂, rP₂, rC₂⟩ := Reaches.seqs_cons_inv rRest₂
  have hT₁ : mT₁ = { fst₁ with cost := fst₁.cost + 1 } :=
    reaches_det rfl rT₁ ⟨1, by simp [Flat.exec, Flat.execSimple]⟩
  have hT₂ : mT₂ = { fst₂ with cost := fst₂.cost + 1 } :=
    reaches_det rfl rT₂ ⟨1, by simp [Flat.exec, Flat.execSimple]⟩
  subst hT₁; subst hT₂
  have hP₁ : mP₁ = fstP₁ := reaches_det rfl rP₁ hpP.reach₁
  have hP₂ : mP₂ = fstP₂ := reaches_det rfl rP₂ hpP.reach₂
  subst hP₁; subst hP₂
  rw [sw, toDest_ref_eq_u64] at cOk
  have hdest : ∀ a' o', low.dest = .mem a' o' → mP₁.frame.slots a' = mP₂.frame.slots a' ∧ a' < m₁.nextSlot := by
    intro a' o' hmem
    have hda := (hd (.ref exclusive t) chkTy a' o' hmem)
    rw [fP₁.slots a' hda.2, fP₂.slots a' hda.2]
    exact ⟨hda.1, Nat.lt_of_lt_of_le hda.2 g₁.slots⟩
  have hc := toDest_pairReaches cOk hdest (fun t' hge m₁' m₂' rm₁ rm₂ => by
    refine ⟨.of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) rm₁ rm₂, fun a' o' hmem => ?_⟩
    have hne : a' ≠ t' := by have := (hdest a' o' hmem).2; have := hge a' o' hmem; omega
    have hs₁ : m₁'.frame.slots a' = mP₁.frame.slots a' := by
      obtain ⟨f, hf⟩ := rm₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne]
    have hs₂ : m₂'.frame.slots a' = mP₂.frame.slots a' := by
      obtain ⟨f, hf⟩ := rm₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne]
    exact ⟨hs₁, hs₂⟩) rC₁ rC₂
  rw [← lowCode]
  exact PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂) (PairReaches.seqs_cons hpP hc)

private theorem borrow_pairEnds {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell} {pc : Bool}
    {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {low : Lowered} {fst₁ fst₂ : Flat.State 64} {fuel₁ fuel₂ : Nat}
    {exclusive : Bool} {p : Core.Place}
    (hlowOk : ctLowerOk scope cells pc (.borrow exclusive p) = true) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  cases hlowOk

private theorem borrow2_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {pl₁ pl₂ : LabelCheck.PlaceLabel}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {fuel₁ fuel₂ : Nat} {p q : Core.Place} {out₁ out₂ : Core.Outcome}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.borrow2 p q) st₁ fst₁)
    (b₂ : Before run₂ low chk (.borrow2 p q) st₂ fst₂)
    (hpl₁ : LabelCheck.placeLabel cells p = .ok pl₁) (hidx₁ : pl₁.index = false)
    (hpl₂ : LabelCheck.placeLabel cells q = .ok pl₂) (hidx₂ : pl₂.index = false)
    (ev₁ : (Exp.borrow2 p q).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.borrow2 p q).eval run₂.core st₂ = some out₂)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (hn₁ : Flat.exec run₁.flat fuel₁ low.code fst₁ = .normal fst₁')
    (hn₂ : Flat.exec run₂.flat fuel₂ low.code fst₂ = .normal fst₂') :
    PairReaches lctx₁ lctx₂ low.code fst₁ fst₂ fst₁' fst₂' := by
  obtain ⟨rp, m₁, pOk, rq, m₂, qOk, rest⟩ := by
    simpa only [lowerExp_borrow2, lowerBorrow2, M.bind_ok] using b₁.lowered
  obtain ⟨tp, typedP, tq, typedQ, _, _, _, _, rest'⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  have chkTy : chk.ty = some (.pair (.ref true tp) (.ref true tq)) := by
    split at rest'
    · cases rest'
    · simp only [pure, Except.pure, Except.ok.injEq] at rest'; exact rest'.symm
  simp only [Exp.eval, b₁.inv.runOk.coreWidth] at ev₁
  simp only [Exp.eval, b₂.inv.runOk.coreWidth] at ev₂
  cases hp₁ : p.resolve .w64 st₁ with | none => simp [hp₁] at ev₁ | some pp₁ =>
  cases hq₁ : q.resolve .w64 st₁ with | none => simp [hp₁, hq₁] at ev₁ | some qp₁ =>
  cases hp₂ : p.resolve .w64 st₂ with | none => simp [hp₂] at ev₂ | some pp₂ =>
  cases hq₂ : q.resolve .w64 st₂ with | none => simp [hp₂, hq₂] at ev₂ | some qp₂ =>
  simp only [hp₁, hq₁] at ev₁; simp only [hp₂, hq₂] at ev₂
  split at ev₁ <;> try cases ev₁
  split at ev₂ <;> try cases ev₂
  rcases rp with ⟨cp, lp, typ⟩; rcases rq with ⟨cq, lq, tyq⟩
  cases lp <;> cases lq <;> simp only [M.refuse_ok] at rest
  rename_i a o b o'
  have g₁ := grows_resolvePlace _ _ _ _ _ pOk
  have g₂ := grows_resolvePlace _ _ _ _ _ qOk
  obtain ⟨fstP₁, fstP₂, hpP, _, _, fP₁, fP₂, _⟩ :=
    resolvePlace_pairReaches ct.tick hpl₁ hidx₁ pOk b₁.agrees typedP
      (by rw [place_resolve_tick]; exact hp₁) (by rw [place_resolve_tick]; exact hp₂)
  have ctP := ct.tick.fresh fP₁ fP₂ g₁
  obtain ⟨fstQ₁, fstQ₂, hpQ, _, _, fQ₁, fQ₂, _⟩ :=
    resolvePlace_pairReaches ctP hpl₂ hidx₂ qOk b₁.agrees typedQ
      (by rw [place_resolve_tick]; exact hq₁) (by rw [place_resolve_tick]; exact hq₂)
  have r_ex₁ : Reaches lctx₁.ctx low.code fst₁ fst₁' := by rw [← ct.ctx₁]; exact ⟨fuel₁, hn₁⟩
  have r_ex₂ : Reaches lctx₂.ctx low.code fst₂ fst₂' := by rw [← ct.ctx₂]; exact ⟨fuel₂, hn₂⟩
  rcases (by cases low.dest <;> simp :
      low.dest = .none ∨ (∃ s, low.dest = .slot s) ∨ (∃ f, low.dest = .pair f) ∨
      (∃ lo hi, low.dest = .wide lo hi) ∨ (∃ d e, low.dest = .mem d e)) with
    hdest | ⟨s, hdest⟩ | ⟨f, hdest⟩ | ⟨lo, hi, hdest⟩ | ⟨d, e, hdest⟩
  · simp only [hdest, M.pure_ok] at rest; obtain ⟨hcode_none, _⟩ := rest
    rw [← hcode_none] at r_ex₁ r_ex₂
    have hp := PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
      (PairReaches.seqs_cons hpP (show PairReaches lctx₁ lctx₂ (seqs [cq]) fstP₁ fstP₂ fstQ₁ fstQ₂ from hpQ))
    obtain rfl := reaches_det rfl r_ex₁ hp.reach₁
    obtain rfl := reaches_det rfl r_ex₂ hp.reach₂
    rw [← hcode_none]; exact hp
  · simp only [hdest, memDest, M.bind_ok, M.refuse_ok] at rest
    obtain ⟨_, _, hfalse, _⟩ := rest; exact hfalse.elim
  · simp only [hdest, memDest, M.bind_ok, M.refuse_ok] at rest
    obtain ⟨_, _, hfalse, _⟩ := rest; exact hfalse.elim
  · simp only [hdest, memDest, M.bind_ok, M.refuse_ok] at rest
    obtain ⟨_, _, hfalse, _⟩ := rest; exact hfalse.elim
  · simp only [hdest, memDest, b₁.inv.scopeWidth, M.bind_ok, M.pure_ok, freshSlot_ok] at rest
    obtain ⟨⟨d', e'⟩, _, ⟨hde, rfl⟩, w, m₃, hw, t, _, ⟨rfl, rfl⟩, u, _, ⟨rfl, rfl⟩, hcode, _⟩ := rest
    have hwm : Flat.Width.w8 = w ∧ m₂ = m₃ := by
      change accessOf 8 m₂ = Except.ok (w, m₃) at hw
      simpa [accessOf, M.pure_ok] using hw
    obtain ⟨rfl, rfl⟩ := hwm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hde
    have hda := hd (.pair (.ref true tp) (.ref true tq)) chkTy d e hdest
    have hd_eq : fstQ₁.frame.slots d = fstQ₂.frame.slots d := by
      rw [fQ₁.slots d (Nat.lt_of_lt_of_le hda.2 g₁.slots), fQ₂.slots d (Nat.lt_of_lt_of_le hda.2 g₁.slots),
        fP₁.slots d hda.2, fP₂.slots d hda.2]; exact hda.1
    rw [← hcode] at r_ex₁ r_ex₂
    dsimp only [seqs] at r_ex₁ r_ex₂
    obtain ⟨mT₁, rT₁, rRest₁a⟩ := Reaches.seq_inv r_ex₁
    obtain ⟨mT₂, rT₂, rRest₂a⟩ := Reaches.seq_inv r_ex₂
    obtain ⟨mP₁, rP₁, rRest₁b⟩ := Reaches.seq_inv rRest₁a
    obtain ⟨mP₂, rP₂, rRest₂b⟩ := Reaches.seq_inv rRest₂a
    obtain ⟨mQ₁, rQ₁, rRest₁c⟩ := Reaches.seq_inv rRest₁b
    obtain ⟨mQ₂, rQ₂, rRest₂c⟩ := Reaches.seq_inv rRest₂b
    obtain rfl := reaches_det rfl rT₁ ⟨1, rfl⟩
    obtain rfl := reaches_det rfl rT₂ ⟨1, rfl⟩
    obtain rfl := reaches_det rfl rP₁ hpP.reach₁
    obtain rfl := reaches_det rfl rP₂ hpP.reach₂
    obtain rfl := reaches_det rfl rQ₁ hpQ.reach₁
    obtain rfl := reaches_det rfl rQ₂ hpQ.reach₂
    obtain ⟨mB₁, rB₁, rRest₁d⟩ := Reaches.seq_inv rRest₁c
    obtain ⟨mB₂, rB₂, rRest₂d⟩ := Reaches.seq_inv rRest₂c
    obtain ⟨mU₁, rU₁, rRest₁e⟩ := Reaches.seq_inv rRest₁d
    obtain ⟨mU₂, rU₂, rRest₂e⟩ := Reaches.seq_inv rRest₂d
    obtain ⟨mS₁, rS₁, rS₁'⟩ := Reaches.seq_inv rRest₁e
    obtain ⟨mS₂, rS₂, rS₂'⟩ := Reaches.seq_inv rRest₂e
    have hne1 : d ≠ m₂.nextSlot := by have := hda.2; have := (g₁.trans g₂).slots; omega
    have hne2 : d ≠ m₂.nextSlot + 1 := by have := hda.2; have := (g₁.trans g₂).slots; omega
    have hmB₁ : mB₁.frame.slots d = mQ₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rB₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne1]
    have hmB₂ : mB₂.frame.slots d = mQ₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rB₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne1]
    have hmU₁ : mU₁.frame.slots d = mQ₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rU₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne2, hmB₁]
    have hmU₂ : mU₂.frame.slots d = mQ₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rU₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; simp [Frame.set_slots, hne2, hmB₂]
    have hmS₁ : mS₁.frame.slots d = mU₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rS₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; split at hf <;> cases hf; rfl
    have hmS₂ : mS₂.frame.slots d = mU₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rS₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf; split at hf <;> cases hf; rfl
    have pS1 := PairReaches.store_of_reaches (by simp [Flat.Operand.eval, hmU₁, hmU₂, hd_eq]) rS₁ rS₂
    have pS2 := PairReaches.store_of_reaches (by simp [Flat.Operand.eval, hmS₁, hmS₂, hmU₁, hmU₂, hd_eq]) rS₁' rS₂'
    rw [← hcode]
    exact PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
      (PairReaches.seqs_cons hpP (PairReaches.seqs_cons hpQ
        (PairReaches.seqs_cons (.of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) rB₁ rB₂)
          (PairReaches.seqs_cons (.of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) rU₁ rU₂)
            (PairReaches.seqs_cons pS1
              (show PairReaches lctx₁ lctx₂ (seqs [Flat.Stmt.store .w8 (.slot d) (e + Width.w64.bytes) (.slot (m₂.nextSlot + 1))]) mS₁ mS₂ fst₁' fst₂' from pS2))))))

private theorem copy_slice_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {elem : Ty}
    {pair : Nat} {dest : Dest} {alloc after : Alloc} {c : Flat.Stmt} {s₁ s₂ s₁' s₂' : Flat.State 64}
    (hc : copy .w64 (.slice false elem) (.pair pair) dest alloc = .ok (c, after))
    (hdest : ∀ d e, dest = .mem d e → s₁.frame.slots d = s₂.frame.slots d)
    (r₁ : Reaches lctx₁.ctx c s₁ s₁') (r₂ : Reaches lctx₂.ctx c s₂ s₂') :
    PairReaches lctx₁ lctx₂ c s₁ s₂ s₁' s₂' := by
  cases dest with
  | none =>
    simp only [copy, M.pure_ok, Prod.mk.injEq] at hc; obtain ⟨rfl, _⟩ := hc
    exact .of_leakFree (by simp [stmtLeakFree]) r₁ r₂
  | pair g =>
    simp only [copy, M.pure_ok, Prod.mk.injEq] at hc; obtain ⟨rfl, _⟩ := hc
    exact .of_leakFree (by simp [stmtLeakFree, seqs]) r₁ r₂
  | mem d e =>
    simp only [copy, accessOf, Width.bytes, M.bind_ok, M.pure_ok, Prod.mk.injEq] at hc
    obtain ⟨w, _, hw, rfl, _⟩ := hc
    obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
    obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
    have hd := hdest d e rfl
    have p1 := PairReaches.store_of_reaches (by simp [Flat.Operand.eval, hd]) r₁a r₂a
    have hm₁ : m₁.frame.slots d = s₁.frame.slots d := by
      obtain ⟨f₁, hf₁⟩ := r₁a; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf₁; split at hf₁ <;> cases hf₁; rfl
    have hm₂ : m₂.frame.slots d = s₂.frame.slots d := by
      obtain ⟨f₂, hf₂⟩ := r₂a; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hf₂; split at hf₂ <;> cases hf₂; rfl
    exact PairReaches.seq p1 (PairReaches.store_of_reaches (by simp [Flat.Operand.eval, hm₁, hm₂, hd]) r₁b r₂b)
  | slot _ | wide _ _ => simp [copy, M.refuse_ok] at hc

private theorem check_slice_ty {ctx : Check.Ctx} {exclusive : Bool} {p : Core.Place} {lo hi : Atom}
    {ty : Option Ty} (ht : Check.typeOf ctx (.slice exclusive p lo hi) = .ok ty) :
    ∃ elem, ty = some (.slice exclusive elem) := by
  obtain ⟨_, _, _, _, t, _, rest'⟩ := by simpa only [Check.typeOf, except_bind_ok] using ht
  cases t with
  | arr elem _ =>
    cases exclusive <;> simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok, pure, Except.pure] at rest'
    · cases rest'; exact ⟨elem, rfl⟩
    · obtain ⟨_, _, h⟩ := rest'; cases h; exact ⟨elem, rfl⟩
  | slice ex elem =>
    by_cases h : (exclusive && !ex) = true
    · simp [h, Functor.map, Except.map] at rest'
    · simp [h] at rest'; cases rest'; exact ⟨elem, rfl⟩
  | _ => cases rest'

private theorem slice_base_lf {rty : Ty} {rloc : Loc} {alloc after : Alloc}
    {baseCode : Flat.Stmt} {baseSlot : Nat} {elem : Ty}
    (hb : (match rty, rloc with
      | .arr elem _, .mem a o => do
        let t ← freshSlot; pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
      | .slice _ elem, .pair f => pure (Flat.Stmt.skip, f, elem)
      | _, _ => refuse "a slice of a value that is not an array or a slice") alloc = .ok ((baseCode, baseSlot, elem), after)) :
    stmtLeakFree baseCode = true ∧ alloc.nextSlot ≤ after.nextSlot ∧
      (∀ (w : Nat) {ctx : Flat.Ctx w} {d : Nat} {a b : Flat.State w},
        d < alloc.nextSlot → Reaches ctx baseCode a b → b.frame.slots d = a.frame.slots d) := by
  cases rty <;> cases rloc <;> simp [M.refuse_ok] at hb
  · simp only [Functor.map, StateT.map, freshSlot, StateT.modifyGet, modifyGet,
      MonadStateOf.modifyGet, pure, Except.pure] at hb
    obtain ⟨⟨rfl, _, _⟩, rfl⟩ := Except.ok.inj hb
    refine ⟨rfl, by dsimp; omega, fun w ctx d a b hlt hr => ?_⟩
    obtain ⟨f, hf⟩ := hr; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
    simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf
    simp [Frame.set_slots, show d ≠ alloc.nextSlot by omega]
  · obtain ⟨⟨rfl, _, _⟩, rfl⟩ := Except.ok.inj hb
    refine ⟨rfl, Nat.le_refl _, fun w ctx d a b _ hr => ?_⟩
    obtain ⟨f, hf⟩ := hr; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
    simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf; rfl

private theorem lowerSlice_tail_ok {w : Width} {rty : Ty} {rloc : Loc} {lOp hOp : Flat.Operand}
    {dest : Dest} {m₃ after : Alloc} {rcode c1 c2 code : Flat.Stmt}
    (rest : (match rty, rloc with
        | .arr elem _, .mem a o => do
          let t ← freshSlot
          let __x ← pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
          let __x_1 ← indexAddr (.slot __x.2.1) lOp (__x.2.2.size w)
          let len ← freshSlot
          let pair ← freshSlot
          let _ ← freshSlot
          let c3 ← copy w (.slice false __x.2.2) (.pair pair) dest
          pure (seqs [.tick 1, rcode, c1, c2, __x.1, __x_1.1, .bin len .sub hOp lOp,
            .mov pair (.slot __x_1.2), .mov (pair + 1) (.slot len), c3])
        | .slice _ elem, .pair f => do
          let __x ← pure (Flat.Stmt.skip, f, elem)
          let __x_1 ← indexAddr (.slot __x.2.1) lOp (__x.2.2.size w)
          let len ← freshSlot
          let pair ← freshSlot
          let _ ← freshSlot
          let c3 ← copy w (.slice false __x.2.2) (.pair pair) dest
          pure (seqs [.tick 1, rcode, c1, c2, __x.1, __x_1.1, .bin len .sub hOp lOp,
            .mov pair (.slot __x_1.2), .mov (pair + 1) (.slot len), c3])
        | _, _ => do
          let __x : Flat.Stmt × Nat × Ty ← refuse "a slice of a value that is not an array or a slice"
          let __x_1 ← indexAddr (.slot __x.2.1) lOp (__x.2.2.size w)
          let len ← freshSlot
          let pair ← freshSlot
          let _ ← freshSlot
          let c3 ← copy w (.slice false __x.2.2) (.pair pair) dest
          pure (seqs [.tick 1, rcode, c1, c2, __x.1, __x_1.1, .bin len .sub hOp lOp,
            .mov pair (.slot __x_1.2), .mov (pair + 1) (.slot len), c3])) m₃ = Except.ok (code, after)) :
    ∃ baseCode baseSlot elem' m₄ ac ptr m₅ len' m₆ pair m₇ c3,
      (match rty, rloc with
        | .arr elem _, .mem a o => do
          let t ← freshSlot; pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
        | .slice _ elem, .pair f => pure (Flat.Stmt.skip, f, elem)
        | _, _ => refuse "a slice of a value that is not an array or a slice") m₃ = Except.ok ((baseCode, baseSlot, elem'), m₄) ∧
      indexAddr (.slot baseSlot) lOp (elem'.size w) m₄ = Except.ok ((ac, ptr), m₅) ∧
      freshSlot m₅ = Except.ok (len', m₆) ∧
      freshSlot m₆ = Except.ok (pair, m₇) ∧
      copy w (.slice false elem') (.pair pair) dest { m₇ with nextSlot := m₇.nextSlot + 1 } = Except.ok (c3, after) ∧
      code = seqs [.tick 1, rcode, c1, c2, baseCode, ac, .bin len' .sub hOp lOp, .mov pair (.slot ptr), .mov (pair + 1) (.slot len'), c3] := by
  cases rty <;> cases rloc <;> simp only [M.bind_ok, M.refuse_ok, M.pure_ok] at rest
  case arr.mem elem len a o =>
    obtain ⟨t, m₄, hb1, _, m₄', hb2, ⟨ac, ptr⟩, m₅, ha, len', m₆, hl, pair, m₇, hp, _, m₇', hp2, c3, _, hc3, hlast⟩ := rest
    simp only [freshSlot_ok] at hp2; obtain ⟨_, rfl⟩ := hp2
    obtain ⟨rfl, rfl⟩ := hb2; obtain ⟨rfl, rfl⟩ := hlast
    exact ⟨Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem, m₄, ac, ptr, m₅, len', m₆, pair, m₇, c3,
      by simp [Functor.map, StateT.map, Except.map, hb1], ha, hl, hp, hc3, rfl⟩
  case slice.pair ex elem f =>
    obtain ⟨_, m₄, hb2, ⟨ac, ptr⟩, m₅, ha, len', m₆, hl, pair, m₇, hp, _, m₇', hp2, c3, _, hc3, hlast⟩ := rest
    simp only [freshSlot_ok] at hp2; obtain ⟨_, rfl⟩ := hp2
    obtain ⟨rfl, rfl⟩ := hb2; obtain ⟨rfl, rfl⟩ := hlast
    exact ⟨Flat.Stmt.skip, f, elem, m₃, ac, ptr, m₅, len', m₆, pair, m₇, c3,
      by simp [pure, StateT.pure, Except.pure], ha, hl, hp, hc3, rfl⟩
  all_goals (obtain ⟨_, _, hfalse, _⟩ := rest; exact hfalse.elim)

private theorem slice_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {low : Lowered} {chk : Checked}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {fuel₁ fuel₂ : Nat}
    {exclusive : Bool} {p : Core.Place} {lo hi : Atom} {pl : LabelCheck.PlaceLabel}
    {loL hiL : LabelTree} {out₁ out₂ : Core.Outcome} {fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk (.slice exclusive p lo hi) st₁ fst₁)
    (b₂ : Before run₂ low chk (.slice exclusive p lo hi) st₂ fst₂)
    (hpl : LabelCheck.placeLabel cells p = .ok pl) (hidx : pl.index = false)
    (_hloL : LabelCheck.atomLabel cells lo = .ok loL) (_hloS : loL.isSecret = false)
    (_hhiL : LabelCheck.atomLabel cells hi = .ok hiL) (_hhiS : hiL.isSecret = false)
    (ev₁ : (Exp.slice exclusive p lo hi).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.slice exclusive p lo hi).eval run₂.core st₂ = some out₂)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (_fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (_fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (hn₁ : Flat.exec run₁.flat fuel₁ low.code fst₁ = .normal fst₁')
    (hn₂ : Flat.exec run₂.flat fuel₂ low.code fst₂ = .normal fst₂') :
    PairReaches lctx₁ lctx₂ low.code fst₁ fst₂ fst₁' fst₂' := by
  have sw := b₁.inv.scopeWidth
  obtain ⟨r, m₁, rOk, ⟨c1, lOp⟩, m₂, c1Ok, ⟨c2, hOp⟩, m₃, c2Ok, rest⟩ := by
    simpa only [lowerExp_slice, lowerSlice, M.bind_ok] using b₁.lowered
  obtain ⟨_, _, _, _, t, typedP, _⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  obtain ⟨elem, chkTy⟩ := check_slice_ty b₁.typed
  simp only [Exp.eval, b₁.inv.runOk.coreWidth] at ev₁
  simp only [Exp.eval, b₂.inv.runOk.coreWidth] at ev₂
  cases hp₁ : p.resolve .w64 st₁ with | none => simp [hp₁] at ev₁ | some path₁ =>
  cases hlo₁ : lo.evalScalar .w64 st₁.cells .usize with | none => simp [hp₁, hlo₁] at ev₁ | some lv₁ =>
  cases hhi₁ : hi.evalScalar .w64 st₁.cells .usize with | none => simp [hp₁, hlo₁, hhi₁] at ev₁ | some hv₁ =>
  cases hp₂ : p.resolve .w64 st₂ with | none => simp [hp₂] at ev₂ | some path₂ =>
  cases hlo₂ : lo.evalScalar .w64 st₂.cells .usize with | none => simp [hp₂, hlo₂] at ev₂ | some lv₂ =>
  cases hhi₂ : hi.evalScalar .w64 st₂.cells .usize with | none => simp [hp₂, hlo₂, hhi₂] at ev₂ | some hv₂ =>
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  have g₂ := grows_atomOperand _ _ _ _ _ c1Ok
  have g₃ := grows_atomOperand _ _ _ _ _ c2Ok
  obtain ⟨fstP₁, fstP₂, hpP, _, _, fP₁, fP₂, _⟩ :=
    resolvePlace_pairReaches ct.tick hpl hidx rOk b₁.agrees typedP
      (by rw [place_resolve_tick]; exact hp₁) (by rw [place_resolve_tick]; exact hp₂)
  have ctP := ct.tick.fresh fP₁ fP₂ g₁
  have hloV₁ := Atom.evalScalar_eval hlo₁; have hloV₂ := Atom.evalScalar_eval hlo₂
  have hhiV₁ := Atom.evalScalar_eval hhi₁; have hhiV₂ := Atom.evalScalar_eval hhi₂
  obtain ⟨fstL₁, fstL₂, hpL, fL₁, fL₂, _⟩ := atomOperand_pairReaches ctP c1Ok hloV₁ hloV₂
  have ctL := ctP.fresh fL₁ fL₂ g₂
  obtain ⟨fstH₁, fstH₂, hpH, fH₁, fH₂, _⟩ := atomOperand_pairReaches ctL c2Ok hhiV₁ hhiV₂
  rcases r with ⟨rcode, rloc, rty⟩
  obtain ⟨baseCode, baseSlot, elem', m₄, ac, ptr, m₅, len', m₆, pair, m₇, c3, hb, ha, hl, hp, hc3, hcode⟩ :=
    lowerSlice_tail_ok rest
  obtain ⟨hb_lf, hb_le, hb_wr⟩ := slice_base_lf hb
  have ha_lf : stmtLeakFree ac = true := by
    simp only [indexAddr, M.bind_ok, freshSlot_ok] at ha
    obtain ⟨_, _, ⟨rfl, rfl⟩, hif⟩ := ha
    split at hif <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hif
    · obtain ⟨⟨rfl, _⟩, _⟩ := hif; simp [stmtLeakFree, Flat.BinOp.isVarLatency]
    · obtain ⟨_, _, _, ⟨rfl, _⟩, _⟩ := hif; simp [stmtLeakFree, seqs, Flat.BinOp.isVarLatency]
  have r_ex₁ : Reaches lctx₁.ctx low.code fst₁ fst₁' := by rw [← ct.ctx₁]; exact ⟨fuel₁, hn₁⟩
  have r_ex₂ : Reaches lctx₂.ctx low.code fst₂ fst₂' := by rw [← ct.ctx₂]; exact ⟨fuel₂, hn₂⟩
  rw [hcode] at r_ex₁ r_ex₂
  obtain ⟨mT₁, rT₁, rRest₁⟩ := Reaches.seqs_cons_inv r_ex₁
  obtain ⟨mT₂, rT₂, rRest₂⟩ := Reaches.seqs_cons_inv r_ex₂
  obtain rfl := reaches_det rfl rT₁ ⟨1, rfl⟩
  obtain rfl := reaches_det rfl rT₂ ⟨1, rfl⟩
  obtain ⟨mP₁, rP₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mP₂, rP₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain rfl := reaches_det rfl rP₁ hpP.reach₁
  obtain rfl := reaches_det rfl rP₂ hpP.reach₂
  obtain ⟨mL₁, rL₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mL₂, rL₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain rfl := reaches_det rfl rL₁ hpL.reach₁
  obtain rfl := reaches_det rfl rL₂ hpL.reach₂
  obtain ⟨mH₁, rH₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mH₂, rH₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain rfl := reaches_det rfl rH₁ hpH.reach₁
  obtain rfl := reaches_det rfl rH₂ hpH.reach₂
  obtain ⟨mB₁, rB₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mB₂, rB₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain ⟨mA₁, rA₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mA₂, rA₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain ⟨mSub₁, rSub₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mSub₂, rSub₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain ⟨mM₁, rM₁, rRest₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mM₂, rM₂, rRest₂⟩ := Reaches.seqs_cons_inv rRest₂
  obtain ⟨mM₁', rM₁', rC₁⟩ := Reaches.seqs_cons_inv rRest₁
  obtain ⟨mM₂', rM₂', rC₂⟩ := Reaches.seqs_cons_inv rRest₂
  have hbelow : ∀ d e, low.dest = .mem d e → mM₁'.frame.slots d = mM₂'.frame.slots d := fun d e hmem => by
    have hda := hd (.slice exclusive elem) chkTy d e hmem
    have hlt₁ : d < low.before.nextSlot := hda.2
    have hlt₂ : d < m₁.nextSlot := Nat.lt_of_lt_of_le hlt₁ g₁.slots
    have hlt₃ : d < m₂.nextSlot := Nat.lt_of_lt_of_le hlt₂ g₂.slots
    have hlt₄ : d < m₃.nextSlot := Nat.lt_of_lt_of_le hlt₃ g₃.slots
    have hs_H : mH₁.frame.slots d = mH₂.frame.slots d := by
      rw [fH₁.slots d hlt₃, fH₂.slots d hlt₃, fL₁.slots d hlt₂, fL₂.slots d hlt₂, fP₁.slots d hlt₁, fP₂.slots d hlt₁]
      exact hda.1
    simp only [freshSlot_ok] at hl hp
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := hp
    have hlt₅ : d < m₄.nextSlot := Nat.lt_of_lt_of_le hlt₄ hb_le
    have hm₅_ge : m₄.nextSlot ≤ m₅.nextSlot := by
      simp only [indexAddr, M.bind_ok, freshSlot_ok] at ha
      obtain ⟨_, _, ⟨rfl, rfl⟩, hif⟩ := ha
      split at hif <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hif
      · obtain ⟨_, rfl⟩ := hif; simp
      · obtain ⟨_, _, ⟨_, rfl⟩, _, rfl⟩ := hif; dsimp; omega
    have hlt₆ : d < m₅.nextSlot := Nat.lt_of_lt_of_le hlt₅ hm₅_ge
    have hmB₁ : mB₁.frame.slots d = mH₁.frame.slots d := hb_wr 64 hlt₄ rB₁
    have hmB₂ : mB₂.frame.slots d = mH₂.frame.slots d := hb_wr 64 hlt₄ rB₂
    have hmA₁ : mA₁.frame.slots d = mB₁.frame.slots d := by
      simp only [indexAddr, M.bind_ok, freshSlot_ok] at ha
      obtain ⟨_, _, ⟨rfl, rfl⟩, hif⟩ := ha
      split at hif <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hif
      · obtain ⟨⟨rfl, _⟩, _⟩ := hif
        obtain ⟨f, hf⟩ := rA₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf
        simp [Frame.set_slots, show d ≠ m₄.nextSlot by omega]
      · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, _⟩, _⟩ := hif
        obtain ⟨m, rA₁a, rA₁b⟩ := Reaches.seq_inv rA₁
        obtain ⟨f, hf⟩ := rA₁a; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf
        obtain ⟨f', hf'⟩ := rA₁b; cases f' with | zero => simp [Flat.exec] at hf' | succ _ =>
        simp only [seqs, Flat.exec, Flat.execSimple] at hf'; obtain ⟨rfl⟩ := hf'
        simp [Frame.set_slots, show d ≠ m₄.nextSlot by omega, show d ≠ m₄.nextSlot + 1 by omega]
    have hmA₂ : mA₂.frame.slots d = mB₂.frame.slots d := by
      simp only [indexAddr, M.bind_ok, freshSlot_ok] at ha
      obtain ⟨_, _, ⟨rfl, rfl⟩, hif⟩ := ha
      split at hif <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hif
      · obtain ⟨⟨rfl, _⟩, _⟩ := hif
        obtain ⟨f, hf⟩ := rA₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf
        simp [Frame.set_slots, show d ≠ m₄.nextSlot by omega]
      · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, _⟩, _⟩ := hif
        obtain ⟨m, rA₂a, rA₂b⟩ := Reaches.seq_inv rA₂
        obtain ⟨f, hf⟩ := rA₂a; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hf; obtain ⟨rfl⟩ := hf
        obtain ⟨f', hf'⟩ := rA₂b; cases f' with | zero => simp [Flat.exec] at hf' | succ _ =>
        simp only [seqs, Flat.exec, Flat.execSimple] at hf'; obtain ⟨rfl⟩ := hf'
        simp [Frame.set_slots, show d ≠ m₄.nextSlot by omega, show d ≠ m₄.nextSlot + 1 by omega]
    have hlen_ne : d ≠ m₅.nextSlot := by omega
    have hpair_ne : d ≠ m₅.nextSlot + 1 := by omega
    have hmSub₁ : mSub₁.frame.slots d = mA₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rSub₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hlen_ne]
    have hmSub₂ : mSub₂.frame.slots d = mA₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rSub₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hlen_ne]
    have hmM₁ : mM₁.frame.slots d = mSub₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rM₁; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hpair_ne]
    have hmM₂ : mM₂.frame.slots d = mSub₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rM₂; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hpair_ne]
    have hpair1_ne : d ≠ m₅.nextSlot + 1 + 1 := by omega
    have hmM₁' : mM₁'.frame.slots d = mM₁.frame.slots d := by
      obtain ⟨f, hf⟩ := rM₁'; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hpair1_ne]
    have hmM₂' : mM₂'.frame.slots d = mM₂.frame.slots d := by
      obtain ⟨f, hf⟩ := rM₂'; cases f with | zero => simp [Flat.exec] at hf | succ _ =>
      simp [Flat.exec, Flat.execSimple] at hf; subst hf; simp [Frame.set_slots, hpair1_ne]
    rw [hmM₁', hmM₁, hmSub₁, hmA₁, hmB₁, hmM₂', hmM₂, hmSub₂, hmA₂, hmB₂]
    exact hs_H
  rw [sw] at hc3
  have hc3p := copy_slice_pairReaches hc3 hbelow rC₁ rC₂
  rw [hcode]
  exact PairReaches.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
    (PairReaches.seqs_cons hpP (PairReaches.seqs_cons hpL (PairReaches.seqs_cons hpH
      (PairReaches.seqs_cons (.of_leakFree hb_lf rB₁ rB₂)
        (PairReaches.seqs_cons (.of_leakFree ha_lf rA₁ rA₂)
          (PairReaches.seqs_cons (.of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) rSub₁ rSub₂)
            (PairReaches.seqs_cons (.of_leakFree (by simp [stmtLeakFree]) rM₁ rM₂)
              (PairReaches.seqs_cons (.of_leakFree (by simp [stmtLeakFree]) rM₁' rM₂') hc3p))))))))

private theorem slice_pairEnds {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell} {pc : Bool}
    {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {low : Lowered} {fst₁ fst₂ : Flat.State 64} {fuel₁ fuel₂ : Nat}
    {exclusive : Bool} {p : Core.Place} {lo hi : Atom}
    (hlowOk : ctLowerOk scope cells pc (.slice exclusive p lo hi) = true) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  cases hlowOk

private theorem PairEnds.to_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64}
    (h : PairEnds lctx₁ lctx₂ s fst₁ fst₂ (.normal mid₁) (.normal mid₂)) :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ mid₁ mid₂ := by
  obtain ⟨_, _, _, _, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h
  exact ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩

private theorem homeDest_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {ty : Ty} {home : Home} {aHome aBound : Alloc} {hc : Flat.Stmt} {hd : Dest}
    {fst₁ fst₂ fstH₁ fstH₂ : Flat.State 64}
    (destOk : homeDest .w64 ty home aHome = .ok ((hc, hd), aBound))
    (dataEq : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (r₁ : Reaches lctx₁.ctx hc fst₁ fstH₁) (r₂ : Reaches lctx₂.ctx hc fst₂ fstH₂) :
    PairReaches lctx₁ lctx₂ hc fst₁ fst₂ fstH₁ fstH₂ ∧
      (∀ t, DestAgreeFor t aBound hd fstH₁ fstH₂) ∧
      (∀ a, a < aHome.nextSlot → fstH₁.frame.slots a = fst₁.frame.slots a ∧ fstH₂.frame.slots a = fst₂.frame.slots a) := by
  have r₁' := r₁; have r₂' := r₂
  cases home with
  | none =>
    simp only [homeDest, M.pure_ok, Prod.mk.injEq] at destOk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := destOk
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ _ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ _ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁; subst hf₂
    refine ⟨.of_leakFree rfl r₁' r₂', ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    intro _ _ _ _ _ h; cases h
  | slot n =>
    simp only [homeDest, M.pure_ok, Prod.mk.injEq] at destOk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := destOk
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ _ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ _ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁; subst hf₂
    refine ⟨.of_leakFree rfl r₁' r₂', ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    intro _ _ _ _ _ h
    cases ty <;> dsimp only at h <;> first | contradiction | (split at h <;> contradiction)
  | frame off =>
    simp only [homeDest, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at destOk
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := destOk
    obtain ⟨f₁, hf₁⟩ := r₁; cases f₁ with | zero => simp [Flat.exec] at hf₁ | succ _ =>
    obtain ⟨f₂, hf₂⟩ := r₂; cases f₂ with | zero => simp [Flat.exec] at hf₂ | succ _ =>
    simp [Flat.exec, Flat.execSimple] at hf₁ hf₂; subst hf₁; subst hf₂
    refine ⟨.of_leakFree rfl r₁' r₂', fun _ _ _ a o h => ?_, fun a hlt => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Dest.mem.inj h
      simp [Frame.set_slots, dataEq]
    · simp [Frame.set_slots, show a ≠ aHome.nextSlot by omega]

private theorem refBound_pairReaches {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {retTree : LabelTree} {cells : List LabelCheck.Cell} {cell : LabelCheck.Cell}
    {direct : Option (Nat × List Nat)} {ty : Ty} {bound body : Exp}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {fuel₁ fuel₂ : Nat} {v₁ v₂ : Val} {st₁' st₂' : Core.State}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (b₁ : Before run₁ low chk bound st₁ fst₁) (b₂ : Before run₂ low chk bound st₂ fst₂)
    (hl : LabelCheck.refBound cells bound = some (.ok (cell, direct)))
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.letIn ty bound body) = true)
    (ev₁ : bound.eval run₁.core st₁ = some ⟨.normal v₁, st₁'⟩)
    (ev₂ : bound.eval run₂.core st₂ = some ⟨.normal v₂, st₂'⟩)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ ⟨.normal v₁, st₁'⟩ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ ⟨.normal v₂, st₂'⟩ (Flat.exec run₂.flat fuel₂ low.code fst₂))
    (hn₁ : Flat.exec run₁.flat fuel₁ low.code fst₁ = .normal fst₁')
    (hn₂ : Flat.exec run₂.flat fuel₂ low.code fst₂ = .normal fst₂') :
    PairReaches lctx₁ lctx₂ low.code fst₁ fst₂ fst₁' fst₂' := by
  cases bound with
  | borrow exclusive p =>
    have hl₀ := hl
    simp only [LabelCheck.refBound, Option.some.injEq] at hl
    obtain ⟨pl, hpl, -⟩ := ex_bind_ok hl
    simp only [ctLowerOk] at hlowOk; rw [hl₀] at hlowOk
    simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
    exact borrow_pairReaches ct b₁ b₂ hpl hlowOk.1 ev₁ ev₂ hd fin₁ fin₂ hn₁ hn₂
  | slice exclusive p lo hi =>
    have hl₀ := hl
    simp only [LabelCheck.refBound, Option.some.injEq] at hl
    obtain ⟨pl, hpl, hl'⟩ := ex_bind_ok hl
    obtain ⟨loL, hloL, hl'⟩ := ex_bind_ok hl'
    obtain ⟨hiL, hhiL, hl''⟩ := ex_bind_ok hl'
    have hbounds : loL.isSecret = false ∧ hiL.isSecret = false := by
      by_cases h : (loL.isSecret || hiL.isSecret) = true
      · simp [h, LabelCheck.refuse] at hl''
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h; exact h
    simp only [ctLowerOk] at hlowOk; rw [hl₀] at hlowOk
    cases hpl' : LabelCheck.placeLabel cells p with
    | error _ => simp [hpl'] at hlowOk
    | ok pl' =>
      simp only [hpl', Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
      exact slice_pairReaches ct b₁ b₂ hpl' hlowOk.1 hloL hbounds.1 hhiL hbounds.2 ev₁ ev₂ hd fin₁ fin₂ hn₁ hn₂
  | atom a =>
    cases a with
    | var idx =>
      have hdest : DestAgree low.before low.dest fst₁ fst₂ := fun a' o hmem => by
        obtain ⟨t', _, hty⟩ := by
          simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using b₁.typed
        exact hd t' hty.symm a' o hmem
      exact (hn₁ ▸ hn₂ ▸ atom_pairEnds ct b₁ b₂ hdest ev₁ ev₂ fin₁ fin₂).to_pairReaches
    | lit _ _ | unit => simp [LabelCheck.refBound] at hl
  | read p =>
    cases p with
    | var idx =>
      simp only [LabelCheck.refBound] at hl
      cases hc : cells[idx]? with
      | none => simp [hc] at hl
      | some c =>
        simp only [hc] at hl
        by_cases href : c.ref
        · have hdest : DestAgree low.before low.dest fst₁ fst₂ := fun a' o hmem => by
            obtain ⟨t', _, hty⟩ := by
              simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using b₁.typed
            exact hd t' hty.symm a' o hmem
          exact (hn₁ ▸ hn₂ ▸ read_pairEnds ct b₁ b₂ hdest (.inr ⟨idx, rfl⟩) ev₁ ev₂ fin₁ fin₂).to_pairReaches
        · simp [href] at hl
    | field _ _ | index _ _ | deref _ => simp [LabelCheck.refBound] at hl
  | borrow2 _ _ | bin _ _ _ | un _ _ | checked _ _ _ _ | len _ | mk _ | ctor _ _ | call _ _
  | letIn _ _ _ | assign _ _ | seq _ _ | ite _ _ _ | matchEnum _ _ | switch _ _ _ _
  | loop _ _ _ _ _ | brk | cont | ret _ =>
    simp [LabelCheck.refBound] at hl

private theorem leakSimple_addCost {w : Nat} (lctx : Flat.LeakCtx w) (d : Nat)
    (s : Flat.Stmt) (st : Flat.State w) :
    Flat.Stmt.leakSimple lctx { st with cost := st.cost + d } s = Flat.Stmt.leakSimple lctx st s := by
  cases s <;> simp [Flat.Stmt.leakSimple]

private theorem leak_addCost {w : Nat} (lctx : Flat.LeakCtx w) (d : Nat) :
    ∀ (fuel : Nat) (s : Flat.Stmt) (st : Flat.State w),
      Flat.Stmt.leak lctx fuel s { st with cost := st.cost + d } = Flat.Stmt.leak lctx fuel s st
  | 0, _, _ => rfl
  | fuel + 1, s, st => by
    cases s with
    | seq a b =>
      dsimp only [Flat.Stmt.leak]
      rw [exec_addCost, leak_addCost lctx d fuel a st]
      cases Flat.exec lctx.ctx fuel a st <;> cases Flat.Stmt.leak lctx fuel a st <;>
        simp [Flat.Outcome.addCost, leak_addCost lctx d fuel b]
    | ite c t e =>
      simp only [Flat.Stmt.leak]
      split <;> simp [leak_addCost lctx d fuel]
    | block b => simp only [Flat.Stmt.leak, leak_addCost lctx d fuel b st]
    | loop b =>
      dsimp only [Flat.Stmt.leak]
      rw [exec_addCost, leak_addCost lctx d fuel b st]
      cases Flat.exec lctx.ctx fuel b st with
      | normal st' =>
        cases Flat.Stmt.leak lctx fuel b st <;>
          simp [Flat.Outcome.addCost, leak_addCost lctx d fuel (.loop b) st']
      | branch n st' =>
        cases n <;> cases Flat.Stmt.leak lctx fuel b st <;>
          simp [Flat.Outcome.addCost, leak_addCost lctx d fuel (.loop b) st']
      | ret _ _ | stuck | outOfFuel =>
        cases Flat.Stmt.leak lctx fuel b st <;> simp [Flat.Outcome.addCost]
    | _ => simp only [Flat.Stmt.leak, leakSimple_addCost]

private theorem retryBody_ctCheck_mono {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell}
    {body : Exp} :
    ∀ n (t : LabelTree) (o : LabelCheck.Out),
      LabelCheck.retryBody (fun t' => LabelCheck.ctCheck scope (⟨t', false⟩ :: cells) false body) n t = .ok o →
      ∃ t', (∀ v₁ v₂, Core.Noninterference.ValAgree t v₁ v₂ → Core.Noninterference.ValAgree t' v₁ v₂) ∧
        LabelCheck.ctCheck scope (⟨t', false⟩ :: cells) false body = .ok o ∧
        t' = retryLetTree (fun t' => LabelCheck.ctCheck scope (⟨t', false⟩ :: cells) false body) n t
  | 0, t, o, h => ⟨t, fun _ _ hv => hv, by
      simp only [LabelCheck.retryBody] at h
      cases hr : LabelCheck.ctCheck scope (⟨t, false⟩ :: cells) false body with
      | ok o' => rw [hr] at h; simp [LabelCheck.unbind] at h; subst h; rfl
      | error e =>
        cases e with
        | refuse _ => simp [LabelCheck.unbind, hr] at h
        | raise idx sel need => cases idx <;> simp [LabelCheck.unbind, LabelCheck.refuse, hr] at h, rfl⟩
  | n + 1, t, o, h => by
    simp only [LabelCheck.retryBody] at h
    cases hc : LabelCheck.ctCheck scope (⟨t, false⟩ :: cells) false body with
    | ok o' =>
      rw [hc] at h; simp only [LabelCheck.unbind, Except.ok.injEq] at h; subst h
      exact ⟨t, fun _ _ hv => hv, hc, by simp [retryLetTree, hc]⟩
    | error e =>
      cases e with
      | refuse _ => rw [hc] at h; cases h
      | raise idx sel need =>
        cases idx with
        | succ _ => rw [hc] at h; cases h
        | zero =>
          simp only [hc] at h
          split at h
          · simp [LabelCheck.refuse] at h
          · obtain ⟨t', mono, h', ht'⟩ := retryBody_ctCheck_mono n (t.raiseAt sel need) o h
            refine ⟨t', fun v₁ v₂ hv => mono v₁ v₂ (LabelSound.ValAgree.mono (LabelTree.le_raiseAt t sel need) hv), h', ?_⟩
            simpa [retryLetTree, hc, *] using ht'

private theorem letIn_normal_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {c : LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ stB₁ stB₂ : Core.State}
    {fst₁ fst₂ fstH₁ fstH₂ fstB₁ fstB₂ : Flat.State 64}
    {ty : Ty} {bound body : Exp} {vhome : Home} {hc bodyCode : Flat.Stmt}
    {hd : Dest} {aHome aBound aBody aAfter : Alloc} {boundCode : Flat.Stmt} {bor : Bool}
    {targets : List Borrow.Target} {borrowBody : List Borrow.Target}
    {v₁ v₂ : Val} {outBody₁ outBody₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihBody : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body)
    (simBody : ExpSim .w64 body)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.letIn ty bound body))
    (b₁ : Before run₁ low chk (.letIn ty bound body) st₁ fst₁)
    (b₂ : Before run₂ low chk (.letIn ty bound body) st₂ fst₂)
    (codeEq : low.code = seqs [.tick 1, hc, boundCode, bodyCode])
    (homeOk : homeFor low.scope.width ty bor low.before = .ok (vhome, aHome))
    (destOk : homeDest low.scope.width ty vhome aHome = .ok ((hc, hd), aBound))
    (boundOk : lowerExp low.scope bound hd aBound = .ok (boundCode, aBody))
    (bodyOk : lowerExp (low.scope.push ⟨ty, vhome, true⟩) body low.dest aBody = .ok (bodyCode, aAfter))
    (after : low.after = { aAfter with dataTop := low.before.dataTop })
    (typedBody : Check.typeOf (chk.ctx.push ty .local) body = .ok chk.ty)
    (borrowBodyOk : Borrow.borrowExp (chk.ctx.push ty .local)
      (targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans)
      chk.liveAfter body = .ok borrowBody)
    (hchkBody : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (c :: cells) false body = .ok ctOut)
    (hlowBody : ctLowerOk ⟨lctx₁.labels, retTree⟩ (c :: cells) false body = true)
    (hdDest : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (evBound₁ : bound.eval run₁.core st₁.tick = some ⟨.normal v₁, stB₁⟩)
    (evBound₂ : bound.eval run₂.core st₂.tick = some ⟨.normal v₂, stB₂⟩)
    (evBody₁ : body.eval run₁.core (stB₁.push v₁) = some outBody₁)
    (evBody₂ : body.eval run₂.core (stB₂.push v₂) = some outBody₂)
    (htypBody₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core body (stB₁.push v₁), TypeSound.Typed run₁.core x)
    (htypBody₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core body (stB₂.push v₂), TypeSound.Typed run₂.core x)
    (home₁ : LetHome run₁ low.scope low.before aBound ⟨ty, vhome, true⟩ hd fstH₁)
    (home₂ : LetHome run₂ low.scope low.before aBound ⟨ty, vhome, true⟩ hd fstH₂)
    (hpH : PairReaches lctx₁ lctx₂ hc { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } fstH₁ fstH₂)
    (hpB : PairReaches lctx₁ lctx₂ boundCode fstH₁ fstH₂ fstB₁ fstB₂)
    (keepsB₁ : Keeps run₁ low.scope low.before none .none fst₁ fstB₁)
    (keepsB₂ : Keeps run₂ low.scope low.before none .none fst₂ fstB₂)
    (invB₁ : Inv run₁ low.scope aBound stB₁ fstB₁)
    (invB₂ : Inv run₂ low.scope aBound stB₂ fstB₂)
    (cost₁ : fstB₁.cost + run₁.work ≤ (run₁.work + 1) * stB₁.steps)
    (cost₂ : fstB₂.cost + run₂.work ≤ (run₂.work + 1) * stB₂.steps)
    (unit₁ : ty = .unit → v₁ = .unit) (unit₂ : ty = .unit → v₂ = .unit)
    (kept₁ : ∀ n ∈ destReads hd, fstB₁.frame.slots n = fstH₁.frame.slots n)
    (kept₂ : ∀ n ∈ destReads hd, fstB₂.frame.slots n = fstH₂.frame.slots n)
    (holdsB₁ : ∀ cell, destCell fstB₁ ty hd = some cell → Holds .w64 (homeIn run₁ low.scope) fstB₁ cell v₁)
    (holdsB₂ : ∀ cell, destCell fstB₂ ty hd = some cell → Holds .w64 (homeIn run₂ low.scope) fstB₂ cell v₂)
    (relPush : LabelSound.Rel lctx₁.labels (c :: cells) (stB₁.push v₁) (stB₂.push v₂))
    (refPush : RefAgree (c :: cells) (stB₁.push v₁) (stB₂.push v₂))
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ outBody₁.pop (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ outBody₂.pop (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  let nv : Var := ⟨ty, vhome, true⟩
  have growsAll := grows_homeFor _ _ _ _ _ _ homeOk |>.trans
    (grows_homeDest _ _ _ _ _ _ destOk) |>.trans
    ((lowerExp_grows _ _ _ _ _ _ boundOk).trans (lowerExp_grows _ _ _ _ _ _ bodyOk))
  have growsBound := lowerExp_grows _ _ _ _ _ _ boundOk
  have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have fitsAll₁ : aAfter.dataMax ≤ run₁.dataBytes := by simpa [after] using b₁.fits
  have fitsAll₂ : aAfter.dataMax ≤ run₂.dataBytes := by simpa [after] using b₂.fits
  have fresh₁ := home₁.fresh aBody growsBound (Nat.le_trans growsBody.size fitsAll₁)
  have fresh₂ := home₂.fresh aBody growsBound (Nat.le_trans growsBody.size fitsAll₂)
  have down₁ : Borrow.NoAlias.pointsDown (stB₁.push v₁) = true :=
    ((Bool.and_eq_true _ _).mp (b₁.sound _ (by
      rw [Borrow.NoAlias.visits.eq_def]; simp only [evBound₁]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (visits_self _ _ _)))).1).1
  have down₂ : Borrow.NoAlias.pointsDown (stB₂.push v₂) = true :=
    ((Bool.and_eq_true _ _).mp (b₂.sound _ (by
      rw [Borrow.NoAlias.visits.eq_def]; simp only [evBound₂]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (visits_self _ _ _)))).1).1
  have invPush₁ := (invB₁.realloc ct.inv₁.allocated).push fresh₁
    (home₁.holds _ fstB₁ v₁ kept₁ unit₁ holdsB₁) down₁
  have invPush₂ := (invB₂.realloc ct.inv₂.allocated).push fresh₂
    (home₂.holds _ fstB₂ v₂ kept₂ unit₂ holdsB₂) down₂
  have ctBody : CtInv run₁ run₂ lctx₁ lctx₂ (c :: cells) (low.scope.push nv) aBody
      (stB₁.push v₁) (stB₂.push v₂) fstB₁ fstB₂ :=
    { inv₁ := invPush₁.withCost (by simp only [Core.State.push]; omega)
      inv₂ := invPush₂.withCost (by simp only [Core.State.push]; omega)
      rel := relPush, refAgree := refPush, hsl := ct.hsl, ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂
      dataAddrEq := by rw [invPush₁.dataAddr, invPush₂.dataAddr, ← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
      hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }
  let chkB : Checked := ⟨chk.ctx.push ty .local, chk.ty,
    targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans, chk.liveAfter⟩
  let lowB : Lowered := ⟨low.scope.push nv, low.dest, aBody, aAfter, bodyCode⟩
  have bBody₁ : Before run₁ lowB chkB body (stB₁.push v₁) fstB₁ :=
    { lowered := bodyOk, fits := fitsAll₁, workFits := by simpa [after] using b₁.workFits,
      typed := typedBody,
      borrowed := ⟨_, borrowBodyOk⟩, agrees := b₁.agrees.push ty vhome rfl,
      callees := b₁.callees.mono ⟨fun _ h => by simp [Lower.callSites, h],
        fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
      inv := ctBody.inv₁,
      dest := fun t ht => (((b₁.dest t ht).push fresh₁).keep keepsB₁.push fresh₁.grows).1,
      sound := fun x hx => b₁.sound x (by
        rw [Borrow.NoAlias.visits.eq_def]; simp only [evBound₁]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)) }
  have bBody₂ : Before run₂ lowB chkB body (stB₂.push v₂) fstB₂ :=
    { lowered := bodyOk, fits := fitsAll₂, workFits := by simpa [after] using b₂.workFits,
      typed := typedBody,
      borrowed := ⟨_, borrowBodyOk⟩, agrees := b₂.agrees.push ty vhome rfl,
      callees := b₂.callees.mono ⟨fun _ h => by simp [Lower.callSites, h],
        fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
      inv := ctBody.inv₂,
      dest := fun t ht => (((b₂.dest t ht).push fresh₂).keep keepsB₂.push fresh₂.grows).1,
      sound := fun x hx => b₂.sound x (by
        rw [Borrow.NoAlias.visits.eq_def]; simp only [evBound₂]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)) }
  obtain ⟨fBody₁, finBody₁⟩ := simBody run₁ lowB chkB (stB₁.push v₁) fstB₁ outBody₁ bBody₁ evBody₁
  obtain ⟨fBody₂, finBody₂⟩ := simBody run₂ lowB chkB (stB₂.push v₂) fstB₂ outBody₂ bBody₂ evBody₂
  have hdBody : DestAgreeFor chk.ty aBody low.dest fstB₁ fstB₂ :=
    DestAgreeFor.of_keeps_none hdDest
      ((grows_homeFor _ _ _ _ _ _ homeOk).trans
        ((grows_homeDest _ _ _ _ _ _ destOk).trans growsBound))
      ct.cellsOf_eq b₁.dest keepsB₁ keepsB₂
  have hpBody := ihBody ctBody (rctx.mono (fun _ _ h => List.mem_append_right _ h))
    bBody₁ bBody₂ evBody₁ evBody₂ htypBody₁ htypBody₂ hchkBody hlowBody hdBody finBody₁ finBody₂
  have hpSeq := PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
    (PairEnds.seq_normal hpH (PairEnds.seq_normal hpB hpBody))
  exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm (codeEq.symm ▸ hpSeq)
    (Finish.ne_outOfFuel finBody₁) (Finish.ne_outOfFuel finBody₂) fin₁ fin₂

private theorem refFree_get : ∀ {v : Val} {sel : List Nat} {w : Val},
    Borrow.NoAlias.refFree v = true → v.get sel = some w → Borrow.NoAlias.refFree w = true
  | v, [], _, hv, hw => by cases hw; exact hv
  | .agg es, k :: ks, w, hv, hw => by
    simp only [Val.get] at hw
    cases hk : es[k]? with
    | none => simp [hk] at hw
    | some ek =>
      simp only [hk] at hw
      have hek : Borrow.NoAlias.refFree ek = true := by
        simp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hv ⊢
        clear hw ks; induction es generalizing k with
        | nil => simp at hk
        | cons e es' ih =>
          rw [Borrow.NoAlias.allPointBelow.eq_def] at hv
          cases k with
          | zero => simp at hk; subst hk; exact (Bool.and_eq_true _ _ |>.mp hv).1
          | succ k' => exact ih k' (Bool.and_eq_true _ _ |>.mp hv).2 hk
      exact refFree_get hek hw
  | .unit, _ :: _, _, _, hw | .scalar _ _, _ :: _, _, _, hw | .ref _, _ :: _, _, _, hw
  | .slice _ _ _, _ :: _, _, _, hw => by simp [Val.get] at hw

private theorem place_resolve_eq {labels : Core.Callee → Option Core.FnLabels}
    {cells : List LabelCheck.Cell} {st₁ st₂ : Core.State}
    (rel : LabelSound.Rel labels cells st₁ st₂) (ref : RefAgree cells st₁ st₂) :
    ∀ {p : Core.Place} {pl : LabelCheck.PlaceLabel} {path₁ path₂ : Path},
      LabelCheck.placeLabel cells p = .ok pl → pl.index = false →
      p.resolve .w64 st₁ = some path₁ → p.resolve .w64 st₂ = some path₂ →
      path₁ = path₂
  | .var idx, pl, path₁, path₂, hpl, _, hr₁, hr₂ => by
    simp only [LabelCheck.placeLabel] at hpl
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at hpl
    | some c =>
      have hlen : st₁.cells.length = st₂.cells.length := by
        rw [rel.holds₁.length, rel.holds₂.length]
      simp only [Place.resolve, hlen] at hr₁ hr₂
      rw [hr₁] at hr₂; cases hr₂; rfl
  | .field base f, pl, path₁, path₂, hpl, hidx, hr₁, hr₂ => by
    simp only [LabelCheck.placeLabel] at hpl
    obtain ⟨b, hb, h⟩ := ex_bind_ok hpl
    have hb_idx : b.index = false := by cases h; exact hidx
    simp only [Place.resolve] at hr₁ hr₂
    cases hp₁ : base.resolve .w64 st₁ <;> simp [hp₁] at hr₁
    cases hp₂ : base.resolve .w64 st₂ <;> simp [hp₂] at hr₂
    subst hr₁; subst hr₂
    cases place_resolve_eq rel ref hb hb_idx hp₁ hp₂; rfl
  | .index base i, pl, path₁, path₂, hpl, hidx, hr₁, hr₂ => by
    simp only [LabelCheck.placeLabel] at hpl
    obtain ⟨il, hil, h⟩ := ex_bind_ok hpl
    have hlen : st₁.cells.length = st₂.cells.length := by
      rw [rel.holds₁.length, rel.holds₂.length]
    have hi_s : il.isSecret = false := by
      cases base <;> simp only at h <;> obtain ⟨view, _, h'⟩ := ex_bind_ok h <;>
        cases ht : view.tree <;> simp [ht, LabelCheck.refuse, pure, Except.pure] at h' <;>
        (subst h'; simp only [Bool.or_eq_false_iff] at hidx; exact hidx.2)
    have he := rel.atom_scalar (ty := .usize) (width := .w64) hil hi_s
    simp only [Place.resolve] at hr₁ hr₂
    cases hbp₁ : base.resolve .w64 st₁ with
    | none => simp [hbp₁] at hr₁
    | some bp₁ =>
    cases hbp₂ : base.resolve .w64 st₂ with
    | none => simp [hbp₂] at hr₂
    | some bp₂ =>
    simp only [hbp₁, hbp₂] at hr₁ hr₂
    have hbp_eq : bp₁ = bp₂ := by
      cases base with
      | var idx =>
        simp only [Place.resolve, hlen] at hbp₁ hbp₂
        rw [hbp₁] at hbp₂; exact Option.some.inj hbp₂
      | field _ _ | index _ _ | deref _ =>
        simp only at h
        obtain ⟨view, hview, h'⟩ := ex_bind_ok h
        cases ht : view.tree with
        | node _ _ => simp [ht, LabelCheck.refuse] at h'
        | leaf _ =>
          simp only [ht, pure, Except.pure, Except.ok.injEq] at h'
          subst h'
          exact place_resolve_eq rel ref hview (Bool.or_eq_false_iff.mp hidx).1 hbp₁ hbp₂
    rw [← hbp_eq] at hbp₂ hr₂
    simp only [he] at hr₁ hr₂
    cases hiv : i.evalScalar .w64 st₂.cells .usize <;> simp [hiv] at hr₁ hr₂
    cases hg₁ : st₁.get bp₁ <;> simp [hg₁] at hr₁
    cases hg₂ : st₂.get bp₁ <;> simp [hg₂] at hr₂
    rename_i iv gv₁ gv₂
    simp only [Core.State.get, Core.State.cellAt] at hg₁ hg₂
    have hlt₁ : bp₁.root < st₁.cells.length :=
      Nat.lt_of_not_ge fun hge => by
        simp [show ¬(bp₁.root < st₁.cells.length) by omega] at hg₁
    simp only [hlt₁, ↓reduceIte] at hg₁
    have hlt₂ : bp₁.root < st₂.cells.length := by rw [← hlen]; exact hlt₁
    simp only [hlt₂, ↓reduceIte] at hg₂
    let idx := cells.length - 1 - bp₁.root
    have hidx_lt : idx < cells.length := by have := rel.holds₁.length; omega
    cases hc : cells[idx]? with
    | none => exfalso; have := List.getElem?_eq_none_iff.mp hc; omega
    | some c =>
      have hidx_eq₁ : st₁.cells.length - 1 - bp₁.root = idx := by rw [rel.holds₁.length]
      have hidx_eq₂ : st₂.cells.length - 1 - bp₁.root = idx := by rw [rel.holds₂.length]
      rw [hidx_eq₁] at hg₁; rw [hidx_eq₂] at hg₂
      by_cases href : c.ref
      · have hst := ref idx c hc href
        rw [hst] at hg₁; rw [hg₁] at hg₂; cases hg₂
        cases gv₁ <;> simp at hr₁ hr₂
        · rw [hr₁.2] at hr₂; exact hr₂.2
        · rw [hr₁.2] at hr₂; exact hr₂.2
      · have href_f : c.ref = false := Bool.eq_false_iff.mpr href
        cases hc₁ : st₁.cells[idx]? <;> simp [hc₁] at hg₁
        cases hc₂ : st₂.cells[idx]? <;> simp [hc₂] at hg₂
        have hf₁ := refFree_get ((rel.holds₁.cell idx c _ hc hc₁).1 href_f) hg₁
        have hf₂ := refFree_get ((rel.holds₂.cell idx c _ hc hc₂).1 href_f) hg₂
        cases gv₁ <;> simp at hr₁ <;> cases gv₂ <;> simp at hr₂
        · rw [hr₁.2] at hr₂; exact hr₂.2
        · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₂
        · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₁
        · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₁
  | .deref base, pl, path₁, path₂, hpl, _, hr₁, hr₂ => by
    cases base with
    | field _ _ | index _ _ | deref _ => simp [LabelCheck.placeLabel, LabelCheck.refuse] at hpl
    | var idx =>
      simp only [LabelCheck.placeLabel, except_bind_ok, LabelCheck.refLabel] at hpl
      cases hc : cells[idx]? with
      | none => simp [hc, LabelCheck.refuse] at hpl
      | some c =>
        simp only [hc] at hpl
        by_cases href : c.ref
        · have hst := ref idx c hc href
          have hlen₁ : idx < st₁.cells.length := by rw [rel.holds₁.length]; exact (List.getElem?_eq_some_iff.1 hc).1
          have hlen₂ : idx < st₂.cells.length := by rw [rel.holds₂.length]; exact (List.getElem?_eq_some_iff.1 hc).1
          have hget₁ : st₁.get ⟨st₁.cells.length - 1 - idx, []⟩ = st₁.cells[idx]? := by
            have hlt₁ : st₁.cells.length - 1 - idx < st₁.cells.length := by omega
            simp only [Core.State.get, Core.State.cellAt, hlt₁, ↓reduceIte]
            rw [show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega]
            cases st₁.cells[idx]? <;> simp [Val.get]
          have hget₂ : st₂.get ⟨st₂.cells.length - 1 - idx, []⟩ = st₂.cells[idx]? := by
            have hlt₂ : st₂.cells.length - 1 - idx < st₂.cells.length := by omega
            simp only [Core.State.get, Core.State.cellAt, hlt₂, ↓reduceIte]
            rw [show st₂.cells.length - 1 - (st₂.cells.length - 1 - idx) = idx by omega]
            cases st₂.cells[idx]? <;> simp [Val.get]
          simp only [Place.resolve, hlen₁, hlen₂, ↓reduceIte, hget₁, hget₂, hst] at hr₁ hr₂
          rw [hr₁] at hr₂; cases hr₂; rfl
        · simp [href, LabelCheck.refuse] at hpl

private theorem refBound_val_eq {run₁ run₂ : Run .w64} {lctx₁ : Flat.LeakCtx 64}
    {retTree : LabelTree} {cells : List LabelCheck.Cell} {cell : LabelCheck.Cell}
    {direct : Option (Nat × List Nat)} {ty : Ty} {bound body : Exp}
    {st₁ st₂ : Core.State} {v₁ v₂ : Val} {stB₁ stB₂ : Core.State}
    (hw₁ : run₁.core.width = .w64) (hw₂ : run₂.core.width = .w64)
    (rel : LabelSound.Rel lctx₁.labels cells st₁ st₂) (ref : RefAgree cells st₁ st₂)
    (hl : LabelCheck.refBound cells bound = some (.ok (cell, direct)))
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.letIn ty bound body) = true)
    (ev₁ : bound.eval run₁.core st₁.tick = some ⟨.normal v₁, stB₁⟩)
    (ev₂ : bound.eval run₂.core st₂.tick = some ⟨.normal v₂, stB₂⟩) :
    v₁ = v₂ := by
  cases bound with
  | borrow exclusive p =>
    have hl₀ := hl
    simp only [LabelCheck.refBound, Option.some.injEq] at hl
    obtain ⟨pl, hpl, -⟩ := ex_bind_ok hl
    simp only [ctLowerOk] at hlowOk; rw [hl₀] at hlowOk
    simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
    simp only [Exp.eval, Option.map_eq_some_iff] at ev₁ ev₂
    obtain ⟨path₁, hr₁, h₁⟩ := ev₁; obtain ⟨path₂, hr₂, h₂⟩ := ev₂
    cases h₁; cases h₂
    rw [hw₁] at hr₁; rw [hw₂] at hr₂
    cases place_resolve_eq rel.tick ref hpl hlowOk.1 hr₁ hr₂; rfl
  | slice exclusive p lo hi =>
    have hl₀ := hl
    simp only [LabelCheck.refBound, Option.some.injEq] at hl
    obtain ⟨pl, hpl, hl'⟩ := ex_bind_ok hl
    obtain ⟨loL, hloL, hl'⟩ := ex_bind_ok hl'
    obtain ⟨hiL, hhiL, hl''⟩ := ex_bind_ok hl'
    have hbounds : loL.isSecret = false ∧ hiL.isSecret = false := by
      by_cases h : (loL.isSecret || hiL.isSecret) = true
      · simp [h, LabelCheck.refuse] at hl''
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h; exact h
    simp only [ctLowerOk] at hlowOk; rw [hl₀] at hlowOk
    cases hpl' : LabelCheck.placeLabel cells p with
    | error _ => simp [hpl'] at hlowOk
    | ok pl' =>
      simp only [hpl', Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
      simp only [Exp.eval, hw₁, hw₂] at ev₁ ev₂
      cases hr₁ : p.resolve .w64 st₁.tick with
      | none => simp [hr₁] at ev₁
      | some path₁ =>
        cases hr₂ : p.resolve .w64 st₂.tick with
        | none => simp [hr₂] at ev₂
        | some path₂ =>
          cases place_resolve_eq rel.tick ref hpl' hlowOk.1 hr₁ hr₂
          have helo := rel.tick.atom_scalar (ty := .usize) (width := .w64) hloL hbounds.1
          have hehi := rel.tick.atom_scalar (ty := .usize) (width := .w64) hhiL hbounds.2
          rw [hr₁] at ev₁; rw [hr₂] at ev₂
          rw [helo, hehi] at ev₁
          cases hlo : lo.evalScalar .w64 st₂.tick.cells .usize with
          | none => simp [hlo] at ev₁ ev₂
          | some loV =>
            cases hhi : hi.evalScalar .w64 st₂.tick.cells .usize with
            | none => simp [hlo, hhi] at ev₁ ev₂
            | some hiV =>
              simp only [hlo, hhi] at ev₁ ev₂
              cases hr₁' : st₁.tick.get path₁ with
              | none => simp [hr₁'] at ev₁
              | some gv₁ =>
                cases hr₂' : st₂.tick.get path₁ with
                | none => simp [hr₂'] at ev₂
                | some gv₂ =>
                  simp only [Core.State.get, Core.State.cellAt] at hr₁' hr₂'
                  have hlt₁ : path₁.root < st₁.tick.cells.length :=
                    Nat.lt_of_not_ge fun hge => by
                      simp [show ¬(path₁.root < st₁.tick.cells.length) by omega] at hr₁'
                  simp only [hlt₁, ↓reduceIte] at hr₁'
                  have hlt₂ : path₁.root < st₂.tick.cells.length := by
                    simpa [State.tick, rel.holds₁.length, rel.holds₂.length] using hlt₁
                  simp only [hlt₂, ↓reduceIte] at hr₂'
                  let idx := cells.length - 1 - path₁.root
                  have hidx_lt : idx < cells.length := by
                    have := rel.holds₁.length; simp [State.tick] at hlt₁; omega
                  cases hc : cells[idx]? with
                  | none => exfalso; have := List.getElem?_eq_none_iff.mp hc; omega
                  | some c =>
                    have hidx_eq₁ : st₁.tick.cells.length - 1 - path₁.root = idx := by
                      simp [idx, State.tick, rel.holds₁.length]
                    have hidx_eq₂ : st₂.tick.cells.length - 1 - path₁.root = idx := by
                      simp [idx, State.tick, rel.holds₂.length]
                    rw [hidx_eq₁] at hr₁'; rw [hidx_eq₂] at hr₂'
                    by_cases href : c.ref
                    · have hst := ref idx c hc href
                      have hget₁ : st₁.tick.get path₁ = some gv₁ := by
                        simpa [Core.State.get, Core.State.cellAt, hlt₁, hidx_eq₁] using hr₁'
                      have hget₂ : st₂.tick.get path₁ = some gv₂ := by
                        simpa [Core.State.get, Core.State.cellAt, hlt₂, hidx_eq₂] using hr₂'
                      simp only [State.tick] at hr₁' hr₂'
                      rw [hst] at hr₁'; rw [hr₁'] at hr₂'; cases hr₂'
                      rw [hget₁] at ev₁; rw [hget₂] at ev₂
                      cases gv₁ <;> simp at ev₁ ev₂
                      · obtain ⟨-, h₁⟩ := ev₁; obtain ⟨-, h₂⟩ := ev₂; cases h₁; cases h₂; rfl
                      · obtain ⟨-, h₁⟩ := ev₁; obtain ⟨-, h₂⟩ := ev₂; cases h₁; cases h₂; rfl
                    · have href_f : c.ref = false := Bool.eq_false_iff.mpr href
                      cases hcell₁ : st₁.tick.cells[idx]? with
                      | none => simp [hcell₁] at hr₁'
                      | some cv₁ =>
                        cases hcell₂ : st₂.tick.cells[idx]? with
                        | none => simp [hcell₂] at hr₂'
                        | some cv₂ =>
                          simp only [hcell₁] at hr₁'; simp only [hcell₂] at hr₂'
                          have hf₁ := refFree_get ((rel.holds₁.tick.cell idx c cv₁ hc hcell₁).1 href_f) hr₁'
                          have hf₂ := refFree_get ((rel.holds₂.tick.cell idx c cv₂ hc hcell₂).1 href_f) hr₂'
                          have hget₁ : st₁.tick.get path₁ = some gv₁ := by
                            simpa [Core.State.get, Core.State.cellAt, hlt₁, hidx_eq₁, hcell₁] using hr₁'
                          have hget₂ : st₂.tick.get path₁ = some gv₂ := by
                            simpa [Core.State.get, Core.State.cellAt, hlt₂, hidx_eq₂, hcell₂] using hr₂'
                          rw [hget₁] at ev₁; rw [hget₂] at ev₂
                          cases gv₁ <;> simp at ev₁ <;> cases gv₂ <;> simp at ev₂
                          · obtain ⟨-, h₁⟩ := ev₁; obtain ⟨-, h₂⟩ := ev₂; cases h₁; cases h₂; rfl
                          · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₂
                          · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₁
                          · simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hf₁
  | atom a =>
    cases a with
    | var idx =>
      simp only [LabelCheck.refBound] at hl
      cases hc : cells[idx]? with
      | none => simp [hc] at hl
      | some c =>
        simp only [hc] at hl
        by_cases href : c.ref
        · have hst := ref idx c hc href
          simp only [Exp.eval, Atom.eval, State.tick] at ev₁ ev₂
          rw [hst] at ev₁
          cases hval : st₂.cells[idx]? <;> simp [hval] at ev₁ ev₂
          cases ev₁; cases ev₂; rfl
        · simp [href] at hl
    | lit _ _ | unit => simp [LabelCheck.refBound] at hl
  | read p =>
    cases p with
    | var idx =>
      simp only [LabelCheck.refBound] at hl
      cases hc : cells[idx]? with
      | none => simp [hc] at hl
      | some c =>
        simp only [hc] at hl
        by_cases href : c.ref
        · have hst := ref idx c hc href
          have hlt₁ : idx < st₁.cells.length := by
            rw [rel.holds₁.length]; exact (List.getElem?_eq_some_iff.1 hc).1
          have hlt₂ : idx < st₂.cells.length := by
            rw [rel.holds₂.length]; exact (List.getElem?_eq_some_iff.1 hc).1
          simp only [Exp.eval, Place.resolve, State.tick, Core.State.get, Core.State.cellAt,
            hlt₁, hlt₂, ↓reduceIte] at ev₁ ev₂
          have hlt₁' : st₁.cells.length - 1 - idx < st₁.cells.length := by omega
          have hlt₂' : st₂.cells.length - 1 - idx < st₂.cells.length := by omega
          simp only [hlt₁', hlt₂', ↓reduceIte,
            show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega,
            show st₂.cells.length - 1 - (st₂.cells.length - 1 - idx) = idx by omega] at ev₁ ev₂
          rw [hst] at ev₁
          cases hval : st₂.cells[idx]? <;> simp [hval] at ev₁ ev₂
          obtain ⟨w₁, hw₁', h₁⟩ := ev₁; obtain ⟨w₂, hw₂', h₂⟩ := ev₂
          rw [hw₁'] at hw₂'; cases hw₂'; cases h₁; cases h₂; rfl
        · simp [href] at hl
    | field _ _ | index _ _ | deref _ => simp [LabelCheck.refBound] at hl
  | borrow2 _ _ | bin _ _ _ | un _ _ | checked _ _ _ _ | len _ | mk _ | ctor _ _ | call _ _
  | letIn _ _ _ | assign _ _ | seq _ _ | ite _ _ _ | matchEnum _ _ | switch _ _ _ _
  | loop _ _ _ _ _ | brk | cont | ret _ =>
    simp [LabelCheck.refBound] at hl

private theorem letIn_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {ty : Ty} {bound body : Exp} {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihBound : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ bound)
    (ihBody : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body)
    (simBound : ExpSim .w64 bound) (simBody : ExpSim .w64 body)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.letIn ty bound body))
    (b₁ : Before run₁ low chk (.letIn ty bound body) st₁ fst₁)
    (b₂ : Before run₂ low chk (.letIn ty bound body) st₂ fst₂)
    (ev₁ : (Exp.letIn ty bound body).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.letIn ty bound body).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.letIn ty bound body) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.letIn ty bound body) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.letIn ty bound body) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.letIn ty bound body) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨_, inner, after⟩ := withinScope_ok (by simpa only [lowerExp_letIn] using b₁.lowered)
  obtain ⟨vhome, aHome, homeOk, ⟨hc, hd'⟩, aBound, destOk, boundCode, aBody, boundOk, bodyCode, aAfter,
    bodyOk, pureOk⟩ := by simpa only [M.bind_ok] using inner
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
  let nv : Var := ⟨ty, vhome, true⟩
  obtain ⟨tyBound, typedBound, _, someBound⟩ := typed_let b₁.typed
  obtain ⟨_, borrowed⟩ := b₁.borrowed
  obtain ⟨targets, borrowBound, _, borrowBody, -⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  have growsBound := lowerExp_grows _ _ _ _ _ _ boundOk
  have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have fitsAll₁ : aAfter.dataMax ≤ run₁.dataBytes := by simpa [after] using b₁.fits
  have fitsAll₂ : aAfter.dataMax ≤ run₂.dataBytes := by simpa [after] using b₂.fits
  have invT₁ := (ct.inv₁.tick).realloc (ct.inv₁.allocated.grow (Alloc.Grows.refl _))
  have invT₂ := (ct.inv₂.tick).realloc (ct.inv₂.allocated.grow (Alloc.Grows.refl _))
  obtain ⟨fstH₁, reachH₁, freshH₁, home₁⟩ := letHome invT₁ (nv := nv) (homeShape homeOk destOk)
    (Nat.le_trans (growsBound.trans growsBody).size fitsAll₁)
  obtain ⟨fstH₂, reachH₂, freshH₂, home₂⟩ := letHome invT₂ (nv := nv) (homeShape homeOk destOk)
    (Nat.le_trans (growsBound.trans growsBody).size fitsAll₂)
  obtain ⟨hpH, hdH, _⟩ := homeDest_pairReaches (ct.inv₁.scopeWidth ▸ destOk) ct.tick.dataAddrEq
    (ct.ctx₁ ▸ reachH₁) (ct.ctx₂ ▸ reachH₂)
  have gH₁ := (home₁.fresh aBound (Alloc.Grows.refl _) (Nat.le_trans (growsBound.trans growsBody).size fitsAll₁)).grows
  have ctH := CtInv.fresh ct.tick freshH₁ freshH₂ gH₁
  simp only [Exp.eval] at ev₁ ev₂
  cases evB₁ : bound.eval run₁.core st₁.tick with
  | none => simp [evB₁] at ev₁
  | some outB₁ =>
    cases evB₂ : bound.eval run₂.core st₂.tick with
    | none => simp [evB₂] at ev₂
    | some outB₂ =>
      simp only [evB₁, evB₂] at ev₁ ev₂
      let chkP : Checked := ⟨chk.ctx, tyBound, chk.loans,
        chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body⟩
      let lowP : Lowered := ⟨low.scope, hd', aBound, aBody, boundCode⟩
      have mkBP : ∀ {run : Run .w64} {st : Core.State} {fst fstH : Flat.State 64},
          Before run low chk (.letIn ty bound body) st fst →
          Inv run low.scope aBound st.tick fstH →
          (∀ t, chkP.ty = some t → DestOk run low.scope aBound fstH t hd') →
          Before run lowP chkP bound st.tick fstH := fun b invH dH =>
        { lowered := boundOk, fits := Nat.le_trans growsBody.size (by simpa [after] using b.fits),
          typed := typedBound, workFits := Nat.le_trans growsBody.work (by simpa [after] using b.workFits),
          borrowed := ⟨targets, borrowBound⟩,
          agrees := b.agrees,
          callees := b.callees.mono ⟨fun _ h => by simp [Lower.callSites, h],
            fun _ h => by simp [Lower.externSites, h], fun _ h => by simp [syscallSites, h]⟩,
          inv := invH, dest := dH,
          sound := fun v m => b.sound v (by
            rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ m)) }
      have bP₁ := mkBP b₁ ctH.inv₁ (fun t ht => by obtain rfl := (someBound t ht).1; exact home₁.dest)
      have bP₂ := mkBP b₂ ctH.inv₂ (fun t ht => by obtain rfl := (someBound t ht).1; exact home₂.dest)
      have invA₁ := (freshH₁.inv invT₁).realloc (ct.inv₁.allocated.grow gH₁)
      have invA₂ := (freshH₂.inv invT₂).realloc (ct.inv₂.allocated.grow gH₁)
      have bA₁ := mkBP b₁ (invA₁.withCost (by rw [freshH₁.cost]; simpa [State.tick] using charge_le ct.inv₁.cost (Nat.le_refl _)) :
          Inv run₁ low.scope aBound st₁.tick { fstH₁ with cost := fstH₁.cost + run₁.work })
        (fun t ht => by obtain rfl := (someBound t ht).1; exact ⟨home₁.dest.below, home₁.dest.fits, home₁.dest.fresh, home₁.dest.noWrap⟩)
      have bA₂ := mkBP b₂ (invA₂.withCost (by rw [freshH₂.cost]; simpa [State.tick] using charge_le ct.inv₂.cost (Nat.le_refl _)) :
          Inv run₂ low.scope aBound st₂.tick { fstH₂ with cost := fstH₂.cost + run₂.work })
        (fun t ht => by obtain rfl := (someBound t ht).1; exact ⟨home₂.dest.below, home₂.dest.fits, home₂.dest.fresh, home₂.dest.noWrap⟩)
      obtain ⟨fB₁, finA₁⟩ := simBound run₁ lowP chkP st₁.tick { fstH₁ with cost := fstH₁.cost + run₁.work } outB₁ bA₁ evB₁
      obtain ⟨fB₂, finA₂⟩ := simBound run₂ lowP chkP st₂.tick { fstH₂ with cost := fstH₂.cost + run₂.work } outB₂ bA₂ evB₂
      have finB₁ : Finish run₁ low.scope aBound chkP.ty hd' fstH₁ outB₁ (Flat.exec run₁.flat fB₁ boundCode fstH₁) := by
        rw [exec_addCost] at finA₁; exact finA₁.uncharge.restart rfl rfl
      have finB₂ : Finish run₂ low.scope aBound chkP.ty hd' fstH₂ outB₂ (Flat.exec run₂.flat fB₂ boundCode fstH₂) := by
        rw [exec_addCost] at finA₂; exact finA₂.uncharge.restart rfl rfl
      have htB₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core bound st₁.tick, TypeSound.Typed run₁.core x :=
        fun x hx => htyp₁ x (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have htB₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core bound st₂.tick, TypeSound.Typed run₂.core x :=
        fun x hx => htyp₂ x (by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have rctxB := rctx.mono (fun _ _ h => List.mem_append_left _ h)
      simp only [LabelCheck.ctCheck] at hchk
      split at hchk
      · rename_i hrb
        obtain ⟨⟨cell, direct⟩, hlab, hbodyChk⟩ := ex_bind_ok hchk
        have hrb' : LabelCheck.refBound cells bound = some (.ok (cell, direct)) := by rw [hrb, hlab]
        obtain ⟨v₁, hv₁, top₁⟩ := LabelSound.refBound_run hrb' ct.rel.holds₁.tick evB₁
        obtain ⟨v₂, hv₂, top₂⟩ := LabelSound.refBound_run hrb' ct.rel.holds₂.tick evB₂
        cases hv₁; cases hv₂
        simp only [Outcome.value] at ev₁ ev₂ evB₁ evB₂
        cases evBody₁ : body.eval run₁.core (st₁.tick.tick.push v₁) with
        | none => simp [evBody₁] at ev₁
        | some outBody₁ =>
          cases evBody₂ : body.eval run₂.core (st₂.tick.tick.push v₂) with
          | none => simp [evBody₂] at ev₂
          | some outBody₂ =>
            simp only [evBody₁, evBody₂, Option.map_some, Option.some.injEq] at ev₁ ev₂
            subst ev₁; subst ev₂
            have finB₁' := finB₁; have finB₂' := finB₂
            cases hfl₁ : Flat.exec run₁.flat fB₁ boundCode fstH₁ <;> rw [hfl₁] at finB₁' <;> simp [Finish, Outcome.value] at finB₁'
            cases hfl₂ : Flat.exec run₂.flat fB₂ boundCode fstH₂ <;> rw [hfl₂] at finB₂' <;> simp [Finish, Outcome.value] at finB₂'
            rename_i fstB₁ fstB₂
            have hpB := refBound_pairReaches ctH bP₁ bP₂ hrb' hlowOk evB₁ evB₂ (hdH chkP.ty) finB₁ finB₂ hfl₁ hfl₂
            have hveq := refBound_val_eq ct.inv₁.runOk.coreWidth ct.inv₂.runOk.coreWidth ct.rel ct.refAgree hrb' hlowOk evB₁ evB₂
            have relPush : LabelSound.Rel lctx₁.labels (cell :: cells) (st₁.tick.tick.push v₁) (st₂.tick.tick.push v₂) :=
              ct.rel.tick.tick.push top₁ top₂ (fun _ _ => hveq)
                (fun _ => by subst hveq; exact LabelSound.ValAgree.refl _ _)
                (fun _ _ _ _ _ _ h1 h2 => by subst hveq; rw [h1] at h2; cases h2; rfl)
            have refPush : RefAgree (cell :: cells) (st₁.tick.tick.push v₁) (st₂.tick.tick.push v₂) := by
              intro idx c' hc' hr'; cases idx with
              | zero => simp at hc'; subst hc'; simp [Core.State.push, hveq]
              | succ idx => exact ct.refAgree idx c' (by simpa using hc') hr'
            have cost₁ : fstB₁.cost + run₁.work ≤ (run₁.work + 1) * st₁.tick.tick.steps := by
              rw [exec_addCost, hfl₁, Flat.Outcome.addCost] at finA₁
              exact finA₁.2.2.1.cost
            have cost₂ : fstB₂.cost + run₂.work ≤ (run₂.work + 1) * st₂.tick.tick.steps := by
              rw [exec_addCost, hfl₂, Flat.Outcome.addCost] at finA₂
              exact finA₂.2.2.1.cost
            obtain ⟨k₁, ⟨t₁, ht₁, unit₁⟩, invB₁, holdsB₁⟩ := finB₁'
            obtain ⟨k₂, ⟨t₂, ht₂, unit₂⟩, invB₂, holdsB₂⟩ := finB₂'
            have keepsB₁ : Keeps run₁ low.scope low.before none .none fst₁ fstB₁ :=
              (Keeps.tick.then (freshH₁.mono (Alloc.Grows.refl _).slots).keeps).then
                ((k₁.restart rfl rfl).fromFresh gH₁ (fun n h => home₁.slotsAbove n h)
                  (fun t cell ht hc s hs pos => by
                    obtain rfl := (someBound t ht).1
                    exact home₁.bytesAbove cell hc s hs pos))
            have keepsB₂ : Keeps run₂ low.scope low.before none .none fst₂ fstB₂ :=
              (Keeps.tick.then (freshH₂.mono (Alloc.Grows.refl _).slots).keeps).then
                ((k₂.restart rfl rfl).fromFresh gH₁ (fun n h => home₂.slotsAbove n h)
                  (fun t cell ht hc s hs pos => by
                    obtain rfl := (someBound t ht).1
                    exact home₂.bytesAbove cell hc s hs pos))
            have hchkBody : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (cell :: cells) false body = .ok ctOut := by
              cases hr : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (cell :: cells) false body with
              | ok o' =>
                rw [hr] at hbodyChk
                cases direct <;> simp [LabelCheck.unbind] at hbodyChk <;> subst hbodyChk <;> rfl
              | error e =>
                cases e with
                | refuse _ => cases direct <;> simp [LabelCheck.unbind, hr] at hbodyChk
                | raise idx sel need =>
                  cases idx <;> cases direct <;>
                    simp [LabelCheck.unbind, LabelCheck.refuse, hr] at hbodyChk
            have hlowBody : ctLowerOk ⟨lctx₁.labels, retTree⟩ (cell :: cells) false body = true := by
              cases bound with
              | borrow _ p =>
                simp only [ctLowerOk, hrb'] at hlowOk
                cases hpl : LabelCheck.placeLabel cells p <;> simp [hpl] at hlowOk
                exact hlowOk.2
              | slice _ p _ _ =>
                simp only [ctLowerOk, hrb'] at hlowOk
                cases hpl : LabelCheck.placeLabel cells p <;> simp [hpl] at hlowOk
                exact hlowOk.2
              | _ =>
                simp only [ctLowerOk, hrb'] at hlowOk; exact hlowOk
            exact letIn_normal_pairEnds ihBody simBody ct rctx b₁ b₂ codeEq.symm homeOk destOk boundOk bodyOk after
              (someBound _ ht₁).2 borrowBody hchkBody hlowBody hd evB₁ evB₂ evBody₁ evBody₂
              (fun x hx => htyp₁ x (by rw [Borrow.NoAlias.visits.eq_def]; simp [evB₁, hx]))
              (fun x hx => htyp₂ x (by rw [Borrow.NoAlias.visits.eq_def]; simp [evB₂, hx]))
              home₁ home₂ hpH hpB keepsB₁ keepsB₂ invB₁ invB₂ cost₁ cost₂
              (fun h => unit₁ ((someBound _ ht₁).1.trans h))
              (fun h => unit₂ ((someBound _ ht₂).1.trans h))
              ((k₁.restart rfl rfl).reads home₁.dest) ((k₂.restart rfl rfl).reads home₂.dest)
              (fun c hc => holdsB₁ _ c ht₁ ((someBound _ ht₁).1 ▸ hc)) (fun c hc => holdsB₂ _ c ht₂ ((someBound _ ht₂).1 ▸ hc))
              relPush refPush fin₁ fin₂
      · rename_i hrb
        obtain ⟨ob, hb, hbodyChk⟩ := ex_bind_ok hchk
        have hbe := CtSound.ctCheck_exit_false ⟨lctx₁.labels, retTree⟩ cells bound ob hb
        simp only [hbe, Bool.false_or] at hbodyChk
        have ⟨hlowBound, hlowRest⟩ : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false bound = true ∧
            ctLowerOk ⟨lctx₁.labels, retTree⟩ (⟨retryLetTree (fun t => LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨t, false⟩ :: cells) false body)
              (LabelCheck.tyLeafCount ty + 1) ob.tree, false⟩ :: cells) false body = true := by
          simpa only [ctLowerOk, hrb, hb, hbe, Bool.false_or, Bool.and_eq_true] using hlowOk
        have hpA := ihBound ctH rctxB bP₁ bP₂ evB₁ evB₂ htB₁ htB₂ hb hlowBound (hdH chkP.ty) finB₁ finB₂
        have lkB := rctx.lock hb ct.rel.tick htB₁ htB₂ (fun _ _ h => List.mem_append_left _ h) evB₁ evB₂
        have hsig := lkB.agree
        cases hs₁ : outB₁.signal with
        | brk | cont | ret _ =>
          have hs₂ : ∀ v, outB₂.signal ≠ .normal v := by
            cases hs₂' : outB₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
          have hpStop := PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
            (PairEnds.seq_normal hpH (PairEnds.seq_stop (b := bodyCode) hpA
              (Finish.stop_or finB₁ (fun _ h => by rw [hs₁] at h; cases h))
              (Finish.stop_or finB₂ hs₂)))
          exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm (codeEq ▸ hpStop)
            (Finish.ne_outOfFuel finB₁) (Finish.ne_outOfFuel finB₂) fin₁ fin₂
        | normal v₁ =>
          have ⟨v₂, hs₂⟩ : ∃ v₂, outB₂.signal = .normal v₂ := by
            cases hs₂' : outB₂.signal <;> simp_all [LabelSound.Agree, LabelCheck.Out.at]
            all_goals (exfalso; rw [hbe] at hsig; simp at hsig)
          cases outB₁ with | mk sigB₁ stB₁ =>
          cases outB₂ with | mk sigB₂ stB₂ =>
          simp only at hs₁ hs₂; subst hs₁ hs₂
          cases evBody₁ : body.eval run₁.core (stB₁.push v₁) with
          | none => simp [evBody₁] at ev₁
          | some outBody₁ =>
            cases evBody₂ : body.eval run₂.core (stB₂.push v₂) with
            | none => simp [evBody₂] at ev₂
            | some outBody₂ =>
              simp only [evBody₁, evBody₂, Option.map_some, Option.some.injEq] at ev₁ ev₂
              subst ev₁; subst ev₂
              cases hfl₁ : Flat.exec run₁.flat fB₁ boundCode fstH₁ <;> rw [hfl₁] at finB₁ <;> simp [Finish] at finB₁
              cases hfl₂ : Flat.exec run₂.flat fB₂ boundCode fstH₂ <;> rw [hfl₂] at finB₂ <;> simp [Finish] at finB₂
              rename_i fstB₁ fstB₂
              have hbc := CtSound.ctCheck_implies_check ⟨lctx₁.labels, retTree⟩ cells false bound ob hb
              have free₁ := (LabelSound.run rctx.envOk hbc ct.rel.holds₁.tick (rctx.env₁ ▸ evB₁)).free
              have free₂ := (LabelSound.run (o := o₂) rctx.envOk hbc ct.rel.holds₂.tick (rctx.env₂ ▸ evB₂)).free
              simp only [Signal.free] at free₁ free₂
              obtain ⟨oBody, hoBody, _⟩ := ex_bind_ok hbodyChk
              obtain ⟨t', mono, hchkBody, ht'⟩ := retryBody_ctCheck_mono _ _ _ hoBody
              have hag := lkB.agree hbe
              have relPush : LabelSound.Rel lctx₁.labels (⟨t', false⟩ :: cells) (stB₁.push v₁) (stB₂.push v₂) :=
                lkB.rel.push ⟨fun _ => free₁, nofun⟩ ⟨fun _ => free₂, nofun⟩
                  (fun h => by cases h) (fun _ => mono _ _ hag)
                  (fun _ _ _ _ _ _ h1 _ => by subst h1; simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at free₁)
              have cost₁ : fstB₁.cost + run₁.work ≤ (run₁.work + 1) * stB₁.steps := by
                rw [exec_addCost, hfl₁, Flat.Outcome.addCost] at finA₁
                exact finA₁.2.2.1.cost
              have cost₂ : fstB₂.cost + run₂.work ≤ (run₂.work + 1) * stB₂.steps := by
                rw [exec_addCost, hfl₂, Flat.Outcome.addCost] at finA₂
                exact finA₂.2.2.1.cost
              obtain ⟨k₁, ⟨t₁, ht₁, unit₁⟩, invB₁, holdsB₁⟩ := finB₁
              obtain ⟨k₂, ⟨t₂, ht₂, unit₂⟩, invB₂, holdsB₂⟩ := finB₂
              have keepsB₁ : Keeps run₁ low.scope low.before none .none fst₁ fstB₁ :=
                (Keeps.tick.then (freshH₁.mono (Alloc.Grows.refl _).slots).keeps).then
                  ((k₁.restart rfl rfl).fromFresh gH₁ (fun n h => home₁.slotsAbove n h)
                    (fun t cell ht hc s hs pos => by
                      obtain rfl := (someBound t ht).1
                      exact home₁.bytesAbove cell hc s hs pos))
              have keepsB₂ : Keeps run₂ low.scope low.before none .none fst₂ fstB₂ :=
                (Keeps.tick.then (freshH₂.mono (Alloc.Grows.refl _).slots).keeps).then
                  ((k₂.restart rfl rfl).fromFresh gH₁ (fun n h => home₂.slotsAbove n h)
                    (fun t cell ht hc s hs pos => by
                      obtain rfl := (someBound t ht).1
                      exact home₂.bytesAbove cell hc s hs pos))
              exact letIn_normal_pairEnds ihBody simBody ct rctx b₁ b₂ codeEq.symm homeOk destOk boundOk bodyOk after
                (someBound _ ht₁).2 borrowBody hchkBody (ht' ▸ hlowRest) hd evB₁ evB₂ evBody₁ evBody₂
                (fun x hx => htyp₁ x (by rw [Borrow.NoAlias.visits.eq_def]; simp [evB₁, hx]))
                (fun x hx => htyp₂ x (by rw [Borrow.NoAlias.visits.eq_def]; simp [evB₂, hx]))
                home₁ home₂ hpH (hfl₁ ▸ hfl₂ ▸ hpA).to_pairReaches keepsB₁ keepsB₂ invB₁ invB₂ cost₁ cost₂
                (fun h => unit₁ ((someBound _ ht₁).1.trans h))
                (fun h => unit₂ ((someBound _ ht₂).1.trans h))
                ((k₁.restart rfl rfl).reads home₁.dest) ((k₂.restart rfl rfl).reads home₂.dest)
                (fun c hc => holdsB₁ _ c ht₁ ((someBound _ ht₁).1 ▸ hc)) (fun c hc => holdsB₂ _ c ht₂ ((someBound _ ht₂).1 ▸ hc))
                relPush (by
                  intro idx c' hc' hr'; cases idx with
                  | zero => simp at hc'; subst hc'; cases hr'
                  | succ idx =>
                    have href := (ctCheck_ref_same rctx.envOk bound hb (RefClosed.of_holds ct.rel.holds₁.tick)
                      (r := ⟨.normal v₁, stB₁⟩) (by rw [← rctx.env₁]; exact evB₁)).2.2
                    have href₂ := (ctCheck_ref_same (o := o₂) rctx.envOk bound hb (RefClosed.of_holds ct.rel.holds₂.tick)
                      (r := ⟨.normal v₂, stB₂⟩) (by rw [← rctx.env₂]; exact evB₂)).2.2
                    simp only [List.getElem?_cons_succ] at hc'
                    simp only [Core.State.push, List.getElem?_cons_succ]
                    rw [href idx c' hc' hr', href₂ idx c' hc' hr']
                    exact ct.refAgree idx c' hc' hr') fin₁ fin₂

private theorem testEq_pairReaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {op : Flat.Operand} {k : Nat}
    {m : Alloc} {fst₁ fst₂ : Flat.State 64}
    (hop : op.eval fst₁.frame = op.eval fst₂.frame) :
    let fst₁' := { fst₁ with frame := fst₁.frame.set m.nextSlot (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 k)) }
    let fst₂' := { fst₂ with frame := fst₂.frame.set m.nextSlot (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 k)) }
    PairReaches lctx₁ lctx₂ (.bin m.nextSlot .eq op (.imm k)) fst₁ fst₂ fst₁' fst₂' ∧
      OnlyFresh m fst₁ fst₁' ∧ OnlyFresh m fst₂ fst₂' ∧
      fst₁'.frame.slots m.nextSlot = fst₂'.frame.slots m.nextSlot := by
  refine ⟨.of_leakFree rfl (Reaches.bin fst₁ m.nextSlot .eq op (.imm k))
    (Reaches.bin fst₂ m.nextSlot .eq op (.imm k)),
    OnlyFresh.set (Nat.le_refl _) _, OnlyFresh.set (Nat.le_refl _) _, ?_⟩
  simp [Frame.set_slots, hop]

private theorem arms_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Scope}
    {payloads : TyList} {op : Flat.Operand} {payload : Src} {dest : Dest}
    {tag : Nat} (htag : tag < 2 ^ 64) :
    ∀ {arms : ExpList} {k : Nat} {m m' : Alloc} {code : Flat.Stmt} {fst₁ fst₂ : Flat.State 64},
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') →
      op.eval fst₁.frame = BitVec.ofNat 64 tag →
      op.eval fst₂.frame = BitVec.ofNat 64 tag →
      (∀ j, j ∈ operandSlots op → j < m.nextSlot) →
      k ≤ tag → (armAt arms (tag - k)).isSome = true →
      (∀ {arm m₀ m₀' armCode},
        armAt arms (tag - k) = some arm →
        lowerArms scope payloads (.cons arm .nil) tag op payload dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ → Alloc.Grows m₀' m' →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          ∃ out₁ out₂, PairEnds lctx₁ lctx₂ armCode fst₁' fst₂' out₁ out₂) →
      ∃ out₁ out₂, PairEnds lctx₁ lctx₂ code fst₁ fst₂ out₁ out₂
  | .nil, _, _, _, _, _, _, hlow, _, _, _, _, _, _ => by simp [lowerArms] at hlow
  | .cons arm rest, k, m, m', code, fst₁, fst₂, hlow, hop₁, hop₂, hbel, hle, hsome, hArm => by
    have whole := hlow
    cases hk : payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at hlow
    | some pty =>
      simp only [lowerArms, hk, M.bind_ok, M.pure_ok] at hlow
      obtain ⟨_, _, ⟨rfl, rfl⟩, armCode, a₁, armLow, rest'⟩ := hlow
      cases rest with
      | nil =>
        obtain rfl : tag = k := by
          cases h : tag - k <;> simp only [h, armAt, Option.isSome_none, Bool.false_eq_true] at hsome
          omega
        exact hArm (by simp [armAt]) whole (Alloc.Grows.refl _) (Alloc.Grows.refl _)
          fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
      | cons arm' rest'' =>
        simp only [testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at rest'
        obtain ⟨⟨tc, test⟩, a₂, ⟨t, a₃, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, others, a₄, othersOk, rfl, rfl⟩ := rest'
        have single : lowerArms scope payloads (.cons arm .nil) k op payload dest m = .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow
        have gArm := lowerArms_grows _ _ _ _ _ _ _ _ _ _ single
        have gOthers := lowerArms_grows _ _ _ _ _ _ _ _ _ _ othersOk
        have g₁ : Alloc.Grows m { a₁ with nextSlot := a₁.nextSlot + 1 } :=
          gArm.trans (Alloc.Grows.bump a₁ 1)
        obtain ⟨hpT, f₁, f₂, _⟩ := testEq_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) (m := a₁) (k := k)
          (hop₁.trans hop₂.symm)
        have hop₁' : op.eval (fst₁.frame.set a₁.nextSlot
            (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 k))) = BitVec.ofNat 64 tag := by
          cases op with
          | imm _ => exact hop₁
          | slot j =>
            have hj : j ≠ a₁.nextSlot := by
              have := hbel j (by simp [operandSlots]); have := gArm.slots; omega
            simp only [Flat.Operand.eval, Frame.set_slots, hj, ↓reduceIte]
            exact hop₁
        have hop₂' : op.eval (fst₂.frame.set a₁.nextSlot
            (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 k))) = BitVec.ofNat 64 tag := by
          cases op with
          | imm _ => exact hop₂
          | slot j =>
            have hj : j ≠ a₁.nextSlot := by
              have := hbel j (by simp [operandSlots]); have := gArm.slots; omega
            simp only [Flat.Operand.eval, Frame.set_slots, hj, ↓reduceIte]
            exact hop₂
        by_cases hsame : tag = k
        · subst hsame
          have hnz₁ : (Flat.Operand.slot a₁.nextSlot).eval (fst₁.frame.set a₁.nextSlot
              (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 tag))) ≠ 0 := by
            rw [Flat.Operand.eval, Frame.set_slots]
            simp only [↓reduceIte, Flat.BinOp.eval, hop₁, beq_self_eq_true]
            decide
          have hnz₂ : (Flat.Operand.slot a₁.nextSlot).eval (fst₂.frame.set a₁.nextSlot
              (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 tag))) ≠ 0 := by
            rw [Flat.Operand.eval, Frame.set_slots]
            simp only [↓reduceIte, Flat.BinOp.eval, hop₂, beq_self_eq_true]
            decide
          obtain ⟨out₁, out₂, hA⟩ := hArm (by simp [armAt]) single (Alloc.Grows.refl _)
            ((Alloc.Grows.bump a₁ 1).trans gOthers) _ _ (f₁.mono gArm.slots) (f₂.mono gArm.slots)
          exact ⟨out₁, out₂, PairEnds.seq_normal hpT (PairEnds.ite_true hnz₁ hnz₂ hA)⟩
        · have hne_bv : BitVec.ofNat 64 tag ≠ BitVec.ofNat 64 k := by
            intro heq; have := congrArg BitVec.toNat heq
            simp [Nat.mod_eq_of_lt htag, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at this
            exact hsame this
          have hz₁ : (Flat.Operand.slot a₁.nextSlot).eval (fst₁.frame.set a₁.nextSlot
              (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 k))) = 0 := by
            rw [Flat.Operand.eval, Frame.set_slots]
            simp [Flat.BinOp.eval, hop₁, hne_bv]
          have hz₂ : (Flat.Operand.slot a₁.nextSlot).eval (fst₂.frame.set a₁.nextSlot
              (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 k))) = 0 := by
            rw [Flat.Operand.eval, Frame.set_slots]
            simp [Flat.BinOp.eval, hop₂, hne_bv]
          obtain ⟨out₁, out₂, hR⟩ := arms_pairEnds htag othersOk (by simpa using hop₁') (by simpa using hop₂')
            (fun j hj => Nat.lt_of_lt_of_le (hbel j hj) g₁.slots) (by omega)
            (by rw [show tag - k = tag - (k + 1) + 1 by omega] at hsome; simpa [armAt] using hsome)
            (fun {arm₀ m₀ m₀' code'} hat low g₀ g₁' fst₁' fst₂' fr₁ fr₂ =>
              hArm (by rw [show tag - k = tag - (k + 1) + 1 by omega]; simpa [armAt] using hat)
                low (g₁.trans g₀) g₁' fst₁' fst₂'
                ((f₁.mono gArm.slots).trans (fr₁.mono g₁.slots))
                ((f₂.mono gArm.slots).trans (fr₂.mono g₁.slots)))
          exact ⟨out₁, out₂, PairEnds.seq_normal hpT (PairEnds.ite_false hz₁ hz₂ hR)⟩

private theorem borrowArms_at' {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty}
      {r : List Borrow.Target},
      Borrow.borrowArms ctx loans live payloads arms = .ok r →
        armAt arms k = some arm → payloads.get? k = some pty →
        ∃ r', Borrow.borrowExp (ctx.push pty .payload) loans live arm = .ok r'
  | .cons _ _, .cons _ _, 0, _, _, _, h, at_, hk => by
    obtain ⟨ra, ha, -, -, -, -, -⟩ := by simpa only [Borrow.borrowArms, except_bind_ok] using h
    simp only [armAt, TyList.get?, Option.some.injEq] at at_ hk; subst at_ hk; exact ⟨ra, ha⟩
  | .cons _ _, .cons _ _, _ + 1, _, _, _, h, at_, hk => by
    obtain ⟨_, -, -, -, _, hr, -⟩ := by simpa only [Borrow.borrowArms, except_bind_ok] using h
    exact borrowArms_at' hr at_ hk
  | .nil, _, _, _, _, _, _, _, hk => by simp [TyList.get?] at hk
  | .cons _ _, .nil, _, _, _, _, _, at_, _ => by simp [armAt] at at_

private theorem inv_enumAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path} {home : PathHome}
    {payloads : TyList} {lin : Bool} {tag : Nat} {payload : Val}
    (hh : homeIn run scope path = some home) (hty : home.ty = .enum payloads lin)
    (get : st.get path = some (.enum tag payload)) :
    tag < 2 ^ width.bits ∧ width.bytes ≤ home.ty.size width ∧
      fst.mem.readBytes home.addr width.bytes = Memory.natBytes tag width.bytes ∧
        ∃ pty pb, payloads.get? tag = some pty ∧
          Ty.encodeIn width (homeIn run scope) pty payload = some pb ∧
            Layout.payloadOffset width (payloads.shapes width) + pb.length ≤ home.ty.size width ∧
              let at_ := home.addr + Layout.payloadOffset width (payloads.shapes width)
              fst.mem.readBytes at_ pb.length = pb ∧ fst.mem.readable at_ pb.length = true := by
  obtain ⟨fits, v, get', bytes, enc, read⟩ := inv.pathValue hh
  rw [get, Option.some.injEq] at get'; subst get'
  have len := Ty.encodeIn_length width _ _ _ _ enc; have readable := inv.homeReadable hh
  simp only [hty] at enc len fits readable; simp only [Ty.encodeIn] at enc
  split at enc; case isFalse => simp at enc
  next small =>
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
    obtain ⟨pty, hget, penc⟩ := Option.bind_eq_some_iff.1 ((encodeAtIn_eq _ _ _).symm.trans hpb)
    have off := Layout.roundUp_ge width.bytes _ (Layout.maxAlign_pos (payloads.shapes width))
    simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
      Layout.zeros_length] at len off read
    have tagRead := readBytes_part (pre := []) (part := Memory.natBytes tag width.bytes) (post :=
      Layout.zeros (Layout.payloadOffset width (payloads.shapes width) - width.bytes) ++ pb ++
        Layout.zeros ((Layout.enumShape width (payloads.shapes width)).size -
          Layout.payloadOffset width (payloads.shapes width) - pb.length))
      (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    have payRead := readBytes_part (pre := Memory.natBytes tag width.bytes ++
        Layout.zeros (Layout.payloadOffset width (payloads.shapes width) - width.bytes))
      (part := pb) (post := Layout.zeros ((Layout.enumShape width (payloads.shapes width)).size -
        Layout.payloadOffset width (payloads.shapes width) - pb.length))
      (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    simp only [List.length_append, Memory.natBytes_length, Layout.zeros_length, List.length_nil,
      Nat.add_zero] at tagRead payRead
    refine ⟨small, by rw [hty]; omega, by simpa using tagRead, pty, pb, hget, penc,
      by rw [hty]; simp only [Layout.payloadOffset]; omega, ?_, ?_⟩
    · simpa [Layout.payloadOffset, show width.bytes +
          (Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width)) - width.bytes) =
        Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width)) by omega] using payRead
    · simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
        readable_within readable (start := Layout.roundUp width.bytes (Layout.maxAlign (payloads.shapes width)))
          (len := pb.length) (by omega)

private theorem ctLowerOkArms_at {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell} {pc : Bool} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ctLowerOkArms scope cells pc arms = true →
      armAt arms k = some arm →
      ctLowerOk scope cells pc arm = true
  | .cons _ _, 0, _, h, hat => by
    simp only [ctLowerOkArms, Bool.and_eq_true] at h
    simp only [armAt, Option.some.injEq] at hat; subst hat; exact h.1
  | .cons _ _, k + 1, _, h, hat => by
    simp only [ctLowerOkArms, Bool.and_eq_true] at h
    exact ctLowerOkArms_at h.2 hat
  | .nil, _, _, _, hat => by simp [armAt] at hat

private theorem ctCheckArms_at' {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell} {pc : Bool}
    {o : LabelCheck.Out} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      LabelCheck.ctCheckArms scope cells pc arms = .ok o →
      armAt arms k = some arm →
      ∃ oa, LabelCheck.ctCheck scope cells pc arm = .ok oa
  | .cons _ _, 0, _, h, hat => by
    simp only [LabelCheck.ctCheckArms] at h
    obtain ⟨oa, ha, _⟩ := ex_bind_ok h
    cases hat; exact ⟨oa, ha⟩
  | .cons _ _, k + 1, _, h, hat => by
    simp only [LabelCheck.ctCheckArms] at h
    obtain ⟨_, _, h'⟩ := ex_bind_ok h
    obtain ⟨_, hr, _⟩ := ex_bind_ok h'
    exact ctCheckArms_at' hr hat
  | .nil, _, _, _, hat => by simp [armAt] at hat

private theorem matchEnum_arm_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {scrut : Core.Place} {arms : ExpList} {outArm₁ outArm₂ : Core.Outcome}
    {tag : Nat} {payload : Val} {pty : Ty} {payloads : TyList} {lin : Bool}
    {a o : Nat} {m₁ m₀ m₀' : Alloc} {arm : Exp} {armCode : Flat.Stmt}
    (ihArm : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm)
    (simArms : ArmsSim .w64 arms)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.matchEnum scrut arms))
    (b₁ : Before run₁ low chk (.matchEnum scrut arms) st₁ fst₁)
    (b₂ : Before run₂ low chk (.matchEnum scrut arms) st₂ fst₂)
    (hdDest : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    {path : Path} (hres₁ : scrut.resolve .w64 st₁ = some path) (hres₂ : scrut.resolve .w64 st₂ = some path)
    (hget₁ : st₁.get path = some (.enum tag payload)) (hget₂ : st₂.get path = some (.enum tag payload))
    (hat : armAt arms tag = some arm)
    (evA₁ : arm.eval run₁.core (st₁.tick.push payload) = some outArm₁)
    (evA₂ : arm.eval run₂.core (st₂.tick.push payload) = some outArm₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.matchEnum scrut arms) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.matchEnum scrut arms) st₂, TypeSound.Typed run₂.core x)
    (armsTyOk : Check.armsTy chk.ctx payloads arms = .ok chk.ty)
    {tgts : List Borrow.Target}
    (borrowedArms : Borrow.borrowArms chk.ctx chk.loans chk.liveAfter payloads arms = .ok tgts)
    (ho : LabelCheck.ctCheckArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms = .ok ctOut)
    (hlowArms : ctLowerOkArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms = true)
    {fst₁' fst₂' fstL₁ fstL₂ fstT₁ fstT₂ : Flat.State 64} {code : Flat.Stmt}
    (hpR : PairReaches lctx₁ lctx₂ code { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } fst₁' fst₂')
    (found₁ : LocAt run₁ low.scope fst₁' (Ty.enum payloads lin) path (.mem a o))
    (found₂ : LocAt run₂ low.scope fst₂' (Ty.enum payloads lin) path (.mem a o))
    (fresh₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fst₁')
    (fresh₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fst₂')
    (hmem_eq : fst₁'.frame.slots a = fst₂'.frame.slots a)
    {tagW : Flat.Width}
    (hpLoad : PairReaches lctx₁ lctx₂ (.load m₁.nextSlot tagW (.slot a) o) fst₁' fst₂' fstL₁ fstL₂)
    (hmemL₁ : fstL₁.mem = fst₁'.mem) (hmemL₂ : fstL₂.mem = fst₂'.mem)
    (freshL₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fstL₁)
    (freshL₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fstL₂)
    (hk : payloads.get? tag = some pty)
    (gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 })
    (g₀ : Alloc.Grows { m₁ with nextSlot := m₁.nextSlot + 1 } m₀)
    (g₁' : Alloc.Grows m₀' low.after)
    (frT₁ : OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₁ fstT₁)
    (frT₂ : OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₂ fstT₂)
    (hslots₁ : fstT₁.frame.slots a = fst₁'.frame.slots a)
    (hslots₂ : fstT₂.frame.slots a = fst₂'.frame.slots a)
    (lowA : lowerArms low.scope payloads (.cons arm .nil) tag (.slot m₁.nextSlot)
      (.mem a (o + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)))
      low.dest m₀ = .ok (armCode, m₀'))
    (free : Borrow.NoAlias.refFree payload = true)
    (pb₁ pb₂ : List UInt8)
    (penc₁ : Ty.encodeIn .w64 (homeIn run₁ low.scope) pty payload = some pb₁)
    (penc₂ : Ty.encodeIn .w64 (homeIn run₂ low.scope) pty payload = some pb₂)
    {eh₁ eh₂ : PathHome} (hh₁ : (homeIn run₁ low.scope) path = some eh₁)
    (hh₂ : (homeIn run₂ low.scope) path = some eh₂)
    (payIn₁ : Layout.payloadOffset .w64 (payloads.shapes .w64) + pb₁.length ≤ eh₁.ty.size .w64)
    (payIn₂ : Layout.payloadOffset .w64 (payloads.shapes .w64) + pb₂.length ≤ eh₂.ty.size .w64)
    (payRead₁ : fst₁'.mem.readBytes (eh₁.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb₁.length = pb₁)
    (payRead₂ : fst₂'.mem.readBytes (eh₂.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb₂.length = pb₂)
    (payReadable₁ : Memory.readable fst₁'.mem (eh₁.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb₁.length)
    (payReadable₂ : Memory.readable fst₂'.mem (eh₂.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb₂.length)
    (addrEq₁ : BitVec.toNat (fst₁'.frame.slots a) + o = eh₁.addr)
    (addrEq₂ : BitVec.toNat (fst₂'.frame.slots a) + o = eh₂.addr)
    (homeTy₁ : eh₁.ty = .enum payloads lin) (homeTy₂ : eh₂.ty = .enum payloads lin)
    (aBelow : a < m₀.nextSlot) :
    ∃ out₁ out₂, PairEnds lctx₁ lctx₂ armCode fstT₁ fstT₂ out₁ out₂ := by
  simp only [lowerArms_cons, hk, M.bind_ok, M.pure_ok] at lowA
  obtain ⟨_, _, ⟨rfl, rfl⟩, armCode', aW, withinOk, rfl, rfl⟩ := lowA
  obtain ⟨aIn, inner, rfl⟩ := withinScope_ok withinOk; simp only [M.bind_ok] at inner
  obtain ⟨vhome, a0, homeOk, ⟨hc, hd⟩, aHome, destOk, bind, aBind, bindOk, bodyCode, aBody, bodyOk, pureOk⟩ := inner
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
  let nv : Var := ⟨pty, vhome, false⟩; have gM₀ := gM.trans g₀
  have growsHome := (grows_homeFor _ _ _ _ _ _ homeOk).trans (grows_homeDest _ _ _ _ _ _ destOk)
  have growsBind := grows_copy _ _ _ _ _ _ _ bindOk
  have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have fitsAll₁ : aBody.dataMax ≤ run₁.dataBytes := Nat.le_trans g₁'.size b₁.fits
  have fitsAll₂ : aBody.dataMax ≤ run₂.dataBytes := Nat.le_trans g₁'.size b₂.fits
  have freshA₁ := freshL₁.trans (frT₁.mono gM.slots)
  have freshA₂ := freshL₂.trans (frT₂.mono gM.slots)
  have invA₁ := (freshA₁.inv b₁.inv.tick).realloc (b₁.inv.tick.allocated.grow gM₀)
  have invA₂ := (freshA₂.inv b₂.inv.tick).realloc (b₂.inv.tick.allocated.grow gM₀)
  obtain ⟨fstH₁, reachH₁, freshH₁, home₁⟩ :=
    letHome invA₁ (nv := nv) (homeShape homeOk destOk) (Nat.le_trans (growsBind.trans growsBody).size fitsAll₁)
  obtain ⟨fstH₂, reachH₂, freshH₂, home₂⟩ :=
    letHome invA₂ (nv := nv) (homeShape homeOk destOk) (Nat.le_trans (growsBind.trans growsBody).size fitsAll₂)
  have hdataT : fstT₁.frame.dataAddr = fstT₂.frame.dataAddr := by
    rw [freshA₁.dataAddr, freshA₂.dataAddr, ct.dataAddrEq]
  have destOk' : homeDest .w64 pty vhome a0 = .ok ((hc, hd), aHome) := by
    rw [← ct.inv₁.scopeWidth]; exact destOk
  have ⟨hpH, hdEq, hltH⟩ := homeDest_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) destOk' hdataT
    (ct.ctx₁ ▸ reachH₁) (ct.ctx₂ ▸ reachH₂)
  have readyH₁ : StoreReady run₁ low.scope aHome st₁.tick fstH₁ pty hd :=
    ⟨(freshH₁.inv invA₁).realloc (invA₁.allocated.grow growsHome), home₁.dest,
      Nat.le_trans (growsBind.trans growsBody).size fitsAll₁⟩
  have readyH₂ : StoreReady run₂ low.scope aHome st₂.tick fstH₂ pty hd :=
    ⟨(freshH₂.inv invA₂).realloc (invA₂.allocated.grow growsHome), home₂.dest,
      Nat.le_trans (growsBind.trans growsBody).size fitsAll₂⟩
  have srcAt₁ : (fstH₁.frame.slots a).toNat + (o + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)) =
      eh₁.addr + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width) := by
    rw [freshH₁.slots a aBelow, hslots₁, ← addrEq₁]; simp only [Nat.add_assoc]
    rfl
  have srcAt₂ : (fstH₂.frame.slots a).toNat + (o + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)) =
      eh₂.addr + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width) := by
    rw [freshH₂.slots a aBelow, hslots₂, ← addrEq₂]; simp only [Nat.add_assoc]
    rfl
  have hmemH₁ : fstH₁.mem = fst₁'.mem := by rw [freshH₁.mem, frT₁.mem, hmemL₁]
  have hmemH₂ : fstH₂.mem = fst₂'.mem := by rw [freshH₂.mem, frT₂.mem, hmemL₂]
  rw [ct.inv₁.scopeWidth] at bindOk srcAt₁ srcAt₂
  have hcopy₁ : CopyReady (width := .w64) (homeIn run₁ low.scope) aHome aHome fstH₁ pty payload
      (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hd :=
    { grows := Nat.le_refl _, fits := home₁.dest.fits,
      holds := ⟨pb₁, penc₁, fun _ => by
        have hfit₁ := ((fresh₁.inv b₁.inv.tick).pathValue hh₁).1
        have := payIn₁; have := srcAt₁; omega,
        by rw [srcAt₁, hmemH₁]; exact payReadable₁, by rw [srcAt₁, hmemH₁]; exact payRead₁⟩,
      srcBelow := fun n hn => by
        simp only [srcSlots, List.mem_singleton] at hn; subst hn
        exact Nat.lt_of_lt_of_le aBelow growsHome.slots,
      destBelow := home₁.dest.reads,
      room := fun b p h pos => by subst h; exact DestOk.room readyH₁ pos,
      pairApart := ⟨nofun, nofun, fun a₁ _ _ ha hhd heq => by
        cases ha; subst heq
        have h1 := home₁.slotsAbove a (by simp [destSlots, hhd]); omega⟩,
      memApart := fun t o'' b p hs hd' => by
        cases hs; subst hd'; rw [srcAt₁]
        have plen := Ty.encodeIn_length .w64 _ _ _ _ penc₁
        have hpi := payIn₁; rw [homeTy₁] at hpi
        rcases home₁.dest.freshApart hh₁ (y := eh₁.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
          ⟨by omega, by simp only [nv]; omega⟩ with h | h
        · exact .inl h
        · exact .inr (.inl h) }
  have hcopy₂ : CopyReady (width := .w64) (homeIn run₂ low.scope) aHome aHome fstH₂ pty payload
      (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hd :=
    { grows := Nat.le_refl _, fits := home₂.dest.fits,
      holds := ⟨pb₂, penc₂, fun _ => by
        have hfit₂ := ((fresh₂.inv b₂.inv.tick).pathValue hh₂).1
        have := payIn₂; have := srcAt₂; omega,
        by rw [srcAt₂, hmemH₂]; exact payReadable₂, by rw [srcAt₂, hmemH₂]; exact payRead₂⟩,
      srcBelow := fun n hn => by
        simp only [srcSlots, List.mem_singleton] at hn; subst hn
        exact Nat.lt_of_lt_of_le aBelow growsHome.slots,
      destBelow := home₂.dest.reads,
      room := fun b p h pos => by subst h; exact DestOk.room readyH₂ pos,
      pairApart := ⟨nofun, nofun, fun a₁ _ _ ha hhd heq => by
        cases ha; subst heq
        have h1 := home₂.slotsAbove a (by simp [destSlots, hhd]); omega⟩,
      memApart := fun t o'' b p hs hd' => by
        cases hs; subst hd'; rw [srcAt₂]
        have plen := Ty.encodeIn_length .w64 _ _ _ _ penc₂
        have hpi := payIn₂; rw [homeTy₂] at hpi
        rcases home₂.dest.freshApart hh₂ (y := eh₂.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
          ⟨by omega, by simp only [nv]; omega⟩ with h | h
        · exact .inl h
        · exact .inr (.inl h) }
  have aEqH : fstH₁.frame.slots a = fstH₂.frame.slots a := by
    rw [freshH₁.slots a aBelow, freshH₂.slots a aBelow, hslots₁, hslots₂, hmem_eq]
  obtain ⟨fstB₁', fstB₂', c₁, c₂, hle₁, hle₂, hpB, stored₁, stored₂⟩ :=
    copy_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) hcopy₁ hcopy₂ bindOk
      (fun _ _ h => by cases h; exact aEqH) (fun b p h => (hdEq (some pty) pty rfl b p h).1)
  let fstB₁ := { fstB₁' with cost := fstB₁'.cost + c₁ }
  let fstB₂ := { fstB₂' with cost := fstB₂'.cost + c₂ }
  have unitImp₁ : pty = .unit → payload = .unit := fun h => by
    subst h; cases payload <;> simp only [Ty.encodeIn, Option.some.injEq, reduceCtorEq] at penc₁; rfl
  obtain ⟨keepsS₁, -, invB₁, holdsB₁⟩ := stored_finish readyH₁ stored₁ unitImp₁
  obtain ⟨keepsS₂, -, invB₂, holdsB₂⟩ := stored_finish readyH₂ stored₂ unitImp₁
  have keepsB₁' : Keeps run₁ low.scope low.before none .none fst₁ fstB₁' :=
    (Keeps.tick.then (freshA₁.trans (freshH₁.mono gM₀.slots)).keeps).then
      (keepsS₁.fromFresh (gM₀.trans growsHome)
        (fun n hn => Nat.le_trans gM₀.slots (home₁.slotsAbove n hn))
        (fun t cell ht hc s hs pos => by
          cases ht; have := home₁.bytesAbove cell hc s hs pos; have := gM₀.top; omega))
  have keepsB₂' : Keeps run₂ low.scope low.before none .none fst₂ fstB₂' :=
    (Keeps.tick.then (freshA₂.trans (freshH₂.mono gM₀.slots)).keeps).then
      (keepsS₂.fromFresh (gM₀.trans growsHome)
        (fun n hn => Nat.le_trans gM₀.slots (home₂.slotsAbove n hn))
        (fun t cell ht hc s hs pos => by
          cases ht; have := home₂.bytesAbove cell hc s hs pos; have := gM₀.top; omega))
  have keepsB₁ : Keeps run₁ low.scope low.before none .none fst₁ fstB₁ :=
    ⟨keepsB₁'.slots, keepsB₁'.bytes⟩
  have keepsB₂ : Keeps run₂ low.scope low.before none .none fst₂ fstB₂ :=
    ⟨keepsB₂'.slots, keepsB₂'.bytes⟩
  have invPush₁ := (invB₁.realloc b₁.inv.tick.allocated).push
    (home₁.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll₁) |>.mono gM₀)
    (home₁.holds _ fstB₁ payload (keepsS₁.reads home₁.dest) unitImp₁ (holdsB₁ _ · rfl))
    ((Bool.and_eq_true _ _).mp (b₁.sound _ (by
      rw [Borrow.NoAlias.visits.eq_def]; simp only [b₁.inv.runOk.coreWidth, hres₁, hget₁]
      exact List.mem_cons_of_mem _ (by rw [(armAt_some hat).visit]; exact visits_self _ _ _))).1).1
  have invPush₂ := (invB₂.realloc b₂.inv.tick.allocated).push
    (home₂.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll₂) |>.mono gM₀)
    (home₂.holds _ fstB₂ payload (keepsS₂.reads home₂.dest) unitImp₁ (holdsB₂ _ · rfl))
    ((Bool.and_eq_true _ _).mp (b₂.sound _ (by
      rw [Borrow.NoAlias.visits.eq_def]; simp only [b₂.inv.runOk.coreWidth, hres₂, hget₂]
      exact List.mem_cons_of_mem _ (by rw [(armAt_some hat).visit]; exact visits_self _ _ _))).1).1
  have relPush : LabelSound.Rel lctx₁.labels (⟨.leaf false, false⟩ :: cells)
      (st₁.tick.push payload) (st₂.tick.push payload) :=
    ct.rel.tick.push ⟨fun _ => free, nofun⟩ ⟨fun _ => free, nofun⟩
      (fun h => by cases h) (fun _ => ValAgree.refl _ _)
      (fun _ _ _ _ _ _ h1 _ => by cases h1; simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at free)
  have refPush : RefAgree (⟨.leaf false, false⟩ :: cells) (st₁.tick.push payload) (st₂.tick.push payload) := by
    intro idx c' hc' hr'; cases idx with
    | zero => simp at hc'; subst hc'; cases hr'
    | succ idx => exact ct.refAgree idx c' hc' hr'
  have invBody₁ : Inv run₁ (low.scope.push nv) aBind (st₁.tick.push payload) fstB₁ :=
    invPush₁.withCost (by
      have hc₁ : c₁ ≤ run₁.work := by
        have hw₁ := g₁'.work; dsimp only at hw₁
        have := hle₁; have := growsBody.work; have := b₁.workFits; omega
      simpa [stored₁.cost, freshH₁.cost, freshA₁.cost, frT₁.cost, freshL₁.cost, fresh₁.cost, Core.State.push,
        Core.State.tick] using charge_le b₁.inv.cost hc₁)
  have invBody₂ : Inv run₂ (low.scope.push nv) aBind (st₂.tick.push payload) fstB₂ :=
    invPush₂.withCost (by
      have hc₂ : c₂ ≤ run₂.work := by
        have hw₂ := g₁'.work; dsimp only at hw₂
        have := hle₂; have := growsBody.work; have := b₂.workFits; omega
      simpa [stored₂.cost, freshH₂.cost, freshA₂.cost, frT₂.cost, freshL₂.cost, fresh₂.cost, Core.State.push,
        Core.State.tick] using charge_le b₂.inv.cost hc₂)
  have ctBody : CtInv run₁ run₂ lctx₁ lctx₂ (⟨.leaf false, false⟩ :: cells) (low.scope.push nv) aBind
      (st₁.tick.push payload) (st₂.tick.push payload) fstB₁ fstB₂ :=
    { inv₁ := invBody₁, inv₂ := invBody₂,
      rel := relPush, refAgree := refPush, hsl := ct.hsl, ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂,
      dataAddrEq := by rw [invBody₁.dataAddr, invBody₂.dataAddr, ← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq],
      hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }
  obtain ⟨tk, typedArm, same⟩ := armsTy_at armsTyOk hat hk
  obtain ⟨_, borrowArm⟩ := borrowArms_at' borrowedArms hat hk
  let at_ := armAt_some hat
  let chkB : Checked := ⟨chk.ctx.push pty .payload, tk, chk.loans, chk.liveAfter⟩
  let lowB : Lowered := ⟨low.scope.push nv, low.dest, aBind, aBody, bodyCode⟩
  have bBody₁ : Before run₁ lowB chkB arm (st₁.tick.push payload) fstB₁ :=
    { lowered := bodyOk, fits := Nat.le_trans g₁'.size b₁.fits, workFits := Nat.le_trans g₁'.work b₁.workFits,
      typed := typedArm, borrowed := ⟨_, borrowArm⟩, agrees := b₁.agrees.push pty vhome rfl,
      callees := b₁.callees.mono ⟨fun x m => by simpa [Lower.callSites] using at_.calls x m,
        fun x m => by simpa [Lower.externSites] using at_.externs x m,
        fun x m => by simpa [syscallSites] using at_.syscalls x m⟩,
      inv := ctBody.inv₁,
      sound := fun visit mem => b₁.sound visit (by
        rw [Borrow.NoAlias.visits.eq_def]; simp only [b₁.inv.runOk.coreWidth, hres₁, hget₁]
        exact List.mem_cons_of_mem _ (by rw [at_.visit]; exact mem)),
      dest := fun t ht =>
        (((b₁.dest t (same t ht)).push (home₁.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll₁) |>.mono gM₀)).keep
          keepsB₁.push (gM₀.trans (growsHome.trans growsBind))).1 }
  have bBody₂ : Before run₂ lowB chkB arm (st₂.tick.push payload) fstB₂ :=
    { lowered := bodyOk, fits := Nat.le_trans g₁'.size b₂.fits, workFits := Nat.le_trans g₁'.work b₂.workFits,
      typed := typedArm, borrowed := ⟨_, borrowArm⟩, agrees := b₂.agrees.push pty vhome rfl,
      callees := b₂.callees.mono ⟨fun x m => by simpa [Lower.callSites] using at_.calls x m,
        fun x m => by simpa [Lower.externSites] using at_.externs x m,
        fun x m => by simpa [syscallSites] using at_.syscalls x m⟩,
      inv := ctBody.inv₂,
      sound := fun visit mem => b₂.sound visit (by
        rw [Borrow.NoAlias.visits.eq_def]; simp only [b₂.inv.runOk.coreWidth, hres₂, hget₂]
        exact List.mem_cons_of_mem _ (by rw [at_.visit]; exact mem)),
      dest := fun t ht =>
        (((b₂.dest t (same t ht)).push (home₂.fresh aBind growsBind (Nat.le_trans growsBody.size fitsAll₂) |>.mono gM₀)).keep
          keepsB₂.push (gM₀.trans (growsHome.trans growsBind))).1 }
  obtain ⟨fBody₁, finBody₁⟩ := (at_.sim .w64 simArms) run₁ lowB chkB _ fstB₁ outArm₁ bBody₁ evA₁
  obtain ⟨fBody₂, finBody₂⟩ := (at_.sim .w64 simArms) run₂ lowB chkB _ fstB₂ outArm₂ bBody₂ evA₂
  have hdBody : DestAgreeFor tk aBind low.dest fstB₁ fstB₂ :=
    DestAgreeFor.of_keeps_none (fun t ht => hdDest t (same t ht))
      (gM₀.trans (growsHome.trans growsBind)) ct.cellsOf_eq (fun t ht => b₁.dest t (same t ht)) keepsB₁ keepsB₂
  obtain ⟨oArm, hoArm⟩ := ctCheckArms_at' ho hat
  have hpBody := ihArm ctBody (rctx.mono (fun x sg m => by simpa [Lower.callSites] using at_.calls (x, sg) m))
    bBody₁ bBody₂ evA₁ evA₂
    (fun x hx => htyp₁ x (by rw [Borrow.NoAlias.visits.eq_def]; simp only [b₁.inv.runOk.coreWidth, hres₁, hget₁]; exact List.mem_cons_of_mem _ (by rw [at_.visit]; exact hx)))
    (fun x hx => htyp₂ x (by rw [Borrow.NoAlias.visits.eq_def]; simp only [b₂.inv.runOk.coreWidth, hres₂, hget₂]; exact List.mem_cons_of_mem _ (by rw [at_.visit]; exact hx)))
    hoArm (ctLowerOkArms_at hlowArms hat) hdBody finBody₁ finBody₂
  dsimp only [seqs] at codeEq
  exact ⟨_, _, codeEq ▸ PairEnds.seq_normal hpH (PairEnds.seq_normal hpB hpBody)⟩

private theorem matchEnum_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {scrut : Core.Place} {arms : ExpList} {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihArms : ∀ k arm, armAt arms k = some arm → PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm)
    (simArms : ArmsSim .w64 arms)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.matchEnum scrut arms))
    (b₁ : Before run₁ low chk (.matchEnum scrut arms) st₁ fst₁)
    (b₂ : Before run₂ low chk (.matchEnum scrut arms) st₂ fst₂)
    (ev₁ : (Exp.matchEnum scrut arms).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.matchEnum scrut arms).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.matchEnum scrut arms) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.matchEnum scrut arms) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.matchEnum scrut arms) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.matchEnum scrut arms) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨r, m₁, rOk, rest⟩ := by simpa only [lowerExp_matchEnum, M.bind_ok] using b₁.lowered
  obtain ⟨t, typedP, armsTyOk⟩ := by simpa only [Check.typeOf, except_bind_ok] using b₁.typed
  obtain ⟨_, borrowed⟩ := b₁.borrowed
  obtain ⟨_, -, t', typedP', borrowedArms⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  rw [typedP', Except.ok.injEq] at typedP; subst typedP
  simp only [LabelCheck.ctCheck] at hchk
  obtain ⟨l, hl, hchk⟩ := ex_bind_ok hchk
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  · obtain ⟨_, ho, _⟩ := ex_bind_ok hchk
    have hl_sec : l.tree.isSecret = false := by simp_all
    have hl_idx : l.index = false := by simp_all
    simp only [Exp.eval, b₁.inv.runOk.coreWidth, b₂.inv.runOk.coreWidth] at ev₁ ev₂
    have hres_eq := ct.rel.resolve_eq (width := .w64) hl (LabelTree.not_allSecret_of_not_isSecret hl_sec) hl_idx
    cases hres₁ : scrut.resolve .w64 st₁ with
    | none => simp [hres₁] at ev₁
    | some path =>
      have hres₂ : scrut.resolve .w64 st₂ = some path := hres_eq ▸ hres₁
      have hget_eq := ct.rel.lies hl hl_sec hres₁
      cases hget₁ : st₁.get path with
      | none => simp [hres₁, hget₁] at ev₁
      | some v =>
        have hget₂ : st₂.get path = some v := hget_eq ▸ hget₁
        cases v <;> simp only [hres₁, hres₂, hget₁, hget₂, reduceCtorEq, Option.map_eq_some_iff] at ev₁ ev₂
        rename_i tag payload
        obtain ⟨outArm₁, evalArms₁, rfl⟩ := ev₁
        obtain ⟨outArm₂, evalArms₂, rfl⟩ := ev₂
        obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁
        obtain ⟨arm', hat', evalA₂⟩ := evalArm_some evalArms₂
        rw [hat] at hat'; cases hat'
        obtain ⟨fst₁', fst₂', hpR, found₁, found₂, fresh₁, fresh₂, hmem_eq⟩ :=
          resolvePlace_pairReaches ct.tick hl hl_idx rOk b₁.agrees typedP'
            (by rw [place_resolve_tick]; exact hres₁) (by rw [place_resolve_tick]; exact hres₂)
        have g₁ := grows_resolvePlace _ _ _ _ _ rOk
        rcases r with ⟨code, loc, rty⟩
        simp only at rest found₁ found₂ armsTyOk borrowedArms
        cases rty with
        | enum payloads lin =>
          cases loc with
          | mem a o =>
            simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest armsTyOk borrowedArms
            obtain ⟨_, _, ⟨rfl, rfl⟩, tagW, _, tagOk, chain, _, chainOk, lowCode, rfl⟩ := rest
            obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk; rw [ct.inv₁.scopeWidth] at chainOk tagBytes
            have ⟨eh₁, hh₁, homeTy₁, addr₁, _, _⟩ := found₁
            have ⟨eh₂, hh₂, homeTy₂, addr₂, _, _⟩ := found₂
            obtain ⟨small, sizeGe, tagRead₁, pty, pb₁, hk, penc₁, payIn₁, payRead₁, payReadable₁⟩ :=
              inv_enumAt (fresh₁.inv b₁.inv.tick) hh₁ homeTy₁ hget₁
            obtain ⟨_, sizeGe₂, tagRead₂, pty₂, pb₂, hk₂, penc₂, payIn₂, payRead₂, payReadable₂⟩ :=
              inv_enumAt (fresh₂.inv b₂.inv.tick) hh₂ homeTy₂ hget₂
            rw [hk] at hk₂; cases hk₂
            obtain ⟨rfl, ⟨fst₁'', foundSim₁⟩, -⟩ :=
              b₁.placeFound rOk typedP' (by rw [b₁.inv.runOk.coreWidth]; exact hres₁)
            have aBelow₁ : a < m₁.nextSlot := (foundSim₁.below a (by simp [locSlots])).1
            have h8 : 0 < Width.w64.bytes := by decide
            have addrEq₁ := addr₁ (by rw [← homeTy₁]; omega)
            have addrEq₂ := addr₂ (by rw [← homeTy₂]; omega)
            have tagAt₁ : effectiveAddr ((Flat.Operand.slot a).eval fst₁'.frame) o = eh₁.addr := by
              have hfit₁ := ((fresh₁.inv b₁.inv.tick).pathValue hh₁).1
              have ha₁ : BitVec.toNat (fst₁'.frame.slots a) + o = eh₁.addr := addrEq₁
              rw [Flat.Operand.eval, effectiveAddr_of_fits h8
                (by rw [ha₁]; exact Nat.le_trans (Nat.add_le_add_left sizeGe _) hfit₁), ha₁]
            have tagAt₂ : effectiveAddr ((Flat.Operand.slot a).eval fst₂'.frame) o = eh₂.addr := by
              have hfit₂ := ((fresh₂.inv b₂.inv.tick).pathValue hh₂).1
              have ha₂ : BitVec.toNat (fst₂'.frame.slots a) + o = eh₂.addr := addrEq₂
              rw [Flat.Operand.eval, effectiveAddr_of_fits h8
                (by rw [ha₂]; exact Nat.le_trans (Nat.add_le_add_left sizeGe₂ _) hfit₂), ha₂]
            let fstL₁ : Flat.State 64 :=
              { fst₁' with frame := fst₁'.frame.set m₁.nextSlot (BitVec.ofNat 64 (fst₁'.mem.readNat eh₁.addr tagW.bytes)) }
            let fstL₂ : Flat.State 64 :=
              { fst₂' with frame := fst₂'.frame.set m₁.nextSlot (BitVec.ofNat 64 (fst₂'.mem.readNat eh₂.addr tagW.bytes)) }
            have hload_eq : Reaches run₁.flat (.load m₁.nextSlot tagW (.slot a) o) fst₁' fstL₁ :=
              Reaches.load tagAt₁ (by rw [tagBytes]; simpa using readable_within ((fresh₁.inv b₁.inv.tick).homeReadable hh₁) (start := 0) (len := Width.w64.bytes) (by omega))
            have hload_eq₂ : Reaches run₂.flat (.load m₁.nextSlot tagW (.slot a) o) fst₂' fstL₂ :=
              Reaches.load tagAt₂ (by rw [tagBytes]; simpa using readable_within ((fresh₂.inv b₂.inv.tick).homeReadable hh₂) (start := 0) (len := Width.w64.bytes) (by omega))
            have hpLoad : PairReaches lctx₁ lctx₂ (.load m₁.nextSlot tagW (.slot a) o) fst₁' fst₂' fstL₁ fstL₂ :=
              PairReaches.load_of_reaches (by simp [Flat.Operand.eval, hmem_eq a o rfl])
                (ct.ctx₁ ▸ hload_eq) (ct.ctx₂ ▸ hload_eq₂)
            have tagWord₁ : (Flat.Operand.slot m₁.nextSlot).eval fstL₁.frame = BitVec.ofNat 64 tag := by
              simp only [fstL₁, Flat.Operand.eval, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, tagBytes]
              rw [tagRead₁, Layout.bytesToNat_natBytes, Width.pow_bytes, Nat.mod_eq_of_lt small]
            have tagWord₂ : (Flat.Operand.slot m₁.nextSlot).eval fstL₂.frame = BitVec.ofNat 64 tag := by
              simp only [fstL₂, Flat.Operand.eval, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, tagBytes]
              rw [tagRead₂, Layout.bytesToNat_natBytes, Width.pow_bytes, Nat.mod_eq_of_lt small]
            have freshL₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fstL₁ :=
              fresh₁.trans (OnlyFresh.set g₁.slots _)
            have freshL₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fstL₂ :=
              fresh₂.trans (OnlyFresh.set g₁.slots _)
            have gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 } :=
              g₁.trans (Alloc.Grows.bump _ 1)
            have free : Borrow.NoAlias.refFree payload = true := by
              simpa [Borrow.NoAlias.pointsBelow] using ct.rel.holds₂.get_free (ct.rel.holds₂.resolve hl hres₂) hget₂
            obtain ⟨out₁', out₂', hChain⟩ : ∃ out₁' out₂', PairEnds lctx₁ lctx₂ chain fstL₁ fstL₂ out₁' out₂' := by
              refine arms_pairEnds small chainOk tagWord₁ tagWord₂
                (fun j hj => by simp [operandSlots] at hj; subst hj; exact Nat.lt_succ_self _) (Nat.zero_le _) (by simp [hat]) ?_
              intro arm₀ m₀ m₀' armCode hat₀ lowA g₀ g₁' fstT₁ fstT₂ frT₁ frT₂
              simp only [Nat.sub_zero, hat, Option.some.injEq] at hat₀; subst hat₀
              have hslots₁ : fstT₁.frame.slots a = fst₁'.frame.slots a := by
                rw [frT₁.slots a (Nat.lt_trans aBelow₁ (Nat.lt_succ_self _))]
                simp [fstL₁, Frame.set_slots, show a ≠ m₁.nextSlot by omega]
              have hslots₂ : fstT₂.frame.slots a = fst₂'.frame.slots a := by
                rw [frT₂.slots a (Nat.lt_trans aBelow₁ (Nat.lt_succ_self _))]
                simp [fstL₂, Frame.set_slots, show a ≠ m₁.nextSlot by omega]
              cases hoArms_eq : LabelCheck.ctCheckArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms with
              | error e =>
                cases e with
                | refuse _ => simp [hoArms_eq, LabelCheck.unbind] at ho
                | raise idx _ _ => cases idx <;> simp [hoArms_eq, LabelCheck.unbind, LabelCheck.refuse] at ho
              | ok oArms =>
              exact matchEnum_arm_pairEnds (ihArms tag arm hat) simArms ct rctx b₁ b₂
                hd hres₁ hres₂ hget₁ hget₂ hat evalA₁ evalA₂ htyp₁ htyp₂ armsTyOk borrowedArms hoArms_eq
                (by simpa [ctLowerOk] using hlowOk)
                hpR found₁ found₂ fresh₁ fresh₂ (hmem_eq a o rfl) hpLoad rfl rfl freshL₁ freshL₂ hk gM g₀ g₁'
                frT₁ frT₂ hslots₁ hslots₂ (by simpa [ct.inv₁.scopeWidth] using lowA) free pb₁ pb₂ penc₁ penc₂ hh₁ hh₂
                payIn₁ payIn₂
                payRead₁ payRead₂ payReadable₁ payReadable₂ addrEq₁ addrEq₂ homeTy₁ homeTy₂
                (Nat.lt_of_lt_of_le (show a < { m₁ with nextSlot := m₁.nextSlot + 1 }.nextSlot from
                  Nat.lt_trans aBelow₁ (Nat.lt_succ_self _)) g₀.slots)
            dsimp only [seqs] at lowCode
            have hWhole := lowCode ▸ PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
              (PairEnds.seq_normal hpR (PairEnds.seq_normal hpLoad hChain))
            exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm hWhole
              hChain.1 hChain.2.2.1 fin₁ fin₂
          | none | slot _ | pair _ => exact (M.refuse_ok.1 rest).elim
        | _ => exact (M.refuse_ok.1 rest).elim

private theorem PairEnds.br {lctx₁ lctx₂ : Flat.LeakCtx 64} (d : Nat) (fst₁ fst₂ : Flat.State 64) :
    PairEnds lctx₁ lctx₂ (.br d) fst₁ fst₂ (.branch d fst₁) (.branch d fst₂) :=
  ⟨by simp, by simp, by simp, by simp, 1, 1, [], rfl, rfl, rfl, rfl⟩

private theorem PairEnds.loop_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hb : PairEnds lctx₁ lctx₂ body fst₁ fst₂ out₁ out₂)
    (hs₁ : (∃ s', out₁ = .normal s') ∨ (∃ d s', out₁ = .branch (d + 1) s') ∨ (∃ vs s', out₁ = .ret vs s'))
    (hs₂ : (∃ s', out₂ = .normal s') ∨ (∃ d s', out₂ = .branch (d + 1) s') ∨ (∃ vs s', out₂ = .ret vs s')) :
    PairEnds lctx₁ lctx₂ (.loop body) fst₁ fst₂ (loopExit out₁) (loopExit out₂) := by
  obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := hb
  have lne : ∀ {o : Flat.Outcome 64}, o ≠ .outOfFuel → o ≠ .stuck →
      loopExit o ≠ .outOfFuel ∧ loopExit o ≠ .stuck := fun {o} h1 h2 => by
    cases o with | branch d _ => cases d <;> simp [loopExit] | _ => simp_all [loopExit]
  obtain ⟨lo₁, ls₁⟩ := lne hne₁ hns₁
  obtain ⟨lo₂, ls₂⟩ := lne hne₂ hns₂
  refine ⟨lo₁, ls₁, lo₂, ls₂, f₁ + 1, f₂ + 1, tr, ?_, ?_, ?_, ?_⟩
  · rcases hs₁ with ⟨s', rfl⟩ | ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp [Flat.exec, e₁, loopExit]
  · rcases hs₂ with ⟨s', rfl⟩ | ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp [Flat.exec, e₂, loopExit]
  · exact Flat.Stmt.leak_loop_stop e₁ hs₁ l₁
  · exact Flat.Stmt.leak_loop_stop e₂ hs₂ l₂

private theorem cases_pairEnds {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Scope} {dflt : Flat.Stmt}
    {op : Flat.Operand} {dest : Dest} {n : Nat} (hsmall : n < 2 ^ 64) :
    ∀ {cases : List Nat} {arms : ExpList} {m m' : Alloc} {code : Flat.Stmt}
      {fst₁ fst₂ : Flat.State 64},
      (∀ c ∈ cases, c < 2 ^ 64) →
      lowerCases scope cases arms dflt op dest m = .ok (code, m') →
      op.eval fst₁.frame = BitVec.ofNat 64 n →
      op.eval fst₂.frame = BitVec.ofNat 64 n →
      (∀ j, j ∈ operandSlots op → j < m.nextSlot) →
      (∀ {fst₁' fst₂'}, firstCase cases n = none →
        OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
        ∃ out₁ out₂, PairEnds lctx₁ lctx₂ dflt fst₁' fst₂' out₁ out₂) →
      (∀ {k arm m₀ m₀' armCode}, firstCase cases n = some k → armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ → Alloc.Grows m₀' m' →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          ∃ out₁ out₂, PairEnds lctx₁ lctx₂ armCode fst₁' fst₂' out₁ out₂) →
      ∃ out₁ out₂, PairEnds lctx₁ lctx₂ code fst₁ fst₂ out₁ out₂
  | [], .nil, m, m', code, fst₁, fst₂, _, hlow, _, _, _, hdflt, _ => by
    simp only [lowerCases, M.pure_ok, Prod.mk.injEq] at hlow
    obtain ⟨rfl, rfl⟩ := hlow
    exact hdflt rfl (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  | [], .cons _ _, _, _, _, _, _, _, hlow, _, _, _, _, _ => by simp [lowerCases] at hlow
  | _ :: _, .nil, _, _, _, _, _, _, hlow, _, _, _, _, _ => by simp [lowerCases] at hlow
  | c :: cs, .cons arm rest, m, m', code, fst₁, fst₂, hcSmall, hlow, hop₁, hop₂, hbel, hdflt, hArm => by
    simp only [lowerCases, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at hlow
    obtain ⟨⟨tc, test⟩, m₁, ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      armCode, m₂, armLow, others, m₃, othersOk, rfl, rfl⟩ := hlow
    have g₁ := Alloc.Grows.bump m 1
    have gArm := lowerExp_grows _ _ _ _ _ _ armLow
    have gOthers := lowerCases_grows _ _ _ _ _ _ _ _ _ othersOk
    obtain ⟨hpT, f₁, f₂, _⟩ := testEq_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) (m := m) (k := c)
      (hop₁.trans hop₂.symm)
    have hop₁' : op.eval (fst₁.frame.set m.nextSlot
        (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 c))) = BitVec.ofNat 64 n := by
      cases op with
      | imm _ => exact hop₁
      | slot j =>
        have hj : j ≠ m.nextSlot := by have := hbel j (by simp [operandSlots]); omega
        simp only [Flat.Operand.eval, Frame.set_slots, hj, ↓reduceIte]; exact hop₁
    have hop₂' : op.eval (fst₂.frame.set m.nextSlot
        (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 c))) = BitVec.ofNat 64 n := by
      cases op with
      | imm _ => exact hop₂
      | slot j =>
        have hj : j ≠ m.nextSlot := by have := hbel j (by simp [operandSlots]); omega
        simp only [Flat.Operand.eval, Frame.set_slots, hj, ↓reduceIte]; exact hop₂
    by_cases hsame : n = c
    · subst hsame
      have hnz₁ : (Flat.Operand.slot m.nextSlot).eval (fst₁.frame.set m.nextSlot
          (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 n))) ≠ 0 := by
        rw [Flat.Operand.eval, Frame.set_slots]
        simp only [↓reduceIte, Flat.BinOp.eval, hop₁, beq_self_eq_true]
        decide
      have hnz₂ : (Flat.Operand.slot m.nextSlot).eval (fst₂.frame.set m.nextSlot
          (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 n))) ≠ 0 := by
        rw [Flat.Operand.eval, Frame.set_slots]
        simp only [↓reduceIte, Flat.BinOp.eval, hop₂, beq_self_eq_true]
        decide
      obtain ⟨out₁, out₂, hA⟩ := hArm (k := 0) (by simp [firstCase]) (by simp [armAt]) armLow
        g₁ gOthers _ _ f₁ f₂
      exact ⟨out₁, out₂, PairEnds.seq_normal hpT (PairEnds.ite_true hnz₁ hnz₂ hA)⟩
    · have hne_bv : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 c := by
        intro heq; have := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (hcSmall c (by simp))] at this
        exact hsame this
      have hz₁ : (Flat.Operand.slot m.nextSlot).eval (fst₁.frame.set m.nextSlot
          (Flat.BinOp.eq.eval (op.eval fst₁.frame) (BitVec.ofNat 64 c))) = 0 := by
        rw [Flat.Operand.eval, Frame.set_slots]; simp [Flat.BinOp.eval, hop₁, hne_bv]
      have hz₂ : (Flat.Operand.slot m.nextSlot).eval (fst₂.frame.set m.nextSlot
          (Flat.BinOp.eq.eval (op.eval fst₂.frame) (BitVec.ofNat 64 c))) = 0 := by
        rw [Flat.Operand.eval, Frame.set_slots]; simp [Flat.BinOp.eval, hop₂, hne_bv]
      have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
        simp [firstCase, Ne.symm hsame]
      obtain ⟨out₁, out₂, hR⟩ := cases_pairEnds hsmall (fun c' hc' => hcSmall c' (by simp [hc']))
        othersOk hop₁' hop₂' (fun j hj => Nat.lt_of_lt_of_le (hbel j hj) (g₁.trans gArm).slots)
        (fun hnone fr₁ fr₂ => hdflt (by simp [rest', hnone])
          (f₁.trans (fr₁.mono (g₁.trans gArm).slots))
          (f₂.trans (fr₂.mono (g₁.trans gArm).slots)))
        (fun {k arm₀ m₀ m₀' ac} hfirst hat hlow₀ g₀ g₁' fst₁' fst₂' fr₁ fr₂ =>
          hArm (k := k + 1) (by simp [rest', hfirst]) hat
            hlow₀ ((g₁.trans gArm).trans g₀) g₁' fst₁' fst₂'
            (f₁.trans (fr₁.mono (g₁.trans gArm).slots))
            (f₂.trans (fr₂.mono (g₁.trans gArm).slots)))
      exact ⟨out₁, out₂, PairEnds.seq_normal hpT (PairEnds.ite_false hz₁ hz₂ hR)⟩

private theorem borrowCases_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {r : List Borrow.Target},
      Borrow.borrowCases ctx loans live arms = .ok r →
        armAt arms k = some arm → ∃ r', Borrow.borrowExp ctx loans live arm = .ok r'
  | .cons a rest, k, arm, r, h, hat => by
    obtain ⟨ra, ha, rrest, hrest, -⟩ := by simpa only [Borrow.borrowCases, except_bind_ok] using h
    cases k with
    | zero => simp only [armAt, Option.some.injEq] at hat; subst hat; exact ⟨ra, ha⟩
    | succ k' => exact borrowCases_at hrest hat

private theorem switch_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihArms : ∀ k arm, armAt arms k = some arm → PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm)
    (ihDflt : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ dflt)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.switch scrut cases arms dflt))
    (b₁ : Before run₁ low chk (.switch scrut cases arms dflt) st₁ fst₁)
    (b₂ : Before run₂ low chk (.switch scrut cases arms dflt) st₂ fst₂)
    (ev₁ : (Exp.switch scrut cases arms dflt).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.switch scrut cases arms dflt).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.switch scrut cases arms dflt) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.switch scrut cases arms dflt) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.switch scrut cases arms dflt) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.switch scrut cases arms dflt) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  obtain ⟨⟨_, _, scrutTyL⟩, m₀, h₀, rest⟩ := by
    simpa only [lowerExp_switch, M.bind_ok] using b₁.lowered
  obtain ⟨s', armsTy, dfltTy, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch b₁.typed
  obtain ⟨_, borrowed⟩ := b₁.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨-, -, _, borrowArms, _, borrowDflt, -⟩ := borrowed
  have both := join_some joined
  have hnw : Ty.isWide low.scope.width scrutTyL = false := by
    obtain rfl := atomSrc_typed b₁.agrees scrutTy h₀
    rw [ct.inv₁.scopeWidth]; cases s' <;> simp [Ty.isWide, Width.bytes, Scalar.bytes] <;> decide
  rw [ite_eq_right (fun h => absurd h (by simp [hnw]))] at rest
  obtain ⟨⟨c, op⟩, m₁, h₁, dfltCode, m₂, h₂, chain, _, h₃, lowCode, rfl⟩ := by
    simpa only [M.bind_ok, M.pure_ok, seqs] using rest
  dsimp only at h₃
  obtain ⟨lscrut, hl_scrut, hrest_ct⟩ := ex_bind_ok hchk
  have hpub : lscrut.isSecret = false := by
    by_cases hsec : lscrut.isSecret = true
    · exfalso; simp [hsec, LabelCheck.refuse] at hrest_ct
    · exact Bool.eq_false_iff.2 hsec
  simp only [hpub, Bool.false_eq_true, ↓reduceIte] at hrest_ct
  obtain ⟨oa, hctArms, hd_ct⟩ := ex_bind_ok hrest_ct
  obtain ⟨od, hctDflt, -⟩ := ex_bind_ok hd_ct
  have soundAll₁ := b₁.sound; have soundAll₂ := b₂.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll₁ soundAll₂
  simp only [Exp.eval, b₁.inv.runOk.coreWidth] at ev₁
  simp only [Exp.eval, b₂.inv.runOk.coreWidth] at ev₂
  simp only [b₁.inv.runOk.coreWidth] at soundAll₁
  simp only [b₂.inv.runOk.coreWidth] at soundAll₂
  cases hn₁' : scrut.evalNat .w64 st₁.cells with
  | none => simp [hn₁'] at ev₁
  | some n₁ =>
  cases hn₂' : scrut.evalNat .w64 st₂.cells with
  | none => simp [hn₂'] at ev₂
  | some n₂ =>
  simp only [hn₁'] at ev₁ soundAll₁
  simp only [hn₂'] at ev₂ soundAll₂
  obtain ⟨s₁, vScrut₁⟩ : ∃ s, scrut.eval .w64 st₁.cells = some (.scalar s n₁) := by
    cases h' : Atom.eval .w64 st₁.cells scrut <;> simp only [Atom.evalNat, h'] at hn₁'
    · cases hn₁'
    · cases ‹Val› <;> cases hn₁'; exact ⟨_, rfl⟩
  obtain ⟨s₂, vScrut₂⟩ : ∃ s, scrut.eval .w64 st₂.cells = some (.scalar s n₂) := by
    cases h' : Atom.eval .w64 st₂.cells scrut <;> simp only [Atom.evalNat, h'] at hn₂'
    · cases hn₂'
    · cases ‹Val› <;> cases hn₂'; exact ⟨_, rfl⟩
  have hs₁ := b₁.inv.tick.atom_scalar b₁.agrees scrutTy vScrut₁
  have hs₂ := b₂.inv.tick.atom_scalar b₂.agrees scrutTy vScrut₂
  subst hs₁; subst hs₂
  have g₀ := grows_atomSrc _ _ _ _ _ h₀
  let invM₀₁ := (b₁.inv.tick).realloc (b₁.inv.allocated.grow g₀)
  let invM₀₂ := (b₂.inv.tick).realloc (b₂.inv.allocated.grow g₀)
  let ctTick := ct.tick
  let ct₀ : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope m₀ st₁.tick st₂.tick
      { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
    ⟨invM₀₁, invM₀₂, ctTick.rel, ctTick.refAgree, ctTick.hsl, ctTick.ctx₁, ctTick.ctx₂,
      ctTick.dataAddrEq, ctTick.hiddenEq, ctTick.targetsEq, ctTick.freeEq⟩
  obtain ⟨fst₁', fst₂', hpOp, heqOp, fr₁, fr₂⟩ :=
    atomOperand_public_eval ct₀ hl_scrut hpub h₁ (by simpa [Core.State.tick] using vScrut₁)
      (by simpa [Core.State.tick] using vScrut₂)
  obtain ⟨_, fstOp₁, execOp₁, _, word₁⟩ := atomOperand_word invM₀₁ h₁ vScrut₁
  obtain ⟨_, fstOp₂, execOp₂, _, word₂⟩ := atomOperand_word invM₀₂ h₁ vScrut₂
  rw [Scalar.word_of_ne .w64 notI32] at word₁ word₂
  have ⟨fOp₁, fOp₂, trOp, eOp₁, eOp₂, _, _⟩ := hpOp
  have heq₁ : fst₁' = fstOp₁ := reaches_det rfl ⟨fOp₁, eOp₁⟩ ⟨_, ct.ctx₁ ▸ execOp₁⟩
  have heq₂ : fst₂' = fstOp₂ := reaches_det rfl ⟨fOp₂, eOp₂⟩ ⟨_, ct.ctx₂ ▸ execOp₂⟩
  subst heq₁; subst heq₂
  have hle : ∀ s : Scalar, s.size .w64 ≤ 2 ^ 64 := fun s => by
    cases s <;> simp [Scalar.size, Width.bits] <;> decide
  have hn₁ : n₁ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₁.inv.atom_lt vScrut₁) (hle _)
  have hn₂ : n₂ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₂.inv.atom_lt vScrut₂) (hle _)
  have hn_eq : n₁ = n₂ := by
    have hbv := congrArg BitVec.toNat (word₁.symm.trans (heqOp.trans word₂))
    have hn₁' : n₁ % 2 ^ Width.w64.bits = n₁ := Nat.mod_eq_of_lt hn₁
    have hn₂' : n₂ % 2 ^ Width.w64.bits = n₂ := Nat.mod_eq_of_lt hn₂
    simpa [hn₁', hn₂'] using hbv
  subst hn_eq
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := lowerExp_grows _ _ _ _ _ _ h₂
  have g₃ := lowerCases_grows _ _ _ _ _ _ _ _ _ h₃
  have hbelow : ∀ j ∈ operandSlots op, j < m₂.nextSlot := fun j hj => by
    cases op <;> simp [operandSlots] at hj; subst hj
    exact Nat.lt_of_lt_of_le (atomOperand_below invM₀₁ h₁) g₂.slots
  have hcasesSmall : ∀ c' ∈ cases, c' < 2 ^ 64 := fun c' mem =>
    Nat.lt_of_lt_of_le (fits c' mem) (by rw [b₁.agrees.width, b₁.inv.scopeWidth]; exact hle _)
  have ⟨hlowArms, hlowDflt⟩ : ctLowerOkArms ⟨lctx₁.labels, retTree⟩ cells false arms = true ∧
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false dflt = true := by
    simpa only [ctLowerOk, Bool.and_eq_true] using hlowOk
  have branchRun : ∀ {bExp : Exp} {bTy : Option Ty} {mB mB' : Alloc} {bCode : Flat.Stmt} {oB : LabelCheck.Out},
      ExpSim .w64 bExp → PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ bExp →
      lowerExp low.scope bExp low.dest mB = .ok (bCode, mB') →
      Alloc.Grows low.before mB → Alloc.Grows mB' low.after →
      Check.typeOf chk.ctx bExp = .ok bTy →
      (∀ t, bTy = some t → chk.ty = some t) →
      (∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter bExp = .ok r) →
      LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false bExp = .ok oB →
      ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false bExp = true →
      (∀ sym sig, (sym, sig) ∈ Lower.callSites bExp → (sym, sig) ∈ Lower.callSites (.switch scrut cases arms dflt)) →
      SitesWithin bExp (.switch scrut cases arms dflt) →
      bExp.eval run₁.core st₁.tick = some out₁ → bExp.eval run₂.core st₂.tick = some out₂ →
      (∀ x ∈ Borrow.NoAlias.visits run₁.core bExp st₁.tick, VisitOk .w64 run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits run₂.core bExp st₂.tick, VisitOk .w64 run₂.core x) →
      (∀ x ∈ Borrow.NoAlias.visits run₁.core bExp st₁.tick, TypeSound.Typed run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visits run₂.core bExp st₂.tick, TypeSound.Typed run₂.core x) →
      ∀ {fstB₁ fstB₂}, OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fstB₁ →
        OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fstB₂ →
        ∃ outB₁ outB₂, PairEnds lctx₁ lctx₂ bCode fstB₁ fstB₂ outB₁ outB₂ := by
    intro bExp bTy mB mB' bCode oB simB ihB lowB gB gB' typB sameB borB ctB lowB_ct hcB hsw evB₁ evB₂ sndV₁ sndV₂ typV₁ typV₂
      fstB₁ fstB₂ frB₁ frB₂
    let bLow : Lowered := ⟨low.scope, low.dest, mB, mB', bCode⟩
    let bChk : Checked := ⟨chk.ctx, bTy, chk.loans, chk.liveAfter⟩
    have bBef₁ : Before run₁ bLow bChk bExp st₁.tick fstB₁ :=
      ⟨lowB, Nat.le_trans gB'.size b₁.fits, Nat.le_trans gB'.work b₁.workFits, typB, borB, b₁.agrees,
        b₁.callees.mono hsw,
        (frB₁.inv b₁.inv.tick).realloc (b₁.inv.allocated.grow gB), sndV₁,
        fun t ht => ((b₁.dest t (sameB t ht)).keep (Keeps.tick.then frB₁.keeps) gB).1⟩
    have bBef₂ : Before run₂ bLow bChk bExp st₂.tick fstB₂ :=
      ⟨lowB, Nat.le_trans gB'.size b₂.fits, Nat.le_trans gB'.work b₂.workFits, typB, borB, b₂.agrees,
        b₂.callees.mono hsw,
        (frB₂.inv b₂.inv.tick).realloc (b₂.inv.allocated.grow gB), sndV₂,
        fun t ht => ((b₂.dest t (sameB t ht)).keep (Keeps.tick.then frB₂.keeps) gB).1⟩
    obtain ⟨fB₁, finB₁⟩ := simB run₁ bLow bChk st₁.tick fstB₁ out₁ bBef₁ evB₁
    obtain ⟨fB₂, finB₂⟩ := simB run₂ bLow bChk st₂.tick fstB₂ out₂ bBef₂ evB₂
    have ctBInv : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope mB st₁.tick st₂.tick fstB₁ fstB₂ :=
      { inv₁ := bBef₁.inv, inv₂ := bBef₂.inv, rel := ct.tick.rel, refAgree := ct.tick.refAgree,
        hsl := ct.tick.hsl, ctx₁ := ct.tick.ctx₁, ctx₂ := ct.tick.ctx₂,
        dataAddrEq := by rw [frB₁.dataAddr, frB₂.dataAddr, ct.tick.dataAddrEq]
        hiddenEq := ct.tick.hiddenEq, targetsEq := ct.tick.targetsEq, freeEq := ct.tick.freeEq }
    have hdB : DestAgreeFor bTy mB low.dest fstB₁ fstB₂ :=
      DestAgreeFor.of_keeps_none (fun t ht => hd t (sameB t ht)) gB
        ct.cellsOf_eq (fun t ht => b₁.dest t (sameB t ht)) (Keeps.tick.then frB₁.keeps) (Keeps.tick.then frB₂.keeps)
    exact ⟨_, _, ihB ctBInv (rctx.mono (fun _ _ hx => hcB _ _ hx)) bBef₁ bBef₂ evB₁ evB₂ typV₁ typV₂ ctB lowB_ct hdB finB₁ finB₂⟩
  obtain ⟨out₁', out₂', hChain⟩ :=
    cases_pairEnds (lctx₁ := lctx₁) (lctx₂ := lctx₂) hn₁ hcasesSmall h₃ word₁ word₂ hbelow
      (fun hnone frB₁ frB₂ => by
        simp only [hnone] at ev₁ ev₂ soundAll₁ soundAll₂
        exact branchRun (expSim_w64 dflt) ihDflt h₂ (g₀.trans g₁) g₃ dfltTyped both.2 ⟨_, borrowDflt⟩ hctDflt hlowDflt
          (fun _ _ h => by simp [callSites, h])
          ⟨fun _ h => by simp [callSites, h], fun _ h => by simp [externSites, h], fun _ h => by simp [syscallSites, h]⟩
          ev₁ ev₂
          (fun v mv => b₁.sound v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₁.inv.runOk.coreWidth, hn₁', hnone]; exact .inr mv))
          (fun v mv => b₂.sound v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₂.inv.runOk.coreWidth, hn₂', hnone]; exact .inr mv))
          (fun v mv => htyp₁ v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₁.inv.runOk.coreWidth, hn₁', hnone]; exact .inr mv))
          (fun v mv => htyp₂ v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₂.inv.runOk.coreWidth, hn₂', hnone]; exact .inr mv))
          ((fr₁.mono g₀.slots).trans (frB₁.mono (g₀.trans (g₁.trans g₂)).slots))
          ((fr₂.mono g₀.slots).trans (frB₂.mono (g₀.trans (g₁.trans g₂)).slots)))
      (fun {k arm m₀ m₀' armCode} hfirst hat lowArm gArm gArm' fstB₁ fstB₂ frB₁ frB₂ => by
        have ar := armAt_some hat
        simp only [hfirst, ar.eval, ar.visit] at ev₁ ev₂ soundAll₁ soundAll₂
        obtain ⟨tk, armTyped, same⟩ := casesTy_at armsTyped hat
        obtain ⟨oa', hctArm⟩ := ctCheckArms_at' hctArms hat
        exact branchRun (ar.sim .w64 (armsSim_w64 arms)) (ihArms k arm hat) lowArm
          (g₀.trans (g₁.trans (g₂.trans gArm))) gArm' armTyped (fun t ht => both.1 t (same t ht))
          (borrowCases_at borrowArms hat) hctArm (ctLowerOkArms_at hlowArms hat)
          (fun _ _ h => by simp [callSites, ar.calls _ h])
          ⟨fun _ h => by simp [callSites, ar.calls _ h], fun _ h => by simp [externSites, ar.externs _ h],
            fun _ h => by simp [syscallSites, ar.syscalls _ h]⟩
          ev₁ ev₂
          (fun v mv => b₁.sound v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₁.inv.runOk.coreWidth, hn₁', hfirst, ar.visit]; exact .inr mv))
          (fun v mv => b₂.sound v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₂.inv.runOk.coreWidth, hn₂', hfirst, ar.visit]; exact .inr mv))
          (fun v mv => htyp₁ v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₁.inv.runOk.coreWidth, hn₁', hfirst, ar.visit]; exact .inr mv))
          (fun v mv => htyp₂ v (by rw [Borrow.NoAlias.visits.eq_def]; simp [b₂.inv.runOk.coreWidth, hn₂', hfirst, ar.visit]; exact .inr mv))
          ((fr₁.mono g₀.slots).trans (frB₁.mono (g₀.trans (g₁.trans g₂)).slots))
          ((fr₂.mono g₀.slots).trans (frB₂.mono (g₀.trans (g₁.trans g₂)).slots)))
  have hWhole := lowCode ▸ PairEnds.seq_normal (tick_pairReaches 1 fst₁ fst₂)
    (PairEnds.seq_normal hpOp hChain)
  exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm hWhole hChain.1 hChain.2.2.1 fin₁ fin₂

private theorem loop_at_test {r : LoopRun .w64} {i : Nat} {st : Core.State} {fst : Flat.State 64}
    (ok : r.Ok) (atH : r.At r.low.scope r.low.before i st fst) (small : i < 2 ^ 64) :
    Reaches r.run.flat (.bin r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)) fst
      { fst with frame := (fst.frame.set r.code.test (if i < r.upper then 1 else 0)) } := by
  have h1 : i % 2 ^ Width.w64.bits = i := Nat.mod_eq_of_lt small
  have h2 : r.upper % 2 ^ Width.w64.bits = r.upper := Nat.mod_eq_of_lt ok.upper
  have h := Reaches.bin (ctx := r.run.flat) fst r.code.test .ult (.slot r.code.counter) (.slot r.code.bound)
  simp only [Flat.BinOp.eval, Flat.Operand.eval, atH.counter, atH.bound, BitVec.toNat_ofNat, h1, h2] at h
  exact h

private theorem loop_ok_freshHome {r : LoopRun .w64} (ok : r.Ok) :
    FreshHome r.run r.code.afterHi r.code.inBody (r.code.counterVar r.ty) := by
  obtain ⟨-, grows, body⟩ := ok.grows; have fits := ok.fits; rw [ok.code.after] at fits
  have home := ok.code.home; unfold CounterHome at home
  refine ⟨grows, Nat.le_trans body.size fits, fun n hn => ?_, fun off' h => ?_⟩ <;> split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    simp [varCell, LoopCode.counterVar, homeEq, Cell.slots] at hn
  · obtain ⟨homeEq, -, inBody⟩ := home
    have hnw : Ty.isWide .w64 (.scalar r.ty) = false := by
      have := ok.code.notWide; rw [ok.scopeWidth] at this
      simp [Ty.isWide]; omega
    simp only [varCell, LoopCode.counterVar, homeEq] at hn
    rw [hnw] at hn
    simp only [Bool.false_eq_true, ↓reduceIte, Cell.slots, List.mem_singleton] at hn
    subst hn; rw [inBody]; exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, -, homeEq, -⟩ := home
    obtain ⟨le, top, -⟩ := allocData_ok alloc
    simp only [LoopCode.counterVar, homeEq, Home.frame.injEq, LoopCode.afterSlots] at h le top
    subst h; rw [inBody]; exact ⟨le, Nat.le_trans (by simp [LoopCode.counterVar, ok.scopeWidth]) top⟩
  · obtain ⟨homeEq, -⟩ := home; simp only [LoopCode.counterVar, homeEq] at h; cases h

private theorem loop_at_enter {r : LoopRun .w64} {i : Nat} {st : Core.State} {fst : Flat.State 64}
    (ok : r.Ok) (atH : r.At r.low.scope r.low.before i st fst) (small : i < 2 ^ 64)
    (down : VisitOk .w64 r.run.core ⟨r.body, st.push (.scalar r.ty i)⟩) :
    ∃ fstS,
      Reaches r.run.flat r.code.store { fst with frame := fst.frame.set r.code.test 1 } fstS ∧
        r.Entered i st fstS := by
  have growsHi := ok.grows.1
  have fh := loop_ok_freshHome ok
  have fresh : r.low.before.nextSlot ≤ r.code.test :=
    show _ ≤ r.code.afterHi.nextSlot + 2 by have := growsHi.slots; omega
  have invT := ((OnlyFresh.set fresh (1 : Word 64)).inv atH.inv).realloc (atH.inv.allocated.grow growsHi)
  have keepsT := atH.keeps.then (OnlyFresh.set fresh (1 : Word 64)).keeps
  have home := ok.code.home; unfold CounterHome at home; split at home
  · obtain ⟨off, a, t, w, alloc, rfl, inBody, wBytes, homeEq, storeEq⟩ := home
    obtain ⟨offLe, -, tSlot⟩ := allocData_ok alloc
    have vc : varCell .w64 r.run.dataAddr (r.code.counterVar r.ty) =
        ⟨.scalar r.ty, .mem (r.run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCode.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ :=
      fh.span invT (s := ⟨r.run.dataAddr + off, (Ty.scalar r.ty).size .w64, false⟩) (by rw [vc]; rfl)
    have ends : r.run.dataAddr + off + r.ty.bytes .w64 ≤ 2 ^ 64 := ends
    have pos : 0 < r.ty.bytes .w64 := by cases r.ty <;> simp [Scalar.bytes, Width.bytes, Width.bits] <;> decide
    rw [ok.scopeWidth] at wBytes
    have tEq : a.nextSlot = r.code.afterHi.nextSlot + 3 := by rw [tSlot]; rfl
    have dataAddr : fst.frame.dataAddr = r.run.dataAddr := atH.inv.dataAddr
    let bytes := Memory.natBytes i (r.ty.bytes .w64)
    let addr := BitVec.ofNat 64 ((fst.frame.set r.code.test 1).dataAddr + off)
    let fstF : Flat.State 64 := { fst with frame := (fst.frame.set r.code.test 1).set a.nextSlot addr }
    have counterF : fstF.frame.slots r.code.counter = BitVec.ofNat 64 i := by
      simp [fstF, tEq]; exact atH.counter
    have hmodA : (r.run.dataAddr + off) % 2 ^ 64 = r.run.dataAddr + off :=
      Nat.mod_eq_of_lt (by change _ < 2 ^ 64; omega)
    have haddrEq : (Flat.Operand.slot a.nextSlot).eval fstF.frame = BitVec.ofNat 64 (r.run.dataAddr + off) := by
      simp [fstF, addr, Flat.Operand.eval, dataAddr]
    have reachStore :=
      Reaches.store (ctx := r.run.flat) (st := fstF) (width := w) (base := .slot a.nextSlot)
        (offset := 0) (addr := r.run.dataAddr + off) (src := .slot r.code.counter)
        (effectiveAddr_ofNat (base := r.run.dataAddr + off)
          (show r.run.dataAddr + off < 2 ^ Width.w64.bits by change _ < 2 ^ 64; omega)
          (by erw [haddrEq, BitVec.toNat_ofNat]; exact hmodA))
        (wBytes ▸ writable)
    simp only [Memory.writeNat, Flat.Operand.eval, counterF] at reachStore
    erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, wBytes] at reachStore
    have := growsHi.top; have := growsHi.slots; simp only [LoopCode.afterSlots] at offLe
    have invS :=
      ((OnlyFresh.set (fst := { fst with frame := fst.frame.set r.code.test 1 }) (alloc := r.code.afterHi)
        (show r.code.afterHi.nextSlot ≤ a.nextSlot by omega) addr).inv invT).writeApart
        (data := bytes) (addr := r.run.dataAddr + off)
        (fun c hc s hs => by rw [Span.disjoint_comm]; simp only [bytes, Memory.natBytes_length]; exact apart c hc s hs)
        (fun x lo hi => .inl (free x (by
          simp only [bytes, Memory.natBytes_length] at hi
          simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩)))
    have holds : Holds .w64 (homeIn r.run r.low.scope)
        { fstF with mem := fst.mem.writeBytes (r.run.dataAddr + off) bytes }
        (varCell .w64 r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      have hsm : i < 2 ^ Width.w64.bits := small
      rw [vc]; exact ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, ok.counterSize, hsm],
        readBytes_writeBytes_self fst.mem _ bytes⟩
    have reachStoreSeq : Reaches r.run.flat
        (seqs [Flat.Stmt.store w (.slot a.nextSlot) 0 (.slot r.code.counter)])
        fstF { fstF with mem := fst.mem.writeBytes (r.run.dataAddr + off) bytes } := reachStore
    have keepsF := keepsT.then (OnlyFresh.set (fst := { fst with frame := fst.frame.set r.code.test 1 })
      (show r.low.before.nextSlot ≤ a.nextSlot by omega) addr).keeps
    exact ⟨_, storeEq ▸ (Reaches.frameAddr _ a.nextSlot off).seqs_cons reachStoreSeq,
      (invS.push fh holds ((Bool.and_eq_true _ _).mp down.1).1).withLoop true,
      ⟨keepsF.1,
        fun a' hlo hhi hdisj hdest => by
          have hk := keepsF.2 a' hlo hhi hdisj hdest
          rw [← hk]
          exact Classical.byContradiction fun hne => by
            have ⟨hlo, hhi⟩ := writeBytes_changed hne
            simp only [bytes, Memory.natBytes_length] at hhi
            omega⟩,
      counterF, by simp [tEq, atH.bound]⟩
  · obtain ⟨homeEq, storeEq, -⟩ := home
    have hle : r.ty.bytes .w64 ≤ Width.w64.bytes := by have := ok.code.notWide; rw [ok.scopeWidth] at this; omega
    have hnw : Ty.isWide .w64 (.scalar r.ty) = false := by simp [Ty.isWide]; omega
    have holds : Holds .w64 (homeIn r.run r.low.scope) { fst with frame := fst.frame.set r.code.test 1 }
        (varCell .w64 r.run.dataAddr (r.code.counterVar r.ty)) (.scalar r.ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq, hnw, Bool.false_eq_true, ↓reduceIte]
      have hsm : i < 2 ^ Width.w64.bits := small
      exact ⟨by simp [Ty.admits, ok.counterSize, hsm], i,
        by simp [wordOf, hle, Scalar.word_of_ne .w64 ok.notI32], by simp [atH.counter]⟩
    exact ⟨_, storeEq ▸ Reaches.skip _, (invT.push fh holds ((Bool.and_eq_true _ _).mp down.1).1).withLoop true, keepsT,
      by simp [Frame.set_slots, LoopCode.test, LoopCode.counter, atH.counter],
      by simp [Frame.set_slots, LoopCode.test, LoopCode.bound, atH.bound]⟩

private theorem loop_entered_leave {r : LoopRun .w64} {i : Nat} {st st' : Core.State}
    {fst fstS fstB : Flat.State 64} {tyBody : Option Ty}
    (ok : r.Ok) (atH : r.At r.low.scope r.low.before i st fst) (ent : r.Entered i st fstS)
    (body : Keeps r.run r.bodyScope r.code.inBody tyBody .none fstS fstB ∧
      Inv r.run r.bodyScope r.code.inBody st' fstB) :
    r.At r.low.scope r.low.before i st'.pop fstB := by
  have growsHi := ok.grows.1
  have keeps : Keeps r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody tyBody .none fstS fstB :=
    ⟨body.1.slots, body.1.bytes⟩
  have inv : Inv r.run (r.low.scope.push (r.code.counterVar r.ty)) r.code.inBody st' fstB :=
    body.2.withLoop (r.low.scope.push (r.code.counterVar r.ty)).inLoop
  have kept : ∀ n, r.code.afterHi.nextSlot ≤ n → n < r.code.inBody.nextSlot →
      fstB.frame.slots n = fstS.frame.slots n :=
    fun n _ lt => keeps.slots n lt (fun c hc hn => by
      rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc
      · exact .inr (by dsimp only [varCell, LoopCode.counterVar]; split <;> (try split) <;> rfl)
      · have := (atH.inv.allocated.slots n (List.mem_flatMap.2 ⟨c, hc, hn⟩)).1
        have := growsHi.slots; omega) (by simp [destWrites])
  have slotsHi : r.code.afterHi.nextSlot + 3 ≤ r.code.inBody.nextSlot := ok.code.home.grows.slots
  exact ⟨inv.pop.realloc atH.inv.allocated, ent.keeps.then (keeps.pop ((loop_ok_freshHome ok).mono growsHi)).weaken,
    by rw [kept _ (Nat.le_refl _) (by omega)]; exact ent.counter,
    by rw [kept _ (Nat.le_succ _) (show r.code.afterHi.nextSlot + 1 < _ by omega)]; exact ent.bound⟩

private theorem loop_iter_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {c : LoopCode} {ty : Scalar} {lo hi : Atom}
    {limit : Nat} {body : Exp} {fst₀₁ fst₀₂ : Flat.State Width.w64.bits} {out₁ out₂ : Core.Outcome}
    {hupper : Nat}
    (ihBody : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body)
    (simBody : ExpSim .w64 body)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.loop ty lo hi limit body))
    (hctB : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = .ok ctOut)
    (hlowB : ctLowerOk ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = true)
    (ok₁ : ({ run := run₁, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₁, out := out₁, upper := hupper } : LoopRun .w64).Ok)
    (ok₂ : ({ run := run₂, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₂, out := out₂, upper := hupper } : LoopRun .w64).Ok) :
    ∀ (n i : Nat) {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64},
      hupper - i = n →
      i < 2 ^ 64 →
      Exp.iterate (fun i st => Option.map Outcome.pop (body.eval run₁.core (st.push (.scalar ty i)))) n i st₁ = some out₁ →
      Exp.iterate (fun i st => Option.map Outcome.pop (body.eval run₂.core (st.push (.scalar ty i)))) n i st₂ = some out₂ →
      (∀ v ∈ Borrow.NoAlias.visitIterate (fun i st => Borrow.NoAlias.visits run₁.core body (st.push (.scalar ty i)))
        (fun i st => Option.map Outcome.pop (body.eval run₁.core (st.push (.scalar ty i)))) n i st₁, TypeSound.Typed run₁.core v) →
      (∀ v ∈ Borrow.NoAlias.visitIterate (fun i st => Borrow.NoAlias.visits run₂.core body (st.push (.scalar ty i)))
        (fun i st => Option.map Outcome.pop (body.eval run₂.core (st.push (.scalar ty i)))) n i st₂, TypeSound.Typed run₂.core v) →
      (∀ v ∈ Borrow.NoAlias.visitIterate (fun i st => Borrow.NoAlias.visits run₁.core body (st.push (.scalar ty i)))
        (fun i st => Option.map Outcome.pop (body.eval run₁.core (st.push (.scalar ty i)))) n i st₁, VisitOk .w64 run₁.core v) →
      (∀ v ∈ Borrow.NoAlias.visitIterate (fun i st => Borrow.NoAlias.visits run₂.core body (st.push (.scalar ty i)))
        (fun i st => Option.map Outcome.pop (body.eval run₂.core (st.push (.scalar ty i)))) n i st₂, VisitOk .w64 run₂.core v) →
      ({ run := run₁, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₁, out := out₁, upper := hupper } : LoopRun .w64).At low.scope low.before i st₁ fst₁ →
      ({ run := run₂, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₂, out := out₂, upper := hupper } : LoopRun .w64).At low.scope low.before i st₂ fst₂ →
      CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂ →
      ∃ fo₁ fo₂, PairEnds lctx₁ lctx₂ (.loop c.iteration) fst₁ fst₂ (loopExit fo₁) (loopExit fo₂) ∧
        Finish run₁ low.scope low.before (some .unit) low.dest fst₀₁ out₁ (blockOutcome (loopExit fo₁)) ∧
        Finish run₂ low.scope low.before (some .unit) low.dest fst₀₂ out₂ (blockOutcome (loopExit fo₂))
  | 0, i, st₁, st₂, fst₁, fst₂, hn, hsmall, hit₁, hit₂, _, _, _, _, head₁, head₂, ctH => by
    have hnot₁ : ¬ (i < hupper) := by omega
    have t₁ := loop_at_test ok₁ head₁ hsmall; simp only [hnot₁, ite_false] at t₁
    have t₂ := loop_at_test ok₂ head₂ hsmall; simp only [hnot₁, ite_false] at t₂
    have hpTest : PairReaches lctx₁ lctx₂
        (.bin c.test .ult (.slot c.counter) (.slot c.bound)) fst₁ fst₂ _ _ :=
      .of_leakFree rfl (ctH.ctx₁ ▸ t₁) (ctH.ctx₂ ▸ t₂)
    have hz₁ : (Flat.Operand.slot c.test).eval (fst₁.frame.set c.test 0) = 0 := by
      simp [Flat.Operand.eval, Frame.set_slots]
    have hz₂ : (Flat.Operand.slot c.test).eval (fst₂.frame.set c.test 0) = 0 := by
      simp [Flat.Operand.eval, Frame.set_slots]
    have hpIte := PairEnds.ite_false (lctx₁ := lctx₁) (lctx₂ := lctx₂) (t := .skip) hz₁ hz₂
      (PairEnds.br 1 { fst₁ with frame := fst₁.frame.set c.test 0 }
        { fst₂ with frame := fst₂.frame.set c.test 0 })
    have hpIter : PairEnds lctx₁ lctx₂ c.iteration fst₁ fst₂
        (.branch 1 { fst₁ with frame := fst₁.frame.set c.test 0 })
        (.branch 1 { fst₂ with frame := fst₂.frame.set c.test 0 }) :=
      PairEnds.seqs_cons hpTest (PairEnds.seq_stop hpIte (.inl ⟨1, _, rfl⟩) (.inl ⟨1, _, rfl⟩))
    refine ⟨.branch 1 _, .branch 1 _,
      PairEnds.loop_stop hpIter (.inr (.inl ⟨0, _, rfl⟩)) (.inr (.inl ⟨0, _, rfl⟩)), ?_, ?_⟩
    · simp only [Exp.iterate, Option.some.injEq] at hit₁
      simp only [loopExit, blockOutcome, ← hit₁]
      have hg := (grows_atomOperand _ _ _ _ _ ok₁.code.lo).trans (grows_atomOperand _ _ _ _ _ ok₁.code.hi)
      dsimp only at hg
      have hfresh₁ : low.before.nextSlot ≤ c.test := by
        have := hg.slots; dsimp only [LoopCode.test]; omega
      exact finish_unit ((OnlyFresh.set hfresh₁ 0).inv head₁.inv)
        (head₁.keeps.then (OnlyFresh.set hfresh₁ 0).keeps) ok₁.dest
    · simp only [Exp.iterate, Option.some.injEq] at hit₂
      simp only [loopExit, blockOutcome, ← hit₂]
      have hg := (grows_atomOperand _ _ _ _ _ ok₂.code.lo).trans (grows_atomOperand _ _ _ _ _ ok₂.code.hi)
      dsimp only at hg
      have hfresh₂ : low.before.nextSlot ≤ c.test := by
        have := hg.slots; dsimp only [LoopCode.test]; omega
      exact finish_unit ((OnlyFresh.set hfresh₂ 0).inv head₂.inv)
        (head₂.keeps.then (OnlyFresh.set hfresh₂ 0).keeps) ok₂.dest
  | n + 1, i, st₁, st₂, fst₁, fst₂, hn, hsmall, hit₁, hit₂, ht₁, ht₂, snd₁, snd₂, head₁, head₂, ctH => by
    have hbel : i < hupper := by omega
    have t₁ := loop_at_test ok₁ head₁ hsmall; simp only [hbel, ite_true] at t₁
    have t₂ := loop_at_test ok₂ head₂ hsmall; simp only [hbel, ite_true] at t₂
    have hpTest : PairReaches lctx₁ lctx₂
        (.bin c.test .ult (.slot c.counter) (.slot c.bound)) fst₁ fst₂ _ _ :=
      .of_leakFree rfl (ctH.ctx₁ ▸ t₁) (ctH.ctx₂ ▸ t₂)
    have hnz₁ : (Flat.Operand.slot c.test).eval (fst₁.frame.set c.test 1) ≠ 0 := by
      simp [Flat.Operand.eval, Frame.set_slots]
    have hnz₂ : (Flat.Operand.slot c.test).eval (fst₂.frame.set c.test 1) ≠ 0 := by
      simp [Flat.Operand.eval, Frame.set_slots]
    have hpSkip : PairReaches lctx₁ lctx₂ (.ite (.slot c.test) .skip (.br 1))
        { fst₁ with frame := fst₁.frame.set c.test 1 }
        { fst₂ with frame := fst₂.frame.set c.test 1 }
        { fst₁ with frame := fst₁.frame.set c.test 1 }
        { fst₂ with frame := fst₂.frame.set c.test 1 } := by
      obtain ⟨_, _, _, _, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ :=
        PairEnds.ite_true (lctx₁ := lctx₁) (lctx₂ := lctx₂) (e := .br 1) hnz₁ hnz₂
          (PairReaches.skip { fst₁ with frame := fst₁.frame.set c.test 1 }
            { fst₂ with frame := fst₂.frame.set c.test 1 }).ends
      exact ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩
    have down₁ : VisitOk .w64 run₁.core ⟨body, st₁.push (.scalar ty i)⟩ :=
      snd₁ ⟨body, st₁.push (.scalar ty i)⟩ (by
        simp only [Borrow.NoAlias.visitIterate, List.mem_append]
        exact .inl (by cases body <;> rw [Borrow.NoAlias.visits.eq_def] <;> simp))
    have down₂ : VisitOk .w64 run₂.core ⟨body, st₂.push (.scalar ty i)⟩ :=
      snd₂ ⟨body, st₂.push (.scalar ty i)⟩ (by
        simp only [Borrow.NoAlias.visitIterate, List.mem_append]
        exact .inl (by cases body <;> rw [Borrow.NoAlias.visits.eq_def] <;> simp))
    obtain ⟨fstS₁, store₁, ent₁⟩ := loop_at_enter ok₁ head₁ hsmall down₁
    obtain ⟨fstS₂, store₂, ent₂⟩ := loop_at_enter ok₂ head₂ hsmall down₂
    have hpStore : PairReaches lctx₁ lctx₂ c.store
        { fst₁ with frame := fst₁.frame.set c.test 1 }
        { fst₂ with frame := fst₂.frame.set c.test 1 } fstS₁ fstS₂ := by
      have hhome := ok₁.code.home
      by_cases hbor : borrowsAt 0 body = true
      · simp only [CounterHome, hbor, ↓reduceIte] at hhome
        obtain ⟨off, a, t, w, halloc, ht, hin, hw, hhc, hst⟩ := hhome
        rw [hst] at store₁ store₂ ⊢
        obtain ⟨mid₁, rfa₁, rst₁⟩ := Reaches.seq_inv store₁
        obtain ⟨mid₂, rfa₂, rst₂⟩ := Reaches.seq_inv store₂
        have hpfa : PairReaches lctx₁ lctx₂ (.frameAddr t off) _ _ mid₁ mid₂ :=
          .of_leakFree rfl (ctH.ctx₁ ▸ rfa₁) (ctH.ctx₂ ▸ rfa₂)
        have hda₁ : (fst₁.frame.set c.test 1).slots 0 = fst₁.frame.slots 0 := by
          simp [Frame.set_slots, LoopCode.test]
        have hda₂ : (fst₂.frame.set c.test 1).slots 0 = fst₂.frame.slots 0 := by
          simp [Frame.set_slots, LoopCode.test]
        have hbase : (Flat.Operand.slot t).eval mid₁.frame = (Flat.Operand.slot t).eval mid₂.frame := by
          obtain ⟨f₁, e₁⟩ := rfa₁; obtain ⟨f₂, e₂⟩ := rfa₂
          cases f₁ with | zero => simp [Flat.exec] at e₁ | succ _ =>
          cases f₂ with | zero => simp [Flat.exec] at e₂ | succ _ =>
          simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e₁ e₂
          rw [← e₁, ← e₂]
          dsimp only [Flat.Operand.eval]
          erw [Frame.set_slots]; simp only [↓reduceIte]
          erw [Frame.set_slots]; simp [ctH.dataAddrEq]
        exact PairReaches.seq hpfa (PairReaches.store_of_reaches hbase (ctH.ctx₁ ▸ rst₁) (ctH.ctx₂ ▸ rst₂))
      · simp only [CounterHome, Bool.eq_false_iff.2 hbor] at hhome
        rw [hhome.2.1] at store₁ store₂ ⊢
        exact .of_leakFree rfl (ctH.ctx₁ ▸ store₁) (ctH.ctx₂ ▸ store₂)
    have it₁ := hit₁; have it₂ := hit₂
    simp only [Exp.iterate] at it₁ it₂
    simp only [Borrow.NoAlias.visitIterate, List.mem_append] at ht₁ ht₂ snd₁ snd₂
    cases evB₁ : body.eval run₁.core (st₁.push (.scalar ty i)) with
    | none => simp [evB₁] at it₁
    | some outB₁ =>
    cases evB₂ : body.eval run₂.core (st₂.push (.scalar ty i)) with
    | none => simp [evB₂] at it₂
    | some outB₂ =>
    simp only [evB₁, Option.map_some, Outcome.pop] at it₁ snd₁ ht₁
    simp only [evB₂, Option.map_some, Outcome.pop] at it₂ snd₂ ht₂
    obtain ⟨tyBody, typedB⟩ := ok₁.typed
    let bLow : Lowered := ⟨c.bodyScope low.scope ty, .none, c.inBody, c.afterBody, c.inner⟩
    let bChk : Checked := ⟨(chk.ctx.push (.scalar ty) .counter).withLoop true, tyBody, chk.loans,
      chk.liveAfter ++ Borrow.usedLevels chk.ctx (.loop ty lo hi limit body)⟩
    have bAgrees₁ : Agrees (c.bodyScope low.scope ty) ((chk.ctx.push (.scalar ty) .counter).withLoop true) :=
      { ok₁.agrees.push (.scalar ty) c.home (binder := .counter) (writable := false) rfl with inLoop := rfl }
    have bAgrees₂ : Agrees (c.bodyScope low.scope ty) ((chk.ctx.push (.scalar ty) .counter).withLoop true) :=
      { ok₂.agrees.push (.scalar ty) c.home (binder := .counter) (writable := false) rfl with inLoop := rfl }
    have hfits₁ : bLow.after.dataMax ≤ run₁.dataBytes :=
      Nat.le_trans (by have := ok₁.code.after; dsimp [bLow]; rw [this]; exact Nat.le_refl _) ok₁.fits
    have hwork₁ : bLow.after.work ≤ run₁.work :=
      Nat.le_trans (by have := ok₁.code.after; dsimp [bLow]; rw [this]; exact Nat.le_refl _) ok₁.workFits
    have hfits₂ : bLow.after.dataMax ≤ run₂.dataBytes :=
      Nat.le_trans (by have := ok₂.code.after; dsimp [bLow]; rw [this]; exact Nat.le_refl _) ok₂.fits
    have hwork₂ : bLow.after.work ≤ run₂.work :=
      Nat.le_trans (by have := ok₂.code.after; dsimp [bLow]; rw [this]; exact Nat.le_refl _) ok₂.workFits
    have bBef₁ : Before run₁ bLow bChk body (st₁.push (.scalar ty i)) fstS₁ :=
      ⟨ok₁.code.body, hfits₁, hwork₁,
        typedB, ok₁.borrowed, bAgrees₁, ok₁.callees, ent₁.inv, fun v mv => snd₁ v (.inl mv), fun _ _ => DestOk.none⟩
    have bBef₂ : Before run₂ bLow bChk body (st₂.push (.scalar ty i)) fstS₂ :=
      ⟨ok₂.code.body, hfits₂, hwork₂,
        typedB, ok₂.borrowed, bAgrees₂, ok₂.callees, ent₂.inv, fun v mv => snd₂ v (.inl mv), fun _ _ => DestOk.none⟩
    obtain ⟨fB₁, finB₁⟩ := simBody run₁ bLow bChk (st₁.push (.scalar ty i)) fstS₁ outB₁ bBef₁ evB₁
    obtain ⟨fB₂, finB₂⟩ := simBody run₂ bLow bChk (st₂.push (.scalar ty i)) fstS₂ outB₂ bBef₂ evB₂
    have ctB : CtInv run₁ run₂ lctx₁ lctx₂ (⟨.leaf false, false⟩ :: cells) (c.bodyScope low.scope ty)
        c.inBody (st₁.push (.scalar ty i)) (st₂.push (.scalar ty i)) fstS₁ fstS₂ :=
      { inv₁ := ent₁.inv, inv₂ := ent₂.inv
        rel := ctH.rel.push ⟨fun _ => by simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow], nofun⟩
          ⟨fun _ => by simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow], nofun⟩
          (fun h => by cases h) (fun _ => ValAgree.refl _ _)
          (fun _ _ _ _ _ _ h1 _ => by cases h1)
        refAgree := fun idx c' hc' hr' => by
          cases idx with
          | zero => simp at hc'; subst hc'; cases hr'
          | succ idx => exact ctH.refAgree idx c' hc' hr'
        hsl := ctH.hsl, ctx₁ := ctH.ctx₁, ctx₂ := ctH.ctx₂
        dataAddrEq := by
          rw [ent₁.inv.dataAddr, ent₂.inv.dataAddr, ← head₁.inv.dataAddr, ← head₂.inv.dataAddr, ctH.dataAddrEq]
        hiddenEq := ctH.hiddenEq, targetsEq := ctH.targetsEq, freeEq := ctH.freeEq }
    have hpB := ihBody ctB (rctx.mono (fun s sg h => by simp [callSites, h]))
      bBef₁ bBef₂ evB₁ evB₂ (fun v mv => ht₁ v (.inl mv)) (fun v mv => ht₂ v (.inl mv))
      hctB hlowB (fun _ _ _ _ h => by cases h) finB₁ finB₂
    have lk := LabelSound.lock rctx.envOk rctx.ext rctx.agree
      (CtSound.ctCheck_implies_check ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body ctOut hctB)
      ctB.rel (by simpa [← rctx.env₁] using fun v mv => ht₁ v (.inl mv))
      (by simpa [← rctx.env₂] using fun v mv => ht₂ v (.inl mv))
      (fun s sg h => rctx.calls s sg (by simp [callSites, h]))
      (by rw [← rctx.env₁]; exact evB₁) (by rw [← rctx.env₂]; exact evB₂)
    have hagree := lk.agree (CtSound.ctCheck_exit_false ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) body ctOut hctB)
    have hrelP : LabelSound.Rel lctx₁.labels cells outB₁.state.pop outB₂.state.pop := by
      have hr := lk.rel; exact hr.pop
    have hgo : ∀ (fstB₁ fstB₂ : Flat.State 64),
        blockOutcome (Flat.exec run₁.flat fB₁ c.inner fstS₁) = .normal fstB₁ →
        blockOutcome (Flat.exec run₂.flat fB₂ c.inner fstS₂) = .normal fstB₂ →
        Inv run₁ (c.bodyScope low.scope ty) c.inBody outB₁.state fstB₁ →
        Inv run₂ (c.bodyScope low.scope ty) c.inBody outB₂.state fstB₂ →
        Keeps run₁ (c.bodyScope low.scope ty) c.inBody tyBody .none fstS₁ fstB₁ →
        Keeps run₂ (c.bodyScope low.scope ty) c.inBody tyBody .none fstS₂ fstB₂ →
        Exp.iterate (fun i st => Option.map Outcome.pop (body.eval run₁.core (st.push (.scalar ty i)))) n (i + 1) outB₁.state.pop = some out₁ →
        Exp.iterate (fun i st => Option.map Outcome.pop (body.eval run₂.core (st.push (.scalar ty i)))) n (i + 1) outB₂.state.pop = some out₂ →
        (∀ x ∈ Borrow.NoAlias.visitIterate (fun i s => Borrow.NoAlias.visits run₁.core body (s.push (.scalar ty i)))
          (fun i s => Option.map Outcome.pop (body.eval run₁.core (s.push (.scalar ty i)))) n (i + 1) outB₁.state.pop, TypeSound.Typed run₁.core x) →
        (∀ x ∈ Borrow.NoAlias.visitIterate (fun i s => Borrow.NoAlias.visits run₂.core body (s.push (.scalar ty i)))
          (fun i s => Option.map Outcome.pop (body.eval run₂.core (s.push (.scalar ty i)))) n (i + 1) outB₂.state.pop, TypeSound.Typed run₂.core x) →
        (∀ x ∈ Borrow.NoAlias.visitIterate (fun i s => Borrow.NoAlias.visits run₁.core body (s.push (.scalar ty i)))
          (fun i s => Option.map Outcome.pop (body.eval run₁.core (s.push (.scalar ty i)))) n (i + 1) outB₁.state.pop, VisitOk .w64 run₁.core x) →
        (∀ x ∈ Borrow.NoAlias.visitIterate (fun i s => Borrow.NoAlias.visits run₂.core body (s.push (.scalar ty i)))
          (fun i s => Option.map Outcome.pop (body.eval run₂.core (s.push (.scalar ty i)))) n (i + 1) outB₂.state.pop, VisitOk .w64 run₂.core x) →
        ∃ fo₁ fo₂,
          PairEnds lctx₁ lctx₂ (.loop c.iteration) fst₁ fst₂ (loopExit fo₁) (loopExit fo₂) ∧
            Finish run₁ low.scope low.before (some .unit) low.dest fst₀₁ out₁ (blockOutcome (loopExit fo₁)) ∧
            Finish run₂ low.scope low.before (some .unit) low.dest fst₀₂ out₂ (blockOutcome (loopExit fo₂)) := fun fstB₁ fstB₂ hb₁ hb₂ hinv₁ hinv₂ hk₁ hk₂ hit₁ hit₂ ht₁' ht₂' hsnd₁' hsnd₂' => by
      have left₁ := loop_entered_leave ok₁ head₁ ent₁ ⟨hk₁, hinv₁⟩
      have left₂ := loop_entered_leave ok₂ head₂ ent₂ ⟨hk₂, hinv₂⟩
      let next₁ := fstB₁.frame.slots c.counter + BitVec.ofNat 64 1
      let next₂ := fstB₂.frame.slots c.counter + BitVec.ofNat 64 1
      let fst₁' : Flat.State 64 := { fstB₁ with frame := fstB₁.frame.set c.counter next₁ }
      let fst₂' : Flat.State 64 := { fstB₂ with frame := fstB₂.frame.set c.counter next₂ }
      have hpBlk : PairReaches lctx₁ lctx₂ (.block c.inner) fstS₁ fstS₂ fstB₁ fstB₂ := by
        have := hb₁ ▸ hb₂ ▸ PairEnds.block hpB
        obtain ⟨_, _, _, _, fb₁, fb₂, tb, eb₁, eb₂, lb₁, lb₂⟩ := this
        exact ⟨fb₁, fb₂, tb, eb₁, eb₂, lb₁, lb₂⟩
      have hpInc : PairReaches lctx₁ lctx₂ (.bin c.counter .add (.slot c.counter) (.imm 1)) fstB₁ fstB₂ fst₁' fst₂' :=
        .of_leakFree rfl (ctH.ctx₁ ▸ Reaches.bin fstB₁ c.counter .add (.slot c.counter) (.imm 1))
          (ctH.ctx₂ ▸ Reaches.bin fstB₂ c.counter .add (.slot c.counter) (.imm 1))
      have hpIter : PairEnds lctx₁ lctx₂ c.iteration fst₁ fst₂ (.branch 0 fst₁') (.branch 0 fst₂') :=
        PairEnds.seqs_cons hpTest (PairEnds.seqs_cons hpSkip (PairEnds.seqs_cons hpStore
          (PairEnds.seqs_cons hpBlk (PairEnds.seqs_cons hpInc (PairEnds.br 0 fst₁' fst₂')))))
      have head₁' : ({ run := run₁, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₁, out := out₁, upper := hupper } : LoopRun .w64).At low.scope low.before (i + 1) outB₁.state.pop fst₁' :=
        ⟨(OnlyFresh.set ok₁.grows.1.slots next₁).inv left₁.inv,
          left₁.keeps.then (OnlyFresh.set ok₁.grows.1.slots next₁).keeps,
          by simp [fst₁', next₁, Frame.set_slots, LoopCode.counter, left₁.counter]
             change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1); rw [← BitVec.ofNat_add],
          by simp [fst₁', Frame.set_slots, LoopCode.counter, LoopCode.bound, left₁.bound]⟩
      have head₂' : ({ run := run₂, low, chk, code := c, ty, lo, hi, limit, body, fst := fst₀₂, out := out₂, upper := hupper } : LoopRun .w64).At low.scope low.before (i + 1) outB₂.state.pop fst₂' :=
        ⟨(OnlyFresh.set ok₂.grows.1.slots next₂).inv left₂.inv,
          left₂.keeps.then (OnlyFresh.set ok₂.grows.1.slots next₂).keeps,
          by simp [fst₂', next₂, Frame.set_slots, LoopCode.counter, left₂.counter]
             change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1); rw [← BitVec.ofNat_add],
          by simp [fst₂', Frame.set_slots, LoopCode.counter, LoopCode.bound, left₂.bound]⟩
      have ctH' : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before outB₁.state.pop outB₂.state.pop fst₁' fst₂' :=
        { inv₁ := head₁'.inv, inv₂ := head₂'.inv, rel := hrelP
          refAgree := fun idx c' hc' hr' => by
            have href₁ := (ctCheck_ref_same rctx.envOk body hctB (RefClosed.of_holds ctB.rel.holds₁)
              (r := outB₁) (by rw [← rctx.env₁]; exact evB₁)).2.2
            have href₂ := (ctCheck_ref_same (o := o₂) rctx.envOk body hctB (RefClosed.of_holds ctB.rel.holds₂)
              (r := outB₂) (by rw [← rctx.env₂]; exact evB₂)).2.2
            simp only [Core.State.pop, List.getElem?_tail]
            rw [href₁ (idx + 1) c' hc' hr', href₂ (idx + 1) c' hc' hr']
            exact ctH.refAgree idx c' hc' hr'
          hsl := ctH.hsl
          ctx₁ := ctH.ctx₁, ctx₂ := ctH.ctx₂
          dataAddrEq := by
            rw [head₁'.inv.dataAddr, head₂'.inv.dataAddr, ← head₁.inv.dataAddr, ← head₂.inv.dataAddr, ctH.dataAddrEq]
          hiddenEq := ctH.hiddenEq, targetsEq := ctH.targetsEq, freeEq := ctH.freeEq }
      obtain ⟨fo₁, fo₂, hpRest, d₁, d₂⟩ :=
        loop_iter_pairEnds ihBody simBody rctx hctB hlowB ok₁ ok₂ n (i + 1) (by omega)
          (by have : hupper < 2 ^ 64 := ok₁.upper; omega) hit₁ hit₂ ht₁' ht₂' hsnd₁' hsnd₂' head₁' head₂' ctH'
      exact ⟨fo₁, fo₂, PairEnds.loop_step hpIter hpRest, d₁, d₂⟩
    obtain ⟨sig₁, sB₁⟩ := outB₁; obtain ⟨sig₂, sB₂⟩ := outB₂
    dsimp only [bLow, Finish] at finB₁ finB₂
    cases flat₁ : Flat.exec run₁.flat fB₁ c.inner fstS₁ <;> (try simp only [flat₁] at finB₁) <;>
      cases flat₂ : Flat.exec run₂.flat fB₂ c.inner fstS₂ <;> (try simp only [flat₂] at finB₂)
    all_goals try (exact finB₁.elim)
    all_goals try (exact finB₂.elim)
    · cases sig₁ <;> cases sig₂ <;> dsimp only at finB₁ finB₂
      · obtain ⟨hk₁, _, hinv₁, _⟩ := finB₁; obtain ⟨hk₂, _, hinv₂, _⟩ := finB₂
        exact hgo _ _ (by simp [flat₁, blockOutcome]) (by simp [flat₂, blockOutcome])
          hinv₁ hinv₂ hk₁ hk₂ it₁ it₂
          (fun v mv => ht₁ v (.inr mv)) (fun v mv => ht₂ v (.inr mv))
          (fun v mv => snd₁ v (.inr mv)) (fun v mv => snd₂ v (.inr mv))
      all_goals try exact finB₁.2.elim
      all_goals try exact finB₂.2.elim
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try exact finB₁.2.elim
      all_goals try (simp only at hagree; cases hagree)
      obtain ⟨_, sEq₂, _⟩ := finB₂
      cases sEq₂ with | inl h => cases h.1 | inr h => cases h.1
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try exact finB₁.2.elim
      all_goals try (simp only at hagree; cases hagree)
      obtain ⟨_, h, _⟩ := finB₂; cases h
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try exact finB₂.2.elim
      all_goals try (simp only at hagree; cases hagree)
      obtain ⟨_, sEq₁, _⟩ := finB₁
      cases sEq₁ with | inl h => cases h.1 | inr h => cases h.1
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try (simp only at hagree; cases hagree)
      · obtain ⟨_, sEq₁, _⟩ := finB₁; cases sEq₁ with | inl h => cases h.1 | inr h => cases h.1
      · obtain ⟨hk₁, sEq₁, hinv₁⟩ := finB₁; obtain ⟨hk₂, sEq₂, hinv₂⟩ := finB₂
        cases sEq₁ with
        | inr h => cases h.1
        | inl h₁ =>
          cases sEq₂ with
          | inr h => cases h.1
          | inl h₂ =>
            cases h₁.2; cases h₂.2
            have left₁ := loop_entered_leave ok₁ head₁ ent₁ ⟨hk₁, hinv₁⟩
            have left₂ := loop_entered_leave ok₂ head₂ ent₂ ⟨hk₂, hinv₂⟩
            have hpBlk := PairEnds.block hpB
            dsimp only [bLow] at hpBlk
            erw [flat₁, flat₂] at hpBlk
            dsimp only [blockOutcome] at hpBlk
            have hpIter : PairEnds lctx₁ lctx₂ c.iteration fst₁ fst₂ (.branch 1 _) (.branch 1 _) :=
              PairEnds.seqs_cons hpTest (PairEnds.seqs_cons hpSkip (PairEnds.seqs_cons hpStore
                (PairEnds.seq_stop hpBlk (.inl ⟨1, _, rfl⟩) (.inl ⟨1, _, rfl⟩))))
            refine ⟨.branch 1 _, .branch 1 _,
              PairEnds.loop_stop hpIter (.inr (.inl ⟨0, _, rfl⟩)) (.inr (.inl ⟨0, _, rfl⟩)), ?_, ?_⟩
            · simp [Outcome.pop] at it₁; simp only [loopExit, blockOutcome, ← it₁]
              exact finish_unit left₁.inv left₁.keeps ok₁.dest
            · simp [Outcome.pop] at it₂; simp only [loopExit, blockOutcome, ← it₂]
              exact finish_unit left₂.inv left₂.keeps ok₂.dest
      · obtain ⟨hk₁, sEq₁, hinv₁⟩ := finB₁; obtain ⟨hk₂, sEq₂, hinv₂⟩ := finB₂
        cases sEq₁ with
        | inl h => cases h.1
        | inr h₁ =>
          cases sEq₂ with
          | inl h => cases h.1
          | inr h₂ =>
            cases h₁.2; cases h₂.2
            exact hgo _ _ (by simp [flat₁, blockOutcome]) (by simp [flat₂, blockOutcome])
              hinv₁ hinv₂ hk₁ hk₂ it₁ it₂
              (fun v mv => ht₁ v (.inr mv)) (fun v mv => ht₂ v (.inr mv))
              (fun v mv => snd₁ v (.inr mv)) (fun v mv => snd₂ v (.inr mv))
      · obtain ⟨_, sEq₁, _⟩ := finB₁; cases sEq₁ with | inl h => cases h.1 | inr h => cases h.1
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try (simp only at hagree; cases hagree)
      all_goals try (obtain ⟨_, h, _⟩ := finB₂; cases h; done)
      obtain ⟨_, sEq₁, _⟩ := finB₁; cases sEq₁ with | inl h => cases h.1 | inr h => cases h.1
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try exact finB₂.2.elim
      all_goals try (simp only at hagree; cases hagree)
      obtain ⟨_, h, _⟩ := finB₁; cases h
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try (simp only at hagree; cases hagree)
      all_goals try (obtain ⟨_, h, _⟩ := finB₁; cases h; done)
      obtain ⟨_, sEq₂, _⟩ := finB₂; cases sEq₂ with | inl h => cases h.1 | inr h => cases h.1
    · cases sig₁ <;> cases sig₂ <;> try dsimp only at finB₁ finB₂
      all_goals try (simp only at hagree; cases hagree)
      · obtain ⟨_, h, _⟩ := finB₁; cases h
      · obtain ⟨_, h, _⟩ := finB₁; cases h
      · obtain ⟨_, h, _⟩ := finB₁; cases h
      · obtain ⟨v₁, h₁, ret₁, hinv₁⟩ := finB₁; obtain ⟨v₂, h₂, ret₂, hinv₂⟩ := finB₂
        cases h₁; cases h₂
        obtain ⟨vals₁, fstB₁, hfl₁⟩ : ∃ v s, Flat.exec run₁.flat fB₁ c.inner fstS₁ = .ret v s := ⟨_, _, flat₁⟩
        obtain ⟨vals₂, fstB₂, hfl₂⟩ : ∃ v s, Flat.exec run₂.flat fB₂ c.inner fstS₂ = .ret v s := ⟨_, _, flat₂⟩
        have hpBlk := PairEnds.block hpB
        dsimp only [bLow] at hpBlk
        erw [hfl₁, hfl₂] at hpBlk
        dsimp only [blockOutcome] at hpBlk
        have hpIter : PairEnds lctx₁ lctx₂ c.iteration fst₁ fst₂ (.ret vals₁ fstB₁) (.ret vals₂ fstB₂) :=
          PairEnds.seqs_cons hpTest (PairEnds.seqs_cons hpSkip (PairEnds.seqs_cons hpStore
            (PairEnds.seq_stop hpBlk (.inr ⟨vals₁, fstB₁, rfl⟩) (.inr ⟨vals₂, fstB₂, rfl⟩))))
        refine ⟨.ret vals₁ fstB₁, .ret vals₂ fstB₂,
          PairEnds.loop_stop hpIter (.inr (.inr ⟨vals₁, fstB₁, rfl⟩)) (.inr (.inr ⟨vals₂, fstB₂, rfl⟩)), ?_, ?_⟩
        · simp at it₁; simp only [loopExit, blockOutcome, ← it₁]
          rw [flat₁] at hfl₁; cases hfl₁
          exact ⟨_, rfl, ret₁, (Inv.pop (nv := c.counterVar ty)
            (hinv₁.withLoop (low.scope.push (c.counterVar ty)).inLoop)).realloc head₁.inv.allocated⟩
        · simp at it₂; simp only [loopExit, blockOutcome, ← it₂]
          rw [flat₂] at hfl₂; cases hfl₂
          exact ⟨_, rfl, ret₂, (Inv.pop (nv := c.counterVar ty)
            (hinv₂.withLoop (low.scope.push (c.counterVar ty)).inLoop)).realloc head₂.inv.allocated⟩

private theorem loop_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} {retTree : LabelTree}
    {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ihBody : PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body)
    (simBody : ExpSim .w64 body)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.loop ty lo hi limit body))
    (b₁ : Before run₁ low chk (.loop ty lo hi limit body) st₁ fst₁)
    (b₂ : Before run₂ low chk (.loop ty lo hi limit body) st₂ fst₂)
    (ev₁ : (Exp.loop ty lo hi limit body).eval run₁.core st₁ = some out₁)
    (ev₂ : (Exp.loop ty lo hi limit body).eval run₂.core st₂ = some out₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.loop ty lo hi limit body) st₁, TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.loop ty lo hi limit body) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.loop ty lo hi limit body) = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false (.loop ty lo hi limit body) = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have hnw : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
    rw [ct.inv₁.scopeWidth]; cases ty <;> simp [Width.bytes, Scalar.bytes] <;> decide
  have ⟨c, codeOk⟩ : ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
    have h := b₁.lowered
    obtain ⟨⟨loCode, loOp⟩, afterLo, loOk, ⟨hiCode, hiOp⟩, afterHi, hiOk, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ := by
      simpa only [lowerExp_loop, hnw, ↓reduceIte, M.bind_ok, freshSlot_ok] using h
    obtain ⟨_, inner, after⟩ := withinScope_ok rest
    cases hb : borrowsAt 0 body <;>
      simp only [hb, Bool.false_eq_true, ite_false, ite_true, M.bind_ok, M.pure_ok, freshSlot_ok] at inner
    · obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk, codeEq, rfl⟩ := inner
      exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk, hiOk,
        by simp [CounterHome, LoopCode.afterSlots, hb], innerOk, after, codeEq.symm⟩
    · obtain ⟨off, _, offOk, _, _, ⟨rfl, rfl⟩, w, _, wOk, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, innerCode, _, innerOk,
        codeEq, rfl⟩ := inner
      obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
      exact ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk, hiOk,
        by simp only [CounterHome, hb, ite_true]; exact ⟨off, _, _, w, offOk, rfl, rfl, wBytes, rfl, rfl⟩,
        innerOk, after, codeEq.symm⟩
  obtain ⟨llo, hl_lo, hrest1⟩ := ex_bind_ok hchk
  obtain ⟨lhi, hl_hi, hrest2⟩ := ex_bind_ok hrest1
  have hpub_lo : llo.isSecret = false := by
    by_cases hsec : llo.isSecret = true
    · exfalso; simp [hsec, LabelCheck.refuse] at hrest2
    · exact Bool.eq_false_iff.2 hsec
  have hpub_hi : lhi.isSecret = false := by
    by_cases hsec : lhi.isSecret = true
    · exfalso; simp [hsec, LabelCheck.refuse] at hrest2
    · exact Bool.eq_false_iff.2 hsec
  simp only [hpub_lo, hpub_hi, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hrest2
  obtain ⟨oa, ho, -⟩ := ex_bind_ok hrest2
  have ⟨ctOutB, hctB⟩ : ∃ ctOutB,
      LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = .ok ctOutB := by
    cases h : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body with
    | ok o => exact ⟨o, rfl⟩
    | error e =>
      rw [h] at ho
      cases e with
      | refuse _ => simp [LabelCheck.unbind, LabelCheck.refuse] at ho
      | raise idx _ _ =>
        cases idx with
        | zero => simp [LabelCheck.unbind, LabelCheck.refuse] at ho
        | succ _ => simp [LabelCheck.unbind] at ho
  have hlowB : ctLowerOk ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = true := by
    simp only [ctLowerOk, hctB, Bool.and_eq_true] at hlowOk; exact hlowOk.1
  obtain ⟨tyUnit, hty_or, tyBody, typedB⟩ := typed_loop b₁.typed
  have sound₁ := b₁.sound; have sound₂ := b₂.sound
  rw [Borrow.NoAlias.visits.eq_def] at sound₁ sound₂
  simp only [Exp.eval, b₁.inv.runOk.coreWidth] at ev₁ sound₁
  simp only [Exp.eval, b₂.inv.runOk.coreWidth] at ev₂ sound₂
  cases loEval₁ : lo.eval .w64 st₁.cells with
  | none => simp [Atom.evalScalar, loEval₁] at ev₁
  | some vLo₁ =>
  cases loEval₂ : lo.eval .w64 st₂.cells with
  | none => simp [Atom.evalScalar, loEval₂] at ev₂
  | some vLo₂ =>
  cases hiEval₁ : hi.eval .w64 st₁.cells with
  | none => simp [Atom.evalScalar, hiEval₁] at ev₁
  | some vHi₁ =>
  cases hiEval₂ : hi.eval .w64 st₂.cells with
  | none => simp [Atom.evalScalar, hiEval₂] at ev₂
  | some vHi₂ =>
  obtain ⟨l₁, rfl⟩ : ∃ l, vLo₁ = .scalar ty l := by
    cases vLo₁ with
    | scalar s l => simp only [Atom.evalScalar, loEval₁] at ev₁; split at ev₁ <;> simp_all
    | _ => simp [Atom.evalScalar, loEval₁] at ev₁
  obtain ⟨l₂, rfl⟩ : ∃ l, vLo₂ = .scalar ty l := by
    cases vLo₂ with
    | scalar s l => simp only [Atom.evalScalar, loEval₂] at ev₂; split at ev₂ <;> simp_all
    | _ => simp [Atom.evalScalar, loEval₂] at ev₂
  obtain ⟨h₁, rfl⟩ : ∃ l, vHi₁ = .scalar ty l := by
    cases vHi₁ with
    | scalar s l => simp only [Atom.evalScalar, hiEval₁] at ev₁; split at ev₁ <;> simp_all
    | _ => simp [Atom.evalScalar, hiEval₁] at ev₁
  obtain ⟨h₂, rfl⟩ : ∃ l, vHi₂ = .scalar ty l := by
    cases vHi₂ with
    | scalar s l => simp only [Atom.evalScalar, hiEval₂] at ev₂; split at ev₂ <;> simp_all
    | _ => simp [Atom.evalScalar, hiEval₂] at ev₂
  have notI32 : ty ≠ .i32 := by rcases hty_or with rfl | rfl <;> decide
  obtain ⟨fstLo₁, fstLo₂, hpLo, heqLo, frLo₁, frLo₂⟩ :=
    atomOperand_public_eval ct.tick hl_lo hpub_lo codeOk.lo
      (by simpa [Core.State.tick] using loEval₁) (by simpa [Core.State.tick] using loEval₂)
  obtain ⟨_, fstLoW₁, execLo₁, _, loW₁⟩ := atomOperand_word b₁.inv.tick codeOk.lo loEval₁
  obtain ⟨_, fstLoW₂, execLo₂, _, loW₂⟩ := atomOperand_word b₂.inv.tick codeOk.lo loEval₂
  rw [Scalar.word_of_ne .w64 notI32] at loW₁ loW₂
  have ⟨_, _, _, eLo₁, eLo₂, _, _⟩ := hpLo
  have heq_lo1 : fstLo₁ = fstLoW₁ := reaches_det rfl ⟨_, eLo₁⟩ ⟨_, ct.ctx₁ ▸ execLo₁⟩
  have heq_lo2 : fstLo₂ = fstLoW₂ := reaches_det rfl ⟨_, eLo₂⟩ ⟨_, ct.ctx₂ ▸ execLo₂⟩
  subst heq_lo1; subst heq_lo2
  have growsLo := grows_atomOperand _ _ _ _ _ codeOk.lo
  have growsHi := grows_atomOperand _ _ _ _ _ codeOk.hi
  let ctLo : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope _ st₁.tick st₂.tick fstLo₁ fstLo₂ :=
    { inv₁ := (frLo₁.inv b₁.inv.tick).realloc (b₁.inv.allocated.grow growsLo)
      inv₂ := (frLo₂.inv b₂.inv.tick).realloc (b₂.inv.allocated.grow growsLo)
      rel := ct.tick.rel, refAgree := ct.tick.refAgree, hsl := ct.tick.hsl
      ctx₁ := ct.tick.ctx₁, ctx₂ := ct.tick.ctx₂
      dataAddrEq := by
        rw [frLo₁.dataAddr, frLo₂.dataAddr, ct.tick.dataAddrEq]
      hiddenEq := ct.tick.hiddenEq, targetsEq := ct.tick.targetsEq, freeEq := ct.tick.freeEq }
  obtain ⟨fstHi₁, fstHi₂, hpHi, heqHi, frHi₁, frHi₂⟩ :=
    atomOperand_public_eval ctLo hl_hi hpub_hi codeOk.hi
      (by simpa [Core.State.tick] using hiEval₁) (by simpa [Core.State.tick] using hiEval₂)
  obtain ⟨_, fstHiW₁, execHi₁, _, hiW₁⟩ :=
    atomOperand_word ((frLo₁.inv b₁.inv.tick).realloc (b₁.inv.allocated.grow growsLo)) codeOk.hi hiEval₁
  obtain ⟨_, fstHiW₂, execHi₂, _, hiW₂⟩ :=
    atomOperand_word ((frLo₂.inv b₂.inv.tick).realloc (b₂.inv.allocated.grow growsLo)) codeOk.hi hiEval₂
  rw [Scalar.word_of_ne .w64 notI32] at hiW₁ hiW₂
  have ⟨_, _, _, eHi₁, eHi₂, _, _⟩ := hpHi
  have heq_hi1 : fstHi₁ = fstHiW₁ := reaches_det rfl ⟨_, eHi₁⟩ ⟨_, ct.ctx₁ ▸ execHi₁⟩
  have heq_hi2 : fstHi₂ = fstHiW₂ := reaches_det rfl ⟨_, eHi₂⟩ ⟨_, ct.ctx₂ ▸ execHi₂⟩
  subst heq_hi1; subst heq_hi2
  have hle : ty.size .w64 ≤ 2 ^ 64 := by rcases hty_or with rfl | rfl <;> simp [Scalar.size] <;> decide
  have hl₁ : l₁ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₁.inv.atom_lt loEval₁) hle
  have hl₂ : l₂ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₂.inv.atom_lt loEval₂) hle
  have hh₁ : h₁ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₁.inv.atom_lt hiEval₁) hle
  have hh₂ : h₂ < 2 ^ 64 := Nat.lt_of_lt_of_le (b₂.inv.atom_lt hiEval₂) hle
  have hl_eq : l₁ = l₂ := by
    have := congrArg BitVec.toNat (loW₁.symm.trans (heqLo.trans loW₂))
    have hl₁' : l₁ % 2 ^ Width.w64.bits = l₁ := Nat.mod_eq_of_lt hl₁
    have hl₂' : l₂ % 2 ^ Width.w64.bits = l₂ := Nat.mod_eq_of_lt hl₂
    simpa [hl₁', hl₂'] using this
  have hh_eq : h₁ = h₂ := by
    have := congrArg BitVec.toNat (hiW₁.symm.trans (heqHi.trans hiW₂))
    have hh₁' : h₁ % 2 ^ Width.w64.bits = h₁ := Nat.mod_eq_of_lt hh₁
    have hh₂' : h₂ % 2 ^ Width.w64.bits = h₂ := Nat.mod_eq_of_lt hh₂
    simpa [hh₁', hh₂'] using this
  subst hl_eq; subst hh_eq
  let fst₃₁ : Flat.State 64 := { fstHi₁ with frame := fstHi₁.frame.set c.bound (c.hiOp.eval fstHi₁.frame) }
  let fst₃₂ : Flat.State 64 := { fstHi₂ with frame := fstHi₂.frame.set c.bound (c.hiOp.eval fstHi₂.frame) }
  let fst₄₁ : Flat.State 64 := { fst₃₁ with frame := fst₃₁.frame.set c.counter (c.loOp.eval fst₃₁.frame) }
  let fst₄₂ : Flat.State 64 := { fst₃₂ with frame := fst₃₂.frame.set c.counter (c.loOp.eval fst₃₂.frame) }
  have hpBnd : PairReaches lctx₁ lctx₂ (.mov c.bound c.hiOp) fstHi₁ fstHi₂ fst₃₁ fst₃₂ :=
    .of_leakFree rfl (ct.ctx₁ ▸ Reaches.mov fstHi₁ c.bound c.hiOp) (ct.ctx₂ ▸ Reaches.mov fstHi₂ c.bound c.hiOp)
  have hpCnt : PairReaches lctx₁ lctx₂ (.mov c.counter c.loOp) fst₃₁ fst₃₂ fst₄₁ fst₄₂ :=
    .of_leakFree rfl (ct.ctx₁ ▸ Reaches.mov fst₃₁ c.counter c.loOp) (ct.ctx₂ ▸ Reaches.mov fst₃₂ c.counter c.loOp)
  have fresh := (growsLo.trans growsHi).slots
  have only₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fst₄₁ :=
    (frLo₁.trans (frHi₁.mono growsLo.slots)).trans
      ((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
        (OnlyFresh.set fresh _))
  have only₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fst₄₂ :=
    (frLo₂.trans (frHi₂.mono growsLo.slots)).trans
      ((OnlyFresh.set (show low.before.nextSlot ≤ c.afterHi.nextSlot + 1 by omega) _).trans
        (OnlyFresh.set fresh _))
  let r₁ : LoopRun .w64 := ⟨run₁, low, chk, c, ty, lo, hi, limit, body, fst₁, out₁, h₁⟩
  let r₂ : LoopRun .w64 := ⟨run₂, low, chk, c, ty, lo, hi, limit, body, fst₂, out₂, h₁⟩
  have ok₁ : r₁.Ok := by
    obtain ⟨_, h'⟩ := b₁.borrowed
    obtain ⟨-, -, -, -, r', body', -⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using h'
    exact ⟨codeOk, simBody, b₁.fits, b₁.workFits, ⟨tyBody, typedB⟩,
      ⟨r', (Borrow.borrowExp_inLoop _ _ _ _ _ _).trans body'⟩, b₁.agrees,
      b₁.callees.mono ⟨fun x h => by simpa [Lower.callSites] using h,
        fun x h => h,
        fun x h => h⟩,
      b₁.dest .unit tyUnit,
      ct.inv₁.scopeWidth, notI32, by dsimp [r₁]; rcases hty_or with rfl | rfl <;> decide, hh₁⟩
  have ok₂ : r₂.Ok := by
    obtain ⟨_, h'⟩ := b₂.borrowed
    obtain ⟨-, -, -, -, r', body', -⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using h'
    exact ⟨codeOk, simBody, b₂.fits, b₂.workFits, ⟨tyBody, typedB⟩,
      ⟨r', (Borrow.borrowExp_inLoop _ _ _ _ _ _).trans body'⟩, b₂.agrees,
      b₂.callees.mono ⟨fun x h => by simpa [Lower.callSites] using h,
        fun x h => h,
        fun x h => h⟩,
      b₂.dest .unit tyUnit,
      ct.inv₂.scopeWidth, notI32, by dsimp [r₂]; rcases hty_or with rfl | rfl <;> decide, hh₂⟩
  have loKept₁ : c.loOp.eval fst₃₁.frame = BitVec.ofNat 64 l₁ := by
    change c.loOp.eval fst₃₁.frame = BitVec.ofNat Width.w64.bits l₁
    rw [← loW₁, (frHi₁.trans (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
      (by have := growsHi.slots; omega) _)).operand fun k hk => atomOperand_below b₁.inv.tick (hk ▸ codeOk.lo)]
    rfl
  have loKept₂ : c.loOp.eval fst₃₂.frame = BitVec.ofNat 64 l₁ := by
    change c.loOp.eval fst₃₂.frame = BitVec.ofNat Width.w64.bits l₁
    rw [← loW₂, (frHi₂.trans (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
      (by have := growsHi.slots; omega) _)).operand fun k hk => atomOperand_below b₂.inv.tick (hk ▸ codeOk.lo)]
    rfl
  have hlim₁ : h₁ - l₁ ≤ limit := by
    by_cases hlim : h₁ - l₁ ≤ limit
    · exact hlim
    · exfalso; simp [Atom.evalScalar, loEval₁, hiEval₁, hlim] at ev₁
  have hlim₂ : h₁ - l₁ ≤ limit := hlim₁
  simp only [Atom.evalScalar, loEval₁, hiEval₁, ↓reduceIte, hlim₁] at ev₁
  simp only [Atom.evalScalar, loEval₂, hiEval₂, ↓reduceIte, hlim₂] at ev₂
  have head₁ : r₁.At low.scope low.before l₁ st₁.tick fst₄₁ :=
    ⟨only₁.inv b₁.inv.tick, Keeps.tick.then only₁.keeps,
      by dsimp [r₁]; simp [fst₄₁, loKept₁]; rfl,
      by dsimp [r₁]; simp [fst₄₁, fst₃₁, Frame.set_slots, LoopCode.counter, LoopCode.bound]; exact hiW₁⟩
  have head₂ : r₂.At low.scope low.before l₁ st₂.tick fst₄₂ :=
    ⟨only₂.inv b₂.inv.tick, Keeps.tick.then only₂.keeps,
      by dsimp [r₂]; simp [fst₄₂, loKept₂]; rfl,
      by dsimp [r₂]; simp [fst₄₂, fst₃₂, Frame.set_slots, LoopCode.counter, LoopCode.bound]; exact hiW₂⟩
  have ctH : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁.tick st₂.tick fst₄₁ fst₄₂ :=
    { inv₁ := head₁.inv, inv₂ := head₂.inv, rel := ct.rel.tick, refAgree := ct.refAgree,
      hsl := ct.hsl, ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂,
      dataAddrEq := by
        rw [head₁.inv.dataAddr, head₂.inv.dataAddr, ← b₁.inv.dataAddr, ← b₂.inv.dataAddr, ct.dataAddrEq]
      hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }
  obtain ⟨fo₁, fo₂, hpLoop, d₁, d₂⟩ :=
    loop_iter_pairEnds ihBody simBody rctx hctB hlowB ok₁ ok₂
      (h₁ - l₁) l₁ rfl hl₁ ev₁ ev₂ (fun v mv => htyp₁ v (by
        rw [Borrow.NoAlias.visits.eq_def]
        simp [b₁.inv.runOk.coreWidth, Atom.evalScalar, loEval₁, hiEval₁, hlim₁]
        exact .inr mv))
      (fun v mv => htyp₂ v (by
        rw [Borrow.NoAlias.visits.eq_def]
        simp [b₂.inv.runOk.coreWidth, Atom.evalScalar, loEval₂, hiEval₂, hlim₂]
        exact .inr mv))
      (fun v mv => sound₁ v (by simp [Atom.evalScalar, loEval₁, hiEval₁, hlim₁]; exact .inr mv))
      (fun v mv => sound₂ v (by simp [Atom.evalScalar, loEval₂, hiEval₂, hlim₂]; exact .inr mv))
      head₁ head₂ ctH
  have hpBlk : PairEnds lctx₁ lctx₂ (seqs [c.iteration.loop.block]) fst₄₁ fst₄₂
      (blockOutcome (loopExit fo₁)) (blockOutcome (loopExit fo₂)) := PairEnds.block hpLoop
  have hWhole := codeOk.code ▸ PairEnds.seqs_cons (tick_pairReaches 1 fst₁ fst₂)
    (PairEnds.seqs_cons hpLo (PairEnds.seqs_cons hpHi
      (PairEnds.seqs_cons hpBnd (PairEnds.seqs_cons hpCnt hpBlk))))
  have fin_ne₁ : ∀ {fout : Flat.Outcome Width.w64.bits},
      Finish run₁ low.scope low.before (some Ty.unit) low.dest fst₁ out₁ fout → fout ≠ .outOfFuel :=
    fun hf he => by cases he; exact hf
  have fin_ne₂ : ∀ {fout : Flat.Outcome Width.w64.bits},
      Finish run₂ low.scope low.before (some Ty.unit) low.dest fst₂ out₂ fout → fout ≠ .outOfFuel :=
    fun hf he => by cases he; exact hf
  exact PairEnds.of_finish ct.ctx₁.symm ct.ctx₂.symm hWhole (fin_ne₁ d₁) (fin_ne₂ d₂) fin₁ fin₂

mutual
private theorem exp_leak_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle}
    (e : Exp) (hsim : ExpSim .w64 e)
    {retTree : LabelTree} {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome} {fuel₁ fuel₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e)
    (b₁ : Before run₁ low chk e st₁ fst₁) (b₂ : Before run₂ low chk e st₂ fst₂)
    (ev₁ : e.eval run₁.core st₁ = some out₁) (ev₂ : e.eval run₂.core st₂ = some out₂)
    (ht₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁, TypeSound.Typed run₁.core x)
    (ht₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok ctOut)
    (hlowOk : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false e = true)
    (hd : DestAgreeFor chk.ty low.before low.dest fst₁ fst₂)
    (fin₁ : Finish run₁ low.scope low.before chk.ty low.dest fst₁ out₁ (Flat.exec run₁.flat fuel₁ low.code fst₁))
    (fin₂ : Finish run₂ low.scope low.before chk.ty low.dest fst₂ out₂ (Flat.exec run₂.flat fuel₂ low.code fst₂)) :
    PairEnds lctx₁ lctx₂ low.code fst₁ fst₂
      (Flat.exec run₁.flat fuel₁ low.code fst₁) (Flat.exec run₂.flat fuel₂ low.code fst₂) := by
  have typed_some : chk.ty ≠ none → DestAgree low.before low.dest fst₁ fst₂ := by
    intro hne; cases h : chk.ty with | none => exact absurd h hne | some t => exact hd t h
  have hd_some : ∀ {t : Ty}, chk.ty = some t → DestAgree low.before low.dest fst₁ fst₂ := fun h => hd _ h
  cases e with
  | brk => exact brk_pairEnds (st₂ := st₂) ct.ctx₁.symm ct.ctx₂.symm b₁ fin₁ fin₂
  | cont => exact cont_pairEnds (st₂ := st₂) ct.ctx₁.symm ct.ctx₂.symm b₁ fin₁ fin₂
  | ret a => exact ret_pairEnds ct b₁ b₂ ev₁ ev₂ fin₁ fin₂
  | atom a =>
    exact atom_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨_, _, h2⟩ := ex_bind_ok h; cases h2)) ev₁ ev₂ fin₁ fin₂
  | read p =>
    obtain ⟨pl, hpl, hrest⟩ := ex_bind_ok hchk
    have hidx : pl.index = false := by
      by_cases hi : pl.index = true
      · exfalso; simp [hi, LabelCheck.refuse] at hrest
      · exact Bool.eq_false_iff.2 hi
    exact read_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨_, _, h2⟩ := ex_bind_ok h; cases h2)) (.inl ⟨pl, hpl, hidx⟩) ev₁ ev₂ fin₁ fin₂
  | len p =>
    exact len_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨t, _, h2⟩ := ex_bind_ok h
      cases t <;> simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h2
      split at h2 <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure])) ev₁ ev₂ fin₁ fin₂
  | un op _ a =>
    exact un_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨_, _, h2⟩ := ex_bind_ok h
      cases op <;> simp only [pure, Except.pure] at h2 <;>
        (try split at h2) <;> simp_all
      all_goals (obtain ⟨_, _, h3⟩ := ex_bind_ok h2; cases h3))) ev₁ ev₂ fin₁ fin₂
  | bin op _ a b =>
    exact bin_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨_, _, h2⟩ := ex_bind_ok h; obtain ⟨_, _, h3⟩ := ex_bind_ok h2
      cases op <;> simp only [pure, Except.pure] at h3 <;>
        (try split at h3) <;> simp_all
      all_goals (obtain ⟨_, _, h4⟩ := ex_bind_ok h3; cases h4))) hchk ev₁ ev₂ fin₁ fin₂
  | checked op _ a b =>
    exact checked_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      obtain ⟨_, _, h2⟩ := ex_bind_ok h; obtain ⟨_, _, h3⟩ := ex_bind_ok h2
      split at h3 <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]))
      hlowOk ev₁ ev₂ fin₁ fin₂
  | mk s fs =>
    exact mk_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      cases s <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
      all_goals (repeat (first | split at h | simp_all)))) ev₁ ev₂ fin₁ fin₂
  | ctor e k p =>
    exact ctor_pairEnds ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      cases e <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
      all_goals (repeat (first | split at h | simp_all))))
      ev₁ ev₂ fin₁ fin₂
  | call callee sig args =>
    have hne₁ : Flat.exec run₁.flat fuel₁ low.code fst₁ ≠ .outOfFuel := by
      intro h; rw [h] at fin₁; exact fin₁
    have hne₂ : Flat.exec run₂.flat fuel₂ low.code fst₂ ≠ .outOfFuel := by
      intro h; rw [h] at fin₂; exact fin₂
    exact call_pairEnds rfl rfl rctx ct b₁ b₂ (typed_some (fun hn => by
      have h := b₁.typed; simp only [Check.typeOf, hn] at h
      cases callee with
      | fn sym =>
        cases hlu : chk.ctx.callable.lookup sym <;> simp [hlu] at h <;>
          repeat' (split at h) <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          <;> (try cases hca : Check.checkArgs chk.ctx sig.params args <;> simp [hca] at h <;> cases h)
      | externC sym =>
        simp only at h
        repeat' (split at h) <;> simp_all [bind, Except.bind]
        cases hca : Check.checkArgs chk.ctx sig.params args <;> simp [hca] at h <;> cases h
      | syscall num =>
        dsimp only at h
        cases hconv : Convention.ofSig chk.ctx.width sig <;>
          simp only [hconv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        · cases h
        · cases hall : sig.params.all Check.externParamOk <;>
            simp only [hall, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          · cases h
          · cases hres : sig.result <;>
              (try simp only [hres, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h)
            all_goals
              (first
                | (cases h; done)
                | (cases hca : Check.checkArgs chk.ctx sig.params args <;> simp only [hca] at h <;> cases h))))
      (by simpa [← rctx.env₁] using ht₁) (by simpa [← rctx.env₂] using ht₂) rfl hchk ev₁ ev₂
      ⟨hne₁, fuel₁, ct.ctx₁ ▸ rfl⟩ ⟨hne₂, fuel₂, ct.ctx₂ ▸ rfl⟩
  | seq a b =>
    have ha := expSim_w64 a; have hb := expSim_w64 b
    exact seq_pairEnds (fun ct' rctx' => exp_leak_pairEnds a ha ct' rctx')
      (fun ct' rctx' => exp_leak_pairEnds b hb ct' rctx') ha hb
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | ite c t e =>
    have ht := expSim_w64 t; have he := expSim_w64 e
    exact ite_pairEnds (fun ct' rctx' => exp_leak_pairEnds t ht ct' rctx')
      (fun ct' rctx' => exp_leak_pairEnds e he ct' rctx') ht he
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | assign p e =>
    have he := expSim_w64 e
    exact assign_pairEnds (fun ct' rctx' => exp_leak_pairEnds e he ct' rctx')
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | borrow _ _ | borrow2 _ _ | slice _ _ _ _ =>
    simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | letIn _ bound body =>
    have hbnd := expSim_w64 bound; have hbod := expSim_w64 body
    exact letIn_pairEnds (fun ct' rctx' => exp_leak_pairEnds bound hbnd ct' rctx')
      (fun ct' rctx' => exp_leak_pairEnds body hbod ct' rctx') hbnd hbod
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | matchEnum p arms =>
    have har := armsSim_w64 arms
    exact matchEnum_pairEnds (arms_leak_pairEnds arms har) har
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | switch s cs arms dflt =>
    have hdfl := expSim_w64 dflt
    exact switch_pairEnds (arms_leak_pairEnds arms (armsSim_w64 arms))
      (fun ct' rctx' => exp_leak_pairEnds dflt hdfl ct' rctx')
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂
  | loop ty lo hi lim body =>
    have hbod := expSim_w64 body
    exact loop_pairEnds (fun ct' rctx' => exp_leak_pairEnds body hbod ct' rctx') hbod
      ct rctx b₁ b₂ ev₁ ev₂ ht₁ ht₂ hchk hlowOk hd fin₁ fin₂

private theorem arms_leak_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} :
    ∀ (arms : ExpList), ArmsSim .w64 arms →
      ∀ k arm, armAt arms k = some arm → PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm
  | .nil, _, _, _, hat => by simp [armAt] at hat
  | .cons a rest, _, 0, arm, hat => by
    simp only [armAt, Option.some.injEq] at hat; subst hat
    exact fun ct rctx => exp_leak_pairEnds a (expSim_w64 a) ct rctx
  | .cons _ rest, _, k + 1, arm, hat =>
    arms_leak_pairEnds rest (armsSim_w64 rest) k arm hat
end

public theorem lowerExp_leak_pairEnds {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} (e : Exp) :
    PairEndsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e :=
  fun ct rctx => exp_leak_pairEnds e (expSim_w64 e) ct rctx

end Millipede.LowerCt

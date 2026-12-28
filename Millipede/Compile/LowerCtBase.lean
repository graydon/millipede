module

public import Millipede.Backend.FlatLeakage
public import Millipede.Compile.CtSound
public import Millipede.Compile.LowerSim

/-!
# Base abstractions for constant-time leakage preservation through `lower`

This module defines:
- `ctLowerOk` and `ctLowerFnOk`, the extra constant-time checks required for lowering (public
  operands to `.checked` operations and public place indices in `.borrow`/`.slice` bindings).
- `stmtLeakFree`, `PairReaches`, and `PairEnds`, together with generic combinators for sequences,
  branches, blocks, loops, loads, stores, and variable-latency binary operations.
- `FlatCalleesLeak`, `RefAgree`, and `CtInv`, pairing `CtSound`'s `Rel` relation with
  `Lower.Sim.Inv`.
-/

namespace Millipede.LowerCt

open Millipede
open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.CtSound
open Millipede.Lower
open Millipede.Lower.Sim
open Millipede.Flat

/-! ## Extra constant-time checks for lowering -/

/-- The label tree that `LabelCheck.retryBody` settles on when checking a `let` body. -/
@[expose] public def retryLetTree (f : LabelTree → Result Out) : Nat → LabelTree → LabelTree
  | 0, t => t
  | n + 1, t =>
    match f t with
    | .error (.raise 0 sel need) =>
      let t' := t.raiseAt sel need
      if t' = t then t else retryLetTree f n t'
    | _ => t

private theorem unbind_ok_of_retry {f : LabelTree → Result Out} {t : LabelTree} {o : Out}
    (h : unbind (f t) = .ok o) : f t = .ok o := by
  unfold unbind at h; split at h <;> simp_all [LabelCheck.refuse]

/-- If `retryBody` succeeds, `f` succeeds at `retryLetTree`. -/
public theorem retryLetTree_ok {f : LabelTree → Result Out} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody f n t = .ok o → f (retryLetTree f n t) = .ok o
  | 0, t, o, h => unbind_ok_of_retry h
  | n + 1, t, o, h => by
    simp only [retryBody, retryLetTree] at h ⊢
    cases hf : f t with
    | ok a =>
      simp only [hf, unbind, Except.ok.injEq] at h
      subst h; exact hf
    | error e =>
      cases e with
      | refuse _ => simp [hf, unbind] at h
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only [hf] at h ⊢
          cases hdec : LabelTree.decEq (t.raiseAt sel need) t with
          | isTrue heq => simp [hdec, LabelCheck.refuse] at h
          | isFalse hne =>
            simp [hdec] at h
            simp [hne]
            exact retryLetTree_ok h
        | succ m => simp [hf, unbind] at h

mutual
/-- Extra constant-time checks required for `lower` to preserve leakage traces:
1. `.checked` operations must have public operands.
2. `.borrow` and `.slice` bindings in `letIn` must have public place indices. -/
@[expose] public def ctLowerOk (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (pc : Bool) : Exp → Bool
  | .atom _ | .bin .. | .un .. | .read _ | .len _ | .mk .. | .ctor .. | .call ..
  | .brk | .cont | .ret _ => true
  | .borrow .. | .borrow2 .. | .slice .. => false
  | .checked _ _ lhs rhs =>
    match atomLabel cells lhs, atomLabel cells rhs with
    | .ok ll, .ok lr => !ll.isSecret && !lr.isSecret
    | _, _ => false
  | .letIn ty bound body =>
    match refBound cells bound with
    | some label =>
      match bound with
      | .borrow _ p | .slice _ p _ _ =>
        match placeLabel cells p, label with
        | .ok pl, .ok (cell, _) => !pl.index && ctLowerOk scope (cell :: cells) pc body
        | _, _ => false
      | _ =>
        match label with
        | .ok (cell, _) => ctLowerOk scope (cell :: cells) pc body
        | .error _ => false
    | none =>
      match ctCheck scope cells pc bound with
      | .ok b =>
        let after := pc || b.exit
        let t := retryLetTree (fun t => ctCheck scope (⟨t, false⟩ :: cells) after body)
          (tyLeafCount ty + 1) b.tree
        ctLowerOk scope cells pc bound && ctLowerOk scope (⟨t, false⟩ :: cells) after body
      | .error _ => false
  | .assign _ rhs => ctLowerOk scope cells pc rhs
  | .seq first second | .ite _ first second =>
    ctLowerOk scope cells pc first && ctLowerOk scope cells pc second
  | .matchEnum _ arms => ctLowerOkArms scope (⟨.leaf pc, false⟩ :: cells) pc arms
  | .switch _ _ arms dflt => ctLowerOkArms scope cells pc arms && ctLowerOk scope cells pc dflt
  | .loop _ _ _ _ body =>
    match ctCheck scope (⟨.leaf pc, false⟩ :: cells) pc body with
    | .ok o =>
      ctLowerOk scope (⟨.leaf pc, false⟩ :: cells) pc body &&
        (!(o.exit && !pc) || ctLowerOk scope (⟨.leaf true, false⟩ :: cells) true body)
    | .error _ => false

/-- Extra constant-time checks on an arm list. -/
@[expose] public def ctLowerOkArms (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (pc : Bool) : ExpList → Bool
  | .nil => true
  | .cons arm rest => ctLowerOk scope cells pc arm && ctLowerOkArms scope cells pc rest
end

/-- Extra constant-time lowering check for a function at every instantiation of its label
variables. -/
@[expose] public def ctLowerFnOk (labels : Callee → Option FnLabels) (f : Core.Fn)
    (own : FnLabels) : Bool :=
  (LabelCheck.instantiations own.vars).all fun inst =>
    let iv := fun v => inst.getD v false
    let params := own.paramTreesList.map (·.at iv)
    ctLowerOk ⟨labels, own.resTree.at iv⟩ (LabelCheck.entryCells f.sig.params params) false f.body

/-! ## Leakage-free Flat statements and pair execution -/

/-- Whether a `Flat.Stmt` emits no leakage events (`ite`, `load`, `store`, variable-latency
binary ops, `call`, `syscall`, `loop`). -/
@[expose] public def stmtLeakFree : Flat.Stmt → Bool
  | .skip | .mov _ _ | .frameAddr _ _ | .br _ | .ret _ | .tick _ => true
  | .bin _ op _ _ => !op.isVarLatency
  | .seq a b => stmtLeakFree a && stmtLeakFree b
  | .block body => stmtLeakFree body
  | _ => false

/-- Any execution of a `stmtLeakFree` statement that neither runs out of fuel nor gets stuck emits
an empty leakage trace. -/
public theorem Stmt.leak_of_leakFree {width : Nat} (lctx : Flat.LeakCtx width) :
    ∀ (fuel : Nat) (s : Flat.Stmt) (st : Flat.State width),
      stmtLeakFree s = true →
      Flat.exec lctx.ctx fuel s st ≠ .outOfFuel →
      Flat.exec lctx.ctx fuel s st ≠ .stuck →
      Flat.Stmt.leak lctx fuel s st = some []
  | 0, _, _, _, hne, _ => by simp [Flat.exec] at hne
  | fuel + 1, .skip, _, _, _, _ | fuel + 1, .mov _ _, _, _, _, _
  | fuel + 1, .frameAddr _ _, _, _, _, _ | fuel + 1, .br _, _, _, _, _
  | fuel + 1, .ret _, _, _, _, _ | fuel + 1, .tick _, _, _, _, _ => rfl
  | fuel + 1, .bin _ op _ _, _, hlf, _, _ => by
    have hvar : op.isVarLatency = false := by simpa [stmtLeakFree] using hlf
    simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hvar]
  | fuel + 1, .seq a b, st, hlf, hne, hns => by
    simp only [stmtLeakFree, Bool.and_eq_true] at hlf
    simp only [Flat.exec] at hne hns
    simp only [Flat.Stmt.leak]
    cases hex : Flat.exec lctx.ctx fuel a st with
    | normal st' =>
      rw [hex] at hne hns
      have ha := Stmt.leak_of_leakFree lctx fuel a st hlf.1 (by simp [hex]) (by simp [hex])
      have hb := Stmt.leak_of_leakFree lctx fuel b st' hlf.2 hne hns
      simp [ha, hb]
    | branch _ _ =>
      have ha := Stmt.leak_of_leakFree lctx fuel a st hlf.1 (by simp [hex]) (by simp [hex])
      simp [ha]
    | ret _ _ =>
      have ha := Stmt.leak_of_leakFree lctx fuel a st hlf.1 (by simp [hex]) (by simp [hex])
      simp [ha]
    | stuck => simp [hex] at hns
    | outOfFuel => simp [hex] at hne
  | fuel + 1, .block body, st, hlf, hne, hns => by
    simp only [stmtLeakFree] at hlf
    simp only [Flat.exec] at hne hns
    simp only [Flat.Stmt.leak]
    exact Stmt.leak_of_leakFree lctx fuel body st hlf (by intro h; simp [h] at hne)
      (by intro h; simp [h] at hns)
  | _ + 1, .load .., _, hlf, _, _ | _ + 1, .store .., _, hlf, _, _
  | _ + 1, .call .., _, hlf, _, _ | _ + 1, .syscall .., _, hlf, _, _
  | _ + 1, .ite .., _, hlf, _, _ | _ + 1, .loop .., _, hlf, _, _ => by
    simp [stmtLeakFree] at hlf

/-- Two Flat runs of `s` from `fst₁` and `fst₂` reach `fst₁'` and `fst₂'` while emitting the
same leakage trace. -/
@[expose] public def PairReaches (lctx₁ lctx₂ : Flat.LeakCtx 64) (s : Flat.Stmt)
    (fst₁ fst₂ fst₁' fst₂' : Flat.State 64) : Prop :=
  ∃ fuel₁ fuel₂ tr,
    Flat.exec lctx₁.ctx fuel₁ s fst₁ = .normal fst₁' ∧
    Flat.exec lctx₂.ctx fuel₂ s fst₂ = .normal fst₂' ∧
    Flat.Stmt.leak lctx₁ fuel₁ s fst₁ = some tr ∧
    Flat.Stmt.leak lctx₂ fuel₂ s fst₂ = some tr

/-- First-run `Reaches` from `PairReaches`. -/
public theorem PairReaches.reach₁ {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (h : PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂') :
    Reaches lctx₁.ctx s fst₁ fst₁' :=
  let ⟨f₁, _, _, e₁, _⟩ := h; ⟨f₁, e₁⟩

/-- Second-run `Reaches` from `PairReaches`. -/
public theorem PairReaches.reach₂ {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (h : PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂') :
    Reaches lctx₂.ctx s fst₂ fst₂' :=
  let ⟨_, f₂, _, _, e₂, _⟩ := h; ⟨f₂, e₂⟩

/-- Two Flat runs of `s` from `fst₁` and `fst₂` end with `out₁` and `out₂` (not `outOfFuel` or
`stuck`) while emitting the same leakage trace. -/
@[expose] public def PairEnds (lctx₁ lctx₂ : Flat.LeakCtx 64) (s : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) (out₁ out₂ : Flat.Outcome 64) : Prop :=
  out₁ ≠ .outOfFuel ∧ out₁ ≠ .stuck ∧ out₂ ≠ .outOfFuel ∧ out₂ ≠ .stuck ∧
  ∃ fuel₁ fuel₂ tr,
    Flat.exec lctx₁.ctx fuel₁ s fst₁ = out₁ ∧
    Flat.exec lctx₂.ctx fuel₂ s fst₂ = out₂ ∧
    Flat.Stmt.leak lctx₁ fuel₁ s fst₁ = some tr ∧
    Flat.Stmt.leak lctx₂ fuel₂ s fst₂ = some tr

/-- `Flat.exec` is deterministic for non-`outOfFuel` outcomes. -/
public theorem exec_det {w : Nat} {ctx : Flat.Ctx w} {s : Flat.Stmt} {st : Flat.State w}
    {f₁ f₂ : Nat} {o₁ o₂ : Flat.Outcome w}
    (h₁ : Flat.exec ctx f₁ s st = o₁) (hne₁ : o₁ ≠ .outOfFuel)
    (h₂ : Flat.exec ctx f₂ s st = o₂) (hne₂ : o₂ ≠ .outOfFuel) : o₁ = o₂ := by
  have hm₁ := Flat.exec_fuel_mono ctx f₁ f₂ s st (h₁ ▸ hne₁)
  have hm₂ := Flat.exec_fuel_mono ctx f₂ f₁ s st (h₂ ▸ hne₂)
  rw [Nat.add_comm f₂ f₁] at hm₂
  rw [h₁] at hm₁; rw [h₂] at hm₂; rw [← hm₁, hm₂]

public theorem PairReaches.of_leakFree {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (hlf : stmtLeakFree s = true)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁') (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' := by
  obtain ⟨f₁, h₁⟩ := r₁
  obtain ⟨f₂, h₂⟩ := r₂
  exact ⟨f₁, f₂, [], h₁, h₂,
    Stmt.leak_of_leakFree lctx₁ f₁ s fst₁ hlf (by simp [h₁]) (by simp [h₁]),
    Stmt.leak_of_leakFree lctx₂ f₂ s fst₂ hlf (by simp [h₂]) (by simp [h₂])⟩

public theorem PairEnds.of_leakFree {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64} (hlf : stmtLeakFree s = true)
    (hne₁ : out₁ ≠ .outOfFuel) (hns₁ : out₁ ≠ .stuck)
    (hne₂ : out₂ ≠ .outOfFuel) (hns₂ : out₂ ≠ .stuck)
    (e₁ : ∃ f₁, Flat.exec lctx₁.ctx f₁ s fst₁ = out₁)
    (e₂ : ∃ f₂, Flat.exec lctx₂.ctx f₂ s fst₂ = out₂) :
    PairEnds lctx₁ lctx₂ s fst₁ fst₂ out₁ out₂ := by
  obtain ⟨f₁, h₁⟩ := e₁
  obtain ⟨f₂, h₂⟩ := e₂
  exact ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, [], h₁, h₂,
    Stmt.leak_of_leakFree lctx₁ f₁ s fst₁ hlf (h₁ ▸ hne₁) (h₁ ▸ hns₁),
    Stmt.leak_of_leakFree lctx₂ f₂ s fst₂ hlf (h₂ ▸ hne₂) (h₂ ▸ hns₂)⟩

public theorem PairReaches.skip {lctx₁ lctx₂ : Flat.LeakCtx 64} (fst₁ fst₂ : Flat.State 64) :
    PairReaches lctx₁ lctx₂ .skip fst₁ fst₂ fst₁ fst₂ :=
  .of_leakFree rfl (Reaches.skip fst₁) (Reaches.skip fst₂)

public theorem PairReaches.seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {a b : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ out₁ out₂ : Flat.State 64}
    (ha : PairReaches lctx₁ lctx₂ a fst₁ fst₂ mid₁ mid₂)
    (hb : PairReaches lctx₁ lctx₂ b mid₁ mid₂ out₁ out₂) :
    PairReaches lctx₁ lctx₂ (.seq a b) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨fa₁, fa₂, ta, ea₁, ea₂, la₁, la₂⟩ := ha
  obtain ⟨fb₁, fb₂, tb, eb₁, eb₂, lb₁, lb₂⟩ := hb
  refine ⟨max fa₁ fb₁ + 1, max fa₂ fb₂ + 1, ta ++ tb, ?_, ?_, ?_, ?_⟩
  · exact exec_seq_normal ea₁ eb₁ (by simp)
  · exact exec_seq_normal ea₂ eb₂ (by simp)
  · exact Flat.Stmt.leak_seq_normal ea₁ la₁ lb₁
  · exact Flat.Stmt.leak_seq_normal ea₂ la₂ lb₂

public theorem PairReaches.seqs_cons {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {ss : List Flat.Stmt} {fst₁ fst₂ mid₁ mid₂ out₁ out₂ : Flat.State 64}
    (h1 : PairReaches lctx₁ lctx₂ s fst₁ fst₂ mid₁ mid₂)
    (h2 : PairReaches lctx₁ lctx₂ (seqs ss) mid₁ mid₂ out₁ out₂) :
    PairReaches lctx₁ lctx₂ (seqs (s :: ss)) fst₁ fst₂ out₁ out₂ := by
  cases ss with
  | nil =>
    obtain ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h2
    have heq₁ : mid₁ = out₁ := by
      cases f₁ with | zero => simp [seqs, Flat.exec] at e₁ | succ _ => simp [seqs, Flat.exec, Flat.execSimple] at e₁; exact e₁
    have heq₂ : mid₂ = out₂ := by
      cases f₂ with | zero => simp [seqs, Flat.exec] at e₂ | succ _ => simp [seqs, Flat.exec, Flat.execSimple] at e₂; exact e₂
    subst heq₁ heq₂; exact h1
  | cons y ys => exact PairReaches.seq h1 h2
public theorem PairReaches.seqs_of_list {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {P : Flat.State 64 → Flat.State 64 → Prop}
    {xs : List Flat.Stmt} {fst₁ fst₂ : Flat.State 64}
    (hp : P fst₁ fst₂)
    (hstep : ∀ s ∈ xs, ∀ s₁ s₂, P s₁ s₂ →
      ∃ s₁' s₂', PairReaches lctx₁ lctx₂ s s₁ s₂ s₁' s₂' ∧ P s₁' s₂') :
    ∃ fst₁' fst₂', PairReaches lctx₁ lctx₂ (seqs xs) fst₁ fst₂ fst₁' fst₂' ∧ P fst₁' fst₂' := by
  induction xs generalizing fst₁ fst₂ with
  | nil => exact ⟨fst₁, fst₂, PairReaches.skip fst₁ fst₂, hp⟩
  | cons x xs ih =>
    obtain ⟨m₁, m₂, hx, hm⟩ := hstep x (by simp) fst₁ fst₂ hp
    obtain ⟨f₁, f₂, hxs, hf⟩ := ih hm (fun s hs => hstep s (by simp [hs]))
    exact ⟨f₁, f₂, PairReaches.seqs_cons hx hxs, hf⟩

public theorem PairReaches.ends {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (h : PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂') :
    PairEnds lctx₁ lctx₂ s fst₁ fst₂ (.normal fst₁') (.normal fst₂') := by
  obtain ⟨f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h
  exact ⟨by simp, by simp, by simp, by simp, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩

/-- If `a` reaches `mid`, then `Ends` on `.seq a b` from `fst` implies `Ends` on `b` from `mid`. -/
public theorem Ends.seq_of_reaches {ctx : Flat.Ctx 64} {a b : Flat.Stmt}
    {fst mid : Flat.State 64} {out : Flat.Outcome 64}
    (ha : Reaches ctx a fst mid) (hab : Ends ctx (.seq a b) fst out) :
    Ends ctx b mid out := by
  obtain ⟨fa, ea⟩ := ha
  obtain ⟨hne, f, ef⟩ := hab
  cases f with
  | zero => simp [Flat.exec] at ef; exact absurd ef.symm hne
  | succ f' =>
    simp only [Flat.exec] at ef
    cases hf' : Flat.exec ctx f' a fst with
    | normal mid' =>
      rw [hf'] at ef
      have hmid := Flat.Outcome.normal.inj (exec_det hf' (by simp) ea (by simp))
      subst hmid; exact ⟨hne, f', ef⟩
    | outOfFuel => rw [hf'] at ef; exact absurd ef.symm hne
    | ret _ _ | branch _ _ | stuck =>
      have := exec_det hf' (by simp) ea (by simp)
      cases this

public theorem PairEnds.seq_normal {lctx₁ lctx₂ : Flat.LeakCtx 64} {a b : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (ha : PairReaches lctx₁ lctx₂ a fst₁ fst₂ mid₁ mid₂)
    (hb : PairEnds lctx₁ lctx₂ b mid₁ mid₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.seq a b) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨fa₁, fa₂, ta, ea₁, ea₂, la₁, la₂⟩ := ha
  obtain ⟨hne₁, hns₁, hne₂, hns₂, fb₁, fb₂, tb, eb₁, eb₂, lb₁, lb₂⟩ := hb
  refine ⟨hne₁, hns₁, hne₂, hns₂, max fa₁ fb₁ + 1, max fa₂ fb₂ + 1, ta ++ tb, ?_, ?_, ?_, ?_⟩
  · exact exec_seq_normal ea₁ eb₁ hne₁
  · exact exec_seq_normal ea₂ eb₂ hne₂
  · exact Flat.Stmt.leak_seq_normal ea₁ la₁ lb₁
  · exact Flat.Stmt.leak_seq_normal ea₂ la₂ lb₂

public theorem PairEnds.seq_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} {a b : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (ha : PairEnds lctx₁ lctx₂ a fst₁ fst₂ out₁ out₂)
    (hstop₁ : (∃ d s', out₁ = .branch d s') ∨ (∃ vs s', out₁ = .ret vs s'))
    (hstop₂ : (∃ d s', out₂ = .branch d s') ∨ (∃ vs s', out₂ = .ret vs s')) :
    PairEnds lctx₁ lctx₂ (.seq a b) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := ha
  refine ⟨hne₁, hns₁, hne₂, hns₂, f₁ + 1, f₂ + 1, tr, ?_, ?_, ?_, ?_⟩
  · exact exec_seq_stop e₁ (by rcases hstop₁ with ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp)
  · exact exec_seq_stop e₂ (by rcases hstop₂ with ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp)
  · exact Flat.Stmt.leak_seq_stop e₁ hstop₁ l₁
  · exact Flat.Stmt.leak_seq_stop e₂ hstop₂ l₂

public theorem PairEnds.seqs_cons {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {ss : List Flat.Stmt} {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (h1 : PairReaches lctx₁ lctx₂ s fst₁ fst₂ mid₁ mid₂)
    (h2 : PairEnds lctx₁ lctx₂ (seqs ss) mid₁ mid₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (seqs (s :: ss)) fst₁ fst₂ out₁ out₂ := by
  cases ss with
  | nil =>
    obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h2
    cases f₁ with | zero => exact absurd e₁.symm hne₁ | succ _ =>
    cases f₂ with | zero => exact absurd e₂.symm hne₂ | succ _ =>
    simp only [seqs, Flat.exec, Flat.execSimple] at e₁ e₂
    obtain rfl : out₁ = .normal mid₁ := e₁.symm
    obtain rfl : out₂ = .normal mid₂ := e₂.symm
    exact h1.ends
  | cons _ _ => exact PairEnds.seq_normal h1 h2

public theorem PairEnds.ite_true {lctx₁ lctx₂ : Flat.LeakCtx 64} {cond : Flat.Operand}
    {t e : Flat.Stmt} {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hz₁ : cond.eval fst₁.frame ≠ 0) (hz₂ : cond.eval fst₂.frame ≠ 0)
    (ht : PairEnds lctx₁ lctx₂ t fst₁ fst₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.ite cond t e) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := ht
  refine ⟨hne₁, hns₁, hne₂, hns₂, f₁ + 1, f₂ + 1, .branch true :: tr, ?_, ?_, ?_, ?_⟩
  · simp [Flat.exec, show cond.eval fst₁.frame ≠ 0#64 from hz₁, e₁]
  · simp [Flat.exec, show cond.eval fst₂.frame ≠ 0#64 from hz₂, e₂]
  · exact Flat.Stmt.leak_ite_true hz₁ l₁
  · exact Flat.Stmt.leak_ite_true hz₂ l₂

public theorem PairEnds.ite_false {lctx₁ lctx₂ : Flat.LeakCtx 64} {cond : Flat.Operand}
    {t e : Flat.Stmt} {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hz₁ : cond.eval fst₁.frame = 0) (hz₂ : cond.eval fst₂.frame = 0)
    (he : PairEnds lctx₁ lctx₂ e fst₁ fst₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.ite cond t e) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := he
  refine ⟨hne₁, hns₁, hne₂, hns₂, f₁ + 1, f₂ + 1, .branch false :: tr, ?_, ?_, ?_, ?_⟩
  · simp [Flat.exec, show cond.eval fst₁.frame = 0#64 from hz₁, e₁]
  · simp [Flat.exec, show cond.eval fst₂.frame = 0#64 from hz₂, e₂]
  · exact Flat.Stmt.leak_ite_false hz₁ l₁
  · exact Flat.Stmt.leak_ite_false hz₂ l₂

@[expose] public def blockOutcome {w : Nat} : Flat.Outcome w → Flat.Outcome w
  | .branch 0 s => .normal s
  | .branch (d + 1) s => .branch d s
  | o => o

public theorem PairEnds.block {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (h : PairEnds lctx₁ lctx₂ body fst₁ fst₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.block body) fst₁ fst₂ (blockOutcome out₁) (blockOutcome out₂) := by
  obtain ⟨hne₁, hns₁, hne₂, hns₂, f₁, f₂, tr, e₁, e₂, l₁, l₂⟩ := h
  have bne : ∀ {o : Flat.Outcome 64}, o ≠ .outOfFuel → o ≠ .stuck →
      blockOutcome o ≠ .outOfFuel ∧ blockOutcome o ≠ .stuck := fun {o} h1 h2 => by
    cases o with | branch d _ => cases d <;> simp [blockOutcome] | _ => simp_all [blockOutcome]
  obtain ⟨bo₁, bs₁⟩ := bne hne₁ hns₁
  obtain ⟨bo₂, bs₂⟩ := bne hne₂ hns₂
  refine ⟨bo₁, bs₁, bo₂, bs₂, f₁ + 1, f₂ + 1, tr, ?_, ?_, l₁, l₂⟩
  · simp only [Flat.exec, e₁]; cases out₁ with | branch d _ => cases d <;> rfl | _ => rfl
  · simp only [Flat.exec, e₂]; cases out₂ with | branch d _ => cases d <;> rfl | _ => rfl

public theorem PairEnds.loop_step {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} {out₁ out₂ : Flat.Outcome 64}
    (hb : PairEnds lctx₁ lctx₂ body fst₁ fst₂ (.branch 0 mid₁) (.branch 0 mid₂))
    (hrest : PairEnds lctx₁ lctx₂ (.loop body) mid₁ mid₂ out₁ out₂) :
    PairEnds lctx₁ lctx₂ (.loop body) fst₁ fst₂ out₁ out₂ := by
  obtain ⟨_, _, _, _, fb₁, fb₂, tb, eb₁, eb₂, lb₁, lb₂⟩ := hb
  obtain ⟨hne₁, hns₁, hne₂, hns₂, fr₁, fr₂, tr, er₁, er₂, lr₁, lr₂⟩ := hrest
  refine ⟨hne₁, hns₁, hne₂, hns₂, max fb₁ fr₁ + 1, max fb₂ fr₂ + 1, tb ++ tr, ?_, ?_, ?_, ?_⟩
  · have hne : Flat.exec lctx₁.ctx fb₁ body fst₁ ≠ .outOfFuel := by simp [eb₁]
    have hm₁ := Flat.exec_fuel_mono lctx₁.ctx fb₁ (max fb₁ fr₁ - fb₁) body fst₁ hne
    have hm₂ := Flat.exec_fuel_mono lctx₁.ctx fr₁ (max fb₁ fr₁ - fr₁) (.loop body) mid₁ (er₁ ▸ hne₁)
    rw [Nat.add_sub_cancel' (Nat.le_max_left _ _)] at hm₁
    rw [Nat.add_sub_cancel' (Nat.le_max_right _ _)] at hm₂
    simp [Flat.exec, eb₁] at hm₁; simp [Flat.exec, hm₁, er₁] at hm₂ ⊢; exact hm₂
  · have hne : Flat.exec lctx₂.ctx fb₂ body fst₂ ≠ .outOfFuel := by simp [eb₂]
    have hm₁ := Flat.exec_fuel_mono lctx₂.ctx fb₂ (max fb₂ fr₂ - fb₂) body fst₂ hne
    have hm₂ := Flat.exec_fuel_mono lctx₂.ctx fr₂ (max fb₂ fr₂ - fr₂) (.loop body) mid₂ (er₂ ▸ hne₂)
    rw [Nat.add_sub_cancel' (Nat.le_max_left _ _)] at hm₁
    rw [Nat.add_sub_cancel' (Nat.le_max_right _ _)] at hm₂
    simp [Flat.exec, eb₂] at hm₁; simp [Flat.exec, hm₁, er₂] at hm₂ ⊢; exact hm₂
  · exact Flat.Stmt.leak_loop_step eb₁ lb₁ lr₁
  · exact Flat.Stmt.leak_loop_step eb₂ lb₂ lr₂

public theorem PairReaches.load_of_reaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {dst : Nat}
    {w : Flat.Width} {base : Flat.Operand} {off : Nat} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hbase : base.eval fst₁.frame = base.eval fst₂.frame)
    (r₁ : Reaches lctx₁.ctx (.load dst w base off) fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx (.load dst w base off) fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ (.load dst w base off) fst₁ fst₂ fst₁' fst₂' := by
  obtain ⟨f₁, e₁⟩ := r₁
  obtain ⟨f₂, e₂⟩ := r₂
  cases f₁ with | zero => simp [Flat.exec] at e₁ | succ n₁ =>
  cases f₂ with | zero => simp [Flat.exec] at e₂ | succ n₂ =>
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  cases hv₁ : loadWord 64 fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) with
  | none => simp [hv₁] at e₁
  | some v₁ =>
  cases hv₂ : loadWord 64 fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off) with
  | none => simp [hv₂] at e₂
  | some v₂ =>
  simp only [hv₁] at e₁; simp only [hv₂] at e₂
  refine ⟨n₁ + 1, n₂ + 1, [.load (effectiveAddr (base.eval fst₁.frame) off) w], ?_, ?_, ?_, ?_⟩
  · simp [Flat.exec, Flat.execSimple, hv₁, e₁]
  · simp [Flat.exec, Flat.execSimple, hv₂, e₂]
  · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv₁]
  · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv₂, hbase]

public theorem PairReaches.store_of_reaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {w : Flat.Width}
    {base : Flat.Operand} {off : Nat} {src : Flat.Operand} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hbase : base.eval fst₁.frame = base.eval fst₂.frame)
    (r₁ : Reaches lctx₁.ctx (.store w base off src) fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx (.store w base off src) fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ (.store w base off src) fst₁ fst₂ fst₁' fst₂' := by
  obtain ⟨f₁, e₁⟩ := r₁
  obtain ⟨f₂, e₂⟩ := r₂
  cases f₁ with | zero => simp [Flat.exec] at e₁ | succ n₁ =>
  cases f₂ with | zero => simp [Flat.exec] at e₂ | succ n₂ =>
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  cases hm₁ : storeWord fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) (src.eval fst₁.frame) with
  | none => simp [hm₁] at e₁
  | some m₁ =>
  cases hm₂ : storeWord fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off) (src.eval fst₂.frame) with
  | none => simp [hm₂] at e₂
  | some m₂ =>
  simp only [hm₁] at e₁; simp only [hm₂] at e₂
  refine ⟨n₁ + 1, n₂ + 1, [.store (effectiveAddr (base.eval fst₁.frame) off) w], ?_, ?_, ?_, ?_⟩
  · simp [Flat.exec, Flat.execSimple, hm₁, e₁]
  · simp [Flat.exec, Flat.execSimple, hm₂, e₂]
  · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hm₁]
  · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hm₂, hbase]

public theorem PairReaches.bin_of_reaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {dst : Nat}
    {op : Flat.BinOp} {lhs rhs : Flat.Operand} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hop : op.isVarLatency = true →
      lhs.eval fst₁.frame = lhs.eval fst₂.frame ∧ rhs.eval fst₁.frame = rhs.eval fst₂.frame)
    (r₁ : Reaches lctx₁.ctx (.bin dst op lhs rhs) fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx (.bin dst op lhs rhs) fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ (.bin dst op lhs rhs) fst₁ fst₂ fst₁' fst₂' := by
  by_cases hvar : op.isVarLatency = true
  · obtain ⟨hl, hr⟩ := hop hvar
    obtain ⟨f₁, e₁⟩ := r₁
    obtain ⟨f₂, e₂⟩ := r₂
    cases f₁ with | zero => simp [Flat.exec] at e₁ | succ n₁ =>
    cases f₂ with | zero => simp [Flat.exec] at e₂ | succ n₂ =>
    refine ⟨n₁ + 1, n₂ + 1, [.varOp op (lhs.eval fst₁.frame).toNat (rhs.eval fst₁.frame).toNat],
      e₁, e₂, ?_, ?_⟩
    · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hvar]
    · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hvar, hl, hr]
  · exact .of_leakFree (by simp [stmtLeakFree, hvar]) r₁ r₂

/-- Whether an operand only reads slots in `pub`. -/
@[expose] public def Operand.readsIn (pub : Nat → Bool) : Flat.Operand → Bool
  | .imm _ => true
  | .slot k => pub k

/-- If an operand only reads slots in `pub` and `fst₁`, `fst₂` agree on `pub`, it evaluates
equally. -/
public theorem Operand.eval_eq_of_readsIn {w : Nat} {pub : Nat → Bool} {op : Flat.Operand}
    {fr₁ fr₂ : Flat.Frame w} (h : Operand.readsIn pub op = true)
    (hagree : ∀ k, pub k = true → fr₁.slots k = fr₂.slots k) :
    op.eval fr₁ = op.eval fr₂ := by
  cases op with
  | imm _ => rfl
  | slot k => exact hagree k h

/-- Whether a straight-line `Flat.Stmt` (no `ite`, `block`, `loop`, `call`, `syscall`) never
writes any slot in `pub`, and every `load`/`store` base address and variable-latency `bin`
operand only reads slots in `pub`. -/
@[expose] public def stmtPubAddrs (pub : Nat → Bool) : Flat.Stmt → Bool
  | .skip | .tick _ | .br _ | .ret _ => true
  | .mov dst _ | .frameAddr dst _ => !pub dst
  | .bin dst op lhs rhs =>
    !pub dst && (!op.isVarLatency || (Operand.readsIn pub lhs && Operand.readsIn pub rhs))
  | .load dst _ base _ => !pub dst && Operand.readsIn pub base
  | .store _ base _ _ => Operand.readsIn pub base
  | .seq a b => stmtPubAddrs pub a && stmtPubAddrs pub b
  | _ => false

/-- If `Reaches ctx (.seq a b) st out`, then `a` reaches some `mid` and `b` reaches `out`. -/
public theorem Reaches.seq_inv {w : Nat} {ctx : Flat.Ctx w} {a b : Flat.Stmt}
    {st out : Flat.State w} (h : Reaches ctx (.seq a b) st out) :
    ∃ mid, Reaches ctx a st mid ∧ Reaches ctx b mid out := by
  obtain ⟨f, hf⟩ := h
  cases f with
  | zero => simp [Flat.exec] at hf
  | succ n =>
    simp only [Flat.exec] at hf
    cases ha : Flat.exec ctx n a st <;> simp [ha] at hf
    exact ⟨_, ⟨n, ha⟩, ⟨n, hf⟩⟩

/-- Executing a `stmtPubAddrs pub s` statement preserves all slots in `pub` and `dataAddr`. -/
public theorem Reaches.pub_preserved {w : Nat} {ctx : Flat.Ctx w} {pub : Nat → Bool}
    {s : Flat.Stmt} {st st' : Flat.State w} (hs : stmtPubAddrs pub s = true)
    (hr : Reaches ctx s st st') :
    (∀ k, pub k = true → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr := by
  induction s generalizing st st' with
  | skip | tick _ =>
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp [Flat.exec, Flat.execSimple] at hf; subst hf; exact ⟨fun _ _ => rfl, rfl⟩
  | mov dst _ | frameAddr dst _ =>
    have hne : pub dst = false := by simpa [stmtPubAddrs] using hs
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp [Flat.exec, Flat.execSimple] at hf; subst hf
    exact ⟨fun k hk => by simp [Flat.Frame.set, show k ≠ dst by intro he; subst he; simp [hk] at hne], rfl⟩
  | bin dst op lhs rhs =>
    have hne : pub dst = false := by
      simp only [stmtPubAddrs, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp [Flat.exec, Flat.execSimple] at hf; subst hf
    exact ⟨fun k hk => by simp [Flat.Frame.set, show k ≠ dst by intro he; subst he; simp [hk] at hne], rfl⟩
  | load dst _ _ _ =>
    have hne : pub dst = false := by
      simp only [stmtPubAddrs, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp only [Flat.exec, Flat.execSimple] at hf
    split at hf; · cases hf
    simp at hf; subst hf
    exact ⟨fun k hk => by simp [Flat.Frame.set, show k ≠ dst by intro he; subst he; simp [hk] at hne], rfl⟩
  | store _ _ _ _ =>
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp only [Flat.exec, Flat.execSimple] at hf
    split at hf; · cases hf
    simp at hf; subst hf; exact ⟨fun _ _ => rfl, rfl⟩
  | seq a b iha ihb =>
    simp only [stmtPubAddrs, Bool.and_eq_true] at hs
    obtain ⟨mid, ra, rb⟩ := Reaches.seq_inv hr
    obtain ⟨sa, da⟩ := iha hs.1 ra
    obtain ⟨sb, db⟩ := ihb hs.2 rb
    exact ⟨fun k hk => (sb k hk).trans (sa k hk), db.trans da⟩
  | br _ | ret _ | ite _ _ _ | block _ | loop _ | call _ _ _ _ | syscall _ _ =>
    obtain ⟨f, hf⟩ := hr
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp [stmtPubAddrs, Flat.exec, Flat.execSimple] at hs hf

/-- Any two `Reaches` executions of a `stmtPubAddrs pub s` statement from states agreeing on `pub`
have `PairReaches`. -/
public theorem PairReaches.of_pubAddrs {lctx₁ lctx₂ : Flat.LeakCtx 64} (pub : Nat → Bool)
    {s : Flat.Stmt} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (hs : stmtPubAddrs pub s = true)
    (hagree : ∀ k, pub k = true → fst₁.frame.slots k = fst₂.frame.slots k)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁')
    (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    PairReaches lctx₁ lctx₂ s fst₁ fst₂ fst₁' fst₂' := by
  induction s generalizing fst₁ fst₂ fst₁' fst₂' with
  | skip | tick _ | mov _ _ | frameAddr _ _ =>
    exact .of_leakFree rfl r₁ r₂
  | bin dst op lhs rhs =>
    simp only [stmtPubAddrs, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hs
    refine .bin_of_reaches (fun hvar => ?_) r₁ r₂
    rcases hs.2 with h1 | h2
    · rw [hvar] at h1; cases h1
    · exact ⟨Operand.eval_eq_of_readsIn h2.1 hagree, Operand.eval_eq_of_readsIn h2.2 hagree⟩
  | load dst w base off =>
    simp only [stmtPubAddrs, Bool.and_eq_true] at hs
    exact .load_of_reaches (Operand.eval_eq_of_readsIn hs.2 hagree) r₁ r₂
  | store w base off src =>
    exact .store_of_reaches (Operand.eval_eq_of_readsIn hs hagree) r₁ r₂
  | seq a b iha ihb =>
    simp only [stmtPubAddrs, Bool.and_eq_true] at hs
    obtain ⟨m₁, r₁a, r₁b⟩ := Reaches.seq_inv r₁
    obtain ⟨m₂, r₂a, r₂b⟩ := Reaches.seq_inv r₂
    have pa := iha hs.1 hagree r₁a r₂a
    have ⟨s₁, _⟩ := Reaches.pub_preserved hs.1 r₁a
    have ⟨s₂, _⟩ := Reaches.pub_preserved hs.1 r₂a
    have hagree' : ∀ k, pub k = true → m₁.frame.slots k = m₂.frame.slots k := fun k hk => by
      rw [s₁ k hk, s₂ k hk]; exact hagree k hk
    exact PairReaches.seq pa (ihb hs.2 hagree' r₁b r₂b)
  | br _ | ret _ | ite _ _ _ | block _ | loop _ | call _ _ _ _ | syscall _ _ =>
    obtain ⟨f, hf⟩ := r₁
    cases f with | zero => simp [Flat.exec] at hf | succ n =>
    simp [stmtPubAddrs, Flat.exec, Flat.execSimple] at hs hf

/-! ## Callee leakage assumptions and the paired invariant -/

/-- Assumptions on the `fnLeak` traces of callees for `lowerFn_ct_sound`. -/
public structure FlatCalleesLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (e : Exp) : Prop where
  /-- every called Millipede function emits identical `fnLeak` traces on secret-equivalent inputs -/
  fns :
    ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
      ∀ (w₁ w₂ : World) (vals₁ vals₂ : List Val) (words₁ words₂ : List (Word 64))
        (mem₁ mem₂ : Memory) (conv : Convention) (paramTrees : List LabelTree)
        (slices : List Bool),
        Convention.ofSig .w64 sig = .ok conv →
        paramTrees.length = sig.params.length →
        slices.length ≤ sig.params.length →
        (∀ own, lctx₁.labels (.fn sym) = some own →
          ∃ inst, paramTrees = own.paramTreesList.map (·.at inst) ∧ slices = own.slices) →
        (lctx₁.labels (.fn sym) = none →
          paramTrees = sig.params.map (fun _ => .leaf false) ∧
          slices = sig.params.map (fun _ => false)) →
        PublicAgree paramTrees vals₁ vals₂ →
        ShapeAgree slices vals₁ vals₂ →
        publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂ →
        (argsView .w64 mem₁ conv.params sig.params vals₁
          (Lower.paramWords conv (words₁.map (·.toNat)))).represents = true →
        (argsView .w64 mem₂ conv.params sig.params vals₂
          (Lower.paramWords conv (words₂.map (·.toNat)))).represents = true →
        lctx₁.fnLeak sym w₁ words₁ mem₁ = lctx₂.fnLeak sym w₂ words₂ mem₂ ∧
          lctx₁.fnLeak sym w₁ words₁ mem₁ ≠ none

/-- Reference and slice cells in `cells` hold identical target paths and slice bounds in `st₁`
and `st₂`. -/
@[expose] public def RefAgree (cells : List LabelCheck.Cell) (st₁ st₂ : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true → st₁.cells[idx]? = st₂.cells[idx]?

/-- The paired invariant connecting two Core states and their lowered Flat states during
constant-time execution. -/
public structure CtInv (run₁ run₂ : Lower.Sim.Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (cells : List LabelCheck.Cell) (scope : Lower.Scope) (alloc : Alloc)
    (st₁ st₂ : Core.State) (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- first simulation invariant -/
  inv₁ : Inv run₁ scope alloc st₁ fst₁
  /-- second simulation invariant -/
  inv₂ : Inv run₂ scope alloc st₂ fst₂
  /-- Core label noninterference relation -/
  rel : LabelSound.Rel lctx₁.labels cells st₁ st₂
  /-- all reference and slice cells agree -/
  refAgree : RefAgree cells st₁ st₂
  /-- both `LeakCtx`s share the same label map -/
  hsl : lctx₁.labels = lctx₂.labels
  /-- first Flat context matches -/
  ctx₁ : run₁.flat = lctx₁.ctx
  /-- second Flat context matches -/
  ctx₂ : run₂.flat = lctx₂.ctx
  /-- both Flat runs have the same data block base address -/
  dataAddrEq : fst₁.frame.dataAddr = fst₂.frame.dataAddr
  /-- both Flat runs have the same hidden result buffer address -/
  hiddenEq : run₁.hidden = run₂.hidden
  /-- both Flat runs have the same target cells -/
  targetsEq : run₁.targets = run₂.targets
  /-- both Flat runs have the same free-stack predicate -/
  freeEq : run₁.free = run₂.free

/-- `CtInv` is preserved across `OnlyFresh` and `Alloc.Grows`. -/
public theorem CtInv.fresh {run₁ run₂ : Lower.Sim.Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc after : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (of₁ : OnlyFresh alloc fst₁ fst₁') (of₂ : OnlyFresh alloc fst₂ fst₂')
    (hg : alloc.Grows after) :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope after st₁ st₂ fst₁' fst₂' :=
  { inv₁ := (of₁.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg)
    inv₂ := (of₂.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg)
    rel := ct.rel
    refAgree := ct.refAgree
    hsl := ct.hsl
    ctx₁ := ct.ctx₁
    ctx₂ := ct.ctx₂
    dataAddrEq := by rw [of₁.dataAddr, of₂.dataAddr, ct.dataAddrEq]
    hiddenEq := ct.hiddenEq
    targetsEq := ct.targetsEq
    freeEq := ct.freeEq }

end Millipede.LowerCt

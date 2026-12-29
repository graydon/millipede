module

public import Millipede.Backend.FlatLeakage
public import Millipede.Compile.CtSound
public import Millipede.Compile.LowerSim

/-!
# Base abstractions and `SafeFlat` information-flow logic for constant-time lowering
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat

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

/-- If `retryBody` succeeds, `f` succeeds at `retryLetTree`. -/
public theorem retryLetTree_ok {f : LabelTree → Result Out} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody f n t = .ok o → f (retryLetTree f n t) = .ok o
  | 0, t, _, h => by
    simp only [retryBody, retryLetTree, unbind] at h ⊢
    cases hf : f t with
    | ok _ => simp_all
    | error e =>
      cases e with
      | refuse _ => simp [hf] at h
      | raise i _ _ => cases i <;> simp [hf, LabelCheck.refuse] at h
  | n + 1, t, _, h => by
    simp only [retryBody, retryLetTree] at h ⊢
    cases hf : f t with
    | ok _ => simp only [hf, unbind, Except.ok.injEq] at h; exact h ▸ hf
    | error e =>
      cases e with
      | refuse _ => simp [hf, unbind] at h
      | raise i sel need =>
        cases i with
        | succ _ => simp [hf, unbind] at h
        | zero =>
          simp only [hf] at h ⊢
          cases hd : LabelTree.decEq (t.raiseAt sel need) t with
          | isTrue _ => simp [hd, LabelCheck.refuse] at h
          | isFalse hne => simp [hd, hne] at h ⊢; exact retryLetTree_ok h

mutual
/-- Extra constant-time checks required for `lower` to preserve leakage traces. -/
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

@[expose] public def ctLowerOkArms (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell)
    (pc : Bool) : ExpList → Bool
  | .nil => true
  | .cons arm rest => ctLowerOk scope cells pc arm && ctLowerOkArms scope cells pc rest
end

/-- Extra constant-time lowering check for a function across all label instantiations. -/
@[expose] public def ctLowerFnOk (labels : Callee → Option FnLabels) (f : Core.Fn)
    (own : FnLabels) : Bool :=
  (LabelCheck.instantiations own.vars).all fun inst =>
    let iv := fun v => inst.getD v false
    ctLowerOk ⟨labels, own.resTree.at iv⟩
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body

/-! ## Leakage equivalence `SameLeak` and combinators -/

/-- Two Flat runs of `s` emit the same leakage trace at some fuels. -/
@[expose] public def SameLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (s : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop :=
  ∃ f₁ f₂ tr,
    Flat.Stmt.leak lctx₁ f₁ s fst₁ = some tr ∧ Flat.Stmt.leak lctx₂ f₂ s fst₂ = some tr

private theorem exec_det {w : Nat} {ctx : Flat.Ctx w} {s : Flat.Stmt} {st : Flat.State w}
    {f₁ f₂ : Nat} {o₁ o₂ : Flat.Outcome w}
    (h₁ : Flat.exec ctx f₁ s st = o₁) (hne₁ : o₁ ≠ .outOfFuel)
    (h₂ : Flat.exec ctx f₂ s st = o₂) (hne₂ : o₂ ≠ .outOfFuel) : o₁ = o₂ :=
  (Flat.exec_fuel_le (Nat.le_max_left f₁ f₂) h₁ hne₁).symm.trans
    (Flat.exec_fuel_le (Nat.le_max_right f₁ f₂) h₂ hne₂)

public theorem reaches_det {ctx₁ ctx₂ : Flat.Ctx 64} {s : Flat.Stmt}
    {fst fst' fst'' : Flat.State 64} (hctx : ctx₁ = ctx₂)
    (r₁ : Reaches ctx₁ s fst fst') (r₂ : Reaches ctx₂ s fst fst'') : fst' = fst'' := by
  subst hctx; exact Flat.Outcome.normal.inj (exec_det r₁.choose_spec (by simp) r₂.choose_spec (by simp))

private theorem exec_pos {w : Nat} {ctx : Flat.Ctx w} {f : Nat} {s : Flat.Stmt}
    {st : Flat.State w} {o : Flat.Outcome w}
    (h : Flat.exec ctx f s st = o) (hne : o ≠ .outOfFuel) : ∃ n, f = n + 1 := by
  cases f with | zero => simp [Flat.exec] at h; exact absurd h.symm hne | succ n => exact ⟨n, rfl⟩

public theorem Reaches.seq_inv {w : Nat} {ctx : Flat.Ctx w} {a b : Flat.Stmt}
    {st out : Flat.State w} (h : Reaches ctx (.seq a b) st out) :
    ∃ mid, Reaches ctx a st mid ∧ Reaches ctx b mid out := by
  obtain ⟨f, hf⟩ := h; obtain ⟨n, rfl⟩ := exec_pos hf (by simp)
  simp only [Flat.exec] at hf; cases ha : Flat.exec ctx n a st <;> simp [ha] at hf
  exact ⟨_, ⟨n, ha⟩, ⟨n, hf⟩⟩

public theorem exec_seq_not_stuck {ctx : Flat.Ctx 64} {a b : Flat.Stmt}
    {st mid : Flat.State 64} {f : Nat} {o : Flat.Outcome 64}
    (he : Flat.exec ctx f (.seq a b) st = o) (hne : o ≠ .outOfFuel) (hns : o ≠ .stuck)
    (ra : Reaches ctx a st mid) : ∃ f', Flat.exec ctx f' b mid = o := by
  obtain ⟨n, rfl⟩ := exec_pos he hne; simp only [Flat.exec] at he
  cases ha : Flat.exec ctx n a st with
  | normal m => rw [ha] at he; obtain rfl := reaches_det rfl ⟨n, ha⟩ ra; exact ⟨n, he⟩
  | outOfFuel => exact absurd (ha ▸ he).symm hne
  | stuck => exact absurd (ha ▸ he).symm hns
  | branch _ _ | ret _ _ => cases exec_det ha (by simp) ra.choose_spec (by simp)

section SameLeakOps
variable {lctx₁ lctx₂ : Flat.LeakCtx 64} {s a b body t e : Flat.Stmt} {cond : Flat.Operand}
  {fst₁ fst₂ mid₁ mid₂ : Flat.State 64}

public theorem SameLeak.leak_eq {f₁ f₂ : Nat} {tr₁ tr₂ : Flat.LeakTrace}
    (h : SameLeak lctx₁ lctx₂ s fst₁ fst₂)
    (h₁ : Flat.Stmt.leak lctx₁ f₁ s fst₁ = some tr₁)
    (h₂ : Flat.Stmt.leak lctx₂ f₂ s fst₂ = some tr₂) : tr₁ = tr₂ := by
  obtain ⟨g₁, g₂, _, l₁, l₂⟩ := h
  exact (Option.some.inj ((Flat.Stmt.leak_fuel_le (Nat.le_max_left f₁ g₁) h₁).symm.trans
    (Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ g₁) l₁))).trans
    (Option.some.inj ((Flat.Stmt.leak_fuel_le (Nat.le_max_left g₂ f₂) l₂).symm.trans
      (Flat.Stmt.leak_fuel_le (Nat.le_max_right g₂ f₂) h₂)))

private theorem leak_addCost {w : Nat} (lctx : Flat.LeakCtx w) (d : Nat) :
    ∀ (fuel : Nat) (s : Flat.Stmt) (st : Flat.State w),
      Flat.Stmt.leak lctx fuel s { st with cost := st.cost + d } = Flat.Stmt.leak lctx fuel s st
  | 0, _, _ => rfl
  | fuel + 1, s, st => by
    cases s with
    | seq a b =>
      simp only [Flat.Stmt.leak, exec_addCost, leak_addCost lctx d fuel a st]
      cases Flat.exec lctx.ctx fuel a st <;> cases Flat.Stmt.leak lctx fuel a st <;>
        simp [Flat.Outcome.addCost, leak_addCost lctx d fuel]
    | ite _ _ _ => simp only [Flat.Stmt.leak]; split <;> simp [leak_addCost lctx d fuel]
    | block b => exact leak_addCost lctx d fuel b st
    | loop b =>
      simp only [Flat.Stmt.leak, exec_addCost, leak_addCost lctx d fuel b st]
      cases Flat.exec lctx.ctx fuel b st with
      | branch k _ =>
        cases k <;> cases Flat.Stmt.leak lctx fuel b st <;>
          simp [Flat.Outcome.addCost, leak_addCost lctx d fuel]
      | _ => cases Flat.Stmt.leak lctx fuel b st <;> simp [Flat.Outcome.addCost]
    | _ => rfl

public theorem SameLeak.uncharge {d₁ d₂ : Nat}
    (h : SameLeak lctx₁ lctx₂ s { fst₁ with cost := fst₁.cost + d₁ }
      { fst₂ with cost := fst₂.cost + d₂ }) : SameLeak lctx₁ lctx₂ s fst₁ fst₂ := by
  obtain ⟨f₁, f₂, tr, l₁, l₂⟩ := h
  rw [leak_addCost] at l₁ l₂; exact ⟨f₁, f₂, tr, l₁, l₂⟩

private theorem exec_leak_pair {lctx : Flat.LeakCtx 64} {f₁ f₂ f₃ : Nat} {s₁ s₂ : Flat.Stmt}
    {st mid : Flat.State 64} {o : Flat.Outcome 64} {t₁ t₂ : Flat.LeakTrace}
    (he : Flat.exec lctx.ctx f₁ s₁ st = o) (hne : o ≠ .outOfFuel)
    (hl₁ : Flat.Stmt.leak lctx f₂ s₁ st = some t₁) (hl₂ : Flat.Stmt.leak lctx f₃ s₂ mid = some t₂) :
    let m := max f₁ (max f₂ f₃)
    Flat.exec lctx.ctx m s₁ st = o ∧ Flat.Stmt.leak lctx m s₁ st = some t₁ ∧
      Flat.Stmt.leak lctx m s₂ mid = some t₂ :=
  ⟨Flat.exec_fuel_le (Nat.le_max_left _ _) he hne,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hl₁,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hl₂⟩

public theorem SameLeak.seq_normal
    (r₁ : Reaches lctx₁.ctx a fst₁ mid₁) (r₂ : Reaches lctx₂.ctx a fst₂ mid₂)
    (ha : SameLeak lctx₁ lctx₂ a fst₁ fst₂) (hb : SameLeak lctx₁ lctx₂ b mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.seq a b) fst₁ fst₂ := by
  obtain ⟨f₁, er₁⟩ := r₁; obtain ⟨f₂, er₂⟩ := r₂
  obtain ⟨fa₁, fa₂, ta, la₁, la₂⟩ := ha; obtain ⟨fb₁, fb₂, tb, lb₁, lb₂⟩ := hb
  obtain ⟨e₁, l₁, l₁'⟩ := exec_leak_pair er₁ (by simp) la₁ lb₁
  obtain ⟨e₂, l₂, l₂'⟩ := exec_leak_pair er₂ (by simp) la₂ lb₂
  exact ⟨max f₁ (max fa₁ fb₁) + 1, max f₂ (max fa₂ fb₂) + 1, ta ++ tb,
    by simp [Flat.Stmt.leak, e₁, l₁, l₁'], by simp [Flat.Stmt.leak, e₂, l₂, l₂']⟩

public theorem SameLeak.seq_tail {f₁ f₂ : Flat.State 64}
    (ra₁ : Reaches lctx₁.ctx a fst₁ mid₁) (ra₂ : Reaches lctx₂.ctx a fst₂ mid₂)
    (r₁ : Reaches lctx₁.ctx (.seq a b) fst₁ f₁) (r₂ : Reaches lctx₂.ctx (.seq a b) fst₂ f₂)
    (ha : SameLeak lctx₁ lctx₂ a fst₁ fst₂)
    (hb : Reaches lctx₁.ctx b mid₁ f₁ → Reaches lctx₂.ctx b mid₂ f₂ →
      SameLeak lctx₁ lctx₂ b mid₁ mid₂) : SameLeak lctx₁ lctx₂ (.seq a b) fst₁ fst₂ := by
  obtain ⟨_, rm₁, rb₁⟩ := Reaches.seq_inv r₁; obtain ⟨_, rm₂, rb₂⟩ := Reaches.seq_inv r₂
  exact SameLeak.seq_normal ra₁ ra₂ ha
    (hb (reaches_det rfl rm₁ ra₁ ▸ rb₁) (reaches_det rfl rm₂ ra₂ ▸ rb₂))

public theorem SameLeak.seq_stop {f₁ f₂ : Nat} {o₁ o₂ : Flat.Outcome 64}
    (e₁ : Flat.exec lctx₁.ctx f₁ a fst₁ = o₁) (e₂ : Flat.exec lctx₂.ctx f₂ a fst₂ = o₂)
    (h₁ : (∃ d s', o₁ = .branch d s') ∨ (∃ vs s', o₁ = .ret vs s'))
    (h₂ : (∃ d s', o₂ = .branch d s') ∨ (∃ vs s', o₂ = .ret vs s'))
    (ha : SameLeak lctx₁ lctx₂ a fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.seq a b) fst₁ fst₂ := by
  obtain ⟨fa₁, fa₂, ta, la₁, la₂⟩ := ha
  refine ⟨max f₁ fa₁ + 1, max f₂ fa₂ + 1, ta, ?_, ?_⟩
  · rcases h₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₁ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) la₁]
  · rcases h₂ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₂ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) la₂]

public theorem SameLeak.tick_seq
    (h : SameLeak lctx₁ lctx₂ s { fst₁ with cost := fst₁.cost + 1 }
      { fst₂ with cost := fst₂.cost + 1 }) : SameLeak lctx₁ lctx₂ (.seq (.tick 1) s) fst₁ fst₂ :=
  SameLeak.seq_normal (Reaches.tick fst₁ 1) (Reaches.tick fst₂ 1) ⟨1, 1, [], rfl, rfl⟩ h

public theorem SameLeak.tick_tail {f₁ f₂ : Flat.State 64}
    (r₁ : Reaches lctx₁.ctx (.seq (.tick 1) s) fst₁ f₁)
    (r₂ : Reaches lctx₂.ctx (.seq (.tick 1) s) fst₂ f₂)
    (hs : Reaches lctx₁.ctx s { fst₁ with cost := fst₁.cost + 1 } f₁ →
      Reaches lctx₂.ctx s { fst₂ with cost := fst₂.cost + 1 } f₂ →
      SameLeak lctx₁ lctx₂ s { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ (.seq (.tick 1) s) fst₁ fst₂ :=
  SameLeak.seq_tail (Reaches.tick fst₁ 1) (Reaches.tick fst₂ 1) r₁ r₂ ⟨1, 1, [], rfl, rfl⟩ hs

public theorem SameLeak.mov_seq {dst : Nat} {src : Flat.Operand}
    (h : SameLeak lctx₁ lctx₂ b
      { fst₁ with frame := fst₁.frame.set dst (src.eval fst₁.frame) }
      { fst₂ with frame := fst₂.frame.set dst (src.eval fst₂.frame) }) :
    SameLeak lctx₁ lctx₂ (.seq (.mov dst src) b) fst₁ fst₂ :=
  SameLeak.seq_normal (Reaches.mov fst₁ dst src) (Reaches.mov fst₂ dst src) ⟨1, 1, [], rfl, rfl⟩ h

public theorem SameLeak.bin_nvl_seq {dst : Nat} {op : Flat.BinOp} {lhs rhs : Flat.Operand}
    (hnvl : op.isVarLatency = false)
    (h : SameLeak lctx₁ lctx₂ b
      { fst₁ with frame := fst₁.frame.set dst (op.eval (lhs.eval fst₁.frame) (rhs.eval fst₁.frame)) }
      { fst₂ with frame := fst₂.frame.set dst (op.eval (lhs.eval fst₂.frame) (rhs.eval fst₂.frame)) }) :
    SameLeak lctx₁ lctx₂ (.seq (.bin dst op lhs rhs) b) fst₁ fst₂ :=
  SameLeak.seq_normal (Reaches.bin fst₁ dst op lhs rhs) (Reaches.bin fst₂ dst op lhs rhs)
    ⟨1, 1, [], by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl],
      by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl]⟩ h

public theorem SameLeak.ite_true (hz₁ : cond.eval fst₁.frame ≠ 0) (hz₂ : cond.eval fst₂.frame ≠ 0)
    (ht : SameLeak lctx₁ lctx₂ t fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.ite cond t e) fst₁ fst₂ :=
  let ⟨f₁, f₂, tr, l₁, l₂⟩ := ht
  ⟨f₁ + 1, f₂ + 1, .branch true :: tr,
    by simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz₁, l₁],
    by simp [Flat.Stmt.leak, show cond.eval fst₂.frame ≠ 0#64 from hz₂, l₂]⟩

public theorem SameLeak.ite_false (hz₁ : cond.eval fst₁.frame = 0) (hz₂ : cond.eval fst₂.frame = 0)
    (he : SameLeak lctx₁ lctx₂ e fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.ite cond t e) fst₁ fst₂ :=
  let ⟨f₁, f₂, tr, l₁, l₂⟩ := he
  ⟨f₁ + 1, f₂ + 1, .branch false :: tr,
    by simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz₁, l₁],
    by simp [Flat.Stmt.leak, show cond.eval fst₂.frame = 0#64 from hz₂, l₂]⟩

public theorem SameLeak.block (h : SameLeak lctx₁ lctx₂ body fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.block body) fst₁ fst₂ :=
  let ⟨f₁, f₂, tr, l₁, l₂⟩ := h; ⟨f₁ + 1, f₂ + 1, tr, l₁, l₂⟩

public theorem SameLeak.loop_step {f₁ f₂ : Nat}
    (e₁ : Flat.exec lctx₁.ctx f₁ body fst₁ = .branch 0 mid₁)
    (e₂ : Flat.exec lctx₂.ctx f₂ body fst₂ = .branch 0 mid₂)
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂)
    (hrest : SameLeak lctx₁ lctx₂ (.loop body) mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨fb₁, fb₂, tb, lb₁, lb₂⟩ := hb; obtain ⟨fr₁, fr₂, tr, lr₁, lr₂⟩ := hrest
  obtain ⟨pe₁, pl₁, pl₁'⟩ := exec_leak_pair e₁ (by simp) lb₁ lr₁
  obtain ⟨pe₂, pl₂, pl₂'⟩ := exec_leak_pair e₂ (by simp) lb₂ lr₂
  exact ⟨max f₁ (max fb₁ fr₁) + 1, max f₂ (max fb₂ fr₂) + 1, tb ++ tr,
    by simp [Flat.Stmt.leak, pe₁, pl₁, pl₁'], by simp [Flat.Stmt.leak, pe₂, pl₂, pl₂']⟩

public theorem SameLeak.loop_stop {f₁ f₂ : Nat} {o₁ o₂ : Flat.Outcome 64}
    (e₁ : Flat.exec lctx₁.ctx f₁ body fst₁ = o₁) (e₂ : Flat.exec lctx₂.ctx f₂ body fst₂ = o₂)
    (h₁ : (∃ s', o₁ = .normal s') ∨ (∃ d s', o₁ = .branch (d + 1) s') ∨ (∃ vs s', o₁ = .ret vs s'))
    (h₂ : (∃ s', o₂ = .normal s') ∨ (∃ d s', o₂ = .branch (d + 1) s') ∨ (∃ vs s', o₂ = .ret vs s'))
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨fb₁, fb₂, tb, lb₁, lb₂⟩ := hb
  refine ⟨max f₁ fb₁ + 1, max f₂ fb₂ + 1, tb, ?_, ?_⟩
  · rcases h₁ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₁ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) lb₁]
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₂ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) lb₂]
end SameLeakOps

/-! ## Semantic `SafeFlat` and straight-line checker `flatSafe`/`flatPost` -/

public abbrev SlotSet := Nat → Prop

@[simp, expose] public def SlotSet.set (p : SlotSet) (k : Nat) (P : Prop) : SlotSet :=
  fun i => if i = k then P else p i
@[simp, expose] public def SlotSet.add (p : SlotSet) (k : Nat) : SlotSet := fun i => i = k ∨ p i
@[simp, expose] public def SlotSet.clear (p : SlotSet) (xs : List Nat) : SlotSet :=
  fun i => p i ∧ i ∉ xs
@[simp, expose] public def SlotSet.or (p q : SlotSet) : SlotSet := fun i => p i ∨ q i
@[simp, expose] public def SlotSet.ofSlot (s : Nat) : SlotSet := fun i => i = s
@[simp, expose] public def SlotSet.ofDest : Dest → SlotSet
  | .mem a _ => (· = a) | _ => fun _ => False
@[simp, expose] public def SlotSet.ofOp : Flat.Operand → SlotSet
  | .slot s => (· = s) | _ => fun _ => False
@[simp, expose] public def SlotSet.ofLoc : Loc → SlotSet
  | .mem a _ => (· = a) | _ => fun _ => False
@[expose] public def SlotSet.Bounded (n : Nat) (p : SlotSet) : Prop := ∀ k, p k → k < n
@[expose] public def SlotSet.Le (p q : SlotSet) : Prop := ∀ k, q k → p k
@[simp, expose] public def Operand.readsIn (pub : SlotSet) : Flat.Operand → Prop
  | .imm _ => True | .slot k => pub k
@[expose] public def FrameAgree (pub : SlotSet) (fst₁ fst₂ : Flat.State 64) : Prop :=
  fst₁.frame.dataAddr = fst₂.frame.dataAddr ∧ ∀ k, pub k → fst₁.frame.slots k = fst₂.frame.slots k
@[expose] public def OutcomeAgree (post : SlotSet) (brs : Nat → SlotSet) (w₁ w₂ : World) :
    Flat.Outcome 64 → Flat.Outcome 64 → Prop
  | .normal s₁, .normal s₂ => FrameAgree post s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .branch d₁ s₁, .branch d₂ s₂ =>
    d₁ = d₂ ∧ FrameAgree (brs d₁) s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .ret _ s₁, .ret _ s₂ => s₁.world = w₁ ∧ s₂.world = w₂
  | _, _ => False
@[simp, expose] public def noBr : Nat → SlotSet := fun _ _ => False

/-- Semantic relational information-flow safety with branch invariants. -/
public structure SafeFlatBr (pub : SlotSet) (brs : Nat → SlotSet) (s : Flat.Stmt)
    (post : SlotSet) : Prop where
  sound :
    ∀ {lctx₁ lctx₂ : Flat.LeakCtx 64} {f₁ f₂ : Nat} {fst₁ fst₂ : Flat.State 64}
      {out₁ out₂ : Flat.Outcome 64},
      FrameAgree pub fst₁ fst₂ →
      Flat.exec lctx₁.ctx f₁ s fst₁ = out₁ → out₁ ≠ .outOfFuel → out₁ ≠ .stuck →
      Flat.exec lctx₂.ctx f₂ s fst₂ = out₂ → out₂ ≠ .outOfFuel → out₂ ≠ .stuck →
      SameLeak lctx₁ lctx₂ s fst₁ fst₂ ∧ OutcomeAgree post brs fst₁.world fst₂.world out₁ out₂

public abbrev SafeFlat (pub : SlotSet) (s : Flat.Stmt) (post : SlotSet) : Prop :=
  SafeFlatBr pub noBr s post

section SlotOps
variable {p q : SlotSet} {fst₁ fst₂ : Flat.State 64}

private theorem Operand.eval_eq_of_readsIn {op : Flat.Operand} (h : Operand.readsIn p op)
    (hag : FrameAgree p fst₁ fst₂) : op.eval fst₁.frame = op.eval fst₂.frame := by
  cases op with | imm _ => rfl | slot k => exact hag.2 k h
public theorem Operand.readsIn_add {op : Flat.Operand} (k : Nat) (h : Operand.readsIn p op) :
    Operand.readsIn (p.add k) op := by cases op <;> simp_all
public theorem FrameAgree.mono (hag : FrameAgree p fst₁ fst₂) (hle : p.Le q) :
    FrameAgree q fst₁ fst₂ := ⟨hag.1, fun k hk => hag.2 k (hle k hk)⟩
public theorem FrameAgree.or (hp : FrameAgree p fst₁ fst₂) (hq : FrameAgree q fst₁ fst₂) :
    FrameAgree (p.or q) fst₁ fst₂ := ⟨hp.1, fun k hk => hk.elim (hp.2 k) (hq.2 k)⟩
public theorem FrameAgree.ofSlot {s : Nat} (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hs : fst₁.frame.slots s = fst₂.frame.slots s) : FrameAgree (.ofSlot s) fst₁ fst₂ :=
  ⟨hda, fun _ hk => hk ▸ hs⟩
public theorem FrameAgree.ofOp {op : Flat.Operand} (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hop : op.eval fst₁.frame = op.eval fst₂.frame) : FrameAgree (.ofOp op) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by cases op <;> simp at hk; exact hk ▸ hop⟩
private theorem FrameAgree.set_eq (hag : FrameAgree p fst₁ fst₂) {k : Nat} {v₁ v₂ : Word 64}
    {P : Prop} (hv : P → v₁ = v₂) :
    FrameAgree (p.set k P) { fst₁ with frame := fst₁.frame.set k v₁ }
      { fst₂ with frame := fst₂.frame.set k v₂ } :=
  ⟨hag.1, fun i hi => by
    by_cases h : i = k <;> simp [Flat.Frame.set, h] at hi ⊢; exact hv hi; exact hag.2 i hi⟩
public theorem SlotSet.le_set_of_ge {n k : Nat} {P : Prop} (hb : p.Bounded n) (hge : n ≤ k) :
    (p.set k P).Le p := fun i hi => by have := hb i hi; simp [show i ≠ k by omega, hi]
public theorem SlotSet.le_add (k : Nat) : (p.add k).Le p := fun _ => Or.inr
public theorem SlotSet.bounded_mono {m n : Nat} (hb : p.Bounded m) (hle : m ≤ n) : p.Bounded n :=
  fun k hk => Nat.lt_of_lt_of_le (hb k hk) hle
public theorem SlotSet.bounded_add {n k : Nat} (hb : p.Bounded n) (hle : n ≤ k) :
    (p.add k).Bounded (k + 1) := fun i hi => hi.elim (by omega) fun h => Nat.lt_of_lt_of_le (hb i h) (by omega)
public theorem not_isWide_w64 (ty : Ty) : Lower.Ty.isWide .w64 ty = false := by
  cases ty <;> simp [Lower.Ty.isWide]; rename_i s; cases s <;> decide
end SlotOps

@[simp, expose] public def flatPost (pub : SlotSet) : Flat.Stmt → SlotSet
  | .skip | .tick _ | .store .. => pub
  | .br _ | .ret _ => fun _ => True
  | .frameAddr dst _ => pub.add dst
  | .mov dst src => pub.set dst (Operand.readsIn pub src)
  | .bin dst _ lhs rhs => pub.set dst (Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs)
  | .load dst _ _ _ => pub.set dst False
  | .seq a b => flatPost (flatPost pub a) b
  | .ite _ t e => fun k => flatPost pub t k ∧ flatPost pub e k
  | .block _ | .loop _ | .call .. | .syscall .. => fun _ => False

@[simp, expose] public def flatSafe (pub : SlotSet) (brs : Nat → SlotSet) : Flat.Stmt → Prop
  | .skip | .tick _ | .ret _ | .frameAddr .. | .mov .. => True
  | .br d => pub.Le (brs d)
  | .bin _ op lhs rhs => op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs
  | .load _ _ base _ | .store _ base _ _ => Operand.readsIn pub base
  | .seq a b => flatSafe pub brs a ∧ flatSafe (flatPost pub a) brs b
  | .ite cond t e => Operand.readsIn pub cond ∧ flatSafe pub brs t ∧ flatSafe pub brs e
  | .block _ | .loop _ | .call .. | .syscall .. => False

section SafeRules
variable {pub mid post post' : SlotSet} {brs : Nat → SlotSet} {alloc after : Alloc} {code : Flat.Stmt}

public theorem SafeFlatBr.reaches {lctx₁ lctx₂ : Flat.LeakCtx 64} {s : Flat.Stmt}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (hs : SafeFlatBr pub brs s post)
    (hag : FrameAgree pub fst₁ fst₂)
    (r₁ : Reaches lctx₁.ctx s fst₁ fst₁') (r₂ : Reaches lctx₂.ctx s fst₂ fst₂') :
    SameLeak lctx₁ lctx₂ s fst₁ fst₂ ∧ FrameAgree post fst₁' fst₂' :=
  let ⟨sl, oa⟩ := hs.sound hag r₁.choose_spec (by simp) (by simp) r₂.choose_spec (by simp) (by simp)
  ⟨sl, oa.1⟩

public theorem SafeFlatBr.reaches_world {ctx : Flat.Ctx 64} {s : Flat.Stmt}
    {st st' : Flat.State 64} (hs : SafeFlatBr pub brs s post) (r : Reaches ctx s st st') :
    st'.world = st.world :=
  let lc : Flat.LeakCtx 64 := ⟨ctx, fun _ => none, fun _ _ _ _ => none⟩
  (hs.sound (lctx₁ := lc) (lctx₂ := lc) ⟨rfl, fun _ _ => rfl⟩
    r.choose_spec (by simp) (by simp) r.choose_spec (by simp) (by simp)).2.2.1

public theorem SameLeak.seq_safe {lctx₁ lctx₂ : Flat.LeakCtx 64} {a b : Flat.Stmt}
    {fst₁ fst₂ f₁ f₂ : Flat.State 64} (ha : SafeFlat pub a post) (hag : FrameAgree pub fst₁ fst₂)
    (r₁ : Reaches lctx₁.ctx (.seq a b) fst₁ f₁) (r₂ : Reaches lctx₂.ctx (.seq a b) fst₂ f₂)
    (hb : ∀ m₁ m₂, Reaches lctx₁.ctx a fst₁ m₁ → Reaches lctx₂.ctx a fst₂ m₂ →
      FrameAgree post m₁ m₂ → Reaches lctx₁.ctx b m₁ f₁ → Reaches lctx₂.ctx b m₂ f₂ →
      SameLeak lctx₁ lctx₂ b m₁ m₂) : SameLeak lctx₁ lctx₂ (.seq a b) fst₁ fst₂ := by
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv r₁; obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv r₂
  obtain ⟨sl, hag'⟩ := ha.reaches hag rm₁ rm₂
  exact SameLeak.seq_normal rm₁ rm₂ sl (hb m₁ m₂ rm₁ rm₂ hag' rb₁ rb₂)

public theorem SafeFlatBr.weaken {pub' post' : SlotSet} {brs' : Nat → SlotSet} {s : Flat.Stmt}
    (hpre : pub.Le pub') (hbr : ∀ d, (brs' d).Le (brs d)) (hpost : post'.Le post)
    (hs : SafeFlatBr pub' brs' s post') : SafeFlatBr pub brs s post := ⟨by
  intro _ _ _ _ _ _ out₁ out₂ hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
  obtain ⟨sl, oa⟩ := hs.sound (hag.mono hpre) e₁ hne₁ hns₁ e₂ hne₂ hns₂; refine ⟨sl, ?_⟩
  cases out₁ <;> cases out₂ <;> first
    | exact False.elim oa | exact ⟨oa.1.mono hpost, oa.2⟩
    | exact ⟨oa.1, oa.2.1.mono (hbr _), oa.2.2⟩ | exact oa⟩

public theorem SafeFlatBr.weaken_post {s : Flat.Stmt} (hle : post'.Le post)
    (h : SafeFlatBr pub brs s post') : SafeFlatBr pub brs s post :=
  h.weaken (fun _ h => h) (fun _ _ h => h) hle

public theorem SafeFlatBr.drop {k n : Nat} {P : Prop} {s : Flat.Stmt}
    (hs : SafeFlatBr pub brs s (pub.set k P)) (hb : pub.Bounded n) (hle : n ≤ k) :
    SafeFlatBr pub brs s pub := hs.weaken_post (SlotSet.le_set_of_ge hb hle)

public theorem SafeFlatBr.drop_add {k : Nat} {s : Flat.Stmt}
    (hs : SafeFlatBr pub brs s (post.add k)) : SafeFlatBr pub brs s post := hs.weaken_post (SlotSet.le_add k)

public theorem SafeFlatBr.seq {a b : Flat.Stmt} (ha : SafeFlatBr pub brs a mid)
    (hb : SafeFlatBr mid brs b post) : SafeFlatBr pub brs (.seq a b) post := ⟨by
  intro lctx₁ lctx₂ _ _ fst₁ fst₂ out₁ out₂ hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  simp only [Flat.exec] at e₁ e₂
  cases ea₁ : Flat.exec lctx₁.ctx f₁ a fst₁ <;> (try exact absurd (ea₁ ▸ e₁).symm ‹_›)
  all_goals cases ea₂ : Flat.exec lctx₂.ctx f₂ a fst₂ <;> (try exact absurd (ea₂ ▸ e₂).symm ‹_›)
  all_goals rw [ea₁] at e₁; rw [ea₂] at e₂
  all_goals obtain ⟨pa, oa⟩ := ha.sound hag ea₁ (by simp) (by simp) ea₂ (by simp) (by simp)
  all_goals
    first
    | exact False.elim oa
    | (obtain ⟨pb, ob⟩ := hb.sound oa.1 e₁ hne₁ hns₁ e₂ hne₂ hns₂
       exact ⟨SameLeak.seq_normal ⟨_, ea₁⟩ ⟨_, ea₂⟩ pa pb, oa.2.1 ▸ oa.2.2 ▸ ob⟩)
    | (subst e₁ e₂; exact ⟨SameLeak.seq_stop ea₁ ea₂ (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) pa, oa⟩)
    | (subst e₁ e₂; exact ⟨SameLeak.seq_stop ea₁ ea₂ (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) pa, oa⟩)⟩

public theorem SafeFlatBr.ite {cond : Flat.Operand} {t e : Flat.Stmt}
    (hc : Operand.readsIn pub cond)
    (ht : SafeFlatBr pub brs t post) (he : SafeFlatBr pub brs e post) :
    SafeFlatBr pub brs (.ite cond t e) post := ⟨by
  intro lctx₁ lctx₂ _ _ fst₁ fst₂ out₁ out₂ hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  have hce := Operand.eval_eq_of_readsIn hc hag; simp only [Flat.exec] at e₁ e₂
  by_cases hz : cond.eval fst₁.frame = 0
  · have hz₂ : cond.eval fst₂.frame = 0 := hce ▸ hz
    simp only [hz, ↓reduceIte] at e₁; simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pe, oe⟩ := he.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂; exact ⟨SameLeak.ite_false hz hz₂ pe, oe⟩
  · have hz₂ : cond.eval fst₂.frame ≠ 0 := hce ▸ hz
    simp only [hz, ↓reduceIte] at e₁; simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pt, ot⟩ := ht.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂; exact ⟨SameLeak.ite_true hz hz₂ pt, ot⟩⟩

private theorem SafeFlatBr.block {body : Flat.Stmt}
    (hb : SafeFlatBr pub (fun d => match d with | 0 => post | d + 1 => brs d) body post) :
    SafeFlatBr pub brs (.block body) post := ⟨by
  intro lctx₁ lctx₂ _ _ fst₁ fst₂ out₁ out₂ hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  simp only [Flat.exec] at e₁ e₂
  cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ <;> (try exact absurd (eb₁ ▸ e₁).symm ‹_›)
  all_goals cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ <;> (try exact absurd (eb₂ ▸ e₂).symm ‹_›)
  all_goals rw [eb₁] at e₁; rw [eb₂] at e₂; try dsimp only at e₁ e₂
  all_goals obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
  all_goals
    first
    | exact False.elim ob | (subst e₁ e₂; exact ⟨pb.block, ob⟩)
    | (obtain ⟨rfl, hd, hw₁, hw₂⟩ := ob; rename_i d₁ _ _
       cases d₁ <;> (subst e₁ e₂; first | exact ⟨pb.block, hd, hw₁, hw₂⟩
                                        | exact ⟨pb.block, rfl, hd, hw₁, hw₂⟩))⟩

private theorem SafeFlatBr.loop {body : Flat.Stmt}
    (hb : SafeFlatBr pub (fun d => match d with | 0 => pub | d + 1 => brs d) body post) :
    SafeFlatBr pub brs (.loop body) post := ⟨by
  intro lctx₁ lctx₂ f₁ f₂ fst₁ fst₂ out₁ out₂ hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
  induction f₁ generalizing f₂ fst₁ fst₂ out₁ out₂ with
  | zero => simp [Flat.exec] at e₁; exact absurd e₁.symm hne₁
  | succ f₁ ih =>
    obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂; simp only [Flat.exec] at e₁ e₂
    cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ <;> (try exact absurd (eb₁ ▸ e₁).symm ‹_›)
    all_goals cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ <;> (try exact absurd (eb₂ ▸ e₂).symm ‹_›)
    all_goals rw [eb₁] at e₁; rw [eb₂] at e₂
    all_goals obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
    all_goals
      first
      | exact False.elim ob
      | (subst e₁ e₂; exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) pb, ob⟩)
      | (subst e₁ e₂; exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inr (.inr ⟨_, _, rfl⟩))
          (.inr (.inr ⟨_, _, rfl⟩)) pb, ob⟩)
      | (obtain ⟨rfl, hd, hw₁, hw₂⟩ := ob; rename_i d₁ _ _
         cases d₁ with
         | zero =>
           obtain ⟨pl, ol⟩ := ih hd e₁ hne₁ hns₁ e₂ hne₂ hns₂
           exact ⟨SameLeak.loop_step eb₁ eb₂ pb pl, hw₁ ▸ hw₂ ▸ ol⟩
         | succ _ =>
           subst e₁ e₂
           exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inr (.inl ⟨_, _, rfl⟩))
             (.inr (.inl ⟨_, _, rfl⟩)) pb, rfl, hd, hw₁, hw₂⟩)⟩

private theorem flatSafe_sound : ∀ {pub : SlotSet} {brs : Nat → SlotSet} {s : Flat.Stmt},
    flatSafe pub brs s → SafeFlatBr pub brs s (flatPost pub s)
  | _, _, .seq _ _, ⟨ha, hb⟩ => (flatSafe_sound ha).seq (flatSafe_sound hb)
  | _, _, .ite _ _ _, ⟨hc, ht, he⟩ =>
    SafeFlatBr.ite hc ((flatSafe_sound ht).weaken_post fun _ h => h.1)
      ((flatSafe_sound he).weaken_post fun _ h => h.2)
  | _, _, .block _, h | _, _, .loop _, h | _, _, .call .., h | _, _, .syscall .., h => h.elim
  | _, _, .frameAddr dst _, _ => ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      simp only [Flat.exec, Flat.execSimple] at e₁ e₂; subst e₁ e₂
      exact ⟨⟨1, 1, [], rfl, rfl⟩, (hag.set_eq (k := dst) (P := True) fun _ => by rw [hag.1]).mono
        fun i hi => by by_cases h : i = dst <;> simp [h] at hi ⊢; exact hi, rfl, rfl⟩⟩
  | _, _, .skip, hs | _, _, .tick _, hs | _, _, .ret _, hs | _, _, .br _, hs | _, _, .mov _ _, hs =>
    ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      simp only [Flat.exec, Flat.execSimple] at e₁ e₂; subst e₁ e₂; refine ⟨⟨1, 1, [], rfl, rfl⟩, ?_⟩
      first | exact ⟨hag, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | exact ⟨rfl, hag.mono hs, rfl, rfl⟩
            | exact ⟨hag.set_eq fun h => Operand.eval_eq_of_readsIn h hag, rfl, rfl⟩⟩
  | _, _, .bin _ op lhs rhs, hop => ⟨fun {lctx₁ lctx₂ _ _ fst₁ _ _ _} hag e₁ hne₁ _ e₂ hne₂ _ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      simp only [Flat.exec, Flat.execSimple] at e₁ e₂; subst e₁ e₂
      refine ⟨⟨1, 1, if op.isVarLatency then [.varOp op (lhs.eval fst₁.frame).toNat
        (rhs.eval fst₁.frame).toNat] else [], ?_, ?_⟩, hag.set_eq fun ⟨hl, hr⟩ => by
          rw [Operand.eval_eq_of_readsIn hl hag, Operand.eval_eq_of_readsIn hr hag], rfl, rfl⟩
      · by_cases hv : op.isVarLatency = true <;> simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]
      · by_cases hv : op.isVarLatency = true
        · obtain ⟨hl, hr⟩ := hop hv
          simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv,
            Operand.eval_eq_of_readsIn hl hag, Operand.eval_eq_of_readsIn hr hag]
        · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]⟩
  | _, _, .load _ w base off, hbase => ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      have hb := Operand.eval_eq_of_readsIn hbase hag; simp only [Flat.exec, Flat.execSimple] at e₁ e₂
      cases hr₁ : loadWord 64 fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) <;>
        simp [hr₁] at e₁; · exact absurd e₁.symm hns₁
      cases hr₂ : loadWord 64 fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off) <;>
        simp [hr₂] at e₂; · exact absurd e₂.symm hns₂
      subst e₁ e₂; exact ⟨⟨1, 1, [.load (effectiveAddr (base.eval fst₁.frame) off) w],
        by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁],
        by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₂, hb]⟩, hag.set_eq False.elim, rfl, rfl⟩⟩
  | _, _, .store w base off src, hbase => ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁; obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      have hb := Operand.eval_eq_of_readsIn hbase hag; simp only [Flat.exec, Flat.execSimple] at e₁ e₂
      cases hw₁ : storeWord fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) (src.eval fst₁.frame) <;>
        simp [hw₁] at e₁; · exact absurd e₁.symm hns₁
      cases hw₂ : storeWord fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off) (src.eval fst₂.frame) <;>
        simp [hw₂] at e₂; · exact absurd e₂.symm hns₂
      subst e₁ e₂; exact ⟨⟨1, 1, [.store (effectiveAddr (base.eval fst₁.frame) off) w],
        by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁],
        by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₂, hb]⟩, hag, rfl, rfl⟩⟩

public theorem SafeFlatBr.of_flat {s : Flat.Stmt} (hs : flatSafe pub brs s)
    (hle : (flatPost pub s).Le post) : SafeFlatBr pub brs s post := (flatSafe_sound hs).weaken_post hle
public theorem SafeFlatBr.skip : SafeFlatBr pub brs .skip pub := flatSafe_sound trivial
public theorem SafeFlatBr.tick {n : Nat} : SafeFlatBr pub brs (.tick n) pub := flatSafe_sound trivial
public theorem SafeFlatBr.ret {ops : List Flat.Operand} : SafeFlatBr pub brs (.ret ops) post :=
  SafeFlatBr.of_flat trivial fun _ _ => trivial
public theorem SafeFlatBr.br {d : Nat} (h : pub.Le (brs d)) : SafeFlatBr pub brs (.br d) post :=
  SafeFlatBr.of_flat h fun _ _ => trivial
public theorem SafeFlatBr.frameAddr {dst off : Nat} :
    SafeFlatBr pub brs (.frameAddr dst off) (pub.add dst) := flatSafe_sound trivial
public theorem SafeFlatBr.mov {dst : Nat} {src : Flat.Operand} :
    SafeFlatBr pub brs (.mov dst src) (pub.set dst (Operand.readsIn pub src)) := flatSafe_sound trivial
public theorem SafeFlatBr.mov_pub {dst : Nat} {src : Flat.Operand} (h : Operand.readsIn pub src) :
    SafeFlatBr pub brs (.mov dst src) (pub.add dst) :=
  SafeFlatBr.mov.weaken_post fun k hk => by by_cases heq : k = dst <;> simp_all
public theorem SafeFlatBr.load {dst : Nat} {w : Flat.Width} {base : Flat.Operand} {off : Nat}
    (hb : Operand.readsIn pub base) : SafeFlatBr pub brs (.load dst w base off) (pub.set dst False) :=
  flatSafe_sound hb
public theorem SafeFlatBr.store {w : Flat.Width} {base src : Flat.Operand} {off : Nat}
    (hb : Operand.readsIn pub base) : SafeFlatBr pub brs (.store w base off src) pub := flatSafe_sound hb
public theorem SafeFlatBr.bin_nvl {dst : Nat} {op : Flat.BinOp} {lhs rhs : Flat.Operand}
    (hnvl : op.isVarLatency = false) : SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.set dst False) :=
  SafeFlatBr.of_flat (fun h => by rw [hnvl] at h; cases h) fun k hk => by
    by_cases h : k = dst <;> simp [h] at hk ⊢; exact hk
public theorem SafeFlatBr.bin_pub {dst : Nat} {op : Flat.BinOp} {lhs rhs : Flat.Operand}
    (hl : Operand.readsIn pub lhs) (hr : Operand.readsIn pub rhs) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.add dst) :=
  SafeFlatBr.of_flat (fun _ => ⟨hl, hr⟩) fun k hk => by by_cases h : k = dst <;> simp_all

private theorem SafeFlatBr.seqs_inv :
    ∀ {xs : List Flat.Stmt}, (∀ x ∈ xs, SafeFlatBr pub brs x pub) → SafeFlatBr pub brs (seqs xs) pub
  | [], _ => .skip
  | [x], h => h x (by simp)
  | x :: y :: xs, h =>
    .seq (h x (by simp)) (SafeFlatBr.seqs_inv (xs := y :: xs) fun z hz => h z (by simp [hz]))

public theorem SafeFlatBr.seqs_cons {x : Flat.Stmt} {xs : List Flat.Stmt}
    (hx : SafeFlatBr pub brs x mid) (hxs : SafeFlatBr mid brs (seqs xs) post)
    (hnil : xs = [] → mid.Le post) : SafeFlatBr pub brs (seqs (x :: xs)) post := by
  cases xs with | nil => exact hx.weaken_post (hnil rfl) | cons _ _ => exact .seq hx hxs

private theorem safe_flatMap {α : Type} {xs : List α} {f : α → List Flat.Stmt}
    (h : ∀ x ∈ xs, ∀ s ∈ f x, SafeFlatBr pub brs s pub) : SafeFlatBr pub brs (seqs (xs.flatMap f)) pub :=
  SafeFlatBr.seqs_inv fun s hs => let ⟨x, hx, hs'⟩ := List.mem_flatMap.1 hs; h x hx s hs'

public theorem safe_mapM {α : Type} {f : α → M Flat.Stmt}
    (hf : ∀ x a w a', pub.Bounded a.nextSlot → f x a = .ok (w, a') →
      SafeFlat pub w pub ∧ a.nextSlot ≤ a'.nextSlot) :
    ∀ {xs : List α} {a a' : Alloc} {ws : List Flat.Stmt},
      pub.Bounded a.nextSlot → xs.mapM f a = .ok (ws, a') → SafeFlat pub (seqs ws) pub
  | [], _, _, _, _, hm => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using hm); exact .skip
  | x :: xs, a, _, _, hb, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨w, a₁, hw, ws', _, hws', rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using hm
    obtain ⟨hsw, hle⟩ := hf x a w a₁ hb hw
    exact SafeFlatBr.seqs_cons hsw (safe_mapM hf (SlotSet.bounded_mono hb hle) hws') (fun _ _ h => h)

/-! ## Lowering primitive derivations -/

private theorem safe_canonOf (s : Scalar) (r : Nat) :
    SafeFlat pub (Lower.canonOf .w64 s r) (pub.set r (pub r)) := by
  simp only [Lower.canonOf]; split <;> try split
  all_goals
    exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
      by_cases h : k = r <;> simp [h] at hk ⊢ <;> exact hk

private theorem safe_sext32 (t : Nat) (op : Flat.Operand) :
    SafeFlat pub (Lower.sext32 t op) (pub.set t (Operand.readsIn pub op)) :=
  SafeFlatBr.of_flat (by simp [Lower.sext32, Flat.BinOp.isVarLatency]) fun k hk => by
    by_cases h : k = t <;> simp [Lower.sext32, h] at hk ⊢ <;> exact hk

public theorem safe_maskOf {ty : Ty} {dsts : List Nat} {n : Nat} (hb : pub.Bounded n)
    (hd : ∀ d ∈ dsts, n ≤ d) : SafeFlat pub (Lower.maskOf .w64 ty dsts) pub := by
  cases ty <;> rcases dsts with _ | ⟨d, _ | _⟩ <;>
    first | exact .skip | exact (safe_canonOf _ d).drop hb (hd d (by simp))

public theorem safe_convWNarrow (s : Scalar) (t : Nat) (src : Flat.Operand) :
    SafeFlat pub (Lower.convWNarrow .w64 s t src) (pub.set t (Operand.readsIn pub src)) := by
  simp only [Lower.convWNarrow]; split
  · split
    · exact .seq .mov ((safe_canonOf s t).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk)
    · exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk
  · exact .mov

public theorem safe_binCode (op : Core.BinOp) (ty : Scalar) (t : Nat) (a b : Flat.Operand)
    (hvl : LabelCheck.isVarLatencyOp op = true → Operand.readsIn pub a ∧ Operand.readsIn pub b) :
    SafeFlat pub (Lower.binCode .w64 op ty t a b) (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) := by
  simp only [Lower.binCode]; cases hbo : Lower.binOpOf .w64 op ty with | mk fop opt =>
  have hb1 : SafeFlat pub (.bin t fop a b) (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) :=
    flatSafe_sound fun hv => hvl (by
      cases op <;> simp only [Lower.binOpOf] at hbo
      all_goals try (cases hsg : ty.signed <;> simp [hsg] at hbo)
      all_goals simp [← hbo.1, Flat.BinOp.isVarLatency, LabelCheck.isVarLatencyOp] at hv ⊢)
  cases opt with
  | none => exact hb1
  | some _ =>
    refine .seq hb1 ?_; split
    · exact (safe_canonOf ty t).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk
    · exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk

private theorem safe_wordToBytes {size : Nat} {word : Flat.Operand} {dst offset : Nat}
    (hb : pub.Bounded alloc.nextSlot) (hdst : pub dst)
    (hlow : Lower.wordToBytes 8 size word dst offset alloc = .ok (code, after)) : SafeFlat pub code pub := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
    simpa only [Lower.wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
  exact safe_flatMap fun _ _ s hs => by
    rcases (by simpa using hs) with rfl | rfl
    · exact (SafeFlatBr.bin_nvl rfl).drop hb (Nat.le_refl _)
    · exact .store hdst

private theorem safe_bytesToWord {size src offset dst : Nat} (hb : pub.Bounded alloc.nextSlot)
    (hsrc : pub src) (hdst : pub.Bounded dst)
    (hlow : Lower.bytesToWord 8 size src offset dst alloc = .ok (code, after)) :
    SafeFlat pub code pub ∧ alloc.nextSlot ≤ after.nextSlot := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
    simpa only [Lower.bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
  refine ⟨SafeFlatBr.seqs_cons (SafeFlatBr.mov.drop hdst (Nat.le_refl _))
    (safe_flatMap fun _ _ s hs => by
      rcases (by simpa using hs) with rfl | rfl | rfl
      · exact (SafeFlatBr.load (by simpa using hsrc)).drop hb (Nat.le_refl _)
      · exact (SafeFlatBr.bin_nvl rfl).drop hb (Nat.le_refl _)
      · exact (SafeFlatBr.bin_nvl rfl).drop hdst (Nat.le_refl _)) (fun _ _ h => h), Nat.le_succ _⟩

private theorem safe_wordLoop {wb words : Nat} {addrs : List Nat} {piece : Flat.Stmt}
    (haddrs : ∀ a ∈ addrs, pub a)
    (hpiece : ∀ brs', SafeFlatBr (pub.add alloc.nextSlot) brs' piece (pub.add alloc.nextSlot))
    (hlow : Lower.wordLoop wb words addrs piece alloc = .ok (code, after)) : SafeFlat pub code pub := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, _, rfl, rfl⟩ := by
    simpa only [Lower.wordLoop, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
  let inv := pub.add alloc.nextSlot
  let brL : Nat → SlotSet := fun d => match d with | 0 => inv | 1 => pub | _ => noBr 0
  have htail : SafeFlatBr inv brL (seqs ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
      [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0])) pub := by
    clear hlow; induction addrs with
    | nil =>
      exact .seq ((SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp)).weaken_post
        fun k hk => Or.inr hk) (SafeFlatBr.br (pub := inv) fun _ h => h)
    | cons a as ih =>
      exact SafeFlatBr.seqs_cons (mid := inv) ((SafeFlatBr.bin_pub (pub := inv)
        (by simp [inv, haddrs a (by simp)]) (by simp)).weaken_post fun _ => Or.inr)
        (ih fun x hx => haddrs x (by simp [hx])) (by simp)
  refine SafeFlatBr.seqs_cons (mid := inv) (SafeFlatBr.mov_pub trivial) (.block (.loop ?_)) nofun
  simpa only [List.cons_append, List.nil_append, List.append_assoc, seqs] using
    SafeFlatBr.seq (SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp))
      (.seq (.ite (by simp) .skip (.br fun _ hk => .inr (.inr hk)))
        (.seq .tick ((SafeFlatBr.seqs_cons (hpiece brL) htail (by simp)).weaken (fun _ => Or.inr)
          (fun d _ hk => by cases d with | zero => exact hk | succ d => cases d <;> exact hk) (fun _ h => h))))

public theorem safe_zeroBytes {size dst offset : Nat} (hdst : pub dst)
    (hlow : Lower.zeroBytes 8 size dst offset alloc = .ok (code, after)) : SafeFlat pub code pub := by
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := by simpa only [Lower.zeroBytes, hle, ↓reduceIte, M.pure_ok] using hlow
    exact SafeFlatBr.seqs_inv fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs; exact .store hdst
  · obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, hacc, _, _, hlp, rfl, rfl⟩ := by
      simpa only [Lower.zeroBytes, hle, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
    obtain ⟨_, rfl⟩ := accessOf_ok hacc
    exact SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub hdst)
      ((SafeFlatBr.seqs_cons (safe_wordLoop (fun _ ha => by simp at ha; subst ha; simp)
          (fun _ => .store (by simp)) hlp)
        (SafeFlatBr.seqs_inv (pub := pub.add alloc.nextSlot) fun s hs => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs; exact .store (by simp))
        (fun _ _ h => h)).drop_add) nofun

private theorem safe_copyBytes {size src srcOff dst dstOff : Nat} (hb : pub.Bounded alloc.nextSlot)
    (hsrc : pub src) (hdst : pub dst)
    (hlow : Lower.copyBytes 8 size src srcOff dst dstOff alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, hlow⟩ := by simpa only [Lower.copyBytes, M.bind_ok, freshSlot_ok] using hlow
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := by simpa only [hle, ↓reduceIte, M.pure_ok] using hlow
    exact safe_flatMap fun _ _ s hs => by
      rcases (by simpa using hs) with rfl | rfl
      · exact (SafeFlatBr.load (by simpa using hsrc)).drop hb (Nat.le_refl _)
      · exact .store hdst
  · obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, hacc, _, _, hlp, rfl, rfl⟩ := by
      simpa only [hle, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
    obtain ⟨_, rfl⟩ := accessOf_ok hacc; dsimp only at hlp ⊢
    let pub₁ := pub.add (alloc.nextSlot + 1); let pub₂ := pub₁.add (alloc.nextSlot + 1 + 1)
    have hld : ∀ {p : SlotSet} {br : Nat → SlotSet}, ¬ p alloc.nextSlot → p (alloc.nextSlot + 1) →
        ∀ w o, SafeFlatBr p br (.load alloc.nextSlot w (.slot (alloc.nextSlot + 1)) o) p :=
      fun hf hp _ _ => (SafeFlatBr.load (by simpa using hp)).weaken_post fun k hk => by
        by_cases h : k = alloc.nextSlot <;> simp [h] at hk ⊢; exact hf (h ▸ hk); exact hk
    have hnot : ¬ pub alloc.nextSlot := fun h => Nat.lt_irrefl _ (hb _ h)
    have hnot₂ : ¬ pub₂ alloc.nextSlot := by simp [pub₂, pub₁, hnot]; omega
    refine SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub hsrc)
      (SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub (by simp [hdst]))
        ((SafeFlatBr.seqs_cons (safe_wordLoop (pub := pub₂)
          (fun a ha => by rcases List.mem_cons.1 ha with rfl | h <;> simp_all [pub₂, pub₁])
          (fun _ => .seq (hld (by simp [hnot₂]; omega) (by simp [pub₂, pub₁]) _ _) (.store (by simp [pub₂]))) hlp)
          (safe_flatMap (pub := pub₂) fun _ _ s hs => by
            rcases (by simpa using hs) with rfl | rfl
            · exact hld hnot₂ (by simp [pub₂, pub₁]) _ _
            · exact .store (by simp [pub₂]))
          (fun _ _ h => h)).weaken_post fun _ hk => .inr (.inr hk)) nofun) nofun

public theorem safe_copy {ty : Ty} {src : Src} {dest : Dest} (hb : pub.Bounded alloc.nextSlot)
    (hsrc : ∀ a o, src = .mem a o → pub a) (hdest : ∀ b p, dest = .mem b p → pub b)
    (hpair : ∀ a o g, src = .mem a o → dest = .pair g → a ≠ g)
    (hlow : Lower.copy .w64 ty src dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ h => h.1
  cases dest <;> cases src <;>
    try (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post hcl; done)
  all_goals try (simp [Lower.copy, M.refuse_ok] at hlow; done)
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp) fun k ⟨hk, hne⟩ => by simp [destWrites] at hne; simp [hne, hk]
  · rename_i n a o; obtain ⟨_, _, _, w, _, _, hcode⟩ := by simpa only [Lower.copy, M.bind_ok] using hlow
    have hld : SafeFlat pub (.load n w (.slot a) o) (pub.clear (destWrites (.slot n))) :=
      (SafeFlatBr.load (by simpa using hsrc a o rfl)).weaken_post fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne; simp [hne, hk]
    cases ty with
    | scalar s =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcode; split
      · exact .seq hld ((safe_canonOf s n).weaken_post fun k ⟨hk, hne⟩ => by
          have hne' : k ≠ n := by simpa [destWrites] using hne
          simp [hne', hk, hne])
      · exact hld
    | _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcode; exact hld
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne; simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne; simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨_, _, _, rfl, rfl⟩ := by simpa only [Lower.copy, M.bind_ok, M.pure_ok] using hlow
    exact SafeFlatBr.of_flat (by simp [seqs, hsrc _ _ rfl, hpair _ _ _ rfl rfl]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne; simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := by simpa only [Lower.copy, M.bind_ok, M.pure_ok] using hlow
    exact SafeFlatBr.of_flat (by simp [hdest _ _ rfl]) hcl
  · obtain ⟨_, _, _, rfl, rfl⟩ := by simpa only [Lower.copy, M.bind_ok, M.pure_ok] using hlow
    exact SafeFlatBr.of_flat (by simp [seqs, hdest _ _ rfl]) hcl
  · obtain ⟨_, _, _, rfl, rfl⟩ := by simpa only [Lower.copy, M.bind_ok, M.pure_ok] using hlow
    exact SafeFlatBr.of_flat (by simp [seqs, hdest _ _ rfl]) hcl
  · exact (safe_copyBytes hb (hsrc _ _ rfl) (hdest _ _ rfl)
      (by simpa [Lower.copy, show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post hcl

@[simp, expose] public def srcPost (pub : SlotSet) : Src → SlotSet
  | .mem a _ => pub.add a | _ => pub
@[simp, expose] public def destPost (pub : SlotSet) : Dest → SlotSet
  | .mem a _ => pub.add a | _ => pub

public theorem safe_atomSrc_step {scope : Lower.Scope} {a : Atom} {src : Src} {ty : Ty}
    (hb : pub.Bounded alloc.nextSlot)
    (hsrc : Lower.atomSrc scope a alloc = .ok ((code, src, ty), after)) :
    SafeFlat pub code (srcPost pub src) ∧ (srcPost pub src).Bounded after.nextSlot ∧
      (∀ addr off, src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot) ∧
      (srcPost pub src).Le pub := by
  have hg := grows_atomSrc scope a alloc _ _ hsrc
  have core : SafeFlat pub code (srcPost pub src) ∧
      (∀ addr off, src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot) := by
    cases a with
    | lit _ _ =>
      simp only [Lower.atomSrc] at hsrc
      split at hsrc <;> (obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hsrc; exact ⟨.skip, by rintro _ _ ⟨⟩⟩)
    | unit => obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hsrc; exact ⟨.skip, by rintro _ _ ⟨⟩⟩
    | var idx =>
      simp only [Lower.atomSrc, varSrc] at hsrc; cases hv : scope.vars[idx]? with
      | none => simp [hv, M.refuse_ok] at hsrc
      | some v =>
        simp only [hv] at hsrc; cases hh : v.home with
        | none =>
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hsrc)
          exact ⟨.skip, by rintro _ _ ⟨⟩⟩
        | slot _ =>
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hsrc)
          cases v.ty <;> (try (dsimp only; split)) <;> exact ⟨.skip, by rintro _ _ ⟨⟩⟩
        | frame _ =>
          obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
            simpa only [hh, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hsrc
          exact ⟨.frameAddr, fun _ _ h => by cases h; exact ⟨rfl, Nat.lt_succ_self _⟩⟩
  refine ⟨core.1, ?_, core.2, fun _ hk => by cases src <;> simp [hk]⟩
  cases src with
  | mem addr off =>
    obtain ⟨rfl, hlt⟩ := core.2 addr off rfl
    exact SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) hlt
  | _ => exact SlotSet.bounded_mono hb hg.slots

public theorem safe_atomOperand {scope : Lower.Scope} {a : Atom} {op : Flat.Operand}
    (hsw : scope.width = .w64) (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.atomOperand scope a alloc = .ok ((code, op), after)) : SafeFlat pub code pub := by
  obtain ⟨⟨_, src, _⟩, _, hsrc, htail⟩ := by simpa only [Lower.atomOperand, M.bind_ok] using hlow
  obtain ⟨hs₁, hsp_b, _, hle⟩ := safe_atomSrc_step (pub := pub) hb hsrc
  cases src with
  | word _ => obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail; exact hs₁
  | mem addr off =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, hcopy, ⟨rfl, rfl⟩, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using htail
    exact .seq hs₁ ((safe_copy (SlotSet.bounded_mono hsp_b (Nat.le_succ _))
      (fun _ _ h => by cases h; simp) (by rintro _ _ ⟨⟩) (by rintro _ _ _ _ ⟨⟩)
      (hsw ▸ hcopy)).weaken_post fun k hk => ⟨hle k hk, by
        have := hb k hk; have := (grows_atomSrc _ _ _ _ _ hsrc).slots; simp [destWrites]; omega⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

public theorem safe_indexAddr {base idx : Flat.Operand} {sz t : Nat}
    (hbase : Operand.readsIn pub base) (hidx : Operand.readsIn pub idx)
    (hlow : Lower.indexAddr base idx sz alloc = .ok ((code, t), after)) :
    SafeFlat pub code (pub.add t) ∧ t = alloc.nextSlot := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, hlow⟩ := by simpa only [Lower.indexAddr, M.bind_ok, freshSlot_ok] using hlow
  split at hlow
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hlow; exact ⟨SafeFlatBr.bin_pub hbase hidx, rfl⟩
  · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hlow
    exact ⟨(SafeFlatBr.seq (SafeFlatBr.bin_pub hidx (by simp))
      (SafeFlatBr.bin_pub (Operand.readsIn_add _ hbase) (by simp))).weaken_post fun k hk =>
        hk.elim Or.inl fun h => Or.inr (Or.inr h), rfl⟩

public theorem safe_toDest {ty : Ty} {dest : Dest} {make : Nat → Flat.Stmt}
    (hb : pub.Bounded alloc.nextSlot) (hdest : ∀ b p, dest = .mem b p → pub b)
    (hmake : ∀ t, SafeFlat pub (make t) (pub.set t False))
    (hlow : Lower.toDest .w64 ty dest make alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  cases dest with
  | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post fun _ h => h.1
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact (hmake n).weaken_post fun k ⟨hk, hne⟩ => by simp [destWrites] at hne; simp [hne, hk]
  | _ =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, hcp, rfl, rfl⟩ := by
      simpa only [Lower.toDest, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
    exact .seq ((hmake alloc.nextSlot).drop hb (Nat.le_refl _))
      (safe_copy (SlotSet.bounded_mono hb (Nat.le_succ _)) (by rintro _ _ ⟨⟩) hdest
        (by rintro _ _ _ ⟨⟩ _) hcp)

public theorem safe_tempFor {ty : Ty} {dest : Dest} {src : Src}
    (hlow : Lower.tempFor .w64 ty alloc = .ok ((code, dest, src), after)) :
    SafeFlat pub code (destPost pub dest) ∧
      (∀ a o, dest = .mem a o → a = alloc.nextSlot ∧ src = .mem a 0 ∧ a < after.nextSlot) ∧
      (∀ n ∈ destSlots dest, alloc.nextSlot ≤ n) := by
  cases ty with
  | unit => obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hlow; exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | scalar s =>
    have hn : ¬ (Width.w64.bytes < s.bytes .w64) := by cases s <;> decide
    obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.tempFor, hn, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | ref _ _ =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | slice _ _ =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, fun n hn => by simp [destSlots] at hn; omega⟩
  | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
    obtain ⟨_, _, had, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.tempFor, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using hlow
    have hns := (allocData_ok had).2.2
    exact ⟨.frameAddr, fun _ _ h => by cases h; exact ⟨hns, rfl, by simp [hns]⟩,
      fun n hn => by simp [destSlots] at hn; omega⟩

public theorem safe_emitReturn {scope : Lower.Scope} {src : Src} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot)
    (hhid : ∀ bytes, scope.result = .hidden bytes → pub scope.hiddenSlot)
    (hsrc : ∀ a o, src = .mem a o → pub a)
    (hlow : Lower.emitReturn scope src alloc = .ok (code, after)) : SafeFlat pub code post := by
  cases hr : scope.result with
  | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [Lower.emitReturn, hr] using hlow); exact .ret
  | words _ _ => cases src with
    | word _ =>
      simp only [Lower.emitReturn, hr] at hlow; split at hlow
      · obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
        exact .seq (safe_sext32 _ _) .ret
      · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact .ret
    | wide _ _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [Lower.emitReturn, hr] using hlow); exact .ret
    | mem a o =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, a₁, hfirst, hrest⟩ := by
        simpa only [Lower.emitReturn, hr, hsw, show Width.w64.bytes = 8 by rfl, M.bind_ok, freshSlot_ok] using hlow
      have ha := hsrc a o rfl
      obtain ⟨hf, hle₁⟩ := safe_bytesToWord (SlotSet.bounded_mono hb (Nat.le_succ _)) ha hb hfirst
      have hb₁ := SlotSet.bounded_mono hb (Nat.le_trans (Nat.le_succ _) hle₁)
      split at hrest
      · split at hrest <;> obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hrest
        · exact .seq hf (.seq (safe_sext32 _ _) .ret)
        · exact .seq hf .ret
      · obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, hsec, rfl, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using hrest
        exact .seq hf (.seq (safe_bytesToWord (SlotSet.bounded_mono hb₁ (Nat.le_succ _)) ha hb₁ hsec).1 .ret)
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow
  | hidden bytes => cases src with
    | mem a o =>
      obtain ⟨_, _, hc, rfl, rfl⟩ := by simpa only [Lower.emitReturn, hr, M.bind_ok, M.pure_ok] using hlow
      exact .seq (safe_copy hb (fun _ _ h => by cases h; exact hsrc a o rfl)
        (fun _ _ h => by cases h; exact hhid bytes hr) (by rintro _ _ _ _ ⟨⟩) (hsw ▸ hc)) .ret
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow

public theorem safe_lowerParams {body : Exp} :
    ∀ {tys : List Ty} {clss : List ParamClass} {slot count : Nat} {alloc after : Alloc}
      {params : Lower.Params},
      Lower.lowerParams .w64 body tys clss slot count alloc = .ok (params, after) →
      SafeFlat (fun _ => False) params.entry (fun _ => False)
  | [], [], _, _, _, _, _, h => by obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h; exact .skip
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [Lower.lowerParams, M.refuse_ok] at h
  | ty :: tys, cls :: clss, slot, count, alloc, after, params, h => by
    have hwb1 : ∀ {a_d : Alloc}, (SlotSet.add (fun _ => False) a_d.nextSlot).Bounded (a_d.nextSlot + 1) :=
      SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
    have hspill : ∀ {bytes : Nat} {a a' : Alloc} {p : Lower.Params},
        (do let off ← allocData .w64 ty; let t ← freshSlot
            let st ← Lower.wordToBytes 8 bytes (.slot slot) t 0
            let pair ← pure (Var.mk ty (.frame off) false, seqs [.frameAddr t off, st])
            let rest ← Lower.lowerParams .w64 body tys clss (slot + (ParamClass.word bytes).wordCount) count
            pure (Lower.Params.mk (pair.1 :: rest.vars) (pair.2.seq rest.entry)) : M Lower.Params) a =
          .ok (p, a') → SafeFlat (fun _ => False) p.entry (fun _ => False) := fun hs => by
      obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _, _, hst, _, _, ⟨rfl, rfl⟩, _, _, hrest, rfl, rfl⟩ := by
        simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using hs
      exact .seq (SafeFlatBr.seq .frameAddr (safe_wordToBytes hwb1 (by simp) hst)).drop_add
        (safe_lowerParams hrest)
    simp only [Lower.lowerParams] at h; cases cls with
    | none | ref | slice =>
      obtain ⟨⟨_, _⟩, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, hrest, rfl, rfl⟩ := by
        simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using h
      exact .seq .skip (safe_lowerParams hrest)
    | word _ => cases ty with
      | scalar s =>
        dsimp only at h; split at h; · exact hspill h
        · obtain ⟨⟨_, _⟩, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, hrest, rfl, rfl⟩ := by
            simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using h
          exact .seq ((safe_canonOf s slot).weaken_post fun _ => False.elim) (safe_lowerParams hrest)
      | _ => exact hspill h
    | wide =>
      dsimp only at h; split at h
      · obtain ⟨_, _, _, _, _, ⟨rfl, rfl⟩, _, _, hs1, _, _, hs2, _, _, ⟨rfl, rfl⟩, _, _, hrest, rfl, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using h
        exact .seq (SafeFlatBr.seq .frameAddr (.seq (safe_wordToBytes hwb1 (by simp) hs1)
          (safe_wordToBytes (SlotSet.bounded_mono hwb1 (grows_wordToBytes _ _ _ _ _ _ _ _ hs1).slots)
            (by simp) hs2))).drop_add (safe_lowerParams hrest)
      · obtain ⟨⟨_, _⟩, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, hrest, rfl, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using h
        exact .seq .skip (safe_lowerParams hrest)

private theorem safe_argWords {scope : Lower.Scope} {cCall : Bool} {cls : ParamClass} {a : Atom}
    {ws : List Flat.Operand} (hsw : scope.width = .w64) (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.argWords scope cCall cls a alloc = .ok ((code, ws), after)) :
    SafeFlat pub code pub := by
  cases cls with
  | none => obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hlow; exact .skip
  | ref =>
    obtain ⟨⟨_, _⟩, _, hc, ⟨rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.argWords, M.bind_ok, M.pure_ok, Prod.mk.injEq] using hlow
    exact safe_atomOperand hsw hb hc
  | slice =>
    obtain ⟨⟨_, src, _⟩, _, hsrc, htail⟩ := by simpa only [Lower.argWords, M.bind_ok] using hlow
    cases src <;> try (simp [M.refuse_ok] at htail; done)
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail; exact (safe_atomSrc_step hb hsrc).1
  | word _ =>
    obtain ⟨⟨_, src, _⟩, _, hsrc, htail⟩ := by simpa only [Lower.argWords, M.bind_ok] using hlow
    obtain ⟨hs₁, hsp_b, haddr, _⟩ := safe_atomSrc_step (pub := pub) hb hsrc
    have hg := grows_atomSrc scope a alloc _ _ hsrc
    cases src with
    | word _ =>
      simp only [hsw, show Width.w64.bits = 64 by rfl, ↓reduceIte] at htail
      split at htail
      · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using htail
        exact .seq hs₁ ((safe_sext32 _ _).drop hb hg.slots)
      · split at htail
        · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := by
            simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using htail
          exact .seq hs₁ ((SafeFlatBr.bin_nvl rfl).drop hb hg.slots)
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail; exact hs₁
    | mem addr off =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, hrd, hrest⟩ := by
        simpa only [hsw, show Width.w64.bytes = 8 by rfl, M.bind_ok, freshSlot_ok] using htail
      obtain ⟨rfl, _⟩ := haddr addr off rfl
      have hrd_sf := (safe_bytesToWord (pub := pub.add alloc.nextSlot)
        (SlotSet.bounded_mono hsp_b (Nat.le_succ _)) (by simp) hsp_b hrd).1.drop_add
      split at hrest <;> obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hrest
      · exact .seq hs₁ (.seq hrd_sf ((safe_sext32 _ _).drop hb hg.slots))
      · exact .seq hs₁ hrd_sf
    | _ => exact (M.refuse_ok.1 htail).elim
  | wide =>
    obtain ⟨⟨_, _, _⟩, _, ⟨⟨_, src, _⟩, mid, hsrc, htail⟩, hret⟩ := by
      simpa only [Lower.argWords, atomWide, M.bind_ok] using hlow
    obtain ⟨hs₁, hsp_b, haddr, _⟩ := safe_atomSrc_step (pub := pub) hb hsrc
    cases src with
    | wide _ _ =>
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hret; exact hs₁
    | mem addr off =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, hacc, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
        simpa only [hsw, show Width.w64.bytes = 8 by rfl, M.bind_ok, freshSlot_ok, M.pure_ok,
          Prod.mk.injEq] using htail
      obtain ⟨_, rfl⟩ := accessOf_ok hacc; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hret
      obtain ⟨rfl, _⟩ := haddr addr off rfl
      exact (SafeFlatBr.seq hs₁ (.seq ((SafeFlatBr.load (by simp)).drop hsp_b (Nat.le_refl _))
        ((SafeFlatBr.load (by simp)).drop hsp_b (Nat.le_succ _)))).drop_add
    | _ => exact (M.refuse_ok.1 htail).elim

public theorem safe_argsWords {scope : Lower.Scope} {cCall : Bool} :
    ∀ {clss : List ParamClass} {args : List Atom} {alloc after : Alloc}
      {code : Flat.Stmt} {ws : List Flat.Operand},
      scope.width = .w64 → pub.Bounded alloc.nextSlot →
      Lower.argsWords scope cCall clss args alloc = .ok ((code, ws), after) → SafeFlat pub code pub
  | [], [], _, _, _, _, _, _, h => by obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 h; exact .skip
  | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, h => by
    simp [Lower.argsWords, M.refuse_ok] at h
  | c :: cs, a :: as, alloc, _, _, _, hsw, hb, h => by
    obtain ⟨⟨_, _⟩, _, h1, ⟨_, _⟩, _, h2, ⟨rfl, rfl⟩, rfl⟩ := by
      simpa only [Lower.argsWords, M.bind_ok, M.pure_ok, Prod.mk.injEq] using h
    exact .seq (safe_argWords hsw hb h1)
      (safe_argsWords hsw (SlotSet.bounded_mono hb (grows_argWords scope cCall c a alloc _ _ h1).slots) h2)

public theorem safe_hiddenOf {scope : Lower.Scope} {sig : Sig} {res : ResultClass} {dest : Dest}
    {hid : Hidden} (hsw : scope.width = .w64) (hb : pub.Bounded alloc.nextSlot)
    (hdest : ∀ b p, dest = .mem b p → pub b) (hpair_lt : ∀ g, dest = .pair g → g < alloc.nextSlot)
    (hlow : Lower.hiddenOf scope sig res dest alloc = .ok (hid, after)) :
    ∃ pub', SafeFlat pub hid.code pub' ∧ pub'.Le pub ∧ pub'.Bounded after.nextSlot ∧
      SafeFlat pub' hid.copyOut (pub'.clear (destWrites dest)) ∧
      (∀ b p, hid.dest = .mem b p → pub' b) := by
  cases res with
  | none | words _ _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨pub, .skip, fun _ h => h, hb, SafeFlatBr.skip.weaken_post fun _ h => h.1, hdest⟩
  | hidden _ =>
    obtain ⟨⟨_, d, src⟩, a₁, ht, ⟨a, o⟩, a₂, hm, _, _, ⟨rfl, rfl⟩, _, _, hout, rfl, rfl⟩ := by
      simpa only [Lower.hiddenOf, hsw, M.bind_ok, freshSlot_ok, M.pure_ok] using hlow
    obtain ⟨rfl, rfl⟩ : d = .mem a o ∧ a₁ = a₂ := by
      cases d <;> simp [memDest, M.pure_ok, M.refuse_ok] at hm; exact ⟨by rw [hm.1.1, hm.1.2], hm.2⟩
    obtain ⟨ht_sf, ha_spec, _⟩ := safe_tempFor (pub := pub) ht
    obtain ⟨rfl, rfl, ha_lt⟩ := ha_spec a o rfl
    have hg_out := grows_copy .w64 sig.result (.mem alloc.nextSlot 0) dest _ _ _ hout
    let pub' := pub.add alloc.nextSlot
    have hb_a₁ : pub'.Bounded a₁.nextSlot := SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) ha_lt
    refine ⟨pub', .seq ht_sf ((SafeFlatBr.bin_nvl rfl).drop hb_a₁ (Nat.le_refl _)),
      SlotSet.le_add _, SlotSet.bounded_mono (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _)) hg_out.slots,
      safe_copy (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _)) (fun _ _ h => by cases h; simp [pub'])
        (fun b p hdp => .inr (hdest b p hdp))
        (fun _ _ g h hdg => by cases h; have := hpair_lt g hdg; omega) hout, by rintro _ _ ⟨⟩⟩

public theorem safe_resultCodeOf {ty : Ty} {res : ResultClass} {dsts : List Nat} {dest : Dest}
    (hb : pub.Bounded alloc.nextSlot) (hdest : ∀ b p, dest = .mem b p → pub b)
    (hlow : Lower.resultCodeOf .w64 ty res dsts dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ h => h.1
  cases res with
  | none | hidden _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post hcl
  | words count _ => match count, dsts with
    | 1, [r] =>
      simp only [Lower.resultCodeOf] at hlow; split at hlow
      · exact safe_copy hb (by rintro _ _ ⟨⟩) hdest (by rintro _ _ _ ⟨⟩ _) hlow
      · cases dest with
        | mem a o =>
          exact (safe_wordToBytes hb (hdest a o rfl)
            (by simpa [show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post hcl
        | _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post hcl
    | 2, [r1, r2] =>
      simp only [Lower.resultCodeOf, not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hlow
      cases dest with
      | mem a o =>
        obtain ⟨_, _, hlo, _, _, hhi, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using hlow
        exact (SafeFlatBr.seq (safe_wordToBytes hb (hdest a o rfl)
            (by simpa [show Width.w64.bytes = 8 by rfl] using hlo))
          (safe_wordToBytes (SlotSet.bounded_mono hb (grows_wordToBytes _ _ _ _ _ _ _ _ hlo).slots)
            (hdest a o rfl) (by simpa [show Width.w64.bytes = 8 by rfl] using hhi))).weaken_post hcl
      | _ => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post hcl
    | 0, _ | _ + 3, _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact SafeFlatBr.skip.weaken_post hcl
end SafeRules

/-! ## Callee leakage assumptions, `CtInv`, and `ctPub` -/

/-- Assumptions on the `fnLeak` traces of callees for `lowerFn_ct_sound`. -/
public structure FlatCalleesLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (e : Exp) : Prop where
  fns :
    ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
      ∀ (w₁ w₂ : World) (vals₁ vals₂ : List Val) (words₁ words₂ : List (Word 64))
        (mem₁ mem₂ : Memory) (conv : Convention) (paramTrees : List LabelTree) (slices : List Bool),
        Convention.ofSig .w64 sig = .ok conv → paramTrees.length = sig.params.length →
        slices.length ≤ sig.params.length →
        (∀ own, lctx₁.labels (.fn sym) = some own →
          ∃ inst, paramTrees = own.paramTreesList.map (·.at inst) ∧ slices = own.slices) →
        (lctx₁.labels (.fn sym) = none →
          paramTrees = sig.params.map (fun _ => .leaf false) ∧
            slices = sig.params.map (fun _ => false)) →
        PublicAgree paramTrees vals₁ vals₂ → ShapeAgree slices vals₁ vals₂ →
        publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂ →
        (argsView .w64 mem₁ conv.params sig.params vals₁
          (Lower.paramWords conv (words₁.map (·.toNat)))).represents = true →
        (argsView .w64 mem₂ conv.params sig.params vals₂
          (Lower.paramWords conv (words₂.map (·.toNat)))).represents = true →
        lctx₁.fnLeak sym w₁ words₁ mem₁ = lctx₂.fnLeak sym w₂ words₂ mem₂ ∧
          lctx₁.fnLeak sym w₁ words₁ mem₁ ≠ none

@[expose] public def RefAgree (cells : List LabelCheck.Cell) (st₁ st₂ : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
    st₁.cells[idx]? = st₂.cells[idx]?

@[expose] public def DestAgree (alloc : Alloc) (dest : Dest) (fst₁ fst₂ : Flat.State 64) : Prop :=
  (∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < alloc.nextSlot) ∧
  (∀ g, dest = .pair g → g < alloc.nextSlot)

public theorem DestAgree.nonMem {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (h : ∀ a o, dest ≠ .mem a o) (hp : ∀ g, dest = .pair g → g < alloc.nextSlot) :
    DestAgree alloc dest fst₁ fst₂ := ⟨fun a o heq => absurd heq (h a o), hp⟩

public theorem DestAgree.of_onlyFresh {a₀ a₁ : Alloc} {dest : Dest}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (hd : DestAgree a₀ dest fst₁ fst₂)
    (hg : Alloc.Grows a₀ a₁) (of₁ : OnlyFresh a₀ fst₁ fst₁') (of₂ : OnlyFresh a₀ fst₂ fst₂') :
    DestAgree a₁ dest fst₁' fst₂' :=
  ⟨fun a o heq => by
    obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
    exact ⟨by rw [of₁.slots a hlt, of₂.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩,
   fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩

public theorem DestAgree.bounded {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (hd : DestAgree alloc dest fst₁ fst₂) : (SlotSet.ofDest dest).Bounded alloc.nextSlot := fun _ hk => by
  cases dest <;> simp at hk; exact hk ▸ (hd.1 _ _ rfl).2

public theorem DestAgree.frameAgree {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (hd : DestAgree alloc dest fst₁ fst₂) (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr) :
    FrameAgree (SlotSet.ofDest dest) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by cases dest <;> simp at hk; exact hk ▸ (hd.1 _ _ rfl).1⟩

/-- The paired invariant connecting two Core states and their lowered Flat states. -/
public structure CtInv (run₁ run₂ : Lower.Sim.Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (cells : List LabelCheck.Cell) (scope : Lower.Scope) (alloc : Alloc)
    (st₁ st₂ : Core.State) (fst₁ fst₂ : Flat.State 64) : Prop where
  inv₁ : Inv run₁ scope alloc st₁ fst₁
  inv₂ : Inv run₂ scope alloc st₂ fst₂
  rel : LabelSound.Rel lctx₁.labels cells st₁ st₂
  refAgree : RefAgree cells st₁ st₂
  hsl : lctx₁.labels = lctx₂.labels
  ctx₁ : run₁.flat = lctx₁.ctx
  ctx₂ : run₂.flat = lctx₂.ctx
  dataAddrEq : fst₁.frame.dataAddr = fst₂.frame.dataAddr
  hiddenEq : run₁.hidden = run₂.hidden
  targetsEq : run₁.targets = run₂.targets
  freeEq : run₁.free = run₂.free

@[simp, expose] public def ctPub (scope : Lower.Scope) (dest : Dest) : SlotSet :=
  SlotSet.or (match scope.result with | .hidden _ => .ofSlot scope.hiddenSlot | _ => fun _ => False)
    (.ofDest dest)

section CtInvOps
variable {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
  {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
  {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}

public theorem CtInv.cellsOf_eq (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    cellsOf run₁ scope = cellsOf run₂ scope := by
  have hda : run₁.dataAddr = run₂.dataAddr := by rw [← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
  simp only [cellsOf, hda, ct.targetsEq]

public theorem CtInv.homeIn_eq (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    homeIn run₁ scope = homeIn run₂ scope := by funext p; simp only [homeIn, ct.cellsOf_eq]

public theorem CtInv.tick (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁.tick st₂.tick
      { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
  { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }

public theorem CtInv.ofFresh (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    {a₁ : Alloc} {fst₁' fst₂' : Flat.State 64} (hg : Alloc.Grows alloc a₁)
    (of₁ : OnlyFresh alloc fst₁ fst₁') (of₂ : OnlyFresh alloc fst₂ fst₂') :
    CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₁ st₁ st₂ fst₁' fst₂' :=
  { ct with inv₁ := (of₁.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg),
            inv₂ := (of₂.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg),
            dataAddrEq := of₁.dataAddr.trans (ct.dataAddrEq.trans of₂.dataAddr.symm) }

public theorem ctPub_bounded {run : Run .w64} {dest : Dest} (halloc : Allocated run scope alloc)
    (hdest : DestAgree alloc dest fst₁ fst₂) : (ctPub scope dest).Bounded alloc.nextSlot := fun k hk =>
  hk.elim (fun h => by cases hres : scope.result <;> simp [hres] at h; subst h
                       exact halloc.hidden _ (by simp [hiddenSlots, hres]))
    (hdest.bounded k)

public theorem CtInv.frameAgree {dest : Dest}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hd : DestAgree alloc dest fst₁ fst₂) : FrameAgree (ctPub scope dest) fst₁ fst₂ :=
  FrameAgree.or ⟨ct.dataAddrEq, fun k hk => by
    cases hres : scope.result <;> simp [hres] at hk; subst hk
    have hm : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hres]
    rw [ct.inv₁.hidden _ hm, ct.inv₂.hidden _ hm, ct.hiddenEq]⟩ (hd.frameAgree ct.dataAddrEq)
end CtInvOps

end Millipede.LowerCt

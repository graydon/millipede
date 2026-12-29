module

public import Millipede.Backend.FlatLeakage
public import Millipede.Compile.CtSound
public import Millipede.Compile.LowerSim

/-!
# Base abstractions and `SafeFlat` information-flow logic for constant-time lowering

Provides the shared predicates, relational combinators, and primitive safety lemmas used by
`Millipede.Compile.LowerCtAtoms`, `Millipede.Compile.LowerCtExpr`, and `Millipede.Compile.LowerCt`
to prove that lowering preserves constant-time leakage traces.

The module is organized into five layers:
- `ctLowerOk`, `ctLowerFnOk`, and `retryLetTree_ok` define the extra lowering-side constant-time
  checks.
- `SameLeak` and its sequencing, branch, and loop combinators compose relational leakage equality.
- `SafeFlatBr`, `flatSafe`, and `flatSafe_sound` establish semantic information-flow safety for
  straight-line and structured Flat code.
- `safe_canonOf` through `safe_resultCodeOf` prove `SafeFlat` for every lowering helper in
  `Millipede.Compile.Lower`.
- `PairRuns`, `FlatCalleesLeak`, `DestAgree`, and `CtInv` bundle the paired simulation and label
  invariants threaded through expression and function lowering proofs.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat

/-! ## Monadic unpacking and growth wrappers -/

/-- Unpack a monadic bind in `M` into its intermediate value, allocator state, and step proofs. -/
public theorem mBind_ok {α β : Type} {m : M α} {f : α → M β} :
    ∀ {a a' r}, (m >>= f) a = .ok (r, a') → ∃ v mid, m a = .ok (v, mid) ∧ f v mid = .ok (r, a') :=
  fun h => M.bind_ok.1 h

/-- Unpack a `freshSlot` bind, substituting the allocated slot and bumped allocator state. -/
public theorem freshSlot_bind_ok {α : Type} {f : Nat → M α} :
    ∀ {a a' r}, (freshSlot >>= f) a = .ok (r, a') →
      f a.nextSlot { a with nextSlot := a.nextSlot + 1 } = .ok (r, a') := by
  intro a a' r h
  obtain ⟨n, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- Unpack a `freshSlot` followed immediately by `pure`. -/
public theorem freshSlot_pure_ok {α : Type} {f : Nat → α} :
    ∀ {a a' r}, (freshSlot >>= fun n => pure (f n)) a = .ok (r, a') →
      f a.nextSlot = r ∧ { a with nextSlot := a.nextSlot + 1 } = a' :=
  fun h => M.pure_ok.1 (freshSlot_bind_ok h)

/-- Unpack a `pure` bind in `M`. -/
public theorem mPure_bind_ok {α β : Type} {v : α} {f : α → M β} :
    ∀ {a a' r}, (pure v >>= f) a = .ok (r, a') → f v a = .ok (r, a') := by
  intro a a' r h
  obtain ⟨v', mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hstep.1
  exact hstep.2

/-- A `Lower.refuse` followed by a bind in `M` never succeeds. -/
public theorem mRefuse_bind_ok {α β : Type} {msg : String} {f : α → M β} :
    ∀ {a a' r}, (Lower.refuse msg >>= f) a = .ok (r, a') → False := by
  intro a a' r h
  obtain ⟨_, _, hstep⟩ := M.bind_ok.1 h
  exact (M.refuse_ok.1 hstep.1).elim

/-- Unpack `Except.bind` into its intermediate value and step proofs. -/
public theorem exBind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} :
    ∀ {r}, (m >>= f) = .ok r → ∃ v, m = .ok v ∧ f v = .ok r :=
  fun h => except_bind_ok.1 h

/-- Rewrite the Flat execution context of a `Reaches` derivation. -/
public theorem Reaches.of_ctx {w : Nat} {ctx₁ ctx₂ : Flat.Ctx w} :
    ∀ {s a b}, ctx₁ = ctx₂ → Reaches ctx₁ s a b → Reaches ctx₂ s a b := by
  intro s a b h r
  rwa [← h]

/-- Implicit-argument growth wrapper for `Lower.atomSrc`. -/
public theorem grows_atomSrc' :
    ∀ {scope atom a a' res}, Lower.atomSrc scope atom a = .ok (res, a') → Alloc.Grows a a' :=
  fun {scope atom a a' res} h => grows_atomSrc scope atom a res a' h

/-- Implicit-argument growth wrapper for `Lower.atomOperand`. -/
public theorem grows_atomOperand' :
    ∀ {scope atom a a' res}, Lower.atomOperand scope atom a = .ok (res, a') → Alloc.Grows a a' :=
  fun {scope atom a a' res} h => grows_atomOperand scope atom a res a' h

/-- Implicit-argument growth wrapper for `Lower.resolvePlace`. -/
public theorem grows_resolvePlace' :
    ∀ {scope p a a' res}, Lower.resolvePlace scope p a = .ok (res, a') → Alloc.Grows a a' :=
  fun {scope p a a' res} h => grows_resolvePlace scope p a res a' h

/-- Implicit-argument growth wrapper for `Lower.copy`. -/
public theorem grows_copy' :
    ∀ {w ty src dest a a' code}, Lower.copy w ty src dest a = .ok (code, a') → Alloc.Grows a a' :=
  fun {w ty src dest a a' code} h => grows_copy w ty src dest a code a' h

/-- Implicit-argument growth wrapper for `Lower.wordToBytes`. -/
public theorem grows_wordToBytes' :
    ∀ {wb size dst off word a a' code},
      Lower.wordToBytes wb size word dst off a = .ok (code, a') → Alloc.Grows a a' :=
  fun {wb size dst off word a a' code} h => grows_wordToBytes wb size word dst off a code a' h

/-- Implicit-argument growth wrapper for `Lower.homeFor`. -/
public theorem grows_homeFor' :
    ∀ {w ty borrowed a a' home}, Lower.homeFor w ty borrowed a = .ok (home, a') → Alloc.Grows a a' :=
  fun {w ty borrowed a a' home} h => grows_homeFor w ty borrowed a home a' h

/-- Implicit-argument growth wrapper for `Lower.homeDest`. -/
public theorem grows_homeDest' :
    ∀ {w ty home a a' res}, Lower.homeDest w ty home a = .ok (res, a') → Alloc.Grows a a' :=
  fun {w ty home a a' res} h => grows_homeDest w ty home a res a' h

/-- Implicit-argument growth wrapper for `Lower.tempFor`. -/
public theorem grows_tempFor' :
    ∀ {w ty a a' res}, Lower.tempFor w ty a = .ok (res, a') → Alloc.Grows a a' :=
  fun {w ty a a' res} h => grows_tempFor w ty a res a' h

/-- Implicit-argument growth wrapper for `Lower.lowerExp`. -/
public theorem grows_lowerExp' :
    ∀ {scope e dest a a' code}, lowerExp scope e dest a = .ok (code, a') → Alloc.Grows a a' :=
  fun {scope e dest a a' code} h => lowerExp_grows e scope dest a code a' h

/-- Implicit-argument growth wrapper for `Lower.lowerCases`. -/
public theorem grows_lowerCases' :
    ∀ {scope cases arms dflt op dest a a' code},
      lowerCases scope cases arms dflt op dest a = .ok (code, a') → Alloc.Grows a a' :=
  fun {scope cases arms dflt op dest a a' code} h =>
    lowerCases_grows arms scope cases dflt op dest a code a' h

/-- Implicit-argument growth wrapper for `Lower.lowerArms`. -/
public theorem grows_lowerArms' :
    ∀ {scope payloads arms k op pay dest a a' code},
      lowerArms scope payloads arms k op pay dest a = .ok (code, a') → Alloc.Grows a a' :=
  fun {scope payloads arms k op pay dest a a' code} h =>
    lowerArms_grows arms scope payloads k op pay dest a code a' h

/-- Implicit-argument growth wrapper for `Lower.argWords`. -/
public theorem grows_argWords' :
    ∀ {scope cCall cls atom a a' res},
      Lower.argWords scope cCall cls atom a = .ok (res, a') → Alloc.Grows a a' :=
  fun {scope cCall cls atom a a' res} h => grows_argWords scope cCall cls atom a res a' h

/-- Implicit-argument growth wrapper for `Lower.argsWords`. -/
public theorem grows_argsWords' :
    ∀ {scope cCall clss args a a' res},
      Lower.argsWords scope cCall clss args a = .ok (res, a') → Alloc.Grows a a' :=
  fun {scope cCall clss args a a' res} h => grows_argsWords scope cCall clss args a res a' h

/-- Implicit-argument growth wrapper for `Lower.hiddenOf`. -/
public theorem grows_hiddenOf' :
    ∀ {scope sig res dest a a' hid},
      Lower.hiddenOf scope sig res dest a = .ok (hid, a') → Alloc.Grows a a' :=
  fun {scope sig res dest a a' hid} h => grows_hiddenOf scope sig res dest a hid a' h

/-- Implicit-argument growth wrapper for `Lower.callStmtOf`. -/
public theorem grows_callStmtOf' :
    ∀ {scope callee hw ws dsts a a' stmt},
      Lower.callStmtOf scope callee hw ws dsts a = .ok (stmt, a') → Alloc.Grows a a' :=
  fun {scope callee hw ws dsts a a' stmt} h =>
    grows_callStmtOf scope callee hw ws dsts a stmt a' h

/-- Implicit-argument growth wrapper for `Lower.emitReturn`. -/
public theorem grows_emitReturn' :
    ∀ {scope src a a' code}, Lower.emitReturn scope src a = .ok (code, a') → Alloc.Grows a a' :=
  fun {scope src a a' code} h => grows_emitReturn scope src a code a' h

/-- Implicit-argument growth wrapper for `Lower.lowerParams`. -/
public theorem grows_lowerParams' :
    ∀ {w body tys clss slot count a a' params},
      Lower.lowerParams w body tys clss slot count a = .ok (params, a') → Alloc.Grows a a' :=
  fun {w body tys clss slot count a a' params} h =>
    grows_lowerParams w body tys clss slot count a params a' h

/-- Implicit-argument growth wrapper for `Lower.zeroBytes`. -/
public theorem grows_zeroBytes' :
    ∀ {step bytes addr off a a' code},
      Lower.zeroBytes step bytes addr off a = .ok (code, a') → Alloc.Grows a a' :=
  fun {step bytes addr off a a' code} h => grows_zeroBytes step bytes addr off a code a' h

/-- Implicit-argument growth wrapper for `Lower.indexAddr`. -/
public theorem grows_indexAddr' :
    ∀ {base idx sz a a' res}, Lower.indexAddr base idx sz a = .ok (res, a') → Alloc.Grows a a' :=
  fun {base idx sz a a' res} h => grows_indexAddr base idx sz a res a' h

/-- Implicit-argument wrapper for `CtSound.ctCheck_implies_check`. -/
public theorem ctCheck_implies_check' :
    ∀ {scope cells inLoop e out},
      LabelCheck.ctCheck scope cells inLoop e = .ok out →
      LabelCheck.check scope cells inLoop e = .ok out :=
  fun {scope cells inLoop e out} h => CtSound.ctCheck_implies_check scope cells inLoop e out h

/-- Implicit-argument wrapper for `CtSound.ctCheck_exit_false`. -/
public theorem ctCheck_exit_false' :
    ∀ {scope cells e out}, LabelCheck.ctCheck scope cells false e = .ok out → out.exit = false :=
  fun {scope cells e out} h => CtSound.ctCheck_exit_false scope cells e out h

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

/-- If `retryBody` succeeds, `f` succeeds at `retryLetTree`. Proved by structural induction on the
retry fuel. -/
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
    | ok _ =>
      simp only [hf, unbind, Except.ok.injEq] at h
      rw [← h]
      exact hf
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
          | isFalse hne =>
            simp [hd, hne] at h ⊢
            exact retryLetTree_ok h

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

/-- Extra constant-time checks on a list of match or switch arms. -/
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

/-- Two Flat runs of `stmt` emit the same leakage trace at some fuels. -/
@[expose] public def SameLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop :=
  ∃ f₁ f₂ tr,
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = some tr ∧ Flat.Stmt.leak lctx₂ f₂ stmt fst₂ = some tr

/-- Two non-`outOfFuel` Flat executions of the same statement from the same state agree.
Follows by raising both fuels to their maximum via `Flat.exec_fuel_le`. -/
private theorem exec_det {w : Nat} {ctx : Flat.Ctx w} :
    ∀ {stmt st f₁ f₂ o₁ o₂}, Flat.exec ctx f₁ stmt st = o₁ → o₁ ≠ .outOfFuel →
      Flat.exec ctx f₂ stmt st = o₂ → o₂ ≠ .outOfFuel → o₁ = o₂ :=
  fun h₁ hne₁ h₂ hne₂ => (Flat.exec_fuel_le (Nat.le_max_left _ _) h₁ hne₁).symm.trans
    (Flat.exec_fuel_le (Nat.le_max_right _ _) h₂ hne₂)

/-- `Reaches` is deterministic with respect to the final state. -/
public theorem reaches_det :
    ∀ {ctx₁ ctx₂ : Flat.Ctx 64} {stmt fst fst' fst''}, ctx₁ = ctx₂ →
      Reaches ctx₁ stmt fst fst' → Reaches ctx₂ stmt fst fst'' → fst' = fst'' := by
  intro ctx₁ ctx₂ stmt fst fst' fst'' hctx r₁ r₂
  subst hctx
  exact Flat.Outcome.normal.inj (exec_det r₁.choose_spec (by simp) r₂.choose_spec (by simp))

/-- Any non-`outOfFuel` Flat execution uses positive fuel. -/
private theorem exec_pos {w : Nat} {ctx : Flat.Ctx w} :
    ∀ {stmt st f o}, Flat.exec ctx f stmt st = o → o ≠ .outOfFuel → ∃ n, f = n + 1 := by
  intro stmt st f o h hne
  cases f with
  | zero => exact absurd (by simpa [Flat.exec] using h.symm) hne
  | succ n => exact ⟨n, rfl⟩

/-- Inverting `Reaches` on a sequence yields an intermediate state reached by the first
statement and from which the second statement reaches the end. -/
public theorem Reaches.seq_inv {w : Nat} {ctx : Flat.Ctx w} :
    ∀ {first second st out}, Reaches ctx (.seq first second) st out →
      ∃ mid, Reaches ctx first st mid ∧ Reaches ctx second mid out := by
  intro first second st out h
  obtain ⟨f, hf⟩ := h
  obtain ⟨n, rfl⟩ := exec_pos hf (by simp)
  simp only [Flat.exec] at hf
  cases ha : Flat.exec ctx n first st <;> simp [ha] at hf
  exact ⟨_, ⟨n, ha⟩, ⟨n, hf⟩⟩

/-- If a sequence does not get stuck or run out of fuel and its first statement reaches `mid`,
then its second statement produces the same outcome from `mid`. -/
public theorem exec_seq_not_stuck {ctx : Flat.Ctx 64} :
    ∀ {first second st mid f o}, Flat.exec ctx f (.seq first second) st = o →
      o ≠ .outOfFuel → o ≠ .stuck → Reaches ctx first st mid →
      ∃ f', Flat.exec ctx f' second mid = o := by
  intro first second st mid f o he hne hns ra
  obtain ⟨n, rfl⟩ := exec_pos he hne
  simp only [Flat.exec] at he
  cases ha : Flat.exec ctx n first st with
  | normal m =>
    rw [ha] at he
    obtain rfl := reaches_det rfl ⟨n, ha⟩ ra
    exact ⟨n, he⟩
  | outOfFuel => exact absurd (by simpa [ha] using he.symm) hne
  | stuck => exact absurd (by simpa [ha] using he.symm) hns
  | branch _ _ | ret _ _ => cases exec_det ha (by simp) ra.choose_spec (by simp)

/-- Two leakage traces witnessing a `SameLeak` relation must be equal. Follows by fuel
monotonicity on both sides. -/
public theorem SameLeak.leak_eq {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (h : SameLeak lctx₁ lctx₂ stmt fst₁ fst₂) :
    ∀ {f₁ f₂ tr₁ tr₂}, Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = some tr₁ →
      Flat.Stmt.leak lctx₂ f₂ stmt fst₂ = some tr₂ → tr₁ = tr₂ := by
  intro f₁ f₂ tr₁ tr₂ h₁ h₂
  obtain ⟨g₁, g₂, hrest⟩ := h
  obtain ⟨_, l₁, l₂⟩ := hrest
  exact (Option.some.inj ((Flat.Stmt.leak_fuel_le (Nat.le_max_left f₁ g₁) h₁).symm.trans
    (Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ g₁) l₁))).trans
    (Option.some.inj ((Flat.Stmt.leak_fuel_le (Nat.le_max_left g₂ f₂) l₂).symm.trans
      (Flat.Stmt.leak_fuel_le (Nat.le_max_right g₂ f₂) h₂)))

/-- Adding a constant cost offset to a Flat state does not change `Stmt.leak`. Proved by
structural induction on fuel using `exec_addCost`. -/
private theorem leak_addCost {w : Nat} (lctx : Flat.LeakCtx w) (d : Nat) :
    ∀ (fuel : Nat) (stmt : Flat.Stmt) (st : Flat.State w),
      Flat.Stmt.leak lctx fuel stmt { st with cost := st.cost + d } =
        Flat.Stmt.leak lctx fuel stmt st
  | 0, _, _ => rfl
  | fuel + 1, stmt, st => by
    cases stmt with
    | seq first second =>
      simp only [Flat.Stmt.leak, exec_addCost, leak_addCost lctx d fuel first st]
      cases Flat.exec lctx.ctx fuel first st <;> cases Flat.Stmt.leak lctx fuel first st <;>
        simp [Flat.Outcome.addCost, leak_addCost lctx d fuel]
    | ite _ _ _ =>
      simp only [Flat.Stmt.leak]
      split <;> simp [leak_addCost lctx d fuel]
    | block body => exact leak_addCost lctx d fuel body st
    | loop body =>
      simp only [Flat.Stmt.leak, exec_addCost, leak_addCost lctx d fuel body st]
      cases Flat.exec lctx.ctx fuel body st with
      | branch k _ =>
        cases k <;> cases Flat.Stmt.leak lctx fuel body st <;>
          simp [Flat.Outcome.addCost, leak_addCost lctx d fuel]
      | _ => cases Flat.Stmt.leak lctx fuel body st <;> simp [Flat.Outcome.addCost]
    | _ => rfl

/-- Drop additive cost charges on both sides of `SameLeak`. -/
public theorem SameLeak.uncharge {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} {d₁ d₂ : Nat}
    (h : SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + d₁ }
      { fst₂ with cost := fst₂.cost + d₂ }) : SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ := by
  obtain ⟨f₁, f₂, hrest⟩ := h
  obtain ⟨tr, l₁, l₂⟩ := hrest
  rw [leak_addCost] at l₁ l₂
  exact ⟨f₁, f₂, tr, l₁, l₂⟩

/-- Lift one `Flat.exec` and two `Stmt.leak` calls to their common maximum fuel. -/
private theorem exec_leak_pair {lctx : Flat.LeakCtx 64} :
    ∀ {s₁ s₂ st mid f₁ f₂ f₃ o t₁ t₂}, Flat.exec lctx.ctx f₁ s₁ st = o → o ≠ .outOfFuel →
      Flat.Stmt.leak lctx f₂ s₁ st = some t₁ → Flat.Stmt.leak lctx f₃ s₂ mid = some t₂ →
      let m := max f₁ (max f₂ f₃)
      Flat.exec lctx.ctx m s₁ st = o ∧ Flat.Stmt.leak lctx m s₁ st = some t₁ ∧
        Flat.Stmt.leak lctx m s₂ mid = some t₂ :=
  fun he hne hl₁ hl₂ =>
    ⟨Flat.exec_fuel_le (Nat.le_max_left _ _) he hne,
      Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hl₁,
      Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hl₂⟩

/-- Compose `SameLeak` sequentially when the first statement terminates normally on both runs. -/
public theorem SameLeak.seq_normal {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {first second fst₁ fst₂ mid₁ mid₂},
      Reaches lctx₁.ctx first fst₁ mid₁ → Reaches lctx₂.ctx first fst₂ mid₂ →
      SameLeak lctx₁ lctx₂ first fst₁ fst₂ → SameLeak lctx₁ lctx₂ second mid₁ mid₂ →
      SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  intro first second fst₁ fst₂ mid₁ mid₂ r₁ r₂ ha hb
  obtain ⟨f₁, er₁⟩ := r₁
  obtain ⟨f₂, er₂⟩ := r₂
  obtain ⟨fa₁, fa₂, haRest⟩ := ha
  obtain ⟨ta, la₁, la₂⟩ := haRest
  obtain ⟨fb₁, fb₂, hbRest⟩ := hb
  obtain ⟨tb, lb₁, lb₂⟩ := hbRest
  obtain ⟨e₁, l₁, l₁'⟩ := exec_leak_pair er₁ (by simp) la₁ lb₁
  obtain ⟨e₂, l₂, l₂'⟩ := exec_leak_pair er₂ (by simp) la₂ lb₂
  exact ⟨max f₁ (max fa₁ fb₁) + 1, max f₂ (max fa₂ fb₂) + 1, ta ++ tb,
    by simp [Flat.Stmt.leak, e₁, l₁, l₁'], by simp [Flat.Stmt.leak, e₂, l₂, l₂']⟩

/-- Compose `SameLeak` sequentially by splitting two reaching derivations of `.seq first second`. -/
public theorem SameLeak.seq_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {first second fst₁ fst₂ mid₁ mid₂ final₁ final₂},
      Reaches lctx₁.ctx first fst₁ mid₁ → Reaches lctx₂.ctx first fst₂ mid₂ →
      Reaches lctx₁.ctx (.seq first second) fst₁ final₁ →
      Reaches lctx₂.ctx (.seq first second) fst₂ final₂ →
      SameLeak lctx₁ lctx₂ first fst₁ fst₂ →
      (Reaches lctx₁.ctx second mid₁ final₁ → Reaches lctx₂.ctx second mid₂ final₂ →
        SameLeak lctx₁ lctx₂ second mid₁ mid₂) →
      SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  intro first second fst₁ fst₂ mid₁ mid₂ final₁ final₂ ra₁ ra₂ r₁ r₂ ha hb
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv r₁
  obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv r₂
  rw [reaches_det rfl rm₁ ra₁] at rb₁
  rw [reaches_det rfl rm₂ ra₂] at rb₂
  exact SameLeak.seq_normal ra₁ ra₂ ha (hb rb₁ rb₂)

/-- Whether a Flat outcome exits a sequence early (`branch` or `ret`). -/
@[expose] public def IsSeqStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ d s', o = .branch d s') ∨ (∃ vs s', o = .ret vs s')

/-- Whether a Flat outcome exits a loop iteration (`normal`, `branch (d + 1)`, or `ret`). -/
@[expose] public def IsLoopStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ s', o = .normal s') ∨ (∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')

/-- Compose `SameLeak` on a sequence whose first statement stops early (`branch` or `ret`). -/
public theorem SameLeak.seq_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {first second fst₁ fst₂ f₁ f₂ o₁ o₂},
      Flat.exec lctx₁.ctx f₁ first fst₁ = o₁ → Flat.exec lctx₂.ctx f₂ first fst₂ = o₂ →
      IsSeqStop o₁ → IsSeqStop o₂ → SameLeak lctx₁ lctx₂ first fst₁ fst₂ →
      SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  intro first second fst₁ fst₂ f₁ f₂ o₁ o₂ e₁ e₂ h₁ h₂ ha
  obtain ⟨fa₁, fa₂, hrest⟩ := ha
  obtain ⟨ta, la₁, la₂⟩ := hrest
  refine ⟨max f₁ fa₁ + 1, max f₂ fa₂ + 1, ta, ?_, ?_⟩
  · rcases h₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₁ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) la₁]
  · rcases h₂ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₂ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) la₂]

/-- Prepend a single `.tick 1` statement to a `SameLeak` derivation. -/
public theorem SameLeak.tick_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {stmt fst₁ fst₂},
      SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + 1 }
        { fst₂ with cost := fst₂.cost + 1 } →
      SameLeak lctx₁ lctx₂ (.seq (.tick 1) stmt) fst₁ fst₂ :=
  fun h => SameLeak.seq_normal (Reaches.tick _ 1) (Reaches.tick _ 1) ⟨1, 1, [], rfl, rfl⟩ h

/-- Peel off a leading `.tick 1` from two reaching derivations and prove `SameLeak` on the tail. -/
public theorem SameLeak.tick_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {stmt fst₁ fst₂ final₁ final₂},
      Reaches lctx₁.ctx (.seq (.tick 1) stmt) fst₁ final₁ →
      Reaches lctx₂.ctx (.seq (.tick 1) stmt) fst₂ final₂ →
      (Reaches lctx₁.ctx stmt { fst₁ with cost := fst₁.cost + 1 } final₁ →
        Reaches lctx₂.ctx stmt { fst₂ with cost := fst₂.cost + 1 } final₂ →
        SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + 1 }
          { fst₂ with cost := fst₂.cost + 1 }) →
      SameLeak lctx₁ lctx₂ (.seq (.tick 1) stmt) fst₁ fst₂ :=
  fun r₁ r₂ hs => SameLeak.seq_tail (Reaches.tick _ 1) (Reaches.tick _ 1) r₁ r₂
    ⟨1, 1, [], rfl, rfl⟩ hs

/-- Prepend a `.mov` statement to a `SameLeak` derivation. -/
public theorem SameLeak.mov_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {dst src rest fst₁ fst₂},
      SameLeak lctx₁ lctx₂ rest
        { fst₁ with frame := fst₁.frame.set dst (src.eval fst₁.frame) }
        { fst₂ with frame := fst₂.frame.set dst (src.eval fst₂.frame) } →
      SameLeak lctx₁ lctx₂ (.seq (.mov dst src) rest) fst₁ fst₂ :=
  fun h => SameLeak.seq_normal (Reaches.mov _ _ _) (Reaches.mov _ _ _) ⟨1, 1, [], rfl, rfl⟩ h

/-- Prepend a fixed-latency `.bin` statement to a `SameLeak` derivation. -/
public theorem SameLeak.bin_nvl_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {dst op lhs rhs rest fst₁ fst₂}, op.isVarLatency = false →
      SameLeak lctx₁ lctx₂ rest
        { fst₁ with frame := fst₁.frame.set dst (op.eval (lhs.eval fst₁.frame) (rhs.eval fst₁.frame)) }
        { fst₂ with frame := fst₂.frame.set dst (op.eval (lhs.eval fst₂.frame) (rhs.eval fst₂.frame)) } →
      SameLeak lctx₁ lctx₂ (.seq (.bin dst op lhs rhs) rest) fst₁ fst₂ :=
  fun {dst op lhs rhs _ fst₁ fst₂} hnvl h =>
    SameLeak.seq_normal (Reaches.bin fst₁ dst op lhs rhs) (Reaches.bin fst₂ dst op lhs rhs)
      ⟨1, 1, [], by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl],
        by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl]⟩ h

/-- `SameLeak` on `.ite` when both runs take the true branch. -/
public theorem SameLeak.ite_true {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {cond thenBr elseBr fst₁ fst₂}, cond.eval fst₁.frame ≠ 0 → cond.eval fst₂.frame ≠ 0 →
      SameLeak lctx₁ lctx₂ thenBr fst₁ fst₂ →
      SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  intro cond thenBr elseBr fst₁ fst₂ hz₁ hz₂ ht
  obtain ⟨f₁, f₂, hrest⟩ := ht
  obtain ⟨tr, l₁, l₂⟩ := hrest
  exact ⟨f₁ + 1, f₂ + 1, .branch true :: tr,
    by simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz₁, l₁],
    by simp [Flat.Stmt.leak, show cond.eval fst₂.frame ≠ 0#64 from hz₂, l₂]⟩

/-- `SameLeak` on `.ite` when both runs take the false branch. -/
public theorem SameLeak.ite_false {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {cond thenBr elseBr fst₁ fst₂}, cond.eval fst₁.frame = 0 → cond.eval fst₂.frame = 0 →
      SameLeak lctx₁ lctx₂ elseBr fst₁ fst₂ →
      SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  intro cond thenBr elseBr fst₁ fst₂ hz₁ hz₂ he
  obtain ⟨f₁, f₂, hrest⟩ := he
  obtain ⟨tr, l₁, l₂⟩ := hrest
  exact ⟨f₁ + 1, f₂ + 1, .branch false :: tr,
    by simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz₁, l₁],
    by simp [Flat.Stmt.leak, show cond.eval fst₂.frame = 0#64 from hz₂, l₂]⟩

/-- Wrap a `SameLeak` derivation inside `.block`. -/
public theorem SameLeak.block {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (h : SameLeak lctx₁ lctx₂ body fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.block body) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, hrest⟩ := h
  obtain ⟨tr, l₁, l₂⟩ := hrest
  exact ⟨f₁ + 1, f₂ + 1, tr, l₁, l₂⟩

/-- Step a `.loop` forward by one continuing iteration (`branch 0`). -/
public theorem SameLeak.loop_step {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {body fst₁ fst₂ mid₁ mid₂ f₁ f₂},
      Flat.exec lctx₁.ctx f₁ body fst₁ = .branch 0 mid₁ →
      Flat.exec lctx₂.ctx f₂ body fst₂ = .branch 0 mid₂ →
      SameLeak lctx₁ lctx₂ body fst₁ fst₂ →
      SameLeak lctx₁ lctx₂ (.loop body) mid₁ mid₂ →
      SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  intro body fst₁ fst₂ mid₁ mid₂ f₁ f₂ e₁ e₂ hb hrest
  obtain ⟨fb₁, fb₂, hbRest⟩ := hb
  obtain ⟨tb, lb₁, lb₂⟩ := hbRest
  obtain ⟨fr₁, fr₂, hrRest⟩ := hrest
  obtain ⟨tr, lr₁, lr₂⟩ := hrRest
  obtain ⟨pe₁, pl₁, pl₁'⟩ := exec_leak_pair e₁ (by simp) lb₁ lr₁
  obtain ⟨pe₂, pl₂, pl₂'⟩ := exec_leak_pair e₂ (by simp) lb₂ lr₂
  exact ⟨max f₁ (max fb₁ fr₁) + 1, max f₂ (max fb₂ fr₂) + 1, tb ++ tr,
    by simp [Flat.Stmt.leak, pe₁, pl₁, pl₁'], by simp [Flat.Stmt.leak, pe₂, pl₂, pl₂']⟩

/-- Exit a `.loop` when both iterations end with a loop-stopping outcome. -/
public theorem SameLeak.loop_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {body fst₁ fst₂ f₁ f₂ o₁ o₂},
      Flat.exec lctx₁.ctx f₁ body fst₁ = o₁ → Flat.exec lctx₂.ctx f₂ body fst₂ = o₂ →
      IsLoopStop o₁ → IsLoopStop o₂ → SameLeak lctx₁ lctx₂ body fst₁ fst₂ →
      SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  intro body fst₁ fst₂ f₁ f₂ o₁ o₂ e₁ e₂ h₁ h₂ hb
  obtain ⟨fb₁, fb₂, hrest⟩ := hb
  obtain ⟨tb, lb₁, lb₂⟩ := hrest
  refine ⟨max f₁ fb₁ + 1, max f₂ fb₂ + 1, tb, ?_, ?_⟩
  · rcases h₁ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₁ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) lb₁]
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) e₂ (by simp),
        Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) lb₂]

/-! ## Semantic `SafeFlat` and straight-line checker `flatSafe`/`flatPost` -/

/-- A predicate identifying the frame slots whose values are known to be public. -/
public abbrev SlotSet := Nat → Prop

/-- Update the membership of slot `k` in `p` to `P`. -/
@[simp, expose] public def SlotSet.set (p : SlotSet) (k : Nat) (P : Prop) : SlotSet :=
  fun i => if i = k then P else p i

/-- Mark slot `k` as public in addition to `p`. -/
@[simp, expose] public def SlotSet.add (p : SlotSet) (k : Nat) : SlotSet := fun i => i = k ∨ p i

/-- Remove every slot listed in `xs` from `p`. -/
@[simp, expose] public def SlotSet.clear (p : SlotSet) (xs : List Nat) : SlotSet :=
  fun i => p i ∧ i ∉ xs

/-- Union of two public slot sets. -/
@[simp, expose] public def SlotSet.or (p q : SlotSet) : SlotSet := fun i => p i ∨ q i

/-- Singleton public slot set `{s}`. -/
@[simp, expose] public def SlotSet.ofSlot (s : Nat) : SlotSet := fun i => i = s

/-- Public base slot of a memory destination, or empty for non-memory destinations. -/
@[simp, expose] public def SlotSet.ofDest : Dest → SlotSet
  | .mem a _ => (· = a)
  | _ => fun _ => False

/-- Public slot referenced by an operand, or empty for an immediate. -/
@[simp, expose] public def SlotSet.ofOp : Flat.Operand → SlotSet
  | .slot s => (· = s)
  | _ => fun _ => False

/-- Public base slot of a memory location, or empty for non-memory locations. -/
@[simp, expose] public def SlotSet.ofLoc : Loc → SlotSet
  | .mem a _ => (· = a)
  | _ => fun _ => False

/-- Every slot in `p` has index strictly below `n`. -/
@[expose] public def SlotSet.Bounded (n : Nat) (p : SlotSet) : Prop := ∀ k, p k → k < n

/-- `p` contains every slot in `q` (monotonicity order for weakening). -/
@[expose] public def SlotSet.Le (p q : SlotSet) : Prop := ∀ k, q k → p k

/-- An operand reads only immediates or slots in `pub`. -/
@[simp, expose] public def Operand.readsIn (pub : SlotSet) : Flat.Operand → Prop
  | .imm _ => True
  | .slot k => pub k

/-- Two Flat states agree on `dataAddr` and on every slot in `pub`. -/
@[expose] public def FrameAgree (pub : SlotSet) (fst₁ fst₂ : Flat.State 64) : Prop :=
  fst₁.frame.dataAddr = fst₂.frame.dataAddr ∧ ∀ k, pub k → fst₁.frame.slots k = fst₂.frame.slots k

/-- Two non-stuck Flat outcomes match in shape, satisfy the post/branch `FrameAgree` invariant,
and preserve both worlds. -/
@[expose] public def OutcomeAgree (post : SlotSet) (brs : Nat → SlotSet) (w₁ w₂ : World) :
    Flat.Outcome 64 → Flat.Outcome 64 → Prop
  | .normal s₁, .normal s₂ => FrameAgree post s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .branch d₁ s₁, .branch d₂ s₂ =>
    d₁ = d₂ ∧ FrameAgree (brs d₁) s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .ret _ s₁, .ret _ s₂ => s₁.world = w₁ ∧ s₂.world = w₂
  | _, _ => False

/-- Empty branch invariant family for statements without outward branches. -/
@[simp, expose] public def noBr : Nat → SlotSet := fun _ _ => False

/-- Semantic relational information-flow safety with branch invariants. This is proof-only
evidence that running `stmt` from `FrameAgree pub` states emits identical leakage traces and
produces matching outcomes. -/
public structure SafeFlatBr (pub : SlotSet) (brs : Nat → SlotSet) (stmt : Flat.Stmt)
    (post : SlotSet) : Prop where
  /-- executing `stmt` on two `FrameAgree pub` states yields `SameLeak` and `OutcomeAgree` -/
  sound :
    ∀ {lctx₁ lctx₂ : Flat.LeakCtx 64} {f₁ f₂ : Nat} {fst₁ fst₂ : Flat.State 64}
      {out₁ out₂ : Flat.Outcome 64},
      FrameAgree pub fst₁ fst₂ →
      Flat.exec lctx₁.ctx f₁ stmt fst₁ = out₁ → out₁ ≠ .outOfFuel → out₁ ≠ .stuck →
      Flat.exec lctx₂.ctx f₂ stmt fst₂ = out₂ → out₂ ≠ .outOfFuel → out₂ ≠ .stuck →
      SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ ∧ OutcomeAgree post brs fst₁.world fst₂.world out₁ out₂

/-- `SafeFlatBr` specialized to statements without outward branches. -/
public abbrev SafeFlat (pub : SlotSet) (stmt : Flat.Stmt) (post : SlotSet) : Prop :=
  SafeFlatBr pub noBr stmt post

/-- An operand reading in `p` evaluates identically in `FrameAgree p` states. -/
private theorem Operand.eval_eq_of_readsIn {p : SlotSet} {fst₁ fst₂ : Flat.State 64}
    {op : Flat.Operand} (h : Operand.readsIn p op) (hag : FrameAgree p fst₁ fst₂) :
    op.eval fst₁.frame = op.eval fst₂.frame := by
  cases op with
  | imm _ => rfl
  | slot k => exact hag.2 k h

/-- Reading in `p` implies reading in `p.add k`. -/
public theorem Operand.readsIn_add {p : SlotSet} {op : Flat.Operand} (k : Nat)
    (h : Operand.readsIn p op) : Operand.readsIn (p.add k) op := by
  cases op <;> simp_all

/-- Weaken `FrameAgree` along `SlotSet.Le`. -/
public theorem FrameAgree.mono {p q : SlotSet} {fst₁ fst₂ : Flat.State 64}
    (hag : FrameAgree p fst₁ fst₂) (hle : p.Le q) : FrameAgree q fst₁ fst₂ :=
  ⟨hag.1, fun k hk => hag.2 k (hle k hk)⟩

/-- Combine two `FrameAgree` witnesses on the same pair of states. -/
public theorem FrameAgree.or {p q : SlotSet} {fst₁ fst₂ : Flat.State 64}
    (hp : FrameAgree p fst₁ fst₂) (hq : FrameAgree q fst₁ fst₂) :
    FrameAgree (p.or q) fst₁ fst₂ :=
  ⟨hp.1, fun k hk => hk.elim (hp.2 k) (hq.2 k)⟩

/-- Construct `FrameAgree` on a single slot `s`. -/
public theorem FrameAgree.ofSlot {fst₁ fst₂ : Flat.State 64} {s : Nat}
    (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hs : fst₁.frame.slots s = fst₂.frame.slots s) : FrameAgree (.ofSlot s) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by rwa [hk]⟩

/-- Construct `FrameAgree` on the slot of an operand `op`. -/
public theorem FrameAgree.ofOp {fst₁ fst₂ : Flat.State 64} {op : Flat.Operand}
    (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hop : op.eval fst₁.frame = op.eval fst₂.frame) : FrameAgree (.ofOp op) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by
    cases op <;> simp at hk
    rwa [hk]⟩

/-- Update slot `k` in both frames, preserving `FrameAgree` on `p.set k P`. -/
private theorem FrameAgree.set_eq {p : SlotSet} {fst₁ fst₂ : Flat.State 64}
    (hag : FrameAgree p fst₁ fst₂) :
    ∀ {k v₁ v₂ P}, (P → v₁ = v₂) →
      FrameAgree (p.set k P) { fst₁ with frame := fst₁.frame.set k v₁ }
        { fst₂ with frame := fst₂.frame.set k v₂ } := by
  intro k v₁ v₂ P hv
  refine ⟨hag.1, fun i hi => ?_⟩
  by_cases h : i = k <;> simp [Flat.Frame.set, h] at hi ⊢
  · exact hv hi
  · exact hag.2 i hi

/-- Updating a fresh slot `k ≥ n` preserves every slot in a `Bounded n` set. -/
public theorem SlotSet.le_set_of_ge {p : SlotSet} {n k : Nat} {P : Prop}
    (hb : p.Bounded n) (hge : n ≤ k) : (p.set k P).Le p :=
  fun i hi => by
    have := hb i hi
    simp [show i ≠ k by omega, hi]

/-- `p.add k` always contains `p`. -/
public theorem SlotSet.le_add {p : SlotSet} (k : Nat) : (p.add k).Le p := fun _ => Or.inr

/-- Monotonicity of `SlotSet.Bounded` in the upper bound. -/
public theorem SlotSet.bounded_mono {p : SlotSet} {m n : Nat} (hb : p.Bounded m) (hle : m ≤ n) :
    p.Bounded n := fun k hk => Nat.lt_of_lt_of_le (hb k hk) hle

/-- Adding a slot `k ≥ n` to a `Bounded n` set stays bounded by `k + 1`. -/
public theorem SlotSet.bounded_add {p : SlotSet} {n k : Nat} (hb : p.Bounded n) (hle : n ≤ k) :
    (p.add k).Bounded (k + 1) :=
  fun i hi => hi.elim (by omega) fun h => Nat.lt_of_lt_of_le (hb i h) (by omega)

/-- On 64-bit targets, no Core type is wide. -/
public theorem not_isWide_w64 (ty : Ty) : Lower.Ty.isWide .w64 ty = false := by
  cases ty <;> simp [Lower.Ty.isWide]
  rename_i s
  cases s <;> decide

/-- Syntactic postcondition slot set for straight-line Flat statements. -/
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

/-- Syntactic safety condition for straight-line Flat statements. -/
@[simp, expose] public def flatSafe (pub : SlotSet) (brs : Nat → SlotSet) : Flat.Stmt → Prop
  | .skip | .tick _ | .ret _ | .frameAddr .. | .mov .. => True
  | .br d => pub.Le (brs d)
  | .bin _ op lhs rhs => op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs
  | .load _ _ base _ | .store _ base _ _ => Operand.readsIn pub base
  | .seq a b => flatSafe pub brs a ∧ flatSafe (flatPost pub a) brs b
  | .ite cond t e => Operand.readsIn pub cond ∧ flatSafe pub brs t ∧ flatSafe pub brs e
  | .block _ | .loop _ | .call .. | .syscall .. => False

/-- Apply `SafeFlatBr` to two reaching executions to get `SameLeak` and post-state `FrameAgree`. -/
public theorem SafeFlatBr.reaches {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hs : SafeFlatBr pub brs stmt post) :
    ∀ {lctx₁ lctx₂ : Flat.LeakCtx 64} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64},
      FrameAgree pub fst₁ fst₂ →
      Reaches lctx₁.ctx stmt fst₁ fst₁' → Reaches lctx₂.ctx stmt fst₂ fst₂' →
      SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ ∧ FrameAgree post fst₁' fst₂' := by
  intro lctx₁ lctx₂ fst₁ fst₂ fst₁' fst₂' hag r₁ r₂
  obtain ⟨sl, oa⟩ :=
    hs.sound hag r₁.choose_spec (by simp) (by simp) r₂.choose_spec (by simp) (by simp)
  exact ⟨sl, oa.1⟩

/-- Any `SafeFlatBr` statement leaves the external world unchanged when it reaches a normal state. -/
public theorem SafeFlatBr.reaches_world {pub post : SlotSet} {brs : Nat → SlotSet}
    {stmt : Flat.Stmt} (hs : SafeFlatBr pub brs stmt post) :
    ∀ {ctx : Flat.Ctx 64} {st st' : Flat.State 64},
      Reaches ctx stmt st st' → st'.world = st.world := by
  intro ctx st st' r
  let lc : Flat.LeakCtx 64 := ⟨ctx, fun _ => none, fun _sym _w _ws _m => none⟩
  have h :=
    hs.sound (lctx₁ := lc) (lctx₂ := lc) ⟨rfl, fun _ _ => rfl⟩
      r.choose_spec (by simp) (by simp) r.choose_spec (by simp) (by simp)
  exact h.2.2.1

/-- Peel off a `SafeFlat` prefix of a sequence and continue with `FrameAgree post` on the tail. -/
public theorem SameLeak.seq_safe {pub post : SlotSet} {first second : Flat.Stmt}
    (ha : SafeFlat pub first post) :
    ∀ {lctx₁ lctx₂ : Flat.LeakCtx 64} {fst₁ fst₂ f₁ f₂ : Flat.State 64},
      FrameAgree pub fst₁ fst₂ →
      Reaches lctx₁.ctx (.seq first second) fst₁ f₁ →
      Reaches lctx₂.ctx (.seq first second) fst₂ f₂ →
      (∀ m₁ m₂, Reaches lctx₁.ctx first fst₁ m₁ → Reaches lctx₂.ctx first fst₂ m₂ →
        FrameAgree post m₁ m₂ → Reaches lctx₁.ctx second m₁ f₁ →
        Reaches lctx₂.ctx second m₂ f₂ → SameLeak lctx₁ lctx₂ second m₁ m₂) →
      SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  intro lctx₁ lctx₂ fst₁ fst₂ f₁ f₂ hag r₁ r₂ hb
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv r₁
  obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv r₂
  obtain ⟨sl, hag'⟩ := ha.reaches hag rm₁ rm₂
  exact SameLeak.seq_normal rm₁ rm₂ sl (hb m₁ m₂ rm₁ rm₂ hag' rb₁ rb₂)

/-- Strengthen precondition and weaken postcondition and branch invariants of `SafeFlatBr`. -/
public theorem SafeFlatBr.weaken {pub pub' post post' : SlotSet} {brs brs' : Nat → SlotSet}
    {stmt : Flat.Stmt} :
    pub.Le pub' → (∀ d, (brs' d).Le (brs d)) → post'.Le post →
    SafeFlatBr pub' brs' stmt post' → SafeFlatBr pub brs stmt post := by
  intro hpre hbr hpost hs
  refine ⟨fun hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨sl, oa⟩ := hs.sound (hag.mono hpre) e₁ hne₁ hns₁ e₂ hne₂ hns₂
  refine ⟨sl, ?_⟩
  cases ‹Flat.Outcome 64› <;> cases ‹Flat.Outcome 64› <;> first
    | exact False.elim oa
    | exact ⟨oa.1.mono hpost, oa.2⟩
    | exact ⟨oa.1, oa.2.1.mono (hbr _), oa.2.2⟩
    | exact oa

/-- Weaken only the postcondition of `SafeFlatBr`. -/
public theorem SafeFlatBr.weaken_post {pub post post' : SlotSet} {brs : Nat → SlotSet}
    {stmt : Flat.Stmt} (hle : post'.Le post) (h : SafeFlatBr pub brs stmt post') :
    SafeFlatBr pub brs stmt post :=
  h.weaken (fun _ h => h) (fun _ _ h => h) hle

/-- Drop a fresh slot update from the postcondition of `SafeFlatBr`. -/
public theorem SafeFlatBr.drop {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    {k : Nat} {P : Prop} (hs : SafeFlatBr pub brs stmt (pub.set k P)) :
    ∀ {n : Nat}, pub.Bounded n → n ≤ k → SafeFlatBr pub brs stmt pub :=
  fun hb hle => hs.weaken_post (SlotSet.le_set_of_ge hb hle)

/-- Drop an added slot `k` from the postcondition of `SafeFlatBr`. -/
public theorem SafeFlatBr.drop_add {pub post : SlotSet} {brs : Nat → SlotSet}
    {stmt : Flat.Stmt} {k : Nat} (hs : SafeFlatBr pub brs stmt (post.add k)) :
    SafeFlatBr pub brs stmt post :=
  hs.weaken_post (SlotSet.le_add k)

/-- Rewrite the two initial worlds in `OutcomeAgree`. -/
private theorem OutcomeAgree.of_worlds {post : SlotSet} {brs : Nat → SlotSet}
    {w₁ w₁' w₂ w₂' : World} :
    ∀ {o₁ o₂ : Flat.Outcome 64}, w₁' = w₁ → w₂' = w₂ →
      OutcomeAgree post brs w₁' w₂' o₁ o₂ → OutcomeAgree post brs w₁ w₂ o₁ o₂ := by
  intro o₁ o₂ hw₁ hw₂ h
  rw [hw₁, hw₂] at h
  exact h

/-- Sequential composition for `SafeFlatBr`. -/
public theorem SafeFlatBr.seq {pub mid post : SlotSet} {brs : Nat → SlotSet} :
    ∀ {first second}, SafeFlatBr pub brs first mid → SafeFlatBr mid brs second post →
      SafeFlatBr pub brs (.seq first second) post := by
  intro first second ha hb
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁
  obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  simp only [Flat.exec] at e₁ e₂
  cases ea₁ : Flat.exec lctx₁.ctx f₁ first fst₁ with
  | outOfFuel => exact absurd (by simpa [ea₁] using e₁.symm) hne₁
  | stuck => exact absurd (by simpa [ea₁] using e₁.symm) hns₁
  | normal _ | branch _ _ | ret _ _ =>
    cases ea₂ : Flat.exec lctx₂.ctx f₂ first fst₂ with
    | outOfFuel => exact absurd (by simpa [ea₂] using e₂.symm) hne₂
    | stuck => exact absurd (by simpa [ea₂] using e₂.symm) hns₂
    | normal _ | branch _ _ | ret _ _ =>
      rw [ea₁] at e₁
      rw [ea₂] at e₂
      obtain ⟨pa, oa⟩ := ha.sound hag ea₁ (by simp) (by simp) ea₂ (by simp) (by simp)
      first
      | exact False.elim oa
      | (obtain ⟨pb, ob⟩ := hb.sound oa.1 e₁ hne₁ hns₁ e₂ hne₂ hns₂
         exact ⟨SameLeak.seq_normal ⟨_, ea₁⟩ ⟨_, ea₂⟩ pa pb, ob.of_worlds oa.2.1 oa.2.2⟩)
      | (subst e₁ e₂
         exact ⟨SameLeak.seq_stop ea₁ ea₂ (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) pa, oa⟩)
      | (subst e₁ e₂
         exact ⟨SameLeak.seq_stop ea₁ ea₂ (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) pa, oa⟩)

/-- Conditional branch rule for `SafeFlatBr` on a public condition operand. -/
public theorem SafeFlatBr.ite {pub post : SlotSet} {brs : Nat → SlotSet} :
    ∀ {cond thenBr elseBr}, Operand.readsIn pub cond → SafeFlatBr pub brs thenBr post →
      SafeFlatBr pub brs elseBr post → SafeFlatBr pub brs (.ite cond thenBr elseBr) post := by
  intro cond thenBr elseBr hc ht he
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁
  obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  have hce := Operand.eval_eq_of_readsIn hc hag
  simp only [Flat.exec] at e₁ e₂
  by_cases hz : cond.eval fst₁.frame = 0
  · have hz₂ : cond.eval fst₂.frame = 0 := by rwa [← hce]
    simp only [hz, ↓reduceIte] at e₁
    simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pe, oe⟩ := he.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_false hz hz₂ pe, oe⟩
  · have hz₂ : cond.eval fst₂.frame ≠ 0 := by rwa [← hce]
    simp only [hz, ↓reduceIte] at e₁
    simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pt, ot⟩ := ht.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_true hz hz₂ pt, ot⟩

/-- Block rule for `SafeFlatBr`, catching `branch 0` into `post` and shifting outer branches. -/
private theorem SafeFlatBr.block {pub post : SlotSet} {brs : Nat → SlotSet} {body : Flat.Stmt}
    (hb : SafeFlatBr pub (fun d => match d with | 0 => post | d + 1 => brs d) body post) :
    SafeFlatBr pub brs (.block body) post := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos e₁ hne₁
  obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
  simp only [Flat.exec] at e₁ e₂
  cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ with
  | outOfFuel => exact absurd (by simpa [eb₁] using e₁.symm) hne₁
  | stuck => exact absurd (by simpa [eb₁] using e₁.symm) hns₁
  | normal _ | branch _ _ | ret _ _ =>
    cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ with
    | outOfFuel => exact absurd (by simpa [eb₂] using e₂.symm) hne₂
    | stuck => exact absurd (by simpa [eb₂] using e₂.symm) hns₂
    | normal _ | branch _ _ | ret _ _ =>
      rw [eb₁] at e₁
      rw [eb₂] at e₂
      try dsimp only at e₁ e₂
      obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
      first
      | exact False.elim ob
      | (subst e₁ e₂
         exact ⟨pb.block, ob⟩)
      | (obtain ⟨rfl, hd, hw⟩ := ob
         rename_i d₁ _ _
         cases d₁ with
         | zero =>
           subst e₁ e₂
           exact ⟨pb.block, hd, hw.1, hw.2⟩
         | succ _ =>
           subst e₁ e₂
           exact ⟨pb.block, rfl, hd, hw.1, hw.2⟩)

/-- Loop rule for `SafeFlatBr`, invariant under `branch 0` and shifting outer exits. -/
private theorem SafeFlatBr.loop {pub post : SlotSet} {brs : Nat → SlotSet} {body : Flat.Stmt}
    (hb : SafeFlatBr pub (fun d => match d with | 0 => pub | d + 1 => brs d) body post) :
    SafeFlatBr pub brs (.loop body) post := by
  refine ⟨fun {lctx₁ lctx₂ f₁ f₂ fst₁ fst₂ out₁ out₂} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  induction f₁ generalizing f₂ fst₁ fst₂ out₁ out₂ with
  | zero => exact absurd (by simpa [Flat.exec] using e₁.symm) hne₁
  | succ f₁ ih =>
    obtain ⟨f₂, rfl⟩ := exec_pos e₂ hne₂
    simp only [Flat.exec] at e₁ e₂
    cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ with
    | outOfFuel => exact absurd (by simpa [eb₁] using e₁.symm) hne₁
    | stuck => exact absurd (by simpa [eb₁] using e₁.symm) hns₁
    | normal _ | branch _ _ | ret _ _ =>
      cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ with
      | outOfFuel => exact absurd (by simpa [eb₂] using e₂.symm) hne₂
      | stuck => exact absurd (by simpa [eb₂] using e₂.symm) hns₂
      | normal _ | branch _ _ | ret _ _ =>
        rw [eb₁] at e₁
        rw [eb₂] at e₂
        obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
        first
        | exact False.elim ob
        | (subst e₁ e₂
           exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) pb, ob⟩)
        | (subst e₁ e₂
           exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inr (.inr ⟨_, _, rfl⟩))
             (.inr (.inr ⟨_, _, rfl⟩)) pb, ob⟩)
        | (obtain ⟨rfl, hd, hw⟩ := ob
           rename_i d₁ _ _
           cases d₁ with
           | zero =>
             obtain ⟨pl, ol⟩ := ih hd e₁ hne₁ hns₁ e₂ hne₂ hns₂
             exact ⟨SameLeak.loop_step eb₁ eb₂ pb pl, ol.of_worlds hw.1 hw.2⟩
           | succ _ =>
             subst e₁ e₂
             exact ⟨SameLeak.loop_stop eb₁ eb₂ (.inr (.inl ⟨_, _, rfl⟩))
               (.inr (.inl ⟨_, _, rfl⟩)) pb, rfl, hd, hw.1, hw.2⟩)

/-- Soundness of `flatSafe` on `.bin`. -/
private theorem flatSafe_bin {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {dst op lhs rhs},
      (op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs) →
      SafeFlatBr pub brs (.bin dst op lhs rhs) (flatPost pub (.bin dst op lhs rhs)) := by
  intro dst op lhs rhs hop
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ _ _ _} hag e₁ hne₁ _ e₂ hne₂ _ => ?_⟩
  obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁
  obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  subst e₁ e₂
  refine ⟨⟨1, 1, if op.isVarLatency then [.varOp op (lhs.eval fst₁.frame).toNat
    (rhs.eval fst₁.frame).toNat] else [], ?_, ?_⟩, hag.set_eq fun ⟨hl, hr⟩ => by
      rw [Operand.eval_eq_of_readsIn hl hag, Operand.eval_eq_of_readsIn hr hag], rfl, rfl⟩
  · by_cases hv : op.isVarLatency = true <;> simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]
  · by_cases hv : op.isVarLatency = true
    · obtain ⟨hl, hr⟩ := hop hv
      simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv,
        Operand.eval_eq_of_readsIn hl hag, Operand.eval_eq_of_readsIn hr hag]
    · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]

/-- Soundness of `flatSafe` on `.load` and `.store`. -/
private theorem flatSafe_mem {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hmem : (∃ dst w base off, stmt = .load dst w base off) ∨
      (∃ w base off src, stmt = .store w base off src))
    (hs : flatSafe pub brs stmt) : SafeFlatBr pub brs stmt (flatPost pub stmt) := by
  rcases hmem with ⟨dst, w, base, off, rfl⟩ | ⟨w, base, off, src, rfl⟩
  · refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁
    obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
    simp only [Flat.exec, Flat.execSimple] at e₁ e₂
    cases hr₁ : loadWord 64 fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) with
    | none => exact absurd (by simpa [hr₁] using e₁.symm) hns₁
    | some _ =>
      cases hr₂ : loadWord 64 fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off) with
      | none => exact absurd (by simpa [hr₂] using e₂.symm) hns₂
      | some _ =>
        simp only [hr₁] at e₁
        simp only [hr₂] at e₂
        subst e₁ e₂
        exact ⟨⟨1, 1, [.load (effectiveAddr (base.eval fst₁.frame) off) w],
          by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁],
          by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₂, Operand.eval_eq_of_readsIn hs hag]⟩,
          hag.set_eq False.elim, rfl, rfl⟩
  · refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁
    obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
    simp only [Flat.exec, Flat.execSimple] at e₁ e₂
    cases hw₁ : storeWord fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off)
        (src.eval fst₁.frame) with
    | none => exact absurd (by simpa [hw₁] using e₁.symm) hns₁
    | some _ =>
      cases hw₂ : storeWord fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off)
          (src.eval fst₂.frame) with
      | none => exact absurd (by simpa [hw₂] using e₂.symm) hns₂
      | some _ =>
        simp only [hw₁] at e₁
        simp only [hw₂] at e₂
        subst e₁ e₂
        exact ⟨⟨1, 1, [.store (effectiveAddr (base.eval fst₁.frame) off) w],
          by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁],
          by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₂, Operand.eval_eq_of_readsIn hs hag]⟩,
          hag, rfl, rfl⟩

/-- Soundness of the syntactic checker `flatSafe` with respect to `SafeFlatBr`. Proved by
structural recursion over `stmt`. -/
private theorem flatSafe_sound : ∀ {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt},
    flatSafe pub brs stmt → SafeFlatBr pub brs stmt (flatPost pub stmt)
  | _, _, .seq _ _, ⟨ha, hb⟩ => (flatSafe_sound ha).seq (flatSafe_sound hb)
  | _, _, .ite _ _ _, ⟨hc, ht, he⟩ =>
    SafeFlatBr.ite hc ((flatSafe_sound ht).weaken_post fun _ h => h.1)
      ((flatSafe_sound he).weaken_post fun _ h => h.2)
  | _, _, .block _, h | _, _, .loop _, h | _, _, .call .., h | _, _, .syscall .., h => h.elim
  | _, _, .frameAddr dst _, _ => ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁
      obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      simp only [Flat.exec, Flat.execSimple] at e₁ e₂
      subst e₁ e₂
      refine ⟨⟨1, 1, [], rfl, rfl⟩,
        (hag.set_eq (k := dst) (P := True) fun _ => by rw [hag.1]).mono fun i hi => ?_, rfl, rfl⟩
      by_cases h : i = dst <;> simp [h] at hi ⊢
      exact hi⟩
  | _, _, .skip, hs | _, _, .tick _, hs | _, _, .ret _, hs | _, _, .br _, hs | _, _, .mov _ _, hs =>
    ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => by
      obtain ⟨_, rfl⟩ := exec_pos e₁ hne₁
      obtain ⟨_, rfl⟩ := exec_pos e₂ hne₂
      simp only [Flat.exec, Flat.execSimple] at e₁ e₂
      subst e₁ e₂
      refine ⟨⟨1, 1, [], rfl, rfl⟩, ?_⟩
      first
      | exact ⟨hag, rfl, rfl⟩
      | exact ⟨rfl, rfl⟩
      | exact ⟨rfl, hag.mono hs, rfl, rfl⟩
      | exact ⟨hag.set_eq fun h => Operand.eval_eq_of_readsIn h hag, rfl, rfl⟩⟩
  | _, _, .bin .., hop => flatSafe_bin hop
  | _, _, .load .., hs => flatSafe_mem (.inl ⟨_, _, _, _, rfl⟩) hs
  | _, _, .store .., hs => flatSafe_mem (.inr ⟨_, _, _, _, rfl⟩) hs

/-- Derive `SafeFlatBr` from `flatSafe` and a postcondition implication. -/
public theorem SafeFlatBr.of_flat {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hs : flatSafe pub brs stmt) (hle : (flatPost pub stmt).Le post) :
    SafeFlatBr pub brs stmt post := (flatSafe_sound hs).weaken_post hle

/-- `SafeFlatBr` rule for `.skip`. -/
public theorem SafeFlatBr.skip {pub : SlotSet} {brs : Nat → SlotSet} :
    SafeFlatBr pub brs .skip pub := flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.tick`. -/
public theorem SafeFlatBr.tick {pub : SlotSet} {brs : Nat → SlotSet} {n : Nat} :
    SafeFlatBr pub brs (.tick n) pub := flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.ret`. -/
public theorem SafeFlatBr.ret {pub post : SlotSet} {brs : Nat → SlotSet}
    {ops : List Flat.Operand} : SafeFlatBr pub brs (.ret ops) post :=
  SafeFlatBr.of_flat trivial fun _ _ => trivial

/-- `SafeFlatBr` rule for `.br`. -/
public theorem SafeFlatBr.br {pub post : SlotSet} {brs : Nat → SlotSet} {d : Nat}
    (h : pub.Le (brs d)) : SafeFlatBr pub brs (.br d) post :=
  SafeFlatBr.of_flat h fun _ _ => trivial

/-- `SafeFlatBr` rule for `.frameAddr`, adding `dst` to `pub`. -/
public theorem SafeFlatBr.frameAddr {pub : SlotSet} {brs : Nat → SlotSet} {dst off : Nat} :
    SafeFlatBr pub brs (.frameAddr dst off) (pub.add dst) := flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.mov`. -/
public theorem SafeFlatBr.mov {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} : SafeFlatBr pub brs (.mov dst src) (pub.set dst (Operand.readsIn pub src)) :=
  flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.mov` from a public operand, adding `dst` to `pub`. -/
public theorem SafeFlatBr.mov_pub {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} (h : Operand.readsIn pub src) :
    SafeFlatBr pub brs (.mov dst src) (pub.add dst) :=
  SafeFlatBr.mov.weaken_post fun k hk => by by_cases heq : k = dst <;> simp_all

/-- `SafeFlatBr` rule for `.load` from a public base operand. -/
public theorem SafeFlatBr.load {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {dst off w base}, Operand.readsIn pub base →
      SafeFlatBr pub brs (.load dst w base off) (pub.set dst False) := fun hb => flatSafe_sound hb

/-- `SafeFlatBr` rule for `.store` to a public base operand. -/
public theorem SafeFlatBr.store {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {w base src off}, Operand.readsIn pub base →
      SafeFlatBr pub brs (.store w base off src) pub := fun hb => flatSafe_sound hb

/-- `SafeFlatBr` rule for a fixed-latency `.bin` operation. -/
public theorem SafeFlatBr.bin_nvl {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {dst op lhs rhs}, op.isVarLatency = false →
      SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.set dst False) :=
  fun {dst _ _ _} hnvl => SafeFlatBr.of_flat (fun h => by cases hnvl.symm.trans h)
    fun k hk => by
      by_cases h : k = dst <;> simp [h] at hk ⊢
      exact hk

/-- `SafeFlatBr` rule for `.bin` on two public operands, adding `dst` to `pub`. -/
public theorem SafeFlatBr.bin_pub {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {dst op lhs rhs}, Operand.readsIn pub lhs → Operand.readsIn pub rhs →
      SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.add dst) :=
  fun {dst _ _ _} hl hr =>
    SafeFlatBr.of_flat (fun _ => ⟨hl, hr⟩) fun k hk => by by_cases h : k = dst <;> simp_all

/-- Compose a list of `pub`-invariant `SafeFlatBr` statements via `seqs`. -/
private theorem SafeFlatBr.seqs_inv {pub : SlotSet} {brs : Nat → SlotSet} :
    ∀ {xs}, (∀ x ∈ xs, SafeFlatBr pub brs x pub) → SafeFlatBr pub brs (seqs xs) pub
  | [], _ => .skip
  | [x], h => h x (by simp)
  | x :: y :: xs, h =>
    .seq (h x (by simp)) (SafeFlatBr.seqs_inv (xs := y :: xs) fun z hz => h z (by simp [hz]))

/-- Compose a head statement and a `seqs` tail under `SafeFlatBr`. -/
public theorem SafeFlatBr.seqs_cons {pub mid post : SlotSet} {brs : Nat → SlotSet} :
    ∀ {x xs}, SafeFlatBr pub brs x mid → SafeFlatBr mid brs (seqs xs) post →
      (xs = [] → mid.Le post) → SafeFlatBr pub brs (seqs (x :: xs)) post := by
  intro x xs hx hxs hnil
  cases xs with
  | nil => exact hx.weaken_post (hnil rfl)
  | cons _ _ => exact .seq hx hxs

/-- Compose a `flatMap` of `pub`-invariant statements via `seqs`. -/
private theorem safe_flatMap {α : Type} {pub : SlotSet} {brs : Nat → SlotSet}
    {xs : List α} {f : α → List Flat.Stmt}
    (h : ∀ x ∈ xs, ∀ s ∈ f x, SafeFlatBr pub brs s pub) :
    SafeFlatBr pub brs (seqs (xs.flatMap f)) pub :=
  SafeFlatBr.seqs_inv fun s hs =>
    let ⟨x, hx, hs'⟩ := List.mem_flatMap.1 hs
    h x hx s hs'

/-- Lift a per-element `SafeFlat` lemma across `List.mapM` in `M`. -/
public theorem safe_mapM {α : Type} {pub : SlotSet} {f : α → M Flat.Stmt}
    (hf : ∀ x a w a', pub.Bounded a.nextSlot → f x a = .ok (w, a') →
      SafeFlat pub w pub ∧ a.nextSlot ≤ a'.nextSlot) :
    ∀ {xs : List α} {a a' : Alloc} {ws : List Flat.Stmt},
      pub.Bounded a.nextSlot → xs.mapM f a = .ok (ws, a') → SafeFlat pub (seqs ws) pub
  | [], _, _, _, _, hm => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using hm)
    exact .skip
  | x :: xs, a, _, _, hb, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨w, a₁, h1⟩ := mBind_ok hm
    obtain ⟨ws', a₂, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    obtain ⟨hsw, hle⟩ := hf x a w a₁ hb h1.1
    exact SafeFlatBr.seqs_cons hsw (safe_mapM hf (SlotSet.bounded_mono hb hle) h2.1)
      (fun _ _ h => h)

/-! ## Lowering primitive derivations -/

/-- `Lower.canonOf` preserves every public slot, including `r`. -/
private theorem safe_canonOf {pub : SlotSet} (s : Scalar) (r : Nat) :
    SafeFlat pub (Lower.canonOf .w64 s r) (pub.set r (pub r)) := by
  simp only [Lower.canonOf]
  split <;> try split
  all_goals
    exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
      by_cases h : k = r <;> simp [h] at hk ⊢ <;> exact hk

/-- `Lower.sext32` is `SafeFlat` and keeps `t` public when `op` reads in `pub`. -/
private theorem safe_sext32 {pub : SlotSet} (t : Nat) (op : Flat.Operand) :
    SafeFlat pub (Lower.sext32 t op) (pub.set t (Operand.readsIn pub op)) :=
  SafeFlatBr.of_flat (by simp [Lower.sext32, Flat.BinOp.isVarLatency]) fun k hk => by
    by_cases h : k = t <;> simp [Lower.sext32, h] at hk ⊢ <;> exact hk

/-- `Lower.maskOf` preserves `pub` when all destination slots lie above `pub`'s bound. -/
public theorem safe_maskOf {pub : SlotSet} {ty : Ty} {dsts : List Nat} {n : Nat}
    (hb : pub.Bounded n) (hd : ∀ d ∈ dsts, n ≤ d) :
    SafeFlat pub (Lower.maskOf .w64 ty dsts) pub := by
  cases ty <;> rcases dsts with _ | ⟨d, _ | _⟩ <;>
    first | exact .skip | exact (safe_canonOf _ d).drop hb (hd d (by simp))

/-- `Lower.convWNarrow` is `SafeFlat` and tracks publicity of `src` into `t`. -/
public theorem safe_convWNarrow {pub : SlotSet} (s : Scalar) (t : Nat) (src : Flat.Operand) :
    SafeFlat pub (Lower.convWNarrow .w64 s t src) (pub.set t (Operand.readsIn pub src)) := by
  simp only [Lower.convWNarrow]
  split
  · split
    · exact .seq .mov ((safe_canonOf s t).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk)
    · exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk
  · exact .mov

/-- `Lower.binCode` is `SafeFlat` when any variable-latency operation has public operands. -/
public theorem safe_binCode {pub : SlotSet} {op : Core.BinOp} {ty : Scalar} {t : Nat}
    (a b : Flat.Operand)
    (hvl : LabelCheck.isVarLatencyOp op = true → Operand.readsIn pub a ∧ Operand.readsIn pub b) :
    SafeFlat pub (Lower.binCode .w64 op ty t a b)
      (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) := by
  simp only [Lower.binCode]
  cases hbo : Lower.binOpOf .w64 op ty with
  | mk fop opt =>
    have hb1 : SafeFlat pub (.bin t fop a b)
        (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) :=
      flatSafe_sound fun hv => hvl (by
        cases op <;> simp only [Lower.binOpOf] at hbo
        all_goals try (cases hsg : ty.signed <;> simp [hsg] at hbo)
        all_goals simp [← hbo.1, Flat.BinOp.isVarLatency, LabelCheck.isVarLatencyOp] at hv ⊢)
    cases opt with
    | none => exact hb1
    | some _ =>
      refine .seq hb1 ?_
      split
      · exact (safe_canonOf ty t).weaken_post fun k hk => by
          by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk
      · exact SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
          by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk

/-- `Lower.wordToBytes` is `SafeFlat` when the destination address slot is public. -/
private theorem safe_wordToBytes {pub : SlotSet} :
    ∀ {size dst offset word alloc after code}, pub.Bounded alloc.nextSlot → pub dst →
      Lower.wordToBytes 8 size word dst offset alloc = .ok (code, after) →
      SafeFlat pub code pub := by
  intro size dst offset word alloc after code hb hdst hlow
  simp only [Lower.wordToBytes] at hlow
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
  exact safe_flatMap fun _ _ s hs => by
    rcases (by simpa using hs) with rfl | rfl
    · exact (SafeFlatBr.bin_nvl rfl).drop hb (Nat.le_refl _)
    · exact .store hdst

/-- `Lower.bytesToWord` is `SafeFlat` when the source address slot is public and `dst` is fresh. -/
private theorem safe_bytesToWord {pub : SlotSet} :
    ∀ {size src offset dst alloc after code}, pub.Bounded alloc.nextSlot → pub src →
      pub.Bounded dst → Lower.bytesToWord 8 size src offset dst alloc = .ok (code, after) →
      SafeFlat pub code pub ∧ alloc.nextSlot ≤ after.nextSlot := by
  intro size src offset dst alloc after code hb hsrc hdst hlow
  simp only [Lower.bytesToWord] at hlow
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
  refine ⟨SafeFlatBr.seqs_cons (SafeFlatBr.mov.drop hdst (Nat.le_refl _))
    (safe_flatMap fun _ _ s hs => by
      rcases (by simpa using hs) with rfl | rfl | rfl
      · exact (SafeFlatBr.load (by simpa using hsrc)).drop hb (Nat.le_refl _)
      · exact (SafeFlatBr.bin_nvl rfl).drop hb (Nat.le_refl _)
      · exact (SafeFlatBr.bin_nvl rfl).drop hdst (Nat.le_refl _)) (fun _ _ h => h), Nat.le_succ _⟩

/-- `Lower.wordLoop` is `SafeFlat` when every bumped address slot is public and the body piece
preserves `pub.add alloc.nextSlot`. -/
private theorem safe_wordLoop {pub : SlotSet} :
    ∀ {wb words addrs piece code alloc after}, (∀ a ∈ addrs, pub a) →
      (∀ brs', SafeFlatBr (pub.add alloc.nextSlot) brs' piece (pub.add alloc.nextSlot)) →
      Lower.wordLoop wb words addrs piece alloc = .ok (code, after) → SafeFlat pub code pub := by
  intro wb words addrs piece code alloc after haddrs hpiece hlow
  have h1 := freshSlot_bind_ok (by simpa only [Lower.wordLoop] using hlow)
  have h2 := freshSlot_bind_ok h1
  obtain ⟨_, mid, h3⟩ := mBind_ok h2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h3.2
  let inv := pub.add alloc.nextSlot
  let brL : Nat → SlotSet := fun d => match d with | 0 => inv | 1 => pub | _ => noBr 0
  have htail : SafeFlatBr inv brL
      (seqs ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
        [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0])) pub := by
    clear hlow h1 h2 h3
    induction addrs with
    | nil =>
      exact .seq ((SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp)).weaken_post
        fun _ => Or.inr) (SafeFlatBr.br (pub := inv) fun _ h => h)
    | cons a as ih =>
      exact SafeFlatBr.seqs_cons (mid := inv)
        ((SafeFlatBr.bin_pub (pub := inv) (by simp [inv, haddrs a (by simp)])
          (by simp)).weaken_post fun _ => Or.inr)
        (ih fun x hx => haddrs x (by simp [hx])) (by simp)
  refine SafeFlatBr.seqs_cons (mid := inv) (SafeFlatBr.mov_pub trivial) (.block (.loop ?_)) nofun
  simpa only [List.cons_append, List.nil_append, List.append_assoc, seqs] using
    SafeFlatBr.seq (SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp))
      (.seq (.ite (by simp) .skip (.br fun _ hk => .inr (.inr hk)))
        (.seq .tick ((SafeFlatBr.seqs_cons (hpiece brL) htail (by simp)).weaken (fun _ => Or.inr)
          (fun d _ hk => by
            cases d with
            | zero => exact hk
            | succ d => cases d <;> exact hk)
          (fun _ h => h))))

/-- `Lower.zeroBytes` is `SafeFlat` when the destination address slot is public. -/
public theorem safe_zeroBytes {pub : SlotSet} :
    ∀ {size dst offset alloc after code}, pub dst →
      Lower.zeroBytes 8 size dst offset alloc = .ok (code, after) → SafeFlat pub code pub := by
  intro size dst offset alloc after code hdst hlow
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow)
    exact SafeFlatBr.seqs_inv fun s hs => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
      exact .store hdst
  · have h1 := freshSlot_bind_ok (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow)
    obtain ⟨w, a₁, hacc⟩ := mBind_ok h1
    obtain ⟨lp, a₂, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    exact SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub hdst)
      ((SafeFlatBr.seqs_cons (safe_wordLoop (fun _ ha => by simp_all)
          (fun _ => .store (by simp)) hlp.1)
        (SafeFlatBr.seqs_inv (pub := pub.add alloc.nextSlot) fun s hs => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
          exact .store (by simp))
        (fun _ _ h => h)).drop_add) nofun

/-- `Lower.copyBytes` is `SafeFlat` when source and destination address slots are public. -/
private theorem safe_copyBytes {pub : SlotSet} :
    ∀ {size src srcOff dst dstOff alloc after code}, pub.Bounded alloc.nextSlot → pub src →
      pub dst → Lower.copyBytes 8 size src srcOff dst dstOff alloc = .ok (code, after) →
      SafeFlat pub code pub := by
  intro size src srcOff dst dstOff alloc after code hb hsrc hdst hlow
  have h1 := freshSlot_bind_ok (by simpa only [Lower.copyBytes] using hlow)
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [hle, ↓reduceIte] using h1)
    exact safe_flatMap fun _ _ s hs => by
      rcases (by simpa using hs) with rfl | rfl
      · exact (SafeFlatBr.load (by simpa using hsrc)).drop hb (Nat.le_refl _)
      · exact .store hdst
  · have h2 := freshSlot_bind_ok (by simpa only [hle, ↓reduceIte] using h1)
    have h3 := freshSlot_bind_ok h2
    obtain ⟨w, a₁, hacc⟩ := mBind_ok h3
    obtain ⟨lp, a₂, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    let pub₁ := pub.add (alloc.nextSlot + 1)
    let pub₂ := pub₁.add (alloc.nextSlot + 1 + 1)
    have hld : ∀ {p : SlotSet} {br : Nat → SlotSet}, ¬ p alloc.nextSlot →
        p (alloc.nextSlot + 1) →
        ∀ w o, SafeFlatBr p br (.load alloc.nextSlot w (.slot (alloc.nextSlot + 1)) o) p :=
      fun hf hp _ _ => (SafeFlatBr.load (by simpa using hp)).weaken_post fun k hk => by
        by_cases h : k = alloc.nextSlot <;> simp [h] at hk ⊢
        · exact hf hk
        · exact hk
    have hnot : ¬ pub alloc.nextSlot := fun h => Nat.lt_irrefl _ (hb _ h)
    have hnot₂ : ¬ pub₂ alloc.nextSlot := by
      simp [pub₂, pub₁, hnot]
      omega
    have hnot₃ : ¬ (pub₂.add (alloc.nextSlot + 1 + 1 + 1)) alloc.nextSlot := by
      simp [hnot₂]
      omega
    refine SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub hsrc)
      (SafeFlatBr.seqs_cons (SafeFlatBr.mov_pub (by simp [hdst]))
        ((SafeFlatBr.seqs_cons (safe_wordLoop (pub := pub₂)
          (fun a ha => by rcases List.mem_cons.1 ha with rfl | h <;> simp_all [pub₂, pub₁])
          (fun _ => .seq (hld hnot₃ (by simp [pub₂, pub₁]) _ _)
            (.store (by simp [pub₂]))) hlp.1)
          (safe_flatMap (pub := pub₂) fun _ _ s hs => by
            rcases (by simpa using hs) with rfl | rfl
            · exact hld hnot₂ (by simp [pub₂, pub₁]) _ _
            · exact .store (by simp [pub₂]))
          (fun _ _ h => h)).weaken_post fun _ hk => .inr (.inr hk)) nofun) nofun

/-- `Lower.copy` on `.mem` source into `.slot` destination is `SafeFlat`. -/
private theorem safe_copy_mem_slot {pub : SlotSet} :
    ∀ {ty a o n alloc after code}, pub a →
      Lower.copy .w64 ty (.mem a o) (.slot n) alloc = .ok (code, after) →
      SafeFlat pub code (pub.clear (destWrites (.slot n))) := by
  intro ty a o n alloc after code ha hlow
  obtain ⟨_, a₁, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
  obtain ⟨w, a₂, h2⟩ := mBind_ok h1.2
  have hld : SafeFlat pub (.load n w (.slot a) o) (pub.clear (destWrites (.slot n))) :=
    (SafeFlatBr.load (by simpa using ha)).weaken_post fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [hne, hk]
  cases ty with
  | scalar s =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    split
    · exact .seq hld ((safe_canonOf s n).weaken_post fun k ⟨hk, hne⟩ => by
        have hne' : k ≠ n := by simpa [destWrites] using hne
        simp [hne', hk, hne])
    · exact hld
  | _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    exact hld

/-- `Lower.copy` is `SafeFlat` and clears only the slots written by `dest`. -/
public theorem safe_copy {pub : SlotSet} :
    ∀ {ty src dest alloc after code}, pub.Bounded alloc.nextSlot →
      (∀ a o, src = .mem a o → pub a) → (∀ b p, dest = .mem b p → pub b) →
      (∀ a o g, src = .mem a o → dest = .pair g → a ≠ g) →
      Lower.copy .w64 ty src dest alloc = .ok (code, after) →
      SafeFlat pub code (pub.clear (destWrites dest)) := by
  intro ty src dest alloc after code hb hsrc hdest hpair hlow
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ h => h.1
  cases dest <;> cases src <;> try exact (M.refuse_ok.1 hlow).elim
  all_goals
    try
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact SafeFlatBr.skip.weaken_post hcl
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [hne, hk]
  · exact safe_copy_mem_slot (hsrc _ _ rfl) hlow
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact SafeFlatBr.of_flat (by simp [seqs, hsrc _ _ rfl, hpair _ _ _ rfl rfl]) fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨_, _, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    exact SafeFlatBr.of_flat (by simp [hdest _ _ rfl]) hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact SafeFlatBr.of_flat (by simp [seqs, hdest _ _ rfl]) hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact SafeFlatBr.of_flat (by simp [seqs, hdest _ _ rfl]) hcl
  · exact (safe_copyBytes hb (hsrc _ _ rfl) (hdest _ _ rfl)
      (by simpa [Lower.copy, show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post hcl

/-- Postcondition slot set after computing a `Src` (adding the base slot of a memory source). -/
@[simp, expose] public def srcPost (pub : SlotSet) : Src → SlotSet
  | .mem a _ => pub.add a
  | _ => pub

/-- Postcondition slot set after preparing a `Dest` (adding the base slot of a memory dest). -/
@[simp, expose] public def destPost (pub : SlotSet) : Dest → SlotSet
  | .mem a _ => pub.add a
  | _ => pub

/-- Result of `safe_atomSrc_step`: safety, boundedness, fresh base slot, and monotonicity.
This is proof-only evidence. -/
public structure SafeAtomSrcOut (pub : SlotSet) (alloc after : Alloc) (code : Flat.Stmt)
    (src : Src) : Prop where
  /-- the emitted code is `SafeFlat` into `srcPost pub src` -/
  safe : SafeFlat pub code (srcPost pub src)
  /-- the postcondition slot set is bounded by `after.nextSlot` -/
  bounded : (srcPost pub src).Bounded after.nextSlot
  /-- any memory source uses `alloc.nextSlot`, which is strictly below `after.nextSlot` -/
  memSlot : ∀ addr off, src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot
  /-- every originally public slot stays public -/
  le : (srcPost pub src).Le pub

/-- `Lower.atomSrc` is `SafeFlat` and satisfies `SafeAtomSrcOut`. -/
public theorem safe_atomSrc_step {pub : SlotSet} :
    ∀ {scope atom alloc after code src ty}, pub.Bounded alloc.nextSlot →
      Lower.atomSrc scope atom alloc = .ok ((code, src, ty), after) →
      SafeAtomSrcOut pub alloc after code src := by
  intro scope atom alloc after code src ty hb hsrc
  have hg := grows_atomSrc' hsrc
  have core : SafeFlat pub code (srcPost pub src) ∧
      (∀ addr off, src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot) := by
    cases atom with
    | lit _ _ =>
      simp only [Lower.atomSrc] at hsrc
      split at hsrc <;>
        (obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hsrc
         exact ⟨.skip, by rintro _ _ ⟨⟩⟩)
    | unit =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hsrc
      exact ⟨.skip, by rintro _ _ ⟨⟩⟩
    | var idx =>
      simp only [Lower.atomSrc, varSrc] at hsrc
      cases hv : scope.vars[idx]? with
      | none => simp [hv, M.refuse_ok] at hsrc
      | some v =>
        simp only [hv] at hsrc
        cases hh : v.home with
        | none =>
          obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hsrc)
          exact ⟨.skip, by rintro _ _ ⟨⟩⟩
        | slot _ =>
          obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 (by simpa [hh] using hsrc)
          cases v.ty <;>
            try
              dsimp only
              split
          all_goals exact ⟨.skip, by rintro _ _ ⟨⟩⟩
        | frame _ =>
          simp only [hh] at hsrc
          obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok hsrc
          exact ⟨.frameAddr, fun _ _ h => by
            cases h
            exact ⟨rfl, Nat.lt_succ_self _⟩⟩
  refine ⟨core.1, ?_, core.2, fun _ hk => by cases src <;> simp [hk]⟩
  cases src with
  | mem addr off =>
    obtain ⟨rfl, hlt⟩ := core.2 addr off rfl
    exact SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) hlt
  | _ => exact SlotSet.bounded_mono hb hg.slots

/-- `Lower.atomOperand` is `SafeFlat` and preserves `pub`. -/
public theorem safe_atomOperand {pub : SlotSet} :
    ∀ {scope atom alloc after code op}, scope.width = .w64 → pub.Bounded alloc.nextSlot →
      Lower.atomOperand scope atom alloc = .ok ((code, op), after) → SafeFlat pub code pub := by
  intro scope atom alloc after code op hsw hb hlow
  obtain ⟨res, mid, hstep⟩ := mBind_ok (by simpa only [Lower.atomOperand] using hlow)
  rcases res with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (pub := pub) hb hstep.1
  have htail := hstep.2
  cases src with
  | word _ =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact hsrcOut.safe
  | mem addr off =>
    obtain ⟨c₂, a₂, hcopy⟩ := mBind_ok (freshSlot_bind_ok htail)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hcopy.2
    have hcopy64 : Lower.copy .w64 ty (.mem addr off) (.slot mid.nextSlot)
        { mid with nextSlot := mid.nextSlot + 1 } = .ok (c₂, a₂) := by
      rw [← hsw]
      exact hcopy.1
    exact .seq hsrcOut.safe ((safe_copy (SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _))
      (fun _ _ h => by
        cases h
        simp)
      (by rintro _ _ ⟨⟩) (by rintro _a _o _g _h ⟨⟩)
      hcopy64).weaken_post fun k hk => ⟨hsrcOut.le k hk, by
        have hlt := hb k hk
        have hgs := (grows_atomSrc' hstep.1).slots
        simp [destWrites]
        omega⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.indexAddr` is `SafeFlat` and marks its output slot `t = alloc.nextSlot` as public. -/
public theorem safe_indexAddr {pub : SlotSet} :
    ∀ {base idx sz t alloc after code}, Operand.readsIn pub base → Operand.readsIn pub idx →
      Lower.indexAddr base idx sz alloc = .ok ((code, t), after) →
      SafeFlat pub code (pub.add t) ∧ t = alloc.nextSlot := by
  intro base idx sz t alloc after code hbase hidx hlow
  simp only [Lower.indexAddr] at hlow
  have h1 := freshSlot_bind_ok hlow
  split at h1
  · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h1
    exact ⟨SafeFlatBr.bin_pub hbase hidx, rfl⟩
  · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok h1
    exact ⟨(SafeFlatBr.seq (SafeFlatBr.bin_pub hidx (by simp))
      (SafeFlatBr.bin_pub (Operand.readsIn_add _ hbase) (by simp))).weaken_post fun _ hk =>
        hk.elim Or.inl fun h => Or.inr (Or.inr h), rfl⟩

/-- `Lower.toDest` is `SafeFlat` when `make` is `SafeFlat` into any fresh temporary slot. -/
public theorem safe_toDest {pub : SlotSet} :
    ∀ {ty dest make alloc after code}, pub.Bounded alloc.nextSlot →
      (∀ b p, dest = .mem b p → pub b) → (∀ t, SafeFlat pub (make t) (pub.set t False)) →
      Lower.toDest .w64 ty dest make alloc = .ok (code, after) →
      SafeFlat pub code (pub.clear (destWrites dest)) := by
  intro ty dest make alloc after code hb hdest hmake hlow
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post fun _ h => h.1
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact (hmake n).weaken_post fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [hne, hk]
  | _ =>
    simp only [Lower.toDest] at hlow
    obtain ⟨c₂, a₂, hcp⟩ := mBind_ok (freshSlot_bind_ok hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
    exact .seq ((hmake alloc.nextSlot).drop hb (Nat.le_refl _))
      (safe_copy (SlotSet.bounded_mono hb (Nat.le_succ _)) (by rintro _ _ ⟨⟩) hdest
        (by rintro _ _ _ ⟨⟩ _) hcp.1)

/-- Result of `safe_tempFor`: safety, memory slot placement, and freshness of destination slots.
This is proof-only evidence. -/
public structure SafeTempOut (pub : SlotSet) (alloc after : Alloc) (code : Flat.Stmt)
    (dest : Dest) (src : Src) : Prop where
  /-- the setup code is `SafeFlat` into `destPost pub dest` -/
  safe : SafeFlat pub code (destPost pub dest)
  /-- any memory temporary uses `alloc.nextSlot`, pairs with `.mem a 0`, and stays below `after` -/
  memSpec : ∀ a o, dest = .mem a o → a = alloc.nextSlot ∧ src = .mem a 0 ∧ a < after.nextSlot
  /-- every slot of `dest` is at or above `alloc.nextSlot` -/
  slotsGe : ∀ n ∈ destSlots dest, alloc.nextSlot ≤ n

/-- `Lower.tempFor` is `SafeFlat` and satisfies `SafeTempOut`. -/
public theorem safe_tempFor {pub : SlotSet} :
    ∀ {ty alloc after code dest src}, Lower.tempFor .w64 ty alloc = .ok ((code, dest, src), after) →
      SafeTempOut pub alloc after code dest src := by
  intro ty alloc after code dest src hlow
  cases ty with
  | unit =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | scalar s =>
    have hn : ¬ (Width.w64.bytes < s.bytes .w64) := by cases s <;> decide
    simp only [Lower.tempFor, hn, ↓reduceIte] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | ref _ _ =>
    simp only [Lower.tempFor] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | slice _ _ =>
    simp only [Lower.tempFor] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (freshSlot_bind_ok hlow)
    exact ⟨.skip, by rintro _ _ ⟨⟩, fun n hn => by
      simp [destSlots] at hn
      omega⟩
  | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
    obtain ⟨off, a₁, had⟩ := mBind_ok (by simpa only [Lower.tempFor] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok had.2
    have hns := (allocData_ok had.1).2.2
    exact ⟨.frameAddr, fun _ _ h => by
      cases h
      exact ⟨hns, rfl, by simp [hns]⟩, fun n hn => by
      simp [destSlots] at hn
      omega⟩

/-- `Lower.emitReturn` is `SafeFlat` into any postcondition when source and hidden slots are
public. -/
public theorem safe_emitReturn {pub post : SlotSet} :
    ∀ {scope src alloc after code}, scope.width = .w64 → pub.Bounded alloc.nextSlot →
      (∀ bytes, scope.result = .hidden bytes → pub scope.hiddenSlot) →
      (∀ a o, src = .mem a o → pub a) →
      Lower.emitReturn scope src alloc = .ok (code, after) → SafeFlat pub code post := by
  intro scope src alloc after code hsw hb hhid hsrc hlow
  cases hr : scope.result with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [Lower.emitReturn, hr] using hlow)
    exact .ret
  | words _ _ => cases src with
    | word _ =>
      simp only [Lower.emitReturn, hr] at hlow
      split at hlow
      · obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
        exact .seq (safe_sext32 _ _) .ret
      · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
        exact .ret
    | wide _ _ =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [Lower.emitReturn, hr] using hlow)
      exact .ret
    | mem a o =>
      simp only [Lower.emitReturn, hr, hsw, show Width.w64.bytes = 8 by rfl] at hlow
      obtain ⟨c₁, a₁, hfirst⟩ := mBind_ok (freshSlot_bind_ok hlow)
      have ha := hsrc a o rfl
      obtain ⟨hf, hle₁⟩ := safe_bytesToWord (SlotSet.bounded_mono hb (Nat.le_succ _)) ha hb hfirst.1
      have hb₁ := SlotSet.bounded_mono hb (Nat.le_trans (Nat.le_succ _) hle₁)
      have hrest := hfirst.2
      split at hrest
      · split at hrest <;> (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hrest)
        · exact .seq hf (.seq (safe_sext32 _ _) .ret)
        · exact .seq hf .ret
      · obtain ⟨c₂, a₂, hsec⟩ := mBind_ok (freshSlot_bind_ok hrest)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hsec.2
        exact .seq hf (.seq (safe_bytesToWord (SlotSet.bounded_mono hb₁ (Nat.le_succ _))
          ha hb₁ hsec.1).1 .ret)
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow
  | hidden bytes => cases src with
    | mem a o =>
      obtain ⟨c₁, a₁, hc⟩ := mBind_ok (by simpa only [Lower.emitReturn, hr] using hlow)
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hc.2
      have hc64 : Lower.copy .w64 scope.resultTy (.mem a o) (.mem scope.hiddenSlot 0) alloc =
          .ok (c₁, a₁) := by
        rw [← hsw]
        exact hc.1
      exact .seq (safe_copy hb
        (fun _ _ h => by
          cases h
          exact hsrc a o rfl)
        (fun _ _ h => by
          cases h
          exact hhid bytes hr)
        (by rintro _a _o _g _h ⟨⟩) hc64) .ret
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow

/-- Spill-to-frame helper for `safe_lowerParams`. -/
private theorem safe_lowerParams_spill {body : Exp} :
    ∀ {ty tys clss slot count bytes a a' p},
      (∀ {a₁ a₂ rest}, Lower.lowerParams .w64 body tys clss
          (slot + (ParamClass.word bytes).wordCount) count a₁ = .ok (rest, a₂) →
        SafeFlat (fun _ => False) rest.entry (fun _ => False)) →
      (do let off ← allocData .w64 ty; let t ← freshSlot
          let st ← Lower.wordToBytes 8 bytes (.slot slot) t 0
          let pair ← pure (Var.mk ty (.frame off) false, seqs [.frameAddr t off, st])
          let rest ← Lower.lowerParams .w64 body tys clss
            (slot + (ParamClass.word bytes).wordCount) count
          pure (Lower.Params.mk (pair.1 :: rest.vars) (pair.2.seq rest.entry)) : M Lower.Params) a =
        .ok (p, a') → SafeFlat (fun _ => False) p.entry (fun _ => False) := by
  intro ty tys clss slot count bytes a a' p ih hs
  have hwb1 : ∀ {a_d : Alloc},
      (SlotSet.add (fun _ => False) a_d.nextSlot).Bounded (a_d.nextSlot + 1) :=
    SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
  obtain ⟨off, a₁, h1⟩ := mBind_ok hs
  obtain ⟨st, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
  obtain ⟨rest, a₃, h5⟩ := mBind_ok (mPure_bind_ok h3.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h5.2
  exact .seq (SafeFlatBr.seq .frameAddr (safe_wordToBytes hwb1 (by simp) h3.1)).drop_add (ih h5.1)

/-- `Lower.lowerParams` entry code is `SafeFlat` from an empty public slot set. -/
public theorem safe_lowerParams {body : Exp} :
    ∀ {tys clss slot count alloc after params},
      Lower.lowerParams .w64 body tys clss slot count alloc = .ok (params, after) →
      SafeFlat (fun _ => False) params.entry (fun _ => False)
  | [], [], _, _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
    exact .skip
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by
    simp [Lower.lowerParams, M.refuse_ok] at h
  | ty :: tys, cls :: clss, slot, count, alloc, after, params, h => by
    have hwb1 : ∀ {a_d : Alloc},
        (SlotSet.add (fun _ => False) a_d.nextSlot).Bounded (a_d.nextSlot + 1) :=
      SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
    simp only [Lower.lowerParams] at h
    cases cls with
    | none | ref | slice =>
      obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
      exact .seq .skip (safe_lowerParams h2.1)
    | word _ => cases ty with
      | scalar s =>
        dsimp only at h
        split at h
        · exact safe_lowerParams_spill safe_lowerParams h
        · obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
          exact .seq ((safe_canonOf s slot).weaken_post fun _ => False.elim)
            (safe_lowerParams h2.1)
      | _ => exact safe_lowerParams_spill safe_lowerParams h
    | wide =>
      dsimp only at h
      split at h
      · obtain ⟨off, a₁, h1⟩ := mBind_ok h
        obtain ⟨s1, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
        obtain ⟨s2, a₃, h4⟩ := mBind_ok h3.2
        obtain ⟨rest, a₄, h6⟩ := mBind_ok (mPure_bind_ok h4.2)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h6.2
        exact .seq (SafeFlatBr.seq .frameAddr (.seq (safe_wordToBytes hwb1 (by simp) h3.1)
          (safe_wordToBytes (SlotSet.bounded_mono hwb1 (grows_wordToBytes' h3.1).slots)
            (by simp) h4.1))).drop_add (safe_lowerParams h6.1)
      · obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
        exact .seq .skip (safe_lowerParams h2.1)

/-- `Lower.argWords` on a word-classed argument is `SafeFlat`. -/
private theorem safe_argWords_word {pub : SlotSet} :
    ∀ {scope cCall bytes atom alloc after code ws}, scope.width = .w64 →
      pub.Bounded alloc.nextSlot →
      Lower.argWords scope cCall (.word bytes) atom alloc = .ok ((code, ws), after) →
      SafeFlat pub code pub := by
  intro scope cCall bytes atom alloc after code ws hsw hb hlow
  obtain ⟨res, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
  rcases res with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (pub := pub) hb hstep.1
  have hg := grows_atomSrc' hstep.1
  have htail := hstep.2
  cases src with
  | word _ =>
    simp only [hsw, show Width.w64.bits = 64 by rfl, ↓reduceIte] at htail
    split at htail
    · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
      exact .seq hsrcOut.safe ((safe_sext32 _ _).drop hb hg.slots)
    · split at htail
      · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
        exact .seq hsrcOut.safe ((SafeFlatBr.bin_nvl rfl).drop hb hg.slots)
      · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
        exact hsrcOut.safe
  | mem addr off =>
    simp only [hsw, show Width.w64.bytes = 8 by rfl] at htail
    obtain ⟨c₂, a₂, hrd⟩ := mBind_ok (freshSlot_bind_ok htail)
    obtain ⟨rfl, _⟩ := hsrcOut.memSlot addr off rfl
    have hrd_sf := (safe_bytesToWord (pub := pub.add alloc.nextSlot)
      (SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _)) (by simp) hsrcOut.bounded
      hrd.1).1.drop_add
    have hrest := hrd.2
    split at hrest
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe (.seq hrd_sf ((safe_sext32 _ _).drop hb hg.slots))
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe hrd_sf
  | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.argWords` is `SafeFlat` and preserves `pub`. -/
private theorem safe_argWords {pub : SlotSet} :
    ∀ {scope cCall cls atom alloc after code ws}, scope.width = .w64 →
      pub.Bounded alloc.nextSlot →
      Lower.argWords scope cCall cls atom alloc = .ok ((code, ws), after) →
      SafeFlat pub code pub := by
  intro scope cCall cls atom alloc after code ws hsw hb hlow
  cases cls with
  | none =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact .skip
  | ref =>
    obtain ⟨res, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hstep.2
    exact safe_atomOperand hsw hb hstep.1
  | slice =>
    obtain ⟨res, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    rcases res with ⟨c₁, src, ty⟩
    have htail := hstep.2
    cases src <;> try simp [M.refuse_ok] at htail
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact (safe_atomSrc_step hb hstep.1).safe
  | word _ => exact safe_argWords_word hsw hb hlow
  | wide =>
    obtain ⟨resW, aW, hwide⟩ := mBind_ok (by simpa only [Lower.argWords, atomWide] using hlow)
    obtain ⟨resS, mid, hsrc⟩ := mBind_ok hwide.1
    rcases resS with ⟨c₁, src, ty⟩
    have hsrcOut := safe_atomSrc_step (pub := pub) hb hsrc.1
    have htail := hsrc.2
    cases src with
    | wide _ _ =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hwide.2
      exact hsrcOut.safe
    | mem addr off =>
      simp only [hsw, show Width.w64.bytes = 8 by rfl] at htail
      have h1 := freshSlot_bind_ok htail
      obtain ⟨w, a₃, hacc⟩ := mBind_ok (freshSlot_bind_ok h1)
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hacc.2
      obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hwide.2
      obtain ⟨rfl, _⟩ := hsrcOut.memSlot addr off rfl
      exact (SafeFlatBr.seq hsrcOut.safe (.seq
        ((SafeFlatBr.load (by simp)).drop hsrcOut.bounded (Nat.le_refl _))
        ((SafeFlatBr.load (by simp)).drop hsrcOut.bounded (Nat.le_succ _)))).drop_add
    | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.argsWords` is `SafeFlat` and preserves `pub`. -/
public theorem safe_argsWords {pub : SlotSet} :
    ∀ {scope cCall clss args alloc after code ws}, scope.width = .w64 →
      pub.Bounded alloc.nextSlot →
      Lower.argsWords scope cCall clss args alloc = .ok ((code, ws), after) →
      SafeFlat pub code pub
  | _, _, [], [], _, _, _, _, _, _, h => by
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h
    exact .skip
  | _, _, [], _ :: _, _, _, _, _, _, _, h | _, _, _ :: _, [], _, _, _, _, _, _, h => by
    simp [Lower.argsWords, M.refuse_ok] at h
  | _, _, c :: cs, a :: as, alloc, _, _, _, hsw, hb, h => by
    obtain ⟨r₁, a₁, h1⟩ := mBind_ok (by simpa only [Lower.argsWords] using h)
    obtain ⟨r₂, a₂, h2⟩ := mBind_ok h1.2
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h2.2
    exact .seq (safe_argWords hsw hb h1.1)
      (safe_argsWords hsw (SlotSet.bounded_mono hb (grows_argWords' h1.1).slots) h2.1)

/-- Result of `safe_hiddenOf`: the post-setup public slot set `pub'` together with safety of
`hid.code` and `hid.copyOut`, monotonicity, boundedness, and destination publicity. This is
proof-only evidence. -/
public structure SafeHiddenOut (pub pub' : SlotSet) (after : Alloc) (dest : Dest)
    (hid : Hidden) : Prop where
  /-- setup code `hid.code` is `SafeFlat` into `pub'` -/
  safeCode : SafeFlat pub hid.code pub'
  /-- every originally public slot stays in `pub'` -/
  le : pub'.Le pub
  /-- `pub'` is bounded by `after.nextSlot` -/
  bounded : pub'.Bounded after.nextSlot
  /-- copy-out code `hid.copyOut` is `SafeFlat` into `pub'.clear (destWrites dest)` -/
  safeCopyOut : SafeFlat pub' hid.copyOut (pub'.clear (destWrites dest))
  /-- any memory destination in `hid.dest` has its base slot in `pub'` -/
  destPub : ∀ b p, hid.dest = .mem b p → pub' b

/-- `Lower.hiddenOf` produces a public slot set satisfying `SafeHiddenOut`. -/
public theorem safe_hiddenOf {pub : SlotSet} :
    ∀ {scope sig res dest alloc after hid}, scope.width = .w64 → pub.Bounded alloc.nextSlot →
      (∀ b p, dest = .mem b p → pub b) → (∀ g, dest = .pair g → g < alloc.nextSlot) →
      Lower.hiddenOf scope sig res dest alloc = .ok (hid, after) →
      ∃ pub', SafeHiddenOut pub pub' after dest hid := by
  intro scope sig res dest alloc after hid hsw hb hdest hpair_lt hlow
  cases res with
  | none | words _ _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨pub, .skip, fun _ h => h, hb, SafeFlatBr.skip.weaken_post fun _ h => h.1, hdest⟩
  | hidden _ =>
    obtain ⟨resT, a₁, ht⟩ := mBind_ok (by simpa only [Lower.hiddenOf, hsw] using hlow)
    rcases resT with ⟨tc, d, src⟩
    obtain ⟨ao, a₂, hm⟩ := mBind_ok ht.2
    rcases ao with ⟨a, o⟩
    obtain ⟨co, a₃, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    obtain ⟨rfl, rfl⟩ : d = .mem a o ∧ a₁ = a₂ := by
      cases d <;> simp [memDest, M.pure_ok, M.refuse_ok] at hm
      exact ⟨by rw [hm.1.1.1, hm.1.1.2], hm.1.2⟩
    have htOut := safe_tempFor (pub := pub) ht.1
    obtain ⟨rfl, rfl, ha_lt⟩ := htOut.memSpec a o rfl
    let pub' := pub.add alloc.nextSlot
    have hb_a₁ : pub'.Bounded a₁.nextSlot :=
      SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) ha_lt
    refine ⟨pub', .seq htOut.safe ((SafeFlatBr.bin_nvl rfl).drop hb_a₁ (Nat.le_refl _)),
      SlotSet.le_add _,
      SlotSet.bounded_mono (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _)) (grows_copy' hout.1).slots,
      safe_copy (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _))
        (fun _ _ h => by
          cases h
          simp [pub'])
        (fun b p hdp => .inr (hdest b p hdp))
        (fun _ _ g h hdg => by
          cases h
          exact Nat.ne_of_gt (hpair_lt g hdg)) hout.1,
      by rintro _ _ ⟨⟩⟩

/-- `Lower.resultCodeOf` is `SafeFlat` and clears only `destWrites dest`. -/
public theorem safe_resultCodeOf {pub : SlotSet} :
    ∀ {ty res dsts dest alloc after code}, pub.Bounded alloc.nextSlot →
      (∀ b p, dest = .mem b p → pub b) →
      Lower.resultCodeOf .w64 ty res dsts dest alloc = .ok (code, after) →
      SafeFlat pub code (pub.clear (destWrites dest)) := by
  intro ty res dsts dest alloc after code hb hdest hlow
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ h => h.1
  cases res with
  | none | hidden _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post hcl
  | words count bytes => match count, dsts with
    | 1, [r] =>
      simp only [Lower.resultCodeOf] at hlow
      split at hlow
      · exact safe_copy hb (by rintro _ _ ⟨⟩) hdest (by rintro _ _ _ ⟨⟩ _) hlow
      · cases dest with
        | mem a o =>
          exact (safe_wordToBytes hb (hdest a o rfl)
            (by simpa [show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post hcl
        | _ =>
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
          exact SafeFlatBr.skip.weaken_post hcl
    | 2, [r1, r2] =>
      simp only [Lower.resultCodeOf, not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hlow
      cases dest with
      | mem a o =>
        obtain ⟨c₁, a₁, hlo⟩ := mBind_ok hlow
        obtain ⟨c₂, a₂, hhi⟩ := mBind_ok hlo.2
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hhi.2
        have hlo' : Lower.wordToBytes 8 8 (.slot r1) a o alloc = .ok (c₁, a₁) := by
          simpa [show Width.w64.bytes = 8 by rfl] using hlo.1
        have hhi' : Lower.wordToBytes 8 (bytes - 8) (.slot r2) a (o + 8) a₁ = .ok (c₂, a₂) := by
          simpa [show Width.w64.bytes = 8 by rfl] using hhi.1
        exact (SafeFlatBr.seq (safe_wordToBytes hb (hdest a o rfl) hlo')
          (safe_wordToBytes (SlotSet.bounded_mono hb (grows_wordToBytes' hlo').slots)
            (hdest a o rfl) hhi')).weaken_post hcl
      | _ =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
        exact SafeFlatBr.skip.weaken_post hcl
    | 0, _ | _ + 3, _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact SafeFlatBr.skip.weaken_post hcl

/-! ## Callee leakage assumptions, `PairRuns`, `CtInv`, and `ctPub` -/

/-- Ambient pair of 64-bit Core/Flat runs and leakage contexts compared for constant-time
noninterference. This is data, fixed across an expression or function proof. -/
public structure PairRuns where
  /-- first 64-bit Core/Flat simulation run -/
  run₁ : Lower.Sim.Run .w64
  /-- second 64-bit Core/Flat simulation run -/
  run₂ : Lower.Sim.Run .w64
  /-- first Flat leakage context -/
  lctx₁ : Flat.LeakCtx 64
  /-- second Flat leakage context -/
  lctx₂ : Flat.LeakCtx 64

/-- Assumptions on the `fnLeak` traces of callees for `lowerFn_ct_sound`. This is proof-only
evidence that every Millipede callee invoked in `e` produces equal, defined leakage traces when
called on public-agreeing, shape-agreeing arguments. -/
public structure FlatCalleesLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (e : Exp) : Prop where
  /-- every callee in `Lower.callSites e` has equal, defined `fnLeak` on related inputs -/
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

/-- Every reference-typed cell holds identical Core values in both states. -/
@[expose] public def RefAgree (cells : List LabelCheck.Cell) (st₁ st₂ : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell), cells[idx]? = some c → c.ref = true →
    st₁.cells[idx]? = st₂.cells[idx]?

/-- A destination's base address slot agrees across two Flat states and lies below `alloc`. -/
@[expose] public def DestAgree (alloc : Alloc) (dest : Dest) (fst₁ fst₂ : Flat.State 64) : Prop :=
  (∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < alloc.nextSlot) ∧
  (∀ g, dest = .pair g → g < alloc.nextSlot)

/-- Construct `DestAgree` for any non-memory destination. -/
public theorem DestAgree.nonMem {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (h : ∀ a o, dest ≠ .mem a o) (hp : ∀ g, dest = .pair g → g < alloc.nextSlot) :
    DestAgree alloc dest fst₁ fst₂ :=
  ⟨fun a o heq => absurd heq (h a o), hp⟩

/-- Preserve `DestAgree` across fresh-slot-only Flat transitions. -/
public theorem DestAgree.of_onlyFresh {a₀ a₁ : Alloc} {dest : Dest}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (hd : DestAgree a₀ dest fst₁ fst₂) :
    Alloc.Grows a₀ a₁ → OnlyFresh a₀ fst₁ fst₁' → OnlyFresh a₀ fst₂ fst₂' →
    DestAgree a₁ dest fst₁' fst₂' := by
  intro hg of₁ of₂
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  exact ⟨by rw [of₁.slots a hlt, of₂.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩

/-- The destination slot set of a `DestAgree` destination is bounded by `alloc.nextSlot`. -/
public theorem DestAgree.bounded {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (hd : DestAgree alloc dest fst₁ fst₂) : (SlotSet.ofDest dest).Bounded alloc.nextSlot := by
  intro k hk
  cases dest <;> simp at hk
  rw [hk]
  exact (hd.1 _ _ rfl).2

/-- A `DestAgree` destination yields `FrameAgree` on its base slot. -/
public theorem DestAgree.frameAgree {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (hd : DestAgree alloc dest fst₁ fst₂) (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr) :
    FrameAgree (SlotSet.ofDest dest) fst₁ fst₂ := by
  refine ⟨hda, fun k hk => ?_⟩
  cases dest <;> simp at hk
  rw [hk]
  exact (hd.1 _ _ rfl).1

/-- The paired invariant connecting two Core states and their lowered Flat states. This is
proof-only evidence threaded through every expression and place lowering lemma. -/
public structure CtInv (pr : PairRuns) (cells : List LabelCheck.Cell) (scope : Lower.Scope)
    (alloc : Alloc) (st₁ st₂ : Core.State) (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- first Core/Flat simulation invariant -/
  inv₁ : Inv pr.run₁ scope alloc st₁ fst₁
  /-- second Core/Flat simulation invariant -/
  inv₂ : Inv pr.run₂ scope alloc st₂ fst₂
  /-- Core label-soundness relation between the two states -/
  rel : LabelSound.Rel pr.lctx₁.labels cells st₁ st₂
  /-- reference cells agree identically between the two Core states -/
  refAgree : RefAgree cells st₁ st₂
  /-- both leakage contexts use the same callee labels -/
  hsl : pr.lctx₁.labels = pr.lctx₂.labels
  /-- first simulation run uses the first leakage context's Flat context -/
  ctx₁ : pr.run₁.flat = pr.lctx₁.ctx
  /-- second simulation run uses the second leakage context's Flat context -/
  ctx₂ : pr.run₂.flat = pr.lctx₂.ctx
  /-- both frames have the same stack data-block base address -/
  dataAddrEq : fst₁.frame.dataAddr = fst₂.frame.dataAddr
  /-- both runs have the same hidden return pointer address -/
  hiddenEq : pr.run₁.hidden = pr.run₂.hidden
  /-- both runs have the same reference target cells -/
  targetsEq : pr.run₁.targets = pr.run₂.targets
  /-- both runs share the same free-address predicate -/
  freeEq : pr.run₁.free = pr.run₂.free

/-- Public slots available at an expression entry: the hidden return pointer (if any) and the
destination base slot (if memory). -/
@[simp, expose] public def ctPub (scope : Lower.Scope) (dest : Dest) : SlotSet :=
  SlotSet.or
    (match scope.result with | .hidden _ => .ofSlot scope.hiddenSlot | _ => fun _ => False)
    (.ofDest dest)

/-- Convert a `Reaches` proof in `pr.run₁.flat` to `pr.lctx₁.ctx`. -/
public theorem CtInv.reach₁ {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ a b stmt}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Reaches pr.run₁.flat stmt a b → Reaches pr.lctx₁.ctx stmt a b :=
  fun ct => Reaches.of_ctx ct.ctx₁

/-- Convert a `Reaches` proof in `pr.run₂.flat` to `pr.lctx₂.ctx`. -/
public theorem CtInv.reach₂ {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ a b stmt}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Reaches pr.run₂.flat stmt a b → Reaches pr.lctx₂.ctx stmt a b :=
  fun ct => Reaches.of_ctx ct.ctx₂

/-- Convert a `Reaches` proof in `pr.lctx₁.ctx` back to `pr.run₁.flat`. -/
public theorem CtInv.unreach₁ {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ a b stmt}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Reaches pr.lctx₁.ctx stmt a b → Reaches pr.run₁.flat stmt a b :=
  fun ct => Reaches.of_ctx ct.ctx₁.symm

/-- Convert a `Reaches` proof in `pr.lctx₂.ctx` back to `pr.run₂.flat`. -/
public theorem CtInv.unreach₂ {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂ a b stmt}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      Reaches pr.lctx₂.ctx stmt a b → Reaches pr.run₂.flat stmt a b :=
  fun ct => Reaches.of_ctx ct.ctx₂.symm

/-- Both runs have the same list of cell locations for `scope`. -/
public theorem CtInv.cellsOf_eq {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      cellsOf pr.run₁ scope = cellsOf pr.run₂ scope := by
  intro scope alloc st₁ st₂ fst₁ fst₂ ct
  have hda : pr.run₁.dataAddr = pr.run₂.dataAddr := by
    rw [← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
  simp only [cellsOf, hda, ct.targetsEq]

/-- Both runs map Core paths to identical memory homes in `scope`. -/
public theorem CtInv.homeIn_eq {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      homeIn pr.run₁ scope = homeIn pr.run₂ scope := by
  intro scope alloc st₁ st₂ fst₁ fst₂ ct
  funext p
  simp only [homeIn, ct.cellsOf_eq]

/-- Advance `CtInv` across a single `.tick 1` step. -/
public theorem CtInv.tick {pr cells} :
    ∀ {scope alloc st₁ st₂ fst₁ fst₂}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      CtInv pr cells scope alloc st₁.tick st₂.tick
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } :=
  fun ct => { ct with inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }

/-- Advance `CtInv` across fresh-slot-only transitions and allocator growth. -/
public theorem CtInv.ofFresh {pr cells} :
    ∀ {scope alloc a₁ st₁ st₂ fst₁ fst₂ fst₁' fst₂'},
      CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ → Alloc.Grows alloc a₁ →
      OnlyFresh alloc fst₁ fst₁' → OnlyFresh alloc fst₂ fst₂' →
      CtInv pr cells scope a₁ st₁ st₂ fst₁' fst₂' :=
  fun ct hg of₁ of₂ =>
    { ct with
        inv₁ := (of₁.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg)
        inv₂ := (of₂.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg)
        dataAddrEq := of₁.dataAddr.trans (ct.dataAddrEq.trans of₂.dataAddr.symm) }

/-- `ctPub scope dest` is bounded by `alloc.nextSlot`. -/
public theorem ctPub_bounded {run : Run .w64} {scope : Lower.Scope} :
    ∀ {alloc dest fst₁ fst₂}, Allocated run scope alloc → DestAgree alloc dest fst₁ fst₂ →
      (ctPub scope dest).Bounded alloc.nextSlot := by
  intro alloc dest fst₁ fst₂ halloc hdest k hk
  refine hk.elim (fun h => ?_) (hdest.bounded k)
  cases hres : scope.result <;> simp [hres] at h
  subst h
  exact halloc.hidden _ (by simp [hiddenSlots, hres])

/-- `CtInv` together with `DestAgree` yields `FrameAgree (ctPub scope dest)`. -/
public theorem CtInv.frameAgree {pr cells} :
    ∀ {scope alloc dest st₁ st₂ fst₁ fst₂}, CtInv pr cells scope alloc st₁ st₂ fst₁ fst₂ →
      DestAgree alloc dest fst₁ fst₂ → FrameAgree (ctPub scope dest) fst₁ fst₂ := by
  intro scope alloc dest st₁ st₂ fst₁ fst₂ ct hd
  refine FrameAgree.or ⟨ct.dataAddrEq, fun k hk => ?_⟩ (hd.frameAgree ct.dataAddrEq)
  cases hres : scope.result <;> simp [hres] at hk
  subst hk
  have hm : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hres]
  rw [ct.inv₁.hidden _ hm, ct.inv₂.hidden _ hm, ct.hiddenEq]

end Millipede.LowerCt

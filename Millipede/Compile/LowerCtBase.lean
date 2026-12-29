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

/-! ## Monadic unpacking and allocator growth -/

/-- A successful monadic bind in `M` decomposes into an intermediate value, an intermediate
allocator state, and both step proofs. -/
public theorem mBind_ok {α β : Type} {m : M α} {f : α → M β} {a a' : Alloc} {r : β}
    (h : (m >>= f) a = .ok (r, a')) : ∃ v mid, m a = .ok (v, mid) ∧ f v mid = .ok (r, a') :=
  M.bind_ok.1 h

/-- A successful `freshSlot` bind passes `a.nextSlot` and the incremented allocator to the
continuation. -/
public theorem freshSlot_bind_ok {α : Type} {f : Nat → M α} {a a' : Alloc} {r : α}
    (h : (freshSlot >>= f) a = .ok (r, a')) :
    f a.nextSlot { a with nextSlot := a.nextSlot + 1 } = .ok (r, a') := by
  obtain ⟨n, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- A successful `freshSlot` followed by `pure` produces `f a.nextSlot` and increments `nextSlot`. -/
public theorem freshSlot_pure_ok {α : Type} {f : Nat → α} {a a' : Alloc} {r : α}
    (h : (freshSlot >>= fun n => pure (f n)) a = .ok (r, a')) :
    f a.nextSlot = r ∧ { a with nextSlot := a.nextSlot + 1 } = a' :=
  M.pure_ok.1 (freshSlot_bind_ok h)

/-- A successful `pure` bind in `M` evaluates its continuation at the pure value and unchanged
allocator. -/
public theorem mPure_bind_ok {α β : Type} {v : α} {f : α → M β} {a a' : Alloc} {r : β}
    (h : (pure v >>= f) a = .ok (r, a')) : f v a = .ok (r, a') := by
  obtain ⟨v', mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hstep.1
  exact hstep.2

/-- A `Lower.refuse` followed by a bind in `M` never succeeds. -/
public theorem mRefuse_bind_ok {α β : Type} {msg : String} {f : α → M β} {a a' : Alloc} {r : β}
    (h : (Lower.refuse msg >>= f) a = .ok (r, a')) : False := by
  obtain ⟨_, _, hstep⟩ := M.bind_ok.1 h
  exact (M.refuse_ok.1 hstep.1).elim

/-- A successful `Except.bind` decomposes into an intermediate value and both step proofs. -/
public theorem exBind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) : ∃ v, m = .ok v ∧ f v = .ok r :=
  except_bind_ok.1 h

/-- Equal Flat execution contexts preserve `Reaches`. -/
public theorem Reaches.of_ctx {w : Nat} {ctx₁ ctx₂ : Flat.Ctx w} {s : Flat.Stmt}
    {a b : Flat.State w} (h : ctx₁ = ctx₂) (r : Reaches ctx₁ s a b) : Reaches ctx₂ s a b := by
  rwa [← h]

/-- `Lower.atomSrc` grows the allocator monotonically. -/
public theorem grows_atomSrc' {scope : Lower.Scope} {atom : Atom} {a a' : Alloc}
    {res : Flat.Stmt × Src × Ty} (h : Lower.atomSrc scope atom a = .ok (res, a')) :
    Alloc.Grows a a' :=
  grows_atomSrc scope atom a res a' h

/-- `Lower.atomOperand` grows the allocator monotonically. -/
public theorem grows_atomOperand' {scope : Lower.Scope} {atom : Atom} {a a' : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : Lower.atomOperand scope atom a = .ok (res, a')) :
    Alloc.Grows a a' :=
  grows_atomOperand scope atom a res a' h

/-- `Lower.resolvePlace` grows the allocator monotonically. -/
public theorem grows_resolvePlace' {scope : Lower.Scope} {p : Core.Place} {a a' : Alloc}
    {res : Resolved} (h : Lower.resolvePlace scope p a = .ok (res, a')) : Alloc.Grows a a' :=
  grows_resolvePlace scope p a res a' h

/-- `Lower.copy` on 64-bit targets grows the allocator monotonically. -/
public theorem grows_copy' {ty : Ty} {src : Src} {dest : Dest} {a a' : Alloc} {code : Flat.Stmt}
    (h : Lower.copy .w64 ty src dest a = .ok (code, a')) : Alloc.Grows a a' :=
  grows_copy .w64 ty src dest a code a' h

/-- `Lower.wordToBytes` grows the allocator monotonically. -/
public theorem grows_wordToBytes' {wb size dst off : Nat} {word : Flat.Operand} {a a' : Alloc}
    {code : Flat.Stmt} (h : Lower.wordToBytes wb size word dst off a = .ok (code, a')) :
    Alloc.Grows a a' :=
  grows_wordToBytes wb size word dst off a code a' h

/-- `Lower.homeFor` grows the allocator monotonically. -/
public theorem grows_homeFor' {w : Core.Width} {ty : Ty} {borrowed : Bool} {a a' : Alloc}
    {home : Home} (h : Lower.homeFor w ty borrowed a = .ok (home, a')) : Alloc.Grows a a' :=
  grows_homeFor w ty borrowed a home a' h

/-- `Lower.homeDest` grows the allocator monotonically. -/
public theorem grows_homeDest' {w : Core.Width} {ty : Ty} {home : Home} {a a' : Alloc}
    {res : Flat.Stmt × Dest} (h : Lower.homeDest w ty home a = .ok (res, a')) : Alloc.Grows a a' :=
  grows_homeDest w ty home a res a' h

/-- `Lower.tempFor` grows the allocator monotonically. -/
public theorem grows_tempFor' {w : Core.Width} {ty : Ty} {a a' : Alloc}
    {res : Flat.Stmt × Dest × Src} (h : Lower.tempFor w ty a = .ok (res, a')) : Alloc.Grows a a' :=
  grows_tempFor w ty a res a' h

/-- `Lower.lowerExp` grows the allocator monotonically. -/
public theorem grows_lowerExp' {scope : Lower.Scope} {e : Exp} {dest : Dest} {a a' : Alloc}
    {code : Flat.Stmt} (h : lowerExp scope e dest a = .ok (code, a')) : Alloc.Grows a a' :=
  lowerExp_grows e scope dest a code a' h

/-- `Lower.emitReturn` grows the allocator monotonically. -/
public theorem grows_emitReturn' {scope : Lower.Scope} {src : Src} {a a' : Alloc} {code : Flat.Stmt}
    (h : Lower.emitReturn scope src a = .ok (code, a')) : Alloc.Grows a a' :=
  grows_emitReturn scope src a code a' h

/-- `Lower.zeroBytes` grows the allocator monotonically. -/
public theorem grows_zeroBytes' {step bytes addr off : Nat} {a a' : Alloc} {code : Flat.Stmt}
    (h : Lower.zeroBytes step bytes addr off a = .ok (code, a')) : Alloc.Grows a a' :=
  grows_zeroBytes step bytes addr off a code a' h

/-- `Lower.indexAddr` grows the allocator monotonically. -/
public theorem grows_indexAddr' {base idx : Flat.Operand} {sz : Nat} {a a' : Alloc}
    {res : Flat.Stmt × Nat} (h : Lower.indexAddr base idx sz a = .ok (res, a')) :
    Alloc.Grows a a' :=
  grows_indexAddr base idx sz a res a' h

/-- `LabelCheck.ctCheck` implies `LabelCheck.check` with the same output. -/
public theorem ctCheck_implies_check' {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell}
    {inLoop : Bool} {e : Exp} {out : Out} (h : LabelCheck.ctCheck scope cells inLoop e = .ok out) :
    LabelCheck.check scope cells inLoop e = .ok out :=
  CtSound.ctCheck_implies_check scope cells inLoop e out h

/-- A successful `LabelCheck.ctCheck` outside a loop has `exit = false`. -/
public theorem ctCheck_exit_false' {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell}
    {e : Exp} {out : Out} (h : LabelCheck.ctCheck scope cells false e = .ok out) :
    out.exit = false :=
  CtSound.ctCheck_exit_false scope cells e out h

/-! ## Extra constant-time checks for lowering -/

/-- The label tree that `LabelCheck.retryBody` settles on when checking a `let` body. -/
@[expose]
public def retryLetTree (f : LabelTree → Result Out) : Nat → LabelTree → LabelTree
  | 0, t => t
  | n + 1, t =>
    match f t with
    | .error (.raise 0 sel need) =>
      let t' := t.raiseAt sel need
      if t' = t then t else retryLetTree f n t'
    | _ => t

/-- If `retryBody` succeeds, `f` succeeds at `retryLetTree`. The proof proceeds by structural
induction on the retry fuel `n`. -/
public theorem retryLetTree_ok {f : LabelTree → Result Out} {n : Nat} {t : LabelTree} {o : Out}
    (h : retryBody f n t = .ok o) : f (retryLetTree f n t) = .ok o := by
  induction n generalizing t with
  | zero =>
    simp only [retryBody, retryLetTree, unbind] at h ⊢
    cases hf : f t with
    | ok _ => simp_all
    | error e =>
      cases e with
      | refuse _ => simp [hf] at h
      | raise i _ _ => cases i <;> simp [hf, LabelCheck.refuse] at h
  | succ n ih =>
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
            exact ih h

mutual
/-- Extra constant-time checks required for `lower` to preserve leakage traces. -/
@[expose]
public def ctLowerOk (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell) (pc : Bool) :
    Exp → Bool
  | .atom _ | .bin .. | .un .. | .read _ | .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont |
    .ret _ => true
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
        let t :=
          retryLetTree (fun t => ctCheck scope (⟨t, false⟩ :: cells) after body)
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
@[expose]
public def ctLowerOkArms (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell) (pc : Bool) :
    ExpList → Bool
  | .nil => true
  | .cons arm rest => ctLowerOk scope cells pc arm && ctLowerOkArms scope cells pc rest
end

/-- Extra constant-time lowering check for a function across all label instantiations. -/
@[expose]
public def ctLowerFnOk (labels : Callee → Option FnLabels) (f : Core.Fn) (own : FnLabels) : Bool :=
  (LabelCheck.instantiations own.vars).all fun inst =>
    let iv := fun v => inst.getD v false
    ctLowerOk ⟨labels, own.resTree.at iv⟩
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body

/-! ## Leakage equivalence `SameLeak` and combinators -/

/-- Evidence that two Flat runs of `stmt` at fuels `f₁` and `f₂` produce equal, defined leakage
traces. This is proof-only evidence. -/
public structure SameLeakTrace (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) (f₁ f₂ : Nat) : Prop where
  /-- both runs emit the same leakage trace option -/
  eq : Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂
  /-- the shared leakage trace is defined -/
  defined : (Flat.Stmt.leak lctx₁ f₁ stmt fst₁).isSome

/-- Two Flat runs of `stmt` emit the same defined leakage trace at some pair of fuels. -/
@[expose]
public def SameLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt) (fst₁ fst₂ : Flat.State 64) :
    Prop :=
  ∃ f₁ f₂, SameLeakTrace lctx₁ lctx₂ stmt fst₁ fst₂ f₁ f₂

/-- Evidence that running `stmt` with `f` fuel neither runs out of fuel nor gets stuck. This is
proof-only evidence. -/
public structure ExecOk {w : Nat} (ctx : Flat.Ctx w) (f : Nat) (stmt : Flat.Stmt)
    (st : Flat.State w) : Prop where
  /-- execution does not run out of fuel -/
  notOutOfFuel : Flat.exec ctx f stmt st ≠ .outOfFuel
  /-- execution does not get stuck -/
  notStuck : Flat.exec ctx f stmt st ≠ .stuck

/-- Paired `Reaches` witnesses for two runs executing the same statement. This is proof-only
evidence. -/
public structure PairReaches (ctx₁ ctx₂ : Flat.Ctx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ mid₁ mid₂ : Flat.State 64) : Prop where
  /-- the first run reaches `mid₁` from `fst₁` -/
  run₁ : Reaches ctx₁ stmt fst₁ mid₁
  /-- the second run reaches `mid₂` from `fst₂` -/
  run₂ : Reaches ctx₂ stmt fst₂ mid₂

/-- Paired reaching executions of `stmt` that also emit identical leakage traces. This is
proof-only evidence. -/
public structure StepSameLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ mid₁ mid₂ : Flat.State 64) : Prop where
  /-- the first run reaches `mid₁` from `fst₁` -/
  reach₁ : Reaches lctx₁.ctx stmt fst₁ mid₁
  /-- the second run reaches `mid₂` from `fst₂` -/
  reach₂ : Reaches lctx₂.ctx stmt fst₂ mid₂
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak lctx₁ lctx₂ stmt fst₁ fst₂

/-- Two non-`outOfFuel` Flat executions of the same statement from the same state produce the
same outcome. This follows by raising both fuels to their maximum via `Flat.exec_fuel_le`. -/
private theorem exec_det {w f₁ f₂ : Nat} {ctx : Flat.Ctx w} {stmt : Flat.Stmt} {st : Flat.State w}
    (hne₁ : Flat.exec ctx f₁ stmt st ≠ .outOfFuel) (hne₂ : Flat.exec ctx f₂ stmt st ≠ .outOfFuel) :
    Flat.exec ctx f₁ stmt st = Flat.exec ctx f₂ stmt st :=
  (Flat.exec_fuel_le (Nat.le_max_left f₁ f₂) hne₁).symm.trans
    (Flat.exec_fuel_le (Nat.le_max_right f₁ f₂) hne₂)

/-- An outcome equal to a non-`outOfFuel` outcome is itself not `outOfFuel`. -/
private theorem ne_outOfFuel_of_eq {w : Nat} {a b : Flat.Outcome w} (h : a = b)
    (hne : b ≠ .outOfFuel) : a ≠ .outOfFuel := by rwa [h]

/-- `Reaches` is deterministic with respect to the final state. -/
public theorem reaches_det {ctx₁ ctx₂ : Flat.Ctx 64} {stmt : Flat.Stmt}
    {fst fst' fst'' : Flat.State 64} (hctx : ctx₁ = ctx₂) (r₁ : Reaches ctx₁ stmt fst fst')
    (r₂ : Reaches ctx₂ stmt fst fst'') : fst' = fst'' := by
  subst hctx
  have hd :=
    exec_det (ne_outOfFuel_of_eq r₁.choose_spec nofun) (ne_outOfFuel_of_eq r₂.choose_spec nofun)
  rw [r₁.choose_spec, r₂.choose_spec] at hd
  exact Flat.Outcome.normal.inj hd

/-- Any non-`outOfFuel` Flat execution uses positive fuel. -/
private theorem exec_pos {w f : Nat} {ctx : Flat.Ctx w} {stmt : Flat.Stmt} {st : Flat.State w}
    (hne : Flat.exec ctx f stmt st ≠ .outOfFuel) : ∃ n, f = n + 1 := by
  cases f with
  | zero => exact absurd rfl hne
  | succ n => exact ⟨n, rfl⟩

/-- Inverting `Reaches` on a sequence yields an intermediate state reached by the first
statement and from which the second statement reaches the end. -/
public theorem Reaches.seq_inv {w : Nat} {ctx : Flat.Ctx w} {first second : Flat.Stmt}
    {st out : Flat.State w} (h : Reaches ctx (.seq first second) st out) :
    ∃ mid, Reaches ctx first st mid ∧ Reaches ctx second mid out := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨n, rfl⟩ := exec_pos (ne_outOfFuel_of_eq hf nofun)
  simp only [Flat.exec] at hf
  cases ha : Flat.exec ctx n first st <;> simp [ha] at hf
  exact ⟨_, ⟨n, ha⟩, ⟨n, hf⟩⟩

/-- When a sequence neither runs out of fuel nor gets stuck and its first statement reaches `mid`,
its second statement produces the same outcome from `mid`. -/
public theorem exec_seq_not_stuck {f : Nat} {ctx : Flat.Ctx 64} {first second : Flat.Stmt}
    {st mid : Flat.State 64} (hok : ExecOk ctx f (.seq first second) st)
    (ra : Reaches ctx first st mid) :
    ∃ f', Flat.exec ctx f' second mid = Flat.exec ctx f (.seq first second) st := by
  obtain ⟨n, rfl⟩ := exec_pos hok.notOutOfFuel
  have hne := hok.notOutOfFuel
  have hns := hok.notStuck
  simp only [Flat.exec] at hne hns ⊢
  cases ha : Flat.exec ctx n first st with
  | normal m =>
    rw [reaches_det rfl ⟨n, ha⟩ ra]
    exact ⟨n, rfl⟩
  | outOfFuel => exact absurd (by simp [ha]) hne
  | stuck => exact absurd (by simp [ha]) hns
  | branch _ _
  | ret _
    _ =>
    have hd := exec_det (ne_outOfFuel_of_eq ha nofun) (ne_outOfFuel_of_eq ra.choose_spec nofun)
    rw [ha, ra.choose_spec] at hd
    cases hd

/-- Any two defined leakage traces witnessing a `SameLeak` relation are equal. This follows from
fuel monotonicity on both sides. -/
public theorem SameLeak.leak_eq {f₁ f₂ : Nat} {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (h : SameLeak lctx₁ lctx₂ stmt fst₁ fst₂)
    (hdef :
      (Flat.Stmt.leak lctx₁ f₁ stmt fst₁).isSome ∧ (Flat.Stmt.leak lctx₂ f₂ stmt fst₂).isSome) :
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂ := by
  obtain ⟨g₁, g₂, htr⟩ := h
  have hdef₂ : (Flat.Stmt.leak lctx₂ g₂ stmt fst₂).isSome := by
    rw [← htr.eq]
    exact htr.defined
  calc
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₁ (max f₁ g₁) stmt fst₁ :=
      (Flat.Stmt.leak_fuel_le (Nat.le_max_left f₁ g₁) hdef.1).symm
    _ = Flat.Stmt.leak lctx₁ g₁ stmt fst₁ :=
      Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ g₁) htr.defined
    _ = Flat.Stmt.leak lctx₂ g₂ stmt fst₂ := htr.eq
    _ = Flat.Stmt.leak lctx₂ (max g₂ f₂) stmt fst₂ :=
      (Flat.Stmt.leak_fuel_le (Nat.le_max_left g₂ f₂) hdef₂).symm
    _ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂ := Flat.Stmt.leak_fuel_le (Nat.le_max_right g₂ f₂) hdef.2

/-- Adding a constant cost offset to a Flat state leaves `Stmt.leak` unchanged. The proof proceeds
by structural induction on fuel using `exec_addCost`. -/
private theorem leak_addCost {w d : Nat} (lctx : Flat.LeakCtx w) (fuel : Nat) (stmt : Flat.Stmt)
    (st : Flat.State w) :
    Flat.Stmt.leak lctx fuel stmt { st with cost := st.cost + d } =
      Flat.Stmt.leak lctx fuel stmt st := by
  induction fuel generalizing stmt st with
  | zero => rfl
  | succ n ih =>
    cases stmt with
    | seq first second =>
      simp only [Flat.Stmt.leak, exec_addCost, ih first st]
      cases Flat.exec lctx.ctx n first st <;> cases Flat.Stmt.leak lctx n first st <;>
        simp [Flat.Outcome.addCost, ih]
    | ite _ _ _ =>
      simp only [Flat.Stmt.leak]
      split <;> simp [ih]
    | block body => exact ih body st
    | loop body =>
      simp only [Flat.Stmt.leak, exec_addCost, ih body st]
      cases Flat.exec lctx.ctx n body st with
      | branch k _ =>
        cases k <;> cases Flat.Stmt.leak lctx n body st <;> simp [Flat.Outcome.addCost, ih]
      | _ => cases Flat.Stmt.leak lctx n body st <;> simp [Flat.Outcome.addCost]
    | _ => rfl

/-- Additive cost charges on both sides of `SameLeak` can be dropped. -/
public theorem SameLeak.uncharge {d₁ d₂ : Nat} {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64}
    (h :
      SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + d₁ }
        { fst₂ with cost := fst₂.cost + d₂ }) :
    SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := h
  refine ⟨f₁, f₂, ?_, ?_⟩
  · simpa only [leak_addCost] using htr.eq
  · simpa only [leak_addCost] using htr.defined

/-- One `Flat.exec` and two defined `Stmt.leak` calls preserve their values at their common
maximum fuel. -/
private theorem exec_leak_pair {f₁ f₂ f₃ : Nat} {lctx : Flat.LeakCtx 64} {s₁ s₂ : Flat.Stmt}
    {st mid : Flat.State 64} (hne : Flat.exec lctx.ctx f₁ s₁ st ≠ .outOfFuel)
    (hdef : (Flat.Stmt.leak lctx f₂ s₁ st).isSome ∧ (Flat.Stmt.leak lctx f₃ s₂ mid).isSome) :
    let m := max f₁ (max f₂ f₃)
    Flat.exec lctx.ctx m s₁ st = Flat.exec lctx.ctx f₁ s₁ st ∧
      Flat.Stmt.leak lctx m s₁ st = Flat.Stmt.leak lctx f₂ s₁ st ∧
      Flat.Stmt.leak lctx m s₂ mid = Flat.Stmt.leak lctx f₃ s₂ mid :=
  ⟨Flat.exec_fuel_le (Nat.le_max_left _ _) hne,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hdef.1,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hdef.2⟩

/-- `SameLeak` composes sequentially when the first statement terminates normally on both runs. -/
public theorem SameLeak.seq_normal {lctx₁ lctx₂ : Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} (ha : StepSameLeak lctx₁ lctx₂ first fst₁ fst₂ mid₁ mid₂)
    (hb : SameLeak lctx₁ lctx₂ second mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨f₁, er₁⟩ := ha.reach₁
  obtain ⟨f₂, er₂⟩ := ha.reach₂
  obtain ⟨fa₁, fa₂, hta⟩ := ha.sameLeak
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  have hdefa₂ : (Flat.Stmt.leak lctx₂ fa₂ first fst₂).isSome := by
    rw [← hta.eq]
    exact hta.defined
  have hdefb₂ : (Flat.Stmt.leak lctx₂ fb₂ second mid₂).isSome := by
    rw [← htb.eq]
    exact htb.defined
  obtain ⟨e₁, l₁, l₁'⟩ := exec_leak_pair (ne_outOfFuel_of_eq er₁ nofun) ⟨hta.defined, htb.defined⟩
  obtain ⟨e₂, l₂, l₂'⟩ := exec_leak_pair (ne_outOfFuel_of_eq er₂ nofun) ⟨hdefa₂, hdefb₂⟩
  obtain ⟨ta, hta₁⟩ := Option.isSome_iff_exists.1 hta.defined
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.defined
  have hta₂ : Flat.Stmt.leak lctx₂ fa₂ first fst₂ = some ta := by rw [← hta.eq, hta₁]
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ second mid₂ = some tb := by rw [← htb.eq, htb₁]
  refine ⟨max f₁ (max fa₁ fb₁) + 1, max f₂ (max fa₂ fb₂) + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, e₁, er₁, e₂, er₂, l₁, l₂, l₁', l₂', hta₁, hta₂, htb₁, htb₂]
  · simp [Flat.Stmt.leak, e₁, er₁, l₁, l₁', hta₁, htb₁]

/-- `SameLeak` composes sequentially by splitting two reaching derivations of `.seq first second`. -/
public theorem SameLeak.seq_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ final₁ final₂ : Flat.State 64}
    (ha : StepSameLeak lctx₁ lctx₂ first fst₁ fst₂ mid₁ mid₂)
    (hr : PairReaches lctx₁.ctx lctx₂.ctx (.seq first second) fst₁ fst₂ final₁ final₂)
    (hb :
      PairReaches lctx₁.ctx lctx₂.ctx second mid₁ mid₂ final₁ final₂ →
        SameLeak lctx₁ lctx₂ second mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv hr.run₁
  obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv hr.run₂
  rw [reaches_det rfl rm₁ ha.reach₁] at rb₁
  rw [reaches_det rfl rm₂ ha.reach₂] at rb₂
  exact SameLeak.seq_normal ha (hb ⟨rb₁, rb₂⟩)

/-- Whether a Flat outcome exits a sequence early via a branch or return. -/
@[expose]
public def IsSeqStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ d s', o = .branch d s') ∨ (∃ vs s', o = .ret vs s')

/-- Whether a Flat outcome exits a loop iteration via normal fallthrough, an outward branch, or a
return. -/
@[expose]
public def IsLoopStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ s', o = .normal s') ∨ (∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')

/-- Evidence that one run stops a sequence early at fuel `f`. This is proof-only evidence. -/
public structure SeqStopAt (ctx : Flat.Ctx 64) (stmt : Flat.Stmt) (fst : Flat.State 64) (f : Nat) :
    Prop where
  /-- the execution outcome exits the sequence early -/
  isStop : IsSeqStop (Flat.exec ctx f stmt fst)

/-- Evidence that both runs stop early when executing a statement. This is proof-only evidence. -/
public structure PairSeqStop (ctx₁ ctx₂ : Flat.Ctx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- the first run stops early at some fuel -/
  stop₁ : ∃ f, SeqStopAt ctx₁ stmt fst₁ f
  /-- the second run stops early at some fuel -/
  stop₂ : ∃ f, SeqStopAt ctx₂ stmt fst₂ f

/-- Evidence that both runs continue a loop via `branch 0` into `mid₁` and `mid₂`. This is
proof-only evidence. -/
public structure PairLoopCont (ctx₁ ctx₂ : Flat.Ctx 64) (body : Flat.Stmt)
    (fst₁ fst₂ mid₁ mid₂ : Flat.State 64) : Prop where
  /-- the first run takes `branch 0` to `mid₁` -/
  cont₁ : ∃ f, Flat.exec ctx₁ f body fst₁ = .branch 0 mid₁
  /-- the second run takes `branch 0` to `mid₂` -/
  cont₂ : ∃ f, Flat.exec ctx₂ f body fst₂ = .branch 0 mid₂

/-- Evidence that one run exits a loop body at fuel `f`. This is proof-only evidence. -/
public structure LoopStopAt (ctx : Flat.Ctx 64) (body : Flat.Stmt) (fst : Flat.State 64) (f : Nat) :
    Prop where
  /-- the execution outcome exits the loop -/
  isStop : IsLoopStop (Flat.exec ctx f body fst)

/-- Evidence that both runs exit a loop body via a loop-stopping outcome. This is proof-only
evidence. -/
public structure PairLoopStop (ctx₁ ctx₂ : Flat.Ctx 64) (body : Flat.Stmt)
    (fst₁ fst₂ : Flat.State 64) : Prop where
  /-- the first run exits the loop at some fuel -/
  stop₁ : ∃ f, LoopStopAt ctx₁ body fst₁ f
  /-- the second run exits the loop at some fuel -/
  stop₂ : ∃ f, LoopStopAt ctx₂ body fst₂ f

/-- `SameLeak` holds on a sequence whose first statement stops early on both runs. -/
public theorem SameLeak.seq_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (hstop : PairSeqStop lctx₁.ctx lctx₂.ctx first fst₁ fst₂)
    (ha : SameLeak lctx₁ lctx₂ first fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨f₁, s₁⟩ := hstop.stop₁
  obtain ⟨f₂, s₂⟩ := hstop.stop₂
  obtain ⟨fa₁, fa₂, hta⟩ := ha
  obtain ⟨ta, hta₁⟩ := Option.isSome_iff_exists.1 hta.defined
  have hta₂ : Flat.Stmt.leak lctx₂ fa₂ first fst₂ = some ta := by rw [← hta.eq, hta₁]
  have step₁ : Flat.Stmt.leak lctx₁ (max f₁ fa₁ + 1) (.seq first second) fst₁ = some ta := by
    rcases s₁.isStop with ⟨_, _, e₁⟩ | ⟨_, _, e₁⟩ <;>
      simp [Flat.Stmt.leak,
        Flat.exec_fuel_le (Nat.le_max_left f₁ fa₁) (ne_outOfFuel_of_eq e₁ nofun), e₁,
        Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ fa₁) hta.defined, hta₁]
  have step₂ : Flat.Stmt.leak lctx₂ (max f₂ fa₂ + 1) (.seq first second) fst₂ = some ta := by
    rcases s₂.isStop with ⟨_, _, e₂⟩ | ⟨_, _, e₂⟩ <;>
      simp [Flat.Stmt.leak,
        Flat.exec_fuel_le (Nat.le_max_left f₂ fa₂) (ne_outOfFuel_of_eq e₂ nofun), e₂,
        Flat.Stmt.leak_fuel_le (Nat.le_max_right f₂ fa₂) (Option.isSome_iff_exists.2 ⟨ta, hta₂⟩),
        hta₂]
  exact ⟨max f₁ fa₁ + 1, max f₂ fa₂ + 1, by rw [step₁, step₂], by simp [step₁]⟩

/-- Prepending a single `.tick 1` statement preserves `SameLeak`. -/
public theorem SameLeak.tick_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64}
    (h :
      SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + 1 }
        { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ (.seq (.tick 1) stmt) fst₁ fst₂ :=
  SameLeak.seq_normal ⟨Reaches.tick _ 1, Reaches.tick _ 1, ⟨1, 1, rfl, rfl⟩⟩ h

/-- Splitting a leading `.tick 1` from two reaching derivations reduces `SameLeak` to the tail. -/
public theorem SameLeak.tick_tail {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ final₁ final₂ : Flat.State 64}
    (hr : PairReaches lctx₁.ctx lctx₂.ctx (.seq (.tick 1) stmt) fst₁ fst₂ final₁ final₂)
    (hs :
      PairReaches lctx₁.ctx lctx₂.ctx stmt { fst₁ with cost := fst₁.cost + 1 }
          { fst₂ with cost := fst₂.cost + 1 } final₁ final₂ →
        SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + 1 }
          { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ (.seq (.tick 1) stmt) fst₁ fst₂ :=
  SameLeak.seq_tail ⟨Reaches.tick _ 1, Reaches.tick _ 1, ⟨1, 1, rfl, rfl⟩⟩ hr hs

/-- Prepending a `.mov` statement preserves `SameLeak`. -/
public theorem SameLeak.mov_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {dst : Nat} {src : Flat.Operand}
    {rest : Flat.Stmt} {fst₁ fst₂ : Flat.State 64}
    (h :
      SameLeak lctx₁ lctx₂ rest { fst₁ with frame := fst₁.frame.set dst (src.eval fst₁.frame) }
        { fst₂ with frame := fst₂.frame.set dst (src.eval fst₂.frame) }) :
    SameLeak lctx₁ lctx₂ (.seq (.mov dst src) rest) fst₁ fst₂ :=
  SameLeak.seq_normal ⟨Reaches.mov _ _ _, Reaches.mov _ _ _, ⟨1, 1, rfl, rfl⟩⟩ h

/-- Parameters of a single Flat binary instruction. This is data. -/
public structure BinStep where
  /-- destination frame slot -/
  dst : Nat
  /-- binary operation -/
  op : Flat.BinOp
  /-- left operand -/
  lhs : Flat.Operand
  /-- right operand -/
  rhs : Flat.Operand

/-- Prepending a fixed-latency `.bin` statement preserves `SameLeak`. -/
public theorem SameLeak.bin_nvl_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {b : BinStep} {rest : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (hnvl : b.op.isVarLatency = false)
    (h :
      SameLeak lctx₁ lctx₂ rest
        { fst₁ with
          frame :=
            fst₁.frame.set b.dst (b.op.eval (b.lhs.eval fst₁.frame) (b.rhs.eval fst₁.frame)) }
        { fst₂ with
          frame :=
            fst₂.frame.set b.dst (b.op.eval (b.lhs.eval fst₂.frame) (b.rhs.eval fst₂.frame)) }) :
    SameLeak lctx₁ lctx₂ (.seq (.bin b.dst b.op b.lhs b.rhs) rest) fst₁ fst₂ :=
  SameLeak.seq_normal
    ⟨Reaches.bin fst₁ b.dst b.op b.lhs b.rhs, Reaches.bin fst₂ b.dst b.op b.lhs b.rhs,
      ⟨1, 1, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl], by
        simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl]⟩⟩
    h

/-- `SameLeak` holds on `.ite` when both runs take the true branch. -/
public theorem SameLeak.ite_true {lctx₁ lctx₂ : Flat.LeakCtx 64} {cond : Flat.Operand}
    {thenBr elseBr : Flat.Stmt} {fst₁ fst₂ : Flat.State 64}
    (hz : cond.eval fst₁.frame ≠ 0 ∧ cond.eval fst₂.frame ≠ 0)
    (ht : SameLeak lctx₁ lctx₂ thenBr fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := ht
  refine ⟨f₁ + 1, f₂ + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz.1,
      show cond.eval fst₂.frame ≠ 0#64 from hz.2, htr.eq]
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz.1, htr.defined]

/-- `SameLeak` holds on `.ite` when both runs take the false branch. -/
public theorem SameLeak.ite_false {lctx₁ lctx₂ : Flat.LeakCtx 64} {cond : Flat.Operand}
    {thenBr elseBr : Flat.Stmt} {fst₁ fst₂ : Flat.State 64}
    (hz : cond.eval fst₁.frame = 0 ∧ cond.eval fst₂.frame = 0)
    (he : SameLeak lctx₁ lctx₂ elseBr fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := he
  refine ⟨f₁ + 1, f₂ + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz.1,
      show cond.eval fst₂.frame = 0#64 from hz.2, htr.eq]
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz.1, htr.defined]

/-- Wrapping a statement inside `.block` preserves `SameLeak`. -/
public theorem SameLeak.block {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (h : SameLeak lctx₁ lctx₂ body fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.block body) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := h
  exact ⟨f₁ + 1, f₂ + 1, htr.eq, htr.defined⟩

/-- A `.loop` preserves `SameLeak` across one continuing iteration that takes `branch 0`. -/
public theorem SameLeak.loop_step {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64}
    (hc : PairLoopCont lctx₁.ctx lctx₂.ctx body fst₁ fst₂ mid₁ mid₂)
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂)
    (hrest : SameLeak lctx₁ lctx₂ (.loop body) mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨f₁, e₁⟩ := hc.cont₁
  obtain ⟨f₂, e₂⟩ := hc.cont₂
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  obtain ⟨fr₁, fr₂, htr⟩ := hrest
  have hdefb₂ : (Flat.Stmt.leak lctx₂ fb₂ body fst₂).isSome := by
    rw [← htb.eq]
    exact htb.defined
  have hdefr₂ : (Flat.Stmt.leak lctx₂ fr₂ (.loop body) mid₂).isSome := by
    rw [← htr.eq]
    exact htr.defined
  obtain ⟨pe₁, pl₁, pl₁'⟩ := exec_leak_pair (ne_outOfFuel_of_eq e₁ nofun) ⟨htb.defined, htr.defined⟩
  obtain ⟨pe₂, pl₂, pl₂'⟩ := exec_leak_pair (ne_outOfFuel_of_eq e₂ nofun) ⟨hdefb₂, hdefr₂⟩
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.defined
  obtain ⟨tr, htr₁⟩ := Option.isSome_iff_exists.1 htr.defined
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ body fst₂ = some tb := by rw [← htb.eq, htb₁]
  have htr₂ : Flat.Stmt.leak lctx₂ fr₂ (.loop body) mid₂ = some tr := by rw [← htr.eq, htr₁]
  refine ⟨max f₁ (max fb₁ fr₁) + 1, max f₂ (max fb₂ fr₂) + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, pe₁, e₁, pe₂, e₂, pl₁, pl₂, pl₁', pl₂', htb₁, htb₂, htr₁, htr₂]
  · simp [Flat.Stmt.leak, pe₁, e₁, pl₁, pl₁', htb₁, htr₁]

/-- A `.loop` preserves `SameLeak` when both iterations end with a loop-stopping outcome. -/
public theorem SameLeak.loop_stop {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (hstop : PairLoopStop lctx₁.ctx lctx₂.ctx body fst₁ fst₂)
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨f₁, s₁⟩ := hstop.stop₁
  obtain ⟨f₂, s₂⟩ := hstop.stop₂
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.defined
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ body fst₂ = some tb := by rw [← htb.eq, htb₁]
  have step₁ : Flat.Stmt.leak lctx₁ (max f₁ fb₁ + 1) (.loop body) fst₁ = some tb := by
    rcases s₁.isStop with ⟨_, e₁⟩ | ⟨_, _, e₁⟩ | ⟨_, _, e₁⟩ <;>
      simp [Flat.Stmt.leak,
        Flat.exec_fuel_le (Nat.le_max_left f₁ fb₁) (ne_outOfFuel_of_eq e₁ nofun), e₁,
        Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ fb₁) htb.defined, htb₁]
  have step₂ : Flat.Stmt.leak lctx₂ (max f₂ fb₂ + 1) (.loop body) fst₂ = some tb := by
    rcases s₂.isStop with ⟨_, e₂⟩ | ⟨_, _, e₂⟩ | ⟨_, _, e₂⟩ <;>
      simp [Flat.Stmt.leak,
        Flat.exec_fuel_le (Nat.le_max_left f₂ fb₂) (ne_outOfFuel_of_eq e₂ nofun), e₂,
        Flat.Stmt.leak_fuel_le (Nat.le_max_right f₂ fb₂) (Option.isSome_iff_exists.2 ⟨tb, htb₂⟩),
        htb₂]
  exact ⟨max f₁ fb₁ + 1, max f₂ fb₂ + 1, by rw [step₁, step₂], by simp [step₁]⟩

/-! ## Semantic `SafeFlat` and straight-line checker `flatSafe`/`flatPost` -/

/-- A predicate identifying the frame slots whose values are known to be public. -/
public abbrev SlotSet :=
  Nat → Prop

/-- The slot set obtained by setting the membership of slot `k` in `p` to `P`. -/
@[simp, expose]
public def SlotSet.set (p : SlotSet) (k : Nat) (P : Prop) : SlotSet := fun i =>
  if i = k then P else p i

/-- The slot set obtained by adding slot `k` to `p`. -/
@[simp, expose]
public def SlotSet.add (p : SlotSet) (k : Nat) : SlotSet := fun i => i = k ∨ p i

/-- The slot set obtained by removing every slot listed in `xs` from `p`. -/
@[simp, expose]
public def SlotSet.clear (p : SlotSet) (xs : List Nat) : SlotSet := fun i => p i ∧ i ∉ xs

/-- Union of two public slot sets. -/
@[simp, expose]
public def SlotSet.or (p q : SlotSet) : SlotSet := fun i => p i ∨ q i

/-- Singleton public slot set `{s}`. -/
@[simp, expose]
public def SlotSet.ofSlot (s : Nat) : SlotSet := fun i => i = s

/-- Public base slot of a memory destination, or empty for non-memory destinations. -/
@[simp, expose]
public def SlotSet.ofDest : Dest → SlotSet
  | .mem a _ => (· = a)
  | _ => fun _ => False

/-- Public slot referenced by an operand, or empty for an immediate. -/
@[simp, expose]
public def SlotSet.ofOp : Flat.Operand → SlotSet
  | .slot s => (· = s)
  | _ => fun _ => False

/-- Public base slot of a memory location, or empty for non-memory locations. -/
@[simp, expose]
public def SlotSet.ofLoc : Loc → SlotSet
  | .mem a _ => (· = a)
  | _ => fun _ => False

/-- Every slot in `p` has index strictly below `n`. -/
@[expose]
public def SlotSet.Bounded (n : Nat) (p : SlotSet) : Prop :=
  ∀ k, p k → k < n

/-- Every slot in `q` is also in `p`, providing the monotonicity order for weakening. -/
@[expose]
public def SlotSet.Le (p q : SlotSet) : Prop :=
  ∀ k, q k → p k

/-- An operand reads only immediates or slots in `pub`. -/
@[simp, expose]
public def Operand.readsIn (pub : SlotSet) : Flat.Operand → Prop
  | .imm _ => True
  | .slot k => pub k

/-- Two Flat states agree on `dataAddr` and on every slot in `pub`. -/
@[expose]
public def FrameAgree (pub : SlotSet) (fst₁ fst₂ : Flat.State 64) : Prop :=
  fst₁.frame.dataAddr = fst₂.frame.dataAddr ∧ ∀ k, pub k → fst₁.frame.slots k = fst₂.frame.slots k

/-- Two non-stuck Flat outcomes match in shape, satisfy the postcondition or branch `FrameAgree`
invariant, and preserve both worlds. -/
@[expose]
public def OutcomeAgree (post : SlotSet) (brs : Nat → SlotSet) (w₁ w₂ : World) :
    Flat.Outcome 64 → Flat.Outcome 64 → Prop
  | .normal s₁, .normal s₂ => FrameAgree post s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .branch d₁ s₁, .branch d₂ s₂ =>
    d₁ = d₂ ∧ FrameAgree (brs d₁) s₁ s₂ ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .ret _ s₁, .ret _ s₂ => s₁.world = w₁ ∧ s₂.world = w₂
  | _, _ => False

/-- Empty branch invariant family for statements without outward branches. -/
@[simp, expose]
public def noBr : Nat → SlotSet := fun _ _ => False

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
        Flat.exec lctx₁.ctx f₁ stmt fst₁ = out₁ →
        out₁ ≠ .outOfFuel →
        out₁ ≠ .stuck →
        Flat.exec lctx₂.ctx f₂ stmt fst₂ = out₂ →
        out₂ ≠ .outOfFuel →
        out₂ ≠ .stuck →
        SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ ∧ OutcomeAgree post brs fst₁.world fst₂.world out₁ out₂

/-- `SafeFlatBr` specialized to statements without outward branches. -/
public abbrev SafeFlat (pub : SlotSet) (stmt : Flat.Stmt) (post : SlotSet) : Prop :=
  SafeFlatBr pub noBr stmt post

/-- A pair of Flat executions of a statement with their leakage contexts and start and end
states. This is data. -/
public structure FlatPairRun where
  /-- leakage context of the first run -/
  lctx₁ : Flat.LeakCtx 64
  /-- leakage context of the second run -/
  lctx₂ : Flat.LeakCtx 64
  /-- initial Flat state of the first run -/
  fst₁ : Flat.State 64
  /-- initial Flat state of the second run -/
  fst₂ : Flat.State 64
  /-- resulting Flat state of the first run -/
  fst₁' : Flat.State 64
  /-- resulting Flat state of the second run -/
  fst₂' : Flat.State 64

/-- Evidence that a `FlatPairRun` starts in `FrameAgree pub` states and reaches its end states via
`stmt`. This is proof-only evidence. -/
public structure FlatPairRun.SafeReaches (r : FlatPairRun) (pub : SlotSet) (stmt : Flat.Stmt) :
    Prop where
  /-- both start states agree on `pub` -/
  agree : FrameAgree pub r.fst₁ r.fst₂
  /-- the first run reaches `r.fst₁'` -/
  reach₁ : Reaches r.lctx₁.ctx stmt r.fst₁ r.fst₁'
  /-- the second run reaches `r.fst₂'` -/
  reach₂ : Reaches r.lctx₂.ctx stmt r.fst₂ r.fst₂'

/-- An operand reading in `p` evaluates identically in `FrameAgree p` states. -/
private theorem Operand.eval_eq_of_readsIn {p : SlotSet} {fst₁ fst₂ : Flat.State 64}
    {op : Flat.Operand} (h : Operand.readsIn p op) (hag : FrameAgree p fst₁ fst₂) :
    op.eval fst₁.frame = op.eval fst₂.frame := by
  cases op with
  | imm _ => rfl
  | slot k => exact hag.2 k h

/-- Reading in `p` implies reading in `p.add k`. -/
public theorem Operand.readsIn_add {p : SlotSet} {op : Flat.Operand} (k : Nat)
    (h : Operand.readsIn p op) : Operand.readsIn (p.add k) op := by cases op <;> simp_all

/-- `FrameAgree` is monotone along `SlotSet.Le`. -/
public theorem FrameAgree.mono {p q : SlotSet} {fst₁ fst₂ : Flat.State 64}
    (hag : FrameAgree p fst₁ fst₂) (hle : p.Le q) : FrameAgree q fst₁ fst₂ :=
  ⟨hag.1, fun k hk => hag.2 k (hle k hk)⟩

/-- Two `FrameAgree` witnesses on the same pair of states combine on the union `p.or q`. -/
public theorem FrameAgree.or {p q : SlotSet} {fst₁ fst₂ : Flat.State 64}
    (hp : FrameAgree p fst₁ fst₂) (hq : FrameAgree q fst₁ fst₂) : FrameAgree (p.or q) fst₁ fst₂ :=
  ⟨hp.1, fun k hk => hk.elim (hp.2 k) (hq.2 k)⟩

/-- Equal `dataAddr` and equal slot `s` establish `FrameAgree (.ofSlot s)`. -/
public theorem FrameAgree.ofSlot {fst₁ fst₂ : Flat.State 64} {s : Nat}
    (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hs : fst₁.frame.slots s = fst₂.frame.slots s) : FrameAgree (.ofSlot s) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by rwa [hk]⟩

/-- Equal `dataAddr` and equal operand evaluation establish `FrameAgree (.ofOp op)`. -/
public theorem FrameAgree.ofOp {fst₁ fst₂ : Flat.State 64} {op : Flat.Operand}
    (hda : fst₁.frame.dataAddr = fst₂.frame.dataAddr)
    (hop : op.eval fst₁.frame = op.eval fst₂.frame) : FrameAgree (.ofOp op) fst₁ fst₂ :=
  ⟨hda, fun _ hk => by
    cases op <;> simp at hk
    rwa [hk]⟩

/-- Setting slot `k` to `v₁` and `v₂` in `FrameAgree p` states yields `FrameAgree (p.set k (v₁ = v₂))`. -/
private theorem FrameAgree.set_eq {p : SlotSet} {fst₁ fst₂ : Flat.State 64} {k : Nat}
    {v₁ v₂ : Word 64} (hag : FrameAgree p fst₁ fst₂) :
    FrameAgree (p.set k (v₁ = v₂)) { fst₁ with frame := fst₁.frame.set k v₁ }
      { fst₂ with frame := fst₂.frame.set k v₂ } := by
  refine ⟨hag.1, fun i hi => ?_⟩
  by_cases h : i = k <;> simp [Flat.Frame.set, h] at hi ⊢
  · exact hi
  · exact hag.2 i hi

/-- Updating a fresh slot `k ≥ n` preserves every slot in a `Bounded n` set. -/
public theorem SlotSet.le_set_of_ge {p : SlotSet} {n k : Nat} {P : Prop} (hb : p.Bounded n)
    (hge : n ≤ k) : (p.set k P).Le p := fun i hi => by
  have := hb i hi
  simp [show i ≠ k by omega, hi]

/-- `p.add k` always contains `p`. -/
public theorem SlotSet.le_add {p : SlotSet} (k : Nat) : (p.add k).Le p := fun _ => Or.inr

/-- Monotonicity of `SlotSet.Bounded` in the upper bound. -/
public theorem SlotSet.bounded_mono {p : SlotSet} {m n : Nat} (hb : p.Bounded m) (hle : m ≤ n) :
    p.Bounded n := fun k hk => Nat.lt_of_lt_of_le (hb k hk) hle

/-- Adding a slot `k ≥ n` to a `Bounded n` set stays bounded by `k + 1`. -/
public theorem SlotSet.bounded_add {p : SlotSet} {n k : Nat} (hb : p.Bounded n) (hle : n ≤ k) :
    (p.add k).Bounded (k + 1) := fun i hi =>
  hi.elim (by omega) fun h => Nat.lt_of_lt_of_le (hb i h) (by omega)

/-- On 64-bit targets, no Core type is wide. -/
public theorem not_isWide_w64 (ty : Ty) : Lower.Ty.isWide .w64 ty = false := by
  cases ty <;> simp [Lower.Ty.isWide]
  rename_i s
  cases s <;> decide

/-- Syntactic postcondition slot set for straight-line Flat statements. -/
@[simp, expose]
public def flatPost (pub : SlotSet) : Flat.Stmt → SlotSet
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
@[simp, expose]
public def flatSafe (pub : SlotSet) (brs : Nat → SlotSet) : Flat.Stmt → Prop
  | .skip | .tick _ | .ret _ | .frameAddr .. | .mov .. => True
  | .br d => pub.Le (brs d)
  | .bin _ op lhs rhs => op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs
  | .load _ _ base _ | .store _ base _ _ => Operand.readsIn pub base
  | .seq a b => flatSafe pub brs a ∧ flatSafe (flatPost pub a) brs b
  | .ite cond t e => Operand.readsIn pub cond ∧ flatSafe pub brs t ∧ flatSafe pub brs e
  | .block _ | .loop _ | .call .. | .syscall .. => False

/-- Applying `SafeFlatBr` to a reaching `FlatPairRun` yields `SameLeak` and post-state
`FrameAgree`. -/
public theorem SafeFlatBr.reaches {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    {r : FlatPairRun} (hs : SafeFlatBr pub brs stmt post) (hr : r.SafeReaches pub stmt) :
    SameLeak r.lctx₁ r.lctx₂ stmt r.fst₁ r.fst₂ ∧ FrameAgree post r.fst₁' r.fst₂' := by
  obtain ⟨sl, oa⟩ :=
    hs.sound hr.agree hr.reach₁.choose_spec (by simp) (by simp) hr.reach₂.choose_spec (by simp)
      (by simp)
  exact ⟨sl, oa.1⟩

/-- Any `SafeFlat` statement leaves the external world unchanged when it reaches a normal state. -/
public theorem SafeFlat.reaches_world {pub post : SlotSet} {stmt : Flat.Stmt} {ctx : Flat.Ctx 64}
    {st st' : Flat.State 64} (hs : SafeFlat pub stmt post) (r : Reaches ctx stmt st st') :
    st'.world = st.world := by
  let lc : Flat.LeakCtx 64 := ⟨ctx, fun _ => none, fun _sym _w _ws _m => none⟩
  have h :=
    hs.sound (lctx₁ := lc) (lctx₂ := lc) ⟨rfl, fun _ _ => rfl⟩ r.choose_spec (by simp) (by simp)
      r.choose_spec (by simp) (by simp)
  exact h.2.2.1

/-- Splitting a `SafeFlat` prefix off a sequence provides `FrameAgree post` on the intermediate
states for the tail. -/
public theorem SameLeak.seq_safe {pub post : SlotSet} {first second : Flat.Stmt} {r : FlatPairRun}
    (ha : SafeFlat pub first post) (hr : r.SafeReaches pub (.seq first second))
    (hb :
      ∀ m₁ m₂,
        PairReaches r.lctx₁.ctx r.lctx₂.ctx first r.fst₁ r.fst₂ m₁ m₂ →
          FrameAgree post m₁ m₂ →
          PairReaches r.lctx₁.ctx r.lctx₂.ctx second m₁ m₂ r.fst₁' r.fst₂' →
          SameLeak r.lctx₁ r.lctx₂ second m₁ m₂) :
    SameLeak r.lctx₁ r.lctx₂ (.seq first second) r.fst₁ r.fst₂ := by
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv hr.reach₁
  obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv hr.reach₂
  obtain ⟨sl, hag'⟩ :=
    ha.reaches (r := ⟨r.lctx₁, r.lctx₂, r.fst₁, r.fst₂, m₁, m₂⟩) ⟨hr.agree, rm₁, rm₂⟩
  exact SameLeak.seq_normal ⟨rm₁, rm₂, sl⟩ (hb m₁ m₂ ⟨rm₁, rm₂⟩ hag' ⟨rb₁, rb₂⟩)

/-- `SafeFlatBr` is monotone under strengthening the precondition and weakening the postcondition
and branch invariants. -/
public theorem SafeFlatBr.weaken {pub pub' post post' : SlotSet} {brs brs' : Nat → SlotSet}
    {stmt : Flat.Stmt} (hs : SafeFlatBr pub' brs' stmt post')
    (h : pub.Le pub' ∧ (∀ d, (brs' d).Le (brs d)) ∧ post'.Le post) :
    SafeFlatBr pub brs stmt post := by
  refine ⟨fun hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨sl, oa⟩ := hs.sound (hag.mono h.1) e₁ hne₁ hns₁ e₂ hne₂ hns₂
  refine ⟨sl, ?_⟩
  cases ‹Flat.Outcome 64› <;> cases ‹Flat.Outcome 64› <;>
    first
    | exact False.elim oa
    | exact ⟨oa.1.mono h.2.2, oa.2⟩
    | exact ⟨oa.1, oa.2.1.mono (h.2.1 _), oa.2.2⟩
    | exact oa

/-- `SafeFlatBr` is monotone in its postcondition. -/
public theorem SafeFlatBr.weaken_post {pub post post' : SlotSet} {brs : Nat → SlotSet}
    {stmt : Flat.Stmt} (hle : post'.Le post) (h : SafeFlatBr pub brs stmt post') :
    SafeFlatBr pub brs stmt post :=
  h.weaken ⟨fun _ h => h, fun _ _ h => h, hle⟩

/-- Dropping a fresh slot update above `pub`'s bound preserves `SafeFlat`. -/
public theorem SafeFlatBr.drop_noBr {pub : SlotSet} {stmt : Flat.Stmt} {n k : Nat} {P : Prop}
    (hs : SafeFlat pub stmt (pub.set k P)) (hb : pub.Bounded n ∧ n ≤ k) : SafeFlat pub stmt pub :=
  hs.weaken_post (SlotSet.le_set_of_ge hb.1 hb.2)

/-- Dropping an added slot `k` from the postcondition preserves `SafeFlatBr`. -/
public theorem SafeFlatBr.drop_add {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    {k : Nat} (hs : SafeFlatBr pub brs stmt (post.add k)) : SafeFlatBr pub brs stmt post :=
  hs.weaken_post (SlotSet.le_add k)

/-- Equal initial worlds preserve `OutcomeAgree`. -/
private theorem OutcomeAgree.of_worlds {post : SlotSet} {brs : Nat → SlotSet}
    {w₁ w₁' w₂ w₂' : World} {o₁ o₂ : Flat.Outcome 64} (hw : w₁' = w₁ ∧ w₂' = w₂)
    (h : OutcomeAgree post brs w₁' w₂' o₁ o₂) : OutcomeAgree post brs w₁ w₂ o₁ o₂ := by
  rw [hw.1, hw.2] at h
  exact h

/-- Sequential composition for `SafeFlatBr`. -/
public theorem SafeFlatBr.seq {pub mid post : SlotSet} {brs : Nat → SlotSet}
    {first second : Flat.Stmt} (ha : SafeFlatBr pub brs first mid)
    (hb : SafeFlatBr mid brs second post) : SafeFlatBr pub brs (.seq first second) post := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨f₂, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec] at e₁ e₂
  cases ea₁ : Flat.exec lctx₁.ctx f₁ first fst₁ with
  | outOfFuel => exact absurd (by simpa [ea₁] using e₁.symm) hne₁
  | stuck => exact absurd (by simpa [ea₁] using e₁.symm) hns₁
  | normal _
  | branch _ _
  | ret _ _ =>
    cases ea₂ : Flat.exec lctx₂.ctx f₂ first fst₂ with
    | outOfFuel => exact absurd (by simpa [ea₂] using e₂.symm) hne₂
    | stuck => exact absurd (by simpa [ea₂] using e₂.symm) hns₂
    | normal _
    | branch _ _
    | ret _ _ =>
      rw [ea₁] at e₁
      rw [ea₂] at e₂
      obtain ⟨pa, oa⟩ := ha.sound hag ea₁ (by simp) (by simp) ea₂ (by simp) (by simp)
      first
      | exact False.elim oa
      | ( obtain ⟨pb, ob⟩ := hb.sound oa.1 e₁ hne₁ hns₁ e₂ hne₂ hns₂
          exact ⟨SameLeak.seq_normal ⟨⟨_, ea₁⟩, ⟨_, ea₂⟩, pa⟩ pb, ob.of_worlds oa.2⟩)
      | ( subst e₁ e₂
          exact ⟨SameLeak.seq_stop ⟨⟨_, ⟨.inl ⟨_, _, ea₁⟩⟩⟩, ⟨_, ⟨.inl ⟨_, _, ea₂⟩⟩⟩⟩ pa, oa⟩)
      | ( subst e₁ e₂
          exact ⟨SameLeak.seq_stop ⟨⟨_, ⟨.inr ⟨_, _, ea₁⟩⟩⟩, ⟨_, ⟨.inr ⟨_, _, ea₂⟩⟩⟩⟩ pa, oa⟩)

/-- Conditional branch rule for `SafeFlatBr` on a public condition operand. -/
public theorem SafeFlatBr.ite {pub post : SlotSet} {brs : Nat → SlotSet} {cond : Flat.Operand}
    {thenBr elseBr : Flat.Stmt} (hc : Operand.readsIn pub cond)
    (hbr : SafeFlatBr pub brs thenBr post ∧ SafeFlatBr pub brs elseBr post) :
    SafeFlatBr pub brs (.ite cond thenBr elseBr) post := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨f₂, rfl⟩ := exec_pos (by rwa [e₂])
  have hce := Operand.eval_eq_of_readsIn hc hag
  simp only [Flat.exec] at e₁ e₂
  by_cases hz : cond.eval fst₁.frame = 0
  · have hz₂ : cond.eval fst₂.frame = 0 := by rwa [← hce]
    simp only [hz, ↓reduceIte] at e₁
    simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pe, oe⟩ := hbr.2.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_false ⟨hz, hz₂⟩ pe, oe⟩
  · have hz₂ : cond.eval fst₂.frame ≠ 0 := by rwa [← hce]
    simp only [hz, ↓reduceIte] at e₁
    simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pt, ot⟩ := hbr.1.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_true ⟨hz, hz₂⟩ pt, ot⟩

/-- Block rule for `SafeFlatBr`, catching `branch 0` into `post` and shifting outer branches. -/
private theorem SafeFlatBr.block {pub post : SlotSet} {brs : Nat → SlotSet} {body : Flat.Stmt}
    (hb :
      SafeFlatBr pub
        (fun d =>
          match d with
          | 0 => post
          | d + 1 => brs d)
        body post) :
    SafeFlatBr pub brs (.block body) post := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨f₂, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec] at e₁ e₂
  cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ with
  | outOfFuel => exact absurd (by simpa [eb₁] using e₁.symm) hne₁
  | stuck => exact absurd (by simpa [eb₁] using e₁.symm) hns₁
  | normal _
  | branch _ _
  | ret _ _ =>
    cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ with
    | outOfFuel => exact absurd (by simpa [eb₂] using e₂.symm) hne₂
    | stuck => exact absurd (by simpa [eb₂] using e₂.symm) hns₂
    | normal _
    | branch _ _
    | ret _ _ =>
      rw [eb₁] at e₁
      rw [eb₂] at e₂
      try dsimp only at e₁ e₂
      obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
      first
      | exact False.elim ob
      | ( subst e₁ e₂
          exact ⟨pb.block, ob⟩)
      | ( obtain ⟨rfl, hd, hw⟩ := ob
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
    (hb :
      SafeFlatBr pub
        (fun d =>
          match d with
          | 0 => pub
          | d + 1 => brs d)
        body post) :
    SafeFlatBr pub brs (.loop body) post := by
  refine ⟨fun {lctx₁ lctx₂ f₁ f₂ fst₁ fst₂ out₁ out₂} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  induction f₁ generalizing f₂ fst₁ fst₂ out₁ out₂ with
  | zero => exact absurd (by simpa [Flat.exec] using e₁.symm) hne₁
  | succ f₁ ih =>
    obtain ⟨f₂, rfl⟩ := exec_pos (by rwa [e₂])
    simp only [Flat.exec] at e₁ e₂
    cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ with
    | outOfFuel => exact absurd (by simpa [eb₁] using e₁.symm) hne₁
    | stuck => exact absurd (by simpa [eb₁] using e₁.symm) hns₁
    | normal _
    | branch _ _
    | ret _ _ =>
      cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ with
      | outOfFuel => exact absurd (by simpa [eb₂] using e₂.symm) hne₂
      | stuck => exact absurd (by simpa [eb₂] using e₂.symm) hns₂
      | normal _
      | branch _ _
      | ret _ _ =>
        rw [eb₁] at e₁
        rw [eb₂] at e₂
        obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
        first
        | exact False.elim ob
        | ( subst e₁ e₂
            exact ⟨SameLeak.loop_stop ⟨⟨_, ⟨.inl ⟨_, eb₁⟩⟩⟩, ⟨_, ⟨.inl ⟨_, eb₂⟩⟩⟩⟩ pb, ob⟩)
        | ( subst e₁ e₂
            exact
              ⟨SameLeak.loop_stop ⟨⟨_, ⟨.inr (.inr ⟨_, _, eb₁⟩)⟩⟩, ⟨_, ⟨.inr (.inr ⟨_, _, eb₂⟩)⟩⟩⟩
                  pb,
                ob⟩)
        | ( obtain ⟨rfl, hd, hw⟩ := ob
            rename_i d₁ _ _
            cases d₁ with
            | zero =>
              obtain ⟨pl, ol⟩ := ih hd e₁ hne₁ hns₁ e₂ hne₂ hns₂
              exact ⟨SameLeak.loop_step ⟨⟨_, eb₁⟩, ⟨_, eb₂⟩⟩ pb pl, ol.of_worlds hw⟩
            | succ _ =>
              subst e₁ e₂
              exact
                ⟨SameLeak.loop_stop ⟨⟨_, ⟨.inr (.inl ⟨_, _, eb₁⟩)⟩⟩, ⟨_, ⟨.inr (.inl ⟨_, _, eb₂⟩)⟩⟩⟩
                    pb,
                  rfl, hd, hw.1, hw.2⟩)

/-- Soundness of `flatSafe` on `.bin`. -/
private theorem flatSafe_bin {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat} {op : Flat.BinOp}
    {lhs rhs : Flat.Operand}
    (hop : op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (flatPost pub (.bin dst op lhs rhs)) := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ _ e₂ hne₂ _ => ?_⟩
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  subst e₁ e₂
  have hlk :
    Flat.Stmt.leak lctx₁ 1 (.bin dst op lhs rhs) fst₁ =
      Flat.Stmt.leak lctx₂ 1 (.bin dst op lhs rhs) fst₂ := by
    by_cases hv : op.isVarLatency = true
    · obtain ⟨hl, hr⟩ := hop hv
      simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv, Operand.eval_eq_of_readsIn hl hag,
        Operand.eval_eq_of_readsIn hr hag]
    · simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]
  refine
    ⟨⟨1, 1, hlk, by
        by_cases hv : op.isVarLatency = true <;> simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]⟩,
      hag.set_eq.mono fun k hk => ?_, rfl, rfl⟩
  by_cases h : k = dst <;> simp [h] at hk ⊢
  · rw [Operand.eval_eq_of_readsIn hk.1 hag, Operand.eval_eq_of_readsIn hk.2 hag]
  · exact hk

/-- Soundness of `flatSafe` on `.load` and `.store`. -/
private theorem flatSafe_mem {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hmem :
      (∃ dst w base off, stmt = .load dst w base off) ∨
        (∃ w base off src, stmt = .store w base off src))
    (hs : flatSafe pub brs stmt) : SafeFlatBr pub brs stmt (flatPost pub stmt) := by
  rcases hmem with ⟨dst, w, base, off, rfl⟩ | ⟨w, base, off, src, rfl⟩
  · refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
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
        have hlk :
          Flat.Stmt.leak lctx₁ 1 (.load dst w base off) fst₁ =
            Flat.Stmt.leak lctx₂ 1 (.load dst w base off) fst₂ := by
          simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁, hr₂, Option.map_some]
          rw [Operand.eval_eq_of_readsIn hs hag]
        refine
          ⟨⟨1, 1, hlk, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁]⟩,
            hag.set_eq.mono fun k hk => ?_, rfl, rfl⟩
        by_cases h : k = dst <;> simp [h] at hk ⊢
        exact hk
  · refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
    simp only [Flat.exec, Flat.execSimple] at e₁ e₂
    cases hw₁ :
      storeWord fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off)
        (src.eval fst₁.frame) with
    | none => exact absurd (by simpa [hw₁] using e₁.symm) hns₁
    | some _ =>
      cases hw₂ :
        storeWord fst₂.mem w.bytes (effectiveAddr (base.eval fst₂.frame) off)
          (src.eval fst₂.frame) with
      | none => exact absurd (by simpa [hw₂] using e₂.symm) hns₂
      | some _ =>
        simp only [hw₁] at e₁
        simp only [hw₂] at e₂
        subst e₁ e₂
        have hlk :
          Flat.Stmt.leak lctx₁ 1 (.store w base off src) fst₁ =
            Flat.Stmt.leak lctx₂ 1 (.store w base off src) fst₂ := by
          simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁, hw₂, Option.map_some]
          rw [Operand.eval_eq_of_readsIn hs hag]
        exact ⟨⟨1, 1, hlk, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁]⟩, hag, rfl, rfl⟩

/-- Soundness of the syntactic checker `flatSafe` with respect to `SafeFlatBr`. The proof
proceeds by structural recursion over `stmt`. -/
private theorem flatSafe_sound {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hs : flatSafe pub brs stmt) : SafeFlatBr pub brs stmt (flatPost pub stmt) := by
  cases stmt with
  | seq a b => exact (flatSafe_sound hs.1).seq (flatSafe_sound hs.2)
  | ite c t e =>
    exact
      SafeFlatBr.ite hs.1
        ⟨(flatSafe_sound hs.2.1).weaken_post fun _ h => h.1,
          (flatSafe_sound hs.2.2).weaken_post fun _ h => h.2⟩
  | block _
  | loop _
  | call _s _a _d _c
  | syscall _a _d => exact hs.elim
  | frameAddr dst _ =>
    refine ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
    simp only [Flat.exec, Flat.execSimple] at e₁ e₂
    subst e₁ e₂
    refine ⟨⟨1, 1, rfl, rfl⟩, hag.set_eq.mono fun i hi => ?_, rfl, rfl⟩
    by_cases h : i = dst <;> simp [h] at hi ⊢
    · rw [hag.1]
    · exact hi
  | skip
  | tick _
  | ret _
  | br _
  | mov dst src =>
    refine ⟨fun hag e₁ hne₁ _ e₂ hne₂ _ => ?_⟩
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
    obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
    simp only [Flat.exec, Flat.execSimple] at e₁ e₂
    subst e₁ e₂
    refine ⟨⟨1, 1, rfl, rfl⟩, ?_⟩
    first
    | exact ⟨hag, rfl, rfl⟩
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, hag.mono hs, rfl, rfl⟩
    |
      exact
        ⟨hag.set_eq.mono fun k hk => by
            by_cases h : k = dst <;> simp [h] at hk ⊢
            · exact Operand.eval_eq_of_readsIn hk hag
            · exact hk,
          rfl, rfl⟩
  | bin _d _op _l _r => exact flatSafe_bin hs
  | load _d _w _b _o => exact flatSafe_mem (.inl ⟨_, _, _, _, rfl⟩) hs
  | store _w _b _o _s => exact flatSafe_mem (.inr ⟨_, _, _, _, rfl⟩) hs

/-- `flatSafe` together with a postcondition implication implies `SafeFlatBr`. -/
public theorem SafeFlatBr.of_flat {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hs : flatSafe pub brs stmt) (hle : (flatPost pub stmt).Le post) :
    SafeFlatBr pub brs stmt post :=
  (flatSafe_sound hs).weaken_post hle

/-- `SafeFlatBr` rule for `.skip`. -/
public theorem SafeFlatBr.skip {pub : SlotSet} {brs : Nat → SlotSet} :
    SafeFlatBr pub brs .skip pub :=
  flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.tick`. -/
public theorem SafeFlatBr.tick {pub : SlotSet} {brs : Nat → SlotSet} {n : Nat} :
    SafeFlatBr pub brs (.tick n) pub :=
  flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.ret`. -/
public theorem SafeFlatBr.ret {pub post : SlotSet} {brs : Nat → SlotSet} {ops : List Flat.Operand} :
    SafeFlatBr pub brs (.ret ops) post :=
  SafeFlatBr.of_flat trivial fun _ _ => trivial

/-- `SafeFlatBr` rule for `.br`. -/
public theorem SafeFlatBr.br {pub post : SlotSet} {brs : Nat → SlotSet} {d : Nat}
    (h : pub.Le (brs d)) : SafeFlatBr pub brs (.br d) post :=
  SafeFlatBr.of_flat h fun _ _ => trivial

/-- `SafeFlatBr` rule for `.frameAddr`, adding `dst` to `pub`. -/
public theorem SafeFlatBr.frameAddr {pub : SlotSet} {brs : Nat → SlotSet} {dst off : Nat} :
    SafeFlatBr pub brs (.frameAddr dst off) (pub.add dst) :=
  flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.mov`. -/
public theorem SafeFlatBr.mov {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} :
    SafeFlatBr pub brs (.mov dst src) (pub.set dst (Operand.readsIn pub src)) :=
  flatSafe_sound trivial

/-- `SafeFlatBr` rule for `.mov` from a public operand, adding `dst` to `pub`. -/
public theorem SafeFlatBr.mov_pub {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} (h : Operand.readsIn pub src) :
    SafeFlatBr pub brs (.mov dst src) (pub.add dst) :=
  SafeFlatBr.mov.weaken_post fun k hk => by by_cases heq : k = dst <;> simp_all

/-- `SafeFlatBr` rule for `.load` from a public base operand. -/
public theorem SafeFlatBr.load {pub : SlotSet} {brs : Nat → SlotSet} {dst off : Nat}
    {w : Flat.Width} {base : Flat.Operand} (hb : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.load dst w base off) (pub.set dst False) :=
  flatSafe_sound hb

/-- `SafeFlatBr` rule for `.store` to a public base operand. -/
public theorem SafeFlatBr.store {pub : SlotSet} {brs : Nat → SlotSet} {w : Flat.Width}
    {base src : Flat.Operand} {off : Nat} (hb : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.store w base off src) pub :=
  flatSafe_sound hb

/-- `SafeFlatBr` rule for a fixed-latency `.bin` operation. -/
public theorem SafeFlatBr.bin_nvl {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {op : Flat.BinOp} {lhs rhs : Flat.Operand} (hnvl : op.isVarLatency = false) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.set dst False) :=
  SafeFlatBr.of_flat (fun h => by cases hnvl.symm.trans h) fun k hk => by
    by_cases h : k = dst <;> simp [h] at hk ⊢
    exact hk

/-- `SafeFlatBr` rule for `.bin` on two public operands, adding `dst` to `pub`. -/
public theorem SafeFlatBr.bin_pub {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {op : Flat.BinOp} {lhs rhs : Flat.Operand}
    (h : Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.add dst) :=
  SafeFlatBr.of_flat (fun _ => h) fun k hk => by by_cases h : k = dst <;> simp_all

/-- A list of `pub`-invariant `SafeFlatBr` statements composes via `seqs`. -/
private theorem SafeFlatBr.seqs_inv {pub : SlotSet} {brs : Nat → SlotSet} {xs : List Flat.Stmt}
    (h : ∀ x ∈ xs, SafeFlatBr pub brs x pub) : SafeFlatBr pub brs (seqs xs) pub := by
  induction xs with
  | nil => exact .skip
  | cons x rest ih =>
    cases rest with
    | nil => exact h x (by simp)
    | cons y ys => exact .seq (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

/-- A head statement and a `pub`-invariant `seqs` tail compose under `SafeFlatBr`. -/
public theorem SafeFlatBr.seqs_cons {pub post : SlotSet} {brs : Nat → SlotSet} {x : Flat.Stmt}
    {xs : List Flat.Stmt} (hx : SafeFlatBr pub brs x post)
    (hxs : SafeFlatBr post brs (seqs xs) post) : SafeFlatBr pub brs (seqs (x :: xs)) post := by
  cases xs with
  | nil => exact hx
  | cons _ _ => exact .seq hx hxs

/-- A `flatMap` of `pub`-invariant statements composes via `seqs`. -/
private theorem safe_flatMap {α : Type} {pub : SlotSet} {brs : Nat → SlotSet} {xs : List α}
    {f : α → List Flat.Stmt} (h : ∀ x ∈ xs, ∀ s ∈ f x, SafeFlatBr pub brs s pub) :
    SafeFlatBr pub brs (seqs (xs.flatMap f)) pub :=
  SafeFlatBr.seqs_inv fun s hs =>
    let ⟨x, hx, hs'⟩ := List.mem_flatMap.1 hs
    h x hx s hs'

/-! ## Lowering primitive derivations -/

/-- Shared slot-set and allocator window for `SafeFlat` derivations on `Lower` helpers. This is
data. -/
public structure SafeIn where
  /-- slots known to hold equal values across both runs -/
  pub : SlotSet
  /-- allocator state before the helper runs -/
  alloc : Alloc
  /-- allocator state after the helper runs -/
  after : Alloc

/-- Shared lowering context for `SafeFlat` derivations that also take a `Lower.Scope`. This is
data. -/
public structure SafeScopeIn extends SafeIn where
  /-- variable scope passed to the lowering helper -/
  scope : Lower.Scope

/-- Preconditions for scope-taking `SafeFlat` derivations. This is proof-only evidence. -/
public structure SafeScopeIn.Ok (s : SafeScopeIn) : Prop where
  /-- the scope targets 64-bit Flat -/
  width : s.scope.width = .w64
  /-- every public slot lies below `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot

/-- Any memory base slot of `src` belongs to `pub`. -/
@[expose]
public def SrcPub (pub : SlotSet) (src : Src) : Prop :=
  ∀ a o, src = .mem a o → pub a

/-- Any memory base slot of `dest` belongs to `pub`. -/
@[expose]
public def DestPub (pub : SlotSet) (dest : Dest) : Prop :=
  ∀ b p, dest = .mem b p → pub b

/-- Evidence for lifting a per-element `SafeFlat` lemma across `List.mapM`. This is proof-only
evidence. -/
public structure SafeMapM (α : Type) (s : SafeIn) (f : α → M Flat.Stmt) (xs : List α)
    (ws : List Flat.Stmt) : Prop where
  /-- `s.pub` is bounded by `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot
  /-- each element produces `SafeFlat` code and grows `nextSlot` -/
  step :
    ∀ x a w a',
      s.pub.Bounded a.nextSlot →
        f x a = .ok (w, a') → SafeFlat s.pub w s.pub ∧ a.nextSlot ≤ a'.nextSlot
  /-- mapping `f` over `xs` succeeds with statements `ws` -/
  mapped : xs.mapM f s.alloc = .ok (ws, s.after)

/-- Per-element `SafeFlat` preservation lifts across `List.mapM` in `M`. -/
public theorem safe_mapM {α : Type} {s : SafeIn} {f : α → M Flat.Stmt} {xs : List α}
    {ws : List Flat.Stmt} (h : SafeMapM α s f xs ws) : SafeFlat s.pub (seqs ws) s.pub := by
  rcases s with ⟨pub, alloc, after⟩
  have ⟨hb, hstep, hmap⟩ := h
  dsimp only at *
  have go :
    ∀ (xs : List α) (alloc after : Alloc) (ws : List Flat.Stmt),
      pub.Bounded alloc.nextSlot →
        xs.mapM f alloc = .ok (ws, after) → SafeFlat pub (seqs ws) pub := by
    intro xs
    induction xs with
    | nil =>
      intro alloc after ws _ hm
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using hm)
      exact .skip
    | cons x xs ih =>
      intro alloc after ws hb' hm
      rw [List.mapM_cons] at hm
      obtain ⟨w, a₁, h1⟩ := mBind_ok hm
      obtain ⟨ws', a₂, h2⟩ := mBind_ok h1.2
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
      obtain ⟨hsw, hle⟩ := hstep x alloc w a₁ hb' h1.1
      exact SafeFlatBr.seqs_cons hsw (ih a₁ a₂ ws' (SlotSet.bounded_mono hb' hle) h2.1)
  exact go xs alloc after ws hb hmap

/-- `Lower.canonOf` preserves every public slot, including `r`. -/
private theorem safe_canonOf {pub : SlotSet} (s : Scalar) (r : Nat) :
    SafeFlat pub (Lower.canonOf .w64 s r) (pub.set r (pub r)) := by
  simp only [Lower.canonOf]
  split <;> try split
  all_goals
    exact
      SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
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
    first
    | exact .skip
    | exact (safe_canonOf _ d).drop_noBr ⟨hb, hd d (by simp)⟩

/-- `Lower.convWNarrow` is `SafeFlat` and tracks publicity of `src` into `t`. -/
public theorem safe_convWNarrow {pub : SlotSet} (s : Scalar) (t : Nat) (src : Flat.Operand) :
    SafeFlat pub (Lower.convWNarrow .w64 s t src) (pub.set t (Operand.readsIn pub src)) := by
  simp only [Lower.convWNarrow]
  split
  · split
    · exact
        .seq .mov
          ((safe_canonOf s t).weaken_post fun k hk => by
            by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk)
    · exact
        SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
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
  | mk fop
    opt =>
    have hb1 :
      SafeFlat pub (.bin t fop a b) (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) :=
      flatSafe_sound fun hv =>
        hvl
          (by
            cases op <;> simp only [Lower.binOpOf] at hbo
            all_goals try (cases hsg : ty.signed <;> simp [hsg] at hbo)
            all_goals simp [← hbo.1, Flat.BinOp.isVarLatency, LabelCheck.isVarLatencyOp] at hv ⊢)
    cases opt with
    | none => exact hb1
    | some _ =>
      refine .seq hb1 ?_
      split
      · exact
          (safe_canonOf ty t).weaken_post fun k hk => by
            by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk
      · exact
          SafeFlatBr.of_flat (by simp [Flat.BinOp.isVarLatency]) fun k hk => by
            by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk

/-- `Lower.wordToBytes` is `SafeFlat` when the destination address slot is public. -/
private theorem safe_wordToBytes {s : SafeIn} {size dst offset : Nat} {word : Flat.Operand}
    {code : Flat.Stmt} (h : s.pub.Bounded s.alloc.nextSlot ∧ s.pub dst)
    (hlow : Lower.wordToBytes 8 size word dst offset s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code s.pub := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  simp only [Lower.wordToBytes] at hlow
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
  exact
    safe_flatMap fun _ _ st hs => by
      rcases (by simpa using hs) with rfl | rfl
      · exact (SafeFlatBr.bin_nvl rfl).drop_noBr ⟨h.1, Nat.le_refl _⟩
      · exact .store h.2

/-- Preconditions for `safe_bytesToWord`. This is proof-only evidence. -/
private structure BytesToWordOk (s : SafeIn) (src dst : Nat) : Prop where
  /-- `s.pub` is bounded by `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot
  /-- the source base address slot is public -/
  srcPub : s.pub src
  /-- the destination slot lies above every public slot -/
  dstBounded : s.pub.Bounded dst

/-- `Lower.bytesToWord` is `SafeFlat` when the source address slot is public and `dst` is fresh. -/
private theorem safe_bytesToWord {s : SafeIn} {size src offset dst : Nat} {code : Flat.Stmt}
    (h : BytesToWordOk s src dst)
    (hlow : Lower.bytesToWord 8 size src offset dst s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code s.pub ∧ s.alloc.nextSlot ≤ s.after.nextSlot := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  simp only [Lower.bytesToWord] at hlow
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok hlow
  refine
    ⟨SafeFlatBr.seqs_cons (SafeFlatBr.mov.drop_noBr ⟨h.dstBounded, Nat.le_refl _⟩)
        (safe_flatMap fun _ _ st hs => by
          rcases (by simpa using hs) with rfl | rfl | rfl
          · exact (SafeFlatBr.load (by simpa using h.srcPub)).drop_noBr ⟨h.bounded, Nat.le_refl _⟩
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr ⟨h.bounded, Nat.le_refl _⟩
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr ⟨h.dstBounded, Nat.le_refl _⟩),
      Nat.le_succ _⟩

/-- Loop-tail address increments and counter bump for `safe_wordLoop` preserve `pub.add slot`. -/
private theorem safe_wordLoop_addrs {pub : SlotSet} {slot wb : Nat} (addrs : List Nat)
    (haddrs : ∀ a ∈ addrs, pub a) :
    let inv := pub.add slot
    let brL : Nat → SlotSet := fun d =>
      match d with
      | 0 => inv
      | 1 => pub
      | _ => noBr 0
    SafeFlatBr inv brL
      (seqs
        ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
          [.bin slot .add (.slot slot) (.imm 1), .br 0]))
      pub := by
  intro inv brL
  induction addrs with
  | nil =>
    exact
      .seq ((SafeFlatBr.bin_pub (pub := inv) ⟨by simp [inv], by simp⟩).weaken_post fun _ => Or.inr)
        (SafeFlatBr.br (pub := inv) fun _ h => h)
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append]
    have hne :
      (List.map (fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) as ++
          [.bin slot .add (.slot slot) (.imm 1), .br 0]) ≠
        [] := by
      simp
    have hih := ih fun x hx => haddrs x (by simp [hx])
    cases hls :
      List.map (fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) as ++
        [.bin slot .add (.slot slot) (.imm 1), .br 0] with
    | nil => exact absurd hls hne
    | cons _ _ =>
      rw [hls] at hih
      exact
        .seq
          ((SafeFlatBr.bin_pub (pub := inv)
                ⟨by simp [inv, haddrs a (by simp)], by simp⟩).weaken_post
            fun _ => Or.inr)
          hih

/-- `Lower.wordLoop` is `SafeFlat` when every bumped address slot is public and the body piece
preserves `s.pub.add s.alloc.nextSlot`. -/
private theorem safe_wordLoop {s : SafeIn} {wb words : Nat} {addrs : List Nat}
    {piece code : Flat.Stmt}
    (h :
      (∀ a ∈ addrs, s.pub a) ∧
        (∀ brs', SafeFlatBr (s.pub.add s.alloc.nextSlot) brs' piece (s.pub.add s.alloc.nextSlot)))
    (hlow : Lower.wordLoop wb words addrs piece s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code s.pub := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  have h1 := freshSlot_bind_ok (by simpa only [Lower.wordLoop] using hlow)
  have h2 := freshSlot_bind_ok h1
  obtain ⟨_, mid, h3⟩ := mBind_ok h2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h3.2
  let inv := pub.add alloc.nextSlot
  let brL : Nat → SlotSet := fun d =>
    match d with
    | 0 => inv
    | 1 => pub
    | _ => noBr 0
  have htail := safe_wordLoop_addrs (pub := pub) (slot := alloc.nextSlot) (wb := wb) addrs h.1
  refine .seq (SafeFlatBr.mov_pub trivial) (.block (.loop ?_))
  have hbody :
    SafeFlatBr inv brL
      (seqs
        (piece ::
          ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
            [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0])))
      pub := by
    have hne :
      ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
          [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0]) ≠
        [] := by
      simp
    cases hls :
      (addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
        [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0] with
    | nil => exact absurd hls hne
    | cons _ _ =>
      rw [hls] at htail
      exact .seq (h.2 brL) htail
  simpa only [List.cons_append, List.nil_append, List.append_assoc, seqs] using
    SafeFlatBr.seq (SafeFlatBr.bin_pub (pub := inv) ⟨by simp [inv], by simp⟩)
      (.seq (.ite (by simp) ⟨.skip, .br fun _ hk => .inr (.inr hk)⟩)
        (.seq .tick
          (hbody.weaken
            ⟨fun _ => Or.inr, fun d _ hk => by
              cases d with
              | zero => exact hk
              | succ d => cases d <;> exact hk,
              fun _ h => h⟩)))

/-- `Lower.zeroBytes` is `SafeFlat` when the destination address slot is public. -/
public theorem safe_zeroBytes {s : SafeIn} {size dst offset : Nat} {code : Flat.Stmt}
    (hdst : s.pub dst) (hlow : Lower.zeroBytes 8 size dst offset s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code s.pub := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow)
    exact
      SafeFlatBr.seqs_inv fun st hs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
        exact .store hdst
  · have h1 := freshSlot_bind_ok (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow)
    obtain ⟨w, a₁, hacc⟩ := mBind_ok h1
    obtain ⟨lp, a₂, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    exact
      .seq (SafeFlatBr.mov_pub hdst)
        ((SafeFlatBr.seqs_cons
            (safe_wordLoop (s :=
              ⟨pub.add alloc.nextSlot, { alloc with nextSlot := alloc.nextSlot + 1 }, a₂⟩)
              ⟨fun _ ha => by simp_all, fun _ => .store (by simp)⟩ hlp.1)
            (SafeFlatBr.seqs_inv (pub := pub.add alloc.nextSlot) fun st hs => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
              exact .store (by simp))).drop_add)

/-- Preconditions for `safe_copyBytes`. This is proof-only evidence. -/
private structure CopyBytesOk (s : SafeIn) (src dst : Nat) : Prop where
  /-- `s.pub` is bounded by `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot
  /-- the source address slot is public -/
  srcPub : s.pub src
  /-- the destination address slot is public -/
  dstPub : s.pub dst

/-- `Lower.copyBytes` is `SafeFlat` when source and destination address slots are public. -/
private theorem safe_copyBytes {s : SafeIn} {size src srcOff dst dstOff : Nat} {code : Flat.Stmt}
    (h : CopyBytesOk s src dst)
    (hlow : Lower.copyBytes 8 size src srcOff dst dstOff s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code s.pub := by
  rcases s with ⟨pub, alloc, after⟩
  have hb := h.bounded
  have hsrc := h.srcPub
  have hdst := h.dstPub
  dsimp only at *
  have h1 := freshSlot_bind_ok (by simpa only [Lower.copyBytes] using hlow)
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [hle, ↓reduceIte] using h1)
    exact
      safe_flatMap fun _ _ st hs => by
        rcases (by simpa using hs) with rfl | rfl
        · exact (SafeFlatBr.load (by simpa using hsrc)).drop_noBr ⟨hb, Nat.le_refl _⟩
        · exact .store hdst
  · have h2 := freshSlot_bind_ok (by simpa only [hle, ↓reduceIte] using h1)
    have h3 := freshSlot_bind_ok h2
    obtain ⟨w, a₁, hacc⟩ := mBind_ok h3
    obtain ⟨lp, a₂, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    have ha₁ := (accessOf_ok hacc.1).2
    let pub₁ := pub.add (alloc.nextSlot + 1)
    let pub₂ := pub₁.add (alloc.nextSlot + 1 + 1)
    have hld :
      ∀ {p : SlotSet} {br : Nat → SlotSet},
        ¬p alloc.nextSlot →
          p (alloc.nextSlot + 1) →
          ∀ w o, SafeFlatBr p br (.load alloc.nextSlot w (.slot (alloc.nextSlot + 1)) o) p :=
      fun hf hp _ _ =>
      (SafeFlatBr.load (by simpa using hp)).weaken_post fun k hk => by
        by_cases heq : k = alloc.nextSlot <;> simp [heq] at hk ⊢
        · exact hf hk
        · exact hk
    have hnot : ¬pub alloc.nextSlot := fun hmem => Nat.lt_irrefl _ (hb _ hmem)
    have hnot₂ : ¬pub₂ alloc.nextSlot := by
      simp [pub₂, pub₁, hnot]
      omega
    have hnot₃ : ¬(pub₂.add a₁.nextSlot) alloc.nextSlot := by
      rw [ha₁]
      simp [hnot₂]
      omega
    refine
      .seq (SafeFlatBr.mov_pub hsrc)
        (.seq (SafeFlatBr.mov_pub (by simp [hdst]))
          ((SafeFlatBr.seqs_cons
                (safe_wordLoop (s := ⟨pub₂, a₁, a₂⟩)
                  ⟨fun a ha => by rcases List.mem_cons.1 ha with rfl | hm <;> simp_all [pub₂, pub₁],
                    fun _ => .seq (hld hnot₃ (by simp [pub₂, pub₁]) _ _) (.store (by simp [pub₂]))⟩
                  hlp.1)
                (safe_flatMap (pub := pub₂) fun _ _ st hs => by
                  rcases (by simpa using hs) with rfl | rfl
                  · exact hld hnot₂ (by simp [pub₂, pub₁]) _ _
                  · exact .store (by simp [pub₂]))).weaken_post
            fun _ hk => .inr (.inr hk)))

/-- `Lower.copy` on a `.mem` source into a `.slot` destination is `SafeFlat`. -/
private theorem safe_copy_mem_slot {s : SafeIn} {ty : Ty} {a o n : Nat} {code : Flat.Stmt}
    (ha : s.pub a) (hlow : Lower.copy .w64 ty (.mem a o) (.slot n) s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites (.slot n))) := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  obtain ⟨_, a₁, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
  obtain ⟨w, a₂, h2⟩ := mBind_ok h1.2
  have hld : SafeFlat pub (.load n w (.slot a) o) (pub.clear (destWrites (.slot n))) :=
    (SafeFlatBr.load (by simpa using ha)).weaken_post fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      simp [hne, hk]
  cases ty with
  | scalar sc =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    split
    · exact
        .seq hld
          ((safe_canonOf sc n).weaken_post fun k ⟨hk, hne⟩ => by
            have hne' : k ≠ n := by simpa [destWrites] using hne
            simp [hne', hk, hne])
    · exact hld
  | _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    exact hld

/-- Inputs specifying one 64-bit `Lower.copy` call. This is data. -/
public structure CopyReq where
  /-- Core type being copied -/
  ty : Ty
  /-- source location -/
  src : Src
  /-- destination location -/
  dest : Dest

/-- Preconditions for `safe_copy`. This is proof-only evidence. -/
public structure CopySafeOk (s : SafeIn) (req : CopyReq) : Prop where
  /-- `s.pub` is bounded by `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot
  /-- any memory source has its base slot in `s.pub` -/
  srcPub : SrcPub s.pub req.src
  /-- any memory destination has its base slot in `s.pub` -/
  destPub : DestPub s.pub req.dest
  /-- a memory source base slot never aliases the first slot of a `.pair` destination -/
  pairNe : ∀ a o g, req.src = .mem a o → req.dest = .pair g → a ≠ g

/-- `Lower.copy` is `SafeFlat` and clears only the slots written by `req.dest`. -/
public theorem safe_copy {s : SafeIn} {req : CopyReq} {code : Flat.Stmt} (h : CopySafeOk s req)
    (hlow : Lower.copy .w64 req.ty req.src req.dest s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites req.dest)) := by
  rcases s with ⟨pub, alloc, after⟩
  rcases req with ⟨ty, src, dest⟩
  have hb := h.bounded
  have hsrc := h.srcPub
  have hdest := h.destPub
  have hpair := h.pairNe
  dsimp only [SrcPub, DestPub] at *
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ hk => hk.1
  cases dest <;> cases src <;> try exact (M.refuse_ok.1 hlow).elim
  all_goals
    try
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact SafeFlatBr.skip.weaken_post hcl
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      SafeFlatBr.of_flat (by simp) fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne
        simp [hne, hk]
  · exact safe_copy_mem_slot (s := ⟨pub, alloc, after⟩) (hsrc _ _ rfl) hlow
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne
        simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      SafeFlatBr.of_flat (by simp [seqs]) fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne
        simp [seqs, hne.1, hne.2, hk]
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact
      SafeFlatBr.of_flat (by simp [seqs, hsrc _ _ rfl, hpair _ _ _ rfl rfl]) fun k ⟨hk, hne⟩ => by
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
  · exact
      (safe_copyBytes (s := ⟨pub, alloc, after⟩) ⟨hb, hsrc _ _ rfl, hdest _ _ rfl⟩
            (by simpa [Lower.copy, show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post
        hcl

/-- Postcondition slot set after computing a `Src`, adding the base slot of any memory source. -/
@[simp, expose]
public def srcPost (pub : SlotSet) : Src → SlotSet
  | .mem a _ => pub.add a
  | _ => pub

/-- Postcondition slot set after preparing a `Dest`, adding the base slot of any memory
destination. -/
@[simp, expose]
public def destPost (pub : SlotSet) : Dest → SlotSet
  | .mem a _ => pub.add a
  | _ => pub

/-- Proof-only outcome of `safe_atomSrc_step`, recording safety, boundedness, fresh base slot
placement, and slot-set monotonicity. -/
public structure SafeAtomSrcOut (pub : SlotSet) (alloc after : Alloc) (code : Flat.Stmt)
    (src : Src) : Prop where
  /-- the emitted code is `SafeFlat` into `srcPost pub src` -/
  safe : SafeFlat pub code (srcPost pub src)
  /-- the postcondition slot set is bounded by `after.nextSlot` -/
  bounded : (srcPost pub src).Bounded after.nextSlot
  /-- any memory source uses `alloc.nextSlot` -/
  memSlot : ∀ addr off, src = .mem addr off → addr = alloc.nextSlot
  /-- any memory source increases `nextSlot` strictly above `alloc.nextSlot` -/
  memLt : ∀ addr off, src = .mem addr off → alloc.nextSlot < after.nextSlot
  /-- every originally public slot stays public -/
  le : (srcPost pub src).Le pub

/-- `Lower.atomSrc` is `SafeFlat` and satisfies `SafeAtomSrcOut`. -/
public theorem safe_atomSrc_step {s : SafeScopeIn} {atom : Atom} {res : Flat.Stmt × Src × Ty}
    (hb : s.pub.Bounded s.alloc.nextSlot)
    (hsrc : Lower.atomSrc s.scope atom s.alloc = .ok (res, s.after)) :
    SafeAtomSrcOut s.pub s.alloc s.after res.1 res.2.1 := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases res with ⟨code, src, ty⟩
  dsimp only at *
  have hg := grows_atomSrc' hsrc
  have core :
    SafeFlat pub code (srcPost pub src) ∧
      (∀ addr off,
        src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot) := by
    cases atom with
    | lit _ _ =>
      simp only [Lower.atomSrc] at hsrc
      split at hsrc <;>
        ( obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hsrc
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
          exact
            ⟨.frameAddr, fun _ _ h => by
              cases h
              exact ⟨rfl, Nat.lt_succ_self _⟩⟩
  refine
    ⟨core.1, ?_, fun a o h => (core.2 a o h).1, fun a o h => (core.2 a o h).2, fun _ hk => by
      cases src <;> simp [hk]⟩
  cases src with
  | mem addr off =>
    obtain ⟨rfl, hlt⟩ := core.2 addr off rfl
    exact SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) hlt
  | _ => exact SlotSet.bounded_mono hb hg.slots

/-- `Lower.atomOperand` is `SafeFlat` and preserves `s.pub`. -/
public theorem safe_atomOperand {s : SafeScopeIn} {atom : Atom} {res : Flat.Stmt × Flat.Operand}
    (hs : s.Ok) (hlow : Lower.atomOperand s.scope atom s.alloc = .ok (res, s.after)) :
    SafeFlat s.pub res.1 s.pub := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases res with ⟨code, op⟩
  obtain ⟨hsw, hb⟩ := hs
  dsimp only at *
  obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.atomOperand] using hlow)
  rcases res₁ with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (s := ⟨⟨pub, alloc, mid⟩, scope⟩) hb hstep.1
  have htail := hstep.2
  cases src with
  | word _ =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact hsrcOut.safe
  | mem addr off =>
    obtain ⟨c₂, a₂, hcopy⟩ := mBind_ok (freshSlot_bind_ok htail)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hcopy.2
    have hcopy64 :
      Lower.copy .w64 ty (.mem addr off) (.slot mid.nextSlot)
          { mid with nextSlot := mid.nextSlot + 1 } =
        .ok (c₂, a₂) := by
      rw [← hsw]
      exact hcopy.1
    exact
      .seq hsrcOut.safe
        ((safe_copy (s :=
              ⟨srcPost pub (.mem addr off), { mid with nextSlot := mid.nextSlot + 1 }, a₂⟩) (req :=
              ⟨ty, .mem addr off, .slot mid.nextSlot⟩)
              ⟨SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _), fun _ _ h => by
                cases h
                simp, by rintro _ _ ⟨⟩, by rintro _a _o _g _h ⟨⟩⟩
              hcopy64).weaken_post
          fun k hk =>
          ⟨hsrcOut.le k hk, by
            have hlt := hb k hk
            have hgs := (grows_atomSrc' hstep.1).slots
            simp [destWrites]
            omega⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.indexAddr` is `SafeFlat` and marks its output slot `t = s.alloc.nextSlot` as public. -/
public theorem safe_indexAddr {s : SafeIn} {base idx : Flat.Operand} {sz t : Nat} {code : Flat.Stmt}
    (h : Operand.readsIn s.pub base ∧ Operand.readsIn s.pub idx)
    (hlow : Lower.indexAddr base idx sz s.alloc = .ok ((code, t), s.after)) :
    SafeFlat s.pub code (s.pub.add t) ∧ t = s.alloc.nextSlot := by
  rcases s with ⟨pub, alloc, after⟩
  dsimp only at *
  simp only [Lower.indexAddr] at hlow
  have h1 := freshSlot_bind_ok hlow
  split at h1
  · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h1
    exact ⟨SafeFlatBr.bin_pub h, rfl⟩
  · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok h1
    exact
      ⟨(SafeFlatBr.seq (SafeFlatBr.bin_pub ⟨h.2, by simp⟩)
              (SafeFlatBr.bin_pub ⟨Operand.readsIn_add _ h.1, by simp⟩)).weaken_post
          fun _ hk => hk.elim Or.inl fun hm => Or.inr (Or.inr hm),
        rfl⟩

/-- Inputs specifying one `Lower.toDest` call. This is data. -/
public structure ToDestReq where
  /-- Core type of the value written to `dest` -/
  ty : Ty
  /-- target destination -/
  dest : Dest
  /-- statement generator taking a fresh temporary slot -/
  make : Nat → Flat.Stmt

/-- Preconditions for `safe_toDest`. This is proof-only evidence. -/
public structure ToDestOk (s : SafeIn) (req : ToDestReq) : Prop where
  /-- `s.pub` is bounded by `s.alloc.nextSlot` -/
  bounded : s.pub.Bounded s.alloc.nextSlot
  /-- any memory destination has its base slot in `s.pub` -/
  destPub : DestPub s.pub req.dest
  /-- `req.make t` is `SafeFlat` into `s.pub.set t False` for every slot `t` -/
  makeSafe : ∀ t, SafeFlat s.pub (req.make t) (s.pub.set t False)

/-- `Lower.toDest` is `SafeFlat` when `req.make` is `SafeFlat` into any temporary slot. -/
public theorem safe_toDest {s : SafeIn} {req : ToDestReq} {code : Flat.Stmt} (h : ToDestOk s req)
    (hlow : Lower.toDest .w64 req.ty req.dest req.make s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites req.dest)) := by
  rcases s with ⟨pub, alloc, after⟩
  rcases req with ⟨ty, dest, make⟩
  dsimp only at *
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post fun _ hk => hk.1
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      (h.makeSafe n).weaken_post fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne
        simp [hne, hk]
  | _ =>
    simp only [Lower.toDest] at hlow
    obtain ⟨c₂, a₂, hcp⟩ := mBind_ok (freshSlot_bind_ok hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
    exact
      .seq ((h.makeSafe alloc.nextSlot).drop_noBr ⟨h.bounded, Nat.le_refl _⟩)
        (safe_copy (s := ⟨pub, { alloc with nextSlot := alloc.nextSlot + 1 }, a₂⟩) (req :=
          ⟨ty, .word (.slot alloc.nextSlot), _⟩)
          ⟨SlotSet.bounded_mono h.bounded (Nat.le_succ _), by rintro _ _ ⟨⟩, h.destPub, by
            rintro _ _ _ ⟨⟩ _⟩
          hcp.1)

/-- Proof-only outcome of `safe_tempFor`, recording safety, memory slot placement, and freshness
of destination slots. -/
public structure SafeTempOut (pub : SlotSet) (alloc after : Alloc) (code : Flat.Stmt) (dest : Dest)
    (src : Src) : Prop where
  /-- the setup code is `SafeFlat` into `destPost pub dest` -/
  safe : SafeFlat pub code (destPost pub dest)
  /-- any memory temporary places its base slot at `alloc.nextSlot` -/
  memSlot : ∀ a o, dest = .mem a o → a = alloc.nextSlot
  /-- any memory temporary pairs with source `.mem a 0` -/
  memSrc : ∀ a o, dest = .mem a o → src = .mem a 0
  /-- any memory temporary increases `nextSlot` strictly above `a` -/
  memBound : ∀ a o, dest = .mem a o → a < after.nextSlot
  /-- every slot of `dest` is at or above `alloc.nextSlot` -/
  slotsGe : ∀ n ∈ destSlots dest, alloc.nextSlot ≤ n

/-- `Lower.tempFor` is `SafeFlat` and satisfies `SafeTempOut`. -/
public theorem safe_tempFor {s : SafeIn} {ty : Ty} {res : Flat.Stmt × Dest × Src}
    (hlow : Lower.tempFor .w64 ty s.alloc = .ok (res, s.after)) :
    SafeTempOut s.pub s.alloc s.after res.1 res.2.1 res.2.2 := by
  rcases s with ⟨pub, alloc, after⟩
  rcases res with ⟨code, dest, src⟩
  dsimp only at *
  cases ty with
  | unit =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | scalar sc =>
    have hn : ¬(Width.w64.bytes < sc.bytes .w64) := by cases sc <;> decide
    simp only [Lower.tempFor, hn, ↓reduceIte] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | ref _ _ =>
    simp only [Lower.tempFor] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | slice _ _ =>
    simp only [Lower.tempFor] at hlow
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (freshSlot_bind_ok hlow)
    exact
      ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, fun n hn => by
        simp [destSlots] at hn
        omega⟩
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    obtain ⟨off, a₁, had⟩ := mBind_ok (by simpa only [Lower.tempFor] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok had.2
    have hns := (allocData_ok had.1).2.2
    exact
      ⟨.frameAddr, fun _ _ h => by
        cases h
        exact hns, fun _ _ h => by
        cases h
        rfl, fun _ _ h => by
        cases h
        simp [hns], fun n hn => by
        simp [destSlots] at hn
        omega⟩

/-- Preconditions for `safe_emitReturn`. This is proof-only evidence. -/
public structure EmitReturnOk (s : SafeScopeIn) (src : Src) : Prop where
  /-- scope targets 64-bit Flat and `s.pub` is bounded by `s.alloc.nextSlot` -/
  scopeOk : s.Ok
  /-- any hidden return pointer slot lies in `s.pub` -/
  hiddenPub : ∀ bytes, s.scope.result = .hidden bytes → s.pub s.scope.hiddenSlot
  /-- any memory source has its base slot in `s.pub` -/
  srcPub : SrcPub s.pub src

/-- Word-result memory-source branch of `safe_emitReturn`. -/
private theorem safe_emitReturn_words_mem {s : SafeScopeIn} {post : SlotSet} {a o n bytes : Nat}
    {code : Flat.Stmt} (h : s.Ok ∧ s.pub a ∧ s.scope.result = .words n bytes)
    (hlow : Lower.emitReturn s.scope (.mem a o) s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code post := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  have hsw := h.1.width
  have hb := h.1.bounded
  have ha := h.2.1
  have hr := h.2.2
  dsimp only at hsw hb ha hr hlow ⊢
  simp only [Lower.emitReturn, hr, hsw, show Width.w64.bytes = 8 by rfl] at hlow
  obtain ⟨c₁, a₁, hfirst⟩ := mBind_ok (freshSlot_bind_ok hlow)
  obtain ⟨hf, hle₁⟩ :=
    safe_bytesToWord (s := ⟨pub, { alloc with nextSlot := alloc.nextSlot + 1 }, a₁⟩)
      ⟨SlotSet.bounded_mono hb (Nat.le_succ _), ha, hb⟩ hfirst.1
  have hb₁ := SlotSet.bounded_mono hb (Nat.le_trans (Nat.le_succ _) hle₁)
  have hrest := hfirst.2
  split at hrest
  · split at hrest <;> (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hrest)
    · exact .seq hf (.seq (safe_sext32 _ _) .ret)
    · exact .seq hf .ret
  · obtain ⟨c₂, a₂, hsec⟩ := mBind_ok (freshSlot_bind_ok hrest)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hsec.2
    exact
      .seq hf
        (.seq
          (safe_bytesToWord (s := ⟨pub, { a₁ with nextSlot := a₁.nextSlot + 1 }, a₂⟩)
              ⟨SlotSet.bounded_mono hb₁ (Nat.le_succ _), ha, hb₁⟩ hsec.1).1
          .ret)

/-- `Lower.emitReturn` is `SafeFlat` into any postcondition when source and hidden slots are
public. -/
public theorem safe_emitReturn {s : SafeScopeIn} {post : SlotSet} {src : Src} {code : Flat.Stmt}
    (h : EmitReturnOk s src) (hlow : Lower.emitReturn s.scope src s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code post := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  have hsw := h.scopeOk.width
  have hb := h.scopeOk.bounded
  have hhid := h.hiddenPub
  have hsrc := h.srcPub
  dsimp only [SrcPub] at *
  cases hr : scope.result with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [Lower.emitReturn, hr] using hlow)
    exact .ret
  | words n bytes =>
    cases src with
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
      exact
        safe_emitReturn_words_mem (s := ⟨⟨pub, alloc, after⟩, scope⟩) ⟨⟨hsw, hb⟩, hsrc a o rfl, hr⟩
          hlow
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow
  | hidden bytes =>
    cases src with
    | mem a
      o =>
      obtain ⟨c₁, a₁, hc⟩ := mBind_ok (by simpa only [Lower.emitReturn, hr] using hlow)
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hc.2
      have hc64 :
        Lower.copy .w64 scope.resultTy (.mem a o) (.mem scope.hiddenSlot 0) alloc =
          .ok (c₁, a₁) := by
        rw [← hsw]
        exact hc.1
      exact
        .seq
          (safe_copy (s := ⟨pub, alloc, a₁⟩) (req :=
            ⟨scope.resultTy, .mem a o, .mem scope.hiddenSlot 0⟩)
            ⟨hb, fun _ _ hm => by
              cases hm
              exact hsrc a o rfl, fun _ _ hm => by
              cases hm
              exact hhid bytes hr, by rintro _a _o _g _h ⟨⟩⟩
            hc64)
          .ret
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow

/-- Inputs specifying one `Lower.lowerParams` call. This is data. -/
public structure ParamsIn where
  /-- body expression whose borrow usage governs parameter spilling -/
  body : Exp
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining ABI parameter classes -/
  clss : List ParamClass
  /-- next ABI parameter slot index -/
  slot : Nat
  /-- total parameter count -/
  count : Nat

/-- Inputs specifying one spilled word parameter in `safe_lowerParams_spill`. This is data. -/
private structure ParamsSpill extends ParamsIn where
  /-- Core type of the spilled parameter -/
  ty : Ty
  /-- byte size of the spilled ABI word -/
  bytes : Nat

/-- Spill-to-frame helper for `safe_lowerParams`. -/
private theorem safe_lowerParams_spill {p : ParamsSpill} {a a' : Alloc} {out : Lower.Params}
    (ih :
      ∀ {a₁ a₂ rest},
        Lower.lowerParams .w64 p.body p.tys p.clss (p.slot + (ParamClass.word p.bytes).wordCount)
              p.count a₁ =
            .ok (rest, a₂) →
          SafeFlat (fun _ => False) rest.entry (fun _ => False))
    (hs :
      (do
            let off ← allocData .w64 p.ty
            let t ← freshSlot
            let st ← Lower.wordToBytes 8 p.bytes (.slot p.slot) t 0
            let pair ← pure (Var.mk p.ty (.frame off) false, seqs [.frameAddr t off, st])
            let rest ←
              Lower.lowerParams .w64 p.body p.tys p.clss
                  (p.slot + (ParamClass.word p.bytes).wordCount) p.count
            pure (Lower.Params.mk (pair.1 :: rest.vars) (pair.2.seq rest.entry)) : M Lower.Params)
          a =
        .ok (out, a')) :
    SafeFlat (fun _ => False) out.entry (fun _ => False) := by
  have hwb1 :
    ∀ {a_d : Alloc}, (SlotSet.add (fun _ => False) a_d.nextSlot).Bounded (a_d.nextSlot + 1) :=
    SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
  obtain ⟨off, a₁, h1⟩ := mBind_ok hs
  obtain ⟨st, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
  obtain ⟨rest, a₃, h5⟩ := mBind_ok (mPure_bind_ok h3.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h5.2
  exact
    .seq
      (SafeFlatBr.seq .frameAddr
          (safe_wordToBytes (s :=
            ⟨SlotSet.add (fun _ => False) a₁.nextSlot, { a₁ with nextSlot := a₁.nextSlot + 1 }, a₂⟩)
            ⟨hwb1, by simp⟩ h3.1)).drop_add
      (ih h5.1)

/-- Spilled wide-parameter branch of `safe_lowerParams`. -/
private theorem safe_lowerParams_wide {p : ParamsIn} {ty : Ty} {a a' : Alloc} {out : Lower.Params}
    (ih :
      ∀ {a₁ a₂ rest},
        Lower.lowerParams .w64 p.body p.tys p.clss (p.slot + ParamClass.wide.wordCount) p.count a₁ =
            .ok (rest, a₂) →
          SafeFlat (fun _ => False) rest.entry (fun _ => False))
    (hs :
      (do
            let off ← allocData .w64 ty
            let t ← freshSlot
            let s1 ← Lower.wordToBytes 8 8 (.slot p.slot) t 0
            let s2 ← Lower.wordToBytes 8 8 (.slot (p.slot + 1)) t 8
            let pair ← pure (Var.mk ty (.frame off) false, seqs [.frameAddr t off, s1, s2])
            let rest ←
              Lower.lowerParams .w64 p.body p.tys p.clss (p.slot + ParamClass.wide.wordCount)
                  p.count
            pure (Lower.Params.mk (pair.1 :: rest.vars) (pair.2.seq rest.entry)) : M Lower.Params)
          a =
        .ok (out, a')) :
    SafeFlat (fun _ => False) out.entry (fun _ => False) := by
  have hwb1 :
    ∀ {a_d : Alloc}, (SlotSet.add (fun _ => False) a_d.nextSlot).Bounded (a_d.nextSlot + 1) :=
    SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
  obtain ⟨off, a₁, h1⟩ := mBind_ok hs
  obtain ⟨s1, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
  obtain ⟨s2, a₃, h4⟩ := mBind_ok h3.2
  obtain ⟨rest, a₄, h6⟩ := mBind_ok (mPure_bind_ok h4.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h6.2
  exact
    .seq
      (SafeFlatBr.seq .frameAddr
          (.seq
            (safe_wordToBytes (s :=
              ⟨SlotSet.add (fun _ => False) a₁.nextSlot, { a₁ with nextSlot := a₁.nextSlot + 1 },
                a₂⟩)
              ⟨hwb1, by simp⟩ h3.1)
            (safe_wordToBytes (s := ⟨SlotSet.add (fun _ => False) a₁.nextSlot, a₂, a₃⟩)
              ⟨SlotSet.bounded_mono hwb1 (grows_wordToBytes' h3.1).slots, by simp⟩ h4.1))).drop_add
      (ih h6.1)

/-- `Lower.lowerParams` entry code is `SafeFlat` from an empty public slot set. -/
public theorem safe_lowerParams {p : ParamsIn} {alloc after : Alloc} {params : Lower.Params}
    (h : Lower.lowerParams .w64 p.body p.tys p.clss p.slot p.count alloc = .ok (params, after)) :
    SafeFlat (fun _ => False) params.entry (fun _ => False) := by
  rcases p with ⟨body, tys, clss, slot, count⟩
  dsimp only at h
  induction tys generalizing clss slot alloc after params with
  | nil =>
    cases clss with
    | nil =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
      exact .skip
    | cons _ _ => simp [Lower.lowerParams, M.refuse_ok] at h
  | cons ty tys ih =>
    cases clss with
    | nil => simp [Lower.lowerParams, M.refuse_ok] at h
    | cons cls clss =>
      simp only [Lower.lowerParams] at h
      cases cls with
      | none
      | ref
      | slice =>
        obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
        exact .seq .skip (ih clss _ h2.1)
      | word bytes =>
        cases ty with
        | scalar s =>
          dsimp only at h
          split at h
          · exact
              safe_lowerParams_spill (p := ⟨⟨body, tys, clss, slot, count⟩, .scalar s, bytes⟩)
                (fun hr => ih clss _ hr) h
          · obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
            exact .seq ((safe_canonOf s slot).weaken_post fun _ => False.elim) (ih clss _ h2.1)
        | _ =>
          exact
            safe_lowerParams_spill (p := ⟨⟨body, tys, clss, slot, count⟩, _, bytes⟩)
              (fun hr => ih clss _ hr) h
      | wide =>
        dsimp only at h
        split at h
        · exact
            safe_lowerParams_wide (p := ⟨body, tys, clss, slot, count⟩) (fun hr => ih clss _ hr) h
        · obtain ⟨rest, a₁, h2⟩ := mBind_ok (mPure_bind_ok h)
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
          exact .seq .skip (ih clss _ h2.1)

/-- Inputs specifying one `Lower.argWords` call. This is data. -/
private structure ArgWordReq where
  /-- whether the callee uses the C calling convention -/
  cCall : Bool
  /-- ABI class of the argument -/
  cls : ParamClass
  /-- Core atom passed as the argument -/
  atom : Atom

/-- `Lower.argWords` on a word-classed argument is `SafeFlat`. -/
private theorem safe_argWords_word {s : SafeScopeIn} {req : ArgWordReq} {bytes : Nat}
    {res : Flat.Stmt × List Flat.Operand} (hs : s.Ok)
    (hlow : Lower.argWords s.scope req.cCall (.word bytes) req.atom s.alloc = .ok (res, s.after)) :
    SafeFlat s.pub res.1 s.pub := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases res with ⟨code, ws⟩
  obtain ⟨hsw, hb⟩ := hs
  dsimp only at *
  obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
  rcases res₁ with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (s := ⟨⟨pub, alloc, mid⟩, scope⟩) hb hstep.1
  have hg := grows_atomSrc' hstep.1
  have htail := hstep.2
  cases src with
  | word _ =>
    simp only [hsw, show Width.w64.bits = 64 by rfl, ↓reduceIte] at htail
    split at htail
    · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
      exact .seq hsrcOut.safe ((safe_sext32 _ _).drop_noBr ⟨hb, hg.slots⟩)
    · split at htail
      · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
        exact .seq hsrcOut.safe ((SafeFlatBr.bin_nvl rfl).drop_noBr ⟨hb, hg.slots⟩)
      · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
        exact hsrcOut.safe
  | mem addr off =>
    simp only [hsw, show Width.w64.bytes = 8 by rfl] at htail
    obtain ⟨c₂, a₂, hrd⟩ := mBind_ok (freshSlot_bind_ok htail)
    have haddr := hsrcOut.memSlot addr off rfl
    subst haddr
    have hrd_sf :=
      (safe_bytesToWord (s :=
          ⟨pub.add alloc.nextSlot, { mid with nextSlot := mid.nextSlot + 1 }, a₂⟩)
          ⟨SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _), by simp, hsrcOut.bounded⟩
          hrd.1).1.drop_add
    have hrest := hrd.2
    split at hrest
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe (.seq hrd_sf ((safe_sext32 _ _).drop_noBr ⟨hb, hg.slots⟩))
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe hrd_sf
  | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.argWords` is `SafeFlat` and preserves `s.pub`. -/
private theorem safe_argWords {s : SafeScopeIn} {req : ArgWordReq}
    {res : Flat.Stmt × List Flat.Operand} (hs : s.Ok)
    (hlow : Lower.argWords s.scope req.cCall req.cls req.atom s.alloc = .ok (res, s.after)) :
    SafeFlat s.pub res.1 s.pub := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases req with ⟨cCall, cls, atom⟩
  rcases res with ⟨code, ws⟩
  obtain ⟨hsw, hb⟩ := hs
  dsimp only at *
  cases cls with
  | none =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact .skip
  | ref =>
    obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hstep.2
    exact safe_atomOperand (s := ⟨⟨pub, alloc, mid⟩, scope⟩) ⟨hsw, hb⟩ hstep.1
  | slice =>
    obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    rcases res₁ with ⟨c₁, src, ty⟩
    have htail := hstep.2
    cases src <;> try simp [M.refuse_ok] at htail
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact (safe_atomSrc_step (s := ⟨⟨pub, alloc, mid⟩, scope⟩) hb hstep.1).safe
  | word bytes =>
    exact
      safe_argWords_word (s := ⟨⟨pub, alloc, after⟩, scope⟩) (req := ⟨cCall, .word bytes, atom⟩)
        ⟨hsw, hb⟩ hlow
  | wide =>
    obtain ⟨resW, aW, hwide⟩ := mBind_ok (by simpa only [Lower.argWords, atomWide] using hlow)
    obtain ⟨resS, mid, hsrc⟩ := mBind_ok hwide.1
    rcases resS with ⟨c₁, src, ty⟩
    have hsrcOut := safe_atomSrc_step (s := ⟨⟨pub, alloc, mid⟩, scope⟩) hb hsrc.1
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
      have haddr := hsrcOut.memSlot addr off rfl
      subst haddr
      exact
        (SafeFlatBr.seq hsrcOut.safe
            (.seq ((SafeFlatBr.load (by simp)).drop_noBr ⟨hsrcOut.bounded, Nat.le_refl _⟩)
              ((SafeFlatBr.load (by simp)).drop_noBr ⟨hsrcOut.bounded, Nat.le_succ _⟩))).drop_add
    | _ => exact (M.refuse_ok.1 htail).elim

/-- Inputs specifying one `Lower.argsWords` call. This is data. -/
public structure ArgsWordsReq where
  /-- whether the callee uses the C calling convention -/
  cCall : Bool
  /-- ABI classes of the arguments -/
  clss : List ParamClass
  /-- Core atoms passed as arguments -/
  args : List Atom

/-- `Lower.argsWords` is `SafeFlat` and preserves `s.pub`. -/
public theorem safe_argsWords {s : SafeScopeIn} {req : ArgsWordsReq}
    {res : Flat.Stmt × List Flat.Operand} (hs : s.Ok)
    (hlow : Lower.argsWords s.scope req.cCall req.clss req.args s.alloc = .ok (res, s.after)) :
    SafeFlat s.pub res.1 s.pub := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases req with ⟨cCall, clss, args⟩
  obtain ⟨hw, hb⟩ := hs
  dsimp only at *
  have go :
    ∀ clss args alloc after res,
      pub.Bounded alloc.nextSlot →
        Lower.argsWords scope cCall clss args alloc = .ok (res, after) →
        SafeFlat pub res.1 pub := by
    intro clss
    induction clss with
    | nil =>
      intro args alloc after res _ h
      cases args with
      | nil =>
        obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h
        exact .skip
      | cons _ _ => simp [Lower.argsWords, M.refuse_ok] at h
    | cons c cs ih =>
      intro args alloc after res hb' h
      cases args with
      | nil => simp [Lower.argsWords, M.refuse_ok] at h
      | cons a as =>
        obtain ⟨r₁, a₁, h1⟩ := mBind_ok (by simpa only [Lower.argsWords] using h)
        obtain ⟨r₂, a₂, h2⟩ := mBind_ok h1.2
        obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h2.2
        have hg := grows_argWords scope cCall c a alloc r₁ a₁ h1.1
        exact
          .seq
            (safe_argWords (s := ⟨⟨pub, alloc, a₁⟩, scope⟩) (req := ⟨cCall, c, a⟩) ⟨hw, hb'⟩ h1.1)
            (ih as a₁ a₂ r₂ (SlotSet.bounded_mono hb' hg.slots) h2.1)
  exact go clss args alloc after res hb hlow

/-- Proof-only outcome of `safe_hiddenOf`, packaging the extended public slot set `pub'` together
with safety of `hid.code` and `hid.copyOut`, monotonicity, boundedness, and destination
publicity. -/
public structure SafeHiddenOut (pub pub' : SlotSet) (after : Alloc) (dest : Dest) (hid : Hidden) :
    Prop where
  /-- setup code `hid.code` is `SafeFlat` into `pub'` -/
  safeCode : SafeFlat pub hid.code pub'
  /-- every originally public slot stays in `pub'` -/
  le : pub'.Le pub
  /-- `pub'` is bounded by `after.nextSlot` -/
  bounded : pub'.Bounded after.nextSlot
  /-- copy-out code `hid.copyOut` is `SafeFlat` into `pub'.clear (destWrites dest)` -/
  safeCopyOut : SafeFlat pub' hid.copyOut (pub'.clear (destWrites dest))
  /-- any memory destination in `hid.dest` has its base slot in `pub'` -/
  destPub : DestPub pub' hid.dest

/-- Inputs specifying one `Lower.hiddenOf` call. This is data. -/
public structure HiddenReq where
  /-- callee signature -/
  sig : Sig
  /-- ABI result class -/
  res : ResultClass
  /-- call destination -/
  dest : Dest

/-- Preconditions for `safe_hiddenOf`. This is proof-only evidence. -/
public structure HiddenOk (s : SafeScopeIn) (dest : Dest) : Prop where
  /-- scope targets 64-bit Flat and `s.pub` is bounded by `s.alloc.nextSlot` -/
  scopeOk : s.Ok
  /-- any memory destination has its base slot in `s.pub` -/
  destPub : DestPub s.pub dest
  /-- any `.pair` destination slot lies below `s.alloc.nextSlot` -/
  pairLt : ∀ g, dest = .pair g → g < s.alloc.nextSlot

/-- `Lower.hiddenOf` produces an extended public slot set satisfying `SafeHiddenOut`. -/
public theorem safe_hiddenOf {s : SafeScopeIn} {req : HiddenReq} {hid : Hidden}
    (h : HiddenOk s req.dest)
    (hlow : Lower.hiddenOf s.scope req.sig req.res req.dest s.alloc = .ok (hid, s.after)) :
    ∃ pub', SafeHiddenOut s.pub pub' s.after req.dest hid := by
  rcases s with ⟨⟨pub, alloc, after⟩, scope⟩
  rcases req with ⟨sig, res, dest⟩
  have hsw := h.scopeOk.width
  have hb := h.scopeOk.bounded
  have hdest := h.destPub
  have hpair_lt := h.pairLt
  dsimp only [DestPub] at *
  cases res with
  | none
  | words _ _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨pub, .skip, fun _ hk => hk, hb, SafeFlatBr.skip.weaken_post fun _ hk => hk.1, hdest⟩
  | hidden
    _ =>
    obtain ⟨resT, a₁, ht⟩ := mBind_ok (by simpa only [Lower.hiddenOf, hsw] using hlow)
    rcases resT with ⟨tc, d, src⟩
    obtain ⟨ao, a₂, hm⟩ := mBind_ok ht.2
    rcases ao with ⟨a, o⟩
    obtain ⟨co, a₃, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    obtain ⟨rfl, rfl⟩ : d = .mem a o ∧ a₁ = a₂ := by
      cases d <;> simp [memDest, M.pure_ok, M.refuse_ok] at hm
      exact ⟨by rw [hm.1.1.1, hm.1.1.2], hm.1.2⟩
    have htOut := safe_tempFor (s := ⟨pub, alloc, a₁⟩) ht.1
    have ha_eq := htOut.memSlot a o rfl
    have hsrc_eq := htOut.memSrc a o rfl
    have ha_lt := htOut.memBound a o rfl
    subst ha_eq hsrc_eq
    let pub' := pub.add alloc.nextSlot
    have hb_a₁ : pub'.Bounded a₁.nextSlot :=
      SlotSet.bounded_mono (SlotSet.bounded_add hb (Nat.le_refl _)) ha_lt
    refine
      ⟨pub', .seq htOut.safe ((SafeFlatBr.bin_nvl rfl).drop_noBr ⟨hb_a₁, Nat.le_refl _⟩),
        SlotSet.le_add _,
        SlotSet.bounded_mono (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _))
          (grows_copy' hout.1).slots,
        safe_copy (s := ⟨pub', { a₁ with nextSlot := a₁.nextSlot + 1 }, a₃⟩) (req :=
          ⟨sig.result, .mem alloc.nextSlot 0, dest⟩)
          ⟨SlotSet.bounded_mono hb_a₁ (Nat.le_succ _), fun _ _ hm => by
            cases hm
            simp [pub'], fun b p hdp => .inr (hdest b p hdp), fun _ _ g hm hdg => by
            cases hm
            exact Nat.ne_of_gt (hpair_lt g hdg)⟩
          hout.1,
        by rintro _ _ ⟨⟩⟩

/-- Inputs specifying one `Lower.resultCodeOf` call. This is data. -/
public structure ResultCodeReq where
  /-- Core result type -/
  ty : Ty
  /-- ABI result class -/
  res : ResultClass
  /-- Flat destination slots receiving the return words -/
  dsts : List Nat
  /-- Core destination for the result value -/
  dest : Dest

/-- `Lower.resultCodeOf` is `SafeFlat` and clears only `destWrites req.dest`. -/
public theorem safe_resultCodeOf {s : SafeIn} {req : ResultCodeReq} {code : Flat.Stmt}
    (h : s.pub.Bounded s.alloc.nextSlot ∧ DestPub s.pub req.dest)
    (hlow :
      Lower.resultCodeOf .w64 req.ty req.res req.dsts req.dest s.alloc = .ok (code, s.after)) :
    SafeFlat s.pub code (s.pub.clear (destWrites req.dest)) := by
  rcases s with ⟨pub, alloc, after⟩
  rcases req with ⟨ty, res, dsts, dest⟩
  dsimp only at *
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ hk => hk.1
  cases res with
  | none
  | hidden _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post hcl
  | words count bytes =>
    match count, dsts with
    | 1, [r] =>
      simp only [Lower.resultCodeOf] at hlow
      split at hlow
      · exact
          safe_copy (s := ⟨pub, alloc, after⟩) (req := ⟨ty, .word (.slot r), dest⟩)
            ⟨h.1, by rintro _ _ ⟨⟩, h.2, by rintro _ _ _ ⟨⟩ _⟩ hlow
      · cases dest with
        | mem a o =>
          exact
            (safe_wordToBytes (s := ⟨pub, alloc, after⟩) ⟨h.1, h.2 a o rfl⟩
                  (by simpa [show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post
              hcl
        | _ =>
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
          exact SafeFlatBr.skip.weaken_post hcl
    | 2,
      [r1,
        r2] =>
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
        exact
          (SafeFlatBr.seq (safe_wordToBytes (s := ⟨pub, alloc, a₁⟩) ⟨h.1, h.2 a o rfl⟩ hlo')
                (safe_wordToBytes (s := ⟨pub, a₁, a₂⟩)
                  ⟨SlotSet.bounded_mono h.1 (grows_wordToBytes' hlo').slots, h.2 a o rfl⟩
                  hhi')).weaken_post
            hcl
      | _ =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
        exact SafeFlatBr.skip.weaken_post hcl
    | 0, _ | _ + 3, _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2,
      _ :: _ :: _ :: _ =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      exact SafeFlatBr.skip.weaken_post hcl

/-! ## Callee leakage assumptions, `PairRuns`, `CtState`, `CtInv`, and `ctPub` -/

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
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites e →
        ∀ (w₁ w₂ : World) (vals₁ vals₂ : List Val) (words₁ words₂ : List (Word 64))
          (mem₁ mem₂ : Memory) (conv : Convention) (paramTrees : List LabelTree)
          (slices : List Bool),
          Convention.ofSig .w64 sig = .ok conv →
            paramTrees.length = sig.params.length →
            slices.length ≤ sig.params.length →
            (∀ own,
              lctx₁.labels (.fn sym) = some own →
                ∃ inst, paramTrees = own.paramTreesList.map (·.at inst) ∧ slices = own.slices) →
            (lctx₁.labels (.fn sym) = none →
              paramTrees = sig.params.map (fun _ => .leaf false) ∧
                slices = sig.params.map (fun _ => false)) →
            PublicAgree paramTrees vals₁ vals₂ →
            ShapeAgree slices vals₁ vals₂ →
            publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂ →
            (argsView .w64 mem₁ conv.params sig.params vals₁
                  (Lower.paramWords conv (words₁.map (·.toNat)))).represents =
              true →
            (argsView .w64 mem₂ conv.params sig.params vals₂
                  (Lower.paramWords conv (words₂.map (·.toNat)))).represents =
              true →
            lctx₁.fnLeak sym w₁ words₁ mem₁ = lctx₂.fnLeak sym w₂ words₂ mem₂ ∧
              lctx₁.fnLeak sym w₁ words₁ mem₁ ≠ none

/-- Every reference-typed cell holds identical Core values in both states. -/
@[expose]
public def RefAgree (cells : List LabelCheck.Cell) (st₁ st₂ : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell),
    cells[idx]? = some c → c.ref = true → st₁.cells[idx]? = st₂.cells[idx]?

/-- A destination's base address slot agrees across two Flat states and lies below `alloc`. -/
@[expose]
public def DestAgree (alloc : Alloc) (dest : Dest) (fst₁ fst₂ : Flat.State 64) : Prop :=
  (∀ a o, dest = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < alloc.nextSlot) ∧
    (∀ g, dest = .pair g → g < alloc.nextSlot)

/-- Any non-memory destination whose `.pair` slot lies below `alloc.nextSlot` satisfies
`DestAgree`. -/
public theorem DestAgree.nonMem {alloc : Alloc} {dest : Dest} {fst₁ fst₂ : Flat.State 64}
    (h : ∀ a o, dest ≠ .mem a o) (hp : ∀ g, dest = .pair g → g < alloc.nextSlot) :
    DestAgree alloc dest fst₁ fst₂ :=
  ⟨fun a o heq => absurd heq (h a o), hp⟩

/-- `DestAgree` is preserved across fresh-slot-only Flat transitions and allocator growth. -/
public theorem DestAgree.of_onlyFresh {a₀ a₁ : Alloc} {dest : Dest}
    {fst₁ fst₂ fst₁' fst₂' : Flat.State 64} (hd : DestAgree a₀ dest fst₁ fst₂)
    (hg : Alloc.Grows a₀ a₁) (hof : OnlyFresh a₀ fst₁ fst₁' ∧ OnlyFresh a₀ fst₂ fst₂') :
    DestAgree a₁ dest fst₁' fst₂' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  exact ⟨by rw [hof.1.slots a hlt, hof.2.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩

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

/-- Paired Core and Flat machine state at one lowering point. This is data, collecting the ambient
runs, security cell environment, scope, allocator, and both Core and Flat states for `CtInv`. -/
public structure CtState where
  /-- ambient pair of Core/Flat simulation runs and leakage contexts -/
  pr : PairRuns
  /-- security label cells in scope -/
  cells : List LabelCheck.Cell
  /-- lowering variable scope -/
  scope : Lower.Scope
  /-- current Flat allocator state -/
  alloc : Alloc
  /-- Core state of the first run -/
  st₁ : Core.State
  /-- Core state of the second run -/
  st₂ : Core.State
  /-- Flat state of the first run -/
  fst₁ : Flat.State 64
  /-- Flat state of the second run -/
  fst₂ : Flat.State 64

/-- The `CtState` obtained by ticking both Core states and adding one unit of cost to both Flat
states. -/
@[expose]
public def CtState.tick (cs : CtState) : CtState :=
  { cs with
    st₁ := cs.st₁.tick
    st₂ := cs.st₂.tick
    fst₁ := { cs.fst₁ with cost := cs.fst₁.cost + 1 }
    fst₂ := { cs.fst₂ with cost := cs.fst₂.cost + 1 } }

/-- The `CtState` obtained by advancing the allocator to `a₁` and updating both Flat states. -/
@[expose]
public def CtState.withFresh (cs : CtState) (a₁ : Alloc) (fst₁' fst₂' : Flat.State 64) : CtState :=
  { cs with
    alloc := a₁, fst₁ := fst₁', fst₂ := fst₂' }

/-- The paired invariant connecting two Core states and their lowered Flat states. This is
proof-only evidence threaded through every expression and place lowering lemma. -/
public structure CtInv (cs : CtState) : Prop where
  /-- first Core/Flat simulation invariant -/
  inv₁ : Inv cs.pr.run₁ cs.scope cs.alloc cs.st₁ cs.fst₁
  /-- second Core/Flat simulation invariant -/
  inv₂ : Inv cs.pr.run₂ cs.scope cs.alloc cs.st₂ cs.fst₂
  /-- Core label-soundness relation between the two states -/
  rel : LabelSound.Rel cs.pr.lctx₁.labels cs.cells cs.st₁ cs.st₂
  /-- reference cells agree identically between the two Core states -/
  refAgree : RefAgree cs.cells cs.st₁ cs.st₂
  /-- both leakage contexts use the same callee labels -/
  hsl : cs.pr.lctx₁.labels = cs.pr.lctx₂.labels
  /-- first simulation run uses the first leakage context's Flat context -/
  ctx₁ : cs.pr.run₁.flat = cs.pr.lctx₁.ctx
  /-- second simulation run uses the second leakage context's Flat context -/
  ctx₂ : cs.pr.run₂.flat = cs.pr.lctx₂.ctx
  /-- both frames have the same stack data-block base address -/
  dataAddrEq : cs.fst₁.frame.dataAddr = cs.fst₂.frame.dataAddr
  /-- both runs have the same hidden return pointer address -/
  hiddenEq : cs.pr.run₁.hidden = cs.pr.run₂.hidden
  /-- both runs have the same reference target cells -/
  targetsEq : cs.pr.run₁.targets = cs.pr.run₂.targets
  /-- both runs share the same free-address predicate -/
  freeEq : cs.pr.run₁.free = cs.pr.run₂.free

/-- Public slots available at an expression entry, consisting of any hidden return pointer slot
and any memory destination base slot. -/
@[simp, expose]
public def ctPub (scope : Lower.Scope) (dest : Dest) : SlotSet :=
  SlotSet.or
    (match scope.result with
    | .hidden _ => .ofSlot scope.hiddenSlot
    | _ => fun _ => False)
    (.ofDest dest)

/-- A `Reaches` proof in `cs.pr.run₁.flat` transfers to `cs.pr.lctx₁.ctx`. -/
public theorem CtInv.reach₁ {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64} (ct : CtInv cs)
    (h : Reaches cs.pr.run₁.flat stmt a b) : Reaches cs.pr.lctx₁.ctx stmt a b :=
  Reaches.of_ctx ct.ctx₁ h

/-- A `Reaches` proof in `cs.pr.run₂.flat` transfers to `cs.pr.lctx₂.ctx`. -/
public theorem CtInv.reach₂ {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64} (ct : CtInv cs)
    (h : Reaches cs.pr.run₂.flat stmt a b) : Reaches cs.pr.lctx₂.ctx stmt a b :=
  Reaches.of_ctx ct.ctx₂ h

/-- A `Reaches` proof in `cs.pr.lctx₁.ctx` transfers back to `cs.pr.run₁.flat`. -/
public theorem CtInv.unreach₁ {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64}
    (ct : CtInv cs) (h : Reaches cs.pr.lctx₁.ctx stmt a b) : Reaches cs.pr.run₁.flat stmt a b :=
  Reaches.of_ctx ct.ctx₁.symm h

/-- A `Reaches` proof in `cs.pr.lctx₂.ctx` transfers back to `cs.pr.run₂.flat`. -/
public theorem CtInv.unreach₂ {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64}
    (ct : CtInv cs) (h : Reaches cs.pr.lctx₂.ctx stmt a b) : Reaches cs.pr.run₂.flat stmt a b :=
  Reaches.of_ctx ct.ctx₂.symm h

/-- Both runs have the same list of cell locations for `cs.scope`. -/
public theorem CtInv.cellsOf_eq {cs : CtState} (ct : CtInv cs) :
    cellsOf cs.pr.run₁ cs.scope = cellsOf cs.pr.run₂ cs.scope := by
  have hda : cs.pr.run₁.dataAddr = cs.pr.run₂.dataAddr := by
    rw [← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
  simp only [cellsOf, hda, ct.targetsEq]

/-- Both runs map Core paths to identical memory homes in `cs.scope`. -/
public theorem CtInv.homeIn_eq {cs : CtState} (ct : CtInv cs) :
    homeIn cs.pr.run₁ cs.scope = homeIn cs.pr.run₂ cs.scope := by
  funext p
  simp only [homeIn, ct.cellsOf_eq]

/-- `CtInv` is preserved across a single `.tick 1` step. -/
public theorem CtInv.tick {cs : CtState} (ct : CtInv cs) : CtInv cs.tick :=
  { ct with
    inv₁ := ct.inv₁.tick, inv₂ := ct.inv₂.tick, rel := ct.rel.tick }

/-- `CtInv` is preserved across fresh-slot-only transitions and allocator growth. -/
public theorem CtInv.ofFresh {cs : CtState} {a₁ : Alloc} {fst₁' fst₂' : Flat.State 64}
    (ct : CtInv cs) (hg : Alloc.Grows cs.alloc a₁)
    (hof : OnlyFresh cs.alloc cs.fst₁ fst₁' ∧ OnlyFresh cs.alloc cs.fst₂ fst₂') :
    CtInv (cs.withFresh a₁ fst₁' fst₂') :=
  { ct with
    inv₁ := (hof.1.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg)
    inv₂ := (hof.2.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg)
    dataAddrEq := hof.1.dataAddr.trans (ct.dataAddrEq.trans hof.2.dataAddr.symm) }

/-- `ctPub scope dest` is bounded by `alloc.nextSlot`. -/
public theorem ctPub_bounded {run : Run .w64} {scope : Lower.Scope} {alloc : Alloc} {dest : Dest}
    {fst₁ fst₂ : Flat.State 64} (h : Allocated run scope alloc ∧ DestAgree alloc dest fst₁ fst₂) :
    (ctPub scope dest).Bounded alloc.nextSlot := by
  intro k hk
  refine hk.elim (fun hhid => ?_) (h.2.bounded k)
  cases hres : scope.result <;> simp [hres] at hhid
  subst hhid
  exact h.1.hidden _ (by simp [hiddenSlots, hres])

/-- `CtInv` together with `DestAgree` yields `FrameAgree (ctPub cs.scope dest)`. -/
public theorem CtInv.frameAgree {cs : CtState} {dest : Dest} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst₁ cs.fst₂) :
    FrameAgree (ctPub cs.scope dest) cs.fst₁ cs.fst₂ := by
  refine FrameAgree.or ⟨ct.dataAddrEq, fun k hk => ?_⟩ (hd.frameAgree ct.dataAddrEq)
  cases hres : cs.scope.result <;> simp [hres] at hk
  subst hk
  have hm : cs.scope.hiddenSlot ∈ hiddenSlots cs.scope := by simp [hiddenSlots, hres]
  rw [ct.inv₁.hidden _ hm, ct.inv₂.hidden _ hm, ct.hiddenEq]

end Millipede.LowerCt

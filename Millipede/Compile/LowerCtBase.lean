module

public import Millipede.Compile.LowerCtCheck
public import Millipede.Compile.LowerSim

/-!
# Base abstractions and `SafeFlat` information-flow logic for constant-time lowering

Provides the shared predicates, relational combinators, and primitive safety lemmas used by
`Millipede.Compile.LowerCtAtoms`, `Millipede.Compile.LowerCtExpr`, and `Millipede.Compile.LowerCt`
to prove that lowering preserves constant-time leakage traces.

The module is organized into five layers:
- `retryLetTree_ok` proves soundness of the retry-tree helper used by `ctLowerOk` and `ctLowerFnOk`,
  which (alongside `FlatCalleesLeak`) are defined in `Millipede.Compile.LowerCtCheck` and
  re-exported here.
- `SameLeak` and its sequencing, branch, and loop combinators compose relational leakage equality.
- `SafeFlatBr`, `flatSafe`, and `flatSafe_sound` establish semantic information-flow safety for
  straight-line and structured Flat code.
- `safe_canonOf` through `safe_resultCodeOf` prove `SafeFlat` for every lowering helper in
  `Millipede.Compile.Lower`.
- `PairRuns`, `DestAgree`, and `CtInv` bundle the paired simulation and label invariants threaded
  through expression and function lowering proofs.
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
private theorem grows_wordToBytes' {wb size dst off : Nat} {word : Flat.Operand} {a a' : Alloc}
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
  CtSound.ctCheck_implies_check h

/-- A successful `LabelCheck.ctCheck` outside a loop has `exit = false`. -/
public theorem ctCheck_exit_false' {scope : LabelCheck.Scope} {cells : List LabelCheck.Cell}
    {e : Exp} {out : Out} (h : LabelCheck.ctCheck scope cells false e = .ok out) :
    out.exit = false :=
  CtSound.ctCheck_exit_false scope cells e out h

/-! ## Extra constant-time checks for lowering -/

/-- If `unbind r = .ok o`, then `r = .ok o`. -/
public theorem unbind_ok {α : Type} {r : Result α} {o : α} (h : unbind r = .ok o) : r = .ok o := by
  cases r with
  | ok _ => simpa [unbind] using h
  | error e =>
    cases e with
    | refuse _ => simp [unbind] at h
    | raise i _ _ => cases i <;> simp [unbind, LabelCheck.refuse] at h

/-- If `retryBody` succeeds, `f` succeeds at `retryLetTree`. The proof proceeds by structural
induction on the retry fuel `n`. -/
public theorem retryLetTree_ok {f : LabelTree → Result Out} {n : Nat} {t : LabelTree} {o : Out}
    (h : retryBody f n t = .ok o) : f (retryLetTree f n t) = .ok o := by
  induction n generalizing t with
  | zero => exact unbind_ok h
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

/-! ## Leakage equivalence `SameLeak` and combinators -/

/-- Two Flat runs of `stmt` emit the same defined leakage trace at some pair of fuels. -/
@[expose]
public def SameLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt) (fst₁ fst₂ : Flat.State 64) :
    Prop :=
  ∃ f₁ f₂,
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂ ∧
      (Flat.Stmt.leak lctx₁ f₁ stmt fst₁).isSome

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

/-- Stripping one known normal-reaching prefix from `Reaches` on a sequence yields `Reaches` on
the tail. -/
public theorem Reaches.seq_tail {ctx : Flat.Ctx 64} {first second : Flat.Stmt}
    {st mid out : Flat.State 64} (h : Reaches ctx (.seq first second) st out)
    (r : Reaches ctx first st mid) : Reaches ctx second mid out := by
  obtain ⟨m, r₁, r₂⟩ := Reaches.seq_inv h
  rwa [reaches_det rfl r₁ r] at r₂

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
public theorem SameLeak.leak_eq {f₁ f₂ lctx₁ lctx₂ stmt fst₁ fst₂}
    (h : SameLeak lctx₁ lctx₂ stmt fst₁ fst₂) (hdef₁ : (Flat.Stmt.leak lctx₁ f₁ stmt fst₁).isSome)
    (hdef₂ : (Flat.Stmt.leak lctx₂ f₂ stmt fst₂).isSome) :
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂ := by
  obtain ⟨g₁, g₂, htr⟩ := h
  have hdef₂' : (Flat.Stmt.leak lctx₂ g₂ stmt fst₂).isSome := by
    rw [← htr.1]
    exact htr.2
  calc
    Flat.Stmt.leak lctx₁ f₁ stmt fst₁ = Flat.Stmt.leak lctx₁ (max f₁ g₁) stmt fst₁ :=
      (Flat.Stmt.leak_fuel_le (Nat.le_max_left f₁ g₁) hdef₁).symm
    _ = Flat.Stmt.leak lctx₁ g₁ stmt fst₁ := Flat.Stmt.leak_fuel_le (Nat.le_max_right f₁ g₁) htr.2
    _ = Flat.Stmt.leak lctx₂ g₂ stmt fst₂ := htr.1
    _ = Flat.Stmt.leak lctx₂ (max g₂ f₂) stmt fst₂ :=
      (Flat.Stmt.leak_fuel_le (Nat.le_max_left g₂ f₂) hdef₂').symm
    _ = Flat.Stmt.leak lctx₂ f₂ stmt fst₂ := Flat.Stmt.leak_fuel_le (Nat.le_max_right g₂ f₂) hdef₂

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
  exact ⟨f₁, f₂, by simpa only [leak_addCost] using htr.1, by simpa only [leak_addCost] using htr.2⟩

/-- One `Flat.exec` and two defined `Stmt.leak` calls preserve their values at their common
maximum fuel. -/
private theorem exec_leak_pair {lctx : Flat.LeakCtx 64} {f₁ f₂ f₃ s₁ s₂ st mid}
    (hne : Flat.exec lctx.ctx f₁ s₁ st ≠ .outOfFuel) (hdef₁ : (Flat.Stmt.leak lctx f₂ s₁ st).isSome)
    (hdef₂ : (Flat.Stmt.leak lctx f₃ s₂ mid).isSome) :
    let m := max f₁ (max f₂ f₃)
    Flat.exec lctx.ctx m s₁ st = Flat.exec lctx.ctx f₁ s₁ st ∧
      Flat.Stmt.leak lctx m s₁ st = Flat.Stmt.leak lctx f₂ s₁ st ∧
      Flat.Stmt.leak lctx m s₂ mid = Flat.Stmt.leak lctx f₃ s₂ mid :=
  ⟨Flat.exec_fuel_le (Nat.le_max_left _ _) hne,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hdef₁,
    Flat.Stmt.leak_fuel_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hdef₂⟩

/-- `SameLeak` composes sequentially when the first statement terminates normally on both runs. -/
public theorem SameLeak.seq_normal {lctx₁ lctx₂ : Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ : Flat.State 64} (ha : StepSameLeak lctx₁ lctx₂ first fst₁ fst₂ mid₁ mid₂)
    (hb : SameLeak lctx₁ lctx₂ second mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨f₁, er₁⟩ := ha.reach₁
  obtain ⟨f₂, er₂⟩ := ha.reach₂
  obtain ⟨fa₁, fa₂, hta⟩ := ha.sameLeak
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  obtain ⟨ta, hta₁⟩ := Option.isSome_iff_exists.1 hta.2
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.2
  have hta₂ : Flat.Stmt.leak lctx₂ fa₂ first fst₂ = some ta := hta.1.symm.trans hta₁
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ second mid₂ = some tb := htb.1.symm.trans htb₁
  obtain ⟨e₁, l₁, l₁'⟩ := exec_leak_pair (ne_outOfFuel_of_eq er₁ nofun) hta.2 htb.2
  obtain ⟨e₂, l₂, l₂'⟩ :=
    exec_leak_pair (ne_outOfFuel_of_eq er₂ nofun) (Option.isSome_iff_exists.2 ⟨_, hta₂⟩)
      (Option.isSome_iff_exists.2 ⟨_, htb₂⟩)
  exact
    ⟨max f₁ (max fa₁ fb₁) + 1, max f₂ (max fa₂ fb₂) + 1, by
      simp [Flat.Stmt.leak, e₁, er₁, e₂, er₂, l₁, l₂, l₁', l₂', hta₁, hta₂, htb₁, htb₂], by
      simp [Flat.Stmt.leak, e₁, er₁, l₁, l₁', hta₁, htb₁]⟩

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

/-- Sequential composition of two `StepSameLeak` steps into one `.seq` step. -/
public theorem StepSameLeak.trans {lctx₁ lctx₂ : Flat.LeakCtx 64} {s₁ s₂ : Flat.Stmt}
    {a₁ a₂ b₁ b₂ c₁ c₂ : Flat.State 64} (h₁ : StepSameLeak lctx₁ lctx₂ s₁ a₁ a₂ b₁ b₂)
    (h₂ : StepSameLeak lctx₁ lctx₂ s₂ b₁ b₂ c₁ c₂) :
    StepSameLeak lctx₁ lctx₂ (.seq s₁ s₂) a₁ a₂ c₁ c₂ :=
  ⟨h₁.reach₁.seq h₂.reach₁, h₁.reach₂.seq h₂.reach₂, SameLeak.seq_normal h₁ h₂.sameLeak⟩

/-- A single `.tick 1` instruction forms a `StepSameLeak`. -/
public theorem StepSameLeak.tick {lctx₁ lctx₂ : Flat.LeakCtx 64} {fst₁ fst₂ : Flat.State 64} :
    StepSameLeak lctx₁ lctx₂ (.tick 1) fst₁ fst₂ { fst₁ with cost := fst₁.cost + 1 }
      { fst₂ with cost := fst₂.cost + 1 } :=
  ⟨Reaches.tick _ 1, Reaches.tick _ 1, ⟨1, 1, rfl, rfl⟩⟩

/-- Relational tail Hoare judgment: whenever two runs of `stmt` from `(fst₁, fst₂)` reach
`(final₁, final₂)`, they emit identical leakage traces. -/
@[expose]
public def CtTail (lctx₁ lctx₂ : Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst₁ fst₂ final₁ final₂ : Flat.State 64) : Prop :=
  PairReaches lctx₁.ctx lctx₂.ctx stmt fst₁ fst₂ final₁ final₂ → SameLeak lctx₁ lctx₂ stmt fst₁ fst₂

/-- Prepending a `StepSameLeak` prefix lifts `CtTail` across `.seq`. -/
public theorem CtTail.seq_step {lctx₁ lctx₂ : Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst₁ fst₂ mid₁ mid₂ final₁ final₂ : Flat.State 64}
    (ha : StepSameLeak lctx₁ lctx₂ first fst₁ fst₂ mid₁ mid₂)
    (hb : CtTail lctx₁ lctx₂ second mid₁ mid₂ final₁ final₂) :
    CtTail lctx₁ lctx₂ (.seq first second) fst₁ fst₂ final₁ final₂ := fun hr =>
  SameLeak.seq_tail ha hr hb

/-- Prepending `.tick 1` lifts `CtTail` across `.seq (.tick 1) body`. -/
public theorem CtTail.withTick {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ final₁ final₂ : Flat.State 64}
    (hb :
      CtTail lctx₁ lctx₂ body { fst₁ with cost := fst₁.cost + 1 }
        { fst₂ with cost := fst₂.cost + 1 } final₁ final₂) :
    CtTail lctx₁ lctx₂ (.seq (.tick 1) body) fst₁ fst₂ final₁ final₂ :=
  CtTail.seq_step StepSameLeak.tick hb

/-- Whether a Flat outcome exits a sequence early via a branch or return. -/
@[expose]
public def IsSeqStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ d s', o = .branch d s') ∨ (∃ vs s', o = .ret vs s')

/-- Whether a Flat outcome exits a loop iteration via normal fallthrough, an outward branch, or a
return. -/
@[expose]
public def IsLoopStop {w : Nat} (o : Flat.Outcome w) : Prop :=
  (∃ s', o = .normal s') ∨ (∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')

/-- `SameLeak` holds on a sequence whose first statement stops early on both runs. -/
public theorem SameLeak.seq_stop {lctx₁ lctx₂ first second fst₁ fst₂}
    (hstop :
      (∃ f, IsSeqStop (Flat.exec lctx₁.ctx f first fst₁)) ∧
        ∃ f, IsSeqStop (Flat.exec lctx₂.ctx f first fst₂))
    (ha : SameLeak lctx₁ lctx₂ first fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨f₁, s₁⟩ := hstop.1
  obtain ⟨f₂, s₂⟩ := hstop.2
  obtain ⟨fa₁, fa₂, hta⟩ := ha
  obtain ⟨ta, hta₁⟩ := Option.isSome_iff_exists.1 hta.2
  have hta₂ : Flat.Stmt.leak lctx₂ fa₂ first fst₂ = some ta := hta.1.symm.trans hta₁
  have step :
    ∀ {lctx : Flat.LeakCtx 64} {f fa fst},
      IsSeqStop (Flat.exec lctx.ctx f first fst) →
        Flat.Stmt.leak lctx fa first fst = some ta →
        Flat.Stmt.leak lctx (max f fa + 1) (.seq first second) fst = some ta :=
    fun {_ f fa _} hs hl => by
    rcases hs with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left f fa) (ne_outOfFuel_of_eq e nofun),
        e, Flat.Stmt.leak_fuel_le (Nat.le_max_right f fa) (Option.isSome_iff_exists.2 ⟨_, hl⟩), hl]
  exact ⟨max f₁ fa₁ + 1, max f₂ fa₂ + 1, by rw [step s₁ hta₁, step s₂ hta₂], by simp [step s₁ hta₁]⟩

/-- Prepending a single `.tick 1` statement preserves `SameLeak`. -/
public theorem SameLeak.tick_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64}
    (h :
      SameLeak lctx₁ lctx₂ stmt { fst₁ with cost := fst₁.cost + 1 }
        { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ (.seq (.tick 1) stmt) fst₁ fst₂ :=
  SameLeak.seq_normal StepSameLeak.tick h

/-- Prepending a `.mov` statement preserves `SameLeak`. -/
public theorem SameLeak.mov_seq {lctx₁ lctx₂ : Flat.LeakCtx 64} {dst : Nat} {src : Flat.Operand}
    {rest : Flat.Stmt} {fst₁ fst₂ : Flat.State 64}
    (h :
      SameLeak lctx₁ lctx₂ rest { fst₁ with frame := fst₁.frame.set dst (src.eval fst₁.frame) }
        { fst₂ with frame := fst₂.frame.set dst (src.eval fst₂.frame) }) :
    SameLeak lctx₁ lctx₂ (.seq (.mov dst src) rest) fst₁ fst₂ :=
  SameLeak.seq_normal ⟨Reaches.mov _ _ _, Reaches.mov _ _ _, ⟨1, 1, rfl, rfl⟩⟩ h

/-- Prepending a fixed-latency `.bin` statement preserves `SameLeak`. -/
public theorem SameLeak.bin_nvl_seq {lctx₁ lctx₂ dst op lhs rhs rest fst₁ fst₂}
    (hnvl : op.isVarLatency = false)
    (h :
      SameLeak lctx₁ lctx₂ rest
        { fst₁ with
          frame := fst₁.frame.set dst (op.eval (lhs.eval fst₁.frame) (rhs.eval fst₁.frame)) }
        { fst₂ with
          frame := fst₂.frame.set dst (op.eval (lhs.eval fst₂.frame) (rhs.eval fst₂.frame)) }) :
    SameLeak lctx₁ lctx₂ (.seq (.bin dst op lhs rhs) rest) fst₁ fst₂ :=
  SameLeak.seq_normal
    ⟨Reaches.bin fst₁ dst op lhs rhs, Reaches.bin fst₂ dst op lhs rhs,
      ⟨1, 1, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl], by
        simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl]⟩⟩
    h

/-- `SameLeak` holds on `.ite` when both runs take the true branch. -/
public theorem SameLeak.ite_true {lctx₁ lctx₂ cond thenBr elseBr fst₁ fst₂}
    (hz₁ : cond.eval fst₁.frame ≠ 0) (hz₂ : cond.eval fst₂.frame ≠ 0)
    (ht : SameLeak lctx₁ lctx₂ thenBr fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := ht
  refine ⟨f₁ + 1, f₂ + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz₁,
      show cond.eval fst₂.frame ≠ 0#64 from hz₂, htr.1]
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame ≠ 0#64 from hz₁, htr.2]

/-- `SameLeak` holds on `.ite` when both runs take the false branch. -/
public theorem SameLeak.ite_false {lctx₁ lctx₂ cond thenBr elseBr fst₁ fst₂}
    (hz₁ : cond.eval fst₁.frame = 0) (hz₂ : cond.eval fst₂.frame = 0)
    (he : SameLeak lctx₁ lctx₂ elseBr fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.ite cond thenBr elseBr) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := he
  refine ⟨f₁ + 1, f₂ + 1, ?_, ?_⟩
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz₁,
      show cond.eval fst₂.frame = 0#64 from hz₂, htr.1]
  · simp [Flat.Stmt.leak, show cond.eval fst₁.frame = 0#64 from hz₁, htr.2]

/-- Wrapping a statement inside `.block` preserves `SameLeak`. -/
public theorem SameLeak.block {lctx₁ lctx₂ : Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst₁ fst₂ : Flat.State 64} (h : SameLeak lctx₁ lctx₂ body fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ (.block body) fst₁ fst₂ := by
  obtain ⟨f₁, f₂, htr⟩ := h
  exact ⟨f₁ + 1, f₂ + 1, htr.1, htr.2⟩

/-- A `.loop` preserves `SameLeak` across one continuing iteration that takes `branch 0`. -/
public theorem SameLeak.loop_step {lctx₁ lctx₂ body fst₁ fst₂ mid₁ mid₂}
    (hc :
      (∃ f, Flat.exec lctx₁.ctx f body fst₁ = .branch 0 mid₁) ∧
        ∃ f, Flat.exec lctx₂.ctx f body fst₂ = .branch 0 mid₂)
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂)
    (hrest : SameLeak lctx₁ lctx₂ (.loop body) mid₁ mid₂) :
    SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨f₁, e₁⟩ := hc.1
  obtain ⟨f₂, e₂⟩ := hc.2
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  obtain ⟨fr₁, fr₂, htr⟩ := hrest
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.2
  obtain ⟨tr, htr₁⟩ := Option.isSome_iff_exists.1 htr.2
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ body fst₂ = some tb := htb.1.symm.trans htb₁
  have htr₂ : Flat.Stmt.leak lctx₂ fr₂ (.loop body) mid₂ = some tr := htr.1.symm.trans htr₁
  obtain ⟨pe₁, pl₁, pl₁'⟩ := exec_leak_pair (ne_outOfFuel_of_eq e₁ nofun) htb.2 htr.2
  obtain ⟨pe₂, pl₂, pl₂'⟩ :=
    exec_leak_pair (ne_outOfFuel_of_eq e₂ nofun) (Option.isSome_iff_exists.2 ⟨_, htb₂⟩)
      (Option.isSome_iff_exists.2 ⟨_, htr₂⟩)
  exact
    ⟨max f₁ (max fb₁ fr₁) + 1, max f₂ (max fb₂ fr₂) + 1, by
      simp [Flat.Stmt.leak, pe₁, e₁, pe₂, e₂, pl₁, pl₂, pl₁', pl₂', htb₁, htb₂, htr₁, htr₂], by
      simp [Flat.Stmt.leak, pe₁, e₁, pl₁, pl₁', htb₁, htr₁]⟩

/-- A `.loop` preserves `SameLeak` when both iterations end with a loop-stopping outcome. -/
public theorem SameLeak.loop_stop {lctx₁ lctx₂ body fst₁ fst₂}
    (hstop :
      (∃ f, IsLoopStop (Flat.exec lctx₁.ctx f body fst₁)) ∧
        ∃ f, IsLoopStop (Flat.exec lctx₂.ctx f body fst₂))
    (hb : SameLeak lctx₁ lctx₂ body fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.loop body) fst₁ fst₂ := by
  obtain ⟨f₁, s₁⟩ := hstop.1
  obtain ⟨f₂, s₂⟩ := hstop.2
  obtain ⟨fb₁, fb₂, htb⟩ := hb
  obtain ⟨tb, htb₁⟩ := Option.isSome_iff_exists.1 htb.2
  have htb₂ : Flat.Stmt.leak lctx₂ fb₂ body fst₂ = some tb := htb.1.symm.trans htb₁
  have step :
    ∀ {lctx : Flat.LeakCtx 64} {f fb fst},
      IsLoopStop (Flat.exec lctx.ctx f body fst) →
        Flat.Stmt.leak lctx fb body fst = some tb →
        Flat.Stmt.leak lctx (max f fb + 1) (.loop body) fst = some tb :=
    fun {_ f fb _} hs hl => by
    rcases hs with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
      simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left f fb) (ne_outOfFuel_of_eq e nofun),
        e, Flat.Stmt.leak_fuel_le (Nat.le_max_right f fb) (Option.isSome_iff_exists.2 ⟨_, hl⟩), hl]
  exact ⟨max f₁ fb₁ + 1, max f₂ fb₂ + 1, by rw [step s₁ htb₁, step s₂ htb₂], by simp [step s₁ htb₁]⟩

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
private theorem SlotSet.le_set_of_ge {p : SlotSet} {n k : Nat} {P : Prop} (hb : p.Bounded n)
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
@[simp]
private def flatPost (pub : SlotSet) : Flat.Stmt → SlotSet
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
@[simp]
private def flatSafe (pub : SlotSet) (brs : Nat → SlotSet) : Flat.Stmt → Prop
  | .skip | .tick _ | .ret _ | .frameAddr .. | .mov .. => True
  | .br d => pub.Le (brs d)
  | .bin _ op lhs rhs => op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs
  | .load _ _ base _ | .store _ base _ _ => Operand.readsIn pub base
  | .seq a b => flatSafe pub brs a ∧ flatSafe (flatPost pub a) brs b
  | .ite cond t e => Operand.readsIn pub cond ∧ flatSafe pub brs t ∧ flatSafe pub brs e
  | .block _ | .loop _ | .call .. | .syscall .. => False

/-- Applying `SafeFlatBr` to two reaching runs yields `SameLeak` and post-state `FrameAgree`. -/
public theorem SafeFlatBr.reaches {pub post brs stmt lctx₁ lctx₂ fst₁ fst₂ fst₁' fst₂'}
    (hs : SafeFlatBr pub brs stmt post) (hag : FrameAgree pub fst₁ fst₂)
    (hr : PairReaches lctx₁.ctx lctx₂.ctx stmt fst₁ fst₂ fst₁' fst₂') :
    SameLeak lctx₁ lctx₂ stmt fst₁ fst₂ ∧ FrameAgree post fst₁' fst₂' := by
  obtain ⟨sl, oa⟩ :=
    hs.sound hag hr.run₁.choose_spec (by simp) (by simp) hr.run₂.choose_spec (by simp) (by simp)
  exact ⟨sl, oa.1⟩

/-- Any `SafeFlat` statement leaves the external world unchanged when it reaches a normal state. -/
public theorem SafeFlat.reaches_world {pub post : SlotSet} {stmt : Flat.Stmt} {ctx : Flat.Ctx 64}
    {st st' : Flat.State 64} (hs : SafeFlat pub stmt post) (r : Reaches ctx stmt st st') :
    st'.world = st.world := by
  let lc : Flat.LeakCtx 64 := ⟨ctx, fun _ => none, fun _sym _w _ws _m => none⟩
  obtain ⟨_, oa⟩ :=
    hs.sound (lctx₁ := lc) (lctx₂ := lc) ⟨rfl, fun _ _ => rfl⟩ r.choose_spec (by simp) (by simp)
      r.choose_spec (by simp) (by simp)
  rcases oa with ⟨_, hw, _⟩
  exact hw

/-- Splitting a `SafeFlat` prefix off a sequence provides `FrameAgree post` on the intermediate
states for the tail. -/
public theorem SameLeak.seq_safe {pub post first second lctx₁ lctx₂ fst₁ fst₂ fst₁' fst₂'}
    (ha : SafeFlat pub first post) (hag : FrameAgree pub fst₁ fst₂)
    (hr : PairReaches lctx₁.ctx lctx₂.ctx (.seq first second) fst₁ fst₂ fst₁' fst₂')
    (hb :
      ∀ m₁ m₂,
        PairReaches lctx₁.ctx lctx₂.ctx first fst₁ fst₂ m₁ m₂ →
          FrameAgree post m₁ m₂ →
          PairReaches lctx₁.ctx lctx₂.ctx second m₁ m₂ fst₁' fst₂' →
          SameLeak lctx₁ lctx₂ second m₁ m₂) :
    SameLeak lctx₁ lctx₂ (.seq first second) fst₁ fst₂ := by
  obtain ⟨m₁, rm₁, rb₁⟩ := Reaches.seq_inv hr.run₁
  obtain ⟨m₂, rm₂, rb₂⟩ := Reaches.seq_inv hr.run₂
  obtain ⟨sl, hag'⟩ := ha.reaches hag ⟨rm₁, rm₂⟩
  exact SameLeak.seq_normal ⟨rm₁, rm₂, sl⟩ (hb m₁ m₂ ⟨rm₁, rm₂⟩ hag' ⟨rb₁, rb₂⟩)

/-- A `SafeFlat` statement with matching `FrameAgree pub` pre-states satisfies `CtTail`. -/
public theorem CtTail.of_safeFlat {pub post lctx₁ lctx₂ stmt fst₁ fst₂ final₁ final₂}
    (hs : SafeFlat pub stmt post) (hag : FrameAgree pub fst₁ fst₂) :
    CtTail lctx₁ lctx₂ stmt fst₁ fst₂ final₁ final₂ := fun hr => (hs.reaches hag hr).1

/-- Prepending a `SafeFlat` prefix to a `CtTail` threads `FrameAgree post` into the continuation. -/
public theorem CtTail.seq_safe {pub post lctx₁ lctx₂ first second fst₁ fst₂ final₁ final₂}
    (ha : SafeFlat pub first post) (hag : FrameAgree pub fst₁ fst₂)
    (hb :
      ∀ m₁ m₂,
        PairReaches lctx₁.ctx lctx₂.ctx first fst₁ fst₂ m₁ m₂ →
          FrameAgree post m₁ m₂ → CtTail lctx₁ lctx₂ second m₁ m₂ final₁ final₂) :
    CtTail lctx₁ lctx₂ (.seq first second) fst₁ fst₂ final₁ final₂ := fun hr =>
  SameLeak.seq_safe ha hag hr hb

/-- `SafeFlatBr` is monotone under strengthening the precondition and weakening the postcondition
and branch invariants. -/
public theorem SafeFlatBr.weaken {pub pub' post post' brs brs' stmt}
    (hs : SafeFlatBr pub' brs' stmt post') (hpre : pub.Le pub') (hbr : ∀ d, (brs' d).Le (brs d))
    (hpost : post'.Le post) : SafeFlatBr pub brs stmt post := by
  refine ⟨fun hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨sl, oa⟩ := hs.sound (hag.mono hpre) e₁ hne₁ hns₁ e₂ hne₂ hns₂
  refine ⟨sl, ?_⟩
  cases ‹Flat.Outcome 64› <;> cases ‹Flat.Outcome 64› <;>
    first
    | exact False.elim oa
    | exact ⟨oa.1.mono hpost, oa.2⟩
    | exact ⟨oa.1, oa.2.1.mono (hbr _), oa.2.2⟩
    | exact oa

/-- `SafeFlatBr` is monotone in its postcondition. -/
public theorem SafeFlatBr.weaken_post {pub post post' : SlotSet} {brs : Nat → SlotSet}
    {stmt : Flat.Stmt} (hle : post'.Le post) (h : SafeFlatBr pub brs stmt post') :
    SafeFlatBr pub brs stmt post :=
  h.weaken (fun _ h => h) (fun _ _ h => h) hle

/-- Dropping a fresh slot update above `pub`'s bound preserves `SafeFlat`. -/
public theorem SafeFlatBr.drop_noBr {pub stmt n k P} (hs : SafeFlat pub stmt (pub.set k P))
    (hb : pub.Bounded n) (hle : n ≤ k) : SafeFlat pub stmt pub :=
  hs.weaken_post (SlotSet.le_set_of_ge hb hle)

/-- Dropping an added slot `k` from the postcondition preserves `SafeFlatBr`. -/
public theorem SafeFlatBr.drop_add {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    {k : Nat} (hs : SafeFlatBr pub brs stmt (post.add k)) : SafeFlatBr pub brs stmt post :=
  hs.weaken_post (SlotSet.le_add k)

/-- Equal initial worlds preserve `OutcomeAgree`. -/
private theorem OutcomeAgree.of_worlds {post brs w₁ w₁' w₂ w₂' o₁ o₂} (hw₁ : w₁' = w₁)
    (hw₂ : w₂' = w₂) (h : OutcomeAgree post brs w₁' w₂' o₁ o₂) :
    OutcomeAgree post brs w₁ w₂ o₁ o₂ := by
  rw [hw₁, hw₂] at h
  exact h

/-- Sequential composition for `SafeFlatBr`. -/
public theorem SafeFlatBr.seq {pub mid post : SlotSet} {brs : Nat → SlotSet}
    {first second : Flat.Stmt} (ha : SafeFlatBr pub brs first mid)
    (hb : SafeFlatBr mid brs second post) : SafeFlatBr pub brs (.seq first second) post := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨f₁, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨f₂, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec] at e₁ e₂
  cases ea₁ : Flat.exec lctx₁.ctx f₁ first fst₁ <;>
    try exact absurd (by simpa [ea₁] using e₁.symm) hne₁
  all_goals try exact absurd (by simpa [ea₁] using e₁.symm) hns₁
  all_goals
    cases ea₂ : Flat.exec lctx₂.ctx f₂ first fst₂ <;>
      try exact absurd (by simpa [ea₂] using e₂.symm) hne₂
    all_goals try exact absurd (by simpa [ea₂] using e₂.symm) hns₂
    all_goals
      rw [ea₁] at e₁
      rw [ea₂] at e₂
      obtain ⟨pa, oa⟩ := ha.sound hag ea₁ (by simp) (by simp) ea₂ (by simp) (by simp)
      first
      | exact False.elim oa
      | ( obtain ⟨pb, ob⟩ := hb.sound oa.1 e₁ hne₁ hns₁ e₂ hne₂ hns₂
          exact ⟨SameLeak.seq_normal ⟨⟨_, ea₁⟩, ⟨_, ea₂⟩, pa⟩ pb, ob.of_worlds oa.2.1 oa.2.2⟩)
      | ( subst e₁ e₂
          exact ⟨SameLeak.seq_stop ⟨⟨_, .inl ⟨_, _, ea₁⟩⟩, ⟨_, .inl ⟨_, _, ea₂⟩⟩⟩ pa, oa⟩)
      | ( subst e₁ e₂
          exact ⟨SameLeak.seq_stop ⟨⟨_, .inr ⟨_, _, ea₁⟩⟩, ⟨_, .inr ⟨_, _, ea₂⟩⟩⟩ pa, oa⟩)

/-- Conditional branch rule for `SafeFlatBr` on a public condition operand. -/
public theorem SafeFlatBr.ite {pub post brs cond thenBr elseBr} (hc : Operand.readsIn pub cond)
    (ht : SafeFlatBr pub brs thenBr post) (he : SafeFlatBr pub brs elseBr post) :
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
    obtain ⟨pe, oe⟩ := he.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_false hz hz₂ pe, oe⟩
  · have hz₂ : cond.eval fst₂.frame ≠ 0 := by rwa [← hce]
    simp only [hz, ↓reduceIte] at e₁
    simp only [hz₂, ↓reduceIte] at e₂
    obtain ⟨pt, ot⟩ := ht.sound hag e₁ hne₁ hns₁ e₂ hne₂ hns₂
    exact ⟨SameLeak.ite_true hz hz₂ pt, ot⟩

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
  cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ <;>
    try exact absurd (by simpa [eb₁] using e₁.symm) hne₁
  all_goals try exact absurd (by simpa [eb₁] using e₁.symm) hns₁
  all_goals
    cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ <;>
      try exact absurd (by simpa [eb₂] using e₂.symm) hne₂
    all_goals try exact absurd (by simpa [eb₂] using e₂.symm) hns₂
    all_goals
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
          cases d₁ <;>
            ( subst e₁ e₂
              first
              | exact ⟨pb.block, hd, hw.1, hw.2⟩
              | exact ⟨pb.block, rfl, hd, hw.1, hw.2⟩))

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
    cases eb₁ : Flat.exec lctx₁.ctx f₁ body fst₁ <;>
      try exact absurd (by simpa [eb₁] using e₁.symm) hne₁
    all_goals try exact absurd (by simpa [eb₁] using e₁.symm) hns₁
    all_goals
      cases eb₂ : Flat.exec lctx₂.ctx f₂ body fst₂ <;>
        try exact absurd (by simpa [eb₂] using e₂.symm) hne₂
      all_goals try exact absurd (by simpa [eb₂] using e₂.symm) hns₂
      all_goals
        rw [eb₁] at e₁
        rw [eb₂] at e₂
        obtain ⟨pb, ob⟩ := hb.sound hag eb₁ (by simp) (by simp) eb₂ (by simp) (by simp)
        first
        | exact False.elim ob
        | ( subst e₁ e₂
            exact ⟨SameLeak.loop_stop ⟨⟨_, .inl ⟨_, eb₁⟩⟩, ⟨_, .inl ⟨_, eb₂⟩⟩⟩ pb, ob⟩)
        | ( subst e₁ e₂
            exact
              ⟨SameLeak.loop_stop ⟨⟨_, .inr (.inr ⟨_, _, eb₁⟩)⟩, ⟨_, .inr (.inr ⟨_, _, eb₂⟩)⟩⟩ pb,
                ob⟩)
        | ( obtain ⟨rfl, hd, hw⟩ := ob
            rename_i d₁ _ _
            cases d₁ with
            | zero =>
              obtain ⟨pl, ol⟩ := ih hd e₁ hne₁ hns₁ e₂ hne₂ hns₂
              exact ⟨SameLeak.loop_step ⟨⟨_, eb₁⟩, ⟨_, eb₂⟩⟩ pb pl, ol.of_worlds hw.1 hw.2⟩
            | succ _ =>
              subst e₁ e₂
              exact
                ⟨SameLeak.loop_stop ⟨⟨_, .inr (.inl ⟨_, _, eb₁⟩)⟩, ⟨_, .inr (.inl ⟨_, _, eb₂⟩)⟩⟩ pb,
                  rfl, hd, hw.1, hw.2⟩)

/-- Soundness of `flatSafe` on `.bin`. -/
private theorem flatSafe_bin {pub brs dst op lhs rhs}
    (hl : op.isVarLatency = true → Operand.readsIn pub lhs)
    (hr : op.isVarLatency = true → Operand.readsIn pub rhs) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (flatPost pub (.bin dst op lhs rhs)) := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ _ e₂ hne₂ _ => ?_⟩
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  subst e₁ e₂
  refine
    ⟨⟨1, 1, by
        by_cases hv : op.isVarLatency = true <;>
          simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv,
            fun h => Operand.eval_eq_of_readsIn (hl h) hag,
            fun h => Operand.eval_eq_of_readsIn (hr h) hag],
        by
        by_cases hv : op.isVarLatency = true <;> simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]⟩,
      hag.set_eq.mono fun k hk => ?_, rfl, rfl⟩
  by_cases h : k = dst <;> simp [h] at hk ⊢
  · rw [Operand.eval_eq_of_readsIn hk.1 hag, Operand.eval_eq_of_readsIn hk.2 hag]
  · exact hk

/-- Soundness of `flatSafe` on `.load`. -/
private theorem flatSafe_load {pub brs dst w base off} (hs : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.load dst w base off) (flatPost pub (.load dst w base off)) := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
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
      refine
        ⟨⟨1, 1, by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁, hr₂, Option.map_some]
            rw [Operand.eval_eq_of_readsIn hs hag], by
            simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁]⟩,
          hag.set_eq.mono fun k hk => by
            by_cases h : k = dst <;> simp [h] at hk ⊢
            exact hk,
          rfl, rfl⟩

/-- Soundness of `flatSafe` on `.store`. -/
private theorem flatSafe_store {pub brs w base off src} (hs : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.store w base off src) (flatPost pub (.store w base off src)) := by
  refine ⟨fun {lctx₁ lctx₂ _ _ fst₁ fst₂ _ _} hag e₁ hne₁ hns₁ e₂ hne₂ hns₂ => ?_⟩
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₁])
  obtain ⟨_, rfl⟩ := exec_pos (by rwa [e₂])
  simp only [Flat.exec, Flat.execSimple] at e₁ e₂
  cases hw₁ :
    storeWord fst₁.mem w.bytes (effectiveAddr (base.eval fst₁.frame) off) (src.eval fst₁.frame) with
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
      exact
        ⟨⟨1, 1, by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁, hw₂, Option.map_some]
            rw [Operand.eval_eq_of_readsIn hs hag], by
            simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁]⟩,
          hag, rfl, rfl⟩

/-- Soundness of the syntactic checker `flatSafe` with respect to `SafeFlatBr`. The proof
proceeds by structural recursion over `stmt`. -/
private theorem flatSafe_sound {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    (hs : flatSafe pub brs stmt) : SafeFlatBr pub brs stmt (flatPost pub stmt) := by
  cases stmt with
  | seq a b => exact (flatSafe_sound hs.1).seq (flatSafe_sound hs.2)
  | ite c t e =>
    exact
      SafeFlatBr.ite hs.1 ((flatSafe_sound hs.2.1).weaken_post fun _ h => h.1)
        ((flatSafe_sound hs.2.2).weaken_post fun _ h => h.2)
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
  | bin _d _op _l _r => exact flatSafe_bin (fun hv => (hs hv).1) (fun hv => (hs hv).2)
  | load _d _w _b _o => exact flatSafe_load hs
  | store _w _b _o _s => exact flatSafe_store hs

/-- `flatSafe` together with a postcondition implication implies `SafeFlatBr`. -/
private theorem SafeFlatBr.of_flat {pub post : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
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
private theorem SafeFlatBr.mov_pub {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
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
public theorem SafeFlatBr.bin_pub {pub brs dst op lhs rhs} (hl : Operand.readsIn pub lhs)
    (hr : Operand.readsIn pub rhs) : SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.add dst) :=
  SafeFlatBr.of_flat (fun _ => ⟨hl, hr⟩) fun k hk => by by_cases h : k = dst <;> simp_all

/-- A list of `pub`-invariant `SafeFlatBr` statements composes via `seqs`. -/
private theorem SafeFlatBr.seqs_inv {pub : SlotSet} {brs : Nat → SlotSet} {xs : List Flat.Stmt}
    (h : ∀ x ∈ xs, SafeFlatBr pub brs x pub) : SafeFlatBr pub brs (seqs xs) pub := by
  induction xs with
  | nil => exact .skip
  | cons x rest ih =>
    cases rest with
    | nil => exact h x (by simp)
    | cons y ys => exact .seq (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

/-- A head statement and a non-empty `seqs` tail compose under `SafeFlatBr`. -/
private theorem SafeFlatBr.seqs_cons_ne {pub mid post brs x xs} (hne : xs ≠ [])
    (hx : SafeFlatBr pub brs x mid) (hxs : SafeFlatBr mid brs (seqs xs) post) :
    SafeFlatBr pub brs (seqs (x :: xs)) post := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => exact .seq hx hxs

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

/-- Any memory base slot of `src` belongs to `pub`. -/
@[expose]
public def SrcPub (pub : SlotSet) (src : Src) : Prop :=
  ∀ a o, src = .mem a o → pub a

/-- Any memory base slot of `dest` belongs to `pub`. -/
@[expose]
public def DestPub (pub : SlotSet) (dest : Dest) : Prop :=
  ∀ b p, dest = .mem b p → pub b

/-- Per-element `SafeFlat` preservation lifts across `List.mapM` in `M`. -/
public theorem safe_mapM {α : Type} {pub alloc after f xs ws}
    (hb : pub.Bounded (alloc : Alloc).nextSlot)
    (hstep :
      ∀ (x : α) (a : Alloc) w (a' : Alloc),
        pub.Bounded a.nextSlot →
          (f : α → M Flat.Stmt) x a = .ok (w, a') → SafeFlat pub w pub ∧ a.nextSlot ≤ a'.nextSlot)
    (hmap : (xs : List α).mapM f alloc = .ok (ws, after)) : SafeFlat pub (seqs ws) pub := by
  induction xs generalizing alloc after ws with
  | nil =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using hmap)
    exact .skip
  | cons x xs ih =>
    rw [List.mapM_cons] at hmap
    obtain ⟨w, a₁, h1⟩ := mBind_ok hmap
    obtain ⟨ws', a₂, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    obtain ⟨hsw, hle⟩ := hstep x alloc w a₁ hb h1.1
    exact SafeFlatBr.seqs_cons hsw (ih (SlotSet.bounded_mono hb hle) h2.1)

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
    | exact (safe_canonOf _ d).drop_noBr hb (hd d (by simp))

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
public theorem safe_binCode {pub op ty t} (a b : Flat.Operand)
    (hl : LabelCheck.isVarLatencyOp op = true → Operand.readsIn pub a)
    (hr : LabelCheck.isVarLatencyOp op = true → Operand.readsIn pub b) :
    SafeFlat pub (Lower.binCode .w64 op ty t a b)
      (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) := by
  simp only [Lower.binCode]
  cases hbo : Lower.binOpOf .w64 op ty with
  | mk fop
    opt =>
    have hb1 :
      SafeFlat pub (.bin t fop a b) (pub.set t (Operand.readsIn pub a ∧ Operand.readsIn pub b)) :=
      flatSafe_sound fun hv =>
        have hvl : LabelCheck.isVarLatencyOp op = true := by
          cases op <;> simp only [Lower.binOpOf] at hbo
          all_goals try (cases hsg : ty.signed <;> simp [hsg] at hbo)
          all_goals simp [← hbo.1, Flat.BinOp.isVarLatency, LabelCheck.isVarLatencyOp] at hv ⊢
        ⟨hl hvl, hr hvl⟩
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
private theorem safe_wordToBytes {pub alloc after size dst offset word code}
    (hb : pub.Bounded alloc.nextSlot) (hdst : pub dst)
    (hlow : Lower.wordToBytes 8 size word dst offset alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.wordToBytes] using hlow)
  exact
    safe_flatMap fun _ _ st hs => by
      rcases (by simpa using hs) with rfl | rfl
      · exact (SafeFlatBr.bin_nvl rfl).drop_noBr hb (Nat.le_refl _)
      · exact .store hdst

/-- Proof-only publicity premises for `safe_bytesToWord`. -/
private structure BytesToWordPub (pub : SlotSet) (alloc : Alloc) (src dst : Nat) : Prop where
  /-- public slots lie below `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- source address slot is public -/
  srcPub : pub src
  /-- destination slot lies above all public slots -/
  dstFresh : pub.Bounded dst

/-- `Lower.bytesToWord` is `SafeFlat` when the source address slot is public and `dst` is fresh. -/
private theorem safe_bytesToWord {pub alloc after size src offset dst code}
    (h : BytesToWordPub pub alloc src dst)
    (hlow : Lower.bytesToWord 8 size src offset dst alloc = .ok (code, after)) :
    SafeFlat pub code pub ∧ alloc.nextSlot ≤ after.nextSlot := by
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.bytesToWord] using hlow)
  refine
    ⟨SafeFlatBr.seqs_cons (SafeFlatBr.mov.drop_noBr h.dstFresh (Nat.le_refl _))
        (safe_flatMap fun _ _ st hs => by
          rcases (by simpa using hs) with rfl | rfl | rfl
          · exact (SafeFlatBr.load (by simpa using h.srcPub)).drop_noBr h.bounded (Nat.le_refl _)
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr h.bounded (Nat.le_refl _)
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr h.dstFresh (Nat.le_refl _)),
      Nat.le_succ _⟩

/-- Loop-tail address increments and counter bump for `safe_wordLoop` preserve `pub.add slot`. -/
private theorem safe_wordLoop_addrs {pub : SlotSet} {slot wb : Nat} (addrs : List Nat)
    (haddrs : ∀ a ∈ addrs, pub a) :
    let inv := pub.add slot
    let brL : Nat → SlotSet := fun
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
      .seq ((SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp)).weaken_post fun _ => Or.inr)
        (SafeFlatBr.br (pub := inv) fun _ h => h)
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append]
    exact
      SafeFlatBr.seqs_cons_ne (by simp)
        ((SafeFlatBr.bin_pub (pub := inv) (by simp [inv, haddrs a (by simp)]) (by simp)).weaken_post
          fun _ => Or.inr)
        (ih fun x hx => haddrs x (by simp [hx]))

/-- `Lower.wordLoop` is `SafeFlat` when every bumped address slot is public and the body piece
preserves `pub.add alloc.nextSlot`. -/
private theorem safe_wordLoop {pub alloc after wb words addrs piece code}
    (haddrs : ∀ a ∈ addrs, pub a)
    (hpiece : ∀ brs', SafeFlatBr (pub.add alloc.nextSlot) brs' piece (pub.add alloc.nextSlot))
    (hlow : Lower.wordLoop wb words addrs piece alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  obtain ⟨_, mid, h3⟩ :=
    mBind_ok (freshSlot_bind_ok (freshSlot_bind_ok (by simpa only [Lower.wordLoop] using hlow)))
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h3.2
  let inv := pub.add alloc.nextSlot
  let brL : Nat → SlotSet := fun
    | 0 => inv
    | 1 => pub
    | _ => noBr 0
  have hbody :
    SafeFlatBr inv brL
      (seqs
        (piece ::
          ((addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
            [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0])))
      pub :=
    SafeFlatBr.seqs_cons_ne (by simp) (hpiece brL)
      (safe_wordLoop_addrs (pub := pub) (slot := alloc.nextSlot) (wb := wb) addrs haddrs)
  refine .seq (SafeFlatBr.mov_pub trivial) (.block (.loop ?_))
  simpa only [List.cons_append, List.nil_append, List.append_assoc, seqs] using
    SafeFlatBr.seq (SafeFlatBr.bin_pub (pub := inv) (by simp [inv]) (by simp))
      (.seq (.ite (by simp) .skip (.br fun _ hk => .inr (.inr hk)))
        (.seq .tick
          (hbody.weaken (fun _ => Or.inr)
            (fun d _ hk => by
              cases d with
              | zero => exact hk
              | succ d => cases d <;> exact hk)
            fun _ h => h)))

/-- `Lower.zeroBytes` is `SafeFlat` when the destination address slot is public. -/
public theorem safe_zeroBytes {pub alloc after size dst offset code} (hdst : pub dst)
    (hlow : Lower.zeroBytes 8 size dst offset alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow)
    exact
      SafeFlatBr.seqs_inv fun st hs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
        exact .store hdst
  · obtain ⟨w, a₁, hacc⟩ :=
      mBind_ok (freshSlot_bind_ok (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow))
    obtain ⟨lp, a₂, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    exact
      .seq (SafeFlatBr.mov_pub hdst)
        ((SafeFlatBr.seqs_cons
            (safe_wordLoop (pub := pub.add alloc.nextSlot) (fun _ ha => by simp_all)
              (fun _ => .store (by simp)) hlp.1)
            (SafeFlatBr.seqs_inv (pub := pub.add alloc.nextSlot) fun st hs => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
              exact .store (by simp))).drop_add)

/-- Proof-only publicity premises for `safe_copyBytes`. -/
private structure CopyBytesPub (pub : SlotSet) (alloc : Alloc) (src dst : Nat) : Prop where
  /-- public slots lie below `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- source base slot is public -/
  srcPub : pub src
  /-- destination base slot is public -/
  dstPub : pub dst

/-- `Lower.copyBytes` is `SafeFlat` when source and destination address slots are public. -/
private theorem safe_copyBytes {pub alloc after size src srcOff dst dstOff code}
    (h : CopyBytesPub pub alloc src dst)
    (hlow : Lower.copyBytes 8 size src srcOff dst dstOff alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  have hb := h.bounded
  have hsrc := h.srcPub
  have hdst := h.dstPub
  have h1 := freshSlot_bind_ok (by simpa only [Lower.copyBytes] using hlow)
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [hle, ↓reduceIte] using h1)
    exact
      safe_flatMap fun _ _ st hs => by
        rcases (by simpa using hs) with rfl | rfl
        · exact (SafeFlatBr.load (by simpa using hsrc)).drop_noBr hb (Nat.le_refl _)
        · exact .store hdst
  · have h2 := freshSlot_bind_ok (by simpa only [hle, ↓reduceIte] using h1)
    obtain ⟨w, a₁, hacc⟩ := mBind_ok (freshSlot_bind_ok h2)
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
                (safe_wordLoop (pub := pub₂)
                  (fun a ha => by rcases List.mem_cons.1 ha with rfl | hm <;> simp_all [pub₂, pub₁])
                  (fun _ => .seq (hld hnot₃ (by simp [pub₂, pub₁]) _ _) (.store (by simp [pub₂])))
                  hlp.1)
                (safe_flatMap (pub := pub₂) fun _ _ st hs => by
                  rcases (by simpa using hs) with rfl | rfl
                  · exact hld hnot₂ (by simp [pub₂, pub₁]) _ _
                  · exact .store (by simp [pub₂]))).weaken_post
            fun _ hk => .inr (.inr hk)))

/-- `Lower.copy` on a `.mem` source into a `.slot` destination is `SafeFlat`. -/
private theorem safe_copy_mem_slot {pub alloc after ty a o n code} (ha : pub a)
    (hlow : Lower.copy .w64 ty (.mem a o) (.slot n) alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites (.slot n))) := by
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

/-- Proof-only publicity and non-aliasing premises for `safe_copy`. -/
public structure CopyPub (pub : SlotSet) (alloc : Alloc) (src : Src) (dest : Dest) : Prop where
  /-- public slots lie below `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- any memory source has a public base slot -/
  srcPub : SrcPub pub src
  /-- any memory destination has a public base slot -/
  destPub : DestPub pub dest
  /-- a memory source base slot does not alias the first slot of a `.pair` destination -/
  memPairDisj : ∀ a o g, src = .mem a o → dest = .pair g → a ≠ g

/-- `Lower.copy` is `SafeFlat` and clears only the slots written by `dest`. -/
public theorem safe_copy {pub alloc after ty src dest code} (h : CopyPub pub alloc src dest)
    (hlow : Lower.copy .w64 ty src dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ hk => hk.1
  have hpair_ok :
    ∀ {s : Flat.Stmt} {g : Nat},
      flatSafe pub noBr s →
        (∀ k, pub k → k ≠ g → k ≠ g + 1 → flatPost pub s k) →
        SafeFlat pub s (pub.clear (destWrites (.pair g))) :=
    fun hs hp =>
    SafeFlatBr.of_flat hs fun k ⟨hk, hne⟩ => by
      simp [destWrites] at hne
      exact hp k hk hne.1 hne.2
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
  · exact safe_copy_mem_slot (h.srcPub _ _ rfl) hlow
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact hpair_ok (by simp [seqs]) fun _ hk h1 h2 => by simp [seqs, h1, h2, hk]
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact hpair_ok (by simp [seqs]) fun _ hk h1 h2 => by simp [seqs, h1, h2, hk]
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact
      hpair_ok (by simp [seqs, h.srcPub _ _ rfl, h.memPairDisj _ _ _ rfl rfl]) fun _ hk h1 h2 => by
        simp [seqs, h1, h2, hk]
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨_, _, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    exact SafeFlatBr.of_flat (by simp [h.destPub _ _ rfl]) hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact SafeFlatBr.of_flat (by simp [seqs, h.destPub _ _ rfl]) hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact SafeFlatBr.of_flat (by simp [seqs, h.destPub _ _ rfl]) hcl
  · exact
      (safe_copyBytes ⟨h.bounded, h.srcPub _ _ rfl, h.destPub _ _ rfl⟩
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
public theorem safe_atomSrc_step {pub scope alloc after atom res} (hb : pub.Bounded alloc.nextSlot)
    (hsrc : Lower.atomSrc scope atom alloc = .ok (res, after)) :
    SafeAtomSrcOut pub alloc after res.1 res.2.1 := by
  rcases res with ⟨code, src, ty⟩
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

/-- `Lower.atomOperand` is `SafeFlat` and preserves `pub`. -/
public theorem safe_atomOperand {pub scope alloc after atom res} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.atomOperand scope atom alloc = .ok (res, after)) : SafeFlat pub res.1 pub := by
  rcases res with ⟨code, op⟩
  obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.atomOperand] using hlow)
  rcases res₁ with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (pub := pub) hb hstep.1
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
        ((safe_copy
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

/-- `Lower.indexAddr` is `SafeFlat` and marks its output slot `t = alloc.nextSlot` as public. -/
public theorem safe_indexAddr {pub alloc after base idx sz t code} (hb : Operand.readsIn pub base)
    (hi : Operand.readsIn pub idx)
    (hlow : Lower.indexAddr base idx sz alloc = .ok ((code, t), after)) :
    SafeFlat pub code (pub.add t) ∧ t = alloc.nextSlot := by
  have h1 := freshSlot_bind_ok (by simpa only [Lower.indexAddr] using hlow)
  split at h1
  · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h1
    exact ⟨SafeFlatBr.bin_pub hb hi, rfl⟩
  · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok h1
    exact
      ⟨(SafeFlatBr.seq (SafeFlatBr.bin_pub hi (by simp))
              (SafeFlatBr.bin_pub (Operand.readsIn_add _ hb) (by simp))).weaken_post
          fun _ hk => hk.elim Or.inl fun hm => Or.inr (Or.inr hm),
        rfl⟩

/-- `Lower.toDest` is `SafeFlat` when `make` is `SafeFlat` into any temporary slot. -/
public theorem safe_toDest {pub alloc after ty dest make code}
    (h :
      pub.Bounded alloc.nextSlot ∧ DestPub pub dest ∧ ∀ t, SafeFlat pub (make t) (pub.set t False))
    (hlow : Lower.toDest .w64 ty dest make alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post fun _ hk => hk.1
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      (h.2.2 n).weaken_post fun k ⟨hk, hne⟩ => by
        simp [destWrites] at hne
        simp [hne, hk]
  | _ =>
    obtain ⟨c₂, a₂, hcp⟩ := mBind_ok (freshSlot_bind_ok (by simpa only [Lower.toDest] using hlow))
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
    exact
      .seq ((h.2.2 alloc.nextSlot).drop_noBr h.1 (Nat.le_refl _))
        (safe_copy
          ⟨SlotSet.bounded_mono h.1 (Nat.le_succ _), by rintro _ _ ⟨⟩, h.2.1, by rintro _ _ _ ⟨⟩ _⟩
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
public theorem safe_tempFor {pub alloc after ty res}
    (hlow : Lower.tempFor .w64 ty alloc = .ok (res, after)) :
    SafeTempOut pub alloc after res.1 res.2.1 res.2.2 := by
  rcases res with ⟨code, dest, src⟩
  cases ty with
  | unit =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | scalar sc =>
    have hn : ¬(Width.w64.bytes < sc.bytes .w64) := by cases sc <;> decide
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.tempFor, hn, ↓reduceIte] using hlow)
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | ref _ _ =>
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.tempFor] using hlow)
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | slice _
    _ =>
    obtain ⟨⟨⟩, rfl⟩ :=
      freshSlot_pure_ok (freshSlot_bind_ok (by simpa only [Lower.tempFor] using hlow))
    exact
      ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, fun _ hn => by
        simp [destSlots] at hn
        omega⟩
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    obtain ⟨off, a₁, had⟩ := mBind_ok (by simpa only [Lower.tempFor] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok had.2
    have hns := (allocData_ok had.1).2.2
    refine ⟨.frameAddr, ?_, ?_, ?_, fun _ hn => ?_⟩
    · rintro _ _ ⟨⟩
      exact hns
    · rintro _ _ ⟨⟩
      rfl
    · rintro _ _ ⟨⟩
      simp [hns]
    · simp [destSlots] at hn
      omega

/-- Proof-only publicity premises for `safe_emitReturn`. -/
public structure EmitReturnPub (pub : SlotSet) (scope : Lower.Scope) (alloc : Alloc) (src : Src) :
    Prop where
  /-- scope targets 64-bit lowering -/
  width : scope.width = .w64
  /-- public slots lie below `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- hidden return-pointer slot is public when the result is passed hidden -/
  hiddenPub : ∀ bytes, scope.result = .hidden bytes → pub scope.hiddenSlot
  /-- any memory source has a public base slot -/
  srcPub : SrcPub pub src

/-- `Lower.emitReturn` is `SafeFlat` into any postcondition when source and hidden slots are
public. -/
public theorem safe_emitReturn {pub scope alloc after post src code}
    (h : EmitReturnPub pub scope alloc src)
    (hlow : Lower.emitReturn scope src alloc = .ok (code, after)) : SafeFlat pub code post := by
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
    | mem a
      o =>
      simp only [Lower.emitReturn, hr, h.width, show Width.w64.bytes = 8 by rfl] at hlow
      obtain ⟨c₁, a₁, hfirst⟩ := mBind_ok (freshSlot_bind_ok hlow)
      obtain ⟨hf, hle₁⟩ :=
        safe_bytesToWord
          ⟨SlotSet.bounded_mono h.bounded (Nat.le_succ _), h.srcPub a o rfl, h.bounded⟩ hfirst.1
      have hb₁ := SlotSet.bounded_mono h.bounded (Nat.le_trans (Nat.le_succ _) hle₁)
      have hrest := hfirst.2
      split at hrest
      · split at hrest <;> (obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hrest)
        · exact .seq hf (.seq (safe_sext32 _ _) .ret)
        · exact .seq hf .ret
      · obtain ⟨c₂, a₂, hsec⟩ := mBind_ok (freshSlot_bind_ok hrest)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hsec.2
        have hs :=
          safe_bytesToWord ⟨SlotSet.bounded_mono hb₁ (Nat.le_succ _), h.srcPub a o rfl, hb₁⟩ hsec.1
        exact .seq hf (.seq hs.1 .ret)
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow
  | hidden bytes =>
    cases src with
    | mem a
      o =>
      obtain ⟨c₁, a₁, hc⟩ := mBind_ok (by simpa only [Lower.emitReturn, hr] using hlow)
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hc.2
      have hcopy :=
        safe_copy (src := .mem a o) (dest := .mem scope.hiddenSlot 0)
          ⟨h.bounded, fun _ _ hm => by
            cases hm
            exact h.srcPub a o rfl, fun _ _ hm => by
            cases hm
            exact h.hiddenPub bytes hr, by rintro _a _o _g _h ⟨⟩⟩
          (by
            rw [← h.width]
            exact hc.1)
      exact .seq hcopy .ret
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow

/-- Word-spill step helper for `safe_lowerParams`. -/
private theorem safe_lowerParam_spill {ty bytes slot alloc after} {rest : M Lower.Params} {out}
    (hrest : ∀ {p a a'}, rest a = .ok (p, a') → SafeFlat (fun _ => False) p.entry (fun _ => False))
    (hs :
      (do
            let off ← allocData .w64 ty
            let t ← freshSlot
            let st ← Lower.wordToBytes 8 bytes (.slot slot) t 0
            let pair ← pure (Var.mk ty (.frame off) false, seqs [.frameAddr t off, st])
            let r ← rest
            pure (Lower.Params.mk (pair.1 :: r.vars) (pair.2.seq r.entry)) : M Lower.Params)
          alloc =
        .ok (out, after)) :
    SafeFlat (fun _ => False) out.entry (fun _ => False) := by
  obtain ⟨off, a₁, h1⟩ := mBind_ok hs
  obtain ⟨st, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
  obtain ⟨r, a₃, h5⟩ := mBind_ok (mPure_bind_ok h3.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h5.2
  exact
    .seq
      (SafeFlatBr.seq .frameAddr
          (safe_wordToBytes (pub := SlotSet.add (fun _ => False) a₁.nextSlot)
            (SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)) (by simp) h3.1)).drop_add
      (hrest h5.1)

/-- `Lower.lowerParams` entry code is `SafeFlat` from an empty public slot set. -/
public theorem safe_lowerParams {body tys clss slot count alloc after params}
    (h : Lower.lowerParams .w64 body tys clss slot count alloc = .ok (params, after)) :
    SafeFlat (fun _ => False) params.entry (fun _ => False) := by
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
        obtain ⟨rest, _, h2⟩ := mBind_ok (mPure_bind_ok h)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
        exact .seq .skip (ih h2.1)
      | word bytes =>
        cases ty with
        | scalar s =>
          dsimp only at h
          split at h
          · exact safe_lowerParam_spill (fun hr => ih hr) h
          · obtain ⟨rest, _, h2⟩ := mBind_ok (mPure_bind_ok h)
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
            exact .seq ((safe_canonOf s slot).weaken_post fun _ => False.elim) (ih h2.1)
        | _ => exact safe_lowerParam_spill (fun hr => ih hr) h
      | wide =>
        dsimp only at h
        split at h
        · obtain ⟨off, a₁, h1⟩ := mBind_ok h
          obtain ⟨s1, a₂, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
          obtain ⟨s2, a₃, h4⟩ := mBind_ok h3.2
          obtain ⟨rest, _, h6⟩ := mBind_ok (mPure_bind_ok h4.2)
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h6.2
          have hwb1 :=
            SlotSet.bounded_add (p := fun _ => False) (n := a₁.nextSlot) (fun _ => False.elim)
              (Nat.le_refl _)
          exact
            .seq
              (SafeFlatBr.seq .frameAddr
                  (.seq
                    (safe_wordToBytes (pub := SlotSet.add (fun _ => False) a₁.nextSlot) hwb1
                      (by simp) h3.1)
                    (safe_wordToBytes (pub := SlotSet.add (fun _ => False) a₁.nextSlot)
                      (SlotSet.bounded_mono hwb1 (grows_wordToBytes' h3.1).slots) (by simp)
                      h4.1))).drop_add
              (ih h6.1)
        · obtain ⟨rest, _, h2⟩ := mBind_ok (mPure_bind_ok h)
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
          exact .seq .skip (ih h2.1)

/-- `Lower.argWords` on a word-classed argument is `SafeFlat`. -/
private theorem safe_argWords_word {pub scope alloc after cCall bytes atom res}
    (hsw : scope.width = .w64) (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.argWords scope cCall (.word bytes) atom alloc = .ok (res, after)) :
    SafeFlat pub res.1 pub := by
  rcases res with ⟨code, ws⟩
  obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
  rcases res₁ with ⟨c₁, src, ty⟩
  have hsrcOut := safe_atomSrc_step (pub := pub) hb hstep.1
  have hg := grows_atomSrc' hstep.1
  have htail := hstep.2
  cases src with
  | word _ =>
    simp only [hsw, show Width.w64.bits = 64 by rfl, ↓reduceIte] at htail
    split at htail
    · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
      exact .seq hsrcOut.safe ((safe_sext32 _ _).drop_noBr hb hg.slots)
    · split at htail
      · obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok htail
        exact .seq hsrcOut.safe ((SafeFlatBr.bin_nvl rfl).drop_noBr hb hg.slots)
      · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
        exact hsrcOut.safe
  | mem addr off =>
    simp only [hsw, show Width.w64.bytes = 8 by rfl] at htail
    obtain ⟨c₂, a₂, hrd⟩ := mBind_ok (freshSlot_bind_ok htail)
    have haddr := hsrcOut.memSlot addr off rfl
    subst haddr
    have hrd_sf :=
      (safe_bytesToWord (pub := pub.add alloc.nextSlot)
          ⟨SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _), by simp, hsrcOut.bounded⟩
          hrd.1).1.drop_add
    have hrest := hrd.2
    split at hrest
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe (.seq hrd_sf ((safe_sext32 _ _).drop_noBr hb hg.slots))
    · obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      exact .seq hsrcOut.safe hrd_sf
  | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.argWords` is `SafeFlat` and preserves `pub`. -/
private theorem safe_argWords {pub scope alloc after cCall cls atom res} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.argWords scope cCall cls atom alloc = .ok (res, after)) :
    SafeFlat pub res.1 pub := by
  rcases res with ⟨code, ws⟩
  cases cls with
  | none =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    exact .skip
  | ref =>
    obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hstep.2
    exact safe_atomOperand hsw hb hstep.1
  | slice =>
    obtain ⟨res₁, mid, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    rcases res₁ with ⟨c₁, src, ty⟩
    have htail := hstep.2
    cases src <;> try simp [M.refuse_ok] at htail
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact (safe_atomSrc_step (pub := pub) hb hstep.1).safe
  | word bytes => exact safe_argWords_word hsw hb hlow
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
      have haddr := hsrcOut.memSlot addr off rfl
      subst haddr
      exact
        (SafeFlatBr.seq hsrcOut.safe
            (.seq ((SafeFlatBr.load (by simp)).drop_noBr hsrcOut.bounded (Nat.le_refl _))
              ((SafeFlatBr.load (by simp)).drop_noBr hsrcOut.bounded (Nat.le_succ _)))).drop_add
    | _ => exact (M.refuse_ok.1 htail).elim

/-- `Lower.argsWords` is `SafeFlat` and preserves `pub`. -/
public theorem safe_argsWords {pub scope alloc after cCall clss args res} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot)
    (hlow : Lower.argsWords scope cCall clss args alloc = .ok (res, after)) :
    SafeFlat pub res.1 pub := by
  induction clss generalizing args alloc after res with
  | nil =>
    cases args with
    | nil =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
      exact .skip
    | cons _ _ => simp [Lower.argsWords, M.refuse_ok] at hlow
  | cons c cs ih =>
    cases args with
    | nil => simp [Lower.argsWords, M.refuse_ok] at hlow
    | cons a as =>
      obtain ⟨r₁, a₁, h1⟩ := mBind_ok (by simpa only [Lower.argsWords] using hlow)
      obtain ⟨r₂, a₂, h2⟩ := mBind_ok h1.2
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 h2.2
      have hg := grows_argWords scope cCall c a alloc r₁ a₁ h1.1
      exact .seq (safe_argWords hsw hb h1.1) (ih (SlotSet.bounded_mono hb hg.slots) h2.1)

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

/-- Proof-only publicity premises for `safe_hiddenOf`. -/
public structure HiddenPub (pub : SlotSet) (scope : Lower.Scope) (alloc : Alloc) (dest : Dest) :
    Prop where
  /-- scope targets 64-bit lowering -/
  width : scope.width = .w64
  /-- public slots lie below `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- any memory destination has a public base slot -/
  destPub : DestPub pub dest
  /-- any `.pair` destination slot lies below `alloc.nextSlot` -/
  pairLt : ∀ g, dest = .pair g → g < alloc.nextSlot

/-- `Lower.hiddenOf` produces an extended public slot set satisfying `SafeHiddenOut`. -/
public theorem safe_hiddenOf {pub scope alloc after sig res dest hid}
    (h : HiddenPub pub scope alloc dest)
    (hlow : Lower.hiddenOf scope sig res dest alloc = .ok (hid, after)) :
    ∃ pub', SafeHiddenOut pub pub' after dest hid := by
  cases res with
  | none
  | words _ _ =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact
      ⟨pub, .skip, fun _ hk => hk, h.bounded, SafeFlatBr.skip.weaken_post fun _ hk => hk.1,
        h.destPub⟩
  | hidden
    _ =>
    obtain ⟨resT, a₁, ht⟩ := mBind_ok (by simpa only [Lower.hiddenOf, h.width] using hlow)
    rcases resT with ⟨tc, d, src⟩
    obtain ⟨ao, a₂, hm⟩ := mBind_ok ht.2
    rcases ao with ⟨a, o⟩
    obtain ⟨co, a₃, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    have hmem : d = .mem a o ∧ a₁ = a₂ := by
      cases d <;> simp [memDest, M.refuse_ok] at hm
      obtain ⟨hpair, ha⟩ := M.pure_ok.1 hm.1
      cases hpair
      exact ⟨rfl, ha⟩
    rcases hmem with ⟨rfl, rfl⟩
    have htOut := safe_tempFor (pub := pub) ht.1
    have ha_eq := htOut.memSlot a o rfl
    have hsrc_eq := htOut.memSrc a o rfl
    have ha_lt := htOut.memBound a o rfl
    subst ha_eq hsrc_eq
    let pub' := pub.add alloc.nextSlot
    have hb_a₁ : pub'.Bounded a₁.nextSlot :=
      SlotSet.bounded_mono (SlotSet.bounded_add h.bounded (Nat.le_refl _)) ha_lt
    refine
      ⟨pub', .seq htOut.safe ((SafeFlatBr.bin_nvl rfl).drop_noBr hb_a₁ (Nat.le_refl _)),
        SlotSet.le_add _,
        SlotSet.bounded_mono (SlotSet.bounded_mono hb_a₁ (Nat.le_succ _))
          (grows_copy' hout.1).slots,
        safe_copy
          ⟨SlotSet.bounded_mono hb_a₁ (Nat.le_succ _), fun _ _ hmeq => by
            cases hmeq
            simp [pub'], fun b p hdp => .inr (h.destPub b p hdp), fun _ _ g hmeq hdg => by
            cases hmeq
            exact Nat.ne_of_gt (h.pairLt g hdg)⟩
          hout.1,
        by rintro _ _ ⟨⟩⟩

/-- `Lower.resultCodeOf` is `SafeFlat` and clears only `destWrites dest`. -/
public theorem safe_resultCodeOf {pub alloc after ty res dsts dest code}
    (hb : pub.Bounded alloc.nextSlot) (hd : DestPub pub dest)
    (hlow : Lower.resultCodeOf .w64 ty res dsts dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hcl : pub.Le (pub.clear (destWrites dest)) := fun _ hk => hk.1
  cases res with
  | none
  | hidden _ =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 hlow
    exact SafeFlatBr.skip.weaken_post hcl
  | words count bytes =>
    match count, dsts with
    | 1, [r] =>
      simp only [Lower.resultCodeOf] at hlow
      split at hlow
      · exact safe_copy ⟨hb, by rintro _ _ ⟨⟩, hd, by rintro _ _ _ ⟨⟩ _⟩ hlow
      · cases hde : dest with
        | mem a o =>
          rw [hde] at hlow
          exact
            (safe_wordToBytes hb (hd a o hde)
                  (by simpa [show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post
              fun _ hk => hk.1
        | _ =>
          rw [hde] at hlow
          obtain ⟨rfl, _⟩ := M.pure_ok.1 hlow
          exact SafeFlatBr.skip.weaken_post fun _ hk => hk.1
    | 2,
      [r1,
        r2] =>
      simp only [Lower.resultCodeOf, not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hlow
      cases hde : dest with
      | mem a o =>
        rw [hde] at hlow
        obtain ⟨c₁, a₁, hlo⟩ := mBind_ok hlow
        obtain ⟨c₂, a₂, hhi⟩ := mBind_ok hlo.2
        obtain ⟨rfl, _⟩ := M.pure_ok.1 hhi.2
        have hlo' : Lower.wordToBytes 8 8 (.slot r1) a o alloc = .ok (c₁, a₁) := by
          simpa [show Width.w64.bytes = 8 by rfl] using hlo.1
        exact
          (SafeFlatBr.seq (safe_wordToBytes hb (hd a o hde) hlo')
                (safe_wordToBytes (SlotSet.bounded_mono hb (grows_wordToBytes' hlo').slots)
                  (hd a o hde)
                  (by simpa [show Width.w64.bytes = 8 by rfl] using hhi.1))).weaken_post
            fun _ hk => hk.1
      | _ =>
        rw [hde] at hlow
        obtain ⟨rfl, _⟩ := M.pure_ok.1 hlow
        exact SafeFlatBr.skip.weaken_post fun _ hk => hk.1
    | 0, _ | _ + 3, _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2,
      _ :: _ :: _ :: _ =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 hlow
      exact SafeFlatBr.skip.weaken_post hcl

/-! ## `PairRuns`, `CtState`, `CtInv`, and `ctPub` -/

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
public theorem DestAgree.of_onlyFresh {a₀ a₁ dest fst₁ fst₂ fst₁' fst₂'}
    (hd : DestAgree a₀ dest fst₁ fst₂) (hg : Alloc.Grows a₀ a₁) (hof₁ : OnlyFresh a₀ fst₁ fst₁')
    (hof₂ : OnlyFresh a₀ fst₂ fst₂') : DestAgree a₁ dest fst₁' fst₂' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  exact ⟨by rw [hof₁.slots a hlt, hof₂.slots a hlt, heq_s], Nat.lt_of_lt_of_le hlt hg.slots⟩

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
  rel : LabelSound.Rel ⟨cs.pr.lctx₁.labels, cs.cells⟩ cs.st₁ cs.st₂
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
public theorem CtInv.ofFresh {cs : CtState} {a₁ fst₁' fst₂'} (ct : CtInv cs)
    (hg : Alloc.Grows cs.alloc a₁) (hof₁ : OnlyFresh cs.alloc cs.fst₁ fst₁')
    (hof₂ : OnlyFresh cs.alloc cs.fst₂ fst₂') : CtInv (cs.withFresh a₁ fst₁' fst₂') :=
  { ct with
    inv₁ := (hof₁.inv ct.inv₁).realloc (ct.inv₁.allocated.grow hg)
    inv₂ := (hof₂.inv ct.inv₂).realloc (ct.inv₂.allocated.grow hg)
    dataAddrEq := hof₁.dataAddr.trans (ct.dataAddrEq.trans hof₂.dataAddr.symm) }

/-- `ctPub scope dest` is bounded by `alloc.nextSlot`. -/
public theorem ctPub_bounded {run : Run .w64} {scope alloc dest fst₁ fst₂}
    (ha : Allocated run scope alloc) (hd : DestAgree alloc dest fst₁ fst₂) :
    (ctPub scope dest).Bounded alloc.nextSlot := by
  intro k hk
  refine hk.elim (fun hhid => ?_) (hd.bounded k)
  cases hres : scope.result <;> simp [hres] at hhid
  subst hhid
  exact ha.hidden _ (by simp [hiddenSlots, hres])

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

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

/-! ## Symmetric pair functor -/

/-- Selects one of the two runs compared for constant-time leakage noninterference. This is data. -/
public inductive Side where
  /-- first compared run -/
  | left
  /-- second compared run -/
  | right

/-- Builds a `Side`-indexed family from its left and right values. -/
@[simp, expose]
public def Side.pair {α : Type} (l r : α) : Side → α
  | .left => l
  | .right => r

/-- Builds a `Side`-indexed proof from left and right proofs by case split on `Side`. -/
public theorem Side.both {P : Side → Prop} (hl : P .left) (hr : P .right) : ∀ s, P s
  | .left => hl
  | .right => hr

/-- Extracts a `Side`-indexed witness family from a `Side`-indexed existential by pairing the left
and right witnesses. -/
public theorem Side.choose {α : Type} {P : Side → α → Prop} (h : ∀ s, ∃ x, P s x) :
    ∃ f : Side → α, ∀ s, P s (f s) :=
  let ⟨a, ha⟩ := h .left
  let ⟨b, hb⟩ := h .right
  ⟨Side.pair a b, Side.both ha hb⟩

/-! ## Monadic unpacking and allocator growth -/

/-- A successful monadic bind in `M` decomposes into an intermediate value, an intermediate
allocator state, and both step proofs. -/
public theorem mBind_ok {α β : Type} {m : M α} {f : α → M β} {a a' : Alloc} {r : β}
    (h : (m >>= f) a = .ok (r, a')) : ∃ v mid, m a = .ok (v, mid) ∧ f v mid = .ok (r, a') :=
  M.bind_ok.1 h

/-- A successful `freshSlot` followed by `pure` produces `f a.nextSlot` and increments `nextSlot`. -/
public theorem freshSlot_pure_ok {α : Type} {f : Nat → α} {a a' : Alloc} {r : α}
    (h : (freshSlot >>= fun n => pure (f n)) a = .ok (r, a')) :
    f a.nextSlot = r ∧ { a with nextSlot := a.nextSlot + 1 } = a' :=
  M.pure_ok.1 (freshSlot_bind_ok h)

/-- A successful `pure` bind in `M` evaluates its continuation at the pure value and unchanged
allocator. -/
public theorem mPure_bind_ok {α β : Type} {v : α} {f : α → M β} {a a' : Alloc} {r : β}
    (h : (pure v >>= f) a = .ok (r, a')) : f v a = .ok (r, a') := by
  obtain ⟨_, _, hstep⟩ := M.bind_ok.1 h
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
      obtain rfl : _ = o := by simpa [hf, unbind] using h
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
          | isFalse hne => simpa [hd, hne] using ih (by simpa [hd, hne] using h)

/-! ## Leakage equivalence `SameLeak` and combinators -/

/-- Two Flat runs of `stmt` emit the same defined leakage trace at some pair of fuels. -/
@[expose]
public def SameLeak (lctx : Side → Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst : Side → Flat.State 64) : Prop :=
  ∃ f : Side → Nat,
    Flat.Stmt.leak (lctx .left) (f .left) stmt (fst .left) =
        Flat.Stmt.leak (lctx .right) (f .right) stmt (fst .right) ∧
      (Flat.Stmt.leak (lctx .left) (f .left) stmt (fst .left)).isSome

/-- Evidence that running `stmt` with `f` fuel neither runs out of fuel nor gets stuck. This is
proof-only evidence. -/
public structure ExecOk {w : Nat} (ctx : Flat.Ctx w) (f : Nat) (stmt : Flat.Stmt)
    (st : Flat.State w) : Prop where
  /-- execution does not run out of fuel -/
  notOutOfFuel : Flat.exec ctx f stmt st ≠ .outOfFuel
  /-- execution does not get stuck -/
  notStuck : Flat.exec ctx f stmt st ≠ .stuck

/-- Paired `Reaches` witnesses for two runs executing the same statement. -/
public abbrev PairReaches (ctx : Side → Flat.Ctx 64) (stmt : Flat.Stmt)
    (fst mid : Side → Flat.State 64) : Prop :=
  ∀ s, Reaches (ctx s) stmt (fst s) (mid s)

/-- Paired reaching executions of `stmt` that also emit identical leakage traces. This is
proof-only evidence. -/
public structure StepSameLeak (lctx : Side → Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst mid : Side → Flat.State 64) : Prop where
  /-- each run reaches `mid s` from `fst s` -/
  reach : ∀ s, Reaches (lctx s).ctx stmt (fst s) (mid s)
  /-- both runs emit the same leakage trace -/
  sameLeak : SameLeak lctx stmt fst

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
  obtain ⟨hne, hns⟩ := hok
  simp only [Flat.exec] at hne hns ⊢
  cases ha : Flat.exec ctx n first st with
  | normal m => exact ⟨n, by rw [reaches_det rfl ⟨n, ha⟩ ra]⟩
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
public theorem SameLeak.leak_eq {f : Side → Nat} {lctx stmt fst} (h : SameLeak lctx stmt fst)
    (hdef : ∀ s, (Flat.Stmt.leak (lctx s) (f s) stmt (fst s)).isSome) :
    Flat.Stmt.leak (lctx .left) (f .left) stmt (fst .left) =
      Flat.Stmt.leak (lctx .right) (f .right) stmt (fst .right) := by
  obtain ⟨g, htr⟩ := h
  have eqS :
    ∀ s,
      (Flat.Stmt.leak (lctx s) (g s) stmt (fst s)).isSome →
        Flat.Stmt.leak (lctx s) (f s) stmt (fst s) = Flat.Stmt.leak (lctx s) (g s) stmt (fst s) :=
    fun s hg =>
    (Flat.Stmt.leak_fuel_le (Nat.le_max_left _ _) (hdef s)).symm.trans
      (Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) hg)
  exact
    (eqS .left htr.2).trans (htr.1.trans (eqS .right (by simpa only [← htr.1] using htr.2)).symm)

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
public theorem SameLeak.uncharge {d : Side → Nat} {lctx : Side → Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst : Side → Flat.State 64}
    (h : SameLeak lctx stmt fun s => { fst s with cost := (fst s).cost + d s }) :
    SameLeak lctx stmt fst := by
  obtain ⟨f, htr⟩ := h
  exact ⟨f, by simpa only [leak_addCost] using htr.1, by simpa only [leak_addCost] using htr.2⟩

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

/-- Extracts a common trace and per-side fuel witnesses from `SameLeak`. -/
private theorem SameLeak.unpack {lctx stmt fst} (h : SameLeak lctx stmt fst) :
    ∃ (f : Side → Nat) (t : Flat.LeakTrace),
      ∀ s, Flat.Stmt.leak (lctx s) (f s) stmt (fst s) = some t := by
  obtain ⟨f, htr⟩ := h
  obtain ⟨t, htL⟩ := Option.isSome_iff_exists.1 htr.2
  exact ⟨f, t, Side.both htL (htr.1.symm.trans htL)⟩

/-- Constructs `SameLeak` from a per-side fuel witness producing the same trace `t`. -/
private theorem SameLeak.of_eq {lctx stmt fst} {f : Side → Nat} {t : Flat.LeakTrace}
    (h : ∀ s, Flat.Stmt.leak (lctx s) (f s) stmt (fst s) = some t) : SameLeak lctx stmt fst :=
  ⟨f, (h .left).trans (h .right).symm, by simp [h .left]⟩

/-- `SameLeak` composes sequentially when the first statement terminates normally on both runs. -/
public theorem SameLeak.seq_normal {lctx : Side → Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst mid : Side → Flat.State 64} (ha : StepSameLeak lctx first fst mid)
    (hb : SameLeak lctx second mid) : SameLeak lctx (.seq first second) fst := by
  obtain ⟨fe, her⟩ := Side.choose ha.reach
  obtain ⟨fa, ta, hta⟩ := ha.sameLeak.unpack
  obtain ⟨fb, tb, htb⟩ := hb.unpack
  exact
    SameLeak.of_eq (f := fun s => max (fe s) (max (fa s) (fb s)) + 1) (t := ta ++ tb) fun s => by
      obtain ⟨e, l₁, l₂⟩ :=
        exec_leak_pair (ne_outOfFuel_of_eq (her s) nofun) (Option.isSome_iff_exists.2 ⟨_, hta s⟩)
          (Option.isSome_iff_exists.2 ⟨_, htb s⟩)
      simp [Flat.Stmt.leak, e, her s, l₁, l₂, hta s, htb s]

/-- `SameLeak` composes sequentially by splitting two reaching derivations of `.seq first second`. -/
public theorem SameLeak.seq_tail {lctx : Side → Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst mid final : Side → Flat.State 64} (ha : StepSameLeak lctx first fst mid)
    (hr : PairReaches (fun s => (lctx s).ctx) (.seq first second) fst final)
    (hb : PairReaches (fun s => (lctx s).ctx) second mid final → SameLeak lctx second mid) :
    SameLeak lctx (.seq first second) fst :=
  SameLeak.seq_normal ha (hb fun s => Reaches.seq_tail (hr s) (ha.reach s))

/-- A single `.tick 1` instruction forms a `StepSameLeak`. -/
public theorem StepSameLeak.tick {lctx : Side → Flat.LeakCtx 64} {fst : Side → Flat.State 64} :
    StepSameLeak lctx (.tick 1) fst fun s => { fst s with cost := (fst s).cost + 1 } :=
  ⟨fun s => Reaches.tick (fst s) 1, ⟨fun _ => 1, rfl, rfl⟩⟩

/-- Relational tail Hoare judgment asserting that whenever two runs of `stmt` from `fst` reach
`final`, they emit identical leakage traces. -/
@[expose]
public def CtTail (lctx : Side → Flat.LeakCtx 64) (stmt : Flat.Stmt)
    (fst final : Side → Flat.State 64) : Prop :=
  PairReaches (fun s => (lctx s).ctx) stmt fst final → SameLeak lctx stmt fst

/-- Prepending a `StepSameLeak` prefix lifts `CtTail` across `.seq`. -/
public theorem CtTail.seq_step {lctx : Side → Flat.LeakCtx 64} {first second : Flat.Stmt}
    {fst mid final : Side → Flat.State 64} (ha : StepSameLeak lctx first fst mid)
    (hb : CtTail lctx second mid final) : CtTail lctx (.seq first second) fst final := fun hr =>
  SameLeak.seq_tail ha hr hb

/-- Prepending `.tick 1` lifts `CtTail` across `.seq (.tick 1) body`. -/
public theorem CtTail.withTick {lctx : Side → Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst final : Side → Flat.State 64}
    (hb : CtTail lctx body (fun s => { fst s with cost := (fst s).cost + 1 }) final) :
    CtTail lctx (.seq (.tick 1) body) fst final :=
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
public theorem SameLeak.seq_stop {lctx first second fst}
    (hstop : ∀ s, ∃ f, IsSeqStop (Flat.exec (lctx s).ctx f first (fst s)))
    (ha : SameLeak lctx first fst) : SameLeak lctx (.seq first second) fst := by
  obtain ⟨fe, hs⟩ := Side.choose hstop
  obtain ⟨fa, ta, hta⟩ := ha.unpack
  exact
    SameLeak.of_eq (f := fun s => max (fe s) (fa s) + 1) (t := ta) fun s => by
      rcases hs s with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
        simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) (ne_outOfFuel_of_eq e nofun),
          e, Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) (Option.isSome_iff_exists.2 ⟨_, hta s⟩),
          hta s]

/-- Prepending a single `.tick 1` statement preserves `SameLeak`. -/
public theorem SameLeak.tick_seq {lctx : Side → Flat.LeakCtx 64} {stmt : Flat.Stmt}
    {fst : Side → Flat.State 64}
    (h : SameLeak lctx stmt fun s => { fst s with cost := (fst s).cost + 1 }) :
    SameLeak lctx (.seq (.tick 1) stmt) fst :=
  SameLeak.seq_normal StepSameLeak.tick h

/-- Prepending a `.mov` statement preserves `SameLeak`. -/
public theorem SameLeak.mov_seq {lctx : Side → Flat.LeakCtx 64} {dst : Nat} {src : Flat.Operand}
    {rest : Flat.Stmt} {fst : Side → Flat.State 64}
    (h :
      SameLeak lctx rest fun s =>
        { fst s with frame := (fst s).frame.set dst (src.eval (fst s).frame) }) :
    SameLeak lctx (.seq (.mov dst src) rest) fst :=
  SameLeak.seq_normal ⟨fun s => Reaches.mov (fst s) dst src, ⟨fun _ => 1, rfl, rfl⟩⟩ h

/-- Prepending a fixed-latency `.bin` statement preserves `SameLeak`. -/
public theorem SameLeak.bin_nvl_seq {lctx dst op lhs rhs rest fst} (hnvl : op.isVarLatency = false)
    (h :
      SameLeak lctx rest fun s =>
        { fst s with
          frame :=
            (fst s).frame.set dst (op.eval (lhs.eval (fst s).frame) (rhs.eval (fst s).frame)) }) :
    SameLeak lctx (.seq (.bin dst op lhs rhs) rest) fst :=
  SameLeak.seq_normal
    ⟨fun s => Reaches.bin (fst s) dst op lhs rhs,
      SameLeak.of_eq (f := fun _ => 1) (t := []) fun _ => by
        simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hnvl]⟩
    h

/-- `SameLeak` holds on `.ite` when both runs take the true branch. -/
public theorem SameLeak.ite_true {lctx cond thenBr elseBr fst}
    (hz : ∀ s, cond.eval (fst s).frame ≠ 0) (ht : SameLeak lctx thenBr fst) :
    SameLeak lctx (.ite cond thenBr elseBr) fst := by
  obtain ⟨f, t, ht'⟩ := ht.unpack
  exact
    SameLeak.of_eq (f := fun s => f s + 1) (t := .branch true :: t) fun s => by
      simp [Flat.Stmt.leak, show cond.eval (fst s).frame ≠ 0#64 from hz s, ht' s]

/-- `SameLeak` holds on `.ite` when both runs take the false branch. -/
public theorem SameLeak.ite_false {lctx cond thenBr elseBr fst}
    (hz : ∀ s, cond.eval (fst s).frame = 0) (he : SameLeak lctx elseBr fst) :
    SameLeak lctx (.ite cond thenBr elseBr) fst := by
  obtain ⟨f, t, he'⟩ := he.unpack
  exact
    SameLeak.of_eq (f := fun s => f s + 1) (t := .branch false :: t) fun s => by
      simp [Flat.Stmt.leak, show cond.eval (fst s).frame = 0#64 from hz s, he' s]

/-- Wrapping a statement inside `.block` preserves `SameLeak`. -/
public theorem SameLeak.block {lctx : Side → Flat.LeakCtx 64} {body : Flat.Stmt}
    {fst : Side → Flat.State 64} (h : SameLeak lctx body fst) :
    SameLeak lctx (.block body) fst := by
  obtain ⟨f, htr⟩ := h
  exact ⟨fun s => f s + 1, htr.1, htr.2⟩

/-- A `.loop` preserves `SameLeak` across one continuing iteration that takes `branch 0`. -/
public theorem SameLeak.loop_step {lctx body fst mid}
    (hc : ∀ s, ∃ f, Flat.exec (lctx s).ctx f body (fst s) = .branch 0 (mid s))
    (hb : SameLeak lctx body fst) (hrest : SameLeak lctx (.loop body) mid) :
    SameLeak lctx (.loop body) fst := by
  obtain ⟨fe, he⟩ := Side.choose hc
  obtain ⟨fb, tb, htb⟩ := hb.unpack
  obtain ⟨fr, tr, htr⟩ := hrest.unpack
  exact
    SameLeak.of_eq (f := fun s => max (fe s) (max (fb s) (fr s)) + 1) (t := tb ++ tr) fun s => by
      obtain ⟨pe, pl, pl'⟩ :=
        exec_leak_pair (ne_outOfFuel_of_eq (he s) nofun) (Option.isSome_iff_exists.2 ⟨_, htb s⟩)
          (Option.isSome_iff_exists.2 ⟨_, htr s⟩)
      simp [Flat.Stmt.leak, pe, he s, pl, pl', htb s, htr s]

/-- A `.loop` preserves `SameLeak` when both iterations end with a loop-stopping outcome. -/
public theorem SameLeak.loop_stop {lctx body fst}
    (hstop : ∀ s, ∃ f, IsLoopStop (Flat.exec (lctx s).ctx f body (fst s)))
    (hb : SameLeak lctx body fst) : SameLeak lctx (.loop body) fst := by
  obtain ⟨fe, hs⟩ := Side.choose hstop
  obtain ⟨fb, tb, htb⟩ := hb.unpack
  exact
    SameLeak.of_eq (f := fun s => max (fe s) (fb s) + 1) (t := tb) fun s => by
      rcases hs s with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
        simp [Flat.Stmt.leak, Flat.exec_fuel_le (Nat.le_max_left _ _) (ne_outOfFuel_of_eq e nofun),
          e, Flat.Stmt.leak_fuel_le (Nat.le_max_right _ _) (Option.isSome_iff_exists.2 ⟨_, htb s⟩),
          htb s]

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
public def FrameAgree (pub : SlotSet) (fst : Side → Flat.State 64) : Prop :=
  (fst .left).frame.dataAddr = (fst .right).frame.dataAddr ∧
    ∀ k, pub k → (fst .left).frame.slots k = (fst .right).frame.slots k

/-- Two non-stuck Flat outcomes match in shape, satisfy the postcondition or branch `FrameAgree`
invariant, and preserve both worlds. -/
@[expose]
public def OutcomeAgree (post : SlotSet) (brs : Nat → SlotSet) (w₁ w₂ : World) :
    Flat.Outcome 64 → Flat.Outcome 64 → Prop
  | .normal s₁, .normal s₂ => FrameAgree post (Side.pair s₁ s₂) ∧ s₁.world = w₁ ∧ s₂.world = w₂
  | .branch d₁ s₁, .branch d₂ s₂ =>
    d₁ = d₂ ∧ FrameAgree (brs d₁) (Side.pair s₁ s₂) ∧ s₁.world = w₁ ∧ s₂.world = w₂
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
    ∀ {lctx : Side → Flat.LeakCtx 64} {f : Side → Nat} {fst : Side → Flat.State 64},
      FrameAgree pub fst →
        (∀ s, ExecOk (lctx s).ctx (f s) stmt (fst s)) →
        SameLeak lctx stmt fst ∧
          OutcomeAgree post brs (fst .left).world (fst .right).world
            (Flat.exec (lctx .left).ctx (f .left) stmt (fst .left))
            (Flat.exec (lctx .right).ctx (f .right) stmt (fst .right))

/-- `SafeFlatBr` specialized to statements without outward branches. -/
public abbrev SafeFlat (pub : SlotSet) (stmt : Flat.Stmt) (post : SlotSet) : Prop :=
  SafeFlatBr pub noBr stmt post

/-- An operand reading in `p` evaluates identically in `FrameAgree p` states. -/
private theorem Operand.eval_eq_of_readsIn {p : SlotSet} {fst : Side → Flat.State 64}
    {op : Flat.Operand} (h : Operand.readsIn p op) (hag : FrameAgree p fst) :
    op.eval (fst .left).frame = op.eval (fst .right).frame := by
  cases op with
  | imm _ => rfl
  | slot k => exact hag.2 k h

/-- Reading in `p` implies reading in `p.add k`. -/
public theorem Operand.readsIn_add {p : SlotSet} {op : Flat.Operand} (k : Nat)
    (h : Operand.readsIn p op) : Operand.readsIn (p.add k) op := by cases op <;> simp_all

/-- `FrameAgree` is monotone along `SlotSet.Le`. -/
public theorem FrameAgree.mono {p q : SlotSet} {fst : Side → Flat.State 64} (hag : FrameAgree p fst)
    (hle : p.Le q) : FrameAgree q fst :=
  ⟨hag.1, fun k hk => hag.2 k (hle k hk)⟩

/-- Two `FrameAgree` witnesses on the same pair of states combine on the union `p.or q`. -/
public theorem FrameAgree.or {p q : SlotSet} {fst : Side → Flat.State 64} (hp : FrameAgree p fst)
    (hq : FrameAgree q fst) : FrameAgree (p.or q) fst :=
  ⟨hp.1, fun k hk => hk.elim (hp.2 k) (hq.2 k)⟩

/-- Equal `dataAddr` and equal slot `s` establish `FrameAgree (.ofSlot s)`. -/
public theorem FrameAgree.ofSlot {fst : Side → Flat.State 64} {s : Nat}
    (hda : (fst .left).frame.dataAddr = (fst .right).frame.dataAddr)
    (hs : (fst .left).frame.slots s = (fst .right).frame.slots s) : FrameAgree (.ofSlot s) fst :=
  ⟨hda, fun _ hk => by rwa [hk]⟩

/-- Equal `dataAddr` and equal operand evaluation establish `FrameAgree (.ofOp op)`. -/
public theorem FrameAgree.ofOp {fst : Side → Flat.State 64} {op : Flat.Operand}
    (hda : (fst .left).frame.dataAddr = (fst .right).frame.dataAddr)
    (hop : op.eval (fst .left).frame = op.eval (fst .right).frame) : FrameAgree (.ofOp op) fst :=
  ⟨hda, fun _ hk => by
    cases op <;> simp at hk
    rwa [hk]⟩

/-- Setting slot `k` to `v₁` and `v₂` in `FrameAgree p` states yields
`FrameAgree (p.set k (v₁ = v₂))`. -/
private theorem FrameAgree.set_eq {p : SlotSet} {fst : Side → Flat.State 64} {k : Nat}
    {v₁ v₂ : Word 64} (hag : FrameAgree p fst) :
    FrameAgree (p.set k (v₁ = v₂))
      (Side.pair { fst .left with frame := (fst .left).frame.set k v₁ }
        { fst .right with frame := (fst .right).frame.set k v₂ }) := by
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

/-- Any normal-reaching execution satisfies `ExecOk` at its chosen fuel. -/
private theorem ExecOk.of_reaches {ctx : Flat.Ctx 64} {stmt : Flat.Stmt} {a b : Flat.State 64}
    (r : Reaches ctx stmt a b) : ExecOk ctx r.choose stmt a :=
  ⟨ne_outOfFuel_of_eq r.choose_spec nofun, by
    rw [r.choose_spec]
    simp⟩

/-- Applying `SafeFlatBr` to two reaching runs yields `SameLeak` and post-state `FrameAgree`. -/
public theorem SafeFlatBr.reaches {pub post brs stmt lctx fst fst'}
    (hs : SafeFlatBr pub brs stmt post) (hag : FrameAgree pub fst)
    (hr : PairReaches (fun s => (lctx s).ctx) stmt fst fst') :
    SameLeak lctx stmt fst ∧ FrameAgree post fst' := by
  obtain ⟨sl, oa⟩ :=
    hs.sound (lctx := lctx) (f := fun s => (hr s).choose) hag fun s => ExecOk.of_reaches (hr s)
  rw [(hr .left).choose_spec, (hr .right).choose_spec] at oa
  exact ⟨sl, oa.1⟩

/-- Any `SafeFlat` statement leaves the external world unchanged when it reaches a normal state. -/
public theorem SafeFlat.reaches_world {pub post : SlotSet} {stmt : Flat.Stmt} {ctx : Flat.Ctx 64}
    {st st' : Flat.State 64} (hs : SafeFlat pub stmt post) (r : Reaches ctx stmt st st') :
    st'.world = st.world := by
  let lc : Flat.LeakCtx 64 := ⟨ctx, fun _ => none, fun _sym _w _ws _m => none⟩
  obtain ⟨_, oa⟩ :=
    hs.sound (lctx := fun _ => lc) (f := fun _ => r.choose) (fst := fun _ => st)
      ⟨rfl, fun _ _ => rfl⟩ fun _ => ExecOk.of_reaches r
  rw [r.choose_spec] at oa
  exact oa.2.1

/-- A `SafeFlat` statement with matching `FrameAgree pub` pre-states satisfies `CtTail`. -/
public theorem CtTail.of_safeFlat {pub post lctx stmt fst final} (hs : SafeFlat pub stmt post)
    (hag : FrameAgree pub fst) : CtTail lctx stmt fst final := fun hr => (hs.reaches hag hr).1

/-- Prepending a `SafeFlat` prefix to a `CtTail` threads `FrameAgree post` into the continuation. -/
public theorem CtTail.seq_safe {pub post lctx first second fst final} (ha : SafeFlat pub first post)
    (hag : FrameAgree pub fst)
    (hb :
      ∀ m,
        PairReaches (fun s => (lctx s).ctx) first fst m →
          FrameAgree post m → CtTail lctx second m final) :
    CtTail lctx (.seq first second) fst final := fun hr => by
  obtain ⟨m, hm⟩ := Side.choose fun s => Reaches.seq_inv (hr s)
  obtain ⟨sl, hag'⟩ := ha.reaches hag fun s => (hm s).1
  exact
    SameLeak.seq_normal ⟨fun s => (hm s).1, sl⟩ (hb m (fun s => (hm s).1) hag' fun s => (hm s).2)

/-- `SafeFlatBr` is monotone under strengthening the precondition and weakening the postcondition
and branch invariants. -/
public theorem SafeFlatBr.weaken {pub pub' post post' brs brs' stmt}
    (hs : SafeFlatBr pub' brs' stmt post') (hpre : pub.Le pub') (hbr : ∀ d, (brs' d).Le (brs d))
    (hpost : post'.Le post) : SafeFlatBr pub brs stmt post := by
  refine ⟨fun {lctx f fst} hag hok => ?_⟩
  obtain ⟨sl, oa⟩ := hs.sound (hag.mono hpre) hok
  refine ⟨sl, ?_⟩
  cases h₁ : Flat.exec (lctx .left).ctx (f .left) stmt (fst .left) <;>
    cases h₂ : Flat.exec (lctx .right).ctx (f .right) stmt (fst .right) <;>
    rw [h₁, h₂] at oa
  all_goals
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

/-- Weakening `pub.set t P` to `pub.set t False` drops publicity of temporary slot `t` via
`weaken_post`. -/
public theorem SafeFlatBr.set_false {pub : SlotSet} {brs : Nat → SlotSet} {stmt : Flat.Stmt}
    {t : Nat} {P : Prop} (hs : SafeFlatBr pub brs stmt (pub.set t P)) :
    SafeFlatBr pub brs stmt (pub.set t False) :=
  hs.weaken_post fun k hk => by
    by_cases h : k = t <;> simp [h] at hk ⊢
    exact hk

/-- Equal initial worlds preserve `OutcomeAgree`. -/
private theorem OutcomeAgree.of_worlds {post brs w₁ w₁' w₂ w₂' o₁ o₂} (hw₁ : w₁' = w₁)
    (hw₂ : w₂' = w₂) (h : OutcomeAgree post brs w₁' w₂' o₁ o₂) :
    OutcomeAgree post brs w₁ w₂ o₁ o₂ := by
  rw [hw₁, hw₂] at h
  exact h

/-- Positive-fuel constructor for `SafeFlatBr`, unpacking `f s = f' s + 1` once. -/
private theorem SafeFlatBr.of_pos {pub post brs stmt}
    (h :
      ∀ {lctx : Side → Flat.LeakCtx 64} {f : Side → Nat} {fst : Side → Flat.State 64},
        FrameAgree pub fst →
          (∀ s, ExecOk (lctx s).ctx (f s + 1) stmt (fst s)) →
          SameLeak lctx stmt fst ∧
            OutcomeAgree post brs (fst .left).world (fst .right).world
              (Flat.exec (lctx .left).ctx (f .left + 1) stmt (fst .left))
              (Flat.exec (lctx .right).ctx (f .right + 1) stmt (fst .right))) :
    SafeFlatBr pub brs stmt post :=
  ⟨fun {lctx f fst} hag hok => by
    obtain ⟨f', hf'⟩ := Side.choose fun s => exec_pos (hok s).notOutOfFuel
    simpa only [← hf'] using h (f := f') hag fun s => by simpa only [← hf' s] using hok s⟩

/-- Transfers `ExecOk` from a compound statement at `f + 1` to a sub-statement at `f`. -/
private theorem execOk_sub {w f : Nat} {ctx : Flat.Ctx w} {stmt s' : Flat.Stmt} {st : Flat.State w}
    (h : ExecOk ctx (f + 1) s' st)
    (hstep :
      (Flat.exec ctx f stmt st = .outOfFuel → Flat.exec ctx (f + 1) s' st = .outOfFuel) ∧
        (Flat.exec ctx f stmt st = .stuck → Flat.exec ctx (f + 1) s' st = .stuck)) :
    ExecOk ctx f stmt st :=
  ⟨fun e => h.notOutOfFuel (hstep.1 e), fun e => h.notStuck (hstep.2 e)⟩

/-- Sequential composition for `SafeFlatBr`. -/
public theorem SafeFlatBr.seq {pub mid post : SlotSet} {brs : Nat → SlotSet}
    {first second : Flat.Stmt} (ha : SafeFlatBr pub brs first mid)
    (hb : SafeFlatBr mid brs second post) : SafeFlatBr pub brs (.seq first second) post :=
  SafeFlatBr.of_pos fun {lctx f fst} hag hok => by
    obtain ⟨pa, oa⟩ :=
      ha.sound (lctx := lctx) (f := f) hag fun s =>
        execOk_sub (hok s) ⟨fun e => by simp [Flat.exec, e], fun e => by simp [Flat.exec, e]⟩
    obtain ⟨hneL, hnsL⟩ := hok .left
    obtain ⟨hneR, hnsR⟩ := hok .right
    simp only [Flat.exec] at hneL hnsL hneR hnsR ⊢
    cases ea₁ : Flat.exec (lctx .left).ctx (f .left) first (fst .left) <;>
      cases ea₂ : Flat.exec (lctx .right).ctx (f .right) first (fst .right) <;>
      simp only [ea₁, ea₂] at oa hneL hnsL hneR hnsR ⊢
    all_goals
      first
      | exact False.elim oa
      | ( obtain ⟨pb, ob⟩ :=
            hb.sound (lctx := lctx) (f := f) oa.1 (Side.both ⟨hneL, hnsL⟩ ⟨hneR, hnsR⟩)
          exact
            ⟨SameLeak.seq_normal ⟨Side.both ⟨_, ea₁⟩ ⟨_, ea₂⟩, pa⟩ pb, ob.of_worlds oa.2.1 oa.2.2⟩)
      | exact ⟨SameLeak.seq_stop (Side.both ⟨_, .inl ⟨_, _, ea₁⟩⟩ ⟨_, .inl ⟨_, _, ea₂⟩⟩) pa, oa⟩
      | exact ⟨SameLeak.seq_stop (Side.both ⟨_, .inr ⟨_, _, ea₁⟩⟩ ⟨_, .inr ⟨_, _, ea₂⟩⟩) pa, oa⟩

/-- Conditional branch rule for `SafeFlatBr` on a public condition operand. -/
public theorem SafeFlatBr.ite {pub post brs cond thenBr elseBr} (hc : Operand.readsIn pub cond)
    (ht : SafeFlatBr pub brs thenBr post) (he : SafeFlatBr pub brs elseBr post) :
    SafeFlatBr pub brs (.ite cond thenBr elseBr) post :=
  SafeFlatBr.of_pos fun {lctx f fst} hag hok => by
    obtain ⟨hneL, hnsL⟩ := hok .left
    obtain ⟨hneR, hnsR⟩ := hok .right
    have hce := Operand.eval_eq_of_readsIn hc hag
    simp only [Flat.exec] at hneL hnsL hneR hnsR ⊢
    by_cases hz : cond.eval (fst .left).frame = 0
    · have hz₂ : cond.eval (fst .right).frame = 0 := by rwa [← hce]
      simp only [hz, hz₂, ↓reduceIte] at hneL hnsL hneR hnsR ⊢
      obtain ⟨pe, oe⟩ := he.sound (lctx := lctx) (f := f) hag (Side.both ⟨hneL, hnsL⟩ ⟨hneR, hnsR⟩)
      exact ⟨SameLeak.ite_false (Side.both hz hz₂) pe, oe⟩
    · have hz₂ : cond.eval (fst .right).frame ≠ 0 := by rwa [← hce]
      simp only [hz, hz₂, ↓reduceIte] at hneL hnsL hneR hnsR ⊢
      obtain ⟨pt, ot⟩ := ht.sound (lctx := lctx) (f := f) hag (Side.both ⟨hneL, hnsL⟩ ⟨hneR, hnsR⟩)
      exact ⟨SameLeak.ite_true (Side.both hz hz₂) pt, ot⟩

/-- Block rule for `SafeFlatBr`, catching `branch 0` into `post` and shifting outer branches. -/
private theorem SafeFlatBr.block {pub post : SlotSet} {brs : Nat → SlotSet} {body : Flat.Stmt}
    (hb :
      SafeFlatBr pub
        (fun
          | 0 => post
          | d + 1 => brs d)
        body post) :
    SafeFlatBr pub brs (.block body) post :=
  SafeFlatBr.of_pos fun {lctx f fst} hag hok => by
    obtain ⟨pb, ob⟩ :=
      hb.sound (lctx := lctx) (f := f) hag fun s =>
        execOk_sub (hok s) ⟨fun e => by simp [Flat.exec, e], fun e => by simp [Flat.exec, e]⟩
    simp only [Flat.exec]
    cases eb₁ : Flat.exec (lctx .left).ctx (f .left) body (fst .left) <;>
      cases eb₂ : Flat.exec (lctx .right).ctx (f .right) body (fst .right) <;>
      simp only [eb₁, eb₂] at ob ⊢
    all_goals
      first
      | exact False.elim ob
      | exact ⟨pb.block, ob⟩
      | ( obtain ⟨rfl, hd, hw⟩ := ob
          rename_i d₁ _ _
          cases d₁ <;>
            first
            | exact ⟨pb.block, hd, hw.1, hw.2⟩
            | exact ⟨pb.block, rfl, hd, hw.1, hw.2⟩)

/-- Loop rule for `SafeFlatBr`, invariant under `branch 0` and shifting outer exits. -/
private theorem SafeFlatBr.loop {pub post : SlotSet} {brs : Nat → SlotSet} {body : Flat.Stmt}
    (hb :
      SafeFlatBr pub
        (fun
          | 0 => pub
          | d + 1 => brs d)
        body post) :
    SafeFlatBr pub brs (.loop body) post :=
  ⟨fun {lctx f fst} hag hok => by
    suffices
      ∀ f₁ f₂ (fst : Side → Flat.State 64),
        FrameAgree pub fst →
          ExecOk (lctx .left).ctx f₁ (.loop body) (fst .left) →
          ExecOk (lctx .right).ctx f₂ (.loop body) (fst .right) →
          SameLeak lctx (.loop body) fst ∧
            OutcomeAgree post brs (fst .left).world (fst .right).world
              (Flat.exec (lctx .left).ctx f₁ (.loop body) (fst .left))
              (Flat.exec (lctx .right).ctx f₂ (.loop body) (fst .right))
      from this (f .left) (f .right) fst hag (hok .left) (hok .right)
    intro f₁
    induction f₁ with
    | zero => exact fun _ _ _ hL _ => absurd rfl hL.notOutOfFuel
    | succ f₁ ih =>
      intro f₂ fst hag hL hR
      obtain ⟨f₂, rfl⟩ := exec_pos hR.notOutOfFuel
      have hokP : ∀ s, ExecOk (lctx s).ctx (Side.pair f₁ f₂ s + 1) (.loop body) (fst s) :=
        Side.both hL hR
      obtain ⟨pb, ob⟩ :=
        hb.sound (lctx := lctx) (f := Side.pair f₁ f₂) hag fun s =>
          execOk_sub (hokP s)
            ⟨fun e => by
              simp only [Flat.exec]
              rw [e], fun e => by
              simp only [Flat.exec]
              rw [e]⟩
      obtain ⟨hneL, hnsL⟩ := hL
      obtain ⟨hneR, hnsR⟩ := hR
      simp only [Flat.exec, Side.pair] at ob hneL hnsL hneR hnsR ⊢
      cases eb₁ : Flat.exec (lctx .left).ctx f₁ body (fst .left) <;>
        cases eb₂ : Flat.exec (lctx .right).ctx f₂ body (fst .right) <;>
        simp only [eb₁, eb₂] at ob hneL hnsL hneR hnsR ⊢
      all_goals
        first
        | exact False.elim ob
        | exact ⟨SameLeak.loop_stop (Side.both ⟨_, .inl ⟨_, eb₁⟩⟩ ⟨_, .inl ⟨_, eb₂⟩⟩) pb, ob⟩
        |
          exact
            ⟨SameLeak.loop_stop
                (Side.both ⟨_, .inr (.inr ⟨_, _, eb₁⟩)⟩ ⟨_, .inr (.inr ⟨_, _, eb₂⟩)⟩) pb,
              ob⟩
        | ( obtain ⟨rfl, hd, hw⟩ := ob
            rename_i d₁ _ _
            cases d₁ with
            | zero =>
              obtain ⟨pl, ol⟩ := ih f₂ _ hd ⟨hneL, hnsL⟩ ⟨hneR, hnsR⟩
              exact ⟨SameLeak.loop_step (Side.both ⟨_, eb₁⟩ ⟨_, eb₂⟩) pb pl, ol.of_worlds hw.1 hw.2⟩
            | succ _ =>
              exact
                ⟨SameLeak.loop_stop
                    (Side.both ⟨_, .inr (.inl ⟨_, _, eb₁⟩)⟩ ⟨_, .inr (.inl ⟨_, _, eb₂⟩)⟩) pb,
                  rfl, hd, hw.1, hw.2⟩)⟩

/-- `SafeFlatBr` rule for `.skip`. -/
public theorem SafeFlatBr.skip {pub : SlotSet} {brs : Nat → SlotSet} :
    SafeFlatBr pub brs .skip pub :=
  SafeFlatBr.of_pos fun hag _ => ⟨⟨fun _ => 1, rfl, rfl⟩, hag, rfl, rfl⟩

/-- `SafeFlatBr` rule for `.tick`. -/
public theorem SafeFlatBr.tick {pub : SlotSet} {brs : Nat → SlotSet} {n : Nat} :
    SafeFlatBr pub brs (.tick n) pub :=
  SafeFlatBr.of_pos fun hag _ => ⟨⟨fun _ => 1, rfl, rfl⟩, hag, rfl, rfl⟩

/-- `SafeFlatBr` rule for `.ret`. -/
public theorem SafeFlatBr.ret {pub post : SlotSet} {brs : Nat → SlotSet} {ops : List Flat.Operand} :
    SafeFlatBr pub brs (.ret ops) post :=
  SafeFlatBr.of_pos fun _ _ => ⟨⟨fun _ => 1, rfl, rfl⟩, rfl, rfl⟩

/-- `SafeFlatBr` rule for `.br`. -/
public theorem SafeFlatBr.br {pub post : SlotSet} {brs : Nat → SlotSet} {d : Nat}
    (h : pub.Le (brs d)) : SafeFlatBr pub brs (.br d) post :=
  SafeFlatBr.of_pos fun hag _ => ⟨⟨fun _ => 1, rfl, rfl⟩, rfl, hag.mono h, rfl, rfl⟩

/-- `SafeFlatBr` rule for `.frameAddr`, adding `dst` to `pub`. -/
public theorem SafeFlatBr.frameAddr {pub : SlotSet} {brs : Nat → SlotSet} {dst off : Nat} :
    SafeFlatBr pub brs (.frameAddr dst off) (pub.add dst) :=
  SafeFlatBr.of_pos fun hag _ =>
    ⟨⟨fun _ => 1, rfl, rfl⟩,
      hag.set_eq.mono fun i hi => by by_cases h : i = dst <;> simp_all [hag.1], rfl, rfl⟩

/-- `SafeFlatBr` rule for `.mov`. -/
public theorem SafeFlatBr.mov {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} :
    SafeFlatBr pub brs (.mov dst src) (pub.set dst (Operand.readsIn pub src)) :=
  SafeFlatBr.of_pos fun hag _ =>
    ⟨⟨fun _ => 1, rfl, rfl⟩,
      hag.set_eq.mono fun k hk => by
        by_cases h : k = dst <;> simp [h] at hk ⊢
        · exact Operand.eval_eq_of_readsIn hk hag
        · exact hk,
      rfl, rfl⟩

/-- `SafeFlatBr` rule for `.mov` from a public operand, adding `dst` to `pub`. -/
private theorem SafeFlatBr.mov_pub {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {src : Flat.Operand} (h : Operand.readsIn pub src) :
    SafeFlatBr pub brs (.mov dst src) (pub.add dst) :=
  SafeFlatBr.mov.weaken_post fun k hk => by by_cases heq : k = dst <;> simp_all

/-- `SafeFlatBr` rule for `.load` from a public base operand. -/
public theorem SafeFlatBr.load {pub : SlotSet} {brs : Nat → SlotSet} {dst off : Nat}
    {w : Flat.Width} {base : Flat.Operand} (hb : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.load dst w base off) (pub.set dst False) :=
  SafeFlatBr.of_pos fun {lctx f fst} hag hok => by
    have hnsL := (hok .left).notStuck
    have hnsR := (hok .right).notStuck
    simp only [Flat.exec, Flat.execSimple] at hnsL hnsR ⊢
    cases hr₁ :
      loadWord 64 (fst .left).mem w.bytes (effectiveAddr (base.eval (fst .left).frame) off)
    · exact absurd (by simp [hr₁]) hnsL
    cases hr₂ :
      loadWord 64 (fst .right).mem w.bytes (effectiveAddr (base.eval (fst .right).frame) off)
    · exact absurd (by simp [hr₂]) hnsR
    exact
      ⟨⟨fun _ => 1, by
          simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁, hr₂, Option.map_some]
          rw [Operand.eval_eq_of_readsIn hb hag], by
          simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hr₁]⟩,
        hag.set_eq.mono fun k hk => by by_cases h : k = dst <;> simp_all, rfl, rfl⟩

/-- `SafeFlatBr` rule for `.store` to a public base operand. -/
public theorem SafeFlatBr.store {pub : SlotSet} {brs : Nat → SlotSet} {w : Flat.Width}
    {base src : Flat.Operand} {off : Nat} (hb : Operand.readsIn pub base) :
    SafeFlatBr pub brs (.store w base off src) pub :=
  SafeFlatBr.of_pos fun {lctx f fst} hag hok => by
    have hnsL := (hok .left).notStuck
    have hnsR := (hok .right).notStuck
    simp only [Flat.exec, Flat.execSimple] at hnsL hnsR ⊢
    cases hw₁ :
      storeWord (fst .left).mem w.bytes (effectiveAddr (base.eval (fst .left).frame) off)
        (src.eval (fst .left).frame)
    · exact absurd (by simp [hw₁]) hnsL
    cases hw₂ :
      storeWord (fst .right).mem w.bytes (effectiveAddr (base.eval (fst .right).frame) off)
        (src.eval (fst .right).frame)
    · exact absurd (by simp [hw₂]) hnsR
    exact
      ⟨⟨fun _ => 1, by
          simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁, hw₂, Option.map_some]
          rw [Operand.eval_eq_of_readsIn hb hag], by
          simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hw₁]⟩,
        hag, rfl, rfl⟩

/-- General `SafeFlatBr` rule for `.bin`, requiring public operands when variable-latency. -/
private theorem SafeFlatBr.bin {pub brs dst op lhs rhs}
    (hs : op.isVarLatency = true → Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs) :
    SafeFlatBr pub brs (.bin dst op lhs rhs)
      (pub.set dst (Operand.readsIn pub lhs ∧ Operand.readsIn pub rhs)) :=
  SafeFlatBr.of_pos fun hag _ => by
    simp only [Flat.exec, Flat.execSimple]
    refine
      ⟨⟨fun _ => 1, by
          by_cases hv : op.isVarLatency = true <;>
            simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv,
              fun h => Operand.eval_eq_of_readsIn (hs h).1 hag,
              fun h => Operand.eval_eq_of_readsIn (hs h).2 hag],
          by
          by_cases hv : op.isVarLatency = true <;> simp [Flat.Stmt.leak, Flat.Stmt.leakSimple, hv]⟩,
        hag.set_eq.mono fun k hk => ?_, rfl, rfl⟩
    by_cases h : k = dst <;> simp [h] at hk ⊢
    · rw [Operand.eval_eq_of_readsIn hk.1 hag, Operand.eval_eq_of_readsIn hk.2 hag]
    · exact hk

/-- `SafeFlatBr` rule for a fixed-latency `.bin` operation. -/
public theorem SafeFlatBr.bin_nvl {pub : SlotSet} {brs : Nat → SlotSet} {dst : Nat}
    {op : Flat.BinOp} {lhs rhs : Flat.Operand} (hnvl : op.isVarLatency = false) :
    SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.set dst False) :=
  (SafeFlatBr.bin fun h => by cases hnvl.symm.trans h).set_false

/-- `SafeFlatBr` rule for `.bin` on two public operands, adding `dst` to `pub`. -/
public theorem SafeFlatBr.bin_pub {pub brs dst op lhs rhs} (hl : Operand.readsIn pub lhs)
    (hr : Operand.readsIn pub rhs) : SafeFlatBr pub brs (.bin dst op lhs rhs) (pub.add dst) :=
  (SafeFlatBr.bin fun _ => ⟨hl, hr⟩).weaken_post fun k hk => by by_cases h : k = dst <;> simp_all

/-- A list of `pub`-invariant `SafeFlatBr` statements composes via `seqs`. -/
private theorem SafeFlatBr.seqs_inv {pub : SlotSet} {brs : Nat → SlotSet} {xs : List Flat.Stmt}
    (h : ∀ x ∈ xs, SafeFlatBr pub brs x pub) : SafeFlatBr pub brs (seqs xs) pub := by
  induction xs with
  | nil => exact .skip
  | cons x rest ih =>
    cases rest with
    | nil => exact h x (by simp)
    | cons y ys => exact .seq (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

/-- A `pub`-invariant prefix list and a non-empty `seqs` tail compose under `SafeFlatBr`. -/
private theorem SafeFlatBr.seqs_prefix {pub post brs xs ys} (hne : ys ≠ [])
    (hx : ∀ x ∈ xs, SafeFlatBr pub brs x pub) (hy : SafeFlatBr pub brs (seqs ys) post) :
    SafeFlatBr pub brs (seqs (xs ++ ys)) post := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    cases hxs : xs ++ ys with
    | nil => exact absurd (List.append_eq_nil_iff.1 hxs).2 hne
    | cons _ _ =>
      simpa only [List.cons_append, hxs, seqs] using
        SafeFlatBr.seq (hx x (by simp)) (by simpa [hxs] using ih fun z hz => hx z (by simp [hz]))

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

/-- Fixed-latency `.bin` updating slot `t` with an immediate right operand preserves `pub.set t P`. -/
private theorem SafeFlatBr.bin_imm_self {pub : SlotSet} {t : Nat} {op : Flat.BinOp} {imm : Nat}
    {P : Prop} (hnvl : op.isVarLatency = false) :
    SafeFlat (pub.set t P) (.bin t op (.slot t) (.imm imm)) (pub.set t P) :=
  (SafeFlatBr.bin fun h => by cases hnvl.symm.trans h).weaken_post fun k hk => by
    by_cases h : k = t <;> simp [h, Operand.readsIn, SlotSet.set] at hk ⊢
    · exact hk
    · exact hk

/-- `Lower.canonOf` preserves every public slot in `pub`. -/
private theorem safe_canonOf {pub : SlotSet} (s : Scalar) (r : Nat) :
    SafeFlat pub (Lower.canonOf .w64 s r) pub := by
  have heq : pub.set r (pub r) = pub := funext fun k => by by_cases h : k = r <;> simp [h]
  simp only [Lower.canonOf]
  split <;> try split
  all_goals
    first
    | exact .skip
    | ( rw [← heq]
        exact SafeFlatBr.bin_imm_self rfl)
    | ( rw [← heq]
        exact .seq (SafeFlatBr.bin_imm_self rfl) (SafeFlatBr.bin_imm_self rfl))

/-- `Lower.sext32` is `SafeFlat` and keeps `t` public when `op` reads in `pub`. -/
private theorem safe_sext32 {pub : SlotSet} (t : Nat) (op : Flat.Operand) :
    SafeFlat pub (Lower.sext32 t op) (pub.set t (Operand.readsIn pub op)) :=
  .seq
    ((SafeFlatBr.bin (op := .shl) fun h => by cases h).weaken_post fun k hk => by
      by_cases h : k = t <;> simp [h] at hk ⊢ <;> exact hk)
    (SafeFlatBr.bin_imm_self rfl)

/-- `Lower.maskOf` preserves `pub` when all destination slots lie above `pub`'s bound. -/
public theorem safe_maskOf {pub : SlotSet} {ty : Ty} {dsts : List Nat} {n : Nat}
    (_hb : pub.Bounded n) (_hd : ∀ d ∈ dsts, n ≤ d) :
    SafeFlat pub (Lower.maskOf .w64 ty dsts) pub := by
  cases ty <;> rcases dsts with _ | ⟨d, _ | _⟩ <;>
    first
    | exact .skip
    | exact safe_canonOf _ d

/-- `Lower.convWNarrow` is `SafeFlat` and tracks publicity of `src` into `t`. -/
public theorem safe_convWNarrow {pub : SlotSet} (s : Scalar) (t : Nat) (src : Flat.Operand) :
    SafeFlat pub (Lower.convWNarrow .w64 s t src) (pub.set t (Operand.readsIn pub src)) := by
  simp only [Lower.convWNarrow]
  split
  · split
    · exact .seq .mov (safe_canonOf s t)
    · exact
        (SafeFlatBr.bin fun h => by cases h).weaken_post fun k hk => by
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
      SafeFlatBr.bin fun hv =>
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
      · exact safe_canonOf ty t
      · exact SafeFlatBr.bin_imm_self rfl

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

/-- `Lower.bytesToWord` is `SafeFlat` when the source address slot is public and `dst` is fresh. -/
private theorem safe_bytesToWord {pub alloc after size src offset dst code}
    (hb : pub.Bounded alloc.nextSlot) (hsrc : pub src) (hdst : pub.Bounded dst)
    (hlow : Lower.bytesToWord 8 size src offset dst alloc = .ok (code, after)) :
    SafeFlat pub code pub ∧ alloc.nextSlot ≤ after.nextSlot := by
  obtain ⟨rfl, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.bytesToWord] using hlow)
  refine
    ⟨SafeFlatBr.seqs_cons (SafeFlatBr.mov.drop_noBr hdst (Nat.le_refl _))
        (safe_flatMap fun _ _ st hs => by
          rcases (by simpa using hs) with rfl | rfl | rfl
          · exact (SafeFlatBr.load (by simpa using hsrc)).drop_noBr hb (Nat.le_refl _)
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr hb (Nat.le_refl _)
          · exact (SafeFlatBr.bin_nvl rfl).drop_noBr hdst (Nat.le_refl _)),
      Nat.le_succ _⟩

/-- `Lower.wordLoop` is `SafeFlat` when every bumped address slot is public and the body piece
preserves `pub.add alloc.nextSlot`. -/
private theorem safe_wordLoop {pub alloc after wb words addrs piece code}
    (haddrs : ∀ a ∈ addrs, pub a)
    (hpiece : ∀ brs', SafeFlatBr (pub.add alloc.nextSlot) brs' piece (pub.add alloc.nextSlot))
    (hlow : Lower.wordLoop wb words addrs piece alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  have h1 := freshSlot_bind_ok (by simpa only [Lower.wordLoop] using hlow)
  obtain ⟨_, _, h3⟩ := mBind_ok (freshSlot_bind_ok h1)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h3.2
  let inv := pub.add alloc.nextSlot
  let brL : Nat → SlotSet := fun
    | 0 => inv
    | 1 => pub
    | _ => noBr 0
  have hbody :
    SafeFlatBr inv brL
      (seqs
        ((piece :: addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wb)) ++
          [.bin alloc.nextSlot .add (.slot alloc.nextSlot) (.imm 1), .br 0]))
      pub :=
    SafeFlatBr.seqs_prefix (by simp)
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hm
        · exact hpiece brL
        · obtain ⟨_, ha, rfl⟩ := List.mem_map.1 hm
          exact
            (SafeFlatBr.bin_pub (by simp [inv, haddrs _ ha]) (by simp)).weaken_post fun _ => Or.inr)
      (.seq ((SafeFlatBr.bin_pub (by simp [inv]) (by simp)).weaken_post fun _ => Or.inr)
        (SafeFlatBr.br fun _ h => h))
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
      SafeFlatBr.seqs_inv fun _ hs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
        exact .store hdst
  · obtain ⟨_, _, hacc⟩ :=
      mBind_ok (freshSlot_bind_ok (by simpa only [Lower.zeroBytes, hle, ↓reduceIte] using hlow))
    obtain ⟨_, _, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    exact
      .seq (SafeFlatBr.mov_pub hdst)
        ((SafeFlatBr.seqs_cons
            (safe_wordLoop (pub := pub.add alloc.nextSlot) (fun _ ha => by simp_all)
              (fun _ => .store (by simp)) hlp.1)
            (SafeFlatBr.seqs_inv fun _ hs => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
              exact .store (by simp))).drop_add)

/-- `Lower.copyBytes` is `SafeFlat` when source and destination address slots are public. -/
private theorem safe_copyBytes {pub alloc after size src srcOff dst dstOff code}
    (hb : pub.Bounded alloc.nextSlot) (hsrc : pub src) (hdst : pub dst)
    (hlow : Lower.copyBytes 8 size src srcOff dst dstOff alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  have h1 := freshSlot_bind_ok (by simpa only [Lower.copyBytes] using hlow)
  by_cases hle : size ≤ unrollLimit
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [hle, ↓reduceIte] using h1)
    exact
      safe_flatMap fun _ _ _ hs => by
        rcases (by simpa using hs) with rfl | rfl
        · exact (SafeFlatBr.load (by simpa using hsrc)).drop_noBr hb (Nat.le_refl _)
        · exact .store hdst
  · have h2 := freshSlot_bind_ok (by simpa only [hle, ↓reduceIte] using h1)
    obtain ⟨_, a₁, hacc⟩ := mBind_ok (freshSlot_bind_ok h2)
    obtain ⟨_, _, hlp⟩ := mBind_ok hacc.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlp.2
    have ha₁ := (accessOf_ok hacc.1).2
    let pub₂ := (pub.add (alloc.nextSlot + 1)).add (alloc.nextSlot + 1 + 1)
    have hld :
      ∀ {p : SlotSet} {br},
        ¬p alloc.nextSlot →
          p (alloc.nextSlot + 1) →
          ∀ w o, SafeFlatBr p br (.load alloc.nextSlot w (.slot (alloc.nextSlot + 1)) o) p :=
      fun hf hp _ _ =>
      (SafeFlatBr.load (by simpa using hp)).weaken_post fun k hk => by
        by_cases heq : k = alloc.nextSlot <;> simp_all
    have hnot₂ : ¬pub₂ alloc.nextSlot := fun h => by
      rcases h with h | h | h
      · omega
      · omega
      · exact Nat.lt_irrefl _ (hb _ h)
    have hnot₃ : ¬(pub₂.add a₁.nextSlot) alloc.nextSlot := fun h => by
      rw [ha₁] at h
      exact
        h.elim
          (fun h => by
            dsimp only at h
            omega)
          hnot₂
    exact
      .seq (SafeFlatBr.mov_pub hsrc)
        (.seq (SafeFlatBr.mov_pub (by simp [hdst]))
          ((SafeFlatBr.seqs_cons
                (safe_wordLoop (pub := pub₂)
                  (fun _ ha => by rcases List.mem_cons.1 ha with rfl | hm <;> simp_all [pub₂])
                  (fun _ => .seq (hld hnot₃ (by simp [pub₂]) _ _) (.store (by simp [pub₂]))) hlp.1)
                (safe_flatMap (pub := pub₂) fun _ _ _ hs => by
                  rcases (by simpa using hs) with rfl | rfl
                  · exact hld hnot₂ (by simp [pub₂]) _ _
                  · exact .store (by simp [pub₂]))).weaken_post
            fun _ hk => .inr (.inr hk)))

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
  have hset1 : ∀ {n P}, (pub.set n P).Le (pub.clear (destWrites (.slot n))) := fun k ⟨hk, hne⟩ => by
    simp_all [destWrites]
  have hset2 : ∀ {g₁ g₂ P Q}, ((pub.set g₁ P).set g₂ Q).Le (pub.clear [g₁, g₂]) :=
    fun k ⟨hk, hne⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    simp [hne.1, hne.2, hk]
  cases dest <;> cases src <;> try exact (M.refuse_ok.1 hlow).elim
  all_goals
    try
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
      first
      | exact SafeFlatBr.skip.weaken_post hcl
      | exact SafeFlatBr.mov.weaken_post hset1
      | exact (SafeFlatBr.seq SafeFlatBr.mov SafeFlatBr.mov).weaken_post hset2
  · rename_i n addr offset
    obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨w, _, h2⟩ := mBind_ok h1.2
    have hld : SafeFlat pub (.load n w (.slot addr) offset) (pub.clear (destWrites (.slot n))) :=
      (SafeFlatBr.load (by simpa using h.srcPub _ _ rfl)).weaken_post hset1
    cases ty with
    | scalar sc =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
      split
      · exact .seq hld (safe_canonOf sc n)
      · exact hld
    | _ =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
      exact hld
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact
      (SafeFlatBr.seq (SafeFlatBr.load (by simpa using h.srcPub _ _ rfl))
            (SafeFlatBr.load (by simp [h.memPairDisj _ _ _ rfl rfl, h.srcPub _ _ rfl]))).weaken_post
        hset2
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨_, _, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    exact (SafeFlatBr.store (by simpa using h.destPub _ _ rfl)).weaken_post hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact
      (SafeFlatBr.seq (SafeFlatBr.store (by simpa using h.destPub _ _ rfl))
            (SafeFlatBr.store (by simpa using h.destPub _ _ rfl))).weaken_post
        hcl
  · obtain ⟨_, _, h1⟩ := mBind_ok (by simpa only [Lower.copy] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h1.2
    exact
      (SafeFlatBr.seq (SafeFlatBr.store (by simpa using h.destPub _ _ rfl))
            (SafeFlatBr.store (by simpa using h.destPub _ _ rfl))).weaken_post
        hcl
  · exact
      (safe_copyBytes h.bounded (h.srcPub _ _ rfl) (h.destPub _ _ rfl)
            (by simpa [Lower.copy, show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post
        hcl

/-- `Lower.copy` from any non-memory source into a destination with public base slot is `SafeFlat`,
instantiating `safe_copy` with vacuous source-memory obligations. -/
public theorem safe_copy_nonMem {pub alloc after ty src dest code} (hb : pub.Bounded alloc.nextSlot)
    (hnm : ∀ a o, src ≠ .mem a o) (hd : DestPub pub dest)
    (hlow : Lower.copy .w64 ty src dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) :=
  safe_copy ⟨hb, fun a o hs => absurd hs (hnm a o), hd, fun a o _ hs _ => absurd hs (hnm a o)⟩ hlow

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
      ∀ addr off,
        src = .mem addr off → addr = alloc.nextSlot ∧ alloc.nextSlot < after.nextSlot := by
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
          obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (by simpa only [hh] using hsrc)
          exact
            ⟨.frameAddr, fun _ _ h =>
              match h with
              | rfl => ⟨rfl, Nat.lt_succ_self _⟩⟩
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
            have := hb k hk
            have := (grows_atomSrc' hstep.1).slots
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
  | unit
  | ref _
    _ =>
    first
    | obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hlow
    | obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.tempFor] using hlow)
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | scalar sc =>
    have hn : ¬(Width.w64.bytes < sc.bytes .w64) := by cases sc <;> decide
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok (by simpa only [Lower.tempFor, hn, ↓reduceIte] using hlow)
    exact ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by simp [destSlots]⟩
  | slice _
    _ =>
    obtain ⟨⟨⟩, rfl⟩ :=
      freshSlot_pure_ok (freshSlot_bind_ok (by simpa only [Lower.tempFor] using hlow))
    exact
      ⟨.skip, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩, fun _ hn => by
        simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
        omega⟩
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    obtain ⟨_, _, had⟩ := mBind_ok (by simpa only [Lower.tempFor] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := freshSlot_pure_ok had.2
    have hns := (allocData_ok had.1).2.2
    exact
      ⟨.frameAddr, fun _ _ h =>
        match h with
        | rfl => hns,
        fun _ _ h =>
        match h with
        | rfl => rfl,
        fun _ _ h =>
        match h with
        | rfl => by simp [hns],
        fun _ hn => by
        simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
        omega⟩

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
  | words _ _ =>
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
      obtain ⟨_, _, hfirst⟩ := mBind_ok (freshSlot_bind_ok hlow)
      obtain ⟨hf, hle₁⟩ :=
        safe_bytesToWord (SlotSet.bounded_mono h.bounded (Nat.le_succ _)) (h.srcPub a o rfl)
          h.bounded hfirst.1
      have hb₁ := SlotSet.bounded_mono h.bounded (Nat.le_trans (Nat.le_succ _) hle₁)
      have hrest := hfirst.2
      split at hrest
      · split at hrest <;> obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hrest
        · exact .seq hf (.seq (safe_sext32 _ _) .ret)
        · exact .seq hf .ret
      · obtain ⟨_, _, hsec⟩ := mBind_ok (freshSlot_bind_ok hrest)
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hsec.2
        exact
          .seq hf
            (.seq
              (safe_bytesToWord (SlotSet.bounded_mono hb₁ (Nat.le_succ _)) (h.srcPub a o rfl) hb₁
                  hsec.1).1
              .ret)
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow
  | hidden bytes =>
    cases src with
    | mem a o =>
      obtain ⟨_, _, hc⟩ := mBind_ok (by simpa only [Lower.emitReturn, hr] using hlow)
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hc.2
      exact
        .seq
          (safe_copy (src := .mem a o) (dest := .mem scope.hiddenSlot 0)
            ⟨h.bounded, fun _ _ hm =>
              match hm with
              | rfl => h.srcPub a o rfl,
              fun _ _ hm =>
              match hm with
              | rfl => h.hiddenPub bytes hr,
              by rintro _a _o _g _h ⟨⟩⟩
            (by
              rw [← h.width]
              exact hc.1))
          .ret
    | _ => simp [Lower.emitReturn, hr, M.refuse_ok] at hlow

/-- One parameter's entry code composes with the remaining `Lower.lowerParams` code. -/
private theorem safe_lowerParam_bind {v c params after a} {rest : M Lower.Params}
    (hc : SafeFlat (fun _ => False) c (fun _ => False))
    (hr : ∀ {p a₁ a₂}, rest a₁ = .ok (p, a₂) → SafeFlat (fun _ => False) p.entry (fun _ => False))
    (hs :
      ((pure (v, c) >>= fun p =>
              rest >>= fun r => pure (Lower.Params.mk (p.1 :: r.vars) (p.2.seq r.entry))) :
            M Lower.Params)
          a =
        .ok (params, after)) :
    SafeFlat (fun _ => False) params.entry (fun _ => False) := by
  obtain ⟨_, _, h2⟩ := mBind_ok (mPure_bind_ok hs)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
  exact .seq hc (hr h2.1)

/-- `Lower.lowerParams` entry code is `SafeFlat` from an empty public slot set. -/
public theorem safe_lowerParams {body tys clss slot count alloc after params}
    (h : Lower.lowerParams .w64 body tys clss slot count alloc = .ok (params, after)) :
    SafeFlat (fun _ => False) params.entry (fun _ => False) := by
  have hwb : ∀ n, (SlotSet.add (fun _ => False) n).Bounded (n + 1) := fun _ =>
    SlotSet.bounded_add (fun _ => False.elim) (Nat.le_refl _)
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
      have hmem :
        ∀ {bytes} {a₁ : Alloc} {off c₁ a₂},
          Lower.wordToBytes 8 bytes (.slot slot) a₁.nextSlot 0
                { a₁ with nextSlot := a₁.nextSlot + 1 } =
              .ok (c₁, a₂) →
            SafeFlat (fun _ => False) (.seq (.frameAddr a₁.nextSlot off) c₁) (fun _ => False) :=
        fun h3 => (SafeFlatBr.seq .frameAddr (safe_wordToBytes (hwb _) (by simp) h3)).drop_add
      cases cls with
      | none
      | ref
      | slice => exact safe_lowerParam_bind .skip (fun hr => ih hr) h
      | word bytes =>
        cases ty with
        | scalar s =>
          dsimp only at h
          split at h
          · obtain ⟨_, _, h1⟩ := mBind_ok h
            obtain ⟨_, _, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
            exact safe_lowerParam_bind (hmem h3.1) (fun hr => ih hr) h3.2
          · exact safe_lowerParam_bind (safe_canonOf s slot) (fun hr => ih hr) h
        | _ =>
          obtain ⟨_, _, h1⟩ := mBind_ok h
          obtain ⟨_, _, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
          exact safe_lowerParam_bind (hmem h3.1) (fun hr => ih hr) h3.2
      | wide =>
        dsimp only at h
        split at h
        · obtain ⟨_, a₁, h1⟩ := mBind_ok h
          obtain ⟨_, _, h3⟩ := mBind_ok (freshSlot_bind_ok h1.2)
          obtain ⟨_, _, h4⟩ := mBind_ok h3.2
          exact
            safe_lowerParam_bind
              (SafeFlatBr.seq .frameAddr
                  (.seq (safe_wordToBytes (hwb a₁.nextSlot) (by simp) h3.1)
                    (safe_wordToBytes
                      (SlotSet.bounded_mono (hwb a₁.nextSlot) (grows_wordToBytes' h3.1).slots)
                      (by simp) h4.1))).drop_add
              (fun hr => ih hr) h4.2
        · exact safe_lowerParam_bind .skip (fun hr => ih hr) h

/-- `Lower.atomWide` is `SafeFlat` and preserves `pub`. -/
private theorem safe_atomWide {pub scope alloc after atom res} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot) (hlow : Lower.atomWide scope atom alloc = .ok (res, after)) :
    SafeFlat pub res.1 pub := by
  obtain ⟨rS, _, hsrc⟩ := mBind_ok (by simpa only [atomWide] using hlow)
  rcases rS with ⟨_, src, _⟩
  have hsrcOut := safe_atomSrc_step (pub := pub) hb hsrc.1
  have htail := hsrc.2
  cases src with
  | wide _ _ =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact hsrcOut.safe
  | mem addr off =>
    simp only [hsw, show Width.w64.bytes = 8 by rfl] at htail
    have h1 := freshSlot_bind_ok htail
    obtain ⟨_, _, hacc⟩ := mBind_ok (freshSlot_bind_ok h1)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hacc.2
    obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
    obtain rfl := hsrcOut.memSlot addr off rfl
    exact
      (SafeFlatBr.seq hsrcOut.safe
          (.seq ((SafeFlatBr.load (by simp)).drop_noBr hsrcOut.bounded (Nat.le_refl _))
            ((SafeFlatBr.load (by simp)).drop_noBr hsrcOut.bounded (Nat.le_succ _)))).drop_add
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
    obtain ⟨_, _, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hstep.2
    exact safe_atomOperand hsw hb hstep.1
  | slice =>
    obtain ⟨r₁, _, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    rcases r₁ with ⟨_, src, _⟩
    have htail := hstep.2
    cases src <;> try simp [M.refuse_ok] at htail
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 htail
    exact (safe_atomSrc_step (pub := pub) hb hstep.1).safe
  | wide =>
    obtain ⟨_, _, hwide⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hwide.2
    exact safe_atomWide hsw hb hwide.1
  | word bytes =>
    obtain ⟨r₁, _, hstep⟩ := mBind_ok (by simpa only [Lower.argWords] using hlow)
    rcases r₁ with ⟨_, src, _⟩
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
      obtain ⟨_, _, hrd⟩ := mBind_ok (freshSlot_bind_ok htail)
      obtain rfl := hsrcOut.memSlot addr off rfl
      have hrd_sf :=
        (safe_bytesToWord (pub := pub.add alloc.nextSlot)
            (SlotSet.bounded_mono hsrcOut.bounded (Nat.le_succ _)) (by simp) hsrcOut.bounded
            hrd.1).1.drop_add
      have hrest := hrd.2
      split at hrest <;> obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hrest
      · exact .seq hsrcOut.safe (.seq hrd_sf ((safe_sext32 _ _).drop_noBr hb hg.slots))
      · exact .seq hsrcOut.safe hrd_sf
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
    have hm1 := hm.1
    cases d <;> simp [memDest, M.refuse_ok] at hm1
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 hm1
    obtain ⟨_, _, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    have htOut := safe_tempFor (pub := pub) ht.1
    have ha_eq := htOut.memSlot a o rfl
    have hsrc_eq := htOut.memSrc a o rfl
    subst ha_eq hsrc_eq
    have hb₁ : (pub.add alloc.nextSlot).Bounded a₁.nextSlot :=
      SlotSet.bounded_mono (SlotSet.bounded_add h.bounded (Nat.le_refl _)) (htOut.memBound _ _ rfl)
    exact
      ⟨pub.add alloc.nextSlot,
        .seq htOut.safe ((SafeFlatBr.bin_nvl rfl).drop_noBr hb₁ (Nat.le_refl _)), SlotSet.le_add _,
        SlotSet.bounded_mono (SlotSet.bounded_mono hb₁ (Nat.le_succ _)) (grows_copy' hout.1).slots,
        safe_copy
          ⟨SlotSet.bounded_mono hb₁ (Nat.le_succ _), fun _ _ h' => by
            cases h'
            simp, fun b p hdp => .inr (h.destPub b p hdp), fun _ _ g h' hdg => by
            cases h'
            exact Nat.ne_of_gt (h.pairLt g hdg)⟩
          hout.1,
        by rintro _ _ ⟨⟩⟩

/-- `Lower.resultCodeOf` is `SafeFlat` and clears only `destWrites dest`. -/
public theorem safe_resultCodeOf {pub alloc after ty res dsts dest code}
    (hb : pub.Bounded alloc.nextSlot) (hd : DestPub pub dest)
    (hlow : Lower.resultCodeOf .w64 ty res dsts dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hcl : ∀ {d}, pub.Le (pub.clear (destWrites d)) := fun _ hk => hk.1
  have hskip : ∀ {d}, code = .skip → SafeFlat pub code (pub.clear (destWrites d)) := fun h => by
    rw [h]
    exact SafeFlatBr.skip.weaken_post hcl
  cases res with
  | none
  | hidden _ => exact hskip (M.pure_ok.1 hlow).1.symm
  | words count bytes =>
    match count, dsts with
    | 1, [r] =>
      simp only [Lower.resultCodeOf] at hlow
      split at hlow
      · exact safe_copy_nonMem hb (by rintro _ _ ⟨⟩) hd hlow
      · cases hde : dest with
        | mem a o =>
          rw [hde] at hlow
          exact
            (safe_wordToBytes hb (hd a o hde)
                  (by simpa [show Width.w64.bytes = 8 by rfl] using hlow)).weaken_post
              hcl
        | _ =>
          rw [hde] at hlow
          exact hskip (M.pure_ok.1 hlow).1.symm
    | 2,
      [r1,
        r2] =>
      simp only [Lower.resultCodeOf, not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hlow
      cases hde : dest with
      | mem a o =>
        rw [hde] at hlow
        obtain ⟨c₁, a₁, hlo⟩ := mBind_ok hlow
        obtain ⟨_, _, hhi⟩ := mBind_ok hlo.2
        obtain ⟨rfl, _⟩ := M.pure_ok.1 hhi.2
        have hlo' : Lower.wordToBytes 8 8 (.slot r1) a o alloc = .ok (c₁, a₁) := by
          simpa [show Width.w64.bytes = 8 by rfl] using hlo.1
        exact
          (SafeFlatBr.seq (safe_wordToBytes hb (hd a o hde) hlo')
                (safe_wordToBytes (SlotSet.bounded_mono hb (grows_wordToBytes' hlo').slots)
                  (hd a o hde)
                  (by simpa [show Width.w64.bytes = 8 by rfl] using hhi.1))).weaken_post
            hcl
      | _ =>
        rw [hde] at hlow
        exact hskip (M.pure_ok.1 hlow).1.symm
    | 0, _ | _ + 3, _ | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ =>
      exact hskip (M.pure_ok.1 hlow).1.symm

/-! ## `PairRuns`, `CtState`, `CtInv`, and `ctPub` -/

/-- Ambient pair of 64-bit Core/Flat runs and leakage contexts compared for constant-time
noninterference. This is data, fixed across an expression or function proof. -/
public structure PairRuns where
  /-- 64-bit Core/Flat simulation run on each side -/
  run : Side → Lower.Sim.Run .w64
  /-- Flat leakage context on each side -/
  lctx : Side → Flat.LeakCtx 64

/-- Every reference-typed cell holds identical Core values in both states. -/
@[expose]
public def RefAgree (cells : List LabelCheck.Cell) (st₁ st₂ : Core.State) : Prop :=
  ∀ (idx : Nat) (c : LabelCheck.Cell),
    cells[idx]? = some c → c.ref = true → st₁.cells[idx]? = st₂.cells[idx]?

/-- A destination's base address slot agrees across two Flat states and lies below `alloc`. -/
@[expose]
public def DestAgree (alloc : Alloc) (dest : Dest) (fst : Side → Flat.State 64) : Prop :=
  (∀ a o,
      dest = .mem a o →
        (fst .left).frame.slots a = (fst .right).frame.slots a ∧ a < alloc.nextSlot) ∧
    (∀ g, dest = .pair g → g < alloc.nextSlot)

/-- Any non-memory destination whose `.pair` slot lies below `alloc.nextSlot` satisfies
`DestAgree`. -/
public theorem DestAgree.nonMem {alloc : Alloc} {dest : Dest} {fst : Side → Flat.State 64}
    (h : ∀ a o, dest ≠ .mem a o) (hp : ∀ g, dest = .pair g → g < alloc.nextSlot) :
    DestAgree alloc dest fst :=
  ⟨fun a o heq => absurd heq (h a o), hp⟩

/-- `DestAgree` is preserved across fresh-slot-only Flat transitions and allocator growth. -/
public theorem DestAgree.of_onlyFresh {a₀ a₁ dest fst fst'} (hd : DestAgree a₀ dest fst)
    (hg : Alloc.Grows a₀ a₁) (hof : ∀ s, OnlyFresh a₀ (fst s) (fst' s)) :
    DestAgree a₁ dest fst' := by
  refine ⟨fun a o heq => ?_, fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩
  obtain ⟨heq_s, hlt⟩ := hd.1 a o heq
  exact
    ⟨by rw [(hof .left).slots a hlt, (hof .right).slots a hlt, heq_s],
      Nat.lt_of_lt_of_le hlt hg.slots⟩

/-- The destination slot set of a `DestAgree` destination is bounded by `alloc.nextSlot`. -/
public theorem DestAgree.bounded {alloc : Alloc} {dest : Dest} {fst : Side → Flat.State 64}
    (hd : DestAgree alloc dest fst) : (SlotSet.ofDest dest).Bounded alloc.nextSlot := by
  intro k hk
  cases dest <;> simp at hk
  rw [hk]
  exact (hd.1 _ _ rfl).2

/-- A `DestAgree` destination yields `FrameAgree` on its base slot. -/
public theorem DestAgree.frameAgree {alloc : Alloc} {dest : Dest} {fst : Side → Flat.State 64}
    (hd : DestAgree alloc dest fst)
    (hda : (fst .left).frame.dataAddr = (fst .right).frame.dataAddr) :
    FrameAgree (SlotSet.ofDest dest) fst := by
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
  /-- Core state on each side -/
  st : Side → Core.State
  /-- Flat state on each side -/
  fst : Side → Flat.State 64

/-- The `CtState` obtained by ticking both Core states and adding one unit of cost to both Flat
states. -/
@[expose]
public def CtState.tick (cs : CtState) : CtState :=
  { cs with
    st := fun s => (cs.st s).tick
    fst := fun s => { cs.fst s with cost := (cs.fst s).cost + 1 } }

/-- The `CtState` obtained by advancing the allocator to `a₁` and updating both Flat states. -/
@[expose]
public def CtState.withFresh (cs : CtState) (a₁ : Alloc) (fst' : Side → Flat.State 64) : CtState :=
  { cs with
    alloc := a₁, fst := fst' }

/-- The paired invariant connecting two Core states and their lowered Flat states. This is
proof-only evidence threaded through every expression and place lowering lemma. -/
public structure CtInv (cs : CtState) : Prop where
  /-- Core/Flat simulation invariant on each side -/
  inv : ∀ s, Inv (cs.pr.run s) cs.scope cs.alloc (cs.st s) (cs.fst s)
  /-- Core label-soundness relation between the two states -/
  rel : LabelSound.Rel ⟨(cs.pr.lctx .left).labels, cs.cells⟩ (cs.st .left) (cs.st .right)
  /-- reference cells agree identically between the two Core states -/
  refAgree : RefAgree cs.cells (cs.st .left) (cs.st .right)
  /-- both leakage contexts use the same callee labels -/
  hsl : (cs.pr.lctx .left).labels = (cs.pr.lctx .right).labels
  /-- each simulation run uses its leakage context's Flat context -/
  ctx : ∀ s, (cs.pr.run s).flat = (cs.pr.lctx s).ctx
  /-- both frames have the same stack data-block base address -/
  dataAddrEq : (cs.fst .left).frame.dataAddr = (cs.fst .right).frame.dataAddr
  /-- both runs have the same hidden return pointer address -/
  hiddenEq : (cs.pr.run .left).hidden = (cs.pr.run .right).hidden
  /-- both runs have the same reference target cells -/
  targetsEq : (cs.pr.run .left).targets = (cs.pr.run .right).targets
  /-- both runs share the same free-address predicate -/
  freeEq : (cs.pr.run .left).free = (cs.pr.run .right).free

/-- Public slots available at an expression entry, consisting of any hidden return pointer slot
and any memory destination base slot. -/
@[simp, expose]
public def ctPub (scope : Lower.Scope) (dest : Dest) : SlotSet :=
  SlotSet.or
    (match scope.result with
    | .hidden _ => .ofSlot scope.hiddenSlot
    | _ => fun _ => False)
    (.ofDest dest)

/-- A `Reaches` proof in `(cs.pr.run s).flat` transfers to `(cs.pr.lctx s).ctx` by rewriting
`ct.ctx`. -/
public theorem CtInv.reach {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64} (ct : CtInv cs)
    (s : Side) (h : Reaches (cs.pr.run s).flat stmt a b) : Reaches (cs.pr.lctx s).ctx stmt a b := by
  rwa [← ct.ctx s]

/-- A `Reaches` proof in `(cs.pr.lctx s).ctx` transfers back to `(cs.pr.run s).flat` by rewriting
`ct.ctx`. -/
public theorem CtInv.unreach {cs : CtState} {stmt : Flat.Stmt} {a b : Flat.State 64} (ct : CtInv cs)
    (s : Side) (h : Reaches (cs.pr.lctx s).ctx stmt a b) : Reaches (cs.pr.run s).flat stmt a b := by
  rwa [ct.ctx s]

/-- Both runs have the same list of cell locations for `cs.scope`. -/
public theorem CtInv.cellsOf_eq {cs : CtState} (ct : CtInv cs) :
    cellsOf (cs.pr.run .left) cs.scope = cellsOf (cs.pr.run .right) cs.scope := by
  have hda : (cs.pr.run .left).dataAddr = (cs.pr.run .right).dataAddr := by
    rw [← (ct.inv .left).dataAddr, ← (ct.inv .right).dataAddr, ct.dataAddrEq]
  simp only [cellsOf, hda, ct.targetsEq]

/-- Both runs map Core paths to identical memory homes in `cs.scope`. -/
public theorem CtInv.homeIn_eq {cs : CtState} (ct : CtInv cs) :
    homeIn (cs.pr.run .left) cs.scope = homeIn (cs.pr.run .right) cs.scope := by
  funext p
  simp only [homeIn, ct.cellsOf_eq]

/-- `CtInv` is preserved across a single `.tick 1` step. -/
public theorem CtInv.tick {cs : CtState} (ct : CtInv cs) : CtInv cs.tick :=
  { ct with
    inv := fun s => (ct.inv s).tick, rel := ct.rel.tick }

/-- `CtInv` is preserved across fresh-slot-only transitions and allocator growth. -/
public theorem CtInv.ofFresh {cs : CtState} {a₁ fst'} (ct : CtInv cs) (hg : Alloc.Grows cs.alloc a₁)
    (hof : ∀ s, OnlyFresh cs.alloc (cs.fst s) (fst' s)) : CtInv (cs.withFresh a₁ fst') :=
  { ct with
    inv := fun s => ((hof s).inv (ct.inv s)).realloc ((ct.inv s).allocated.grow hg)
    dataAddrEq := (hof .left).dataAddr.trans (ct.dataAddrEq.trans (hof .right).dataAddr.symm) }

/-- `ctPub scope dest` is bounded by `alloc.nextSlot`. -/
public theorem ctPub_bounded {run : Run .w64} {scope alloc dest fst}
    (ha : Allocated run scope alloc) (hd : DestAgree alloc dest fst) :
    (ctPub scope dest).Bounded alloc.nextSlot := by
  intro k hk
  refine hk.elim (fun hhid => ?_) (hd.bounded k)
  cases hres : scope.result <;> simp [hres] at hhid
  subst hhid
  exact ha.hidden _ (by simp [hiddenSlots, hres])

/-- `CtInv` together with `DestAgree` yields `FrameAgree (ctPub cs.scope dest)`. -/
public theorem CtInv.frameAgree {cs : CtState} {dest : Dest} (ct : CtInv cs)
    (hd : DestAgree cs.alloc dest cs.fst) : FrameAgree (ctPub cs.scope dest) cs.fst := by
  refine FrameAgree.or ⟨ct.dataAddrEq, fun k hk => ?_⟩ (hd.frameAgree ct.dataAddrEq)
  cases hres : cs.scope.result <;> simp [hres] at hk
  subst hk
  have hm : cs.scope.hiddenSlot ∈ hiddenSlots cs.scope := by simp [hiddenSlots, hres]
  rw [(ct.inv .left).hidden _ hm, (ct.inv .right).hidden _ hm, ct.hiddenEq]

/-- Lowering an atom via `atomSrc` followed by `copy` into a public memory destination is `SafeFlat`
and preserves `pub`, composing `safe_atomSrc_step` with `safe_copy`. -/
public theorem safe_atomSrc_copy {pub scope a₀ a₂ atom pty dst off code} (hsw : scope.width = .w64)
    (hb : pub.Bounded a₀.nextSlot) (hdst : pub dst)
    (hlow :
      (do
            let (c, src, _) ← Lower.atomSrc scope atom
            return Flat.Stmt.seq c (← Lower.copy scope.width pty src (.mem dst off)))
          a₀ =
        .ok (code, a₂)) :
    SafeFlat pub code pub ∧ a₀.nextSlot ≤ a₂.nextSlot := by
  obtain ⟨rS, a₁, hsrc⟩ := mBind_ok hlow
  rcases rS with ⟨c₁, src, _⟩
  obtain ⟨c₂, a₂', hcp⟩ := mBind_ok hsrc.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcp.2
  have hso := safe_atomSrc_step (pub := pub) hb hsrc.1
  have hcp64 : Lower.copy .w64 pty src (.mem dst off) a₁ = .ok (c₂, a₂') := by
    rw [← hsw]
    exact hcp.1
  exact
    ⟨(SafeFlatBr.seq hso.safe
            (safe_copy
              ⟨hso.bounded, fun _ _ h' => by
                cases h'
                simp, fun _ _ h' => by
                cases h'
                exact hso.le _ hdst, by rintro _a _o _g _h ⟨⟩⟩
              hcp64)).weaken_post
        fun k hk => ⟨hso.le k hk, by simp [destWrites]⟩,
      ((grows_atomSrc' hsrc.1).trans (grows_copy' hcp64)).slots⟩

/-- Compositional `SafeFlat` wrapper for `toDest` after `.tick 1` and a `SafeFlat` prefix `c`,
sequencing `SafeFlatBr.tick`, `hc`, and `safe_toDest`. -/
public theorem safe_tick_toDest {scope a₁ a₂ dest code c ty make}
    (hc : SafeFlat (ctPub scope dest) c (ctPub scope dest))
    (hb : (ctPub scope dest).Bounded a₁.nextSlot)
    (hmake : ∀ t, SafeFlat (ctPub scope dest) (make t) ((ctPub scope dest).set t False))
    (hl :
      (do
            return seqs [.tick 1, c, ← toDest .w64 ty dest make] : M Flat.Stmt)
          a₁ =
        .ok (code, a₂)) :
    SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
  obtain ⟨td, a₃, htd⟩ := mBind_ok hl
  obtain ⟨hcd, _⟩ := M.pure_ok.1 htd.2
  rw [← hcd]
  exact .seq .tick (.seq hc (safe_toDest ⟨hb, fun _ _ hd => by simp [hd], hmake⟩ htd.1))

end Millipede.LowerCt

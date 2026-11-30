module

public import Millipede.Core.Cost

@[expose] public section

/-!
# Cost contracts

`Exp.cost` bounds the steps of a term by one number for every input, so it charges a loop its full
count even when the loop stops early. A cost contract bounds the steps of a term by a function of
its environment instead, and is proved against the instrumented semantics `Exp.exec`.
`Exp.CostWithin e S κ C hb B` says that every run of `e` in mode `hb` from environment `env` takes at
most `B env` steps, whatever the oracle and the world.

A call charges its callee's contract at the arguments it passes, by `Exp.call_costWithin` and
`Exp.callRef_steps_le`. A loop that stops once a counter reaches `m` is charged `m + 1` iterations
by `loopExec_steps_inv`, which takes an invariant of the loop's state.

## Theorem map

`Exp.costWithin_cost` makes the static cost a contract. `Exp.call_costWithin` and
`Exp.callRef_steps_le` charge a call its callee's contract. For loops, `loopExec_steps_inv` feeds
`Exp.loop_steps_le_count`, which uses `Exp.withCount_cost_mono`, and `loopExec_steps_pot` feeds
`Exp.loop_steps_pot`. `Exp.let_steps_le` and `Exp.let_steps_le_cost` charge a `let`.
-/

namespace Millipede

variable {Δ : List FSig} {S : FEnv Δ} {C : CostEnv Δ}

/-- Every run of `e` in mode `hb` from environment `env` takes at most `B env` steps. -/
def Exp.CostWithin {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (S : FEnv Δ) (κ : CostModel)
    (C : CostEnv Δ) (hb : Hb) (B : Env Γ → Nat) : Prop :=
  ∀ (ω : Oracle) (env : Env Γ) (w : World), (e.exec ω S κ C hb env w).steps ≤ B env

/-- The static cost is a cost contract. -/
theorem Exp.costWithin_cost {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (κ : CostModel) (hb : Hb) :
    e.CostWithin S κ C hb (fun _ => e.cost κ C hb) :=
  fun ω env w => e.exec_steps_le ω κ (S := S) (C := C) env w

/-- A call costs its constant, the words of its arguments and result, and its body's contract at
the arguments. -/
theorem Exp.call_costWithin {Γ ps : List Ty} {r : Ty} (κ : CostModel) (hb : Hb) (name : String)
    (body : Exp Δ ps r) (args : Args Γ ps) {B : Env ps → Nat} (h : body.CostWithin S κ C .copy B) :
    (Exp.callB name body args).CostWithin S κ C hb
      (fun env => κ.call + (ctxWords ps + r.words) * κ.word + B (args.denote env)) :=
  fun ω env w => by simp only [Exp.exec]; have := h ω (args.denote env) w; omega

/-- A call with references costs its constant, the cost of passing its arguments, its body's
contract at the arguments and its continuation's steps. -/
theorem Exp.callRef_steps_le {Γ ps os : List Ty} {r u : Ty} (κ : CostModel) (hb : Hb)
    (name : String) (req : Env ps → Prop) (body : Exp Δ ps (.pair r (.tup os)))
    (args : RArgs Γ ps os) (k : Exp Δ (r :: Γ) u) {B : Env ps → Nat}
    (h : body.CostWithin S κ C (Hb.of !os.isEmpty) B) (ω : Oracle) (env : Env Γ) (w : World) :
    ((Exp.callRefB name req body args k).exec ω S κ C hb env w).steps ≤
      κ.call + args.cost κ + B (args.denote env) + k.cost κ C hb.up := by
  simp only [Exp.exec]
  have := h ω (args.denote env) w
  have := k.exec_steps_le ω κ (S := S) (C := C) (hb := hb.up) (.cons (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.1
    (args.writeBack env (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).val.2))
    (body.exec ω S κ C (Hb.of !os.isEmpty) (args.denote env) w).world
  omega

/-- The steps of a loop that stops by iteration `m`. `P i acc` is an invariant of the state at
iteration `i`, which each iteration that runs keeps, and from which the condition is false once
`i ≥ m`. Each iteration then costs at most `κ.iter + kc + kb`, and the loop runs at most
`m - i` of them before a last test of the condition. -/
theorem loopExec_steps_inv {σ : Type} (κ : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) (kc kb m : Nat) (P : Nat → σ → Prop)
    (hc : ∀ i a w, (cond i a w).steps ≤ kc) (hb : ∀ i a w, (body i a w).steps ≤ kb)
    (hstep : ∀ i a w, P i a → (cond (UInt64.ofNat i) a w).val = true →
      P (i + 1) (body (UInt64.ofNat i) a (cond (UInt64.ofNat i) a w).world).val)
    (hstop : ∀ i a w, P i a → m ≤ i → (cond (UInt64.ofNat i) a w).val = false) :
    ∀ n i acc w, P i acc →
      (loopExec κ cond body n i acc w).steps ≤ (m - i) * (κ.iter + kc + kb) + (κ.iter + kc) := by
  intro n
  induction n with
  | zero => intro i acc w _; simp [loopExec]
  | succ n ih =>
    intro i acc w hP
    simp only [loopExec]
    have hci := hc (UInt64.ofNat i) acc w
    cases hcv : (cond (UInt64.ofNat i) acc w).val with
    | false => simp only; omega
    | true =>
      simp only
      have him : i < m := by
        rcases Nat.lt_or_ge i m with h | h
        · exact h
        · rw [hstop i acc w hP h] at hcv; cases hcv
      have hbi := hb (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world
      have hr := ih (i + 1) _ (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world).world
        (hstep i acc w hP hcv)
      obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := ⟨m - (i + 1), by omega⟩
      have hd' : m - (i + 1) = d := by omega
      rw [hd, Nat.succ_mul]
      rw [hd'] at hr
      omega

/-- The term with the count of the loop at the end of its chain of `let`s replaced by `m`. -/
def Exp.withCount (m : Nat) : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Exp Δ Γ t
  | _, _, .let_ e₁ e₂ => .let_ e₁ (e₂.withCount m)
  | _, _, .loop _ cs init c body k => .loop m cs init c body k
  | _, _, e => e

/-- A `let` costs its constant, the static cost of the bound term and the steps of its scope, which
runs with the bound term's value and world. -/
theorem Exp.let_steps_le {Γ : List Ty} {s t : Ty} (ω : Oracle) (κ : CostModel) (hb : Hb)
    (e₁ : Exp Δ Γ s) (e₂ : Exp Δ (s :: Γ) t) (env : Env Γ) (w : World) (B : Nat)
    (h : (e₂.exec ω S κ C hb.up (.cons (e₁.denote ω S env w).1 env) (e₁.denote ω S env w).2).steps ≤ B) :
    ((Exp.let_ e₁ e₂).exec ω S κ C hb env w).steps ≤ κ.let_ + e₁.cost κ C .copy + B := by
  simp only [Exp.exec]
  rw [Exp.exec_val, Exp.exec_world]
  have := e₁.exec_steps_le ω κ (S := S) (C := C) (hb := .copy) env w
  omega

/-- `Exp.let_steps_le` against the static cost of a `let` whose scope is `e₂'`. -/
theorem Exp.let_steps_le_cost {Γ : List Ty} {s t : Ty} (ω : Oracle) (κ : CostModel) (hb : Hb)
    (e₁ : Exp Δ Γ s) (e₂ e₂' : Exp Δ (s :: Γ) t) (env : Env Γ) (w : World)
    (h : (e₂.exec ω S κ C hb.up (.cons (e₁.denote ω S env w).1 env) (e₁.denote ω S env w).2).steps ≤
      e₂'.cost κ C hb.up) :
    ((Exp.let_ e₁ e₂).exec ω S κ C hb env w).steps ≤ (Exp.let_ e₁ e₂').cost κ C hb :=
  Exp.let_steps_le ω κ hb e₁ e₂ env w _ h

/-- The steps of a loop that stops by iteration `m`, which are at most the static cost of the same
loop with the count `m + 1`. `P i st` is an invariant of the accumulator and the carried variables
at iteration `i`, which holds at the start, which each iteration that runs keeps, and from which
the condition is false once `i ≥ m`. -/
theorem Exp.loop_steps_le_count {Γ ts : List Ty} {s u : Ty} (ω : Oracle) (κ : CostModel) (hb : Hb)
    (n : Nat) (cs : Carry Γ ts) (init : Atom Γ s) (c : Exp Δ (.usize :: s :: Γ) .bool)
    (body : Exp Δ (.usize :: s :: Γ) (.pair s (.tup ts))) (k : Exp Δ (s :: Γ) u) (env : Env Γ)
    (w : World) (m : Nat) (P : Nat → s.carrier × (Ty.tup ts).carrier → Prop)
    (h0 : P 0 (init.denote env, cs.get env))
    (hstep : ∀ i st w, P i st →
      (c.denote ω S (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).1 = true →
      P (i + 1) (body.denote ω S (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2)))
        (c.denote ω S (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).2).1)
    (hstop : ∀ i st w, P i st → m ≤ i →
      (c.denote ω S (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).1 = false) :
    ((Exp.loop n cs init c body k).exec ω S κ C hb env w).steps ≤
      (Exp.loop (m + 1) cs init c body k).cost κ C hb := by
  simp only [Exp.exec, Exp.cost]
  have hl := loopExec_steps_inv { κ with iter := κ.iter + s.words * κ.word }
    (fun i st w => c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
    (fun i st w => body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
    (c.cost κ C .copy) (body.cost κ C (Hb.of !ts.isEmpty)) m P
    (fun _ _ _ => Exp.exec_steps_le (S := S) (C := C) _ _ _ _ _) (fun _ _ _ => Exp.exec_steps_le (S := S) (C := C) _ _ _ _ _)
    (fun i a w hP hc => by
      simp only [Exp.exec_val, Exp.exec_world] at hc ⊢; exact hstep i a w hP hc)
    (fun i a w hP hm => by simp only [Exp.exec_val]; exact hstop i a w hP hm)
    n 0 (init.denote env, cs.get env) w h0
  have hk := Exp.exec_steps_le ω κ (S := S) (C := C) (hb := hb.up) k
  simp only [Nat.sub_zero] at hl
  generalize (loopExec _ _ _ n 0 _ w) = r at hl ⊢
  have := hk (.cons r.val.1 (cs.set env r.val.2)) r.world
  rw [Nat.succ_mul]
  omega

/-- The static cost of `e.withCount m` grows with `m`. -/
theorem Exp.withCount_cost_mono (κ : CostModel) {a b : Nat} (h : a ≤ b) {Γ : List Ty} {t : Ty}
    (hb : Hb) (e : Exp Δ Γ t) : (e.withCount a).cost κ C hb ≤ (e.withCount b).cost κ C hb := by
  induction e generalizing hb with
  | let_ e₁ e₂ _ ih₂ => simp only [Exp.withCount, Exp.cost]; have := ih₂ hb.up; omega
  | @loop _ ts s _ n cs init c body k =>
    simp only [Exp.withCount, Exp.cost]
    have := Nat.mul_le_mul_right
      (κ.iter + s.words * κ.word + c.cost κ C .copy + body.cost κ C (Hb.of !ts.isEmpty)) h
    omega
  | _ => simp [Exp.withCount]

/-- The steps of a loop bounded by a potential `Φ` of its state: when each iteration that runs costs
at most what it lowers `Φ` by, the loop takes at most `Φ` of its first state and a last test of the
condition. -/
theorem loopExec_steps_pot {σ : Type} (κ : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) (kc : Nat) (Φ : σ → Nat)
    (hc : ∀ i a w, (cond i a w).steps ≤ kc)
    (hstep : ∀ i a w, (cond i a w).val = true →
      κ.iter + kc + (body i a (cond i a w).world).steps + Φ (body i a (cond i a w).world).val ≤ Φ a) :
    ∀ n i acc w, (loopExec κ cond body n i acc w).steps ≤ Φ acc + κ.iter + kc := by
  intro n
  induction n with
  | zero => intro i acc w; simp [loopExec]
  | succ n ih =>
    intro i acc w
    simp only [loopExec]
    have hci := hc (UInt64.ofNat i) acc w
    cases hcv : (cond (UInt64.ofNat i) acc w).val with
    | false => simp only; omega
    | true =>
      simp only
      have := hstep (UInt64.ofNat i) acc w hcv
      have := ih (i + 1) (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world).val
        (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world).world
      omega

/-- The steps of a loop term bounded by a potential `Φ` of the accumulator and the carried
variables, by `loopExec_steps_pot`: each iteration that runs costs at most what it lowers `Φ` by. -/
theorem Exp.loop_steps_pot {Γ ts : List Ty} {s u : Ty} (ω : Oracle) (κ : CostModel) (hb : Hb)
    (n : Nat) (cs : Carry Γ ts) (init : Atom Γ s) (c : Exp Δ (.usize :: s :: Γ) .bool)
    (body : Exp Δ (.usize :: s :: Γ) (.pair s (.tup ts))) (k : Exp Δ (s :: Γ) u) (env : Env Γ)
    (w : World) (Φ : s.carrier × (Ty.tup ts).carrier → Nat)
    (hstep : ∀ i st w,
      (c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w).val = true →
      κ.iter + s.words * κ.word + c.cost κ C .copy +
        (body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).steps +
        Φ (body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).val ≤ Φ st) :
    ((Exp.loop n cs init c body k).exec ω S κ C hb env w).steps ≤
      κ.loop + s.words * κ.word + Φ (init.denote env, cs.get env) +
        (κ.iter + s.words * κ.word + c.cost κ C .copy) + k.cost κ C hb.up := by
  simp only [Exp.exec]
  have hl := loopExec_steps_pot { κ with iter := κ.iter + s.words * κ.word }
    (fun i st w => c.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
    (fun i st w => body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
    (c.cost κ C .copy) Φ (fun _ _ _ => Exp.exec_steps_le (S := S) (C := C) _ _ _ _ _) hstep
    n 0 (init.denote env, cs.get env) w
  have hk := Exp.exec_steps_le ω κ (S := S) (C := C) (hb := hb.up) k
  generalize (loopExec _ _ _ n 0 _ w) = r at hl ⊢
  have := hk (.cons r.val.1 (cs.set env r.val.2)) r.world
  simp only at hl
  omega

end Millipede

module

public import Millipede.Core.Cost

@[expose] public section

/-!
# Cost contracts

`Exp.cost` bounds the steps of a term by one number for every input, so it charges a loop its full
count even when the loop stops early. A cost contract bounds the steps of a term by a function of
its environment instead, and is proved against the instrumented semantics `Exp.exec`.
`Exp.CostWithin e S costModel C hb B` says that every run of `e` in mode `hb` from environment `env`
takes at most `B env` steps, whatever the oracle and the world.

A call charges its callee's contract at the arguments it passes, by `Exp.call_costWithin` and
`Exp.callRef_steps_le`, and a call by signature charges its callee's declared bound at those
arguments, by `Exp.call_costWithinI` and `Exp.callRef_steps_leI`. A loop that stops once a counter reaches `m` is charged `m + 1` iterations
by `loopExec_steps_inv`, which takes an invariant of the loop's state.

## Theorem map

`Exp.costWithin_cost` makes the static cost a contract. `Exp.call_costWithin` and
`Exp.callRef_steps_le` charge a call its callee's contract, and `Exp.call_costWithinI` and
`Exp.callRef_steps_leI` charge a call by signature its `CallCost.atArgs`. For loops, `loopExec_steps_inv` feeds
`Exp.loop_steps_le_count`, which uses `Exp.withCount_cost_mono`, and `loopExec_steps_pot` feeds
`Exp.loop_steps_pot`. `Exp.let_steps_le` and `Exp.let_steps_le_cost` charge a `let`.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}

/-- Every run of `e` in mode `hb` from environment `env` takes at most `B env` steps. -/
def Exp.CostWithin {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (calleeSems : FEnv fnSigs) (costModel : CostModel)
    (calleeCosts : CostEnv fnSigs) (hb : Hb) (B : Env varTypes → Nat) : Prop :=
  ∀ (oracle : Oracle) (env : Env varTypes) (w : World), (e.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ B env

/-- The static cost is a cost contract. -/
theorem Exp.costWithin_cost {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (costModel : CostModel) (hb : Hb) :
    e.CostWithin calleeSems costModel calleeCosts hb (fun _ => e.cost costModel calleeCosts hb) :=
  fun oracle env w => e.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) env w

/-- A call costs its constant, the words of its arguments and result, and its body's contract at
the arguments. -/
theorem Exp.call_costWithin {varTypes ps : List Ty} {r : Ty} (costModel : CostModel) (hb : Hb) (name : String)
    (body : Exp fnSigs ps r) (args : Args varTypes ps) {B : Env ps → Nat} (h : body.CostWithin calleeSems costModel calleeCosts .copy B) :
    (Exp.callB name body args).CostWithin calleeSems costModel calleeCosts hb
      (fun env => costModel.call + (ctxWords ps + r.words) * costModel.word + B (args.denote env)) :=
  fun oracle env w => by simp only [Exp.exec]; have := h oracle (args.denote env) w; omega

/-- A call by signature costs its constant, the words of its arguments and result, and its callee's
declared bound at the arguments. -/
theorem Exp.call_costWithinI {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop} (costModel : CostModel)
    (hb : Hb) (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) :
    (Exp.call m args).CostWithin calleeSems costModel calleeCosts hb
      (fun env => costModel.call + (ctxWords ps + r.words) * costModel.word +
        (calleeCosts.get m).atArgs (args.denote env)) :=
  fun _ env _ => by simp only [Exp.exec]; have := Nat.min_le_left ((calleeCosts.get m).atArgs (args.denote env)) (calleeCosts.get m).ceil; omega

/-- A call by signature with references costs its constant, the cost of passing its arguments, its
callee's declared bound at the arguments and its continuation's steps. -/
theorem Exp.callRef_steps_leI {varTypes ps os : List Ty} {r u : Ty} {req : Env ps → Prop} (costModel : CostModel)
    (hb : Hb) (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) (oracle : Oracle) (env : Env varTypes) (w : World) :
    ((Exp.callRef m args k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      costModel.call + args.cost costModel + (calleeCosts.get m).atArgs (args.denote env) +
        k.cost costModel calleeCosts hb.up := by
  simp only [Exp.exec]
  have := Nat.min_le_left ((calleeCosts.get m).atArgs (args.denote env)) (calleeCosts.get m).ceil
  have := k.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) (hb := hb.up)
    (.cons (calleeSems.get m (args.denote env) w).1.1 (args.writeBack env (calleeSems.get m (args.denote env) w).1.2))
    (calleeSems.get m (args.denote env) w).2
  omega

/-- A call with references costs its constant, the cost of passing its arguments, its body's
contract at the arguments and its continuation's steps. -/
theorem Exp.callRef_steps_le {varTypes ps os : List Ty} {r u : Ty} (costModel : CostModel) (hb : Hb)
    (name : String) (req : Env ps → Prop) (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u) {B : Env ps → Nat}
    (h : body.CostWithin calleeSems costModel calleeCosts (Hb.of !os.isEmpty) B) (oracle : Oracle) (env : Env varTypes) (w : World) :
    ((Exp.callRefB name req body args k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      costModel.call + args.cost costModel + B (args.denote env) + k.cost costModel calleeCosts hb.up := by
  simp only [Exp.exec]
  have := h oracle (args.denote env) w
  have := k.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) (hb := hb.up) (.cons (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.1
    (args.writeBack env (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).val.2))
    (body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w).world
  omega

/-- The steps of a loop that stops by iteration `m`. `P i acc` is an invariant of the state at
iteration `i`, which each iteration that runs keeps, and from which the condition is false once
`i ≥ m`. Each iteration then costs at most `costModel.iter + kc + kb`, and the loop runs at most
`m - i` of them before a last test of the condition. -/
theorem loopExec_steps_inv {σ : Type} (costModel : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) (kc kb m : Nat) (P : Nat → σ → Prop)
    (hc : ∀ i a w, (cond i a w).steps ≤ kc) (hb : ∀ i a w, (body i a w).steps ≤ kb)
    (hstep : ∀ i a w, P i a → (cond (UInt64.ofNat i) a w).val = true →
      P (i + 1) (body (UInt64.ofNat i) a (cond (UInt64.ofNat i) a w).world).val)
    (hstop : ∀ i a w, P i a → m ≤ i → (cond (UInt64.ofNat i) a w).val = false) :
    ∀ n i acc w, P i acc →
      (loopExec costModel cond body n i acc w).steps ≤ (m - i) * (costModel.iter + kc + kb) + (costModel.iter + kc) := by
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
def Exp.withCount (m : Nat) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .let_ e₁ e₂ => .let_ e₁ (e₂.withCount m)
  | _, _, .loop _ cs init c body k => .loop m cs init c body k
  | _, _, e => e

/-- A `let` costs its constant, the static cost of the bound term and the steps of its scope, which
runs with the bound term's value and world. -/
theorem Exp.let_steps_le {varTypes : List Ty} {s t : Ty} (oracle : Oracle) (costModel : CostModel) (hb : Hb)
    (e₁ : Exp fnSigs varTypes s) (e₂ : Exp fnSigs (s :: varTypes) t) (env : Env varTypes) (w : World) (B : Nat)
    (h : (e₂.exec oracle calleeSems costModel calleeCosts hb.up (.cons (e₁.denote oracle calleeSems env w).1 env) (e₁.denote oracle calleeSems env w).2).steps ≤ B) :
    ((Exp.let_ e₁ e₂).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ costModel.let_ + e₁.cost costModel calleeCosts .copy + B := by
  simp only [Exp.exec]
  rw [Exp.exec_val, Exp.exec_world]
  have := e₁.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) (hb := .copy) env w
  omega

/-- `Exp.let_steps_le` against the static cost of a `let` whose scope is `e₂'`. -/
theorem Exp.let_steps_le_cost {varTypes : List Ty} {s t : Ty} (oracle : Oracle) (costModel : CostModel) (hb : Hb)
    (e₁ : Exp fnSigs varTypes s) (e₂ e₂' : Exp fnSigs (s :: varTypes) t) (env : Env varTypes) (w : World)
    (h : (e₂.exec oracle calleeSems costModel calleeCosts hb.up (.cons (e₁.denote oracle calleeSems env w).1 env) (e₁.denote oracle calleeSems env w).2).steps ≤
      e₂'.cost costModel calleeCosts hb.up) :
    ((Exp.let_ e₁ e₂).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ (Exp.let_ e₁ e₂').cost costModel calleeCosts hb :=
  Exp.let_steps_le oracle costModel hb e₁ e₂ env w _ h

/-- The steps of a loop that stops by iteration `m`, which are at most the static cost of the same
loop with the count `m + 1`. `P i st` is an invariant of the accumulator and the carried variables
at iteration `i`, which holds at the start, which each iteration that runs keeps, and from which
the condition is false once `i ≥ m`. -/
theorem Exp.loop_steps_le_count {varTypes ts : List Ty} {s u : Ty} (oracle : Oracle) (costModel : CostModel) (hb : Hb)
    (n : Nat) (cs : Carry varTypes ts) (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) (env : Env varTypes)
    (w : World) (m : Nat) (P : Nat → s.carrier × (Ty.tup ts).carrier → Prop)
    (h0 : P 0 (init.denote env, cs.get env))
    (hstep : ∀ i st w, P i st →
      (c.denote oracle calleeSems (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).1 = true →
      P (i + 1) (body.denote oracle calleeSems (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2)))
        (c.denote oracle calleeSems (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).2).1)
    (hstop : ∀ i st w, P i st → m ≤ i →
      (c.denote oracle calleeSems (.cons (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))) w).1 = false) :
    ((Exp.loop n cs init c body k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      (Exp.loop (m + 1) cs init c body k).cost costModel calleeCosts hb := by
  simp only [Exp.exec, Exp.cost]
  have hl := loopExec_steps_inv { costModel with iter := costModel.iter + s.words * costModel.word }
    (fun i st w => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
    (fun i st w => body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
    (c.cost costModel calleeCosts .copy) (body.cost costModel calleeCosts (Hb.of !ts.isEmpty)) m P
    (fun _ _ _ => Exp.exec_steps_le (calleeSems := calleeSems) (calleeCosts := calleeCosts) _ _ _ _ _) (fun _ _ _ => Exp.exec_steps_le (calleeSems := calleeSems) (calleeCosts := calleeCosts) _ _ _ _ _)
    (fun i a w hP hc => by
      simp only [Exp.exec_val, Exp.exec_world] at hc ⊢; exact hstep i a w hP hc)
    (fun i a w hP hm => by simp only [Exp.exec_val]; exact hstop i a w hP hm)
    n 0 (init.denote env, cs.get env) w h0
  have hk := Exp.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) (hb := hb.up) k
  simp only [Nat.sub_zero] at hl
  generalize (loopExec _ _ _ n 0 _ w) = r at hl ⊢
  have := hk (.cons r.val.1 (cs.set env r.val.2)) r.world
  rw [Nat.succ_mul]
  omega

/-- The static cost of `e.withCount m` grows with `m`. -/
theorem Exp.withCount_cost_mono (costModel : CostModel) {a b : Nat} (h : a ≤ b) {varTypes : List Ty} {t : Ty}
    (hb : Hb) (e : Exp fnSigs varTypes t) : (e.withCount a).cost costModel calleeCosts hb ≤ (e.withCount b).cost costModel calleeCosts hb := by
  induction e generalizing hb with
  | let_ e₁ e₂ _ ih₂ => simp only [Exp.withCount, Exp.cost]; have := ih₂ hb.up; omega
  | @loop _ ts s _ n cs init c body k =>
    simp only [Exp.withCount, Exp.cost]
    have := Nat.mul_le_mul_right
      (costModel.iter + s.words * costModel.word + c.cost costModel calleeCosts .copy + body.cost costModel calleeCosts (Hb.of !ts.isEmpty)) h
    omega
  | _ => simp [Exp.withCount]

/-- The steps of a loop bounded by a potential `potential` of its state: when each iteration that
runs costs at most what it lowers `potential` by, the loop takes at most `potential` of its first
state and a last test of the condition. -/
theorem loopExec_steps_pot {σ : Type} (costModel : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) (kc : Nat) (potential : σ → Nat)
    (hc : ∀ i a w, (cond i a w).steps ≤ kc)
    (hstep : ∀ i a w, (cond i a w).val = true →
      costModel.iter + kc + (body i a (cond i a w).world).steps + potential (body i a (cond i a w).world).val ≤ potential a) :
    ∀ n i acc w, (loopExec costModel cond body n i acc w).steps ≤ potential acc + costModel.iter + kc := by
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

/-- The steps of a loop term bounded by a potential `potential` of the accumulator and the carried
variables, by `loopExec_steps_pot`: each iteration that runs costs at most what it lowers
`potential` by. -/
theorem Exp.loop_steps_pot {varTypes ts : List Ty} {s u : Ty} (oracle : Oracle) (costModel : CostModel) (hb : Hb)
    (n : Nat) (cs : Carry varTypes ts) (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) (env : Env varTypes)
    (w : World) (potential : s.carrier × (Ty.tup ts).carrier → Nat)
    (hstep : ∀ i st w,
      (c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w).val = true →
      costModel.iter + s.words * costModel.word + c.cost costModel calleeCosts .copy +
        (body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).steps +
        potential (body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).val ≤ potential st) :
    ((Exp.loop n cs init c body k).exec oracle calleeSems costModel calleeCosts hb env w).steps ≤
      costModel.loop + s.words * costModel.word + potential (init.denote env, cs.get env) +
        (costModel.iter + s.words * costModel.word + c.cost costModel calleeCosts .copy) + k.cost costModel calleeCosts hb.up := by
  simp only [Exp.exec]
  have hl := loopExec_steps_pot { costModel with iter := costModel.iter + s.words * costModel.word }
    (fun i st w => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
    (fun i st w => body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
    (c.cost costModel calleeCosts .copy) potential (fun _ _ _ => Exp.exec_steps_le (calleeSems := calleeSems) (calleeCosts := calleeCosts) _ _ _ _ _) hstep
    n 0 (init.denote env, cs.get env) w
  have hk := Exp.exec_steps_le oracle costModel (calleeSems := calleeSems) (calleeCosts := calleeCosts) (hb := hb.up) k
  generalize (loopExec _ _ _ n 0 _ w) = r at hl ⊢
  have := hk (.cons r.val.1 (cs.set env r.val.2)) r.world
  simp only at hl
  omega

end Millipede

module

public import Millipede.Core.CostContract
public import Millipede.Core.Safe

@[expose] public section

/-!
# Static costs with calls charged by summaries

`Exp.costSum κ C σ hb e` is the static cost `Exp.cost κ C hb e`, except that a call whose site name
`n` has a summary `σ n = some b` is charged `b ps` for its callee's body, where `ps` is the list
of the callee's parameter types, which carries its size arguments. Computing `costSum` stops at
such a call and never unfolds the callee's term, so a caller's bound can charge each callee the
bound its contract exports without reading the callee's body. A call that `σ` leaves out is
charged the `costSum` of its body, and a call by name is charged its callee's bound in `C`.

`Exp.SumWithin ω S κ C σ e` says that every call that `σ` summarises takes at most its summary, from
arguments that meet the callee's precondition, and `Exp.exec_steps_le_costSum` then bounds every
run of `e` that meets its obligations by `e.costSum κ C σ`. A callee's `CostWithin` contract gives
the condition at its call sites.

## Theorem map

The headline theorem is `Exp.exec_steps_le_costSum`. It follows the proof of `Exp.exec_sound`,
with `loopExec_steps_safe` for loops and the hypothesis `SumWithin` at each summarised call.
`Exp.costSum_none` relates `costSum` to the static cost, and `Exp.costSum_at_of_mentions`,
`Exp.costSum_at_mono`, `Exp.costSum_at_add` and `Exp.sumWithin_at_of_mentions` say how `costSum`
and `SumWithin` depend on the summary of one name.
-/

namespace Millipede

variable {Δ : List FSig} {S : FEnv Δ} {C : CostEnv Δ}

/-- A summary of callees' costs: for a site name, the charge of a call as a function of the
callee's parameter types, or `none` to charge the call its body. -/
abbrev CostSummary := String → Option (List Ty → Nat)

/-- The charge of a call of `name` with parameter types `ps`, or `d` when `σ` leaves it out. -/
def CostSummary.charge (σ : CostSummary) (name : String) (ps : List Ty) (d : Nat) : Nat :=
  match σ name with
  | some b => b ps
  | none => d

/-- The summary that charges `c` to every call whose site has `base` equal to `n`, and no other. -/
def CostSummary.at (base : String → String) (n : String) (c : Nat) : CostSummary :=
  fun m => if base m = n then some (fun _ => c) else none

@[simp] theorem CostSummary.charge_at (base : String → String) (n : String) (c : Nat)
    (m : String) (ps : List Ty) (d : Nat) :
    (CostSummary.at base n c).charge m ps d = if base m = n then c else d := by
  unfold charge CostSummary.at; by_cases h : base m = n <;> simp [h]

@[simp] theorem CostSummary.charge_none (m : String) (ps : List Ty) (d : Nat) :
    CostSummary.charge (fun _ => none) m ps d = d := rfl

/-- The static cost of a term, with the calls that `σ` summarises charged as `σ` says. -/
def Exp.costSum (κ : CostModel) (C : CostEnv Δ) (σ : CostSummary) :
    {Γ : List Ty} → {t : Ty} → Hb → Exp Δ Γ t → Nat
  | _, _, hb, .atom (t := t) _ => κ.atom + hb.atomW t * κ.word
  | _, _, hb, .let_ e₁ e₂ => κ.let_ + e₁.costSum κ C σ .copy + e₂.costSum κ C σ hb.up
  | _, _, hb, .ite _ e₁ e₂ => κ.ite + max (e₁.costSum κ C σ hb) (e₂.costSum κ C σ hb)
  | _, _, _, .prim p _ => p.cost κ
  | _, _, _, .callB (ps := ps) (r := r) name body _ =>
    κ.call + (ctxWords ps + r.words) * κ.word + σ.charge name ps (body.costSum κ C σ .copy)
  | _, _, _, .ok (ε := ε) (α := α) _ => κ.ctor + (Ty.result ε α).words * κ.word
  | _, _, _, .err (ε := ε) (α := α) _ => κ.ctor + (Ty.result ε α).words * κ.word
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    κ.match_ + (Ty.result ε α).words * κ.word + max (eE.costSum κ C σ hb.up) (eO.costSum κ C σ hb.up)
  | _, _, _, .ext _ args => κ.ext + args.cost κ
  | _, _, hb, .extMut _ args k => κ.ext + args.cost κ + k.costSum κ C σ hb.up
  | _, _, hb, .mk (ps := ps) (t := t) _ _ => κ.ctor + hb.mkW ps t * κ.word
  | _, _, _, .read (t := t) p => κ.mem + p.depth * κ.place + t.words * κ.word
  | _, _, hb, .assign (t := t) p _ k =>
    κ.mem + p.depth * κ.place + t.words * κ.word + k.costSum κ C σ hb
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    κ.match_ + t.words * κ.word + max (eP.costSum κ C σ hb.up) (eQ.costSum κ C σ hb.up)
  | _, _, hb, .put (t := t) p _ _ k =>
    κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + k.costSum κ C σ hb
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + k.costSum κ C σ hb.up
  | _, _, hb, .borrowShr p body k =>
    κ.ref + p.depth * κ.place + body.costSum κ C σ .copy + k.costSum κ C σ hb.up
  | _, _, hb, .borrowMut p body k =>
    κ.ref + p.depth * κ.place + body.costSum κ C σ .split + k.costSum κ C σ hb.up
  | _, _, hb, .callRefB (ps := ps) (os := os) name _ body args k =>
    κ.call + args.cost κ + σ.charge name ps (body.costSum κ C σ (Hb.of !os.isEmpty)) +
      k.costSum κ C σ hb.up
  | _, _, _, .call (ps := ps) (r := r) m _ => κ.call + (ctxWords ps + r.words) * κ.word + C.get m
  | _, _, hb, .callRef m args k => κ.call + args.cost κ + C.get m + k.costSum κ C σ hb.up
  | _, _, _, .guard g => κ.mem + g.depth * κ.place
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    κ.loop + s.words * κ.word +
      n * (κ.iter + s.words * κ.word + c.costSum κ C σ .copy + body.costSum κ C σ (Hb.of !ts.isEmpty)) +
      k.costSum κ C σ hb.up

/-- With nothing summarised, `costSum` is the static cost. -/
theorem Exp.costSum_none (κ : CostModel) {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Δ Γ t) :
    e.costSum κ C (fun _ => none) hb = e.cost κ C hb := by
  induction e generalizing hb <;> simp_all [Exp.costSum, Exp.cost]

/-- Whether a call whose site has `base` equal to `n` occurs in a term or in the body of a call it
makes. -/
def Exp.mentions (base : String → String) (n : String) : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Bool
  | _, _, .let_ e₁ e₂ => e₁.mentions base n || e₂.mentions base n
  | _, _, .ite _ e₁ e₂ => e₁.mentions base n || e₂.mentions base n
  | _, _, .callB name body _ => base name == n || body.mentions base n
  | _, _, .match_ _ eE eO => eE.mentions base n || eO.mentions base n
  | _, _, .extMut _ _ k => k.mentions base n
  | _, _, .assign _ _ k => k.mentions base n
  | _, _, .case _ _ eP eQ => eP.mentions base n || eQ.mentions base n
  | _, _, .put _ _ _ k => k.mentions base n
  | _, _, .take (dflt := _) _ _ k => k.mentions base n
  | _, _, .borrowShr _ body k => body.mentions base n || k.mentions base n
  | _, _, .borrowMut _ body k => body.mentions base n || k.mentions base n
  | _, _, .callRefB name _ body _ k => base name == n || body.mentions base n || k.mentions base n
  | _, _, .callRef _ _ k => k.mentions base n
  | _, _, .loop _ _ _ c body k => c.mentions base n || body.mentions base n || k.mentions base n
  | _, _, _ => false

/-- A term that makes no call of `n` costs its static cost under the summary of `n`. -/
theorem Exp.costSum_at_of_mentions (κ : CostModel) (base : String → String) (n : String) (c : Nat)
    {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Δ Γ t) (h : e.mentions base n = false) :
    e.costSum κ C (.at base n c) hb = e.cost κ C hb := by
  induction e generalizing hb <;> simp_all [Exp.mentions, Exp.costSum, Exp.cost]

/-- `costSum` grows with the charge of the calls of `n`. -/
theorem Exp.costSum_at_mono (κ : CostModel) (base : String → String) (n : String) {c c' : Nat}
    (h : c ≤ c') {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Δ Γ t) :
    e.costSum κ C (.at base n c) hb ≤ e.costSum κ C (.at base n c') hb := by
  induction e generalizing hb with
  | @loop _ ts s _ m cs init cd body k ihc ihb ihk =>
    simp only [Exp.costSum]
    have := Nat.mul_le_mul_left m (Nat.add_le_add
      (Nat.add_le_add_left (ihc .copy) (κ.iter + s.words * κ.word)) (ihb (Hb.of !ts.isEmpty)))
    have := ihk hb.up
    omega
  | _ => simp_all [Exp.costSum] <;> (try split) <;> grind

/-- The most calls of `n` that one run of a term can make, with a loop's count multiplying its
body's. -/
def Exp.occ (base : String → String) (n : String) : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Nat
  | _, _, .let_ e₁ e₂ => e₁.occ base n + e₂.occ base n
  | _, _, .ite _ e₁ e₂ => max (e₁.occ base n) (e₂.occ base n)
  | _, _, .callB name body _ => if base name = n then 1 else body.occ base n
  | _, _, .match_ _ eE eO => max (eE.occ base n) (eO.occ base n)
  | _, _, .extMut _ _ k => k.occ base n
  | _, _, .assign _ _ k => k.occ base n
  | _, _, .case _ _ eP eQ => max (eP.occ base n) (eQ.occ base n)
  | _, _, .put _ _ _ k => k.occ base n
  | _, _, .take (dflt := _) _ _ k => k.occ base n
  | _, _, .borrowShr _ body k => body.occ base n + k.occ base n
  | _, _, .borrowMut _ body k => body.occ base n + k.occ base n
  | _, _, .callRefB name _ body _ k => (if base name = n then 1 else body.occ base n) + k.occ base n
  | _, _, .callRef _ _ k => k.occ base n
  | _, _, .loop m _ _ c body k => m * (c.occ base n + body.occ base n) + k.occ base n
  | _, _, _ => 0

/-- Raising the charge of the calls of `n` by `δ` raises `costSum` by at most `δ` for each of them
that a run can make. -/
theorem Exp.costSum_at_add (κ : CostModel) (base : String → String) (n : String) (c δ : Nat)
    {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Δ Γ t) :
    e.costSum κ C (.at base n (c + δ)) hb ≤ e.costSum κ C (.at base n c) hb + e.occ base n * δ := by
  induction e generalizing hb with
  | @loop _ ts s _ m cs init cc body k ihc ihb ihk =>
    simp only [Exp.costSum, Exp.occ]
    have h1 := Nat.mul_le_mul_left m (Nat.add_le_add
      (Nat.add_le_add_left (ihc .copy) (κ.iter + s.words * κ.word)) (ihb (Hb.of !ts.isEmpty)))
    have := ihk hb.up
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at h1 this ⊢
    omega
  | ite _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costSum, Exp.occ]
    have := ih₁ hb; have := ih₂ hb
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ base n) (e₂.occ base n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ base n) (e₂.occ base n))
    omega
  | match_ _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costSum, Exp.occ]
    have := ih₁ hb.up; have := ih₂ hb.up
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ base n) (e₂.occ base n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ base n) (e₂.occ base n))
    omega
  | case _ _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costSum, Exp.occ]
    have := ih₁ hb.up; have := ih₂ hb.up
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ base n) (e₂.occ base n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ base n) (e₂.occ base n))
    omega
  | _ =>
    simp only [Exp.costSum, Exp.occ, CostSummary.charge_at, Nat.add_mul] at * <;> (try split) <;>
      (try simp only [Nat.one_mul] at *) <;> (try split at *) <;> grind

/-- Every call that `σ` summarises takes at most its summary, from arguments that meet the
callee's precondition. -/
def Exp.SumWithin (ω : Oracle) (S : FEnv Δ) (κ : CostModel) (C : CostEnv Δ) (σ : CostSummary) :
    {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Prop
  | _, _, .let_ e₁ e₂ => e₁.SumWithin ω S κ C σ ∧ e₂.SumWithin ω S κ C σ
  | _, _, .ite _ e₁ e₂ => e₁.SumWithin ω S κ C σ ∧ e₂.SumWithin ω S κ C σ
  | _, _, .callB (ps := ps) name body _ =>
    match σ name with
    | some b => ∀ env w, (body.exec ω S κ C .copy env w).steps ≤ b ps
    | none => body.SumWithin ω S κ C σ
  | _, _, .match_ _ eE eO => eE.SumWithin ω S κ C σ ∧ eO.SumWithin ω S κ C σ
  | _, _, .extMut _ _ k => k.SumWithin ω S κ C σ
  | _, _, .assign _ _ k => k.SumWithin ω S κ C σ
  | _, _, .case _ _ eP eQ => eP.SumWithin ω S κ C σ ∧ eQ.SumWithin ω S κ C σ
  | _, _, .put _ _ _ k => k.SumWithin ω S κ C σ
  | _, _, .take (dflt := _) _ _ k => k.SumWithin ω S κ C σ
  | _, _, .borrowShr _ body k => body.SumWithin ω S κ C σ ∧ k.SumWithin ω S κ C σ
  | _, _, .borrowMut _ body k => body.SumWithin ω S κ C σ ∧ k.SumWithin ω S κ C σ
  | _, _, .callRefB (ps := ps) (os := os) name req body _ k =>
    (match σ name with
      | some b => ∀ env w, req env → (body.exec ω S κ C (Hb.of !os.isEmpty) env w).steps ≤ b ps
      | none => body.SumWithin ω S κ C σ) ∧ k.SumWithin ω S κ C σ
  | _, _, .callRef _ _ k => k.SumWithin ω S κ C σ
  | _, _, .loop _ _ _ cd body k => cd.SumWithin ω S κ C σ ∧ body.SumWithin ω S κ C σ ∧ k.SumWithin ω S κ C σ
  | _, _, _ => True

/-- A term that makes no call of `n` meets `SumWithin` for the summary of `n`, whatever its
charge. -/
theorem Exp.sumWithin_at_of_mentions (ω : Oracle) (S : FEnv Δ) (κ : CostModel) (C : CostEnv Δ) (base : String → String)
    (n : String) (c : Nat) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (h : e.mentions base n = false) :
    e.SumWithin ω S κ C (.at base n c) := by
  induction e <;> simp_all [Exp.mentions, Exp.SumWithin, CostSummary.at]

/-- The steps of a loop whose iterations meet their obligations, each iteration bounded by the
bounds `kc` and `kb` on the runs of its condition and body that meet theirs. -/
theorem loopExec_steps_safe {σ : Type} (κ : CostModel)
    (condE : UInt64 → σ → World → Out Bool) (bodyE : UInt64 → σ → World → Out σ)
    (condD : UInt64 → σ → World → Bool × World) (bodyD : UInt64 → σ → World → σ × World)
    (condS bodyS : UInt64 → σ → World → Prop) (kc kb : Nat)
    (hcv : ∀ i a w, (condE i a w).val = (condD i a w).1 ∧ (condE i a w).world = (condD i a w).2)
    (hbv : ∀ i a w, (bodyE i a w).val = (bodyD i a w).1 ∧ (bodyE i a w).world = (bodyD i a w).2)
    (hc : ∀ i a w, condS i a w → (condE i a w).steps ≤ kc)
    (hb : ∀ i a w, bodyS i a w → (bodyE i a w).steps ≤ kb) :
    ∀ n i acc w, loopSafe condS bodyS condD bodyD n i acc w →
      (loopExec κ condE bodyE n i acc w).steps ≤ n * (κ.iter + kc + kb) := by
  intro n
  induction n with
  | zero => intro i acc w _; simp [loopExec]
  | succ n ih =>
    intro i acc w hs
    simp only [loopSafe] at hs
    simp only [loopExec]
    have hci := hc _ _ _ hs.1
    obtain ⟨hv, hw⟩ := hcv (UInt64.ofNat i) acc w
    cases hcd : (condE (UInt64.ofNat i) acc w).val with
    | false => simp only [Nat.succ_mul]; omega
    | true =>
      simp only
      rw [hv] at hcd
      obtain ⟨hbs, hrest⟩ := hs.2 hcd
      rw [← hw] at hbs
      have hbi := hb _ _ _ hbs
      obtain ⟨hbv1, hbv2⟩ := hbv (UInt64.ofNat i) acc (condE (UInt64.ofNat i) acc w).world
      rw [← hw, ← hbv1, ← hbv2] at hrest
      have := ih _ _ _ hrest
      simp only [Nat.succ_mul]; omega

/-- A run that meets its obligations takes at most `costSum`, when every call that `σ` summarises
takes at most its summary. The proof is by induction on the term, as for `Exp.exec_sound`, and a
loop is bounded by `loopExec_steps_safe`. -/
theorem Exp.exec_steps_le_costSum (ω : Oracle) (κ : CostModel) (σ : CostSummary)
    {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (hcw : e.SumWithin ω S κ C σ) :
    ∀ (hb : Hb) (env : Env Γ) (w : World), e.safe ω S env w →
      (e.exec ω S κ C hb env w).steps ≤ e.costSum κ C σ hb := by
  induction e with
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]
    have := ih₁ hcw.1 .copy env w hs.1
    have := ih₂ hcw.2 hb.up _ _ hs.2
    omega
  | ite a e₁ e₂ ih₁ ih₂ =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    cases hd : (a.denote env : Bool)
    · have := ih₂ hcw.2 hb env w (hs.2 hd); simp only; omega
    · have := ih₁ hcw.1 hb env w (hs.1 hd); simp only; omega
  | callB name body args ih =>
    intro hb env w hs
    simp only [Exp.safe] at hs
    simp only [Exp.exec, Exp.costSum, CostSummary.charge]
    simp only [Exp.SumWithin] at hcw
    cases h : σ name <;> simp only [h] at hcw ⊢
    · have := ih hcw .copy _ w hs; omega
    · have := hcw (args.denote env) w; omega
  | @match_ _ ε α _ sc eE eO ihE ihO =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    cases hd : (sc.denote env : Except ε.carrier α.carrier) with
    | error x => have := ihE hcw.1 hb.up _ w (hs.1 x hd); simp only; omega
    | ok x => have := ihO hcw.2 hb.up _ w (hs.2 x hd); simp only; omega
  | extMut sig args k ih =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    have := ih hcw hb.up _ _ hs.2
    omega
  | assign p a k ih =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    have := ih hcw hb _ _ hs.2
    omega
  | case sc sp eP eQ ihP ihQ =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    cases hd : sp.split (sc.denote env) with
    | inl x => have := ihP hcw.1 hb.up _ w (hs.1 x hd); simp only; omega
    | inr x => have := ihQ hcw.2 hb.up _ w (hs.2 x hd); simp only; omega
  | put p i a k ih =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    have := ih hcw hb _ _ hs.2
    omega
  | take p i k ih =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    have := ih hcw hb.up _ _ hs.2
    omega
  | borrowShr p body k ihb ihk =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]
    have := ihb hcw.1 .copy _ w hs.2.1
    have := ihk hcw.2 hb.up _ _ hs.2.2
    omega
  | borrowMut p body k ihb ihk =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]
    have := ihb hcw.1 .split _ w hs.2.1
    have := ihk hcw.2 hb.up _ _ hs.2.2
    omega
  | @callRefB _ _ os _ _ name req body args k ihb ihk =>
    intro hb env w hs
    simp only [Exp.safe] at hs
    simp only [Exp.SumWithin] at hcw
    obtain ⟨hc1, hc2⟩ := hcw
    simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world, CostSummary.charge]
    have := ihk hc2 hb.up _ _ hs.2.2.2
    cases h : σ name <;> simp only [h] at hc1 ⊢
    · have := ihb hc1 (Hb.of !os.isEmpty) _ w (hs.2.2.1 _ w hs.2.1); omega
    · have := hc1 (args.denote env) w hs.2.1; omega
  | @loop _ ts s _ m cs init cd body k ihc ihb ihk =>
    intro hb env w hs
    simp only [Exp.SumWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costSum]
    have hl := loopExec_steps_safe { κ with iter := κ.iter + s.words * κ.word }
      (fun i st w => cd.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.denote ω S (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote ω S (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.safe ω S (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.safe ω S (.cons i (.cons st.1 (cs.set env st.2))) w)
      (cd.costSum κ C σ .copy) (body.costSum κ C σ (Hb.of !ts.isEmpty))
      (fun _ _ _ => ⟨Exp.exec_val _ _ _ _ _, Exp.exec_world _ _ _ _ _⟩)
      (fun _ _ _ => ⟨Exp.exec_val _ _ _ _ _, Exp.exec_world _ _ _ _ _⟩)
      (fun _ _ _ h => ihc hcw.1 _ _ _ h) (fun _ _ _ h => ihb hcw.2.1 _ _ _ h) m 0
      (init.denote env, cs.get env) w hs.1
    obtain ⟨hv, hw, -⟩ := loopExec_sound { κ with iter := κ.iter + s.words * κ.word }
      (fun i st w => cd.exec ω S κ C .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.exec ω S κ C (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.denote ω S (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote ω S (.cons i (.cons st.1 (cs.set env st.2))) w) (cd.cost κ C .copy)
      (body.cost κ C (Hb.of !ts.isEmpty))
      (fun _ _ _ => (Exp.exec_sound _ _ _ _ _ _))
      (fun _ _ _ => (Exp.exec_sound _ _ _ _ _ _)) m 0 (init.denote env, cs.get env) w
    simp only at hl hv hw ⊢
    generalize loopExec _ _ _ m 0 _ w = r at hl hv hw ⊢
    have := ihk hcw.2.2 hb.up (.cons r.val.1 (cs.set env r.val.2)) r.world (by rw [hv, hw]; exact hs.2)
    omega
  | call m args => intro hb env w _; simp [Exp.exec, Exp.costSum]
  | callRef m args k ih =>
    intro hb env w hs
    simp only [Exp.safe] at hs
    simp only [Exp.SumWithin] at hcw
    simp only [Exp.exec, Exp.costSum, Exp.exec_val, Exp.exec_world]
    have := ih hcw hb.up _ _ hs.2.2
    omega
  | _ => intro hb env w _; simp [Exp.exec, Exp.costSum]

end Millipede
